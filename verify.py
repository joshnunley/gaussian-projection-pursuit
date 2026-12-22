"""Compile every Lean module and check what each reported theorem depends on.

python3 verify.py [--jobs N] [--log FILE]   build all modules in a fresh directory
python3 verify.py records                   check digests and the recorded build only

The build needs the pinned Mathlib cache in lean/.lake/packages (see README) or a
Lake packages directory named by MATHLIB_PACKAGES. LEAN_BIN can name the compiler.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
RECORD = ROOT / "evidence" / "build.json"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
BANNED = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern)\b|^\s*(axiom|unsafe|opaque|constant)\b", re.M)


def require(ok, message):
    if not ok:
        sys.exit("FAILED: " + message)


def strip(text):
    """Remove comments and strings before searching for forbidden words."""
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i+2]
        if two == "/-":
            depth += 1; i += 2
        elif two == "-/" and depth:
            depth -= 1; i += 2
        elif depth:
            i += 1
        elif two == "--":
            i = text.find("\n", i); i = len(text) if i < 0 else i
        else:
            out.append(text[i]); i += 1
    return "".join(out)


def sources():
    names = (LEAN / "modules.txt").read_text().split()
    require(len(set(names)) == len(names) and set(names) == {p.name for p in LEAN.glob("*.lean")},
            "modules.txt disagrees with the files in lean/")
    text = {n[:-5]: (LEAN / n).read_text() for n in names}
    deps, reports = {}, {}
    for name, body in text.items():
        imports = re.findall(r"^import (\S+)$", body, re.M)
        require(all(m in text or m.startswith("Mathlib") for m in imports), "unknown import in " + name)
        deps[name] = [m for m in imports if m in text]
        reports[name] = re.findall(r"^#print axioms (\S+)\s*$", body, re.M)
        require(reports[name], "no axiom report in " + name)
        found = BANNED.search(strip(body))
        require(not found, f"forbidden word {found and found.group(0)!r} in {name}")
    return text, deps, reports


def audit(name, log, wanted):
    """The compiler output must be exactly the declared reports, on standard axioms."""
    seen = REPORT.findall(log)
    require(not REPORT.sub("", log).strip(), "unexpected compiler output in " + name)
    require([n for n, _ in seen] == wanted, "missing or different reports in " + name)
    for theorem, used in seen:
        extra = {a.strip() for a in used.split(",") if a.strip()} - ALLOWED
        require(not extra, f"{theorem} depends on {extra}")


def digests():
    files = sorted(p for p in LEAN.iterdir() if p.is_file())
    return {p.name: sha256(p.read_bytes()).hexdigest() for p in files}


def environment(out):
    packages = Path(os.environ.get("MATHLIB_PACKAGES", LEAN / ".lake" / "packages"))
    if (packages / "mathlib" / ".lake").is_dir():
        libs = [p / ".lake" / "build" / "lib" / "lean" for p in sorted(packages.iterdir())]
    else:  # a directory holding only the compiled libraries, one per package
        libs = sorted(packages.iterdir())
    libs = [p for p in libs if p.is_dir()]
    require(any((p / "Mathlib").is_dir() for p in libs), "no compiled Mathlib found, see README")
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(out)] + [str(p) for p in libs])
    return env


def build(jobs, log_file):
    text, deps, reports = sources()
    before = digests()
    lean = os.environ.get("LEAN_BIN", "lean")
    version = subprocess.run([lean, "--version"], cwd=LEAN, capture_output=True, text=True).stdout.strip()
    require("version 4.33.1," in version and COMMIT in version, "wrong compiler: " + version)
    print(version, flush=True)
    logs, running, done = {}, {}, set()
    with TemporaryDirectory() as folder, ThreadPoolExecutor(jobs) as pool:
        env = environment(Path(folder))
        def compile_one(name):
            return subprocess.run([lean, "-DwarningAsError=true", "-o", f"{folder}/{name}.olean", name + ".lean"],
                                  cwd=LEAN, env=env, capture_output=True, text=True)
        while len(done) < len(text):
            for name in text:
                if name not in done and name not in running and all(d in done for d in deps[name]):
                    running[name] = pool.submit(compile_one, name)
            require(running, "circular imports")
            wait(running.values(), return_when=FIRST_COMPLETED)
            for name in [n for n, job in running.items() if job.done()]:
                result = running.pop(name).result()
                logs[name] = result.stdout + result.stderr
                if result.returncode:
                    for job in running.values():
                        job.cancel()
                    sys.exit(f"FAILED: {name}\n{logs[name]}")
                audit(name, logs[name], reports[name])
                done.add(name)
                print(f"{len(done):4}/{len(text)} {name}", flush=True)
    require(digests() == before, "sources changed during the build")
    if log_file:
        record = {"compiler": version, "sources": before, "output": {n: logs[n] for n in text}}
        Path(log_file).write_text(json.dumps(record, indent=1, ensure_ascii=False) + "\n")
    print(f"PASS: {len(text)} modules, {sum(map(len, reports.values()))} theorem reports, standard axioms only.")


def records():
    text, _, reports = sources()
    record = json.loads(RECORD.read_text())
    require(COMMIT in record["compiler"], "wrong compiler in the record")
    require(record["sources"] == digests(), "the recorded build used different sources")
    require(set(record["output"]) == set(text), "the record misses modules")
    for name in text:
        audit(name, record["output"][name], reports[name])
    print(f"The record matches: {len(text)} modules, {sum(map(len, reports.values()))} theorem reports.")
    print("Nothing was compiled.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("mode", nargs="?", choices=["build", "records"], default="build")
    parser.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    parser.add_argument("--log", help="write the compiler output as a new record")
    options = parser.parse_args()
    records() if options.mode == "records" else build(options.jobs, options.log)

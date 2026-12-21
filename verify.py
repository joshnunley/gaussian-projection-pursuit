"""Replay a clean checkout or audit the recorded reports. No external results are proof inputs."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE
import os
import re
import sys

root = Path(__file__).resolve().parent
os.chdir(root)
src = root / "lean"

def require(ok, message):
    if not ok:
        sys.exit(message)

def inventory():
    files = {}
    for line in Path("evidence/sources.sha256").read_text().splitlines():
        digest, name = line.split("  ")
        require(name not in files and Path(name).parent == Path("lean"), "Unexpected file in source list")
        require(sha256(Path(name).read_bytes()).hexdigest() == digest, "Hash mismatch in "+name)
        files[name] = digest
    names = {p.as_posix() for p in Path("lean").iterdir() if p.is_file() and p.name != "lake-manifest.json"}
    require(set(files) == names, "Source inventory mismatch")
    print(f"Passed {len(names)} source digests.",flush=True)

def check_record():
    log = Path("evidence/clean.log").read_text()
    modules = (src / "modules.txt").read_text().splitlines()
    require("Lean (version 4.33.1," in log, "Unexpected Lean version")
    final = "PASS 16 modules and 34 named standard-only reports."
    require(log.rstrip().endswith(final), "Missing completion record")
    body = log.rstrip()[:-len(final)]
    parts = re.split(r"(?m)^Checking ([a-zA-Z]+\.lean)\n",body)
    require(parts[1::2] == modules, "Unexpected compilation order")
    with TemporaryDirectory() as folder:
        path = Path(folder)
        def read():
            return run([sys.executable,"inspect_reports.py",folder],cwd=src,stdout=PIPE,stderr=PIPE,universal_newlines=True)
        for name,result in zip(modules,parts[2::2]):
            (path / (name+".log")).write_text(result)
        clean = read()
        require(clean.returncode == 0 and clean.stdout.strip() == final,"Bad recorded reports")
        print(final, flush=True)
        target = path / "Gradient.lean.log"
        text = target.read_text()
        for broken in (text.replace("propext","sorryAx",1), text.replace("test_vector","other",1), ""):
            target.write_text(broken)
            require(read().returncode != 0, "Damaged report accepted")
        print("Rejected three damaged report sets.",flush=True)

if __name__ == "__main__":
    require(sys.argv[1:] in ([],["records"]), "Use python3 verify.py [records]")
    inventory()
    check_record()
    if sys.argv[1:] != ["records"]:
        run(["bash","check.sh"],cwd=src,check=True)
        inventory()


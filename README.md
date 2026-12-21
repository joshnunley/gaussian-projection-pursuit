# Gaussian projection pursuit with several fitted scores

Verification companion for Joshua Nunley’s paper. These are **partial Lean proofs** in the order used in the paper. Start with the [proof map](PROOFS.md) to see the exact inputs. No simulation, numerical solver or external certificate is used. Python checks the inventory and terminal reports. A source replay invokes Lean itself.

## Build

Use Python 3, Bash, Git and elan with Lean 4.33.1. In a clean checkout run

```sh
cd lean
lake update
lake exe cache get
cd ..
python3 verify.py
```

The [Lake file](lean/lakefile.toml) pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. A cached checkout with this revision and built dependencies can instead supply the absolute directory named by `MATHLIB_PACKAGES`. The optional `LEAN_BIN` selects a matching compiler. The build uses a new temporary output directory, treats warnings as errors and checks 34 named reports in 16 files. The only permitted reported dependencies are `propext`, `Classical.choice` and `Quot.sound`.

For a quick inspection without the toolchain run `python3 verify.py records`. This checks the source inventory and [record](evidence/clean.log). It separately rejects an unexpected axiom, a changed declaration and an empty report. The record check cannot replace compilation. Compare the checkout against the intended commit before relying on its contents.

OpenAI Codex (GPT-6) developed these files and the automated checks. See the paper for research contributions. No author declaration or independent human review is implied.


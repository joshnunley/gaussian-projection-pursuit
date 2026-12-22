# Gaussian projection pursuit with several fitted scores

Lean companion for Joshua Nunley's paper, [Hexagon 2612.05214](https://hexagonmath.org/abs/2612.05214).

**What is proved.** Lean certifies all the main results of the paper with no unproved input: Theorem 1, the marked pressure formula; Theorem 7, the characterization of the feasible laws; Theorem 9, the possible laws and the best empirical risk with hidden directions; equation (25), the variational value, with step functions as coefficients; and Corollary 10, the same results for real labels of any law. Some secondary statements have only the written proof. The [proof map](PROOFS.md) goes through the paper result by result and says what is proved in Lean, what is assumed there, and what rests on the written proof alone.

No file contains `sorry`, an added axiom or `native_decide`. Statements that Lean does not prove appear as hypotheses of the theorems that use them, so read the hypotheses along with the conclusion.

## Build

You need Git, Python 3.8 or later and [elan](https://github.com/leanprover/elan). The toolchain is Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
cd lean
lake exe cache get
cd ..
python3 verify.py
```

[verify.py](verify.py) compiles every module in a new temporary directory with warnings treated as errors. It then checks that each `#print axioms` report names only `propext`, `Classical.choice` and `Quot.sound`. Use `--jobs N` to choose how many modules compile at once. A shared Lake packages directory can be given as `MATHLIB_PACKAGES`, and `LEAN_BIN` can name the compiler.

`python3 verify.py records` compares the files with the [recorded build](evidence/build.json) and compiles nothing.

## Versions

[v2.1.0](https://github.com/joshnunley/gaussian-projection-pursuit/tree/v2.1.0) is the companion for version 2 of the paper. It has complete proofs of Theorems 1, 7 and 9, equation (25) and Corollary 10.

[v2.0.0](https://github.com/joshnunley/gaussian-projection-pursuit/tree/v2.0.0) is an earlier release with complete proofs of Theorems 1 and 7.

[v1.0.0](https://github.com/joshnunley/gaussian-projection-pursuit/tree/v1.0.0) is the companion cited by version 1 of the paper. Its sixteen Lean modules are unchanged here.

## Who wrote this

OpenAI Codex (GPT-6) wrote the v1.0.0 modules and the marked pressure modules added after it. Claude (Anthropic) rebuilt those modules, wrote the proof map and the verification script, and wrote the modules listed in the map in the tables under "Arrays", "Perturbation", "Finite systems", "Interpolation", "Two leaves of the reweighted tree", "The formula", "Upper bound", "Lower bound", "Theorem 7", "Costs", "Trimming", "Theorem 9", "Equation (25)" and "Corollary 10", except Labels and LabelTransfer. No human has independently reviewed the Lean files. See the paper for the research contributions.

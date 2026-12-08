# Alpöge Number Theory Statements — Formal Audit & Reduction Workspace

Baseline repository for auditing, red-teaming, and proving conditional reductions among the 41 Lean 4 statement files from `statements_only.tar.gz` (Levent Alpöge, Dec 7, 2026).

## Repository Layout

- `StatementsOnly/` — The 41 original `.lean` statement files (7,424 lines, 1,121 definitions/structures, 41 `sorry`s), preserved untouched as the cryptographic baseline.
- `SHA256SUMS.txt` — SHA-256 checksums of every file in `StatementsOnly/`. Verify immutability at any time with:
  ```bash
  shasum -a 256 -c SHA256SUMS.txt
  ```
- `Audit/` — Zero-`sorry` Lean modules importing `StatementsOnly.*` to prove non-vacuity witnesses, textbook-equivalence bridges, or edge-case counterexamples.
- `Reductions/` — Zero-`sorry` conditional Lean reductions (`theorem X_of_Y (h : Y.Statement) : X.Statement`) verified via `#print axioms` to use at most `{propext, Classical.choice, Quot.sound}`.

## Hard Integrity Rules

1. **Immutability of `StatementsOnly/`:** Never weaken or alter original `Statement` definitions. All new theorems belong in `Audit/` or `Reductions/`.
2. **Kernel Honesty:** Zero `sorry`s (`sorryAx`) and zero custom `axiom` declarations in `Audit/` and `Reductions/`. Pass upstream statements strictly as explicit theorem hypotheses.

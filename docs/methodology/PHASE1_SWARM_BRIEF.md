# Swarm Execution Brief: Alpöge `statements_only` Formal Audit, Conditional Reductions & Blueprint

Run a coordinated formal audit, conditional proof campaign, and mathematical blueprint reconstruction on the 41 Lean 4 files in `StatementsOnly/` across 5 parallel tracks.

## Hard Integrity Rules (Enforced Continuously by Verifier)

1. **`StatementsOnly/` is strictly immutable:**
   `shasum -a 256 -c SHA256SUMS.txt` (or `sha256sum -c SHA256SUMS.txt`) MUST pass byte-for-byte at all times. Put all new Lean code in `Audit/` and `Reductions/` importing `StatementsOnly.*`.
2. **Zero `sorry`s and zero custom `axiom`s in `Audit/` and `Reductions/`:**
   - Never use `sorry` or `axiom` in `Audit/` or `Reductions/`.
   - Conditional proofs must take upstream statements strictly as explicit theorem hypotheses—for example:
     ```lean
     theorem dedekind_of_artin (h : ArtinHolomorphy.Statement) : DedekindConjecture.Statement := ...
     ```
   - Every finished theorem in `Audit/` and `Reductions/` must pass `#print axioms` using **at most** `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero custom axioms).

---

## Swarm Workstreams

### Track 1 — Toolchain & Lake Build Lead (`build-lead`)
- Install `elan` (`curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y` if not already in `~/.elan/bin`) and configure `lean-toolchain` + `lakefile.toml` (or `lakefile.lean`) pinned to the late-2026 `Mathlib` revision matching all 41 files in `StatementsOnly/`.
  - Key API markers across the 41 files: `ArtinHolomorphy.lean` uses Lean 4 `module` / `public import`; other files use `import Mathlib`, `NumberField.dedekindZeta`, `SmoothOfRelativeDimension`, `Height.logHeight₁`, `Q.inertia`, and `ack`.
  - Expose `StatementsOnly`, `Audit`, and `Reductions` as Lake libraries so `Audit.*` and `Reductions.*` can cleanly `import StatementsOnly.<File>` without modifying any file inside `StatementsOnly/`.
- Run `lake exe cache get` so precompiled Mathlib `.olean` caches download instead of compiling Mathlib from source.
- Verify `lake build` succeeds across all 41 `StatementsOnly/*.lean` files and `shasum -a 256 -c SHA256SUMS.txt` passes, then announce build readiness on the board to unblock all Lean workers.

### Track 2 — Sharded Adversarial Red-Team Auditors (5 Domain Shards)
Split all 41 files across 5 domain shards so every single one of the 1,121 definitions and structures is audited line by line:
- **Shard A (Analytic / L-functions / Fields):** `ExtendedRiemannHypothesis`, `DedekindConjecture`, `ArtinHolomorphy`, `ClassGroupsAndFields`, `SerreUniformityQuestion`.
- **Shard B (Diophantine Approximation / Recurrences / Pairings):** `EffectiveRoth`, `EffectiveRidout`, `EffectiveSubspace`, `SkolemProblem`, `SkolemPositivity`, `ErdosSzemeredi`, `FueterPolyaConjecture`, `FueterPolyaExplicit`, `PolynomialValues`, `FourTermEquation`.
- **Shard C (Curves, Abc, Szpiro & Mordell):** `AbcInequalityRationals`, `AbcInequalityFields`, `AbcInequalityRelative`, `SzpiroConjecture`, `SzpiroConjectureSharp`, `EffectiveMordell`, `EffectiveMordellSharp`, `MordellPlaneCurves`, `UniformMordellCount`, `UniformMordellCountSharp`, `EffectiveShafarevich`, `BogomolovMiyaokaYau`, `SharpMordellConjecture`.
- **Shard D (Higher-Dimensional Hyperbolicity & Vojta):** `VojtaConjecture`, `BombieriLangConjecture`, `BombieriLangHeights`, `BombieriLangHypersurface`, `UniformBombieriLang`, `ShafarevichVarieties`.
- **Shard E (Abelian Varieties & Shimura Varieties):** `TorsionConjecture`, `HeightConjecture`, `LangSilvermanConjecture`, `EffectiveFaltings`, `EffectiveFaltingsCosets`, `ZilberPinkConjecture`, `ZilberPinkHeights`.

For every file in your shard:
1. Check for **vacuity traps** (e.g., `ℕ` truncating division, `Scheme.{0}` universe restrictions, empty quantifiers, unsatisfiable smoothness/reduction hypotheses) and **false edge-case traps** (`n = 0`, `g = 0` or `1`, `d = 1`, small primes, degenerate/reducible inputs).
2. For heavy custom-definition files (`SharpMordellConjecture`, `VojtaConjecture`, `ZilberPinkConjecture`, `ZilberPinkHeights`, `BombieriLangHeights`, `EffectiveFaltingsCosets`), write zero-`sorry` Lean theorems in `Audit/` providing:
   - **Non-vacuity witnesses** (constructing concrete nontrivial mathematical instances satisfying the custom structures/hypotheses), and/or
   - **Textbook-equivalence bridges** (`StatementsOnly.<File>.Statement → StandardMathlibFormulation`) certifying the custom definitions cannot be subtly weaker than the real conjectures.
3. If you discover any genuine vacuity or false edge case in any of the 41 files, prove its triviality or counterexample in `Audit/` in Lean!

### Track 3 — Conditional Corollary Provers (Isolated `share` Workspaces)
Use `share` workspaces so multiple prover agents can run `lake build` concurrently without colliding, and merge verified reductions back into `main`:
- Collapse as many of the 41 `sorry`s as possible by proving formal zero-`sorry` Lean reductions `Upstream.Statement → Downstream.Statement` in `Reductions/`:
  - `ArtinHolomorphy.Statement → DedekindConjecture.Statement` (and check whether `ExtendedRiemannHypothesis` + `ArtinHolomorphy` yield analytic corollaries)
  - `FourTermEquation.Statement` (or `FueterPolyaConjecture.Statement`) `→ FueterPolyaExplicit.Statement`
  - `AbcInequalityFields.Statement` `→ AbcInequalityRationals.Statement` (or up to explicit constants) and `SzpiroConjecture` reductions
  - `EffectiveSubspace.Statement` `→ EffectiveRoth.Statement` / `EffectiveRidout.Statement` / `SkolemProblem` sub-bounds
  - Implications among `SharpMordellConjecture`, `EffectiveMordellSharp`, `EffectiveMordell`, `MordellPlaneCurves`, `UniformMordellCountSharp`, and `UniformMordellCount`
  - Any additional formal reductions among `BombieriLang*`, `VojtaConjecture`, `EffectiveFaltings*`, and `ZilberPink*`.

### Track 4 — Forensic Math Blueprint & Study Guide Architect (`blueprint-architect`)
- Map the complete mathematical dependency DAG across all 41 files (`DEPENDENCY_DAG.md`).
- Reverse-engineer the hidden proof architecture from the leaked internal namespaces and intermediate structures left behind by the statement slicer:
  - `Arithmetic.MilnorWood` in `SharpMordellConjecture.lean` (embedding pointed curves into formal Laurent series `F⸨X⸩` and pairing adelic disc capacities `IsDisc` against archimedean `HasUnitMass` and non-archimedean `IsLogarithmic` pluricanonical differential forms)
  - Tautological `IsPsiHeight γ n` on pointed-curve moduli (including `(γ = 0, n = 4)` `PsiFibre` unifying *abc* with Mordell)
  - `Arithmetic.Parshin.SchemeSetting` (`BogomolovMiyaokaYau.lean`), `Arithmetic.Brody` & `Partrec` search procedures (`BombieriLangHeights.lean`), and `LogCotangent` (`EffectiveFaltingsCosets.lean`).
- Strip away automated slicer bloat (such as `kappa1`..`kappa41` in `FueterPolyaConjecture.lean`) to write a clear, mathematician-grade `STUDY_GUIDE.md` translating every one of the 41 `Statement`s and leaked proof mechanisms into clean mathematical notation.

### Track 5 — Independent Kernel Verifier & Skeptic (`kernel-verifier`)
- Never trust worker self-reports. Independently run:
  1. `shasum -a 256 -c SHA256SUMS.txt`
  2. `lake build`
  3. An automated Lean `#print axioms` verification file/script over every theorem in `Audit/` and `Reductions/` confirming zero `sorryAx` and zero custom axioms.
- Challenge any textbook-equivalence bridge whose target conclusion is weaker than the classical conjecture.

---

## Required Deliverables Committed on `main`
1. Reproducible Lake project (`lean-toolchain`, `lakefile.*`) with green `lake build` across `StatementsOnly/`, `Audit/`, and `Reductions/`.
2. Verified Lean modules in `Audit/` (non-vacuity witnesses, textbook bridges, and any discovered edge-case/definition bugs) and `Reductions/` (zero-`sorry` conditional corollary proofs), plus an automated `Audit/VerifyAxioms.lean` check.
3. `AUDIT_REPORT.md` — File-by-file faithfulness verdict across all 41 files (and all 1,121 definitions), highlighting any subtleties, edge cases, or confirmed fidelity.
4. `DEPENDENCY_DAG.md` — Full implication graph among the 41 files, clearly distinguishing arrows formally proved in `Reductions/` from classical mathematical implications.
5. `STUDY_GUIDE.md` — Clean mathematical translation of all 41 statements + forensic reconstruction of the `MilnorWood` / `PsiHeight` / `Brody` / `Parshin` proof architecture.

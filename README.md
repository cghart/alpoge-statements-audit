# `alpoge-statements-audit` — Formal Audit, Conditional Lean 4 Reductions & Study Guide for Alpöge's `statements_only.tar.gz`

[![Lean Kernel Audit & Falsification Suite](https://github.com/cghart/alpoge-statements-audit/actions/workflows/ci.yml/badge.svg)](https://github.com/cghart/alpoge-statements-audit/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.36.0-blue)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

Independent formal verification audit, conditional Lean 4 reduction library (**2,212 kernel-verified constants** across **36 Lean modules**), mathematical study guide, and empirical falsification suite for the **41 Lean 4 number-theory statement files** (`7,424` lines, `1,121` definitions/structures) released by Levent Alpöge on December 7, 2026 (`alpo.ge/statements_only.tar.gz`).

> [!IMPORTANT]
> **Epistemic Scope — What This Repository Proves (and Does Not Prove)**
> - **The 41 conjectures themselves remain open (`sorry`) in [`StatementsOnly/`](StatementsOnly/).** Every file in `StatementsOnly/` is preserved byte-for-byte identical to `statements_only.tar.gz` (enforced via [`SHA256SUMS.txt`](SHA256SUMS.txt)) and ends with `theorem statement : Statement := sorry`.
> - **All 36 new Lean modules in [`Audit/`](Audit/), [`Reductions/`](Reductions/), and [`Research/`](Research/) contain ZERO `sorry`s, ZERO custom `axiom`s, and ZERO `native_decide` calls.** Conditional reductions take upstream statements strictly as explicit theorem hypotheses (e.g. `theorem dedekind_of_artin (h : ArtinHolomorphy.Statement) : DedekindConjecture.Statement`). A compile-time Lean 4 metaprogram ([`Audit/VerifyAxioms.lean`](Audit/VerifyAxioms.lean)) inspects the kernel environment and fails `lake build` if any declaration in `Audit/`, `Reductions/`, or `Research/` depends on anything outside `{propext, Classical.choice, Quot.sound}`.

---

## Headline Results

1. **Adversarial Formal Audit — `41 / 41 FAITHFUL` ([`AUDIT_REPORT.md`](AUDIT_REPORT.md)):**
   - All 41 files compile cleanly on **Lean `v4.36.0` / Mathlib `v4.36.0`** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
   - Every one of the **1,121 definitions and structures** was audited line-by-line across 6 domain shards ([`Audit/ReportShardA.md`](Audit/ReportShardA.md)–[`Audit/ReportShardE.md`](Audit/ReportShardE.md)) for vacuity traps (`ℕ` truncating division/subtraction, `Set.ncard = 0` on infinite sets, `Real.sInf` empty/unbounded defaults, `Scheme.{0}` universe restrictions) and known counterexamples (Klüners' Malle counterexample, Weil-pairing cyclotomic determinant obstructions when $p \mid \operatorname{disc}(F)$, trivial zeros of $\zeta_F(s)$ at $s \le 0$).
   - Backed by **118 zero-`sorry` Lean audit theorems** (`Audit/ShardA.lean`–`Audit/ShardE.lean`) proving non-vacuity witnesses and textbook-equivalence bridges (including `erh_implies_riemannHypothesis` bridging `ExtendedRiemannHypothesis.lean` directly to Mathlib's official `RiemannHypothesis`).

2. **Conditional Lean 4 Reductions — 7 Full Cross-File Eliminations & 91+ Sub-Reductions ([`DEPENDENCY_DAG.md`](DEPENDENCY_DAG.md)):**
   - **7 complete `Upstream.Statement → Downstream.Statement` proofs in [`Reductions/`](Reductions/):**
     1. `ArtinHolomorphy.Statement ⟹ DedekindConjecture.Statement` ([`Reductions/Analytic/ArtinToDedekind.lean`](Reductions/Analytic/ArtinToDedekind.lean) — full `dedekindZeta` ramified/unramified Euler product, Frobenius/inertia coset determinants, Maschke decomposition, and both `Quotient` and `Compositum`)
     2. `EffectiveSubspace.Statement ⟹ FueterPolyaExplicit.Statement` ([`Reductions/Diophantine/SubspaceToFueterPolya.lean`](Reductions/Diophantine/SubspaceToFueterPolya.lean) — Zagier/Friedman rational injection $(x,y) \mapsto x^n + 3y^n$ on $\mathbb{Q}^2$ for odd $n \ge (2^x)^{[6]}(421)$)
     3. `AbcInequalityRelative.Statement ⟹ AbcInequalityFields.Statement` ([`Reductions/Curves/Abc.lean`](Reductions/Curves/Abc.lean))
     4. `SzpiroConjectureSharp.Statement ⟹ SzpiroConjecture.Statement` ([`Reductions/Curves/Szpiro.lean`](Reductions/Curves/Szpiro.lean))
     5. `EffectiveMordell.Statement ⟹ MordellPlaneCurves.Statement` ([`Reductions/Curves/Mordell.lean`](Reductions/Curves/Mordell.lean))
     6. `UniformMordellCountSharp.Statement ⟹ UniformMordellCount.Statement` ([`Reductions/Curves/Mordell.lean`](Reductions/Curves/Mordell.lean))
     7. `EffectiveFaltingsCosets.Statement ⟹ EffectiveFaltings.Statement` ([`Reductions/HigherDim/Faltings.lean`](Reductions/HigherDim/Faltings.lean))
   - **Major cross-file arithmetic-geometry reductions & unconditional discharges:**
     - `ERH + ArtinHolomorphy ⟹` GRH for all Artin $L$-functions ([`Reductions/Analytic/ERHCorollaries.lean`](Reductions/Analytic/ERHCorollaries.lean))
     - `AbcInequalityFields.Statement ⟹ SzpiroConjectureSharp.OverField` matching the exact constant $7\cdot 2^{2^{(d+3)!^{160}(36m+42)^2}}+72$, plus full Tate's algorithm over $\mathbb{Q}_p$ (all primes including $p = 2, 3$) proving `AbcInequalityRationals.Statement ⟹ SzpiroConjecture.OverRationals` and `(AbcInequalityFields.Statement ∧ AbcInequalityRationals.Statement) ⟹ SzpiroConjecture.Statement` ([`Reductions/Curves/AbcToSzpiro.lean`](Reductions/Curves/AbcToSzpiro.lean), [`Reductions/Curves/TateAlgorithm.lean`](Reductions/Curves/TateAlgorithm.lean))
     - `PolynomialValues.Statement ⟹` full 1923 Fueter–Pólya Conjecture (`PairingUnique` & `NotOntoNat`) ([`Reductions/Diophantine/FueterPolya.lean`](Reductions/Diophantine/FueterPolya.lean))
     - `BombieriLangHeights` / `BombieriLangHypersurface ⟹ BombieriLang` & `HyperbolicFinite`, plus an **unconditional** proof of `SizedDataExist` ([`Reductions/HigherDim/BombieriLangGeneral.lean`](Reductions/HigherDim/BombieriLangGeneral.lean))
     - Habegger–Pila / Daw–Ren `OptFinite ⟹ AtypFinite` reduction for Zilber–Pink, plus unconditional frame existence (`exists_isFrame_of_mem_hermitianDomain`), full discharges of `OrbitSubvariety` and `LeastSpecialContainer` from `ZilberPinkHeights.Statement`, and mixed-Shimura bridges ([`Reductions/HigherDim/ZilberPink.lean`](Reductions/HigherDim/ZilberPink.lean), [`Reductions/HigherDim/ZilberPinkWellDefined.lean`](Reductions/HigherDim/ZilberPinkWellDefined.lean))
     - Formal obstruction proofs explaining why certain classical pairs (`EffectiveRidout ⊬ EffectiveRoth`, `LargeImageAbove ⊬ SerreUniformityRatAbove`) are *not* direct formal implications due to tighter downstream constants.

3. **Mathematical Study Guide & Forensic Blueprint ([`STUDY_GUIDE.md`](STUDY_GUIDE.md)):**
   - Translates all **41 Lean statements** into clean mathematical notation (stripping slicer-retained constant bloat such as `kappa1`..`kappa41`).
   - Reconstructs the **7 underlying proof engines** exposed by intermediate definitions (`Arithmetic.MilnorWood` Laurent-series discs & tautological $\psi$-heights on $\overline{\mathcal{M}}_{g,n}$ unifying *abc* at $(g=0,n=4)$ with Mordell; `Arithmetic.Parshin` metric-free $L^{2/m}$ BMY; divisorial-valuation general type & `Partrec` Brody hyperbolicity; `LogCotangent` coset bounds; intrinsic Néron/Faltings heights; `LieLattice` pure/mixed Shimura varieties; and the `jump` $\to$ Ackermann recursion law $\operatorname{jump}^{[j]}(\mathtt{vojtaConst})(b) \le \operatorname{ack}(12+j, b+5)$).

4. **Phase 2 Primary-Source Forensics, Rung-0 Bridges & Empirical Falsification Gates ([`Research/`](Research/)):**
   - Cross-examines `lsernau/grh-lean` ([`Research/GRH_STEPANOV_MECHANISM.md`](Research/GRH_STEPANOV_MECHANISM.md)) and Scholze/Aoki/Chojecki's 2026 *Gestalten* / absolute-shtuka papers ([`Research/ABSOLUTE_SHTUKA_SYNTHESIS.md`](Research/ABSOLUTE_SHTUKA_SYNTHESIS.md)) against the genus-0 `MilnorWood` gap ([`Research/RUNG0_MILNOR_WOOD_GAP.md`](Research/RUNG0_MILNOR_WOOD_GAP.md)).
   - Proves in Lean ([`Research/Rung0AbcSkeleton.lean`](Research/Rung0AbcSkeleton.lean), [`Research/StageBBridges.lean`](Research/StageBBridges.lean), [`Research/AbelianERH.lean`](Research/AbelianERH.lean)):
     - `Der(ℤ, M) = 0` (`int_derivation_eq_zero`) and formal vacuity of `IsDisc`/`IsMarkedDisc` at genus $g = 0$;
     - Number-field `TwistedStepanovCertificate` / `PerPrimeTwistedStepanov ⟹ TextbookAbcOverQ` & `AbcInequalityRationals.Statement` (enforcing the Scholze–Stix single-global-$G \in E^\times$ criterion via field norms and the product formula);
     - `DirichletLZerosOnLine` (matching `lsernau/grh-lean`) $\implies$ `DirichletGRH ⟹ ERHFor F` **unconditionally** for all cyclotomic fields $\mathbb{Q}(\zeta_n)$, all subfields of cyclotomic fields, and all quadratic number fields (`Module.finrank ℚ F = 2`).
   - Establishes the uniform genus-0 pluriform height deficit bound $\delta^*(m) \le \frac{\log c}{m} + \frac{1}{2}\log(32\pi m)$ while empirically falsifying both rational ($E = \mathbb{Q}$) and 29 genuine number-field / $\Lambda$-ring ($E \neq \mathbb{Q}$) single-element witnesses via the Norm-Descent & Slack Decomposition Theorem, alongside the `grh-lean` non-abelian $S_3$ census and Siegel diagonal-index experiments ([`Research/STAGE_B_VERDICT.md`](Research/STAGE_B_VERDICT.md), [`Research/GATE_C1_NUMBER_FIELD_RESULTS.md`](Research/GATE_C1_NUMBER_FIELD_RESULTS.md)).

---

## Quickstart & Reproducing Verification

### Prerequisites
- [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from [`lean-toolchain`](lean-toolchain))
- Python 3.10+ (with `numpy`, `sympy`, `mpmath` for the [`Research/`](Research/) falsification scripts)

### 1. Verify Cryptographic Immutability of `StatementsOnly/`
```bash
shasum -a 256 -c SHA256SUMS.txt
```

### 2. Fetch Mathlib Cache & Run Full Lean 4 Build + Kernel Axiom Audit
```bash
lake exe cache get
lake build
lake env lean Audit/VerifyAxioms.lean
```
`Audit/VerifyAxioms.lean` verifies all **2,212 constants** across all **36 modules** in `Audit/`, `Reductions/`, and `Research/`, failing the build if any constant uses `sorryAx`, `Lean.ofReduceBool` (`native_decide`), or any custom axiom outside `{propext, Classical.choice, Quot.sound}`.

### 3. Run the Python Falsification & Numerical Gate Suite
```bash
python3 Research/falsify_harness.py
python3 Research/gate_b1_abc.py
python3 Research/gate_b2_s3_erh.py
python3 Research/gate_b3_roth.py
python3 Research/gate_c1_number_field_abc.py
```

---

## Open Contribution Targets (How to Advance This)

Pull requests are welcome! Every PR is automatically gated by `SHA256SUMS.txt`, `lake build`, and `Audit/VerifyAxioms.lean` (no `sorry`s or custom axioms in `Audit/`, `Reductions/`, or `Research/`). High-leverage next steps include:

1. ✅ **[Issue #1](https://github.com/cghart/alpoge-statements-audit/issues/1) (Resolved in [`Research/AbelianERH.lean`](Research/AbelianERH.lean)) — Quadratic & Cyclotomic `DirichletGRH ⟹ ERH`:**
   Discharged unconditionally for all cyclotomic fields `CyclotomicField n ℚ`, all subfields of cyclotomic fields (`F →+* CyclotomicField n ℚ`), and all quadratic number fields (`finrank ℚ F = 2`).
2. ✅ **[Issue #2](https://github.com/cghart/alpoge-statements-audit/issues/2) (Resolved in [`Reductions/Curves/TateAlgorithm.lean`](Reductions/Curves/TateAlgorithm.lean)) — `AbcInequalityRationals.Statement ⟹ SzpiroConjecture.OverRationals`:**
   Formalized full non-emptiness of Tate's algorithm (`oggValues_nonempty`) over $\mathbb{Q}_p$ for all primes including $p = 2, 3$, local conductor bounds (`one_le_conductorExponent`, `two_le_conductorExponent`), `szpiroOverRationals_of_abcRationals`, and `szpiro_of_abcFields_and_abcRationals`.
3. **[Issue #3](https://github.com/cghart/alpoge-statements-audit/issues/3) — Discharge Remaining Baily–Borel Analytic Conjuncts (`SpecialSubvariety` & `MaxChainDim`) for `ZilberPinkHeights ⟹ ZilberPinkConjecture` ([`Reductions/HigherDim/ZilberPinkWellDefined.lean`](Reductions/HigherDim/ZilberPinkWellDefined.lean)):**
   Unconditional `IsFrame` existence, `OrbitSubvariety` (Conjunct 1), `LeastSpecialContainer` (Conjunct 4), and mixed-Shimura `hull` / `Heights` bridges are now proved; discharging Conjuncts 2 & 3 completes an 8th full single-hypothesis `Statement ⟹ Statement` reduction.
4. **[Issue #4](https://github.com/cghart/alpoge-statements-audit/issues/4) — Formalize $\mathbb{P}^1_{\mathbb{Q}}$ as an Étale-Modeled `SmoothCurve` ([`Research/Rung0AbcSkeleton.lean`](Research/Rung0AbcSkeleton.lean)):**
   Turn the pen-and-paper `SharpMordellConjecture.LineHeightWith 3 1 ⟺ LogAbcOverQ` dictionary into a zero-`sorry` Lean reduction `SharpMordellConjecture.Statement ⟹ RationalAbc`.
5. **[Issue #5](https://github.com/cghart/alpoge-statements-audit/issues/5) — Beyond Single-Element `TwistedStepanovCertificate`: Multi-Section / Arakelov Genus-0 Witnesses ([`Research/GATE_C1_NUMBER_FIELD_RESULTS.md`](Research/GATE_C1_NUMBER_FIELD_RESULTS.md)):**
   Gate C1′ tested 29 genuine $E \ne \mathbb{Q}$ Frey 4-torsion, Belyi/Fekete Gram, and $\Lambda$-ring/Witt witnesses across 45 triples and proved the Norm-Descent & Slack Decomposition Obstruction showing any single global element $G \in E^\times$ collapses via $N_{E/\mathbb{Q}}(G)$ to the $\mathbb{Q}$-barrier; open targets are Lean formalization of the pluriform Beta-integral bound $\delta^*(m) \le \frac{\log c}{m} + \frac{1}{2}\log(32\pi m)$ and testing multi-section / vector-bundle invariants that do not factor through a single scalar norm.

---

## Repository Map

| Path | Contents |
| :--- | :--- |
| [`StatementsOnly/`](StatementsOnly/) | The 41 unmodified Lean 4 statement files from `alpo.ge/statements_only.tar.gz` + [`SHA256SUMS.txt`](SHA256SUMS.txt). |
| [`AUDIT_REPORT.md`](AUDIT_REPORT.md) & [`Audit/`](Audit/) | Executive 41-file faithfulness matrix, 6 domain shard reports, 118 zero-`sorry` Lean audit theorems, and [`Audit/VerifyAxioms.lean`](Audit/VerifyAxioms.lean). |
| [`DEPENDENCY_DAG.md`](DEPENDENCY_DAG.md) & [`Reductions/`](Reductions/) | Implication DAGs and 22 Lean 4 modules proving 7 full single-hypothesis `Statement ⟹ Statement` reductions, joint `(AbcFields ∧ AbcRationals) ⟹ Szpiro`, 98+ sub-reductions, and formal constant-obstruction theorems. |
| [`STUDY_GUIDE.md`](STUDY_GUIDE.md) | Complete mathematical translation of all 41 statements and forensic dissection of the 7 leaked proof engines. |
| [`Research/`](Research/) | Phase 2 & Stage C primary-source dissections (`grh-lean` & Scholze/Chojecki absolute shtukas), `Rung0AbcSkeleton.lean`, `StageBBridges.lean`, `AbelianERH.lean`, Python/SymPy falsification gates (`B1`–`B3`, `C1′`), [`Research/STAGE_B_VERDICT.md`](Research/STAGE_B_VERDICT.md), and [`Research/GATE_C1_NUMBER_FIELD_RESULTS.md`](Research/GATE_C1_NUMBER_FIELD_RESULTS.md). |
| [`docs/methodology/`](docs/methodology/) | Reproducible multi-model verification & falsification briefs (`Gemini 4 Neon`, `Claude Opus 5.5`, `GPT-6.2 Astra`). |

---

## Attribution & License

- **Upstream Statement Files ([`StatementsOnly/`](StatementsOnly/)):** Authored by Levent Alpöge (and anonymous collaborator), released publicly on December 7, 2026 at `http://alpo.ge/statements_only.tar.gz`, and included verbatim solely for formal verification and interoperability.
- **Original Contributions (`Audit/`, `Reductions/`, `Research/`, documentation, and CI):** Released under the [MIT License](LICENSE).

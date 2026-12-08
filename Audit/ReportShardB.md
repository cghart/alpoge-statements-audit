# Shard B Adversarial Red-Team Audit Report

**Shard B (Diophantine Approximation / Recurrences / Pairings)** — 10 files, **180** declarations (`def`/`abbrev`, excluding the 10 `theorem statement := sorry` declarations).

## Executive Summary

| # | File | Decls | Verdict | Vacuity / Edge-Case Bugs | Formal Audit Coverage (`Audit/ShardB.lean`) |
|---|---|---:|---|---|---|
| 1 | `EffectiveRoth.lean` | 3 | **FAITHFUL** | None (real division `x / y` kernel-verified via bridge) | Textbook Roth bridge (`∀ ε > 0`) + `√2` witness |
| 2 | `EffectiveRidout.lean` | 7 | **FAITHFUL** | None (`x ≠ 0`, `IsCoprime x y`, and large-`\|x\|` checked) | Textbook Ridout bridge (`∀ ε > 0`) |
| 3 | `EffectiveSubspace.lean` | 11 | **FAITHFUL** | None (`r = 2` non-existence & Vojta `T`-free `y` bound verified) | Concrete `Frames` witness over `ℚ` + `singleBound > 0` |
| 4 | `SkolemProblem.lean` | 27 | **FAITHFUL** | None (`N = 0`, `k = 0`, `period = 0`, list padding checked) | Fibonacci `IsSimpleRecurrence` witness + decidability bridge |
| 5 | `SkolemPositivity.lean` | 38 | **FAITHFUL** | None (`IsClassForm` uniqueness, `SignThresholdWith` strict `> 0`, order-6 critical class checked) | Concrete `IsClassForm`/`IsTameClass` witness + decidability bridges |
| 6 | `ErdosSzemeredi.lean` | 8 | **FAITHFUL** | None (small sets, `0 ∉ A, C`, `A = B = C`, smooth sets checked) | Classical symmetric `max(\|A+A\|, \|A·A\|) > \|A\|^{2-ε}` + `h`-fold bridges |
| 7 | `FueterPolyaConjecture.lean` | 68 | **FAITHFUL** | None (`kappa1`..`kappa41` audited; total `ℕ` constants) | Cantor pairing non-vacuity witness + classical conjecture bridge |
| 8 | `FueterPolyaExplicit.lean` | 2 | **FAITHFUL** | None (`2↑↑6(421)` explicit tower threshold) | Eventual injectivity bridge |
| 9 | `PolynomialValues.lean` | 11 | **FAITHFUL** | None (constant/`X^2` cases, `t - s ≥ 2π` sector checked) | `X_0^2 + X_1^2` `BddBelow` witness + formal `FewIfBelow → NotOntoNat` proof |
| 10 | `FourTermEquation.lean` | 5 | **FAITHFUL** | None (`7 ≤ N`, `N ≠ 8`, trivial lines & `x = 0` guarded) | Off-line solution witness `(1,1,1,1)` + `N`-uniform height bound bridge |
| **Total** | **10 files** | **180** | **10/10 FAITHFUL** | **0 vacuity traps, 0 false edge cases** | Zero-`sorry`, zero-custom-axiom theorems in `Audit/ShardB.lean` |

---

## Detailed File-by-File Audit

### 1. `StatementsOnly/EffectiveRoth.lean` (3 declarations)

| Declaration | Kind | Lines | Verdict | Notes |
|---|---|---:|---|---|
| `ExplicitBounds.RothTheorem.rothExplicitThreshold` | `def` | 12–13 | Faithful | `2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5) : ℕ`; total, strictly positive, no `ℕ` subtraction/division. |
| `ExplicitBounds.RothTheorem.rpow_lt_abs_sub_of_rothExplicitThreshold` | `def` | 15–20 | Faithful | Effective Roth bound for `ε = 1 / (n + 1)`, `2 ≤ f.natDegree`, `Irreducible (f.map (Int.castRingHom ℚ))`, `0 < y`. |
| `EffectiveRoth.Statement` | `def` | 24–25 | Faithful | Alias of `rpow_lt_abs_sub_of_rothExplicitThreshold`. |

**Adversarial checks:**
- **`x / y` coercion:** In `|α - x / y|`, Lean 4's `binop%` elaborates `/` at the expected type `ℝ`, coercing `x` and `y` individually to `(x : ℝ) / (y : ℝ)` rather than truncating `ℤ`-division. This is kernel-verified by `effectiveRoth_implies_textbook_roth` in `Audit/ShardB.lean`, which explicitly states `|α - (x : ℝ) / (y : ℝ)|`.
- **Non-coprime `(x, y)` and `x = 0`:** Removing `IsCoprime x y` is safe because replacing `(x, y)` by `(d x, d y)` (`d ≥ 1`) preserves `x / y` and shrinks `(y : ℝ) ^ (-2 - ε)`. Since `α` is irrational (`2 ≤ f.natDegree` and `ℚ`-irreducible), `α ≠ 0`, and Cauchy's root bound gives `|α| ≥ 1 / ‖f‖₁ > y^(-2 - ε)` once `hC` holds.
- **Non-primitive `f`:** Allowing non-primitive `f ∈ ℤ[X]` only increases `∑ |f.coeff i|` and hence tightens `hC`.
- **`n = 0`:** Gives `ε = 1 > 0`, exponent `-3`, valid.

---

### 2. `StatementsOnly/EffectiveRidout.lean` (7 declarations)

| Declaration | Kind | Lines | Verdict | Notes |
|---|---|---:|---|---|
| `Arithmetic.Roth.coefficientNorm` | `def` | 16 | Faithful | `L¹` norm `∑ i ∈ f.support, \|(f.coeff i : ℝ)\|`. |
| `Arithmetic.Roth.logSum` | `def` | 28 | Faithful | `∑ l ∈ S, Real.log l`. |
| `Arithmetic.Roth.RidoutBound` | `def` | 30–34 | Faithful | Effective Ridout inequality with `x ≠ 0`, `0 < y`, `IsCoprime x y`, prime finset `S`. |
| `Arithmetic.Roth.RidoutWith` | `def` | 36 | Faithful | Quantifies `∀ d t, 2 ≤ d → RidoutBound d (1 / (t + 1)) (C d t)`. |
| `Arithmetic.Roth.ridoutExplicit` | `def` | 44 | Faithful | Explicit triple-exponential `ℕ` threshold; total, no subtraction/division. |
| `Arithmetic.Roth.ridoutWith_explicit` | `def` | 46 | Faithful | `RidoutWith ridoutExplicit`. |
| `EffectiveRidout.Statement` | `def` | 50–51 | Faithful | Alias of `ridoutWith_explicit`. |

**Adversarial checks:**
- **`x ≠ 0` guard:** Essential, since `padicNorm l 0 = 0` would collapse the RHS to `0` whenever `S.Nonempty`. Properly present.
- **Large `|x|` vs `y` (asymmetric height check):** `hC` bounds `Real.log y` rather than `max(|x|, |y|)`. Writing `|x| = M · q` where `M = ∏_{l ∈ S} |x|_l⁻¹` and `q ≥ 1`: if `|x| > 2(|α| + 1) y`, then `|α - x / y| ≥ M q / (2 y)` and `∏_{l ∈ S} |x|_l |y|_l ≥ (1 / M)(1 / y)`, so the RHS is `≥ q / (2 y²) ≥ 1 / (2 y²) > y^(-2 - ε)` automatically. Thus no false edge case exists for `|x| ≫ y`.
- **`S = ∅`:** `logSum ∅ = 0` and empty product `= 1`, cleanly specializing to effective Roth for coprime `x ≠ 0, y > 0`.

---

### 3. `StatementsOnly/EffectiveSubspace.lean` (11 declarations)

| Declaration | Kind | Lines | Verdict | Notes |
|---|---|---:|---|---|
| `Arithmetic.Roth.Subspace.infiniteNorm` | `def` | 20 | Faithful | `⨆ i : Fin n, w (x i)` for `w : InfinitePlace K`. |
| `Arithmetic.Roth.Subspace.finiteNorm` | `def` | 22 | Faithful | `⨆ i : Fin n, v (x i)` for `v : FinitePlace K`. |
| `Arithmetic.Roth.Subspace.relativeLogHeight` | `def` | 24–25 | Faithful | Multiplicative projective height `H_K(x)` (naming quirk: returns `H_K`, not `log H_K`; `affineHeight` takes `Real.log` and divides by `[K : ℚ]`). |
| `Arithmetic.Roth.Subspace.affineHeight` | `def` | 27 | Faithful | Absolute logarithmic projective height `h(x) = log(H_K(x)) / [K : ℚ]`. |
| `Arithmetic.Roth.Subspace.formHeight` | `def` | 29 | Faithful | `affineHeight (Fin.cons 1 l)` (`≥ 0` since `1` is a coordinate). |
| `Arithmetic.Roth.Subspace.listHeight` | `def` | 31 | Faithful | `⨆ r : Fin R, formHeight (L r)` (`Fin R` nonempty whenever `Frames` holds with `2 ≤ r`). |
| `Arithmetic.Roth.Subspace.leftHandSide` | `def` | 33–36 | Faithful | Normalized double product over `InfinitePlace K` (with `w.mult`) and `v ∈ T` (`FinitePlace` already incorporates local degree via `Ideal.absNorm`). |
| `Arithmetic.Roth.Subspace.Frames` | `def` | 38–40 | Faithful | Linear independence of `L ∘ fI w` at all infinite places and `L ∘ fF v` for `v ∈ T`. |
| `Arithmetic.Roth.Subspace.singleBound` | `def` | 50–51 | Faithful | Explicit `ℕ` threshold; total, strictly positive. |
| `ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound` | `def` | 61–68 | Faithful | Effective Vojta-refined Schmidt Subspace Theorem. |
| `EffectiveSubspace.Statement` | `def` | 72–73 | Faithful | Alias of `exists_hyperplane_of_singleBound`. |

**Adversarial checks:**
- **`r = 2` specialization:** For `r = 2`, `y ≠ 0 ∧ y ⬝ᵥ x = 0` forces `y` proportional to `(-x₁, x₀)`, hence `affineHeight y = affineHeight x > singleBound * (...) > 4^2 · 3^2 · (1 + listHeight L)`, which is impossible; thus for `r = 2`, the theorem asserts that no such `x` exists, matching effective Roth/Ridout.
- **`T`-independence of `affineHeight y`:** Matches Vojta's (1989) refinement of Schmidt's Subspace Theorem: exceptional hyperplanes depend only on `r` and `L`, not on `T` or `ε`.
- **`x = 0` guard:** `hx : x ≠ 0` ensures `infiniteNorm w x > 0` and `finiteNorm v x > 0`.

---

### 4. `StatementsOnly/SkolemProblem.lean` (27 declarations)

| Declaration | Kind | Lines | Verdict | Notes |
|---|---|---:|---|---|
| `AbcStatement.tower` | `def` | 12–14 | Faithful | Iterated `2^x` tower. |
| `Arithmetic.Roth.Subspace.recStep` | `def` | 20–21 | Faithful | Companion shift with `c` indexed in reverse (`c 0` multiplies `u_{m+N-1}`). |
| `Arithmetic.Roth.Subspace.recSeq` | `def` | 23–24 | Faithful | `k`-th term of recurrence; returns `0` for `N = 0`. |
| `Arithmetic.Roth.Subspace.SkolemBound` | `def` | 26–28 | Faithful | Effective bound on first zero of any order-`N` recurrence with `\|c_i\|, \|u_0,i\| ≤ M`. |
| `Arithmetic.Roth.Subspace.recSeqList` | `def` | 30–31 | Faithful | List-encoded wrapper around `recSeq` (pads short `u0` with `0`). |
| `Arithmetic.Roth.Subspace.SkolemDecidable` | `def` | 33 | Faithful | `ComputablePred` for existence of a zero. |
| `Arithmetic.Roth.Subspace.SkolemZeroSet` | `def` | 35–37 | Faithful | Computable Skolem–Mahler–Lech decomposition into sporadic zeros + arithmetic progressions. |
| `Arithmetic.Roth.Subspace.IsLinearRecurrence` | `def` | 47–48 | Faithful | Standard `u(m + k) = ∑_{i < k} a_i u(m + i)`. |
| `Arithmetic.Roth.Subspace.recurrenceCharPoly` | `def` | 50–51 | Faithful | `X^k - ∑ a_i X^i ∈ ℚ[X]`. |
| `Arithmetic.Roth.Subspace.IsSimpleRecurrence` | `def` | 53–55 | Faithful | Linear recurrence with separable char poly, `coeff 0 ≠ 0`, height `≤ H`. |
| `Arithmetic.Roth.Subspace.torsionBound` | `def` | 57 | Faithful | `(2 * d) ^ (d + 1)`, upper-bounding root-of-unity orders in degree-`d` fields. |
| `Arithmetic.Roth.Subspace.ZerosPeriodicFrom` | `def` | 69–70 | Faithful | Zero-set periodicity mod `L` above `B`. |
| `Arithmetic.Roth.Subspace.skolemPeriod` | `def` | 72 | Faithful | `(torsionBound N.factorial).factorial`; always `≥ 24 > 0`. |
| `Arithmetic.Roth.Subspace.SkolemZerosPeriodic` | `def` | 84–86 | Faithful | Effective Skolem–Mahler–Lech periodicity. |
| `Arithmetic.Roth.Subspace.skolemExplicit` | `def` | 94–100 | Faithful | Explicit computable `ℕ` bound. |
| `Arithmetic.Roth.Subspace.skolemBound_explicit` | `def` | 102 | Faithful | `SkolemBound skolemExplicit`. |
| `Arithmetic.Roth.Subspace.computable_skolemExplicit` | `def` | 108 | Faithful | `Computable₂ skolemExplicit`. |
| `Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit` | `def` | 114 | Faithful | `SkolemZerosPeriodic skolemPeriod skolemExplicit`. |
| `Arithmetic.Roth.Subspace.PositivityThresholdWith` | `def` | 124–126 | Faithful | Effective ultimate-positivity threshold for simple recurrences. |
| `Arithmetic.Roth.Subspace.PositivityFiniteWith` | `def` | 128–130 | Faithful | Effective finite-prefix positivity criterion for simple recurrences. |
| `Arithmetic.Roth.Subspace.recurrenceStep` | `def` | 142 | Faithful | List shift matching `IsLinearRecurrence` indexing. |
| `Arithmetic.Roth.Subspace.listRecurrence` | `def` | 144 | Faithful | `((recurrenceStep a)^[m] init).headD 0`. |
| `Arithmetic.Roth.Subspace.IsSimpleList` | `def` | 146–148 | Faithful | `init.length = a.length`, separable char poly, `coeff 0 ≠ 0`. |
| `Arithmetic.Roth.Subspace.positivityDecision` | `def` | 156–158 | Faithful | Computable decider for positivity of simple recurrences. |
| `Arithmetic.Roth.Subspace.signsExplicit` | `def` | 166 | Faithful | `(2^·)^[7] (k! + H + 490)`. |
| `Arithmetic.Roth.Subspace.positivity_explicit` | `def` | 168 | Faithful | Conjunction of `PositivityThresholdWith` and `PositivityFiniteWith` for `signsExplicit`. |
| `SkolemProblem.Statement` | `def` | 172–179 | Faithful | 7-way conjunction of all Skolem & simple positivity claims. |

**Adversarial checks:**
- **`N = 0` and `k = 0`:** For `N = 0`, `recSeq = 0` everywhere, `k = 0 ≤ B 0 M` witnesses `SkolemBound`, and `skolemPeriod 0 = 24 > 0`. For `k = 0`, `recurrenceCharPoly = 1` (separable, `coeff 0 = 1 ≠ 0`), `u ≡ 0 ≥ 0`, and `listRecurrence [] [] m = 0 ≥ 0` for all `m`.
- **`progression.2 = 0` in `SkolemZeroSet`:** In Lean, `k % 0 = k`, so `progression.2 = 0` merely encodes a singleton `{progression.1}`; harmless.

---

### 5. `StatementsOnly/SkolemPositivity.lean` (38 declarations)

| Declaration | Kind | Lines | Verdict | Notes |
|---|---|---:|---|---|
| `Arithmetic.Roth.Subspace.IsLinearRecurrence` | `def` | 16–17 | Faithful | Same as `SkolemProblem`. |
| `Arithmetic.Roth.Subspace.recurrenceCharPoly` | `def` | 19–20 | Faithful | Same as `SkolemProblem`. |
| `Arithmetic.Roth.Subspace.torsionBound` | `def` | 22 | Faithful | Same as `SkolemProblem`. |
| `Arithmetic.Roth.Subspace.expPolySum` | `def` | 34–35 | Faithful | `∑ i, (P i).eval (k : F) * α i ^ k`. |
| `Arithmetic.Roth.Subspace.skolemPeriod` | `def` | 37 | Faithful | Same as `SkolemProblem`. |
| `Arithmetic.Roth.Subspace.recurrenceStep` | `def` | 49 | Faithful | Same as `SkolemProblem`. |
| `Arithmetic.Roth.Subspace.listRecurrence` | `def` | 51 | Faithful | Same as `SkolemProblem`. |
| `Arithmetic.Roth.Subspace.IsSimpleList` | `def` | 53–55 | Faithful | Same as `SkolemProblem`. |
| `Arithmetic.Roth.Positivity.IsRecurrence` | `def` | 67–69 | Faithful | General (not necessarily simple) recurrence with `coeff 0 ≠ 0` and height `≤ H`. |
| `Arithmetic.Roth.Positivity.IsClassForm` | `def` | 71–73 | Faithful | Canonical exponential-polynomial representation on residue class `L * m + r` (unique up to permutation over `ℂ`). |
| `Arithmetic.Roth.Positivity.IsRecList` | `def` | 75–76 | Faithful | List-encoded general recurrence (`coeff 0 ≠ 0`). |
| `Arithmetic.Roth.Positivity.dominantModulus` | `def` | 78–79 | Faithful | `max_i ‖β_i‖`. |
| `Arithmetic.Roth.Positivity.dominantIndices` | `def` | 81–82 | Faithful | `{i | ‖β_i‖ = dominantModulus β}`. |
| `Arithmetic.Roth.Positivity.dominantPart` | `def` | 84–85 | Faithful | `Re(∑_{i ∈ dom} Q_i(x) β_i^m)`. |
| `Arithmetic.Roth.Positivity.dominantDegree` | `def` | 87–88 | Faithful | `max_{i ∈ dom} deg(Q_i)`. |
| `Arithmetic.Roth.Positivity.dominantLead` | `def` | 90–91 | Faithful | `Re(∑_{i ∈ dom} coeff_{domDeg}(Q_i) β_i^m)`. |
| `Arithmetic.Roth.Positivity.dominantCount` | `def` | 93–94 | Faithful | `∑_{i ∈ dom} (deg(Q_i) + 1)` (total multiplicity of dominant roots). |
| `Arithmetic.Roth.Positivity.IsStableClass` | `def` | 96–97 | Faithful | `∃ X, ∀ x ≥ X, ∀ m, 0 ≤ dominantPart β Q x m`. |
| `Arithmetic.Roth.Positivity.IsOscillatingClass` | `def` | 99–100 | Faithful | `∃ m, dominantLead β Q m < 0`. |
| `Arithmetic.Roth.Positivity.IsCriticalClass` | `def` | 102–105 | Faithful | Ouaknine–Worrell order-6 borderline form `R^m ((Ax+C)(1 - Re(l^m/z)) + B Im(l^m/z))`. |
| `Arithmetic.Roth.Positivity.IsTameClass` | `def` | 107–109 | Faithful | Stable, oscillating, `domCount ≤ 5`, `domCount = 7`, or non-critical `domCount = 6`. |
| `Arithmetic.Roth.Positivity.ClassesSatisfy` | `def` | 111–114 | Faithful | Every nonempty (`0 < s`) residue class mod `skolemPeriod k` satisfies `P`. |
| `Arithmetic.Roth.Positivity.ClassFormExists` | `def` | 116–118 | Faithful | Existence of `IsClassForm` on every residue class. |
| `Arithmetic.Roth.Positivity.ClassFormCount` | `def` | 120–123 | Faithful | Total multiplicity `∑ (deg Q_i + 1) ≤ k`. |
| `Arithmetic.Roth.Positivity.SignThresholdWith` | `def` | 125–129 | Faithful | For `m ≥ N k H`, `u(L m + r)` and `dominantPart β Q m m` have the same strict sign (`0 < product`). |
| `Arithmetic.Roth.Positivity.SignThresholdEffective` | `def` | 131 | Faithful | Existence of computable `N` for `SignThresholdWith`. |
| `Arithmetic.Roth.Positivity.ClassDichotomyWith` | `def` | 133–140 | Faithful | Effective dichotomy: nonnegative from `N k H`, or negative witness in `[N, N']` and infinitely often negative. |
| `Arithmetic.Roth.Positivity.ClassDichotomyEffective` | `def` | 142–143 | Faithful | Computable `N, N'` for `ClassDichotomyWith`. |
| `Arithmetic.Roth.Positivity.PositivityDecisionOn` | `def` | 145–148 | Faithful | Computable positivity decider on recurrences whose classes satisfy `P`. |
| `Arithmetic.Roth.Positivity.UltimatePositivityDecisionOn` | `def` | 150–153 | Faithful | Computable ultimate-positivity decider on `P`. |
| `Arithmetic.Roth.Positivity.PositivityStableOrOscillating` | `def` | 155–158 | Faithful | Effective dichotomy + decidability for stable/oscillating classes. |
| `Arithmetic.Roth.Positivity.PositivitySimpleDominant` | `def` | 160–162 | Faithful | Decidability when `dominantDegree = 0`. |
| `Arithmetic.Roth.Positivity.PositivityTame` | `def` | 164–167 | Faithful | Effective dichotomy + decidability for `IsTameClass`. |
| `Arithmetic.Roth.Positivity.PositivityOrderFive` | `def` | 169–173 | Faithful | Computable positivity & ultimate positivity for all recurrences of order `≤ 5`. |
| `Arithmetic.Roth.Positivity.simpleListDominant` | `def` | 185–187 | Faithful | Simple recurrences have `dominantDegree = 0` on all classes. |
| `Arithmetic.Roth.Positivity.positivitySimple` | `def` | 189–191 | Faithful | Decidability of Positivity for simple recurrences. |
| `Arithmetic.Roth.Positivity.ultimatePositivitySimple` | `def` | 193–195 | Faithful | Decidability of Ultimate Positivity for simple recurrences. |
| `SkolemPositivity.Statement` | `def` | 201–211 | Faithful | 10-way conjunction of all positivity results. |

**Adversarial checks:**
- **Strict inequality in `SignThresholdWith`:** Because `L = skolemPeriod k` kills all root-of-unity ratios of degree `≤ k!`, any residue class with `0 < s` is non-degenerate, and complex conjugation preserves `dominantIndices β` (since `u` is `ℤ`-valued and exponential-polynomial representations over `ℂ` are unique). Thus `dominantPart β Q m m` is a nonzero non-degenerate real exponential polynomial; for `m ≥ N k H`, both `u(L m + r)` and `dominantPart β Q m m` are nonzero and share the exact same sign, making their product strictly positive.
- **`s = 0` guard:** Properly guarded by `0 < s →` in `ClassesSatisfy`, `SignThresholdWith`, and `ClassDichotomyWith`.

---

### 6. `StatementsOnly/ErdosSzemeredi.lean` (8 declarations)

| Declaration | Kind | Lines | Verdict | Notes |
|---|---|---:|---|---|
| `Corollaries.SumProduct.sums` | `def` | 17–18 | Faithful | `h`-fold sumset `h A`. |
| `Corollaries.SumProduct.prods` | `def` | 20–21 | Faithful | `h`-fold product set `A^h`. |
| `AbcStatement.tower` | `def` | 29–31 | Faithful | Iterated `2^x` tower. |
| `Corollaries.SumProduct.ExplicitConstantsForm.SumProductWith` | `def` | 43–46 | Faithful | Asymmetric 3-set sum-product bound over number fields of degree `≤ d`. |
| `Corollaries.SumProduct.ExplicitConstantsForm.ManyFoldWith` | `def` | 48–50 | Faithful | `h`-fold (`h ≥ 2`) sum-product bound `\|A\|^{h - 1/(n+1)} ≤ c(h,d,n) max(\|hA\|, \|A^h\|)`. |
| `Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets` | `def` | 52 | Faithful | `SumProductWith` with `tower 9 (10^9 (n+1)^2 + d)`. |
| `Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms` | `def` | 54 | Faithful | `ManyFoldWith` with `tower 9 (10^9 h^4 (n+1)^2 + d + 1)`. |
| `ErdosSzemeredi.Statement` | `def` | 60–61 | Faithful | `ThreeSets ∧ ManyTerms`. |

**Adversarial checks:**
- **Small sets & `0 ∈ A`:** `0 ∉ A` and `0 ∉ C` properly prevent `A * C = {0}` collapse in `SumProductWith`. For `#A = #B = #C = 1`, `N ≥ N₀ ≥ 2` gives `N^{-1/(n+1)} < 1 = #(A + B)`. For `ManyFoldWith` with `A = {0}`, `1 ≤ c h d n * 1` holds.
- **Unbalanced cardinalities (`#A = #B = N`, `#C = 1`) and smooth-number stress test:** When `A = B = {1..N}` and `C = {1}`, `#(A * C) = N > N^{1 - 1/(n+1)}` satisfies the second disjunct. Smooth-number sets `Ψ(N, (log N)^c) ≈ N^{1 - 1/c + o(1)}` satisfy `Ψ(N², (log N)^c) ≈ (#A)² N^{o(1)}`, never violating `N^{-ε}` for fixed `ε = 1/(n+1)`.

---

### 7. `StatementsOnly/FueterPolyaConjecture.lean` (68 declarations)

| Group / Declarations | Kind | Lines | Count | Verdict | Notes |
|---|---|---|---:|---|---|
| `BinaryPolynomial` | `abbrev` | 15 | 1 | Faithful | `MvPolynomial (Fin 2) ℚ`. |
| `evaluation`, `integerEvaluation` | `def` | 17, 19 | 2 | Faithful | Evaluation on `ℚ × ℚ` and `ℤ × ℤ`. |
| `NotOntoNat`, `PairingUnique`, `NoIntPairing` | `def` | 21, 23–25, 27 | 3 | Faithful | Classical Fueter–Pólya uniqueness of Cantor pairings over `ℝ[X,Y]`, no `ℤ² ↠ ℕ`, no `ℤ² ≃ ℤ`. |
| `NoRatPairing`, `RatInjective` | `def` | 37–38, 40 | 2 | Faithful | No `ℚ² ≃ ℚ`; injectivity of `x^n + 3 y^n` on `ℚ²` for odd `n > N`. |
| `constantSizeC`, `comparisonConstant`, `comparisonConstantDiagonal`, `auxiliaryConstant`, `constantM`, `constantC`, `constantH`, `derivativeConstant`, `constantZero` | `def` | 48–81 | 9 | Faithful | Slicer-retained explicit `ℕ` bound combinators; total, strictly positive. |
| `primitiveElementConstant`, `normFormConstant`, `kappa1`, `blockSize` | `def` | 87–93 | 4 | Faithful | Explicit `ℕ` constants; total, positive. |
| `kappa2`..`kappa41` | `def` | 99–251 | 40 | Faithful | Slicer-retained explicit Subspace-theorem `ℕ` constant chain (`kappa18` structurally recursive on `ℕ`; `ℕ` subtractions in `kappa10`, `kappa18`, `kappa19`, `kappa37`, `kappa38` are benign because they only contribute to a concrete positive threshold `termsConst : ℕ`). |
| `subspaceConstant`, `sumOfTwoBounds`, `termsConst` | `def` | 258–263 | 3 | Faithful | Produces concrete `termsConst : ℕ` (`A 2 1 0 + A 3 1 0`). |
| `IntegerStatement`, `RationalStatement`, `RationalCase`, `Statement` | `def` | 267–280 | 4 | Faithful | `∀ A, A = c → RatInjective (24 + 2 * A)` is logically equivalent to `RatInjective (24 + 2 * termsConst)`. |

**Total:** `1 + 2 + 3 + 2 + 9 + 4 + 40 + 3 + 4 = 68` declarations.

**Adversarial checks:**
- **Cantor pairing signs:** `((x + y)^2 + 3x + y) / 2 = (x + y)(x + y + 1)/2 + x` and `((x + y)^2 + x + 3y) / 2 = (x + y)(x + y + 1)/2 + y` are the exact two Cantor pairing polynomials (witnessed in `Audit/ShardB.lean`).
- **`Odd n` guard in `RatInjective`:** Necessary because `(-x)^n = x^n` for even `n`.
- **Slicer bloat `kappa1`..`kappa41`:** Harmless; regardless of the exact numeric value of `termsConst`, `RatInjective (24 + 2 * termsConst)` is a genuine non-vacuous injectivity assertion for all sufficiently large odd `n`.

---

### 8. `StatementsOnly/FueterPolyaExplicit.lean` (2 declarations)

| Declaration | Kind | Lines | Verdict | Notes |
|---|---|---:|---|---|
| `Arithmetic.Deduction.RationalValues.InjectiveFrom` | `def` | 11–12 | Faithful | `∀ n, Odd n → (2^·)^[6] z ≤ n → Function.Injective (fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n)`. |
| `FueterPolyaExplicit.Statement` | `def` | 16–17 | Faithful | `InjectiveFrom 421`. |

**Adversarial checks:** Explicit `2↑↑6(421)` threshold; no vacuity or edge-case issues.

---

### 9. `StatementsOnly/PolynomialValues.lean` (11 declarations)

| Declaration | Kind | Lines | Verdict | Notes |
|---|---|---:|---|---|
| `BinaryValues.BinaryPolynomial` | `abbrev` | 13 | Faithful | `MvPolynomial (Fin 2) ℚ`. |
| `BinaryValues.evaluation` | `def` | 15 | Faithful | Evaluation on `ℚ × ℚ`. |
| `BinaryValues.integerEvaluation` | `def` | 17 | Faithful | Evaluation on `ℤ × ℤ`. |
| `BinaryValues.LandauFew` | `def` | 19–20 | Faithful | `∃ C, ∀ N ≥ 2, ∀ T : Finset ℚ` of values with `\|r\| ≤ N`, `T.card ≤ C * N / √(log N)`. |
| `BinaryValues.FewIfBelow` | `def` | 22 | Faithful | Any `f ∈ ℚ[X,Y]` bounded below on `ℤ²` satisfies `LandauFew f` (sharp for `X² + Y²` by Landau 1908). |
| `SectorPacking.SectorPacking` | `def` | 29–31 | Faithful | Bijection `{(x,y) ∈ ℕ² \| y ≤ α x} → ℕ` (`α > 0`) by `f ∈ ℝ[X,Y]` implies `totalDegree f = 2 ∧ ¬ Irrational α`. |
| `AnySector.sector` | `def` | 38–39 | Faithful | Closed angular sector `{ (r cos θ, r sin θ) \| r ≥ 0, s ≤ θ ≤ t }`. |
| `AnySector.DegreeTwo` | `def` | 41–43 | Faithful | Bijection `sector s t ∩ ℤ² → ℕ` (`s < t`) implies `totalDegree f = 2`. |
| `PolynomialValues.FewValues` | `def` | 47–48 | Faithful | Alias of `FewIfBelow`. |
| `PolynomialValues.Sectors` | `def` | 50–51 | Faithful | `DegreeTwo ∧ SectorPacking`. |
| `PolynomialValues.Statement` | `def` | 53–54 | Faithful | `FewValues ∧ Sectors`. |

**Adversarial checks:**
- **`FewIfBelow` implies `NotOntoNat`:** Formally proved in `Audit/ShardB.lean` (`polynomialValues_implies_notOntoNat`), confirming `LandauFew` is non-vacuously strong.
- **`t - s ≥ 2π` in `DegreeTwo`:** Gives `sector s t = ℝ²`, where no polynomial bijection `ℤ² → ℕ` exists (`NotOntoNat`), so `DegreeTwo` holds vacuously for `t - s ≥ 2π` and non-vacuously for `0 < t - s < 2π` (e.g. `s = 0, t = π/2` for Cantor pairing).

---

### 10. `StatementsOnly/FourTermEquation.lean` (5 declarations)

| Declaration | Kind | Lines | Verdict | Notes |
|---|---|---:|---|---|
| `Arithmetic.LevelSeven.NumberFieldForm.count` | `def` | 14–15 | Faithful | `∑ᶠ v, if P v then log(absNorm v) else 0` (radical/conductor log-sum). |
| `Arithmetic.PlaneOctic.HeightLe` | `def` | 22–24 | Faithful | `N * logHeight x ≤ logHeight c⁻¹ + ack 13 28 * rad(c) + ack 13 ([F:ℚ] + n) * (1 + log\|D_F\|)`. |
| `Arithmetic.PlaneOctic.OffLines` | `def` | 26–27 | Faithful | Height bound for all off-line solutions (`∀ i ≠ j, c_i x_i^N + c_j x_j^N ≠ 0`) for `7 ≤ N`, `N ≠ 8`. |
| `FourTermEquation.Bound` | `def` | 31–32 | Faithful | Alias of `OffLines`. |
| `FourTermEquation.Statement` | `def` | 34–35 | Faithful | Alias of `Bound`. |

**Adversarial checks:**
- **Trivial lines and zero solutions:** `∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0` excludes `x = 0`, any solution with two zero coordinates, and all `3 N²` trivial lines `c_i x_i^N + c_j x_j^N = 0` on the Fermat surface.
- **`N ≠ 8`:** Excludes `N = 8` (likely a proof artifact in `Arithmetic.PlaneOctic`), while covering `N = 7` and all `N ≥ 9` — non-vacuous and still strong enough to bound all large odd exponents.
- **Scaling invariance:** Both `logHeight x` and `logHeight c⁻¹` are projective heights (`Height.logHeight`), and scaling `c` by a nonzero scalar can only increase `count`.

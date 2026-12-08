import Mathlib
import StatementsOnly.AbcInequalityFields
import StatementsOnly.AbcInequalityRelative
import StatementsOnly.SzpiroConjecture
import StatementsOnly.SzpiroConjectureSharp
import Reductions.Curves.Abc
import Reductions.Curves.Szpiro

/-!
# Conditional Reduction from ABC over Number Fields to Szpiro's Conjecture over Number Fields

This module proves the genuine arithmetic-geometry reduction:

* `szpiroSharpOverField_of_abcFields`:
  `AbcInequalityFields.Statement → SzpiroConjectureSharp.OverField`
  (proving all three conjuncts: `SzpiroFieldSharpWith`, `JInvariantHeightFieldSharpWith`, and
  `GeneralisedSzpiroFieldSharpWith` with the exact constant
  `C d m = 7 * 2 ^ 2 ^ ((d + 3)! ^ 160 * (36 * m + 42) ^ 2) + 72`).
* `szpiroOverField_of_abcFields`:
  `AbcInequalityFields.Statement → SzpiroConjecture.OverField`.
* `szpiroSharpOverField_of_abcRelative` and `szpiroOverField_of_abcRelative`:
  Compositions with `abcFields_of_abcRelative`.

## Proof outline
Given an elliptic curve `W : WeierstrassCurve F` (`W.Δ ≠ 0`) over a number field `F` of degree `d`,
the universal Weierstrass identity `W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ` yields
`x = W.c₄ ^ 3 / (1728 * W.Δ)` with `x - 1 = W.c₆ ^ 2 / (1728 * W.Δ)` when `W.c₄ ≠ 0` and
`W.c₆ ≠ 0`. Using a short-Weierstrass variable change `W ↦ [0, 0, 0, -27 c₄, -54 c₆]` scaled by
powers of a local uniformizer `ϖ`, minimality at every finite place `v` forces an explicit bound
on `g_v = min(3 v(c₄), 2 v(c₆), v(Δ) + v(1728))` without any `p = 2, 3` case analysis. Summing the
resulting local inequality `g_v - e_v + 6 rad_v ≤ 6 f_v + 2 A'_v + 3 B'_v + 22 e₂ + 19 e₃` and
applying `AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree` at
`ε = 1 / (36 * m + 41)` gives `GeneralisedSzpiroFieldSharpWith C`, which in turn directly implies
both `SzpiroFieldSharpWith C` and `JInvariantHeightFieldSharpWith C`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reductions.Curves

open NumberField Height IsDedekindDomain Real Module
open scoped Classical WithZero
open SzpiroConjectureSharp.Corollaries

section LocalOrders

variable {F : Type} [Field F] [NumberField F]

/-- The additive `v`-adic valuation `ord_v(x) : ℤ` for `x : F`, with junk value `0` at `x = 0`,
satisfying `v.valuation F x = WithZero.exp (-ord_v(x))` for `x ≠ 0`. -/
private noncomputable def vOrd (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ :=
  if hx : x = 0 then 0
  else -Multiplicative.toAdd (WithZero.unzero ((v.valuation F).ne_zero_iff.mpr hx))

private lemma vOrd_zero (v : HeightOneSpectrum (𝓞 F)) : vOrd v 0 = 0 := by
  simp [vOrd]

private lemma valuation_eq_exp_neg_vOrd (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (-vOrd v x) := by
  have hv : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
  unfold vOrd
  simp only [hx, ↓reduceDIte, neg_neg]
  exact (WithZero.coe_unzero hv).symm

private lemma vOrd_eq_of_valuation_eq (v : HeightOneSpectrum (𝓞 F)) {x : F} {k : ℤ}
    (h : v.valuation F x = WithZero.exp (-k)) :
    vOrd v x = k := by
  have hx : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h
    exact WithZero.zero_ne_coe h
  have h1 := valuation_eq_exp_neg_vOrd v hx
  rw [h] at h1
  have h2 : (-k : ℤ) = -vOrd v x := WithZero.exp_injective h1
  omega

private lemma divAt_iff_le_vOrd (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) (n : ℕ) :
    DivAt v x n ↔ (n : ℤ) ≤ vOrd v x := by
  unfold DivAt
  rw [valuation_eq_exp_neg_vOrd v hx, WithZero.exp_le_exp]
  omega

private lemma divAt_zero (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : DivAt v (0 : F) n := by
  unfold DivAt
  simp

private lemma vOrd_one (v : HeightOneSpectrum (𝓞 F)) : vOrd v (1 : F) = 0 := by
  apply vOrd_eq_of_valuation_eq
  simp [WithZero.exp]

private lemma vOrd_neg (v : HeightOneSpectrum (𝓞 F)) (x : F) : vOrd v (-x) = vOrd v x := by
  by_cases hx : x = 0
  · simp [hx]
  · apply vOrd_eq_of_valuation_eq
    rw [Valuation.map_neg, valuation_eq_exp_neg_vOrd v hx]

private lemma vOrd_mul (v : HeightOneSpectrum (𝓞 F)) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    vOrd v (x * y) = vOrd v x + vOrd v y := by
  apply vOrd_eq_of_valuation_eq
  rw [map_mul, valuation_eq_exp_neg_vOrd v hx, valuation_eq_exp_neg_vOrd v hy,
    ← WithZero.exp_add]
  congr 1
  omega

private lemma vOrd_div (v : HeightOneSpectrum (𝓞 F)) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    vOrd v (x / y) = vOrd v x - vOrd v y := by
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  have hmul := vOrd_mul v hxy hy
  rw [div_mul_cancel₀ x hy] at hmul
  omega

private lemma vOrd_inv (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    vOrd v x⁻¹ = -vOrd v x := by
  rw [inv_eq_one_div, vOrd_div v one_ne_zero hx, vOrd_one, zero_sub]

private lemma vOrd_pow (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) (n : ℕ) :
    vOrd v (x ^ n) = (n : ℤ) * vOrd v x := by
  induction n with
  | zero => simp [vOrd_one]
  | succ n ih =>
    rw [pow_succ, vOrd_mul v (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private lemma vOrd_natCast_nonneg (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    0 ≤ vOrd v (n : F) := by
  by_cases hn : (n : F) = 0
  · rw [hn, vOrd_zero]
  · have hdiv : DivAt v (n : F) 0 := by
      unfold DivAt
      have hcast : (n : F) = algebraMap (𝓞 F) F (n : 𝓞 F) := by simp
      rw [hcast, HeightOneSpectrum.valuation_of_algebraMap]
      simpa [WithZero.exp] using v.intValuation_le_one (n : 𝓞 F)
    simpa using (divAt_iff_le_vOrd v hn 0).mp hdiv

private lemma vOrd_two_nonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ vOrd v (2 : F) := by
  simpa using vOrd_natCast_nonneg v 2

private lemma vOrd_three_nonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ vOrd v (3 : F) := by
  simpa using vOrd_natCast_nonneg v 3

private lemma min_vOrd_le_add (v : HeightOneSpectrum (𝓞 F)) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (vOrd v x) (vOrd v y) ≤ vOrd v (x + y) := by
  have hle : v.valuation F (x + y) ≤ max (v.valuation F x) (v.valuation F y) :=
    Valuation.map_add_le_max' (v.valuation F) x y
  rw [valuation_eq_exp_neg_vOrd v hxy, valuation_eq_exp_neg_vOrd v hx,
    valuation_eq_exp_neg_vOrd v hy] at hle
  rcases le_max_iff.mp hle with h1 | h2
  · rw [WithZero.exp_le_exp] at h1
    exact (min_le_left _ _).trans (by omega)
  · rw [WithZero.exp_le_exp] at h2
    exact (min_le_right _ _).trans (by omega)

private lemma min_vOrd_le_sub (v : HeightOneSpectrum (𝓞 F)) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x - y ≠ 0) :
    min (vOrd v x) (vOrd v y) ≤ vOrd v (x - y) := by
  rw [sub_eq_add_neg] at hxy ⊢
  simpa [vOrd_neg] using min_vOrd_le_add v hx (neg_ne_zero.mpr hy) hxy

private lemma valuation_eq_one_iff_vOrd_eq_zero (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    v.valuation F x = 1 ↔ vOrd v x = 0 := by
  rw [valuation_eq_exp_neg_vOrd v hx]
  change WithZero.exp (-vOrd v x) = WithZero.exp 0 ↔ vOrd v x = 0
  rw [WithZero.exp_injective.eq_iff]
  omega

private lemma finitePlace_apply_eq_zpow (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    (FinitePlace.equivHeightOneSpectrum.symm v) x =
      ((Ideal.absNorm v.asIdeal : ℝ) ^ (-vOrd v x)) := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding',
    valuation_eq_exp_neg_vOrd v hx]
  have hne : WithZero.exp (-vOrd v x) ≠ 0 := WithZero.coe_ne_zero
  rw [WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v) hne]
  simp only [WithZero.log_exp, NNReal.coe_zpow, NNReal.coe_natCast]

private lemma posLog_finitePlace_eq (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    Real.posLog ((FinitePlace.equivHeightOneSpectrum.symm v) x) =
      max 0 ((-vOrd v x : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [finitePlace_apply_eq_zpow v hx, Real.posLog_apply]
  have habs_gt1 : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hlog_pos : 0 < Real.log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_pos habs_gt1
  rw [Real.log_zpow]
  by_cases h : (0 : ℝ) ≤ ((-vOrd v x : ℤ) : ℝ)
  · rw [max_eq_right h, max_eq_right (mul_nonneg h hlog_pos.le)]
  · push Not at h
    rw [max_eq_left h.le, zero_mul, max_eq_left (mul_nonpos_of_nonpos_of_nonneg h.le hlog_pos.le)]

private lemma sum_infinitePlace_eq_sum_embeddings (x : F) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w x) =
      ∑ σ : F →+* ℂ, Real.log (max 1 ‖σ x‖) := by
  have h1 : ∀ σ : F →+* ℂ, Real.log (max 1 ‖σ x‖) = Real.posLog ((InfinitePlace.mk σ) x) := by
    intro σ
    rw [InfinitePlace.apply, Real.posLog_apply, max_comm]
    by_cases h : ‖σ x‖ ≤ 1
    · rw [max_eq_right h, Real.log_one]
      by_cases h0 : ‖σ x‖ = 0
      · simp [h0]
      · have hpos : 0 < ‖σ x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        exact (max_eq_left (Real.log_nonpos hpos.le h)).symm
    · push Not at h
      rw [max_eq_left h.le]
      exact (max_eq_right (Real.log_nonneg h.le)).symm
  simp_rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := InfinitePlace.mk) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]]
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : ({σ ∈ (Finset.univ : Finset (F →+* ℂ)) | InfinitePlace.mk σ = w}).card = w.mult := by
    simpa using InfinitePlace.card_filter_mk_eq w
  exact_mod_cast hcard.symm

private lemma logHeight₁_eq_embeddings_add_vOrd {x : F} (hx : x ≠ 0) :
    Height.logHeight₁ x =
      (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ x‖)) +
        ∑ᶠ v : HeightOneSpectrum (𝓞 F),
          max 0 ((-vOrd v x : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [NumberField.logHeight₁_eq, sum_infinitePlace_eq_sum_embeddings]
  congr 1
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  exact finsum_congr fun v => posLog_finitePlace_eq v hx

private lemma finite_support_vOrd_ne_zero {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | vOrd v x ≠ 0}.Finite := by
  have hfin : (Function.mulSupport fun v : FinitePlace F => v x).Finite :=
    FinitePlace.hasFiniteMulSupport hx
  have hpre : ((FinitePlace.equivHeightOneSpectrum.symm) ⁻¹'
      (Function.mulSupport fun v : FinitePlace F => v x)).Finite :=
    hfin.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  refine hpre.subset fun v hv => ?_
  simp only [Set.mem_preimage, Function.mem_mulSupport]
  rw [finitePlace_apply_eq_zpow v hx]
  intro heq
  have habs_gt1 : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hlog := congrArg Real.log heq
  rw [Real.log_zpow, Real.log_one] at hlog
  have h0 : ((-vOrd v x : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp hlog).resolve_right (Real.log_pos habs_gt1).ne'
  have hv0 : vOrd v x = 0 := by
    exact neg_eq_zero.mp (by exact_mod_cast h0 : (-vOrd v x : ℤ) = 0)
  exact hv hv0

private lemma finsum_vOrd_natCast_mul_log {n : ℕ} (hn : 0 < n) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (vOrd v (n : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F =
      Real.log (n : ℝ) := by
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : Height.logHeight₁ (n : F) = (Module.finrank ℚ F : ℝ) * Real.log (n : ℝ) := by
    rw [logHeight₁_eq_embeddings_add_vOrd hnF]
    have hfin0 : (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        max 0 ((-vOrd v (n : F) : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero
      intro v
      have hnn : 0 ≤ vOrd v (n : F) := vOrd_natCast_nonneg v n
      have hneg : ((-vOrd v (n : F) : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast Int.neg_nonpos_of_nonneg hnn
      rw [max_eq_left hneg, zero_mul]
    rw [hfin0, add_zero]
    have harch : ∀ σ : F →+* ℂ, Real.log (max 1 ‖σ (n : F)‖) = Real.log (n : ℝ) := by
      intro σ
      rw [map_natCast, Complex.norm_natCast, max_eq_right (by exact_mod_cast hn)]
    simp_rw [harch]
    rw [Finset.sum_const, Finset.card_univ, Embeddings.card F ℂ, nsmul_eq_mul]
  have h2 : Height.logHeight₁ ((n : F)⁻¹) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (vOrd v (n : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [logHeight₁_eq_embeddings_add_vOrd (inv_ne_zero hnF)]
    have harch0 : ∑ σ : F →+* ℂ, Real.log (max 1 ‖σ ((n : F)⁻¹)‖) = 0 := by
      apply Finset.sum_eq_zero
      intro σ _
      rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
      have hle1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
      rw [max_eq_left hle1, Real.log_one]
    rw [harch0, zero_add]
    refine finsum_congr fun v => ?_
    rw [vOrd_inv v hnF, neg_neg]
    have hnn : (0 : ℝ) ≤ (vOrd v (n : F) : ℝ) := by exact_mod_cast vOrd_natCast_nonneg v n
    rw [max_eq_right hnn]
  have hinv : Height.logHeight₁ ((n : F)⁻¹) = Height.logHeight₁ (n : F) := Height.logHeight₁_inv (n : F)
  rw [← h2, hinv, h1]
  have hd_ne : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  field_simp

private lemma absoluteLogHeight_sub_one_le (x : F) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight (x - 1) ≤
      AbcInequalityFields.AbcStatement.absoluteLogHeight x + Real.log 2 := by
  unfold AbcInequalityFields.AbcStatement.absoluteLogHeight
  have hadd := Height.logHeight₁_add_le x (-1 : F)
  rw [NumberField.totalWeight_eq_finrank, Height.logHeight₁_neg, Height.logHeight₁_one, add_zero] at hadd
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [sub_eq_add_neg]
  have hdiv := div_le_div_of_nonneg_right hadd hd_pos.le
  rw [add_div, mul_div_cancel_left₀ _ hd_pos.ne'] at hdiv
  linarith

private lemma absoluteLogHeight_inv (x : F) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight x⁻¹ =
      AbcInequalityFields.AbcStatement.absoluteLogHeight x := by
  unfold AbcInequalityFields.AbcStatement.absoluteLogHeight
  rw [Height.logHeight₁_inv]

end LocalOrders

section MinimalModels

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private lemma c₄_cube_sub_c₆_sq (W : WeierstrassCurve F) :
    W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma exists_integral_model (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    ∃ W', IsModelAt v W W' := by
  obtain ⟨ϖ, hϖ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F v
  have hϖ_ne : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hϖ
    exact WithZero.zero_ne_coe hϖ
  have hϖ_ord : vOrd v ϖ = 1 := vOrd_eq_of_valuation_eq v hϖ
  let m : ℕ :=
    (-vOrd v W.a₁).toNat + (-vOrd v W.a₂).toNat + (-vOrd v W.a₃).toNat +
      (-vOrd v W.a₄).toNat + (-vOrd v W.a₆).toNat
  let u : Fˣ := Units.mk0 (ϖ ^ m)⁻¹ (inv_ne_zero (pow_ne_zero m hϖ_ne))
  let C : WeierstrassCurve.VariableChange F := ⟨u, 0, 0, 0⟩
  refine ⟨C • W, ⟨C, rfl⟩, ?_⟩
  have hu : ((C.u⁻¹ : Fˣ) : F) = ϖ ^ m := by simp [C, u]
  have hdiv : ∀ (k : ℕ) (a : F), 1 ≤ k → (-vOrd v a).toNat ≤ m →
      DivAt v (((C.u⁻¹ : Fˣ) : F) ^ k * a) 0 := by
    intro k a hk hm
    by_cases ha : a = 0
    · simpa [ha] using divAt_zero v 0
    · rw [divAt_iff_le_vOrd v (mul_ne_zero (pow_ne_zero k (by rw [hu]; exact pow_ne_zero m hϖ_ne)) ha) 0]
      rw [vOrd_mul v (pow_ne_zero k (by rw [hu]; exact pow_ne_zero m hϖ_ne)) ha,
        hu, vOrd_pow v (pow_ne_zero m hϖ_ne) k, vOrd_pow v hϖ_ne m, hϖ_ord]
      have : (k : ℤ) * ((m : ℤ) * 1) ≥ (m : ℤ) := by nlinarith
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [WeierstrassCurve.variableChange_a₁]; simpa [C] using hdiv 1 W.a₁ (by omega) (by omega)
  · rw [WeierstrassCurve.variableChange_a₂]; simpa [C] using hdiv 2 W.a₂ (by omega) (by omega)
  · rw [WeierstrassCurve.variableChange_a₃]; simpa [C] using hdiv 3 W.a₃ (by omega) (by omega)
  · rw [WeierstrassCurve.variableChange_a₄]; simpa [C] using hdiv 4 W.a₄ (by omega) (by omega)
  · rw [WeierstrassCurve.variableChange_a₆]; simpa [C] using hdiv 6 W.a₆ (by omega) (by omega)

private lemma integralAt_implies_b_c_Δ_nonneg (v : HeightOneSpectrum (𝓞 F))
    {W : WeierstrassCurve F} (hW : IntegralAt v W) :
    0 ≤ vOrd v W.c₄ ∧ 0 ≤ vOrd v W.c₆ ∧ 0 ≤ vOrd v W.Δ := by
  have hv_le : ∀ x : F, DivAt v x 0 → v.valuation F x ≤ 1 := by
    intro x hx
    simpa [DivAt, WithZero.exp] using hx
  let O : Subring F := (v.valuation F).valuationSubring.toSubring
  have h1 : W.a₁ ∈ O := hv_le _ hW.1
  have h2 : W.a₂ ∈ O := hv_le _ hW.2.1
  have h3 : W.a₃ ∈ O := hv_le _ hW.2.2.1
  have h4 : W.a₄ ∈ O := hv_le _ hW.2.2.2.1
  have h6 : W.a₆ ∈ O := hv_le _ hW.2.2.2.2
  have hb₂ : W.b₂ ∈ O := by
    unfold WeierstrassCurve.b₂
    exact O.add_mem (O.pow_mem h1 2) (O.mul_mem (natCast_mem O 4) h2)
  have hb₄ : W.b₄ ∈ O := by
    unfold WeierstrassCurve.b₄
    exact O.add_mem (O.mul_mem (natCast_mem O 2) h4) (O.mul_mem h1 h3)
  have hb₆ : W.b₆ ∈ O := by
    unfold WeierstrassCurve.b₆
    exact O.add_mem (O.pow_mem h3 2) (O.mul_mem (natCast_mem O 4) h6)
  have hb₈ : W.b₈ ∈ O := by
    unfold WeierstrassCurve.b₈
    exact O.sub_mem
      (O.add_mem
        (O.sub_mem
          (O.add_mem
            (O.mul_mem (O.pow_mem h1 2) h6)
            (O.mul_mem (O.mul_mem (natCast_mem O 4) h2) h6))
          (O.mul_mem (O.mul_mem h1 h3) h4))
        (O.mul_mem h2 (O.pow_mem h3 2)))
      (O.pow_mem h4 2)
  have hc₄ : W.c₄ ∈ O := by
    unfold WeierstrassCurve.c₄
    exact O.sub_mem (O.pow_mem hb₂ 2) (O.mul_mem (natCast_mem O 24) hb₄)
  have hc₆ : W.c₆ ∈ O := by
    unfold WeierstrassCurve.c₆
    exact O.sub_mem
      (O.add_mem (O.neg_mem (O.pow_mem hb₂ 3))
        (O.mul_mem (O.mul_mem (natCast_mem O 36) hb₂) hb₄))
      (O.mul_mem (natCast_mem O 216) hb₆)
  have hΔ : W.Δ ∈ O := by
    unfold WeierstrassCurve.Δ
    exact O.add_mem
      (O.sub_mem
        (O.sub_mem
          (O.mul_mem (O.neg_mem (O.pow_mem hb₂ 2)) hb₈)
          (O.mul_mem (natCast_mem O 8) (O.pow_mem hb₄ 3)))
        (O.mul_mem (natCast_mem O 27) (O.pow_mem hb₆ 2)))
      (O.mul_mem (O.mul_mem (O.mul_mem (natCast_mem O 9) hb₂) hb₄) hb₆)
  have mem_to_nonneg : ∀ x : F, x ∈ O → 0 ≤ vOrd v x := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, vOrd_zero]
    · have hdiv : DivAt v x 0 := by
        unfold DivAt
        change v.valuation F x ≤ WithZero.exp 0
        exact hx
      simpa using (divAt_iff_le_vOrd v hx0 0).mp hdiv
  exact ⟨mem_to_nonneg _ hc₄, mem_to_nonneg _ hc₆, mem_to_nonneg _ hΔ⟩

private lemma exists_minimal_model (v : HeightOneSpectrum (𝓞 F)) {W : WeierstrassCurve F}
    (hΔ : W.Δ ≠ 0) :
    ∃ W', IsModelAt v W W' ∧ vOrd v W'.Δ = (minDiscOrd v W : ℤ) := by
  have hne : {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}.Nonempty := by
    obtain ⟨W', hW'⟩ := exists_integral_model v W
    obtain ⟨⟨C, rfl⟩, hint⟩ := hW'
    have hΔ' : (C • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero 12 C.u⁻¹.ne_zero) hΔ
    have hnn := (integralAt_implies_b_c_Δ_nonneg v hint).2.2
    refine ⟨(vOrd v (C • W).Δ).toNat, C • W, ⟨⟨C, rfl⟩, hint⟩, ?_⟩
    rw [divAt_iff_le_vOrd v hΔ']
    omega
  have hmem := Nat.sInf_mem hne
  rcases hmem with ⟨W', hW', hnot⟩
  have hΔ' : W'.Δ ≠ 0 := by
    rcases hW'.1 with ⟨C, rfl⟩
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 C.u⁻¹.ne_zero) hΔ
  have hle_ord : (minDiscOrd v W : ℤ) ≤ vOrd v W'.Δ := by
    have hnn := (integralAt_implies_b_c_Δ_nonneg v hW'.2).2.2
    have hmem_ord : (vOrd v W'.Δ).toNat ∈
        {n : ℕ | ∃ W'', IsModelAt v W W'' ∧ ¬ DivAt v W''.Δ (n + 1)} := by
      refine ⟨W', hW', ?_⟩
      rw [divAt_iff_le_vOrd v hΔ']
      omega
    have hinf : minDiscOrd v W ≤ (vOrd v W'.Δ).toNat := Nat.sInf_le hmem_ord
    omega
  rw [divAt_iff_le_vOrd v hΔ'] at hnot
  have hnot' : ¬ ((minDiscOrd v W : ℕ) + 1 : ℤ) ≤ vOrd v W'.Δ := by
    simpa [minDiscOrd] using hnot
  exact ⟨W', hW', by omega⟩

private lemma minDiscOrd_le_vOrd_of_isModelAt (v : HeightOneSpectrum (𝓞 F))
    {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW' : IsModelAt v W W') :
    (minDiscOrd v W : ℤ) ≤ vOrd v W'.Δ := by
  have hΔ' : W'.Δ ≠ 0 := by
    rcases hW'.1 with ⟨C, rfl⟩
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 C.u⁻¹.ne_zero) hΔ
  have hnn := (integralAt_implies_b_c_Δ_nonneg v hW'.2).2.2
  have hmem : (vOrd v W'.Δ).toNat ∈ {n : ℕ | ∃ W'', IsModelAt v W W'' ∧ ¬ DivAt v W''.Δ (n + 1)} := by
    refine ⟨W', hW', ?_⟩
    rw [divAt_iff_le_vOrd v hΔ']
    omega
  have hinf : minDiscOrd v W ≤ (vOrd v W'.Δ).toNat := Nat.sInf_le hmem
  omega

private lemma short_weierstrass_model (W : WeierstrassCurve F) :
    ∃ C : WeierstrassCurve.VariableChange F,
      (C • W).a₁ = 0 ∧ (C • W).a₂ = 0 ∧ (C • W).a₃ = 0 ∧
      (C • W).a₄ = -27 * W.c₄ ∧ (C • W).a₆ = -54 * W.c₆ ∧
      (C • W).Δ = 6 ^ 12 * W.Δ := by
  have h6 : (6 : F) ≠ 0 := by norm_num
  let u : Fˣ := Units.mk0 (6 : F)⁻¹ (inv_ne_zero h6)
  let s : F := -W.a₁ / 2
  let r : F := -W.b₂ / 12
  let t : F := -(W.a₃ + r * W.a₁) / 2
  let C : WeierstrassCurve.VariableChange F := ⟨u, r, s, t⟩
  refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [WeierstrassCurve.variableChange_a₁]
    simp only [C, u, s, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
    ring
  · rw [WeierstrassCurve.variableChange_a₂]
    simp only [C, u, r, s, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, WeierstrassCurve.b₂]
    ring
  · rw [WeierstrassCurve.variableChange_a₃]
    simp only [C, u, r, t, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
    ring
  · rw [WeierstrassCurve.variableChange_a₄]
    simp only [C, u, r, s, t, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv,
      WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  · rw [WeierstrassCurve.variableChange_a₆]
    simp only [C, u, r, t, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv,
      WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  · rw [WeierstrassCurve.variableChange_Δ]
    simp only [C, u, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]

/-- Minimality bound at any finite place `v` via the short Weierstrass model. -/
private lemma minimal_short_bound (v : HeightOneSpectrum (𝓞 F))
    {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW' : IsModelAt v W W')
    (hmin : vOrd v W'.Δ = (minDiscOrd v W : ℤ))
    {k : ℕ}
    (hk4 : W'.c₄ = 0 ∨ (4 * k : ℤ) ≤ 3 * vOrd v (3 : F) + vOrd v W'.c₄)
    (hk6 : W'.c₆ = 0 ∨ (6 * k : ℤ) ≤ vOrd v (2 : F) + 3 * vOrd v (3 : F) + vOrd v W'.c₆) :
    (k : ℤ) ≤ vOrd v (2 : F) + vOrd v (3 : F) := by
  obtain ⟨ϖ, hϖ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F v
  have hϖ_ne : ϖ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  have hϖ_ord : vOrd v ϖ = 1 := vOrd_eq_of_valuation_eq v hϖ
  obtain ⟨C₁, ha₁, ha₂, ha₃, ha₄, ha₆, hΔ₁⟩ := short_weierstrass_model W'
  let u : Fˣ := Units.mk0 (ϖ ^ k) (pow_ne_zero k hϖ_ne)
  let C₂ : WeierstrassCurve.VariableChange F := ⟨u, 0, 0, 0⟩
  let W₂ := C₂ • (C₁ • W')
  have hmodel : IsModelAt v W W₂ := by
    refine ⟨?_, ?_⟩
    · rcases hW'.1 with ⟨C₀, rfl⟩
      exact ⟨C₂ * (C₁ * C₀), by simp [W₂, mul_smul]⟩
    · have hu : ((C₂.u⁻¹ : Fˣ) : F) = (ϖ ^ k)⁻¹ := by simp [C₂, u]
      have h2ne : (2 : F) ≠ 0 := by norm_num
      have h3ne : (3 : F) ≠ 0 := by norm_num
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [WeierstrassCurve.variableChange_a₁]; simp [C₂, ha₁, divAt_zero]
      · rw [WeierstrassCurve.variableChange_a₂]; simp [C₂, ha₂, ha₁, divAt_zero]
      · rw [WeierstrassCurve.variableChange_a₃]; simp [C₂, ha₃, ha₁, divAt_zero]
      · rw [WeierstrassCurve.variableChange_a₄]
        simp only [C₂, ha₁, ha₂, ha₃, ha₄, mul_zero, sub_zero, add_zero,
          zero_pow (by norm_num : 2 ≠ 0), hu]
        by_cases hc4_0 : W'.c₄ = 0
        · simp [hc4_0, divAt_zero]
        · have hc4 : (4 * k : ℤ) ≤ 3 * vOrd v (3 : F) + vOrd v W'.c₄ := hk4.resolve_left hc4_0
          have hne : (ϖ ^ k)⁻¹ ^ 4 * (-27 * W'.c₄) ≠ 0 := by
            have : (-27 : F) ≠ 0 := by norm_num
            exact mul_ne_zero (pow_ne_zero 4 (inv_ne_zero (pow_ne_zero k hϖ_ne)))
              (mul_ne_zero this hc4_0)
          rw [divAt_iff_le_vOrd v hne 0]
          rw [vOrd_mul v (pow_ne_zero 4 (inv_ne_zero (pow_ne_zero k hϖ_ne)))
              (mul_ne_zero (by norm_num : (-27 : F) ≠ 0) hc4_0),
            vOrd_pow v (inv_ne_zero (pow_ne_zero k hϖ_ne)) 4,
            vOrd_inv v (pow_ne_zero k hϖ_ne), vOrd_pow v hϖ_ne k, hϖ_ord,
            show (-27 : F) * W'.c₄ = -((3 : F) ^ 3 * W'.c₄) by ring, vOrd_neg,
            vOrd_mul v (pow_ne_zero 3 h3ne) hc4_0, vOrd_pow v h3ne 3]
          push_cast
          omega
      · rw [WeierstrassCurve.variableChange_a₆]
        simp only [C₂, ha₁, ha₂, ha₃, ha₄, ha₆, mul_zero, zero_mul, sub_zero, add_zero,
          zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), hu]
        by_cases hc6_0 : W'.c₆ = 0
        · simp [hc6_0, divAt_zero]
        · have hc6 : (6 * k : ℤ) ≤ vOrd v (2 : F) + 3 * vOrd v (3 : F) + vOrd v W'.c₆ :=
            hk6.resolve_left hc6_0
          have hne : (ϖ ^ k)⁻¹ ^ 6 * (-54 * W'.c₆) ≠ 0 := by
            have : (-54 : F) ≠ 0 := by norm_num
            exact mul_ne_zero (pow_ne_zero 6 (inv_ne_zero (pow_ne_zero k hϖ_ne)))
              (mul_ne_zero this hc6_0)
          rw [divAt_iff_le_vOrd v hne 0]
          rw [vOrd_mul v (pow_ne_zero 6 (inv_ne_zero (pow_ne_zero k hϖ_ne)))
              (mul_ne_zero (by norm_num : (-54 : F) ≠ 0) hc6_0),
            vOrd_pow v (inv_ne_zero (pow_ne_zero k hϖ_ne)) 6,
            vOrd_inv v (pow_ne_zero k hϖ_ne), vOrd_pow v hϖ_ne k, hϖ_ord,
            show (-54 : F) * W'.c₆ = -(((2 : F) * (3 : F) ^ 3) * W'.c₆) by ring, vOrd_neg,
            vOrd_mul v (mul_ne_zero h2ne (pow_ne_zero 3 h3ne)) hc6_0,
            vOrd_mul v h2ne (pow_ne_zero 3 h3ne), vOrd_pow v h3ne 3]
          push_cast
          omega
  have hle := minDiscOrd_le_vOrd_of_isModelAt v hΔ hmodel
  have hΔ' : W'.Δ ≠ 0 := by
    rcases hW'.1 with ⟨C₀, rfl⟩
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 C₀.u⁻¹.ne_zero) hΔ
  have h6eq : (6 : F) = (2 : F) * (3 : F) := by norm_num
  have hord2 : vOrd v W₂.Δ = -12 * (k : ℤ) + 12 * (vOrd v (2 : F) + vOrd v (3 : F)) + vOrd v W'.Δ := by
    simp only [W₂, WeierstrassCurve.variableChange_Δ, C₂, u, Units.val_inv_eq_inv_val,
      Units.val_mk0, hΔ₁]
    have h6ne : (6 : F) ≠ 0 := by norm_num
    rw [vOrd_mul v (pow_ne_zero 12 (inv_ne_zero (pow_ne_zero k hϖ_ne)))
        (mul_ne_zero (pow_ne_zero 12 h6ne) hΔ'),
      vOrd_pow v (inv_ne_zero (pow_ne_zero k hϖ_ne)) 12,
      vOrd_inv v (pow_ne_zero k hϖ_ne), vOrd_pow v hϖ_ne k, hϖ_ord,
      vOrd_mul v (pow_ne_zero 12 h6ne) hΔ', vOrd_pow v h6ne 12,
      h6eq, vOrd_mul v (by norm_num : (2 : F) ≠ 0) (by norm_num : (3 : F) ≠ 0)]
    ring
  rw [hord2, hmin] at hle
  omega

private lemma condExp_of_minimal (v : HeightOneSpectrum (𝓞 F))
    {W W' : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW' : IsModelAt v W W')
    (hmin : vOrd v W'.Δ = (minDiscOrd v W : ℤ)) :
    (minDiscOrd v W = 0 → condExp v W = 0) ∧
    (0 < minDiscOrd v W → W'.c₄ ≠ 0 → vOrd v W'.c₄ = 0 → condExp v W = 1) ∧
    (0 < minDiscOrd v W → (W'.c₄ = 0 ∨ 0 < vOrd v W'.c₄) → condExp v W = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    unfold condExp
    simp [h0]
  · intro hpos hc4 hord0
    have hex : ∃ W'', IsModelAt v W W'' ∧ ¬ DivAt v W''.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W''.c₄ 1 := by
      refine ⟨W', hW', ?_, ?_⟩
      · have hΔ' : W'.Δ ≠ 0 := by
          rcases hW'.1 with ⟨C, rfl⟩
          rw [WeierstrassCurve.variableChange_Δ]
          exact mul_ne_zero (pow_ne_zero 12 C.u⁻¹.ne_zero) hΔ
        rw [divAt_iff_le_vOrd v hΔ']
        omega
      · rw [divAt_iff_le_vOrd v hc4]
        omega
    unfold condExp
    simp [hpos.ne', hex]
  · intro hpos hc4
    have hnex : ¬ ∃ W'', IsModelAt v W W'' ∧ ¬ DivAt v W''.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W''.c₄ 1 := by
      rintro ⟨W'', hW'', hnotΔ, hnotc4⟩
      rcases hW'.1 with ⟨C₁, rfl⟩
      rcases hW''.1 with ⟨C₂, rfl⟩
      have hΔ1 : (C₁ • W).Δ ≠ 0 := by
        rw [WeierstrassCurve.variableChange_Δ]
        exact mul_ne_zero (pow_ne_zero 12 C₁.u⁻¹.ne_zero) hΔ
      have hΔ2 : (C₂ • W).Δ ≠ 0 := by
        rw [WeierstrassCurve.variableChange_Δ]
        exact mul_ne_zero (pow_ne_zero 12 C₂.u⁻¹.ne_zero) hΔ
      have hmin2_le : (minDiscOrd v W : ℤ) ≤ vOrd v (C₂ • W).Δ :=
        minDiscOrd_le_vOrd_of_isModelAt v hΔ hW''
      rw [divAt_iff_le_vOrd v hΔ2] at hnotΔ
      have hmin2 : vOrd v (C₂ • W).Δ = (minDiscOrd v W : ℤ) := by omega
      have hu_eq : vOrd v ((C₂.u⁻¹ : Fˣ) : F) = vOrd v ((C₁.u⁻¹ : Fˣ) : F) := by
        have h1 : vOrd v (C₁ • W).Δ = 12 * vOrd v ((C₁.u⁻¹ : Fˣ) : F) + vOrd v W.Δ := by
          rw [WeierstrassCurve.variableChange_Δ, vOrd_mul v (pow_ne_zero 12 C₁.u⁻¹.ne_zero) hΔ,
            vOrd_pow v C₁.u⁻¹.ne_zero 12]
          rfl
        have h2 : vOrd v (C₂ • W).Δ = 12 * vOrd v ((C₂.u⁻¹ : Fˣ) : F) + vOrd v W.Δ := by
          rw [WeierstrassCurve.variableChange_Δ, vOrd_mul v (pow_ne_zero 12 C₂.u⁻¹.ne_zero) hΔ,
            vOrd_pow v C₂.u⁻¹.ne_zero 12]
          rfl
        omega
      rcases hc4 with hc4_0 | hc4_pos
      · have hW_c4 : W.c₄ = 0 := by
          rw [WeierstrassCurve.variableChange_c₄] at hc4_0
          exact (mul_eq_zero.mp hc4_0).resolve_left (pow_ne_zero 4 C₁.u⁻¹.ne_zero)
        have h2_c4 : (C₂ • W).c₄ = 0 := by
          rw [WeierstrassCurve.variableChange_c₄, hW_c4, mul_zero]
        exact hnotc4 (by rw [h2_c4]; exact divAt_zero v 1)
      · have hW_c4 : W.c₄ ≠ 0 := by
          intro h0
          have h10 : (C₁ • W).c₄ = 0 := by rw [WeierstrassCurve.variableChange_c₄, h0, mul_zero]
          rw [h10, vOrd_zero] at hc4_pos
          omega
        have h2_c4 : (C₂ • W).c₄ ≠ 0 := by
          rw [WeierstrassCurve.variableChange_c₄]
          exact mul_ne_zero (pow_ne_zero 4 C₂.u⁻¹.ne_zero) hW_c4
        have hc4_eq : vOrd v (C₂ • W).c₄ = vOrd v (C₁ • W).c₄ := by
          rw [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_c₄,
            vOrd_mul v (pow_ne_zero 4 C₂.u⁻¹.ne_zero) hW_c4,
            vOrd_mul v (pow_ne_zero 4 C₁.u⁻¹.ne_zero) hW_c4,
            vOrd_pow v C₂.u⁻¹.ne_zero 4, vOrd_pow v C₁.u⁻¹.ne_zero 4, hu_eq]
        rw [divAt_iff_le_vOrd v h2_c4, hc4_eq] at hnotc4
        omega
    unfold condExp
    simp [hpos.ne', hnex]

private lemma finite_support_minDiscOrd {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | minDiscOrd v W ≠ 0}.Finite := by
  have hfin_set : ∀ z : F, {v : HeightOneSpectrum (𝓞 F) | vOrd v z ≠ 0}.Finite := by
    intro z
    by_cases hz : z = 0
    · simp [hz, vOrd_zero]
    · exact finite_support_vOrd_ne_zero hz
  have hU :
      ({v | vOrd v W.a₁ ≠ 0} ∪ {v | vOrd v W.a₂ ≠ 0} ∪ {v | vOrd v W.a₃ ≠ 0} ∪
       {v | vOrd v W.a₄ ≠ 0} ∪ {v | vOrd v W.a₆ ≠ 0} ∪ {v | vOrd v W.Δ ≠ 0}).Finite :=
    (((((hfin_set W.a₁).union (hfin_set W.a₂)).union (hfin_set W.a₃)).union
      (hfin_set W.a₄)).union (hfin_set W.a₆)).union (hfin_set W.Δ)
  refine hU.subset fun v hv => ?_
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩, hΔ0⟩ := hnot
  have hdiv0 : ∀ z : F, vOrd v z = 0 → DivAt v z 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0]; exact divAt_zero v 0
    · rw [divAt_iff_le_vOrd v hz0 0]; omega
  have hmod : IsModelAt v W W :=
    ⟨⟨1, by simp⟩, hdiv0 _ h1, hdiv0 _ h2, hdiv0 _ h3, hdiv0 _ h4, hdiv0 _ h6⟩
  have hle := minDiscOrd_le_vOrd_of_isModelAt v hΔ hmod
  rw [hΔ0] at hle
  exact hv (by omega)

end MinimalModels

section AbcToSzpiroProof

variable {F : Type} [Field F] [NumberField F]

private lemma log_two_lt : Real.log 2 < 0.7 := by
  have h := Real.log_two_lt_d9
  linarith

private lemma log_three_le_two_mul_log_two : Real.log 3 ≤ 2 * Real.log 2 := by
  have h : Real.log (3 : ℝ) ≤ Real.log ((2 : ℝ) ^ 2) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rwa [Real.log_pow, Nat.cast_ofNat] at h

private lemma szpiro_const_bound {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 41) :
    ((1 + ε) * (25 * Real.log 2 + 19 * Real.log 3) +
      6 * ε * (6 * Real.log 2 + 3 * Real.log 3)) / (1 - 5 * ε) +
      (6 * Real.log 2 + 3 * Real.log 3) ≤ 72 := by
  have hden_pos : 0 < 1 - 5 * ε := by linarith
  have hlog2 := log_two_lt
  have hlog3 := log_three_le_two_mul_log_two
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hA : 25 * Real.log 2 + 19 * Real.log 3 ≤ 45 := by linarith
  have hB : 6 * Real.log 2 + 3 * Real.log 3 ≤ 9 := by linarith
  have hA_nn : 0 ≤ 25 * Real.log 2 + 19 * Real.log 3 := by linarith
  have hB_nn : 0 ≤ 6 * Real.log 2 + 3 * Real.log 3 := by linarith
  have hnum : (1 + ε) * (25 * Real.log 2 + 19 * Real.log 3) +
      6 * ε * (6 * Real.log 2 + 3 * Real.log 3) +
      (1 - 5 * ε) * (6 * Real.log 2 + 3 * Real.log 3) ≤ 72 * (1 - 5 * ε) := by
    have h1 : (1 + ε) * (25 * Real.log 2 + 19 * Real.log 3) ≤ (1 + 1 / 41) * 45 := by nlinarith
    have h2 : (1 + ε) * (6 * Real.log 2 + 3 * Real.log 3) ≤ (1 + 1 / 41) * 9 := by nlinarith
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum hden_pos.le
  rw [mul_div_cancel_right₀ _ hden_pos.ne'] at hdiv
  have heq :
      ((1 + ε) * (25 * Real.log 2 + 19 * Real.log 3) +
        6 * ε * (6 * Real.log 2 + 3 * Real.log 3) +
        (1 - 5 * ε) * (6 * Real.log 2 + 3 * Real.log 3)) / (1 - 5 * ε) =
      ((1 + ε) * (25 * Real.log 2 + 19 * Real.log 3) +
        6 * ε * (6 * Real.log 2 + 3 * Real.log 3)) / (1 - 5 * ε) +
        (6 * Real.log 2 + 3 * Real.log 3) := by
    rw [add_div, mul_div_cancel_left₀ _ hden_pos.ne']
  linarith

/-- Pure integer arithmetic core of the local ABC-to-Szpiro inequality at places `v ∤ 6`. -/
private lemma local_abc_szpiro_int_coprime6 {a b δ cond : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hult1 : min (3 * a) (2 * b) ≤ δ)
    (hult2 : min (2 * b) δ ≤ 3 * a)
    (hult3 : min (3 * a) δ ≤ 2 * b)
    (hshort : a ≤ 3 ∨ b ≤ 5)
    (hcond0 : δ = 0 → cond = 0)
    (hcond1 : 0 < δ → a = 0 → cond = 1)
    (hcond2 : 0 < δ → 0 < a → cond = 2) :
    δ - max 0 (δ - 3 * a) + 6 * (if 3 * a - δ ≠ 0 ∨ 2 * b - δ ≠ 0 then 1 else 0) ≤
      6 * cond + 2 * max 0 (3 * a - δ) + 3 * max 0 (2 * b - δ) := by
  by_cases hδ0 : δ = 0
  · have hc : cond = 0 := hcond0 hδ0
    subst hδ0; subst hc
    split_ifs <;> omega
  · have hδpos : 0 < δ := by omega
    by_cases ha0 : a = 0
    · have hc : cond = 1 := hcond1 hδpos ha0
      subst ha0; subst hc
      split_ifs <;> omega
    · have hapos : 0 < a := by omega
      have hc : cond = 2 := hcond2 hδpos hapos
      subst hc
      rcases le_or_gt (3 * a) (2 * b) with h1 | h1 <;>
        rcases le_or_gt (3 * a) δ with h2 | h2
      · -- 3a ≤ 2b and 3a ≤ δ: so 3a = min(3a, 2b) ≤ δ and 3a ≤ 2b
        by_cases h3 : 3 * a = δ
        · -- δ = 3a ≤ 2b, so δ ∈ {3, 6, 9}
          have ha3 : a ≤ 3 := by omega
          split_ifs <;> omega
        · -- 3a < δ, so 3a = 2b (hence 6 | 3a and 3a ≤ 10, so a = 2, b = 3)
          have heq : 3 * a = 2 * b := by omega
          have ha2 : a = 2 := by omega
          split_ifs <;> omega
      · -- δ < 3a ≤ 2b: impossible since min(3a, 2b) ≤ δ
        omega
      · -- 2b < 3a ≤ δ: impossible since min(2b, δ) = 2b < 3a, wait 2b ≤ δ gives δ = 2b < 3a
        -- Here 2b < 3a and 3a ≤ δ, so min(3a, δ) = 3a ≤ 2b contradicts 2b < 3a!
        omega
      · -- 2b < 3a and δ < 3a: so δ = 2b < 3a, hence 2b ≤ 10 (as a ≤ 3 or b ≤ 5)
        have heq : δ = 2 * b := by omega
        split_ifs <;> omega

/-- `GeneralisedSzpiroFieldSharpWith C` directly implies `SzpiroFieldSharpWith C`. -/
theorem szpiroFieldSharp_of_generalised {C : ℕ → ℕ → ℕ}
    (h : GeneralisedSzpiroFieldSharpWith C) :
    SzpiroFieldSharpWith C := by
  intro d m F _ _ hd W hΔ
  have hg := h d m F hd W hΔ
  have harch_nonneg :
      0 ≤ (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ (jInv W)‖)) / Module.finrank ℚ F := by
    apply div_nonneg
    · exact Finset.sum_nonneg fun σ _ => Real.log_nonneg (le_max_left 1 _)
    · exact Nat.cast_nonneg _
  have hle : logMinDisc W ≤ naiveCurveHeight W := by
    unfold naiveCurveHeight
    linarith
  exact hle.trans hg

/-- `GeneralisedSzpiroFieldSharpWith C` directly implies `JInvariantHeightFieldSharpWith C`. -/
theorem jInvariantHeightFieldSharp_of_generalised {C : ℕ → ℕ → ℕ}
    (h : GeneralisedSzpiroFieldSharpWith C) :
    JInvariantHeightFieldSharpWith C := by
  intro d m F _ _ hd W hΔ
  have hg := h d m F hd W hΔ
  suffices hj : SzpiroConjectureSharp.AbcStatement.absoluteLogHeight (jInv W) ≤ naiveCurveHeight W by
    exact hj.trans hg
  by_cases hj0 : jInv W = 0
  · have hzero : SzpiroConjectureSharp.AbcStatement.absoluteLogHeight (jInv W) = 0 := by
      simp [SzpiroConjectureSharp.AbcStatement.absoluteLogHeight, hj0, Height.logHeight₁_zero]
    rw [hzero]
    unfold naiveCurveHeight logMinDisc
    apply add_nonneg
    · apply div_nonneg _ (Nat.cast_nonneg _)
      exact finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le))
    · apply div_nonneg _ (Nat.cast_nonneg _)
      exact Finset.sum_nonneg fun σ _ => Real.log_nonneg (le_max_left 1 _)
  · unfold SzpiroConjectureSharp.AbcStatement.absoluteLogHeight naiveCurveHeight logMinDisc
    rw [logHeight₁_eq_embeddings_add_vOrd hj0, add_div, add_comm]
    apply add_le_add_left
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hfin1 : {v : HeightOneSpectrum (𝓞 F) | vOrd v (jInv W) ≠ 0}.Finite :=
      finite_support_vOrd_ne_zero hj0
    have hfin2 : {v : HeightOneSpectrum (𝓞 F) | minDiscOrd v W ≠ 0}.Finite :=
      finite_support_minDiscOrd hΔ
    let S : Finset (HeightOneSpectrum (𝓞 F)) := (hfin1.union hfin2).toFinset
    have hsum1 :
        (∑ᶠ v : HeightOneSpectrum (𝓞 F),
          max 0 ((-vOrd v (jInv W) : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
        ∑ v ∈ S, max 0 ((-vOrd v (jInv W) : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      apply finsum_eq_sum_of_support_subset
      intro v hv
      simp only [Function.mem_support] at hv
      refine (hfin1.union hfin2).mem_toFinset.mpr (Or.inl ?_)
      intro h0
      simp [h0] at hv
    have hsum2 :
        (∑ᶠ v : HeightOneSpectrum (𝓞 F),
          (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
        ∑ v ∈ S, (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      apply finsum_eq_sum_of_support_subset
      intro v hv
      simp only [Function.mem_support] at hv
      refine (hfin1.union hfin2).mem_toFinset.mpr (Or.inr ?_)
      intro h0
      simp [h0] at hv
    rw [hsum1, hsum2]
    refine Finset.sum_le_sum fun v _ => ?_
    apply mul_le_mul_of_nonneg_right _
      (Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le))
    obtain ⟨W', hW', hmin⟩ := exists_minimal_model v hΔ
    rcases hW'.1 with ⟨C₀, rfl⟩
    have hj_eq : jInv W = (C₀ • W).c₄ ^ 3 / (C₀ • W).Δ := by
      unfold jInv
      rw [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ]
      have hu : ((C₀.u⁻¹ : Fˣ) : F) ^ 12 ≠ 0 := pow_ne_zero 12 C₀.u⁻¹.ne_zero
      have hpow : (((C₀.u⁻¹ : Fˣ) : F) ^ 4 * W.c₄) ^ 3 = ((C₀.u⁻¹ : Fˣ) : F) ^ 12 * W.c₄ ^ 3 := by ring
      rw [hpow, mul_div_mul_left _ _ hu]
    have hc4_ne : (C₀ • W).c₄ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num), zero_div] at hj_eq
      exact hj0 hj_eq
    have hΔ' : (C₀ • W).Δ ≠ 0 := by
      rw [WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero 12 C₀.u⁻¹.ne_zero) hΔ
    have hc4_nn := (integralAt_implies_b_c_Δ_nonneg v hW'.2).1
    have hord_j : vOrd v (jInv W) = 3 * vOrd v (C₀ • W).c₄ - (minDiscOrd v W : ℤ) := by
      rw [hj_eq, vOrd_div v (pow_ne_zero 3 hc4_ne) hΔ', vOrd_pow v hc4_ne 3, hmin]
      rfl
    have hle_int : -vOrd v (jInv W) ≤ (minDiscOrd v W : ℤ) := by omega
    exact max_le (Nat.cast_nonneg _) (by exact_mod_cast hle_int)

/-- Core local inequality at a finite place `v` when `W.c₄ ≠ 0` and `W.c₆ ≠ 0`. -/
private lemma local_abc_szpiro_ineq (v : HeightOneSpectrum (𝓞 F))
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hc4 : W.c₄ ≠ 0) (hc6 : W.c₆ ≠ 0) :
    (minDiscOrd v W : ℝ) - max 0 ((-vOrd v (W.c₄ ^ 3 / (1728 * W.Δ)) : ℤ) : ℝ) +
      6 * ((if v.valuation F (W.c₄ ^ 3 / (1728 * W.Δ)) ≠ 1 ∨
               v.valuation F (W.c₄ ^ 3 / (1728 * W.Δ) - 1) ≠ 1 then (1 : ℕ) else 0) : ℝ) ≤
      6 * (condExp v W : ℝ) +
        2 * max 0 ((vOrd v (W.c₄ ^ 3 / (1728 * W.Δ)) : ℤ) : ℝ) +
        3 * max 0 ((vOrd v (W.c₄ ^ 3 / (1728 * W.Δ) - 1) : ℤ) : ℝ) +
        22 * (vOrd v (2 : F) : ℝ) + 19 * (vOrd v (3 : F) : ℝ) := by
  set x : F := W.c₄ ^ 3 / (1728 * W.Δ)
  set rad : ℕ := if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then 1 else 0
  obtain ⟨W', hW', hmin⟩ := exists_minimal_model v hΔ
  rcases hW'.1 with ⟨C₀, rfl⟩
  have hΔ' : (C₀ • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 C₀.u⁻¹.ne_zero) hΔ
  have hc4' : (C₀ • W).c₄ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero 4 C₀.u⁻¹.ne_zero) hc4
  have hc6' : (C₀ • W).c₆ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_c₆]
    exact mul_ne_zero (pow_ne_zero 6 C₀.u⁻¹.ne_zero) hc6
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have h1728_fac : (1728 : F) = (2 : F) ^ 6 * (3 : F) ^ 3 := by norm_num
  have hx_eq : x = (C₀ • W).c₄ ^ 3 / (1728 * (C₀ • W).Δ) := by
    dsimp only [x]
    rw [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ]
    have hu : ((C₀.u⁻¹ : Fˣ) : F) ^ 12 ≠ 0 := pow_ne_zero 12 C₀.u⁻¹.ne_zero
    have h1 : (((C₀.u⁻¹ : Fˣ) : F) ^ 4 * W.c₄) ^ 3 = ((C₀.u⁻¹ : Fˣ) : F) ^ 12 * W.c₄ ^ 3 := by ring
    have h2 : (1728 : F) * (((C₀.u⁻¹ : Fˣ) : F) ^ 12 * W.Δ) = ((C₀.u⁻¹ : Fˣ) : F) ^ 12 * (1728 * W.Δ) := by ring
    rw [h1, h2, mul_div_mul_left _ _ hu]
  have hx1_eq : x - 1 = (C₀ • W).c₆ ^ 2 / (1728 * (C₀ • W).Δ) := by
    rw [hx_eq]
    have hden : (1728 : F) * (C₀ • W).Δ ≠ 0 := mul_ne_zero h1728 hΔ'
    have hid := c₄_cube_sub_c₆_sq (C₀ • W)
    rw [div_sub_one hden]
    congr 1
    linear_combination hid
  have hx_ne : x ≠ 0 := by rw [hx_eq]; exact div_ne_zero (pow_ne_zero 3 hc4') (mul_ne_zero h1728 hΔ')
  have hx1_ne : x - 1 ≠ 0 := by rw [hx1_eq]; exact div_ne_zero (pow_ne_zero 2 hc6') (mul_ne_zero h1728 hΔ')
  set a : ℤ := vOrd v (C₀ • W).c₄
  set b : ℤ := vOrd v (C₀ • W).c₆
  set δ : ℤ := (minDiscOrd v W : ℤ)
  set e₂ : ℤ := vOrd v (2 : F)
  set e₃ : ℤ := vOrd v (3 : F)
  have ha_nn : 0 ≤ a := (integralAt_implies_b_c_Δ_nonneg v hW'.2).1
  have hb_nn : 0 ≤ b := (integralAt_implies_b_c_Δ_nonneg v hW'.2).2.1
  have hδ_nn : 0 ≤ δ := Nat.cast_nonneg _
  have he₂_nn : 0 ≤ e₂ := vOrd_two_nonneg v
  have he₃_nn : 0 ≤ e₃ := vOrd_three_nonneg v
  have he_ord : vOrd v (1728 : F) = 6 * e₂ + 3 * e₃ := by
    rw [h1728_fac, vOrd_mul v (pow_ne_zero 6 (by norm_num : (2 : F) ≠ 0))
        (pow_ne_zero 3 (by norm_num : (3 : F) ≠ 0)),
      vOrd_pow v (by norm_num : (2 : F) ≠ 0) 6,
      vOrd_pow v (by norm_num : (3 : F) ≠ 0) 3]
    rfl
  set e : ℤ := 6 * e₂ + 3 * e₃
  have hord_x : vOrd v x = 3 * a - (δ + e) := by
    rw [hx_eq, vOrd_div v (pow_ne_zero 3 hc4') (mul_ne_zero h1728 hΔ'),
      vOrd_pow v hc4' 3, vOrd_mul v h1728 hΔ', he_ord, hmin]
    push_cast; ring
  have hord_x1 : vOrd v (x - 1) = 2 * b - (δ + e) := by
    rw [hx1_eq, vOrd_div v (pow_ne_zero 2 hc6') (mul_ne_zero h1728 hΔ'),
      vOrd_pow v hc6' 2, vOrd_mul v h1728 hΔ', he_ord, hmin]
    push_cast; ring
  -- Ultrametric triangle inequalities from c₄^3 - c₆^2 = 1728 * Δ:
  have hid := c₄_cube_sub_c₆_sq (C₀ • W)
  have hult1 : min (3 * a) (2 * b) ≤ δ + e := by
    have h := min_vOrd_le_sub v (pow_ne_zero 3 hc4') (pow_ne_zero 2 hc6')
      (by rw [hid]; exact mul_ne_zero h1728 hΔ')
    rw [hid, vOrd_pow v hc4' 3, vOrd_pow v hc6' 2, vOrd_mul v h1728 hΔ', he_ord, hmin] at h
    simpa [a, b, δ, e, add_comm] using h
  have hult2 : min (2 * b) (δ + e) ≤ 3 * a := by
    have hsum : (C₀ • W).c₆ ^ 2 + 1728 * (C₀ • W).Δ = (C₀ • W).c₄ ^ 3 := by linear_combination -hid
    have h := min_vOrd_le_add v (pow_ne_zero 2 hc6') (mul_ne_zero h1728 hΔ')
      (by rw [hsum]; exact pow_ne_zero 3 hc4')
    rw [hsum, vOrd_pow v hc4' 3, vOrd_pow v hc6' 2, vOrd_mul v h1728 hΔ', he_ord, hmin] at h
    simpa [a, b, δ, e, add_comm] using h
  have hult3 : min (3 * a) (δ + e) ≤ 2 * b := by
    have hsub : (C₀ • W).c₄ ^ 3 - 1728 * (C₀ • W).Δ = (C₀ • W).c₆ ^ 2 := by linear_combination hid
    have h := min_vOrd_le_sub v (pow_ne_zero 3 hc4') (mul_ne_zero h1728 hΔ')
      (by rw [hsub]; exact pow_ne_zero 2 hc6')
    rw [hsub, vOrd_pow v hc4' 3, vOrd_pow v hc6' 2, vOrd_mul v h1728 hΔ', he_ord, hmin] at h
    simpa [a, b, δ, e, add_comm] using h
  -- Short Weierstrass minimality bound:
  have hshort : a ≤ 4 * e₂ + e₃ + 3 ∨ b ≤ 5 * e₂ + 3 * e₃ + 5 := by
    by_contra hnot
    push Not at hnot
    have hk := minimal_short_bound v hΔ hW' hmin (k := (e₂ + e₃).toNat + 1)
      (Or.inr (by omega)) (Or.inr (by omega))
    omega
  -- Conductor exponent characterization:
  have hcond_char := condExp_of_minimal v hΔ hW' hmin
  -- Rewrite rad using vOrd:
  have hrad_iff : (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) ↔
      (vOrd v x ≠ 0 ∨ vOrd v (x - 1) ≠ 0) := by
    simp only [ne_eq, valuation_eq_one_iff_vOrd_eq_zero v hx_ne,
      valuation_eq_one_iff_vOrd_eq_zero v hx1_ne]
  have hrad_val : (rad : ℤ) = if vOrd v x ≠ 0 ∨ vOrd v (x - 1) ≠ 0 then 1 else 0 := by
    dsimp only [rad]
    by_cases h : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1
    · simp [h, hrad_iff.mp h]
    · simp [h, mt hrad_iff.mpr h]
  -- Reduce the real inequality to an integer inequality:
  suffices hint :
      δ - max 0 (-vOrd v x) + 6 * (rad : ℤ) ≤
        6 * (condExp v W : ℤ) + 2 * max 0 (vOrd v x) + 3 * max 0 (vOrd v (x - 1)) +
          22 * e₂ + 19 * e₃ by
    have hreal : ((δ - max 0 (-vOrd v x) + 6 * (rad : ℤ) : ℤ) : ℝ) ≤
        ((6 * (condExp v W : ℤ) + 2 * max 0 (vOrd v x) + 3 * max 0 (vOrd v (x - 1)) +
          22 * e₂ + 19 * e₃ : ℤ) : ℝ) := by exact_mod_cast hint
    have hlhs_eq :
        ((δ - max 0 (-vOrd v x) + 6 * (rad : ℤ) : ℤ) : ℝ) =
        (minDiscOrd v W : ℝ) - max 0 ((-vOrd v x : ℤ) : ℝ) +
          6 * ((if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then (1 : ℕ) else 0) : ℝ) := by
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_max, Int.cast_zero,
        Int.cast_ofNat, Int.cast_natCast, δ, rad]
      split_ifs <;> simp
    have hrhs_eq :
        ((6 * (condExp v W : ℤ) + 2 * max 0 (vOrd v x) + 3 * max 0 (vOrd v (x - 1)) +
          22 * e₂ + 19 * e₃ : ℤ) : ℝ) =
        6 * (condExp v W : ℝ) + 2 * max 0 ((vOrd v x : ℤ) : ℝ) +
          3 * max 0 ((vOrd v (x - 1) : ℤ) : ℝ) + 22 * (vOrd v (2 : F) : ℝ) + 19 * (vOrd v (3 : F) : ℝ) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_max, Int.cast_zero, Int.cast_ofNat,
        Int.cast_natCast, e₂, e₃]
    rw [← hlhs_eq, ← hrhs_eq]
    exact hreal
  -- Case split on whether v | 6 (e₂ + e₃ > 0) or v ∤ 6 (e₂ = 0 ∧ e₃ = 0):
  by_cases h6 : 0 < e₂ + e₃
  · have hrad1 : (rad : ℤ) ≤ 1 := by dsimp only [rad]; split_ifs <;> omega
    have hcond_nn : (0 : ℤ) ≤ (condExp v W : ℤ) := Nat.cast_nonneg _
    have h1 : δ - max 0 (-vOrd v x) ≤ 3 * a - e := by
      have : -vOrd v x ≤ max 0 (-vOrd v x) := le_max_right _ _
      linarith [hord_x]
    have h2 : δ - max 0 (-vOrd v x) ≤ 2 * b - e := by
      have hmin_le : min (3 * a) (δ + e) ≤ 2 * b := hult3
      have h3a : δ - max 0 (-vOrd v x) ≤ min (3 * a) (δ + e) - e := by
        apply le_sub_iff_add_le.mpr
        apply le_min
        · have : -vOrd v x ≤ max 0 (-vOrd v x) := le_max_right _ _
          linarith [hord_x]
        · have : 0 ≤ max 0 (-vOrd v x) := le_max_left _ _
          linarith
      linarith
    have hbound : δ - max 0 (-vOrd v x) ≤ 6 * e₂ + 3 * e₃ + 10 := by
      rcases hshort with ha_le | hb_le <;> linarith
    have hm1 : 0 ≤ max 0 (vOrd v x) := le_max_left _ _
    have hm2 : 0 ≤ max 0 (vOrd v (x - 1)) := le_max_left _ _
    linarith [hbound, hrad1, hcond_nn, hm1, hm2, h6]
  · have he2 : e₂ = 0 := by omega
    have he3 : e₃ = 0 := by omega
    have he0 : e = 0 := by omega
    rw [he2, he3, mul_zero, mul_zero, add_zero, add_zero, hrad_val, hord_x, hord_x1, he0, add_zero]
    rw [show -(3 * a - δ) = δ - 3 * a by ring]
    exact local_abc_szpiro_int_coprime6 ha_nn hb_nn hδ_nn
      (by omega) (by omega) (by omega) (by omega)
      (fun h0 => by have := hcond_char.1 (by omega); exact_mod_cast this)
      (fun hp ha0 => by have := hcond_char.2.1 (by omega) hc4' ha0; exact_mod_cast this)
      (fun hp hapos => by have := hcond_char.2.2 (by omega) (Or.inr hapos); exact_mod_cast this)

/-- Generalised Szpiro inequality over number fields from `AbcInequalityFields.Statement`. -/
theorem generalisedSzpiroFieldSharp_of_abcFields
    (h : AbcInequalityFields.Statement) :
    GeneralisedSzpiroFieldSharpWith
      (fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) := by
  intro d m F _ _ hd W hΔ
  -- Keep the giant natural constant opaque so tactics never try to reduce `^ 160`!
  set M : ℕ := 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2)
  have hcast_goal : ((7 * M + 72 : ℕ) : ℝ) = 7 * (M : ℝ) + 72 := by push_cast; ring
  rw [hcast_goal]
  have hd_pos : 0 < d := hd ▸ Module.finrank_pos (R := ℚ) (M := F)
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hdiscr_nonneg : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) := by
    apply div_nonneg _ hd_real_pos.le
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    exact_mod_cast h1
  have hN_nonneg : 0 ≤ logTameCond W := by
    unfold logTameCond
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact finsum_nonneg fun v => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le))
  have hlog2 := log_two_lt
  have hlog3 := log_three_le_two_mul_log_two
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hsum_e2 :
      (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (vOrd v (2 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F =
      Real.log 2 := by
    simpa using finsum_vOrd_natCast_mul_log (F := F) (by norm_num : 0 < 2)
  have hsum_e3 :
      (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (vOrd v (3 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F =
      Real.log 3 := by
    simpa using finsum_vOrd_natCast_mul_log (F := F) (by norm_num : 0 < 3)
  -- Degenerate Case 1: W.c₄ = 0
  by_cases hc4 : W.c₄ = 0
  · have hj0 : jInv W = 0 := by simp [jInv, hc4]
    have harch0 : (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ (jInv W)‖)) / Module.finrank ℚ F = 0 := by
      simp [hj0]
    have hc6 : W.c₆ ≠ 0 := by
      intro hc6_0
      have hid := c₄_cube_sub_c₆_sq W
      rw [hc4, hc6_0] at hid
      have h1728 : (1728 : F) ≠ 0 := by norm_num
      have h0 : (1728 : F) * W.Δ = 0 := by linear_combination -hid
      exact hΔ ((mul_eq_zero.mp h0).resolve_left h1728)
    have hlocal : ∀ v : HeightOneSpectrum (𝓞 F),
        (minDiscOrd v W : ℝ) ≤
          6 * (condExp v W : ℝ) + 4 * (vOrd v (2 : F) : ℝ) + 3 * (vOrd v (3 : F) : ℝ) := by
      intro v
      obtain ⟨W', hW', hmin⟩ := exists_minimal_model v hΔ
      rcases hW'.1 with ⟨C₀, rfl⟩
      have hc4' : (C₀ • W).c₄ = 0 := by rw [WeierstrassCurve.variableChange_c₄, hc4, mul_zero]
      have hc6' : (C₀ • W).c₆ ≠ 0 := by
        rw [WeierstrassCurve.variableChange_c₆]
        exact mul_ne_zero (pow_ne_zero 6 C₀.u⁻¹.ne_zero) hc6
      have hΔ' : (C₀ • W).Δ ≠ 0 := by
        rw [WeierstrassCurve.variableChange_Δ]
        exact mul_ne_zero (pow_ne_zero 12 C₀.u⁻¹.ne_zero) hΔ
      have hid := c₄_cube_sub_c₆_sq (C₀ • W)
      rw [hc4', zero_pow (by norm_num), zero_sub] at hid
      have h1728_fac : (1728 : F) = (2 : F) ^ 6 * (3 : F) ^ 3 := by norm_num
      have hord_eq : 2 * vOrd v (C₀ • W).c₆ =
          (minDiscOrd v W : ℤ) + 6 * vOrd v (2 : F) + 3 * vOrd v (3 : F) := by
        have h1 : vOrd v (-(C₀ • W).c₆ ^ 2) = vOrd v (1728 * (C₀ • W).Δ) := congrArg (vOrd v) hid
        rw [vOrd_neg, vOrd_pow v hc6' 2, vOrd_mul v (by norm_num : (1728 : F) ≠ 0) hΔ', h1728_fac,
          vOrd_mul v (pow_ne_zero 6 (by norm_num : (2 : F) ≠ 0)) (pow_ne_zero 3 (by norm_num : (3 : F) ≠ 0)),
          vOrd_pow v (by norm_num : (2 : F) ≠ 0) 6, vOrd_pow v (by norm_num : (3 : F) ≠ 0) 3, hmin] at h1
        change 2 * vOrd v (C₀ • W).c₆ = 6 * vOrd v (2 : F) + 3 * vOrd v (3 : F) + (minDiscOrd v W : ℤ) at h1
        omega
      have he2_nn := vOrd_two_nonneg v
      have he3_nn := vOrd_three_nonneg v
      have hshort_b : vOrd v (C₀ • W).c₆ ≤ 5 * vOrd v (2 : F) + 3 * vOrd v (3 : F) + 5 := by
        by_contra hnot
        push Not at hnot
        have hk := minimal_short_bound v hΔ hW' hmin
          (k := (vOrd v (2 : F) + vOrd v (3 : F)).toNat + 1)
          (Or.inl hc4') (Or.inr (by omega))
        omega
      have hcond := condExp_of_minimal v hΔ hW' hmin
      suffices hint : (minDiscOrd v W : ℤ) ≤
          6 * (condExp v W : ℤ) + 4 * vOrd v (2 : F) + 3 * vOrd v (3 : F) by
        exact_mod_cast hint
      by_cases hδ0 : minDiscOrd v W = 0
      · omega
      · have hcond2 : condExp v W = 2 := hcond.2.2 (Nat.pos_of_ne_zero hδ0) (Or.inl hc4')
        omega
    have hfin : ({v | minDiscOrd v W ≠ 0} ∪ {v | vOrd v (2 : F) ≠ 0} ∪
        {v | vOrd v (3 : F) ≠ 0}).Finite :=
      ((finite_support_minDiscOrd hΔ).union (finite_support_vOrd_ne_zero (by norm_num : (2 : F) ≠ 0))).union
        (finite_support_vOrd_ne_zero (by norm_num : (3 : F) ≠ 0))
    let S := hfin.toFinset
    have hsum_le : logMinDisc W ≤ 6 * logTameCond W + 4 * Real.log 2 + 3 * Real.log 3 := by
      rw [← hsum_e2, ← hsum_e3]
      unfold logMinDisc logTameCond
      have hs1 : (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
          ∑ v ∈ S, (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
        apply finsum_eq_sum_of_support_subset; intro v hv
        simp only [Function.mem_support] at hv
        refine hfin.mem_toFinset.mpr (Or.inl (Or.inl fun h0 => ?_)); simp [h0] at hv
      have hs2 : (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
          ∑ v ∈ S, (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
        apply finsum_eq_sum_of_support_subset; intro v hv
        simp only [Function.mem_support] at hv
        refine hfin.mem_toFinset.mpr (Or.inl (Or.inl fun h0 => ?_))
        have : condExp v W = 0 := by simp [condExp, h0]
        simp [this] at hv
      have hs3 : (∑ᶠ v : HeightOneSpectrum (𝓞 F), (vOrd v (2 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
          ∑ v ∈ S, (vOrd v (2 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
        apply finsum_eq_sum_of_support_subset; intro v hv
        simp only [Function.mem_support] at hv
        refine hfin.mem_toFinset.mpr (Or.inl (Or.inr fun h0 => ?_)); simp [h0] at hv
      have hs4 : (∑ᶠ v : HeightOneSpectrum (𝓞 F), (vOrd v (3 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
          ∑ v ∈ S, (vOrd v (3 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
        apply finsum_eq_sum_of_support_subset; intro v hv
        simp only [Function.mem_support] at hv
        refine hfin.mem_toFinset.mpr (Or.inr fun h0 => ?_); simp [h0] at hv
      rw [hs1, hs2, hs3, hs4]
      have htot :
          ∑ v ∈ S, (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
            6 * ∑ v ∈ S, (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) +
            4 * ∑ v ∈ S, (vOrd v (2 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) +
            3 * ∑ v ∈ S, (vOrd v (3 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        have hl := hlocal v
        have hln : 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le)
        have := mul_le_mul_of_nonneg_right hl hln
        linarith
      have hdiv := div_le_div_of_nonneg_right htot (Nat.cast_nonneg (Module.finrank ℚ F))
      linarith [show (6 * ∑ v ∈ S, (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) +
            4 * ∑ v ∈ S, (vOrd v (2 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) +
            3 * ∑ v ∈ S, (vOrd v (3 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F =
          6 * ((∑ v ∈ S, (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F) +
          4 * ((∑ v ∈ S, (vOrd v (2 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F) +
          3 * ((∑ v ∈ S, (vOrd v (3 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F) by ring]
    unfold naiveCurveHeight
    rw [harch0, add_zero]
    have hε_pos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    have h6_le : 6 * logTameCond W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + Real.log |(NumberField.discr F : ℝ)| / d) := by
      nlinarith
    linarith
  -- Degenerate Case 2: W.c₆ = 0
  by_cases hc6 : W.c₆ = 0
  · have hj1728 : jInv W = 1728 := by
      unfold jInv
      have hid := c₄_cube_sub_c₆_sq W
      rw [hc6, zero_pow (by norm_num), sub_zero] at hid
      rw [hid, mul_div_cancel_right₀ _ hΔ]
    have harch1728 : (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ (jInv W)‖)) / Module.finrank ℚ F =
        6 * Real.log 2 + 3 * Real.log 3 := by
      have hterm : ∀ σ : F →+* ℂ, Real.log (max 1 ‖σ (jInv W)‖) = 6 * Real.log 2 + 3 * Real.log 3 := by
        intro σ
        rw [hj1728, show (1728 : F) = ((1728 : ℕ) : F) by norm_num, map_natCast,
          Complex.norm_natCast, max_eq_right (by norm_num)]
        rw [show ((1728 : ℕ) : ℝ) = (2 : ℝ) ^ 6 * (3 : ℝ) ^ 3 by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
        push_cast; ring
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Embeddings.card F ℂ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
    have hlocal : ∀ v : HeightOneSpectrum (𝓞 F),
        (minDiscOrd v W : ℝ) ≤
          6 * (condExp v W : ℝ) + 15 * (vOrd v (2 : F) : ℝ) + 9 * (vOrd v (3 : F) : ℝ) := by
      intro v
      obtain ⟨W', hW', hmin⟩ := exists_minimal_model v hΔ
      rcases hW'.1 with ⟨C₀, rfl⟩
      have hc6' : (C₀ • W).c₆ = 0 := by rw [WeierstrassCurve.variableChange_c₆, hc6, mul_zero]
      have hc4' : (C₀ • W).c₄ ≠ 0 := by
        rw [WeierstrassCurve.variableChange_c₄]
        exact mul_ne_zero (pow_ne_zero 4 C₀.u⁻¹.ne_zero) hc4
      have hΔ' : (C₀ • W).Δ ≠ 0 := by
        rw [WeierstrassCurve.variableChange_Δ]
        exact mul_ne_zero (pow_ne_zero 12 C₀.u⁻¹.ne_zero) hΔ
      have hid := c₄_cube_sub_c₆_sq (C₀ • W)
      rw [hc6', zero_pow (by norm_num), sub_zero] at hid
      have h1728_fac : (1728 : F) = (2 : F) ^ 6 * (3 : F) ^ 3 := by norm_num
      have hord_eq : 3 * vOrd v (C₀ • W).c₄ =
          (minDiscOrd v W : ℤ) + 6 * vOrd v (2 : F) + 3 * vOrd v (3 : F) := by
        have h1 : vOrd v ((C₀ • W).c₄ ^ 3) = vOrd v (1728 * (C₀ • W).Δ) := congrArg (vOrd v) hid
        rw [vOrd_pow v hc4' 3, vOrd_mul v (by norm_num : (1728 : F) ≠ 0) hΔ', h1728_fac,
          vOrd_mul v (pow_ne_zero 6 (by norm_num : (2 : F) ≠ 0)) (pow_ne_zero 3 (by norm_num : (3 : F) ≠ 0)),
          vOrd_pow v (by norm_num : (2 : F) ≠ 0) 6, vOrd_pow v (by norm_num : (3 : F) ≠ 0) 3, hmin] at h1
        change 3 * vOrd v (C₀ • W).c₄ = 6 * vOrd v (2 : F) + 3 * vOrd v (3 : F) + (minDiscOrd v W : ℤ) at h1
        omega
      have he2_nn := vOrd_two_nonneg v
      have he3_nn := vOrd_three_nonneg v
      have hshort_a : vOrd v (C₀ • W).c₄ ≤ 4 * vOrd v (2 : F) + vOrd v (3 : F) + 3 := by
        by_contra hnot
        push Not at hnot
        have hk := minimal_short_bound v hΔ hW' hmin
          (k := (vOrd v (2 : F) + vOrd v (3 : F)).toNat + 1)
          (Or.inr (by omega)) (Or.inl hc6')
        omega
      have hcond := condExp_of_minimal v hΔ hW' hmin
      suffices hint : (minDiscOrd v W : ℤ) ≤
          6 * (condExp v W : ℤ) + 15 * vOrd v (2 : F) + 9 * vOrd v (3 : F) by
        exact_mod_cast hint
      by_cases hδ0 : minDiscOrd v W = 0
      · omega
      · by_cases h6 : 0 < vOrd v (2 : F) + vOrd v (3 : F)
        · omega
        · have ha_pos : 0 < vOrd v (C₀ • W).c₄ := by omega
          have hcond2 : condExp v W = 2 := hcond.2.2 (Nat.pos_of_ne_zero hδ0) (Or.inr ha_pos)
          omega
    have hfin : ({v | minDiscOrd v W ≠ 0} ∪ {v | vOrd v (2 : F) ≠ 0} ∪
        {v | vOrd v (3 : F) ≠ 0}).Finite :=
      ((finite_support_minDiscOrd hΔ).union (finite_support_vOrd_ne_zero (by norm_num : (2 : F) ≠ 0))).union
        (finite_support_vOrd_ne_zero (by norm_num : (3 : F) ≠ 0))
    let S := hfin.toFinset
    have hsum_le : logMinDisc W ≤ 6 * logTameCond W + 15 * Real.log 2 + 9 * Real.log 3 := by
      rw [← hsum_e2, ← hsum_e3]
      unfold logMinDisc logTameCond
      have hs1 : (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
          ∑ v ∈ S, (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
        apply finsum_eq_sum_of_support_subset; intro v hv
        simp only [Function.mem_support] at hv
        refine hfin.mem_toFinset.mpr (Or.inl (Or.inl fun h0 => ?_)); simp [h0] at hv
      have hs2 : (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
          ∑ v ∈ S, (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
        apply finsum_eq_sum_of_support_subset; intro v hv
        simp only [Function.mem_support] at hv
        refine hfin.mem_toFinset.mpr (Or.inl (Or.inl fun h0 => ?_))
        have : condExp v W = 0 := by simp [condExp, h0]
        simp [this] at hv
      have hs3 : (∑ᶠ v : HeightOneSpectrum (𝓞 F), (vOrd v (2 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
          ∑ v ∈ S, (vOrd v (2 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
        apply finsum_eq_sum_of_support_subset; intro v hv
        simp only [Function.mem_support] at hv
        refine hfin.mem_toFinset.mpr (Or.inl (Or.inr fun h0 => ?_)); simp [h0] at hv
      have hs4 : (∑ᶠ v : HeightOneSpectrum (𝓞 F), (vOrd v (3 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
          ∑ v ∈ S, (vOrd v (3 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
        apply finsum_eq_sum_of_support_subset; intro v hv
        simp only [Function.mem_support] at hv
        refine hfin.mem_toFinset.mpr (Or.inr fun h0 => ?_); simp [h0] at hv
      rw [hs1, hs2, hs3, hs4]
      have htot :
          ∑ v ∈ S, (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
            6 * ∑ v ∈ S, (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) +
            15 * ∑ v ∈ S, (vOrd v (2 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) +
            9 * ∑ v ∈ S, (vOrd v (3 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        have hl := hlocal v
        have hln : 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le)
        have := mul_le_mul_of_nonneg_right hl hln
        linarith
      have hdiv := div_le_div_of_nonneg_right htot (Nat.cast_nonneg (Module.finrank ℚ F))
      linarith [show (6 * ∑ v ∈ S, (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) +
            15 * ∑ v ∈ S, (vOrd v (2 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) +
            9 * ∑ v ∈ S, (vOrd v (3 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F =
          6 * ((∑ v ∈ S, (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F) +
          15 * ((∑ v ∈ S, (vOrd v (2 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F) +
          9 * ((∑ v ∈ S, (vOrd v (3 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F) by ring]
    unfold naiveCurveHeight
    rw [harch1728]
    have hε_pos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    have h6_le : 6 * logTameCond W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + Real.log |(NumberField.discr F : ℝ)| / d) := by
      nlinarith
    linarith
  -- Main Case: W.c₄ ≠ 0 ∧ W.c₆ ≠ 0
  set x : F := W.c₄ ^ 3 / (1728 * W.Δ)
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := div_ne_zero (pow_ne_zero 3 hc4) (mul_ne_zero h1728 hΔ)
  have hx1_eq : x - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    dsimp only [x]
    rw [div_sub_one (mul_ne_zero h1728 hΔ)]
    congr 1
    linear_combination c₄_cube_sub_c₆_sq W
  have hx1_ne : x - 1 ≠ 0 := by
    rw [hx1_eq]
    exact div_ne_zero (pow_ne_zero 2 hc6) (mul_ne_zero h1728 hΔ)
  have hx1 : x ≠ 1 := sub_ne_zero.mp hx1_ne
  -- Apply SharpInequalityFixedDegree at index n = 36 * m + 40 (so n + 2 = 36 * m + 42)
  have habc := h.2.1 d (36 * m + 40) F hd x hx0 hx1
  set ε : ℝ := 1 / ((36 * m + 40 : ℕ) + 1 : ℝ)
  set H : ℝ := AbcInequalityFields.AbcStatement.absoluteLogHeight x
  set R : ℝ := AbcInequalityFields.AbcStatement.logarithmicRadical x
  set D : ℝ := Real.log |(NumberField.discr F : ℝ)| / d
  have habc' : H ≤ (1 + ε) * (R + D) + (M : ℝ) := by
    have hidx : 36 * m + 40 + 2 = 36 * m + 42 := by omega
    simpa [AbcInequalityFields.AbcStatement.SharpInequalityAt, H, R, D, M, ε, hidx] using habc
  -- Finite support set S covering all finsums
  have hfin :
      ({v | minDiscOrd v W ≠ 0} ∪ {v | vOrd v x ≠ 0} ∪ {v | vOrd v (x - 1) ≠ 0} ∪
       {v | vOrd v (2 : F) ≠ 0} ∪ {v | vOrd v (3 : F) ≠ 0}).Finite :=
    ((((finite_support_minDiscOrd hΔ).union (finite_support_vOrd_ne_zero hx0)).union
      (finite_support_vOrd_ne_zero hx1_ne)).union
      (finite_support_vOrd_ne_zero (by norm_num : (2 : F) ≠ 0))).union
      (finite_support_vOrd_ne_zero (by norm_num : (3 : F) ≠ 0))
  let S := hfin.toFinset
  let hfin_x : ℝ := (∑ v ∈ S, max 0 ((-vOrd v x : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F
  let hfin_inv_x : ℝ := (∑ v ∈ S, max 0 ((vOrd v x : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F
  let hfin_inv_x1 : ℝ := (∑ v ∈ S, max 0 ((vOrd v (x - 1) : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F
  let G' : ℝ := logMinDisc W - hfin_x
  have hH_eq : H = (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ x‖)) / Module.finrank ℚ F + hfin_x := by
    dsimp only [H, hfin_x, AbcInequalityFields.AbcStatement.absoluteLogHeight]
    rw [logHeight₁_eq_embeddings_add_vOrd hx0, add_div]
    congr 2
    apply finsum_eq_sum_of_support_subset; intro v hv
    simp only [Function.mem_support] at hv
    refine hfin.mem_toFinset.mpr (Or.inl (Or.inl (Or.inl (Or.inr fun h0 => ?_))))
    simp [h0] at hv
  have hhfin_inv_x_le : hfin_inv_x ≤ H := by
    dsimp only [H]
    rw [← absoluteLogHeight_inv x]
    dsimp only [hfin_inv_x, AbcInequalityFields.AbcStatement.absoluteLogHeight]
    rw [logHeight₁_eq_embeddings_add_vOrd (inv_ne_zero hx0), add_div]
    have harch_nn : 0 ≤ (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ x⁻¹‖)) / Module.finrank ℚ F :=
      div_nonneg (Finset.sum_nonneg fun σ _ => Real.log_nonneg (le_max_left 1 _)) (Nat.cast_nonneg _)
    have hsum_eq :
        (∑ᶠ v : HeightOneSpectrum (𝓞 F),
          max 0 ((-vOrd v x⁻¹ : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
        ∑ v ∈ S, max 0 ((vOrd v x : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      have hrew : (fun v : HeightOneSpectrum (𝓞 F) =>
          max 0 ((-vOrd v x⁻¹ : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
        (fun v => max 0 ((vOrd v x : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) := by
        ext v; rw [vOrd_inv v hx0, neg_neg]
      rw [hrew]
      apply finsum_eq_sum_of_support_subset; intro v hv
      simp only [Function.mem_support] at hv
      refine hfin.mem_toFinset.mpr (Or.inl (Or.inl (Or.inl (Or.inr fun h0 => ?_))))
      simp [h0] at hv
    rw [hsum_eq]
    linarith
  have hhfin_inv_x1_le : hfin_inv_x1 ≤ H + Real.log 2 := by
    refine le_trans ?_ (absoluteLogHeight_sub_one_le x)
    rw [← absoluteLogHeight_inv (x - 1)]
    dsimp only [hfin_inv_x1, AbcInequalityFields.AbcStatement.absoluteLogHeight]
    rw [logHeight₁_eq_embeddings_add_vOrd (inv_ne_zero hx1_ne), add_div]
    have harch_nn : 0 ≤ (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ (x - 1)⁻¹‖)) / Module.finrank ℚ F :=
      div_nonneg (Finset.sum_nonneg fun σ _ => Real.log_nonneg (le_max_left 1 _)) (Nat.cast_nonneg _)
    have hsum_eq :
        (∑ᶠ v : HeightOneSpectrum (𝓞 F),
          max 0 ((-vOrd v (x - 1)⁻¹ : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
        ∑ v ∈ S, max 0 ((vOrd v (x - 1) : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      have hrew : (fun v : HeightOneSpectrum (𝓞 F) =>
          max 0 ((-vOrd v (x - 1)⁻¹ : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
        (fun v => max 0 ((vOrd v (x - 1) : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) := by
        ext v; rw [vOrd_inv v hx1_ne, neg_neg]
      rw [hrew]
      apply finsum_eq_sum_of_support_subset; intro v hv
      simp only [Function.mem_support] at hv
      refine hfin.mem_toFinset.mpr (Or.inl (Or.inl (Or.inr fun h0 => ?_)))
      simp [h0] at hv
    rw [hsum_eq]
    linarith
  have hS_min : logMinDisc W =
      (∑ v ∈ S, (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F := by
    unfold logMinDisc; congr 1
    apply finsum_eq_sum_of_support_subset; intro v hv
    simp only [Function.mem_support] at hv
    refine hfin.mem_toFinset.mpr (Or.inl (Or.inl (Or.inl (Or.inl fun h0 => ?_))))
    simp [h0] at hv
  have hS_cond : logTameCond W =
      (∑ v ∈ S, (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F := by
    unfold logTameCond; congr 1
    apply finsum_eq_sum_of_support_subset; intro v hv
    simp only [Function.mem_support] at hv
    refine hfin.mem_toFinset.mpr (Or.inl (Or.inl (Or.inl (Or.inl fun h0 => ?_))))
    have : condExp v W = 0 := by simp [condExp, h0]
    simp [this] at hv
  have hS_rad : R =
      (∑ v ∈ S, ((if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then (1 : ℕ) else 0) : ℝ) *
        Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F := by
    dsimp only [R, AbcInequalityFields.AbcStatement.logarithmicRadical]
    congr 1
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hp : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 <;> simp [hp]
    · intro v hv
      simp only [Function.mem_support] at hv
      by_cases hp : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1
      · rcases hp with h1 | h2
        · have h1' : vOrd v x ≠ 0 := mt (valuation_eq_one_iff_vOrd_eq_zero v hx0).mpr h1
          exact hfin.mem_toFinset.mpr (Or.inl (Or.inl (Or.inl (Or.inr h1'))))
        · have h2' : vOrd v (x - 1) ≠ 0 := mt (valuation_eq_one_iff_vOrd_eq_zero v hx1_ne).mpr h2
          exact hfin.mem_toFinset.mpr (Or.inl (Or.inl (Or.inr h2')))
      · simp [hp] at hv
  have hS_e2 : Real.log 2 =
      (∑ v ∈ S, (vOrd v (2 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F := by
    rw [← hsum_e2]; congr 1
    apply finsum_eq_sum_of_support_subset; intro v hv
    simp only [Function.mem_support] at hv
    refine hfin.mem_toFinset.mpr (Or.inl (Or.inr fun h0 => ?_)); simp [h0] at hv
  have hS_e3 : Real.log 3 =
      (∑ v ∈ S, (vOrd v (3 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F := by
    rw [← hsum_e3]; congr 1
    apply finsum_eq_sum_of_support_subset; intro v hv
    simp only [Function.mem_support] at hv
    refine hfin.mem_toFinset.mpr (Or.inr fun h0 => ?_); simp [h0] at hv
  -- Sum the pointwise local inequality over S:
  have hglobal : G' + 6 * R ≤ 6 * logTameCond W + 2 * hfin_inv_x + 3 * hfin_inv_x1 +
      22 * Real.log 2 + 19 * Real.log 3 := by
    dsimp only [G', hfin_x, hfin_inv_x, hfin_inv_x1]
    rw [hS_min, hS_cond, hS_rad, hS_e2, hS_e3]
    have hsum_ineq :
        ∑ v ∈ S,
          ((minDiscOrd v W : ℝ) - max 0 ((-vOrd v x : ℤ) : ℝ) +
            6 * ((if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then (1 : ℕ) else 0) : ℝ)) *
            Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        ∑ v ∈ S,
          (6 * (condExp v W : ℝ) + 2 * max 0 ((vOrd v x : ℤ) : ℝ) +
            3 * max 0 ((vOrd v (x - 1) : ℤ) : ℝ) +
            22 * (vOrd v (2 : F) : ℝ) + 19 * (vOrd v (3 : F) : ℝ)) *
            Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hln : 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le)
      exact mul_le_mul_of_nonneg_right (local_abc_szpiro_ineq v hΔ hc4 hc6) hln
    have hdiv := div_le_div_of_nonneg_right hsum_ineq (Nat.cast_nonneg (Module.finrank ℚ F))
    have hlhs :
        (∑ v ∈ S,
          ((minDiscOrd v W : ℝ) - max 0 ((-vOrd v x : ℤ) : ℝ) +
            6 * ((if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then (1 : ℕ) else 0) : ℝ)) *
            Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F =
        (∑ v ∈ S, (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F -
        (∑ v ∈ S, max 0 ((-vOrd v x : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F +
        6 * ((∑ v ∈ S, ((if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then (1 : ℕ) else 0) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F) := by
      simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      ring
    have hrhs :
        (∑ v ∈ S,
          (6 * (condExp v W : ℝ) + 2 * max 0 ((vOrd v x : ℤ) : ℝ) +
            3 * max 0 ((vOrd v (x - 1) : ℤ) : ℝ) +
            22 * (vOrd v (2 : F) : ℝ) + 19 * (vOrd v (3 : F) : ℝ)) *
            Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F =
        6 * ((∑ v ∈ S, (condExp v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F) +
        2 * ((∑ v ∈ S, max 0 ((vOrd v x : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F) +
        3 * ((∑ v ∈ S, max 0 ((vOrd v (x - 1) : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F) +
        22 * ((∑ v ∈ S, (vOrd v (2 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F) +
        19 * ((∑ v ∈ S, (vOrd v (3 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F) := by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    linarith
  -- Lower bound on G': G' ≥ -(6 * log 2 + 3 * log 3)
  have hG'_ge : -(6 * Real.log 2 + 3 * Real.log 3) ≤ G' := by
    have hlocal_ge : ∀ v : HeightOneSpectrum (𝓞 F),
        -(6 * (vOrd v (2 : F) : ℝ) + 3 * (vOrd v (3 : F) : ℝ)) ≤
          (minDiscOrd v W : ℝ) - max 0 ((-vOrd v x : ℤ) : ℝ) := by
      intro v
      obtain ⟨W', hW', hmin⟩ := exists_minimal_model v hΔ
      rcases hW'.1 with ⟨C₀, rfl⟩
      have hΔ' : (C₀ • W).Δ ≠ 0 := by
        rw [WeierstrassCurve.variableChange_Δ]
        exact mul_ne_zero (pow_ne_zero 12 C₀.u⁻¹.ne_zero) hΔ
      have hc4' : (C₀ • W).c₄ ≠ 0 := by
        rw [WeierstrassCurve.variableChange_c₄]
        exact mul_ne_zero (pow_ne_zero 4 C₀.u⁻¹.ne_zero) hc4
      have hx_eq : x = (C₀ • W).c₄ ^ 3 / (1728 * (C₀ • W).Δ) := by
        dsimp only [x]
        rw [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ]
        have hu : ((C₀.u⁻¹ : Fˣ) : F) ^ 12 ≠ 0 := pow_ne_zero 12 C₀.u⁻¹.ne_zero
        have h1 : (((C₀.u⁻¹ : Fˣ) : F) ^ 4 * W.c₄) ^ 3 = ((C₀.u⁻¹ : Fˣ) : F) ^ 12 * W.c₄ ^ 3 := by ring
        have h2 : (1728 : F) * (((C₀.u⁻¹ : Fˣ) : F) ^ 12 * W.Δ) = ((C₀.u⁻¹ : Fˣ) : F) ^ 12 * (1728 * W.Δ) := by ring
        rw [h1, h2, mul_div_mul_left _ _ hu]
      have h1728_fac : (1728 : F) = (2 : F) ^ 6 * (3 : F) ^ 3 := by norm_num
      have hord_x : vOrd v x = 3 * vOrd v (C₀ • W).c₄ -
          ((minDiscOrd v W : ℤ) + 6 * vOrd v (2 : F) + 3 * vOrd v (3 : F)) := by
        rw [hx_eq, vOrd_div v (pow_ne_zero 3 hc4') (mul_ne_zero h1728 hΔ'),
          vOrd_pow v hc4' 3, vOrd_mul v h1728 hΔ', h1728_fac,
          vOrd_mul v (pow_ne_zero 6 (by norm_num : (2 : F) ≠ 0)) (pow_ne_zero 3 (by norm_num : (3 : F) ≠ 0)),
          vOrd_pow v (by norm_num : (2 : F) ≠ 0) 6, vOrd_pow v (by norm_num : (3 : F) ≠ 0) 3, hmin]
        ring
      have hc4_nn := (integralAt_implies_b_c_Δ_nonneg v hW'.2).1
      have he2_nn := vOrd_two_nonneg v
      have he3_nn := vOrd_three_nonneg v
      suffices hint : -(6 * vOrd v (2 : F) + 3 * vOrd v (3 : F)) ≤
          (minDiscOrd v W : ℤ) - max 0 (-vOrd v x) by
        have hreal : ((-(6 * vOrd v (2 : F) + 3 * vOrd v (3 : F)) : ℤ) : ℝ) ≤
            (((minDiscOrd v W : ℤ) - max 0 (-vOrd v x) : ℤ) : ℝ) := by exact_mod_cast hint
        simpa [Int.cast_max] using hreal
      omega
    dsimp only [G', hfin_x]
    rw [hS_min, hS_e2, hS_e3]
    have hsum_ge :
        ∑ v ∈ S, (-(6 * (vOrd v (2 : F) : ℝ) + 3 * (vOrd v (3 : F) : ℝ))) * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        ∑ v ∈ S, ((minDiscOrd v W : ℝ) - max 0 ((-vOrd v x : ℤ) : ℝ)) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hln : 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le)
      exact mul_le_mul_of_nonneg_right (hlocal_ge v) hln
    have hdiv := div_le_div_of_nonneg_right hsum_ge (Nat.cast_nonneg (Module.finrank ℚ F))
    have hlhs :
        (∑ v ∈ S, (-(6 * (vOrd v (2 : F) : ℝ) + 3 * (vOrd v (3 : F) : ℝ))) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) /
          Module.finrank ℚ F =
        -(6 * ((∑ v ∈ S, (vOrd v (2 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F) +
          3 * ((∑ v ∈ S, (vOrd v (3 : F) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F)) := by
      simp only [neg_mul, add_mul, mul_assoc, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hrhs :
        (∑ v ∈ S, ((minDiscOrd v W : ℝ) - max 0 ((-vOrd v x : ℤ) : ℝ)) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) /
          Module.finrank ℚ F =
        (∑ v ∈ S, (minDiscOrd v W : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F -
        (∑ v ∈ S, max 0 ((-vOrd v x : ℤ) : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) / Module.finrank ℚ F := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    linarith
  -- Upper bound on naiveCurveHeight W in terms of H + G':
  have hnaive_le : naiveCurveHeight W ≤ H + G' + (6 * Real.log 2 + 3 * Real.log 3) := by
    have hj_eq : jInv W = 1728 * x := by
      unfold jInv; dsimp only [x]
      field_simp
    have harch_le :
        (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ (jInv W)‖)) / Module.finrank ℚ F ≤
          (∑ σ : F →+* ℂ, Real.log (max 1 ‖σ x‖)) / Module.finrank ℚ F +
            (6 * Real.log 2 + 3 * Real.log 3) := by
      have hterm : ∀ σ : F →+* ℂ,
          Real.log (max 1 ‖σ (jInv W)‖) ≤ Real.log (max 1 ‖σ x‖) + (6 * Real.log 2 + 3 * Real.log 3) := by
        intro σ
        rw [hj_eq, map_mul, show (1728 : F) = ((1728 : ℕ) : F) by norm_num, map_natCast,
          norm_mul, Complex.norm_natCast]
        have h1728_cast : (((1728 : ℕ) : ℝ)) = 1728 := by norm_num
        rw [h1728_cast]
        have hmax : max (1 : ℝ) (1728 * ‖σ x‖) ≤ 1728 * max 1 ‖σ x‖ := by
          apply max_le
          · linarith [le_max_left (1 : ℝ) ‖σ x‖]
          · exact mul_le_mul_of_nonneg_left (le_max_right 1 _) (by norm_num)
        have hpos : 0 < max (1 : ℝ) (1728 * ‖σ x‖) :=
          lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have h1728_log : Real.log (1728 : ℝ) = 6 * Real.log 2 + 3 * Real.log 3 := by
          rw [show (1728 : ℝ) = (2 : ℝ) ^ 6 * (3 : ℝ) ^ 3 by norm_num,
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
          push_cast; ring
        calc
          Real.log (max 1 (1728 * ‖σ x‖))
              ≤ Real.log (1728 * max 1 ‖σ x‖) := Real.log_le_log hpos hmax
          _ = Real.log 1728 + Real.log (max 1 ‖σ x‖) :=
            Real.log_mul (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
          _ = Real.log (max 1 ‖σ x‖) + (6 * Real.log 2 + 3 * Real.log 3) := by rw [h1728_log]; ring
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (F →+* ℂ))) fun σ _ => hterm σ
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card F ℂ, nsmul_eq_mul] at hsum
      have hdiv := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (Module.finrank ℚ F))
      rw [add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')] at hdiv
      exact hdiv
    unfold naiveCurveHeight
    dsimp only [G']
    linarith
  -- Final algebraic combination
  have h6R : G' + 6 * R ≤ 6 * logTameCond W + 5 * H + 25 * Real.log 2 + 19 * Real.log 3 := by
    linarith
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ 1 / 41 := by
    dsimp only [ε]
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    linarith
  have hden_pos : 0 < 1 - 5 * ε := by linarith
  have hcomb :
      (1 - 5 * ε) * (H + G') ≤
        6 * (1 + ε) * (logTameCond W + D) + 6 * (M : ℝ) +
          (1 + ε) * (25 * Real.log 2 + 19 * Real.log 3) +
          6 * ε * (6 * Real.log 2 + 3 * Real.log 3) := by
    have h1 : 6 * H ≤ (1 + ε) * (6 * R) + 6 * (1 + ε) * D + 6 * (M : ℝ) := by linarith [habc']
    have h2 : (1 + ε) * (6 * R) ≤
        (1 + ε) * (6 * logTameCond W + 5 * H - G' + 25 * Real.log 2 + 19 * Real.log 3) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith [hε_pos])
      linarith [h6R]
    have h3 : -6 * ε * G' ≤ 6 * ε * (6 * Real.log 2 + 3 * Real.log 3) := by
      have := mul_le_mul_of_nonneg_left hG'_ge (show 0 ≤ 6 * ε by linarith [hε_pos])
      linarith
    linarith [h1, h2, h3]
  have hslope : 6 * (1 + ε) / (1 - 5 * ε) = 6 + 1 / ((m : ℝ) + 1) := by
    rw [div_eq_iff hden_pos.ne']
    dsimp only [ε]
    have h41 : (36 * (m : ℝ) + 41) ≠ 0 := by positivity
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hdiv_comb := div_le_div_of_nonneg_right hcomb hden_pos.le
  rw [mul_div_cancel_left₀ _ hden_pos.ne'] at hdiv_comb
  have hC_bound : 6 * (M : ℝ) / (1 - 5 * ε) ≤ 7 * (M : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    have hcoeff : (6 : ℝ) ≤ 7 * (1 - 5 * ε) := by linarith [hε_le]
    have := mul_le_mul_of_nonneg_right hcoeff hM_nn
    linarith
  have hconst_bound :
      ((1 + ε) * (25 * Real.log 2 + 19 * Real.log 3) +
        6 * ε * (6 * Real.log 2 + 3 * Real.log 3)) / (1 - 5 * ε) +
        (6 * Real.log 2 + 3 * Real.log 3) ≤ 72 :=
    szpiro_const_bound hε_pos hε_le
  have hsplit_rhs :
      (6 * (1 + ε) * (logTameCond W + D) + 6 * (M : ℝ) +
        (1 + ε) * (25 * Real.log 2 + 19 * Real.log 3) +
        6 * ε * (6 * Real.log 2 + 3 * Real.log 3)) / (1 - 5 * ε) =
      (6 * (1 + ε) / (1 - 5 * ε)) * (logTameCond W + D) + 6 * (M : ℝ) / (1 - 5 * ε) +
        ((1 + ε) * (25 * Real.log 2 + 19 * Real.log 3) +
          6 * ε * (6 * Real.log 2 + 3 * Real.log 3)) / (1 - 5 * ε) := by ring
  rw [hsplit_rhs, hslope] at hdiv_comb
  linarith

/-- Genuine arithmetic-geometry reduction:
`AbcInequalityFields.Statement` implies `SzpiroConjectureSharp.OverField`
(all three sharp number-field Szpiro inequalities with the exact explicit constant). -/
theorem szpiroSharpOverField_of_abcFields
    (h : AbcInequalityFields.Statement) :
    SzpiroConjectureSharp.OverField := by
  intro C hC
  subst hC
  have hgen := generalisedSzpiroFieldSharp_of_abcFields h
  exact ⟨szpiroFieldSharp_of_generalised hgen, jInvariantHeightFieldSharp_of_generalised hgen, hgen⟩

/-- `AbcInequalityFields.Statement` implies `SzpiroConjecture.OverField`. -/
theorem szpiroOverField_of_abcFields
    (h : AbcInequalityFields.Statement) :
    SzpiroConjecture.OverField :=
  szpiroOverField_of_szpiroSharpOverField (szpiroSharpOverField_of_abcFields h)

/-- `AbcInequalityRelative.Statement` implies `SzpiroConjectureSharp.OverField`. -/
theorem szpiroSharpOverField_of_abcRelative
    (h : AbcInequalityRelative.Statement) :
    SzpiroConjectureSharp.OverField :=
  szpiroSharpOverField_of_abcFields (abcFields_of_abcRelative h)

/-- `AbcInequalityRelative.Statement` implies `SzpiroConjecture.OverField`. -/
theorem szpiroOverField_of_abcRelative
    (h : AbcInequalityRelative.Statement) :
    SzpiroConjecture.OverField :=
  szpiroOverField_of_abcFields (abcFields_of_abcRelative h)

end AbcToSzpiroProof

end Reductions.Curves

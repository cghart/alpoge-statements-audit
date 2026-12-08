import StatementsOnly.VojtaConjecture
import StatementsOnly.BombieriLangConjecture
import StatementsOnly.BombieriLangHeights
import StatementsOnly.BombieriLangHypersurface
import StatementsOnly.UniformBombieriLang
import StatementsOnly.ShafarevichVarieties

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Track 2 Formal Audit Witnesses & Bridges — Shard D

Zero-`sorry`, zero-custom-axiom non-vacuity witnesses, edge-case certifications,
and textbook-equivalence bridges across all 6 Shard D files:
1. `VojtaConjecture`
2. `BombieriLangConjecture`
3. `BombieriLangHeights`
4. `BombieriLangHypersurface`
5. `UniformBombieriLang`
6. `ShafarevichVarieties`
-/

namespace Audit.ShardD

/-! ## 1. `VojtaConjecture` Non-Vacuity & Edge-Case Witnesses -/

section Vojta

open VojtaConjecture.Arithmetic.VojtaInequality.EffectiveForm
open VojtaConjecture.Arithmetic.CompleteVarieties
open MvPolynomial

/-- `HasNormalCrossings` is non-vacuous: the unit `1 : ℚ` satisfies `HasNormalCrossings`
with `R = ℚ` and `r = 0` parameters (modeling points outside the divisor support). -/
theorem vojta_hasNormalCrossings_one : HasNormalCrossings (1 : ℚ) := by
  refine ⟨ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, 0, Fin.elim0, ?_, ?_⟩
  · simp [IsLocalRing.maximalIdeal]
  · exact ⟨fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  · simp

/-- `Exceptional 0 t` is always `False` in any nontrivial commutative ring:
a nonzero `ℤ`-polynomial with `Bounded 0` has degree `0` and `|coeff 0| = 1`,
so it evaluates to `±1 ≠ 0`. -/
theorem vojta_exceptional_zero_false {σ F : Type} [CommRing F] [Nontrivial F] (t : σ → F) :
    ¬ Exceptional 0 t := by
  classical
  rintro ⟨H, hHne, ⟨hdeg, hnorm⟩, heval⟩
  have hsupp_ne : H.support.Nonempty := MvPolynomial.support_nonempty.mpr hHne
  have ha_eq_zero : ∀ a ∈ H.support, a = 0 := by
    intro a ha
    have hsum : a.sum (fun _ e => e) ≤ 0 := le_trans (MvPolynomial.le_totalDegree ha) hdeg
    ext i
    by_cases hi : a i = 0
    · exact hi
    · have hle : a i ≤ a.sum (fun _ e => e) :=
        Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hi)
      omega
  have hzero_mem : (0 : σ →₀ ℕ) ∈ H.support := by
    obtain ⟨a, ha⟩ := hsupp_ne
    rwa [← ha_eq_zero a ha]
  have hsupp_eq : H.support = {0} := by
    ext a
    simp only [Finset.mem_singleton]
    exact ⟨ha_eq_zero a, fun h => h ▸ hzero_mem⟩
  have hc_ne : H.coeff 0 ≠ 0 := MvPolynomial.mem_support_iff.mp hzero_mem
  have hc_le : (H.coeff 0).natAbs ≤ 1 := by
    simpa [hsupp_eq] using hnorm
  have hH_eq : H = C (H.coeff 0) := by
    ext a
    by_cases ha : a = 0
    · subst ha; rw [MvPolynomial.coeff_C]; simp
    · have hnot : a ∉ H.support := by simp [hsupp_eq, ha]
      rw [MvPolynomial.notMem_support_iff.mp hnot, MvPolynomial.coeff_C]
      simp [Ne.symm ha]
  rw [hH_eq, aeval_C] at heval
  have hnat : (H.coeff 0).natAbs = 1 := by omega
  rcases Int.natAbs_eq_iff.mp hnat with h1 | hm1
  · rw [h1] at heval
    simp at heval
  · rw [hm1] at heval
    simp at heval

/-- In characteristic 0, `Exceptional e (Fin.elim0 : Fin 0 → F)` is always `False`,
confirming no vacuous exceptional locus arises in dimension 0. -/
theorem vojta_exceptional_fin0_false {F : Type} [CommRing F] [CharZero F] (e : ℕ) :
    ¬ Exceptional e (Fin.elim0 : Fin 0 → F) := by
  rintro ⟨H, hHne, _, heval⟩
  have hH_eq : H = C (H.coeff 0) := by
    ext a
    rw [Subsingleton.elim a 0, MvPolynomial.coeff_C]
    simp
  have hc_ne : H.coeff 0 ≠ 0 := by
    intro h0
    apply hHne
    rw [hH_eq, h0, map_zero]
  rw [hH_eq, aeval_C, eq_intCast] at heval
  exact hc_ne (Int.cast_eq_zero.mp heval)

/-- `Place.bound w N` is always `≥ 1` (ensuring `Real.log (w.bound N) ≥ 0`). -/
theorem vojta_place_bound_ge_one {F : Type} [Field F] [NumberField F]
    (w : Place F) (N : ℕ+) : 1 ≤ w.bound N := by
  unfold Place.bound
  have hpos : 0 < w.norm ((N : ℕ) : F) := by
    cases w with
    | inl v =>
      simp only [Place.norm]
      have hne : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
      exact pow_pos (lt_of_le_of_ne (AbsoluteValue.nonneg _ _) (Ne.symm (by simp))) _
    | inr v =>
      simp only [Place.norm]
      have hne : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
      exact lt_of_le_of_ne (AbsoluteValue.nonneg _ _) (Ne.symm (by simp))
  by_cases h : 1 ≤ w.norm ((N : ℕ) : F)
  · exact le_max_of_le_left h
  · push Not at h
    exact le_max_of_le_right ((one_le_inv₀ hpos).mpr h.le)

end Vojta

/-! ## 2. `BombieriLangConjecture` & `BombieriLangHypersurface` Witnesses & Bridges -/

section BombieriLang

open MvPolynomial

/-- Audit finding: `IsGeneralType ℚ ℚ 0` is provably `True` (0-dimensional case).
This certifies why `0 < n` is required in `BombieriLang`, `OneHypersurface`, and
`OneHypersurfaceOver`. -/
theorem bombieriLang_isGeneralType_zero :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType ℚ ℚ 0 := by
  refine ⟨⟨Fin.elim0, ?_⟩, 0, fun _ => PiTensorProduct.tprod ℚ Fin.elim0, ?_, ?_⟩
  · refine ⟨algebraicIndependent_empty_type, ?_⟩
    intro s hs _
    ext x
    simp only [Set.range_eq_empty, Set.mem_empty_iff_false, false_iff]
    intro hx
    have hEq : (MvPolynomial.X ⟨x, hx⟩ : MvPolynomial s ℚ) = MvPolynomial.C x :=
      hs (by simp)
    have hcoeff := congr_arg (fun P : MvPolynomial s ℚ => P.coeff (Finsupp.single ⟨x, hx⟩ 1)) hEq
    have hne : (0 : s →₀ ℕ) ≠ Finsupp.single ⟨x, hx⟩ 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne] at hcoeff
  · refine ⟨?_, Fin.elim0, algebraicIndependent_empty_type, fun i => Fin.elim0 i⟩
    intro h0
    have h1 := congr_arg (PiTensorProduct.isEmptyEquiv (Fin 0)) h0
    simp at h1
  · intro _ O hdiv
    exfalso
    apply hdiv.2.1
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    simpa using hdiv.1 x

/-- Textbook-equivalence bridge: `BombieriLangConjecture.Statement` implies finiteness
of `F`-rational points on any Brody-hyperbolic projective hypersurface `V(P) ⊂ ℙ^{N-1}_k`. -/
theorem bombieriLang_hyperbolic_hypersurface_finite
    (hBL : BombieriLangConjecture.Statement)
    (k : Type) [Field k] [NumberField k] [Algebra k ℂ]
    (N e : ℕ) (P : MvPolynomial (Fin N) k) (hP : P.IsHomogeneous e)
    (hBrody : ∀ f : ℂ → Fin N → ℂ, Differentiable ℂ f →
      (∀ z, f z ≠ 0 ∧ aeval (f z) P = 0) → ∀ z w i j, f z i * f w j = f z j * f w i)
    (F : Type) [Field F] [NumberField F] [Algebra k F] :
    {x : Projectivization F (Fin N → F) | aeval x.rep P = 0}.Finite := by
  have hHF := hBL.2.2 k N {P} (by intro g hg; rw [Set.mem_singleton_iff.mp hg]; exact ⟨e, hP⟩)
    (by
      intro f hf hmem
      exact hBrody f hf (fun z => ⟨(hmem z).1, (hmem z).2 P rfl⟩))
    F
  simpa using hHF

/-- Non-vacuity witness for `BombieriLangHypersurface.ProjVariety ℚ`: the projective line `ℙ^1_ℚ`. -/
noncomputable def projLineRat :
    BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety ℚ where
  M := 1
  ideal := ⊥
  homogeneous := fun p hp d => by
    rw [Ideal.mem_bot.mp hp, map_zero]
    exact Ideal.zero_mem _
  relevant := ⟨0, by simp [MvPolynomial.X_ne_zero]⟩

theorem projLineRat_has_point : projLineRat.IsPoint (![1, 0] : Fin 2 → ℚ) := by
  refine ⟨?_, fun p hp => by rw [Ideal.mem_bot.mp hp, map_zero]⟩
  intro h
  have h0 : (![1, 0] : Fin 2 → ℚ) 0 = (0 : Fin 2 → ℚ) 0 := congr_fun h 0
  norm_num at h0

end BombieriLang

/-! ## 3. `BombieriLangHeights` Non-Vacuity & Kobayashi/Brody Hyperbolicity Bridges -/

section BombieriLangHeightsAudit

open BombieriLangHeights.Arithmetic.Hyperbolic
open BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting
open BombieriLangHeights.Arithmetic.SearchHeights
open BombieriLangHeights.Arithmetic.Brody

/-- `NoEntireCurve` holds on a single projective point `{[1 : 0]} ⊂ ℙ^1(ℂ)`. -/
theorem noEntireCurve_point :
    NoEntireCurve ({p : Space 2 | p 1 = 0 ∧ p ≠ 0}) := by
  intro f _ hf z w i j
  fin_cases i <;> fin_cases j
  · ring
  · simp [(hf z).1, (hf w).1]
  · simp [(hf z).1, (hf w).1]
  · simp [(hf z).1, (hf w).1]

/-- `NoEntireCurve` fails on `ℙ^1(ℂ)` (witnessed by the nonconstant entire curve `z ↦ [1 : z]`). -/
theorem not_noEntireCurve_projLine :
    ¬ NoEntireCurve ({p : Space 2 | p ≠ 0}) := by
  intro h
  let f : ℂ → Space 2 := fun z => ![1, z]
  have hf_diff : Differentiable ℂ f := by
    rw [differentiable_pi]
    intro i
    fin_cases i
    · simp [f]
    · simp [f]
  have hf_mem : ∀ z, f z ≠ 0 := by
    intro z h0
    have := congr_fun h0 0
    simp [f] at this
  have hconst := h f hf_diff hf_mem 0 1 0 1
  simp [f] at hconst

/-- `HyperbolicModulo` holds on a single projective point with `Δ = ∅`. -/
theorem hyperbolicModulo_point :
    HyperbolicModulo ({p : Space 2 | p 1 = 0 ∧ p ≠ 0}) ∅ := by
  intro p hp q hq _
  left
  have hp0 : p 0 ≠ 0 := by
    intro h0
    apply hp.2
    ext i
    fin_cases i
    · exact h0
    · exact hp.1
  refine ⟨q 0 / p 0, ?_⟩
  ext i
  fin_cases i
  · simp [div_mul_cancel₀ _ hp0]
  · simp [hp.1, hq.1]

/-- `HyperbolicModulo` fails on `ℙ^1(ℂ)` with `Δ = ∅`: we construct explicit Kobayashi
holomorphic disc chains of arbitrarily small Poincaré length connecting `[1 : 0]` to `[1 : 1]`,
certifying that `Chain` and `HyperbolicModulo` are genuinely non-trivial. -/
theorem not_hyperbolicModulo_projLine :
    ¬ HyperbolicModulo ({p : Space 2 | p ≠ 0}) ∅ := by
  intro hHyp
  let p : Space 2 := ![1, 0]
  let q : Space 2 := ![1, 1]
  have hp : p ≠ 0 := by intro h; simpa [p] using congr_fun h 0
  have hq : q ≠ 0 := by intro h; simpa [q] using congr_fun h 0
  have hchain : ∀ ε > (0 : ℝ), ∃ L < ε, Chain ({x : Space 2 | x ≠ 0}) L p q := by
    intro ε hε
    -- Choose R > 1 large enough that log ((1 + 1/R)/(1 - 1/R)) < ε
    let R : ℝ := max 2 (4 / ε + 1)
    have hR_gt_one : 1 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt_one
    have hR_ge_two : 2 ≤ R := le_max_left _ _
    let X : ℂ → Space 2 := fun z => ![1, (R : ℂ) * z]
    let a : ℂ := ((R : ℂ))⁻¹
    have ha_norm : ‖a‖ = R⁻¹ := by
      simp [a, abs_of_pos hR_pos]
    have ha_lt : ‖a‖ < 1 := by
      rw [ha_norm]
      exact inv_lt_one_of_one_lt₀ hR_gt_one
    have hX_diff : DifferentiableOn ℂ X (Metric.ball 0 1) := by
      apply Differentiable.differentiableOn
      rw [differentiable_pi]
      intro i
      fin_cases i
      · simp [X]
      · simp only [X]
        exact (differentiable_const (R : ℂ)).mul differentiable_id
    have hX_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, X z ≠ 0 := by
      intro z _ h0
      simpa [X] using congr_fun h0 0
    have hX0 : X 0 = p := by
      ext i; fin_cases i <;> simp [X, p]
    have hXa : (1 : ℂ) • X a = q := by
      ext i
      fin_cases i
      · simp [X, q]
      · simp [X, q, a, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne')]
    have hc0 : Chain ({x : Space 2 | x ≠ 0}) 0 p (X 0) := by
      rw [hX0]
      simpa using Chain.refl (S := {x : Space 2 | x ≠ 0}) p 1 one_ne_zero
    have hc1 : Chain ({x : Space 2 | x ≠ 0}) (0 + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) p q := by
      rw [← hXa]
      exact Chain.step 0 p X a 1 hX_diff hX_mem ha_lt one_ne_zero hc0
    refine ⟨0 + Real.log ((1 + ‖a‖) / (1 - ‖a‖)), ?_, hc1⟩
    rw [zero_add, ha_norm]
    have h1 : 0 < 1 - R⁻¹ := by
      have : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR_gt_one
      linarith
    have h2 : (1 + R⁻¹) / (1 - R⁻¹) = 1 + 2 / (R - 1) := by
      field_simp [hR_pos.ne', (show R - 1 ≠ 0 by linarith)]
      ring
    rw [h2]
    have hlog_le : Real.log (1 + 2 / (R - 1)) ≤ 2 / (R - 1) := by
      have hpos_arg : 0 < 1 + 2 / (R - 1) := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos_arg]
    have hR_sub : 4 / ε ≤ R - 1 := by
      have : 4 / ε + 1 ≤ R := le_max_right _ _
      linarith
    have hdiv_lt : 2 / (R - 1) < ε := by
      have h4 : 0 < 4 / ε := by positivity
      have hRm1_pos : 0 < R - 1 := by linarith
      rw [div_lt_iff₀ hRm1_pos]
      have : 4 ≤ ε * (R - 1) := by
        calc (4 : ℝ) = ε * (4 / ε) := by field_simp [hε.ne']
          _ ≤ ε * (R - 1) := mul_le_mul_of_nonneg_left hR_sub hε.le
      linarith
    exact lt_of_le_of_lt hlog_le hdiv_lt
  rcases hHyp p hp q hq hchain with ⟨c, hcq⟩ | ⟨hmem, _⟩
  · have h0 := congr_fun hcq 0
    have h1 := congr_fun hcq 1
    simp [p, q] at h0 h1
  · exact hmem

/-- Non-vacuity witness for `SearchProcedure.val` and `SearchHeights.zerosOf`:
the polynomial `x_1 - x_0` vanishes at `y = ![θ]`. -/
theorem searchProcedure_eval_witness :
    let p : SearchProcedure := [(false, [1]), (true, [0])]
    ∀ θ : ℚ, (![θ] : Fin 1 → ℚ) ∈ zerosOf θ 1 [p] := by
  intro p θ c hc
  simp only [List.mem_singleton] at hc
  subst hc
  simp [p, SearchProcedure.val]

end BombieriLangHeightsAudit

/-! ## 4. `UniformBombieriLang` Non-Vacuity & `GeneralType k k` Certification -/

section UniformBL

open UniformBombieriLang.BirationalTypes
open UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

/-- Audit certification: `BirationalTypes.GeneralType k k` holds for every field `k`
(via `n = 0, m = 1, g = 1`). This is essential so that `UniformPoints.PointBounds.Count`
is not vacuously true on varieties with closed points. -/
theorem uniform_generalType_self (k : Type) [Field k] :
    UniformBombieriLang.BirationalTypes.GeneralType k k := by
  classical
  refine ⟨?_, 0, Fin.elim0, Fin.elim0, 1, 1, ?_, Subsingleton.elim _ _, Nat.one_pos, one_ne_zero, ?_, fun i => Fin.elim0 i⟩
  · refine ⟨∅, ?_⟩
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin k (∅ : Set k)) x
  · refine ⟨algebraicIndependent_empty_type, ?_⟩
    intro s hs _
    ext x
    simp only [Set.range_eq_empty, Set.mem_empty_iff_false, false_iff]
    intro hx
    have hEq : (MvPolynomial.X ⟨x, hx⟩ : MvPolynomial s k) = MvPolynomial.C x :=
      hs (by simp)
    have hcoeff := congr_arg (fun P : MvPolynomial s k => P.coeff (Finsupp.single ⟨x, hx⟩ 1)) hEq
    have hne : (0 : s →₀ ℕ) ≠ Finsupp.single ⟨x, hx⟩ 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    rw [MvPolynomial.coeff_X, MvPolynomial.coeff_C] at hcoeff
    simp [hne] at hcoeff
  · intro O _ _
    exact ⟨1, Fin.elim0, by simp⟩

/-- Non-vacuity witness for `CutOutInWeight` and `Irred`: the origin `{![0]} ⊂ ℚ^1`. -/
theorem uniform_origin_cutOut_irred :
    CutOutInWeight 1 ({(![0] : Fin 1 → ℚ)}) ∧ Irred Set.univ ({(![0] : Fin 1 → ℚ)}) := by
  have hT : ({(![0] : Fin 1 → ℚ)} : Set (Fin 1 → ℚ)) =
      {x | ∀ A ∈ ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 1) ℚ)), MvPolynomial.eval x A = 0} := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, forall_eq, MvPolynomial.eval_X]
    constructor
    · intro hx; subst hx; rfl
    · intro hx; ext i; fin_cases i; exact hx
  refine ⟨⟨{MvPolynomial.X 0}, ?_, hT⟩, ?_, Set.singleton_nonempty _, ?_⟩
  · intro A hA
    rw [Set.mem_singleton_iff.mp hA]
    simp [MvPolynomial.totalDegree_X]
  · exact ⟨{MvPolynomial.X 0}, by simpa using hT⟩
  · intro A B hAB
    have h0 := hAB ![0] rfl
    rw [map_mul] at h0
    rcases mul_eq_zero.mp h0 with hA | hB
    · left; intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hA
    · right; intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hB

end UniformBL

/-! ## 5. `ShafarevichVarieties` Smoothness Discrimination & `n = 0, N = 1` Witness -/

section Shafarevich

open ShafarevichVarieties.SmoothHypersurfaces
open ShafarevichVarieties.ProjectiveVarieties
open MvPolynomial

/-- Smoothness witness: the Fermat cubic `X_0^3 + X_1^3 + X_2^3` over `ℚ` satisfies `IsSmoothForm`. -/
theorem fermatCubic_isSmoothForm :
    IsSmoothForm (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) := by
  intro k _ φ x _ hderiv
  have h3 : (3 : k) ≠ 0 := by
    intro h0
    have hq : φ 3 = φ 0 := by simpa using h0
    have := φ.injective hq
    norm_num at this
  ext i
  fin_cases i
  · have hi := hderiv 0
    have hd : pderiv (0 : Fin 3) (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) =
        3 * X 0 ^ 2 := by
      simp [map_add, pderiv_X]
    rw [hd] at hi
    simp only [eval₂_mul, eval₂_ofNat, eval₂_pow, eval₂_X] at hi
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left h3)
  · have hi := hderiv 1
    have hd : pderiv (1 : Fin 3) (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) =
        3 * X 1 ^ 2 := by
      simp [map_add, pderiv_X]
    rw [hd] at hi
    simp only [eval₂_mul, eval₂_ofNat, eval₂_pow, eval₂_X] at hi
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left h3)
  · have hi := hderiv 2
    have hd : pderiv (2 : Fin 3) (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) =
        3 * X 2 ^ 2 := by
      simp [map_add, pderiv_X]
    rw [hd] at hi
    simp only [eval₂_mul, eval₂_ofNat, eval₂_pow, eval₂_X] at hi
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left h3)

/-- Singularity witness: the cuspidal cubic `X_0^2 X_2 - X_1^3` over `ℚ` fails `IsSmoothForm`
at the cusp `[0 : 0 : 1]`. -/
theorem cuspidalCubic_not_isSmoothForm :
    ¬ IsSmoothForm (X 0 ^ 2 * X 2 - X 1 ^ 3 : MvPolynomial (Fin 3) ℚ) := by
  intro h
  have h0 : (![0, 0, 1] : Fin 3 → ℚ) = 0 := by
    apply h ℚ (RingHom.id ℚ) ![0, 0, 1]
    · simp
    · intro i
      fin_cases i <;> simp [map_sub, pderiv_X]
  have := congr_fun h0 2
  simp at this

/-- Non-vacuity witness for `ProjectiveVarieties.SmoothCase.IsSmooth 0`:
the ideal `⊥` in `ℚ[X_0]` (representing `ℙ^0_ℚ`) is smooth of projective dimension `0`. -/
theorem projectivePoint_isSmooth :
    SmoothCase.IsSmooth 0 (⊥ : Ideal (MvPolynomial (Fin 1) ℚ)) := by
  refine ⟨?_, ?_⟩
  · intro k _ φ
    refine ⟨⊥, Ideal.isPrime_bot, ?_, fun f hf _ => Ideal.mem_bot.mp hf⟩
    intro f
    simp only [Ideal.mem_bot, IsSaturated, Ideal.map_bot]
    constructor
    · intro hf; subst hf; intro l; exact ⟨0, by simp⟩
    · intro hsat
      obtain ⟨e, he⟩ := hsat 0
      exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero e (MvPolynomial.X_ne_zero 0))
  · intro k _ φ x _ _
    refine ⟨fun _ => ![1], ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      have := congr_fun hg 0
      simpa using this
    · ext w
      simp only [SetLike.mem_coe, tangent, Ideal.mem_bot, forall_eq, map_zero,
        Set.mem_ofPred_eq]
      simp only [eval₂_zero, zero_mul, Finset.sum_const_zero, iff_true]
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun _ => w 0, ?_⟩
      ext i
      fin_cases i
      simp

end Shafarevich

end Audit.ShardD

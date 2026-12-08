import StatementsOnly.EffectiveMordell
import StatementsOnly.EffectiveMordellSharp
import StatementsOnly.MordellPlaneCurves
import StatementsOnly.UniformMordellCount
import StatementsOnly.UniformMordellCountSharp
import StatementsOnly.SharpMordellConjecture

/-!
# Red-Team Audit Certificates for Shard C2 (Mordell Family & SharpMordellConjecture)

Zero-`sorry`, zero-custom-axiom formal audit certificates covering:
1. Non-vacuity witnesses for `EffectiveMordellSharp` (`Smooth`, `SuperellipticCondition`, `fieldTerm`)
   and `SharpMordellConjecture` (`IsPointedCurve`, `IsDisc`, `HeightLe`, `IsLogarithmic`,
   `Computable (nestedBound n)`).
2. Edge-case audit proofs (`diffHeight y = 0` for `d ≤ 2`, explaining why `DiscMordell` and
   `LineHeightWith` have no false edge cases at `g = 0, deg Δ ≤ 2`).
3. Textbook-equivalence bridges:
   - Euler-identity equivalence of `EffectiveMordellSharp.Arithmetic.D.Smooth` with classical
     projective smoothness in characteristic 0.
   - `EffectiveMordell.Statement → EffectiveMordell.JointStatement`.
   - `UniformMordellCount.Statement` and `UniformMordellCountSharp.Statement` → Faltings finiteness
     (`Finite C.Point`) + `Nat.card` uniform bounds.
   - `SharpMordellConjecture.Statement` → stability equivalence + textbook unique-up-to-`O(1)`
     $\psi$-height Sharp Mordell theorem with finite bad reduction.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Audit.ShardC2

/-! ## Section 1: `EffectiveMordell` — Internal Bridge (`Statement → JointStatement`) -/

theorem effectiveMordell_jointStatement_of_statement
    (h : EffectiveMordell.Statement) : EffectiveMordell.JointStatement := by
  rcases h with ⟨hPlane, hGenus⟩
  intro d δ K _ _ i G H hd hδ hModel hH P hP j
  exact hPlane d δ K i G H hd hδ ((hGenus (MvPolynomial.map i G)).2 hModel) hH P hP j

/-! ## Section 2: `EffectiveMordellSharp` — Non-Vacuity & Euler Smoothness Bridge -/

section EffectiveMordellSharpAudit

open MvPolynomial

/-- The Fermat quartic `X₀⁴ + X₁⁴ + X₂⁴` over `ℚ` satisfies `EffectiveMordellSharp.Arithmetic.D.Smooth 4`. -/
theorem fermatQuartic_smooth :
    EffectiveMordellSharp.Arithmetic.D.Smooth 4
      ((X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ 4 + X 1 ^ 4 + X 2 ^ 4) := by
  refine ⟨?_, ?_⟩
  · refine IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_
    · simpa using (isHomogeneous_X ℚ (0 : Fin 3)).pow 4
    · simpa using (isHomogeneous_X ℚ (1 : Fin 3)).pow 4
    · simpa using (isHomogeneous_X ℚ (2 : Fin 3)).pow 4
  · intro P hP
    have hex : ∃ i : Fin 3, P i ≠ 0 := by
      by_contra h
      push Not at h
      exact hP (funext h)
    rcases hex with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    fin_cases i <;> dsimp at hi ⊢
    · have hderiv : pderiv (0 : Fin 3)
          (map (algebraMap ℚ (AlgebraicClosure ℚ))
            ((X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ 4 + X 1 ^ 4 + X 2 ^ 4)) =
          4 * (X (0 : Fin 3)) ^ 3 := by
        simp [map_add, map_pow, map_X, Derivation.leibniz_pow,
          pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
          pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      rw [hderiv, eval_mul, eval_pow, eval_X, map_ofNat]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hi)
    · have hderiv : pderiv (1 : Fin 3)
          (map (algebraMap ℚ (AlgebraicClosure ℚ))
            ((X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ 4 + X 1 ^ 4 + X 2 ^ 4)) =
          4 * (X (1 : Fin 3)) ^ 3 := by
        simp [map_add, map_pow, map_X, Derivation.leibniz_pow,
          pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
          pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      rw [hderiv, eval_mul, eval_pow, eval_X, map_ofNat]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hi)
    · have hderiv : pderiv (2 : Fin 3)
          (map (algebraMap ℚ (AlgebraicClosure ℚ))
            ((X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ 4 + X 1 ^ 4 + X 2 ^ 4)) =
          4 * (X (2 : Fin 3)) ^ 3 := by
        simp [map_add, map_pow, map_X, Derivation.leibniz_pow,
          pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
          pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      rw [hderiv, eval_mul, eval_pow, eval_X, map_ofNat]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hi)

/-- Euler's homogeneous function theorem: for homogeneous `G` of degree `N`,
`∑ i, X i * pderiv i G = N * G`. -/
private theorem euler_homogeneous_identity {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    [DecidableEq σ] {N : ℕ} {G : MvPolynomial σ R} (hG : G.IsHomogeneous N) :
    ∑ i : σ, X i * pderiv i G = (N : MvPolynomial σ R) * G := by
  ext d
  rw [coeff_sum, ← nsmul_eq_mul, coeff_smul, nsmul_eq_mul]
  have hterm : ∀ i : σ, (X i * pderiv i G).coeff d = (d i : R) * G.coeff d := by
    intro i
    by_cases hdi : d i = 0
    · rw [hdi, Nat.cast_zero, zero_mul]
      rw [coeff_X_mul']
      simp [hdi]
    · have h1 : 1 ≤ d i := Nat.pos_of_ne_zero hdi
      have hsub : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [Nat.add_sub_of_le h1]
        · simp [hj]
      rw [← hsub, coeff_X_mul, coeff_pderiv, add_comm, hsub]
      have hval : (d - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = d i := by
        simp [Nat.sub_add_cancel h1]
      have hvalR : (((d - Finsupp.single i 1 : σ →₀ ℕ) i : R) + 1) = (d i : R) := by
        rw [← Nat.cast_add_one, hval]
      rw [hvalR, mul_comm]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hcoeff : G.coeff d = 0
  · simp [hcoeff]
  · have hdeg : ∑ i : σ, d i = N := by
      have := hG hcoeff
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
    rw [← Nat.cast_sum, hdeg]

/-- Textbook-equivalence bridge: in characteristic 0 with `1 ≤ N`,
`EffectiveMordellSharp.Arithmetic.D.Smooth N G` is exactly equivalent to classical projective
smoothness (`G.IsHomogeneous N ∧ ∀ P ≠ 0, G(P) = 0 → ∃ i, ∂_i G(P) ≠ 0`). -/
theorem smooth_iff_classical_of_charZero {F : Type} [Field F] [CharZero F]
    {N : ℕ} (hN : 1 ≤ N) (G : MvPolynomial (Fin 3) F) :
    EffectiveMordellSharp.Arithmetic.D.Smooth N G ↔
      G.IsHomogeneous N ∧
        ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
          eval P (map (algebraMap F (AlgebraicClosure F)) G) = 0 →
          ∃ i, eval P (pderiv i (map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0 := by
  constructor
  · rintro ⟨hHom, hGrad⟩
    exact ⟨hHom, fun P hP _ => hGrad P hP⟩
  · rintro ⟨hHom, hClass⟩
    refine ⟨hHom, fun P hP => ?_⟩
    by_contra hall
    push Not at hall
    have hHom' : (map (algebraMap F (AlgebraicClosure F)) G).IsHomogeneous N := hHom.map _
    have hEuler := congrArg (eval P) (euler_homogeneous_identity hHom')
    simp only [map_sum, eval_mul, eval_X, hall, mul_zero, Finset.sum_const_zero,
      map_natCast] at hEuler
    have hN0 : (N : AlgebraicClosure F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hGP : eval P (map (algebraMap F (AlgebraicClosure F)) G) = 0 := by
      rcases mul_eq_zero.mp hEuler.symm with h | h
      · exact absurd h hN0
      · exact h
    rcases hClass P hP hGP with ⟨i, hi⟩
    exact hi (hall i)

/-- Non-vacuity witnesses for `SuperellipticCondition` (genus ≥ 2 hyperelliptic and trigonal curves). -/
theorem superellipticCondition_witnesses :
    EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition 2 5 ∧
    EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition 2 6 ∧
    EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition 3 5 ∧
    EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition 3 6 := by
  refine ⟨⟨by decide, 3, by decide, Or.inr rfl⟩,
          ⟨by decide, 3, by decide, Or.inl rfl⟩,
          ⟨by decide, 2, by decide, Or.inr rfl⟩,
          ⟨by decide, 2, by decide, Or.inl rfl⟩⟩

/-- `SuperellipticCondition` strictly excludes genus-1 elliptic curves `y² = f(x)` of degree 3 or 4. -/
theorem superellipticCondition_excludes_elliptic :
    ¬ EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition 2 3 ∧
    ¬ EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition 2 4 := by
  constructor <;> (rintro ⟨_, a, ha, h | h⟩ <;> omega)

/-- Every `(N, m)` satisfying `SuperellipticCondition` automatically satisfies `2 ≤ N` and `3 ≤ m`. -/
theorem superellipticCondition_bounds {N m : ℕ}
    (h : EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition N m) :
    2 ≤ N ∧ 3 ≤ m := by
  rcases h with ⟨hN, a, ha, hm | hm⟩
  · refine ⟨hN, ?_⟩
    have : a * (N - 1) ≤ a * N := Nat.mul_le_mul_left a (Nat.sub_le N 1)
    omega
  · refine ⟨hN, ?_⟩
    have ha1 : 1 ≤ a := by
      by_contra h0
      have : a = 0 := by omega
      subst this; simp at ha
    have hmul : a * (N - 1) + a = a * N := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ N)]
    omega

/-- `fieldTerm K ≥ 1` for every number field `K` (no `log 0` or negative-term edge cases). -/
theorem fieldTerm_ge_one (K : Type) [Field K] [NumberField K] :
    1 ≤ EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm K := by
  unfold EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm
  have hdeg : 1 ≤ Module.finrank ℚ K := Module.finrank_pos.nat_succ_le
  have hdegR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hdeg
  have hlogdeg : 0 ≤ Real.log (Module.finrank ℚ K : ℝ) := Real.log_nonneg hdegR
  have hpow : (1 : ℝ) ≤ (1 + Real.log (Module.finrank ℚ K : ℝ)) ^ (2 ^ 55) :=
    one_le_pow₀ (by linarith)
  have hdiscr_ne : (NumberField.discr K : ℤ) ≠ 0 := NumberField.discr_ne_zero K
  have hdiscr_ge : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hdiscr_ne
    exact_mod_cast this
  have hlogdiscr : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := Real.log_nonneg hdiscr_ge
  have hdiv : 0 ≤ Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) :=
    div_nonneg hlogdiscr (by positivity)
  exact le_add_of_nonneg_of_le hdiv hpow

end EffectiveMordellSharpAudit

/-! ## Section 3: `UniformMordellCount` & `UniformMordellCountSharp` — Faltings Finiteness Bridges -/

/-- Textbook bridge: `UniformMordellCount.Statement` yields both `Finite C.Point` (Faltings' theorem)
and the explicit `Nat.card` uniform bound. -/
theorem uniformMordellCount_finite_and_natCard
    (h : UniformMordellCount.Statement)
    (F : Type) [Field F] [NumberField F]
    (C : UniformMordellCount.Arithmetic.SmoothCurve F) (hg : 2 ≤ C.genus) :
    Finite C.Point ∧
      Nat.card C.Point ≤
        UniformMordellCount.Arithmetic.CurveBounds.degreeBound (C.genus + Module.finrank ℚ F) := by
  have hcard := h F C hg
  have hlt : ENat.card C.Point < ⊤ := lt_of_le_of_lt hcard (ENat.natCast_lt_top _)
  have hfin : Finite C.Point := ENat.card_lt_top.mp hlt
  refine ⟨hfin, ?_⟩
  rw [ENat.card_eq_coe_natCard C.Point] at hcard
  exact ENat.natCast_le_natCast.mp hcard

/-- Textbook bridge: `UniformMordellCountSharp.Statement` yields both `Finite C.Point` and the
explicit `ack 11 (g + d + 5)` bound on `Nat.card C.Point`. -/
theorem uniformMordellCountSharp_finite_and_natCard
    (h : UniformMordellCountSharp.Statement)
    (F : Type) [Field F] [NumberField F]
    (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F) (hg : 2 ≤ C.genus) :
    Finite C.Point ∧
      Nat.card C.Point ≤ ack 11 (C.genus + Module.finrank ℚ F + 5) := by
  have hcard := h.1 F C hg
  have hlt : ENat.card C.Point < ⊤ := lt_of_le_of_lt hcard (ENat.natCast_lt_top _)
  have hfin : Finite C.Point := ENat.card_lt_top.mp hlt
  refine ⟨hfin, ?_⟩
  rw [ENat.card_eq_coe_natCard C.Point] at hcard
  exact ENat.natCast_le_natCast.mp hcard

/-! ## Section 4: `SharpMordellConjecture` — Non-Vacuity Witnesses & Textbook Bridges -/

section SharpMordellAudit

open scoped LaurentSeries

/-- Stability-condition bridge: `1 ≤ n → (3 < 2 * γ + n ↔ 2 < 2 * γ + (n - 1))`. -/
theorem sharpMordell_stability_iff (γ n : ℕ) (hn : 1 ≤ n) :
    3 < 2 * γ + n ↔ 2 < 2 * γ + (n - 1) := by
  omega

/-- Non-vacuity of `IsLogarithmic`: the zero pluricanonical form is logarithmic at every place. -/
theorem isLogarithmic_zero_witness (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    (m : ℕ) (v : AbsoluteValue k ℝ) :
    SharpMordellConjecture.Arithmetic.SmoothCurve.IsLogarithmic
      (0 : PiTensorProduct K fun _ : Fin m => KaehlerDifferential k K) v := by
  intro W _
  refine ⟨0, W.zero_mem, 1, ?_⟩
  simp

/-- Non-vacuity of `IsLogarithmic`: for any `u : K`, `(du / u)^⊗m` is logarithmic at every place. -/
theorem isLogarithmic_dlog_witness (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
    (m : ℕ) (v : AbsoluteValue k ℝ) (u : K) :
    SharpMordellConjecture.Arithmetic.SmoothCurve.IsLogarithmic
      (SharpMordellConjecture.Arithmetic.SmoothCurve.power k m
        (u⁻¹ • KaehlerDifferential.D k K u)) v := by
  intro W _
  refine ⟨1, W.one_mem, u, ?_⟩
  simp

/-- Non-vacuity of `IsPointedCurve 0`: the coordinate ring `ℚ[X⁻¹] ⊂ ℚ⸨X⸩` of `ℙ¹_ℚ \ {∞}`
satisfies `SharpMordellConjecture.Arithmetic.MilnorWood.IsPointedCurve 0`. -/
theorem isPointedCurve_zero_witness :
    SharpMordellConjecture.Arithmetic.MilnorWood.IsPointedCurve 0
      (Algebra.adjoin ℚ ({HahnSeries.single (-1 : ℤ) (1 : ℚ)} : Set ℚ⸨X⸩)) := by
  set t : ℚ⸨X⸩ := HahnSeries.single (-1 : ℤ) (1 : ℚ)
  set A : Subalgebra ℚ ℚ⸨X⸩ := Algebra.adjoin ℚ ({t} : Set ℚ⸨X⸩)
  have ht_pow : ∀ k : ℕ, t ^ k = HahnSeries.single (-(k : ℤ)) (1 : ℚ) := by
    intro k
    induction k with
    | zero => simp [HahnSeries.single_zero_one]
    | succ k ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one,
        show -(k : ℤ) + (-1 : ℤ) = -((k + 1 : ℕ) : ℤ) by omega]
  have hcoeff_aeval : ∀ (p : Polynomial ℚ) (n : ℤ),
      (Polynomial.aeval t p).coeff n = if 0 ≤ -n then p.coeff (-n).toNat else 0 := by
    intro p n
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, HahnSeries.coeff_sum]
    have hterm : ∀ k : ℕ,
        (algebraMap ℚ ℚ⸨X⸩ (p.coeff k) * t ^ k).coeff n = if n = -(k : ℤ) then p.coeff k else 0 := by
      intro k
      have halg : algebraMap ℚ ℚ⸨X⸩ (p.coeff k) = HahnSeries.single 0 (p.coeff k) := by
        rw [← HahnSeries.C_apply, ← HahnSeries.ofPowerSeries_C]
        rfl
      rw [halg, ht_pow k, HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.coeff_single]
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    by_cases hn : 0 ≤ -n
    · simp only [hn, ↓reduceIte]
      set m : ℕ := (-n).toNat
      have hmn : -(m : ℤ) = n := by
        have : (m : ℤ) = -n := Int.toNat_of_nonneg hn
        omega
      by_cases hm : m < p.natDegree + 1
      · rw [Finset.sum_eq_single m]
        · simp [hmn]
        · intro k _ hkm
          have hne : n ≠ -(k : ℤ) := by omega
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        apply Finset.sum_eq_zero
        intro k hk
        have hklt : k < p.natDegree + 1 := Finset.mem_range.mp hk
        have hne : n ≠ -(k : ℤ) := by omega
        simp [hne]
    · simp only [hn, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k _
      have hne : n ≠ -(k : ℤ) := by omega
      simp [hne]
  have hinj : Function.Injective (Polynomial.aeval (R := ℚ) (⟨t, Algebra.subset_adjoin rfl⟩ : A)) := by
    intro p q hpq
    ext m
    have hval : Polynomial.aeval t p = Polynomial.aeval t q := by
      have := congrArg Subtype.val hpq
      simpa [Polynomial.aeval_algHom_apply] using this
    have hc := congrArg (fun s : ℚ⸨X⸩ => s.coeff (-(m : ℤ))) hval
    simpa [hcoeff_aeval] using hc
  have hsurj : Function.Surjective (Polynomial.aeval (R := ℚ) (⟨t, Algebra.subset_adjoin rfl⟩ : A)) := by
    intro ⟨f, hf⟩
    rw [show A = Algebra.adjoin ℚ {t} from rfl, Algebra.adjoin_singleton_eq_range_aeval] at hf
    rcases hf with ⟨p, rfl⟩
    refine ⟨p, Subtype.ext ?_⟩
    simp
  let e : Polynomial ℚ ≃ₐ[ℚ] A :=
    AlgEquiv.ofBijective (Polynomial.aeval (R := ℚ) (⟨t, Algebra.subset_adjoin rfl⟩ : A)) ⟨hinj, hsurj⟩
  have hsmooth : Algebra.Smooth ℚ A :=
    { formallySmooth := Algebra.FormallySmooth.of_equiv e
      finitePresentation := Algebra.FinitePresentation.equiv e }
  refine ⟨hsmooth, ?_, ?_⟩
  · intro f hf
    rw [show A = Algebra.adjoin ℚ {t} from rfl, Algebra.adjoin_singleton_eq_range_aeval] at hf
    rcases hf with ⟨p, rfl⟩
    by_cases hp : Polynomial.aeval t p = 0
    · simp [hp]
    · have hp0 : p ≠ 0 := fun h => hp (by simp [h])
      have hne : (Polynomial.aeval t p).coeff (-(p.natDegree : ℤ)) ≠ 0 := by
        rw [hcoeff_aeval]
        simp [Polynomial.leadingCoeff_ne_zero.mpr hp0]
      have hle : (Polynomial.aeval t p).order ≤ -(p.natDegree : ℤ) :=
        HahnSeries.order_le_of_coeff_ne_zero hne
      change (Polynomial.aeval t p).order ≤ 0
      omega
  · have hempty : {k : ℕ | ∀ f ∈ A, f.order ≠ -(k : ℤ)} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
      refine ⟨t ^ k, pow_mem (Algebra.subset_adjoin rfl) k, ?_⟩
      rw [ht_pow k, HahnSeries.order_single one_ne_zero]
    rw [hempty, Set.encard_empty]
    rfl

/-- Non-vacuity of `IsDisc` and `HeightLe` for `g = 0` on any subalgebra `A : Subalgebra ℚ ℚ⸨X⸩`. -/
theorem isDisc_zero_witness (A : Subalgebra ℚ ℚ⸨X⸩) (v : AbsoluteValue ℚ ℝ) :
    SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc 0 v A.val 1 := by
  refine ⟨one_ne_zero, ?_, ?_⟩
  · intro f
    simp
  · intro k hk
    have hk0 : k = 0 := by
      simp only [mul_zero, Set.mem_Icc] at hk
      omega
    subst hk0
    refine ⟨1, ?_, ?_, ?_, ?_⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · simp
    · simp
    · intro n
      by_cases hn : n = 0
      · subst hn; simp
      · simp [HahnSeries.coeff_one, hn]

/-- Non-vacuity of `HeightLe 0 A 0` for any subalgebra `A : Subalgebra ℚ ℚ⸨X⸩`. -/
theorem heightLe_zero_witness (A : Subalgebra ℚ ℚ⸨X⸩) :
    SharpMordellConjecture.Arithmetic.MilnorWood.HeightLe 0 A 0 := by
  refine ⟨ℚ, inferInstance, inferInstance, inferInstance, fun _ => 1, fun _ => 1,
    fun v => ⟨A.val, isDisc_zero_witness A v.1⟩,
    fun v => ⟨A.val, isDisc_zero_witness A v.1⟩, ?_, ?_⟩
  · simp
  · simp

/-- Edge-case audit: `diffHeight y = 0` identically for `d ≤ 2`, explaining why `DiscMordell`
and `LineHeightWith` have no false edge cases at `g = 0, deg Δ ≤ 2`. -/
theorem diffHeight_eq_zero_of_le_two {F : Type} [Field F] [NumberField F]
    {d : ℕ} (hd : d ≤ 2) (y : Fin d → F) :
    SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight y = 0 := by
  unfold SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight
  match d with
  | 0 =>
    have hzero : (fun p : Fin 0 × Fin 0 => y p.1 - y p.2) = 0 := by
      ext p; exact Fin.elim0 p.1
    rw [hzero, Height.logHeight_zero]
  | 1 =>
    have hzero : (fun p : Fin 1 × Fin 1 => y p.1 - y p.2) = 0 := by
      ext ⟨i, j⟩
      fin_cases i; fin_cases j
      simp
    rw [hzero, Height.logHeight_zero]
  | 2 =>
    by_cases heq : y 0 = y 1
    · have hzero : (fun p : Fin 2 × Fin 2 => y p.1 - y p.2) = 0 := by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [heq]
      rw [hzero, Height.logHeight_zero]
    · set a : F := y 0 - y 1
      have ha : a ≠ 0 := sub_ne_zero.mpr heq
      have hscale : (fun p : Fin 2 × Fin 2 => y p.1 - y p.2) =
          a • (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (0 : F) else if p.1 = 0 then 1 else -1) := by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [a, neg_sub]
      rw [hscale, Height.logHeight_smul_eq_logHeight _ ha]
      let g : Fin 2 × Fin 2 → Fin 3 := fun p => if p.1 = p.2 then 0 else if p.1 = 0 then 1 else 2
      have hfac : (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then (0 : F) else if p.1 = 0 then (1 : F) else -1) =
          (![0, 1, -1] : Fin 3 → F) ∘ g := by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [g]
      rw [hfac]
      refine le_antisymm ?_ (Height.logHeight_nonneg _)
      calc Height.logHeight ((![0, 1, -1] : Fin 3 → F) ∘ g)
          ≤ Height.logHeight (![0, 1, -1] : Fin 3 → F) := Height.logHeight_comp_le g _
        _ = Height.logHeight (![1, -1] : Fin 2 → F) := Height.logHeight_cons_zero ![1, -1]
        _ = Height.logHeight (![-1, 1] : Fin 2 → F) := Height.logHeight_swap 1 (-1)
        _ = Height.logHeight₁ (-1 : F) := (Height.logHeight₁_eq_logHeight (-1)).symm
        _ = 0 := by
            have hsq : Height.logHeight₁ ((-1 : F) ^ 2) = 2 * Height.logHeight₁ (-1 : F) := by
              rw [Height.logHeight₁_eq_logHeight, Height.logHeight₁_eq_logHeight]
              have hpow : ![( -1 : F) ^ 2, 1] = (![-1, 1] : Fin 2 → F) ^ 2 := by
                ext i; fin_cases i <;> simp
              rw [hpow, Height.logHeight_pow]
              norm_num
            have h1 : ((-1 : F) ^ 2) = 1 := by ring
            rw [h1, Height.logHeight₁_one] at hsq
            linarith

/-- Unconditional computability of `jump G` whenever `G : ℕ → ℕ` is `Computable`. -/
private theorem computable_jump {G : ℕ → ℕ} (hG : Computable G) :
    Computable (SharpMordellConjecture.Arithmetic.VojtaInequality.EffectiveForm.jump G) := by
  have hiter : ∀ k : ℕ, Computable (fun b : ℕ => G^[k] b) := by
    intro k
    induction k with
    | zero => exact Computable.id
    | succ k ih =>
      simpa [Function.iterate_succ_apply'] using hG.comp ih
  have h99 : Computable (fun b : ℕ => G^[99] b) := hiter 99
  have hrec : Computable₂ (fun n b : ℕ => G^[n] b) := by
    have hnat := Computable.nat_rec (α := ℕ × ℕ) (σ := ℕ)
      (f := fun p => p.1) (g := fun p => p.2) (h := fun _ q => G q.2)
      Computable.fst Computable.snd (hG.comp (Computable.snd.comp Computable.snd))
    refine hnat.of_eq ?_
    intro ⟨n, b⟩
    induction n with
    | zero => rfl
    | succ n ih => simpa [Function.iterate_succ_apply'] using congrArg G ih
  exact hrec.comp h99 Computable.id

/-- Unconditional computability of `nestedBound n` for all `n : ℕ`, discharging the
`Computable (nestedBound 22)` and `Computable (nestedBound 23)` conjuncts of
`PointHeightDiagonal` and `PairHeightDiagonal`. -/
theorem nestedBound_computable (n : ℕ) :
    Computable (SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound n) := by
  unfold SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound
  induction n with
  | zero =>
    change Computable (fun b : ℕ => ack (4 * b + 21) (b + 5))
    exact computable₂_ack.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 4) Computable.id)
        (Computable.const 21))
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 5))
  | succ n ih =>
    simpa [Function.iterate_succ_apply'] using computable_jump ih

/-- Textbook bridge for `SharpMordellConjecture`: extracts the unique-up-to-`O(1)` $\psi$-height
Sharp Mordell theorem with finite bad reduction and explicit `discHeight` identification. -/
theorem sharpMordell_textbook_bridge (h : SharpMordellConjecture.Statement) :
    SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists ∧
    SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll ∧
    SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad ∧
    SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi ∧
    SharpMordellConjecture.Least :=
  ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2, h.2.2.2.1.1, h.2.2.2.1.2.2.2⟩

end SharpMordellAudit

end Audit.ShardC2

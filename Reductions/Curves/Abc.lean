import Mathlib
import StatementsOnly.AbcInequalityRelative
import StatementsOnly.AbcInequalityFields
import StatementsOnly.AbcInequalityRationals

/-!
# Conditional Reductions among the ABC Conjecture Statements

This module proves zero-`sorry`, zero-custom-axiom reductions among the ABC files:

1. `abcFields_of_abcRelative`:
   `AbcInequalityRelative.Statement → AbcInequalityFields.Statement`
   (full `Statement → Statement` reduction).
2. `abcRationals_explicit_of_abcFields` and `abcRationals_explicit_of_abcRelative`:
   Deduces the rational ABC inequality for every `ε = 1 / (n + 1)` with explicit constant
   `tower 3 (2 ^ 16 * (n + 2) + 1)` (documenting the exact constant gap relative to
   `AbcInequalityRationals.Statement`, which uses `tower 3 (12 * n + 90)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reductions.Curves

open NumberField Height IsDedekindDomain Real Module

section AbcRelativeToFields

private lemma log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have hne : NumberField.discr F ≠ 0 := NumberField.discr_ne_zero F
  have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs hne
  exact_mod_cast h1

private lemma sq_le_two_pow : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m
  | 0, h => by omega
  | n + 1, h => by
    rcases eq_or_lt_of_le h with h4 | hlt
    · rw [← h4]; norm_num
    · have hn : 4 ≤ n := Nat.le_of_lt_succ hlt
      have ih : n ^ 2 ≤ 2 ^ n := sq_le_two_pow n hn
      have hlin : 2 * n + 1 ≤ n ^ 2 := by nlinarith
      calc
        (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
        _ ≤ n ^ 2 + n ^ 2 := by omega
        _ = 2 * n ^ 2 := by ring
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by ring

/-- Specializing `AbcInequalityRelative.RelativeForm` to the base field `k = ℚ` yields
`AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree` verbatim. -/
theorem sharpInequalityFixedDegree_of_abcRelative
    (h : AbcInequalityRelative.RelativeForm) :
    AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree := by
  intro d n F _ _ hd x hx0 hx1
  have hrel := h d n ℚ F hd x hx0 hx1
  have hdiscr : Real.log |(NumberField.discr ℚ : ℝ)| = 0 := by
    simp
  have hrank : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  simpa [AbcInequalityFields.AbcStatement.SharpInequalityAt,
    AbcInequalityFields.AbcStatement.absoluteLogHeight,
    AbcInequalityFields.AbcStatement.logarithmicRadical,
    AbcInequalityRelative.AbcStatement.absoluteLogHeight,
    AbcInequalityRelative.AbcStatement.logarithmicRadical,
    hd, hdiscr, hrank] using hrel

/-- `SharpInequalityFixedDegree` implies `SharpInequalityAllDegrees` via elementary
monotonicity of the explicit double/triple-exponential constants. -/
theorem sharpInequalityAllDegrees_of_fixedDegree
    (h : AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree) :
    AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees := by
  intro d n F _ _ hd x hx0 hx1
  have hfix := h d n F hd x hx0 hx1
  refine hfix.trans ?_
  have hexp :
      (d + 3).factorial ^ 160 * (n + 2) ^ 2 ≤
        2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) := by
    cases d with
    | zero =>
      set A : ℕ := Nat.factorial 3 ^ 80 * (n + 2)
      have hA4 : 4 ≤ A := by
        have h6 : 6 ≤ Nat.factorial 3 ^ 80 := by
          have h3 : 6 ≤ Nat.factorial 3 := by decide
          calc
            6 = 6 ^ 1 := by norm_num
            _ ≤ Nat.factorial 3 ^ 1 := Nat.pow_le_pow_left h3 1
            _ ≤ Nat.factorial 3 ^ 80 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have hn2 : 1 ≤ n + 2 := by omega
        calc
          4 ≤ 6 := by norm_num
          _ = 6 * 1 := by ring
          _ ≤ Nat.factorial 3 ^ 80 * (n + 2) := Nat.mul_le_mul h6 hn2
      have hEq : Nat.factorial 3 ^ 160 * (n + 2) ^ 2 = A ^ 2 := by
        dsimp [A]; ring
      simpa [hEq] using sq_le_two_pow A hA4
    | succ d =>
      have h1 : (d + 1 + 3).factorial ^ 160 ≤
          (d + 1 + 3).factorial ^ (80 * (d + 1 + 1)) :=
        Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega)
      have h2 : (n + 2) ^ 2 ≤ (n + 2) ^ (d + 1 + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hmul : (d + 1 + 3).factorial ^ 160 * (n + 2) ^ 2 ≤
          (d + 1 + 3).factorial ^ (80 * (d + 1 + 1)) * (n + 2) ^ (d + 1 + 1) :=
        Nat.mul_le_mul h1 h2
      exact hmul.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hnat :
      2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) ≤
        2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hexp)
  have hreal :
      ((2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ) ≤
        ((2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact add_le_add_right hreal _

/-- `AbcInequalityRelative.AllDegrees` (`SlopeOneExplicit`) directly implies
`AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree`. -/
theorem inequalityFixedDegree_of_slopeOne
    (h : AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit) :
    AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree := by
  intro t F _ _ x hx0 hx1
  have hsl := h t F x hx0 hx1
  have htower :
      AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (t + 2)) =
        2 ^ 2 ^ (2 ^ 16 * (t + 2)) := rfl
  have hB_le : 2 ^ (2 ^ 13 * (t + 2)) ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 : 2 ^ 13 * (t + 2) ≤ 2 ^ 16 * (t + 2) :=
      Nat.mul_le_mul_right _ (by norm_num)
    exact h1.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hB_le_real :
      ((2 ^ (2 ^ 13 * (t + 2)) : ℕ) : ℝ) ≤
        ((2 ^ 2 ^ (2 ^ 16 * (t + 2)) : ℕ) : ℝ) := by
    exact_mod_cast hB_le
  have hdiscr_nonneg : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F :=
    div_nonneg (log_abs_discr_nonneg F) (Nat.cast_nonneg _)
  have hmul :
      ((2 ^ (2 ^ 13 * (t + 2)) : ℕ) : ℝ) *
          (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F) ≤
        ((2 ^ 2 ^ (2 ^ 16 * (t + 2)) : ℕ) : ℝ) *
          (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F) :=
    mul_le_mul_of_nonneg_right hB_le_real hdiscr_nonneg
  rw [htower, mul_add, ← add_assoc]
  have hsl' :
      AbcInequalityFields.AbcStatement.absoluteLogHeight x ≤
        (1 + 1 / ((t : ℝ) + 1)) * AbcInequalityFields.AbcStatement.logarithmicRadical x +
          ((2 ^ (2 ^ 13 * (t + 2)) : ℕ) : ℝ) *
            (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F) +
          ((2 ^ 2 ^ (2 ^ 16 * (t + 2)) : ℕ) : ℝ) *
            (1 + Real.log (Module.finrank ℚ F)) ^ (2 ^ (2 ^ 13 * (t + 2))) := hsl
  exact hsl'.trans (add_le_add_left (add_le_add_right hmul _) _)

/-- Full `Statement → Statement` reduction:
`AbcInequalityRelative.Statement` implies `AbcInequalityFields.Statement`. -/
theorem abcFields_of_abcRelative
    (h : AbcInequalityRelative.Statement) :
    AbcInequalityFields.Statement := by
  have hfix := sharpInequalityFixedDegree_of_abcRelative h.1
  exact ⟨sharpInequalityAllDegrees_of_fixedDegree hfix, hfix,
    inequalityFixedDegree_of_slopeOne h.2.2⟩

end AbcRelativeToFields

section AbcFieldsToRationals

private lemma map_asIdeal_rat_eq_span_absNorm (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom =
      Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)} := by
  let e := Rat.ringOfIntegersEquiv
  obtain ⟨z, hz⟩ := Submodule.IsPrincipal.principal (v.asIdeal.map e.toRingHom)
  have hspan_z : v.asIdeal.map e.toRingHom = Ideal.span {z} := by
    simpa [Submodule.span_singleton_eq_range] using hz
  have hcard_eq : Ideal.absNorm v.asIdeal = z.natAbs := by
    have h1 : Ideal.absNorm v.asIdeal = Nat.card (𝓞 ℚ ⧸ v.asIdeal) := Ideal.absNorm_apply v.asIdeal
    have h2 : (𝓞 ℚ ⧸ v.asIdeal) ≃+* (ℤ ⧸ v.asIdeal.map e.toRingHom) :=
      Ideal.quotientEquiv v.asIdeal (v.asIdeal.map e.toRingHom) e rfl
    have h3 : (ℤ ⧸ Ideal.span {z}) ≃+* ZMod z.natAbs := Int.quotientSpanEquivZMod z
    rw [h1, Nat.card_congr h2.toEquiv, hspan_z, Nat.card_congr h3.toEquiv, Nat.card_zmod]
  rw [hspan_z, hcard_eq]
  exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs z)

private lemma absNorm_heightOneSpectrum_rat_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.Prime (Ideal.absNorm v.asIdeal) := by
  let e := Rat.ringOfIntegersEquiv
  let I : Ideal ℤ := v.asIdeal.map e.toRingHom
  have hIprime : I.IsPrime := Ideal.map_isPrime_of_equiv e
  have hIne : I ≠ ⊥ := by
    intro hbot
    apply v.ne_bot
    have := congrArg (Ideal.map e.symm.toRingHom) hbot
    simpa [I, Ideal.map_map] using this
  have hspan : I = Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)} :=
    map_asIdeal_rat_eq_span_absNorm v
  have hne0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    intro h0
    apply hIne
    rw [hspan, h0, Ideal.span_singleton_zero]
  have hz_prime : Prime ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) := by
    rw [← Ideal.span_singleton_prime hne0, ← hspan]
    exact hIprime
  simpa using Int.prime_iff_natAbs_prime.mp hz_prime

private lemma absNorm_heightOneSpectrum_rat_injective :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) := by
  intro v₁ v₂ h
  apply HeightOneSpectrum.ext
  let e := Rat.ringOfIntegersEquiv
  suffices hmap : v₁.asIdeal.map e.toRingHom = v₂.asIdeal.map e.toRingHom by
    have := congrArg (Ideal.map e.symm.toRingHom) hmap
    simpa [Ideal.map_map] using this
  dsimp only at h
  rw [map_asIdeal_rat_eq_span_absNorm v₁, map_asIdeal_rat_eq_span_absNorm v₂, h]

private lemma absNorm_dvd_of_valuation_natCast_lt_one (v : HeightOneSpectrum (𝓞 ℚ))
    {m : ℕ} (hm : v.valuation ℚ (m : ℚ) < 1) :
    Ideal.absNorm v.asIdeal ∣ m := by
  have hcast : (m : ℚ) = algebraMap (𝓞 ℚ) ℚ (m : 𝓞 ℚ) := by simp
  have hm_mem : (m : 𝓞 ℚ) ∈ v.asIdeal := by
    rw [hcast, HeightOneSpectrum.valuation_of_algebraMap] at hm
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v (m : 𝓞 ℚ)).mp hm
  have hmem_map : (m : ℤ) ∈ v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom := by
    have h1 := Ideal.mem_map_of_mem Rat.ringOfIntegersEquiv.toRingHom hm_mem
    simpa using h1
  rw [map_asIdeal_rat_eq_span_absNorm v, Ideal.mem_span_singleton] at hmem_map
  exact Int.ofNat_dvd.mp hmem_map

private lemma valuation_natCast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℕ) :
    v.valuation ℚ (m : ℚ) ≤ 1 := by
  have hcast : (m : ℚ) = algebraMap (𝓞 ℚ) ℚ (m : 𝓞 ℚ) := by simp
  rw [hcast, HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one (m : 𝓞 ℚ)

private lemma log_radical_rat_le {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) :
    AbcInequalityFields.AbcStatement.logarithmicRadical ((c : ℚ) / (a : ℚ)) ≤
      Real.log (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) := by
  have hc : 0 < c := by omega
  have hrank : (Module.finrank ℚ ℚ : ℝ) = 1 := by simp
  rw [AbcInequalityFields.AbcStatement.logarithmicRadical, hrank, div_one]
  set P : HeightOneSpectrum (𝓞 ℚ) → Prop := fun v =>
    v.valuation ℚ ((c : ℚ) / (a : ℚ)) ≠ 1 ∨ v.valuation ℚ ((c : ℚ) / (a : ℚ) - 1) ≠ 1
  have hsub : ∀ v : HeightOneSpectrum (𝓞 ℚ), P v →
      Ideal.absNorm v.asIdeal ∈ (a * b * c).primeFactors := by
    intro v hv
    have hp : Nat.Prime (Ideal.absNorm v.asIdeal) := absNorm_heightOneSpectrum_rat_prime v
    have hne0 : a * b * c ≠ 0 := by positivity
    rw [Nat.mem_primeFactors]
    refine ⟨hp, ?_, hne0⟩
    have hxsub : (c : ℚ) / (a : ℚ) - 1 = (b : ℚ) / (a : ℚ) := by
      have ha' : (a : ℚ) ≠ 0 := by positivity
      have habc' : (a : ℚ) + (b : ℚ) = (c : ℚ) := by exact_mod_cast habc
      field_simp
      linarith
    have hdiv_or : v.valuation ℚ (a : ℚ) < 1 ∨ v.valuation ℚ (b : ℚ) < 1 ∨
        v.valuation ℚ (c : ℚ) < 1 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨ha1, hb1, hc1⟩ := hnot
      have hae : v.valuation ℚ (a : ℚ) = 1 := le_antisymm (valuation_natCast_le_one v a) ha1
      have hbe : v.valuation ℚ (b : ℚ) = 1 := le_antisymm (valuation_natCast_le_one v b) hb1
      have hce : v.valuation ℚ (c : ℚ) = 1 := le_antisymm (valuation_natCast_le_one v c) hc1
      rcases hv with h1 | h2
      · exact h1 (by simp [map_div₀, hce, hae])
      · rw [hxsub] at h2
        exact h2 (by simp [map_div₀, hbe, hae])
    rcases hdiv_or with ha_lt | hb_lt | hc_lt
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (absNorm_dvd_of_valuation_natCast_lt_one v ha_lt) b) c
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (absNorm_dvd_of_valuation_natCast_lt_one v hb_lt) a) c
    · exact dvd_mul_of_dvd_right (absNorm_dvd_of_valuation_natCast_lt_one v hc_lt) (a * b)
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 ℚ) | P v}.Finite := by
    refine Set.Finite.of_finite_image (s := {v | P v}) (f := fun v => Ideal.absNorm v.asIdeal) ?_
      (absNorm_heightOneSpectrum_rat_injective.injOn)
    exact ((a * b * c).primeFactors.finite_toSet).subset (fun p ⟨v, hv, hp⟩ => hp ▸ hsub v hv)
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := hfin.toFinset
  have hsum_eq :
      (∑ᶠ (v : HeightOneSpectrum (𝓞 ℚ)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)) =
        ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hPv : P v := hfin.mem_toFinset.mp hv
      simp [hPv]
    · intro v hv
      simp only [Function.mem_support] at hv
      by_cases hPv : P v
      · exact hfin.mem_toFinset.mpr hPv
      · simp [hPv] at hv
  rw [hsum_eq]
  have himg_sub : S.image (fun v => Ideal.absNorm v.asIdeal) ⊆ (a * b * c).primeFactors := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
    exact hsub v (hfin.mem_toFinset.mp hv)
  have hsum_le :
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤
        ∑ p ∈ (a * b * c).primeFactors, Real.log (p : ℝ) := by
    rw [← Finset.sum_image (f := fun p : ℕ => Real.log (p : ℝ))
      (fun v₁ _ v₂ _ h => absNorm_heightOneSpectrum_rat_injective h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun p hp _ => ?_
    have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    exact Real.log_nonneg hp1
  refine hsum_le.trans (le_of_eq ?_)
  rw [AbcInequalityRationals.AbcStatement.naturalRadical, Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma absoluteLogHeight_rat_div {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (habc : a + b = c) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight ((c : ℚ) / (a : ℚ)) = Real.log (c : ℝ) := by
  have hrank : (Module.finrank ℚ ℚ : ℝ) = 1 := by simp
  rw [AbcInequalityFields.AbcStatement.absoluteLogHeight, hrank, div_one,
    Rat.logHeight₁_eq_log_max]
  have hcop_ca : c.Coprime a := by
    rw [← habc]
    exact (Nat.coprime_self_add_left.mpr hcop.symm)
  have hnum_den : ((c : ℚ) / (a : ℚ)).num = c ∧ ((c : ℚ) / (a : ℚ)).den = a := by
    have ha_int : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
    have hcop_int : (c : ℤ).natAbs.Coprime (a : ℤ).natAbs := by simpa using hcop_ca
    have hnum := Rat.num_div_eq_of_coprime ha_int hcop_int
    have hden := Rat.den_div_eq_of_coprime ha_int hcop_int
    exact ⟨by simpa using hnum, by exact_mod_cast (by simpa using hden : (((c : ℚ) / (a : ℚ)).den : ℤ) = (a : ℤ))⟩
  rw [hnum_den.1, hnum_den.2, Int.natAbs_natCast, max_eq_left (by omega)]

private lemma exp_tower_two_le_tower_three (k : ℕ) :
    Real.exp (AbcInequalityFields.AbcStatement.tower 2 k : ℕ) ≤
      (AbcInequalityRationals.AbcStatement.tower 3 (k + 1) : ℕ) := by
  set C : ℕ := AbcInequalityFields.AbcStatement.tower 2 k
  have he4 : Real.exp 1 ≤ (4 : ℝ) := by
    have h := Real.exp_one_lt_d9
    linarith
  have hexp : Real.exp (C : ℝ) ≤ (2 : ℝ) ^ (2 * C) := by
    calc
      Real.exp (C : ℝ) = (Real.exp 1) ^ C := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (4 : ℝ) ^ C := pow_le_pow_left₀ (Real.exp_pos 1).le he4 C
      _ = (2 : ℝ) ^ (2 * C) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  refine hexp.trans ?_
  have h2C : 2 * C ≤ AbcInequalityFields.AbcStatement.tower 2 (k + 1) := by
    change 2 * 2 ^ 2 ^ k ≤ 2 ^ 2 ^ (k + 1)
    rw [show 2 * 2 ^ 2 ^ k = 2 ^ (2 ^ k + 1) by ring]
    apply Nat.pow_le_pow_right (by norm_num)
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ']
    omega
  have hpow : 2 ^ (2 * C) ≤ AbcInequalityRationals.AbcStatement.tower 3 (k + 1) := by
    change 2 ^ (2 * C) ≤ 2 ^ 2 ^ 2 ^ (k + 1)
    exact Nat.pow_le_pow_right (by norm_num) h2C
  exact_mod_cast hpow

/-- `AbcInequalityFields.Statement` implies the rational ABC inequality for every `ε = 1 / (n + 1)`
with explicit triple-exponential constant `tower 3 (2 ^ 16 * (n + 2) + 1)`.
(Compare `AbcInequalityRationals.Statement`, which asks for the smaller constant
`tower 3 (12 * n + 90)`.) -/
theorem abcRationals_explicit_of_abcFields
    (h : AbcInequalityFields.Statement) :
    ∀ n : ℕ, AbcInequalityRationals.AbcStatement.NaturalInequalityAt
      (1 / ((n : ℝ) + 1))
      (AbcInequalityRationals.AbcStatement.tower 3 (2 ^ 16 * (n + 2) + 1) : ℕ) := by
  intro n a b c ha hb hcop habc
  have hc : 0 < c := by omega
  have hx0 : ((c : ℚ) / (a : ℚ)) ≠ 0 := by positivity
  have hx1 : ((c : ℚ) / (a : ℚ)) ≠ 1 := by
    intro h1
    have ha' : (a : ℚ) ≠ 0 := by positivity
    rw [div_eq_one_iff_eq ha'] at h1
    have : c = a := by exact_mod_cast h1
    omega
  have hineq := h.2.2 n ℚ ((c : ℚ) / (a : ℚ)) hx0 hx1
  have hdiscr : Real.log |(NumberField.discr ℚ : ℝ)| = 0 := by
    simp
  have hrank : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  rw [absoluteLogHeight_rat_div ha hb hcop habc, hdiscr, hrank] at hineq
  simp only [Nat.cast_one, div_one, Real.log_one, add_zero, one_pow, zero_add,
    mul_one] at hineq
  have hrad := log_radical_rat_le ha hb habc
  have hε_nonneg : (0 : ℝ) ≤ 1 + 1 / ((n : ℝ) + 1) := by positivity
  have hlog :
      Real.log (c : ℝ) ≤
        (1 + 1 / ((n : ℝ) + 1)) *
          Real.log (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) +
          (AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (n + 2)) : ℕ) :=
    hineq.trans (add_le_add_left (mul_le_mul_of_nonneg_left hrad hε_nonneg) _)
  have hrad_pos : (0 : ℝ) < (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) := by
    have hprod_pos : 0 < AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) := by
      unfold AbcInequalityRationals.AbcStatement.naturalRadical
      exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact_mod_cast hprod_pos
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity), Real.exp_add, mul_comm (1 + 1 / ((n : ℝ) + 1)),
    ← Real.rpow_def_of_pos hrad_pos, mul_comm] at hexp
  refine hexp.trans ?_
  exact mul_le_mul_of_nonneg_right (exp_tower_two_le_tower_three (2 ^ 16 * (n + 2)))
    (Real.rpow_nonneg hrad_pos.le _)

/-- Composing `abcFields_of_abcRelative` and `abcRationals_explicit_of_abcFields`. -/
theorem abcRationals_explicit_of_abcRelative
    (h : AbcInequalityRelative.Statement) :
    ∀ n : ℕ, AbcInequalityRationals.AbcStatement.NaturalInequalityAt
      (1 / ((n : ℝ) + 1))
      (AbcInequalityRationals.AbcStatement.tower 3 (2 ^ 16 * (n + 2) + 1) : ℕ) :=
  abcRationals_explicit_of_abcFields (abcFields_of_abcRelative h)

end AbcFieldsToRationals

end Reductions.Curves

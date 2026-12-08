import StatementsOnly.FueterPolyaConjecture
import StatementsOnly.FueterPolyaExplicit
import StatementsOnly.PolynomialValues
import StatementsOnly.FourTermEquation

/-!
# Conditional Reductions: FueterPolyaConjecture, FueterPolyaExplicit, PolynomialValues, FourTermEquation

1. `fueterPolyaConjecture_ratInjective_of_fueterPolyaExplicit`:
   `FueterPolyaExplicit.Statement → FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective (24 + 2 * termsConst)`
2. `fueterPolyaConjecture_notOntoNat_of_polynomialValues`:
   `PolynomialValues.Statement → FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat`
3. `fueterPolyaConjecture_pairingUnique_of_polynomialValues`:
   `PolynomialValues.Statement → FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique`
4. `fueterPolyaConjecture_ratInjective_exists_of_fourTermEquation`:
   `FourTermEquation.Statement → ∃ N₀ : ℕ, FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective N₀`
-/

namespace Reductions.Diophantine

/-! ## 1. `FueterPolyaExplicit.Statement → FueterPolyaConjecture.RatInjective` -/

private lemma two_pow_le_comparisonConstantDiagonal (k : ℕ) (hk : 1 ≤ k) :
    2 ^ k ≤ FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal k := by
  unfold FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal
    FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant
  set b := k ^ 2
  set E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  set Ab := 4 * k * (5 + (b + 2) * E + 2 * b)
  set H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * k ^ 2)
  set Y := 7 * k * H * b * E ^ 3 * Ab ^ 2
  have hb : k ≤ b := by
    have : k * 1 ≤ k * k := Nat.mul_le_mul_left k hk
    simpa [b, sq] using this
  have hb1 : 1 ≤ b := le_trans hk hb
  have h2b_ge_2 : 2 ≤ 2 * b := by omega
  have hpow_le_E : 2 ^ k ≤ E := by
    have h1 : 2 ^ k ≤ (2 * b) ^ b := by
      calc 2 ^ k ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
        _ ≤ (2 * b) ^ b := Nat.pow_le_pow_left h2b_ge_2 b
    have h2 : (2 * b) ^ b ≤ 10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1 := by
      have hc : 1 ≤ 10 ^ 4 * b ^ 2 := Nat.mul_pos (by norm_num) (Nat.pow_pos hb1)
      have hmul : (2 * b) ^ b ≤ (10 ^ 4 * b ^ 2) * (2 * b) ^ b := Nat.le_mul_of_pos_left _ hc
      have hmul2 : (10 ^ 4 * b ^ 2 * (2 * b) ^ b) ≤ (10 ^ 4 * b ^ 2 * (2 * b) ^ b) * k :=
        Nat.le_mul_of_pos_right _ hk
      omega
    have h3 : 1 ≤ 100 * (b + 1) * k :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos b)) hk
    exact le_trans h1 (le_trans h2 (Nat.le_mul_of_pos_left _ h3))
  have hE1 : 1 ≤ E := le_trans (Nat.one_le_pow k 2 (by norm_num)) hpow_le_E
  have hAb1 : 1 ≤ Ab :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) hk) (by omega)
  have hH_ge_E : E ≤ H := by
    have h1 : E ≤ 3 ^ (25 + b) * E ^ (b + 2) := by
      have h3p : 1 ≤ 3 ^ (25 + b) := Nat.one_le_pow _ _ (by norm_num)
      have hEp : E ≤ E ^ (b + 2) := Nat.le_self_pow (by omega) E
      exact le_trans hEp (Nat.le_mul_of_pos_left _ h3p)
    have h8k : 1 ≤ 8 * k ^ 2 := Nat.mul_pos (by norm_num) (Nat.pow_pos hk)
    exact le_trans h1 (Nat.le_self_pow (by omega) _)
  have hY_ge_E : E ≤ Y := by
    have hpos : 1 ≤ 7 * k := Nat.mul_pos (by norm_num) hk
    have hE3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE1
    have hAb2 : 1 ≤ Ab ^ 2 := Nat.one_le_pow _ _ hAb1
    have h1 : H ≤ 7 * k * H := Nat.le_mul_of_pos_left _ hpos
    have h2 : 7 * k * H ≤ 7 * k * H * b := Nat.le_mul_of_pos_right _ hb1
    have h3 : 7 * k * H * b ≤ 7 * k * H * b * E ^ 3 := Nat.le_mul_of_pos_right _ hE3
    have h4 : 7 * k * H * b * E ^ 3 ≤ 7 * k * H * b * E ^ 3 * Ab ^ 2 := Nat.le_mul_of_pos_right _ hAb2
    exact le_trans hH_ge_E (le_trans h1 (le_trans h2 (le_trans h3 h4)))
  have hY_le_res : Y ≤ 100 * b * k * E ^ 3 * Ab * Y ^ (2 * b) + 100 := by
    have hpre : 1 ≤ 100 * b * k * E ^ 3 * Ab := by
      have hE3 : 1 ≤ E ^ 3 := Nat.one_le_pow _ _ hE1
      have h1 : 1 ≤ 100 * b * k := Nat.mul_pos (Nat.mul_pos (by norm_num) hb1) hk
      have h2 : 1 ≤ 100 * b * k * E ^ 3 := Nat.mul_pos h1 hE3
      exact Nat.mul_pos h2 hAb1
    have hYp : Y ≤ Y ^ (2 * b) := Nat.le_self_pow (by omega) Y
    have hmul : Y ^ (2 * b) ≤ (100 * b * k * E ^ 3 * Ab) * Y ^ (2 * b) :=
      Nat.le_mul_of_pos_left _ hpre
    omega
  exact le_trans hpow_le_E (le_trans hY_ge_E hY_le_res)

private lemma tower6_le_constantZero (z m : ℕ) (hz : z ≤ 421) (hm : 1 ≤ m) :
    (fun x : ℕ => 2 ^ x)^[6] z ≤ FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero m := by
  unfold FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero
    FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant
    FueterPolyaConjecture.Arithmetic.BoundConstants.constantH
    FueterPolyaConjecture.Arithmetic.BoundConstants.constantC
    FueterPolyaConjecture.Arithmetic.BoundConstants.constantM
    FueterPolyaConjecture.Arithmetic.BoundConstants.auxiliaryConstant
    FueterPolyaConjecture.Arithmetic.ConstantTuple.constantSizeC
  set k0 := 1000 * m ^ 8
  set c := 2 ^ 2 ^ 2 ^ (k0 + 4)
  set D := FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal (20 * c ^ 4)
  set P := 2 ^ 2 ^ (100000 * (2 * c * D) + 100000)
  have hk0 : z ≤ k0 + 4 := by
    have hm8 : 1 ≤ m ^ 8 := Nat.one_le_pow 8 m hm
    dsimp [k0]; omega
  have hc_ge : 2 ^ 2 ^ 2 ^ z ≤ c :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) hk0))
  have hc1 : 1 ≤ c := Nat.one_le_pow _ _ (by norm_num)
  have h20c4 : c ≤ 20 * c ^ 4 := by
    have h1 : c ≤ c ^ 4 := Nat.le_self_pow (by norm_num) c
    omega
  have hD_ge : 2 ^ c ≤ D := by
    calc 2 ^ c ≤ 2 ^ (20 * c ^ 4) := Nat.pow_le_pow_right (by norm_num) h20c4
      _ ≤ D := two_pow_le_comparisonConstantDiagonal (20 * c ^ 4) (by omega)
  have hP_ge : 2 ^ 2 ^ 2 ^ c ≤ P := by
    have h1 : 2 ^ c ≤ 100000 * (2 * c * D) + 100000 := by
      have h2c : 1 ≤ 2 * c := by omega
      have hD_le : D ≤ 2 * c * D := Nat.le_mul_of_pos_left _ h2c
      omega
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h1)
  have hT6_eq : (fun x : ℕ => 2 ^ x)^[6] z = 2 ^ 2 ^ 2 ^ (2 ^ 2 ^ 2 ^ z) := rfl
  have hT6_le_P : (fun x : ℕ => 2 ^ x)^[6] z ≤ P := by
    rw [hT6_eq]
    exact le_trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc_ge))) hP_ge
  have hP_le_out : P ≤ (10 ^ 4 * m ^ 8 * ((P + 1) * c + 1)) ^ 2 := by
    have h1 : P ≤ (P + 1) * c + 1 := by
      have : P + 1 ≤ (P + 1) * c := Nat.le_mul_of_pos_right _ hc1
      omega
    have hm8 : 1 ≤ m ^ 8 := Nat.one_le_pow 8 m hm
    have h2 : (P + 1) * c + 1 ≤ 10 ^ 4 * m ^ 8 * ((P + 1) * c + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans h1 (le_trans h2 (Nat.le_self_pow (by norm_num) _))
  exact le_trans hT6_le_P hP_le_out

private lemma tower6_le_kappa41 (z N q d t u : ℕ) (hz : z ≤ 421) :
    (fun x : ℕ => 2 ^ x)^[6] z ≤ FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 N q d t u := by
  unfold FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41
    FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa30
    FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29
    FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa31
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine le_trans ?_ (Nat.le_add_right _ 1)
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine le_trans ?_ (Nat.le_add_right _ 1)
  apply tower6_le_constantZero z _ hz
  unfold FueterPolyaConjecture.Arithmetic.blockSize
    FueterPolyaConjecture.Arithmetic.kappa1
    FueterPolyaConjecture.Arithmetic.normFormConstant
    FueterPolyaConjecture.Arithmetic.primitiveElementConstant
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma tower6_le_kappa38_kappa37 (z n d t : ℕ) (hn : 1 ≤ n)
    (ht : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (hht : ∀ N q d' t' u', (fun x : ℕ => 2 ^ x)^[6] z ≤ ht N q d' t' u')
    (C₃ Cₑ C₇ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ) :
    (fun x : ℕ => 2 ^ x)^[6] z ≤
      FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 ht C₃ Cₑ C₇ Cₚ n d t := by
  unfold FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39
    FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa38
    FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa37
  refine le_trans ?_ (Nat.le_add_right _ _)
  have h1 : 1 ≤ 8 * n ^ 2 * (t + 1) *
      ((C₃ n (n + 1) d + C₇ n (n + 1) d + Cₚ d + 1) * (0 + 1) * (n + (n + 1) + 1) *
        (d + 1) * ((n + 1) ^ n + 1)) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ h1)
  refine le_trans ?_ (Nat.le_add_right _ 1)
  have h2 : 1 ≤ (C₃ n (n + 1) d + Cₑ n (n + 1) d + 1) * (n + (n + 1) + 2) ^ 2 * (d + 1) *
      (n.factorial + 1) * (n ^ 2 * (t + 1) - 1 + 1) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ h2)
  refine le_trans ?_ (Nat.le_add_left _ 1)
  have hmem0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr hn
  refine le_trans (hht (n.choose 0) ((n + 1) ^ n) d
    (2 * (n + (n + 1) + 1) * (n ^ 2 * (t + 1) - 1 + 1) - 1)
    (2 * (n + 1) ^ n * n ^ 2 * (n + (n + 1) + 1) * (t + 1) - 1)) ?_
  exact Finset.single_le_sum (f := fun k => ht (n.choose k) ((n + 1) ^ n) d
      (2 * (n + (n + 1) + 1) * (n ^ 2 * (t + 1) - 1 + 1) - 1)
      (2 * (n + 1) ^ n * n ^ 2 * (n + (n + 1) + 1) * (t + 1) - 1))
    (fun _ _ => Nat.zero_le _) hmem0

private lemma le_sumOfTwoBounds (m : ℕ) (A : ℕ → ℕ → ℕ → ℕ) (h : m ≤ A 2 1 0) :
    m ≤ FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.sumOfTwoBounds A :=
  le_trans h (Nat.le_add_right _ _)

private lemma le_kappa40 (m : ℕ) (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ)
    (h : m ≤ A n d ((t + 1) * (n.choose 2 + 1))) :
    m ≤ FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa40 A n d t :=
  le_trans h (Nat.le_add_right _ _)

private lemma tower6_le_termsConst (z : ℕ) (hz : z ≤ 421) :
    (fun x : ℕ => 2 ^ x)^[6] z ≤
      24 + 2 * FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst := by
  have hle : (fun x : ℕ => 2 ^ x)^[6] z ≤
      FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst := by
    apply le_sumOfTwoBounds
    apply le_kappa40
    exact tower6_le_kappa38_kappa37 z 2 1 ((0 + 1) * (Nat.choose 2 2 + 1)) (by norm_num)
      FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41
      (fun N q d' t' u' => tower6_le_kappa41 z N q d' t' u' hz)
      FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa34
      (FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa33 FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa32)
      (FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa35 FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa34)
      FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa36
  exact le_trans hle (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) (Nat.le_add_left _ 24))

theorem fueterPolyaConjecture_ratInjective_of_fueterPolyaExplicit
    (hExp : FueterPolyaExplicit.Statement) :
    FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective
      (24 + 2 * FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst) := by
  intro n hodd hgt
  exact hExp n hodd (le_trans (tower6_le_termsConst 421 le_rfl) (le_of_lt hgt))

/-! ## 2. `PolynomialValues.Statement → FueterPolyaConjecture.NotOntoNat` -/

private lemma integerEvaluation_eq (f : PolynomialValues.Arithmetic.Deduction.BinaryValues.BinaryPolynomial)
    (z : ℤ × ℤ) :
    PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation f z =
      FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.integerEvaluation f z := rfl

private lemma not_nat_subset_of_landauFew
    (f : PolynomialValues.Arithmetic.Deduction.BinaryValues.BinaryPolynomial)
    (hL : PolynomialValues.Arithmetic.Deduction.BinaryValues.LandauFew f)
    (hsub : Set.range (Nat.cast : ℕ → ℚ) ⊆
      Set.range (PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation f)) :
    False := by
  rcases hL with ⟨C, hC⟩
  set K : ℝ := max C 1
  have hCK : C ≤ K := le_max_left _ _
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (Real.exp ((K + 1) ^ 2)))
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hm)
  have hm_exp : Real.exp ((K + 1) ^ 2) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog : (K + 1) ^ 2 < Real.log (m : ℝ) := by
    rw [← Real.log_exp ((K + 1) ^ 2)]
    exact Real.log_lt_log (Real.exp_pos _) hm_exp
  have hsqrt : K + 1 < Real.sqrt (Real.log (m : ℝ)) := by
    have hsq : Real.sqrt ((K + 1) ^ 2) < Real.sqrt (Real.log (m : ℝ)) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) hlog
    have hK1 : 0 ≤ K + 1 := by linarith [le_max_right C (1 : ℝ)]
    rwa [Real.sqrt_sq hK1] at hsq
  have hsqrt_pos : 0 < Real.sqrt (Real.log (m : ℝ)) := by linarith [le_max_right C (1 : ℝ)]
  set T : Finset ℚ := (Finset.range (m + 1)).image (Nat.cast : ℕ → ℚ)
  have hTcard : T.card = m + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hTmem : ∀ r ∈ T,
      r ∈ Set.range (PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation f) ∧
        |(r : ℝ)| ≤ (m : ℝ) := by
    intro r hr
    rw [Finset.mem_image] at hr
    rcases hr with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    refine ⟨hsub ⟨k, rfl⟩, ?_⟩
    rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
    exact_mod_cast Nat.le_of_lt_succ hk
  have hbound := hC (m : ℝ) hm2 T hTmem
  rw [hTcard] at hbound
  have hstep : C * (m : ℝ) / Real.sqrt (Real.log (m : ℝ)) < (m : ℝ) := by
    rw [div_lt_iff₀ hsqrt_pos]
    have h1 : C * (m : ℝ) ≤ K * (m : ℝ) := mul_le_mul_of_nonneg_right hCK (le_of_lt hm_pos)
    have h2 : K * (m : ℝ) < (m : ℝ) * Real.sqrt (Real.log (m : ℝ)) := by nlinarith
    linarith
  have hm_lt : ((m + 1 : ℕ) : ℝ) > (m : ℝ) := by push_cast; linarith
  linarith

theorem fueterPolyaConjecture_notOntoNat_of_polynomialValues
    (hPV : PolynomialValues.Statement) :
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.NotOntoNat := by
  intro f hrange
  have hbdd : BddBelow (Set.range (PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation f)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨z, rfl⟩
    have hmem : FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.integerEvaluation f z ∈
        Set.range (Nat.cast : ℕ → ℚ) := by
      rw [← hrange]; exact ⟨z, rfl⟩
    rcases hmem with ⟨n, hn⟩
    rw [integerEvaluation_eq, ← hn]
    exact Nat.cast_nonneg n
  have hL := hPV.1 f hbdd
  have hsub : Set.range (Nat.cast : ℕ → ℚ) ⊆
      Set.range (PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation f) := by
    intro y hy
    rw [← hrange] at hy
    exact hy
  exact not_nat_subset_of_landauFew f hL hsub

/-! ## 3. `PolynomialValues.Statement → FueterPolyaConjecture.PairingUnique` -/

private lemma mem_sector_zero_pi_div_two_iff (x y : ℝ) :
    (x, y) ∈ PolynomialValues.Arithmetic.Deduction.AnySector.sector 0 (Real.pi / 2) ↔
      0 ≤ x ∧ 0 ≤ y := by
  unfold PolynomialValues.Arithmetic.Deduction.AnySector.sector
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨r, θ, hr, h0, hpi, rfl, rfl⟩
    exact ⟨mul_nonneg hr (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩),
      mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))⟩
  · rintro ⟨hx, hy⟩
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨y, Real.pi / 2, hy, by linarith [Real.pi_pos], le_rfl, ?_, ?_⟩
      · simp [Real.cos_pi_div_two]
      · simp [Real.sin_pi_div_two]
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      set r := Real.sqrt (x ^ 2 + y ^ 2)
      set θ := Real.arctan (y / x)
      have hθ0 : 0 ≤ θ := Real.arctan_nonneg.mpr (div_nonneg hy (le_of_lt hxpos))
      have hθpi : θ ≤ Real.pi / 2 := le_of_lt (Real.arctan_lt_pi_div_two _)
      have h1 : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp
      have hsq : Real.sqrt (1 + (y / x) ^ 2) = r / x := by
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hxpos)]
      refine ⟨r, θ, Real.sqrt_nonneg _, hθ0, hθpi, ?_, ?_⟩
      · rw [Real.cos_arctan, hsq]
        have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        field_simp
      · rw [Real.sin_arctan, hsq]
        have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        field_simp

private lemma degree_two_of_pairing
    (hDeg : PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo)
    (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ)
    (hf : ∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) :
    f.totalDegree = 2 := by
  apply hDeg 0 (Real.pi / 2) f (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ hxy
    have hnn : 0 ≤ (x : ℝ) ∧ 0 ≤ (y : ℝ) := (mem_sector_zero_pi_div_two_iff _ _).mp hxy
    have hx : 0 ≤ x := by exact_mod_cast hnn.1
    have hy : 0 ≤ y := by exact_mod_cast hnn.2
    lift x to ℕ using hx
    lift y to ℕ using hy
    exact ⟨e (x, y), by simpa using (hf x y).symm⟩
  · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    have hnn₁ : 0 ≤ (x₁ : ℝ) ∧ 0 ≤ (y₁ : ℝ) := (mem_sector_zero_pi_div_two_iff _ _).mp h₁
    have hnn₂ : 0 ≤ (x₂ : ℝ) ∧ 0 ≤ (y₂ : ℝ) := (mem_sector_zero_pi_div_two_iff _ _).mp h₂
    have hx₁ : 0 ≤ x₁ := by exact_mod_cast hnn₁.1
    have hy₁ : 0 ≤ y₁ := by exact_mod_cast hnn₁.2
    have hx₂ : 0 ≤ x₂ := by exact_mod_cast hnn₂.1
    have hy₂ : 0 ≤ y₂ := by exact_mod_cast hnn₂.2
    lift x₁ to ℕ using hx₁
    lift y₁ to ℕ using hy₁
    lift x₂ to ℕ using hx₂
    lift y₂ to ℕ using hy₂
    have h1 := hf x₁ y₁
    have h2 := hf x₂ y₂
    have hnat : e (x₁, y₁) = e (x₂, y₂) := by
      have : (e (x₁, y₁) : ℝ) = (e (x₂, y₂) : ℝ) := by
        simpa only [Int.cast_natCast, h1, h2] using heq
      exact_mod_cast this
    have hp := e.injective hnat
    cases hp
    rfl
  · rintro _ ⟨n, rfl⟩
    obtain ⟨⟨x, y⟩, hxy⟩ := e.surjective n
    refine ⟨((x : ℤ), (y : ℤ)), ?_, ?_⟩
    · exact (mem_sector_zero_pi_div_two_iff _ _).mpr ⟨by positivity, by positivity⟩
    · simp only [Int.cast_natCast]
      rw [hf x y, hxy]

private lemma mvPoly_deg_le_two_eq (f : MvPolynomial (Fin 2) ℝ) (hdeg : f.totalDegree ≤ 2) :
    ∃ a b c d e' g : ℝ,
      f = MvPolynomial.C a * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C c * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C d * MvPolynomial.X 0 +
          MvPolynomial.C e' * MvPolynomial.X 1 +
          MvPolynomial.C g := by
  let m00 : Fin 2 →₀ ℕ := 0
  let m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let m02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  refine ⟨f.coeff m20, f.coeff m11, f.coeff m02, f.coeff m10, f.coeff m01, f.coeff m00, ?_⟩
  ext m
  have hsum : m 0 + m 1 = m.sum (fun _ k => k) := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  have h20 : MvPolynomial.C (f.coeff m20) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 =
      MvPolynomial.monomial m20 (f.coeff m20) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  have h11 : MvPolynomial.C (f.coeff m11) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 1 =
      MvPolynomial.monomial m11 (f.coeff m11) := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mul_monomial, mul_one]
  have h02 : MvPolynomial.C (f.coeff m02) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ 2 =
      MvPolynomial.monomial m02 (f.coeff m02) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  have h10 : MvPolynomial.C (f.coeff m10) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial m10 (f.coeff m10) := by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  have h01 : MvPolynomial.C (f.coeff m01) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial m01 (f.coeff m01) := by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  have h00 : MvPolynomial.C (f.coeff m00) = MvPolynomial.monomial m00 (f.coeff m00) := by
    rw [MvPolynomial.C_apply]
  rw [h20, h11, h02, h10, h01, h00]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MvPolynomial.coeff_monomial]
  by_cases hgt : 2 < m 0 + m 1
  · have hnot : m ∉ f.support := by
      intro hm
      have hle := MvPolynomial.le_totalDegree hm
      rw [← hsum] at hle
      omega
    have hcoeff0 : f.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hnot
    have hne : ∀ s : Fin 2 →₀ ℕ, s 0 + s 1 ≤ 2 → s ≠ m := by
      intro s hs heq; subst heq; omega
    have hm20 : m20 ≠ m := hne m20 (by simp [m20])
    have hm11 : m11 ≠ m := hne m11 (by simp [m11])
    have hm02 : m02 ≠ m := hne m02 (by simp [m02])
    have hm10 : m10 ≠ m := hne m10 (by simp [m10])
    have hm01 : m01 ≠ m := hne m01 (by simp [m01])
    have hm00 : m00 ≠ m := hne m00 (by simp [m00])
    simp [hcoeff0, hm20, hm11, hm02, hm10, hm01, hm00]
  · have hle : m 0 + m 1 ≤ 2 := by omega
    have hcases : m = m00 ∨ m = m10 ∨ m = m01 ∨ m = m20 ∨ m = m11 ∨ m = m02 := by
      have hm0 : m 0 = 0 ∨ m 0 = 1 ∨ m 0 = 2 := by omega
      have hm1 : m 1 = 0 ∨ m 1 = 1 ∨ m 1 = 2 := by omega
      rcases hm0 with h0 | h0 | h0 <;> rcases hm1 with h1 | h1 | h1
      · left; ext i; fin_cases i <;> simp [m00, h0, h1]
      · right; right; left; ext i; fin_cases i <;> simp [m01, h0, h1]
      · right; right; right; right; right; ext i; fin_cases i <;> simp [m02, h0, h1]
      · right; left; ext i; fin_cases i <;> simp [m10, h0, h1]
      · right; right; right; right; left; ext i; fin_cases i <;> simp [m11, h0, h1]
      · omega
      · right; right; right; left; ext i; fin_cases i <;> simp [m20, h0, h1]
      · omega
      · omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [m00, m10, m01, m20, m11, m02, Finsupp.ext_iff, Fin.forall_fin_two]

/-! ### Modular helper lemmas for degree-2 quadratic pairing classification -/

private lemma quad_count_le (A B C D E G : ℤ) (e : ℕ × ℕ ≃ ℕ)
    (hval : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G = 2 * (e (x, y) : ℤ))
    (N : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, A * (p.1 : ℤ) ^ 2 + B * p.1 * p.2 + C * p.2 ^ 2 + D * p.1 + E * p.2 + G ≤ 2 * (N : ℤ)) :
    S.card ≤ N + 1 := by
  have hsub : S.image e ⊆ Finset.range (N + 1) := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨⟨x, y⟩, hp, rfl⟩
    rw [Finset.mem_range]
    have h1 := hS (x, y) hp
    dsimp only at h1
    rw [hval x y] at h1
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective S e.injective, Finset.card_range] at hcard
  exact hcard

private lemma quad_count_eq (A B C D E G : ℤ) (e : ℕ × ℕ ≃ ℕ)
    (hval : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G = 2 * (e (x, y) : ℤ))
    (N R : ℕ)
    (hR : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G ≤ 2 * (N : ℤ) → x < R ∧ y < R) :
    ((Finset.range R ×ˢ Finset.range R).filter (fun p =>
      A * (p.1 : ℤ) ^ 2 + B * p.1 * p.2 + C * p.2 ^ 2 + D * p.1 + E * p.2 + G ≤ 2 * (N : ℤ))).card = N + 1 := by
  set F := (Finset.range R ×ˢ Finset.range R).filter (fun p =>
    A * (p.1 : ℤ) ^ 2 + B * p.1 * p.2 + C * p.2 ^ 2 + D * p.1 + E * p.2 + G ≤ 2 * (N : ℤ))
  have himg : F.image e = Finset.range (N + 1) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range, F]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨_, hle⟩, rfl⟩
      rw [hval x y] at hle
      omega
    · intro hm
      obtain ⟨⟨x, y⟩, hxy⟩ := e.surjective m
      have hle : A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G ≤ 2 * (N : ℤ) := by
        rw [hval x y, hxy]; omega
      exact ⟨(x, y), ⟨hR x y hle, hle⟩, hxy⟩
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective F e.injective, Finset.card_range] at hcard
  exact hcard

private lemma quad_A_pos (A B C D E G : ℤ) (e : ℕ × ℕ ≃ ℕ)
    (hval : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G = 2 * (e (x, y) : ℤ))
    (hdeg : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    0 < A := by
  have hA_nonneg : 0 ≤ A := by
    by_contra hlt
    push Not at hlt
    let x : ℕ := (|D| + |G| + 2).toNat
    have hx : (x : ℤ) = |D| + |G| + 2 := Int.toNat_of_nonneg (by positivity)
    have h0 := hval x 0
    have hge : 0 ≤ 2 * (e (x, 0) : ℤ) := by positivity
    rw [← h0] at hge
    simp only [Nat.cast_zero] at hge
    ring_nf at hge
    have h1 : 2 ≤ (x : ℤ) := by linarith [abs_nonneg D, abs_nonneg G]
    have h2 : A * (x : ℤ) ^ 2 ≤ -((x : ℤ) ^ 2) := by nlinarith [sq_nonneg (x : ℤ)]
    have h3 : D * (x : ℤ) ≤ |D| * (x : ℤ) := mul_le_mul_of_nonneg_right (le_abs_self D) (Nat.cast_nonneg x)
    have h4 : G ≤ |G| := le_abs_self G
    have h5 : |D| * (x : ℤ) + |G| < (x : ℤ) ^ 2 := by nlinarith [abs_nonneg D, abs_nonneg G]
    linarith
  have hC_nonneg : 0 ≤ C := by
    by_contra hlt
    push Not at hlt
    let y : ℕ := (|E| + |G| + 2).toNat
    have hy : (y : ℤ) = |E| + |G| + 2 := Int.toNat_of_nonneg (by positivity)
    have h0 := hval 0 y
    have hge : 0 ≤ 2 * (e (0, y) : ℤ) := by positivity
    rw [← h0] at hge
    simp only [Nat.cast_zero] at hge
    ring_nf at hge
    have h1 : 2 ≤ (y : ℤ) := by linarith [abs_nonneg E, abs_nonneg G]
    have h2 : C * (y : ℤ) ^ 2 ≤ -((y : ℤ) ^ 2) := by nlinarith [sq_nonneg (y : ℤ)]
    have h3 : E * (y : ℤ) ≤ |E| * (y : ℤ) := mul_le_mul_of_nonneg_right (le_abs_self E) (Nat.cast_nonneg y)
    have h4 : G ≤ |G| := le_abs_self G
    have h5 : |E| * (y : ℤ) + |G| < (y : ℤ) ^ 2 := by nlinarith [abs_nonneg E, abs_nonneg G]
    linarith
  by_contra hA0
  have hAeq : A = 0 := by omega
  have hD_pos : 0 < D := by
    by_contra hDle
    push Not at hDle
    by_cases hD0 : D = 0
    · have h0 := hval 0 0; have h1 := hval 1 0
      rw [hAeq, hD0] at h0 h1
      simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, add_zero, zero_add] at h0 h1
      have heq : e (0, 0) = e (1, 0) := by omega
      have := e.injective heq
      simp at this
    · let x : ℕ := (|G| + 2).toNat
      have hx : (x : ℤ) = |G| + 2 := Int.toNat_of_nonneg (by positivity)
      have h1 := hval x 0
      rw [hAeq] at h1
      have hge : 0 ≤ 2 * (e (x, 0) : ℤ) := by positivity
      rw [← h1] at hge
      simp only [Nat.cast_zero, mul_zero, zero_mul, sq, zero_add, add_zero] at hge
      have hD1 : D ≤ -1 := by omega
      have hDx : D * (x : ℤ) ≤ -(x : ℤ) := by nlinarith [Nat.cast_nonneg (α := ℤ) x]
      linarith [le_abs_self G, abs_nonneg G]
  have hB_nonneg : 0 ≤ B := by
    by_contra hBlt
    push Not at hBlt
    let y : ℕ := (D + 1).toNat
    have hy : (y : ℤ) = D + 1 := Int.toNat_of_nonneg (by omega)
    have hcoef : B * (y : ℤ) + D ≤ -1 := by nlinarith
    let x : ℕ := (|C * (y : ℤ) ^ 2 + E * (y : ℤ) + G| + 2).toNat
    have hx : (x : ℤ) = |C * (y : ℤ) ^ 2 + E * (y : ℤ) + G| + 2 := Int.toNat_of_nonneg (by positivity)
    have h1 := hval x y
    rw [hAeq] at h1
    have hge : 0 ≤ 2 * (e (x, y) : ℤ) := by positivity
    rw [← h1] at hge
    have hmul : (B * (y : ℤ) + D) * (x : ℤ) ≤ -(x : ℤ) := by nlinarith [abs_nonneg (C * (y : ℤ) ^ 2 + E * y + G)]
    nlinarith [le_abs_self (C * (y : ℤ) ^ 2 + E * (y : ℤ) + G)]
  by_cases hB0 : B = 0
  · have hC_pos : 0 < C := by
      rcases hdeg with h | h | h
      · exact absurd hAeq h
      · exact absurd hB0 h
      · omega
    let Dt : ℕ := D.toNat
    have hDt_eq : (Dt : ℤ) = D := Int.toNat_of_nonneg (le_of_lt hD_pos)
    have hDt_pos : 1 ≤ Dt := by omega
    let K : ℕ := 4 * Dt + 1
    let N : ℕ := (C * (K : ℤ) ^ 2 + |E| * K + |G| + 4 * D * K + 10).toNat
    have hN_eq : (N : ℤ) = C * (K : ℤ) ^ 2 + |E| * K + |G| + 4 * D * K + 10 :=
      Int.toNat_of_nonneg (by positivity)
    let M : ℕ := N / Dt
    set S : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range K
    have hle := quad_count_le A B C D E G e hval N S (by
      intro ⟨x, y⟩ hxy
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxy
      rw [hAeq, hB0]
      have hmul : Dt * x ≤ N :=
        le_trans (Nat.mul_le_mul_left _ (le_of_lt hxy.1)) (Nat.mul_div_le N Dt)
      have hDx : D * (x : ℤ) ≤ (N : ℤ) := by
        rw [← hDt_eq]; exact_mod_cast hmul
      have hyK : (y : ℤ) ≤ (K : ℤ) := by exact_mod_cast le_of_lt hxy.2
      have hCy : C * (y : ℤ) ^ 2 ≤ C * (K : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg y) hyK 2) (le_of_lt hC_pos)
      have hEy : E * (y : ℤ) ≤ |E| * (K : ℤ) :=
        mul_le_mul (le_abs_self E) hyK (Nat.cast_nonneg y) (abs_nonneg E)
      have hG : G ≤ |G| := le_abs_self G
      have hDK : 0 ≤ 4 * D * (K : ℤ) := by positivity
      linarith)
    rw [Finset.card_product, Finset.card_range, Finset.card_range] at hle
    have hMD : M * Dt + Dt > N := by
      have h1 : N < Dt * (M + 1) := Nat.lt_mul_div_succ N hDt_pos
      nlinarith
    have hN_big : N ≥ 4 * Dt := by
      have h1 : 4 * D * (K : ℤ) ≤ (N : ℤ) := by
        have : 0 ≤ C * (K : ℤ) ^ 2 + |E| * K + |G| + 10 := by positivity
        linarith
      have h2 : (4 * Dt : ℤ) ≤ 4 * D * (K : ℤ) := by
        rw [← hDt_eq]; have : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast (by omega : 1 ≤ K)
        nlinarith
      exact_mod_cast le_trans h2 h1
    have hK_eq : K = 4 * Dt + 1 := rfl
    nlinarith
  · have hB_pos : 0 < B := by omega
    let L : ℕ := (B + D).toNat
    have hL_eq : (L : ℤ) = B + D := Int.toNat_of_nonneg (by omega)
    have hL_pos : 0 < L := by omega
    let J : ℕ := 8 * L
    let K : ℕ := 2 ^ J
    let N : ℕ := (C * (K : ℤ) ^ 2 + |E| * K + |G| + 4 * (L : ℤ) * K * K + 10).toNat
    have hN_eq : (N : ℤ) = C * (K : ℤ) ^ 2 + |E| * K + |G| + 4 * (L : ℤ) * K * K + 10 :=
      Int.toNat_of_nonneg (by positivity)
    set S : Finset (ℕ × ℕ) :=
      (Finset.Ico 1 K).biUnion fun y =>
        (Finset.range (N / (L * y))).map ⟨fun x => (x, y), fun _ _ h => (Prod.mk.inj h).1⟩
    have hle := quad_count_le A B C D E G e hval N S (by
      intro ⟨x, y⟩ hxy
      rw [Finset.mem_biUnion] at hxy
      rcases hxy with ⟨y', hy', hmem⟩
      rw [Finset.mem_map] at hmem
      rcases hmem with ⟨x', hx', heq⟩
      rcases Prod.mk.inj heq.symm with ⟨rfl, rfl⟩
      rw [Finset.mem_Ico] at hy'
      rw [Finset.mem_range] at hx'
      rw [hAeq]
      have hByD : (B * (y : ℤ) + D) * (x : ℤ) ≤ (N : ℤ) := by
        have h1 : B * (y : ℤ) + D ≤ (L : ℤ) * (y : ℤ) := by
          have hy1 : (1 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy'.1
          nlinarith
        have h2 : (L * y) * x ≤ N :=
          le_trans (Nat.mul_le_mul_left _ (le_of_lt hx')) (Nat.mul_div_le N (L * y))
        have h2z : ((L : ℤ) * (y : ℤ)) * (x : ℤ) ≤ (N : ℤ) := by exact_mod_cast h2
        nlinarith
      have hyK : (y : ℤ) ≤ (K : ℤ) := by exact_mod_cast le_of_lt hy'.2
      have hCy : C * (y : ℤ) ^ 2 ≤ C * (K : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg y) hyK 2) hC_nonneg
      have hEy : E * (y : ℤ) ≤ |E| * (K : ℤ) :=
        mul_le_mul (le_abs_self E) hyK (Nat.cast_nonneg y) (abs_nonneg E)
      have hG : G ≤ |G| := le_abs_self G
      have hLK : 0 ≤ 4 * (L : ℤ) * K * K := by positivity
      linarith)
    have hcardS : S.card = ∑ y ∈ Finset.Ico 1 K, (N / (L * y)) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.card_map, Finset.card_range]
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rw [Finset.mem_map] at hp₁ hp₂
        rcases hp₁ with ⟨_, _, rfl⟩
        rcases hp₂ with ⟨_, _, h2⟩
        exact hne (Prod.mk.inj h2).2.symm
    rw [hcardS] at hle
    have hblock : ∀ j : ℕ, j < J →
        ∑ y ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (N / (L * y)) ≥
          2 ^ j * (N / (L * 2 ^ (j + 1))) := by
      intro j _
      have h1 : ∑ y ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (N / (L * 2 ^ (j + 1))) ≤
          ∑ y ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (N / (L * y)) := by
        refine Finset.sum_le_sum fun y hy => ?_
        rw [Finset.mem_Ico] at hy
        exact Nat.div_le_div_left (Nat.mul_le_mul_left L (le_of_lt hy.2))
          (Nat.mul_pos hL_pos (lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hy.1))
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at h1
      have hsub : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
      rw [hsub] at h1
      exact h1
    have hsum_blocks : ∑ m ∈ Finset.range J, ∑ y ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (N / (L * y)) =
        ∑ y ∈ Finset.Ico 1 K, (N / (L * y)) := by
      have hgen : ∀ n : ℕ,
          ∑ m ∈ Finset.range n, ∑ y ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (N / (L * y)) =
            ∑ y ∈ Finset.Ico 1 (2 ^ n), (N / (L * y)) := by
        intro n
        induction n with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Finset.Ico_self]
        | succ n ih =>
          rw [Finset.sum_range_succ, ih,
            Finset.sum_Ico_consecutive (f := fun y => N / (L * y))
              (Nat.one_le_pow n 2 (by norm_num))
              (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))]
      exact hgen J
    have hN_ge_4LK : N ≥ 4 * L * K * K := by
      have h1 : 0 ≤ C * (K : ℤ) ^ 2 + |E| * K + |G| + 10 := by positivity
      have : (4 * L * K * K : ℤ) ≤ (N : ℤ) := by linarith
      exact_mod_cast this
    have heach : ∀ j ∈ Finset.range J,
        2 * L * ∑ y ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (N / (L * y)) ≥ N - 2 * L * K := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hb := hblock j hj
      have hpow_le : 2 ^ (j + 1) ≤ K := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hj)
      have hdiv : (N / (L * 2 ^ (j + 1))) * (L * 2 ^ (j + 1)) + L * 2 ^ (j + 1) > N := by
        have := Nat.lt_mul_div_succ N (Nat.mul_pos hL_pos (by positivity : 0 < 2 ^ (j + 1)))
        linarith
      have hmul : 2 * L * (2 ^ j * (N / (L * 2 ^ (j + 1)))) =
          (N / (L * 2 ^ (j + 1))) * (L * 2 ^ (j + 1)) := by
        rw [pow_succ]; ring
      have h1 : 2 * L * (2 ^ j * (N / (L * 2 ^ (j + 1)))) ≤
          2 * L * ∑ y ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (N / (L * y)) :=
        Nat.mul_le_mul_left _ hb
      have h2 : L * 2 ^ (j + 1) ≤ 2 * L * K := by nlinarith
      omega
    have htotal : 2 * L * ∑ y ∈ Finset.Ico 1 K, (N / (L * y)) ≥ J * (N - 2 * L * K) := by
      rw [← hsum_blocks, Finset.mul_sum]
      calc J * (N - 2 * L * K)
          = ∑ _ ∈ Finset.range J, (N - 2 * L * K) := by simp
        _ ≤ ∑ j ∈ Finset.range J, 2 * L * ∑ y ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (N / (L * y)) :=
            Finset.sum_le_sum heach
    have hK1 : 1 ≤ K := Nat.one_le_pow J 2 (by norm_num)
    have h4LK_le : 4 * L * K ≤ N := le_trans (Nat.le_mul_of_pos_right (4 * L * K) hK1) hN_ge_4LK
    have hN_big2 : 2 * L * K ≤ N / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    have hJeq : J = 8 * L := rfl
    have hcontra : 2 * L * (N + 1) ≥ J * (N - 2 * L * K) :=
      le_trans htotal (Nat.mul_le_mul_left _ hle)
    have hN_ge_4 : 4 ≤ N := by nlinarith
    have hsub_ge : 2 * (N - 2 * L * K) ≥ N := by omega
    have hcontra2 : 4 * L * (N + 1) ≥ J * N := by nlinarith
    nlinarith

private lemma quad_disc_and_B_nonneg
    (hFew : PolynomialValues.FewValues)
    (A B C D E G : ℤ) (e : ℕ × ℕ ≃ ℕ)
    (hval : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G = 2 * (e (x, y) : ℤ))
    (hA_pos : 0 < A) (hC_pos : 0 < C) :
    4 * A * C ≤ B ^ 2 ∧ 0 ≤ B := by
  have hdisc : 4 * A * C ≤ B ^ 2 := by
    by_contra hlt
    push Not at hlt
    set disc : ℤ := 4 * A * C - B ^ 2
    have hdisc_pos : 0 < disc := by omega
    set fQ : PolynomialValues.Arithmetic.Deduction.BinaryValues.BinaryPolynomial :=
      MvPolynomial.C ((A : ℚ) / 2) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C ((B : ℚ) / 2) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C ((C : ℚ) / 2) * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C ((D : ℚ) / 2) * MvPolynomial.X 0 +
      MvPolynomial.C ((E : ℚ) / 2) * MvPolynomial.X 1 +
      MvPolynomial.C ((G : ℚ) / 2)
    have hfQ_eval : ∀ z : ℤ × ℤ,
        PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation fQ z =
          ((A * z.1 ^ 2 + B * z.1 * z.2 + C * z.2 ^ 2 + D * z.1 + E * z.2 + G : ℤ) : ℚ) / 2 := by
      intro ⟨x, y⟩
      unfold PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation
        PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation
      simp [fQ]
      ring
    have hbdd : BddBelow (Set.range (PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation fQ)) := by
      set L0 : ℤ := -((2 * A * E - B * D) ^ 2 + disc * D ^ 2 + 4 * A * disc * |G|)
      refine ⟨(L0 : ℚ) / (8 * A * disc : ℚ), ?_⟩
      rintro r ⟨⟨x, y⟩, rfl⟩
      rw [hfQ_eval (x, y)]
      have hident : 4 * A * disc * (A * x ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G) =
          disc * (2 * A * x + B * y + D) ^ 2 + (disc * y + (2 * A * E - B * D)) ^ 2 +
            (4 * A * disc * G - disc * D ^ 2 - (2 * A * E - B * D) ^ 2) := by
        dsimp [disc]; ring
      have hge_int : L0 ≤ 4 * A * disc * (A * x ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G) := by
        rw [hident]
        have hs1 : 0 ≤ disc * (2 * A * x + B * y + D) ^ 2 := mul_nonneg (le_of_lt hdisc_pos) (sq_nonneg _)
        have hs2 : 0 ≤ (disc * y + (2 * A * E - B * D)) ^ 2 := sq_nonneg _
        have hGabs : -|G| ≤ G := neg_abs_le G
        have h4Ad : 0 ≤ 4 * A * disc := by positivity
        nlinarith
      have hdenom : (0 : ℚ) < (4 * A * disc : ℚ) := by
        have : (0 : ℤ) < 4 * A * disc := by positivity
        exact_mod_cast this
      have hge_q : (L0 : ℚ) ≤ (4 * A * disc : ℚ) *
          ((A * x ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G : ℤ) : ℚ) := by
        exact_mod_cast hge_int
      have hdiv : (L0 : ℚ) / (8 * A * disc : ℚ) = ((L0 : ℚ) / (4 * A * disc : ℚ)) / 2 := by ring
      rw [hdiv]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rwa [div_le_iff₀' hdenom]
    have hL := hFew fQ hbdd
    have hsub : Set.range (Nat.cast : ℕ → ℚ) ⊆
        Set.range (PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation fQ) := by
      rintro _ ⟨n, rfl⟩
      obtain ⟨⟨x, y⟩, hxy⟩ := e.surjective n
      refine ⟨((x : ℤ), (y : ℤ)), ?_⟩
      rw [hfQ_eval ((x : ℤ), (y : ℤ)), hval x y, hxy]
      push_cast
      ring
    exact not_nat_subset_of_landauFew fQ hL hsub
  refine ⟨hdisc, ?_⟩
  by_contra hBlt
  push Not at hBlt
  by_cases hgt : 4 * A * C < B ^ 2
  · let x0 : ℕ := (2 * C).toNat
    let y0 : ℕ := (-B).toNat
    have hx0 : (x0 : ℤ) = 2 * C := Int.toNat_of_nonneg (by omega)
    have hy0 : (y0 : ℤ) = -B := Int.toNat_of_nonneg (by omega)
    have hquad : A * (x0 : ℤ) ^ 2 + B * x0 * y0 + C * y0 ^ 2 = C * (4 * A * C - B ^ 2) := by
      rw [hx0, hy0]; ring
    have hneg : C * (4 * A * C - B ^ 2) ≤ -1 := by nlinarith
    let k : ℕ := (|D * x0 + E * y0| + |G| + 2).toNat
    have hk : (k : ℤ) = |D * x0 + E * y0| + |G| + 2 := Int.toNat_of_nonneg (by positivity)
    have h1 := hval (x0 * k) (y0 * k)
    have hge : 0 ≤ 2 * (e (x0 * k, y0 * k) : ℤ) := by positivity
    rw [← h1] at hge
    have hexp : A * ((x0 * k : ℕ) : ℤ) ^ 2 + B * (x0 * k : ℕ) * (y0 * k : ℕ) +
        C * (y0 * k : ℕ) ^ 2 + D * (x0 * k : ℕ) + E * (y0 * k : ℕ) + G =
        (A * (x0 : ℤ) ^ 2 + B * x0 * y0 + C * y0 ^ 2) * (k : ℤ) ^ 2 +
          (D * x0 + E * y0) * k + G := by push_cast; ring
    rw [hexp, hquad] at hge
    nlinarith [le_abs_self (D * x0 + E * y0), le_abs_self G, abs_nonneg (D * x0 + E * y0), abs_nonneg G]
  · have hBeq : B ^ 2 = 4 * A * C := by omega
    let p : ℕ := (-B).toNat
    let q : ℕ := (2 * A).toNat
    have hp : (p : ℤ) = -B := Int.toNat_of_nonneg (by omega)
    have hq : (q : ℤ) = 2 * A := Int.toNat_of_nonneg (by omega)
    have hq_pos : 0 < q := by omega
    have hray : ∀ (t u : ℕ),
        A * ((p * t + u : ℕ) : ℤ) ^ 2 + B * (p * t + u : ℕ) * (q * t : ℕ) +
          C * (q * t : ℕ) ^ 2 + D * (p * t + u : ℕ) + E * (q * t : ℕ) + G =
        A * (u : ℤ) ^ 2 + D * u + G + (D * p + E * q) * t := by
      intro t u
      have hstep : 4 * A * (A * ((p * t + u : ℕ) : ℤ) ^ 2 + B * (p * t + u : ℕ) * (q * t : ℕ) +
            C * (q * t : ℕ) ^ 2 + D * (p * t + u : ℕ) + E * (q * t : ℕ) + G) =
          4 * A * (A * (u : ℤ) ^ 2 + D * u + G + (D * p + E * q) * t) := by
        push_cast
        rw [hp, hq]
        linear_combination -4 * (A * (t : ℤ)) ^ 2 * hBeq
      nlinarith
    set L : ℤ := D * p + E * q
    have hL_pos : 0 < L := by
      by_contra hLle
      push Not at hLle
      by_cases hL0 : L = 0
      · have h0 := hval 0 0
        have h1 := hval p q
        have hr0 := hray 0 0
        have hr1 := hray 1 0
        have hr1' : A * (p : ℤ) ^ 2 + B * p * q + C * q ^ 2 + D * p + E * q + G = G + L := by
          simpa [L, mul_one, add_zero, Nat.cast_zero, sq, mul_zero, zero_add] using hr1
        rw [hL0] at hr1'
        have h0' : G = 2 * (e (0, 0) : ℤ) := by
          simpa [Nat.cast_zero, sq, mul_zero, zero_add, add_zero] using h0
        have heq : 2 * (e (0, 0) : ℤ) = 2 * (e (p, q) : ℤ) := by linarith
        have hinj := e.injective (by omega : e (0, 0) = e (p, q))
        have : q = 0 := by simpa using (Prod.mk.inj hinj).2.symm
        omega
      · let t : ℕ := (|G| + 2).toNat
        have ht : (t : ℤ) = |G| + 2 := Int.toNat_of_nonneg (by positivity)
        have h1 := hval (p * t) (q * t)
        have hr := hray t 0
        have hr' : A * ((p * t : ℕ) : ℤ) ^ 2 + B * (p * t : ℕ) * (q * t : ℕ) +
            C * (q * t : ℕ) ^ 2 + D * (p * t : ℕ) + E * (q * t : ℕ) + G = G + L * t := by
          simpa [L, add_zero, Nat.cast_zero, sq, mul_zero, zero_add] using hr
        have hge : 0 ≤ 2 * (e (p * t, q * t) : ℤ) := by positivity
        have hL1 : L ≤ -1 := by omega
        have hLt_le : L * (t : ℤ) ≤ -(t : ℤ) := by nlinarith [Nat.cast_nonneg (α := ℤ) t]
        linarith [le_abs_self G, abs_nonneg G]
    let Lt : ℕ := L.toNat
    have hLt_eq : (Lt : ℤ) = L := Int.toNat_of_nonneg (le_of_lt hL_pos)
    have hLt_pos : 1 ≤ Lt := by omega
    let K : ℕ := 4 * Lt + 1
    let N : ℕ := (A * (K : ℤ) ^ 2 + |D| * K + |G| + 4 * L * K + 10).toNat
    have hN_eq : (N : ℤ) = A * (K : ℤ) ^ 2 + |D| * K + |G| + 4 * L * K + 10 :=
      Int.toNat_of_nonneg (by positivity)
    let M : ℕ := N / Lt
    set S : Finset (ℕ × ℕ) :=
      (Finset.range M ×ˢ Finset.range K).image (fun z => (p * z.1 + z.2, q * z.1))
    have hinj : Set.InjOn (fun z : ℕ × ℕ => (p * z.1 + z.2, q * z.1))
        ((Finset.range M ×ˢ Finset.range K : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨t₁, u₁⟩ _ ⟨t₂, u₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      have ht : t₁ = t₂ := Nat.eq_of_mul_eq_mul_left hq_pos heq.2
      subst ht
      have hu : u₁ = u₂ := by omega
      subst hu; rfl
    have hle := quad_count_le A B C D E G e hval N S (by
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨⟨t, u⟩, htu, rfl⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at htu
      rw [hray t u]
      have hmul : Lt * t ≤ N :=
        le_trans (Nat.mul_le_mul_left _ (le_of_lt htu.1)) (Nat.mul_div_le N Lt)
      have hLt_le : L * (t : ℤ) ≤ (N : ℤ) := by
        rw [← hLt_eq]; exact_mod_cast hmul
      have huK : (u : ℤ) ≤ (K : ℤ) := by exact_mod_cast le_of_lt htu.2
      have hAu : A * (u : ℤ) ^ 2 ≤ A * (K : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg u) huK 2) (le_of_lt hA_pos)
      have hDu : D * (u : ℤ) ≤ |D| * (K : ℤ) :=
        mul_le_mul (le_abs_self D) huK (Nat.cast_nonneg u) (abs_nonneg D)
      have hG : G ≤ |G| := le_abs_self G
      have hLK : 0 ≤ 4 * L * (K : ℤ) := by positivity
      linarith)
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Finset.card_range] at hle
    have hML : M * Lt + Lt > N := by
      have h1 : N < Lt * (M + 1) := Nat.lt_mul_div_succ N hLt_pos
      nlinarith
    have hN_big : N ≥ 4 * Lt := by
      have h1 : 4 * L * (K : ℤ) ≤ (N : ℤ) := by
        have : 0 ≤ A * (K : ℤ) ^ 2 + |D| * K + |G| + 10 := by positivity
        linarith
      have h2 : (4 * Lt : ℤ) ≤ 4 * L * (K : ℤ) := by
        rw [← hLt_eq]; have : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast (by omega : 1 ≤ K)
        nlinarith
      exact_mod_cast le_trans h2 h1
    have hK_eq : K = 4 * Lt + 1 := rfl
    nlinarith

set_option maxHeartbeats 400000 in
private lemma quad_ABC_eq_121 (A B C D E G : ℤ) (e : ℕ × ℕ ≃ ℕ)
    (hval : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G = 2 * (e (x, y) : ℤ))
    (hA_pos : 0 < A) (hC_pos : 0 < C) (hB_ge_2 : 2 ≤ B) (hB_even : 2 ∣ B) :
    A = 1 ∧ B = 2 ∧ C = 1 := by
  by_contra hne
  have hcases : 2 ≤ A ∨ 2 ≤ C ∨ (A = 1 ∧ C = 1 ∧ 4 ≤ B) := by
    rcases hB_even with ⟨k, hk⟩
    omega
  let L : ℕ := (|D| + |E| + |G| + 10).toNat
  have hL_eq : (L : ℤ) = |D| + |E| + |G| + 10 := Int.toNat_of_nonneg (by positivity)
  have hL_ge : 10 ≤ L := by
    have : (10 : ℤ) ≤ (L : ℤ) := by linarith [abs_nonneg D, abs_nonneg E, abs_nonneg G]
    exact_mod_cast this
  let k : ℕ := 1000 * L
  have hk_pos : 10000 ≤ k := by omega
  let N : ℕ := 5000 * k ^ 2
  let W : ℕ := 101 * k
  have hge_sq_gen : ∀ x y : ℕ, ((x : ℤ) + y) ^ 2 ≤ A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 := by
    intro x y
    have hx2 : (x : ℤ) ^ 2 ≤ A * (x : ℤ) ^ 2 := by nlinarith [sq_nonneg (x : ℤ)]
    have hy2 : (y : ℤ) ^ 2 ≤ C * (y : ℤ) ^ 2 := by nlinarith [sq_nonneg (y : ℤ)]
    have hxy : 2 * (x : ℤ) * y ≤ B * (x : ℤ) * y := by
      have hnn : 0 ≤ (x : ℤ) * y := mul_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg y)
      nlinarith
    linarith
  have hquad_bound : ∀ x y : ℕ,
      A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G ≤ 2 * (N : ℤ) →
      A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 ≤ (W : ℤ) ^ 2 := by
    intro x y hle
    have hge_sq := hge_sq_gen x y
    have hlin : -(L : ℤ) * ((x : ℤ) + y + 1) ≤ D * x + E * y + G := by
      have h1 : -|D| * (x : ℤ) ≤ D * x := mul_le_mul_of_nonneg_right (neg_abs_le D) (Nat.cast_nonneg x)
      have h2 : -|E| * (y : ℤ) ≤ E * y := mul_le_mul_of_nonneg_right (neg_abs_le E) (Nat.cast_nonneg y)
      have h3 : -|G| ≤ G := neg_abs_le G
      nlinarith [abs_nonneg D, abs_nonneg E, abs_nonneg G, Nat.cast_nonneg (α := ℤ) x, Nat.cast_nonneg (α := ℤ) y]
    have hW_eq : (W : ℤ) = 101 * (k : ℤ) := by push_cast [W]; rfl
    have hN_eq : 2 * (N : ℤ) = 10000 * (k : ℤ) ^ 2 := by push_cast [N]; ring
    have hk_eq : (k : ℤ) = 1000 * (L : ℤ) := by push_cast [k]; rfl
    have hxy_le : (x : ℤ) + y ≤ 101 * (k : ℤ) := by nlinarith
    nlinarith
  have hR : ∀ x y : ℕ,
      A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G ≤ 2 * (N : ℤ) →
      x < W + 1 ∧ y < W + 1 := by
    intro x y hle
    have hq := hquad_bound x y hle
    have hge_sq := hge_sq_gen x y
    have hxy : (x : ℤ) + y ≤ (W : ℤ) := by nlinarith
    omega
  have hcard := quad_count_eq A B C D E G e hval N (W + 1) hR
  set F := (Finset.range (W + 1) ×ˢ Finset.range (W + 1)).filter (fun p =>
    A * (p.1 : ℤ) ^ 2 + B * p.1 * p.2 + C * p.2 ^ 2 + D * p.1 + E * p.2 + G ≤ 2 * (N : ℤ))
  have hsum_range : ∀ m : ℕ, 2 * ∑ s ∈ Finset.range m, (s + 1) = m * (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hcase_sq_plus_x : ∀ (S0 : Finset (ℕ × ℕ)),
      (∀ p ∈ S0, (p.1 + p.2) ^ 2 + p.1 ^ 2 ≤ W ^ 2) →
      S0.card ≤ 4800 * k ^ 2 := by
    intro S0 hS0
    set U1 : Finset (ℕ × ℕ) :=
      (Finset.range (72 * k)).biUnion fun s =>
        (Finset.range (s + 1)).image fun x => (x, s - x)
    set U2 : Finset (ℕ × ℕ) :=
      (Finset.Ico (72 * k) (88 * k)).biUnion fun s =>
        (Finset.range (71 * k)).image fun x => (x, s - x)
    set U3 : Finset (ℕ × ℕ) :=
      (Finset.Ico (88 * k) (W + 1)).biUnion fun s =>
        (Finset.range (50 * k)).image fun x => (x, s - x)
    have hsub : S0 ⊆ U1 ∪ U2 ∪ U3 := by
      intro ⟨x, y⟩ hxy
      have h1 := hS0 (x, y) hxy
      set s := x + y
      have hW_eq : W = 101 * k := rfl
      have hs_le : s ≤ W := by nlinarith
      have hpair : (x, s - x) = (x, y) := by simp [s]
      by_cases h1s : s < 72 * k
      · apply Finset.mem_union_left; apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        exact ⟨s, Finset.mem_range.mpr h1s, Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), hpair⟩⟩
      · by_cases h2s : s < 88 * k
        · apply Finset.mem_union_left; apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          have hx_lt : x < 71 * k := by nlinarith
          exact ⟨s, Finset.mem_Ico.mpr ⟨by omega, h2s⟩,
            Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx_lt, hpair⟩⟩
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          have hx_lt : x < 50 * k := by nlinarith
          exact ⟨s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
            Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx_lt, hpair⟩⟩
    have hU1 : U1.card ≤ ∑ s ∈ Finset.range (72 * k), (s + 1) :=
      le_trans Finset.card_biUnion_le
        (Finset.sum_le_sum fun _ _ => le_trans Finset.card_image_le (by rw [Finset.card_range]))
    have hU2 : U2.card ≤ (88 * k - 72 * k) * (71 * k) := by
      calc U2.card ≤ ∑ _ ∈ Finset.Ico (72 * k) (88 * k), (71 * k) :=
            le_trans Finset.card_biUnion_le
              (Finset.sum_le_sum fun _ _ => le_trans Finset.card_image_le (by rw [Finset.card_range]))
        _ = (88 * k - 72 * k) * (71 * k) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hU3 : U3.card ≤ (W + 1 - 88 * k) * (50 * k) := by
      calc U3.card ≤ ∑ _ ∈ Finset.Ico (88 * k) (W + 1), (50 * k) :=
            le_trans Finset.card_biUnion_le
              (Finset.sum_le_sum fun _ _ => le_trans Finset.card_image_le (by rw [Finset.card_range]))
        _ = (W + 1 - 88 * k) * (50 * k) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have htot : S0.card ≤ U1.card + U2.card + U3.card :=
      le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hs1 := hsum_range (72 * k)
    have hW_eq : W = 101 * k := rfl
    have hsub2 : 88 * k - 72 * k = 16 * k := by omega
    have hsub3 : W + 1 - 88 * k = 13 * k + 1 := by omega
    rw [hsub2] at hU2; rw [hsub3] at hU3
    nlinarith
  rcases hcases with hA2 | hC2 | ⟨hA1, hC1, hB4⟩
  · have hbound := hcase_sq_plus_x F (by
      intro ⟨x, y⟩ hp
      rw [Finset.mem_filter] at hp
      have hq := hquad_bound x y hp.2
      have hxy_nn : 0 ≤ (x : ℤ) * y := mul_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg y)
      have hle_z : ((x + y : ℕ) ^ 2 + x ^ 2 : ℤ) ≤ A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 := by
        push_cast; nlinarith [sq_nonneg (x : ℤ), sq_nonneg (y : ℤ)]
      have hle_W : (((x + y) ^ 2 + x ^ 2 : ℕ) : ℤ) ≤ (W : ℤ) ^ 2 := by
        have := le_trans hle_z hq
        exact_mod_cast this
      exact_mod_cast hle_W)
    have hN_eq : N = 5000 * k ^ 2 := rfl
    omega
  · set Fswap := F.image Prod.swap
    have hbound := hcase_sq_plus_x Fswap (by
      intro ⟨y, x⟩ hp
      rw [Finset.mem_image] at hp
      rcases hp with ⟨⟨x', y'⟩, hp', heq⟩
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rw [Finset.mem_filter] at hp'
      have hq := hquad_bound x' y' hp'.2
      have hxy_nn : 0 ≤ (x' : ℤ) * y' := mul_nonneg (Nat.cast_nonneg x') (Nat.cast_nonneg y')
      have hle_z : ((y' + x' : ℕ) ^ 2 + y' ^ 2 : ℤ) ≤ A * (x' : ℤ) ^ 2 + B * x' * y' + C * y' ^ 2 := by
        push_cast; nlinarith [sq_nonneg (x' : ℤ), sq_nonneg (y' : ℤ)]
      have hle_W : (((y' + x') ^ 2 + y' ^ 2 : ℕ) : ℤ) ≤ (W : ℤ) ^ 2 := by
        have := le_trans hle_z hq
        exact_mod_cast this
      exact_mod_cast hle_W)
    rw [Finset.card_image_of_injective F Prod.swap_injective] at hbound
    have hN_eq : N = 5000 * k ^ 2 := rfl
    omega
  · set U1 : Finset (ℕ × ℕ) :=
      (Finset.range (91 * k)).biUnion fun s =>
        (Finset.range (s + 1)).image fun x => (x, s - x)
    set U2 : Finset (ℕ × ℕ) :=
      (Finset.Ico (91 * k) (96 * k)).biUnion fun s =>
        ((Finset.range (16 * k)).image fun x => (x, s - x)) ∪
        ((Finset.range (16 * k)).image fun y => (s - y, y))
    set U3 : Finset (ℕ × ℕ) :=
      (Finset.Ico (96 * k) (W + 1)).biUnion fun s =>
        ((Finset.range (9 * k)).image fun x => (x, s - x)) ∪
        ((Finset.range (9 * k)).image fun y => (s - y, y))
    have hsub : F ⊆ U1 ∪ U2 ∪ U3 := by
      intro ⟨x, y⟩ hxy
      rw [Finset.mem_filter] at hxy
      have hq := hquad_bound x y hxy.2
      have hxy_nn : 0 ≤ (x : ℤ) * y := mul_nonneg (Nat.cast_nonneg x) (Nat.cast_nonneg y)
      have h1 : (x : ℤ) ^ 2 + 4 * x * y + y ^ 2 ≤ (W : ℤ) ^ 2 := by
        nlinarith [sq_nonneg (x : ℤ), sq_nonneg (y : ℤ)]
      set s := x + y
      have hW_eq : W = 101 * k := rfl
      have hs_le : s ≤ W := by
        have hsq : (s : ℤ) ^ 2 ≤ (W : ℤ) ^ 2 := by
          have : (s : ℤ) = (x : ℤ) + y := by push_cast [s]; rfl
          rw [this]; nlinarith [hxy_nn, h1]
        have : (s : ℤ) ≤ (W : ℤ) := by nlinarith [Nat.cast_nonneg (α := ℤ) s, Nat.cast_nonneg (α := ℤ) W]
        exact_mod_cast this
      have hs_cast : (s : ℤ) = (x : ℤ) + y := Nat.cast_add x y
      have hdiff_sq : ((x : ℤ) - y) ^ 2 ≥ 3 * (s : ℤ) ^ 2 - 2 * (W : ℤ) ^ 2 := by
        have hring : ((x : ℤ) - y) ^ 2 = 3 * ((x : ℤ) + y) ^ 2 - 2 * ((x : ℤ) ^ 2 + 4 * x * y + y ^ 2) := by ring
        rw [hs_cast]; linarith only [hring, h1]
      by_cases h1s : s < 91 * k
      · apply Finset.mem_union_left; apply Finset.mem_union_left
        rw [Finset.mem_biUnion]
        exact ⟨s, Finset.mem_range.mpr h1s,
          Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩⟩
      · by_cases h2s : s < 96 * k
        · apply Finset.mem_union_left; apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          refine ⟨s, Finset.mem_Ico.mpr ⟨by omega, h2s⟩, ?_⟩
          have hs_ge : (91 * k : ℤ) ≤ (s : ℤ) := by exact_mod_cast (by omega : 91 * k ≤ s)
          have hW_z : (W : ℤ) = 101 * (k : ℤ) := by exact_mod_cast hW_eq
          have hk_nn : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
          have hbig : ((x : ℤ) - y) ^ 2 ≥ (66 * (k : ℤ)) ^ 2 := by
            nlinarith only [hdiff_sq, hW_z, hs_ge, hk_nn]
          have hxor : (x : ℤ) - y ≥ 66 * k ∨ (y : ℤ) - x ≥ 66 * k := by
            by_contra hboth; push Not at hboth; nlinarith only [hbig, hboth]
          rcases hxor with hx_big | hy_big
          · apply Finset.mem_union_right
            exact Finset.mem_image.mpr ⟨y, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩
          · apply Finset.mem_union_left
            exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          refine ⟨s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          have hs_ge : (96 * k : ℤ) ≤ (s : ℤ) := by exact_mod_cast (by omega : 96 * k ≤ s)
          have hW_z : (W : ℤ) = 101 * (k : ℤ) := by exact_mod_cast hW_eq
          have hk_nn : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
          have hbig : ((x : ℤ) - y) ^ 2 ≥ (85 * (k : ℤ)) ^ 2 := by
            nlinarith only [hdiff_sq, hW_z, hs_ge, hk_nn]
          have hxor : (x : ℤ) - y ≥ 85 * k ∨ (y : ℤ) - x ≥ 85 * k := by
            by_contra hboth; push Not at hboth; nlinarith only [hbig, hboth]
          rcases hxor with hx_big | hy_big
          · apply Finset.mem_union_right
            exact Finset.mem_image.mpr ⟨y, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩
          · apply Finset.mem_union_left
            exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩
    have hU1 : U1.card ≤ ∑ s ∈ Finset.range (91 * k), (s + 1) :=
      le_trans Finset.card_biUnion_le
        (Finset.sum_le_sum fun _ _ => le_trans Finset.card_image_le (by rw [Finset.card_range]))
    have hU2 : U2.card ≤ (96 * k - 91 * k) * (32 * k) := by
      calc U2.card ≤ ∑ _ ∈ Finset.Ico (91 * k) (96 * k), (32 * k) :=
            le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun s _ => by
              have h1 := Finset.card_union_le ((Finset.range (16 * k)).image fun x => (x, s - x))
                ((Finset.range (16 * k)).image fun y => (s - y, y))
              have h2 : ((Finset.range (16 * k)).image fun x => (x, s - x)).card ≤ 16 * k :=
                le_trans Finset.card_image_le (by rw [Finset.card_range])
              have h3 : ((Finset.range (16 * k)).image fun y => (s - y, y)).card ≤ 16 * k :=
                le_trans Finset.card_image_le (by rw [Finset.card_range])
              omega)
        _ = (96 * k - 91 * k) * (32 * k) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hU3 : U3.card ≤ (W + 1 - 96 * k) * (18 * k) := by
      calc U3.card ≤ ∑ _ ∈ Finset.Ico (96 * k) (W + 1), (18 * k) :=
            le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun s _ => by
              have h1 := Finset.card_union_le ((Finset.range (9 * k)).image fun x => (x, s - x))
                ((Finset.range (9 * k)).image fun y => (s - y, y))
              have h2 : ((Finset.range (9 * k)).image fun x => (x, s - x)).card ≤ 9 * k :=
                le_trans Finset.card_image_le (by rw [Finset.card_range])
              have h3 : ((Finset.range (9 * k)).image fun y => (s - y, y)).card ≤ 9 * k :=
                le_trans Finset.card_image_le (by rw [Finset.card_range])
              omega)
        _ = (W + 1 - 96 * k) * (18 * k) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have htot : F.card ≤ U1.card + U2.card + U3.card :=
      le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hs1 := hsum_range (91 * k)
    have hW_eq : W = 101 * k := rfl
    have hsub2 : 96 * k - 91 * k = 5 * k := by omega
    have hsub3 : W + 1 - 96 * k = 5 * k + 1 := by omega
    rw [hsub2] at hU2; rw [hsub3] at hU3
    have hN_eq : N = 5000 * k ^ 2 := rfl
    nlinarith

set_option maxHeartbeats 600000 in
private lemma quad_solve_DE (D' E' G : ℤ) (e' : ℕ × ℕ ≃ ℕ)
    (hv' : ∀ x y : ℕ, ((x : ℤ) + y) ^ 2 + D' * x + E' * y + G = 2 * (e' (x, y) : ℤ))
    (hlt' : E' < D') :
    D' = 3 ∧ E' = 1 ∧ G = 0 := by
  have hD'_odd : 2 ∣ (1 + D') := by
    have h1 := hv' 1 0; have h0 := hv' 0 0; simp at h1 h0
    exact ⟨(e' (1, 0) : ℤ) - (e' (0, 0) : ℤ), by linarith⟩
  have hE'_odd : 2 ∣ (1 + E') := by
    have h1 := hv' 0 1; have h0 := hv' 0 0; simp at h1 h0
    exact ⟨(e' (0, 1) : ℤ) - (e' (0, 0) : ℤ), by linarith⟩
  obtain ⟨m, hm1, hm_eq⟩ : ∃ m : ℕ, 1 ≤ m ∧ D' - E' = 2 * (m : ℤ) := by
    rcases hD'_odd with ⟨a, ha⟩
    rcases hE'_odd with ⟨b, hb⟩
    refine ⟨(a - b).toNat, by omega, by omega⟩
  have hD'_eq : D' = E' + 2 * (m : ℤ) := by linarith
  have hcount_lt : ∀ k : ℕ, (4 * (|E'| + (m : ℤ) + 2) ^ 2 + |G| + 100) ≤ (k : ℤ) →
      |(m : ℤ) * (E' - (2 - (m : ℤ))) * (k : ℤ)| ≤
        20 * (m : ℤ) * ((m : ℤ) + |E'| + 5) ^ 2 + (m : ℤ) * |G| := by
    intro k hk
    set S_lt : Finset (ℕ × ℕ) :=
      (Finset.range k).biUnion fun s =>
        ((Finset.range (s + 1)).filter fun x : ℕ =>
          ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * (x : ℤ) < (k : ℤ) ^ 2 + E' * k)).image fun x => (x, s - x)
    have hbij : S_lt.image e' = Finset.range (e' (0, k)) := by
      ext n
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨x, y⟩, hmem, rfl⟩
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨s, hs, hmem2⟩
        rw [Finset.mem_image] at hmem2
        rcases hmem2 with ⟨x', hx', heq⟩
        rw [Finset.mem_filter, Finset.mem_range] at hx'
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hs_eq : x' + (s - x') = s := by omega
        have h1 := hv' x' (s - x')
        have h2 := hv' 0 k
        have hs_z : ((x' : ℤ) + (s - x' : ℕ)) = (s : ℤ) := by exact_mod_cast hs_eq
        have h1' : (s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * x' + G = 2 * (e' (x', s - x') : ℤ) := by
          rw [hs_z, hD'_eq] at h1
          linear_combination h1 - E' * hs_z
        simp only [Nat.cast_zero, zero_add, mul_zero, add_zero] at h2
        have : 2 * (e' (x', s - x') : ℤ) < 2 * (e' (0, k) : ℤ) := by linarith only [h1', h2, hx'.2]
        omega
      · intro hn
        obtain ⟨⟨x, y⟩, hxy⟩ := e'.surjective n
        refine ⟨(x, y), ?_, hxy⟩
        have h1 := hv' x y
        have h2 := hv' 0 k
        rw [hD'_eq] at h1
        simp only [Nat.cast_zero, zero_add, mul_zero, add_zero] at h2
        have hlt2 : ((x : ℤ) + y) ^ 2 + E' * (x + y) + 2 * (m : ℤ) * x < (k : ℤ) ^ 2 + E' * k := by
          linarith
        have hs_lt : x + y < k := by
          by_contra hge
          push Not at hge
          have hge_z : ((x : ℤ) + y) ≥ (k : ℤ) := by exact_mod_cast hge
          have hk_big : (k : ℤ) ≥ |E'| + 2 := by nlinarith [abs_nonneg E', abs_nonneg G]
          have hmono : (k : ℤ) ^ 2 + E' * k ≤ ((x : ℤ) + y) ^ 2 + E' * (x + y) := by
            nlinarith [neg_abs_le E']
          nlinarith
        rw [Finset.mem_biUnion]
        refine ⟨x + y, Finset.mem_range.mpr hs_lt, Finset.mem_image.mpr ⟨x, ?_, by simp⟩⟩
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by push_cast; linarith⟩
    have hcard_lt : S_lt.card = e' (0, k) := by
      have h := congrArg Finset.card hbij
      rw [Finset.card_image_of_injective S_lt e'.injective, Finset.card_range] at h
      exact h
    have hcard_sum : S_lt.card = ∑ s ∈ Finset.range k,
        ((Finset.range (s + 1)).filter fun x : ℕ =>
          ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * (x : ℤ) < (k : ℤ) ^ 2 + E' * k)).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.card_image_of_injective]
        intro x₁ x₂ h; exact (Prod.mk.inj h).1
      · intro s₁ _ s₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rw [Finset.mem_image] at hp₁ hp₂
        rcases hp₁ with ⟨x₁, hx₁, rfl⟩
        rcases hp₂ with ⟨x₂, hx₂, heq⟩
        rw [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
        have h1 : x₁ = x₂ := (Prod.mk.inj heq).1.symm
        have h2 : s₁ - x₁ = s₂ - x₂ := (Prod.mk.inj heq).2.symm
        omega
    have hm_lt_k : m < k := by nlinarith [abs_nonneg E', abs_nonneg G]
    have hsplit : S_lt.card =
        (∑ s ∈ Finset.range (k - m),
          ((Finset.range (s + 1)).filter fun x : ℕ =>
            ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * (x : ℤ) < (k : ℤ) ^ 2 + E' * k)).card) +
        (∑ s ∈ Finset.Ico (k - m) k,
          ((Finset.range (s + 1)).filter fun x : ℕ =>
            ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * (x : ℤ) < (k : ℤ) ^ 2 + E' * k)).card) := by
      rw [hcard_sum, ← Finset.sum_range_add_sum_Ico _ (by omega : k - m ≤ k)]
    have hpart1 : ∀ s ∈ Finset.range (k - m),
        ((Finset.range (s + 1)).filter fun x : ℕ =>
          ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * (x : ℤ) < (k : ℤ) ^ 2 + E' * k)).card = s + 1 := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hfilt : (Finset.range (s + 1)).filter (fun x : ℕ =>
          ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * (x : ℤ) < (k : ℤ) ^ 2 + E' * k)) = Finset.range (s + 1) := by
        rw [Finset.filter_eq_self]
        intro x hx
        rw [Finset.mem_range] at hx
        set u : ℤ := (k : ℤ) - s - (m : ℤ) - 1
        set v : ℤ := (s : ℤ)
        have hu : 0 ≤ u := by omega
        have hv : 0 ≤ v := by omega
        have hident : ((k : ℤ) ^ 2 + E' * k) - ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * s) =
            ((m : ℤ) + 1 + u) ^ 2 + ((m : ℤ) + 1 + u) * E' + 2 * (u + 1) * v := by
          have hk_eq : (k : ℤ) = (m : ℤ) + 1 + u + v := by omega
          rw [hk_eq]; ring
        have hpos_diff : 0 < ((m : ℤ) + 1 + u) ^ 2 + ((m : ℤ) + 1 + u) * E' + 2 * (u + 1) * v := by
          by_cases huE : |E'| ≤ u
          · have h1 : 0 < ((m : ℤ) + 1 + u) * ((m : ℤ) + 1 + u + E') := by
              nlinarith only [hm1, hu, huE, neg_abs_le E']
            have h2 : 0 ≤ 2 * (u + 1) * v := by nlinarith only [hu, hv]
            nlinarith only [h1, h2]
          · push Not at huE
            have hk_eq : (k : ℤ) = (m : ℤ) + 1 + u + v := by omega
            have hv_big : 2 * (|E'| + (m : ℤ) + 2) ^ 2 ≤ v := by
              nlinarith only [hk, hk_eq, huE, abs_nonneg E', abs_nonneg G, hm1, hu]
            have h1 : -((m : ℤ) + 1 + u) * |E'| ≤ ((m : ℤ) + 1 + u) * E' := by
              nlinarith only [hm1, hu, neg_abs_le E']
            have h2 : ((m : ℤ) + 1 + u) * |E'| < 2 * (u + 1) * v := by
              nlinarith only [hv_big, huE, hm1, hu, abs_nonneg E']
            have hsq : 0 ≤ ((m : ℤ) + 1 + u) ^ 2 := sq_nonneg _
            linarith
        have h2mx : 2 * (m : ℤ) * (x : ℤ) ≤ 2 * (m : ℤ) * s := by
          have hxs : (x : ℤ) ≤ (s : ℤ) := by omega
          nlinarith only [hm1, hxs]
        linarith only [hident, hpos_diff, h2mx]
      rw [hfilt, Finset.card_range]
    have hsum1_eq : 2 * ∑ s ∈ Finset.range (k - m),
        ((Finset.range (s + 1)).filter fun x : ℕ =>
          ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * (x : ℤ) < (k : ℤ) ^ 2 + E' * k)).card =
        (k - m) * (k - m + 1) := by
      rw [Finset.sum_congr rfl hpart1]
      have hsr : ∀ n : ℕ, 2 * ∑ s ∈ Finset.range n, (s + 1) = n * (n + 1) := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      exact hsr (k - m)
    have hpart2_each : ∀ s ∈ Finset.Ico (k - m) k,
        |2 * (m : ℤ) * (((Finset.range (s + 1)).filter fun x : ℕ =>
            ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * (x : ℤ) < (k : ℤ) ^ 2 + E' * k)).card : ℤ) -
          2 * ((k - s : ℕ) : ℤ) * (k : ℤ)| ≤ 4 * (m : ℤ) * ((m : ℤ) + |E'| + 3) := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      set j : ℕ := k - s
      have hj1 : 1 ≤ j := by omega
      have hjm : j ≤ m := by omega
      have hs_eq : (s : ℤ) = (k : ℤ) - j := by omega
      set R : ℤ := (j : ℤ) * (2 * (k : ℤ) - j + E')
      have hR_pos : 0 < R := by nlinarith [abs_nonneg E', neg_abs_le E', abs_nonneg G]
      have hcond_iff : ∀ x : ℕ,
          ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * (x : ℤ) < (k : ℤ) ^ 2 + E' * k) ↔
            2 * (m : ℤ) * (x : ℤ) < R := by
        intro x
        have : ((k : ℤ) ^ 2 + E' * k) - ((s : ℤ) ^ 2 + E' * s) = R := by
          rw [hs_eq]; dsimp [R]; ring
        constructor <;> intro h <;> linarith
      set T : ℕ := ((R - 1).toNat / (2 * m)) + 1
      have hR1 : ((R - 1).toNat : ℤ) = R - 1 := Int.toNat_of_nonneg (by omega)
      have hT_iff : ∀ x : ℕ, 2 * (m : ℤ) * (x : ℤ) < R ↔ x < T := by
        intro x
        constructor
        · intro hx
          have hle_z : ((2 * m * x : ℕ) : ℤ) ≤ ((R - 1).toNat : ℤ) := by
            push_cast; linarith only [hx, hR1]
          have hle : 2 * m * x ≤ (R - 1).toNat := by exact_mod_cast hle_z
          have hdiv : x ≤ (R - 1).toNat / (2 * m) :=
            (Nat.le_div_iff_mul_le (by omega : 0 < 2 * m)).mpr (by linarith)
          omega
        · intro hx
          have hle : x ≤ (R - 1).toNat / (2 * m) := by omega
          have hmul : 2 * m * x ≤ (R - 1).toNat :=
            le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_div_le _ _)
          have hmul_z : ((2 * m * x : ℕ) : ℤ) ≤ ((R - 1).toNat : ℤ) := by exact_mod_cast hmul
          push_cast at hmul_z
          linarith only [hmul_z, hR1]
      have hfilt_eq : ((Finset.range (s + 1)).filter fun x : ℕ =>
            ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * (x : ℤ) < (k : ℤ) ^ 2 + E' * k)) =
          Finset.range (min (s + 1) T) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, hcond_iff, hT_iff]
      rw [hfilt_eq, Finset.card_range]
      have h2mT_lo : R ≤ 2 * (m : ℤ) * T := by
        have h1 : (R - 1).toNat < (2 * m) * ((R - 1).toNat / (2 * m) + 1) :=
          Nat.lt_mul_div_succ (R - 1).toNat (by omega : 0 < 2 * m)
        have h1z : ((R - 1).toNat : ℤ) < (2 * (m : ℤ)) * (T : ℤ) := by exact_mod_cast h1
        linarith
      have h2mT_hi : 2 * (m : ℤ) * T ≤ R + 2 * m := by
        have h1 : (2 * m) * ((R - 1).toNat / (2 * m)) ≤ (R - 1).toNat :=
          Nat.mul_div_le (R - 1).toNat (2 * m)
        have h1z : (2 * (m : ℤ)) * (((R - 1).toNat / (2 * m) : ℕ) : ℤ) ≤ ((R - 1).toNat : ℤ) := by
          exact_mod_cast h1
        have hT_z : (T : ℤ) = (((R - 1).toNat / (2 * m) : ℕ) : ℤ) + 1 := by push_cast [T]; rfl
        nlinarith only [h1z, hT_z, hR1]
      have hR_close : |R - 2 * (j : ℤ) * k| ≤ (j : ℤ) * ((j : ℤ) + |E'|) := by
        have hdiff : R - 2 * (j : ℤ) * k = (j : ℤ) * (E' - j) := by dsimp [R]; ring
        rw [hdiff, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        have hEj : |E' - (j : ℤ)| ≤ |E'| + j :=
          abs_le.mpr ⟨by linarith [neg_abs_le E', Nat.cast_nonneg (α := ℤ) j],
                      by linarith [le_abs_self E', Nat.cast_nonneg (α := ℤ) j]⟩
        nlinarith only [hEj, Nat.cast_nonneg (α := ℤ) j]
      have hj1_z : (1 : ℤ) ≤ (j : ℤ) := by omega
      have hjm_z : (j : ℤ) ≤ (m : ℤ) := by omega
      have hm1_z : (1 : ℤ) ≤ (m : ℤ) := by omega
      have hj_bound : (j : ℤ) * ((j : ℤ) + |E'|) ≤ (m : ℤ) * ((m : ℤ) + |E'|) := by
        nlinarith only [hj1_z, hjm_z, abs_nonneg E']
      by_cases hmin : T ≤ s + 1
      · rw [min_eq_right hmin, abs_le]
        have hRc := abs_le.mp hR_close
        constructor <;> nlinarith only [h2mT_lo, h2mT_hi, hRc.1, hRc.2, hj_bound, hm1_z, abs_nonneg E']
      · push Not at hmin
        rw [min_eq_left (le_of_lt hmin)]
        have hjm_eq : j = m := by
          by_contra hne
          have hj_lt : (j : ℤ) + 1 ≤ (m : ℤ) := by omega
          have h2m_cmp : 2 * (m : ℤ) * (T : ℤ) ≤ 2 * (m : ℤ) * ((s : ℤ) + 1) := by
            rw [hs_eq]
            have hRc := abs_le.mp hR_close
            nlinarith only [h2mT_hi, hRc.2, hj_bound, hj_lt, hj1_z, hjm_z, hm1_z, hk, abs_nonneg E', abs_nonneg G]
          have : (T : ℤ) ≤ (s : ℤ) + 1 := by nlinarith only [h2m_cmp, hm1_z]
          omega
        have hks_m : ((k - s : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hjm_eq
        rw [hjm_eq] at hs_eq
        rw [hks_m, abs_le]
        push_cast
        constructor <;> nlinarith only [hs_eq, hm1_z, abs_nonneg E']
    have hsum_j : ∑ s ∈ Finset.Ico (k - m) k, (2 * ((k - s : ℕ) : ℤ) * (k : ℤ)) =
        (m : ℤ) * ((m : ℤ) + 1) * (k : ℤ) := by
      have hbij_j : ∑ s ∈ Finset.Ico (k - m) k, ((k - s : ℕ) : ℤ) =
          ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℤ) := by
        refine Finset.sum_bij (fun s _ => k - s - 1) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega
        · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Ico] at hs₁ hs₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨k - (j + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro s hs; rw [Finset.mem_Ico] at hs; omega
      have hsr : 2 * ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
        have hnat : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j + 1) = n * (n + 1) := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
        exact_mod_cast hnat m
      calc ∑ s ∈ Finset.Ico (k - m) k, (2 * ((k - s : ℕ) : ℤ) * (k : ℤ))
          = (2 * ∑ s ∈ Finset.Ico (k - m) k, ((k - s : ℕ) : ℤ)) * (k : ℤ) := by
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = (2 * ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℤ)) * (k : ℤ) := by rw [hbij_j]
        _ = (m : ℤ) * ((m : ℤ) + 1) * (k : ℤ) := by rw [hsr]
    have hpart2_sum : |2 * (m : ℤ) * ((∑ s ∈ Finset.Ico (k - m) k,
          ((Finset.range (s + 1)).filter fun x : ℕ =>
            ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * (x : ℤ) < (k : ℤ) ^ 2 + E' * k)).card : ℕ) : ℤ) -
        (m : ℤ) * ((m : ℤ) + 1) * (k : ℤ)| ≤ 4 * (m : ℤ) * (m : ℤ) * ((m : ℤ) + |E'| + 3) := by
      rw [Nat.cast_sum, Finset.mul_sum, ← hsum_j, ← Finset.sum_sub_distrib]
      calc |∑ s ∈ Finset.Ico (k - m) k, _|
          ≤ ∑ s ∈ Finset.Ico (k - m) k, |2 * (m : ℤ) * _ - 2 * ((k - s : ℕ) : ℤ) * k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.Ico (k - m) k, (4 * (m : ℤ) * ((m : ℤ) + |E'| + 3)) :=
            Finset.sum_le_sum hpart2_each
        _ = ((Finset.Ico (k - m) k).card : ℤ) * (4 * (m : ℤ) * ((m : ℤ) + |E'| + 3)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 4 * (m : ℤ) * (m : ℤ) * ((m : ℤ) + |E'| + 3) := by
            rw [Nat.card_Ico]; have : k - (k - m) = m := by omega
            rw [this]; ring
    have hv0k := hv' 0 k
    simp only [Nat.cast_zero, zero_add, mul_zero, add_zero] at hv0k
    have h1z : 2 * (m : ℤ) * (e' (0, k) : ℤ) = (m : ℤ) * ((k : ℤ) ^ 2 + E' * k + G) := by
      nlinarith only [hv0k]
    have hsplit_z : 2 * (m : ℤ) * (e' (0, k) : ℤ) =
        (m : ℤ) * (((k - m : ℕ) : ℤ) * ((k - m : ℕ) + 1)) +
        2 * (m : ℤ) * ((∑ s ∈ Finset.Ico (k - m) k,
          ((Finset.range (s + 1)).filter fun x : ℕ =>
            ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * (x : ℤ) < (k : ℤ) ^ 2 + E' * k)).card : ℕ) : ℤ) := by
      rw [← hcard_lt, hsplit, Nat.cast_add]
      have hs1z : 2 * ((∑ s ∈ Finset.range (k - m),
          ((Finset.range (s + 1)).filter fun x : ℕ =>
            ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * (x : ℤ) < (k : ℤ) ^ 2 + E' * k)).card : ℕ) : ℤ) =
          ((k - m : ℕ) : ℤ) * ((k - m : ℕ) + 1) := by exact_mod_cast hsum1_eq
      nlinarith only [hs1z]
    have hkm_cast : ((k - m : ℕ) : ℤ) = (k : ℤ) - m := by omega
    rw [hkm_cast] at hsplit_z
    set S2 : ℤ := ((∑ s ∈ Finset.Ico (k - m) k,
      ((Finset.range (s + 1)).filter fun x : ℕ =>
        ((s : ℤ) ^ 2 + E' * s + 2 * (m : ℤ) * (x : ℤ) < (k : ℤ) ^ 2 + E' * k)).card : ℕ) : ℤ)
    have hp2 := abs_le.mp hpart2_sum
    have hm1_z : (1 : ℤ) ≤ (m : ℤ) := by omega
    have hident : (m : ℤ) * (E' - (2 - (m : ℤ))) * (k : ℤ) =
        (2 * (m : ℤ) * S2 - (m : ℤ) * ((m : ℤ) + 1) * (k : ℤ)) +
        (m : ℤ) * ((m : ℤ) ^ 2 - (m : ℤ)) - (m : ℤ) * G := by
      have hdiff : (m : ℤ) * ((k : ℤ) ^ 2 + E' * k + G) =
          (m : ℤ) * (((k : ℤ) - m) * ((k : ℤ) - m + 1)) + 2 * (m : ℤ) * S2 := by
        rw [← h1z, hsplit_z]
      linear_combination hdiff
    have hcub : 4 * (m : ℤ) * ((m : ℤ) + |E'| + 3) + (m : ℤ) ^ 2 ≤
        20 * ((m : ℤ) + |E'| + 5) ^ 2 := by
      nlinarith only [hm1_z, abs_nonneg E']
    have hcub_m : 4 * (m : ℤ) * (m : ℤ) * ((m : ℤ) + |E'| + 3) + (m : ℤ) * ((m : ℤ) ^ 2 - (m : ℤ)) ≤
        20 * (m : ℤ) * ((m : ℤ) + |E'| + 5) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hcub (by omega : (0 : ℤ) ≤ (m : ℤ))
      nlinarith only [h1, hm1_z]
    have hmG : |(m : ℤ) * G| = (m : ℤ) * |G| := by
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (m : ℤ))]
    have hmG_le : -(m : ℤ) * |G| ≤ (m : ℤ) * G ∧ (m : ℤ) * G ≤ (m : ℤ) * |G| := by
      have := abs_le.mp (le_of_eq hmG)
      exact ⟨by linarith, by linarith⟩
    have hm_sq_nn : 0 ≤ (m : ℤ) * ((m : ℤ) ^ 2 - (m : ℤ)) := by
      have : 0 ≤ (m : ℤ) ^ 2 - (m : ℤ) := by nlinarith only [hm1_z]
      exact mul_nonneg (by omega) this
    rw [hident, abs_le]
    constructor <;> linarith only [hp2.1, hp2.2, hcub_m, hmG_le.1, hmG_le.2, hm_sq_nn]
  have hE'_eq : E' = 2 - (m : ℤ) := by
    by_contra hne
    set C0 : ℤ := 20 * (m : ℤ) * ((m : ℤ) + |E'| + 5) ^ 2 + (m : ℤ) * |G|
    have hC0_nn : 0 ≤ C0 := by dsimp [C0]; positivity
    let k : ℕ := (4 * (|E'| + (m : ℤ) + 2) ^ 2 + |G| + C0 + 200).toNat
    have hk_eq : (k : ℤ) = 4 * (|E'| + (m : ℤ) + 2) ^ 2 + |G| + C0 + 200 :=
      Int.toNat_of_nonneg (by positivity)
    have hbound := hcount_lt k (by linarith)
    have hne1 : 1 ≤ |(m : ℤ) * (E' - (2 - (m : ℤ)))| :=
      Int.one_le_abs (mul_ne_zero (by omega) (sub_ne_zero.mpr hne))
    have hk_abs : |(k : ℤ)| = (k : ℤ) := abs_of_nonneg (Nat.cast_nonneg k)
    rw [abs_mul, hk_abs] at hbound
    nlinarith only [hbound, hne1, hk_eq, hC0_nn, abs_nonneg E', abs_nonneg G]
  have hm_odd : m % 2 = 1 := by
    rcases hE'_odd with ⟨t, ht⟩
    omega
  have hm_eq_1 : m = 1 := by
    by_contra hm_ne
    have hm3 : 3 ≤ m := by omega
    set y1 : ℕ := (3 * m - 5) / 2
    set y2 : ℕ := (3 * m - 1) / 2
    have hy1 : 2 * (y1 : ℤ) = 3 * (m : ℤ) - 5 := by omega
    have hy2 : 2 * (y2 : ℤ) = 3 * (m : ℤ) - 1 := by omega
    have h1 := hv' 1 y1
    have h2 := hv' 0 y2
    have h4eq : 4 * (2 * (e' (1, y1) : ℤ)) = 4 * (2 * (e' (0, y2) : ℤ)) := by
      rw [← h1, ← h2, hD'_eq, hE'_eq]
      push_cast
      linear_combination (2 * (y1 : ℤ) + 3 * (m : ℤ) - 1) * hy1 -
        (2 * (y2 : ℤ) + 3 * (m : ℤ) - 1) * hy2 + 2 * (2 - (m : ℤ)) * (hy1 - hy2)
    have heq : e' (1, y1) = e' (0, y2) := by omega
    have hinj := e'.injective heq
    simp at hinj
  have hE1 : E' = 1 := by omega
  have hD3 : D' = 3 := by omega
  have hG0 : G = 0 := by
    obtain ⟨⟨x0, y0⟩, hxy0⟩ := e'.surjective 0
    have h0 := hv' x0 y0
    rw [hD3, hE1, hxy0] at h0
    have h00 := hv' 0 0
    simp only [Nat.cast_zero, add_zero, sq, mul_zero, zero_add] at h00
    have hge0 : 0 ≤ ((x0 : ℤ) + y0) ^ 2 + 3 * x0 + y0 := by positivity
    omega
  exact ⟨hD3, hE1, hG0⟩

private lemma quad_pairing_coeffs
    (hFew : PolynomialValues.FewValues)
    (A B C D E G : ℤ) (e : ℕ × ℕ ≃ ℕ)
    (hval : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G = 2 * (e (x, y) : ℤ))
    (hdeg : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    (A = 1 ∧ B = 2 ∧ C = 1 ∧ D = 3 ∧ E = 1 ∧ G = 0) ∨
    (A = 1 ∧ B = 2 ∧ C = 1 ∧ D = 1 ∧ E = 3 ∧ G = 0) := by
  have hB_even : 2 ∣ B := by
    have h11 := hval 1 1; have h10 := hval 1 0; have h01 := hval 0 1; have h00 := hval 0 0
    simp at h11 h10 h01 h00
    exact ⟨(e (1, 1) : ℤ) - (e (1, 0) : ℤ) - (e (0, 1) : ℤ) + (e (0, 0) : ℤ), by linarith⟩
  have hA_pos : 0 < A := quad_A_pos A B C D E G e hval hdeg
  let e_swap : ℕ × ℕ ≃ ℕ := Equiv.prodComm ℕ ℕ |>.trans e
  have hval_swap : ∀ x y : ℕ,
      C * (x : ℤ) ^ 2 + B * x * y + A * y ^ 2 + E * x + D * y + G = 2 * (e_swap (x, y) : ℤ) := by
    intro x y
    have h := hval y x
    simp only [e_swap, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
    linarith
  have hC_pos : 0 < C := quad_A_pos C B A E D G e_swap hval_swap (by tauto)
  have ⟨hdisc, hB_nn⟩ := quad_disc_and_B_nonneg hFew A B C D E G e hval hA_pos hC_pos
  have hB_ge_2 : 2 ≤ B := by nlinarith
  have ⟨hA1, hB2, hC1⟩ := quad_ABC_eq_121 A B C D E G e hval hA_pos hC_pos hB_ge_2 hB_even
  subst hA1; subst hB2; subst hC1
  have hDE_ne : D ≠ E := by
    intro hDE
    have h1 := hval 1 0; have h2 := hval 0 1
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
      add_zero, zero_add, sq] at h1 h2
    rw [hDE] at h1
    have heq : 2 * (e (1, 0) : ℤ) = 2 * (e (0, 1) : ℤ) := by linarith
    have := e.injective (by omega : e (1, 0) = e (0, 1))
    simp at this
  rcases lt_or_gt_of_ne hDE_ne with hlt | hgt
  · have hres := quad_solve_DE E D G e_swap (fun x y => by linarith [hval_swap x y]) hlt
    exact Or.inr ⟨rfl, rfl, rfl, hres.2.1, hres.1, hres.2.2⟩
  · have hres := quad_solve_DE D E G e (fun x y => by linarith [hval x y]) hgt
    exact Or.inl ⟨rfl, rfl, rfl, hres.1, hres.2.1, hres.2.2⟩

theorem fueterPolyaConjecture_pairingUnique_of_polynomialValues
    (hPV : PolynomialValues.Statement) :
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique := by
  intro f e hf
  have hdeg2 : f.totalDegree = 2 := degree_two_of_pairing hPV.2.1 f e hf
  obtain ⟨a, b, c, d, e', g, hf_eq⟩ := mvPoly_deg_le_two_eq f (le_of_eq hdeg2)
  have heval : ∀ x y : ℕ,
      a * (x : ℝ) ^ 2 + b * x * y + c * y ^ 2 + d * x + e' * y + g = (e (x, y) : ℝ) := by
    intro x y
    have h := hf x y
    rw [hf_eq] at h
    simpa [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, MvPolynomial.eval_pow, mul_assoc] using h
  let f00 : ℤ := (e (0, 0) : ℤ)
  let f10 : ℤ := (e (1, 0) : ℤ)
  let f20 : ℤ := (e (2, 0) : ℤ)
  let f01 : ℤ := (e (0, 1) : ℤ)
  let f02 : ℤ := (e (0, 2) : ℤ)
  let f11 : ℤ := (e (1, 1) : ℤ)
  let A : ℤ := f20 - 2 * f10 + f00
  let B : ℤ := 2 * (f11 - f10 - f01 + f00)
  let C : ℤ := f02 - 2 * f01 + f00
  let D : ℤ := 4 * f10 - f20 - 3 * f00
  let E : ℤ := 4 * f01 - f02 - 3 * f00
  let G : ℤ := 2 * f00
  have h00 := heval 0 0
  have h10 := heval 1 0
  have h20 := heval 2 0
  have h01 := heval 0 1
  have h02 := heval 0 2
  have h11 := heval 1 1
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h00 h10 h20 h01 h02 h11
  have hA : (A : ℝ) = 2 * a := by simp only [A, f00, f10, f20]; push_cast; linarith
  have hB : (B : ℝ) = 2 * b := by simp only [B, f00, f10, f01, f11]; push_cast; linarith
  have hC : (C : ℝ) = 2 * c := by simp only [C, f00, f01, f02]; push_cast; linarith
  have hD : (D : ℝ) = 2 * d := by simp only [D, f00, f10, f20]; push_cast; linarith
  have hE : (E : ℝ) = 2 * e' := by simp only [E, f00, f01, f02]; push_cast; linarith
  have hG : (G : ℝ) = 2 * g := by simp only [G, f00]; push_cast; linarith
  have hval : ∀ x y : ℕ, A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G = 2 * (e (x, y) : ℤ) := by
    intro x y
    have hr : ((A * (x : ℤ) ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + G : ℤ) : ℝ) =
        ((2 * (e (x, y) : ℤ) : ℤ) : ℝ) := by
      push_cast; rw [hA, hB, hC, hD, hE, hG]; linarith [heval x y]
    exact_mod_cast hr
  have hdeg_ne : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hA0, hB0, hC0⟩
    have ha0 : a = 0 := by rw [hA0] at hA; norm_num at hA; linarith
    have hb0 : b = 0 := by rw [hB0] at hB; norm_num at hB; linarith
    have hc0 : c = 0 := by rw [hC0] at hC; norm_num at hC; linarith
    have hle1 : f.totalDegree ≤ 1 := by
      rw [hf_eq, ha0, hb0, hc0]
      simp only [map_zero, zero_mul, zero_add]
      have h1 : (MvPolynomial.C d * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
        le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
      have h2 : (MvPolynomial.C e' * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
        le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
      have h3 : (MvPolynomial.C g : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have h12 : (MvPolynomial.C d * MvPolynomial.X 0 + MvPolynomial.C e' * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
        le_trans (MvPolynomial.totalDegree_add _ _) (max_le h1 h2)
      exact le_trans (MvPolynomial.totalDegree_add
          (MvPolynomial.C d * MvPolynomial.X 0 + MvPolynomial.C e' * MvPolynomial.X 1)
          (MvPolynomial.C g)) (max_le h12 h3)
    omega
  have hres := quad_pairing_coeffs hPV.1 A B C D E G e hval hdeg_ne
  rcases hres with ⟨hA1, hB2, hC1, hD3, hE1, hG0⟩ | ⟨hA1, hB2, hC1, hD1, hE3, hG0⟩
  · left
    have ha : a = 1 / 2 := by rw [hA1] at hA; norm_num at hA; linarith
    have hb : b = 1 := by rw [hB2] at hB; norm_num at hB; linarith
    have hc : c = 1 / 2 := by rw [hC1] at hC; norm_num at hC; linarith
    have hd : d = 3 / 2 := by rw [hD3] at hD; norm_num at hD; linarith
    have he' : e' = 1 / 2 := by rw [hE1] at hE; norm_num at hE; linarith
    have hg : g = 0 := by rw [hG0] at hG; norm_num at hG; linarith
    rw [hf_eq, ha, hb, hc, hd, he', hg]
    have h2 : (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
    rw [h2]
    simp only [mul_add, ← mul_assoc, ← map_mul, map_zero, add_zero]
    norm_num
    simp only [map_ofNat]
    ring
  · right
    have ha : a = 1 / 2 := by rw [hA1] at hA; norm_num at hA; linarith
    have hb : b = 1 := by rw [hB2] at hB; norm_num at hB; linarith
    have hc : c = 1 / 2 := by rw [hC1] at hC; norm_num at hC; linarith
    have hd : d = 1 / 2 := by rw [hD1] at hD; norm_num at hD; linarith
    have he' : e' = 3 / 2 := by rw [hE3] at hE; norm_num at hE; linarith
    have hg : g = 0 := by rw [hG0] at hG; norm_num at hG; linarith
    rw [hf_eq, ha, hb, hc, hd, he', hg]
    have h2 : (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
    rw [h2]
    simp only [mul_add, ← mul_assoc, ← map_mul, map_zero, add_zero]
    norm_num
    simp only [map_ofNat]
    ring

/-! ## 4. `FourTermEquation.Statement → ∃ N₀, FueterPolyaConjecture.RatInjective N₀` -/

private lemma not_pow_eq_three_rat {q : ℚ} {n : ℕ} (hn : 2 ≤ n) (h : q ^ n = 3) : False := by
  have hnum : q.num ^ n = 3 * (q.den : ℤ) ^ n := by
    have hq : (q.num : ℚ) / q.den = q := Rat.num_div_den q
    rw [← hq, div_pow] at h
    have hden : (q.den : ℚ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast q.den_nz)
    have h1 : (q.num : ℚ) ^ n = 3 * (q.den : ℚ) ^ n := (div_eq_iff hden).mp h
    exact_mod_cast h1
  have habs : q.num.natAbs ^ n = 3 * q.den ^ n := by
    have h1 : ((q.num ^ n).natAbs : ℕ) = (3 * (q.den : ℤ) ^ n).natAbs := congrArg Int.natAbs hnum
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
  have h3dvd : 3 ∣ q.num.natAbs ^ n := ⟨q.den ^ n, habs⟩
  have h3_num : 3 ∣ q.num.natAbs := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three) h3dvd
  rcases h3_num with ⟨k, hk⟩
  rw [hk, mul_pow] at habs
  have h3_pow : 3 ^ n = 3 * 3 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rw [h3_pow, mul_assoc] at habs
  have hcancel : 3 ^ (n - 1) * k ^ n = q.den ^ n := Nat.eq_of_mul_eq_mul_left (by norm_num) habs
  have h3_dvd_den_pow : 3 ∣ q.den ^ n := by
    rw [← hcancel]
    have h1 : 3 ∣ 3 ^ (n - 1) := dvd_pow_self 3 (by omega)
    exact dvd_mul_of_dvd_left h1 _
  have h3_den : 3 ∣ q.den := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three) h3_dvd_den_pow
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h3_one : 3 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd ⟨k, hk⟩ h3_den
  omega

private lemma clear_den_coprime_fin4 (x : Fin 4 → ℚ) (hx : x ≠ 0) :
    ∃ (t : ℚ) (u : Fin 4 → ℤ), t ≠ 0 ∧ Finset.univ.gcd u = 1 ∧
      ∀ i : Fin 4, x i = t * (u i : ℚ) := by
  let D : ℕ := ∏ i : Fin 4, (x i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (x i).den_pos
  have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  let v : Fin 4 → ℤ := fun i => (x i).num * ((D / (x i).den : ℕ) : ℤ)
  have hv_eq : ∀ i : Fin 4, (v i : ℚ) = (D : ℚ) * x i := by
    intro i
    have hdvd : (x i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hmul : ((D / (x i).den : ℕ) : ℚ) * (x i).den = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hq : ((x i).num : ℚ) = x i * (x i).den := by
      have := Rat.num_div_den (x i)
      have hne : ((x i).den : ℚ) ≠ 0 := by exact_mod_cast (x i).den_nz
      exact (div_eq_iff hne).mp this
    simp only [v, Int.cast_mul, Int.cast_natCast]
    rw [hq]
    linear_combination x i * hmul
  let gN : ℕ := Finset.univ.gcd (fun i => (v i).natAbs)
  have hv_ne : ∃ i : Fin 4, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    ext i
    have h1 := hv_eq i
    rw [hall i, Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hD_ne
  have hgN_pos : 0 < gN := by
    by_contra h0
    have hg0 : gN = 0 := by omega
    rcases hv_ne with ⟨i, hi⟩
    have hdvd : gN ∣ (v i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
    rw [hg0, zero_dvd_iff] at hdvd
    exact hi (Int.natAbs_eq_zero.mp hdvd)
  let g : ℤ := (gN : ℤ)
  have hg_ne : g ≠ 0 := Int.natCast_ne_zero.mpr hgN_pos.ne'
  have hg_dvd : ∀ i : Fin 4, g ∣ v i := by
    intro i
    exact Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  let u : Fin 4 → ℤ := fun i => v i / g
  have hu_mul : ∀ i : Fin 4, g * u i = v i := fun i => Int.mul_ediv_cancel' (hg_dvd i)
  have hu_gcd : Finset.univ.gcd u = 1 := by
    have hgn : normalize g = g := Int.normalize_of_nonneg (Nat.cast_nonneg gN)
    have h1 : (Finset.univ.gcd fun i => g * u i) = normalize g * Finset.univ.gcd u :=
      Finset.gcd_mul_left (s := Finset.univ) (f := u) (a := g)
    have h2 : (fun i => g * u i) = v := funext hu_mul
    rw [h2, hgn] at h1
    -- Show Finset.univ.gcd v = g!
    have hgv_dvd : g ∣ Finset.univ.gcd v := Finset.dvd_gcd fun i _ => hg_dvd i
    have hgv_abs : (Finset.univ.gcd v).natAbs ∣ gN := by
      refine Finset.dvd_gcd fun i _ => ?_
      exact Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    have hg_abs_dvd : gN ∣ (Finset.univ.gcd v).natAbs :=
      Int.natCast_dvd.mp hgv_dvd
    have habs_eq : (Finset.univ.gcd v).natAbs = gN := Nat.dvd_antisymm hgv_abs hg_abs_dvd
    have hgv_nn : 0 ≤ Finset.univ.gcd v := by
      have hnorm : normalize (Finset.univ.gcd v) = Finset.univ.gcd v := Finset.normalize_gcd
      rcases le_total 0 (Finset.univ.gcd v) with h | h
      · exact h
      · rw [Int.normalize_of_nonpos h] at hnorm
        omega
    have hgv_eq : Finset.univ.gcd v = g := by omega
    rw [hgv_eq] at h1
    have h3 : g * Finset.univ.gcd u = g * 1 := by linarith
    exact mul_left_cancel₀ hg_ne h3
  refine ⟨(g : ℚ) / (D : ℚ), u, div_ne_zero (by exact_mod_cast hg_ne) hD_ne, hu_gcd, ?_⟩
  intro i
  have h1 := hv_eq i
  have h2 : (v i : ℚ) = (g : ℚ) * (u i : ℚ) := by exact_mod_cast (hu_mul i).symm
  rw [h2] at h1
  field_simp [hD_ne]
  linarith

lemma pair_vanish_imp_eq {n : ℕ} (hodd : Odd n) (hn2 : 2 ≤ n) (p q : ℚ × ℚ)
    (heq : p.1 ^ n + 3 * p.2 ^ n = q.1 ^ n + 3 * q.2 ^ n)
    (hpair : ∃ i j : Fin 4, i ≠ j ∧
      (![(1 : ℚ), 3, -1, -3] i) * (![p.1, p.2, q.1, q.2] i) ^ n +
      (![(1 : ℚ), 3, -1, -3] j) * (![p.1, p.2, q.1, q.2] j) ^ n = 0) :
    p = q := by
  have hpow_inj : ∀ a b : ℚ, a ^ n = b ^ n → a = b := fun a b h => (hodd.pow_inj).mp h
  have hpow_neg : ∀ a : ℚ, (-a) ^ n = -(a ^ n) := fun a => hodd.neg_pow a
  have hno3 : ∀ a b : ℚ, a ^ n = 3 * b ^ n → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb; simp only [zero_pow (by omega : n ≠ 0), mul_zero] at hab
      exact ⟨eq_zero_of_pow_eq_zero hab, rfl⟩
    · exfalso
      apply not_pow_eq_three_rat hn2 (q := a / b)
      rw [div_pow, hab]
      have : b ^ n ≠ 0 := pow_ne_zero n hb
      field_simp
  have hno_neg3 : ∀ a b : ℚ, a ^ n = -3 * b ^ n → a = 0 ∧ b = 0 := by
    intro a b hab
    have h1 : (-a) ^ n = 3 * b ^ n := by rw [hpow_neg, hab]; ring
    obtain ⟨ha, hb⟩ := hno3 (-a) b h1
    exact ⟨neg_eq_zero.mp ha, hb⟩
  rcases hpair with ⟨i, j, hij, hvan⟩
  have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne hij
  have hvan_ord : ∃ a b : Fin 4, a < b ∧
      (![(1 : ℚ), 3, -1, -3] : Fin 4 → ℚ) a * (![p.1, p.2, q.1, q.2] : Fin 4 → ℚ) a ^ n +
      (![(1 : ℚ), 3, -1, -3] : Fin 4 → ℚ) b * (![p.1, p.2, q.1, q.2] : Fin 4 → ℚ) b ^ n = 0 := by
    rcases hlt_or with h | h
    · exact ⟨i, j, h, hvan⟩
    · exact ⟨j, i, h, by linarith⟩
  rcases hvan_ord with ⟨a, b, hab, hvan⟩
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceLT,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, one_mul] at hab hvan
  · -- (0, 1): p.1^n + 3 * p.2^n = 0
    have h12 : p.1 = 0 ∧ p.2 = 0 := hno_neg3 p.1 p.2 (by linarith)
    have h34 : q.1 = 0 ∧ q.2 = 0 := hno_neg3 q.1 q.2 (by
      rw [h12.1, h12.2, zero_pow (by omega : n ≠ 0)] at heq; linarith)
    exact Prod.ext (by rw [h12.1, h34.1]) (by rw [h12.2, h34.2])
  · -- (0, 2): p.1^n - q.1^n = 0
    have h1 : p.1 = q.1 := hpow_inj p.1 q.1 (by linarith)
    have h2 : p.2 = q.2 := hpow_inj p.2 q.2 (by linarith)
    exact Prod.ext h1 h2
  · -- (0, 3): p.1^n - 3 * q.2^n = 0
    have h14 : p.1 = 0 ∧ q.2 = 0 := hno3 p.1 q.2 (by linarith)
    have h32 : q.1 = 0 ∧ p.2 = 0 := hno3 q.1 p.2 (by
      rw [h14.1, h14.2, zero_pow (by omega : n ≠ 0)] at heq; linarith)
    exact Prod.ext (by rw [h14.1, h32.1]) (by rw [h32.2, h14.2])
  · -- (1, 2): 3 * p.2^n - q.1^n = 0
    have h32 : q.1 = 0 ∧ p.2 = 0 := hno3 q.1 p.2 (by linarith)
    have h14 : p.1 = 0 ∧ q.2 = 0 := hno3 p.1 q.2 (by
      rw [h32.1, h32.2, zero_pow (by omega : n ≠ 0)] at heq; linarith)
    exact Prod.ext (by rw [h14.1, h32.1]) (by rw [h32.2, h14.2])
  · -- (1, 3): 3 * p.2^n - 3 * q.2^n = 0
    have h2 : p.2 = q.2 := hpow_inj p.2 q.2 (by linarith)
    have h1 : p.1 = q.1 := hpow_inj p.1 q.1 (by linarith)
    exact Prod.ext h1 h2
  · -- (2, 3): -q.1^n - 3 * q.2^n = 0
    have h34 : q.1 = 0 ∧ q.2 = 0 := hno_neg3 q.1 q.2 (by linarith)
    have h12 : p.1 = 0 ∧ p.2 = 0 := hno_neg3 p.1 p.2 (by
      rw [h34.1, h34.2, zero_pow (by omega : n ≠ 0)] at heq; linarith)
    exact Prod.ext (by rw [h12.1, h34.1]) (by rw [h12.2, h34.2])

theorem fueterPolyaConjecture_ratInjective_exists_of_fourTermEquation
    (hFT : FourTermEquation.Statement) :
    ∃ N₀ : ℕ, FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective N₀ := by
  let c : Fin 4 → ℚ := ![1, 3, -1, -3]
  let R : ℝ := Height.logHeight c⁻¹ +
    ((ack 13 28 : ℝ) * FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm.count (F := ℚ)
        (fun v => ∃ i, v.valuation ℚ (c i) ≠ 1) +
      (ack 13 (Module.finrank ℚ ℚ + 29) : ℝ) * (1 + Real.log |(NumberField.discr ℚ : ℝ)|))
  refine ⟨max 8 (Nat.ceil (R / Real.log 2) + 1), ?_⟩
  intro n hodd hgt p q heq
  have hn7 : 7 ≤ n := by omega
  have hn8 : n ≠ 8 := by omega
  have hn2 : 2 ≤ n := by omega
  let x : Fin 4 → ℚ := ![p.1, p.2, q.1, q.2]
  have hc_ne : ∀ i : Fin 4, c i ≠ 0 := by
    intro i; fin_cases i <;> norm_num [c]
  have hsum0 : ∑ i : Fin 4, c i * x i ^ n = 0 := by
    simp only [Fin.sum_univ_four, c, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  by_cases hpair : ∃ i j : Fin 4, i ≠ j ∧ c i * x i ^ n + c j * x j ^ n = 0
  · exact pair_vanish_imp_eq hodd hn2 p q heq hpair
  · push Not at hpair
    have hht := hFT ℚ n hn7 hn8 c x hc_ne hsum0 hpair
    change (n : ℝ) * Height.logHeight x ≤ R at hht
    by_cases hx0 : x = 0
    · have hp1 : p.1 = 0 := by simpa [x] using congrFun hx0 0
      have hp2 : p.2 = 0 := by simpa [x] using congrFun hx0 1
      have hq1 : q.1 = 0 := by simpa [x] using congrFun hx0 2
      have hq2 : q.2 = 0 := by simpa [x] using congrFun hx0 3
      exact Prod.ext (by rw [hp1, hq1]) (by rw [hp2, hq2])
    · obtain ⟨t, u, ht_ne, hu_gcd, hu_eq⟩ := clear_den_coprime_fin4 x hx0
      have hx_smul : x = t • (((↑) : ℤ → ℚ) ∘ u) := by
        ext i; simp [hu_eq i]
      have hlog_eq : Height.logHeight x = Real.log ((⨆ i : Fin 4, |u i| : ℤ) : ℝ) := by
        rw [hx_smul, Height.logHeight_smul_eq_logHeight _ ht_ne,
          Rat.logHeight_eq_max_abs_of_gcd_eq_one hu_gcd]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hn_gt_R : R / Real.log 2 < (n : ℝ) := by
        have h1 : Nat.ceil (R / Real.log 2) < n := by omega
        exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
      have hlog_lt : Height.logHeight x < Real.log 2 := by
        have hR_lt : R < (n : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hn_gt_R
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        nlinarith
      rw [hlog_eq] at hlog_lt
      have hsup_pos : (0 : ℤ) < ⨆ i : Fin 4, |u i| := by
        by_contra hle
        push Not at hle
        have hall0 : ∀ i : Fin 4, u i = 0 := by
          intro i
          have h1 : |u i| ≤ ⨆ j : Fin 4, |u j| := Finite.le_ciSup (fun j => |u j|) i
          have h2 : |u i| ≤ 0 := le_trans h1 hle
          exact abs_nonpos_iff.mp h2
        have : Finset.univ.gcd u = 0 := Finset.gcd_eq_zero_iff.mpr fun i _ => hall0 i
        omega
      have hsup_lt_2 : (⨆ i : Fin 4, |u i| : ℤ) < 2 := by
        have h1 : ((⨆ i : Fin 4, |u i| : ℤ) : ℝ) < (2 : ℝ) :=
          (Real.log_lt_log_iff (by exact_mod_cast hsup_pos) (by norm_num)).mp hlog_lt
        exact_mod_cast h1
      have hu_small : ∀ i : Fin 4, -1 ≤ u i ∧ u i ≤ 1 := by
        intro i
        have h1 : |u i| ≤ ⨆ j : Fin 4, |u j| := Finite.le_ciSup (fun j => |u j|) i
        have h2 : |u i| ≤ 1 := by omega
        exact abs_le.mp h2
      have hu_pow : ∀ i : Fin 4, u i ^ n = u i := by
        intro i
        have ⟨hi1, hi2⟩ := hu_small i
        have hcases : u i = -1 ∨ u i = 0 ∨ u i = 1 := by omega
        rcases hcases with h | h | h
        · rw [h, hodd.neg_one_pow]
        · rw [h, zero_pow (by omega)]
        · rw [h, one_pow]
      have heq_u : u 0 + 3 * u 1 = u 2 + 3 * u 3 := by
        have h0 := hu_eq 0
        have h1 := hu_eq 1
        have h2 := hu_eq 2
        have h3 := hu_eq 3
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
        dsimp only at heq
        rw [h0, h1, h2, h3] at heq
        simp only [mul_pow] at heq
        have htn : t ^ n ≠ 0 := pow_ne_zero n ht_ne
        have hq_u : (u 0 : ℚ) ^ n + 3 * (u 1 : ℚ) ^ n = (u 2 : ℚ) ^ n + 3 * (u 3 : ℚ) ^ n := by
          apply mul_left_cancel₀ htn
          linear_combination heq
        have hz_u : u 0 ^ n + 3 * u 1 ^ n = u 2 ^ n + 3 * u 3 ^ n := by exact_mod_cast hq_u
        rw [hu_pow 0, hu_pow 1, hu_pow 2, hu_pow 3] at hz_u
        exact hz_u
      have ⟨hu0a, hu0b⟩ := hu_small 0
      have ⟨hu1a, hu1b⟩ := hu_small 1
      have ⟨hu2a, hu2b⟩ := hu_small 2
      have ⟨hu3a, hu3b⟩ := hu_small 3
      have hmatch : u 0 = u 2 ∧ u 1 = u 3 := by omega
      have hp1 : p.1 = q.1 := by
        have h0 := hu_eq 0; have h2 := hu_eq 2
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
        rw [h0, h2, hmatch.1]
      have hp2 : p.2 = q.2 := by
        have h1 := hu_eq 1; have h3 := hu_eq 3
        simp only [x, Matrix.cons_val_one, Matrix.cons_val] at h1 h3
        rw [h1, h3, hmatch.2]
      exact Prod.ext hp1 hp2

end Reductions.Diophantine

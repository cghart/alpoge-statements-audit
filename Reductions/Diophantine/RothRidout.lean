import StatementsOnly.EffectiveRoth
import StatementsOnly.EffectiveRidout
import StatementsOnly.ErdosSzemeredi

/-!
# Conditional Reductions: EffectiveRoth, EffectiveRidout, and ErdosSzemeredi

1. `rothExplicitThreshold_le_ridoutExplicit`: proves `rothExplicitThreshold d t ≤ ridoutExplicit d t`
   for `2 ≤ d`.
2. `effectiveRidout_empty_of_effectiveRoth`: derives the `S = ∅` specialization of
   `EffectiveRidout.Statement` from `EffectiveRoth.Statement`.
3. `effectiveRoth_at_ridoutExplicit_of_effectiveRidout`: derives the coprime nonzero Roth bound at
   threshold `ridoutExplicit` from `EffectiveRidout.Statement`.
4. `erdosSzemeredi_manyTerms_two_of_threeSets`: derives the `h = 2` case of
   `ErdosSzemeredi.ManyTerms` from `ErdosSzemeredi.ThreeSets`.
-/

namespace Reductions.Diophantine

/-! ## EffectiveRoth ↔ EffectiveRidout -/

private lemma nat_log_two_le_self (m : ℕ) : Nat.log 2 m ≤ m := by
  by_cases h : m = 0
  · subst h; simp
  · exact le_of_lt (Nat.log_lt_self 2 h)

theorem rothExplicitThreshold_le_ridoutExplicit (d t : ℕ) (hd : 2 ≤ d) :
    EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold d t ≤
      EffectiveRidout.Arithmetic.Roth.ridoutExplicit d t := by
  unfold EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold
    EffectiveRidout.Arithmetic.Roth.ridoutExplicit
  apply Nat.pow_le_pow_right (by norm_num)
  -- Show the exponent of rothExplicitThreshold is ≤ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000
  set E := (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)
  have hbase : 4 ≤ d + t + 2 := by omega
  have hE1 : 8 ≤ 2 * d + 4 := by omega
  have hE2 : 26 ≤ 24 * (t + 1) ^ 2 + 2 := by nlinarith
  have hE_ge_8_pow : 8 ^ (24 * (t + 1) ^ 2 + 2) ≤ E :=
    Nat.pow_le_pow_left hE1 _
  have hE_ge : 8 ^ 26 ≤ E := le_trans (Nat.pow_le_pow_right (by norm_num) hE2) hE_ge_8_pow
  -- Bound the three factors of the LHS exponent:
  -- 1) 2 ^ 64 ≤ (d + t + 2) ^ E
  -- 2) (t + 1) ^ 6 ≤ (d + t + 2) ^ E
  -- 3) (Nat.log 2 (d * (t + 1)) + 2) ^ 5 ≤ (d + t + 2) ^ E
  -- Then product ≤ ((d + t + 2) ^ E) ^ 3 ≤ ((d + t + 2) ^ E + 2) ^ 16000!
  have h1 : 2 ^ 64 ≤ (d + t + 2) ^ E := by
    calc 2 ^ 64 ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by
          have : 64 ≤ 8 ^ 26 := by norm_num
          omega)
      _ ≤ (d + t + 2) ^ E := Nat.pow_le_pow_left (by omega) E
  have h2 : (t + 1) ^ 6 ≤ (d + t + 2) ^ E := by
    calc (t + 1) ^ 6 ≤ (d + t + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      _ ≤ (d + t + 2) ^ E := Nat.pow_le_pow_right (by omega) (by
          have : 6 ≤ 8 ^ 26 := by norm_num
          omega)
  have hlog : Nat.log 2 (d * (t + 1)) + 2 ≤ (d + t + 2) ^ 2 := by
    have hlog1 : Nat.log 2 (d * (t + 1)) ≤ d * (t + 1) := nat_log_two_le_self _
    nlinarith
  have h3 : (Nat.log 2 (d * (t + 1)) + 2) ^ 5 ≤ (d + t + 2) ^ E := by
    calc (Nat.log 2 (d * (t + 1)) + 2) ^ 5
        ≤ ((d + t + 2) ^ 2) ^ 5 := Nat.pow_le_pow_left hlog 5
      _ = (d + t + 2) ^ 10 := by ring
      _ ≤ (d + t + 2) ^ E := Nat.pow_le_pow_right (by omega) (by
          have : 10 ≤ 8 ^ 26 := by norm_num
          omega)
  calc 2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5
      ≤ (d + t + 2) ^ E * (d + t + 2) ^ E * (d + t + 2) ^ E := by gcongr
    _ = ((d + t + 2) ^ E) ^ 3 := by ring
    _ ≤ ((d + t + 2) ^ E + 2) ^ 3 := Nat.pow_le_pow_left (Nat.le_add_right _ 2) 3
    _ ≤ ((d + t + 2) ^ E + 2) ^ 16000 :=
        Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 16000)

theorem effectiveRidout_empty_of_effectiveRoth
    (hRoth : EffectiveRoth.Statement) :
    ∀ d t : ℕ, 2 ≤ d →
      ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
        ∀ α : ℝ, Polynomial.aeval α f = 0 →
          ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y →
            (EffectiveRidout.Arithmetic.Roth.ridoutExplicit d t : ℝ) *
                (1 + Real.log (EffectiveRidout.Arithmetic.Roth.coefficientNorm f) +
                  EffectiveRidout.Arithmetic.Roth.logSum ∅) ≤ Real.log y →
            (y : ℝ) ^ (-2 - 1 / ((t : ℝ) + 1)) <
              |α - (x : ℝ) / (y : ℝ)| *
                ∏ l ∈ (∅ : Finset ℕ), ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) := by
  intro d t hd f hdeg hirr α hα x y _hx hy _hcop hC
  simp only [EffectiveRidout.Arithmetic.Roth.logSum, Finset.sum_empty, add_zero,
    Finset.prod_empty, mul_one] at hC ⊢
  have hthresh : (EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold f.natDegree t : ℝ) ≤
      (EffectiveRidout.Arithmetic.Roth.ridoutExplicit d t : ℝ) := by
    rw [hdeg]
    exact_mod_cast rothExplicitThreshold_le_ridoutExplicit d t hd
  have hnorm_ge_one : 1 ≤ EffectiveRidout.Arithmetic.Roth.coefficientNorm f := by
    unfold EffectiveRidout.Arithmetic.Roth.coefficientNorm
    have hne : f.leadingCoeff ≠ 0 := by
      intro h0
      have hf0 : f = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
      rw [hf0] at hdeg
      simp at hdeg
      omega
    have hmem : f.natDegree ∈ f.support := Polynomial.mem_support_iff.mpr hne
    have h1 : (1 : ℝ) ≤ |(f.coeff f.natDegree : ℝ)| := by
      have habs : (1 : ℤ) ≤ |f.coeff f.natDegree| := Int.one_le_abs hne
      exact_mod_cast habs
    have hle : |(f.coeff f.natDegree : ℝ)| ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(f.coeff i : ℝ)|) (fun i _ => abs_nonneg _) hmem
    linarith
  have hlog_nonneg : 0 ≤ 1 + Real.log (EffectiveRidout.Arithmetic.Roth.coefficientNorm f) := by
    have := Real.log_nonneg hnorm_ge_one
    linarith
  have hC' : (EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold f.natDegree t : ℝ) *
      (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log y := by
    calc _ ≤ (EffectiveRidout.Arithmetic.Roth.ridoutExplicit d t : ℝ) *
            (1 + Real.log (EffectiveRidout.Arithmetic.Roth.coefficientNorm f)) := by
          exact mul_le_mul_of_nonneg_right hthresh hlog_nonneg
      _ ≤ Real.log y := hC
  exact hRoth t f (hdeg ▸ hd) hirr α hα x y hy hC'

theorem effectiveRoth_at_ridoutExplicit_of_effectiveRidout
    (hRidout : EffectiveRidout.Statement) :
    ∀ (n : ℕ) (f : Polynomial ℤ), 2 ≤ f.natDegree →
      Irreducible (f.map (Int.castRingHom ℚ)) → ∀ (α : ℝ), Polynomial.aeval α f = 0 →
      ∀ (x y : ℤ), x ≠ 0 → 0 < y → IsCoprime x y →
      (EffectiveRidout.Arithmetic.Roth.ridoutExplicit f.natDegree n : ℝ) *
        (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log y →
      (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - (x : ℝ) / (y : ℝ)| := by
  intro n f hf hirr α hα x y hx hy hcop hC
  have h := hRidout f.natDegree n hf f rfl hirr α hα ∅ (by simp) x y hx hy hcop
  simp only [EffectiveRidout.Arithmetic.Roth.logSum, Finset.sum_empty, add_zero,
    Finset.prod_empty, mul_one, EffectiveRidout.Arithmetic.Roth.coefficientNorm] at h
  exact h hC

/-! ## ErdosSzemeredi: ThreeSets → h = 2 case of ManyTerms -/

open scoped Pointwise Classical

private lemma tower_mono : ∀ h a b : ℕ, a ≤ b →
    ErdosSzemeredi.AbcStatement.tower h a ≤ ErdosSzemeredi.AbcStatement.tower h b
  | 0, _, _, hab => hab
  | h + 1, a, b, hab => Nat.pow_le_pow_right (by norm_num) (tower_mono h a b hab)

private lemma tower_pos : ∀ h x : ℕ, 1 ≤ x → 1 ≤ ErdosSzemeredi.AbcStatement.tower h x
  | 0, _, hx => hx
  | h + 1, x, hx => Nat.one_le_pow _ _ (by norm_num)

private lemma two_mul_le_tower_succ : ∀ h x : ℕ, 1 ≤ x →
    2 * ErdosSzemeredi.AbcStatement.tower (h + 1) x ≤ ErdosSzemeredi.AbcStatement.tower (h + 1) (x + 1)
  | 0, x, _ => by
    simp only [ErdosSzemeredi.AbcStatement.tower]
    ring_nf
    exact le_rfl
  | h + 1, x, hx => by
    simp only [ErdosSzemeredi.AbcStatement.tower]
    have ih := two_mul_le_tower_succ h x hx
    have hpos : 1 ≤ ErdosSzemeredi.AbcStatement.tower (h + 1) x := tower_pos (h + 1) x hx
    calc 2 * 2 ^ ErdosSzemeredi.AbcStatement.tower (h + 1) x
        = 2 ^ (ErdosSzemeredi.AbcStatement.tower (h + 1) x + 1) := by ring
      _ ≤ 2 ^ (2 * ErdosSzemeredi.AbcStatement.tower (h + 1) x) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ ErdosSzemeredi.AbcStatement.tower (h + 1) (x + 1) :=
          Nat.pow_le_pow_right (by norm_num) ih

private lemma sq_tower_le_tower_succ (h x : ℕ) (hx : 1 ≤ x) :
    (ErdosSzemeredi.AbcStatement.tower (h + 2) x) ^ 2 ≤
      ErdosSzemeredi.AbcStatement.tower (h + 2) (x + 1) := by
  simp only [ErdosSzemeredi.AbcStatement.tower]
  rw [← pow_mul, mul_comm]
  exact Nat.pow_le_pow_right (by norm_num) (two_mul_le_tower_succ h x hx)

private lemma two_le_tower_succ (h x : ℕ) (hx : 1 ≤ x) :
    2 ≤ ErdosSzemeredi.AbcStatement.tower (h + 1) x := by
  rw [ErdosSzemeredi.AbcStatement.tower]
  have h1 : 1 ≤ ErdosSzemeredi.AbcStatement.tower h x := tower_pos h x hx
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ ErdosSzemeredi.AbcStatement.tower h x := Nat.pow_le_pow_right (by norm_num) h1

private lemma card_add_le_card_sums_two {F : Type} [AddCommMonoid F]
    (A B : Finset F) (hBA : B ⊆ A) :
    (B + B).card ≤ (ErdosSzemeredi.Corollaries.SumProduct.sums 2 A).card := by
  apply Finset.card_le_card
  intro z hz
  rw [Finset.mem_add] at hz
  rcases hz with ⟨a, ha, b, hb, rfl⟩
  unfold ErdosSzemeredi.Corollaries.SumProduct.sums
  rw [Finset.mem_image]
  refine ⟨![a, b], ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    fin_cases i
    · exact hBA ha
    · exact hBA hb
  · simp [Fin.sum_univ_two]

private lemma card_mul_le_card_prods_two {F : Type} [CommMonoid F]
    (A B : Finset F) (hBA : B ⊆ A) :
    (B * B).card ≤ (ErdosSzemeredi.Corollaries.SumProduct.prods 2 A).card := by
  apply Finset.card_le_card
  intro z hz
  rw [Finset.mem_mul] at hz
  rcases hz with ⟨a, ha, b, hb, rfl⟩
  unfold ErdosSzemeredi.Corollaries.SumProduct.prods
  rw [Finset.mem_image]
  refine ⟨![a, b], ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    fin_cases i
    · exact hBA ha
    · exact hBA hb
  · simp [Fin.prod_univ_two]

theorem erdosSzemeredi_manyTerms_two_of_threeSets
    (h3 : ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets) :
    ∀ d n : ℕ, ∀ (F : Type) [Field F] [NumberField F],
      Module.finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
        (A.card : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) ≤
          (ErdosSzemeredi.AbcStatement.tower 9 (10 ^ 9 * 2 ^ 4 * (n + 1) ^ 2 + d + 1) : ℝ) *
            max ((ErdosSzemeredi.Corollaries.SumProduct.sums 2 A).card : ℝ)
                ((ErdosSzemeredi.Corollaries.SumProduct.prods 2 A).card : ℝ) := by
  intro d n F _ _ hfd A hA
  set N₀ := ErdosSzemeredi.AbcStatement.tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)
  set C := ErdosSzemeredi.AbcStatement.tower 9 (10 ^ 9 * 2 ^ 4 * (n + 1) ^ 2 + d + 1)
  have hsq1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
  have hx2 : 2 ≤ 10 ^ 9 * (n + 1) ^ 2 + d := by omega
  have hN0_sq_le_C : N₀ ^ 2 ≤ C := by
    calc N₀ ^ 2
        ≤ ErdosSzemeredi.AbcStatement.tower 9 (10 ^ 9 * (n + 1) ^ 2 + d + 1) :=
          sq_tower_le_tower_succ 7 _ (by omega)
      _ ≤ C := tower_mono 9 _ _ (by omega)
  have h4_le_C : 4 ≤ C := by
    have hN0_ge_2 : 2 ≤ N₀ := two_le_tower_succ 8 _ (by omega)
    nlinarith
  have hsums_pos : 1 ≤ (ErdosSzemeredi.Corollaries.SumProduct.sums 2 A).card := by
    obtain ⟨a, ha⟩ := hA
    have hmem : a + a ∈ ErdosSzemeredi.Corollaries.SumProduct.sums 2 A := by
      unfold ErdosSzemeredi.Corollaries.SumProduct.sums
      rw [Finset.mem_image]
      refine ⟨fun _ => a, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro _; exact ha
      · simp [two_mul]
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  have hmax_ge_one : (1 : ℝ) ≤ max ((ErdosSzemeredi.Corollaries.SumProduct.sums 2 A).card : ℝ)
      ((ErdosSzemeredi.Corollaries.SumProduct.prods 2 A).card : ℝ) := by
    exact le_trans (by exact_mod_cast hsums_pos) (le_max_left _ _)
  set A' := A.erase 0 with hA'_def
  have hA_le : A.card ≤ A'.card + 1 := by
    rw [hA'_def]
    by_cases h0 : (0 : F) ∈ A
    · have := Finset.card_erase_add_one h0
      omega
    · rw [Finset.erase_eq_of_notMem h0]
      omega
  by_cases hsmall : A'.card < N₀
  · have hA_le_N0 : A.card ≤ N₀ := by omega
    have hA_pos : (1 : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hA
    have hexp : (2 : ℝ) - 1 / ((n : ℝ) + 1) ≤ 2 := by
      have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    calc (A.card : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1))
        ≤ (A.card : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA_pos hexp
      _ = (A.card : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      _ ≤ (N₀ : ℝ) ^ (2 : ℕ) := by gcongr
      _ ≤ (C : ℝ) := by exact_mod_cast hN0_sq_le_C
      _ ≤ (C : ℝ) * max _ _ := le_mul_of_one_le_right (by positivity) hmax_ge_one
  · push Not at hsmall
    have hA'_pos : 1 ≤ A'.card := by
      have : 1 ≤ N₀ := tower_pos 9 _ (by omega)
      omega
    have hA'_ne : A'.Nonempty := Finset.card_pos.mp hA'_pos
    have h0_not : (0 : F) ∉ A' := Finset.notMem_erase 0 A
    have h3_app := h3 d n F hfd A' A' A' A'.card hA'_ne hA'_ne hA'_ne h0_not h0_not
      le_rfl le_rfl le_rfl hsmall
    have hA'_pos_r : (0 : ℝ) < (A'.card : ℝ) := by exact_mod_cast hA'_pos
    have hLHS : ((A'.card : ℝ) * (A'.card : ℝ)) * (A'.card : ℝ) ^ (-(1 / ((n : ℝ) + 1))) =
        (A'.card : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) := by
      rw [← sq, ← Real.rpow_natCast (A'.card : ℝ) 2, ← Real.rpow_add hA'_pos_r]
      ring_nf
    rw [hLHS] at h3_app
    have hA_le_two : (A.card : ℝ) ≤ 2 * (A'.card : ℝ) := by
      have : A.card ≤ 2 * A'.card := by omega
      exact_mod_cast this
    have hexp_nonneg : (0 : ℝ) ≤ 2 - 1 / ((n : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
    have hexp_le_two : (2 : ℝ) - 1 / ((n : ℝ) + 1) ≤ 2 := by
      have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have h2_pow : (2 : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) ≤ 4 := by
      calc (2 : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1))
          ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le_two
        _ = 4 := by norm_num
    have hbound_max : (A'.card : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) ≤
        max ((ErdosSzemeredi.Corollaries.SumProduct.sums 2 A).card : ℝ)
            ((ErdosSzemeredi.Corollaries.SumProduct.prods 2 A).card : ℝ) := by
      rcases h3_app with hsum | hprod
      · have hle : ((A' + A').card : ℝ) ≤
            ((ErdosSzemeredi.Corollaries.SumProduct.sums 2 A).card : ℝ) := by
          exact_mod_cast card_add_le_card_sums_two A A' (Finset.erase_subset 0 A)
        exact le_trans (le_of_lt hsum) (le_trans hle (le_max_left _ _))
      · have hle : ((A' * A').card : ℝ) ≤
            ((ErdosSzemeredi.Corollaries.SumProduct.prods 2 A).card : ℝ) := by
          exact_mod_cast card_mul_le_card_prods_two A A' (Finset.erase_subset 0 A)
        exact le_trans (le_of_lt hprod) (le_trans hle (le_max_right _ _))
    calc (A.card : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1))
        ≤ (2 * (A'.card : ℝ)) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) :=
          Real.rpow_le_rpow (by positivity) hA_le_two hexp_nonneg
      _ = (2 : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) *
            (A'.card : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 4 * max _ _ := by
          exact mul_le_mul h2_pow hbound_max (by positivity) (by norm_num)
      _ ≤ (C : ℝ) * max _ _ := by
          have hC4 : (4 : ℝ) ≤ (C : ℝ) := by exact_mod_cast h4_le_C
          exact mul_le_mul_of_nonneg_right hC4 (by positivity)

end Reductions.Diophantine

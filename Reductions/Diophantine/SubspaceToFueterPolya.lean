import Mathlib
import StatementsOnly.EffectiveSubspace
import StatementsOnly.FueterPolyaExplicit
import StatementsOnly.FueterPolyaConjecture
import Reductions.Diophantine.FueterPolya

/-!
# Conditional Reductions from `EffectiveSubspace` to `FueterPolyaExplicit` and `FueterPolyaConjecture`

This module proves the full `Statement → Statement` reduction
`EffectiveSubspace.Statement → FueterPolyaExplicit.Statement` (and, by composition with
`fueterPolyaConjecture_ratInjective_of_fueterPolyaExplicit`, also
`EffectiveSubspace.Statement → FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective (24 + 2 * termsConst)`).

## Proof Overview

1. **Symbolic tower comparison**: We prove `10 ^ 8 * (singleBound 2 3 1 1 + singleBound 3 4 1 1 + 1) ≤ (fun x => 2 ^ x)^[6] 421`
   via fully polymorphic lemmas so the kernel never evaluates huge closed `Nat.pow` terms.
2. **`ℚ`-places and height lemmas**: Over `K = ℚ`, we prove `w.mult = 1` for the unique infinite place,
   derive `v (m : ℚ) ≤ 1` and `∑ v ∈ T(M), log (absNorm v) ≤ log |M|` directly from
   `NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one` and `NumberField.prod_abs_eq_one`, and relate
   `EffectiveSubspace.Arithmetic.Roth.Subspace.relativeLogHeight` to `⨆ i, |b i|` for coprime integer vectors.
3. **Unified `(r + 1)`-term `n`-th power Subspace lemma**: Given `∑_{j : Fin (r+1)} c_j a_j^n = 0` with
   `c_j ≠ 0`, `a_j ≠ 0`, `gcd a = 1`, `H = |a 0| ≥ 2`, `|c_j| ≤ C`, we apply `EffectiveSubspace.Statement`
   over `ℚ` with `R = r + 1`, `n_param = 1` (`ε = 1/2`), and `T = T(∏ c_j a_j)` to produce a nonzero
   coprime linear relation `∑_{i : Fin r} b_i a_i^n = 0` with `|b_i| ≤ exp (4^r * (r + 1)^2 * (1 + log C))`.
4. **Descent on `p₁^n + 3 p₂^n = q₁^n + 3 q₂^n`**:
   - If any pair of terms vanishes, `pair_vanish_imp_eq` gives `p = q`.
   - Otherwise, no two terms sum to zero; parity of sums of three odd coefficients rules out any zero term;
     one `r = 3` Subspace application plus at most two `r = 2` Subspace applications and an elementary
     2-term divisibility lemma force `|a_0| = |a_1| = |a_2| = |a_3| = 1`, yielding a contradiction.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Reductions.Diophantine

open scoped Classical
open NumberField EffectiveSubspace.Arithmetic.Roth.Subspace

/-! ### Section 1: Symbolic Tower Comparison -/

private lemma singleBound_le_two_pow (r R d t k : ℕ)
    (h : (16 * (r + R + 1)) ^ (3 * r + 70) *
      ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7) ≤ k) :
    singleBound r R d t ≤ 2 ^ k :=
  Nat.pow_le_pow_right (by decide) h

private lemma pow_mul_le_two_pow {a b c e : ℕ} (ha : a ≤ 2 ^ 7) (hc : c ≤ 2 ^ 27)
    (he : 7 * b + 27 ≤ e) : a ^ b * c ≤ 2 ^ e := by
  calc a ^ b * c ≤ (2 ^ 7) ^ b * 2 ^ 27 := Nat.mul_le_mul (Nat.pow_le_pow_left ha b) hc
    _ = 2 ^ (7 * b + 27) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he

private lemma singleBound_23_exp_le :
    (16 * (2 + 3 + 1)) ^ (3 * 2 + 70) *
      ((1 + 1) ^ 7 * (1 + 1) ^ 6 * (Nat.log 2 ((1 + 1) * (1 + 1)) + 1) ^ 7) ≤ 2 ^ 580 := by
  have hlog : Nat.log 2 ((1 + 1) * (1 + 1)) = 2 := by decide
  rw [hlog]
  exact pow_mul_le_two_pow (by decide) (by decide) (by decide)

private lemma singleBound_34_exp_le :
    (16 * (3 + 4 + 1)) ^ (3 * 3 + 70) *
      ((1 + 1) ^ 7 * (1 + 1) ^ 6 * (Nat.log 2 ((1 + 1) * (1 + 1)) + 1) ^ 7) ≤ 2 ^ 580 := by
  have hlog : Nat.log 2 ((1 + 1) * (1 + 1)) = 2 := by decide
  rw [hlog]
  exact pow_mul_le_two_pow (by decide) (by decide) (by decide)

private lemma add_add_one_le_three_mul {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) (hc : 1 ≤ c) :
    a + b + 1 ≤ 3 * c := by omega

private lemma thirty_add_pow_le {k : ℕ} (hk : 5 ≤ k) : 30 + 2 ^ k ≤ 2 ^ (k + 1) := by
  have h30 : 30 ≤ 2 ^ k := le_trans (by decide : 30 ≤ 2 ^ 5)
    (Nat.pow_le_pow_right (by decide) hk)
  rw [pow_succ, mul_two]
  exact Nat.add_le_add_right h30 (2 ^ k)

private lemma tower_step_le (m : ℕ) : m ≤ (fun x : ℕ => 2 ^ x) m :=
  le_of_lt Nat.lt_two_pow_self

private lemma singleBounds_le_tower6_gen (s2 s3 e z : ℕ)
    (hs2 : s2 ≤ 2 ^ (2 ^ e)) (hs3 : s3 ≤ 2 ^ (2 ^ e))
    (he : 5 ≤ e) (hz : e + 1 ≤ 2 ^ z) :
    10 ^ 8 * (s2 + s3 + 1) ≤ (fun x : ℕ => 2 ^ x)^[6] z := by
  have h1le : 1 ≤ 2 ^ (2 ^ e) := Nat.one_le_pow _ _ (by decide)
  have hsum : s2 + s3 + 1 ≤ 3 * 2 ^ (2 ^ e) := add_add_one_le_three_mul hs2 hs3 h1le
  have hmul : 10 ^ 8 * (s2 + s3 + 1) ≤ 2 ^ 30 * 2 ^ (2 ^ e) := by
    calc 10 ^ 8 * (s2 + s3 + 1)
        ≤ 10 ^ 8 * (3 * 2 ^ (2 ^ e)) := Nat.mul_le_mul_left _ hsum
      _ = (10 ^ 8 * 3) * 2 ^ (2 ^ e) := by ring
      _ ≤ 2 ^ 30 * 2 ^ (2 ^ e) := Nat.mul_le_mul_right _ (by decide)
  have hexp : 30 + 2 ^ e ≤ 2 ^ (e + 1) := thirty_add_pow_le he
  have hpow : 2 ^ 30 * 2 ^ (2 ^ e) ≤ 2 ^ (2 ^ (e + 1)) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hexp
  have ht1 : e + 1 ≤ (fun x : ℕ => 2 ^ x)^[1] z := by
    simpa [Function.iterate_one] using hz
  have ht2 : 2 ^ (e + 1) ≤ (fun x : ℕ => 2 ^ x)^[2] z := by
    rw [Function.iterate_succ_apply']
    exact Nat.pow_le_pow_right (by decide) ht1
  have ht3 : 2 ^ (2 ^ (e + 1)) ≤ (fun x : ℕ => 2 ^ x)^[3] z := by
    rw [Function.iterate_succ_apply']
    exact Nat.pow_le_pow_right (by decide) ht2
  have ht4 : (fun x : ℕ => 2 ^ x)^[3] z ≤ (fun x : ℕ => 2 ^ x)^[4] z := by
    rw [Function.iterate_succ_apply']; exact tower_step_le _
  have ht5 : (fun x : ℕ => 2 ^ x)^[4] z ≤ (fun x : ℕ => 2 ^ x)^[5] z := by
    rw [Function.iterate_succ_apply']; exact tower_step_le _
  have ht6 : (fun x : ℕ => 2 ^ x)^[5] z ≤ (fun x : ℕ => 2 ^ x)^[6] z := by
    rw [Function.iterate_succ_apply']; exact tower_step_le _
  exact le_trans (le_trans hmul hpow) (le_trans ht3 (le_trans ht4 (le_trans ht5 ht6)))

private lemma singleBounds_le_tower6_of_ge (z : ℕ) (hz : 10 ≤ z) :
    10 ^ 8 * (singleBound 2 3 1 1 + singleBound 3 4 1 1 + 1) ≤ (fun x : ℕ => 2 ^ x)^[6] z :=
  singleBounds_le_tower6_gen (singleBound 2 3 1 1) (singleBound 3 4 1 1) 580 z
    (singleBound_le_two_pow 2 3 1 1 (2 ^ 580) singleBound_23_exp_le)
    (singleBound_le_two_pow 3 4 1 1 (2 ^ 580) singleBound_34_exp_le)
    (by decide)
    (le_trans (by decide : 581 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) hz))

/-! ### Section 2: `ℚ`-Places, Heights, and Coprime Integer Normalization -/

private lemma rat_finitePlace_nonneg (v : FinitePlace ℚ) (q : ℚ) : 0 ≤ v q :=
  AbsoluteValue.nonneg v.1 q

private lemma rat_finitePlace_pos (v : FinitePlace ℚ) {q : ℚ} (hq : q ≠ 0) : 0 < v q :=
  (AbsoluteValue.pos_iff v.1).mpr hq

private lemma int_natAbs_cast_real (m : ℤ) : (m.natAbs : ℝ) = |(m : ℝ)| := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  simp

private lemma rat_infinitePlace_mult_pos (w : InfinitePlace ℚ) : 1 ≤ w.mult := by
  unfold InfinitePlace.mult
  split_ifs <;> omega

private lemma rat_infinitePlace_exists_unique : ∃! _w : InfinitePlace ℚ, True := by
  have hsum : ∑ w : InfinitePlace ℚ, w.mult = 1 := by
    simp
  have hcard_le : Fintype.card (InfinitePlace ℚ) ≤ 1 := by
    calc Fintype.card (InfinitePlace ℚ) = ∑ _w : InfinitePlace ℚ, (1 : ℕ) := by simp
      _ ≤ ∑ w : InfinitePlace ℚ, w.mult := Finset.sum_le_sum fun w _ => rat_infinitePlace_mult_pos w
      _ = 1 := hsum
  have hne : Nonempty (InfinitePlace ℚ) := by
    by_contra h
    have : IsEmpty (InfinitePlace ℚ) := not_nonempty_iff.mp h
    simp at hsum
  obtain ⟨w₀⟩ := hne
  refine ⟨w₀, trivial, fun w _ => ?_⟩
  by_contra hne_w
  have h2 : 2 ≤ Fintype.card (InfinitePlace ℚ) := by
    have hsub : ({w₀, w} : Finset (InfinitePlace ℚ)) ⊆ Finset.univ := Finset.subset_univ _
    have hcard_pair : ({w₀, w} : Finset (InfinitePlace ℚ)).card = 2 :=
      Finset.card_pair (Ne.symm hne_w)
    have hle := Finset.card_le_card hsub
    rw [hcard_pair, Finset.card_univ] at hle
    exact hle
  omega

private lemma rat_infinitePlace_mult (w : InfinitePlace ℚ) : w.mult = 1 := by
  have hsum : ∑ u : InfinitePlace ℚ, u.mult = 1 := by
    simp
  obtain ⟨w₀, _, hw₀⟩ := rat_infinitePlace_exists_unique
  have huniq : Finset.univ = ({w₀} : Finset (InfinitePlace ℚ)) := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact hw₀ u trivial
  rw [huniq, Finset.sum_singleton] at hsum
  rw [hw₀ w trivial, hsum]

private lemma rat_prod_infinitePlace {α : Type*} [CommMonoid α] (f : InfinitePlace ℚ → α)
    (w₀ : InfinitePlace ℚ) : (∏ w : InfinitePlace ℚ, f w) = f w₀ := by
  obtain ⟨u, _, hu⟩ := rat_infinitePlace_exists_unique
  have hw₀ : w₀ = u := hu w₀ trivial
  have huniq : Finset.univ = ({w₀} : Finset (InfinitePlace ℚ)) := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact (hu w trivial).trans hw₀.symm
  rw [huniq, Finset.prod_singleton]

private lemma rat_infiniteNorm_eq {r : ℕ} (w : InfinitePlace ℚ) (x : Fin r → ℚ) :
    infiniteNorm w x = ⨆ i : Fin r, |(x i : ℝ)| := by
  unfold infiniteNorm
  congr 1; ext i
  rw [Rat.infinitePlace_apply, Rat.cast_abs]

private lemma rat_finitePlace_int_le_one (v : FinitePlace ℚ) (m : ℤ) : v (m : ℚ) ≤ 1 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm' : (m : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hm
    have h := v.apply_mul_absNorm_pow_eq_one hm'
    set k := multiplicity v.maximalIdeal.asIdeal (Ideal.span {(m : 𝓞 ℚ)})
    have hcast : ((m : 𝓞 ℚ) : ℚ) = (m : ℚ) := by simp
    rw [hcast] at h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, pow_zero, mul_one] at h; linarith
    · have hne0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero, zero_pow (Nat.ne_of_gt hk), mul_zero] at h
        norm_num at h
      have hge1 : (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k :=
        one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne0)
      have hv_nn : 0 ≤ v (m : ℚ) := rat_finitePlace_nonneg v _
      nlinarith

private lemma rat_finitePlace_absNorm_le_inv (v : FinitePlace ℚ) {m : ℤ} (hm : m ≠ 0)
    (hneq : v (m : ℚ) ≠ 1) :
    (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ∧
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ (v (m : ℚ))⁻¹ := by
  have hm' : (m : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hm
  have h := v.apply_mul_absNorm_pow_eq_one hm'
  set k := multiplicity v.maximalIdeal.asIdeal (Ideal.span {(m : 𝓞 ℚ)})
  have hcast : ((m : 𝓞 ℚ) : ℚ) = (m : ℚ) := by simp
  rw [hcast] at h
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk : k = 0 := by omega
    rw [hk, pow_zero, mul_one] at h
    exact hneq h
  have hne0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, zero_pow (by omega : k ≠ 0), mul_zero] at h
    norm_num at h
  have hge1 : (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne0
  have hpow : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
      (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k := by
    calc (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
        = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k := pow_le_pow_right₀ hge1 hk_pos
  have hv_pos : 0 < v (m : ℚ) := rat_finitePlace_pos v (by exact_mod_cast hm)
  have hmul : v (m : ℚ) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ 1 := by
    calc v (m : ℚ) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
        ≤ v (m : ℚ) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hpow (le_of_lt hv_pos)
      _ = 1 := h
  refine ⟨by linarith, ?_⟩
  rw [le_inv_comm₀ (by linarith) hv_pos, inv_eq_one_div, le_div_iff₀ (by linarith)]
  linarith [hmul]

private lemma rat_finprod_finitePlace_eq_inv_abs {q : ℚ} (hq : q ≠ 0) :
    (∏ᶠ v : FinitePlace ℚ, v q) = |(q : ℝ)|⁻¹ := by
  have h := NumberField.prod_abs_eq_one (K := ℚ) hq
  obtain ⟨w₀, _, _⟩ := rat_infinitePlace_exists_unique
  rw [rat_prod_infinitePlace _ w₀, rat_infinitePlace_mult w₀, pow_one,
    Rat.infinitePlace_apply, Rat.cast_abs] at h
  exact eq_inv_of_mul_eq_one_right h

private noncomputable def ratPlaceSet (M : ℤ) (hM : M ≠ 0) : Finset (FinitePlace ℚ) :=
  (FinitePlace.hasFiniteMulSupport (x := (M : ℚ)) (by exact_mod_cast hM)).toFinset

private lemma mem_ratPlaceSet {M : ℤ} (hM : M ≠ 0) (v : FinitePlace ℚ) :
    v ∈ ratPlaceSet M hM ↔ v (M : ℚ) ≠ 1 :=
  (Set.Finite.mem_toFinset (s := Function.mulSupport (fun w : FinitePlace ℚ => w (M : ℚ)))
    (FinitePlace.hasFiniteMulSupport (x := (M : ℚ)) (by exact_mod_cast hM))).trans
    Function.mem_mulSupport

private lemma rat_dvd_finitePlace_eq_one {d M : ℤ} (hM : M ≠ 0) (hd : d ∣ M)
    {v : FinitePlace ℚ} (hv : v ∉ ratPlaceSet M hM) : v (d : ℚ) = 1 := by
  have hvM : v (M : ℚ) = 1 := by
    by_contra hne
    exact hv ((mem_ratPlaceSet hM v).mpr hne)
  rcases hd with ⟨q, rfl⟩
  have hmul : v (d : ℚ) * v (q : ℚ) = 1 := by
    rw [← map_mul, ← Int.cast_mul]; exact hvM
  have hd_le : v (d : ℚ) ≤ 1 := rat_finitePlace_int_le_one v d
  have hq_le : v (q : ℚ) ≤ 1 := rat_finitePlace_int_le_one v q
  have hd_nn : 0 ≤ v (d : ℚ) := rat_finitePlace_nonneg v _
  have hq_nn : 0 ≤ v (q : ℚ) := rat_finitePlace_nonneg v _
  nlinarith

private lemma rat_prod_ratPlaceSet_eq_inv_abs {d M : ℤ} (hM : M ≠ 0) (hd0 : d ≠ 0) (hd : d ∣ M) :
    (∏ v ∈ ratPlaceSet M hM, v (d : ℚ)) = |(d : ℝ)|⁻¹ := by
  have hsub : Function.mulSupport (fun v : FinitePlace ℚ => v (d : ℚ)) ⊆
      (ratPlaceSet M hM : Set (FinitePlace ℚ)) := by
    intro v hv
    by_contra hnot
    exact hv (rat_dvd_finitePlace_eq_one hM hd hnot)
  rw [← finprod_eq_prod_of_mulSupport_subset _ hsub]
  exact rat_finprod_finitePlace_eq_inv_abs (by exact_mod_cast hd0)

private lemma rat_sum_log_absNorm_le {M : ℤ} (hM : M ≠ 0) :
    ∑ v ∈ ratPlaceSet M hM, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
      Real.log |(M : ℝ)| := by
  have hterm : ∀ v ∈ ratPlaceSet M hM,
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ -Real.log (v (M : ℚ)) := by
    intro v hv
    have hneq : v (M : ℚ) ≠ 1 := (mem_ratPlaceSet hM v).mp hv
    have ⟨hpos, hle⟩ := rat_finitePlace_absNorm_le_inv v hM hneq
    calc Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
        ≤ Real.log ((v (M : ℚ))⁻¹) := Real.log_le_log hpos hle
      _ = -Real.log (v (M : ℚ)) := Real.log_inv _
  have hprod_pos : ∀ v ∈ ratPlaceSet M hM, v (M : ℚ) ≠ 0 := fun v _ =>
    ne_of_gt (rat_finitePlace_pos v (by exact_mod_cast hM))
  calc ∑ v ∈ ratPlaceSet M hM, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
      ≤ ∑ v ∈ ratPlaceSet M hM, (-Real.log (v (M : ℚ))) := Finset.sum_le_sum hterm
    _ = -(∑ v ∈ ratPlaceSet M hM, Real.log (v (M : ℚ))) := by rw [Finset.sum_neg_distrib]
    _ = -Real.log (∏ v ∈ ratPlaceSet M hM, v (M : ℚ)) := by
          rw [Real.log_prod hprod_pos]
    _ = -Real.log (|(M : ℝ)|⁻¹) := by
          rw [rat_prod_ratPlaceSet_eq_inv_abs hM hM dvd_rfl]
    _ = Real.log |(M : ℝ)| := by rw [Real.log_inv, neg_neg]

private lemma real_iSup_mul_left {ι : Type*} [Fintype ι] [Nonempty ι] {a : ℝ} (ha : 0 ≤ a)
    (f : ι → ℝ) : (⨆ i : ι, a * f i) = a * ⨆ i : ι, f i := by
  apply le_antisymm
  · exact ciSup_le fun i => mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range f).bddAbove i) ha
  · rcases eq_or_lt_of_le ha with rfl | hpos
    · simp
    · rw [← le_div_iff₀' hpos]
      refine ciSup_le fun i => ?_
      rw [le_div_iff₀' hpos]
      exact le_ciSup (Set.finite_range fun j => a * f j).bddAbove i

private lemma hasFiniteMulSupport_finiteNorm {r : ℕ} [Nonempty (Fin r)] {x : Fin r → ℚ}
    (hx : x ≠ 0) : Function.HasFiniteMulSupport (fun v : FinitePlace ℚ => finiteNorm v x) := by
  have hex : ∃ i₀ : Fin r, x i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  let S : Finset (FinitePlace ℚ) :=
    Finset.univ.biUnion fun i =>
      if h : x i ≠ 0 then (FinitePlace.hasFiniteMulSupport h).toFinset else ∅
  refine Set.Finite.subset S.finite_toSet ?_
  intro v hv
  by_contra hnot
  apply hv
  change finiteNorm v x = 1
  unfold finiteNorm
  have hv_eq_one : ∀ i : Fin r, x i ≠ 0 → v (x i) = 1 := by
    intro i hxi
    by_contra hne
    apply hnot
    change v ∈ S
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨i, ?_⟩
    split_ifs
    exact (Set.Finite.mem_toFinset (s := Function.mulSupport (fun w : FinitePlace ℚ => w (x i)))
      (FinitePlace.hasFiniteMulSupport hxi)).mpr hne
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    by_cases hxi : x i = 0
    · simp [hxi]
    · linarith [hv_eq_one i hxi]
  · calc (1 : ℝ) = v (x i₀) := (hv_eq_one i₀ hi₀).symm
      _ ≤ ⨆ i : Fin r, v (x i) := le_ciSup (Set.finite_range fun j : Fin r => v (x j)).bddAbove i₀

private lemma rat_relativeLogHeight_smul {r : ℕ} [Nonempty (Fin r)] {c : ℚ} (hc : c ≠ 0)
    (x : Fin r → ℚ) : relativeLogHeight (c • x) = relativeLogHeight x := by
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨w₀, _, _⟩ := rat_infinitePlace_exists_unique
    unfold relativeLogHeight
    rw [rat_prod_infinitePlace _ w₀, rat_prod_infinitePlace _ w₀,
      rat_infinitePlace_mult w₀, pow_one, pow_one]
    have hinf : infiniteNorm w₀ (c • x) = |(c : ℝ)| * infiniteNorm w₀ x := by
      rw [rat_infiniteNorm_eq, rat_infiniteNorm_eq]
      have : (fun i : Fin r => |((c • x) i : ℝ)|) = fun i => |(c : ℝ)| * |(x i : ℝ)| := by
        ext i; simp [Pi.smul_apply, smul_eq_mul, abs_mul]
      rw [this, real_iSup_mul_left (abs_nonneg _)]
    have hfin : ∀ v : FinitePlace ℚ, finiteNorm v (c • x) = v c * finiteNorm v x := by
      intro v
      unfold finiteNorm
      have : (fun i : Fin r => v ((c • x) i)) = fun i => v c * v (x i) := by
        ext i; simp [Pi.smul_apply, smul_eq_mul, map_mul]
      rw [this, real_iSup_mul_left (rat_finitePlace_nonneg v c)]
    rw [hinf, show (fun v : FinitePlace ℚ => finiteNorm v (c • x)) =
      fun v => v c * finiteNorm v x from funext hfin]
    rw [finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hc) (hasFiniteMulSupport_finiteNorm hx)]
    rw [rat_finprod_finitePlace_eq_inv_abs hc]
    have hc_ne : |(c : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hc)
    calc |(c : ℝ)| * infiniteNorm w₀ x * (|(c : ℝ)|⁻¹ * ∏ᶠ v : FinitePlace ℚ, finiteNorm v x)
        = (|(c : ℝ)| * |(c : ℝ)|⁻¹) * (infiniteNorm w₀ x * ∏ᶠ v : FinitePlace ℚ, finiteNorm v x) := by ring
      _ = infiniteNorm w₀ x * ∏ᶠ v : FinitePlace ℚ, finiteNorm v x := by rw [mul_inv_cancel₀ hc_ne, one_mul]

private lemma rat_relativeLogHeight_int_of_gcd_eq_one {r : ℕ} [Nonempty (Fin r)]
    (u : Fin r → ℤ) (hgcd : Finset.univ.gcd u = 1) :
    relativeLogHeight (fun i => (u i : ℚ)) = ⨆ i : Fin r, |(u i : ℝ)| := by
  obtain ⟨w₀, _, _⟩ := rat_infinitePlace_exists_unique
  unfold relativeLogHeight
  rw [rat_prod_infinitePlace _ w₀, rat_infinitePlace_mult w₀, pow_one, rat_infiniteNorm_eq]
  have hfin1 : ∀ v : FinitePlace ℚ, finiteNorm v (fun i => (u i : ℚ)) = 1 := fun v =>
    Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one v hgcd
  simp [hfin1]

private lemma rat_affineHeight_eq_log {r : ℕ} (x : Fin r → ℚ) :
    affineHeight x = Real.log (relativeLogHeight x) := by
  unfold affineHeight
  rw [Module.finrank_self, Nat.cast_one, div_one]

private lemma rat_exists_int_coprime_of_vec {r : ℕ} [Nonempty (Fin r)]
    (y : Fin r → ℚ) (hy : y ≠ 0) :
    ∃ (c : ℚ) (b : Fin r → ℤ), c ≠ 0 ∧ Finset.univ.gcd b = 1 ∧
      y = c • (fun i => (b i : ℚ)) := by
  let D : ℕ := ∏ i : Fin r, (y i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (y i).pos
  have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD_pos
  have hden_dvd : ∀ i : Fin r, (y i).den ∣ D := fun i =>
    Finset.dvd_prod_of_mem (fun j => (y j).den) (Finset.mem_univ i)
  let qD : Fin r → ℕ := fun i => D / (y i).den
  let v : Fin r → ℤ := fun i => (y i).num * (qD i : ℤ)
  have hv_eq : ∀ i : Fin r, (v i : ℚ) = (D : ℚ) * y i := by
    intro i
    have hmul : (y i).den * qD i = D := Nat.mul_div_cancel' (hden_dvd i)
    have hden_ne : ((y i).den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (y i).pos
    have hyi : y i = ((y i).num : ℚ) / ((y i).den : ℚ) := (Rat.num_div_den (y i)).symm
    have hmul_q : ((y i).den : ℚ) * (qD i : ℚ) = (D : ℚ) := by exact_mod_cast hmul
    have hdiv_eq : (qD i : ℚ) = (D : ℚ) / ((y i).den : ℚ) := by
      rw [eq_div_iff hden_ne]; linarith
    calc (v i : ℚ) = ((y i).num : ℚ) * (qD i : ℚ) := by
            dsimp [v]; rw [Int.cast_mul, Int.cast_natCast]
      _ = ((y i).num : ℚ) * ((D : ℚ) / ((y i).den : ℚ)) := by rw [hdiv_eq]
      _ = (D : ℚ) * (((y i).num : ℚ) / ((y i).den : ℚ)) := by ring
      _ = (D : ℚ) * y i := by rw [← hyi]
  have hv_ne : ∃ i : Fin r, v i ≠ 0 := by
    by_contra hall; push Not at hall
    apply hy; ext i
    have h1 := hv_eq i; rw [hall i, Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hD_ne
  let gN : ℕ := Finset.univ.gcd fun i => (v i).natAbs
  have hgN_pos : 0 < gN := by
    obtain ⟨i₀, hi₀⟩ := hv_ne
    exact Nat.pos_of_ne_zero fun h0 => by
      have h := Finset.gcd_dvd (f := fun i => (v i).natAbs) (Finset.mem_univ i₀)
      change gN ∣ (v i₀).natAbs at h
      rw [h0] at h
      exact hi₀ (Int.natAbs_eq_zero.mp (zero_dvd_iff.mp h))
  let g : ℤ := (gN : ℤ)
  have hg_ne : g ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hgN_pos)
  have hg_dvd : ∀ i : Fin r, g ∣ v i := fun i =>
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  let b : Fin r → ℤ := fun i => v i / g
  have hb_mul : ∀ i : Fin r, g * b i = v i := fun i => Int.mul_ediv_cancel' (hg_dvd i)
  have hb_gcd : Finset.univ.gcd b = 1 := by
    have hgn : normalize g = g := Int.normalize_of_nonneg (Nat.cast_nonneg gN)
    have h1 : (Finset.univ.gcd fun i => g * b i) = normalize g * Finset.univ.gcd b :=
      Finset.gcd_mul_left (s := Finset.univ) (f := b) (a := g)
    have h2 : (fun i => g * b i) = v := funext hb_mul
    rw [h2, hgn] at h1
    have hgv_dvd : g ∣ Finset.univ.gcd v := Finset.dvd_gcd fun i _ => hg_dvd i
    have hgv_abs : (Finset.univ.gcd v).natAbs ∣ gN :=
      Finset.dvd_gcd fun i _ => Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    have hg_abs_dvd : gN ∣ (Finset.univ.gcd v).natAbs := Int.natCast_dvd.mp hgv_dvd
    have habs_eq : (Finset.univ.gcd v).natAbs = gN := Nat.dvd_antisymm hgv_abs hg_abs_dvd
    have hgv_nn : 0 ≤ Finset.univ.gcd v := by
      have hnorm : normalize (Finset.univ.gcd v) = Finset.univ.gcd v := Finset.normalize_gcd
      rcases le_total 0 (Finset.univ.gcd v) with h | h
      · exact h
      · rw [Int.normalize_of_nonpos h] at hnorm; omega
    have hgv_eq : Finset.univ.gcd v = g := by omega
    rw [hgv_eq] at h1
    have h3 : g * Finset.univ.gcd b = g * 1 := by linarith
    exact mul_left_cancel₀ hg_ne h3
  refine ⟨(g : ℚ) / (D : ℚ), b, div_ne_zero (by exact_mod_cast hg_ne) hD_ne, hb_gcd, ?_⟩
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 := hv_eq i
  have h2 : (v i : ℚ) = (g : ℚ) * (b i : ℚ) := by exact_mod_cast (hb_mul i).symm
  rw [h2] at h1
  field_simp [hD_ne]
  linarith

private lemma finset_gcd_comp_equiv {m : ℕ} (σ : Equiv.Perm (Fin m)) (u : Fin m → ℤ) :
    Finset.univ.gcd (fun i => u (σ i)) = Finset.univ.gcd u := by
  have hd1 : Finset.univ.gcd (fun i => u (σ i)) ∣ Finset.univ.gcd u := by
    refine Finset.dvd_gcd fun j _ => ?_
    have h := Finset.gcd_dvd (f := fun i => u (σ i)) (Finset.mem_univ (σ.symm j))
    simpa using h
  have hd2 : Finset.univ.gcd u ∣ Finset.univ.gcd (fun i => u (σ i)) :=
    Finset.dvd_gcd fun i _ => Finset.gcd_dvd (Finset.mem_univ (σ i))
  have hnn1 : 0 ≤ Finset.univ.gcd (fun i => u (σ i)) := by
    have hnorm : normalize (Finset.univ.gcd (fun i => u (σ i))) =
        Finset.univ.gcd (fun i => u (σ i)) := Finset.normalize_gcd
    rcases le_total 0 (Finset.univ.gcd (fun i => u (σ i))) with h | h
    · exact h
    · rw [Int.normalize_of_nonpos h] at hnorm; omega
  have hnn2 : 0 ≤ Finset.univ.gcd u := by
    have hnorm : normalize (Finset.univ.gcd u) = Finset.univ.gcd u := Finset.normalize_gcd
    rcases le_total 0 (Finset.univ.gcd u) with h | h
    · exact h
    · rw [Int.normalize_of_nonpos h] at hnorm; omega
  have habs : (Finset.univ.gcd (fun i => u (σ i))).natAbs = (Finset.univ.gcd u).natAbs :=
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hd1) (Int.natAbs_dvd_natAbs.mpr hd2)
  omega

private lemma gcd_pow_eq_one_of_gcd_eq_one {ι : Type*} [Fintype ι] {n : ℕ}
    {u : ι → ℤ} (hu : Finset.univ.gcd u = 1) :
    Finset.univ.gcd (fun i => (u i) ^ n) = 1 := by
  set g := Finset.univ.gcd (fun i => (u i) ^ n)
  have hg_nn : 0 ≤ g := by
    have hnorm : normalize g = g := Finset.normalize_gcd
    rcases le_total 0 g with h | h
    · exact h
    · rw [Int.normalize_of_nonpos h] at hnorm; omega
  have hg_ne0 : g ≠ 0 := by
    intro h0
    have hall0 : ∀ i : ι, (u i) ^ n = 0 := fun i => by
      have hd := Finset.gcd_dvd (f := fun j => (u j) ^ n) (Finset.mem_univ i)
      change g ∣ (u i) ^ n at hd
      rw [h0] at hd
      exact zero_dvd_iff.mp hd
    have hallu0 : ∀ i : ι, u i = 0 := fun i => eq_zero_of_pow_eq_zero (hall0 i)
    have hgcd0 : Finset.univ.gcd u = 0 := by
      have hfu : u = fun _ => (0 : ℤ) := funext hallu0
      rw [hfu]
      exact Finset.gcd_eq_zero_iff.mpr fun _ _ => rfl
    omega
  by_contra hne1
  have hge2 : 2 ≤ g.natAbs := by omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : g.natAbs ≠ 1)
  have hp_dvd_u : ∀ i : ι, (p : ℤ) ∣ u i := by
    intro i
    have h1 : (p : ℤ) ∣ g := Int.natCast_dvd.mpr hpdvd
    have h2 : g ∣ (u i) ^ n := Finset.gcd_dvd (Finset.mem_univ i)
    have h3 : (p : ℤ) ∣ (u i) ^ n := dvd_trans h1 h2
    have h4 : p ∣ ((u i) ^ n).natAbs := Int.natCast_dvd.mp h3
    rw [Int.natAbs_pow] at h4
    exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h4)
  have hp_dvd_1 : (p : ℤ) ∣ 1 := by
    rw [← hu]
    exact Finset.dvd_gcd fun i _ => hp_dvd_u i
  have hp1 : p ∣ 1 := Int.natCast_dvd.mp hp_dvd_1
  exact hp.not_dvd_one hp1

private lemma gcd_cons_one {r : ℕ} (v : Fin r → ℤ) :
    Finset.univ.gcd (Fin.cons (α := fun _ => ℤ) (1 : ℤ) v) = 1 := by
  have hdvd : Finset.univ.gcd (Fin.cons (α := fun _ => ℤ) (1 : ℤ) v) ∣ 1 :=
    Finset.gcd_dvd (Finset.mem_univ (0 : Fin (r + 1)))
  have hnn : 0 ≤ Finset.univ.gcd (Fin.cons (α := fun _ => ℤ) (1 : ℤ) v) := by
    have hnorm : normalize (Finset.univ.gcd (Fin.cons (α := fun _ => ℤ) (1 : ℤ) v)) =
        Finset.univ.gcd (Fin.cons (α := fun _ => ℤ) (1 : ℤ) v) := Finset.normalize_gcd
    rcases le_total 0 (Finset.univ.gcd (Fin.cons (α := fun _ => ℤ) (1 : ℤ) v)) with h | h
    · exact h
    · rw [Int.normalize_of_nonpos h] at hnorm; omega
  have hnat : (Finset.univ.gcd (Fin.cons (α := fun _ => ℤ) (1 : ℤ) v)).natAbs ∣ 1 :=
    Int.natAbs_dvd_natAbs.mpr hdvd
  have hnat1 : (Finset.univ.gcd (Fin.cons (α := fun _ => ℤ) (1 : ℤ) v)).natAbs = 1 :=
    Nat.dvd_one.mp hnat
  omega

/-! ### Section 3: Unified `(r + 1)`-Term `n`-th Power Subspace Lemma -/

private lemma linearIndependent_snoc_omit {r : ℕ} (c : Fin r → ℚ) (hc : ∀ i, c i ≠ 0)
    (k : Fin (r + 1)) :
    LinearIndependent ℚ (fun i : Fin r =>
      Fin.snoc (α := fun _ => Fin r → ℚ)
        (fun j : Fin r => Pi.single j (1 : ℚ)) c (k.succAbove i)) := by
  let L : Fin (r + 1) → Fin r → ℚ :=
    Fin.snoc (α := fun _ => Fin r → ℚ) (fun j : Fin r => Pi.single j (1 : ℚ)) c
  change LinearIndependent ℚ (fun i : Fin r => L (k.succAbove i))
  refine Fin.lastCases ?_ (fun m => ?_) k
  · rw [Fintype.linearIndependent_iff]
    intro μ hμ i
    have hm : ∑ j : Fin r, μ j * L ((Fin.last r).succAbove j) i = 0 := by
      have h := congrFun hμ i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    have hval : ∀ j : Fin r, L ((Fin.last r).succAbove j) i = if j = i then 1 else 0 := by
      intro j
      change Fin.snoc (α := fun _ => Fin r → ℚ) (fun l : Fin r => Pi.single l (1 : ℚ)) c
        ((Fin.last r).succAbove j) i = _
      rw [Fin.succAbove_last, Fin.snoc_castSucc]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp_rw [hval] at hm
    simpa using hm
  · rw [Fintype.linearIndependent_iff]
    intro μ hμ
    have hpt : ∀ t : Fin r, ∑ i : Fin r, μ i * L ((m.castSucc).succAbove i) t = 0 := by
      intro t
      have h := congrFun hμ t
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    have hex_last : ∃ i_last : Fin r, (m.castSucc).succAbove i_last = Fin.last r := by
      rcases Fin.exists_succAbove_eq (x := Fin.last r) (y := m.castSucc) (Fin.castSucc_lt_last m).ne'
        with ⟨i_last, hi_last⟩
      exact ⟨i_last, hi_last⟩
    obtain ⟨i_last, hi_last⟩ := hex_last
    have hμ_last : μ i_last = 0 := by
      have hm := hpt m
      have hterm : ∀ i : Fin r,
          μ i * L ((m.castSucc).succAbove i) m = if i = i_last then μ i_last * c m else 0 := by
        intro i
        by_cases hi : i = i_last
        · subst hi; simp [L, hi_last, Fin.snoc_last]
        · have hne_last : (m.castSucc).succAbove i ≠ Fin.last r := by
            intro heq; exact hi (Fin.succAbove_right_injective (heq.trans hi_last.symm))
          obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hne_last
          have hjm : j ≠ m := by
            intro hjm; subst hjm
            exact Fin.succAbove_ne j.castSucc i hj.symm
          have hval : L ((m.castSucc).succAbove i) m = 0 := by
            change Fin.snoc (α := fun _ => Fin r → ℚ) (fun l : Fin r => Pi.single l (1 : ℚ)) c
              ((m.castSucc).succAbove i) m = 0
            rw [← hj, Fin.snoc_castSucc, Pi.single_eq_of_ne (Ne.symm hjm)]
          simp [hval, hi]
      simp_rw [hterm] at hm
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hm
      exact (mul_eq_zero.mp hm).resolve_right (hc m)
    intro i
    by_cases hi : i = i_last
    · rw [hi]; exact hμ_last
    · have hne_last : (m.castSucc).succAbove i ≠ Fin.last r := by
        intro heq; exact hi (Fin.succAbove_right_injective (heq.trans hi_last.symm))
      obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hne_last
      have hptj := hpt j
      have hterm : ∀ l : Fin r,
          μ l * L ((m.castSucc).succAbove l) j = if l = i then μ i else 0 := by
        intro l
        by_cases hl_last : l = i_last
        · subst hl_last
          simp [hμ_last, Ne.symm hi]
        · have hl_ne_last : (m.castSucc).succAbove l ≠ Fin.last r := by
            intro heq; exact hl_last (Fin.succAbove_right_injective (heq.trans hi_last.symm))
          obtain ⟨j', hj'⟩ := Fin.eq_castSucc_of_ne_last hl_ne_last
          have hval : L ((m.castSucc).succAbove l) j = if l = i then 1 else 0 := by
            change Fin.snoc (α := fun _ => Fin r → ℚ) (fun t : Fin r => Pi.single t (1 : ℚ)) c
              ((m.castSucc).succAbove l) j = _
            rw [← hj', Fin.snoc_castSucc]
            by_cases hli : l = i
            · subst hli
              have hjj' : j' = j := Fin.castSucc_injective r (hj'.trans hj.symm)
              subst hjj'; simp
            · have hjj' : j' ≠ j := by
                intro heq; subst heq
                exact hli (Fin.succAbove_right_injective (hj'.symm.trans hj))
              simp [hli, Pi.single_eq_of_ne (Ne.symm hjj')]
          rw [hval]
          split_ifs with hli
          · rw [hli, mul_one]
          · rw [mul_zero]
      simp_rw [hterm] at hptj
      simpa using hptj

set_option maxHeartbeats 400000 in
private lemma subspace_pow_relation
    (hES : EffectiveSubspace.Statement)
    {r : ℕ} (hr : 2 ≤ r) {n : ℕ}
    (c a : Fin (r + 1) → ℤ)
    (hsum : ∑ j : Fin (r + 1), c j * (a j) ^ n = 0)
    (hc : ∀ j, c j ≠ 0) (ha : ∀ j, a j ≠ 0)
    (hgcd : Finset.univ.gcd a = 1)
    (H C : ℝ)
    (hH_ge : 2 ≤ H) (hH_eq : |(a 0 : ℝ)| = H) (hH_ub : ∀ j, |(a j : ℝ)| ≤ H)
    (hC_ge : 1 ≤ C) (hC_ub : ∀ j, |(c j : ℝ)| ≤ C)
    (hn_C : 2 * Real.log C ≤ (n : ℝ) * Real.log H)
    (hn_big : (singleBound r (r + 1) 1 1 : ℝ) *
        (1 + ((r : ℝ) + 2) * Real.log C + ((r : ℝ) + 1) * Real.log H) + Real.log C <
        (n : ℝ) * Real.log H) :
    ∃ b : Fin r → ℤ, b ≠ 0 ∧ Finset.univ.gcd b = 1 ∧
      (∑ i : Fin r, b i * (a i.castSucc) ^ n = 0) ∧
      ∀ i : Fin r, |(b i : ℝ)| ≤ Real.exp ((4 : ℝ) ^ r * ((r : ℝ) + 1) ^ 2 * (1 + Real.log C)) := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let i0 : Fin r := ⟨0, by omega⟩
  have hi0_cast : i0.castSucc = (0 : Fin (r + 1)) := rfl
  let X : Fin r → ℚ := fun i => ((a i.castSucc) ^ n : ℚ)
  have hX_ne : X ≠ 0 := by
    intro h0
    have h := congrFun h0 i0
    simp only [X, Pi.zero_apply, hi0_cast] at h
    have ha0 : (a 0 : ℚ) ≠ 0 := by exact_mod_cast ha 0
    exact pow_ne_zero n ha0 h
  let L : Fin (r + 1) → Fin r → ℚ :=
    Fin.snoc (α := fun _ => Fin r → ℚ)
      (fun i : Fin r => Pi.single i (1 : ℚ)) (fun i : Fin r => (c i.castSucc : ℚ))
  have hLX_cast : ∀ i : Fin r, L i.castSucc ⬝ᵥ X = ((a i.castSucc) ^ n : ℚ) := by
    intro i
    simp only [L, Fin.snoc_castSucc, dotProduct]
    have hterm : ∀ j : Fin r, (Pi.single i (1 : ℚ) : Fin r → ℚ) j * X j = if j = i then X i else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp_rw [hterm]
    simp [X]
  have hLX_last : L (Fin.last r) ⬝ᵥ X = -((c (Fin.last r) : ℚ) * ((a (Fin.last r)) ^ n : ℚ)) := by
    simp only [L, Fin.snoc_last, dotProduct, X]
    have hsum_q : ∑ j : Fin (r + 1), (c j : ℚ) * ((a j : ℚ) ^ n) = 0 := by
      exact_mod_cast hsum
    rw [Fin.sum_univ_castSucc] at hsum_q
    linarith
  -- Bound listHeight L ≤ Real.log C.
  have hlistH : listHeight L ≤ Real.log C := by
    unfold listHeight
    refine ciSup_le fun j => ?_
    refine Fin.lastCases ?_ (fun i => ?_) j
    · unfold formHeight
      rw [rat_affineHeight_eq_log]
      let vLast : Fin (r + 1) → ℤ := Fin.cons (α := fun _ => ℤ) 1 (fun i : Fin r => c i.castSucc)
      have hvec : (Fin.cons (α := fun _ => ℚ) (1 : ℚ) (L (Fin.last r))) =
          fun t : Fin (r + 1) => (vLast t : ℚ) := by
        ext t
        refine Fin.cases ?_ (fun i => ?_) t
        · simp [vLast]
        · simp [vLast, L, Fin.snoc_last]
      rw [hvec, rat_relativeLogHeight_int_of_gcd_eq_one vLast (gcd_cons_one _)]
      apply Real.log_le_log
      · calc (0 : ℝ) < |(vLast 0 : ℝ)| := by simp [vLast]
          _ ≤ ⨆ t : Fin (r + 1), |(vLast t : ℝ)| :=
              le_ciSup (Set.finite_range fun t : Fin (r + 1) => |(vLast t : ℝ)|).bddAbove 0
      · refine ciSup_le fun t => ?_
        refine Fin.cases ?_ (fun i => ?_) t
        · simp [vLast]; exact hC_ge
        · simp [vLast]; exact hC_ub i.castSucc
    · unfold formHeight
      rw [rat_affineHeight_eq_log]
      let vStd : Fin (r + 1) → ℤ := Fin.cons (α := fun _ => ℤ) 1 (Pi.single i (1 : ℤ))
      have hvec : (Fin.cons (α := fun _ => ℚ) (1 : ℚ) (L i.castSucc)) =
          fun t : Fin (r + 1) => (vStd t : ℚ) := by
        ext t
        refine Fin.cases ?_ (fun l => ?_) t
        · simp [vStd]
        · simp only [Fin.cons_succ, vStd, L, Fin.snoc_castSucc, Pi.single_apply]
          split_ifs <;> simp
      rw [hvec, rat_relativeLogHeight_int_of_gcd_eq_one vStd (gcd_cons_one _)]
      have hsup1 : (⨆ t : Fin (r + 1), |(vStd t : ℝ)|) = 1 := by
        apply le_antisymm
        · refine ciSup_le fun t => ?_
          refine Fin.cases ?_ (fun l => ?_) t
          · simp [vStd]
          · simp only [Fin.cons_succ, vStd, Pi.single_apply]
            split_ifs <;> norm_num
        · calc (1 : ℝ) = |(vStd 0 : ℝ)| := by simp [vStd]
            _ ≤ ⨆ t : Fin (r + 1), |(vStd t : ℝ)| :=
                le_ciSup (Set.finite_range fun t : Fin (r + 1) => |(vStd t : ℝ)|).bddAbove 0
      rw [hsup1, Real.log_one]
      exact Real.log_nonneg hC_ge
  -- Define M, T, fI, fF.
  let M : ℤ := ∏ j : Fin (r + 1), (c j * a j)
  have hM_ne : M ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (hc j) (ha j)
  let T : Finset (FinitePlace ℚ) := ratPlaceSet M hM_ne
  have ha_dvd_M : ∀ j : Fin (r + 1), a j ∣ M := fun j =>
    dvd_trans (dvd_mul_left (a j) (c j))
      (Finset.dvd_prod_of_mem (fun l => c l * a l) (Finset.mem_univ j))
  have h_exists_unit : ∀ v : FinitePlace ℚ, ∃ k : Fin (r + 1), v (a k : ℚ) = 1 := by
    intro v
    have hsup := Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one v hgcd
    obtain ⟨k, hk⟩ := Finite.exists_max (fun j : Fin (r + 1) => v (a j : ℚ))
    refine ⟨k, ?_⟩
    have hmax : (⨆ j : Fin (r + 1), v (a j : ℚ)) = v (a k : ℚ) :=
      le_antisymm (ciSup_le hk)
        (le_ciSup (Set.finite_range fun j : Fin (r + 1) => v (a j : ℚ)).bddAbove k)
    linarith
  let fI : InfinitePlace ℚ → Fin r → Fin (r + 1) := fun _ => (0 : Fin (r + 1)).succAbove
  let fF : FinitePlace ℚ → Fin r → Fin (r + 1) :=
    fun v => (Classical.choose (h_exists_unit v)).succAbove
  have hF : Frames L T fI fF := by
    constructor
    · intro _; exact linearIndependent_snoc_omit (fun i => (c i.castSucc : ℚ))
        (fun i => by exact_mod_cast hc i.castSucc) 0
    · intro v _; exact linearIndependent_snoc_omit (fun i => (c i.castSucc : ℚ))
        (fun i => by exact_mod_cast hc i.castSucc) (Classical.choose (h_exists_unit v))
  -- Compute bounds on relativeLogHeight X and affineHeight X.
  let gN : ℕ := Finset.univ.gcd fun i : Fin r => (a i.castSucc).natAbs
  have hgN_pos : 0 < gN :=
    Nat.pos_of_ne_zero fun h0 => by
      have h := Finset.gcd_dvd (f := fun i : Fin r => (a i.castSucc).natAbs) (Finset.mem_univ i0)
      change gN ∣ (a i0.castSucc).natAbs at h
      rw [h0] at h
      exact ha 0 (Int.natAbs_eq_zero.mp (zero_dvd_iff.mp h))
  let g : ℤ := (gN : ℤ)
  have hg_ne : g ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hgN_pos)
  have hg_dvd : ∀ i : Fin r, g ∣ a i.castSucc := fun i =>
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  let u : Fin r → ℤ := fun i => a i.castSucc / g
  have hu_mul : ∀ i : Fin r, g * u i = a i.castSucc := fun i => Int.mul_ediv_cancel' (hg_dvd i)
  have hu_gcd : Finset.univ.gcd u = 1 := by
    have hgn : normalize g = g := Int.normalize_of_nonneg (Nat.cast_nonneg gN)
    have h1 : (Finset.univ.gcd fun i => g * u i) = normalize g * Finset.univ.gcd u :=
      Finset.gcd_mul_left (s := Finset.univ) (f := u) (a := g)
    have h2 : (fun i => g * u i) = fun i => a i.castSucc := funext hu_mul
    rw [h2, hgn] at h1
    have hgv_dvd : g ∣ Finset.univ.gcd (fun i : Fin r => a i.castSucc) :=
      Finset.dvd_gcd fun i _ => hg_dvd i
    have hgv_abs : (Finset.univ.gcd (fun i : Fin r => a i.castSucc)).natAbs ∣ gN :=
      Finset.dvd_gcd fun i _ =>
        Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    have hg_abs_dvd : gN ∣ (Finset.univ.gcd (fun i : Fin r => a i.castSucc)).natAbs :=
      Int.natCast_dvd.mp hgv_dvd
    have habs_eq : (Finset.univ.gcd (fun i : Fin r => a i.castSucc)).natAbs = gN :=
      Nat.dvd_antisymm hgv_abs hg_abs_dvd
    have hgv_nn : 0 ≤ Finset.univ.gcd (fun i : Fin r => a i.castSucc) := by
      have hnorm : normalize (Finset.univ.gcd (fun i : Fin r => a i.castSucc)) =
          Finset.univ.gcd (fun i : Fin r => a i.castSucc) := Finset.normalize_gcd
      rcases le_total 0 (Finset.univ.gcd (fun i : Fin r => a i.castSucc)) with h | h
      · exact h
      · rw [Int.normalize_of_nonpos h] at hnorm; omega
    have hgv_eq : Finset.univ.gcd (fun i : Fin r => a i.castSucc) = g := by omega
    rw [hgv_eq] at h1
    exact mul_left_cancel₀ hg_ne (by linarith)
  have hg_coprime : Nat.Coprime gN (a (Fin.last r)).natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd gN (a (Fin.last r)).natAbs
    have hd_dvd_a : ∀ j : Fin (r + 1), (d : ℤ) ∣ a j := fun j =>
      Fin.lastCases
        (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
        (fun i => dvd_trans (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)) (hg_dvd i)) j
    have hd_dvd_1 : (d : ℤ) ∣ 1 := by
      rw [← hgcd]; exact Finset.dvd_gcd fun j _ => hd_dvd_a j
    exact Nat.dvd_one.mp (Int.natCast_dvd.mp hd_dvd_1)
  have hgn_dvd_c : gN ^ n ∣ (c (Fin.last r)).natAbs := by
    have hd1 : g ^ n ∣ ∑ i : Fin r, c i.castSucc * (a i.castSucc) ^ n := by
      refine Finset.dvd_sum fun i _ => ?_
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hg_dvd i) n) _
    have hsum_split : ∑ i : Fin r, c i.castSucc * (a i.castSucc) ^ n =
        -(c (Fin.last r) * (a (Fin.last r)) ^ n) := by
      rw [Fin.sum_univ_castSucc] at hsum; linarith
    rw [hsum_split, dvd_neg] at hd1
    have hd2 : gN ^ n ∣ (c (Fin.last r)).natAbs * (a (Fin.last r)).natAbs ^ n := by
      have hnat := Int.natCast_dvd.mp (show ((gN ^ n : ℕ) : ℤ) ∣ c (Fin.last r) * (a (Fin.last r)) ^ n by
        simpa [g] using hd1)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using hnat
    exact (hg_coprime.pow n n).dvd_of_dvd_mul_right hd2
  have hgn_le_C : (gN : ℝ) ^ n ≤ C := by
    have hc_pos : 0 < (c (Fin.last r)).natAbs := Int.natAbs_pos.mpr (hc (Fin.last r))
    have hle_nat : gN ^ n ≤ (c (Fin.last r)).natAbs := Nat.le_of_dvd hc_pos hgn_dvd_c
    have hle_r : (gN : ℝ) ^ n ≤ |(c (Fin.last r) : ℝ)| := by
      have h1 : ((gN ^ n : ℕ) : ℝ) ≤ ((c (Fin.last r)).natAbs : ℝ) := by exact_mod_cast hle_nat
      rw [int_natAbs_cast_real] at h1
      simpa using h1
    exact le_trans hle_r (hC_ub (Fin.last r))
  have hX_smul : X = ((g : ℚ) ^ n) • (fun i : Fin r => (((u i) ^ n : ℤ) : ℚ)) := by
    ext i
    simp only [X, Pi.smul_apply, smul_eq_mul, Int.cast_pow]
    have h1 : (a i.castSucc : ℚ) = (g : ℚ) * (u i : ℚ) := by exact_mod_cast (hu_mul i).symm
    rw [h1, mul_pow]
  have hrelH_eq : relativeLogHeight X = H ^ n / (gN : ℝ) ^ n := by
    rw [hX_smul, rat_relativeLogHeight_smul (pow_ne_zero n (by exact_mod_cast hg_ne)),
      rat_relativeLogHeight_int_of_gcd_eq_one (fun i => (u i) ^ n) (gcd_pow_eq_one_of_gcd_eq_one hu_gcd)]
    have hgN_pos_r : (0 : ℝ) < (gN : ℝ) ^ n := pow_pos (by exact_mod_cast hgN_pos) n
    rw [eq_div_iff (ne_of_gt hgN_pos_r), mul_comm, ← real_iSup_mul_left (le_of_lt hgN_pos_r)]
    have hterm : (fun i : Fin r => (gN : ℝ) ^ n * |(((u i) ^ n : ℤ) : ℝ)|) =
        fun i : Fin r => |(a i.castSucc : ℝ)| ^ n := by
      ext i
      have h1 : |(a i.castSucc : ℝ)| = (gN : ℝ) * |(u i : ℝ)| := by
        have h2 : (a i.castSucc : ℝ) = (gN : ℝ) * (u i : ℝ) := by exact_mod_cast (hu_mul i).symm
        rw [h2, abs_mul, abs_of_nonneg (Nat.cast_nonneg gN)]
      rw [h1, mul_pow, Int.cast_pow, abs_pow]
    rw [hterm]
    apply le_antisymm
    · refine ciSup_le fun i => pow_le_pow_left₀ (abs_nonneg _) (hH_ub i.castSucc) n
    · calc H ^ n = |(a i0.castSucc : ℝ)| ^ n := by rw [hi0_cast, hH_eq]
        _ ≤ ⨆ i : Fin r, |(a i.castSucc : ℝ)| ^ n :=
            le_ciSup (Set.finite_range fun i : Fin r => |(a i.castSucc : ℝ)| ^ n).bddAbove i0
  have hrelH_pos : 0 < relativeLogHeight X := by
    rw [hrelH_eq]
    exact div_pos (pow_pos (by linarith) n) (pow_pos (by exact_mod_cast hgN_pos) n)
  have hrelH_le : relativeLogHeight X ≤ H ^ n := by
    rw [hrelH_eq]
    have hg1 : (1 : ℝ) ≤ (gN : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hgN_pos)
    exact div_le_self (pow_nonneg (by linarith) n) hg1
  have hrelH_ge : H ^ n / C ≤ relativeLogHeight X := by
    rw [hrelH_eq]
    exact div_le_div_of_nonneg_left (pow_nonneg (by linarith) n)
      (pow_pos (by exact_mod_cast hgN_pos) n) hgn_le_C
  have haffX_ge : (n : ℝ) * Real.log H - Real.log C ≤ affineHeight X := by
    rw [rat_affineHeight_eq_log]
    calc (n : ℝ) * Real.log H - Real.log C
        = Real.log (H ^ n / C) := by
            rw [Real.log_div (ne_of_gt (pow_pos (by linarith) n)) (by linarith), Real.log_pow]
      _ ≤ Real.log (relativeLogHeight X) :=
            Real.log_le_log (div_pos (pow_pos (by linarith) n) (by linarith)) hrelH_ge
  -- Bound ∑ v ∈ T, log (absNorm v).
  have hT_sum : ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
      ((r : ℝ) + 1) * Real.log C + ((r : ℝ) + 1) * Real.log H := by
    have hM_abs : |(M : ℝ)| ≤ (C * H) ^ (r + 1) := by
      have h1 : |(M : ℝ)| = ∏ j : Fin (r + 1), (|(c j : ℝ)| * |(a j : ℝ)|) := by
        simp only [M, Int.cast_prod, Int.cast_mul, Finset.abs_prod, abs_mul]
      rw [h1]
      calc ∏ j : Fin (r + 1), (|(c j : ℝ)| * |(a j : ℝ)|)
          ≤ ∏ _j : Fin (r + 1), (C * H) := Finset.prod_le_prod₀
              (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (fun j _ => mul_le_mul (hC_ub j) (hH_ub j) (abs_nonneg _) (by linarith))
        _ = (C * H) ^ (r + 1) := by simp
    have hM_pos : 0 < |(M : ℝ)| := abs_pos.mpr (by exact_mod_cast hM_ne)
    calc ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
        ≤ Real.log |(M : ℝ)| := rat_sum_log_absNorm_le hM_ne
      _ ≤ Real.log ((C * H) ^ (r + 1)) := Real.log_le_log hM_pos hM_abs
      _ = ((r : ℝ) + 1) * (Real.log C + Real.log H) := by
            rw [Real.log_pow, Real.log_mul (by linarith) (by linarith)]; push_cast; ring
      _ = ((r : ℝ) + 1) * Real.log C + ((r : ℝ) + 1) * Real.log H := by ring
  -- Check hlt!
  have hlt : (singleBound r (r + 1) (Module.finrank ℚ ℚ) 1 : ℝ) *
      (1 + listHeight L + Real.log |(NumberField.discr ℚ : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) < affineHeight X := by
    rw [Module.finrank_self, Rat.numberField_discr]
    simp only [Int.cast_one, abs_one, Real.log_one, add_zero]
    have hsb_nn : (0 : ℝ) ≤ (singleBound r (r + 1) 1 1 : ℝ) := Nat.cast_nonneg _
    have hinner : 1 + listHeight L +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
        1 + ((r : ℝ) + 2) * Real.log C + ((r : ℝ) + 1) * Real.log H := by linarith
    have hmul := mul_le_mul_of_nonneg_left hinner hsb_nn
    linarith
  -- Check hle (leftHandSide bound)!
  have hle : leftHandSide L T fI fF X ≤
      Real.exp (-(r + 1 / ((1 : ℝ) + 1)) * (Module.finrank ℚ ℚ : ℝ) * affineHeight X) := by
    obtain ⟨w₀, _, _⟩ := rat_infinitePlace_exists_unique
    unfold leftHandSide
    rw [rat_prod_infinitePlace _ w₀, rat_infinitePlace_mult w₀]
    simp only [pow_one]
    have hinf_split : (∏ i : Fin r, w₀ (L (fI w₀ i) ⬝ᵥ X) / infiniteNorm w₀ X) =
        (∏ i : Fin r, |((L (fI w₀ i) ⬝ᵥ X : ℚ) : ℝ)|) / (infiniteNorm w₀ X) ^ r := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      rw [Rat.infinitePlace_apply, Rat.cast_abs]
    have hfin_split : (∏ v ∈ T, ∏ i : Fin r, v (L (fF v i) ⬝ᵥ X) / finiteNorm v X) =
        (∏ v ∈ T, ∏ i : Fin r, v (L (fF v i) ⬝ᵥ X)) / (∏ v ∈ T, finiteNorm v X) ^ r := by
      have h1 : ∀ v ∈ T, (∏ i : Fin r, v (L (fF v i) ⬝ᵥ X) / finiteNorm v X) =
          (∏ i : Fin r, v (L (fF v i) ⬝ᵥ X)) / (finiteNorm v X) ^ r := fun v _ => by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_pow]
    rw [hinf_split, hfin_split]
    have hT_finprod : (∏ v ∈ T, finiteNorm v X) = ∏ᶠ v : FinitePlace ℚ, finiteNorm v X := by
      symm
      refine finprod_eq_prod_of_mulSupport_subset _ ?_
      intro v hv
      by_contra hnot
      apply hv
      change finiteNorm v X = 1
      unfold finiteNorm
      have hterm : ∀ i : Fin r, v (X i) = 1 := fun i => by
        have h1 : v (a i.castSucc : ℚ) = 1 := rat_dvd_finitePlace_eq_one hM_ne (ha_dvd_M i.castSucc) hnot
        simp [X, map_pow, h1]
      simp [hterm]
    have hdenom : (infiniteNorm w₀ X) ^ r * (∏ v ∈ T, finiteNorm v X) ^ r = (relativeLogHeight X) ^ r := by
      rw [← mul_pow, hT_finprod]
      congr 1
      unfold relativeLogHeight
      rw [rat_prod_infinitePlace _ w₀, rat_infinitePlace_mult w₀, pow_one]
    have hnum_inf : (∏ i : Fin r, |((L (fI w₀ i) ⬝ᵥ X : ℚ) : ℝ)|) =
        (|(c (Fin.last r) : ℝ)| / H ^ n) * ∏ j : Fin (r + 1), |(a j : ℝ)| ^ n := by
      have hall : (∏ j : Fin (r + 1), |((L j ⬝ᵥ X : ℚ) : ℝ)|) =
          |((L 0 ⬝ᵥ X : ℚ) : ℝ)| * ∏ i : Fin r, |((L (fI w₀ i) ⬝ᵥ X : ℚ) : ℝ)| :=
        Fin.prod_univ_succAbove (fun j => |((L j ⬝ᵥ X : ℚ) : ℝ)|) 0
      have hall_val : (∏ j : Fin (r + 1), |((L j ⬝ᵥ X : ℚ) : ℝ)|) =
          |(c (Fin.last r) : ℝ)| * ∏ j : Fin (r + 1), |(a j : ℝ)| ^ n := by
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have h1 : ∀ i : Fin r, |((L i.castSucc ⬝ᵥ X : ℚ) : ℝ)| = |(a i.castSucc : ℝ)| ^ n := fun i => by
          rw [hLX_cast i]; push_cast; rw [abs_pow]
        have h2 : |((L (Fin.last r) ⬝ᵥ X : ℚ) : ℝ)| =
            |(c (Fin.last r) : ℝ)| * |(a (Fin.last r) : ℝ)| ^ n := by
          rw [hLX_last]; push_cast; rw [abs_neg, abs_mul, abs_pow]
        rw [Finset.prod_congr rfl fun i _ => h1 i, h2]; ring
      have h0_val : |((L 0 ⬝ᵥ X : ℚ) : ℝ)| = H ^ n := by
        rw [← hi0_cast, hLX_cast i0]; push_cast; rw [abs_pow, hi0_cast, hH_eq]
      have hH_ne : H ^ n ≠ 0 := ne_of_gt (pow_pos (by linarith) n)
      rw [h0_val] at hall
      have hEq : H ^ n * (∏ i : Fin r, |((L (fI w₀ i) ⬝ᵥ X : ℚ) : ℝ)|) =
          |(c (Fin.last r) : ℝ)| * ∏ j : Fin (r + 1), |(a j : ℝ)| ^ n :=
        hall.symm.trans hall_val
      rw [div_mul_eq_mul_div, eq_div_iff hH_ne, mul_comm]
      exact hEq
    have hnum_fin_v : ∀ v ∈ T, (∏ i : Fin r, v (L (fF v i) ⬝ᵥ X)) ≤
        ∏ j : Fin (r + 1), (v (a j : ℚ)) ^ n := by
      intro v _
      set kv := Classical.choose (h_exists_unit v)
      have hkv : v (a kv : ℚ) = 1 := Classical.choose_spec (h_exists_unit v)
      have hall : (∏ j : Fin (r + 1), v (L j ⬝ᵥ X)) =
          v (L kv ⬝ᵥ X) * ∏ i : Fin r, v (L (fF v i) ⬝ᵥ X) :=
        Fin.prod_univ_succAbove (fun j => v (L j ⬝ᵥ X)) kv
      have hall_val : (∏ j : Fin (r + 1), v (L j ⬝ᵥ X)) =
          v (c (Fin.last r) : ℚ) * ∏ j : Fin (r + 1), (v (a j : ℚ)) ^ n := by
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have h1 : ∀ i : Fin r, v (L i.castSucc ⬝ᵥ X) = (v (a i.castSucc : ℚ)) ^ n := fun i => by
          rw [hLX_cast i, map_pow]
        have h2 : v (L (Fin.last r) ⬝ᵥ X) = v (c (Fin.last r) : ℚ) * (v (a (Fin.last r) : ℚ)) ^ n := by
          rw [hLX_last, map_neg_eq_map, map_mul, map_pow]
        rw [Finset.prod_congr rfl fun i _ => h1 i, h2]; ring
      refine Fin.lastCases ?_ (fun m => ?_) kv hkv hall
      · intro hkv_last hall_last
        have hLlast : v (L (Fin.last r) ⬝ᵥ X) = v (c (Fin.last r) : ℚ) := by
          rw [hLX_last, map_neg_eq_map, map_mul, map_pow, hkv_last, one_pow, mul_one]
        rw [hLlast] at hall_last
        have hc_pos : 0 < v (c (Fin.last r) : ℚ) := rat_finitePlace_pos v (by exact_mod_cast hc (Fin.last r))
        have heq := mul_left_cancel₀ (ne_of_gt hc_pos) (hall_last.symm.trans hall_val)
        exact le_of_eq heq
      · intro hkv_m hall_m
        have hLm : v (L m.castSucc ⬝ᵥ X) = 1 := by
          rw [hLX_cast m, map_pow, hkv_m, one_pow]
        rw [hLm, one_mul] at hall_m
        rw [← hall_m, hall_val]
        exact mul_le_of_le_one_left (Finset.prod_nonneg fun j _ => pow_nonneg (rat_finitePlace_nonneg v _) n)
          (rat_finitePlace_int_le_one v (c (Fin.last r)))
    have hnum_total : (∏ i : Fin r, |((L (fI w₀ i) ⬝ᵥ X : ℚ) : ℝ)|) *
        (∏ v ∈ T, ∏ i : Fin r, v (L (fF v i) ⬝ᵥ X)) ≤ C / H ^ n := by
      have hfin_le : (∏ v ∈ T, ∏ i : Fin r, v (L (fF v i) ⬝ᵥ X)) ≤
          ∏ v ∈ T, ∏ j : Fin (r + 1), (v (a j : ℚ)) ^ n :=
        Finset.prod_le_prod₀ (fun v _ => Finset.prod_nonneg fun i _ => rat_finitePlace_nonneg v _) hnum_fin_v
      have hswap : (∏ v ∈ T, ∏ j : Fin (r + 1), (v (a j : ℚ)) ^ n) =
          ∏ j : Fin (r + 1), (∏ v ∈ T, v (a j : ℚ)) ^ n := by
        rw [Finset.prod_comm]
        exact Finset.prod_congr rfl fun j _ => Finset.prod_pow _ _ _
      have hprod1 : (∏ j : Fin (r + 1), |(a j : ℝ)| ^ n) *
          (∏ j : Fin (r + 1), (∏ v ∈ T, v (a j : ℚ)) ^ n) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun j _ => ?_
        rw [← mul_pow, rat_prod_ratPlaceSet_eq_inv_abs hM_ne (ha j) (ha_dvd_M j)]
        have ha_ne : |(a j : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast ha j)
        rw [mul_inv_cancel₀ ha_ne, one_pow]
      calc (∏ i : Fin r, |((L (fI w₀ i) ⬝ᵥ X : ℚ) : ℝ)|) * (∏ v ∈ T, ∏ i : Fin r, v (L (fF v i) ⬝ᵥ X))
          ≤ (∏ i : Fin r, |((L (fI w₀ i) ⬝ᵥ X : ℚ) : ℝ)|) *
              (∏ v ∈ T, ∏ j : Fin (r + 1), (v (a j : ℚ)) ^ n) :=
            mul_le_mul_of_nonneg_left hfin_le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        _ = (|(c (Fin.last r) : ℝ)| / H ^ n) *
              ((∏ j : Fin (r + 1), |(a j : ℝ)| ^ n) *
                (∏ j : Fin (r + 1), (∏ v ∈ T, v (a j : ℚ)) ^ n)) := by
            rw [hnum_inf, hswap]; ring
        _ = |(c (Fin.last r) : ℝ)| / H ^ n := by rw [hprod1, mul_one]
        _ ≤ C / H ^ n := div_le_div_of_nonneg_right (hC_ub (Fin.last r)) (pow_nonneg (by linarith) n)
    have hdiv_combine :
        ((∏ i : Fin r, |((L (fI w₀ i) ⬝ᵥ X : ℚ) : ℝ)|) / (infiniteNorm w₀ X) ^ r) *
        ((∏ v ∈ T, ∏ i : Fin r, v (L (fF v i) ⬝ᵥ X)) / (∏ v ∈ T, finiteNorm v X) ^ r) ≤
        (C / H ^ n) / (relativeLogHeight X) ^ r := by
      rw [div_mul_div_comm, hdenom]
      exact div_le_div_of_nonneg_right hnum_total (pow_nonneg (le_of_lt hrelH_pos) r)
    refine le_trans hdiv_combine ?_
    rw [Module.finrank_self, Nat.cast_one, mul_one, rat_affineHeight_eq_log]
    have hexp_eq : Real.exp (-((r : ℝ) + 1 / ((1 : ℝ) + 1)) * Real.log (relativeLogHeight X)) =
        ((relativeLogHeight X) ^ r * Real.sqrt (relativeLogHeight X))⁻¹ := by
      have h1 : -((r : ℝ) + 1 / ((1 : ℝ) + 1)) * Real.log (relativeLogHeight X) =
          -((r : ℝ) * Real.log (relativeLogHeight X) + (1 / 2 : ℝ) * Real.log (relativeLogHeight X)) := by ring
      rw [h1, Real.exp_neg, Real.exp_add]
      congr 1
      have hr_pow : Real.exp ((r : ℝ) * Real.log (relativeLogHeight X)) = (relativeLogHeight X) ^ r := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hrelH_pos r)]
      have hsqrt : Real.exp ((1 / 2 : ℝ) * Real.log (relativeLogHeight X)) = Real.sqrt (relativeLogHeight X) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hrelH_pos, mul_comm]
      rw [hr_pow, hsqrt]
    rw [hexp_eq]
    have hC_sqrt : C * Real.sqrt (relativeLogHeight X) ≤ H ^ n := by
      have hC2 : C ^ 2 ≤ H ^ n := by
        have hlog : Real.log (C ^ 2) ≤ Real.log (H ^ n) := by
          rw [Real.log_pow, Real.log_pow]; push_cast; exact hn_C
        exact (Real.log_le_log_iff (pow_pos (by linarith) 2) (pow_pos (by linarith) n)).mp hlog
      have hsq : (C * Real.sqrt (relativeLogHeight X)) ^ 2 ≤ (H ^ n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hrelH_pos)]
        calc C ^ 2 * relativeLogHeight X ≤ H ^ n * H ^ n :=
              mul_le_mul hC2 hrelH_le (le_of_lt hrelH_pos) (pow_nonneg (by linarith) n)
          _ = (H ^ n) ^ 2 := by ring
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C) (Real.sqrt_nonneg (relativeLogHeight X)),
        pow_nonneg (by linarith : (0 : ℝ) ≤ H) n]
    have hHn_pos : 0 < H ^ n := pow_pos (by linarith) n
    have hr_pos : 0 < (relativeLogHeight X) ^ r := pow_pos hrelH_pos r
    have hsqrt_pos : 0 < Real.sqrt (relativeLogHeight X) := Real.sqrt_pos.mpr hrelH_pos
    rw [div_div, inv_eq_one_div, div_le_div_iff₀ (mul_pos hHn_pos hr_pos) (mul_pos hr_pos hsqrt_pos)]
    nlinarith
  -- Apply EffectiveSubspace.Statement!
  obtain ⟨y, hy_ne, hy_dot, hy_h⟩ := hES r (r + 1) 1 ℚ L T fI fF hr hF X hX_ne hle hlt
  obtain ⟨sc, b, hsc_ne, hb_gcd, hy_eq⟩ := rat_exists_int_coprime_of_vec y hy_ne
  have hb_ne : b ≠ 0 := by
    intro h0; apply hy_ne; rw [hy_eq]; ext i; simp [h0]
  have hb_sum : ∑ i : Fin r, b i * (a i.castSucc) ^ n = 0 := by
    have hq : ∑ i : Fin r, (b i : ℚ) * ((a i.castSucc) ^ n : ℚ) = 0 := by
      have h1 : sc * ∑ i : Fin r, (b i : ℚ) * ((a i.castSucc) ^ n : ℚ) = 0 := by
        rw [Finset.mul_sum]
        simpa [hy_eq, dotProduct, X, Pi.smul_apply, smul_eq_mul, mul_assoc] using hy_dot
      exact (mul_eq_zero.mp h1).resolve_left hsc_ne
    exact_mod_cast hq
  have hb_bound : ∀ i : Fin r, |(b i : ℝ)| ≤
      Real.exp ((4 : ℝ) ^ r * ((r : ℝ) + 1) ^ 2 * (1 + Real.log C)) := by
    rw [hy_eq, rat_affineHeight_eq_log, rat_relativeLogHeight_smul hsc_ne,
      rat_relativeLogHeight_int_of_gcd_eq_one b hb_gcd] at hy_h
    have hsup_pos : 0 < ⨆ i : Fin r, |(b i : ℝ)| := by
      obtain ⟨j, hj⟩ : ∃ j : Fin r, b j ≠ 0 := by
        by_contra h; push Not at h; exact hb_ne (funext h)
      have hjr : (b j : ℝ) ≠ 0 := by exact_mod_cast hj
      exact lt_of_lt_of_le (abs_pos.mpr hjr)
        (le_ciSup (Set.finite_range fun t : Fin r => |(b t : ℝ)|).bddAbove j)
    have hhy_le : Real.log (⨆ i : Fin r, |(b i : ℝ)|) ≤
        (4 : ℝ) ^ r * ((r : ℝ) + 1) ^ 2 * (1 + Real.log C) := by
      refine le_trans hy_h ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsup_le : (⨆ i : Fin r, |(b i : ℝ)|) ≤
        Real.exp ((4 : ℝ) ^ r * ((r : ℝ) + 1) ^ 2 * (1 + Real.log C)) :=
      (Real.log_le_iff_le_exp hsup_pos).mp hhy_le
    intro i
    exact le_trans (le_ciSup (Set.finite_range fun t : Fin r => |(b t : ℝ)|).bddAbove i) hsup_le
  exact ⟨b, hb_ne, hb_gcd, hb_sum, hb_bound⟩

/-! ### Section 4: Two-Term and Three-Term Power Lemmas -/

private lemma two_term_pow_eq_abs_eq {n : ℕ} (hn : 1 ≤ n) {m₁ m₂ u₁ u₂ : ℤ}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (heq : m₁ * u₁ ^ n + m₂ * u₂ ^ n = 0)
    (hbd₁ : m₁.natAbs < 2 ^ n) (hbd₂ : m₂.natAbs < 2 ^ n) :
    |u₁| = |u₂| := by
  by_cases hu1 : u₁ = 0
  · subst hu1
    rw [zero_pow (by omega : n ≠ 0), mul_zero, zero_add] at heq
    have hu2 : u₂ = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heq).resolve_left hm₂)
    simp [hu2]
  · have hu2 : u₂ ≠ 0 := by
      intro h0; subst h0
      rw [zero_pow (by omega : n ≠ 0), mul_zero, add_zero] at heq
      exact hu1 (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heq).resolve_left hm₁))
    set g := Nat.gcd u₁.natAbs u₂.natAbs
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hu1)
    set v₁ := u₁.natAbs / g
    set v₂ := u₂.natAbs / g
    have hv1_mul : g * v₁ = u₁.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hv2_mul : g * v₂ = u₂.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hcop : Nat.Coprime v₁ v₂ := Nat.coprime_div_gcd_div_gcd hg_pos
    have habs_eq : m₁.natAbs * u₁.natAbs ^ n = m₂.natAbs * u₂.natAbs ^ n := by
      have h1 : m₁ * u₁ ^ n = -(m₂ * u₂ ^ n) := by linarith
      have h2 := congrArg Int.natAbs h1
      simpa [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] using h2
    rw [← hv1_mul, ← hv2_mul, mul_pow, mul_pow] at habs_eq
    have hgn_ne : g ^ n ≠ 0 := pow_ne_zero n (Nat.ne_of_gt hg_pos)
    have hv_eq : m₁.natAbs * v₁ ^ n = m₂.natAbs * v₂ ^ n := by
      apply mul_left_cancel₀ hgn_ne
      linarith
    have hv1_dvd : v₁ ^ n ∣ m₂.natAbs :=
      (hcop.pow n n).dvd_of_dvd_mul_right ⟨m₁.natAbs, by linarith⟩
    have hv2_dvd : v₂ ^ n ∣ m₁.natAbs :=
      (hcop.symm.pow n n).dvd_of_dvd_mul_right ⟨m₂.natAbs, by linarith⟩
    have hv1_le : v₁ ^ n ≤ m₂.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hm₂) hv1_dvd
    have hv2_le : v₂ ^ n ≤ m₁.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hm₁) hv2_dvd
    have hv1_lt2 : v₁ < 2 := by
      by_contra hge; push Not at hge
      have hpow : 2 ^ n ≤ v₁ ^ n := Nat.pow_le_pow_left hge n
      linarith
    have hv2_lt2 : v₂ < 2 := by
      by_contra hge; push Not at hge
      have hpow : 2 ^ n ≤ v₂ ^ n := Nat.pow_le_pow_left hge n
      linarith
    have hv1_ne0 : v₁ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hv1_mul; exact hu1 (Int.natAbs_eq_zero.mp hv1_mul.symm)
    have hv2_ne0 : v₂ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hv2_mul; exact hu2 (Int.natAbs_eq_zero.mp hv2_mul.symm)
    have hv1_pos : 1 ≤ v₁ := Nat.pos_of_ne_zero hv1_ne0
    have hv2_pos : 1 ≤ v₂ := Nat.pos_of_ne_zero hv2_ne0
    have hv1_eq1 : v₁ = 1 := le_antisymm (Nat.lt_succ_iff.mp hv1_lt2) hv1_pos
    have hv2_eq1 : v₂ = 1 := le_antisymm (Nat.lt_succ_iff.mp hv2_lt2) hv2_pos
    have hnat : u₁.natAbs = u₂.natAbs := by rw [← hv1_mul, ← hv2_mul, hv1_eq1, hv2_eq1]
    rcases Int.natAbs_eq_natAbs_iff.mp hnat with rfl | rfl <;> simp

private lemma real_log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

private lemma exp_le_two_pow_of_le {B : ℝ} {n : ℕ} (hBn : 2 * B < (n : ℝ)) :
    Real.exp B < (2 : ℝ) ^ n := by
  have h1 : B < (n : ℝ) * Real.log 2 := by
    have hlog := real_log_two_ge_half
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  calc Real.exp B < Real.exp ((n : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr h1
    _ = (2 : ℝ) ^ n := by rw [← Real.log_pow, Real.exp_log (by positivity)]

private lemma natAbs_lt_two_pow_of_real_le_exp {m : ℤ} {B : ℝ} {n : ℕ}
    (hm : |(m : ℝ)| ≤ Real.exp B) (hBn : 2 * B < (n : ℝ)) : m.natAbs < 2 ^ n := by
  have h1 : (m.natAbs : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
    calc (m.natAbs : ℝ) = |(m : ℝ)| := int_natAbs_cast_real m
      _ ≤ Real.exp B := hm
      _ < (2 : ℝ) ^ n := exp_le_two_pow_of_le hBn
      _ = ((2 ^ n : ℕ) : ℝ) := by push_cast; rfl
  exact_mod_cast h1

private lemma numeric_subspace_r2 {S n : ℕ} {B H : ℝ}
    (hB_nn : 0 ≤ B) (hB_le : B ≤ 10 ^ 5)
    (hlogH : (1 / 2 : ℝ) ≤ Real.log H)
    (hn_big : 10 ^ 8 * (S + 1) ≤ n) :
    2 * Real.log (Real.exp B) ≤ (n : ℝ) * Real.log H ∧
    (S : ℝ) * (1 + ((2 : ℝ) + 2) * Real.log (Real.exp B) + ((2 : ℝ) + 1) * Real.log H) +
      Real.log (Real.exp B) < (n : ℝ) * Real.log H ∧
    2 * ((4 : ℝ) ^ 2 * ((2 : ℝ) + 1) ^ 2 * (1 + Real.log (Real.exp B))) < (n : ℝ) := by
  rw [Real.log_exp]
  have hn_r : (10 : ℝ) ^ 8 * ((S : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn_big
  have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  refine ⟨by nlinarith, ?_, by nlinarith⟩
  have h1 : 1 + (2 + 2) * B + (2 + 1) * Real.log H ≤ (5 + 8 * B) * Real.log H := by nlinarith
  have h2 : B ≤ 2 * B * Real.log H := by nlinarith
  have h3 : (S : ℝ) * (1 + (2 + 2) * B + (2 + 1) * Real.log H) + B ≤
      ((S : ℝ) * (5 + 8 * B) + 2 * B) * Real.log H := by
    have hm := mul_le_mul_of_nonneg_left h1 hS_nn
    linarith
  have h4 : (S : ℝ) * (5 + 8 * B) + 2 * B < (n : ℝ) := by nlinarith
  nlinarith

private lemma numeric_subspace_r3 {S n : ℕ} {H : ℝ}
    (hlogH : (1 / 2 : ℝ) ≤ Real.log H)
    (hn_big : 10 ^ 8 * (S + 1) ≤ n) :
    2 * Real.log 3 ≤ (n : ℝ) * Real.log H ∧
    (S : ℝ) * (1 + ((3 : ℝ) + 2) * Real.log 3 + ((3 : ℝ) + 1) * Real.log H) +
      Real.log 3 < (n : ℝ) * Real.log H ∧
    (4 : ℝ) ^ 3 * ((3 : ℝ) + 1) ^ 2 * (1 + Real.log 3) ≤ 4000 ∧
    2 * (4000 : ℝ) < (n : ℝ) := by
  have hlog3_le : Real.log 3 ≤ 2 := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h3
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hn_r : (10 : ℝ) ^ 8 * ((S : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn_big
  have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  refine ⟨by nlinarith, ?_, by nlinarith, by nlinarith⟩
  have h1 : 1 + (3 + 2) * Real.log 3 + (3 + 1) * Real.log H ≤ 26 * Real.log H := by nlinarith
  have h2 : Real.log 3 ≤ 4 * Real.log H := by nlinarith
  have h3 : (S : ℝ) * (1 + (3 + 2) * Real.log 3 + (3 + 1) * Real.log H) + Real.log 3 ≤
      (26 * (S : ℝ) + 4) * Real.log H := by
    have hm := mul_le_mul_of_nonneg_left h1 hS_nn
    linarith
  nlinarith

private lemma three_term_pow_exists_eq_abs
    (hES : EffectiveSubspace.Statement)
    {n : ℕ} (hn_big : 10 ^ 8 * (singleBound 2 3 1 1 + 1) ≤ n)
    (c a : Fin 3 → ℤ)
    (hc : ∀ i, c i ≠ 0) (ha : ∀ i, a i ≠ 0)
    (hsum : ∑ i : Fin 3, c i * (a i) ^ n = 0)
    (B : ℝ) (hB_nn : 0 ≤ B) (hB_le : B ≤ 10 ^ 5)
    (hc_bd : ∀ i, |(c i : ℝ)| ≤ Real.exp B) :
    ∃ i j : Fin 3, i ≠ j ∧ |a i| = |a j| := by
  have hn1 : 1 ≤ n :=
    le_trans (le_trans (by decide : 1 ≤ 10 ^ 8 * 1)
      (Nat.mul_le_mul_left _ (Nat.le_add_left 1 _))) hn_big
  let gN : ℕ := Finset.univ.gcd fun i : Fin 3 => (a i).natAbs
  have hgN_pos : 0 < gN := Nat.pos_of_ne_zero fun h0 => by
    have h := Finset.gcd_dvd (f := fun i : Fin 3 => (a i).natAbs) (Finset.mem_univ (0 : Fin 3))
    change gN ∣ (a 0).natAbs at h
    rw [h0] at h
    exact ha 0 (Int.natAbs_eq_zero.mp (zero_dvd_iff.mp h))
  let g : ℤ := (gN : ℤ)
  have hg_ne : g ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hgN_pos)
  have hg_dvd : ∀ i : Fin 3, g ∣ a i := fun i =>
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  let u : Fin 3 → ℤ := fun i => a i / g
  have hu_mul : ∀ i : Fin 3, g * u i = a i := fun i => Int.mul_ediv_cancel' (hg_dvd i)
  have hu_ne : ∀ i : Fin 3, u i ≠ 0 := fun i h0 => by
    have h := hu_mul i; rw [h0, mul_zero] at h; exact ha i h.symm
  have hu_gcd : Finset.univ.gcd u = 1 := by
    have hgn : normalize g = g := Int.normalize_of_nonneg (Nat.cast_nonneg gN)
    have h1 : (Finset.univ.gcd fun i => g * u i) = normalize g * Finset.univ.gcd u :=
      Finset.gcd_mul_left (s := Finset.univ) (f := u) (a := g)
    have h2 : (fun i => g * u i) = a := funext hu_mul
    rw [h2, hgn] at h1
    have hgv_dvd : g ∣ Finset.univ.gcd a := Finset.dvd_gcd fun i _ => hg_dvd i
    have hgv_abs : (Finset.univ.gcd a).natAbs ∣ gN :=
      Finset.dvd_gcd fun i _ => Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ i))
    have hg_abs_dvd : gN ∣ (Finset.univ.gcd a).natAbs := Int.natCast_dvd.mp hgv_dvd
    have habs_eq : (Finset.univ.gcd a).natAbs = gN := Nat.dvd_antisymm hgv_abs hg_abs_dvd
    have hgv_nn : 0 ≤ Finset.univ.gcd a := by
      have hnorm : normalize (Finset.univ.gcd a) = Finset.univ.gcd a := Finset.normalize_gcd
      rcases le_total 0 (Finset.univ.gcd a) with h | h
      · exact h
      · rw [Int.normalize_of_nonpos h] at hnorm
        linarith only [hnorm]
    have hgv_eq : Finset.univ.gcd a = g := by
      have h2 : (Finset.univ.gcd a : ℤ) = ((Finset.univ.gcd a).natAbs : ℤ) :=
        (Int.natAbs_of_nonneg hgv_nn).symm
      rw [h2, habs_eq]
    rw [hgv_eq] at h1
    exact mul_left_cancel₀ hg_ne (by linarith only [h1])
  have hu_sum : ∑ i : Fin 3, c i * (u i) ^ n = 0 := by
    have h1 : g ^ n * ∑ i : Fin 3, c i * (u i) ^ n = 0 := by
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin 3, g ^ n * (c i * (u i) ^ n) = c i * (a i) ^ n := fun i => by
        rw [← hu_mul i, mul_pow]; ring
      simp_rw [hterm]; exact hsum
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero n hg_ne)
  obtain ⟨kmax, hkmax⟩ := Finite.exists_max (fun i : Fin 3 => |(u i : ℝ)|)
  let H : ℝ := |(u kmax : ℝ)|
  by_cases hH2 : H < 2
  · have hu1 : ∀ i : Fin 3, |u i| = 1 := fun i => by
      have hlt : |(u i : ℝ)| < 2 := lt_of_le_of_lt (hkmax i) hH2
      have hlt_z : |u i| < 2 := by exact_mod_cast hlt
      have hpos_z : 1 ≤ |u i| := Int.one_le_abs (hu_ne i)
      omega
    refine ⟨0, 1, by decide, ?_⟩
    rw [← hu_mul 0, ← hu_mul 1, abs_mul, abs_mul, hu1 0, hu1 1]
  · push Not at hH2
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 kmax
    have hσ0 : σ 0 = kmax := Equiv.swap_apply_left 0 kmax
    let c' : Fin 3 → ℤ := fun i => c (σ i)
    let u' : Fin 3 → ℤ := fun i => u (σ i)
    have hu'_sum : ∑ i : Fin 3, c' i * (u' i) ^ n = 0 := by
      simpa [c', u'] using (Equiv.sum_comp σ (fun i => c i * (u i) ^ n)).trans hu_sum
    have hu'_gcd : Finset.univ.gcd u' = 1 :=
      (finset_gcd_comp_equiv σ u).trans hu_gcd
    have hlogH : (1 / 2 : ℝ) ≤ Real.log H :=
      le_trans real_log_two_ge_half (Real.log_le_log (by norm_num) hH2)
    have ⟨hn_C, hn_sub, hB2_small⟩ := numeric_subspace_r2 hB_nn hB_le hlogH hn_big
    obtain ⟨b, hb_ne, _, hb_sum, hb_bd⟩ := subspace_pow_relation hES (r := 2) (by decide)
      c' u' hu'_sum (fun i => hc (σ i)) (fun i => hu_ne (σ i)) hu'_gcd H (Real.exp B)
      hH2 (by simp [u', hσ0, H]) (fun j => hkmax (σ j))
      (Real.one_le_exp hB_nn) (fun j => hc_bd (σ j)) hn_C hn_sub
    rw [Fin.sum_univ_two] at hb_sum
    have hb0_ne : b 0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at hb_sum
      have hb1 : b 1 = 0 := (mul_eq_zero.mp hb_sum).resolve_right (pow_ne_zero n (hu_ne (σ 1)))
      apply hb_ne; ext i; fin_cases i <;> assumption
    have hb1_ne : b 1 ≠ 0 := by
      intro h1
      rw [h1, zero_mul, add_zero] at hb_sum
      have hb0 : b 0 = 0 := (mul_eq_zero.mp hb_sum).resolve_right (pow_ne_zero n (hu_ne (σ 0)))
      exact hb0_ne hb0
    have hbd0 : (b 0).natAbs < 2 ^ n := natAbs_lt_two_pow_of_real_le_exp (hb_bd 0) hB2_small
    have hbd1 : (b 1).natAbs < 2 ^ n := natAbs_lt_two_pow_of_real_le_exp (hb_bd 1) hB2_small
    have hu_abs_eq : |u' 0| = |u' 1| :=
      two_term_pow_eq_abs_eq hn1 hb0_ne hb1_ne hb_sum hbd0 hbd1
    refine ⟨σ 0, σ 1, σ.injective.ne (by decide), ?_⟩
    rw [← hu_mul (σ 0), ← hu_mul (σ 1), abs_mul, abs_mul]
    exact congrArg (|g| * ·) hu_abs_eq

/-! ### Section 5: Full `EffectiveSubspace.Statement → FueterPolyaExplicit.Statement` -/

private lemma exists_third_fin3 (i j : Fin 3) (h : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  revert i j h; decide

private lemma fin3_univ_eq (i j k : Fin 3) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
  revert i j k hij hki hkj; decide

private lemma exists_other_two_fin4 (u v : Fin 4) (h : u ≠ v) :
    ∃ w₁ w₂ : Fin 4, w₁ ≠ w₂ ∧ w₁ ≠ u ∧ w₁ ≠ v ∧ w₂ ≠ u ∧ w₂ ≠ v := by
  revert u v h; decide

private lemma fin4_univ_eq (u v w₁ w₂ : Fin 4) (huv : u ≠ v) (hw12 : w₁ ≠ w₂)
    (hw1u : w₁ ≠ u) (hw1v : w₁ ≠ v) (hw2u : w₂ ≠ u) (hw2v : w₂ ≠ v) :
    ({u, v, w₁, w₂} : Finset (Fin 4)) = Finset.univ := by
  revert u v w₁ w₂ huv hw12 hw1u hw1v hw2u hw2v; decide

private lemma eq_or_neg_of_abs_eq {x y : ℤ} (h : |x| = |y|) : y = x ∨ y = -x := by
  rcases abs_eq_abs.mp h with h1 | h1
  · exact Or.inl h1.symm
  · exact Or.inr (by linarith)

private lemma odd_pow_of_abs_eq {n : ℕ} (hodd : Odd n) {x y : ℤ} (h : |x| = |y|) :
    ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧ y ^ n = sgn * x ^ n := by
  rcases eq_or_neg_of_abs_eq h with rfl | rfl
  · exact ⟨1, Or.inl rfl, by ring⟩
  · exact ⟨-1, Or.inr rfl, by rw [hodd.neg_pow]; ring⟩

private lemma odd_add_odd_add_odd_ne_zero {x y z : ℤ} (hx : Odd x) (hy : Odd y) (hz : Odd z) :
    x + y + z ≠ 0 := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  rcases hz with ⟨c, rfl⟩
  omega

private lemma coeff_odd (j : Fin 4) : Odd ((![1, 3, -1, -3] : Fin 4 → ℤ) j) := by
  fin_cases j
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩
  · exact ⟨-2, by norm_num⟩

private lemma coeff_ne_zero (j : Fin 4) : (![1, 3, -1, -3] : Fin 4 → ℤ) j ≠ 0 := by
  fin_cases j <;> norm_num

private lemma coeff_abs_le_three (j : Fin 4) : |((![1, 3, -1, -3] : Fin 4 → ℤ) j : ℝ)| ≤ 3 := by
  fin_cases j <;> norm_num

private lemma three_odd_pow_sum_ne_zero
    (hES : EffectiveSubspace.Statement)
    {n : ℕ} (hodd : Odd n) (hn_big : 10 ^ 8 * (singleBound 2 3 1 1 + 1) ≤ n)
    (c a : Fin 3 → ℤ)
    (hc_odd : ∀ i, Odd (c i))
    (hc_bd : ∀ i, |(c i : ℝ)| ≤ 3)
    (ha : ∀ i, a i ≠ 0)
    (hno_pair : ∀ i j : Fin 3, i ≠ j → c i * (a i) ^ n + c j * (a j) ^ n ≠ 0) :
    ∑ i : Fin 3, c i * (a i) ^ n ≠ 0 := by
  intro hsum
  have hn10 : 10 ≤ n :=
    le_trans (le_trans (by decide : 10 ≤ 10 ^ 8 * 1)
      (Nat.mul_le_mul_left _ (Nat.le_add_left 1 _))) hn_big
  have hn1 : 1 ≤ n := le_trans (by decide) hn10
  have hc_ne : ∀ i, c i ≠ 0 := fun i => by
    rcases hc_odd i with ⟨k, hk⟩; omega
  have h3_le_exp2 : (3 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp (2 : ℝ); linarith
  obtain ⟨i, j, hij, habs⟩ := three_term_pow_exists_eq_abs hES hn_big c a hc_ne ha hsum 2
    (by norm_num) (by norm_num) (fun t => le_trans (hc_bd t) h3_le_exp2)
  obtain ⟨k, hki, hkj⟩ := exists_third_fin3 i j hij
  have hsum3 : c i * (a i) ^ n + c j * (a j) ^ n + c k * (a k) ^ n = 0 := by
    have hperm := fin3_univ_eq i j k hij hki hkj
    rw [← hperm, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hsum
    · linarith
    · simp [hkj.symm]
    · simp [hij, hki.symm]
  obtain ⟨sgn, hsgn, haj⟩ := odd_pow_of_abs_eq hodd habs
  have h2eq : (c i + sgn * c j) * (a i) ^ n + c k * (a k) ^ n = 0 := by
    rw [haj] at hsum3; linarith
  have hcomb_ne : c i + sgn * c j ≠ 0 := by
    intro h0
    apply hno_pair i j hij
    rw [haj]
    linear_combination (a i) ^ n * h0
  have h10_lt : 10 < 2 ^ n := lt_of_lt_of_le (by decide : 10 < 2 ^ 4)
    (Nat.pow_le_pow_right (by decide) (le_trans (by decide) hn10))
  have hcomb_bd : (c i + sgn * c j).natAbs < 2 ^ n := by
    have h1 : |((c i + sgn * c j : ℤ) : ℝ)| ≤ 6 := by
      have hci := hc_bd i; have hcj := hc_bd j
      rcases hsgn with rfl | rfl
      · push_cast; rw [one_mul]; linarith [abs_add_le (c i : ℝ) (c j : ℝ)]
      · push_cast; rw [neg_one_mul, ← sub_eq_add_neg]; linarith [abs_sub (c i : ℝ) (c j : ℝ)]
    have h2 : (c i + sgn * c j).natAbs ≤ 6 := by
      have : ((c i + sgn * c j).natAbs : ℝ) ≤ 6 := by rw [int_natAbs_cast_real]; exact h1
      exact_mod_cast this
    omega
  have hck_bd : (c k).natAbs < 2 ^ n := by
    have h2 : (c k).natAbs ≤ 3 := by
      have : ((c k).natAbs : ℝ) ≤ 3 := by rw [int_natAbs_cast_real]; exact hc_bd k
      exact_mod_cast this
    omega
  have habs_ik : |a i| = |a k| :=
    two_term_pow_eq_abs_eq hn1 hcomb_ne (hc_ne k) h2eq hcomb_bd hck_bd
  obtain ⟨sgn2, hsgn2, hak⟩ := odd_pow_of_abs_eq hodd habs_ik
  rw [hak] at h2eq
  have hcoeff0 : c i + sgn * c j + sgn2 * c k = 0 := by
    have hfact : (c i + sgn * c j + sgn2 * c k) * (a i) ^ n = 0 := by linarith
    exact (mul_eq_zero.mp hfact).resolve_right (pow_ne_zero n (ha i))
  have hodd_mul : ∀ {s x : ℤ}, (s = 1 ∨ s = -1) → Odd x → Odd (s * x) := by
    intro s x hs hx
    rcases hs with rfl | rfl
    · simpa using hx
    · rcases hx with ⟨t, rfl⟩; exact ⟨-t - 1, by ring⟩
  exact odd_add_odd_add_odd_ne_zero (hc_odd i) (hodd_mul hsgn (hc_odd j))
    (hodd_mul hsgn2 (hc_odd k)) hcoeff0

private lemma four_term_pow_exists_eq_abs
    (hES : EffectiveSubspace.Statement)
    {n : ℕ}
    (hn_big2 : 10 ^ 8 * (singleBound 2 3 1 1 + 1) ≤ n)
    (hn_big3 : 10 ^ 8 * (singleBound 3 4 1 1 + 1) ≤ n)
    (a : Fin 4 → ℤ)
    (ha_gcd : Finset.univ.gcd a = 1)
    (ha_ne : ∀ j : Fin 4, a j ≠ 0)
    (ha_sum : ∑ j : Fin 4, (![1, 3, -1, -3] : Fin 4 → ℤ) j * (a j) ^ n = 0) :
    ∃ u v : Fin 4, u ≠ v ∧ |a u| = |a v| := by
  have hn1 : 1 ≤ n :=
    le_trans (le_trans (by decide : 1 ≤ 10 ^ 8 * 1)
      (Nat.mul_le_mul_left _ (Nat.le_add_left 1 _))) hn_big2
  let ci : Fin 4 → ℤ := ![1, 3, -1, -3]
  obtain ⟨kmax, hkmax⟩ := Finite.exists_max (fun j : Fin 4 => |(a j : ℝ)|)
  let H : ℝ := |(a kmax : ℝ)|
  by_cases hH2 : H < 2
  · have ha1 : ∀ j : Fin 4, |a j| = 1 := fun j => by
      have hlt : |(a j : ℝ)| < 2 := lt_of_le_of_lt (hkmax j) hH2
      have hlt_z : |a j| < 2 := by exact_mod_cast hlt
      have hpos_z : 1 ≤ |a j| := Int.one_le_abs (ha_ne j)
      omega
    exact ⟨0, 1, by decide, by rw [ha1 0, ha1 1]⟩
  · push Not at hH2
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 kmax
    have hσ0 : σ 0 = kmax := Equiv.swap_apply_left 0 kmax
    let c' : Fin 4 → ℤ := fun j => ci (σ j)
    let a' : Fin 4 → ℤ := fun j => a (σ j)
    have ha'_sum : ∑ j : Fin 4, c' j * (a' j) ^ n = 0 := by
      simpa [c', a', ci] using (Equiv.sum_comp σ (fun j => ci j * (a j) ^ n)).trans ha_sum
    have ha'_gcd : Finset.univ.gcd a' = 1 :=
      (finset_gcd_comp_equiv σ a).trans ha_gcd
    have hlogH : (1 / 2 : ℝ) ≤ Real.log H :=
      le_trans real_log_two_ge_half (Real.log_le_log (by norm_num) hH2)
    have ⟨hn_C, hn_sub, h4000, h8000_lt⟩ := numeric_subspace_r3 hlogH hn_big3
    obtain ⟨b, hb_ne, _, hb_sum, hb_bd⟩ := subspace_pow_relation hES (r := 3) (by decide)
      c' a' ha'_sum (fun j => coeff_ne_zero (σ j)) (fun j => ha_ne (σ j)) ha'_gcd H 3
      hH2 (by simp [a', hσ0, H]) (fun j => hkmax (σ j))
      (by norm_num) (fun j => coeff_abs_le_three (σ j)) hn_C hn_sub
    have hb_exp4000 : ∀ i : Fin 3, |(b i : ℝ)| ≤ Real.exp 4000 := fun i =>
      le_trans (hb_bd i) (Real.exp_le_exp.mpr h4000)
    have hb_nat_lt : ∀ i : Fin 3, (b i).natAbs < 2 ^ n := fun i =>
      natAbs_lt_two_pow_of_real_le_exp (hb_exp4000 i) h8000_lt
    by_cases hall_b : ∀ i : Fin 3, b i ≠ 0
    · obtain ⟨i, j, hij, habs⟩ := three_term_pow_exists_eq_abs hES hn_big2 b
        (fun i : Fin 3 => a' i.castSucc) hall_b (fun i => ha_ne (σ i.castSucc)) hb_sum
        4000 (by norm_num) (by norm_num) hb_exp4000
      exact ⟨σ i.castSucc, σ j.castSucc, σ.injective.ne ((Fin.castSucc_injective 3).ne hij), habs⟩
    · push Not at hall_b
      obtain ⟨k0, hk0⟩ := hall_b
      have hex_pair_b : ∃ i j : Fin 3, i ≠ j ∧ b i ≠ 0 ∧ b j ≠ 0 ∧
          b i * (a' i.castSucc) ^ n + b j * (a' j.castSucc) ^ n = 0 := by
        rw [Fin.sum_univ_three] at hb_sum
        fin_cases k0
        · simp only [Fin.zero_eta] at hk0
          rw [hk0, zero_mul, zero_add] at hb_sum
          have hb1 : b 1 ≠ 0 := fun h1 => by
            rw [h1, zero_mul, zero_add] at hb_sum
            have hb2 : b 2 = 0 := (mul_eq_zero.mp hb_sum).resolve_right (pow_ne_zero n (ha_ne (σ 2)))
            apply hb_ne; ext t; fin_cases t <;> assumption
          have hb2 : b 2 ≠ 0 := fun h2 => by
            rw [h2, zero_mul, add_zero] at hb_sum
            exact hb1 ((mul_eq_zero.mp hb_sum).resolve_right (pow_ne_zero n (ha_ne (σ 1))))
          exact ⟨1, 2, by decide, hb1, hb2, hb_sum⟩
        · simp only [Fin.mk_one] at hk0
          rw [hk0, zero_mul, add_zero] at hb_sum
          have hb0 : b 0 ≠ 0 := fun h0 => by
            rw [h0, zero_mul, zero_add] at hb_sum
            have hb2 : b 2 = 0 := (mul_eq_zero.mp hb_sum).resolve_right (pow_ne_zero n (ha_ne (σ 2)))
            apply hb_ne; ext t; fin_cases t <;> assumption
          have hb2 : b 2 ≠ 0 := fun h2 => by
            rw [h2, zero_mul, add_zero] at hb_sum
            exact hb0 ((mul_eq_zero.mp hb_sum).resolve_right (pow_ne_zero n (ha_ne (σ 0))))
          exact ⟨0, 2, by decide, hb0, hb2, hb_sum⟩
        · simp only [Fin.reduceFinMk] at hk0
          rw [hk0, zero_mul, add_zero] at hb_sum
          have hb0 : b 0 ≠ 0 := fun h0 => by
            rw [h0, zero_mul, zero_add] at hb_sum
            have hb1 : b 1 = 0 := (mul_eq_zero.mp hb_sum).resolve_right (pow_ne_zero n (ha_ne (σ 1)))
            apply hb_ne; ext t; fin_cases t <;> assumption
          have hb1 : b 1 ≠ 0 := fun h1 => by
            rw [h1, zero_mul, add_zero] at hb_sum
            exact hb0 ((mul_eq_zero.mp hb_sum).resolve_right (pow_ne_zero n (ha_ne (σ 0))))
          exact ⟨0, 1, by decide, hb0, hb1, hb_sum⟩
      obtain ⟨i, j, hij, hbi, hbj, h2eq⟩ := hex_pair_b
      have habs := two_term_pow_eq_abs_eq hn1 hbi hbj h2eq (hb_nat_lt i) (hb_nat_lt j)
      exact ⟨σ i.castSucc, σ j.castSucc, σ.injective.ne ((Fin.castSucc_injective 3).ne hij), habs⟩

/-- **Main Reduction (`Statement → Statement`)**:
`EffectiveSubspace.Statement` implies `FueterPolyaExplicit.Statement`, i.e.,
for every odd `n ≥ (fun x => 2 ^ x)^[6] 421`, the map `(p₁, p₂) ↦ p₁^n + 3 p₂^n`
is injective on `ℚ × ℚ`. -/
theorem fueterPolyaExplicit_of_effectiveSubspace
    (hES : EffectiveSubspace.Statement) :
    FueterPolyaExplicit.Statement := by
  intro n hodd hn_tower p q heq
  have hn_big_both : 10 ^ 8 * (singleBound 2 3 1 1 + singleBound 3 4 1 1 + 1) ≤ n :=
    le_trans (singleBounds_le_tower6_of_ge 421 (by decide)) hn_tower
  have hn_big2 : 10 ^ 8 * (singleBound 2 3 1 1 + 1) ≤ n :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_right _ _) 1)) hn_big_both
  have hn_big3 : 10 ^ 8 * (singleBound 3 4 1 1 + 1) ≤ n :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_left _ _) 1)) hn_big_both
  have hn10 : 10 ≤ n :=
    le_trans (le_trans (by decide : 10 ≤ 10 ^ 8 * 1)
      (Nat.mul_le_mul_left _ (Nat.le_add_left 1 _))) hn_big2
  have hn2 : 2 ≤ n := le_trans (by decide) hn10
  have hn1 : 1 ≤ n := le_trans (by decide) hn10
  clear hn_tower hn_big_both
  let cq : Fin 4 → ℚ := ![1, 3, -1, -3]
  let ci : Fin 4 → ℤ := ![1, 3, -1, -3]
  let xq : Fin 4 → ℚ := ![p.1, p.2, q.1, q.2]
  by_cases hpair : ∃ i j : Fin 4, i ≠ j ∧ cq i * xq i ^ n + cq j * xq j ^ n = 0
  · exact pair_vanish_imp_eq hodd hn2 p q heq hpair
  push Not at hpair
  have hxq_ne : xq ≠ 0 := by
    intro h0
    have h00 : xq 0 = 0 := congrFun h0 0
    have h01 : xq 1 = 0 := congrFun h0 1
    exact hpair 0 1 (by decide) (by simp [h00, h01, zero_pow (by omega : n ≠ 0)])
  obtain ⟨sc, a, hsc_ne, ha_gcd, hxq_eq⟩ := rat_exists_int_coprime_of_vec xq hxq_ne
  have ha_sum : ∑ j : Fin 4, ci j * (a j) ^ n = 0 := by
    have hsum_q : ∑ j : Fin 4, cq j * xq j ^ n = 0 := by
      rw [Fin.sum_univ_four]
      simp only [cq, xq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linarith
    have hsc_pow : sc ^ n * ∑ j : Fin 4, (ci j : ℚ) * ((a j : ℚ) ^ n) = 0 := by
      rw [Finset.mul_sum]
      have hterm : ∀ j : Fin 4, sc ^ n * ((ci j : ℚ) * (a j : ℚ) ^ n) = cq j * xq j ^ n := fun j => by
        have hxj : xq j = sc * (a j : ℚ) := by
          simpa [Pi.smul_apply, smul_eq_mul] using congrFun hxq_eq j
        have hcj : (ci j : ℚ) = cq j := by fin_cases j <;> norm_num [ci, cq]
        rw [hxj, hcj, mul_pow]; ring
      simp_rw [hterm]; exact hsum_q
    have hq : ∑ j : Fin 4, (ci j : ℚ) * ((a j : ℚ) ^ n) = 0 :=
      (mul_eq_zero.mp hsc_pow).resolve_left (pow_ne_zero n hsc_ne)
    exact_mod_cast hq
  have ha_no_pair : ∀ i j : Fin 4, i ≠ j → ci i * (a i) ^ n + ci j * (a j) ^ n ≠ 0 := by
    intro i j hij h0
    apply hpair i j hij
    have hxi : xq i = sc * (a i : ℚ) := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hxq_eq i
    have hxj : xq j = sc * (a j : ℚ) := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hxq_eq j
    have hci : cq i = (ci i : ℚ) := by fin_cases i <;> norm_num [ci, cq]
    have hcj : cq j = (ci j : ℚ) := by fin_cases j <;> norm_num [ci, cq]
    have h0q : (ci i : ℚ) * (a i : ℚ) ^ n + (ci j : ℚ) * (a j : ℚ) ^ n = 0 := by exact_mod_cast h0
    rw [hxi, hxj, hci, hcj, mul_pow, mul_pow]
    linear_combination sc ^ n * h0q
  have ha_ne : ∀ j : Fin 4, a j ≠ 0 := by
    intro k hk0
    let c3 : Fin 3 → ℤ := fun i => ci (k.succAbove i)
    let a3 : Fin 3 → ℤ := fun i => a (k.succAbove i)
    have ha3_ne : ∀ i : Fin 3, a3 i ≠ 0 := fun i hi0 => by
      apply ha_no_pair k (k.succAbove i) (Fin.succAbove_ne k i).symm
      simp only [a3] at hi0
      rw [hk0, hi0, zero_pow (by omega : n ≠ 0), mul_zero, mul_zero, add_zero]
    have hsum3 : ∑ i : Fin 3, c3 i * (a3 i) ^ n = 0 := by
      have h := Fin.sum_univ_succAbove (fun j : Fin 4 => ci j * (a j) ^ n) k
      rw [ha_sum, hk0, zero_pow (by omega : n ≠ 0), mul_zero, zero_add] at h
      exact h.symm
    exact three_odd_pow_sum_ne_zero hES hodd hn_big2 c3 a3
      (fun i => coeff_odd (k.succAbove i))
      (fun i => coeff_abs_le_three (k.succAbove i))
      ha3_ne
      (fun i j hij => ha_no_pair _ _ (Fin.succAbove_right_injective.ne hij))
      hsum3
  obtain ⟨u, v, huv, habs_uv⟩ := four_term_pow_exists_eq_abs hES hn_big2 hn_big3 a ha_gcd ha_ne ha_sum
  obtain ⟨w₁, w₂, hw12, hw1u, hw1v, hw2u, hw2v⟩ := exists_other_two_fin4 u v huv
  have hperm := fin4_univ_eq u v w₁ w₂ huv hw12 hw1u hw1v hw2u hw2v
  have hsum4 : ci u * (a u) ^ n + ci v * (a v) ^ n + ci w₁ * (a w₁) ^ n + ci w₂ * (a w₂) ^ n = 0 := by
    have h := ha_sum
    rw [← hperm, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at h
    · linarith
    · simp [hw12]
    · simp [hw1v.symm, hw2v.symm]
    · simp [huv, hw1u.symm, hw2u.symm]
  obtain ⟨sgn1, hsgn1, hav⟩ := odd_pow_of_abs_eq hodd habs_uv
  let d0 : ℤ := ci u + sgn1 * ci v
  have hd0_ne : d0 ≠ 0 := by
    intro h0
    apply ha_no_pair u v huv
    rw [hav]
    linear_combination (a u) ^ n * h0
  have hd0_bd : |(d0 : ℝ)| ≤ 6 := by
    have hcu := coeff_abs_le_three u; have hcv := coeff_abs_le_three v
    rcases hsgn1 with rfl | rfl
    · dsimp [d0]; push_cast; rw [one_mul]; linarith [abs_add_le (ci u : ℝ) (ci v : ℝ)]
    · dsimp [d0]; push_cast; rw [neg_one_mul, ← sub_eq_add_neg]; linarith [abs_sub (ci u : ℝ) (ci v : ℝ)]
  have h6_le_exp2 : (6 : ℝ) ≤ Real.exp 2 := by
    have h3 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith only [h3, hexp2]
  let c3 : Fin 3 → ℤ := ![d0, ci w₁, ci w₂]
  let a3 : Fin 3 → ℤ := ![a u, a w₁, a w₂]
  have h3_sum : ∑ i : Fin 3, c3 i * (a3 i) ^ n = 0 := by
    rw [Fin.sum_univ_three]
    simp only [c3, a3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, d0]
    rw [hav] at hsum4; linarith
  have hc3_ne : ∀ i : Fin 3, c3 i ≠ 0 := fun i => by
    fin_cases i
    · exact hd0_ne
    · exact coeff_ne_zero w₁
    · exact coeff_ne_zero w₂
  have hc3_bd : ∀ i : Fin 3, |(c3 i : ℝ)| ≤ Real.exp 2 := fun i => by
    fin_cases i
    · exact le_trans hd0_bd h6_le_exp2
    · exact le_trans (coeff_abs_le_three w₁) (by linarith)
    · exact le_trans (coeff_abs_le_three w₂) (by linarith)
  have ha3_ne : ∀ i : Fin 3, a3 i ≠ 0 := fun i => by
    fin_cases i
    · exact ha_ne u
    · exact ha_ne w₁
    · exact ha_ne w₂
  obtain ⟨i3, j3, hij3, habs3⟩ := three_term_pow_exists_eq_abs hES hn_big2 c3 a3 hc3_ne ha3_ne
    h3_sum 2 (by norm_num) (by norm_num) hc3_bd
  have h10_lt : 10 < 2 ^ n := lt_of_lt_of_le (by decide : 10 < 2 ^ 4)
    (Nat.pow_le_pow_right (by decide) (le_trans (by decide) hn10))
  have hall_abs_eq : |a u| = |a v| ∧ |a u| = |a w₁| ∧ |a u| = |a w₂| := by
    have hord : (|a u| = |a w₁|) ∨ (|a u| = |a w₂|) ∨ (|a w₁| = |a w₂|) := by
      fin_cases i3 <;> fin_cases j3 <;> dsimp [a3] at habs3
      · exact absurd rfl hij3
      · exact Or.inl habs3
      · exact Or.inr (Or.inl habs3)
      · exact Or.inl habs3.symm
      · exact absurd rfl hij3
      · exact Or.inr (Or.inr habs3)
      · exact Or.inr (Or.inl habs3.symm)
      · exact Or.inr (Or.inr habs3.symm)
      · exact absurd rfl hij3
    have hodd_mul : ∀ {s x : ℤ}, (s = 1 ∨ s = -1) → Odd x → Odd (s * x) := by
      intro s x hs hx
      rcases hs with rfl | rfl
      · simpa using hx
      · rcases hx with ⟨t, rfl⟩; exact ⟨-t - 1, by ring⟩
    rcases hord with huw1 | huw2 | hw1w2
    · obtain ⟨sgn2, hsgn2, haw1⟩ := odd_pow_of_abs_eq hodd huw1
      have h2eq : (d0 + sgn2 * ci w₁) * (a u) ^ n + ci w₂ * (a w₂) ^ n = 0 := by
        rw [hav, haw1] at hsum4; dsimp [d0]; linarith
      have hm1_ne : d0 + sgn2 * ci w₁ ≠ 0 :=
        odd_add_odd_add_odd_ne_zero (coeff_odd u) (hodd_mul hsgn1 (coeff_odd v))
          (hodd_mul hsgn2 (coeff_odd w₁))
      have hm1_bd : (d0 + sgn2 * ci w₁).natAbs < 2 ^ n := by
        have h1 : |((d0 + sgn2 * ci w₁ : ℤ) : ℝ)| ≤ 9 := by
          have hcw1 := coeff_abs_le_three w₁
          rcases hsgn2 with rfl | rfl
          · push_cast; rw [one_mul]; linarith [abs_add_le (d0 : ℝ) (ci w₁ : ℝ)]
          · push_cast; rw [neg_one_mul, ← sub_eq_add_neg]; linarith [abs_sub (d0 : ℝ) (ci w₁ : ℝ)]
        have h2 : (d0 + sgn2 * ci w₁).natAbs ≤ 9 := by
          have : ((d0 + sgn2 * ci w₁).natAbs : ℝ) ≤ 9 := by rw [int_natAbs_cast_real]; exact h1
          exact_mod_cast this
        omega
      have hm2_bd : (ci w₂).natAbs < 2 ^ n := by
        have h2 : (ci w₂).natAbs ≤ 3 := by
          have : ((ci w₂).natAbs : ℝ) ≤ 3 := by rw [int_natAbs_cast_real]; exact coeff_abs_le_three w₂
          exact_mod_cast this
        omega
      have huw2 := two_term_pow_eq_abs_eq hn1 hm1_ne (coeff_ne_zero w₂) h2eq hm1_bd hm2_bd
      exact ⟨habs_uv, huw1, huw2⟩
    · obtain ⟨sgn2, hsgn2, haw2⟩ := odd_pow_of_abs_eq hodd huw2
      have h2eq : (d0 + sgn2 * ci w₂) * (a u) ^ n + ci w₁ * (a w₁) ^ n = 0 := by
        rw [hav, haw2] at hsum4; dsimp [d0]; linarith
      have hm1_ne : d0 + sgn2 * ci w₂ ≠ 0 :=
        odd_add_odd_add_odd_ne_zero (coeff_odd u) (hodd_mul hsgn1 (coeff_odd v))
          (hodd_mul hsgn2 (coeff_odd w₂))
      have hm1_bd : (d0 + sgn2 * ci w₂).natAbs < 2 ^ n := by
        have h1 : |((d0 + sgn2 * ci w₂ : ℤ) : ℝ)| ≤ 9 := by
          have hcw2 := coeff_abs_le_three w₂
          rcases hsgn2 with rfl | rfl
          · push_cast; rw [one_mul]; linarith [abs_add_le (d0 : ℝ) (ci w₂ : ℝ)]
          · push_cast; rw [neg_one_mul, ← sub_eq_add_neg]; linarith [abs_sub (d0 : ℝ) (ci w₂ : ℝ)]
        have h2 : (d0 + sgn2 * ci w₂).natAbs ≤ 9 := by
          have : ((d0 + sgn2 * ci w₂).natAbs : ℝ) ≤ 9 := by rw [int_natAbs_cast_real]; exact h1
          exact_mod_cast this
        omega
      have hm2_bd : (ci w₁).natAbs < 2 ^ n := by
        have h2 : (ci w₁).natAbs ≤ 3 := by
          have : ((ci w₁).natAbs : ℝ) ≤ 3 := by rw [int_natAbs_cast_real]; exact coeff_abs_le_three w₁
          exact_mod_cast this
        omega
      have huw1 := two_term_pow_eq_abs_eq hn1 hm1_ne (coeff_ne_zero w₁) h2eq hm1_bd hm2_bd
      exact ⟨habs_uv, huw1, huw2⟩
    · obtain ⟨sgn2, hsgn2, haw2⟩ := odd_pow_of_abs_eq hodd hw1w2
      have h2eq : d0 * (a u) ^ n + (ci w₁ + sgn2 * ci w₂) * (a w₁) ^ n = 0 := by
        rw [hav, haw2] at hsum4; dsimp [d0]; linarith
      have hm2_ne : ci w₁ + sgn2 * ci w₂ ≠ 0 := by
        intro h0
        apply ha_no_pair w₁ w₂ hw12
        rw [haw2]
        linear_combination (a w₁) ^ n * h0
      have hm1_bd : d0.natAbs < 2 ^ n := by
        have h2 : d0.natAbs ≤ 6 := by
          have : (d0.natAbs : ℝ) ≤ 6 := by rw [int_natAbs_cast_real]; exact hd0_bd
          exact_mod_cast this
        omega
      have hm2_bd : (ci w₁ + sgn2 * ci w₂).natAbs < 2 ^ n := by
        have h1 : |((ci w₁ + sgn2 * ci w₂ : ℤ) : ℝ)| ≤ 6 := by
          have hcw1 := coeff_abs_le_three w₁; have hcw2 := coeff_abs_le_three w₂
          rcases hsgn2 with rfl | rfl
          · push_cast; rw [one_mul]; linarith [abs_add_le (ci w₁ : ℝ) (ci w₂ : ℝ)]
          · push_cast; rw [neg_one_mul, ← sub_eq_add_neg]; linarith [abs_sub (ci w₁ : ℝ) (ci w₂ : ℝ)]
        have h2 : (ci w₁ + sgn2 * ci w₂).natAbs ≤ 6 := by
          have : ((ci w₁ + sgn2 * ci w₂).natAbs : ℝ) ≤ 6 := by rw [int_natAbs_cast_real]; exact h1
          exact_mod_cast this
        omega
      have huw1 := two_term_pow_eq_abs_eq hn1 hd0_ne hm2_ne h2eq hm1_bd hm2_bd
      exact ⟨habs_uv, huw1, huw1.trans hw1w2⟩
  have hall_eq_u : ∀ j : Fin 4, |a j| = |a u| := by
    intro j
    have hmem : j ∈ ({u, v, w₁, w₂} : Finset (Fin 4)) := by
      rw [hperm]; exact Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rfl
    · exact hall_abs_eq.1.symm
    · exact hall_abs_eq.2.1.symm
    · exact hall_abs_eq.2.2.symm
  have ha_abs1 : ∀ j : Fin 4, |a j| = 1 := by
    have hdvd : |a u| ∣ 1 := by
      rw [← ha_gcd]
      refine Finset.dvd_gcd fun j _ => ?_
      rw [← hall_eq_u j]
      exact abs_dvd_self (a j)
    have hnat : (a u).natAbs ∣ 1 := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa [Int.natAbs_abs] using h1
    have hu1 : |a u| = 1 := by
      have h1 : (a u).natAbs = 1 := Nat.dvd_one.mp hnat
      rw [Int.abs_eq_natAbs, h1]; rfl
    intro j; rw [hall_eq_u j, hu1]
  have ha_pm : ∀ j : Fin 4, a j = 1 ∨ a j = -1 := fun j =>
    (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (ha_abs1 j)
  have ha_pow : ∀ j : Fin 4, (a j) ^ n = a j := fun j => by
    rcases ha_pm j with h | h
    · rw [h, one_pow]
    · rw [h, hodd.neg_one_pow]
  rw [Fin.sum_univ_four] at ha_sum
  simp only [ci, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ha_pow] at ha_sum
  have ha02 : a 0 = a 2 := by
    rcases ha_pm 0 with h0 | h0 <;> rcases ha_pm 2 with h2 | h2 <;>
      rcases ha_pm 1 with h1 | h1 <;> rcases ha_pm 3 with h3 | h3 <;>
      simp only [h0, h1, h2, h3] at ha_sum ⊢ <;> omega
  exfalso
  apply ha_no_pair 0 2 (by decide)
  simp only [ci, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [ha02]; ring

/-- Transitive reduction: `EffectiveSubspace.Statement` implies the `RatInjective` conjunct of
`FueterPolyaConjecture.Statement`. -/
theorem fueterPolyaConjecture_ratInjective_of_effectiveSubspace
    (hES : EffectiveSubspace.Statement) :
    FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective
      (24 + 2 * FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst) :=
  fueterPolyaConjecture_ratInjective_of_fueterPolyaExplicit
    (fueterPolyaExplicit_of_effectiveSubspace hES)

end Reductions.Diophantine

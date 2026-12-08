import StatementsOnly.ClassGroupsAndFields
import StatementsOnly.SerreUniformityQuestion

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reductions.Analytic

/-!
## Internal Reductions in `ClassGroupsAndFields`

`ClassGroupsAndFields.Statement` is the conjunction `CountsFiveExponentials ∧ countsSixExponentials`,
comprising 10 explicit bounds (5 five-exponential bounds and 5 six-exponential bounds).
We prove:
1. `CountsFiveExponentials → countsSixExponentials` (all 5 six-exponential bounds follow formally).
2. `UnramifiedOutsideWith → DiscriminantMultiplicityWith` (both 1-argument and 2-argument versions).
3. `MalleUpperWith → NearlyLinearWith` (both 1-argument and 2-argument versions).
4. Consequently, the entire 10-conjunct `ClassGroupsAndFields.Statement` reduces formally to just
   the 3 independent five-exponential bounds (`UnramifiedOutsideWith`, `MalleUpperWith`,
   `ClassGroupTorsionWith`).
-/

section ClassGroups

open ClassGroupsAndFields
open ClassGroupsAndFields.AbcStatement
open ClassGroupsAndFields.CountingFields
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants

private lemma tower_mono {h x y : ℕ} (hxy : x ≤ y) : tower h x ≤ tower h y := by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right (by omega) ih

private lemma tower_succ_eq_tower_two_pow (h x : ℕ) : tower (h + 1) x = tower h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change 2 ^ tower (h + 1) x = 2 ^ tower h (2 ^ x)
    rw [ih]

private lemma fiveExponentialsConstant_le_towerConst {m g : ℕ} (hm : m ≤ (g + 1) ^ 2) :
    fiveExponentialsConstant m g ≤ towerConst g := by
  unfold fiveExponentialsConstant towerConst
  rw [tower_succ_eq_tower_two_pow 5]
  refine tower_mono ?_
  have hpow : (g + 1) ^ 6 ≤ 2 ^ (6 * (g + 1)) := by
    calc (g + 1) ^ 6 ≤ (2 ^ (g + 1)) ^ 6 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6
      _ = 2 ^ ((g + 1) * 6) := (Nat.pow_mul 2 (g + 1) 6).symm
      _ = 2 ^ (6 * (g + 1)) := by ring_nf
  calc 2 ^ (7 * (m + 4) ^ 4) * (g + 1) ^ 6
      ≤ 2 ^ (7 * (m + 4) ^ 4) * 2 ^ (6 * (g + 1)) := Nat.mul_le_mul_left _ hpow
    _ = 2 ^ (7 * (m + 4) ^ 4 + 6 * (g + 1)) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ ((g + 2) ^ 27) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have h1 : m + 4 ≤ 2 * (g + 2) ^ 2 := by
          have hg : (g + 1) ^ 2 + 4 ≤ 2 * (g + 2) ^ 2 := by
            have e1 : (g + 1) ^ 2 + 4 = g ^ 2 + 2 * g + 5 := by ring
            have e2 : 2 * (g + 2) ^ 2 = 2 * g ^ 2 + 8 * g + 8 := by ring
            omega
          omega
        have h2 : (m + 4) ^ 4 ≤ 16 * (g + 2) ^ 8 := by
          calc (m + 4) ^ 4 ≤ (2 * (g + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
            _ = 16 * (g + 2) ^ 8 := by ring
        have h3 : 7 * (m + 4) ^ 4 + 6 * (g + 1) ≤ 118 * (g + 2) ^ 8 := by
          have hg1 : g + 1 ≤ (g + 2) ^ 8 := by
            calc g + 1 ≤ g + 2 := Nat.le_succ _
              _ = (g + 2) ^ 1 := (pow_one _).symm
              _ ≤ (g + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have h4 : 118 ≤ (g + 2) ^ 7 := by
          calc 118 ≤ 2 ^ 7 := by decide
            _ ≤ (g + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
        calc 7 * (m + 4) ^ 4 + 6 * (g + 1)
            ≤ 118 * (g + 2) ^ 8 := h3
          _ ≤ (g + 2) ^ 7 * (g + 2) ^ 8 := Nat.mul_le_mul_right _ h4
          _ = (g + 2) ^ 15 := by ring
          _ ≤ (g + 2) ^ 27 := Nat.pow_le_pow_right (by omega) (by omega)

private lemma atMost_mono {S T : Set Subfields} {x y : ℝ}
    (hST : S ⊆ T) (hxy : x ≤ y) (hT : AtMost T x) : AtMost S y :=
  ⟨hT.1.subset hST, (Nat.cast_le.mpr (Set.ncard_le_ncard hST hT.1)).trans (hT.2.trans hxy)⟩

/-- In the 2-argument formulation, `UnramifiedOutsideWith C` implies `DiscriminantMultiplicityWith C`. -/
theorem discriminantMultiplicityWith₂_of_unramifiedOutsideWith₂ {C : ℕ → ℕ → ℕ}
    (h : Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith C) :
    Arithmetic.Variants.ExplicitInequalities.Torsion.DiscriminantMultiplicityWith C := by
  intro d g D hD
  refine atMost_mono (fun K hK => ?_) le_rfl (h d g D hD)
  refine ⟨hK.1, fun p hp hpdvd => ?_⟩
  rw [← hK.2]
  exact Int.natCast_dvd.mp hpdvd

/-- In the 1-argument formulation, `UnramifiedOutsideWith C` implies `DiscriminantMultiplicityWith C`. -/
theorem discriminantMultiplicityWith_of_unramifiedOutsideWith {C : ℕ → ℕ}
    (h : CountingFields.UnramifiedOutsideWith C) :
    CountingFields.DiscriminantMultiplicityWith C := by
  intro g d hdg D hD
  refine atMost_mono (fun K hK => ?_) le_rfl (h g d hdg D hD)
  refine ⟨hK.1, fun p hp hpdvd => ?_⟩
  rw [← hK.2]
  exact Int.natCast_dvd.mp hpdvd

/-- In the 2-argument formulation, `MalleUpperWith C` implies `NearlyLinearWith C` (take `a = 1`). -/
theorem nearlyLinearWith₂_of_malleUpperWith₂ {C : ℕ → ℕ → ℕ}
    (h : Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith C) :
    Arithmetic.Variants.ExplicitInequalities.Torsion.NearlyLinearWith C := by
  intro d g X hX
  have h1 := h d 1 g Nat.one_pos X hX
  have hexp : (1 / ((1 : ℕ) : ℝ) + 1 / (g + 1 : ℝ)) = (1 + 1 / (g + 1 : ℝ)) := by norm_num
  rw [hexp] at h1
  refine atMost_mono (fun K hK => ?_) le_rfl h1
  refine ⟨hK.1, hK.2, fun σ => ?_⟩
  omega

/-- In the 1-argument formulation, `MalleUpperWith C` implies `NearlyLinearWith C` (take `a = 1`). -/
theorem nearlyLinearWith_of_malleUpperWith {C : ℕ → ℕ}
    (h : CountingFields.MalleUpperWith C) :
    CountingFields.NearlyLinearWith C := by
  intro g d hdg X hX
  have h1 := h g d 1 hdg Nat.one_pos X hX
  have hexp : (1 / ((1 : ℕ) : ℝ) + 1 / (g + 1)) = (1 + 1 / (g + 1) : ℝ) := by norm_num
  rw [hexp] at h1
  refine atMost_mono (fun K hK => ?_) le_rfl h1
  refine ⟨hK.1, hK.2, fun σ => ?_⟩
  omega

/-- The five-exponential bounds in `ClassGroupsAndFields` formally imply all six-exponential bounds. -/
theorem countsSixExponentials_of_countsFiveExponentials
    (h : CountsFiveExponentials) : countsSixExponentials := by
  rcases h with ⟨hUnram, hDisc, hNear, hMalle, hClass⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g d hdg m hm
    have hC : (fiveExponentialsConstant d g : ℝ) ≤ (towerConst g : ℝ) :=
      Nat.cast_le.mpr (fiveExponentialsConstant_le_towerConst (by nlinarith))
    exact atMost_mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg m) _))
      (hUnram d g m hm)
  · intro g d hdg D hD
    have hC : (fiveExponentialsConstant d g : ℝ) ≤ (towerConst g : ℝ) :=
      Nat.cast_le.mpr (fiveExponentialsConstant_le_towerConst (by nlinarith))
    exact atMost_mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg D) _))
      (hDisc d g D hD)
  · intro g d hdg X hX
    have hC : (fiveExponentialsConstant d g : ℝ) ≤ (towerConst g : ℝ) :=
      Nat.cast_le.mpr (fiveExponentialsConstant_le_towerConst (by nlinarith))
    exact atMost_mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _))
      (hNear d g X hX)
  · intro g d a hdg ha X hX
    have hC : (fiveExponentialsConstant d g : ℝ) ≤ (towerConst g : ℝ) :=
      Nat.cast_le.mpr (fiveExponentialsConstant_le_towerConst (by nlinarith))
    exact atMost_mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _))
      (hMalle d a g ha X hX)
  · intro g l hl hlg K _ _ hfin
    have hbound := hClass (Module.finrank ℚ K) l g hl K rfl
    have hm : (Module.finrank ℚ K + 1) * l ≤ (g + 1) ^ 2 := by nlinarith
    have hC : (fiveExponentialsConstant ((Module.finrank ℚ K + 1) * l) g : ℝ) ≤
        (towerConst g : ℝ) :=
      Nat.cast_le.mpr (fiveExponentialsConstant_le_towerConst hm)
    exact hbound.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (abs_nonneg _) _))

/-- `CountsFiveExponentials` formally implies the entire `ClassGroupsAndFields.Statement`. -/
theorem classGroupsAndFields_of_countsFiveExponentials
    (h : CountsFiveExponentials) : ClassGroupsAndFields.Statement :=
  ⟨h, countsSixExponentials_of_countsFiveExponentials h⟩

/-- The full 10-conjunct `ClassGroupsAndFields.Statement` collapses formally to just 3
five-exponential bounds (`UnramifiedOutsideWith`, `MalleUpperWith`, `ClassGroupTorsionWith`). -/
theorem classGroupsAndFields_of_three_bounds
    (hUnram : Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith
      fiveExponentialsConstant)
    (hMalle : Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith
      fiveExponentialsConstant)
    (hClass : Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith
      fun d l g => fiveExponentialsConstant ((d + 1) * l) g) :
    ClassGroupsAndFields.Statement :=
  classGroupsAndFields_of_countsFiveExponentials
    ⟨hUnram,
     discriminantMultiplicityWith₂_of_unramifiedOutsideWith₂ hUnram,
     nearlyLinearWith₂_of_malleUpperWith₂ hMalle,
     hMalle,
     hClass⟩

end ClassGroups

/-!
## Internal Reductions and Threshold Obstructions in `SerreUniformityQuestion`

`SerreUniformityQuestion.Statement` is the conjunction of 4 statements:
1. `LargeImageAbove (2 ^ 2 ^ 2 ^ 20)`
2. `StrongUniformity`
3. `SerreUniformity`
4. `SerreUniformityRatAbove (2 ^ 2 ^ 161)`

We prove:
- `LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → StrongUniformity` (full formal reduction).
- `LargeImageAbove c → SerreUniformityRatAbove c` (for any `c`, in particular `2 ^ 2 ^ 2 ^ 20`).
- `SerreUniformity → SerreUniformityRatAbove (2 ^ 2 ^ 505008 * 2 ^ 120)`.
- Explicit strict threshold inequalities at `F = ℚ` showing why `LargeImageAbove (2^2^2^20)` cannot
  formally imply `SerreUniformity` or `SerreUniformityRatAbove (2^2^161)` (and why `SerreUniformity`
  cannot formally imply `SerreUniformityRatAbove (2^2^161)`): their thresholds at `F = ℚ` are
  strictly smaller (`2^2^161 < 2^2^505008 * 2^120 < 2^2^1048576`).
-/

section SerreUniformity

open SerreUniformityQuestion NumberField Module WeierstrassCurve

private lemma two_pow_add_le_two_pow_succ {a b n : ℕ} (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) :
    a + b ≤ 2 ^ (n + 1) := by
  calc a + b ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ha hb
    _ = 2 ^ n * 2 := (mul_two _).symm
    _ = 2 ^ (n + 1) := (Nat.pow_succ 2 n).symm

private lemma pow_tower_mul_le {a b c d : ℕ}
    (ha : 2 ^ a + 1 ≤ 2 ^ b) (hc : c + 1 ≤ 2 ^ b) (hd : d ≤ 2 ^ c) :
    2 ^ 2 ^ 2 ^ a * d ≤ 2 ^ 2 ^ 2 ^ b := by
  calc 2 ^ 2 ^ 2 ^ a * d
      ≤ 2 ^ 2 ^ 2 ^ a * 2 ^ c := Nat.mul_le_mul_left _ hd
    _ = 2 ^ (2 ^ 2 ^ a + c) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ 2 ^ 2 ^ b := by
        refine Nat.pow_le_pow_right Nat.two_pos ?_
        have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ Nat.two_pos
        rw [← Nat.sub_add_cancel hpos]
        refine two_pow_add_le_two_pow_succ ?_ ?_
        · exact Nat.pow_le_pow_right Nat.two_pos (by omega)
        · exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))

private lemma largeImage_bound_le_strongUniformity_bound {d : ℕ} (hd : 1 ≤ d) :
    2 ^ 2 ^ 2 ^ 20 * d ^ 4 ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13) := by
  refine pow_tower_mul_le (c := 4 * d) ?_ ?_ ?_
  · have h21 : 2 ^ 21 ≤ 2 ^ (360 * d ^ 2 + 13) :=
      Nat.pow_le_pow_right Nat.two_pos (by nlinarith)
    have h20 : 2 ^ 20 + 1 ≤ 2 ^ 21 := by decide
    omega
  · have hstep : 4 * d + 1 ≤ 360 * d ^ 2 + 13 := by nlinarith
    exact hstep.trans Nat.lt_two_pow_self.le
  · calc d ^ 4 ≤ (2 ^ d) ^ 4 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
      _ = 2 ^ (d * 4) := (Nat.pow_mul 2 d 4).symm
      _ = 2 ^ (4 * d) := by rw [mul_comm]

/-- `LargeImageAbove (2 ^ 2 ^ 2 ^ 20)` formally implies `StrongUniformity`. -/
theorem strongUniformity_of_largeImageAbove
    (h : LargeImageAbove (2 ^ 2 ^ 2 ^ 20)) : StrongUniformity := by
  intro F _ _ W p hΔ hNoCM hp hpbound
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hp' : 2 ^ 2 ^ 2 ^ 20 * finrank ℚ F ^ 4 < p :=
    lt_of_le_of_lt (largeImage_bound_le_strongUniformity_bound hd) hpbound
  obtain ⟨hSL, hFull⟩ := h F W hNoCM p hp hp'
  by_cases hdiv : (p : ℤ) ∣ discr F
  · obtain ⟨e, hinj, hsurj, hact⟩ := hSL
    refine ⟨e, ⟨hinj, hsurj⟩, fun g hg => ?_⟩
    have hdet : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := hg.resolve_right (not_not.mpr hdiv)
    exact hact ⟨g.1, hdet⟩
  · obtain ⟨e, hinj, hsurj, hact⟩ := hFull hdiv
    exact ⟨e, ⟨hinj, hsurj⟩, fun g _ => hact g⟩

private lemma not_dvd_one_of_prime {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro hdvd
  have h1 : p ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
  exact hp.ne_one (Nat.dvd_one.mp h1)

/-- For any threshold `c`, `LargeImageAbove c` formally implies `SerreUniformityRatAbove c`. -/
theorem serreUniformityRatAbove_of_largeImageAbove {c : ℕ}
    (h : LargeImageAbove c) : SerreUniformityRatAbove c := by
  intro W p hΔ hNoCM hp hpc
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have hfin : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hdiscr : discr ℚ = 1 := NumberField.discr_rat
  have hndiv : ¬ (p : ℤ) ∣ discr ℚ := by
    rw [hdiscr]
    exact not_dvd_one_of_prime hp
  have hp' : c * finrank ℚ ℚ ^ 4 < p := by
    rw [hfin, one_pow, mul_one]
    exact hpc
  obtain ⟨_, hFull⟩ := h ℚ W hNoCM p hp hp'
  obtain ⟨e, hinj, hsurj, hact⟩ := hFull hndiv
  exact ⟨e, ⟨hinj, hsurj⟩, hact⟩

/-- `SerreUniformity` formally implies `SerreUniformityRatAbove` above its `F = ℚ` threshold. -/
theorem serreUniformityRatAbove_of_serreUniformity
    (h : SerreUniformity) : SerreUniformityRatAbove (2 ^ 2 ^ 505008 * 2 ^ 120) := by
  intro W p hΔ hNoCM hp hpc
  have hfin : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hdiscr : discr ℚ = 1 := NumberField.discr_rat
  have hndiv : ¬ (p : ℤ) ∣ discr ℚ := by
    rw [hdiscr]
    exact not_dvd_one_of_prime hp
  have h505008 : 252500 * 2 ^ finrank ℚ ℚ + 8 = 505008 := by rw [hfin]; decide
  have hlog : 2 + Nat.log 2 (discr ℚ).natAbs = 2 := by rw [hdiscr]; decide
  have hp' : 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ ℚ + 8) * (2 + Nat.log 2 (discr ℚ).natAbs) ^ 120 < p := by
    rw [h505008, hlog]
    exact hpc
  exact h ℚ W p hΔ hNoCM hp hp' hndiv

private lemma pow_tower_mid_lt {a b c : ℕ} (ha : a ≤ 2 ^ b) (hb : b + 1 < c) :
    2 ^ 2 ^ b * 2 ^ a < 2 ^ 2 ^ c := by
  rw [← pow_add]
  refine pow_lt_pow_right₀ Nat.one_lt_two ?_
  calc 2 ^ b + a ≤ 2 ^ (b + 1) := two_pow_add_le_two_pow_succ le_rfl ha
    _ < 2 ^ c := pow_lt_pow_right₀ Nat.one_lt_two hb

private lemma serre_rat_threshold_aux {a b c d e k : ℕ}
    (hab : a < b) (hck : c ≤ 2 ^ k) (hkb : k ≤ b) (hbd : b + 1 < 2 ^ d) (hde : d < e) :
    2 ^ 2 ^ a < 2 ^ 2 ^ b * 2 ^ c ∧
    2 ^ 2 ^ b * 2 ^ c < 2 ^ 2 ^ 2 ^ d * 1 ^ 4 ∧
    2 ^ 2 ^ 2 ^ d * 1 ^ 4 < 2 ^ 2 ^ 2 ^ e := by
  have h14 : (1 : ℕ) ^ 4 = 1 := by decide
  rw [h14, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 2 ^ 2 ^ a < 2 ^ 2 ^ b :=
      pow_lt_pow_right₀ Nat.one_lt_two (pow_lt_pow_right₀ Nat.one_lt_two hab)
    have h2 : 1 ≤ 2 ^ c := one_le_pow₀ (by decide)
    exact lt_of_lt_of_le h1 (le_mul_of_one_le_right (Nat.zero_le _) h2)
  · exact pow_tower_mid_lt (hck.trans (pow_le_pow_right₀ (by decide) hkb)) hbd
  · exact pow_lt_pow_right₀ Nat.one_lt_two
      (pow_lt_pow_right₀ Nat.one_lt_two
        (pow_lt_pow_right₀ Nat.one_lt_two hde))

/-- Formal verification of the strict threshold ordering at `F = ℚ` documenting why
`LargeImageAbove (2^2^2^20)` does not formally imply `SerreUniformity` or
`SerreUniformityRatAbove (2^2^161)`, and why `SerreUniformity` does not formally imply
`SerreUniformityRatAbove (2^2^161)`. -/
theorem serre_rat_threshold_obstructions :
    2 ^ 2 ^ 161 < 2 ^ 2 ^ (252500 * 2 ^ 1 + 8) * (2 + Nat.log 2 (1 : ℕ)) ^ 120 ∧
    2 ^ 2 ^ (252500 * 2 ^ 1 + 8) * (2 + Nat.log 2 (1 : ℕ)) ^ 120 < 2 ^ 2 ^ 2 ^ 20 * 1 ^ 4 ∧
    2 ^ 2 ^ 2 ^ 20 * 1 ^ 4 < 2 ^ 2 ^ 2 ^ (360 * 1 ^ 2 + 13) := by
  have h505008 : 252500 * 2 ^ 1 + 8 = 505008 := by decide
  have hlog : 2 + Nat.log 2 (1 : ℕ) = 2 := by decide
  have h373 : 360 * 1 ^ 2 + 13 = 373 := by decide
  rw [h505008, hlog, h373]
  exact serre_rat_threshold_aux (a := 161) (b := 505008) (c := 120) (d := 20) (e := 373) (k := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end SerreUniformity

end Reductions.Analytic

import Mathlib
import StatementsOnly.EffectiveMordell
import StatementsOnly.EffectiveMordellSharp
import StatementsOnly.MordellPlaneCurves
import StatementsOnly.UniformMordellCount
import StatementsOnly.UniformMordellCountSharp

/-!
# Conditional Reductions among the Mordell & Uniform Mordell Statements

This module proves zero-`sorry`, zero-custom-axiom reductions among the Mordell curve files:

1. `mordellPlaneCurves_of_effectiveMordell`:
   `EffectiveMordell.Statement → MordellPlaneCurves.Statement`
   (full `Statement → Statement` reduction).
2. `effectiveMordellPlane_of_mordellPlaneCurves`:
   `MordellPlaneCurves.Statement → EffectiveMordell.Arithmetic.CurveHeights.Plane`
   (exact converse of the height-bound conjunct).
3. `effectiveMordellJoint_of_effectiveMordell`:
   `EffectiveMordell.Statement → EffectiveMordell.JointStatement`.
4. `uniformMordellCount_of_uniformMordellCountSharp`:
   `UniformMordellCountSharp.Statement → UniformMordellCount.Statement`
   (full `Statement → Statement` reduction).
5. `mordellPlaneCurves_largeDegree_of_effectiveMordellSharp`:
   Shows that for number fields of degree `2 ^ 420 ≤ finrank ℚ K`,
   `EffectiveMordellSharp.Statement` implies the `MordellPlaneCurves` bound (documenting
   why small degrees `d < 2 ^ 420` are blocked by `δ ^ (2 ^ 420) > (15 * δ * d) ^ (2 * 10 ^ 9 * d)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reductions.Curves

open NumberField Height Real Module

section PlaneMordell

private lemma hasLargeHeight_em_of_mpc
    {G : MvPolynomial (Fin 2) MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers}
    (hG : MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight G) :
    EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight G := hG

private lemma hasLargeHeight_mpc_of_em
    {G : MvPolynomial (Fin 2) EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers}
    (hG : EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight G) :
    MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight G := hG

private lemma hasLargeHeight_ems_of_mpc
    {G : MvPolynomial (Fin 2) MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers}
    (hG : MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight G) :
    EffectiveMordellSharp.Arithmetic.PlaneModel.HasLargeHeight G := hG

/-- `EffectiveMordell.Statement` directly implies `MordellPlaneCurves.Statement`
(full `Statement → Statement` reduction). -/
theorem mordellPlaneCurves_of_effectiveMordell
    (h : EffectiveMordell.Statement) :
    MordellPlaneCurves.Statement := by
  intro δ K _ _ i G η hδ hG hη x y hxy
  have hplane := h.1 (Module.finrank ℚ K) δ K i G η rfl hδ (hasLargeHeight_em_of_mpc hG) hη ![x, y] hxy
  exact max_le (hplane 0) (hplane 1)

/-- Conversely, `MordellPlaneCurves.Statement` is equivalent to the first conjunct
`EffectiveMordell.Arithmetic.CurveHeights.Plane` of `EffectiveMordell.Statement`. -/
theorem effectiveMordellPlane_of_mordellPlaneCurves
    (h : MordellPlaneCurves.Statement) :
    EffectiveMordell.Arithmetic.CurveHeights.Plane := by
  intro d δ K _ _ i G H hd hδ hG hH P hP j
  subst hd
  have hPeq : ![P 0, P 1] = P := by
    ext k
    fin_cases k <;> rfl
  have hmax := h δ K i G H hδ (hasLargeHeight_mpc_of_em hG) hH (P 0) (P 1) (by rwa [hPeq])
  fin_cases j
  · exact (le_max_left _ _).trans hmax
  · exact (le_max_right _ _).trans hmax

/-- `EffectiveMordell.Statement` implies `EffectiveMordell.JointStatement` by rewriting
`HasModel` to `HasLargeHeight` via `PlaneGenus`. -/
theorem effectiveMordellJoint_of_effectiveMordell
    (h : EffectiveMordell.Statement) :
    EffectiveMordell.JointStatement := by
  intro d δ K _ _ i G H hd hδ hmod hH P hP j
  have hlarge : EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight (MvPolynomial.map i G) :=
    (h.2 (MvPolynomial.map i G)).mpr hmod
  exact h.1 d δ K i G H hd hδ hlarge hH P hP j

private lemma one_le_totalDegree_of_irreducible_map
    {K : Type} [Field K] (i : K →+* EffectiveMordellSharp.Arithmetic.PlaneModel.AlgebraicNumbers)
    {G : MvPolynomial (Fin 2) K}
    (hirr : Irreducible (MvPolynomial.map i G)) :
    1 ≤ G.totalDegree := by
  by_contra hlt
  have hdeg0 : G.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
  have hmap0 : MvPolynomial.map i G = MvPolynomial.C (i (G.coeff 0)) := by
    conv_lhs => rw [hdeg0]
    exact MvPolynomial.map_C i (G.coeff 0)
  set a := i (G.coeff 0)
  by_cases ha : a = 0
  · rw [ha, map_zero] at hmap0
    exact hirr.ne_zero hmap0
  · have hunit : IsUnit (MvPolynomial.C a :
        MvPolynomial (Fin 2) EffectiveMordellSharp.Arithmetic.PlaneModel.AlgebraicNumbers) :=
      (isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C
    rw [← hmap0] at hunit
    exact hirr.not_isUnit hunit

/-- For number fields of degree `d ≥ 2 ^ 420`, `EffectiveMordellSharp.Statement` implies
the `MordellPlaneCurves` height inequality. (For small degrees such as `d = 1`, the exponent
`2 ^ 420` in `EffectiveMordellSharp.AllDegrees.Mordell` strictly exceeds `2 * 10 ^ 9 * d`,
blocking an unconditional reduction for all `d`.) -/
theorem mordellPlaneCurves_largeDegree_of_effectiveMordellSharp
    (h : EffectiveMordellSharp.Statement)
    (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (hd : 2 ^ 420 ≤ Module.finrank ℚ K)
    (i : K →+* MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (η : ℝ) (hδ : G.totalDegree ≤ δ)
    (hG : MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight (MvPolynomial.map i G))
    (hη : ∀ m, MordellPlaneCurves.AbcStatement.absoluteLogHeight (G.coeff m) ≤ η)
    (x y : K) (hxy : MvPolynomial.eval ![x, y] G = 0) :
    max (MordellPlaneCurves.AbcStatement.absoluteLogHeight x)
        (MordellPlaneCurves.AbcStatement.absoluteLogHeight y) ≤
      (15 * δ * Module.finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * Module.finrank ℚ K) *
        (1 + η + Real.log |(NumberField.discr K : ℝ)|) +
      (15 * δ * Module.finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * Module.finrank ℚ K) := by
  have hmord := h.2.1 δ K i G η hδ (hasLargeHeight_ems_of_mpc hG) hη ![x, y] hxy
  set d : ℕ := Module.finrank ℚ K
  have hd1 : 1 ≤ d := Module.finrank_pos
  have hδ1 : 1 ≤ δ := (one_le_totalDegree_of_irreducible_map i hG.1).trans hδ
  have hδ_pos : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ1
  have hd_pos : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hbase_le : (δ : ℝ) ≤ (15 * δ * d : ℝ) := by
    have h15 : (1 : ℝ) ≤ 15 * (d : ℝ) := by linarith
    calc (δ : ℝ) = (δ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (δ : ℝ) * (15 * (d : ℝ)) := mul_le_mul_of_nonneg_left h15 (by positivity)
      _ = (15 * δ * d : ℝ) := by ring
  have hd_le_base : (d : ℝ) ≤ (15 * δ * d : ℝ) := by
    have h15 : (1 : ℝ) ≤ 15 * (δ : ℝ) := by linarith
    calc (d : ℝ) = 1 * (d : ℝ) := (one_mul _).symm
      _ ≤ (15 * (δ : ℝ)) * (d : ℝ) := mul_le_mul_of_nonneg_right h15 (by positivity)
      _ = (15 * δ * d : ℝ) := by ring
  have hbase1 : (1 : ℝ) ≤ (15 * δ * d : ℝ) := hδ_pos.trans hbase_le
  have hdiscr_nonneg : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast h1
  have hη_nonneg : 0 ≤ η := by
    have h0 := hη 0
    have hlog0 : 0 ≤ Height.logHeight₁ (G.coeff 0) :=
      Real.log_nonneg (Height.one_le_mulHeight₁ (G.coeff 0))
    have habs0 : 0 ≤ MordellPlaneCurves.AbcStatement.absoluteLogHeight (G.coeff 0) :=
      div_nonneg hlog0 (Nat.cast_nonneg _)
    exact habs0.trans h0
  have hbound : ∀ z : ℝ,
      z ≤ (δ : ℝ) ^ (2 ^ 420) * (η + EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm K) →
      z ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + η + Real.log |(NumberField.discr K : ℝ)|) +
          (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d) := by
    intro z hz
    refine hz.trans ?_
    unfold EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm
    have h55_420 : (2 ^ 55 : ℕ) ≤ 2 ^ 420 := Nat.pow_le_pow_right (by decide) (by decide)
    generalize hE₁ : (2 ^ 420 : ℕ) = E₁
    generalize hE₂ : (2 ^ 55 : ℕ) = E₂
    have hE₁_le : E₁ ≤ d := hE₁ ▸ hd
    have hE₂_le : E₂ ≤ E₁ := by rwa [← hE₁, ← hE₂]
    clear hd hE₁ hE₂ hmord h55_420
    have hsplit :
        (δ : ℝ) ^ E₁ * (η + (Real.log |(NumberField.discr K : ℝ)| / d + (1 + Real.log d) ^ E₂)) =
          (δ : ℝ) ^ E₁ * (η + Real.log |(NumberField.discr K : ℝ)| / d) +
            (δ : ℝ) ^ E₁ * (1 + Real.log d) ^ E₂ := by
      rw [← add_assoc, mul_add]
    rw [hsplit]
    apply add_le_add
    · have hcoeff : (δ : ℝ) ^ E₁ ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) := by
        calc
          (δ : ℝ) ^ E₁ ≤ (15 * δ * d : ℝ) ^ E₁ :=
            pow_le_pow_left₀ (by positivity) hbase_le _
          _ ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) :=
            pow_le_pow_right₀ hbase1 (hE₁_le.trans (Nat.le_mul_of_pos_left d (by norm_num)))
      have hdiv : Real.log |(NumberField.discr K : ℝ)| / (d : ℝ) ≤
          Real.log |(NumberField.discr K : ℝ)| :=
        div_le_self hdiscr_nonneg hd_pos
      have hfac : η + Real.log |(NumberField.discr K : ℝ)| / (d : ℝ) ≤
          1 + η + Real.log |(NumberField.discr K : ℝ)| := by linarith
      exact mul_le_mul hcoeff hfac (add_nonneg hη_nonneg (div_nonneg hdiscr_nonneg (by positivity)))
        (by positivity)
    · have hlog_le : 1 + Real.log (d : ℝ) ≤ (d : ℝ) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) by positivity)
        linarith
      have hlog_nonneg : 0 ≤ 1 + Real.log (d : ℝ) := by
        have := Real.log_nonneg hd_pos
        linarith
      have hterm1 : (δ : ℝ) ^ E₁ ≤ (15 * δ * d : ℝ) ^ E₁ :=
        pow_le_pow_left₀ (by positivity) hbase_le _
      have hterm2 : (1 + Real.log (d : ℝ)) ^ E₂ ≤ (15 * δ * d : ℝ) ^ E₂ :=
        pow_le_pow_left₀ hlog_nonneg (hlog_le.trans hd_le_base) _
      calc
        (δ : ℝ) ^ E₁ * (1 + Real.log (d : ℝ)) ^ E₂
            ≤ (15 * δ * d : ℝ) ^ E₁ * (15 * δ * d : ℝ) ^ E₂ :=
          mul_le_mul hterm1 hterm2 (by positivity) (by positivity)
        _ = (15 * δ * d : ℝ) ^ (E₁ + E₂) := (pow_add _ _ _).symm
        _ ≤ (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d) := by
          apply pow_le_pow_right₀ hbase1
          have hsum : E₁ + E₂ ≤ 2 * d := by omega
          exact hsum.trans (Nat.mul_le_mul_right d (by norm_num))
  exact max_le (hbound _ (hmord 0)) (hbound _ (hmord 1))

end PlaneMordell

section UniformMordell

private lemma iterate_mono {f : ℕ → ℕ} (hf : Monotone f) : ∀ k, Monotone (f^[k])
  | 0 => monotone_id
  | k + 1 => by
    intro a b hab
    simp only [Function.iterate_succ_apply']
    exact hf (iterate_mono hf k hab)

private lemma id_le_iterate {f : ℕ → ℕ} (hle : ∀ x, x ≤ f x) : ∀ k x, x ≤ f^[k] x
  | 0, _ => le_rfl
  | k + 1, x => by
    simp only [Function.iterate_succ_apply']
    exact (id_le_iterate hle k x).trans (hle _)

private lemma iterate_le_iterate_of_le {f : ℕ → ℕ} (hle : ∀ x, x ≤ f x) {m n : ℕ}
    (hmn : m ≤ n) (x : ℕ) : f^[m] x ≤ f^[n] x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, Function.iterate_add_apply]
  exact id_le_iterate hle k (f^[m] x)

private lemma self_le_jump {f : ℕ → ℕ} (hpos : ∀ x, 1 ≤ f x) (hle : ∀ x, x ≤ f x) (x : ℕ) :
    f x ≤ UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump f x := by
  unfold UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump
  have h1 : 1 ≤ f^[99] x := by
    have h99 : f^[1] x ≤ f^[99] x := iterate_le_iterate_of_le hle (by omega) x
    exact (hpos x).trans (by simpa using h99)
  simpa using iterate_le_iterate_of_le hle h1 x

private lemma jump_mono {f : ℕ → ℕ} (hf : Monotone f) (hle : ∀ x, x ≤ f x) :
    Monotone (UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump f) := by
  intro a b hab
  unfold UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump
  have hidx : f^[99] a ≤ f^[99] b := iterate_mono hf 99 hab
  exact (iterate_mono hf (f^[99] a) hab).trans (iterate_le_iterate_of_le hle hidx b)

private lemma le_iterate_jump (f : ℕ → ℕ) (hf : Monotone f) (hpos : ∀ x, 1 ≤ f x)
    (hle : ∀ x, x ≤ f x) :
    ∀ k, (∀ x, f x ≤ UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[k] f x) ∧
         Monotone (UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[k] f) ∧
         (∀ x, 1 ≤ UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[k] f x) ∧
         (∀ x, x ≤ UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[k] f x)
  | 0 => ⟨fun _ => le_rfl, hf, hpos, hle⟩
  | k + 1 => by
    obtain ⟨hfk, hmk, hpk, hlk⟩ := le_iterate_jump f hf hpos hle k
    set g := UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump^[k] f
    have hg_le : ∀ x, g x ≤ UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump g x :=
      fun x => self_le_jump hpk hlk x
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      rw [Function.iterate_succ_apply']
      exact (hfk x).trans (hg_le x)
    · rw [Function.iterate_succ_apply']
      exact jump_mono hmk hlk
    · intro x
      rw [Function.iterate_succ_apply']
      exact (hpk x).trans (hg_le x)
    · intro x
      rw [Function.iterate_succ_apply']
      exact (hlk x).trans (hg_le x)

private lemma ack_eleven_le_degreeBound (b : ℕ) :
    ack 11 (b + 5) ≤ UniformMordellCount.Arithmetic.CurveBounds.degreeBound b := by
  set f : ℕ → ℕ := fun x => ack (4 * x + 21) (x + 5)
  have hf_mono : Monotone f := fun x y hxy =>
    (ack_mono_left (x + 5) (by omega)).trans (ack_mono_right (4 * y + 21) (by omega))
  have hf_le : ∀ x, x ≤ f x := fun x =>
    (Nat.le_add_right x 5).trans (Nat.le_of_lt (lt_ack_right (4 * x + 21) (x + 5)))
  have hf_pos : ∀ x, 1 ≤ f x := fun x =>
    (show 1 ≤ x + 5 by omega).trans (Nat.le_of_lt (lt_ack_right (4 * x + 21) (x + 5)))
  have h1 : ack 11 (b + 5) ≤ f b := ack_mono_left (b + 5) (by omega)
  have h2 : f b ≤ UniformMordellCount.Arithmetic.CurveBounds.degreeBound b :=
    (le_iterate_jump f hf_mono hf_pos hf_le 16).1 b
  exact h1.trans h2

/-- Full `Statement → Statement` reduction:
`UniformMordellCountSharp.Statement` implies `UniformMordellCount.Statement`. -/
theorem uniformMordellCount_of_uniformMordellCountSharp
    (h : UniformMordellCountSharp.Statement) :
    UniformMordellCount.Statement := by
  intro F _ _ C hgenus
  let C' : UniformMordellCountSharp.Arithmetic.SmoothCurve F :=
    { X := C.X
      hom := C.hom
      smooth := C.smooth
      proper := C.proper
      integral := C.integral }
  have hsharp : ENat.card C'.Point ≤ ack 11 (C'.genus + Module.finrank ℚ F + 5) :=
    h.1 F C' hgenus
  exact hsharp.trans (Nat.cast_le.mpr (ack_eleven_le_degreeBound (C.genus + Module.finrank ℚ F)))

end UniformMordell

end Reductions.Curves

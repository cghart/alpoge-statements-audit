import StatementsOnly.EffectiveFaltings
import StatementsOnly.EffectiveFaltingsCosets

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Reductions.HigherDim.Faltings

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial

/-- Convert an `EffectiveFaltings.AbelianSetting.AbelianVariety` to an
`EffectiveFaltingsCosets.AbelianSetting.AbelianVariety`. -/
def toCosetsAV {K : Type} [Field K]
    (A : EffectiveFaltings.AbelianSetting.AbelianVariety K) :
    EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

/-- Convert an `EffectiveFaltings.AbelianSetting.AbelianVariety.Charts` to an
`EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Charts`. -/
noncomputable def toCosetsCharts {K : EffectiveFaltings.AbelianSetting.Ground}
    {A : EffectiveFaltings.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : (toCosetsAV A).Charts m where
  domain := c.domain
  ratio := c.ratio
  affine := c.affine
  cover := c.cover
  ratio_self := c.ratio_self
  inf_eq := c.inf_eq
  ratio_mul := c.ratio_mul
  generate := c.generate

lemma coordinates_iff {K : EffectiveFaltings.AbelianSetting.Ground}
    {A : EffectiveFaltings.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m)
    (P : A.Point (algebraMap K EffectiveFaltings.AbelianSetting.Algebraic))
    (y : Fin m → EffectiveFaltings.AbelianSetting.Algebraic) :
    c.Coordinates P y ↔ (toCosetsCharts c).Coordinates P y := Iff.rfl

lemma isLawOn_iff {F : EffectiveFaltings.AbelianSetting.Ground}
    {A : EffectiveFaltings.AbelianSetting.AbelianVariety F} {r n : ℕ}
    (c : A.Charts (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) :
    c.IsLawOn X law ↔ (toCosetsCharts c).IsLawOn X law := Iff.rfl

lemma homogeneous_iff {L : Type} [Field L] {r : ℕ} {κ : Type}
    (ρ : κ → MvPolynomial (Fin (r + 1)) L) :
    EffectiveFaltings.Corollaries.LogCotangent.Homogeneous ρ ↔
      EffectiveFaltingsCosets.Corollaries.LogCotangent.Homogeneous ρ := Iff.rfl

lemma coeffHeight_eq {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) :
    EffectiveFaltings.Corollaries.LogCotangent.coeffHeight p =
      EffectiveFaltingsCosets.Corollaries.LogCotangent.coeffHeight p := rfl

/-- `EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith` transfers directly to
`EffectiveFaltings.AbelianSetting.OffCosetsWith`. -/
theorem offCosetsWith_of_cosets {a : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (h : EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a B) :
    EffectiveFaltings.AbelianSetting.OffCosetsWith a B := by
  intro g F _ A r c X m n σ law hσ hX hlaw hdeg hσdeg hlawdeg P z hcoord hP
  exact h g F (toCosetsAV A) r (toCosetsCharts c) X m n σ law
    ((homogeneous_iff σ).mp hσ) hX ((isLawOn_iff c X law).mp hlaw)
    hdeg hσdeg hlawdeg P z hcoord hP

/-- `EffectiveFaltingsCosets.AbelianSetting.AdditionLawsExist` transfers directly to
`EffectiveFaltings.AbelianSetting.AdditionLawsExist`. -/
theorem additionLawsExist_of_cosets
    (h : EffectiveFaltingsCosets.AbelianSetting.AdditionLawsExist) :
    EffectiveFaltings.AbelianSetting.AdditionLawsExist := by
  intro F _ A r c X hX
  exact h F (toCosetsAV A) r (toCosetsCharts c) X hX

/-- Internal strengthening: `EffectiveFaltingsCosets.CutOutInWeight` implies the
`OffCosetsWith` Ackermann bound (dropping the degree-bounded equations for the coset). -/
theorem offCosets_ackermann_of_cutOutInWeight
    (h : EffectiveFaltingsCosets.CutOutInWeight) :
    EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith
      (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5)) := by
  intro g F _ A r c X m n σ law hσ hX hlaw hdeg hσdeg hlawdeg P z hcoord hP
  rcases h g F A r c X m n σ law hσ hX hlaw hdeg hσdeg hlawdeg P z hcoord hP with
    ⟨H, hHinf, _, _, hHsub⟩ | hht
  · exact Or.inl ⟨H, hHinf, hHsub⟩
  · exact Or.inr hht

/-- `EffectiveFaltingsCosets.ExplicitWith V` alone implies the full `EffectiveFaltings.Statement`,
taking `a := jump^[5] V`. -/
theorem effectiveFaltings_of_explicitWith {V : ℕ → ℕ}
    (h : EffectiveFaltingsCosets.ExplicitWith V) :
    EffectiveFaltings.Statement := by
  rcases h with ⟨hcomp, hack, hadd, hoff, _, _⟩
  refine ⟨⟨(EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V), ?_⟩,
    additionLawsExist_of_cosets hadd⟩
  refine ⟨hcomp 5, offCosetsWith_of_cosets hoff, fun b => ?_⟩
  simpa using hack 5 b

/-- Full `Statement → Statement` reduction:
`EffectiveFaltingsCosets.Statement → EffectiveFaltings.Statement`. -/
theorem effectiveFaltings_of_effectiveFaltingsCosets
    (h : EffectiveFaltingsCosets.Statement) :
    EffectiveFaltings.Statement :=
  effectiveFaltings_of_explicitWith h.1

end Reductions.HigherDim.Faltings

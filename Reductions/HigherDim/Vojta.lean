import StatementsOnly.VojtaConjecture

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Reductions.HigherDim.Vojta

open NumberField Module TopologicalSpace
open VojtaConjecture.Arithmetic.CompleteVarieties
open VojtaConjecture.Arithmetic.TowerBounds

/-- `VojtaExplicitWith G T` implies `VojtaBothDegrees` for any functions `G : ℕ → ℕ` and
`T : ℕ → ℕ → ℕ`. -/
theorem vojtaBothDegrees_of_vojtaExplicitWith {G : ℕ → ℕ} {T : ℕ → ℕ → ℕ}
    (h : VojtaExplicitWith G T) :
    VojtaBothDegrees := by
  intro k _ _ V K D A hK hD hA ε hε
  rcases h k V K D A hK hD hA with ⟨⟨g, ⟨Δ⟩⟩, hData⟩
  rcases hData g Δ with ⟨hClosed, hEps⟩
  have hSub : ∀ e, K.support ∪ D.support ∪ A.support ⊆ Δ.exceptional e := by
    intro e x hx
    exact Or.inl hx
  constructor
  · intro r
    let B : ℕ := T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊
    let e : ℕ := max (G g) B
    let Z : Closeds V.X := ⟨Δ.exceptional e, (hClosed e).1⟩
    refine ⟨Z, ?_, hSub e, ?_⟩
    · intro htop
      exact (hClosed e).2 (congrArg (fun C : Closeds V.X => (C : Set V.X)) htop)
    · intro S lK lD lA hlK hlD hlA
      rcases hEps ε hε lK lD lA with ⟨hExN, hMod⟩
      rcases hExN hlK hlD hlA with ⟨N, hN⟩
      refine ⟨(B : ℝ) + weilTerm S ε N, ?_⟩
      intro F _ _ _ hdeg P hP
      exact (hMod N hN S F P B hP).1 r hdeg rfl
  · let B : ℕ := T g ⌊ε⁻¹⌋₊
    let e : ℕ := max (G g) B
    let Z : Closeds V.X := ⟨Δ.exceptional e, (hClosed e).1⟩
    refine ⟨Z, B, ?_, hSub e, ?_⟩
    · intro htop
      exact (hClosed e).2 (congrArg (fun C : Closeds V.X => (C : Set V.X)) htop)
    · intro S lK lD lA hlK hlD hlA
      rcases hEps ε hε lK lD lA with ⟨hExN, hMod⟩
      rcases hExN hlK hlD hlA with ⟨N, hN⟩
      refine ⟨(2 : ℝ) ^ B * ((B : ℝ) + weilTerm S ε N), ?_⟩
      intro F _ _ _ P hP
      exact (hMod N hN S F P B hP).2 rfl

/-- Within `VojtaConjecture`: the explicit tower bound `vojtaExplicit` implies the
qualitative fixed- and all-degree Vojta inequality `vojtaBothDegrees`. -/
theorem vojtaBothDegrees_of_vojtaExplicit
    (h : VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit) :
    VojtaConjecture.Arithmetic.TowerBounds.vojtaBothDegrees :=
  vojtaBothDegrees_of_vojtaExplicitWith h

/-- `VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit` alone implies the full
`VojtaConjecture.Statement`. -/
theorem vojtaStatement_of_vojtaExplicit
    (h : VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit) :
    VojtaConjecture.Statement :=
  ⟨h, vojtaBothDegrees_of_vojtaExplicit h⟩

end Reductions.HigherDim.Vojta

import Mathlib
import StatementsOnly.SzpiroConjecture
import StatementsOnly.SzpiroConjectureSharp

/-!
# Conditional Reductions between Szpiro Conjecture Statements

This module proves zero-`sorry`, zero-custom-axiom reductions for the Szpiro conjecture files:

1. `szpiroConstantComputable`:
   Unconditional proof of `SzpiroConjecture.ConstantComputable` (`Computable₂` of the explicit
   tower constant via `Primrec₂`).
2. `szpiro_of_szpiroSharp`:
   `SzpiroConjectureSharp.Statement → SzpiroConjecture.Statement`
   (full `Statement → Statement` reduction, covering `OverField`, `ConstantComputable`, and
   `OverRationals`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reductions.Curves

open NumberField IsDedekindDomain Real Module

section SzpiroComputable

private lemma primrec₂_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired.mp (Primrec.nat_iff.mpr Nat.Primrec.pow)

private lemma primrec₂_tower : Primrec₂ SzpiroConjecture.AbcStatement.tower := by
  have hrec : Primrec₂ (fun (x h : ℕ) =>
      Nat.rec (motive := fun _ => ℕ) x (fun _ ih => 2 ^ ih) h) :=
    Primrec.nat_rec (f := fun x : ℕ => x) (g := fun (_ : ℕ) (p : ℕ × ℕ) => 2 ^ p.2)
      Primrec.id (primrec₂_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  refine hrec.swap.of_eq fun h x => ?_
  dsimp only [Function.swap]
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [SzpiroConjecture.AbcStatement.tower, ih]

/-- Unconditional proof of `SzpiroConjecture.ConstantComputable`:
the explicit tower constant in `SzpiroConjecture` is primitive recursive, hence computable. -/
theorem szpiroConstantComputable : SzpiroConjecture.ConstantComputable := by
  have hprim : Primrec₂
      (SzpiroConjecture.Corollaries.szpiroFieldSharpConst
        SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant) := by
    have h1 : Primrec₂ (fun d _ : ℕ => 100 * (d + 1)) :=
      Primrec.nat_mul.comp (Primrec.const 100) (Primrec.succ.comp Primrec.fst)
    have h2 : Primrec₂ (fun d m : ℕ => d + (36 * m + 40)) :=
      Primrec.nat_add.comp Primrec.fst
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 36) Primrec.snd)
          (Primrec.const 40))
    have ht : Primrec₂ (fun d m : ℕ =>
        SzpiroConjecture.AbcStatement.tower (100 * (d + 1)) (d + (36 * m + 40))) :=
      primrec₂_tower.comp₂ h1 h2
    exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 7) ht)
      (Primrec.const 72)
  exact hprim.to_comp

end SzpiroComputable

section SzpiroSharpToSzpiro

private lemma tower_le_tower_of_le (x : ℕ) {h₁ h₂ : ℕ} (h : h₁ ≤ h₂) :
    SzpiroConjecture.AbcStatement.tower h₁ x ≤ SzpiroConjecture.AbcStatement.tower h₂ x := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact ih.trans (Nat.le_of_lt Nat.lt_two_pow_self)

private lemma three_mul_le_two_pow : ∀ x : ℕ, 4 ≤ x → 3 * x ≤ 2 ^ x
  | 0, h => by omega
  | n + 1, h => by
    rcases eq_or_lt_of_le h with h4 | hlt
    · rw [← h4]; norm_num
    · have hn : 4 ≤ n := Nat.le_of_lt_succ hlt
      have ih : 3 * n ≤ 2 ^ n := three_mul_le_two_pow n hn
      calc
        3 * (n + 1) = 3 * n + 3 := by ring
        _ ≤ 3 * n + 3 * n := by omega
        _ = 2 * (3 * n) := by ring
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by ring

private lemma sharpConst_le_weakConst (d m : ℕ) :
    7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 ≤
      SzpiroConjecture.Corollaries.szpiroFieldSharpConst
        SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant d m := by
  unfold SzpiroConjecture.Corollaries.szpiroFieldSharpConst
    SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant
    SzpiroConjecture.Corollaries.szpiroIndex
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  set x : ℕ := d + (36 * m + 40)
  have hx40 : 40 ≤ x := by omega
  have hd3 : d + 3 ≤ x := by omega
  have hm42 : 36 * m + 42 ≤ 2 * x := by omega
  have hfact : (d + 3).factorial ≤ x ^ x := by
    calc
      (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow (d + 3)
      _ ≤ x ^ (d + 3) := Nat.pow_le_pow_left hd3 _
      _ ≤ x ^ x := Nat.pow_le_pow_right (by omega) hd3
  have hxpow : x ^ x ≤ 2 ^ (x * x) := by
    calc
      x ^ x ≤ (2 ^ x) ^ x := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) x
      _ = 2 ^ (x * x) := (Nat.pow_mul 2 x x).symm
  have hterm1 : (d + 3).factorial ^ 160 ≤ 2 ^ (160 * (x * x)) := by
    calc
      (d + 3).factorial ^ 160 ≤ (2 ^ (x * x)) ^ 160 := Nat.pow_le_pow_left (hfact.trans hxpow) 160
      _ = 2 ^ (x * x * 160) := (Nat.pow_mul 2 (x * x) 160).symm
      _ = 2 ^ (160 * (x * x)) := by rw [Nat.mul_comm (x * x) 160]
  have h2x_le : 2 * x ≤ 2 ^ x := (by omega : 2 * x ≤ 3 * x).trans (three_mul_le_two_pow x (by omega))
  have hterm2 : (36 * m + 42) ^ 2 ≤ 2 ^ (2 * x) := by
    calc
      (36 * m + 42) ^ 2 ≤ (2 * x) ^ 2 := Nat.pow_le_pow_left hm42 2
      _ ≤ (2 ^ x) ^ 2 := Nat.pow_le_pow_left h2x_le 2
      _ = 2 ^ (x * 2) := (Nat.pow_mul 2 x 2).symm
      _ = 2 ^ (2 * x) := by rw [Nat.mul_comm x 2]
  have hprod : (d + 3).factorial ^ 160 * (36 * m + 42) ^ 2 ≤ 2 ^ (160 * (x * x) + 2 * x) := by
    calc
      (d + 3).factorial ^ 160 * (36 * m + 42) ^ 2
          ≤ 2 ^ (160 * (x * x)) * 2 ^ (2 * x) := Nat.mul_le_mul hterm1 hterm2
      _ = 2 ^ (160 * (x * x) + 2 * x) := (Nat.pow_add 2 _ _).symm
  have hexp_le : 160 * (x * x) + 2 * x ≤ 2 ^ (2 ^ x) := by
    have h162 : 160 * (x * x) + 2 * x ≤ 2 ^ 8 * (x * x) := by nlinarith
    have hxx : x * x ≤ 2 ^ (2 * x) := by
      calc
        x * x ≤ 2 ^ x * 2 ^ x := Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
          (Nat.le_of_lt Nat.lt_two_pow_self)
        _ = 2 ^ (x + x) := (Nat.pow_add 2 x x).symm
        _ = 2 ^ (2 * x) := by rw [two_mul]
    have h8 : 2 ^ 8 * (x * x) ≤ 2 ^ (3 * x) := by
      calc
        2 ^ 8 * (x * x) ≤ 2 ^ 8 * 2 ^ (2 * x) := Nat.mul_le_mul_left _ hxx
        _ = 2 ^ (8 + 2 * x) := (Nat.pow_add 2 8 (2 * x)).symm
        _ ≤ 2 ^ (3 * x) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (h162.trans h8).trans (Nat.pow_le_pow_right (by norm_num) (three_mul_le_two_pow x (by omega)))
  have htower5 :
      2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) ≤
        SzpiroConjecture.AbcStatement.tower 5 x := by
    change 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) ≤ 2 ^ 2 ^ 2 ^ 2 ^ 2 ^ x
    exact Nat.pow_le_pow_right (by norm_num)
      (Nat.pow_le_pow_right (by norm_num)
        (hprod.trans (Nat.pow_le_pow_right (by norm_num) hexp_le)))
  exact htower5.trans (tower_le_tower_of_le x (by omega))

private def kodairaToSharp :
    SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol →
      SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol
  | .typeI n => .typeI n
  | .typeII => .typeII
  | .typeIII => .typeIII
  | .typeIV => .typeIV
  | .typeIStar n => .typeIStar n
  | .typeIVStar => .typeIVStar
  | .typeIIIStar => .typeIIIStar
  | .typeIIStar => .typeIIStar

private def kodairaFromSharp :
    SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol →
      SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol
  | .typeI n => .typeI n
  | .typeII => .typeII
  | .typeIII => .typeIII
  | .typeIV => .typeIV
  | .typeIStar n => .typeIStar n
  | .typeIVStar => .typeIVStar
  | .typeIIIStar => .typeIIIStar
  | .typeIIStar => .typeIIStar

private lemma kodairaToSharp_componentCount
    (κ : SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol) :
    (kodairaToSharp κ).componentCount = κ.componentCount := by
  cases κ <;> rfl

private lemma kodairaFromSharp_componentCount
    (κ : SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol) :
    (kodairaFromSharp κ).componentCount = κ.componentCount := by
  cases κ <;> rfl

private lemma kodairaToSharp_isTateForm {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (κ : SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol) :
    SzpiroConjectureSharp.Corollaries.ConductorCount.IsTateForm W (kodairaToSharp κ) ↔
      SzpiroConjecture.Corollaries.ConductorCount.IsTateForm W κ := by
  cases κ with
  | typeI n => rfl
  | typeII => rfl
  | typeIII => rfl
  | typeIV => rfl
  | typeIStar n => cases n <;> rfl
  | typeIVStar => rfl
  | typeIIIStar => rfl
  | typeIIStar => rfl

private lemma kodairaFromSharp_isTateForm {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p])
    (κ : SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol) :
    SzpiroConjecture.Corollaries.ConductorCount.IsTateForm W (kodairaFromSharp κ) ↔
      SzpiroConjectureSharp.Corollaries.ConductorCount.IsTateForm W κ := by
  cases κ with
  | typeI n => rfl
  | typeII => rfl
  | typeIII => rfl
  | typeIV => rfl
  | typeIStar n => cases n <;> rfl
  | typeIVStar => rfl
  | typeIIIStar => rfl
  | typeIIStar => rfl

private lemma oggValues_eq_sharp {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]) :
    SzpiroConjecture.Corollaries.ConductorCount.oggValues E =
      SzpiroConjectureSharp.Corollaries.ConductorCount.oggValues E := by
  ext f
  constructor
  · rintro ⟨W, κ, hmod, htate, heq⟩
    exact ⟨W, kodairaToSharp κ, hmod, (kodairaToSharp_isTateForm W κ).mpr htate,
      by rwa [kodairaToSharp_componentCount]⟩
  · rintro ⟨W, κ, hmod, htate, heq⟩
    exact ⟨W, kodairaFromSharp κ, hmod, (kodairaFromSharp_isTateForm W κ).mpr htate,
      by rwa [kodairaFromSharp_componentCount]⟩

private lemma conductor_eq_sharp (E : WeierstrassCurve ℚ) :
    SzpiroConjecture.Corollaries.ConductorCount.conductor E =
      SzpiroConjectureSharp.Corollaries.ConductorCount.conductor E := by
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductor
    SzpiroConjectureSharp.Corollaries.ConductorCount.conductor
    SzpiroConjecture.Corollaries.ConductorCount.conductorExponent
    SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent
  congr 1
  ext p
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [oggValues_eq_sharp]

/-- `SzpiroConjectureSharp.OverField` implies `SzpiroConjecture.OverField`. -/
theorem szpiroOverField_of_szpiroSharpOverField
    (h : SzpiroConjectureSharp.OverField) :
    SzpiroConjecture.OverField := by
  have hsz := (h _ rfl).1
  intro d m F _ _ hd W hΔ
  have h1 := hsz d m F hd W hΔ
  refine h1.trans ?_
  have hle : ((7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 : ℕ) : ℝ) ≤
      ((SzpiroConjecture.Corollaries.szpiroFieldSharpConst
          SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant d m : ℕ) : ℝ) := by
    exact_mod_cast sharpConst_le_weakConst d m
  exact add_le_add_right hle _

/-- `SzpiroConjectureSharp.OverRationals` implies `SzpiroConjecture.OverRationals`. -/
theorem szpiroOverRationals_of_szpiroSharpOverRationals
    (h : SzpiroConjectureSharp.OverRationals) :
    SzpiroConjecture.OverRationals := by
  intro n W hΔ hW B hB
  have hB' : B = SzpiroConjectureSharp.Corollaries.sizeRoot
      (1 / ((n + 5 : ℕ) + 1))
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (SzpiroConjectureSharp.Corollaries.ConductorCount.conductor (W.baseChange ℚ)) := by
    rw [← conductor_eq_sharp]
    exact hB
  exact (h n W hΔ hW B hB').1

/-- Full `Statement → Statement` reduction:
`SzpiroConjectureSharp.Statement` implies `SzpiroConjecture.Statement`. -/
theorem szpiro_of_szpiroSharp
    (h : SzpiroConjectureSharp.Statement) :
    SzpiroConjecture.Statement :=
  ⟨szpiroOverField_of_szpiroSharpOverField h.1,
   szpiroConstantComputable,
   szpiroOverRationals_of_szpiroSharpOverRationals h.2⟩

end SzpiroSharpToSzpiro

end Reductions.Curves

import StatementsOnly.TorsionConjecture
import StatementsOnly.HeightConjecture
import StatementsOnly.LangSilvermanConjecture
import StatementsOnly.EffectiveFaltings
import StatementsOnly.EffectiveFaltingsCosets
import StatementsOnly.ZilberPinkConjecture
import StatementsOnly.ZilberPinkHeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Red-Team Audit Verification — Shard E (Abelian Varieties & Shimura Varieties)

Zero-`sorry`, zero-custom-axiom non-vacuity witnesses, edge-case checks, and
textbook-equivalence bridges for all 7 Shard E files:
1. `StatementsOnly.TorsionConjecture`
2. `StatementsOnly.HeightConjecture`
3. `StatementsOnly.LangSilvermanConjecture`
4. `StatementsOnly.EffectiveFaltings`
5. `StatementsOnly.EffectiveFaltingsCosets`
6. `StatementsOnly.ZilberPinkConjecture`
7. `StatementsOnly.ZilberPinkHeights`
-/

namespace Audit.ShardE

open Matrix Complex MvPolynomial

/-! ## 1. `TorsionConjecture` -/

section TorsionConjectureAudit

open CategoryTheory AlgebraicGeometry MonObj
open TorsionConjecture TorsionConjecture.AbelianSetting TorsionConjecture.TorsionPoints

/-- Every root of unity in `ℚ̄` satisfies `TorsionPoints.IsCM`, certifying the
first conjunct of `CMFieldProperties` directly from Mathlib. -/
theorem roots_of_unity_isCM (ζ : Algebraic) (hζ : IsOfFinOrder ζ) : IsCM ζ := by
  refine ⟨ζ⁻¹, fun e => ?_⟩
  rcases isOfFinOrder_iff_pow_eq_one.mp hζ with ⟨n, hn, hpow⟩
  have he : e ζ ^ n = 1 := by
    rw [← map_pow, hpow, map_one]
  have hnorm : ‖e ζ‖ = 1 := by
    have h1 : ‖e ζ‖ ^ n = 1 := by
      rw [← norm_pow, he, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (pow_lt_one₀ (norm_nonneg _) hlt hn.ne') h1
    · exact ne_of_gt (one_lt_pow₀ hgt hn.ne') h1
  have hmul : starRingEnd ℂ (e ζ) * e ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  rw [map_inv₀]
  exact (eq_inv_of_mul_eq_one_left hmul).symm

/-- `TorsionPoints.bound g d` is polynomial in `d = [K : ℚ]` for fixed `g`. -/
theorem torsion_bound_poly_in_d (g : ℕ) :
    ∃ C k : ℕ, ∀ d : ℕ, bound g d = (C * d) ^ k :=
  ⟨ack 6 (g + 9), ack 6 (g + 9), fun _ => rfl⟩

/-- Textbook-equivalence bridge: `TorsionConjecture.Statement` implies the
uniform rational torsion conjecture over number fields `K ⊆ ℚ̄`. -/
theorem torsion_statement_implies_uniform_rational_torsion
    (h : TorsionConjecture.Statement) :
    ∀ (g d : ℕ) (K : Ground) [NumberField K] (A : AbelianVariety K),
      Module.finrank ℚ K ≤ d → A.dimension ≤ g →
      {P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ bound g d :=
  fun g d K _ A hd hg => (h.1 g d K A hd hg).2

end TorsionConjectureAudit

/-! ## 2. `HeightConjecture` -/

section HeightConjectureAudit

open HeightConjecture.Arithmetic.AbelianHeights

/-- Concrete non-vacuity witness for `TopFormModel` at `g = 0` over `ℚ`:
`archSqNorm` equals `1` for every embedding `ℚ →+* ℂ`, hence `m.Regular`. -/
noncomputable def heightTopFormModelQ0 : TopFormModel ℚ ℚ 0 where
  ring := ⊤
  ring_fg := by
    refine ⟨∅, ?_⟩
    rw [Finset.coe_empty, Algebra.adjoin_empty]
    ext x
    simp
  isFractionRing := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      rw [mem_nonZeroDivisors_iff_ne_zero] at hx
      have hx0 : (x : ℚ) ≠ 0 := fun h0 => hx (Subtype.ext h0)
      exact isUnit_iff_ne_zero.mpr hx0
    · intro x
      exact ⟨(⟨x, trivial⟩, 1), by simp⟩
    · intro x y h
      exact ⟨1, by simpa using Subtype.ext h⟩
  coord := Fin.elim0
  isTranscendenceBasis := by
    have hind : AlgebraicIndependent ℚ (fun j : Fin 0 => ((Fin.elim0 j : (⊤ : Subalgebra ℚ ℚ)) : ℚ)) := by
      rw [algebraicIndependent_iff_injective_aeval]
      intro p q hpq
      have hp : p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
        ext m
        have hm : m = 0 := by ext i; exact Fin.elim0 i
        subst hm
        simp [MvPolynomial.constantCoeff_eq]
      have hq : q = MvPolynomial.C (MvPolynomial.constantCoeff q) := by
        ext m
        have hm : m = 0 := by ext i; exact Fin.elim0 i
        subst hm
        simp [MvPolynomial.constantCoeff_eq]
      rw [hp, hq] at hpq ⊢
      simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hpq
      rw [hpq]
    refine ⟨hind, ?_⟩
    intro s hs hsub
    refine Set.eq_of_subset_of_subset hsub ?_
    intro x hx
    exfalso
    have hinj : Function.Injective (MvPolynomial.aeval (R := ℚ) (fun y : s => id (y : ℚ))) :=
      algebraicIndependent_iff_injective_aeval.mp hs
    have hzero : MvPolynomial.aeval (R := ℚ) (fun y : s => id (y : ℚ))
        (MvPolynomial.X (⟨x, hx⟩ : s) - MvPolynomial.C x) =
        MvPolynomial.aeval (R := ℚ) (fun y : s => id (y : ℚ)) 0 := by
      simp
    have h0 := hinj hzero
    have h1 := congrArg (MvPolynomial.eval (fun _ : s => x + 1)) h0
    simp at h1
  coeff := 1
  coeff_ne_zero := one_ne_zero

/-- Textbook bridge confirming `HeightConjecture.Statement` uses real division
`(g : ℝ) / 2` (not `ℕ` truncating division) in `SlopeSharp`. -/
theorem height_statement_slope_sharp_real_div (h : HeightConjecture.Statement) :
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (g : ℕ) (a C : ℝ),
      0 < g → a < (g : ℝ) / 2 →
      ∃ (A : AbelianVariety K) (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
        (m : TopFormModel K A.functionField A.dim),
        A.dim = g ∧ (∀ w ∉ S, A.HasGoodReductionAt w) ∧ m.Regular ∧
        a * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) +
          Real.log |(NumberField.discr K : ℝ)|) / Module.finrank ℚ K) + C <
          HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.stableHeight m :=
  h.2.2.2.1

end HeightConjectureAudit

/-! ## 3. `LangSilvermanConjecture` -/

section LangSilvermanAudit

open LangSilvermanConjecture.CanonicalHeights
open LangSilvermanConjecture.CanonicalHeights.PolynomialBounds

/-- Textbook bridge: `LangSilvermanConjecture.Statement` implies the uniform
Lehmer-type height gap `1 / B ≤ c.canon P` for every non-torsion rational point. -/
theorem langSilverman_statement_implies_height_gap
    (h : LangSilvermanConjecture.Statement)
    (K : Ground) [NumberField K]
    (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K)
    (m : ℕ) (c : Embedding A m) (P : RationalPoint A) (hnt : ¬ IsOfFinAddOrder P) :
    (1 : ℝ) / ((2 * Module.finrank ℚ K) ^ ack 32 A.dim : ℕ) ≤ c.canon P := by
  have hgap := (h.2.2 K A m c).1 P hnt
  have hpos : (0 : ℝ) < ((2 * Module.finrank ℚ K) ^ ack 32 A.dim : ℕ) := by
    exact_mod_cast pow_pos (mul_pos (by norm_num) (Module.finrank_pos (R := ℚ) (M := K))) _
  rw [div_le_iff₀ hpos, mul_comm]
  exact hgap

/-- Edge-case / textbook bridge: specializing `HeightGap` at `r = 0, T = 0` yields
a uniform upper bound on every torsion subgroup of `A(K)` (provided `c.canon = 0`
on torsion points). -/
theorem langSilverman_statement_implies_rank0_ball_bound
    (h : LangSilvermanConjecture.Statement)
    (K : Ground) [NumberField K]
    (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K)
    (m : ℕ) (c : Embedding A m)
    (Γ : AddSubgroup (RationalPoint A)) (hr : Module.rank ℤ Γ ≤ 0) :
    {P ∈ Γ | c.canon P ≤ (0 : ℕ)}.encard ≤ ((2 * Module.finrank ℚ K) ^ ack 32 A.dim : ℕ) := by
  have h0 := (h.2.2 K A m c).2 0 0 Γ hr
  simpa using h0

end LangSilvermanAudit

/-! ## 4. `EffectiveFaltings` -/

section EffectiveFaltingsAudit

/-- Textbook bridge extracting the computable effective height bound off
infinite cosets from `EffectiveFaltings.Statement`. -/
theorem effectiveFaltings_statement_implies_effective_off_cosets
    (h : EffectiveFaltings.Statement) :
    ∃ a : ℕ → ℕ, Computable a ∧ (∀ b, a b ≤ ack 17 (b + 5)) ∧
      EffectiveFaltings.AbelianSetting.OffCosetsWith a (fun g d => a (g + d)) := by
  rcases h.1 with ⟨a, hcomp, hoff, hle⟩
  exact ⟨a, hcomp, hle, hoff⟩

end EffectiveFaltingsAudit

/-! ## 5. `EffectiveFaltingsCosets` (HEAVY TARGET: `𝔾_m ⊂ ℙ²` witness) -/

section EffectiveFaltingsCosetsAudit

open EffectiveFaltingsCosets.Corollaries.LogCotangent
open EffectiveFaltingsCosets.Arithmetic.AmpleCotangent

/-- Defining equation `X₁ X₂ - X₀² = 0` of `𝔾_m ⊂ ℙ²` over `ℚ`. -/
noncomputable def gmEq : Fin 1 → MvPolynomial (Fin 3) ℚ :=
  fun _ => X 1 * X 2 - X 0 ^ 2

theorem gmEq_homogeneous : Homogeneous gmEq := by
  intro _
  refine ⟨2, ?_⟩
  have h1 : (X (1 : Fin 3) * X (2 : Fin 3) : MvPolynomial (Fin 3) ℚ).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℚ (1 : Fin 3)).mul (isHomogeneous_X ℚ (2 : Fin 3))
  have h2 : (X (0 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℚ (0 : Fin 3)).pow 2
  exact h1.sub h2

private noncomputable def gmCoeff : Fin 3 → Fin 3 → MvPolynomial (Fin 3) ℚ :=
  ![![-X 0, X 2, 0], ![-X 1, X 1, 0], ![X 2, 0, -X 2]]

private def gmLambda : Fin 3 → Finset (Fin 3) :=
  ![∅, {0}, {0}]

private lemma gmLambda_eq_empty {o : Fin 3} (ho : gmLambda o = ∅) : o = 0 := by
  fin_cases o
  · rfl
  · simp [gmLambda] at ho
  · simp [gmLambda] at ho

/-- The logarithmic 1-form `ω = d(x₁/x₀) / (x₁/x₀) = dx₁/x₁ - dx₀/x₀` on
`𝔾_m = {x₁ x₂ = x₀², x₀ ≠ 0} ⊂ ℙ²`, with `r = 2, M = 1, g = 1`, `Λ 0 = ∅`, `Λ 1 = Λ 2 = {0}`. -/
noncomputable def gmLogForms : LogForms gmEq where
  M := 1
  g := 1
  c := fun _ => gmCoeff
  Λ := gmLambda
  homogeneous := by
    intro _ b l
    fin_cases b <;> fin_cases l <;> dsimp only [gmCoeff]
    · exact (isHomogeneous_X ℚ (0 : Fin 3)).neg
    · exact isHomogeneous_X ℚ (2 : Fin 3)
    · exact isHomogeneous_zero (Fin 3) ℚ 1
    · exact (isHomogeneous_X ℚ (1 : Fin 3)).neg
    · exact isHomogeneous_X ℚ (1 : Fin 3)
    · exact isHomogeneous_zero (Fin 3) ℚ 1
    · exact isHomogeneous_X ℚ (2 : Fin 3)
    · exact isHomogeneous_zero (Fin 3) ℚ 1
    · exact (isHomogeneous_X ℚ (2 : Fin 3)).neg
  unit := by
    intro L _ _ x _ hint b _ l hl
    rcases hint with ⟨o, ho, hxo⟩
    have ho0 := gmLambda_eq_empty ho
    subst ho0
    fin_cases b
    · simp [gmLambda] at hl
    · simp [gmLambda] at hl; subst hl; exact hxo
    · simp [gmLambda] at hl; subst hl; exact hxo
  radial := by
    intro L _ _ x hρ hint _ b hxb
    have heq : x 1 * x 2 = x 0 ^ 2 := by
      have h0 := hρ 0
      simp [gmEq, sub_eq_zero] at h0
      exact h0
    rcases hint with ⟨o, ho, hxo⟩
    have ho0 := gmLambda_eq_empty ho
    subst ho0
    fin_cases b
    · simp only [logValue, gmCoeff, gmLambda, Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp [Fin.isValue]
      left
      linear_combination heq
    · simp only [logValue, gmCoeff, gmLambda, Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp [Fin.isValue]
      left
      field_simp [hxo]
      ring
    · simp only [logValue, gmCoeff, gmLambda, Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp [Fin.isValue]
      left
      field_simp [hxo]
      ring
  glue := by
    intro L _ _ x y htan hint _ b b' hxb hxb'
    have heq : x 1 * x 2 = x 0 ^ 2 := by
      have h0 := (htan.2 0).1
      simp [gmEq, sub_eq_zero] at h0
      exact h0
    have hderiv : y 0 * (-2 * x 0) + y 1 * x 2 + y 2 * x 1 = 0 := by
      have h1 := (htan.2 0).2
      rw [Fin.sum_univ_three] at h1
      simp [gmEq, pderiv_X] at h1
      linear_combination h1
    rcases hint with ⟨o, ho, hxo⟩
    have ho0 := gmLambda_eq_empty ho
    subst ho0
    have hx1 : x 1 ≠ 0 := by
      intro h1
      rw [h1, zero_mul] at heq
      exact hxo (sq_eq_zero_iff.mp heq.symm)
    have hx2 : x 2 ≠ 0 := by
      intro h2
      rw [h2, mul_zero] at heq
      exact hxo (sq_eq_zero_iff.mp heq.symm)
    have hval : ∀ c : Fin 3, x c ≠ 0 →
        logValue 1 (gmCoeff c) (gmLambda c) c x y = y 1 / x 1 - y 0 / x 0 := by
      intro c hxc
      fin_cases c
      · simp only [logValue, gmCoeff, gmLambda, Fin.sum_univ_succ, Fin.sum_univ_zero]
        simp [Fin.isValue]
        field_simp [hxo, hx1]
        linear_combination y 1 * heq
      · simp only [logValue, gmCoeff, gmLambda, Fin.sum_univ_succ, Fin.sum_univ_zero]
        simp [Fin.isValue]
        field_simp [hxo, hx1]
        ring
      · simp only [logValue, gmCoeff, gmLambda, Fin.sum_univ_succ, Fin.sum_univ_zero]
        simp [Fin.isValue]
        field_simp [hxo, hx1, hx2]
        linear_combination -x 0 * hderiv + 2 * y 0 * heq
    rw [hval b hxb, hval b' hxb']

/-- `gmLogForms` is `Spanning` (non-vanishing logarithmic differential on `𝔾_m`). -/
theorem gmLogForms_spanning : gmLogForms.Spanning := by
  intro L _ _ o x hchart D hD l
  rcases hchart with ⟨ho, hxo, hρ⟩
  have ho0 := gmLambda_eq_empty ho
  subst ho0
  have heq : x 1 * x 2 = 1 := by
    have h0 := hρ 0
    simp [gmEq, hxo, sub_eq_zero] at h0
    exact h0
  have hD0 : D (x 0) = 0 := by rw [hxo, Derivation.map_one_eq_zero]
  have hDval : x 2 * D (x 1) = 0 := by
    have h := hD ⟨0, Nat.zero_lt_one⟩
    rw [LogForms.value, Fin.sum_univ_three] at h
    simp only [gmLogForms, gmCoeff, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_neg, map_zero, aeval_X, hD0,
      mul_zero, zero_mul, zero_add, add_zero] at h
    exact h
  have hx2 : x 2 ≠ 0 := right_ne_zero_of_mul_eq_one heq
  have hx1 : x 1 ≠ 0 := left_ne_zero_of_mul_eq_one heq
  have hD1 : D (x 1) = 0 := (mul_eq_zero.mp hDval).resolve_left hx2
  have hD2 : D (x 2) = 0 := by
    have hprod : D (x 1 * x 2) = 0 := by rw [heq, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, hD1, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left hx1
  fin_cases l
  · exact hD0
  · exact hD1
  · exact hD2

/-- `gmLogForms` is `Closed` (`dω = 0` via Cartan's formula). -/
theorem gmLogForms_closed : gmLogForms.Closed := by
  intro L _ _ o x hchart a D D'
  rcases hchart with ⟨ho, hxo, hρ⟩
  have ho0 := gmLambda_eq_empty ho
  subst ho0
  have heq : x 1 * x 2 = 1 := by
    have h0 := hρ 0
    simp [gmEq, hxo, sub_eq_zero] at h0
    exact h0
  have hD0 : D (x 0) = 0 := by rw [hxo, Derivation.map_one_eq_zero]
  have hD'0 : D' (x 0) = 0 := by rw [hxo, Derivation.map_one_eq_zero]
  have hB0 : (⁅D, D'⁆ : Derivation ℚ L L) (x 0) = 0 := by
    rw [hxo, Derivation.map_one_eq_zero]
  have hrelD : x 1 * D (x 2) + x 2 * D (x 1) = 0 := by
    have hprod : D (x 1 * x 2) = 0 := by rw [heq, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hprod
    linear_combination hprod
  have hrelD' : x 1 * D' (x 2) + x 2 * D' (x 1) = 0 := by
    have hprod : D' (x 1 * x 2) = 0 := by rw [heq, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hprod
    linear_combination hprod
  have hx1 : x 1 ≠ 0 := left_ne_zero_of_mul_eq_one heq
  have hcross : D (x 2) * D' (x 1) - D' (x 2) * D (x 1) = 0 := by
    apply mul_left_cancel₀ hx1
    linear_combination D' (x 1) * hrelD - D (x 1) * hrelD'
  have hval : ∀ F : Derivation ℚ L L, F (x 0) = 0 →
      gmLogForms.value a 0 x F = x 2 * F (x 1) := by
    intro F hF0
    rw [LogForms.value, Fin.sum_univ_three]
    simp only [gmLogForms, gmCoeff, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_neg, map_zero, aeval_X, hF0,
      mul_zero, zero_mul, zero_add, add_zero]
  rw [hval D' hD'0, hval D hD0, hval ⁅D, D'⁆ hB0]
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Derivation.commutator_apply]
  linear_combination hcross

end EffectiveFaltingsCosetsAudit

/-! ## 6. `ZilberPinkConjecture` (HEAVY TARGET: `SL₂` & `aff(1)` witnesses) -/

section ZilberPinkConjectureAudit

open ZilberPinkConjecture

/-- The `ℤ`-Lie lattice `𝔰𝔩₂(ℤ)` (`n = 3`) with `[e₀, e₁] = -2 e₂`,
`[e₀, e₂] = 2 e₁`, `[e₁, e₂] = 2 e₀`. -/
def zpSl2Lattice : PureShimura.LieLattice 3 where
  c := ![
    !![0, 0, 0; 0, 0, 2; 0, -2, 0],
    !![0, 0, 2; 0, 0, 0; 2, 0, 0],
    !![0, -2, 0; -2, 0, 0; 0, 0, 0]
  ]
  alt := by decide
  jac := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

/-- Base period point `J₀ = (1/2, 0, 0)` corresponding to `i ∈ ℍ`. -/
noncomputable def zpSl2J0 : Fin 3 → ℝ := ![1 / 2, 0, 0]

theorem zpSl2_adjoint_J0 :
    PureShimura.adjointMatrix zpSl2Lattice ℝ zpSl2J0 =
      !![0, 0, 0; 0, 0, 1; 0, -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PureShimura.adjointMatrix, zpSl2Lattice, zpSl2J0, Fin.sum_univ_three]

theorem zpSl2_killing :
    PureShimura.killingMatrix zpSl2Lattice ℝ = !![-8, 0, 0; 0, 8, 0; 0, 0, 8] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PureShimura.killingMatrix, zpSl2Lattice, Matrix.trace, Fin.sum_univ_three] <;> norm_num

/-- Non-vacuity witness: `J₀ ∈ PureShimura.periodPoints zpSl2Lattice`. -/
theorem zpSl2J0_mem_periodPoints :
    zpSl2J0 ∈ PureShimura.periodPoints zpSl2Lattice := by
  rw [PureShimura.periodPoints, Set.mem_ofPred_eq, zpSl2_adjoint_J0, zpSl2_killing]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  · have hM : -(!![-8, 0, 0; 0, 8, 0; 0, 0, 8] *
        (1 + (2 : ℝ) • !![0, 0, 0; 0, 0, 1; 0, -1, 0] ^ 2)) =
        Matrix.diagonal ![(8 : ℝ), 8, 8] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.vecMul, dotProduct, Matrix.one_apply, Matrix.diagonal,
          Fin.sum_univ_three] <;> norm_num
    rw [hM, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num

/-- `SL₂` has `complexDimension = 1` (the upper half-plane `ℍ`). -/
theorem zpSl2_complexDimension :
    PureShimura.complexDimension zpSl2Lattice zpSl2J0 = 1 := by
  rw [PureShimura.complexDimension, zpSl2_adjoint_J0]
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 1; 0, -1, 0]
  let e : LinearMap.range M.mulVecLin ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v => ![v.1 1, v.1 2]
      invFun := fun w => ⟨![0, w 0, w 1], ⟨![0, -w 1, w 0], by
        ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩⟩
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun r v => by ext i; fin_cases i <;> simp
      left_inv := fun ⟨v, u, hu⟩ => by
        ext i
        have h0 : v 0 = 0 := by
          have := congr_fun hu.symm 0
          simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
        fin_cases i <;> simp [h0]
      right_inv := fun w => by ext i; fin_cases i <;> simp }
  have hrank : M.rank = 2 := by
    rw [Matrix.rank, e.finrank_eq, Module.finrank_fin_fun]
  rw [hrank]

theorem zpSl2_small : PureShimuraBounds.Small zpSl2Lattice 3 := by
  refine ⟨le_rfl, fun i j k => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

/-- The 2-dimensional non-abelian `ℤ`-Lie lattice `aff(1)` (`[e₀, e₁] = 2 e₁`),
which defines the mixed Shimura datum for `𝔾_m = ℂ*`. -/
def zpAff1Lattice : PureShimura.LieLattice 2 where
  c := ![
    !![0, 0; 0, 2],
    !![0, 0; -2, 0]
  ]
  alt := by decide
  jac := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

/-- Non-vacuity witness for `MixedShimura.Datum 2` (`𝔾_m`, with `w = e₀`, `u = ⊥`). -/
def zpAff1Datum : MixedShimura.Datum 2 where
  L := zpAff1Lattice
  w := ![1, 0]
  u := ⊥
  deg := by
    have h2 : (2 : Matrix (Fin 2) (Fin 2) ℚ) = !![2, 0; 0, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.ofNat_apply]
    rw [h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PureShimura.adjointMatrix, zpAff1Lattice, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_two]
  cen := by
    intro x hx hxw s hs
    have hx0 : x 0 = 0 := by
      simp [PureShimura.killingMatrix, zpAff1Lattice, Matrix.trace, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two] at hxw
      linarith
    have hx1 : x 1 = 0 := by
      have h := congr_fun hx 1
      simp [MixedShimura.cast, PureShimura.adjointMatrix,
        zpAff1Lattice, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      linarith
    ext i
    fin_cases i <;>
      simp [PureShimura.adjointMatrix, zpAff1Lattice, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hx0, hx1]
  low := by
    intro x hx
    simp only [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx
    simp [MixedShimura.gradedPart]

/-- Base period point `μ₀ = (-1/2, 0)` in `MixedShimura.periodPoints zpAff1Datum`. -/
noncomputable def zpAff1Mu0 : Fin 2 → ℂ := ![-1 / 2, 0]

theorem zpAff1_pure_zero : MixedShimura.Pure zpAff1Datum 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [MixedShimura.gradedPart]
  · intro x hx
    refine ⟨by simp [PureShimura.adjointMatrix], fun hxne hxw => ?_⟩
    have hx0 : x 0 = 0 := by
      simp [PureShimura.killingMatrix, MixedShimura.cast, zpAff1Datum, zpAff1Lattice,
        Matrix.trace, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hxw
      linarith
    have hx1 : x 1 = 0 := by
      have h := congr_fun hx 1
      simp [MixedShimura.cast, PureShimura.adjointMatrix,
        zpAff1Datum, zpAff1Lattice, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      linarith
    exact absurd (by ext i; fin_cases i <;> assumption) hxne
  · refine ⟨0, fun v hv => ?_⟩
    have hv0 : v 0 = 0 := by
      have h := congr_fun hv 0
      simp [MixedShimura.cast, PureShimura.adjointMatrix,
        zpAff1Datum, zpAff1Lattice, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      linarith
    have hv1 : v 1 = 0 := by
      have h := congr_fun hv 1
      simp [MixedShimura.cast, PureShimura.adjointMatrix,
        zpAff1Datum, zpAff1Lattice, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      linarith
    have hvz : v = 0 := by ext i; fin_cases i <;> assumption
    subst hvz
    exact ⟨by simp [PureShimura.adjointMatrix], fun h => absurd rfl h⟩
  · intro s _
    simp [PureShimura.adjointMatrix]

theorem zpAff1Mu0_mem_periodPoints :
    zpAff1Mu0 ∈ MixedShimura.periodPoints zpAff1Datum := by
  refine ⟨0, 0, 0, zpAff1_pure_zero, by simp [MixedShimura.gradedPart],
    by simp [MixedShimura.gradedPart], ?_⟩
  ext i
  fin_cases i
  · simp [zpAff1Mu0, zpAff1Datum, PureShimura.adjointMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  · simp [zpAff1Mu0, zpAff1Datum, PureShimura.adjointMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

theorem zpAff1_complexDimension :
    MixedShimura.complexDimension zpAff1Datum zpAff1Mu0 = 1 := by
  rw [MixedShimura.complexDimension]
  have hM : PureShimura.adjointMatrix zpAff1Datum.L ℂ zpAff1Mu0 + 1 = !![(1 : ℂ), 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [PureShimura.adjointMatrix, zpAff1Datum, zpAff1Lattice, zpAff1Mu0, Fin.sum_univ_two]
  rw [hM]
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let e : LinearMap.range M.mulVecLin ≃ₗ[ℂ] (Fin 1 → ℂ) :=
    { toFun := fun v => ![v.1 0]
      invFun := fun w => ⟨![w 0, 0], ⟨![w 0, 0], by
        ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩⟩
      map_add' := fun u v => by ext i; fin_cases i; simp
      map_smul' := fun r v => by ext i; fin_cases i; simp
      left_inv := fun ⟨v, u, hu⟩ => by
        ext i
        have h1 : v 1 = 0 := by
          have := congr_fun hu.symm 1
          simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
        fin_cases i <;> simp [h1]
      right_inv := fun w => by ext i; fin_cases i; simp }
  have hrank : M.rank = 1 := by
    rw [Matrix.rank, e.finrank_eq, Module.finrank_fin_fun]
  rw [hrank]

theorem zpAff1_small : MixedShimuraBounds.Small zpAff1Datum 2 := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  · intro i; fin_cases i <;> simp [zpAff1Datum]
  · simp [zpAff1Datum]

/-- Anti-vacuity check on `PureShimura.Atypical`: the ambient special `T = S`
can NEVER witness `Atypical S V W` because `W ⊆ V` forces `dim W ≤ dim V`. -/
theorem zp_not_atypical_from_ambient {n : ℕ} (L : PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (S V W : Set (Fin n → ℝ))
    (hWV : W ⊆ V) (hbdd : BddAbove (PureShimura.chains L J₀ Γ V)) :
    ¬ (PureShimura.krullDimension L J₀ Γ V + PureShimura.krullDimension L J₀ Γ S <
       PureShimura.krullDimension L J₀ Γ W + PureShimura.krullDimension L J₀ Γ S) := by
  have hle : PureShimura.krullDimension L J₀ Γ W ≤ PureShimura.krullDimension L J₀ Γ V := by
    by_cases hne : (PureShimura.chains L J₀ Γ W).Nonempty
    · exact csSup_le_csSup hbdd hne (fun m ⟨c, hmono, hc⟩ =>
        ⟨c, hmono, fun i => ⟨(hc i).1, (hc i).2.trans hWV⟩⟩)
    · rw [PureShimura.krullDimension, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
      exact Nat.zero_le _
  omega

end ZilberPinkConjectureAudit

/-! ## 7. `ZilberPinkHeights` (HEAVY TARGET: `SL₂` + `aff(1)` + `n = 0` + `x_j = 0`) -/

section ZilberPinkHeightsAudit

open ZilberPinkHeights

/-- `SL₂` Lie lattice in `ZilberPinkHeights.PureShimura`. -/
def zphSl2Lattice : PureShimura.LieLattice 3 where
  c := ![
    !![0, 0, 0; 0, 0, 2; 0, -2, 0],
    !![0, 0, 2; 0, 0, 0; 2, 0, 0],
    !![0, -2, 0; -2, 0, 0; 0, 0, 0]
  ]
  alt := by decide
  jac := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

noncomputable def zphSl2J0 : Fin 3 → ℝ := ![1 / 2, 0, 0]

theorem zphSl2J0_mem_periodPoints :
    zphSl2J0 ∈ PureShimura.periodPoints zphSl2Lattice := by
  have hadj : PureShimura.adjointMatrix zphSl2Lattice ℝ zphSl2J0 =
      !![0, 0, 0; 0, 0, 1; 0, -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [PureShimura.adjointMatrix, zphSl2Lattice, zphSl2J0, Fin.sum_univ_three]
  have hkill : PureShimura.killingMatrix zphSl2Lattice ℝ = !![-8, 0, 0; 0, 8, 0; 0, 0, 8] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [PureShimura.killingMatrix, zphSl2Lattice, Matrix.trace, Fin.sum_univ_three] <;> norm_num
  rw [PureShimura.periodPoints, Set.mem_ofPred_eq, hadj, hkill]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  · have hM : -(!![-8, 0, 0; 0, 8, 0; 0, 0, 8] *
        (1 + (2 : ℝ) • !![0, 0, 0; 0, 0, 1; 0, -1, 0] ^ 2)) =
        Matrix.diagonal ![(8 : ℝ), 8, 8] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.vecMul, dotProduct, Matrix.one_apply, Matrix.diagonal,
          Fin.sum_univ_three] <;> norm_num
    rw [hM, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num

theorem zphSl2_small : PureShimuraBounds.Small zphSl2Lattice 3 := by
  refine ⟨le_rfl, fun i j k => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

/-- Edge-case check: `n = 0` is non-vacuous in `PureShimura.periodPoints`. -/
def zphZeroLattice : PureShimura.LieLattice 0 where
  c := Fin.elim0
  alt := fun i => Fin.elim0 i
  jac := fun i => Fin.elim0 i

theorem zph_n0_periodPoints_nonempty :
    (PureShimura.periodPoints zphZeroLattice).Nonempty := by
  refine ⟨Fin.elim0, ?_, ?_⟩
  · ext i; exact Fin.elim0 i
  · refine ⟨by ext i; exact Fin.elim0 i, fun x hx => ?_⟩
    exact absurd (by ext i; exact Fin.elim0 i) hx

/-- Edge-case safety check: in `PureShimuraBounds.OptimalHeights`, when `x j = 0`,
`x i / x j = 0` is annihilated by `P = X ()` of size `1 ≤ c` for any `c ≥ 1`. -/
theorem zph_optimalHeights_zero_safe (c : ℕ) (hc : 1 ≤ c) (a : ℂ) :
    ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ PureShimuraBounds.SizeAtMost c P ∧
      aeval (fun _ => a / (0 : ℂ)) P = 0 := by
  refine ⟨MvPolynomial.X (), MvPolynomial.X_ne_zero (), ⟨?_, ?_⟩, ?_⟩
  · simpa [MvPolynomial.totalDegree_X] using hc
  · intro m
    rw [MvPolynomial.coeff_X]
    split_ifs
    · simp; omega
    · simp
  · simp

/-- Concrete instantiation of `ZilberPinkHeights.Statement` on `SL₂` (`n = 3, M = 3, s = 3`). -/
theorem zph_statement_instantiates_sl2 (h : ZilberPinkHeights.Statement)
    (Γ : Subgroup (GL (Fin 3) ℤ)) (hΓ : PureShimuraBounds.Index zphSl2Lattice zphSl2J0 Γ 3) :
    ∃ (r : ℕ) (θ : Fin r → PureShimura.FrameMatrix zphSl2Lattice zphSl2J0 → ℂ) (ζ : ℂ),
      PureShimuraBounds.ProjectiveModel zphSl2Lattice zphSl2J0 θ
        (Γ ⊓ PureShimuraBounds.congruenceSubgroup zphSl2Lattice zphSl2J0 3)
        (PureShimuraBounds.ackermannBound 3) ζ := by
  obtain ⟨r, θ, ζ, hPM, _, _⟩ :=
    h.1 3 zphSl2Lattice zphSl2J0 3 3 zphSl2J0_mem_periodPoints zphSl2_small (by norm_num) (dvd_refl 3) le_rfl Γ hΓ
  exact ⟨r, θ, ζ, hPM⟩

end ZilberPinkHeightsAudit

end Audit.ShardE

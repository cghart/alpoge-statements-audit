import StatementsOnly.EffectiveRoth
import StatementsOnly.EffectiveRidout
import StatementsOnly.EffectiveSubspace
import StatementsOnly.SkolemProblem
import StatementsOnly.SkolemPositivity
import StatementsOnly.ErdosSzemeredi
import StatementsOnly.FueterPolyaConjecture
import StatementsOnly.FueterPolyaExplicit
import StatementsOnly.PolynomialValues
import StatementsOnly.FourTermEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Shard B Formal Audit: Non-Vacuity Witnesses & Textbook-Equivalence Bridges

Zero-`sorry`, zero-custom-axiom audit module covering all 10 Shard B files:
1. `EffectiveRoth` — textbook Roth bridge (`∀ ε > 0`, verifying real division `(x : ℝ) / (y : ℝ)`) + `√2` witness
2. `EffectiveRidout` — textbook Ridout bridge (`∀ ε > 0`, verifying real division `(x : ℝ) / (y : ℝ)`)
3. `EffectiveSubspace` — concrete `Frames` non-vacuity witness over `ℚ` + `singleBound > 0`
4. `SkolemProblem` — Fibonacci `IsSimpleRecurrence` witness + effective zero-bound equivalence
5. `SkolemPositivity` — concrete `IsRecurrence`/`IsClassForm`/`IsTameClass` witness + decidability extraction
6. `ErdosSzemeredi` — classical symmetric sum-product bridge (`max(|A+A|, |A·A|) > |A|^{2-ε}`) + `h`-fold bridge
7. `FueterPolyaConjecture` — Cantor pairing polynomial evaluation witness + classical conjecture bridge
8. `FueterPolyaExplicit` — eventual injectivity bridge
9. `PolynomialValues` — `X₀² + X₁²` `BddBelow` witness + formal proof `FewIfBelow → NotOntoNat`
10. `FourTermEquation` — concrete off-line solution witness + `N`-uniform height bound bridge
-/

namespace Audit.ShardB

/-! ## 1. EffectiveRoth -/

/-- Textbook-equivalence bridge: `EffectiveRoth.Statement` implies the standard Roth inequality
for every real `ε > 0`, and kernel-verifies that `|α - x / y|` elaborates as real division. -/
theorem effectiveRoth_implies_textbook_roth (h : EffectiveRoth.Statement)
    (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℤ), 0 < y → C ≤ (y : ℝ) →
      (y : ℝ) ^ (-2 - ε) < |α - (x : ℝ) / (y : ℝ)| := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let M : ℝ :=
    (EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold f.natDegree n : ℝ) *
      (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|))
  refine ⟨max 1 (Real.exp M), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x y hy hCy
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := le_trans (le_max_left _ _) hCy
  have hM : M ≤ Real.log (y : ℝ) := by
    have hexp : Real.exp M ≤ (y : ℝ) := le_trans (le_max_right _ _) hCy
    have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log (y : ℝ) := Real.log_le_log (Real.exp_pos M) hexp
  have hstep := h n f hf hirr α hα x y hy hM
  have hexp_le : -2 - ε ≤ -2 - 1 / ((n : ℝ) + 1) := by linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hy1 hexp_le) hstep

/-- Helper: a quadratic polynomial over `ℚ` with no rational root is irreducible. -/
private lemma irreducible_of_natDegree_two_of_no_roots {p : Polynomial ℚ}
    (hdeg : p.natDegree = 2) (hroots : ∀ q : ℚ, p.eval q ≠ 0) : Irreducible p := by
  have hp0 : p ≠ 0 := by intro h; rw [h] at hdeg; simp at hdeg
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hp0 hab
    have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hp0 hab
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    rcases Nat.eq_zero_or_pos a.natDegree with ha | ha
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree ha0, ha]
      rfl
    · rcases Nat.eq_zero_or_pos b.natDegree with hb | hb
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hb0, hb]
        rfl
      · have ha1 : a.natDegree = 1 := by omega
        have hlc : a.coeff 1 ≠ 0 := by
          rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        let r : ℚ := -(a.coeff 0) / a.coeff 1
        have har : a.eval r = 0 := by
          rw [Polynomial.eval_eq_sum_range, ha1, Finset.sum_range_succ, Finset.sum_range_one]
          simp [r]
          field_simp
          ring
        have hpr : p.eval r = 0 := by rw [hab, Polynomial.eval_mul, har, zero_mul]
        exact False.elim (hroots r hpr)

/-- Non-vacuity witness for `EffectiveRoth`: `X^2 - 2 ∈ ℤ[X]` has degree `≥ 2`, is irreducible
over `ℚ`, and has real root `√2`. -/
theorem effectiveRoth_nonvacuous_sqrt2 :
    ∃ (f : Polynomial ℤ) (α : ℝ),
      2 ≤ f.natDegree ∧
      Irreducible (f.map (Int.castRingHom ℚ)) ∧
      Polynomial.aeval α f = 0 := by
  refine ⟨Polynomial.X ^ 2 - 2, Real.sqrt 2, ?_, ?_, ?_⟩
  · have hdeg : (Polynomial.X ^ 2 - (2 : Polynomial ℤ)).natDegree = 2 := by compute_degree!
    omega
  · have hmap :
        (Polynomial.X ^ 2 - (2 : Polynomial ℤ)).map (Int.castRingHom ℚ) =
          Polynomial.X ^ 2 - (2 : Polynomial ℚ) := by
      simp
    rw [hmap]
    refine irreducible_of_natDegree_two_of_no_roots (by compute_degree!) ?_
    intro q hq
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, sub_eq_zero] at hq
    have h2 : ¬ IsSquare (2 : ℚ) := by
      rintro ⟨r, hr⟩
      have : r ^ 2 = 2 := by rw [sq]; exact hr.symm
      exact irrational_sqrt_two ⟨r, by
        have hr2 : (r : ℝ) ^ 2 = 2 := by exact_mod_cast this
        have hpos : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr2.trans hpos.symm) with h1 | h1
        · exact h1
        · exact absurd (by
            have : (-r : ℚ) = Real.sqrt 2 := by push_cast; linarith
            exact ⟨-r, this⟩) irrational_sqrt_two⟩
    exact h2 ⟨q, by rw [← sq]; exact hq.symm⟩
  · simp [map_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-! ## 2. EffectiveRidout -/

/-- Textbook-equivalence bridge: `EffectiveRidout.Statement` implies the standard Ridout
inequality for every real `ε > 0` and finite set of primes `S`, verifying real division. -/
theorem effectiveRidout_implies_textbook_ridout (h : EffectiveRidout.Statement)
    (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℤ), x ≠ 0 → 0 < y → IsCoprime x y → C ≤ (y : ℝ) →
      (y : ℝ) ^ (-2 - ε) <
        |α - (x : ℝ) / (y : ℝ)| *
          ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) := by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  let M : ℝ :=
    (EffectiveRidout.Arithmetic.Roth.ridoutExplicit f.natDegree t : ℝ) *
      (1 + Real.log (EffectiveRidout.Arithmetic.Roth.coefficientNorm f) +
        EffectiveRidout.Arithmetic.Roth.logSum S)
  refine ⟨max 1 (Real.exp M), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x y hx hy hcop hCy
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := le_trans (le_max_left _ _) hCy
  have hM : M ≤ Real.log (y : ℝ) := by
    have hexp : Real.exp M ≤ (y : ℝ) := le_trans (le_max_right _ _) hCy
    have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log (y : ℝ) := Real.log_le_log (Real.exp_pos M) hexp
  have hstep := h f.natDegree t hf f rfl hirr α hα S hS x y hx hy hcop hM
  have hexp_le : -2 - ε ≤ -2 - 1 / ((t : ℝ) + 1) := by linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hy1 hexp_le) hstep

/-! ## 3. EffectiveSubspace -/

/-- Non-vacuity witness for `EffectiveSubspace`: the standard basis of `ℚ²` forms a valid
`Frames` instance with `r = 2`, `R = 2`, `T = ∅`. -/
theorem effectiveSubspace_frames_nonvacuous :
    ∃ (L : Fin 2 → Fin 2 → ℚ) (T : Finset (NumberField.FinitePlace ℚ))
      (fI : NumberField.InfinitePlace ℚ → Fin 2 → Fin 2)
      (fF : NumberField.FinitePlace ℚ → Fin 2 → Fin 2),
      EffectiveSubspace.Arithmetic.Roth.Subspace.Frames L T fI fF := by
  let L : Fin 2 → Fin 2 → ℚ := fun i j => if i = j then 1 else 0
  refine ⟨L, ∅, fun _ i => i, fun _ i => i, ?_, ?_⟩
  · intro _
    have hL : L = Pi.basisFun ℚ (Fin 2) := by
      ext i j
      simp [L, Pi.basisFun_apply, Pi.single_apply, eq_comm]
    rw [hL]
    exact (Pi.basisFun ℚ (Fin 2)).linearIndependent
  · intro v hv
    simp at hv

/-- Positivity check for `EffectiveSubspace.singleBound`. -/
theorem effectiveSubspace_singleBound_pos (n R d t : ℕ) :
    0 < EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound n R d t := by
  unfold EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound
  exact Nat.pow_pos (by decide : 0 < 2)

/-! ## 4. SkolemProblem -/

/-- Non-vacuity witness for `SkolemProblem`: the Fibonacci sequence satisfies
`IsSimpleRecurrence 2 1 ![1, 1] (fun n => (Nat.fib n : ℤ))`. -/
theorem skolem_fibonacci_simple :
    SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleRecurrence 2 1
      ![1, 1] (fun n => (Nat.fib n : ℤ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m
    simp [Fin.sum_univ_two, Nat.fib_add_two]
  · have hpoly :
        SkolemProblem.Arithmetic.Roth.Subspace.recurrenceCharPoly (![1, 1] : Fin 2 → ℤ) =
          Polynomial.X ^ 2 - Polynomial.X - 1 := by
      simp [SkolemProblem.Arithmetic.Roth.Subspace.recurrenceCharPoly, Fin.sum_univ_two]
      ring
    rw [hpoly]
    have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.X - 1 : Polynomial ℚ) := by
      refine irreducible_of_natDegree_two_of_no_roots (by compute_degree!) ?_
      intro q hq
      simp only [Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at hq
      have hsq : (2 * q - 1) ^ 2 = 5 := by linarith
      have h5 : ¬ IsSquare (5 : ℚ) := by
        rintro ⟨r, hr⟩
        have hr2 : r ^ 2 = 5 := by rw [sq]; exact hr.symm
        have hnd : (r.num : ℚ) ^ 2 = 5 * (r.den : ℚ) ^ 2 := by
          have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
          have hnum : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
          calc (r.num : ℚ) ^ 2 = (r * (r.den : ℚ)) ^ 2 := by rw [hnum]
            _ = r ^ 2 * (r.den : ℚ) ^ 2 := by ring
            _ = 5 * (r.den : ℚ) ^ 2 := by rw [hr2]
        have hnat : r.num.natAbs ^ 2 = 5 * r.den ^ 2 := by
          have hint : r.num ^ 2 = 5 * (r.den : ℤ) ^ 2 := by exact_mod_cast hnd
          have := congr_arg Int.natAbs hint
          simpa [Int.natAbs_mul, Int.natAbs_pow] using this
        have hp5 : Nat.Prime 5 := by decide
        have hd1 : 5 ∣ r.num.natAbs := hp5.dvd_of_dvd_pow ⟨r.den ^ 2, hnat⟩
        rcases hd1 with ⟨k, hk⟩
        have hnat2 : r.den ^ 2 = 5 * k ^ 2 := by nlinarith
        have hd2 : 5 ∣ r.den := hp5.dvd_of_dvd_pow ⟨k ^ 2, hnat2⟩
        have hcop : 5 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd ⟨k, hk⟩ hd2
        rw [r.reduced] at hcop
        omega
      exact h5 ⟨2 * q - 1, by rw [← sq]; exact hsq.symm⟩
    exact hirr.separable
  · simp [SkolemProblem.Arithmetic.Roth.Subspace.recurrenceCharPoly, Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num
  · intro i hi
    interval_cases i <;> norm_num [Nat.fib]

/-- Textbook-equivalence bridge: `SkolemProblem.Statement` yields an explicit finite search
characterization for existence of a zero of any integer linear recurrence. -/
theorem skolem_implies_bounded_zero_iff (h : SkolemProblem.Statement)
    (N M : ℕ) (c u0 : Fin N → ℤ)
    (hc : ∀ i, |c i| ≤ M) (hu0 : ∀ i, |u0 i| ≤ M) :
    (∃ k, SkolemProblem.Arithmetic.Roth.Subspace.recSeq N c u0 k = 0) ↔
      ∃ k ≤ SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit N M,
        SkolemProblem.Arithmetic.Roth.Subspace.recSeq N c u0 k = 0 := by
  constructor
  · exact h.2.2.1 N M c u0 hc hu0
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-! ## 5. SkolemPositivity -/

/-- Non-vacuity witness for `SkolemPositivity`: the constant sequence `u m = 1` satisfies
`IsRecurrence 1 1 ![1] (fun _ => 1)`, has a canonical `IsClassForm` with `s = 1`, and is
stable, tame, and of dominant degree `0`. -/
theorem skolemPositivity_constant_witness :
    SkolemPositivity.Arithmetic.Roth.Positivity.IsRecurrence 1 1 ![1] (fun _ => 1) ∧
    ∀ r < SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod 1,
      SkolemPositivity.Arithmetic.Roth.Positivity.IsClassForm (fun _ => 1)
        (SkolemPositivity.Arithmetic.Roth.Subspace.skolemPeriod 1) r ![1] ![1] ∧
      SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass (![1] : Fin 1 → ℂ) ![1] ∧
      SkolemPositivity.Arithmetic.Roth.Positivity.IsTameClass (![1] : Fin 1 → ℂ) ![1] ∧
      SkolemPositivity.Arithmetic.Roth.Positivity.dominantDegree (![1] : Fin 1 → ℂ) ![1] = 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m; simp
  · simp [SkolemPositivity.Arithmetic.Roth.Subspace.recurrenceCharPoly]
  · intro i; fin_cases i; norm_num
  · intro i hi; interval_cases i; norm_num
  · intro r _
    have hdomMod : SkolemPositivity.Arithmetic.Roth.Positivity.dominantModulus (![1] : Fin 1 → ℂ) = 1 := by
      simp [SkolemPositivity.Arithmetic.Roth.Positivity.dominantModulus]
    have hdomIdx : SkolemPositivity.Arithmetic.Roth.Positivity.dominantIndices (![1] : Fin 1 → ℂ) = Finset.univ := by
      ext i
      fin_cases i
      simp [SkolemPositivity.Arithmetic.Roth.Positivity.dominantIndices, hdomMod]
    have hstable : SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass (![1] : Fin 1 → ℂ) ![1] := by
      refine ⟨0, fun x _ m => ?_⟩
      simp [SkolemPositivity.Arithmetic.Roth.Positivity.dominantPart, hdomIdx]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hstable, Or.inl hstable, ?_⟩
    · intro i j _
      fin_cases i; fin_cases j; rfl
    · intro i; fin_cases i; simp
    · intro i; fin_cases i; simp
    · intro m
      simp [SkolemPositivity.Arithmetic.Roth.Subspace.expPolySum]
    · simp [SkolemPositivity.Arithmetic.Roth.Positivity.dominantDegree, hdomIdx]

/-! ## 6. ErdosSzemeredi -/

open scoped Pointwise Classical in
/-- Textbook-equivalence bridge: `ErdosSzemeredi.Statement` implies the classical symmetric
Erdős–Szemerédi sum-product conjecture `max(|A + A|, |A · A|) > |A|^{2 - ε}` over any number
field `F` of degree `≤ d` for any real `ε > 0`. -/
theorem erdosSzemeredi_implies_symmetric_sum_product (h : ErdosSzemeredi.Statement)
    (d : ℕ) (F : Type) [Field F] [NumberField F] (hd : Module.finrank ℚ F ≤ d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ A : Finset F, (0 : F) ∉ A → N₀ ≤ A.card →
      (A.card : ℝ) ^ (2 - ε) < max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let N₀ := ErdosSzemeredi.AbcStatement.tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)
  refine ⟨max 1 N₀, ?_⟩
  intro A h0 hA
  have hA1 : 1 ≤ A.card := le_trans (le_max_left _ _) hA
  have hAN0 : N₀ ≤ A.card := le_trans (le_max_right _ _) hA
  have hAne : A.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hA1)
  have h3 := h.1 d n F hd A A A A.card hAne hAne hAne h0 h0 le_rfl le_rfl le_rfl hAN0
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hA1)
  have hAge1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA1
  have hpow_eq :
      ((A.card : ℝ) * (A.card : ℝ)) * (A.card : ℝ) ^ (-(1 / ((n : ℝ) + 1))) =
        (A.card : ℝ) ^ (2 - 1 / ((n : ℝ) + 1)) := by
    rw [← sq, ← Real.rpow_two, ← Real.rpow_add hApos]
    rfl
  have hexp_le : 2 - ε ≤ 2 - 1 / ((n : ℝ) + 1) := by linarith
  have hmono : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (2 - 1 / ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hAge1 hexp_le
  rcases h3 with hsum | hprod
  · rw [hpow_eq] at hsum
    exact lt_of_le_of_lt hmono (lt_of_lt_of_le hsum (le_max_left _ _))
  · rw [hpow_eq] at hprod
    exact lt_of_le_of_lt hmono (lt_of_lt_of_le hprod (le_max_right _ _))

/-- Textbook-equivalence bridge for the `h`-fold sum-product conjecture for any real `ε > 0`. -/
theorem erdosSzemeredi_implies_manyFold_any_eps (h : ErdosSzemeredi.Statement)
    (k d : ℕ) (hk : 2 ≤ k) (F : Type) [Field F] [NumberField F]
    (hd : Module.finrank ℚ F ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset F, A.Nonempty →
      (A.card : ℝ) ^ ((k : ℝ) - ε) ≤
        C * max ((ErdosSzemeredi.Corollaries.SumProduct.sums k A).card : ℝ)
          ((ErdosSzemeredi.Corollaries.SumProduct.prods k A).card : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let cNat := ErdosSzemeredi.AbcStatement.tower 9 (10 ^ 9 * k ^ 4 * (n + 1) ^ 2 + d + 1)
  have hcpos : (0 : ℝ) < (cNat : ℝ) := by
    have : 0 < cNat := by
      dsimp [cNat, ErdosSzemeredi.AbcStatement.tower]
      exact Nat.pow_pos (by decide)
    exact_mod_cast this
  refine ⟨(cNat : ℝ), hcpos, ?_⟩
  intro A hAne
  have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Finset.card_pos.mpr hAne))
  have hexp_le : (k : ℝ) - ε ≤ (k : ℝ) - 1 / ((n : ℝ) + 1) := by linarith
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hA1 hexp_le) (h.2 k d n hk F hd A hAne)

/-! ## 7. FueterPolyaConjecture -/

/-- Non-vacuity witness for `FueterPolyaConjecture.PairingUnique`: the Cantor pairing
polynomial `f = ((X 0 + X 1)^2 + 3 * X 0 + X 1) / 2` satisfies the conclusion identity and
evaluates on `(x, y) : ℕ × ℕ` to the natural number `(x + y) * (x + y + 1) / 2 + x`. -/
theorem cantorPairing_witness :
    let f : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (1 / 2 : ℝ) *
        ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 + 3 * MvPolynomial.X 0 + MvPolynomial.X 1)
    2 * f = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 + 3 * MvPolynomial.X 0 + MvPolynomial.X 1 ∧
      ∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f =
        (((x + y) * (x + y + 1) / 2 + x : ℕ) : ℝ) := by
  dsimp only
  constructor
  · rw [← mul_assoc]
    have h2 : (2 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ) 2, ← map_mul]
      norm_num
    rw [h2, one_mul]
  · intro x y
    have heven : 2 ∣ (x + y) * (x + y + 1) := Nat.even_mul_succ_self (x + y) |> Even.two_dvd
    have hcast : (((x + y) * (x + y + 1) / 2 : ℕ) : ℝ) * 2 = ((x + y : ℝ) * ((x + y : ℝ) + 1)) := by
      have hnat : (x + y) * (x + y + 1) / 2 * 2 = (x + y) * (x + y + 1) := Nat.div_mul_cancel heven
      exact_mod_cast hnat
    simp only [map_mul, map_add, map_pow, map_ofNat, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add]
    linarith

/-- Textbook-equivalence bridge: `FueterPolyaConjecture.Statement` yields the classical
Fueter–Pólya uniqueness theorem, non-existence of rational pairings, and injectivity of
`x^n + 3 y^n` on `ℚ × ℚ` for all sufficiently large odd `n` (stripping `kappa1`..`kappa41`). -/
theorem fueterPolya_implies_classical (h : FueterPolyaConjecture.Statement) :
    FueterPolyaConjecture.Arithmetic.Deduction.BinaryValues.PairingUnique ∧
    FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.NoRatPairing ∧
    ∃ N : ℕ, ∀ n : ℕ, Odd n → N < n →
      Function.Injective fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n :=
  ⟨h.1.1, h.2.1, 24 + 2 * FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst,
    h.2.2 _ rfl⟩

/-! ## 8. FueterPolyaExplicit -/

/-- Textbook-equivalence bridge: `FueterPolyaExplicit.Statement` yields eventual injectivity
of `(x, y) ↦ x^n + 3 y^n` on `ℚ × ℚ` for odd `n`. -/
theorem fueterPolyaExplicit_implies_eventually_injective (h : FueterPolyaExplicit.Statement) :
    ∃ N : ℕ, ∀ n : ℕ, Odd n → N ≤ n →
      Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n :=
  ⟨(fun x : ℕ => 2 ^ x)^[6] 421, h⟩

/-! ## 9. PolynomialValues -/

/-- Non-vacuity witness for `PolynomialValues.FewIfBelow`: `X₀² + X₁²` is bounded below on `ℤ²`. -/
theorem polynomialValues_sumOfTwoSquares_bddBelow :
    BddBelow (Set.range
      (PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 :
          PolynomialValues.Arithmetic.Deduction.BinaryValues.BinaryPolynomial))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simp [PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation,
    PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation]
  positivity

/-- Strength & bridge theorem: `PolynomialValues.Statement` formally implies `NotOntoNat`
(no bivariate rational polynomial maps `ℤ × ℤ` onto `ℕ`). -/
theorem polynomialValues_implies_notOntoNat (h : PolynomialValues.Statement) :
    ∀ f : PolynomialValues.Arithmetic.Deduction.BinaryValues.BinaryPolynomial,
      Set.range (PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation f) ≠
        Set.range (Nat.cast : ℕ → ℚ) := by
  intro f hrange
  have hbdd : BddBelow (Set.range (PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation f)) := by
    rw [hrange]
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Nat.cast_nonneg n
  obtain ⟨C, hC⟩ := h.1 f hbdd
  let M : ℕ := max 2 (Nat.ceil (Real.exp ((max C 0 + 1) ^ 2)))
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 2 _
  let T : Finset ℚ := (Finset.range M).image (Nat.cast : ℕ → ℚ)
  have hTcard : T.card = M := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hTmem : ∀ r ∈ T,
      r ∈ Set.range (PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation f) ∧
        |(r : ℝ)| ≤ (M : ℝ) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    constructor
    · rw [hrange]; exact ⟨k, rfl⟩
    · rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
      exact_mod_cast le_of_lt (Finset.mem_range.mp hk)
  have hineq := hC (M : ℝ) hM2 T hTmem
  rw [hTcard] at hineq
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by norm_num) hM2
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (lt_of_lt_of_le (by norm_num) hM2)
  have hsqrt_pos : 0 < Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_pos.mpr hlogM_pos
  have hleC : Real.sqrt (Real.log (M : ℝ)) ≤ C := by
    have hmul : (M : ℝ) * Real.sqrt (Real.log (M : ℝ)) ≤ C * (M : ℝ) := by
      exact (le_div_iff₀ hsqrt_pos).mp hineq
    nlinarith
  have hexp_le : Real.exp ((max C 0 + 1) ^ 2) ≤ (M : ℝ) := by
    calc Real.exp ((max C 0 + 1) ^ 2)
        ≤ (Nat.ceil (Real.exp ((max C 0 + 1) ^ 2)) : ℝ) := Nat.le_ceil _
      _ ≤ (M : ℝ) := by exact_mod_cast le_max_right 2 _
  have hlog_ge : (max C 0 + 1) ^ 2 ≤ Real.log (M : ℝ) := by
    calc (max C 0 + 1) ^ 2
        = Real.log (Real.exp ((max C 0 + 1) ^ 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (M : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
  have hsqrt_ge : max C 0 + 1 ≤ Real.sqrt (Real.log (M : ℝ)) := by
    have hnn : 0 ≤ max C 0 + 1 := by linarith [le_max_right C 0]
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hlog_ge
  linarith [le_max_left C 0]

/-! ## 10. FourTermEquation -/

/-- Non-vacuity witness for `FourTermEquation.OffLines`: for `c = ![1, 1, 1, -3]` and
`x = ![1, 1, 1, 1]` over `ℚ`, all `c_i ≠ 0`, `∑ c_i x_i^N = 0`, and no pair sums to `0`. -/
theorem fourTermEquation_offLines_nonvacuous (N : ℕ) :
    let c : Fin 4 → ℚ := ![1, 1, 1, -3]
    let x : Fin 4 → ℚ := ![1, 1, 1, 1]
    (∀ i, c i ≠ 0) ∧
    ∑ i, c i * x i ^ N = 0 ∧
    ∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_four]
    norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Textbook-equivalence bridge: `FourTermEquation.Statement` yields an `N`-uniform and
`x`-uniform upper bound `B(F, c)` such that `N * logHeight x ≤ B` for every off-line solution
with `7 ≤ N` and `N ≠ 8`. -/
theorem fourTermEquation_implies_uniform_height_bound (h : FourTermEquation.Statement)
    (F : Type) [Field F] [NumberField F] (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) :
    ∃ B : ℝ, ∀ (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ x : Fin 4 → F,
      ∑ i, c i * x i ^ N = 0 →
      (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) →
      (N : ℝ) * Height.logHeight x ≤ B := by
  refine ⟨Height.logHeight c⁻¹ +
    (ack 13 28 * (FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm.count
        fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) =>
          ∃ i, v.valuation F (c i) ≠ 1) +
      ack 13 (Module.finrank ℚ F + 29) * (1 + Real.log |(NumberField.discr F : ℝ)|)), ?_⟩
  intro N hN7 hN8 x hsum hoff
  exact h F N hN7 hN8 c x hc hsum hoff

end Audit.ShardB

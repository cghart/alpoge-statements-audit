import Mathlib
import StatementsOnly.AbcInequalityRationals
import StatementsOnly.SharpMordellConjecture

/-!
# Rung 0: genus-0 `Arithmetic.MilnorWood` → textbook *abc* over `ℚ`

Companion to `Research/RUNG0_MILNOR_WOOD_GAP.md`.  This file contains **no proof holes and no custom
`axiom`**; every unproved mathematical input is passed as an explicit hypothesis.

Contents.

* §0  `TextbookAbcOverQ ε K` — the textbook *abc* inequality, *definitionally* equal to
  `AbcInequalityRationals.AbcStatement.NaturalInequalityAt ε K` (imported, not modified), plus
  its logarithmic (`LineHeightWith`-shaped) form.
* §1  `ArithmeticStepanovOperator ε K` / `ElementaryGenusZeroMilnorWood ε K` — the Rung-0
  elementary lemma: an integer transplant of the polynomial Wronskian `W(a,b) = a b' - a' b`
  from the Mason–Stothers proof, axiomatised by (S0) non-vanishing, (S1) global multiplicity
  drop `abc ∣ W · rad(abc)`, (S2) archimedean budget `W ≤ K · a · b · c^ε`.
* §2  `ElementaryGenusZeroMilnorWood ε K → TextbookAbcOverQ (ε/(1-ε)) (K^(1/(1-ε)))` and the
  exact converse `TextbookAbcOverQ ε K → ElementaryGenusZeroMilnorWood (ε/(1+ε)) (K^(1/(1+ε)))`
  (so the Rung-0 lemma is *equivalent* to *abc*; with `ε = 1/(n+2) ↔ 1/(n+1)` exactly).
* §3  The connection to `AbcInequalityRationals.Statement` (`tower 3 (12 n + 90)`), both ways.
* §4  The function-field shadow over `k[X]` (proved in Mathlib: Mason–Stothers): the polynomial
  Wronskian satisfies the three axioms of §1 with `ε = 0, K = 1` in degree form.
* §5  The obstruction: every additive Leibniz map `ℤ → M` vanishes (`Der(ℤ, M) = 0`), so the
  Wronskian of §4 cannot be formed over `ℤ`.
* §6  Genus-0 degeneration of the Laurent-disc machine of `SharpMordellConjecture.lean`:
  `MarkedHeightAt 0 n r ε B` and `PointHeightAt 0 r ε B` are *trivially true* for `B ≥ 0`,
  `ε ≥ -1`; this is why the source only asserts them for `0 < g`, and why the genus-0 content
  lives in `LineHeightWith`, `DivisorFormsAt 0 n`, `PsiFibre`.
-/

set_option autoImplicit false

namespace Research.Rung0

open AbcInequalityRationals.AbcStatement (naturalRadical NaturalInequalityAt tower)

/-! ## §0 Textbook abc over `ℚ` -/

/-- Textbook *abc* over `ℚ` with exponent `1 + ε` and multiplicative constant `K`. -/
def TextbookAbcOverQ (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- `TextbookAbcOverQ` is *definitionally* the predicate used in
`StatementsOnly/AbcInequalityRationals.lean` (line 17). -/
theorem textbookAbcOverQ_iff_naturalInequalityAt (ε K : ℝ) :
    TextbookAbcOverQ ε K ↔ NaturalInequalityAt ε K := Iff.rfl

lemma naturalRadical_dvd (m : ℕ) : naturalRadical m ∣ m := Nat.prod_primeFactors_dvd m

lemma naturalRadical_pos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- Logarithmic form of textbook *abc*: the shape of `LineHeightWith 3 1 (1+ε) (1+ε) (log K)`
specialised to `F = ℚ`, `Δ = {0, 1, λ}`, `λ = a/c` (see the gap report, §1.3). -/
def LogAbcOverQ (ε logK : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    Real.log c ≤ (1 + ε) * Real.log (naturalRadical (a * b * c)) + logK

theorem textbookAbcOverQ_iff_log (ε K : ℝ) (hK : 0 < K) :
    TextbookAbcOverQ ε K ↔ LogAbcOverQ ε (Real.log K) := by
  constructor
  · intro h a b c ha hb hab hc
    have hc0 : (0 : ℝ) < c := by subst hc; positivity
    have hr : (0 : ℝ) < naturalRadical (a * b * c) := by exact_mod_cast naturalRadical_pos _
    have h1 := Real.log_le_log hc0 (h a b c ha hb hab hc)
    rwa [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_rpow hr, add_comm] at h1
  · intro h a b c ha hb hab hc
    have hc0 : (0 : ℝ) < c := by subst hc; positivity
    have hr : (0 : ℝ) < naturalRadical (a * b * c) := by exact_mod_cast naturalRadical_pos _
    have h1 := h a b c ha hb hab hc
    have hpos : 0 < K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε) :=
      mul_pos hK (Real.rpow_pos_of_pos hr _)
    rw [← Real.log_le_log_iff hc0 hpos, Real.log_mul hK.ne' (Real.rpow_pos_of_pos hr _).ne',
      Real.log_rpow hr]
    linarith

/-! ## §1 The Rung-0 elementary lemma: an arithmetic Stepanov / Wronskian operator -/

/-- **Arithmetic Stepanov (Wronskian) operator** with archimedean loss exponent `ε` and constant
`K`.  For a coprime pair `(a, b)` with `c = a + b` it produces a natural number `W a b` with

* (S0) `W a b ≠ 0`                                 — Mason: `W(a,b) ≠ 0` (λ non-constant);
* (S1) `a b c ∣ W a b · rad(a b c)`               — Mason: `divRadical (a b c) ∣ W(a,b)`,
  i.e. `v_p(W) ≥ v_p(abc) - 1` at **every** prime simultaneously (multiplicity drop by one);
* (S2) `W a b ≤ K · a · b · c^ε`                  — Mason: `deg W ≤ deg a + deg b - 1`.

(S0) is *not* implied by (S1) (`W = 0` satisfies (S1)), exactly as in Mason–Stothers. -/
structure ArithmeticStepanovOperator (ε K : ℝ) where
  W : ℕ → ℕ → ℕ
  ne_zero : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → W a b ≠ 0
  dvd : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    a * b * (a + b) ∣ W a b * naturalRadical (a * b * (a + b))
  size : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (W a b : ℝ) ≤ K * ((a : ℝ) * b) * ((a + b : ℕ) : ℝ) ^ ε

/-- **Rung-0 `ElementaryGenusZeroMilnorWood`**: the genus-0, `F = ℚ`, marked points
`{∞; 0, 1, λ}` specialisation of `Arithmetic.MilnorWood`, stripped to elementary arithmetic. -/
def ElementaryGenusZeroMilnorWood (ε K : ℝ) : Prop := Nonempty (ArithmeticStepanovOperator ε K)

/-! ## §2 Rung-0 lemma ⇔ textbook abc (with exact exponent bookkeeping) -/

/-- **Main reduction.** `ElementaryGenusZeroMilnorWood ε K → TextbookAbcOverQ (ε/(1-ε)) (K^(1/(1-ε)))`
for `ε < 1`.  This is the integer transcription of the four-line Mason–Stothers deduction. -/
theorem textbookAbc_of_elementary {ε K : ℝ} (hε1 : ε < 1)
    (h : ElementaryGenusZeroMilnorWood ε K) :
    TextbookAbcOverQ (ε / (1 - ε)) (K ^ (1 / (1 - ε))) := by
  obtain ⟨Θ⟩ := h
  intro a b c ha hb hab hc
  subst hc
  set r : ℕ := naturalRadical (a * b * (a + b)) with hr_def
  have hr : (0 : ℝ) < r := by exact_mod_cast naturalRadical_pos _
  have hW0 : 0 < Θ.W a b := Nat.pos_of_ne_zero (Θ.ne_zero a b ha hb hab)
  -- (S1) gives `abc ≤ W · r`
  have h1 : ((a * b * (a + b) : ℕ) : ℝ) ≤ (Θ.W a b : ℝ) * r := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hW0 (naturalRadical_pos _)) (Θ.dvd a b ha hb hab)
  have hS2 := Θ.size a b ha hb hab
  set c : ℝ := ((a + b : ℕ) : ℝ) with hc_def
  have hc : 0 < c := by rw [hc_def]; exact_mod_cast (by omega : 0 < a + b)
  have hab0 : (0 : ℝ) < (a : ℝ) * b := by positivity
  -- `a b c ≤ K a b c^ε r`, hence `c ≤ K c^ε r`
  have h2 : (a : ℝ) * b * c ≤ (a * b) * (K * c ^ ε * r) := by
    have : ((a * b * (a + b) : ℕ) : ℝ) = (a : ℝ) * b * c := by rw [hc_def]; push_cast; ring
    rw [← this]
    calc _ ≤ (Θ.W a b : ℝ) * r := h1
      _ ≤ K * ((a : ℝ) * b) * c ^ ε * r := mul_le_mul_of_nonneg_right hS2 hr.le
      _ = _ := by ring
  have h3 : c ≤ K * c ^ ε * r := le_of_mul_le_mul_left (by linarith) hab0
  have hK : 0 < K := by
    by_contra hK; rw [not_lt] at hK
    have : K * c ^ ε * r ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hK (by positivity)) hr.le
    linarith
  -- `c^(1-ε) ≤ K r`
  have h4 : c ^ (1 - ε) ≤ K * r := by
    have hsplit : c = c ^ ε * c ^ (1 - ε) := by
      rw [← Real.rpow_add hc]; simp
    have hcε : 0 < c ^ ε := Real.rpow_pos_of_pos hc ε
    have : c ^ ε * c ^ (1 - ε) ≤ c ^ ε * (K * r) := by
      calc c ^ ε * c ^ (1 - ε) = c := hsplit.symm
        _ ≤ K * c ^ ε * r := h3
        _ = c ^ ε * (K * r) := by ring
    exact le_of_mul_le_mul_left this hcε
  -- raise to the power `1/(1-ε)`
  have hδ : 0 < 1 - ε := by linarith
  have h5 : (c ^ (1 - ε)) ^ (1 / (1 - ε)) ≤ (K * r) ^ (1 / (1 - ε)) :=
    Real.rpow_le_rpow (by positivity) h4 (by positivity)
  rw [← Real.rpow_mul hc.le, mul_one_div_cancel hδ.ne', Real.rpow_one,
    Real.mul_rpow hK.le hr.le] at h5
  have hexp : 1 + ε / (1 - ε) = 1 / (1 - ε) := by field_simp; ring
  rw [hexp]
  exact h5

/-- **Exact converse.** Textbook *abc* `(ε, K)` produces a Rung-0 operator with exponent
`ε/(1+ε)` and constant `K^(1/(1+ε))`, namely `W(a,b) := abc / rad(abc)`.  Hence the Rung-0
interface carries *exactly* the content of *abc*: it is minimal, and all the difficulty is in
constructing `W` by a mechanism that does not already know `rad(abc)` (gap report, §3). -/
theorem elementary_of_textbookAbc {ε K : ℝ} (hε0 : 0 ≤ ε) (hK : 0 ≤ K)
    (h : TextbookAbcOverQ ε K) :
    ElementaryGenusZeroMilnorWood (ε / (1 + ε)) (K ^ (1 / (1 + ε))) := by
  refine ⟨⟨fun a b => a * b * (a + b) / naturalRadical (a * b * (a + b)), ?_, ?_, ?_⟩⟩
  · intro a b ha hb _
    have hpos : 0 < a * b * (a + b) := by positivity
    exact (Nat.div_pos (Nat.le_of_dvd hpos (naturalRadical_dvd _)) (naturalRadical_pos _)).ne'
  · intro a b _ _ _
    rw [Nat.div_mul_cancel (naturalRadical_dvd _)]
  · intro a b ha hb hab
    set r : ℕ := naturalRadical (a * b * (a + b))
    have hr : (0 : ℝ) < r := by exact_mod_cast naturalRadical_pos _
    have hcast : ((a * b * (a + b) / r : ℕ) : ℝ) = (a : ℝ) * b * ((a + b : ℕ) : ℝ) / r := by
      rw [Nat.cast_div (naturalRadical_dvd _) hr.ne']; push_cast; ring
    rw [hcast]
    set c : ℝ := ((a + b : ℕ) : ℝ) with hc_def
    have hc : 0 < c := by rw [hc_def]; exact_mod_cast (by omega : 0 < a + b)
    have habc := h a b (a + b) ha hb hab rfl
    have hδ : 0 < 1 + ε := by linarith
    -- `c^(1/(1+ε)) ≤ K^(1/(1+ε)) r`
    have h1 : c ^ (1 / (1 + ε)) ≤ K ^ (1 / (1 + ε)) * r := by
      have := Real.rpow_le_rpow hc.le habc (by positivity : (0 : ℝ) ≤ 1 / (1 + ε))
      rwa [Real.mul_rpow hK (by positivity), ← Real.rpow_mul hr.le,
        mul_one_div_cancel hδ.ne', Real.rpow_one] at this
    have hsplit : c = c ^ (1 / (1 + ε)) * c ^ (ε / (1 + ε)) := by
      rw [← Real.rpow_add hc]
      have : 1 / (1 + ε) + ε / (1 + ε) = 1 := by field_simp
      rw [this, Real.rpow_one]
    have hab0 : (0 : ℝ) ≤ (a : ℝ) * b := by positivity
    rw [div_le_iff₀ hr]
    calc (a : ℝ) * b * c = (a * b) * (c ^ (1 / (1 + ε)) * c ^ (ε / (1 + ε))) := by
          rw [← hsplit]
      _ ≤ (a * b) * ((K ^ (1 / (1 + ε)) * r) * c ^ (ε / (1 + ε))) := by
          gcongr
      _ = _ := by ring

/-! ## §3 Connection with `StatementsOnly/AbcInequalityRationals.lean` -/

lemma one_le_tower (h x : ℕ) : 1 ≤ tower (h + 1) x := Nat.one_le_two_pow

/-- Monotonicity of `NaturalInequalityAt` in the constant. -/
lemma naturalInequalityAt_mono {ε K K' : ℝ} (hKK' : K ≤ K') (h : NaturalInequalityAt ε K) :
    NaturalInequalityAt ε K' := by
  intro a b c ha hb hab hc
  exact (h a b c ha hb hab hc).trans
    (mul_le_mul_of_nonneg_right hKK' (Real.rpow_nonneg (by positivity) _))

lemma exponent_shift (n : ℕ) :
    (1 / ((n : ℝ) + 2)) / (1 - 1 / ((n : ℝ) + 2)) = 1 / ((n : ℝ) + 1) := by
  have h1 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [one_sub_div h1, div_div_div_cancel_right₀ h1]
  congr 1; ring

lemma exponent_shift' (n : ℕ) :
    (1 / ((n : ℝ) + 1)) / (1 + 1 / ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 2) := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 1 + 1 / ((n : ℝ) + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
    field_simp; ring
  rw [h2, div_div_div_cancel_right₀ h1]

/-- **Rung 0 ⇒ the repository's rational abc statement.**  If for every `n` the Rung-0 operator
exists with exponent `1/(n+2)` and constant `√(tower 3 (12 n + 90))`, then
`AbcInequalityRationals.Statement` holds. -/
theorem abcInequalityRationals_of_rung0
    (h : ∀ n : ℕ, ElementaryGenusZeroMilnorWood (1 / ((n : ℝ) + 2))
      (Real.sqrt (tower 3 (12 * n + 90) : ℕ))) :
    AbcInequalityRationals.Statement := by
  intro n
  set T : ℝ := ((tower 3 (12 * n + 90) : ℕ) : ℝ) with hT
  have hT1 : (1 : ℝ) ≤ T := by rw [hT]; exact_mod_cast one_le_tower 2 _
  have hε1 : 1 / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have key := textbookAbc_of_elementary hε1 (h n)
  rw [exponent_shift] at key
  refine naturalInequalityAt_mono ?_ key
  -- `√T ^ (1/(1 - 1/(n+2))) ≤ √T ^ 2 = T`
  have hs1 : (1 : ℝ) ≤ Real.sqrt T := Real.one_le_sqrt.mpr hT1
  have hexp : 1 / (1 - 1 / ((n : ℝ) + 2)) ≤ 2 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_le_iff₀ (by rw [sub_pos]; exact hε1)]
    field_simp
    linarith
  calc Real.sqrt T ^ (1 / (1 - 1 / ((n : ℝ) + 2))) ≤ Real.sqrt T ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs1 hexp
    _ = T := by rw [Real.rpow_two, Real.sq_sqrt (by linarith)]

/-- **Converse:** the repository's rational abc statement yields the Rung-0 operator with
exponent `1/(n+2)` and constant `tower 3 (12 n + 90) ^ ((n+1)/(n+2))` (≤ `tower 3 (12n+90)`). -/
theorem rung0_of_abcInequalityRationals (h : AbcInequalityRationals.Statement) (n : ℕ) :
    ElementaryGenusZeroMilnorWood (1 / ((n : ℝ) + 2))
      (((tower 3 (12 * n + 90) : ℕ) : ℝ) ^ (1 / (1 + 1 / ((n : ℝ) + 1)))) := by
  have := elementary_of_textbookAbc (by positivity) (by positivity) (h n)
  rwa [exponent_shift'] at this

/-! ## §4 The function-field shadow over `k[X]` (Mason–Stothers, proved in Mathlib) -/

section FunctionField
open Polynomial UniqueFactorizationMonoid EuclideanDomain

variable {k : Type*} [Field k] [DecidableEq k]

/-- The polynomial Wronskian `W(a,b) = a b' - a' b` satisfies the three axioms of
`ArithmeticStepanovOperator` (in degree form, with `ε = 0`, `K = 1` and the crucial `-1`):
(S1) `divRadical (a b c) ∣ W`, (S2) `deg W < deg a + deg b` when `W ≠ 0`, and the Wronskian is
symmetric under the `S₃` permuting `a, b, c` — which is what makes (S1) hold at `c` too.
(S0) fails only in the degenerate case `a' = b' = c' = 0`. -/
theorem polynomial_wronskian_interface {a b c : k[X]} (hab : IsCoprime a b)
    (hsum : a + b + c = 0) :
    divRadical (a * b * c) ∣ wronskian a b ∧
      (wronskian a b ≠ 0 → (wronskian a b).natDegree < a.natDegree + b.natDegree) ∧
      wronskian a b = wronskian b c ∧ wronskian a b = wronskian c a := by
  have hbc : IsCoprime b c := by
    rw [add_eq_zero_iff_neg_eq] at hsum
    rw [← hsum, IsCoprime.neg_right_iff]
    convert IsCoprime.add_mul_left_right hab.symm 1
    rw [mul_one]
  have hsum' : b + c + a = 0 := by rwa [add_rotate] at hsum
  have hca : IsCoprime c a := by
    rw [add_eq_zero_iff_neg_eq] at hsum'
    rw [← hsum', IsCoprime.neg_right_iff]
    convert IsCoprime.add_mul_left_right hbc.symm 1
    rw [mul_one]
  have wbc : wronskian a b = wronskian b c := wronskian_eq_of_sum_zero hsum
  have wca : wronskian a b = wronskian c a := by
    rw [add_rotate] at hsum
    simpa only [← wbc] using wronskian_eq_of_sum_zero hsum
  refine ⟨?_, natDegree_wronskian_lt_add, wbc, wca⟩
  have adr_dvd_w := divRadical_dvd_wronskian_left a b
  have bdr_dvd_w := divRadical_dvd_wronskian_right a b
  have cdr_dvd_w := divRadical_dvd_wronskian_right b c
  rw [← wbc] at cdr_dvd_w
  rw [divRadical_mul (hca.symm.mul_left hbc), divRadical_mul hab]
  exact (hca.divRadical.symm.mul_left hbc.divRadical).mul_dvd
    (hab.divRadical.mul_dvd adr_dvd_w bdr_dvd_w) cdr_dvd_w

/-- The Rung-0 statement over `ℚ[X]`: Mason–Stothers (Mathlib's `Polynomial.abc`). -/
theorem functionField_rung0 {a b c : ℚ[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (hsum : a + b + c = 0) :
    (natDegree a + 1 ≤ (radical (a * b * c)).natDegree ∧
      natDegree b + 1 ≤ (radical (a * b * c)).natDegree ∧
      natDegree c + 1 ≤ (radical (a * b * c)).natDegree) ∨
      derivative a = 0 ∧ derivative b = 0 ∧ derivative c = 0 :=
  Polynomial.abc ha hb hc hab hsum

end FunctionField

/-! ## §5 The obstruction: there is no derivation on `ℤ` -/

/-- **`Der(ℤ, M) = 0`.** Any additive map `D : ℤ → M` satisfying the Leibniz rule vanishes.
Hence the Wronskian `a b' - a' b` — the operator that proves Mason–Stothers — has no direct
analogue over `ℤ`: an arithmetic Stepanov operator must give up additivity, Leibniz, or the
target `ℤ`-module (gap report, §4). -/
theorem int_derivation_eq_zero {M : Type*} [AddCommGroup M] (D : ℤ →+ M)
    (hD : ∀ x y : ℤ, D (x * y) = x • D y + y • D x) : D = 0 := by
  have h1 : D 1 = 0 := by
    have := hD 1 1
    simp only [mul_one, one_smul] at this
    -- `D 1 = D 1 + D 1`
    exact left_eq_add.mp this
  ext
  simp [h1]

/-- The same obstruction for Mathlib's `Derivation`: every `ℤ`-derivation of `ℤ` is zero. -/
theorem derivation_int_eq_zero {M : Type*} [AddCommGroup M] [Module ℤ M]
    (D : Derivation ℤ ℤ M) : D = 0 := by
  ext n
  have h : (n : ℤ) = n • (1 : ℤ) := by simp
  rw [h, D.map_smul, D.map_one_eq_zero, smul_zero]
  rfl

/-! ## §6 Genus-0 degeneration of the Laurent-disc machine -/

section GenusZero
open SharpMordellConjecture.Arithmetic.MilnorWood NumberField Module
open scoped LaurentSeries

variable {F : Type} [Field F]

/-- At `g = 0` the "integral Laurent combination" clause of `IsMarkedDisc` (`k ∈ Icc 0 0`) is
witnessed by the constant `1`, so `IsMarkedDisc 0` only constrains the rescaling `μ`. -/
theorem isMarkedDisc_zero_iff {E : Type} [Field E] [Algebra F E] {n : ℕ}
    {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ)
    (ι : A →ₐ[F] E⸨X⸩) (μ : E) :
    IsMarkedDisc 0 χ v ι μ ↔ μ ≠ 0 ∧ ∀ f : A, (ι f).order = f.1.order ∧
      (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff := by
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    refine ⟨Finsupp.single 1 1, 1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finsupp.sum_single_index (by simp)]; simp
    · simp
    · simp
    · intro m
      by_cases hm : m = 0
      · subst hm; simp
      · simp [HahnSeries.coeff_one, hm]
    · intro i
      rw [Finsupp.sum_single_index (by simp)]; simp

/-- Same for `IsDisc 0`. -/
theorem isDisc_zero_iff {E : Type} [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩}
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) :
    IsDisc 0 v ι μ ↔ μ ≠ 0 ∧ ∀ f : A, (ι f).order = f.1.order ∧
      (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff := by
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    refine ⟨1, ?_, ?_, ?_, ?_⟩
    · have : (1 : E⸨X⸩) = ι 1 := (map_one ι).symm
      rw [this]; exact Submodule.subset_span ⟨1, rfl⟩
    · simp
    · simp
    · intro m
      by_cases hm : m = 0
      · subst hm; simp
      · simp [HahnSeries.coeff_one, hm]

lemma primeSum_nonneg [NumberField F] (S : Set (FinitePlace F)) : 0 ≤ primeSum S := by
  unfold primeSum
  refine finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_nonneg ?_
  have : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

lemma log_abs_discr_nonneg [NumberField F] : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]; exact_mod_cast this

/-- **Genus-0 vacuity of `MarkedHeightAt`** (`SharpMordellConjecture.lean`, lines 160–163):
for `B ≥ 0`, `ε ≥ -1` it holds trivially (take `E = F`, `ι = A.val`, all radii `1`).  So the
Laurent-disc capacity contributes nothing at `g = 0`; `PairHeightWith` (line 200) rightly
requires `0 < g`. -/
theorem markedHeightAt_zero (n r : ℕ) (ε B : ℝ) (hε : -1 ≤ ε) (hB : 0 ≤ B) :
    MarkedHeightAt 0 n r ε B := by
  intro F _ _ _ A χ S _ _ _
  have hdisc : ∀ v : AbsoluteValue F ℝ, ∃ ι : A →ₐ[F] F⸨X⸩, IsMarkedDisc 0 χ v ι 1 := fun v =>
    ⟨A.val, (isMarkedDisc_zero_iff χ v A.val 1).mpr ⟨one_ne_zero, fun f => ⟨rfl, by simp⟩⟩⟩
  refine ⟨F, inferInstance, inferInstance, Algebra.id F, fun _ => 1, fun _ => 1,
    fun v => hdisc v.1, fun v => hdisc v.1, by simp, ?_⟩
  have h0 : 0 ≤ (1 + ε) * (primeSum (S : Set (FinitePlace F)) +
      Real.log |(NumberField.discr F : ℝ)|) + B :=
    add_nonneg (mul_nonneg (by linarith) (add_nonneg (primeSum_nonneg _) log_abs_discr_nonneg)) hB
  simpa using h0

/-- **Genus-0 vacuity of `PointHeightAt`** (lines 62–64), same proof with `IsDisc`. -/
theorem pointHeightAt_zero (r : ℕ) (ε B : ℝ) (hε : -1 ≤ ε) (hB : 0 ≤ B) :
    PointHeightAt 0 r ε B := by
  intro F _ _ _ A S _ _
  have hdisc : ∀ v : AbsoluteValue F ℝ, ∃ ι : A →ₐ[F] F⸨X⸩, IsDisc 0 v ι 1 := fun v =>
    ⟨A.val, (isDisc_zero_iff v A.val 1).mpr ⟨one_ne_zero, fun f => ⟨rfl, by simp⟩⟩⟩
  refine ⟨F, inferInstance, inferInstance, Algebra.id F, fun _ => 1, fun _ => 1,
    fun v => hdisc v.1, fun v => hdisc v.1, by simp, ?_⟩
  have h0 : 0 ≤ (1 + ε) * (primeSum (S : Set (FinitePlace F)) +
      Real.log |(NumberField.discr F : ℝ)|) + B :=
    add_nonneg (mul_nonneg (by linarith) (add_nonneg (primeSum_nonneg _) log_abs_discr_nonneg)) hB
  simpa using h0

end GenusZero

end Research.Rung0

/-! ## Axiom audit (expected: only `propext`, `Classical.choice`, `Quot.sound`) -/

#print axioms Research.Rung0.textbookAbcOverQ_iff_naturalInequalityAt
#print axioms Research.Rung0.textbookAbcOverQ_iff_log
#print axioms Research.Rung0.textbookAbc_of_elementary
#print axioms Research.Rung0.elementary_of_textbookAbc
#print axioms Research.Rung0.abcInequalityRationals_of_rung0
#print axioms Research.Rung0.rung0_of_abcInequalityRationals
#print axioms Research.Rung0.polynomial_wronskian_interface
#print axioms Research.Rung0.functionField_rung0
#print axioms Research.Rung0.int_derivation_eq_zero
#print axioms Research.Rung0.derivation_int_eq_zero
#print axioms Research.Rung0.isMarkedDisc_zero_iff
#print axioms Research.Rung0.isDisc_zero_iff
#print axioms Research.Rung0.markedHeightAt_zero
#print axioms Research.Rung0.pointHeightAt_zero

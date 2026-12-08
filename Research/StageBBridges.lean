import Mathlib
import StatementsOnly.AbcInequalityRationals
import StatementsOnly.ExtendedRiemannHypothesis
import Research.Rung0AbcSkeleton
import Reductions.Analytic.EulerProduct

/-!
# Stage B, Gate B0: verified Lean bridges

Companion to `Research/STAGE_B_BRIEF.md` (§1) and `Research/STAGE_A_SYNTHESIS.md` (§4–§5).
No proof holes, no custom `axiom`, no `native_decide`; every unproved mathematical input is an
explicit hypothesis.

## B0.1 — `PerPrimeTwistedStepanov` over number fields ⇒ textbook *abc*

`TwistedStepanovCertificate ε K a b` formalizes Candidate 1 (§4, Statement C1) for one coprime
pair `(a, b)`, `c = a + b`: a number field `E`, **one fixed global** `G ∈ Eˣ`, a weight `w > 0`, and

* `(C1-∞)` `∑_{σ : E → ℂ} log ‖σ G‖ ≤ [E:ℚ] · w · (log (a b) + ε log c + log K)`;
* `(C1-p)` for every prime `p ∣ abc`: a prime-dependent refactoring `G = G_p · R_p` **of the same
  `G`** (an equation in `E`; this is how K-SS is enforced) with a local "Frobenius" bound on
  `∑_{𝔭 ∣ p} log |G_p|_𝔭` and a local ratio budget on `∑_{𝔭 ∣ p} log |R_p|_𝔭`, which add up to
  `∑_{𝔭 ∣ p} log |G|_𝔭 ≤ -[E:ℚ] · w · (v_p(abc) - 1) · log p`;
* `(C1-int)` `|G|_𝔭 ≤ 1` for every finite place `𝔭` of `E` above no prime dividing `abc`.

The places are Mathlib's `NumberField.FinitePlace E` (normalized absolute values
`|x|_𝔭 = N𝔭^{-v_𝔭(x)}`), and `𝔭 ∣ p` means `p ∈ 𝔭`. The proof uses the field norm
`N_{E/ℚ}(G) ∈ ℚˣ`: `∏_σ σ G = N(G)` (archimedean side) and `∏_𝔭 |G|_𝔭 = |N(G)|⁻¹` (the finite half
of the product formula, `NumberField.FinitePlace.prod_eq_inv_abs_norm`), plus the partition of the
finite places by residue characteristic. Result:

* `certificate_bound`: `c ≤ K · c^ε · rad(abc)`;
* `elementary_of_perPrimeTwistedStepanov`: `PerPrimeTwistedStepanov ε K` ⇒ the Rung-0 interface
  `ElementaryGenusZeroMilnorWood ε K` (with `W = abc / rad(abc)`);
* `textbookAbc_of_perPrimeTwistedStepanov`:
  `⇒ TextbookAbcOverQ (ε / (1 - ε)) (K ^ (1 / (1 - ε)))`;
* `abcInequalityRationals_of_perPrimeTwistedStepanov`: tower parameters
  `ε = 1/(n+2)`, `K = √(tower 3 (12 n + 90))` ⇒ `AbcInequalityRationals.Statement`;
* `perPrimeTwistedStepanov_of_elementary` (specialization `E = ℚ`, `G = W ∈ ℤ`, `w = 1`,
  `G_p = G`, `R_p = 1`): the Rung-0 interface is exactly the `E = ℚ` case, so C1 generalizes it,
  and `perPrimeTwistedStepanov_iff_elementary` records the equivalence.

## B0.2 — `DirichletGRH` ⇒ `ExtendedRiemannHypothesis` for abelian factorizations

* `DirichletGRH`: `(s - 1) ζ(s)` and `L(s, χ)` (`χ ≠ 1`) have entire extensions (agreeing with
  the Dirichlet series on `1 < re s`) all of whose zeros in `0 < re s` lie on `re s = 1/2`.
* `dirichletGRH_of_dirichletLZerosOnLine`: `grh-lean`'s statement `DirichletLZerosOnLine`
  (copied verbatim from `grh-lean/grh/src/Statements.lean`) implies `DirichletGRH`
  (using Mathlib's continuation and the non-vanishing on `re s ≥ 1`).
* `erhFor_of_dirichletGRH`: if `ζ_F(s) = ζ(s) ∏_i L(s, χ_i)` on `1 < re s` (finitely many
  nontrivial `χ_i`), then `DirichletGRH` gives the *exact* `ExtendedRiemannHypothesis` conclusion
  for `F`.
* `dirichletFactorizationRat` / `erhFor_rat_of_dirichletGRH` / `erhFor_of_ringEquiv_rat`:
  the factorization is unconditional for `ℚ` (and every field isomorphic to `ℚ`).
* `dirichletFactorization_of_eulerFactors` / `erhFor_of_eulerFactors`: the quadratic/cyclotomic
  case is reduced to the prime-by-prime Euler-factor identity (the splitting law of `p` in `F`),
  via the Dedekind Euler product of `Reductions/Analytic/EulerProduct.lean`, grouped by residue
  characteristic, and Mathlib's Euler products for `ζ` and `L(s, χ)`. The splitting law itself is
  the only missing input (not available in Mathlib v4.36 for general quadratic/cyclotomic `F`).
-/

set_option autoImplicit false

namespace Research.StageB

open NumberField Module
open AbcInequalityRationals.AbcStatement (naturalRadical tower)
open Research.Rung0

/-! ## B0.1 Number-field per-prime twisted Stepanov ⇒ textbook abc -/

section TwistedStepanov

variable {E : Type} [Field E] [NumberField E]

/-- The finite places `𝔭` of `E` above the rational prime `p` (`p ∈ 𝔭`). -/
def placesOver (E : Type) [Field E] [NumberField E] (p : ℕ) : Set (FinitePlace E) :=
  {v | ((p : 𝓞 E)) ∈ v.maximalIdeal.asIdeal}

/-- A finite place lies over at most one rational prime. -/
lemma eq_of_mem_placesOver {v : FinitePlace E} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hvp : v ∈ placesOver E p) (hvq : v ∈ placesOver E q) : p = q := by
  by_contra hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  obtain ⟨u, t, hut⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have h1 : (1 : 𝓞 E) ∈ v.maximalIdeal.asIdeal := by
    have h := congrArg (Int.cast : ℤ → 𝓞 E) hut
    push_cast at h
    rw [← h]
    exact add_mem (Ideal.mul_mem_left _ _ hvp) (Ideal.mul_mem_left _ _ hvq)
  exact v.maximalIdeal.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- `x ↦ log |x|_𝔭` has finite support for `x ≠ 0`. -/
lemma support_log_finite {x : E} (hx : x ≠ 0) :
    (Function.support fun v : FinitePlace E => Real.log (v x)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset ?_
  intro v hv
  simp only [Function.mem_support, Function.mem_mulSupport] at hv ⊢
  intro h1
  exact hv (by rw [h1, Real.log_one])

/-- Archimedean side: `∑_σ log ‖σ x‖ = log |N_{E/ℚ} x|`. -/
lemma sum_log_embeddings {x : E} (hx : x ≠ 0) :
    ∑ σ : E →ₐ[ℚ] ℂ, Real.log ‖σ x‖ = Real.log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← Real.log_prod]
  · rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ x]
    congr 1
    rw [eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  · intro σ _
    simpa using hx

/-- Finite side of the product formula: `∑_𝔭 log |x|_𝔭 = -log |N_{E/ℚ} x|`. -/
lemma finsum_log_finitePlace {x : E} (hx : x ≠ 0) :
    ∑ᶠ v : FinitePlace E, Real.log (v x) = -Real.log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← Real.log_finprod (fun v => FinitePlace.pos_iff.mpr hx),
    FinitePlace.prod_eq_inv_abs_norm hx, Rat.cast_inv, Real.log_inv, Rat.cast_abs]

/-- Partition of the finite places by residue characteristic: if `f ≤ 0` on the places above no
prime of `T`, then `∑_𝔭 f ≤ ∑_{p ∈ T} ∑_{𝔭 ∣ p} f`. -/
lemma finsum_le_sum_placesOver (f : FinitePlace E → ℝ) (hf : (Function.support f).Finite)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (hout : ∀ v, (∀ p ∈ T, v ∉ placesOver E p) → f v ≤ 0) :
    ∑ᶠ v, f v ≤ ∑ p ∈ T, ∑ᶠ v ∈ placesOver E p, f v := by
  classical
  set U := hf.toFinset with hU
  have hsum : ∑ᶠ v, f v = ∑ v ∈ U, f v :=
    finsum_eq_sum_of_support_subset f (by simp [U])
  have hloc : ∀ p, ∑ᶠ v ∈ placesOver E p, f v = ∑ v ∈ U.filter (· ∈ placesOver E p), f v := by
    intro p
    apply finsum_cond_eq_sum_of_cond_iff
    intro v hv
    simp [U, hv]
  rw [hsum, Finset.sum_congr rfl (fun p _ => hloc p),
    ← Finset.sum_filter_add_sum_filter_not U (fun v => ∃ p ∈ T, v ∈ placesOver E p)]
  have hrest : ∑ v ∈ U.filter (fun v => ¬ ∃ p ∈ T, v ∈ placesOver E p), f v ≤ 0 := by
    apply Finset.sum_nonpos
    intro v hv
    rw [Finset.mem_filter] at hv
    exact hout v (fun p hp hvp => hv.2 ⟨p, hp, hvp⟩)
  have hbu : U.filter (fun v => ∃ p ∈ T, v ∈ placesOver E p) =
      T.biUnion (fun p => U.filter (· ∈ placesOver E p)) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hv, p, hp, hvp⟩; exact ⟨p, hp, hv, hvp⟩
    · rintro ⟨p, hp, hv, hvp⟩; exact ⟨hv, p, hp, hvp⟩
  have hdisj : (T : Set ℕ).PairwiseDisjoint (fun p => U.filter (· ∈ placesOver E p)) := by
    intro p hp q hq hpq
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvp hvq
    rw [Finset.mem_filter] at hvp hvq
    exact hpq (eq_of_mem_placesOver (hT p hp) (hT q hq) hvp.2 hvq.2)
  rw [hbu, Finset.sum_biUnion hdisj]
  linarith

/-- `log m - log rad m = ∑_{p ∣ m} (v_p(m) - 1) log p`. -/
lemma sum_factorization_sub_one_mul_log {m : ℕ} (hm : 0 < m) :
    ∑ p ∈ m.primeFactors, ((m.factorization p : ℝ) - 1) * Real.log p =
      Real.log m - Real.log (naturalRadical m) := by
  have hlogm : Real.log m = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log p := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm.ne']
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
  have hlogr : Real.log (naturalRadical m) = ∑ p ∈ m.primeFactors, Real.log p := by
    rw [naturalRadical, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [hlogm, hlogr, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **Statement C1 for one coprime pair** `(a, b)`, `c = a + b` (Stage A synthesis §4,
Candidate 1). `G` is a single global element of the number field `E`; for each prime `p` the
local bound is proved for a `p`-dependent refactoring `G = G_p * R_p` of the **same** `G`
(K-SS), with one common archimedean multiplier. -/
structure TwistedStepanovCertificate (ε K : ℝ) (a b : ℕ) where
  /-- The auxiliary number field. -/
  E : Type
  [instField : Field E]
  [instNumberField : NumberField E]
  /-- The single fixed global element. -/
  G : E
  G_ne_zero : G ≠ 0
  /-- The weight `w`. -/
  wt : ℝ
  wt_pos : 0 < wt
  /-- `(C1-∞)`: one archimedean budget, for all embeddings. -/
  arch : ∑ σ : E →ₐ[ℚ] ℂ, Real.log ‖σ G‖ ≤
    (finrank ℚ E : ℝ) * wt * (Real.log ((a : ℝ) * b) + ε * Real.log ((a + b : ℕ) : ℝ) +
      Real.log K)
  /-- The prime-dependent local factor `G_p` (e.g. controlled by a Frobenius congruence). -/
  localFactor : ℕ → E
  /-- The prime-dependent ratio `R_p`. -/
  ratio : ℕ → E
  /-- K-SS: every refactoring is of the **same** global `G`, as an identity in `E`. -/
  refactor : ∀ p, G = localFactor p * ratio p
  /-- The local ratio budget at `p`. -/
  budget : ℕ → ℝ
  /-- `(C1-p)`, local Frobenius half: bound on `∑_{𝔭 ∣ p} log |G_p|_𝔭`. -/
  frobenius : ∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) →
    ∑ᶠ v ∈ placesOver E p, Real.log (v (localFactor p)) ≤
      -((finrank ℚ E : ℝ) * wt * (((a * b * (a + b)).factorization p : ℝ) - 1) *
        Real.log p) - budget p
  /-- `(C1-p)`, ratio half: `∑_{𝔭 ∣ p} log |R_p|_𝔭 ≤ budget p`. -/
  ratio_le : ∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) →
    ∑ᶠ v ∈ placesOver E p, Real.log (v (ratio p)) ≤ budget p
  /-- `(C1-int)`: `|G|_𝔭 ≤ 1` at every finite place above no prime dividing `abc`. -/
  integral : ∀ v : FinitePlace E,
    (∀ p ∈ (a * b * (a + b)).primeFactors, v ∉ placesOver E p) → v G ≤ 1

attribute [instance] TwistedStepanovCertificate.instField
  TwistedStepanovCertificate.instNumberField

/-- **`PerPrimeTwistedStepanov ε K`**: every coprime pair has a C1 certificate. -/
def PerPrimeTwistedStepanov (ε K : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → Nonempty (TwistedStepanovCertificate ε K a b)

/-- The refactoring `G = G_p R_p` adds up: `∑_{𝔭∣p} log|G|_𝔭 ≤ -[E:ℚ] w (v_p(abc) - 1) log p`. -/
lemma TwistedStepanovCertificate.local_bound {ε K : ℝ} {a b : ℕ}
    (C : TwistedStepanovCertificate ε K a b) {p : ℕ} (hp : p.Prime) (hpd : p ∣ a * b * (a + b)) :
    ∑ᶠ v ∈ placesOver C.E p, Real.log (v C.G) ≤
      -((finrank ℚ C.E : ℝ) * C.wt * (((a * b * (a + b)).factorization p : ℝ) - 1) *
        Real.log p) := by
  have hG := C.G_ne_zero
  have hGp : C.localFactor p ≠ 0 := by
    intro h; apply hG; rw [C.refactor p, h, zero_mul]
  have hRp : C.ratio p ≠ 0 := by
    intro h; apply hG; rw [C.refactor p, h, mul_zero]
  have hsplit : ∀ v : FinitePlace C.E, Real.log (v C.G) =
      Real.log (v (C.localFactor p)) + Real.log (v (C.ratio p)) := by
    intro v
    rw [C.refactor p, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr hGp).ne'
      (FinitePlace.pos_iff.mpr hRp).ne']
  rw [finsum_mem_congr rfl (fun v _ => hsplit v),
    finsum_mem_add_distrib' ((support_log_finite hGp).subset Set.inter_subset_right)
      ((support_log_finite hRp).subset Set.inter_subset_right)]
  linarith [C.frobenius p hp hpd, C.ratio_le p hp hpd]

/-- **Key inequality of Candidate 1.** A certificate for `(a, b)` gives `c ≤ K · c^ε · rad(abc)`
(field norm + product formula over `ℚ`, then divide by `[E:ℚ] · w`). -/
theorem certificate_bound {ε K : ℝ} (hK : 0 < K) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (C : TwistedStepanovCertificate ε K a b) :
    ((a + b : ℕ) : ℝ) ≤ K * ((a + b : ℕ) : ℝ) ^ ε * naturalRadical (a * b * (a + b)) := by
  set m : ℕ := a * b * (a + b) with hm_def
  have hm : 0 < m := by positivity
  have hG := C.G_ne_zero
  set d : ℝ := (finrank ℚ C.E : ℝ) with hd_def
  have hd : 0 < d := by rw [hd_def]; exact_mod_cast Module.finrank_pos
  have hdw : 0 < d * C.wt := mul_pos hd C.wt_pos
  set N : ℝ := Real.log |(Algebra.norm ℚ C.G : ℝ)| with hN
  -- archimedean side
  have harch : N ≤ d * C.wt * (Real.log ((a : ℝ) * b) + ε * Real.log ((a + b : ℕ) : ℝ) +
      Real.log K) := by
    rw [hN, ← sum_log_embeddings hG]; exact C.arch
  -- finite side
  have hfin : -N ≤ ∑ p ∈ m.primeFactors,
      -(d * C.wt * ((m.factorization p : ℝ) - 1) * Real.log p) := by
    rw [hN, ← finsum_log_finitePlace hG]
    refine (finsum_le_sum_placesOver _ (support_log_finite hG) m.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) ?_).trans ?_
    · intro v hv
      exact Real.log_nonpos (apply_nonneg v _) (C.integral v hv)
    · refine Finset.sum_le_sum fun p hp => ?_
      exact C.local_bound (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hsum : ∑ p ∈ m.primeFactors, -(d * C.wt * ((m.factorization p : ℝ) - 1) * Real.log p) =
      -(d * C.wt * (Real.log m - Real.log (naturalRadical m))) := by
    rw [← sum_factorization_sub_one_mul_log hm, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hsum] at hfin
  have h1 : Real.log m - Real.log (naturalRadical m) ≤
      Real.log ((a : ℝ) * b) + ε * Real.log ((a + b : ℕ) : ℝ) + Real.log K := by
    have : d * C.wt * (Real.log m - Real.log (naturalRadical m)) ≤
        d * C.wt * (Real.log ((a : ℝ) * b) + ε * Real.log ((a + b : ℕ) : ℝ) + Real.log K) := by
      linarith
    exact le_of_mul_le_mul_left this hdw
  set c : ℝ := ((a + b : ℕ) : ℝ) with hc_def
  have hc : 0 < c := by rw [hc_def]; exact_mod_cast (by omega : 0 < a + b)
  have hab : (0 : ℝ) < (a : ℝ) * b := by positivity
  have hr : (0 : ℝ) < naturalRadical m := by exact_mod_cast naturalRadical_pos m
  have hlogm : Real.log m = Real.log ((a : ℝ) * b) + Real.log c := by
    have : (m : ℝ) = (a : ℝ) * b * c := by rw [hm_def, hc_def]; push_cast; ring
    rw [this, Real.log_mul hab.ne' hc.ne']
  have h2 : Real.log c ≤ Real.log (K * c ^ ε * naturalRadical m) := by
    rw [Real.log_mul (by positivity) hr.ne', Real.log_mul hK.ne' (by positivity),
      Real.log_rpow hc]
    linarith
  exact (Real.log_le_log_iff hc (by positivity)).mp h2

/-- **B0.1, interface form.** `PerPrimeTwistedStepanov ε K` yields the Rung-0 elementary
operator (`W = abc / rad(abc)`), i.e. the number-field C1 interface implies the `ℚ`-interface. -/
theorem elementary_of_perPrimeTwistedStepanov {ε K : ℝ} (hK : 0 < K)
    (h : PerPrimeTwistedStepanov ε K) : ElementaryGenusZeroMilnorWood ε K := by
  refine ⟨⟨fun a b => a * b * (a + b) / naturalRadical (a * b * (a + b)), ?_, ?_, ?_⟩⟩
  · intro a b ha hb _
    have hpos : 0 < a * b * (a + b) := by positivity
    exact (Nat.div_pos (Nat.le_of_dvd hpos (naturalRadical_dvd _)) (naturalRadical_pos _)).ne'
  · intro a b _ _ _
    rw [Nat.div_mul_cancel (naturalRadical_dvd _)]
  · intro a b ha hb hab
    obtain ⟨C⟩ := h a b ha hb hab
    have key := certificate_bound hK ha hb C
    set r : ℕ := naturalRadical (a * b * (a + b))
    have hr : (0 : ℝ) < r := by exact_mod_cast naturalRadical_pos _
    have hcast : ((a * b * (a + b) / r : ℕ) : ℝ) = (a : ℝ) * b * ((a + b : ℕ) : ℝ) / r := by
      rw [Nat.cast_div (naturalRadical_dvd _) hr.ne']; push_cast; ring
    rw [hcast, div_le_iff₀ hr]
    have hab0 : (0 : ℝ) ≤ (a : ℝ) * b := by positivity
    calc (a : ℝ) * b * ((a + b : ℕ) : ℝ)
        ≤ (a * b) * (K * ((a + b : ℕ) : ℝ) ^ ε * r) := mul_le_mul_of_nonneg_left key hab0
      _ = _ := by ring

/-- **B0.1.** `PerPrimeTwistedStepanov ε K ⇒ TextbookAbcOverQ (ε/(1-ε)) (K^(1/(1-ε)))`. -/
theorem textbookAbc_of_perPrimeTwistedStepanov {ε K : ℝ} (hε1 : ε < 1) (hK : 0 < K)
    (h : PerPrimeTwistedStepanov ε K) :
    TextbookAbcOverQ (ε / (1 - ε)) (K ^ (1 / (1 - ε))) :=
  textbookAbc_of_elementary hε1 (elementary_of_perPrimeTwistedStepanov hK h)

/-- **B0.1, tower parameters.** C1 certificates with `ε = 1/(n+2)` and
`K = √(tower 3 (12 n + 90))` for every `n` give `AbcInequalityRationals.Statement`. -/
theorem abcInequalityRationals_of_perPrimeTwistedStepanov
    (h : ∀ n : ℕ, PerPrimeTwistedStepanov (1 / ((n : ℝ) + 2))
      (Real.sqrt (tower 3 (12 * n + 90) : ℕ))) :
    AbcInequalityRationals.Statement := by
  refine abcInequalityRationals_of_rung0 fun n => elementary_of_perPrimeTwistedStepanov ?_ (h n)
  apply Real.sqrt_pos.mpr
  exact_mod_cast (one_le_tower 2 _)


/-! ### Specialization: rational-integer `G` (in particular `E = ℚ`, `w = 1`) -/

/-- If `p ∈ 𝔭` and `m` is coprime to `p`, then `|m|_𝔭 = 1`. -/
lemma apply_natCast_eq_one_of_coprime {v : FinitePlace E} {p m : ℕ}
    (hv : v ∈ placesOver E p) (hcop : Nat.Coprime p m) : v (m : E) = 1 := by
  rw [← FinitePlace.norm_embedding_eq v, show (m : E) = algebraMap (𝓞 E) E (m : 𝓞 E) by simp,
    FinitePlace.norm_eq_one_iff_notMem]
  intro hm
  obtain ⟨u, t, hut⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have h1 : (1 : 𝓞 E) ∈ v.maximalIdeal.asIdeal := by
    have h := congrArg (Int.cast : ℤ → 𝓞 E) hut
    push_cast at h
    rw [← h]
    exact add_mem (Ideal.mul_mem_left _ _ hv) (Ideal.mul_mem_left _ _ hm)
  exact v.maximalIdeal.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- `|n|_𝔭 ≤ 1` for natural numbers. -/
lemma apply_natCast_le_one (v : FinitePlace E) (n : ℕ) : v (n : E) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq v, show (n : E) = algebraMap (𝓞 E) E (n : 𝓞 E) by simp]
  exact FinitePlace.norm_le_one ..

/-- `∑_{𝔭 ∣ p} log |p|_𝔭 = -[E:ℚ] log p`. -/
lemma finsum_placesOver_log_prime {p : ℕ} (hp : p.Prime) :
    ∑ᶠ v ∈ placesOver E p, Real.log (v (p : E)) = -((finrank ℚ E : ℝ) * Real.log p) := by
  have hp0 : (p : E) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [finsum_mem_inter_support_eq' _ (placesOver E p) Set.univ, finsum_mem_univ]
  · rw [finsum_log_finitePlace hp0, show (p : E) = algebraMap ℚ E (p : ℚ) by simp,
      Algebra.norm_algebraMap]
    push_cast
    rw [abs_of_nonneg (by positivity), Real.log_pow]
  · intro v hv
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    by_contra hvp
    apply hv
    rw [← FinitePlace.norm_embedding_eq v, show (p : E) = algebraMap (𝓞 E) E (p : 𝓞 E) by simp,
      (FinitePlace.norm_eq_one_iff_notMem ..).mpr hvp, Real.log_one]

/-- `∑_{𝔭 ∣ p} log |n|_𝔭 = -[E:ℚ] v_p(n) log p` for `n ∈ ℕ`, `n ≠ 0`. -/
lemma finsum_placesOver_log_natCast {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ∑ᶠ v ∈ placesOver E p, Real.log (v (n : E)) =
      -((finrank ℚ E : ℝ) * n.factorization p * Real.log p) := by
  have hp0 : (p : E) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hloc : ∀ v ∈ placesOver E p,
      Real.log (v (n : E)) = (n.factorization p : ℝ) * Real.log (v (p : E)) := by
    intro v hv
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
    rw [Nat.cast_mul, map_mul, apply_natCast_eq_one_of_coprime hv (Nat.coprime_ordCompl hp hn),
      mul_one, Nat.cast_pow, map_pow, Real.log_pow]
  rw [finsum_mem_congr rfl hloc, ← mul_finsum_mem, finsum_placesOver_log_prime hp]
  ring

/-- `v_p(abc) - 1 ≤ v_p(W)` whenever `abc ∣ W · rad(abc)`. -/
lemma factorization_sub_one_le {m W : ℕ} (hW : W ≠ 0) (hdvd : m ∣ W * naturalRadical m)
    (p : ℕ) : m.factorization p ≤ W.factorization p + 1 := by
  have hr : naturalRadical m ≠ 0 := (naturalRadical_pos m).ne'
  have h1 := (Nat.factorization_le_iff_dvd (by
    rintro rfl; rw [zero_dvd_iff, mul_eq_zero] at hdvd; exact hdvd.elim hW hr)
    (mul_ne_zero hW hr)).mpr hdvd p
  rw [Nat.factorization_mul hW hr, Finsupp.add_apply] at h1
  have h2 : (naturalRadical m).factorization p ≤ 1 :=
    (Nat.squarefree_prod_primeFactors m).natFactorization_le_one p
  omega

/-- **Specialization `E = ℚ`, `w = 1`.** A Rung-0 operator `W` gives C1 certificates with
`E = ℚ`, `G = W(a, b)`, `w = 1`, `G_p = G`, `R_p = 1`, budget `0`. -/
theorem perPrimeTwistedStepanov_of_elementary {ε K : ℝ} (h : ElementaryGenusZeroMilnorWood ε K) :
    PerPrimeTwistedStepanov ε K := by
  obtain ⟨Θ⟩ := h
  intro a b ha hb hab
  have hW : Θ.W a b ≠ 0 := Θ.ne_zero a b ha hb hab
  have hGq : ((Θ.W a b : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hW
  have hS2 := Θ.size a b ha hb hab
  set c : ℝ := ((a + b : ℕ) : ℝ) with hc_def
  have hc : 0 < c := by rw [hc_def]; exact_mod_cast (by omega : 0 < a + b)
  have habR : (0 : ℝ) < (a : ℝ) * b := by positivity
  have hWpos : (0 : ℝ) < Θ.W a b := by exact_mod_cast Nat.pos_of_ne_zero hW
  have hK : 0 < K := by
    by_contra hK; rw [not_lt] at hK
    have : K * ((a : ℝ) * b) * c ^ ε ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hK habR.le) (by positivity)
    linarith
  refine ⟨{
    E := ℚ
    G := ((Θ.W a b : ℕ) : ℚ)
    G_ne_zero := hGq
    wt := 1
    wt_pos := one_pos
    arch := ?_
    localFactor := fun _ => ((Θ.W a b : ℕ) : ℚ)
    ratio := fun _ => 1
    refactor := fun _ => (mul_one _).symm
    budget := fun _ => 0
    frobenius := ?_
    ratio_le := ?_
    integral := ?_ }⟩
  · rw [sum_log_embeddings hGq, Algebra.norm_self, MonoidHom.id_apply, Module.finrank_self]
    push_cast
    rw [abs_of_nonneg hWpos.le, one_mul, one_mul]
    have := Real.log_le_log hWpos hS2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hK.ne' habR.ne',
      Real.log_rpow hc] at this
    have hc' : c = (a : ℝ) + b := by rw [hc_def]; push_cast; ring
    rw [hc'] at this
    linarith
  · intro p hp _
    rw [finsum_placesOver_log_natCast hp hW, Module.finrank_self]
    have h1 := factorization_sub_one_le hW (Θ.dvd a b ha hb hab) p
    have h2 : ((a * b * (a + b)).factorization p : ℝ) - 1 ≤ (Θ.W a b).factorization p := by
      have : ((a * b * (a + b)).factorization p : ℝ) ≤ (Θ.W a b).factorization p + 1 := by
        exact_mod_cast h1
      linarith
    have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    push_cast
    nlinarith
  · intro p _ _
    simp
  · intro v _
    exact apply_natCast_le_one v _

/-- **`E = ℚ` recovers the Rung-0 interface exactly**: for `K > 0`,
`PerPrimeTwistedStepanov ε K ↔ ElementaryGenusZeroMilnorWood ε K`. -/
theorem perPrimeTwistedStepanov_iff_elementary {ε K : ℝ} (hK : 0 < K) :
    PerPrimeTwistedStepanov ε K ↔ ElementaryGenusZeroMilnorWood ε K :=
  ⟨elementary_of_perPrimeTwistedStepanov hK, perPrimeTwistedStepanov_of_elementary⟩

/-- Hence C1 is also *equivalent* to textbook abc (with the Rung-0 exponent bookkeeping). -/
theorem perPrimeTwistedStepanov_of_textbookAbc {ε K : ℝ} (hε0 : 0 ≤ ε) (hK : 0 ≤ K)
    (h : TextbookAbcOverQ ε K) :
    PerPrimeTwistedStepanov (ε / (1 + ε)) (K ^ (1 / (1 + ε))) :=
  perPrimeTwistedStepanov_of_elementary (elementary_of_textbookAbc hε0 hK h)

end TwistedStepanov

/-! ## B0.2 `DirichletGRH` ⇒ `ExtendedRiemannHypothesis` for abelian factorizations -/

section DirichletGRH

open DirichletCharacter

/-- `grh-lean`'s statement, copied verbatim from
`grh-lean/grh/src/Statements.lean` (proved there as `LFunction_eq_zero_re`, `Main.lean`). -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- **Dirichlet GRH, entire-function form.** `(s - 1) ζ(s)` and, for every nontrivial Dirichlet
character `χ`, `L(s, χ)` extend (from `1 < re s`, where they are given by their Dirichlet series)
to entire functions whose zeros in `0 < re s` all lie on `re s = 1/2`. -/
def DirichletGRH : Prop :=
  (∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * riemannZeta s) ∧
      ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) ∧
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 1 < s.re → L s = LSeries (χ ·) s) ∧
        ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2

/-- **`grh-lean` ⇒ `DirichletGRH`.** The entire extensions are Mathlib's `LFunctionTrivChar₁ 1`
(`= (s - 1) ζ(s)`, value `1` at `s = 1`) and `LFunction χ`; zeros with `re s ≥ 1` are excluded by
Mathlib's non-vanishing theorem, zeros with `0 < re s < 1` by the hypothesis. -/
theorem dirichletGRH_of_dirichletLZerosOnLine (h : DirichletLZerosOnLine) : DirichletGRH := by
  refine ⟨⟨LFunctionTrivChar₁ 1, differentiable_LFunctionTrivChar₁ 1, ?_, ?_⟩, ?_⟩
  · intro s hs
    have hs1 : s ≠ 1 := by rintro rfl; simp at hs
    simp [LFunctionTrivChar₁, Function.update_of_ne hs1]
  · intro s hs hz
    rcases eq_or_ne s 1 with rfl | hs1
    · simp [LFunctionTrivChar₁] at hz
    · simp only [LFunctionTrivChar₁, Function.update_of_ne hs1, LFunction_modOne_eq,
        mul_eq_zero, sub_eq_zero, hs1, false_or] at hz
      by_cases hre : 1 ≤ s.re
      · exact absurd hz (riemannZeta_ne_zero_of_one_le_re hre)
      · have := h 1 1 s hs (lt_of_not_ge hre)
        rw [LFunction_modOne_eq] at this
        exact this hz
  · intro N _ χ hχ
    refine ⟨LFunction χ, differentiable_LFunction hχ, fun s hs => LFunction_eq_LSeries χ hs, ?_⟩
    intro s hs hz
    by_cases hre : 1 ≤ s.re
    · exact absurd hz (LFunction_ne_zero_of_one_le_re χ (.inl hχ) hre)
    · exact h N χ s hs (lt_of_not_ge hre) hz

/-- The `ExtendedRiemannHypothesis` conclusion for one number field `F` (verbatim body of
`StatementsOnly/ExtendedRiemannHypothesis.lean`). -/
def ERHFor (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
    (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

/-- `ExtendedRiemannHypothesis.Statement` is *definitionally* `∀ F, ERHFor F`. -/
theorem erh_statement_iff_forall_erhFor :
    ExtendedRiemannHypothesis.Statement ↔
      ∀ (F : Type) [Field F] [NumberField F], ERHFor F := Iff.rfl

/-- An abelian (Kronecker–Weber type) factorization `ζ_F(s) = ζ(s) ∏_i L(s, χ_i)` on `1 < re s`,
with finitely many nontrivial Dirichlet characters `χ_i`. -/
structure DirichletFactorization (F : Type) [Field F] [NumberField F] where
  /-- Index type of the characters. -/
  ι : Type
  [instFintype : Fintype ι]
  /-- Moduli. -/
  N : ι → ℕ
  [instNeZero : ∀ i, NeZero (N i)]
  /-- The characters. -/
  χ : ∀ i, DirichletCharacter ℂ (N i)
  nontrivial : ∀ i, χ i ≠ 1
  /-- The factorization on `1 < re s`. -/
  eq : ∀ s : ℂ, 1 < s.re →
    NumberField.dedekindZeta F s = riemannZeta s * ∏ i, LSeries (χ i ·) s

attribute [instance] DirichletFactorization.instFintype DirichletFactorization.instNeZero

/-- **B0.2 (a).** `DirichletGRH` and an abelian factorization of `ζ_F` give the exact
`ExtendedRiemannHypothesis` conclusion for `F`. -/
theorem erhFor_of_dirichletGRH (hGRH : DirichletGRH) {F : Type} [Field F] [NumberField F]
    (hF : DirichletFactorization F) : ERHFor F := by
  obtain ⟨⟨Z, hZd, hZeq, hZz⟩, hL⟩ := hGRH
  choose L hLd hLeq hLz using fun i => hL (hF.N i) (hF.χ i) (hF.nontrivial i)
  refine ⟨fun s => Z s * ∏ i, L i s, ?_, ?_, ?_⟩
  · exact hZd.mul (Differentiable.fun_finsetProd fun i _ => hLd i)
  · intro s hs
    simp only [hZeq s hs, hF.eq s hs, hLeq _ s hs]
    ring
  · intro s hs hz
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact hZz s hs h0
    · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
      exact hLz i s hs hi

/-- **B0.2 (a), `grh-lean` form.** -/
theorem erhFor_of_dirichletLZerosOnLine (h : DirichletLZerosOnLine) {F : Type} [Field F]
    [NumberField F] (hF : DirichletFactorization F) : ERHFor F :=
  erhFor_of_dirichletGRH (dirichletGRH_of_dirichletLZerosOnLine h) hF

/-- **B0.2 (b).** The factorization is unconditional for `F = ℚ` (empty product), via
`Reductions.Analytic.dedekindZeta_rat_eq_riemannZeta`. -/
noncomputable def dirichletFactorizationRat : DirichletFactorization ℚ where
  ι := Empty
  N := fun _ => 1
  χ := fun _ => 1
  nontrivial := fun i => i.elim
  eq := fun s hs => by
    rw [Reductions.Analytic.dedekindZeta_rat_eq_riemannZeta hs, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one]

/-- Any number field isomorphic to `ℚ` has the (empty) factorization. -/
noncomputable def dirichletFactorizationOfRingEquiv {F : Type} [Field F] [NumberField F]
    (e : F ≃+* ℚ) : DirichletFactorization F where
  ι := Empty
  N := fun _ => 1
  χ := fun _ => 1
  nontrivial := fun i => i.elim
  eq := fun s hs => by
    rw [Reductions.Analytic.dedekindZeta_eq_of_ringEquiv e s,
      Reductions.Analytic.dedekindZeta_rat_eq_riemannZeta hs, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one]

/-- **B0.2 (b).** `DirichletGRH ⇒ ERH(ℚ)`. -/
theorem erhFor_rat_of_dirichletGRH (h : DirichletGRH) : ERHFor ℚ :=
  erhFor_of_dirichletGRH h dirichletFactorizationRat

/-- **B0.2 (b), `grh-lean` form.** `DirichletLZerosOnLine ⇒ ERH(ℚ)`. -/
theorem erhFor_rat_of_dirichletLZerosOnLine (h : DirichletLZerosOnLine) : ERHFor ℚ :=
  erhFor_of_dirichletLZerosOnLine h dirichletFactorizationRat

/-- `DirichletGRH ⇒ ERH(F)` for every `F ≃+* ℚ`. -/
theorem erhFor_of_ringEquiv_rat (h : DirichletGRH) {F : Type} [Field F] [NumberField F]
    (e : F ≃+* ℚ) : ERHFor F :=
  erhFor_of_dirichletGRH h (dirichletFactorizationOfRingEquiv e)


/-! ### Reduction of the quadratic/cyclotomic case to the local splitting law -/

section EulerFactors

open IsDedekindDomain Nat

variable {F : Type} [Field F] [NumberField F]

/-- The height-one primes `𝔭` of `𝓞 F` above the rational prime `p` (`p ∈ 𝔭`). -/
def primesOver (F : Type) [Field F] [NumberField F] (p : ℕ) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | ((p : 𝓞 F)) ∈ v.asIdeal}

lemma primesOver_finite {p : ℕ} (hp : p ≠ 0) : (primesOver F p).Finite := by
  have h : {v : HeightOneSpectrum (𝓞 F) | v.asIdeal ∣ Ideal.span {(p : 𝓞 F)}}.Finite := by
    apply Ideal.finite_factors
    simp [hp]
  refine h.subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq, primesOver] at hv ⊢
  rwa [Ideal.dvd_span_singleton]

lemma exists_prime_mem (v : HeightOneSpectrum (𝓞 F)) :
    ∃ p : ℕ, p.Prime ∧ ((p : 𝓞 F)) ∈ v.asIdeal := by
  have hmem := Ideal.absNorm_mem v.asIdeal
  have hn : Ideal.absNorm v.asIdeal ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
  rw [Nat.prod_primeFactors_pow_factorization hn] at hmem
  push_cast at hmem
  obtain ⟨p, hp, hpv⟩ := (Ideal.IsPrime.prod_mem_iff (hp := v.isPrime)).mp hmem
  exact ⟨p, Nat.prime_of_mem_primeFactors hp, v.isPrime.mem_of_pow_mem _ hpv⟩

lemma eq_of_mem_primesOver {v : HeightOneSpectrum (𝓞 F)} {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hvp : v ∈ primesOver F p) (hvq : v ∈ primesOver F q) : p = q := by
  by_contra hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  obtain ⟨u, t, hut⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
    have h := congrArg (Int.cast : ℤ → 𝓞 F) hut
    push_cast at h
    rw [← h]
    exact add_mem (Ideal.mul_mem_left _ _ hvp) (Ideal.mul_mem_left _ _ hvq)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- The residue characteristic of a height-one prime. -/
noncomputable def residueChar (v : HeightOneSpectrum (𝓞 F)) : Nat.Primes :=
  ⟨(exists_prime_mem v).choose, (exists_prime_mem v).choose_spec.1⟩

lemma residueChar_preimage (p : Nat.Primes) :
    residueChar ⁻¹' {p} = primesOver F p := by
  ext v
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro rfl; exact (exists_prime_mem v).choose_spec.2
  · intro hv
    apply Subtype.ext
    exact eq_of_mem_primesOver (exists_prime_mem v).choose_spec.1 p.2
      (exists_prime_mem v).choose_spec.2 hv

/-- **Euler-factor criterion.** If, prime by prime, the Euler factor of `ζ_F` at `p` equals that
of `ζ(s) ∏_i L(s, χ_i)` (the splitting law of `p` in `F`), then `ζ_F = ζ ∏_i L(·, χ_i)` on
`1 < re s`. For quadratic and cyclotomic `F` this hypothesis is exactly the classical
decomposition law of primes; it is the only input not yet available in Mathlib. -/
noncomputable def dirichletFactorization_of_eulerFactors {ι : Type} [Fintype ι] (N : ι → ℕ)
    [∀ i, NeZero (N i)] (χ : ∀ i, DirichletCharacter ℂ (N i)) (hχ : ∀ i, χ i ≠ 1)
    (heuler : ∀ s : ℂ, 1 < s.re → ∀ p : ℕ, p.Prime →
      ∏ᶠ v ∈ primesOver F p, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ =
        (1 - (p : ℂ) ^ (-s))⁻¹ * ∏ i, (1 - χ i p * (p : ℂ) ^ (-s))⁻¹) :
    DirichletFactorization F where
  ι := ι
  N := N
  χ := χ
  nontrivial := hχ
  eq := fun s hs => by
    have hfin : ∀ p : Nat.Primes, (residueChar (F := F) ⁻¹' {p}).Finite := fun p => by
      rw [residueChar_preimage]; exact primesOver_finite p.2.ne_zero
    have h1 := Reductions.Analytic.hasProd_prod_fiberwise
      (Reductions.Analytic.dedekindZeta_eulerProduct_hasProd F hs) residueChar hfin
    have h2 : HasProd (fun p : Nat.Primes =>
        (1 - (p : ℂ) ^ (-s))⁻¹ * ∏ i, (1 - χ i p * (p : ℂ) ^ (-s))⁻¹)
        (riemannZeta s * ∏ i, LSeries (χ i ·) s) :=
      (riemannZeta_eulerProduct_hasProd hs).mul
        (hasProd_prod fun i _ => DirichletCharacter.LSeries_eulerProduct_hasProd (χ i) hs)
    refine h1.unique (h2.congr_fun ?_)
    intro p
    rw [← heuler s hs p p.2, finprod_mem_eq_finite_toFinset_prod _ (primesOver_finite p.2.ne_zero)]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext v
    simp [residueChar_preimage]

/-- **B0.2, capstone.** `DirichletGRH` + the prime-by-prime Euler-factor identity for `F`
⇒ `ERH(F)`. -/
theorem erhFor_of_eulerFactors (hGRH : DirichletGRH) {ι : Type} [Fintype ι] (N : ι → ℕ)
    [∀ i, NeZero (N i)] (χ : ∀ i, DirichletCharacter ℂ (N i)) (hχ : ∀ i, χ i ≠ 1)
    (heuler : ∀ s : ℂ, 1 < s.re → ∀ p : ℕ, p.Prime →
      ∏ᶠ v ∈ primesOver F p, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ =
        (1 - (p : ℂ) ^ (-s))⁻¹ * ∏ i, (1 - χ i p * (p : ℂ) ^ (-s))⁻¹) :
    ERHFor F :=
  erhFor_of_dirichletGRH hGRH (dirichletFactorization_of_eulerFactors N χ hχ heuler)

end EulerFactors

end DirichletGRH

end Research.StageB

/-! ## Axiom audit (expected: only `propext`, `Classical.choice`, `Quot.sound`) -/

#print axioms Research.StageB.certificate_bound
#print axioms Research.StageB.elementary_of_perPrimeTwistedStepanov
#print axioms Research.StageB.textbookAbc_of_perPrimeTwistedStepanov
#print axioms Research.StageB.abcInequalityRationals_of_perPrimeTwistedStepanov
#print axioms Research.StageB.perPrimeTwistedStepanov_of_elementary
#print axioms Research.StageB.perPrimeTwistedStepanov_iff_elementary
#print axioms Research.StageB.perPrimeTwistedStepanov_of_textbookAbc
#print axioms Research.StageB.TwistedStepanovCertificate.local_bound
#print axioms Research.StageB.eq_of_mem_placesOver
#print axioms Research.StageB.sum_log_embeddings
#print axioms Research.StageB.finsum_log_finitePlace
#print axioms Research.StageB.finsum_le_sum_placesOver
#print axioms Research.StageB.sum_factorization_sub_one_mul_log
#print axioms Research.StageB.finsum_placesOver_log_prime
#print axioms Research.StageB.finsum_placesOver_log_natCast
#print axioms Research.StageB.factorization_sub_one_le
#print axioms Research.StageB.dirichletGRH_of_dirichletLZerosOnLine
#print axioms Research.StageB.erh_statement_iff_forall_erhFor
#print axioms Research.StageB.erhFor_of_dirichletGRH
#print axioms Research.StageB.erhFor_of_dirichletLZerosOnLine
#print axioms Research.StageB.dirichletFactorizationRat
#print axioms Research.StageB.dirichletFactorizationOfRingEquiv
#print axioms Research.StageB.erhFor_rat_of_dirichletGRH
#print axioms Research.StageB.erhFor_rat_of_dirichletLZerosOnLine
#print axioms Research.StageB.erhFor_of_ringEquiv_rat
#print axioms Research.StageB.primesOver_finite
#print axioms Research.StageB.exists_prime_mem
#print axioms Research.StageB.residueChar_preimage
#print axioms Research.StageB.dirichletFactorization_of_eulerFactors
#print axioms Research.StageB.erhFor_of_eulerFactors

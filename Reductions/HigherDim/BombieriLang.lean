import StatementsOnly.BombieriLangConjecture
import StatementsOnly.BombieriLangHypersurface
import StatementsOnly.BombieriLangHeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Reductions.HigherDim.BombieriLang

open MvPolynomial NumberField Module Height

/-! ### Part 1: Direct bridge `BombieriLangHypersurface.Statement → BombieriLang` -/

/-- Convert `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety`
to `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety`. -/
def toHypProjVariety {k : Type} [Field k]
    (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) :
    BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

lemma isGeneralType_conj_iff_hyp {k K : Type} [Field k] [Field K] [Algebra k K] (n : ℕ) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType k K n ↔
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType k K n :=
  Iff.rfl

/-- Cross-file reduction: `BombieriLangHypersurface.Statement` implies
`BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`. -/
theorem bombieriLang_of_bombieriLangHypersurface
    (h : BombieriLangHypersurface.Statement) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang := by
  intro k _ _ V n hn hgen F _ _ _
  let Vh := toHypProjVariety V
  rcases h.2.2 k Vh n ((isGeneralType_conj_iff_hyp n).mp hgen) with
    ⟨θ, b, hb, m, T, f, g₀, hg₀⟩
  rcases hg₀ g₀ le_rfl with ⟨hθ, hMm, hind, halg, hquot, hbig⟩
  rcases h.1 g₀ k θ Vh b hb n m T f hθ hMm hind halg hquot hbig hn
      (finrank ℚ F) (discr F).natAbs with
    ⟨Ψ, e, hhom, _, hnotmem, hvan⟩
  refine ⟨MvPolynomial.map (Int.castRingHom k) Ψ, e, hhom.map (Int.castRingHom k), hnotmem, ?_⟩
  intro x hx
  have h0 : aeval x Ψ = 0 := hvan F le_rfl le_rfl x hx
  let Ψ' : MvPolynomial (Fin (V.M + 1)) ℤ := Ψ
  have hcomp : aeval x (MvPolynomial.map (Int.castRingHom k) Ψ') = aeval x Ψ' := by
    rw [aeval_def, aeval_def, eval₂_map]
    have hring : (algebraMap k F).comp (Int.castRingHom k) = algebraMap ℤ F :=
      Subsingleton.elim _ _
    rw [hring]
  rw [hcomp, h0]

/-! ### Part 2: Northcott finiteness for `Projectivization` over a number field -/

/-- Northcott's theorem for projective points: over a number field `F`, the set of
points in `ℙ^{N-1}(F)` with `Height.logHeight x.rep ≤ B` is finite. -/
theorem finite_projectivization_logHeight_le {F : Type} [Field F] [NumberField F]
    (N : ℕ) (B : ℝ) :
    {x : Projectivization F (Fin N → F) | Height.logHeight x.rep ≤ B}.Finite := by
  have hfin1 : {a : F | Height.logHeight₁ a ≤ B}.Finite :=
    NumberField.finite_setOfPred_logHeight₁_le F B
  let S : Set (Fin N → F) := {v | ∀ j, Height.logHeight₁ (v j) ≤ B}
  have hSfin : S.Finite := by
    have hpi : (Set.univ.pi fun _ : Fin N => {a : F | Height.logHeight₁ a ≤ B}).Finite :=
      Set.Finite.pi fun _ => hfin1
    exact hpi.subset fun v hv j _ => hv j
  let f : Fin N → S → Set (Projectivization F (Fin N → F)) := fun i v =>
    {x | ∃ h : (v : Fin N → F) ≠ 0, Projectivization.mk F (v : Fin N → F) h = x}
  have hsub : {x : Projectivization F (Fin N → F) | Height.logHeight x.rep ≤ B} ⊆
      ⋃ i : Fin N, ⋃ v : S, f i v := by
    intro x hx
    have hne : x.rep ≠ 0 := x.rep_ne_zero
    have hex : ∃ i : Fin N, x.rep i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    let v : Fin N → F := (x.rep i)⁻¹ • x.rep
    have hvS : v ∈ S := by
      intro j
      have hdiv : v j = x.rep j / x.rep i := by
        simp [v, div_eq_inv_mul]
      rw [hdiv, Height.logHeight₁_div_eq_logHeight]
      have hcomp : ![x.rep j, x.rep i] = x.rep ∘ ![j, i] := by
        ext k; fin_cases k <;> rfl
      rw [hcomp]
      exact (Height.logHeight_comp_le ![j, i] x.rep).trans hx
    have hvne : v ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [v, inv_mul_cancel₀ hi] at this
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨v, hvS⟩, hvne, ?_⟩⟩
    rw [← x.mk_rep, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (x.rep i)⁻¹ (inv_ne_zero hi), by rfl⟩
  have : Finite S := hSfin.to_subtype
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun v : S => ?_).subset hsub
  by_cases hv : (v : Fin N → F) = 0
  · have : f i v = ∅ := by ext x; simp [f, hv]
    rw [this]; exact Set.finite_empty
  · have : f i v = {Projectivization.mk F (v : Fin N → F) hv} := by
      ext x; simp [f, hv, eq_comm]
    rw [this]; exact Set.finite_singleton _

/-! ### Part 3: Cross-file reduction `BombieriLangHeights.Statement → HyperbolicFinite` -/

lemma bounded_mono {σ : Type} {g₁ g₂ : ℕ} (h : g₁ ≤ g₂) {P : MvPolynomial σ ℤ}
    (hP : BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded g₁ P) :
    BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded g₂ P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by decide) h)⟩

lemma rat_mul_div_den (r : ℚ) (d : ℕ) (hd : r.den ∣ d) :
    ((r.num * ((d / r.den : ℕ) : ℤ) : ℤ) : ℚ) = (d : ℚ) * r := by
  have hmul : ((d / r.den : ℕ) : ℚ) * (r.den : ℚ) = (d : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hnum : (r.num : ℚ) = r * (r.den : ℚ) := by
    calc (r.num : ℚ) = (r.num : ℚ) / (r.den : ℚ) * (r.den : ℚ) := (div_mul_cancel₀ _ hden0).symm
      _ = r * (r.den : ℚ) := by rw [Rat.num_div_den]
  push_cast
  rw [hnum]
  calc
    r * (r.den : ℚ) * ((d / r.den : ℕ) : ℚ)
      = ((d / r.den : ℕ) : ℚ) * (r.den : ℚ) * r := by ring
    _ = (d : ℚ) * r := by rw [hmul]

lemma exists_bounded_polynomial_of_integral_rat {k : Type} [Field k] [NumberField k] (θ : k) :
    ∃ (g : ℕ) (P : MvPolynomial (Fin 1) ℤ), P ≠ 0 ∧
      BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded g P ∧
      aeval ![θ] P = 0 := by
  have hint : IsAlgebraic ℚ θ := Algebra.IsAlgebraic.isAlgebraic θ
  rcases hint with ⟨p, hp0, hp⟩
  let d : ℕ := p.support.prod fun i => (p.coeff i).den
  have hd0 : (d : ℚ) ≠ 0 := by
    have : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (p.coeff i).den_nz
    exact Nat.cast_ne_zero.mpr this
  let q : Polynomial ℤ := ∑ i ∈ p.support, Polynomial.monomial i
    ((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ))
  have hqmap : Polynomial.map (Int.castRingHom ℚ) q = Polynomial.C (d : ℚ) * p := by
    ext n
    simp only [q, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.coeff_C_mul]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · simp only [Finsupp.single_eq_same, eq_intCast]
        exact rat_mul_div_den (p.coeff n) d (Finset.dvd_prod_of_mem _ hn)
      · intro b _ hbn; simp [hbn]
      · intro h; exact absurd hn h
    · rw [Finset.sum_eq_zero]
      · simp only [Polynomial.mem_support_iff, not_not] at hn; simp [hn]
      · intro b hb; simp [show b ≠ n from fun h => hn (h ▸ hb)]
  have hq0 : q ≠ 0 := by
    intro h0
    have := hqmap
    rw [h0, Polynomial.map_zero] at this
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hd0) hp0 this.symm
  let P : MvPolynomial (Fin 1) ℤ := q.aeval (X 0)
  have hP0 : P ≠ 0 := by
    intro h0
    have h1 : Polynomial.aeval (Polynomial.X : Polynomial ℤ) q = 0 := by
      have hmap := congrArg (MvPolynomial.aeval fun _ : Fin 1 => (Polynomial.X : Polynomial ℤ)) h0
      rw [map_zero] at hmap
      have hcomp : (MvPolynomial.aeval fun _ : Fin 1 => (Polynomial.X : Polynomial ℤ))
          (Polynomial.aeval (X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) q) =
          Polynomial.aeval (Polynomial.X : Polynomial ℤ) q := by
        simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum, map_mul,
          map_pow, aeval_X, eq_intCast, map_intCast]
      rwa [← hcomp]
    rw [Polynomial.aeval_X_left] at h1
    exact hq0 h1
  have hPeval : aeval ![θ] P = 0 := by
    have hstep : aeval ![θ] P = Polynomial.aeval θ (Polynomial.map (Int.castRingHom ℚ) q) := by
      simp only [P, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow,
        aeval_X, Matrix.cons_val_zero, Polynomial.coeff_map, eq_intCast]
      rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp
    rw [hstep, hqmap, map_mul, Polynomial.aeval_C]
    have hpe : Polynomial.aeval θ p = 0 := hp
    rw [hpe, mul_zero]
  let g : ℕ := max P.totalDegree (∑ a ∈ P.support, (P.coeff a).natAbs)
  refine ⟨g, P, hP0, ⟨le_max_left _ _, (le_max_right _ _).trans (Nat.le_of_lt Nat.lt_two_pow_self)⟩, hPeval⟩

lemma lift_homog_poly_over_primitive {k : Type} [Field k] [NumberField k] {M : ℕ}
    (θ : k) (hθ : IntermediateField.adjoin ℚ ({θ} : Set k) = ⊤)
    (f : MvPolynomial (Fin (M + 1)) k) (e : ℕ) (hf : f.IsHomogeneous e) :
    ∃ (c : ℕ) (P : MvPolynomial (Option (Fin (M + 1))) ℤ), c ≠ 0 ∧
      P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e ∧
      aeval (fun o : Option (Fin (M + 1)) => o.elim (C θ) X) P = C (c : k) * f := by
  have hcoeff : ∀ m : Fin (M + 1) →₀ ℕ, ∃ p : Polynomial ℚ, Polynomial.aeval θ p = f.coeff m := by
    intro m
    have hmem : f.coeff m ∈ (IntermediateField.adjoin ℚ ({θ} : Set k)).toSubalgebra := by
      rw [hθ]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic θ),
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
    exact hmem
  choose p hp using hcoeff
  let d : ℕ := f.support.prod fun m => (p m).support.prod fun j => ((p m).coeff j).den
  have hd0 : d ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => ((p m).coeff j).den_nz
  let liftCoeff (m : Fin (M + 1) →₀ ℕ) : MvPolynomial (Option (Fin (M + 1))) ℤ :=
    ∑ j ∈ (p m).support,
      C (((p m).coeff j).num * ((d / ((p m).coeff j).den : ℕ) : ℤ)) * X none ^ j
  let liftMon (m : Fin (M + 1) →₀ ℕ) : MvPolynomial (Option (Fin (M + 1))) ℤ :=
    ∏ i ∈ m.support, X (some i) ^ m i
  let P : MvPolynomial (Option (Fin (M + 1))) ℤ :=
    ∑ m ∈ f.support, liftCoeff m * liftMon m
  refine ⟨d, P, hd0, ?_, ?_⟩
  · -- Weighted homogeneity: `none` has weight 0 and `some i` has weight 1.
    let w : Option (Fin (M + 1)) → ℕ := fun o => o.elim 0 fun _ => 1
    have hsum_wh : ∀ s : Finset (Fin (M + 1) →₀ ℕ),
        (∀ m ∈ s, (liftCoeff m * liftMon m).IsWeightedHomogeneous w e) →
        (∑ m ∈ s, liftCoeff m * liftMon m).IsWeightedHomogeneous w e := by
      intro s hs
      classical
      induction s using Finset.induction with
      | empty => simpa using isWeightedHomogeneous_zero ℤ w e
      | @insert m s hms ih =>
        rw [Finset.sum_insert hms]
        exact (hs m (Finset.mem_insert_self m s)).add
          (ih fun m' hm' => hs m' (Finset.mem_insert_of_mem hm'))
    refine hsum_wh f.support fun m hm => ?_
    have hcoeff0 : (liftCoeff m).IsWeightedHomogeneous w 0 := by
      have hterm : ∀ j : ℕ,
          (C (((p m).coeff j).num * ((d / ((p m).coeff j).den : ℕ) : ℤ)) *
            (X none : MvPolynomial (Option (Fin (M + 1))) ℤ) ^ j).IsWeightedHomogeneous w 0 := by
        intro j
        have hC : (C (((p m).coeff j).num * ((d / ((p m).coeff j).den : ℕ) : ℤ)) :
            MvPolynomial (Option (Fin (M + 1))) ℤ).IsWeightedHomogeneous w 0 :=
          isWeightedHomogeneous_C _ _
        have hX : ((X none : MvPolynomial (Option (Fin (M + 1))) ℤ) ^ j).IsWeightedHomogeneous w (j * 0) :=
          (isWeightedHomogeneous_X ℤ w none).pow j
        simpa using hC.mul hX
      have hsum0 : ∀ s : Finset ℕ,
          (∑ j ∈ s, C (((p m).coeff j).num * ((d / ((p m).coeff j).den : ℕ) : ℤ)) *
            (X none : MvPolynomial (Option (Fin (M + 1))) ℤ) ^ j).IsWeightedHomogeneous w 0 := by
        intro s
        classical
        induction s using Finset.induction with
        | empty => simpa using isWeightedHomogeneous_zero ℤ w 0
        | @insert j s hjs ih =>
          rw [Finset.sum_insert hjs]
          exact (hterm j).add ih
      exact hsum0 (p m).support
    have hmon : (liftMon m).IsWeightedHomogeneous w (m.sum fun _ a => a) := by
      have hprod : ∀ s : Finset (Fin (M + 1)),
          (∏ i ∈ s, (X (some i) : MvPolynomial (Option (Fin (M + 1))) ℤ) ^ m i).IsWeightedHomogeneous
            w (∑ i ∈ s, m i) := by
        intro s
        classical
        induction s using Finset.induction with
        | empty => simpa using isWeightedHomogeneous_one ℤ w
        | @insert i s his ih =>
          rw [Finset.prod_insert his, Finset.sum_insert his]
          have hXi : ((X (some i) : MvPolynomial (Option (Fin (M + 1))) ℤ) ^ m i).IsWeightedHomogeneous
              w (m i * 1) := (isWeightedHomogeneous_X ℤ w (some i)).pow (m i)
          simpa [mul_one] using hXi.mul ih
      simpa [liftMon, Finsupp.sum] using hprod m.support
    have hdeg : (m.sum fun _ a => a) = e := by
      have h1 := hf (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    rw [hdeg] at hmon
    simpa [zero_add] using hcoeff0.mul hmon
  · -- Evaluation equals `C (d : k) * f`.
    have hevalCoeff : ∀ m ∈ f.support,
        aeval (fun o : Option (Fin (M + 1)) => o.elim (C θ) X) (liftCoeff m) =
          C ((d : k) * f.coeff m) := by
      intro m hm
      simp only [liftCoeff, map_sum, map_mul, map_pow, aeval_X, Option.elim_none,
        eq_intCast]
      have hpm : f.coeff m = Polynomial.aeval θ (p m) := (hp m).symm
      rw [hpm, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      simp only [map_sum, map_mul, map_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hdvd1 : ((p m).coeff j).den ∣ (p m).support.prod fun l => ((p m).coeff l).den :=
        Finset.dvd_prod_of_mem _ hj
      have hdvd2 : ((p m).support.prod fun l => ((p m).coeff l).den) ∣ d :=
        Finset.dvd_prod_of_mem _ hm
      have hq := rat_mul_div_den ((p m).coeff j) d (hdvd1.trans hdvd2)
      have hk := congrArg (algebraMap ℚ k) hq
      simp only [map_intCast, map_mul, map_natCast] at hk
      rw [← mul_assoc]
      congr 1
      have hC : (C (σ := Fin (M + 1)))
            ((((p m).coeff j).num * ((d / ((p m).coeff j).den : ℕ) : ℤ) : ℤ) : k) =
          C ((d : k) * algebraMap ℚ k ((p m).coeff j)) := congrArg (C (σ := Fin (M + 1))) hk
      simpa [aeval_C, map_mul, map_intCast, map_natCast] using hC
    have hevalMon : ∀ m : Fin (M + 1) →₀ ℕ,
        aeval (fun o : Option (Fin (M + 1)) => o.elim (C θ) X) (liftMon m) =
          monomial m (1 : k) := by
      intro m
      simp only [liftMon, map_prod, map_pow, aeval_X, Option.elim_some]
      rw [monomial_eq, map_one, one_mul, Finsupp.prod]
    simp only [P, map_sum, map_mul]
    calc
      ∑ m ∈ f.support,
          aeval (fun o : Option (Fin (M + 1)) => o.elim (C θ) X) (liftCoeff m) *
            aeval (fun o : Option (Fin (M + 1)) => o.elim (C θ) X) (liftMon m)
        = ∑ m ∈ f.support, C ((d : k) * f.coeff m) * monomial m (1 : k) := by
            refine Finset.sum_congr rfl fun m hm => by rw [hevalCoeff m hm, hevalMon m]
      _ = ∑ m ∈ f.support, C (d : k) * (C (f.coeff m) * monomial m (1 : k)) := by
            refine Finset.sum_congr rfl fun m _ => by rw [map_mul, mul_assoc]
      _ = C (d : k) * ∑ m ∈ f.support, monomial m (f.coeff m) := by
            rw [← Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun m _ => by rw [C_mul_monomial, mul_one]
      _ = C (d : k) * f := by rw [← f.as_sum]

/-- Cross-file reduction: `BombieriLangHeights.Statement` (specifically
`Arithmetic.ProjectiveHeights.Hyperbolic`) implies
`BombieriLangConjecture.Arithmetic.Hyperbolic.HyperbolicFinite`. -/
theorem hyperbolicFinite_of_bombieriLangHeights
    (h : BombieriLangHeights.Statement) :
    BombieriLangConjecture.Arithmetic.Hyperbolic.HyperbolicFinite := by
  classical
  intro k _ _ _ N G hGhom hNoEnt F _ _ _
  cases N with
  | zero =>
    have hempty : {x : Projectivization F (Fin 0 → F) | ∀ g ∈ G, aeval x.rep g = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro _
      exact x.rep_ne_zero (funext fun i => i.elim0)
    rw [hempty]
    exact Set.finite_empty
  | succ M =>
    -- Hilbert Basis Theorem: the ideal generated by `G` is generated by a finite subset `G₀ ⊆ G`.
    have hfg : (Ideal.span G).FG := IsNoetherian.noetherian (Ideal.span G)
    rcases Submodule.fg_iff_exists_fin_generating_family.mp hfg with ⟨r, gen, hgen_span⟩
    -- Express each generator in terms of a finite subset of `G`.
    have hfin_sub : ∃ G₀ : Finset (MvPolynomial (Fin (M + 1)) k),
        (G₀ : Set (MvPolynomial (Fin (M + 1)) k)) ⊆ G ∧ Ideal.span (G₀ : Set _) = Ideal.span G := by
      have hmem : ∀ i : Fin r, ∃ s : Finset (MvPolynomial (Fin (M + 1)) k),
          (s : Set _) ⊆ G ∧ gen i ∈ Ideal.span (s : Set _) := by
        intro i
        have hi : gen i ∈ Ideal.span G := by
          rw [← hgen_span]; exact Submodule.subset_span ⟨i, rfl⟩
        rcases Submodule.mem_span_finite_of_mem_span hi with ⟨s, hsG, his⟩
        exact ⟨s, hsG, his⟩
      choose s hsG hmem_s using hmem
      let G₀ : Finset (MvPolynomial (Fin (M + 1)) k) := Finset.univ.biUnion s
      have hG₀sub' : (G₀ : Set (MvPolynomial (Fin (M + 1)) k)) ⊆ G := by
        intro p hp
        rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hp) with ⟨i, _, hi⟩
        exact hsG i hi
      refine ⟨G₀, hG₀sub', le_antisymm (Ideal.span_mono hG₀sub') ?_⟩
      rw [← hgen_span, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hsub_i : (s i : Set (MvPolynomial (Fin (M + 1)) k)) ⊆ (G₀ : Set _) := by
        intro p hp
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩)
      exact Ideal.span_mono hsub_i (hmem_s i)
    rcases hfin_sub with ⟨G₀, hG₀sub, hG₀span⟩
    -- Primitive element `θ` of the number field `k / ℚ`.
    rcases Field.exists_primitive_element ℚ k with ⟨θ, hθ⟩
    -- Lift each `f ∈ G₀` to a weighted-homogeneous integer polynomial `P_f`.
    have hlift : ∀ f : G₀, ∃ (c : ℕ) (e : ℕ) (P : MvPolynomial (Option (Fin (M + 1))) ℤ),
        c ≠ 0 ∧ P.IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) e ∧
        aeval (fun o : Option (Fin (M + 1)) => o.elim (C θ) X) P = C (c : k) * f.1 := by
      intro f
      rcases hGhom f.1 (hG₀sub f.2) with ⟨e, he⟩
      rcases lift_homog_poly_over_primitive θ hθ f.1 e he with ⟨c, P, hc, hwh, heq⟩
      exact ⟨c, e, P, hc, hwh, heq⟩
    choose c e P hc hwh hPeq using hlift
    -- Choose a uniform size bound `g` for `M`, the minimal polynomial of `θ`, and all `P f`.
    rcases exists_bounded_polynomial_of_integral_rat θ with ⟨gθ, Qθ, hQθ0, hQθbdd, hQθeval⟩
    let sizeP (f : G₀) : ℕ :=
      max (P f).totalDegree (∑ a ∈ (P f).support, ((P f).coeff a).natAbs)
    let g : ℕ := max M (max gθ (Finset.univ.sup sizeP))
    let E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ) := Set.range P
    have hMg : M ≤ g := le_max_left _ _
    have hEforms : ∀ Q ∈ E, ∃ a, BombieriLangHeights.Arithmetic.Brody.IsForm g a Q := by
      rintro _ ⟨f, rfl⟩
      refine ⟨e f, hwh f, ?_⟩
      have hle : sizeP f ≤ g :=
        (Finset.le_sup (f := sizeP) (Finset.mem_univ f)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      exact ⟨(le_max_left _ _).trans hle,
        ((le_max_right _ _).trans hle).trans (Nat.le_of_lt Nat.lt_two_pow_self)⟩
    -- Extend `algebraMap k ℂ` to a ring hom `σ : F →+* ℂ` via `IsAlgClosed.lift`.
    have : Algebra.IsAlgebraic k F := Algebra.IsAlgebraic.of_finite k F
    let σAlg : F →ₐ[k] ℂ := IsAlgClosed.lift
    let σ : F →+* ℂ := σAlg.toRingHom
    have hσθ : σ (algebraMap k F θ) = algebraMap k ℂ θ := σAlg.commutes θ
    -- `Exceptional g ![algebraMap k F θ]` holds from `Qθ`.
    have hExc : BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional g
        ![algebraMap k F θ] := by
      refine ⟨Qθ, hQθ0, bounded_mono ((le_max_left _ _).trans (le_max_right _ _)) hQθbdd, ?_⟩
      have hmap : aeval ![algebraMap k F θ] Qθ = algebraMap k F (aeval ![θ] Qθ) := by
        have hcomp : (algebraMap k F).comp
            (aeval ![θ] : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] k).toRingHom =
            (aeval ![algebraMap k F θ] : MvPolynomial (Fin 1) ℤ →ₐ[ℤ] F).toRingHom := by
          ext i
          · simp
          · fin_cases i; simp
        exact (RingHom.congr_fun hcomp Qθ).symm
      rw [hmap, hQθeval, map_zero]
    -- Helper relating `Brody.value (φ θ) y (P f)` to `aeval y f` for any `k`-algebra `L`.
    have hval_eq : ∀ {L : Type} [Field L] [Algebra k L] (y : Fin (M + 1) → L) (f : G₀),
        BombieriLangHeights.Arithmetic.Brody.value (algebraMap k L θ) y (P f) =
          ((c f : ℕ) : L) * aeval y f.1 := by
      intro L _ _ y f
      unfold BombieriLangHeights.Arithmetic.Brody.value
      have h1 : aeval (fun o : Option (Fin (M + 1)) => o.elim (algebraMap k L θ) y) (P f) =
          aeval y (aeval (fun o : Option (Fin (M + 1)) => o.elim (C θ) X) (P f)) := by
        have hcomp : (aeval y).toRingHom.comp
            (aeval (fun o : Option (Fin (M + 1)) => o.elim (C θ) X) :
              MvPolynomial (Option (Fin (M + 1))) ℤ →ₐ[ℤ] MvPolynomial (Fin (M + 1)) k).toRingHom =
            (aeval (fun o : Option (Fin (M + 1)) => o.elim (algebraMap k L θ) y) :
              MvPolynomial (Option (Fin (M + 1))) ℤ →ₐ[ℤ] L).toRingHom := by
          ext o
          · simp
          · cases o <;> simp
        exact (RingHom.congr_fun hcomp (P f)).symm
      rw [h1, hPeq f, map_mul, aeval_C, map_natCast]
    -- Show `NoEntireCurve (zerosAt (σ (algebraMap k F θ)) E)`.
    have hNoEntE : BombieriLangHeights.Arithmetic.Hyperbolic.NoEntireCurve
        (BombieriLangHeights.Arithmetic.ProjectiveHeights.zerosAt (σ (algebraMap k F θ)) E) := by
      intro φ hφdiff hφmem
      refine hNoEnt φ hφdiff fun z => ?_
      rcases hφmem z with ⟨hφne, hφvan⟩
      refine ⟨hφne, fun p hpG => ?_⟩
      have hpSpan : p ∈ Ideal.span (G₀ : Set _) := by
        rw [hG₀span]; exact Ideal.subset_span hpG
      have hker : p ∈ RingHom.ker ((aeval (φ z) : MvPolynomial (Fin (M + 1)) k →ₐ[k] ℂ).toRingHom) := by
        refine (Ideal.span_le.mpr ?_) hpSpan
        intro q hqG₀
        change aeval (φ z) q = 0
        have h0 := hφvan (P ⟨q, hqG₀⟩) ⟨⟨q, hqG₀⟩, rfl⟩
        rw [hσθ, hval_eq (φ z) ⟨q, hqG₀⟩] at h0
        have hcne : ((c ⟨q, hqG₀⟩ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hc ⟨q, hqG₀⟩)
        exact (mul_eq_zero.mp h0).resolve_left hcne
      exact hker
    -- Apply `BombieriLangHeights.ProjectiveHeights.Hyperbolic` to bound `logHeight x.rep`!
    let B : ℝ :=
      (ack 21 (g + finrank ℚ F + 6) : ℕ) * (1 + Real.log |(discr F : ℝ)|)
    refine (finite_projectivization_logHeight_le (M + 1) B).subset ?_
    intro x hx
    have hxmem : x.rep ∈
        BombieriLangHeights.Arithmetic.ProjectiveHeights.zerosAt (algebraMap k F θ) E := by
      refine ⟨x.rep_ne_zero, ?_⟩
      rintro _ ⟨f, rfl⟩
      rw [hval_eq x.rep f, hx f.1 (hG₀sub f.2), mul_zero]
    exact h.2.1.2.2.2.1 g M E hMg hEforms F σ (algebraMap k F θ) hExc x.rep hxmem
      (Or.inl hNoEntE)

end Reductions.HigherDim.BombieriLang


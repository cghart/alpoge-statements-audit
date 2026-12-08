import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reductions.Analytic

open NumberField IsDedekindDomain Filter Topology

section HasProdHelpers

/-- Grouping an unconditionally convergent infinite product along a map with finite fibers. -/
theorem hasProd_prod_fiberwise {α β M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : β → M} {a : M} (hf : HasProd f a) (π : β → α)
    (hfin : ∀ x : α, (π ⁻¹' {x}).Finite) :
    HasProd (fun x : α => ∏ y ∈ (hfin x).toFinset, f y) a := by
  classical
  have hdisj : ∀ (s : Finset α),
      (s : Set α).PairwiseDisjoint (fun x => (hfin x).toFinset) := by
    intro s x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro b hbx hby
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hbx hby
    exact hxy (hbx.symm.trans hby)
  have heq : (fun s : Finset α => ∏ x ∈ s, ∏ y ∈ (hfin x).toFinset, f y) =
      (fun t : Finset β => ∏ y ∈ t, f y) ∘
        (fun s : Finset α => s.biUnion (fun x => (hfin x).toFinset)) := by
    ext s
    exact (Finset.prod_biUnion (hdisj s)).symm
  rw [HasProd, SummationFilter.unconditional_filter] at hf ⊢
  rw [heq]
  refine hf.comp ?_
  rw [Filter.tendsto_atTop_atTop]
  intro t
  refine ⟨t.image π, fun s hs b hb => ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨π b, hs (Finset.mem_image_of_mem π hb),
    (hfin (π b)).mem_toFinset.mpr rfl⟩

/-- Changing the index set of `HasProd` along an equivalence. -/
theorem hasProd_equiv {α β M : Type*} [CommMonoid M] [TopologicalSpace M]
    (e : α ≃ β) {f : β → M} {a : M} (hf : HasProd f a) :
    HasProd (f ∘ e) a :=
  e.hasProd_iff.mpr hf

end HasProdHelpers

section IdealFactorization

open scoped Classical
open UniqueFactorizationMonoid

variable (K : Type) [Field K] [NumberField K]

/-- Bijection between finitely supported exponents on `HeightOneSpectrum (𝓞 K)` and nonzero ideals
of `𝓞 K`. -/
noncomputable def finsuppEquivNonzeroIdeal :
    (HeightOneSpectrum (𝓞 K) →₀ ℕ) ≃ {I : Ideal (𝓞 K) // I ≠ ⊥} where
  toFun e :=
    ⟨e.prod (fun v n => v.asIdeal ^ n), by
      rw [Finsupp.prod]
      intro h
      have hmem : ∀ (I : Ideal (𝓞 K)) (n : ℕ), I ^ n = ⊥ → I = ⊥ := by
        intro I n hn
        induction n with
        | zero => simp at hn
        | succ n ih =>
          rw [pow_succ, Ideal.mul_eq_bot] at hn
          rcases hn with h1 | h2
          · exact ih h1
          · exact h2
      have hprod_bot : ∀ (S : Finset (HeightOneSpectrum (𝓞 K))),
          (∏ v ∈ S, v.asIdeal ^ e v) = ⊥ → ∃ v ∈ S, v.asIdeal ^ e v = ⊥ := by
        intro S
        induction S using Finset.induction with
        | empty => intro h0; simp at h0
        | insert v S hv ih =>
          rw [Finset.prod_insert hv, Ideal.mul_eq_bot]
          rintro (h1 | h2)
          · exact ⟨v, Finset.mem_insert_self v S, h1⟩
          · obtain ⟨w, hwS, hw⟩ := ih h2
            exact ⟨w, Finset.mem_insert_of_mem hwS, hw⟩
      obtain ⟨v, _, hv⟩ := hprod_bot e.support h
      exact v.ne_bot (hmem v.asIdeal (e v) hv)⟩
  invFun I :=
    Finsupp.onFinset
      ((normalizedFactors I.1).toFinset.attach.image fun p =>
        HeightOneSpectrum.ofPrime (prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2)))
      (fun v => Multiset.count v.asIdeal (normalizedFactors I.1))
      (fun v hv => by
        have hmem : v.asIdeal ∈ normalizedFactors I.1 := Multiset.count_pos.mp (Nat.pos_of_ne_zero hv)
        rw [Finset.mem_image]
        refine ⟨⟨v.asIdeal, Multiset.mem_toFinset.mpr hmem⟩, Finset.mem_attach _ _, ?_⟩
        exact HeightOneSpectrum.ext rfl)
  left_inv e := by
    ext v
    simp only [Finsupp.onFinset_apply]
    have hprod : (e.prod fun w n => w.asIdeal ^ n) =
        (e.support.val.bind fun w => Multiset.replicate (e w) w.asIdeal).prod := by
      rw [Finsupp.prod, Multiset.prod_bind]
      simp only [Multiset.prod_replicate]
      rfl
    have hprime : ∀ p ∈ e.support.val.bind (fun w => Multiset.replicate (e w) w.asIdeal), Prime p := by
      intro p hp
      rw [Multiset.mem_bind] at hp
      obtain ⟨w, _, hpw⟩ := hp
      rw [Multiset.eq_of_mem_replicate hpw]
      exact w.prime
    rw [hprod, normalizedFactors_prod_of_prime hprime]
    have hnorm : (e.support.val.bind fun w => Multiset.replicate (e w) w.asIdeal).map normalize =
        e.support.val.bind fun w => Multiset.replicate (e w) w.asIdeal := by
      conv_rhs => rw [← Multiset.map_id (e.support.val.bind fun w => Multiset.replicate (e w) w.asIdeal)]
      exact Multiset.map_congr rfl fun p _ => normalize_eq p
    rw [Multiset.count_bind]
    have hcount : ∀ w ∈ e.support,
        Multiset.count v.asIdeal (Multiset.replicate (e w) w.asIdeal) = if w = v then e w else 0 := by
      intro w _
      by_cases hwv : w = v
      · subst hwv; simp
      · have hne : w.asIdeal ≠ v.asIdeal := fun h => hwv (HeightOneSpectrum.ext h)
        simp [hwv, Multiset.count_replicate, hne]
    calc ((e.support.val.map fun w => Multiset.count v.asIdeal (Multiset.replicate (e w) w.asIdeal)).sum)
        = ∑ w ∈ e.support, Multiset.count v.asIdeal (Multiset.replicate (e w) w.asIdeal) := rfl
      _ = ∑ w ∈ e.support, if w = v then e w else 0 := Finset.sum_congr rfl hcount
      _ = e v := by
        by_cases hv : v ∈ e.support
        · rw [Finset.sum_eq_single v (fun w _ hwv => ite_eq_right (fun h => absurd h hwv))
            (fun h => absurd hv h)]
          simp
        · rw [Finset.sum_eq_zero (fun w hw => ite_eq_right (fun h : w = v => hv (h ▸ hw))),
            Finsupp.notMem_support_iff.mp hv]
  right_inv I := by
    apply Subtype.ext
    dsimp only
    rw [Finsupp.prod]
    set g : HeightOneSpectrum (𝓞 K) →₀ ℕ :=
      Finsupp.onFinset
        ((normalizedFactors I.1).toFinset.attach.image fun p =>
          HeightOneSpectrum.ofPrime (prime_of_normalized_factor p.1 (Multiset.mem_toFinset.mp p.2)))
        (fun v => Multiset.count v.asIdeal (normalizedFactors I.1))
        (fun v hv => by
          have hmem : v.asIdeal ∈ normalizedFactors I.1 := Multiset.count_pos.mp (Nat.pos_of_ne_zero hv)
          rw [Finset.mem_image]
          exact ⟨⟨v.asIdeal, Multiset.mem_toFinset.mpr hmem⟩, Finset.mem_attach _ _,
            HeightOneSpectrum.ext rfl⟩)
    have hsupp : ∀ v ∈ g.support, v.asIdeal ∈ (normalizedFactors I.1).toFinset := by
      intro v hv
      rw [Finsupp.mem_support_iff] at hv
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hv))
    have hbij : ∏ v ∈ g.support, v.asIdeal ^ g v =
        ∏ p ∈ (normalizedFactors I.1).toFinset, p ^ Multiset.count p (normalizedFactors I.1) := by
      refine Finset.prod_bij (fun v _ => v.asIdeal) hsupp ?_ ?_ (fun _ _ => rfl)
      · intro v₁ _ v₂ _ h; exact HeightOneSpectrum.ext h
      · intro p hp
        have hp' : p ∈ normalizedFactors I.1 := Multiset.mem_toFinset.mp hp
        refine ⟨HeightOneSpectrum.ofPrime (prime_of_normalized_factor p hp'), ?_, rfl⟩
        rw [Finsupp.mem_support_iff]
        exact (Multiset.count_pos.mpr hp').ne'
    exact hbij.trans (by rw [← Finset.prod_multiset_count, Ideal.prod_normalizedFactors_eq_self I.2])

lemma absNorm_finsuppEquivNonzeroIdeal (e : HeightOneSpectrum (𝓞 K) →₀ ℕ) :
    Ideal.absNorm (finsuppEquivNonzeroIdeal K e).1 =
      e.prod (fun v n => Ideal.absNorm v.asIdeal ^ n) := by
  have hval : (finsuppEquivNonzeroIdeal K e).1 = e.prod (fun v n => v.asIdeal ^ n) := rfl
  rw [hval, Finsupp.prod, Finsupp.prod, map_prod]
  exact Finset.prod_congr rfl fun v _ => map_pow Ideal.absNorm v.asIdeal (e v)

lemma one_lt_absNorm_heightOneSpectrum (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  by_contra h
  have hle : Ideal.absNorm v.asIdeal ≤ 1 := Nat.le_of_not_lt h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · exact v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h0)
  · exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)

end IdealFactorization

section DedekindZetaEulerProduct

variable (K : Type) [Field K] [NumberField K]

lemma dedekindZeta_LSeriesSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  have hreal : LSeriesSummable
      (fun n => ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) : ℂ)) (s.re : ℂ) := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ (fun _ => Nat.cast_nonneg _)
      zero_le_one (by simpa using hs)
    have htend : Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.Icc 1 N, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ)) / N)
        atTop (𝓝 (dedekindZeta_residue K)) := by
      refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
      congr
      rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
        show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
        show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp,
        Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
        ← Finset.card_preimage_eq_sum_card_image_eq
          (fun k _ => Ring.HasFiniteQuotients.finite_absNorm_eq k)]
      simp [Set.coe_eq_subtype]
    have hbigO := htend.isBigO_one ℝ
    have hmul := hbigO.mul (Asymptotics.isBigO_refl (fun N : ℕ => (N : ℝ)) atTop)
    refine hmul.congr' ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp [div_mul_cancel₀ _ hn']
    · filter_upwards with n
      simp [Real.rpow_one]
  have hreal' : LSeriesSummable
      (fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) (s.re : ℂ) :=
    (LSeriesSummable_congr (s.re : ℂ) fun _ => Complex.ofReal_natCast _).mp hreal
  exact (LSeriesSummable_iff_of_re_eq_re (by simp)).mp hreal'

/-- The Dirichlet series over all nonzero ideals of `𝓞 K` is absolutely summable and sums to
`dedekindZeta K s` for `1 < s.re`. -/
lemma hasSum_nonzeroIdeals_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} => ‖(Ideal.absNorm I.1 : ℂ) ^ (-s)‖) ∧
      HasSum (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} => (Ideal.absNorm I.1 : ℂ) ^ (-s))
        (dedekindZeta K s) := by
  classical
  have hLS : LSeriesSummable (fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s :=
    dedekindZeta_LSeriesSummable K hs
  have hfib_fin : ∀ n : ℕ, Finite {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = n} := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have : IsEmpty {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = 0} :=
        ⟨fun ⟨⟨J, hJ⟩, h0⟩ => hJ (Ideal.absNorm_eq_zero_iff.mp h0)⟩
      infer_instance
    · have hfin : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
        Set.finite_coe_iff.mpr (Ring.HasFiniteQuotients.finite_absNorm_eq n)
      exact Finite.of_injective
        (fun x : {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = n} =>
          (⟨x.1.1, x.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}))
        (fun ⟨⟨x, _⟩, _⟩ ⟨⟨y, _⟩, _⟩ h => by
          have hxy : x = y := congrArg Subtype.val h
          subst hxy; rfl)
  have hterm : ∀ n : ℕ,
      LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ)) s n =
        ∑' I : {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = n},
          (Ideal.absNorm I.1.1 : ℂ) ^ (-s) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [LSeries.term_zero]
      have : IsEmpty {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = 0} :=
        ⟨fun ⟨⟨J, hJ⟩, h0⟩ => hJ (Ideal.absNorm_eq_zero_iff.mp h0)⟩
      simp
    · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
      let e : {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = n} ≃
          {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, fun h => hn (by rw [← x.2, h, Ideal.absNorm_bot])⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have : Fintype {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = n} :=
        Fintype.ofFinite _
      rw [tsum_congr (fun I : {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = n} =>
        show (Ideal.absNorm I.1.1 : ℂ) ^ (-s) = (n : ℂ) ^ (-s) by rw [I.2])]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, Nat.card_congr e]
  have hnorm_term : ∀ n : ℕ,
      ‖LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ)) s n‖ =
        ∑' I : {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = n},
          ‖(Ideal.absNorm I.1.1 : ℂ) ^ (-s)‖ := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [LSeries.term_zero, norm_zero]
      have : IsEmpty {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = 0} :=
        ⟨fun ⟨⟨J, hJ⟩, h0⟩ => hJ (Ideal.absNorm_eq_zero_iff.mp h0)⟩
      simp
    · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, norm_mul,
        Complex.norm_natCast]
      let e : {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = n} ≃
          {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, fun h => hn (by rw [← x.2, h, Ideal.absNorm_bot])⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have : Fintype {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = n} :=
        Fintype.ofFinite _
      rw [tsum_congr (fun I : {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = n} =>
        show ‖(Ideal.absNorm I.1.1 : ℂ) ^ (-s)‖ = ‖(n : ℂ) ^ (-s)‖ by rw [I.2])]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, Nat.card_congr e]
  let eSigma : (Σ n : ℕ, {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = n}) ≃
      {I : Ideal (𝓞 K) // I ≠ ⊥} :=
    Equiv.sigmaFiberEquiv (fun I : {J : Ideal (𝓞 K) // J ≠ ⊥} => Ideal.absNorm I.1)
  have hnorm_sum_sigma :
      Summable (fun p : Σ n : ℕ, {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = n} =>
        ‖(Ideal.absNorm (eSigma p).1 : ℂ) ^ (-s)‖) := by
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => by have := hfib_fin n; exact Summable.of_finite, ?_⟩
    have hsn : Summable (fun n => ‖LSeries.term
        (fun m => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ)) s n‖) := hLS.norm
    exact hsn.congr (fun n => hnorm_term n)
  have hnorm_sum : Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} => ‖(Ideal.absNorm I.1 : ℂ) ^ (-s)‖) :=
    eSigma.summable_iff.mp hnorm_sum_sigma
  refine ⟨hnorm_sum, ?_⟩
  have hsum_val : Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} => (Ideal.absNorm I.1 : ℂ) ^ (-s)) :=
    hnorm_sum.of_norm
  have htsum_eq : ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (Ideal.absNorm I.1 : ℂ) ^ (-s) =
      dedekindZeta K s := by
    rw [← eSigma.tsum_eq]
    have hsum_sigma : Summable (fun p : Σ n : ℕ, {I : {J : Ideal (𝓞 K) // J ≠ ⊥} // Ideal.absNorm I.1 = n} =>
        (Ideal.absNorm (eSigma p).1 : ℂ) ^ (-s)) := eSigma.summable_iff.mpr hsum_val
    rw [hsum_sigma.tsum_sigma' (fun n => by have := hfib_fin n; exact Summable.of_finite)]
    rw [NumberField.dedekindZeta, LSeries]
    exact tsum_congr (fun n => (hterm n).symm)
  exact htsum_eq ▸ hsum_val.hasSum

private lemma natCast_prod_cpow {ι : Type*} (S : Finset ι) (f : ι → ℕ) (z : ℂ) :
    ((∏ i ∈ S, f i : ℕ) : ℂ) ^ z = ∏ i ∈ S, (f i : ℂ) ^ z := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Nat.cast_mul, ← ih]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast]
    exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) z

private lemma natCast_pow_cpow (a k : ℕ) (z : ℂ) :
    ((a ^ k : ℕ) : ℂ) ^ z = ((a : ℂ) ^ z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_mul, ← ih]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast]
    exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) z

private lemma prod_one_sub_inv_eq_tsum_supported {ι : Type*} [DecidableEq ι]
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ < 1) (S : Finset ι) :
    ∏ i ∈ S, (1 - c i)⁻¹ =
      ∑' e : {e : ι →₀ ℕ // e.support ⊆ S}, e.1.prod (fun i n => c i ^ n) := by
  have hgeom : ∀ i : ι, HasSum (fun n : ℕ => c i ^ n) (1 - c i)⁻¹ :=
    fun i => hasSum_geometric_of_norm_lt_one (hc i)
  have hnorm_geom : ∀ i : ι, Summable (fun n : ℕ => ‖c i ^ n‖) := fun i => by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hc i)
  have hmain : ∀ T : Finset ι,
      Summable (fun e : {e : ι →₀ ℕ // e.support ⊆ T} => ‖e.1.prod (fun i n => c i ^ n)‖) ∧
      HasSum (fun e : {e : ι →₀ ℕ // e.support ⊆ T} => e.1.prod (fun i n => c i ^ n))
        (∏ i ∈ T, (1 - c i)⁻¹) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      have huniq : Unique {e : ι →₀ ℕ // e.support ⊆ ∅} :=
        { default := ⟨0, by simp⟩
          uniq := fun ⟨e, he⟩ => Subtype.ext (Finsupp.support_eq_empty.mp (Finset.subset_empty.mp he)) }
      refine ⟨Summable.of_finite, ?_⟩
      rw [Finset.prod_empty]
      have h0 : (default : {e : ι →₀ ℕ // e.support ⊆ ∅}).1 = 0 :=
        Finsupp.support_eq_empty.mp (Finset.subset_empty.mp (default : {e : ι →₀ ℕ // e.support ⊆ ∅}).2)
      have hhs := hasSum_unique
        (f := fun e : {e : ι →₀ ℕ // e.support ⊆ ∅} => e.1.prod (fun i n => c i ^ n))
      rw [h0, Finsupp.prod_zero_index] at hhs
      exact hhs
    | insert v T hv ih =>
      let eqv : ℕ × {e : ι →₀ ℕ // e.support ⊆ T} ≃ {e : ι →₀ ℕ // e.support ⊆ insert v T} :=
        { toFun := fun ⟨n, ⟨e, he⟩⟩ =>
            ⟨Finsupp.single v n + e, by
              intro w hw
              rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
              · rw [Finset.mem_insert]; left
                exact Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
              · exact Finset.mem_insert_of_mem (he h2)⟩
          invFun := fun ⟨e, he⟩ =>
            ⟨e v, ⟨e.erase v, by
              intro w hw
              rw [Finsupp.support_erase, Finset.mem_erase] at hw
              exact (Finset.mem_insert.mp (he hw.2)).resolve_left hw.1⟩⟩
          left_inv := fun ⟨n, ⟨e, he⟩⟩ => by
            have hev : e v = 0 := Finsupp.notMem_support_iff.mp (fun h => hv (he h))
            apply Prod.ext
            · simp [hev]
            · apply Subtype.ext
              ext w
              by_cases hwv : w = v
              · subst hwv; simp [hev]
              · simp [Finsupp.erase_ne hwv]
          right_inv := fun ⟨e, he⟩ => by
            apply Subtype.ext
            ext w
            by_cases hwv : w = v
            · subst hwv; simp
            · simp [Finsupp.erase_ne hwv, Ne.symm hwv] }
      have hmul : ∀ (n : ℕ) (e : {e : ι →₀ ℕ // e.support ⊆ T}),
          (eqv (n, e)).1.prod (fun i k => c i ^ k) =
            c v ^ n * e.1.prod (fun i k => c i ^ k) := by
        intro n ⟨e, he⟩
        have hdisj : Disjoint (Finsupp.single v n).support e.support := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          have := Finset.mem_singleton.mp (Finsupp.support_single_subset hw1)
          subst this
          exact hv (he hw2)
        change (Finsupp.single v n + e).prod (fun i k => c i ^ k) = _
        rw [Finsupp.prod_add_index_of_disjoint hdisj]
        simp [Finsupp.prod_single_index]
      constructor
      · rw [← eqv.summable_iff]
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
          ((hnorm_geom v).mul_of_nonneg ih.1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
        change ‖(eqv p).1.prod (fun i k => c i ^ k)‖ ≤ _
        rw [hmul p.1 p.2, norm_mul]
      · rw [Finset.prod_insert hv, ← eqv.hasSum_iff]
        have hcomp : ((fun e : {e : ι →₀ ℕ // e.support ⊆ insert v T} =>
            e.1.prod (fun i k => c i ^ k)) ∘ eqv) =
            (fun p => c v ^ p.1 * p.2.1.prod (fun i k => c i ^ k)) := by
          ext ⟨n, e⟩; exact hmul n e
        rw [hcomp]
        have : T3Space ℂ := inferInstance
        apply (hgeom v).mul ih.2
        apply summable_mul_of_summable_norm (hnorm_geom v) ih.1
  exact (hmain S).2.tsum_eq.symm

/-- Partial Euler product over a finite set `S` of primes equals the sum over ideals supported in `S`. -/
lemma prod_eulerFactor_eq_tsum_supported {s : ℂ} (hs : 1 < s.re)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ =
      ∑' e : {e : HeightOneSpectrum (𝓞 K) →₀ ℕ // e.support ⊆ S},
        (Ideal.absNorm (finsuppEquivNonzeroIdeal K e.1).1 : ℂ) ^ (-s) := by
  classical
  have hnorm_lt : ∀ v : HeightOneSpectrum (𝓞 K), ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
    intro v
    have hgt : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_heightOneSpectrum K v
    have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by positivity
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hgt) (by linarith)
  rw [prod_one_sub_inv_eq_tsum_supported (fun v : HeightOneSpectrum (𝓞 K) =>
    (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) hnorm_lt S]
  refine tsum_congr fun ⟨e, _⟩ => ?_
  rw [absNorm_finsuppEquivNonzeroIdeal, Finsupp.prod, Finsupp.prod, natCast_prod_cpow]
  exact Finset.prod_congr rfl fun v _ => (natCast_pow_cpow _ _ _).symm

/-- **Euler product for the Dedekind zeta function**: for `1 < s.re`,
`∏_v (1 - (absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ = dedekindZeta K s`. -/
theorem dedekindZeta_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) => (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (dedekindZeta K s) := by
  classical
  obtain ⟨hnormI, hsumI⟩ := hasSum_nonzeroIdeals_dedekindZeta K hs
  let eqv := finsuppEquivNonzeroIdeal K
  let g : (HeightOneSpectrum (𝓞 K) →₀ ℕ) → ℂ :=
    fun e => (Ideal.absNorm (eqv e).1 : ℂ) ^ (-s)
  have hnorm : Summable (fun e => ‖g e‖) := eqv.summable_iff.mpr hnormI
  have hsum : HasSum g (dedekindZeta K s) := eqv.hasSum_iff.mpr hsumI
  rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hnorm.hasSum) ε hε
  refine ⟨T.biUnion Finsupp.support, fun S hS => ?_⟩
  rw [dist_eq_norm, prod_eulerFactor_eq_tsum_supported K hs S]
  set A : Set (HeightOneSpectrum (𝓞 K) →₀ ℕ) := {e | e.support ⊆ S}
  have hsplit : (∑' e : A, g e.1) + (∑' e : (Aᶜ : Set _), g e.1) = dedekindZeta K s := by
    rw [hnorm.of_norm.tsum_subtype_add_tsum_subtype_compl A, hsum.tsum_eq]
  have hdiff : (∑' e : A, g e.1) - dedekindZeta K s = -(∑' e : (Aᶜ : Set _), g e.1) :=
    sub_eq_of_eq_add' (by rw [← hsplit]; ring)
  change ‖(∑' e : A, g e.1) - dedekindZeta K s‖ < ε
  rw [hdiff, norm_neg]
  have htail_le : ‖∑' e : (Aᶜ : Set _), g e.1‖ ≤ ∑' e : (Aᶜ : Set _), ‖g e.1‖ :=
    norm_tsum_le_tsum_norm (hnorm.subtype _)
  have hTsub : (T : Set _) ⊆ A := by
    intro e he
    exact (Finset.subset_biUnion_of_mem Finsupp.support he).trans hS
  have hcompl_sub : Aᶜ ⊆ (T : Set _)ᶜ := Set.compl_subset_compl.mpr hTsub
  have hmono : (∑' e : (Aᶜ : Set _), ‖g e.1‖) ≤ ∑' e : ((T : Set _)ᶜ : Set _), ‖g e.1‖ := by
    rw [tsum_subtype Aᶜ (fun e => ‖g e‖), tsum_subtype (T : Set _)ᶜ (fun e => ‖g e‖)]
    exact Summable.tsum_le_tsum
      (fun e => by
        by_cases he : e ∈ Aᶜ
        · rw [Set.indicator_of_mem he, Set.indicator_of_mem (hcompl_sub he)]
        · rw [Set.indicator_of_notMem he]
          exact Set.indicator_apply_nonneg (fun _ => norm_nonneg _))
      (hnorm.indicator _) (hnorm.indicator _)
  have hTlt : (∑' e : ((T : Set _)ᶜ : Set _), ‖g e.1‖) < ε := by
    have hTsum : (∑' e : (T : Set _), ‖g e.1‖) = ∑ e ∈ T, ‖g e‖ := by
      rw [tsum_subtype (T : Set _) (fun e => ‖g e‖),
        tsum_eq_sum (s := T) (fun e he => Set.indicator_of_notMem he _)]
      exact Finset.sum_congr rfl fun e he => Set.indicator_of_mem he _
    have hsplit_norm : (∑ e ∈ T, ‖g e‖) + (∑' e : ((T : Set _)ᶜ : Set _), ‖g e.1‖) = ∑' e, ‖g e‖ := by
      rw [← hTsum, hnorm.tsum_subtype_add_tsum_subtype_compl (T : Set _)]
    have hdist := hT T le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  exact lt_of_le_of_lt (htail_le.trans hmono) hTlt

private lemma absNorm_eq_natCard {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) :
    Ideal.absNorm I = Nat.card (𝓞 F ⧸ I) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]
  rfl

/-- Isomorphic number fields have the same Dedekind zeta function. -/
theorem dedekindZeta_eq_of_ringEquiv {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (e : K₁ ≃+* K₂) (s : ℂ) :
    dedekindZeta K₁ s = dedekindZeta K₂ s := by
  unfold NumberField.dedekindZeta
  congr 1
  ext n
  congr 1
  let eAlg : K₁ ≃ₐ[ℤ] K₂ := RingEquiv.toIntAlgEquiv e
  let eO : 𝓞 K₁ ≃+* 𝓞 K₂ :=
    { toFun := fun x => ⟨e x.1, x.2.map eAlg.toAlgHom⟩
      invFun := fun y => ⟨e.symm y.1, y.2.map eAlg.symm.toAlgHom⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add e x.1 y.1) }
  have habs₁ : ∀ I : Ideal (𝓞 K₁), Ideal.absNorm (Ideal.map eO.toRingHom I) = Ideal.absNorm I := by
    intro I
    have hq : (𝓞 K₁ ⧸ I) ≃+* (𝓞 K₂ ⧸ Ideal.map eO.toRingHom I) :=
      Ideal.quotientEquiv I (Ideal.map eO.toRingHom I) eO rfl
    rw [absNorm_eq_natCard, absNorm_eq_natCard]
    exact Nat.card_congr hq.symm.toEquiv
  have habs₂ : ∀ J : Ideal (𝓞 K₂), Ideal.absNorm (Ideal.map eO.symm.toRingHom J) = Ideal.absNorm J := by
    intro J
    have hq : (𝓞 K₂ ⧸ J) ≃+* (𝓞 K₁ ⧸ Ideal.map eO.symm.toRingHom J) :=
      Ideal.quotientEquiv J (Ideal.map eO.symm.toRingHom J) eO.symm rfl
    rw [absNorm_eq_natCard, absNorm_eq_natCard]
    exact Nat.card_congr hq.symm.toEquiv
  refine Nat.card_congr
    { toFun := fun I => ⟨Ideal.map eO.toRingHom I.1, (habs₁ I.1).trans I.2⟩
      invFun := fun J => ⟨Ideal.map eO.symm.toRingHom J.1, (habs₂ J.1).trans J.2⟩
      left_inv := fun I => Subtype.ext (by
        dsimp only
        rw [Ideal.map_map]
        have : eO.symm.toRingHom.comp eO.toRingHom = RingHom.id _ := by ext x; simp
        rw [this, Ideal.map_id])
      right_inv := fun J => Subtype.ext (by
        dsimp only
        rw [Ideal.map_map]
        have : eO.toRingHom.comp eO.symm.toRingHom = RingHom.id _ := by ext x; simp
        rw [this, Ideal.map_id]) }

/-- For `1 < s.re`, `NumberField.dedekindZeta ℚ s = riemannZeta s`. -/
theorem dedekindZeta_rat_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, NumberField.dedekindZeta]
  refine LSeries_congr (fun {n} hn => ?_) s
  change ((Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} : ℕ) : ℂ) = 1
  norm_cast
  let eZ : ℤ ≃+* 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm
  have huniq : Unique {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} :=
    { default := ⟨Ideal.map (eZ : ℤ →+* 𝓞 ℚ) (Ideal.span {(n : ℤ)}), by
        have hq : (ℤ ⧸ Ideal.span {(n : ℤ)}) ≃+*
            (𝓞 ℚ ⧸ Ideal.map (eZ : ℤ →+* 𝓞 ℚ) (Ideal.span {(n : ℤ)})) :=
          Ideal.quotientEquiv _ _ eZ rfl
        rw [absNorm_eq_natCard, ← Nat.card_congr hq.toEquiv]
        rw [Nat.card_congr (Int.quotientSpanEquivZMod (n : ℤ)).toEquiv]
        simp [Nat.card_zmod]⟩
      uniq := fun ⟨I, hI⟩ => by
        apply Subtype.ext
        dsimp only
        let J : Ideal ℤ := Ideal.map (eZ.symm : 𝓞 ℚ →+* ℤ) I
        have hIJ : I = Ideal.map (eZ : ℤ →+* 𝓞 ℚ) J := by
          dsimp [J]
          rw [Ideal.map_map]
          have : (eZ : ℤ →+* 𝓞 ℚ).comp (eZ.symm : 𝓞 ℚ →+* ℤ) = RingHom.id _ := by ext x; simp
          rw [this, Ideal.map_id]
        obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal J
        have hq : (ℤ ⧸ J) ≃+* (𝓞 ℚ ⧸ I) :=
          Ideal.quotientEquiv J I eZ hIJ
        have hcard : a.natAbs = n := by
          have h1 : Nat.card (ℤ ⧸ J) = n := by
            rw [Nat.card_congr hq.toEquiv, ← absNorm_eq_natCard]
            exact hI
          rw [ha] at h1
          rw [Nat.card_congr (Int.quotientSpanEquivZMod a).toEquiv, Nat.card_zmod] at h1
          exact h1
        rw [hIJ, ha]
        congr 1
        rcases Int.natAbs_eq a with hpos | hneg
        · rw [hpos, hcard]
        · rw [hneg, hcard]
          change Ideal.span {-(n : ℤ)} = Ideal.span {(n : ℤ)}
          exact Ideal.span_singleton_neg (n : ℤ) }
  exact Nat.card_unique

end DedekindZetaEulerProduct

end Reductions.Analytic

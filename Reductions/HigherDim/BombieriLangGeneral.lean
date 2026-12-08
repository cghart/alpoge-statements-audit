import Reductions.HigherDim.BombieriLang

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace Reductions.HigherDim.BombieriLang

open MvPolynomial NumberField Module Height

/-! ### Part 4: Algebraic preliminaries for `BombieriLangHeights → GeneralOver → BombieriLang` -/

/-- Any number field `k` embedded in a char-0 field `K` forms a scalar tower `ℚ → k → K`. -/
lemma isScalarTower_rat (k K : Type) [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] :
    IsScalarTower ℚ k K :=
  IsScalarTower.of_algebraMap_eq'
    (Subsingleton.elim (algebraMap ℚ K) ((algebraMap k K).comp (algebraMap ℚ k)))

/-- Inclusion of `Algebra.adjoin ℚ s` into `IntermediateField.adjoin ℚ s` as a ring hom. -/
noncomputable def algebraAdjoinToIntermediateFieldHom {K : Type} [Field K] [CharZero K] (s : Set K) :
    Algebra.adjoin ℚ s →+* IntermediateField.adjoin ℚ s where
  toFun x := ⟨x.1, IntermediateField.algebra_adjoin_le_adjoin ℚ s x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `Algebra (Algebra.adjoin ℚ s) (IntermediateField.adjoin ℚ s)` via the canonical inclusion. -/
noncomputable local instance algebraAdjoinToIntermediateField {K : Type} [Field K] [CharZero K]
    (s : Set K) :
    Algebra (Algebra.adjoin ℚ s) (IntermediateField.adjoin ℚ s) :=
  (algebraAdjoinToIntermediateFieldHom s).toAlgebra

local instance isScalarTower_algebraAdjoin_intermediateField {K : Type} [Field K] [CharZero K]
    (s : Set K) :
    IsScalarTower (Algebra.adjoin ℚ s) (IntermediateField.adjoin ℚ s) K :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Every element of `IntermediateField.adjoin ℚ s` is a quotient of elements of
`Algebra.adjoin ℚ s`, so `IntermediateField.adjoin ℚ s` is the fraction field of
`Algebra.adjoin ℚ s`. -/
lemma isFractionRing_algebraAdjoin_intermediateField {K : Type} [Field K] [CharZero K] (s : Set K) :
    IsFractionRing (Algebra.adjoin ℚ s) (IntermediateField.adjoin ℚ s) := by
  let R := Algebra.adjoin ℚ s
  let L := IntermediateField.adjoin ℚ s
  have hSub : (L : Set K) ⊆ {z | ∃ a b : R, (b : K) ≠ 0 ∧ (b : K) * z = (a : K)} := by
    let F₀ : Subfield K :=
      { carrier := {z | ∃ a b : R, (b : K) ≠ 0 ∧ (b : K) * z = a}
        mul_mem' := by
          rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          push_cast; linear_combination (b₂ : K) * y * h₁ + a₁ * h₂
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          push_cast; linear_combination (b₂ : K) * h₁ + (b₁ : K) * h₂
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        neg_mem' := by
          rintro x ⟨a, b, hb, h₁⟩
          refine ⟨-a, b, hb, ?_⟩
          push_cast; linear_combination -h₁
        inv_mem' := by
          rintro x ⟨a, b, hb, h₁⟩
          by_cases hx : x = 0
          · subst hx; exact ⟨0, 1, one_ne_zero, by simp⟩
          · have ha : (a : K) ≠ 0 := by rw [← h₁]; exact mul_ne_zero hb hx
            refine ⟨b, a, ha, ?_⟩
            rw [← h₁]; field_simp [hb, hx] }
    have hle : L ≤ { F₀ with algebraMap_mem' := fun q => ⟨algebraMap ℚ R q, 1, one_ne_zero, by simp⟩ } := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      exact ⟨⟨x, Algebra.subset_adjoin hx⟩, 1, one_ne_zero, by simp⟩
    exact hle
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have hb0 : (b : K) ≠ 0 := fun h0 => (mem_nonZeroDivisors_iff_ne_zero.mp hb) (Subtype.ext h0)
    exact isUnit_iff_ne_zero.mpr fun h0 => hb0 (congrArg Subtype.val h0)
  · intro u
    rcases hSub u.2 with ⟨a, b, hb, hab⟩
    refine ⟨⟨a, ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 => hb (congrArg Subtype.val h0)⟩⟩, ?_⟩
    apply Subtype.ext
    change (u : K) * (b : K) = (a : K)
    rw [mul_comm]; exact hab
  · intro a b hab
    have : a = b := Subtype.ext (congrArg (fun x : L => (x : K)) hab)
    exact ⟨1, by simp [this]⟩

/-- Basis of Kähler differentials `bK : Basis (Fin n) K Ω[K⁄ℚ]` satisfying
`bK j = KaehlerDifferential.D ℚ K (t j)` for a transcendence basis `t` of a char-0 field `K / ℚ`. -/
lemma exists_kaehlerBasis {K : Type} [Field K] [CharZero K] {n : ℕ}
    {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) :
    ∃ bK : Basis (Fin n) K Ω[K⁄ℚ],
      ∀ j, bK j = KaehlerDifferential.D ℚ K (t j) := by
  let A := MvPolynomial (Fin n) ℚ
  let B := Algebra.adjoin ℚ (Set.range t)
  let L := IntermediateField.adjoin ℚ (Set.range t)
  letI algAK : Algebra A K := (aeval t : A →ₐ[ℚ] K).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ A K := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap ℚ K r = aeval t (C r)
    rw [aeval_C]
  -- Show `Algebra.FormallyEtale A K` via `A ≃ B → L → K`.
  let eAB : A ≃ₐ[ℚ] B := ht.1.aevalEquiv
  letI algAB : Algebra A B := eAB.toRingEquiv.toRingHom.toAlgebra
  haveI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun p => by
    change aeval t p = (eAB p : K)
    exact (ht.1.algebraMap_aevalEquiv p).symm
  let eAB_A : A ≃ₐ[A] B := { eAB.toRingEquiv with commutes' := fun _ => rfl }
  haveI : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_equiv eAB_A
  haveI : IsFractionRing B L := isFractionRing_algebraAdjoin_intermediateField (Set.range t)
  haveI : Algebra.FormallyEtale B L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors B)
  haveI : Algebra.IsAlgebraic L K := ht.isAlgebraic_field
  haveI : Algebra.IsSeparable L K := inferInstance
  haveI : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  haveI : Algebra.FormallyEtale B K := Algebra.FormallyEtale.comp B L K
  haveI : Algebra.FormallyEtale A K := Algebra.FormallyEtale.comp A B K
  -- Base-change the canonical basis `{dX_j}` of `Ω[A⁄ℚ]` to `Ω[K⁄ℚ]`.
  have hbc : IsBaseChange K (KaehlerDifferential.map ℚ ℚ A K) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale ℚ A K
  let bK : Basis (Fin n) K Ω[K⁄ℚ] :=
    hbc.basis (KaehlerDifferential.mvPolynomialBasis ℚ (Fin n))
  refine ⟨bK, fun j => ?_⟩
  rw [hbc.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D]
  change KaehlerDifferential.D ℚ K (aeval t (X j)) = KaehlerDifferential.D ℚ K (t j)
  rw [aeval_X]

/-- Every pluricanonical form in `PluriForm ℚ K n m` is a `K`-multiple of `tprod (wedgeD ℚ n t)`. -/
lemma pluriForm_eq_smul_tprod_wedgeD {K : Type} [Field K] [CharZero K] {n m : ℕ}
    {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t)
    (η : BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm ℚ K n m) :
    ∃ c : K, η = c •
      (PiTensorProduct.tprod K fun _ : Fin m =>
        BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD ℚ n t :
        BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm ℚ K n m) := by
  rcases exists_kaehlerBasis ht with ⟨bK, hbK⟩
  have hwedge_eq : exteriorPower.ιMulti K n bK =
      BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD ℚ n t := by
    unfold BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD
    congr 1; exact funext hbK
  have hiMulti_eq : ∀ v : Fin n → Ω[K⁄ℚ],
      exteriorPower.ιMulti K n v =
        bK.det v • BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD ℚ n t := by
    have hmap : exteriorPower.ιMulti K n =
        (LinearMap.toSpanSingleton K (⋀[K]^n Ω[K⁄ℚ])
          (BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD ℚ n t)).compAlternatingMap
          bK.det := by
      refine Basis.ext_alternating bK fun i hi => ?_
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
      change exteriorPower.ιMulti K n (bK ∘ σ) =
        bK.det (bK ∘ σ) • BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD ℚ n t
      rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Basis.det_self, hwedge_eq]
      simp [Units.smul_def, Int.cast_smul_eq_zsmul]
    intro v
    exact congrFun (congrArg DFunLike.coe hmap) v
  have htop_ext : ∀ α : ⋀[K]^n Ω[K⁄ℚ],
      ∃ c : K, α = c • BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD ℚ n t := by
    intro α
    have hmem : α ∈ Submodule.span K (Set.range (exteriorPower.ιMulti K n)) := by
      rw [exteriorPower.ιMulti_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨v, rfl⟩
      exact ⟨bK.det v, hiMulti_eq v⟩
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
      exact ⟨cx + cy, by rw [add_smul]⟩
    · rintro a x _ ⟨cx, rfl⟩
      exact ⟨a * cx, by rw [mul_smul]⟩
  refine PiTensorProduct.induction_on η ?_ ?_
  · intro r g
    choose c hc using fun e : Fin m => htop_ext (g e)
    refine ⟨r * ∏ e : Fin m, c e, ?_⟩
    have hg : g = fun e =>
        c e • BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD ℚ n t :=
      funext hc
    rw [hg, MultilinearMap.map_smul_univ, smul_smul]
    rfl
  · rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    exact ⟨cx + cy, by rw [add_smul]⟩

/-- Dual basis of derivations `D : Basis (Fin n) K (Derivation ℚ K K)` satisfying
`D i (t j) = if i = j then 1 else 0` for a transcendence basis `t` of a char-0 field `K / ℚ`. -/
lemma exists_dual_derivations {K : Type} [Field K] [CharZero K] {n : ℕ}
    {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) :
    ∃ D : Basis (Fin n) K (Derivation ℚ K K),
      ∀ i j, D i (t j) = if i = j then 1 else 0 := by
  rcases exists_kaehlerBasis ht with ⟨bK, hbK_apply⟩
  let D : Basis (Fin n) K (Derivation ℚ K K) :=
    bK.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation (R := ℚ) (S := K) (M := K))
  refine ⟨D, fun i j => ?_⟩
  change bK.dualBasis i (KaehlerDifferential.D ℚ K (t j)) = if i = j then 1 else 0
  rw [← hbK_apply j]
  simpa [eq_comm] using bK.dualBasis_apply_self i j

/-- Over a number field `k`, `Ω[K⁄ℚ] ≃ₗ[K] Ω[K⁄k]` via `KaehlerDifferential.map ℚ k K K`. -/
noncomputable def kaehlerEquivOfNumberField (k K : Type) [Field k] [NumberField k]
    [Field K] [CharZero K] [Algebra k K] :
    Ω[K⁄ℚ] ≃ₗ[K] Ω[K⁄k] := by
  haveI : IsScalarTower ℚ k K := isScalarTower_rat k K
  have hsurj : Function.Surjective (KaehlerDifferential.map ℚ k K K) :=
    KaehlerDifferential.map_surjective ℚ k K
  have hinj : Function.Injective (KaehlerDifferential.map ℚ k K K) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    haveI : Algebra.IsSeparable ℚ k := inferInstance
    haveI : Algebra.FormallyEtale ℚ k := Algebra.FormallyEtale.of_isSeparable ℚ k
    haveI : Subsingleton Ω[k⁄ℚ] := inferInstance
    rcases (KaehlerDifferential.exact_mapBaseChange_map ℚ k K x).mp hx with ⟨y, rfl⟩
    have hy : y = 0 := Subsingleton.elim _ _
    rw [hy, map_zero]
  exact LinearEquiv.ofBijective (KaehlerDifferential.map ℚ k K K) ⟨hinj, hsurj⟩

lemma kaehlerEquivOfNumberField_D (k K : Type) [Field k] [NumberField k]
    [Field K] [CharZero K] [Algebra k K] (x : K) :
    kaehlerEquivOfNumberField k K (KaehlerDifferential.D ℚ K x) =
      KaehlerDifferential.D k K x := by
  haveI : IsScalarTower ℚ k K := isScalarTower_rat k K
  exact KaehlerDifferential.map_D ℚ k K K x

/-- Induced `K`-linear equivalence on pluricanonical forms `PluriForm ℚ K n m ≃ₗ[K] PluriForm k K n m`. -/
noncomputable def pluriFormEquivOfNumberField (k K : Type) [Field k] [NumberField k]
    [Field K] [CharZero K] [Algebra k K] (n m : ℕ) :
    BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm ℚ K n m ≃ₗ[K]
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.PluriForm k K n m :=
  PiTensorProduct.congr fun _ : Fin m =>
    LinearEquiv.ofLinearMap
      (exteriorPower.map n (kaehlerEquivOfNumberField k K).toLinearMap)
      (exteriorPower.map n (kaehlerEquivOfNumberField k K).symm.toLinearMap)
      (by
        rw [← exteriorPower.map_comp]
        have : (kaehlerEquivOfNumberField k K).toLinearMap.comp
            (kaehlerEquivOfNumberField k K).symm.toLinearMap = LinearMap.id :=
          (kaehlerEquivOfNumberField k K).comp_symm
        rw [this, exteriorPower.map_id])
      (by
        rw [← exteriorPower.map_comp]
        have : (kaehlerEquivOfNumberField k K).symm.toLinearMap.comp
            (kaehlerEquivOfNumberField k K).toLinearMap = LinearMap.id :=
          (kaehlerEquivOfNumberField k K).symm_comp
        rw [this, exteriorPower.map_id])

lemma pluriFormEquivOfNumberField_tprod_wedgeD (k K : Type) [Field k] [NumberField k]
    [Field K] [CharZero K] [Algebra k K] (n m : ℕ) (z : Fin m → Fin n → K) :
    pluriFormEquivOfNumberField k K n m
        (PiTensorProduct.tprod K fun e =>
          BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD ℚ n (z e)) =
      PiTensorProduct.tprod K fun e =>
        BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.wedgeD k n (z e) := by
  simp only [pluriFormEquivOfNumberField, PiTensorProduct.congr_tprod]
  congr 1
  funext e
  simp only [LinearEquiv.coe_ofLinearMap]
  unfold BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD
    BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.wedgeD
  rw [exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  exact kaehlerEquivOfNumberField_D k K (z e i)

/-- Every valuation subring `O` of `K` containing `ℚ` automatically contains every number field
`k` embedded in `K` (since `k/ℚ` is algebraic and `O` is integrally closed in `K`). -/
lemma mem_valuationSubring_of_rat_sub {k K : Type} [Field k] [NumberField k]
    [Field K] [CharZero K] [Algebra k K] (O : ValuationSubring K)
    (hQ : ∀ a : ℚ, algebraMap ℚ K a ∈ O) (c : k) :
    algebraMap k K c ∈ O := by
  haveI : IsScalarTower ℚ k K := isScalarTower_rat k K
  have hint : IsIntegral ℚ (algebraMap k K c) :=
    (Algebra.IsIntegral.isIntegral c).map (IsScalarTower.toAlgHom ℚ k K)
  rcases hint with ⟨p, hpmonic, hpeval⟩
  by_contra hc
  have hcinv : (algebraMap k K c)⁻¹ ∈ O := by
    rcases O.mem_or_inv_mem (algebraMap k K c) with h | h
    · exact absurd h hc
    · exact h
  have hc0 : algebraMap k K c ≠ 0 := by
    intro h0; exact hc (h0 ▸ O.zero_mem)
  set d := p.natDegree
  have hd : 1 ≤ d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpmonic h0
    rw [hp1, Polynomial.eval₂_one] at hpeval
    exact one_ne_zero hpeval
  have hsum : (algebraMap k K c) ^ d +
      ∑ i ∈ Finset.range d, algebraMap ℚ K (p.coeff i) * (algebraMap k K c) ^ i = 0 := by
    have h1 := hpeval
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hpmonic.coeff_natDegree,
      map_one, one_mul, add_comm] at h1
    exact h1
  have hmul : algebraMap k K c =
      - ∑ i ∈ Finset.range d, algebraMap ℚ K (p.coeff i) * ((algebraMap k K c)⁻¹) ^ (d - 1 - i) := by
    have h2 : (algebraMap k K c) ^ d * ((algebraMap k K c)⁻¹) ^ (d - 1) = algebraMap k K c := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hc0), ← pow_succ']
      congr 1; omega
    have h3 := congrArg (· * ((algebraMap k K c)⁻¹) ^ (d - 1)) hsum
    simp only [zero_mul, add_mul, h2, Finset.sum_mul] at h3
    have h4 : ∑ i ∈ Finset.range d,
        algebraMap ℚ K (p.coeff i) * (algebraMap k K c) ^ i * ((algebraMap k K c)⁻¹) ^ (d - 1) =
        ∑ i ∈ Finset.range d,
        algebraMap ℚ K (p.coeff i) * ((algebraMap k K c)⁻¹) ^ (d - 1 - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i ≤ d - 1 := by
        have := Finset.mem_range.mp hi; omega
      rw [mul_assoc]
      congr 1
      have hpow : (algebraMap k K c) ^ (d - 1) =
          (algebraMap k K c) ^ i * (algebraMap k K c) ^ (d - 1 - i) := by
        rw [← pow_add]; congr 1; omega
      rw [inv_pow, inv_pow, hpow, mul_inv]
      have hne : (algebraMap k K c) ^ i ≠ 0 := pow_ne_zero _ hc0
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [h4] at h3
    exact eq_neg_of_add_eq_zero_left h3
  rw [hmul] at hc
  exact hc (neg_mem (sum_mem fun i _ => mul_mem (hQ _) (pow_mem hcinv _)))

/-- Divisorial valuations over `ℚ` are automatically divisorial over any number field `k ⊆ K`. -/
lemma isDivisorial_of_rat {k K : Type} [Field k] [NumberField k]
    [Field K] [CharZero K] [Algebra k K]
    (n : ℕ) (O : ValuationSubring K)
    (hO : BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial ℚ n O) :
    BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial k n O := by
  haveI : IsScalarTower ℚ k K := isScalarTower_rat k K
  rcases hO with ⟨hQ, hneTop, z, hzO, hzVal⟩
  have hkO : ∀ c : k, algebraMap k K c ∈ O := mem_valuationSubring_of_rat_sub O hQ
  refine ⟨hkO, hneTop, z, hzO, fun P hP0 => ?_⟩
  let ιO : k →+* O :=
    { toFun := fun c => ⟨algebraMap k K c, hkO c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  let κ := IsLocalRing.ResidueField O
  let π : O →+* κ := IsLocalRing.residue O
  letI algkO : Algebra k O := ιO.toAlgebra
  letI algQO : Algebra ℚ O := (ιO.comp (algebraMap ℚ k)).toAlgebra
  letI algkκ : Algebra k κ := (π.comp ιO).toAlgebra
  haveI : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  haveI : IsScalarTower ℚ k κ := isScalarTower_rat k κ
  let zO : Fin (n - 1) → O := fun i => ⟨z i, hzO i⟩
  let zbar : Fin (n - 1) → κ := fun i => π (zO i)
  have hIndQ : AlgebraicIndependent ℚ zbar := by
    rw [algebraicIndependent_iff]
    intro Q hQ0
    by_contra hQne
    have hval1 : O.valuation (aeval z Q) = 1 := hzVal Q hQne
    have haeval_eq : (aeval zO Q : K) = aeval z Q := by
      have hcomp : O.subtype.comp (aeval zO : MvPolynomial (Fin (n - 1)) ℚ →ₐ[ℚ] O).toRingHom =
          (aeval z : MvPolynomial (Fin (n - 1)) ℚ →ₐ[ℚ] K).toRingHom := by
        ext i
        · exact congrArg (fun f : ℚ →+* K => f _) (Subsingleton.elim _ _)
        · simp [zO]
      exact RingHom.congr_fun hcomp Q
    have hπ0 : π (aeval zO Q) = 0 := by
      have hcomp : π.comp (aeval zO : MvPolynomial (Fin (n - 1)) ℚ →ₐ[ℚ] O).toRingHom =
          (aeval zbar : MvPolynomial (Fin (n - 1)) ℚ →ₐ[ℚ] κ).toRingHom := by
        ext i
        · exact congrArg (fun f : ℚ →+* κ => f _) (Subsingleton.elim _ _)
        · simp [zbar]
      rw [← hQ0]
      exact RingHom.congr_fun hcomp Q
    have hnotunit : ¬ IsUnit (aeval zO Q) := by
      intro hu
      have h1 : IsUnit (π (aeval zO Q)) := hu.map π
      rw [hπ0] at h1
      exact not_isUnit_zero h1
    have hlt : O.valuation (aeval zO Q : K) < 1 := by
      have hle : O.valuation (aeval zO Q : K) ≤ 1 := O.valuation_le_one (aeval zO Q)
      refine lt_of_le_of_ne hle fun heq => hnotunit ?_
      exact (ValuationSubring.valuation_eq_one_iff O (aeval zO Q)).mpr heq
    rw [haeval_eq, hval1] at hlt
    exact lt_irrefl 1 hlt
  haveI : Algebra.IsAlgebraic ℚ k := Algebra.IsAlgebraic.of_finite ℚ k
  have hIndk : AlgebraicIndependent k zbar :=
    (Algebra.IsAlgebraic.algebraicIndependent_iff ℚ k).mp hIndQ
  have hPbar : aeval zbar P ≠ 0 := by
    intro h0
    exact hP0 (algebraicIndependent_iff.mp hIndk P h0)
  have haevalP : (aeval zO P : K) = aeval z P := by
    have hcomp : O.subtype.comp (aeval zO : MvPolynomial (Fin (n - 1)) k →ₐ[k] O).toRingHom =
        (aeval z : MvPolynomial (Fin (n - 1)) k →ₐ[k] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        rfl
    exact RingHom.congr_fun hcomp P
  have hπP : π (aeval zO P) = aeval zbar P := by
    have hcomp : π.comp (aeval zO : MvPolynomial (Fin (n - 1)) k →ₐ[k] O).toRingHom =
        (aeval zbar : MvPolynomial (Fin (n - 1)) k →ₐ[k] κ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        rfl
    exact RingHom.congr_fun hcomp P
  have hunit : IsUnit (aeval zO P) := by
    by_contra hnu
    have hmemM : aeval zO P ∈ IsLocalRing.maximalIdeal O :=
      (IsLocalRing.mem_maximalIdeal (aeval zO P)).mpr hnu
    have h0 : π (aeval zO P) = 0 := (IsLocalRing.residue_eq_zero_iff (aeval zO P)).mpr hmemM
    rw [hπP] at h0
    exact hPbar h0
  rw [← haevalP]
  exact (ValuationSubring.valuation_eq_one_iff O (aeval zO P)).mp hunit

/-- Descending `IsGeneralType k K n` to `IsGeneralType ℚ K n` for a number field `k`. -/
lemma isGeneralType_rat_of_numberField {k K : Type} [Field k] [NumberField k]
    [Field K] [CharZero K] [Algebra k K] {n : ℕ}
    (h : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType k K n) :
    BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType ℚ K n := by
  haveI : IsScalarTower ℚ k K := isScalarTower_rat k K
  rcases h with ⟨⟨s, hs⟩, m, ω, ⟨hω0, g, hgInd, hgRat⟩, hReg⟩
  haveI : Algebra.IsAlgebraic ℚ k := Algebra.IsAlgebraic.of_finite ℚ k
  let eP := pluriFormEquivOfNumberField k K n m
  refine ⟨⟨s, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).mpr hs⟩, m,
    fun i => eP.symm (ω i), ?_, ?_⟩
  · refine ⟨fun h0 => hω0 ?_, g, (Algebra.IsAlgebraic.algebraicIndependent_iff ℚ k).mpr hgInd,
      fun i => ?_⟩
    · have h1 := congrArg eP h0
      rw [eP.apply_symm_apply, eP.map_zero] at h1
      exact h1
    · dsimp only; rw [hgRat i, eP.symm.map_smul]
  · intro i O hO
    rcases hReg i O (isDivisorial_of_rat n O hO) with ⟨t, c, z, hc, hz, hωeq⟩
    refine ⟨t, c, z, hc, hz, ?_⟩
    apply eP.injective
    rw [eP.apply_symm_apply, hωeq]
    change _ = eP.toLinearMap (∑ a, _)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = eP _
    rw [eP.map_smul, pluriFormEquivOfNumberField_tprod_wedgeD]

/-- Homogenizing a polynomial `Q : MvPolynomial (Fin (M + 1)) k` with respect to coordinate `b`. -/
noncomputable def homogenizeAt {k : Type} [Field k] {M : ℕ} (b : Fin (M + 1))
    (Q : MvPolynomial (Fin (M + 1)) k) : MvPolynomial (Fin (M + 1)) k :=
  ∑ m ∈ Q.support,
    monomial (m + Finsupp.single b (Q.totalDegree - m.sum fun _ a => a)) (Q.coeff m)

lemma homogenizeAt_isHomogeneous {k : Type} [Field k] {M : ℕ} (b : Fin (M + 1))
    (Q : MvPolynomial (Fin (M + 1)) k) :
    (homogenizeAt b Q).IsHomogeneous Q.totalDegree := by
  unfold homogenizeAt
  refine IsHomogeneous.sum Q.support _ Q.totalDegree fun m hm => ?_
  have hle : (m.sum fun _ a => a) ≤ Q.totalDegree := MvPolynomial.le_totalDegree hm
  apply isHomogeneous_monomial
  have hdeg : (m + Finsupp.single b (Q.totalDegree - m.sum fun _ a => a)).degree =
      (m.sum fun _ a => a) + (Q.totalDegree - m.sum fun _ a => a) := by
    rw [map_add]
    have h1 : (Finsupp.single b (Q.totalDegree - m.sum fun _ a => a)).degree =
        Q.totalDegree - m.sum fun _ a => a :=
      Finsupp.degree_single b _
    exact congrArg₂ (· + ·) rfl h1
  rw [hdeg, Nat.add_sub_of_le hle]

lemma aeval_homogenizeAt {k L : Type} [Field k] [Field L] [Algebra k L] {M : ℕ}
    (b : Fin (M + 1)) (Q : MvPolynomial (Fin (M + 1)) k) (u : Fin (M + 1) → L) (hub : u b ≠ 0) :
    aeval u (homogenizeAt b Q) = u b ^ Q.totalDegree * aeval (fun i => u i / u b) Q := by
  set d := Q.totalDegree with hd_def
  unfold homogenizeAt
  rw [← hd_def, map_sum]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : (m.sum fun _ a => a) ≤ d := hd_def ▸ MvPolynomial.le_totalDegree hm
  simp only [aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have hsingle : ((Finsupp.single b (d - m.sum fun _ a => a)).prod fun x => HPow.hPow (u x)) =
      u b ^ (d - m.sum fun _ a => a) := Finsupp.prod_single_index (pow_zero _)
  rw [hsingle]
  have hdiv : (m.prod fun i e => (u i / u b) ^ e) =
      (m.prod fun i e => u i ^ e) / u b ^ (m.sum fun _ e => e) := by
    simp only [div_pow, Finsupp.prod, Finsupp.sum]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdiv]
  have hpow : u b ^ d = u b ^ (d - m.sum fun _ a => a) * u b ^ (m.sum fun _ a => a) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  have hbpow : u b ^ (m.sum fun _ a => a) ≠ 0 := pow_ne_zero _ hub
  field_simp [hbpow]

/-- Algebraic dependence witnessed by an `AlgOfSize` integer polynomial implies `IsAlgebraic`
over `IntermediateField.adjoin ℚ (Set.range t)`. -/
lemma isAlgebraic_adjoin_of_algOfSize {K : Type} [Field K] [CharZero K] {n g : ℕ}
    {t : Fin n → K} (ht : AlgebraicIndependent ℚ t) {z : K}
    (hz : BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g t z) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range t)) z := by
  rcases hz with ⟨H, hH0, _, hHeval⟩
  let L := IntermediateField.adjoin ℚ (Set.range t)
  let tL : Fin n → L := fun i => ⟨t i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let φ : MvPolynomial (Fin n) ℤ →+* L := (aeval tL : MvPolynomial (Fin n) ℤ →ₐ[ℤ] L).toRingHom
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ hp
    have hQ : aeval t (MvPolynomial.map (Int.castRingHom ℚ) p₁) =
        aeval t (MvPolynomial.map (Int.castRingHom ℚ) p₂) := by
      have h1 : ∀ p : MvPolynomial (Fin n) ℤ,
          (φ p : K) = aeval t (MvPolynomial.map (Int.castRingHom ℚ) p) := by
        intro p
        have hcomp : (algebraMap L K).comp φ =
            ((aeval t : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom).comp
              (MvPolynomial.map (Int.castRingHom ℚ)) := by
          ext i
          · exact congrArg (fun f : ℤ →+* K => f _) (Subsingleton.elim _ _)
          · simp [φ, tL]
        exact RingHom.congr_fun hcomp p
      rw [← h1 p₁, ← h1 p₂, hp]
    have hmap_eq : MvPolynomial.map (Int.castRingHom ℚ) p₁ = MvPolynomial.map (Int.castRingHom ℚ) p₂ :=
      ht hQ
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap_eq
  let p : Polynomial L := Polynomial.map φ (MvPolynomial.optionEquivLeft ℤ (Fin n) H)
  have hp0 : p ≠ 0 := by
    intro h0
    have h1 : MvPolynomial.optionEquivLeft ℤ (Fin n) H = 0 :=
      Polynomial.map_injective φ hφ_inj (by simpa [p] using h0)
    exact hH0 ((MvPolynomial.optionEquivLeft ℤ (Fin n)).injective (by simpa using h1))
  refine ⟨p, hp0, ?_⟩
  have hcomp : ((Polynomial.aeval z : Polynomial L →ₐ[L] K).toRingHom.comp (Polynomial.mapRingHom φ)).comp
      (MvPolynomial.optionEquivLeft ℤ (Fin n)).toRingHom =
      (aeval (fun o : Option (Fin n) => o.elim z t) : MvPolynomial (Option (Fin n)) ℤ →ₐ[ℤ] K).toRingHom := by
    ext o
    · exact congrArg (fun f : ℤ →+* K => f _) (Subsingleton.elim _ _)
    · cases o with
      | none => simp [MvPolynomial.optionEquivLeft]
      | some i => simp [MvPolynomial.optionEquivLeft, φ, tL]
  have heq := RingHom.congr_fun hcomp H
  simpa [p] using heq.trans hHeval

/-- Every element of `IntermediateField.adjoin ℚ s` is algebraic over `Algebra.adjoin ℚ s`. -/
lemma isAlgebraic_intermediateField_over_algebraAdjoin {K : Type} [Field K] [CharZero K]
    (s : Set K) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ s) (IntermediateField.adjoin ℚ s) := by
  have : IsFractionRing (Algebra.adjoin ℚ s) (IntermediateField.adjoin ℚ s) :=
    isFractionRing_algebraAdjoin_intermediateField s
  refine ⟨fun u => ?_⟩
  rcases IsLocalization.surj (nonZeroDivisors (Algebra.adjoin ℚ s)) u with ⟨⟨a, ⟨b, hb⟩⟩, hab⟩
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  let p : Polynomial (Algebra.adjoin ℚ s) := Polynomial.C b * Polynomial.X - Polynomial.C a
  have hp0 : p ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial _ => f.coeff 1) h0
    simp only [p, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      Nat.one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
    exact hb0 hc
  refine ⟨p, hp0, ?_⟩
  simp only [p, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  rw [mul_comm, hab, sub_self]

/-- Helper: `V.coord b ≠ 0` whenever `X b ∉ V.ideal`. -/
lemma projVariety_coord_ne_zero {k : Type} [Field k]
    (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) : V.coord b ≠ 0 := by
  intro h0
  have hinj := IsFractionRing.injective (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracField
  exact hb (Ideal.Quotient.eq_zero_iff_mem.mp (hinj (by
    simpa [BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety.coord] using h0)))

/-- Helper: `aeval V.coord p = algebraMap (MvPolynomial ⧸ V.ideal) V.FracField (Ideal.Quotient.mk V.ideal p)`. -/
lemma projVariety_aeval_coord_eq {k : Type} [Field k]
    (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k)
    (p : MvPolynomial (Fin (V.M + 1)) k) :
    algebraMap (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracField (Ideal.Quotient.mk V.ideal p) =
      aeval V.coord p := by
  have hcomp : (algebraMap (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracField).comp
      (Ideal.Quotient.mk V.ideal) =
      (aeval V.coord : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.FracField).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      change algebraMap (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracField
          (algebraMap k _ c) = algebraMap k V.FracField c
      exact (IsScalarTower.algebraMap_apply k
        (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracField c).symm
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rfl
  exact RingHom.congr_fun hcomp p

/-- Helper: `aeval V.coord p = 0 ↔ p ∈ V.ideal`. -/
lemma projVariety_mem_ideal_iff_aeval_coord_eq_zero {k : Type} [Field k]
    (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k)
    (p : MvPolynomial (Fin (V.M + 1)) k) :
    p ∈ V.ideal ↔ aeval V.coord p = 0 := by
  rw [← projVariety_aeval_coord_eq V p, ← Ideal.Quotient.eq_zero_iff_mem]
  have hinj := IsFractionRing.injective (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracField
  constructor
  · intro h; rw [h, map_zero]
  · intro h; exact hinj (h.trans (map_zero _).symm)

/-- Helper: if `ℚ(θ) = k`, then `V.functionField` is generated over `ℚ` by `indeterminateValues V θ hb`. -/
lemma projVariety_top_adjoin_indeterminateValues {k : Type} [Field k] [NumberField k]
    (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k)
    (θ : k) (hθ : IntermediateField.adjoin ℚ ({θ} : Set k) = ⊤)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal)
    {κ : Type} (e : Option (Fin (V.M + 1)) ≃ κ) :
    IntermediateField.adjoin ℚ (Set.range fun i : κ =>
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues V θ hb (e.symm i)) = ⊤ := by
  let w := BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues V θ hb
  let x₀ : κ → V.functionField := fun i => w (e.symm i)
  have hcoord_b_ne : V.coord b ≠ 0 := projVariety_coord_ne_zero V hb
  rw [eq_top_iff]
  have hθmem : algebraMap k V.functionField θ ∈ IntermediateField.adjoin ℚ (Set.range x₀) :=
    IntermediateField.subset_adjoin ℚ _ ⟨e none, by simp [x₀, w,
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues]⟩
  have hkmem : ∀ c : k, algebraMap k V.functionField c ∈ IntermediateField.adjoin ℚ (Set.range x₀) := by
    intro c
    have hc : c ∈ (IntermediateField.adjoin ℚ ({θ} : Set k) : Set k) := by rw [hθ]; trivial
    let Fk : IntermediateField ℚ k :=
      { carrier := {a : k | algebraMap k V.functionField a ∈ IntermediateField.adjoin ℚ (Set.range x₀)}
        mul_mem' := fun ha hb => by simpa [map_mul] using mul_mem ha hb
        one_mem' := by simp [map_one]
        add_mem' := fun ha hb => by simpa [map_add] using add_mem ha hb
        zero_mem' := by simp [map_zero]
        inv_mem' := fun {a} ha => by
          change algebraMap k V.functionField a⁻¹ ∈ IntermediateField.adjoin ℚ (Set.range x₀)
          rw [map_inv₀]; exact inv_mem ha
        algebraMap_mem' := fun q => by
          change algebraMap k V.functionField (algebraMap ℚ k q) ∈ IntermediateField.adjoin ℚ (Set.range x₀)
          have hq : algebraMap k V.functionField (algebraMap ℚ k q) = algebraMap ℚ V.functionField q :=
            RingHom.congr_fun
              (Subsingleton.elim ((algebraMap k V.functionField).comp (algebraMap ℚ k))
                (algebraMap ℚ V.functionField)) q
          rw [hq]; exact (IntermediateField.adjoin ℚ (Set.range x₀)).algebraMap_mem q }
    have hle : IntermediateField.adjoin ℚ ({θ} : Set k) ≤ Fk := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl; exact hθmem
    exact hle hc
  have hw_some : ∀ i : Fin (V.M + 1), w (some i) ∈ IntermediateField.adjoin ℚ (Set.range x₀) := fun i =>
    IntermediateField.subset_adjoin ℚ _ ⟨e (some i), by simp [x₀]⟩
  let S : Subfield V.FracField :=
    (IntermediateField.adjoin ℚ (Set.range x₀)).toSubfield.map V.functionField.val.toRingHom
  have hVle : V.functionField.toSubfield ≤ S := by
    change (IntermediateField.adjoin k _).toSubfield ≤ S
    intro y hy
    have hle_if : IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord i / V.coord j} ≤
        { S with algebraMap_mem' := fun c => ⟨algebraMap k V.functionField c, hkmem c, rfl⟩ } := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, j, hj, rfl⟩
      have hcj : V.coord j ≠ 0 := projVariety_coord_ne_zero V hj
      refine ⟨w (some i) / w (some j), div_mem (hw_some i) (hw_some j), ?_⟩
      change (V.coord i / V.coord b) / (V.coord j / V.coord b) = V.coord i / V.coord j
      field_simp [hcoord_b_ne, hcj]
    exact hle_if hy
  intro z _
  rcases hVle z.2 with ⟨z', hz', hz'eq⟩
  have : z' = z := Subtype.ext hz'eq
  rwa [← this]

/-- Helper: `V.functionField` is algebraic over `Algebra.adjoin ℚ (Set.range (fun i => w (some i)))`. -/
lemma projVariety_isAlgebraic_over_coords {k : Type} [Field k] [NumberField k]
    (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k)
    (θ : k) (hθ : IntermediateField.adjoin ℚ ({θ} : Set k) = ⊤)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Algebra.IsAlgebraic
      (Algebra.adjoin ℚ (Set.range fun i : Fin (V.M + 1) =>
        BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues V θ hb (some i)))
      V.functionField := by
  let w := BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues V θ hb
  let R₀ : Subalgebra ℚ V.functionField := Algebra.adjoin ℚ (Set.range fun i => w (some i))
  let K₀ : IntermediateField ℚ V.functionField := IntermediateField.adjoin ℚ (Set.range fun i => w (some i))
  let M : IntermediateField K₀ V.functionField := IntermediateField.adjoin K₀ ({w none} : Set V.functionField)
  have htop_M : M = ⊤ := by
    rw [eq_top_iff]
    have htop_all : IntermediateField.adjoin ℚ (Set.range w) = ⊤ :=
      projVariety_top_adjoin_indeterminateValues V θ hθ hb (Equiv.refl _)
    have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
        { M.toSubfield with
          algebraMap_mem' := fun q => by
            change algebraMap ℚ V.functionField q ∈ M
            have hq : algebraMap ℚ V.functionField q = algebraMap K₀ V.functionField (algebraMap ℚ K₀ q) := rfl
            rw [hq]; exact M.algebraMap_mem _ } := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact IntermediateField.subset_adjoin K₀ _ rfl
      | some i => exact M.algebraMap_mem ⟨w (some i), IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    intro z _
    have hz : z ∈ IntermediateField.adjoin ℚ (Set.range w) := by rw [htop_all]; trivial
    exact hle hz
  have hθ_alg : IsAlgebraic K₀ (w none) := by
    rcases Algebra.IsAlgebraic.isAlgebraic (R := ℚ) θ with ⟨p, hp0, hpeval⟩
    refine ⟨p.map (algebraMap ℚ K₀), ?_, ?_⟩
    · intro h0
      exact hp0 (Polynomial.map_injective (algebraMap ℚ K₀) (algebraMap ℚ K₀).injective
        (h0.trans (Polynomial.map_zero _).symm))
    · change Polynomial.eval₂ (algebraMap K₀ V.functionField) (algebraMap k V.functionField θ)
          (p.map (algebraMap ℚ K₀)) = 0
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap K₀ V.functionField).comp (algebraMap ℚ K₀) =
          (algebraMap k V.functionField).comp (algebraMap ℚ k) := Subsingleton.elim _ _
      rw [hcomp, ← Polynomial.hom_eval₂]
      have hev : Polynomial.eval₂ (algebraMap ℚ k) θ p = 0 := hpeval
      rw [hev, map_zero]
  have halg_K₀ : Algebra.IsAlgebraic K₀ V.functionField := by
    have h1 : Algebra.IsAlgebraic K₀ M :=
      IntermediateField.isAlgebraic_adjoin (by rintro _ rfl; exact hθ_alg.isIntegral)
    refine ⟨fun z => ?_⟩
    rcases h1.isAlgebraic ⟨z, by rw [htop_M]; trivial⟩ with ⟨p, hp0, hp⟩
    refine ⟨p, hp0, ?_⟩
    have hval := congrArg (fun a : M => (a : V.functionField)) hp
    have haev : (Polynomial.aeval (⟨z, by rw [htop_M]; trivial⟩ : M) p : V.functionField) =
        Polynomial.aeval z p :=
      (Polynomial.aeval_algHom_apply M.val (⟨z, by rw [htop_M]; trivial⟩ : M) p).symm
    rw [← haev, hval, ZeroMemClass.coe_zero]
  have hK₀_alg : Algebra.IsAlgebraic R₀ K₀ :=
    isAlgebraic_intermediateField_over_algebraAdjoin (Set.range fun i => w (some i))
  exact Algebra.IsAlgebraic.trans R₀ K₀ V.functionField

/-- Cross-file reduction: `BombieriLangHeights.Statement` (specifically
`Arithmetic.ProjectiveHeights.General` with `ack 19 (g + 5)`) implies
`BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver (fun g => ack 19 (g + 6))`. -/
theorem generalOver_of_bombieriLangHeights
    (h : BombieriLangHeights.Statement) :
    BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver (fun g => ack 19 (g + 6)) := by
  intro g k _ _ θ V b hb n T
  dsimp only
  intro hθ hMg htInd hAlg hGenType F _ _ _ x hx
  by_cases hxb : x b = 0
  · exact Or.inl hxb
  right
  let w := BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues V θ hb
  let t : Fin n → V.functionField := fun l => w (some (T l))
  let e₁ : Option (Fin (V.M + 1)) ≃ Fin (V.M + 2) := (_root_.finSuccEquiv (V.M + 1)).symm
  let e : Option (Fin (V.M + 1)) ≃ Fin (V.M + 2) := e₁.trans (Equiv.swap 0 (e₁ (some b)))
  have he_b : e (some b) = 0 := by simp [e]
  have he_symm_0 : e.symm 0 = some b := by rw [← he_b, Equiv.symm_apply_apply]
  have hcoord_b_ne : V.coord b ≠ 0 := projVariety_coord_ne_zero V hb
  let x₀ : Fin (V.M + 2) → V.functionField := fun i => w (e.symm i)
  let T₀ : Fin n → Fin (V.M + 2) := fun l => e (some (T l))
  have hx₀0 : x₀ 0 = 1 := by
    apply Subtype.ext
    simp only [x₀, he_symm_0, w,
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues,
      Option.elim_some, OneMemClass.coe_one]
    exact div_self hcoord_b_ne
  have hx₀T : x₀ ∘ T₀ = t := by
    ext l; simp [x₀, T₀, t]
  have htop : IntermediateField.adjoin ℚ (Set.range x₀) = ⊤ :=
    projVariety_top_adjoin_indeterminateValues V θ hθ hb e
  have hbasis : IsTranscendenceBasis ℚ (x₀ ∘ T₀) := by
    rw [hx₀T]
    have halg_top : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range t)) V.functionField := by
      have hgen_int : ∀ z ∈ Set.range x₀, IsIntegral (IntermediateField.adjoin ℚ (Set.range t)) z := by
        rintro _ ⟨i, rfl⟩
        exact (isAlgebraic_adjoin_of_algOfSize htInd (hAlg (e.symm i))).isIntegral
      let L := IntermediateField.adjoin ℚ (Set.range t)
      let M := IntermediateField.adjoin L (Set.range x₀)
      have hsub : IntermediateField.adjoin ℚ (Set.range x₀) ≤
          { M.toSubfield with
            algebraMap_mem' := fun q => by
              change algebraMap ℚ V.functionField q ∈ M
              have hq : algebraMap ℚ V.functionField q = algebraMap L V.functionField (algebraMap ℚ L q) := rfl
              rw [hq]; exact M.algebraMap_mem _ } := by
        rw [IntermediateField.adjoin_le_iff]
        exact fun z hz => IntermediateField.subset_adjoin L _ hz
      have hLtop : M = ⊤ := by
        rw [eq_top_iff]
        intro z _
        have hz : z ∈ IntermediateField.adjoin ℚ (Set.range x₀) := by rw [htop]; trivial
        exact hsub hz
      have halg_adj : Algebra.IsAlgebraic L M :=
        IntermediateField.isAlgebraic_adjoin hgen_int
      refine ⟨fun z => ?_⟩
      rcases halg_adj.isAlgebraic ⟨z, by rw [hLtop]; trivial⟩ with ⟨p, hp0, hp⟩
      refine ⟨p, hp0, ?_⟩
      have hval := congrArg (fun a : M => (a : V.functionField)) hp
      have haev : (Polynomial.aeval (⟨z, by rw [hLtop]; trivial⟩ : M) p : V.functionField) =
          Polynomial.aeval z p :=
        (Polynomial.aeval_algHom_apply M.val (⟨z, by rw [hLtop]; trivial⟩ : M) p).symm
      rw [← haev, hval, ZeroMemClass.coe_zero]
    have halg_L : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range t))
        (IntermediateField.adjoin ℚ (Set.range t)) :=
      isAlgebraic_intermediateField_over_algebraAdjoin (Set.range t)
    have halg_sub : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range t)) V.functionField :=
      Algebra.IsAlgebraic.trans (Algebra.adjoin ℚ (Set.range t))
        (IntermediateField.adjoin ℚ (Set.range t)) V.functionField
    exact htInd.isTranscendenceBasis_iff_isAlgebraic.mpr halg_sub
  rcases exists_dual_derivations hbasis with ⟨D, hdual⟩
  let Xsite : BombieriLangHeights.Arithmetic.HeightTransfer.Site (V.M + 1) :=
    { K := V.functionField
      n := n
      x := x₀
      T := T₀
      D := D
      one := hx₀0
      top := htop
      basis := hbasis
      dual := hdual }
  have hSize : Xsite.Size (g + 1) := by
    intro i
    rcases hAlg (e.symm i) with ⟨H, hH0, hHbdd, hHeval⟩
    exact ⟨H, hH0, bounded_mono (Nat.le_succ g) hHbdd, by simpa [Xsite, x₀, T₀, hx₀T] using hHeval⟩
  have hGenQ : BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType ℚ Xsite.K Xsite.n :=
    isGeneralType_rat_of_numberField hGenType
  let y : Fin (V.M + 2) → F := fun i => (e.symm i).elim (algebraMap k F θ) fun j => x j / x b
  have hSpec : BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises Xsite.x y := by
    intro P hP0
    let P' : MvPolynomial (Option (Fin (V.M + 1))) ℤ := MvPolynomial.rename e.symm P
    let Q : MvPolynomial (Fin (V.M + 1)) k :=
      aeval (fun o : Option (Fin (V.M + 1)) => o.elim (C θ) X) P'
    have hP'_eval : aeval w P' = 0 := by
      have h1 : aeval w P' = aeval (w ∘ e.symm) P := aeval_rename e.symm w P
      have hP0' : aeval (w ∘ e.symm) P = 0 := by
        change MvPolynomial.eval₂ (algebraMap ℤ V.functionField) (w ∘ e.symm) P = 0
        have hP0'' : MvPolynomial.eval₂ (Int.castRingHom V.functionField) (w ∘ e.symm) P = 0 := hP0
        have hring : (algebraMap ℤ V.functionField) = Int.castRingHom V.functionField :=
          Subsingleton.elim _ _
        rw [hring]
        exact hP0''
      exact h1.trans hP0'
    have hQ_eval_V : aeval (fun i => V.coord i / V.coord b) Q = 0 := by
      have hcomp : ((aeval (fun i => V.coord i / V.coord b) :
          MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.FracField).toRingHom).comp
          (aeval (fun o : Option (Fin (V.M + 1)) => o.elim (C θ) X) :
            MvPolynomial (Option (Fin (V.M + 1))) ℤ →ₐ[ℤ] MvPolynomial (Fin (V.M + 1)) k).toRingHom =
          (V.functionField.val.toRingHom).comp
            (aeval w : MvPolynomial (Option (Fin (V.M + 1))) ℤ →ₐ[ℤ] V.functionField).toRingHom := by
        ext o
        · exact congrArg (fun f : ℤ →+* V.FracField => f _) (Subsingleton.elim _ _)
        · cases o with
          | none => simp [w,
              BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues]
          | some i => simp [w,
              BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues]
      have h1 := RingHom.congr_fun hcomp P'
      change aeval (fun i => V.coord i / V.coord b) Q = (aeval w P' : V.FracField) at h1
      rw [h1, hP'_eval, ZeroMemClass.coe_zero]
    have hQhom_eval_V : aeval V.coord (homogenizeAt b Q) = 0 := by
      rw [aeval_homogenizeAt b Q V.coord hcoord_b_ne, hQ_eval_V, mul_zero]
    have hQhom_mem : homogenizeAt b Q ∈ V.ideal :=
      (projVariety_mem_ideal_iff_aeval_coord_eq_zero V (homogenizeAt b Q)).mpr hQhom_eval_V
    have hQhom_eval_x : aeval x (homogenizeAt b Q) = 0 := hx.2 (homogenizeAt b Q) hQhom_mem
    rw [aeval_homogenizeAt b Q x hxb] at hQhom_eval_x
    have hQ_eval_x : aeval (fun i => x i / x b) Q = 0 :=
      (mul_eq_zero.mp hQhom_eval_x).resolve_left (pow_ne_zero _ hxb)
    have hcomp_F : ((aeval (fun i => x i / x b) :
        MvPolynomial (Fin (V.M + 1)) k →ₐ[k] F).toRingHom).comp
        (aeval (fun o : Option (Fin (V.M + 1)) => o.elim (C θ) X) :
          MvPolynomial (Option (Fin (V.M + 1))) ℤ →ₐ[ℤ] MvPolynomial (Fin (V.M + 1)) k).toRingHom =
        (aeval (fun o : Option (Fin (V.M + 1)) => o.elim (algebraMap k F θ) fun i => x i / x b) :
          MvPolynomial (Option (Fin (V.M + 1))) ℤ →ₐ[ℤ] F).toRingHom := by
      ext o
      · exact congrArg (fun f : ℤ →+* F => f _) (Subsingleton.elim _ _)
      · cases o <;> simp
    have hP'_F : aeval (fun o : Option (Fin (V.M + 1)) => o.elim (algebraMap k F θ) fun i => x i / x b) P' = 0 :=
      (RingHom.congr_fun hcomp_F P').symm.trans hQ_eval_x
    have hrename_y : aeval y P =
        aeval (fun o : Option (Fin (V.M + 1)) => o.elim (algebraMap k F θ) fun i => x i / x b) P' :=
      (aeval_rename (R := ℤ) e.symm
        (fun o : Option (Fin (V.M + 1)) => o.elim (algebraMap k F θ) fun i => x i / x b) P).symm
    exact hrename_y.trans hP'_F
  have hRes := h.2.1.2.1 (g + 1) (V.M + 1) Xsite (Nat.add_le_add_right hMg 1) hSize hGenQ F y hSpec
  rcases hRes with hExc | hHt
  · left
    have hyT : y ∘ Xsite.T = fun l => x (T l) / x b := by
      ext l; simp [y, Xsite, T₀]
    rw [hyT] at hExc
    have hidx1 : g + 1 + 5 = g + 6 := by omega
    change BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Exceptional
      (ack 19 (g + 1 + 5)) _ at hExc
    rw [hidx1] at hExc
    exact hExc
  · right
    have hx_le_y : Height.logHeight x ≤ Height.logHeight y := by
      have hx_smul : x = x b • fun i => x i / x b := by
        ext i; simp [mul_div_cancel₀ _ hxb]
      rw [hx_smul, Height.logHeight_smul_eq_logHeight _ hxb]
      have hcomp : (fun i => x i / x b) = y ∘ fun i => e (some i) := by
        ext i; simp [y]
      rw [hcomp]
      exact Height.logHeight_comp_le _ y
    have hidx : g + 1 + finrank ℚ F + 5 = g + finrank ℚ F + 6 := by omega
    dsimp only at hHt
    rw [hidx] at hHt
    exact hx_le_y.trans hHt

/-! ### Part 5: `GeneralOver G → BombieriLang` (via Northcott + homogenization) -/

/-- Only finitely many integer polynomials in `Fin n` variables satisfy `Bounded B H`. -/
lemma finite_bounded_mvPolynomial (n B : ℕ) :
    {H : MvPolynomial (Fin n) ℤ |
      BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Bounded B H}.Finite := by
  let M : Set (Fin n →₀ ℕ) := {m | (m.sum fun _ a => a) ≤ B}
  have hMfin : M.Finite := by
    let f : (Fin n → Fin (B + 1)) → (Fin n →₀ ℕ) := fun v => Finsupp.equivFunOnFinite.symm fun i => (v i).val
    refine (Set.finite_range f).subset ?_
    intro m hm
    refine ⟨fun i => ⟨m i, Nat.lt_succ_of_le ?_⟩, ?_⟩
    · have hi : m i ≤ m.sum fun _ a => a := by
        by_cases hmi : i ∈ m.support
        · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hmi
        · rw [Finsupp.notMem_support_iff.mp hmi]; exact Nat.zero_le _
      exact hi.trans hm
    · ext i; simp [f]
  let coeffSet : Set ℤ := Set.Icc (-(2 ^ B : ℤ)) (2 ^ B : ℤ)
  have hCfin : coeffSet.Finite := Set.finite_Icc _ _
  have : Finite M := hMfin.to_subtype
  let embed : {H : MvPolynomial (Fin n) ℤ |
      BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Bounded B H} →
      (M → coeffSet) := fun H m =>
    ⟨H.1.coeff m.1, by
      have hle : (H.1.coeff m.1).natAbs ≤ 2 ^ B := by
        by_cases hm : m.1 ∈ H.1.support
        · exact (Finset.single_le_sum (f := fun a => (H.1.coeff a).natAbs)
            (fun _ _ => Nat.zero_le _) hm).trans H.2.2
        · rw [MvPolynomial.notMem_support_iff.mp hm]; simp
      have habs : |H.1.coeff m.1| ≤ (2 ^ B : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hle
      exact abs_le.mp habs⟩
  have hinj : Function.Injective embed := by
    intro H₁ H₂ heq
    apply Subtype.ext
    ext m
    by_cases hm : m ∈ M
    · exact congrArg Subtype.val (congrFun heq ⟨m, hm⟩)
    · have h1 : m ∉ H₁.1.support := fun h => hm ((MvPolynomial.le_totalDegree h).trans H₁.2.1)
      have h2 : m ∉ H₂.1.support := fun h => hm ((MvPolynomial.le_totalDegree h).trans H₂.2.1)
      rw [MvPolynomial.notMem_support_iff.mp h1, MvPolynomial.notMem_support_iff.mp h2]
  have : Finite coeffSet := hCfin.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective embed hinj)

/-- Helper: finite product of homogeneous polynomials outside a prime ideal `I` is homogeneous
and outside `I`. -/
lemma prod_homogeneous_not_mem {k : Type} [Field k] {M : ℕ}
    (I : Ideal (MvPolynomial (Fin (M + 1)) k)) [I.IsPrime]
    {κ : Type} (s : Finset κ) (f : κ → MvPolynomial (Fin (M + 1)) k) (d : κ → ℕ)
    (hhom : ∀ i ∈ s, (f i).IsHomogeneous (d i)) (hnot : ∀ i ∈ s, f i ∉ I) :
    (∏ i ∈ s, f i).IsHomogeneous (∑ i ∈ s, d i) ∧ (∏ i ∈ s, f i) ∉ I := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨by simpa using isHomogeneous_one (Fin (M + 1)) k, ?_⟩
    simpa using (Ideal.ne_top_iff_one I).mp (Ideal.IsPrime.ne_top inferInstance)
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    have hih := ih (fun i hi => hhom i (Finset.mem_insert_of_mem hi))
      (fun i hi => hnot i (Finset.mem_insert_of_mem hi))
    refine ⟨(hhom a (Finset.mem_insert_self a s)).mul hih.1, fun hmem => ?_⟩
    rcases Ideal.IsPrime.mem_or_mem inferInstance hmem with ha | hs
    · exact hnot a (Finset.mem_insert_self a s) ha
    · exact hih.2 hs

/-- Express an element algebraic over `IntermediateField.adjoin ℚ (Set.range t)` as `AlgOfSize g t z`
for some `g : ℕ`. -/
lemma exists_algOfSize_of_isAlgebraic {K : Type} [Field K] [CharZero K] {n : ℕ}
    {t : Fin n → K} (ht : AlgebraicIndependent ℚ t) {z : K}
    (hz : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range t)) z) :
    ∃ g : ℕ, BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g t z := by
  classical
  rcases hz with ⟨p, hp0, hpeval⟩
  let B := Algebra.adjoin ℚ (Set.range t)
  let L := IntermediateField.adjoin ℚ (Set.range t)
  have : IsFractionRing B L := isFractionRing_algebraAdjoin_intermediateField (Set.range t)
  rcases IsLocalization.exist_integer_multiples (nonZeroDivisors B) p.support (fun k => p.coeff k) with
    ⟨⟨D, hD⟩, hDmul⟩
  have hD0 : D ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hD
  let qB : Polynomial B :=
    ∑ k ∈ p.support, Polynomial.monomial k (if hk : k ∈ p.support then (hDmul k hk).choose else 0)
  have hqB_map : Polynomial.map (algebraMap B L) qB = Polynomial.C (algebraMap B L D) * p := by
    ext k
    simp only [qB, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.coeff_C_mul]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hk : k ∈ p.support
    · rw [Finset.sum_eq_single k]
      · simp only [Finsupp.single_eq_same, hk, ↓reduceDIte]
        exact congrArg Subtype.val ((hDmul k hk).choose_spec.trans (Algebra.smul_def _ _))
      · intro b _ hbk; simp [hbk]
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero]
      · simp only [Polynomial.mem_support_iff, not_not] at hk; simp [hk]
      · intro b hb; simp [show b ≠ k from fun h => hk (h ▸ hb)]
  have hqB0 : qB ≠ 0 := by
    intro h0
    have h1 := hqB_map
    rw [h0, Polynomial.map_zero] at h1
    have hC0 : Polynomial.C (algebraMap B L D) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (fun hd => hD0 (Subtype.ext (congrArg (fun x : L => (x : K)) hd)))
    exact mul_ne_zero hC0 hp0 h1.symm
  let qQ : Polynomial (MvPolynomial (Fin n) ℚ) :=
    qB.map ht.aevalEquiv.symm.toRingHom
  have hqQ0 : qQ ≠ 0 := fun h0 =>
    hqB0 (Polynomial.map_injective _ ht.aevalEquiv.symm.injective (by simpa [qQ] using h0))
  let HQ : MvPolynomial (Option (Fin n)) ℚ := (MvPolynomial.optionEquivLeft ℚ (Fin n)).symm qQ
  have hHQ0 : HQ ≠ 0 := fun h0 =>
    hqQ0 ((MvPolynomial.optionEquivLeft ℚ (Fin n)).symm.injective (by simpa [HQ] using h0))
  have hHQ_eval : aeval (fun o : Option (Fin n) => o.elim z t) HQ = 0 := by
    let φ : MvPolynomial (Fin n) ℚ →+* K := (aeval t : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom
    have hcompB : φ.comp ht.aevalEquiv.symm.toRingHom =
        (algebraMap L K).comp (algebraMap B L) := by
      ext b
      change aeval t (ht.aevalEquiv.symm b) = (b : K)
      rw [← ht.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
      rfl
    have hqQ_eval : Polynomial.eval₂ φ z qQ = 0 := by
      rw [show qQ = qB.map ht.aevalEquiv.symm.toRingHom from rfl, Polynomial.eval₂_map, hcompB,
        ← Polynomial.eval₂_map, hqB_map, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have hp_eval : Polynomial.eval₂ (algebraMap L K) z p = 0 := hpeval
      rw [hp_eval, mul_zero]
    have hcomp3 : (aeval (fun o : Option (Fin n) => o.elim z t) :
        MvPolynomial (Option (Fin n)) ℚ →ₐ[ℚ] K).toRingHom.comp
        (MvPolynomial.optionEquivLeft ℚ (Fin n)).symm.toRingEquiv.toRingHom =
        Polynomial.eval₂RingHom φ z := by
      apply Polynomial.ringHom_ext
      · intro r
        have hC : (MvPolynomial.optionEquivLeft ℚ (Fin n)).symm (Polynomial.C r) =
            MvPolynomial.rename some r := by
          apply (MvPolynomial.optionEquivLeft ℚ (Fin n)).injective
          simp [MvPolynomial.optionEquivLeft]
        change aeval (fun o : Option (Fin n) => o.elim z t)
            ((MvPolynomial.optionEquivLeft ℚ (Fin n)).symm (Polynomial.C r)) =
          Polynomial.eval₂ φ z (Polynomial.C r)
        rw [hC, aeval_rename, Polynomial.eval₂_C]
        rfl
      · have hX : (MvPolynomial.optionEquivLeft ℚ (Fin n)).symm Polynomial.X = X none := by
          apply (MvPolynomial.optionEquivLeft ℚ (Fin n)).injective
          simp [MvPolynomial.optionEquivLeft]
        change aeval (fun o : Option (Fin n) => o.elim z t)
            ((MvPolynomial.optionEquivLeft ℚ (Fin n)).symm Polynomial.X) =
          Polynomial.eval₂ φ z Polynomial.X
        rw [hX, aeval_X, Option.elim_none, Polynomial.eval₂_X]
    exact (RingHom.congr_fun hcomp3 qQ).trans hqQ_eval
  let d : ℕ := HQ.support.prod fun m => (HQ.coeff m).den
  have hd0 : (d : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun m _ => (HQ.coeff m).den_nz)
  let H : MvPolynomial (Option (Fin n)) ℤ :=
    ∑ m ∈ HQ.support, monomial m ((HQ.coeff m).num * ((d / (HQ.coeff m).den : ℕ) : ℤ))
  have hHmap : MvPolynomial.map (Int.castRingHom ℚ) H = C (d : ℚ) * HQ := by
    ext m
    simp only [H, map_sum, map_monomial, coeff_sum, coeff_monomial, coeff_C_mul]
    by_cases hm : m ∈ HQ.support
    · rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte, eq_intCast]
        exact rat_mul_div_den (HQ.coeff m) d (Finset.dvd_prod_of_mem _ hm)
      · intro b _ hbm; simp [hbm]
      · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · simp only [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm]
      · intro b hb; simp [show b ≠ m from fun h => hm (h ▸ hb)]
  have hH0 : H ≠ 0 := by
    intro h0
    have h1 := hHmap
    rw [h0, map_zero] at h1
    exact mul_ne_zero (C_ne_zero.mpr hd0) hHQ0 h1.symm
  have hHeval : aeval (fun o : Option (Fin n) => o.elim z t) H = 0 := by
    have hcomp : aeval (fun o : Option (Fin n) => o.elim z t) H =
        aeval (fun o : Option (Fin n) => o.elim z t) (MvPolynomial.map (Int.castRingHom ℚ) H) := by
      rw [aeval_def, aeval_def, eval₂_map]
      have hring : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = algebraMap ℤ K :=
        Subsingleton.elim _ _
      rw [hring]
    rw [hcomp, hHmap, map_mul, aeval_C, hHQ_eval, mul_zero]
  let g : ℕ := max H.totalDegree (∑ a ∈ H.support, (H.coeff a).natAbs)
  exact ⟨g, H, hH0, ⟨le_max_left _ _, (le_max_right _ _).trans (Nat.le_of_lt Nat.lt_two_pow_self)⟩, hHeval⟩

/-- Given a projective variety `V` over a number field `k`, a coordinate `X b ∉ V.ideal`,
a transcendence basis `t = (w (some (T l)))` of size `n > 0`, and a number field `F / k`,
if every `F`-point `x` of `V` satisfies `x b = 0`, or is `Exceptional E` in the affine
coordinates `x (T l) / x b`, or has `Height.logHeight x ≤ B`, then `V.PointsNotDense F`. -/
lemma pointsNotDense_of_exceptional_or_height {k : Type} [Field k] [NumberField k]
    (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k)
    (θ : k) (b : Fin ((toHypProjVariety V).M + 1)) (hb : X b ∉ (toHypProjVariety V).ideal)
    (n : ℕ) (hn : 0 < n) (T : Fin n → Fin ((toHypProjVariety V).M + 1))
    (htInd : AlgebraicIndependent ℚ
      (fun l => BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues
        (toHypProjVariety V) θ hb (some (T l))))
    (F : Type) [Field F] [NumberField F] [Algebra k F]
    (E : ℕ) (B : ℝ)
    (hBound : ∀ x : Fin ((toHypProjVariety V).M + 1) → F, (toHypProjVariety V).IsPoint x →
      x b = 0 ∨
        BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Exceptional E
          (fun l => x (T l) / x b) ∨
        Height.logHeight x ≤ B) :
    V.PointsNotDense F := by
  classical
  let Vh := toHypProjVariety V
  let bh : Fin (Vh.M + 1) := b
  let Th : Fin n → Fin (Vh.M + 1) := T
  have hbh : X bh ∉ Vh.ideal := hb
  let w := BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues Vh θ hbh
  let t : Fin n → Vh.functionField := fun l => w (some (Th l))
  have hcoord_b_ne : Vh.coord bh ≠ 0 := projVariety_coord_ne_zero Vh hbh
  haveI : Algebra.IsAlgebraic ℚ k := Algebra.IsAlgebraic.of_finite ℚ k
  haveI : IsScalarTower ℚ k Vh.functionField := isScalarTower_rat k Vh.functionField
  -- Part A: Finite set of nonzero bounded integer polynomials `H` in `Fin n` variables.
  let Hset : Set (MvPolynomial (Fin n) ℤ) :=
    {H | H ≠ 0 ∧ BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Bounded E H}
  have hHfin : Hset.Finite := (finite_bounded_mvPolynomial n E).subset fun _ hH => hH.2
  let Hf : Finset (MvPolynomial (Fin n) ℤ) := hHfin.toFinset
  let liftH (H : MvPolynomial (Fin n) ℤ) : MvPolynomial (Fin (Vh.M + 1)) k :=
    homogenizeAt bh (MvPolynomial.map (Int.castRingHom k) (MvPolynomial.rename Th H))
  have hliftH_hom : ∀ H ∈ Hf, (liftH H).IsHomogeneous
      (MvPolynomial.map (Int.castRingHom k) (MvPolynomial.rename Th H)).totalDegree :=
    fun H _ => homogenizeAt_isHomogeneous bh _
  have hliftH_notmem : ∀ H ∈ Hf, liftH H ∉ Vh.ideal := by
    intro H hH hmem
    have hH0 : H ≠ 0 := (hHfin.mem_toFinset.mp hH).1
    have hfrac : aeval Vh.coord (liftH H) = 0 :=
      (projVariety_mem_ideal_iff_aeval_coord_eq_zero Vh (liftH H)).mp hmem
    rw [aeval_homogenizeAt bh _ Vh.coord hcoord_b_ne] at hfrac
    have h0 := (mul_eq_zero.mp hfrac).resolve_left (pow_ne_zero _ hcoord_b_ne)
    have ht0 : aeval t (MvPolynomial.map (Int.castRingHom ℚ) H) = 0 := by
      apply Subtype.ext
      have hcomp1 : (Vh.functionField.val.toRingHom).comp
          ((aeval t : MvPolynomial (Fin n) ℚ →ₐ[ℚ] Vh.functionField).toRingHom.comp
            (MvPolynomial.map (Int.castRingHom ℚ))) =
          ((aeval (fun i => Vh.coord i / Vh.coord bh) :
              MvPolynomial (Fin (Vh.M + 1)) k →ₐ[k] Vh.FracField).toRingHom.comp
            (MvPolynomial.map (Int.castRingHom k))).comp (MvPolynomial.rename Th).toRingHom := by
        ext l
        · exact congrArg (fun f : ℤ →+* Vh.FracField => f _) (Subsingleton.elim _ _)
        · simp [t, w,
            BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues]
      exact (RingHom.congr_fun hcomp1 H).trans h0
    have hHmap0 : MvPolynomial.map (Int.castRingHom ℚ) H = 0 := htInd (by simpa using ht0)
    exact hH0 (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hHmap0))
  -- Part B: Finite set of bounded-height projective points with `p.rep bh ≠ 0`.
  let Pset : Set (Projectivization F (Fin (Vh.M + 1) → F)) :=
    {p | Height.logHeight p.rep ≤ B ∧ p.rep bh ≠ 0}
  have hPfin : Pset.Finite := (finite_projectivization_logHeight_le (Vh.M + 1) B).subset fun _ hp => hp.1
  let Pf : Finset (Projectivization F (Fin (Vh.M + 1) → F)) := hPfin.toFinset
  let l₀ : Fin n := ⟨0, hn⟩
  let polyP (p : Projectivization F (Fin (Vh.M + 1) → F)) : MvPolynomial (Fin (Vh.M + 1)) k :=
    homogenizeAt bh ((minpoly k (p.rep (Th l₀) / p.rep bh)).aeval (X (Th l₀)))
  have hpolyP_hom : ∀ p ∈ Pf, (polyP p).IsHomogeneous
      ((minpoly k (p.rep (Th l₀) / p.rep bh)).aeval (X (Th l₀))).totalDegree :=
    fun p _ => homogenizeAt_isHomogeneous bh _
  have hpolyP_notmem : ∀ p ∈ Pf, polyP p ∉ Vh.ideal := by
    intro p _ hmem
    have hInt : IsIntegral k (p.rep (Th l₀) / p.rep bh) := Algebra.IsIntegral.isIntegral _
    have hmin_ne : minpoly k (p.rep (Th l₀) / p.rep bh) ≠ 0 := minpoly.ne_zero hInt
    have hfrac : aeval Vh.coord (polyP p) = 0 :=
      (projVariety_mem_ideal_iff_aeval_coord_eq_zero Vh (polyP p)).mp hmem
    rw [aeval_homogenizeAt bh _ Vh.coord hcoord_b_ne] at hfrac
    have h0 := (mul_eq_zero.mp hfrac).resolve_left (pow_ne_zero _ hcoord_b_ne)
    have htInd_k : AlgebraicIndependent k t :=
      (Algebra.IsAlgebraic.algebraicIndependent_iff ℚ k).mp htInd
    have htr : Transcendental k (t l₀) := htInd_k.transcendental l₀
    have hpeval : Polynomial.aeval (t l₀) (minpoly k (p.rep (Th l₀) / p.rep bh)) = 0 := by
      apply Subtype.ext
      have hcomp : (Vh.functionField.val.toRingHom).comp
          (Polynomial.aeval (t l₀) : Polynomial k →ₐ[k] Vh.functionField).toRingHom =
          ((aeval (fun i => Vh.coord i / Vh.coord bh) :
              MvPolynomial (Fin (Vh.M + 1)) k →ₐ[k] Vh.FracField).toRingHom).comp
            (Polynomial.aeval (X (Th l₀) : MvPolynomial (Fin (Vh.M + 1)) k)).toRingHom := by
        apply Polynomial.ringHom_ext
        · intro c; simp
        · simp [t, w,
            BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues]
      exact (RingHom.congr_fun hcomp _).trans h0
    exact htr ⟨minpoly k (p.rep (Th l₀) / p.rep bh), hmin_ne, hpeval⟩
  -- Combine `X bh`, `∏_{H ∈ Hf} liftH H`, and `∏_{p ∈ Pf} polyP p`.
  rcases prod_homogeneous_not_mem Vh.ideal Hf liftH _ hliftH_hom hliftH_notmem with ⟨hHhom, hHnot⟩
  rcases prod_homogeneous_not_mem Vh.ideal Pf polyP _ hpolyP_hom hpolyP_notmem with ⟨hPhom, hPnot⟩
  let Gpoly : MvPolynomial (Fin (Vh.M + 1)) k := X bh * (∏ H ∈ Hf, liftH H) * (∏ p ∈ Pf, polyP p)
  refine ⟨Gpoly, 1 + (∑ H ∈ Hf, _) + (∑ p ∈ Pf, _),
    ((isHomogeneous_X k bh).mul hHhom).mul hPhom, ?_, ?_⟩
  · intro hmem
    rcases Ideal.IsPrime.mem_or_mem Vh.isPrime hmem with h1 | h2
    · rcases Ideal.IsPrime.mem_or_mem Vh.isPrime h1 with hxb | hH
      · exact hbh hxb
      · exact hHnot hH
    · exact hPnot h2
  · intro x hx
    let xh : Fin (Vh.M + 1) → F := x
    change aeval xh Gpoly = 0
    simp only [Gpoly, map_mul, aeval_X, map_prod]
    rcases hBound xh hx with hxb | hExc | hHt
    · simp [bh, hxb]
    · rcases hExc with ⟨H, hH0, hHbdd, hHeval⟩
      have hHmem : H ∈ Hf := hHfin.mem_toFinset.mpr ⟨hH0, hHbdd⟩
      by_cases hxb : xh bh = 0
      · simp [hxb]
      · have hkill : aeval xh (liftH H) = 0 := by
          rw [aeval_homogenizeAt bh _ xh hxb]
          have h1 : aeval (fun i => xh i / xh bh)
              (MvPolynomial.map (Int.castRingHom k) (MvPolynomial.rename Th H)) =
              aeval (fun l => xh (Th l) / xh bh) H := by
            have hcomp : ((aeval (fun i => xh i / xh bh) :
                MvPolynomial (Fin (Vh.M + 1)) k →ₐ[k] F).toRingHom.comp
                (MvPolynomial.map (Int.castRingHom k))).comp (MvPolynomial.rename Th).toRingHom =
                (aeval (fun l => xh (Th l) / xh bh) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] F).toRingHom := by
              ext l
              · exact congrArg (fun f : ℤ →+* F => f _) (Subsingleton.elim _ _)
              · simp
            exact RingHom.congr_fun hcomp H
          rw [h1, hHeval, mul_zero]
        have hprod0 : ∏ H' ∈ Hf, aeval xh (liftH H') = 0 :=
          Finset.prod_eq_zero hHmem hkill
        simp [hprod0]
    · by_cases hxb : xh bh = 0
      · simp [hxb]
      · let px : Projectivization F (Fin (Vh.M + 1) → F) := Projectivization.mk F xh hx.1
        rcases Projectivization.exists_smul_eq_mk_rep F xh hx.1 with ⟨u, hu⟩
        have hpx_ht : Height.logHeight px.rep ≤ B := by
          rw [← hu]
          change Height.logHeight ((u : F) • xh) ≤ B
          rw [Height.logHeight_smul_eq_logHeight xh u.ne_zero]
          exact hHt
        have hpx_b : px.rep bh ≠ 0 := by
          rw [← hu]; exact mul_ne_zero u.ne_zero hxb
        have hpx_mem : px ∈ Pf := hPfin.mem_toFinset.mpr ⟨hpx_ht, hpx_b⟩
        have hratio : xh (Th l₀) / xh bh = px.rep (Th l₀) / px.rep bh := by
          rw [← hu]
          change xh (Th l₀) / xh bh = ((u : F) * xh (Th l₀)) / ((u : F) * xh bh)
          exact (mul_div_mul_left _ _ u.ne_zero).symm
        have hkill : aeval xh (polyP px) = 0 := by
          rw [aeval_homogenizeAt bh _ xh hxb]
          have h1 : aeval (fun i => xh i / xh bh)
              ((minpoly k (px.rep (Th l₀) / px.rep bh)).aeval
                (X (Th l₀) : MvPolynomial (Fin (Vh.M + 1)) k)) =
              Polynomial.aeval (xh (Th l₀) / xh bh) (minpoly k (px.rep (Th l₀) / px.rep bh)) := by
            have hcomp : (aeval (fun i => xh i / xh bh) :
                MvPolynomial (Fin (Vh.M + 1)) k →ₐ[k] F).toRingHom.comp
                (Polynomial.aeval (X (Th l₀) : MvPolynomial (Fin (Vh.M + 1)) k) :
                  Polynomial k →ₐ[k] MvPolynomial (Fin (Vh.M + 1)) k).toRingHom =
                (Polynomial.aeval (xh (Th l₀) / xh bh) : Polynomial k →ₐ[k] F).toRingHom := by
              apply Polynomial.ringHom_ext
              · intro c; simp
              · simp
            exact RingHom.congr_fun hcomp _
          rw [h1, hratio, minpoly.aeval, mul_zero]
        have hprod0 : ∏ p' ∈ Pf, aeval xh (polyP p') = 0 :=
          Finset.prod_eq_zero hpx_mem hkill
        simp [hprod0]

/-- Any `GeneralOver G` (for ANY function `G : ℕ → ℕ`) implies `BombieriLang`! -/
theorem bombieriLang_of_generalOver {G : ℕ → ℕ}
    (h : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver G) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang := by
  classical
  intro k _ _ V n hn hgen F _ _ _
  let Vh := toHypProjVariety V
  rcases Vh.relevant with ⟨b, hb⟩
  rcases Field.exists_primitive_element ℚ k with ⟨θ, hθ⟩
  let w := BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues Vh θ hb
  have halg_over_coords : Algebra.IsAlgebraic
      (Algebra.adjoin ℚ (Set.range fun i => w (some i))) Vh.functionField :=
    projVariety_isAlgebraic_over_coords Vh θ hθ hb
  haveI : FaithfulSMul ℚ Vh.functionField :=
    ⟨fun {x y} hxy => by
      have h1 := hxy 1
      simp only [Algebra.smul_def, mul_one] at h1
      exact (algebraMap ℚ Vh.functionField).injective h1⟩
  rcases exists_isTranscendenceBasis_subset (R := ℚ) (Set.range fun i => w (some i)) with
    ⟨s, hsSub, hsTB⟩
  rcases ((isGeneralType_conj_iff_hyp n).mp hgen).1 with ⟨s₀, hs₀⟩
  haveI : Algebra.IsAlgebraic ℚ k := Algebra.IsAlgebraic.of_finite ℚ k
  haveI : IsScalarTower ℚ k V.functionField := isScalarTower_rat k V.functionField
  haveI : IsScalarTower ℚ k Vh.functionField := isScalarTower_rat k Vh.functionField
  have hs₀Q : IsTranscendenceBasis ℚ s₀ := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).mpr hs₀
  have hcard : Cardinal.mk s = Cardinal.mk (Fin n) := hsTB.cardinalMk_eq hs₀Q
  rcases Cardinal.eq.mp hcard.symm with ⟨eT⟩
  have hT_ex : ∀ l : Fin n, ∃ i : Fin (Vh.M + 1), w (some i) = (eT l).1 :=
    fun l => hsSub (eT l).2
  choose T hT using hT_ex
  let t : Fin n → Vh.functionField := fun l => w (some (T l))
  have htTB : IsTranscendenceBasis ℚ t := by
    have hcomp : t = ((↑) : s → Vh.functionField) ∘ eT := funext fun l => hT l
    rw [hcomp]
    exact hsTB.comp_equiv eT
  have htInd : AlgebraicIndependent ℚ t := htTB.1
  have halg_ex : ∀ o : Option (Fin (Vh.M + 1)),
      ∃ g : ℕ, BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g t (w o) := by
    intro o
    have halg_o : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range t)) (w o) :=
      htTB.isAlgebraic_field.isAlgebraic (w o)
    exact exists_algOfSize_of_isAlgebraic htInd halg_o
  choose gO hgO using halg_ex
  let g : ℕ := max Vh.M (Finset.univ.sup gO)
  have hMg : Vh.M ≤ g := le_max_left _ _
  have hAlg : ∀ o, BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g t (w o) := by
    intro o
    rcases hgO o with ⟨H, hH0, hHbdd, hHeval⟩
    have hle : gO o ≤ g := (Finset.le_sup (f := gO) (Finset.mem_univ o)).trans (le_max_right _ _)
    exact ⟨H, hH0, bounded_mono hle hHbdd, hHeval⟩
  have hGenOver := h g k θ Vh b hb n T hθ hMg htInd hAlg ((isGeneralType_conj_iff_hyp n).mp hgen) F
  exact pointsNotDense_of_exceptional_or_height V θ b hb n hn T htInd F (G g)
    ((G (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|)) hGenOver

/-- Cross-file reduction: `BombieriLangHeights.Statement` implies
`BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`
(without needing `SizedDataExist`!). -/
theorem bombieriLang_of_bombieriLangHeights
    (h : BombieriLangHeights.Statement) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang :=
  bombieriLang_of_generalOver (generalOver_of_bombieriLangHeights h)

/-- Combined cross-file reduction: `BombieriLangHeights.Statement` implies both
`BombieriLang` and `HyperbolicFinite` from `BombieriLangConjecture`. -/
theorem bombieriLang_and_hyperbolicFinite_of_bombieriLangHeights
    (h : BombieriLangHeights.Statement) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ∧
      BombieriLangConjecture.Arithmetic.Hyperbolic.HyperbolicFinite :=
  ⟨bombieriLang_of_bombieriLangHeights h, hyperbolicFinite_of_bombieriLangHeights h⟩

/-! ### Part 5: Unconditional `SizedDataExist` and reductions from `OneHypersurface`,
`OneHypersurfaceOver`, and `BombieriLangWith` to `BombieriLang` -/

/-- Clear denominators of an `MvPolynomial τ ℚ` by a common positive natural denominator `d`. -/
lemma clearDenom_mvPolynomial_of_dvd {τ : Type} (P : MvPolynomial τ ℚ) (d : ℕ)
    (hd : ∀ m ∈ P.support, (P.coeff m).den ∣ d) :
    ∃ Q : MvPolynomial τ ℤ, MvPolynomial.map (Int.castRingHom ℚ) Q = C (d : ℚ) * P := by
  classical
  let Q : MvPolynomial τ ℤ :=
    ∑ m ∈ P.support, monomial m ((P.coeff m).num * ((d / (P.coeff m).den : ℕ) : ℤ))
  refine ⟨Q, ?_⟩
  ext m
  simp only [Q, map_sum, map_monomial, coeff_sum, coeff_monomial, coeff_C_mul]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, eq_intCast]
      exact rat_mul_div_den (P.coeff m) d (hd m hm)
    · intro b _ hbm; simp [hbm]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · simp only [MvPolynomial.mem_support_iff, not_not] at hm; simp [hm]
    · intro b hb; simp [show b ≠ m from fun h => hm (h ▸ hb)]

/-- Any element of `IntermediateField.adjoin ℚ (Set.range w)` has `QuotOfSize g w x` for some `g`. -/
lemma exists_quotOfSize_of_mem_adjoin {τ K : Type} [Field K] [CharZero K]
    (w : τ → K) (x : K) (hx : x ∈ IntermediateField.adjoin ℚ (Set.range w)) :
    ∃ g : ℕ, BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize g w x := by
  classical
  let B := Algebra.adjoin ℚ (Set.range w)
  let L := IntermediateField.adjoin ℚ (Set.range w)
  have : IsFractionRing B L := isFractionRing_algebraAdjoin_intermediateField (Set.range w)
  rcases IsFractionRing.div_surjective (A := B) (⟨x, hx⟩ : L) with ⟨aB, bB, hbB_nzd, hab⟩
  have hbB0 : (bB : K) ≠ 0 := by
    intro h0
    have : bB = 0 := Subtype.ext h0
    exact mem_nonZeroDivisors_iff_ne_zero.mp hbB_nzd this
  have hmul_K : (bB : K) * x = (aB : K) := by
    have h1 : (algebraMap B L bB) * (⟨x, hx⟩ : L) = algebraMap B L aB := by
      rw [← hab, mul_div_cancel₀ _ (fun h0 => hbB0 (congrArg (fun z : L => (z : K)) h0))]
    exact congrArg (fun z : L => (z : K)) h1
  have hrange : Algebra.adjoin ℚ (Set.range w) = (aeval w : MvPolynomial τ ℚ →ₐ[ℚ] K).range :=
    (aeval_range w).symm
  have ha_mem : (aB : K) ∈ (aeval w : MvPolynomial τ ℚ →ₐ[ℚ] K).range := hrange ▸ aB.2
  have hb_mem : (bB : K) ∈ (aeval w : MvPolynomial τ ℚ →ₐ[ℚ] K).range := hrange ▸ bB.2
  rcases ha_mem with ⟨P, hP⟩
  rcases hb_mem with ⟨Q, hQ⟩
  let d : ℕ := (P.support.prod fun m => (P.coeff m).den) * (Q.support.prod fun m => (Q.coeff m).den)
  have hd_ne : d ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun m _ => (P.coeff m).den_nz)
    (Finset.prod_ne_zero_iff.mpr fun m _ => (Q.coeff m).den_nz)
  rcases clearDenom_mvPolynomial_of_dvd P d (fun m hm =>
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hm) _) with ⟨aZ, haZ⟩
  rcases clearDenom_mvPolynomial_of_dvd Q d (fun m hm =>
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hm) _) with ⟨bZ, hbZ⟩
  have haeval_map : ∀ R : MvPolynomial τ ℤ,
      aeval w R = aeval w (MvPolynomial.map (Int.castRingHom ℚ) R) := by
    intro R
    rw [aeval_def, aeval_def, eval₂_map]
    have hring : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = algebraMap ℤ K :=
      Subsingleton.elim _ _
    rw [hring]
  have ha_eval : aeval w aZ = (d : K) * (aB : K) := by
    rw [haeval_map aZ, haZ, map_mul, aeval_C]
    simp [show aeval w P = (aB : K) from hP]
  have hb_eval : aeval w bZ = (d : K) * (bB : K) := by
    rw [haeval_map bZ, hbZ, map_mul, aeval_C]
    simp [show aeval w Q = (bB : K) from hQ]
  have hb_ne : aeval w bZ ≠ 0 := by
    rw [hb_eval]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hd_ne) hbB0
  have hab_eq : aeval w bZ * x = aeval w aZ := by
    rw [hb_eval, ha_eval, mul_assoc, hmul_K]
  let g : ℕ := max (max aZ.totalDegree (∑ m ∈ aZ.support, (aZ.coeff m).natAbs))
    (max bZ.totalDegree (∑ m ∈ bZ.support, (bZ.coeff m).natAbs))
  refine ⟨g, aZ, bZ, ?_, ?_, hb_ne, hab_eq⟩
  · exact ⟨(le_max_left _ _).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_of_lt Nat.lt_two_pow_self)⟩
  · exact ⟨(le_max_left _ _).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_of_lt Nat.lt_two_pow_self)⟩

/-- Over an abstract char-0 field `K / k` (with `k` a number field), any `IsGeneralType k K n`
witness yields `m` and `f : Fin (n + 1) → K` satisfying `BigDivisorial k m t f` for any
transcendence basis `t` of `K / ℚ`. -/
lemma exists_bigDivisorial_of_isGeneralType {k K : Type} [Field k] [NumberField k]
    [Field K] [CharZero K] [Algebra k K] {n : ℕ} {t : Fin n → K}
    (htTB : IsTranscendenceBasis ℚ t)
    (hgen : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType k K n) :
    ∃ (m : ℕ) (f : Fin (n + 1) → K),
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial k m t f := by
  classical
  rcases hgen.2 with ⟨m, ω, hIndRat, hReg⟩
  let baseForm : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.PluriForm k K n m :=
    PiTensorProduct.tprod K fun _ : Fin m =>
      BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.wedgeD k n t
  have hf_ex : ∀ i : Fin (n + 1), ∃ c : K, ω i = c • baseForm := by
    intro i
    let e := pluriFormEquivOfNumberField k K n m
    rcases pluriForm_eq_smul_tprod_wedgeD htTB (e.symm (ω i)) with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h1 := congrArg e hc
    rw [e.apply_symm_apply, map_smul, pluriFormEquivOfNumberField_tprod_wedgeD] at h1
    exact h1
  choose f hf using hf_ex
  refine ⟨m, f, ?_⟩
  change BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios k n m
      (fun i => f i • baseForm) ∧ _
  have hfun : (fun i => f i • baseForm) = ω := funext fun i => (hf i).symm
  rw [hfun]
  exact ⟨hIndRat, hReg⟩

/-- Unconditional proof of `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist`
(the third conjunct of `BombieriLangHypersurface.Statement`). -/
theorem sizedDataExist :
    BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist := by
  classical
  intro k _ _ V n hgen
  rcases V.relevant with ⟨b, hb⟩
  rcases Field.exists_primitive_element ℚ k with ⟨θ, hθ⟩
  let w := BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.indeterminateValues V θ hb
  have halg_over_coords : Algebra.IsAlgebraic
      (Algebra.adjoin ℚ (Set.range fun i => w (some i))) V.functionField :=
    projVariety_isAlgebraic_over_coords V θ hθ hb
  haveI : FaithfulSMul ℚ V.functionField :=
    ⟨fun {x y} hxy => by
      have h1 := hxy 1
      simp only [Algebra.smul_def, mul_one] at h1
      exact (algebraMap ℚ V.functionField).injective h1⟩
  rcases exists_isTranscendenceBasis_subset (R := ℚ) (Set.range fun i => w (some i)) with
    ⟨s, hsSub, hsTB⟩
  rcases hgen.1 with ⟨s₀, hs₀⟩
  haveI : Algebra.IsAlgebraic ℚ k := Algebra.IsAlgebraic.of_finite ℚ k
  haveI : IsScalarTower ℚ k V.functionField := isScalarTower_rat k V.functionField
  have hs₀Q : IsTranscendenceBasis ℚ s₀ := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).mpr hs₀
  have hcard : Cardinal.mk s = Cardinal.mk (Fin n) := hsTB.cardinalMk_eq hs₀Q
  rcases Cardinal.eq.mp hcard.symm with ⟨eT⟩
  have hT_ex : ∀ l : Fin n, ∃ i : Fin (V.M + 1), w (some i) = (eT l).1 :=
    fun l => hsSub (eT l).2
  choose T hT using hT_ex
  let t : Fin n → V.functionField := fun l => w (some (T l))
  have htTB : IsTranscendenceBasis ℚ t := by
    have hcomp : t = ((↑) : s → V.functionField) ∘ eT := funext fun l => hT l
    rw [hcomp]
    exact hsTB.comp_equiv eT
  have htInd : AlgebraicIndependent ℚ t := htTB.1
  rcases exists_bigDivisorial_of_isGeneralType htTB hgen with ⟨m, f, hBig⟩
  -- Uniform size bounds for `AlgOfSize` and `QuotOfSize`.
  have halg_ex : ∀ o : Option (Fin (V.M + 1)),
      ∃ g : ℕ, BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g t (w o) := by
    intro o
    exact exists_algOfSize_of_isAlgebraic htInd (htTB.isAlgebraic_field.isAlgebraic (w o))
  choose gO hgO using halg_ex
  have htop : IntermediateField.adjoin ℚ (Set.range w) = ⊤ :=
    projVariety_top_adjoin_indeterminateValues V θ hθ hb (Equiv.refl _)
  have hquot_ex : ∀ i : Fin (n + 1),
      ∃ g : ℕ, BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize g w (f i) := by
    intro i
    exact exists_quotOfSize_of_mem_adjoin w (f i) (by rw [htop]; trivial)
  choose gF hgF using hquot_ex
  let g₀ : ℕ := max (V.M + m) (max (Finset.univ.sup gO) (Finset.univ.sup gF))
  refine ⟨θ, b, hb, m, T, f, g₀, fun g hg => ⟨hθ, (le_max_left _ _).trans hg, htInd, ?_, ?_, hBig⟩⟩
  · intro o
    rcases hgO o with ⟨H, hH0, hHbdd, hHeval⟩
    have hle : gO o ≤ g :=
      ((Finset.le_sup (f := gO) (Finset.mem_univ o)).trans (le_max_left _ _)).trans
        ((le_max_right _ _).trans hg)
    exact ⟨H, hH0, bounded_mono hle hHbdd, hHeval⟩
  · intro i
    rcases hgF i with ⟨a, bP, ha, hbP, hbnz, hab⟩
    have hle : gF i ≤ g :=
      ((Finset.le_sup (f := gF) (Finset.mem_univ i)).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans hg)
    exact ⟨a, bP, bounded_mono hle ha, bounded_mono hle hbP, hbnz, hab⟩

/-- Cross-file reduction: any `BombieriLangHypersurface.Arithmetic.DivisorialModels.OneHypersurface G`
implies `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`
(using our unconditional `sizedDataExist`). -/
theorem bombieriLang_of_oneHypersurface {G : ℕ → ℕ}
    (h : BombieriLangHypersurface.Arithmetic.DivisorialModels.OneHypersurface G) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang := by
  intro k _ _ V n hn hgen F _ _ _
  let Vh := toHypProjVariety V
  rcases sizedDataExist k Vh n ((isGeneralType_conj_iff_hyp n).mp hgen) with
    ⟨θ, b, hb, m, T, f, g₀, hg₀⟩
  rcases hg₀ g₀ le_rfl with ⟨hθ, hMm, hind, halg, hquot, hbig⟩
  rcases h g₀ k θ Vh b hb n m T f hθ hMm hind halg hquot hbig hn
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

/-- Cross-file reduction: `BombieriLangHypersurface.WithForms` alone implies
`BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`. -/
theorem bombieriLang_of_withForms
    (h : BombieriLangHypersurface.WithForms) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang :=
  bombieriLang_of_oneHypersurface h

/-- Cross-file reduction: any `BombieriLangHypersurface.Arithmetic.ProjectiveHeights.OneHypersurfaceOver G`
implies `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`. -/
theorem bombieriLang_of_oneHypersurfaceOver {G : ℕ → ℕ}
    (h : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.OneHypersurfaceOver G) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang := by
  intro k _ _ V n hn hgen F _ _ _
  let Vh := toHypProjVariety V
  rcases sizedDataExist k Vh n ((isGeneralType_conj_iff_hyp n).mp hgen) with
    ⟨θ, b, hb, m, T, f, g₀, hg₀⟩
  rcases hg₀ g₀ le_rfl with ⟨hθ, hMm, hind, halg, _, _⟩
  rcases h g₀ k θ Vh b hb n T hθ ((Nat.le_add_right Vh.M m).trans hMm) hind halg
      ((isGeneralType_conj_iff_hyp n).mp hgen) hn (finrank ℚ F) (discr F).natAbs with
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

/-- Internal reduction: any `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G`
implies `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`
(using our unconditional `sizedDataExist` and Northcott finiteness). -/
theorem bombieriLang_of_bombieriLangWith {G : ℕ → ℕ}
    (h : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang := by
  intro k _ _ V n hn hgen F _ _ _
  let Vh := toHypProjVariety V
  rcases sizedDataExist k Vh n ((isGeneralType_conj_iff_hyp n).mp hgen) with
    ⟨θ, b, hb, m, T, f, g₀, hg₀⟩
  rcases hg₀ g₀ le_rfl with ⟨hθ, hMm, hind, halg, hquot, hbig⟩
  have hdeg_pos : (0 : ℝ) < (finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine pointsNotDense_of_exceptional_or_height V θ b hb n hn T hind F (G g₀)
    ((finrank ℚ F : ℝ) * ((G (g₀ + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|))) ?_
  intro x hx
  by_cases hxb : x b = 0
  · exact Or.inl hxb
  · rcases h g₀ k θ V b hb n m T f hθ hMm hind halg hquot hbig F x hx hxb with hExc | hHt
    · exact Or.inr (Or.inl hExc)
    · refine Or.inr (Or.inr ?_)
      have hmul := (div_le_iff₀ hdeg_pos).mp hHt
      rw [mul_comm]
      exact hmul

end Reductions.HigherDim.BombieriLang

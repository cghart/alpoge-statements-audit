import StatementsOnly.ArtinHolomorphy
import StatementsOnly.DedekindConjecture
import Reductions.Analytic.ArtinFrobenius

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reductions.Analytic

open NumberField IsDedekindDomain ArtinHolomorphy DedekindConjecture
open scoped BigOperators

section NormalClosureHelpers

/-- An intermediate field of a number field is itself a number field. -/
lemma numberField_of_intermediateField {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (E : IntermediateField K L) :
    NumberField E := by
  have : FiniteDimensional ℚ E := by
    let S : Submodule ℚ L := E.toSubalgebra.toSubmodule.restrictScalars ℚ
    let e : E ≃ₗ[ℚ] S :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.equiv e.symm
  exact ⟨⟩

/-- Given a finite extension `K / k` of number fields, `L = normalClosure k K (AlgebraicClosure K)`
is a finite Galois number field extension of `k`. -/
lemma numberField_normalClosure {k K : Type} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] :
    NumberField (IntermediateField.normalClosure k K (AlgebraicClosure K)) := by
  have : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  have : FiniteDimensional k (IntermediateField.normalClosure k K (AlgebraicClosure K)) :=
    normalClosure.is_finiteDimensional k K (AlgebraicClosure K)
  have : FiniteDimensional ℚ (IntermediateField.normalClosure k K (AlgebraicClosure K)) :=
    Module.Finite.trans k (IntermediateField.normalClosure k K (AlgebraicClosure K))
  exact ⟨⟩

lemma isGalois_normalClosure {k K : Type} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] :
    IsGalois k (IntermediateField.normalClosure k K (AlgebraicClosure K)) := by
  have : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  have : Normal k (IntermediateField.normalClosure k K (AlgebraicClosure K)) :=
    normalClosure.normal k K (AlgebraicClosure K)
  exact ⟨⟩

end NormalClosureHelpers

/-- **Artin Holomorphy implies Dedekind's Conjecture (Quotient part)**:
For any extension `K / k` of number fields, `ζ_K(s) / ζ_k(s)` extends to an entire function. -/
theorem dedekind_quotient_of_artin (hArtin : ArtinHolomorphy.Statement) :
    DedekindConjecture.Quotient := by
  classical
  intro k K _ _ _ _ _
  let L : Type := ↥(IntermediateField.normalClosure k K (AlgebraicClosure K))
  have : NumberField L := numberField_normalClosure (k := k) (K := K)
  have : IsGalois k L := isGalois_normalClosure (k := k) (K := K)
  -- Embed `K` into `L` as an intermediate field `K' : IntermediateField k L`
  let ι : K →ₐ[k] L := IsScalarTower.toAlgHom k K L
  let K' : IntermediateField k L := ι.fieldRange
  have : NumberField K' := numberField_of_intermediateField K'
  let eK : K ≃+* K' := (AlgEquiv.ofInjectiveField ι).toRingEquiv
  have hzetaK : ∀ s : ℂ, dedekindZeta K s = dedekindZeta K' s :=
    fun s => dedekindZeta_eq_of_ringEquiv eK s
  -- Set up the permutation representation `V = (G ⧸ H) → ℂ`
  let G := L ≃ₐ[k] L
  let H : Subgroup G := K'.fixingSubgroup
  have : Fintype G := Fintype.ofFinite _
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  let ρ := permRep G (G ⧸ H)
  -- Constant functions form a 1-dimensional `G`-invariant submodule `U`
  let U : Submodule ℂ ((G ⧸ H) → ℂ) :=
    { carrier := {f | ∀ x y : G ⧸ H, f x = f y}
      add_mem' := fun {f₁ f₂} h₁ h₂ x y => by simp [h₁ x y, h₂ x y]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c {f} hf x y => by simp [hf x y] }
  have hU_inv : ∀ g : G, ∀ f ∈ U, ρ g f ∈ U := by
    intro g f hf x y
    exact hf (g⁻¹ • x) (g⁻¹ • y)
  -- `U` is `G`-equivariantly isomorphic to the trivial 1-dimensional representation `ℂ`
  let eU : ℂ ≃ₗ[ℂ] ↥U :=
    { toFun := fun c => ⟨fun _ => c, fun _ _ => rfl⟩
      invFun := fun f => f.1 (QuotientGroup.mk 1)
      left_inv := fun _ => rfl
      right_inv := fun f => Subtype.ext (funext fun x => f.2 _ _)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heU : ∀ (g : G) (c : ℂ),
      eU (Representation.trivial ℂ G ℂ g c) = restrictRep ρ U hU_inv g (eU c) := by
    intro g c; apply Subtype.ext; funext x; rfl
  -- Take a `G`-equivariant complement `W` of `U` in `(G ⧸ H) → ℂ`
  obtain ⟨W, hW_inv, hcompl, eVW, heVW⟩ := exists_equivariant_compl ρ U hU_inv
  -- Every `G`-invariant vector in `(G ⧸ H) → ℂ` lies in `U`, so `W` has no nonzero `G`-invariants
  have hW_noinv : ∀ w : W, (∀ g : G, restrictRep ρ W hW_inv g w = w) → w = 0 := by
    intro w hw
    have hwU : w.1 ∈ U := by
      intro x y
      induction x using Quotient.inductionOn' with
      | h g₁ =>
        induction y using Quotient.inductionOn' with
        | h g₂ =>
          have hact := congrFun (congrArg Subtype.val (hw (g₁ * g₂⁻¹))) (QuotientGroup.mk g₁)
          change w.1 ((g₁ * g₂⁻¹)⁻¹ • QuotientGroup.mk g₁) = w.1 (QuotientGroup.mk g₁) at hact
          have hsimp : (g₁ * g₂⁻¹)⁻¹ • (QuotientGroup.mk g₁ : G ⧸ H) = QuotientGroup.mk g₂ := by
            change QuotientGroup.mk ((g₁ * g₂⁻¹)⁻¹ * g₁) = QuotientGroup.mk g₂
            have : (g₁ * g₂⁻¹)⁻¹ * g₁ = g₂ := by group
            rw [this]
          rw [hsimp] at hact
          exact hact.symm
    have hwBot : w.1 ∈ U ⊓ W := ⟨hwU, w.2⟩
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hwBot
    exact Subtype.ext hwBot
  -- Choose Frobenius data at every prime of `𝓞 k` and apply Artin holomorphy to `W`
  let fd : ∀ v : HeightOneSpectrum (𝓞 k), FrobData k L v := chooseFrobData k L
  obtain ⟨g, hg_diff, hg_prod⟩ :=
    exists_entire_artinL_of_no_invariants hArtin fd (restrictRep ρ W hW_inv) hW_noinv
  refine ⟨g, hg_diff, fun s hs => ?_⟩
  have hprod_k := dedekindZeta_eulerProduct_hasProd k hs
  have hprod_K' := hasProd_eulerPoly_permRep_cosets K' fd hs
  have hprod_mul := (hg_prod s hs).mul hprod_k
  have heq_factors : (fun v : HeightOneSpectrum (𝓞 k) =>
      (eulerPoly (restrictRep ρ W hW_inv) (fd v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
        (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) =
      (fun v : HeightOneSpectrum (𝓞 k) =>
        (eulerPoly ρ (fd v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) := by
    ext v
    rw [← mul_inv, mul_comm,
      ← eulerPoly_trivial (fd v),
      eulerPoly_congr eU heU (fd v),
      ← eulerPoly_prod (restrictRep ρ U hU_inv) (restrictRep ρ W hW_inv) (fd v),
      ← eulerPoly_congr eVW heVW (fd v)]
  rw [heq_factors] at hprod_mul
  rw [hzetaK s]
  exact hprod_mul.unique hprod_K'

/-- **Compositum divisibility inside a common Galois extension**:
Given a Galois extension `L / F` of number fields and intermediate fields `K', M', E'` with
`K' ⊔ M' = E'` and `K' ⊓ M' = ⊥`, Artin holomorphy yields an entire function `g` with
`g(s) * (ζ_{K'}(s) * ζ_{M'}(s)) = ζ_{E'}(s) * ζ_F(s)` for `Re(s) > 1`. -/
lemma dedekind_compositum_in_galois (hArtin : ArtinHolomorphy.Statement)
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (K' M' E' : IntermediateField F L) [NumberField K'] [NumberField M'] [NumberField E']
    (hsup : K' ⊔ M' = E') (hinf : K' ⊓ M' = ⊥) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (dedekindZeta K' s * dedekindZeta M' s) = dedekindZeta E' s * dedekindZeta F s := by
  classical
  -- Galois correspondence: `H_K ⊓ H_M = H_E` and `H_K ⊔ H_M = ⊤`
  let G := L ≃ₐ[F] L
  let H_K : Subgroup G := K'.fixingSubgroup
  let H_M : Subgroup G := M'.fixingSubgroup
  let H_E : Subgroup G := E'.fixingSubgroup
  have : Fintype G := Fintype.ofFinite _
  have : Fintype (G ⧸ H_K) := Fintype.ofFinite _
  have : Fintype (G ⧸ H_M) := Fintype.ofFinite _
  have : Fintype (G ⧸ H_E) := Fintype.ofFinite _
  have hH_inf : H_K ⊓ H_M = H_E := by
    have h := (IsGalois.intermediateFieldEquivSubgroup (F := F) (E := L)).map_sup K' M'
    rw [hsup] at h
    exact h.symm
  have hH_sup : H_K ⊔ H_M = ⊤ := by
    have h := (IsGalois.intermediateFieldEquivSubgroup (F := F) (E := L)).map_inf K' M'
    rw [hinf] at h
    have hbot : (⊥ : IntermediateField F L).fixingSubgroup = ⊤ := by
      ext σ
      simp only [IntermediateField.mem_fixingSubgroup_iff, Subgroup.mem_top, iff_true]
      intro x hx
      rw [IntermediateField.mem_bot] at hx
      obtain ⟨a, rfl⟩ := hx
      exact AlgEquiv.commutes σ a
    exact h.symm.trans hbot
  -- Canonical `G`-equivariant projections `G ⧸ H_E → G ⧸ H_K` and `G ⧸ H_E → G ⧸ H_M`
  have hHE_le_HK : H_E ≤ H_K := hH_inf ▸ inf_le_left
  have hHE_le_HM : H_E ≤ H_M := hH_inf ▸ inf_le_right
  let πK : G ⧸ H_E → G ⧸ H_K := fun x =>
    Quotient.liftOn' x (fun g => (g : G ⧸ H_K)) (fun _ _ h =>
      QuotientGroup.eq.mpr (hHE_le_HK (QuotientGroup.leftRel_apply.mp h)))
  let πM : G ⧸ H_E → G ⧸ H_M := fun x =>
    Quotient.liftOn' x (fun g => (g : G ⧸ H_M)) (fun _ _ h =>
      QuotientGroup.eq.mpr (hHE_le_HM (QuotientGroup.leftRel_apply.mp h)))
  have hπK_smul : ∀ (g : G) (x : G ⧸ H_E), πK (g • x) = g • πK x := fun g x =>
    Quotient.inductionOn' x fun _ => rfl
  have hπM_smul : ∀ (g : G) (x : G ⧸ H_E), πM (g • x) = g • πM x := fun g x =>
    Quotient.inductionOn' x fun _ => rfl
  -- Define the `G`-equivariant injective linear map
  -- `Φ : ((G ⧸ H_K → ℂ) × (G ⧸ H_M → ℂ)) →ₗ[ℂ] ((G ⧸ H_E → ℂ) × ℂ)`
  let ρKM := prodRep (permRep G (G ⧸ H_K)) (permRep G (G ⧸ H_M))
  let ρEF := prodRep (permRep G (G ⧸ H_E)) (Representation.trivial ℂ G ℂ)
  let Φ : ((G ⧸ H_K → ℂ) × (G ⧸ H_M → ℂ)) →ₗ[ℂ] ((G ⧸ H_E → ℂ) × ℂ) :=
    { toFun := fun p => (fun x => p.1 (πK x) - p.2 (πM x), ∑ y : G ⧸ H_K, p.1 y)
      map_add' := fun p₁ p₂ => by
        apply Prod.ext
        · funext x; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
        · simp [Finset.sum_add_distrib]
      map_smul' := fun c p => by
        apply Prod.ext
        · funext x; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring
        · simp [Finset.mul_sum] }
  have hΦ_equiv : ∀ (g : G) (p : (G ⧸ H_K → ℂ) × (G ⧸ H_M → ℂ)),
      Φ (ρKM g p) = ρEF g (Φ p) := by
    intro g ⟨f, h⟩
    apply Prod.ext
    · funext x
      change f (g⁻¹ • πK x) - h (g⁻¹ • πM x) = f (πK (g⁻¹ • x)) - h (πM (g⁻¹ • x))
      rw [hπK_smul, hπM_smul]
    · change (∑ y : G ⧸ H_K, f (g⁻¹ • y)) = ∑ y : G ⧸ H_K, f y
      exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun _ => rfl
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, h⟩ h0
    have hdiff : ∀ x : G ⧸ H_E, f (πK x) = h (πM x) := fun x =>
      sub_eq_zero.mp (congrFun (congrArg Prod.fst h0) x)
    have hsum : ∑ y : G ⧸ H_K, f y = 0 := congrArg Prod.snd h0
    let Fg : G → ℂ := fun g => f (QuotientGroup.mk g)
    have hFg_h : ∀ g : G, Fg g = h (QuotientGroup.mk g) := fun g => hdiff (QuotientGroup.mk g)
    let T : Subgroup G :=
      { carrier := {t : G | ∀ g : G, Fg (g * t) = Fg g}
        mul_mem' := fun {a b} ha hb g => by rw [← mul_assoc, hb, ha]
        one_mem' := fun g => by simp
        inv_mem' := fun {a} ha g => by
          have := ha (g * a⁻¹)
          rw [inv_mul_cancel_right] at this
          exact this.symm }
    have hHK_T : H_K ≤ T := by
      intro t ht g
      change f (QuotientGroup.mk (g * t)) = f (QuotientGroup.mk g)
      congr 1
      rw [QuotientGroup.eq]
      have : (g * t)⁻¹ * g = t⁻¹ := by group
      rw [this]; exact inv_mem ht
    have hHM_T : H_M ≤ T := by
      intro t ht g
      rw [hFg_h, hFg_h]
      congr 1
      rw [QuotientGroup.eq]
      have : (g * t)⁻¹ * g = t⁻¹ := by group
      rw [this]; exact inv_mem ht
    have hT_top : T = ⊤ := eq_top_iff.mpr (hH_sup ▸ sup_le hHK_T hHM_T)
    have hconst : ∀ g : G, Fg g = Fg 1 := by
      intro g
      have hgT : g ∈ T := by rw [hT_top]; trivial
      have := hgT 1
      simpa using this
    have hf_const : ∀ y : G ⧸ H_K, f y = Fg 1 := fun y =>
      Quotient.inductionOn' y fun g => hconst g
    have hh_const : ∀ y : G ⧸ H_M, h y = Fg 1 := fun y =>
      Quotient.inductionOn' y fun g => (hFg_h g).symm.trans (hconst g)
    have hcard_ne : (Fintype.card (G ⧸ H_K) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hc0 : Fg 1 = 0 := by
      simp only [hf_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left hcard_ne
    apply Prod.ext
    · funext y; exact (hf_const y).trans hc0
    · funext y; exact (hh_const y).trans hc0
  -- Let `U = range Φ` (`G`-invariant, isomorphic to `(G ⧸ H_K → ℂ) × (G ⧸ H_M → ℂ)`)
  let U : Submodule ℂ ((G ⧸ H_E → ℂ) × ℂ) := LinearMap.range Φ
  have hU_inv : ∀ g : G, ∀ v ∈ U, ρEF g v ∈ U := by
    intro g v hv
    obtain ⟨p, rfl⟩ := hv
    exact ⟨ρKM g p, hΦ_equiv g p⟩
  let eU : ((G ⧸ H_K → ℂ) × (G ⧸ H_M → ℂ)) ≃ₗ[ℂ] ↥U := LinearEquiv.ofInjective Φ hΦ_inj
  have heU : ∀ (g : G) (p : (G ⧸ H_K → ℂ) × (G ⧸ H_M → ℂ)),
      eU (ρKM g p) = restrictRep ρEF U hU_inv g (eU p) := by
    intro g p
    apply Subtype.ext
    exact hΦ_equiv g p
  -- Take a `G`-equivariant complement `W` of `U` in `(G ⧸ H_E → ℂ) × ℂ`
  obtain ⟨W, hW_inv, hcompl, eVW, heVW⟩ := exists_equivariant_compl ρEF U hU_inv
  -- Every `G`-invariant vector in `(G ⧸ H_E → ℂ) × ℂ` lies in `U = range Φ`, hence `W^G = 0`!
  have hW_noinv : ∀ w : W, (∀ g : G, restrictRep ρEF W hW_inv g w = w) → w = 0 := by
    intro w hw
    have hconst : ∀ x : G ⧸ H_E, w.1.1 x = w.1.1 (QuotientGroup.mk 1) := by
      intro x
      induction x using Quotient.inductionOn' with
      | h g =>
        have hact := congrFun (congrArg (fun z => z.1.1) (hw g)) (QuotientGroup.mk g)
        change w.1.1 (g⁻¹ • QuotientGroup.mk g) = w.1.1 (QuotientGroup.mk g) at hact
        have hsimp : g⁻¹ • (QuotientGroup.mk g : G ⧸ H_E) = QuotientGroup.mk 1 := by
          change QuotientGroup.mk (g⁻¹ * g) = QuotientGroup.mk 1
          rw [inv_mul_cancel]
        rw [hsimp] at hact
        exact hact.symm
    let a : ℂ := w.1.1 (QuotientGroup.mk 1)
    let c : ℂ := w.1.2
    have hcard_ne : (Fintype.card (G ⧸ H_K) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let f₀ : G ⧸ H_K → ℂ := fun _ => c / (Fintype.card (G ⧸ H_K) : ℂ)
    let h₀ : G ⧸ H_M → ℂ := fun _ => c / (Fintype.card (G ⧸ H_K) : ℂ) - a
    have hwU : w.1 ∈ U := by
      refine ⟨(f₀, h₀), ?_⟩
      apply Prod.ext
      · funext x
        rw [hconst x]
        change c / (Fintype.card (G ⧸ H_K) : ℂ) - (c / (Fintype.card (G ⧸ H_K) : ℂ) - a) = a
        ring
      · change ∑ _ : G ⧸ H_K, c / (Fintype.card (G ⧸ H_K) : ℂ) = c
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_div_cancel₀ c hcard_ne
    have hwBot : w.1 ∈ U ⊓ W := ⟨hwU, w.2⟩
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hwBot
    exact Subtype.ext hwBot
  -- Apply Artin holomorphy to `W`
  let fd : ∀ v : HeightOneSpectrum (𝓞 F), FrobData F L v := chooseFrobData F L
  obtain ⟨g, hg_diff, hg_prod⟩ :=
    exists_entire_artinL_of_no_invariants hArtin fd (restrictRep ρEF W hW_inv) hW_noinv
  refine ⟨g, hg_diff, fun s hs => ?_⟩
  have hprod_K' := hasProd_eulerPoly_permRep_cosets K' fd hs
  have hprod_M' := hasProd_eulerPoly_permRep_cosets M' fd hs
  have hprod_E' := hasProd_eulerPoly_permRep_cosets E' fd hs
  have hprod_F := dedekindZeta_eulerProduct_hasProd F hs
  have hprod_LHS := (hg_prod s hs).mul (hprod_K'.mul hprod_M')
  have hprod_RHS := hprod_E'.mul hprod_F
  have heq_factors : (fun v : HeightOneSpectrum (𝓞 F) =>
      (eulerPoly (restrictRep ρEF W hW_inv) (fd v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
        ((eulerPoly (permRep G (G ⧸ H_K)) (fd v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
          (eulerPoly (permRep G (G ⧸ H_M)) (fd v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)) =
      (fun v : HeightOneSpectrum (𝓞 F) =>
        (eulerPoly (permRep G (G ⧸ H_E)) (fd v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
          (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) := by
    ext v
    let z : ℂ := (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
    have hpoly :
        eulerPoly (restrictRep ρEF W hW_inv) (fd v) z *
          (eulerPoly (permRep G (G ⧸ H_K)) (fd v) z *
            eulerPoly (permRep G (G ⧸ H_M)) (fd v) z) =
        eulerPoly (permRep G (G ⧸ H_E)) (fd v) z * (1 - z) := by
      have h1 := eulerPoly_prod (permRep G (G ⧸ H_K)) (permRep G (G ⧸ H_M)) (fd v) z
      have h2 := eulerPoly_congr eU heU (fd v) z
      have h3 := eulerPoly_prod (restrictRep ρEF U hU_inv) (restrictRep ρEF W hW_inv) (fd v) z
      have h4 := eulerPoly_congr eVW heVW (fd v) z
      have h5 := eulerPoly_prod (permRep G (G ⧸ H_E)) (Representation.trivial ℂ G ℂ) (fd v) z
      have h6 := eulerPoly_trivial (fd v) z
      calc eulerPoly (restrictRep ρEF W hW_inv) (fd v) z *
              (eulerPoly (permRep G (G ⧸ H_K)) (fd v) z *
                eulerPoly (permRep G (G ⧸ H_M)) (fd v) z)
          = eulerPoly (restrictRep ρEF W hW_inv) (fd v) z * eulerPoly ρKM (fd v) z := by
              rw [← h1]
        _ = eulerPoly (restrictRep ρEF W hW_inv) (fd v) z *
              eulerPoly (restrictRep ρEF U hU_inv) (fd v) z := by
              rw [h2]
        _ = eulerPoly (restrictRep ρEF U hU_inv) (fd v) z *
              eulerPoly (restrictRep ρEF W hW_inv) (fd v) z := mul_comm _ _
        _ = eulerPoly (prodRep (restrictRep ρEF U hU_inv) (restrictRep ρEF W hW_inv)) (fd v) z := h3.symm
        _ = eulerPoly ρEF (fd v) z := h4.symm
        _ = eulerPoly (permRep G (G ⧸ H_E)) (fd v) z *
              eulerPoly (Representation.trivial ℂ G ℂ) (fd v) z := h5
        _ = eulerPoly (permRep G (G ⧸ H_E)) (fd v) z * (1 - z) := by rw [h6]
    change (eulerPoly (restrictRep ρEF W hW_inv) (fd v) z)⁻¹ *
        ((eulerPoly (permRep G (G ⧸ H_K)) (fd v) z)⁻¹ *
          (eulerPoly (permRep G (G ⧸ H_M)) (fd v) z)⁻¹) =
      (eulerPoly (permRep G (G ⧸ H_E)) (fd v) z)⁻¹ * (1 - z)⁻¹
    rw [← mul_inv, ← mul_inv, ← mul_inv, hpoly]
  rw [heq_factors] at hprod_LHS
  exact hprod_LHS.unique hprod_RHS

/-- **Artin Holomorphy implies Dedekind's Conjecture (Compositum part)**:
For any two number fields `K, M ⊆ ℚ̄`, `(ζ_{K⊔M}(s) * ζ_{K⊓M}(s)) / (ζ_K(s) * ζ_M(s))` extends to
an entire function. -/
theorem dedekind_compositum_of_artin (hArtin : ArtinHolomorphy.Statement) :
    DedekindConjecture.Compositum := by
  classical
  intro K M _ _ _ _
  let F : Type := ↥(K ⊓ M)
  let Qbar := AlgebraicClosure ℚ
  let E_F : IntermediateField F Qbar :=
    { carrier := {x : Qbar | x ∈ K ⊔ M}
      mul_mem' := fun ha hb => (K ⊔ M).mul_mem ha hb
      one_mem' := (K ⊔ M).one_mem
      add_mem' := fun ha hb => (K ⊔ M).add_mem ha hb
      zero_mem' := (K ⊔ M).zero_mem
      inv_mem' := fun _ ha => (K ⊔ M).inv_mem ha
      algebraMap_mem' := fun x => (le_sup_left : K ≤ K ⊔ M) x.2.1 }
  have : NumberField ↥E_F := by
    let eE : ↥(K ⊔ M) ≃ₗ[ℚ] ↥E_F :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have : FiniteDimensional ℚ ↥E_F := Module.Finite.equiv eE
    exact ⟨⟩
  -- Take `L = normalClosure F E_F Qbar`
  let L_F : IntermediateField F Qbar := IntermediateField.normalClosure F ↥E_F Qbar
  let L : Type := ↥L_F
  have : FiniteDimensional F ↥E_F := Module.Finite.of_restrictScalars_finite ℚ F ↥E_F
  have : FiniteDimensional F L := normalClosure.is_finiteDimensional F ↥E_F Qbar
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  have : NumberField L := ⟨⟩
  have : Normal F L := normalClosure.normal F ↥E_F Qbar
  have : IsGalois F L := ⟨⟩
  have hE_le_L : E_F ≤ L_F := IntermediateField.le_normalClosure E_F
  have hK_le_L : ∀ x ∈ K, x ∈ L_F := fun x hx => hE_le_L ((le_sup_left : K ≤ K ⊔ M) hx)
  have hM_le_L : ∀ x ∈ M, x ∈ L_F := fun x hx => hE_le_L ((le_sup_right : M ≤ K ⊔ M) hx)
  -- Pull back `K`, `M`, `K ⊔ M` into `IntermediateField F L`
  let K' : IntermediateField F L :=
    { carrier := {x : L | x.1 ∈ K}
      mul_mem' := fun ha hb => K.mul_mem ha hb
      one_mem' := K.one_mem
      add_mem' := fun ha hb => K.add_mem ha hb
      zero_mem' := K.zero_mem
      inv_mem' := fun _ ha => K.inv_mem ha
      algebraMap_mem' := fun a => a.2.1 }
  let M' : IntermediateField F L :=
    { carrier := {x : L | x.1 ∈ M}
      mul_mem' := fun ha hb => M.mul_mem ha hb
      one_mem' := M.one_mem
      add_mem' := fun ha hb => M.add_mem ha hb
      zero_mem' := M.zero_mem
      inv_mem' := fun _ ha => M.inv_mem ha
      algebraMap_mem' := fun a => a.2.2 }
  let E' : IntermediateField F L :=
    { carrier := {x : L | x.1 ∈ K ⊔ M}
      mul_mem' := fun ha hb => (K ⊔ M).mul_mem ha hb
      one_mem' := (K ⊔ M).one_mem
      add_mem' := fun ha hb => (K ⊔ M).add_mem ha hb
      zero_mem' := (K ⊔ M).zero_mem
      inv_mem' := fun _ ha => (K ⊔ M).inv_mem ha
      algebraMap_mem' := fun a => (le_sup_left : K ≤ K ⊔ M) a.2.1 }
  have : NumberField K' := numberField_of_intermediateField K'
  have : NumberField M' := numberField_of_intermediateField M'
  have : NumberField E' := numberField_of_intermediateField E'
  -- Ring equivalences matching the original fields
  let eK : ↥K ≃+* ↥K' :=
    { toFun := fun x => ⟨⟨x.1, hK_le_L x.1 x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let eM : ↥M ≃+* ↥M' :=
    { toFun := fun x => ⟨⟨x.1, hM_le_L x.1 x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let eE : ↥(K ⊔ M) ≃+* ↥E' :=
    { toFun := fun x => ⟨⟨x.1, hE_le_L x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  -- Verify `K' ⊔ M' = E'` and `K' ⊓ M' = ⊥`
  have hsup : K' ⊔ M' = E' := by
    apply le_antisymm
    · exact sup_le (fun x hx => (le_sup_left : K ≤ K ⊔ M) hx)
        (fun x hx => (le_sup_right : M ≤ K ⊔ M) hx)
    · let S : IntermediateField ℚ Qbar :=
        { carrier := {y : Qbar | ∃ x : L, x ∈ K' ⊔ M' ∧ x.1 = y}
          mul_mem' := fun ⟨x₁, hx₁, hy₁⟩ ⟨x₂, hx₂, hy₂⟩ =>
            ⟨x₁ * x₂, (K' ⊔ M').mul_mem hx₁ hx₂, by rw [← hy₁, ← hy₂]; rfl⟩
          one_mem' := ⟨1, (K' ⊔ M').one_mem, rfl⟩
          add_mem' := fun ⟨x₁, hx₁, hy₁⟩ ⟨x₂, hx₂, hy₂⟩ =>
            ⟨x₁ + x₂, (K' ⊔ M').add_mem hx₁ hx₂, by rw [← hy₁, ← hy₂]; rfl⟩
          zero_mem' := ⟨0, (K' ⊔ M').zero_mem, rfl⟩
          inv_mem' := fun _ ⟨x, hx, hy⟩ => ⟨x⁻¹, (K' ⊔ M').inv_mem hx, by rw [← hy]; rfl⟩
          algebraMap_mem' := fun q => ⟨algebraMap ℚ L q, (K' ⊔ M').algebraMap_mem (algebraMap ℚ F q), rfl⟩ }
      have hKS : K ≤ S := fun y hy => ⟨⟨y, hK_le_L y hy⟩, (le_sup_left : K' ≤ K' ⊔ M') hy, rfl⟩
      have hMS : M ≤ S := fun y hy => ⟨⟨y, hM_le_L y hy⟩, (le_sup_right : M' ≤ K' ⊔ M') hy, rfl⟩
      have hES : K ⊔ M ≤ S := sup_le hKS hMS
      intro x hx
      obtain ⟨x', hx', hxeq⟩ := hES hx
      have : x = x' := Subtype.ext hxeq.symm
      rwa [this]
  have hinf : K' ⊓ M' = ⊥ := by
    ext x
    constructor
    · intro ⟨hxK, hxM⟩
      rw [IntermediateField.mem_bot]
      exact ⟨⟨x.1, ⟨hxK, hxM⟩⟩, rfl⟩
    · intro hx
      rw [IntermediateField.mem_bot] at hx
      obtain ⟨a, rfl⟩ := hx
      exact ⟨a.2.1, a.2.2⟩
  obtain ⟨g, hg_diff, hg_eq⟩ := dedekind_compositum_in_galois hArtin K' M' E' hsup hinf
  refine ⟨g, hg_diff, fun s hs => ?_⟩
  rw [dedekindZeta_eq_of_ringEquiv eK s, dedekindZeta_eq_of_ringEquiv eM s,
    dedekindZeta_eq_of_ringEquiv eE s]
  exact hg_eq s hs

/-- **Full Formal Reduction**: `ArtinHolomorphy.Statement → DedekindConjecture.Statement`. -/
theorem dedekind_of_artin (hArtin : ArtinHolomorphy.Statement) :
    DedekindConjecture.Statement :=
  ⟨dedekind_quotient_of_artin hArtin, dedekind_compositum_of_artin hArtin⟩

end Reductions.Analytic

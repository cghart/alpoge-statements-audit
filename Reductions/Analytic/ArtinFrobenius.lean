import StatementsOnly.ArtinHolomorphy
import Reductions.Analytic.EulerProduct
import Reductions.Analytic.PermDet

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reductions.Analytic

open NumberField IsDedekindDomain ArtinHolomorphy ArtinHolomorphy.ArtinLSeries
open scoped Pointwise BigOperators

section GaloisRingOfIntegers

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The Galois action of `L ≃ₐ[K] L` on `𝓞 L` commutes with scalar multiplication by `𝓞 K`. -/
instance galois_smulCommClass_ringOfIntegers :
    SMulCommClass (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) where
  smul_comm σ a x := by
    apply Subtype.ext
    change σ (algebraMap K L a.1 * x.1) = algebraMap K L a.1 * σ x.1
    rw [map_mul, AlgEquiv.commutes]

/-- For a finite Galois extension `L / K` of number fields, `𝓞 K` is the fixed subring of `𝓞 L`
under `L ≃ₐ[K] L`. -/
theorem galois_isInvariant_ringOfIntegers [IsGalois K L] :
    Algebra.IsInvariant (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) where
  isInvariant x hx := by
    have hxL : x.1 ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
      rintro ⟨σ, -⟩
      exact congrArg Subtype.val (hx σ)
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hxL
    obtain ⟨a, ha⟩ := hxL
    have ha_int : IsIntegral ℤ a :=
      isIntegral_algebraMap_iff.mp (ha.symm ▸ x.2)
    refine ⟨⟨a, ha_int⟩, Subtype.ext ?_⟩
    exact ha

/-- Choice of a prime `Q` of `𝓞 L` lying over `v : HeightOneSpectrum (𝓞 K)` together with an
arithmetic Frobenius element `σ : L ≃ₐ[K] L` at `Q / v`. -/
structure FrobData (v : HeightOneSpectrum (𝓞 K)) where
  Q : Ideal (𝓞 L)
  hQprime : Q.IsPrime
  hQover : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal
  σ : L ≃ₐ[K] L
  hFrob : IsFrobeniusAt v σ Q

attribute [instance] FrobData.hQprime

variable {K L}

lemma FrobData.liesOver {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v) :
    fd.Q.LiesOver v.asIdeal :=
  ⟨fd.hQover.symm⟩

lemma FrobData.under_eq {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v) :
    fd.Q.under (𝓞 K) = v.asIdeal :=
  fd.hQover

lemma FrobData.ne_bot {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v) :
    fd.Q ≠ ⊥ := by
  intro hbot
  apply v.ne_bot
  rw [← fd.hQover, hbot]
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
  ext x
  simp [Ideal.mem_comap, hinj.eq_iff]

lemma FrobData.isArithFrobAt {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v) :
    IsArithFrobAt (𝓞 K) fd.σ fd.Q := by
  intro x
  have h := fd.hFrob x
  rwa [fd.under_eq]

lemma FrobData.mem_stabilizer {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v) :
    fd.σ ∈ MulAction.stabilizer (L ≃ₐ[K] L) fd.Q :=
  fd.isArithFrobAt.mem_stabilizer

lemma FrobData.conj_mem_inertia {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v)
    {τ : L ≃ₐ[K] L} (hτ : τ ∈ fd.Q.inertia (L ≃ₐ[K] L)) :
    fd.σ⁻¹ * τ * fd.σ ∈ fd.Q.inertia (L ≃ₐ[K] L) := by
  have hstab : fd.σ • fd.Q = fd.Q := MulAction.mem_stabilizer_iff.mp fd.mem_stabilizer
  have hmem_iff : ∀ y : 𝓞 L, fd.σ • y ∈ fd.Q ↔ y ∈ fd.Q := by
    intro y
    conv_lhs => rw [← hstab]
    exact Ideal.smul_mem_pointwise_smul_iff
  intro x
  have h1 : τ • (fd.σ • x) - fd.σ • x ∈ fd.Q := hτ (fd.σ • x)
  have h2 : fd.σ • ((fd.σ⁻¹ * τ * fd.σ) • x - x) = τ • (fd.σ • x) - fd.σ • x := by
    rw [smul_sub, ← mul_smul, ← mul_assoc, mul_inv_cancel_left, mul_smul]
  exact (hmem_iff _).mp (h2.symm ▸ h1)

/-- Existence of `FrobData` at every height-one prime `v` of `𝓞 K` for a Galois extension `L / K`. -/
noncomputable def chooseFrobData (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) : FrobData K L v := by
  have : Algebra.IsInvariant (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) := galois_isInvariant_ringOfIntegers K L
  have : v.asIdeal.IsMaximal := v.isMaximal
  have hexQ : ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal := by
    have hbot : Ideal.under (𝓞 K) (⊥ : Ideal (𝓞 L)) ≤ v.asIdeal := by
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_bot] at hx
      have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
        FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
      have hx0 : x = 0 := hinj (by simpa using hx)
      rw [hx0]
      exact v.asIdeal.zero_mem
    obtain ⟨Q, _, hQprime, hQover⟩ := Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal ⊥ hbot
    exact ⟨Q, hQprime, hQover⟩
  let Q := hexQ.choose
  have hQprime : Q.IsPrime := hexQ.choose_spec.1
  have hQover : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal := hexQ.choose_spec.2
  have hQne : Q ≠ ⊥ := by
    intro hbot
    apply v.ne_bot
    rw [← hQover, hbot]
    have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
      FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
    ext x
    simp [Ideal.mem_comap, hinj.eq_iff]
  have : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQne
  have hexσ : ∃ σ : L ≃ₐ[K] L, IsArithFrobAt (𝓞 K) σ Q :=
    IsArithFrobAt.exists_of_isInvariant (𝓞 K) (L ≃ₐ[K] L) Q
  refine ⟨Q, hQprime, hQover, hexσ.choose, fun x => ?_⟩
  have h := hexσ.choose_spec x
  change hexσ.choose • x - x ^ Nat.card (𝓞 K ⧸ Q.comap (algebraMap (𝓞 K) (𝓞 L))) ∈ Q at h
  rwa [hQover] at h

end GaloisRingOfIntegers

section EulerPolyProperties

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The Frobenius endomorphism on `inertiaInvariants ρ fd.Q` induced by `fd.σ`. -/
noncomputable def frobEnd {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v) :
    Module.End ℂ (inertiaInvariants ρ fd.Q) where
  toFun x := ⟨ρ fd.σ x.1, by
    intro ⟨τ, hτ⟩
    have hconj : fd.σ⁻¹ * τ * fd.σ ∈ fd.Q.inertia (L ≃ₐ[K] L) := fd.conj_mem_inertia hτ
    have hx : ρ (fd.σ⁻¹ * τ * fd.σ) x.1 = x.1 := x.2 ⟨fd.σ⁻¹ * τ * fd.σ, hconj⟩
    change ρ τ (ρ fd.σ x.1) = ρ fd.σ x.1
    calc ρ τ (ρ fd.σ x.1) = ρ (τ * fd.σ) x.1 := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ (fd.σ * (fd.σ⁻¹ * τ * fd.σ)) x.1 := by group
      _ = ρ fd.σ (ρ (fd.σ⁻¹ * τ * fd.σ) x.1) := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ fd.σ x.1 := by rw [hx]⟩
  map_add' x y := Subtype.ext (map_add (ρ fd.σ) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (ρ fd.σ) c x.1)

/-- The local Artin Euler polynomial `det(1 - z • frobEnd ρ fd)` at `fd`. -/
noncomputable def eulerPoly {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v)
    (z : ℂ) : ℂ :=
  LinearMap.det (1 - z • frobEnd ρ fd)

/-- `eulerPoly ρ fd` satisfies `ArtinLSeries.IsEulerFactor ρ v`. -/
theorem isEulerFactor_eulerPoly {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v) :
    IsEulerFactor ρ v (eulerPoly ρ fd) :=
  ⟨fd.Q, fd.hQprime, fd.hQover, fd.σ, fd.hFrob, frobEnd ρ fd, fun _ => rfl, fun _ => rfl⟩

/-- `eulerPoly` is invariant under equivariant linear equivalence. -/
theorem eulerPoly_congr {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ (L ≃ₐ[K] L) V₁} {ρ₂ : Representation ℂ (L ≃ₐ[K] L) V₂}
    (e : V₁ ≃ₗ[ℂ] V₂) (he : ∀ g x, e (ρ₁ g x) = ρ₂ g (e x))
    {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v) (z : ℂ) :
    eulerPoly ρ₁ fd z = eulerPoly ρ₂ fd z := by
  have he_inv : ∀ g y, e.symm (ρ₂ g y) = ρ₁ g (e.symm y) := by
    intro g y
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
  let eI : inertiaInvariants ρ₁ fd.Q ≃ₗ[ℂ] inertiaInvariants ρ₂ fd.Q :=
    { toFun := fun x => ⟨e x.1, fun ⟨τ, hτ⟩ => by
        have hx : ρ₁ τ x.1 = x.1 := x.2 ⟨τ, hτ⟩
        change ρ₂ τ (e x.1) = e x.1
        rw [← he, hx]⟩
      invFun := fun y => ⟨e.symm y.1, fun ⟨τ, hτ⟩ => by
        have hy : ρ₂ τ y.1 = y.1 := y.2 ⟨τ, hτ⟩
        change ρ₁ τ (e.symm y.1) = e.symm y.1
        rw [← he_inv, hy]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul e c x.1) }
  have hconj : (1 - z • frobEnd ρ₂ fd) =
      eI.toLinearMap ∘ₗ (1 - z • frobEnd ρ₁ fd) ∘ₗ eI.symm.toLinearMap := by
    apply LinearMap.ext; intro y; apply Subtype.ext
    change y.1 - z • ρ₂ fd.σ y.1 = e (e.symm y.1 - z • ρ₁ fd.σ (e.symm y.1))
    rw [map_sub, map_smul, he, LinearEquiv.apply_symm_apply]
  unfold eulerPoly
  rw [hconj, LinearMap.det_conj]

/-- `eulerPoly` is multiplicative on products of finite-dimensional representations. -/
theorem eulerPoly_prod {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (ρ₁ : Representation ℂ (L ≃ₐ[K] L) V₁) (ρ₂ : Representation ℂ (L ≃ₐ[K] L) V₂)
    {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v) (z : ℂ) :
    eulerPoly (prodRep ρ₁ ρ₂) fd z = eulerPoly ρ₁ fd z * eulerPoly ρ₂ fd z := by
  let e : (inertiaInvariants ρ₁ fd.Q × inertiaInvariants ρ₂ fd.Q) ≃ₗ[ℂ]
      inertiaInvariants (prodRep ρ₁ ρ₂) fd.Q :=
    { toFun := fun ⟨x, y⟩ => ⟨(x.1, y.1), fun ⟨τ, hτ⟩ => Prod.ext (x.2 ⟨τ, hτ⟩) (y.2 ⟨τ, hτ⟩)⟩
      invFun := fun p =>
        (⟨p.1.1, fun ⟨τ, hτ⟩ => congrArg Prod.fst (p.2 ⟨τ, hτ⟩)⟩,
         ⟨p.1.2, fun ⟨τ, hτ⟩ => congrArg Prod.snd (p.2 ⟨τ, hτ⟩)⟩)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hconj : (1 - z • frobEnd (prodRep ρ₁ ρ₂) fd) =
      e.toLinearMap ∘ₗ ((1 - z • frobEnd ρ₁ fd).prodMap (1 - z • frobEnd ρ₂ fd)) ∘ₗ
        e.symm.toLinearMap := by
    apply LinearMap.ext; intro p; apply Subtype.ext; apply Prod.ext <;> rfl
  unfold eulerPoly
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap]

/-- `eulerPoly` of a zero-dimensional (subsingleton) representation is identically `1`. -/
theorem eulerPoly_subsingleton {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) [Subsingleton V]
    {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v) (z : ℂ) :
    eulerPoly ρ fd z = 1 := by
  unfold eulerPoly
  have : Subsingleton (inertiaInvariants ρ fd.Q) := inferInstance
  have h1 : (1 - z • frobEnd ρ fd) = 1 := Subsingleton.elim _ _
  rw [h1, map_one]

/-- `eulerPoly` of the 1-dimensional trivial representation on `ℂ` is `1 - z`. -/
theorem eulerPoly_trivial {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v) (z : ℂ) :
    eulerPoly (Representation.trivial ℂ (L ≃ₐ[K] L) ℂ) fd z = 1 - z := by
  let e : ℂ ≃ₗ[ℂ] inertiaInvariants (Representation.trivial ℂ (L ≃ₐ[K] L) ℂ) fd.Q :=
    { toFun := fun c => ⟨c, fun _ => rfl⟩
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hconj : (1 - z • frobEnd (Representation.trivial ℂ (L ≃ₐ[K] L) ℂ) fd) =
      e.toLinearMap ∘ₗ ((1 - z) • LinearMap.id) ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    change x.1 - z * x.1 = (1 - z) * x.1
    ring
  unfold eulerPoly
  rw [hconj, LinearMap.det_conj, LinearMap.det_smul, Module.finrank_self, pow_one,
    LinearMap.det_id, mul_one]

/-- Assuming `ArtinHolomorphy.Statement`, EVERY finite-dimensional complex representation of
`Gal(L / K)` with no nonzero `Gal(L / K)`-invariants has an entire Artin L-function matching its
Euler product on `1 < s.re`. -/
theorem exists_entire_artinL_of_no_invariants [IsGalois K L]
    (hArtin : ArtinHolomorphy.Statement)
    (fd : ∀ v : HeightOneSpectrum (𝓞 K), FrobData K L v)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (hnoinv : ∀ x : V, (∀ g : L ≃ₐ[K] L, ρ g x = x) → x = 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
        (eulerPoly ρ (fd v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s) := by
  have : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  let P : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
      Representation ℂ (L ≃ₐ[K] L) W → Prop :=
    fun W _ _ _ ρW =>
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
        HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
          (eulerPoly ρW (fd v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)
  refine rep_induction_no_invariants P ?_ ?_ ?_ ?_ ρ hnoinv
  · intro V₁ V₂ _ _ _ _ _ _ ρ₁ ρ₂ e he ⟨f, hf, hprod⟩
    refine ⟨f, hf, fun s hs => ?_⟩
    convert hprod s hs using 1
    ext v
    rw [eulerPoly_congr e he]
  · intro W _ _ _ ρW hsub
    refine ⟨fun _ => 1, differentiable_const 1, fun s _ => ?_⟩
    have h1 : (fun v : HeightOneSpectrum (𝓞 K) =>
        (eulerPoly ρW (fd v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) = fun _ => 1 := by
      ext v
      rw [eulerPoly_subsingleton ρW (fd v), inv_one]
    rw [h1]
    exact hasProd_one
  · intro V₁ V₂ _ _ _ _ _ _ ρ₁ ρ₂ ⟨f₁, hf₁, hprod₁⟩ ⟨f₂, hf₂, hprod₂⟩
    refine ⟨fun s => f₁ s * f₂ s, hf₁.mul hf₂, fun s hs => ?_⟩
    have hmul := (hprod₁ s hs).mul (hprod₂ s hs)
    convert hmul using 1
    ext v
    rw [eulerPoly_prod, mul_inv]
  · intro W _ _ _ ρW hnt hirred hnonid
    exact (hArtin K L W ρW hnt hirred hnonid).2
      (fun v => eulerPoly ρW (fd v))
      (fun v => isEulerFactor_eulerPoly ρW (fd v))

end EulerPolyProperties

section PermutationRepresentation

/-- Permutation representation of a group `G` on `X → ℂ`. -/
def permRep (G X : Type) [Group G] [MulAction G X] : Representation ℂ G (X → ℂ) where
  toFun g := permEnd (MulAction.toPerm g)
  map_one' := by ext f x; simp [permEnd]
  map_mul' g h := by ext f x; simp [permEnd, mul_inv_rev, mul_smul]

@[simp]
lemma permRep_apply {G X : Type} [Group G] [MulAction G X] (g : G) (f : X → ℂ) (x : X) :
    permRep G X g f x = f (g⁻¹ • x) := rfl

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped Classical in
/-- For any finite `Gal(L/K)`-set `X`, `eulerPoly` of `permRep` at `fd` equals the product over
`⟨σ⟩`-orbits on `I \ X` of `1 - z ^ |O|`. -/
theorem eulerPoly_permRep [IsGalois K L] {X : Type} [Fintype X]
    [MulAction (L ≃ₐ[K] L) X] {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v) (z : ℂ) :
    ∃ (π : Equiv.Perm (MulAction.orbitRel.Quotient (fd.Q.inertia (L ≃ₐ[K] L)) X)),
      (∀ x : X, π (Quotient.mk'' x) = Quotient.mk'' (fd.σ • x)) ∧
      eulerPoly (permRep (L ≃ₐ[K] L) X) fd z =
        ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers π)
            (MulAction.orbitRel.Quotient (fd.Q.inertia (L ≃ₐ[K] L)) X),
          (1 - z ^ Nat.card {y // Quotient.mk'' y = O}) := by
  classical
  let G := L ≃ₐ[K] L
  let I := fd.Q.inertia G
  let Y := MulAction.orbitRel.Quotient I X
  have hconj_inv : ∀ τ ∈ I, fd.σ * τ * fd.σ⁻¹ ∈ I := by
    intro τ hτ
    have hstab : fd.σ • fd.Q = fd.Q := MulAction.mem_stabilizer_iff.mp fd.mem_stabilizer
    have hmem_iff : ∀ y : 𝓞 L, fd.σ • y ∈ fd.Q ↔ y ∈ fd.Q := by
      intro y
      conv_lhs => rw [← hstab]
      exact Ideal.smul_mem_pointwise_smul_iff
    intro x
    have h1 : τ • (fd.σ⁻¹ • x) - fd.σ⁻¹ • x ∈ fd.Q := hτ (fd.σ⁻¹ • x)
    have h2 : fd.σ • (τ • (fd.σ⁻¹ • x) - fd.σ⁻¹ • x) = (fd.σ * τ * fd.σ⁻¹) • x - x := by
      rw [smul_sub, ← mul_smul, ← mul_smul, smul_inv_smul, mul_assoc]
    exact h2 ▸ (hmem_iff _).mpr h1
  let toY : Y → Y := Quotient.lift (fun x : X => (Quotient.mk'' (fd.σ • x) : Y)) (by
    intro x₁ x₂ hrel
    obtain ⟨⟨τ, hτ⟩, hτx⟩ := hrel
    change τ • x₂ = x₁ at hτx
    apply Quotient.sound'
    refine ⟨⟨fd.σ * τ * fd.σ⁻¹, hconj_inv τ hτ⟩, ?_⟩
    change (fd.σ * τ * fd.σ⁻¹) • (fd.σ • x₂) = fd.σ • x₁
    rw [mul_smul, mul_smul, inv_smul_smul, hτx])
  let invY : Y → Y := Quotient.lift (fun x : X => (Quotient.mk'' (fd.σ⁻¹ • x) : Y)) (by
    intro x₁ x₂ hrel
    obtain ⟨⟨τ, hτ⟩, hτx⟩ := hrel
    change τ • x₂ = x₁ at hτx
    apply Quotient.sound'
    refine ⟨⟨fd.σ⁻¹ * τ * fd.σ, fd.conj_mem_inertia hτ⟩, ?_⟩
    change (fd.σ⁻¹ * τ * fd.σ) • (fd.σ⁻¹ • x₂) = fd.σ⁻¹ • x₁
    rw [mul_smul, mul_smul, smul_inv_smul, hτx])
  let π : Equiv.Perm Y :=
    { toFun := toY
      invFun := invY
      left_inv := fun y => Quotient.inductionOn' y fun x => by
        change (Quotient.mk'' (fd.σ⁻¹ • (fd.σ • x)) : Y) = Quotient.mk'' x
        rw [inv_smul_smul]
      right_inv := fun y => Quotient.inductionOn' y fun x => by
        change (Quotient.mk'' (fd.σ • (fd.σ⁻¹ • x)) : Y) = Quotient.mk'' x
        rw [smul_inv_smul] }
  refine ⟨π, fun _ => rfl, ?_⟩
  let e : (Y → ℂ) ≃ₗ[ℂ] inertiaInvariants (permRep G X) fd.Q :=
    { toFun := fun f => ⟨fun x => f (Quotient.mk'' x), fun ⟨τ, hτ⟩ => by
        funext x
        change f (Quotient.mk'' (τ⁻¹ • x)) = f (Quotient.mk'' x)
        congr 1
        exact Quotient.sound' ⟨⟨τ⁻¹, inv_mem hτ⟩, rfl⟩⟩
      invFun := fun g => Quotient.lift g.1 (by
        intro x₁ x₂ hrel
        obtain ⟨⟨τ, hτ⟩, hτx⟩ := hrel
        change τ • x₂ = x₁ at hτx
        have hg := congrFun (g.2 ⟨τ, hτ⟩) x₁
        change g.1 (τ⁻¹ • x₁) = g.1 x₁ at hg
        rw [← hτx, inv_smul_smul] at hg
        rw [← hτx]
        exact hg.symm)
      left_inv := fun f => funext fun y => Quotient.inductionOn' y fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hconj : (1 - z • frobEnd (permRep G X) fd) =
      e.toLinearMap ∘ₗ (1 - z • permEnd π) ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext; intro g; apply Subtype.ext; funext x
    change g.1 x - z * g.1 (fd.σ⁻¹ • x) = g.1 x - z * e.symm g (π⁻¹ (Quotient.mk'' x))
    rfl
  unfold eulerPoly
  rw [hconj, LinearMap.det_conj]
  convert det_one_sub_smul_permEnd π z

/-- On the residue field Galois group `D ⧸ I ≃ Gal((𝓞 L ⧸ Q) / (𝓞 K ⧸ v))`, the Frobenius element
`fd.σ` generates the entire quotient `D ⧸ I`. -/
lemma frobenius_generates_stabilizer_mod_inertia [IsGalois K L]
    {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v) :
    ∀ d ∈ MulAction.stabilizer (L ≃ₐ[K] L) fd.Q,
      ∃ (k : ℕ) (τ : L ≃ₐ[K] L), τ ∈ fd.Q.inertia (L ≃ₐ[K] L) ∧ d = τ * fd.σ ^ k := by
  classical
  have : Algebra.IsInvariant (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) := galois_isInvariant_ringOfIntegers K L
  have : fd.Q.LiesOver v.asIdeal := fd.liesOver
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : fd.Q.IsMaximal := fd.hQprime.isMaximal fd.ne_bot
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  letI : Field (𝓞 L ⧸ fd.Q) := Ideal.Quotient.field fd.Q
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : Finite (𝓞 L ⧸ fd.Q) := Ring.HasFiniteQuotients.finiteQuotient fd.ne_bot
  letI : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  letI : Fintype (𝓞 L ⧸ fd.Q) := Fintype.ofFinite _
  let q := Nat.card (𝓞 K ⧸ v.asIdeal)
  let n := Module.finrank (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ fd.Q)
  let ψ := Ideal.Quotient.stabilizerHom fd.Q v.asIdeal (L ≃ₐ[K] L)
  let frob : (𝓞 L ⧸ fd.Q) ≃ₐ[𝓞 K ⧸ v.asIdeal] (𝓞 L ⧸ fd.Q) := ψ ⟨fd.σ, fd.mem_stabilizer⟩
  have hfrob_apply : ∀ x : 𝓞 L ⧸ fd.Q, frob x = x ^ q := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk fd.Q (fd.σ • a) = (Ideal.Quotient.mk fd.Q a) ^ q
    rw [← map_pow, Ideal.Quotient.eq]
    exact fd.hFrob a
  have hfrob_pow : ∀ (k : ℕ) (x : 𝓞 L ⧸ fd.Q), (frob ^ k) x = x ^ (q ^ k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', AlgEquiv.mul_apply, ih, hfrob_apply, ← pow_mul, ← pow_succ]
  have hord_ge : n ≤ orderOf frob := by
    have hfin_ord : IsOfFinOrder frob := isOfFinOrder_of_finite _
    set k := orderOf frob
    have hk_pos : 0 < k := hfin_ord.orderOf_pos
    have hq_gt : 1 < q := by
      have hcard : q = Fintype.card (𝓞 K ⧸ v.asIdeal) := Nat.card_eq_fintype_card
      rw [hcard]
      exact Fintype.one_lt_card
    have hqk_gt : 1 < q ^ k := one_lt_pow₀ hq_gt hk_pos.ne'
    let P : Polynomial (𝓞 L ⧸ fd.Q) := Polynomial.X ^ (q ^ k) - Polynomial.X
    have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hqk_gt
    have hP_deg : P.natDegree ≤ q ^ k := by
      calc (Polynomial.X ^ (q ^ k) - Polynomial.X : Polynomial (𝓞 L ⧸ fd.Q)).natDegree
          ≤ max (Polynomial.X ^ (q ^ k) : Polynomial (𝓞 L ⧸ fd.Q)).natDegree
              (Polynomial.X : Polynomial (𝓞 L ⧸ fd.Q)).natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ max (q ^ k) 1 := by simp
        _ = q ^ k := max_eq_left hqk_gt.le
    have hroots : ∀ x : 𝓞 L ⧸ fd.Q, x ∈ P.roots := by
      intro x
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← hfrob_pow k x, pow_orderOf_eq_one, AlgEquiv.one_apply, sub_self]
    have hcard_le : Fintype.card (𝓞 L ⧸ fd.Q) ≤ q ^ k := by
      calc Fintype.card (𝓞 L ⧸ fd.Q) = (Finset.univ : Finset (𝓞 L ⧸ fd.Q)).card := rfl
        _ ≤ P.roots.toFinset.card :=
            Finset.card_le_card (fun x _ => Multiset.mem_toFinset.mpr (hroots x))
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ q ^ k := hP_deg
    have hcard_eq : Fintype.card (𝓞 L ⧸ fd.Q) = q ^ n := by
      have := Module.card_eq_pow_finrank (K := 𝓞 K ⧸ v.asIdeal) (V := 𝓞 L ⧸ fd.Q)
      simpa [q, n, Nat.card_eq_fintype_card] using this
    rw [hcard_eq] at hcard_le
    exact (Nat.pow_le_pow_iff_right hq_gt).mp hcard_le
  have hcard_gal : Nat.card ((𝓞 L ⧸ fd.Q) ≃ₐ[𝓞 K ⧸ v.asIdeal] (𝓞 L ⧸ fd.Q)) = n :=
    IsGalois.card_aut_eq_finrank (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ fd.Q)
  have hzpow_top : Subgroup.zpowers frob = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    have hle : Nat.card (Subgroup.zpowers frob) ≤
        Nat.card ((𝓞 L ⧸ fd.Q) ≃ₐ[𝓞 K ⧸ v.asIdeal] (𝓞 L ⧸ fd.Q)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hge : Nat.card ((𝓞 L ⧸ fd.Q) ≃ₐ[𝓞 K ⧸ v.asIdeal] (𝓞 L ⧸ fd.Q)) ≤
        Nat.card (Subgroup.zpowers frob) := by
      rw [Nat.card_zpowers, hcard_gal]
      exact hord_ge
    exact le_antisymm hle hge
  intro d hd
  have hmem : ψ ⟨d, hd⟩ ∈ Subgroup.zpowers frob := by rw [hzpow_top]; trivial
  have hfin_ord : IsOfFinOrder frob := isOfFinOrder_of_finite _
  rw [Subgroup.mem_zpowers_iff] at hmem
  obtain ⟨m, hm⟩ := hmem
  let r := orderOf frob
  have hr_pos : 0 < r := hfin_ord.orderOf_pos
  let k : ℕ := (m % (r : ℤ)).toNat
  have hk_eq : frob ^ k = ψ ⟨d, hd⟩ := by
    rw [← hm]
    have hdiv : m = (r : ℤ) * (m / (r : ℤ)) + (k : ℤ) := by
      have hnn := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hr_pos.ne')
      have hke : (k : ℤ) = m % (r : ℤ) := Int.toNat_of_nonneg hnn
      rw [hke]
      exact (Int.mul_ediv_add_emod m r).symm
    conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, zpow_natCast,
      pow_orderOf_eq_one, one_zpow, one_mul]
  let g_stab : MulAction.stabilizer (L ≃ₐ[K] L) fd.Q := ⟨d, hd⟩ * (⟨fd.σ, fd.mem_stabilizer⟩ ^ k)⁻¹
  have hker : g_stab ∈ ψ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow]
    change ψ ⟨d, hd⟩ * (frob ^ k)⁻¹ = 1
    rw [hk_eq, mul_inv_cancel]
  rw [Ideal.Quotient.ker_stabilizerHom] at hker
  have hin : g_stab.1 ∈ fd.Q.inertia (L ≃ₐ[K] L) := hker
  refine ⟨k, g_stab.1, hin, ?_⟩
  change d = d * (fd.σ ^ k)⁻¹ * fd.σ ^ k
  group

end PermutationRepresentation

section CosetEulerProduct

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- An intermediate field `K'` of a number field extension `L / K` has `𝓞 K'` as the fixed
subring of `𝓞 L` under `K'.fixingSubgroup`. -/
lemma fixingSubgroup_smulCommClass (K' : IntermediateField K L) [NumberField K'] :
    SMulCommClass K'.fixingSubgroup (𝓞 K') (𝓞 L) where
  smul_comm σ a x := by
    apply Subtype.ext
    change σ.1 (algebraMap K' L a.1 * x.1) = algebraMap K' L a.1 * σ.1 x.1
    rw [map_mul]
    have hfix : σ.1 (algebraMap K' L a.1) = algebraMap K' L a.1 := σ.2 a.1
    rw [hfix]

lemma fixingSubgroup_isInvariant [IsGalois K L] (K' : IntermediateField K L) [NumberField K'] :
    Algebra.IsInvariant (𝓞 K') (𝓞 L) K'.fixingSubgroup where
  isInvariant x hx := by
    have hxK' : x.1 ∈ IntermediateField.fixedField K'.fixingSubgroup := by
      intro σ
      exact congrArg Subtype.val (hx σ)
    rw [IsGalois.fixedField_fixingSubgroup] at hxK'
    have ha_int : IsIntegral ℤ (⟨x.1, hxK'⟩ : K') :=
      isIntegral_algebraMap_iff (A := K') (B := L).mp x.2
    exact ⟨⟨⟨x.1, hxK'⟩, ha_int⟩, Subtype.ext rfl⟩

/-- The fiber of height-one primes of `𝓞 K'` lying over a height-one prime `v` of `𝓞 K` is finite. -/
lemma finite_heightOneSpectrum_under (K₁ K₂ : Type) [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] [Algebra K₁ K₂] (v : HeightOneSpectrum (𝓞 K₁)) :
    ((fun w : HeightOneSpectrum (𝓞 K₂) => w.under (𝓞 K₁)) ⁻¹' {v}).Finite := by
  have hfin : (v.asIdeal.primesOver (𝓞 K₂)).Finite := by
    have : v.asIdeal.IsMaximal := v.isMaximal
    have hsub : v.asIdeal.primesOver (𝓞 K₂) ⊆
        (UniqueFactorizationMonoid.normalizedFactors
          (Ideal.map (algebraMap (𝓞 K₁) (𝓞 K₂)) v.asIdeal)).toFinset := by
      intro P hP
      rw [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Ideal.mem_primesOver_iff_mem_normalizedFactors (𝓞 K₂) v.ne_bot).mp hP
    exact (Finset.finite_toSet _).subset hsub
  refine hfin.preimage (Set.injOn_of_injective HeightOneSpectrum.asIdeal_injective) |>.subset ?_
  intro w hw
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hw
  exact ⟨w.isPrime, ⟨by rw [← hw]; rfl⟩⟩

private lemma exists_pow_eq_zpow_of_isOfFinOrder {M : Type*} [Group M] {x : M}
    (hx : IsOfFinOrder x) (n : ℤ) : ∃ k : ℕ, x ^ n = x ^ k := by
  have hr_pos : 0 < orderOf x := hx.orderOf_pos
  have hnn := Int.emod_nonneg n (Int.natCast_ne_zero.mpr hr_pos.ne')
  refine ⟨(n % (orderOf x : ℤ)).toNat, ?_⟩
  have hke : (((n % (orderOf x : ℤ)).toNat : ℕ) : ℤ) = n % (orderOf x : ℤ) :=
    Int.toNat_of_nonneg hnn
  have hdiv : n = (orderOf x : ℤ) * (n / (orderOf x : ℤ)) +
      (((n % (orderOf x : ℤ)).toNat : ℕ) : ℤ) := by
    rw [hke]; exact (Int.mul_ediv_add_emod n (orderOf x)).symm
  conv_lhs => rw [hdiv]
  rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]

/-- **Artin Euler factor of a coset permutation representation**:
For any intermediate field `K'` of a finite Galois extension `L / K` of number fields,
the local Artin Euler factor of `ℂ[Gal(L/K) / Gal(L/K')]` at `v` evaluated at `N(v)^{-s}`
equals `∏_{w | v} (1 - N(w)^{-s})`. -/
theorem eulerPoly_permRep_cosets_eval [IsGalois K L]
    (K' : IntermediateField K L) [NumberField K']
    (v : HeightOneSpectrum (𝓞 K)) (fd : FrobData K L v) (s : ℂ) :
    eulerPoly (permRep (L ≃ₐ[K] L) ((L ≃ₐ[K] L) ⧸ K'.fixingSubgroup)) fd
      ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) =
      ∏ w ∈ (finite_heightOneSpectrum_under K K' v).toFinset,
        (1 - (Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) := by
  classical
  let G := L ≃ₐ[K] L
  let H : Subgroup G := K'.fixingSubgroup
  let X := G ⧸ H
  let I : Subgroup G := fd.Q.inertia G
  let D : Subgroup G := MulAction.stabilizer G fd.Q
  haveI : Fintype G := Fintype.ofFinite _
  haveI : Fintype X := Fintype.ofFinite _
  haveI : Algebra.IsInvariant (𝓞 K) (𝓞 L) G := galois_isInvariant_ringOfIntegers K L
  haveI : SMulCommClass H (𝓞 K') (𝓞 L) := fixingSubgroup_smulCommClass K'
  haveI : Algebra.IsInvariant (𝓞 K') (𝓞 L) H := fixingSubgroup_isInvariant K'
  obtain ⟨π, hπ_apply, heuler⟩ := eulerPoly_permRep (X := X) fd ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
  rw [heuler]
  let Y := MulAction.orbitRel.Quotient I X
  let Orb := MulAction.orbitRel.Quotient (Subgroup.zpowers π) Y
  -- Helper: given `g : G`, build the prime `w(g) : HeightOneSpectrum (𝓞 K')` under `g⁻¹ • fd.Q`
  have hg_prime : ∀ g : G, (g⁻¹ • fd.Q).IsPrime := fun g => by
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.IsPrime.comap _
  have hg_under_K : ∀ g : G, (g⁻¹ • fd.Q).under (𝓞 K) = v.asIdeal := by
    intro g
    ext a
    rw [Ideal.mem_comap, Ideal.pointwise_smul_eq_comap, Ideal.mem_comap]
    have hcomm : (MulSemiringAction.toRingAut G (𝓞 L) g⁻¹).symm (algebraMap (𝓞 K) (𝓞 L) a) =
        algebraMap (𝓞 K) (𝓞 L) a := by
      apply Subtype.ext
      change g (algebraMap K L a.1) = algebraMap K L a.1
      exact AlgEquiv.commutes g a.1
    rw [hcomm, ← Ideal.mem_comap, fd.hQover]
  let wOf (g : G) : HeightOneSpectrum (𝓞 K') :=
    { asIdeal := (g⁻¹ • fd.Q).under (𝓞 K')
      isPrime := by
        have := hg_prime g
        exact Ideal.IsPrime.under (𝓞 K') (g⁻¹ • fd.Q)
      ne_bot := by
        intro hbot
        apply v.ne_bot
        rw [← hg_under_K g, ← Ideal.under_under (B := 𝓞 K'), hbot]
        have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 K')) :=
          FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 K')
        ext a
        simp }
  have hwOf_under : ∀ g : G, (wOf g).under (𝓞 K) = v := by
    intro g
    apply HeightOneSpectrum.ext
    change ((g⁻¹ • fd.Q).under (𝓞 K')).under (𝓞 K) = v.asIdeal
    rw [Ideal.under_under, hg_under_K g]
  have hwOf_mul_H : ∀ (g : G) (h : H), wOf (g * h.1) = wOf g := by
    intro g h
    apply HeightOneSpectrum.ext
    ext a
    change algebraMap (𝓞 K') (𝓞 L) a ∈ (g * h.1)⁻¹ • fd.Q ↔ algebraMap (𝓞 K') (𝓞 L) a ∈ g⁻¹ • fd.Q
    rw [mul_inv_rev, mul_smul, Ideal.pointwise_smul_eq_comap, Ideal.mem_comap]
    have hfix : (MulSemiringAction.toRingAut G (𝓞 L) h.1⁻¹).symm (algebraMap (𝓞 K') (𝓞 L) a) =
        algebraMap (𝓞 K') (𝓞 L) a := by
      apply Subtype.ext
      change h.1 (algebraMap K' L a.1) = algebraMap K' L a.1
      exact h.2 a.1
    rw [hfix]
  have hwOf_D_mul : ∀ (d : D) (g : G), wOf (d.1 * g) = wOf g := by
    intro d g
    apply HeightOneSpectrum.ext
    change ((d.1 * g)⁻¹ • fd.Q).under (𝓞 K') = (g⁻¹ • fd.Q).under (𝓞 K')
    rw [mul_inv_rev, mul_smul]
    have hd_inv : d.1⁻¹ • fd.Q = fd.Q :=
      MulAction.mem_stabilizer_iff.mp (inv_mem d.2)
    rw [hd_inv]
  -- `wOf` descends from `G` to `X = G ⧸ H`, then to `Y = I \ X`, then to `Orb`
  let wX : X → HeightOneSpectrum (𝓞 K') :=
    Quotient.lift wOf (fun g₁ g₂ hrel => by
      have hh : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
      have : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      rw [this, hwOf_mul_H g₁ ⟨g₁⁻¹ * g₂, hh⟩])
  let wY : Y → HeightOneSpectrum (𝓞 K') :=
    Quotient.lift wX (fun x₁ x₂ hrel => by
      obtain ⟨⟨τ, hτ⟩, hτx⟩ := hrel
      change τ • x₂ = x₁ at hτx
      rw [← hτx]
      induction x₂ using Quotient.inductionOn' with
      | h g =>
        have hτD : τ ∈ D := Ideal.inertia_le_stabilizer fd.Q hτ
        exact hwOf_D_mul ⟨τ, hτD⟩ g)
  let wOrb : Orb → HeightOneSpectrum (𝓞 K') :=
    Quotient.lift wY (fun y₁ y₂ hrel => by
      obtain ⟨⟨γ, hγ⟩, hγy⟩ := hrel
      rw [Subgroup.mem_zpowers_iff] at hγ
      obtain ⟨n, rfl⟩ := hγ
      have hπ_pres : ∀ y : Y, wY (π y) = wY y := fun y =>
        Quotient.inductionOn' y fun x => Quotient.inductionOn' x fun g => by
          rw [hπ_apply]
          exact hwOf_D_mul ⟨fd.σ, fd.mem_stabilizer⟩ g
      have hπ_zpow : ∀ (k : ℤ) (y : Y), wY ((π ^ k) y) = wY y := by
        intro k
        induction k using Int.induction_on with
        | zero => intro y; simp
        | succ k ih =>
          intro y
          rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hπ_pres]
        | pred k ih =>
          intro y
          have hinv : ∀ z : Y, wY (π⁻¹ z) = wY z := fun z => by
            have := hπ_pres (π⁻¹ z)
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
            exact this.symm
          rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv]
      change (π ^ n) y₂ = y₁ at hγy
      rw [← hγy, hπ_zpow])
  -- Establish the bijection `wOrb : Orb → (finite_heightOneSpectrum_under K K' v).toFinset`
  have hwOrb_mem : ∀ O : Orb, wOrb O ∈ (finite_heightOneSpectrum_under K K' v).toFinset := by
    intro O
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
    refine Quotient.inductionOn' O fun y => Quotient.inductionOn' y fun x =>
      Quotient.inductionOn' x fun g => hwOf_under g
  have hπ_pow_mk : ∀ (k : ℕ) (x : X), (π ^ k) (Quotient.mk'' x : Y) = Quotient.mk'' ((fd.σ ^ k) • x) := by
    intro k
    induction k with
    | zero =>
      intro x
      change (1 : Equiv.Perm Y) (Quotient.mk'' x) = Quotient.mk'' ((1 : G) • x)
      rw [Equiv.Perm.one_apply, one_smul]
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hπ_apply, ← mul_smul, ← pow_succ']
  have hwOrb_inj : ∀ O₁ O₂ : Orb, wOrb O₁ = wOrb O₂ → O₁ = O₂ := by
    intro O₁ O₂ heq
    refine Quotient.inductionOn' O₁ (fun y₁ => Quotient.inductionOn' y₁ fun x₁ =>
      Quotient.inductionOn' x₁ fun g₁ =>
      Quotient.inductionOn' O₂ (fun y₂ => Quotient.inductionOn' y₂ fun x₂ =>
        Quotient.inductionOn' x₂ fun g₂ h => ?_)) heq
    have hunder : (g₁⁻¹ • fd.Q).under (𝓞 K') = (g₂⁻¹ • fd.Q).under (𝓞 K') :=
      congrArg HeightOneSpectrum.asIdeal h
    have : (g₁⁻¹ • fd.Q).IsPrime := hg_prime g₁
    have : (g₂⁻¹ • fd.Q).IsPrime := hg_prime g₂
    obtain ⟨⟨h, hh⟩, hsmul⟩ :=
      Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K') (𝓞 L) H (g₂⁻¹ • fd.Q) (g₁⁻¹ • fd.Q)
        hunder.symm
    change g₁⁻¹ • fd.Q = h • (g₂⁻¹ • fd.Q) at hsmul
    let d : G := g₁ * h * g₂⁻¹
    have hdD : d ∈ D := by
      rw [MulAction.mem_stabilizer_iff]
      change (g₁ * h * g₂⁻¹) • fd.Q = fd.Q
      rw [mul_smul, mul_smul]
      change g₁ • (h • (g₂⁻¹ • fd.Q)) = fd.Q
      rw [← hsmul, smul_inv_smul]
    obtain ⟨k, τ, hτI, hd_eq⟩ := frobenius_generates_stabilizer_mod_inertia fd d hdD
    have hx_eq : (QuotientGroup.mk g₁ : X) = (τ * fd.σ ^ k) • (QuotientGroup.mk g₂ : X) := by
      rw [← hd_eq]
      change (QuotientGroup.mk g₁ : X) = QuotientGroup.mk (g₁ * h * g₂⁻¹ * g₂)
      rw [inv_mul_cancel_right]
      symm
      rw [QuotientGroup.eq]
      have : (g₁ * h)⁻¹ * g₁ = h⁻¹ := by group
      rw [this]
      exact inv_mem hh
    have hy_eq : (Quotient.mk'' (QuotientGroup.mk g₁ : X) : Y) =
        (π ^ k) (Quotient.mk'' (QuotientGroup.mk g₂ : X) : Y) := by
      rw [hπ_pow_mk, hx_eq, mul_smul]
      exact Quotient.sound' ⟨⟨τ, hτI⟩, rfl⟩
    apply Quotient.sound'
    exact ⟨⟨π ^ k, Subgroup.pow_mem _ (Subgroup.mem_zpowers π) k⟩, hy_eq.symm⟩
  have hwOrb_surj : ∀ w ∈ (finite_heightOneSpectrum_under K K' v).toFinset,
      ∃ O : Orb, wOrb O = w := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hw
    have hbot : Ideal.under (𝓞 K') (⊥ : Ideal (𝓞 L)) ≤ w.asIdeal := by
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_bot] at ha
      have ha0 : a = 0 := FaithfulSMul.algebraMap_injective (𝓞 K') (𝓞 L) (by simpa using ha)
      rw [ha0]; exact w.asIdeal.zero_mem
    obtain ⟨Q', _, hQ'prime, hQ'over⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal ⊥ hbot
    have hQ'underK : Q'.under (𝓞 K) = fd.Q.under (𝓞 K) := by
      rw [← Ideal.under_under (B := 𝓞 K'), hQ'over, fd.under_eq]
      exact congrArg HeightOneSpectrum.asIdeal hw
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) G Q' fd.Q hQ'underK
    refine ⟨Quotient.mk'' (Quotient.mk'' (QuotientGroup.mk g : X) : Y), ?_⟩
    apply HeightOneSpectrum.ext
    change (g⁻¹ • fd.Q).under (𝓞 K') = w.asIdeal
    rw [hg, inv_smul_smul]
    exact hQ'over
  -- Apply `Finset.prod_bij` using `wOrb`
  refine Finset.prod_bij (fun O _ => wOrb O) (fun O _ => hwOrb_mem O)
    (fun O₁ _ O₂ _ h => hwOrb_inj O₁ O₂ h) (fun w hw => by
      obtain ⟨O, hO⟩ := hwOrb_surj w hw
      exact ⟨O, Finset.mem_univ _, hO⟩) (fun O _ => ?_)
  -- Match the exponent: `(absNorm v) ^ Nat.card {y // ⟦y⟧ = O} = absNorm (wOrb O)`
  have hpow_cpow : ∀ (a k : ℕ) (z : ℂ), ((a ^ k : ℕ) : ℂ) ^ z = ((a : ℂ) ^ z) ^ k := by
    intro a k z
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Nat.cast_mul, ← ih, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast]
      exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) z
  congr 1
  rw [← hpow_cpow]
  congr 2
  -- Pick a representative `g : G` for `O`
  refine Quotient.inductionOn' O (fun y => Quotient.inductionOn' y fun x =>
    Quotient.inductionOn' x fun g => ?_)
  let O₀ : Orb := Quotient.mk'' (Quotient.mk'' (QuotientGroup.mk g : X) : Y)
  let Q' : Ideal (𝓞 L) := g⁻¹ • fd.Q
  let w : HeightOneSpectrum (𝓞 K') := wOf g
  haveI : Q'.IsPrime := hg_prime g
  have hQ'ne : Q' ≠ ⊥ := by
    intro hbot
    apply fd.ne_bot
    have := congrArg (g • ·) hbot
    simpa [Q'] using this
  haveI : Q'.IsMaximal := (hg_prime g).isMaximal hQ'ne
  haveI : fd.Q.IsMaximal := fd.hQprime.isMaximal fd.ne_bot
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  haveI : w.asIdeal.IsMaximal := w.isMaximal
  haveI : fd.Q.LiesOver v.asIdeal := fd.liesOver
  haveI : Q'.LiesOver w.asIdeal := ⟨rfl⟩
  haveI : Q'.LiesOver v.asIdeal := ⟨(hg_under_K g).symm⟩
  haveI : w.asIdeal.LiesOver v.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal (hwOf_under g)).symm⟩
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  letI : Field (𝓞 K' ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  letI : Field (𝓞 L ⧸ fd.Q) := Ideal.Quotient.field fd.Q
  letI : Field (𝓞 L ⧸ Q') := Ideal.Quotient.field Q'
  haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  haveI : Finite (𝓞 K' ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  haveI : Finite (𝓞 L ⧸ fd.Q) := Ring.HasFiniteQuotients.finiteQuotient fd.ne_bot
  haveI : Finite (𝓞 L ⧸ Q') := Ring.HasFiniteQuotients.finiteQuotient hQ'ne
  letI : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  letI : Fintype (𝓞 K' ⧸ w.asIdeal) := Fintype.ofFinite _
  letI : Fintype (𝓞 L ⧸ fd.Q) := Fintype.ofFinite _
  letI : Fintype (𝓞 L ⧸ Q') := Fintype.ofFinite _
  -- Step 1: Compute `Nat.card {y : Y // ⟦y⟧ = O₀} = Module.finrank (𝓞 K ⧸ v.asIdeal) (𝓞 K' ⧸ w.asIdeal)`
  let ψ := Ideal.Quotient.stabilizerHom fd.Q v.asIdeal G
  let GalV := (𝓞 L ⧸ fd.Q) ≃ₐ[𝓞 K ⧸ v.asIdeal] (𝓞 L ⧸ fd.Q)
  let GalW := (𝓞 L ⧸ Q') ≃ₐ[𝓞 K' ⧸ w.asIdeal] (𝓞 L ⧸ Q')
  let fib := {y : Y // (Quotient.mk'' y : Orb) = O₀}
  let y₀ : Y := Quotient.mk'' (QuotientGroup.mk g : X)
  -- Define a surjective map `D → fib` via `d ↦ ⟦d • (g H)⟧`
  have hd_mem_fib : ∀ d : D, (Quotient.mk'' (Quotient.mk'' (d.1 • (QuotientGroup.mk g : X)) : Y) : Orb) = O₀ := by
    intro d
    obtain ⟨k, τ, hτI, hd_eq⟩ := frobenius_generates_stabilizer_mod_inertia fd d.1 d.2
    have hy : (Quotient.mk'' (d.1 • (QuotientGroup.mk g : X)) : Y) = (π ^ k) y₀ := by
      rw [hπ_pow_mk, hd_eq, mul_smul]
      exact Quotient.sound' ⟨⟨τ, hτI⟩, rfl⟩
    rw [hy]
    exact Quotient.sound' ⟨⟨π ^ k, Subgroup.pow_mem _ (Subgroup.mem_zpowers π) k⟩, rfl⟩
  let actD : D → fib := fun d => ⟨Quotient.mk'' (d.1 • (QuotientGroup.mk g : X)), hd_mem_fib d⟩
  have hactD_surj : Function.Surjective actD := by
    intro yfib
    rcases yfib with ⟨y', hy'⟩
    have hrel := Quotient.exact' hy'
    obtain ⟨⟨γ, hγ⟩, hγy⟩ := hrel
    rw [Subgroup.mem_zpowers_iff] at hγ
    obtain ⟨n, rfl⟩ := hγ
    obtain ⟨k, hnk⟩ := exists_pow_eq_zpow_of_isOfFinOrder (isOfFinOrder_of_finite π) n
    have hσk : fd.σ ^ k ∈ D := Subgroup.pow_mem D fd.mem_stabilizer k
    refine ⟨⟨fd.σ ^ k, hσk⟩, Subtype.ext ?_⟩
    change (Quotient.mk'' ((fd.σ ^ k) • (QuotientGroup.mk g : X)) : Y) = y'
    rw [← hπ_pow_mk, ← hnk]
    exact hγy
  -- `actD d₁ = actD d₂` iff `d₁⁻¹ * d₂ ∈ ker ψ * (D ∩ g H g⁻¹)` -> express via `ψ`!
  -- Define the subgroup `S : Subgroup GalV` = image under `ψ` of `{d : D | g⁻¹ * d.1 * g ∈ H}`
  let D_H : Subgroup D :=
    { carrier := {d : D | g⁻¹ * d.1 * g ∈ H}
      mul_mem' := fun {a b} ha hb => by
        change g⁻¹ * (a.1 * b.1) * g ∈ H
        have : g⁻¹ * (a.1 * b.1) * g = (g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g) := by group
        rw [this]; exact mul_mem ha hb
      one_mem' := by change g⁻¹ * 1 * g ∈ H; simp
      inv_mem' := fun {a} ha => by
        change g⁻¹ * a.1⁻¹ * g ∈ H
        have : g⁻¹ * a.1⁻¹ * g = (g⁻¹ * a.1 * g)⁻¹ := by group
        rw [this]; exact inv_mem ha }
  let S : Subgroup GalV := D_H.map ψ
  -- `actD` descends to a bijection `GalV ⧸ S ≃ fib`!
  have hψ_surj : Function.Surjective ψ := Ideal.Quotient.stabilizerHom_surjective G v.asIdeal fd.Q
  have hactD_eq_iff : ∀ d₁ d₂ : D, actD d₁ = actD d₂ ↔ ψ d₁⁻¹ * ψ d₂ ∈ S := by
    intro d₁ d₂
    constructor
    · intro h
      have hy : (Quotient.mk'' (d₁.1 • (QuotientGroup.mk g : X)) : Y) =
          Quotient.mk'' (d₂.1 • (QuotientGroup.mk g : X)) := congrArg Subtype.val h
      obtain ⟨⟨τ, hτI⟩, hτx⟩ := Quotient.exact' hy
      change τ • (d₂.1 • (QuotientGroup.mk g : X)) = d₁.1 • (QuotientGroup.mk g : X) at hτx
      rw [← mul_smul] at hτx
      change QuotientGroup.mk (τ * d₂.1 * g) = QuotientGroup.mk (d₁.1 * g) at hτx
      rw [QuotientGroup.eq] at hτx
      have hτD : τ ∈ D := Ideal.inertia_le_stabilizer fd.Q hτI
      let d₀ : D := d₁⁻¹ * ⟨τ, hτD⟩ * d₂
      have hd₀_mem : d₀ ∈ D_H := by
        change g⁻¹ * (d₁.1⁻¹ * τ * d₂.1) * g ∈ H
        have hinv : (τ * d₂.1 * g)⁻¹ * (d₁.1 * g) ∈ H := hτx
        have : g⁻¹ * (d₁.1⁻¹ * τ * d₂.1) * g = ((τ * d₂.1 * g)⁻¹ * (d₁.1 * g))⁻¹ := by group
        rw [this]; exact inv_mem hinv
      refine ⟨d₀, hd₀_mem, ?_⟩
      have hψτ : ψ ⟨τ, hτD⟩ = 1 := by
        rw [← MonoidHom.mem_ker, Ideal.Quotient.ker_stabilizerHom]
        exact hτI
      simp [d₀, map_mul, hψτ]
    · rintro ⟨d₀, hd₀_mem, hd₀_eq⟩
      apply Subtype.ext
      have hker : d₁ * d₀ * d₂⁻¹ ∈ ψ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hd₀_eq, map_inv]
        group
      rw [Ideal.Quotient.ker_stabilizerHom] at hker
      let τ : G := (d₁ * d₀ * d₂⁻¹).1
      have hτI : τ ∈ I := hker
      apply Quotient.sound'
      refine ⟨⟨τ, hτI⟩, ?_⟩
      change QuotientGroup.mk (d₁.1 * d₀.1 * d₂.1⁻¹ * (d₂.1 * g)) = QuotientGroup.mk (d₁.1 * g)
      rw [QuotientGroup.eq]
      have : (d₁.1 * d₀.1 * d₂.1⁻¹ * (d₂.1 * g))⁻¹ * (d₁.1 * g) = (g⁻¹ * d₀.1 * g)⁻¹ := by group
      rw [this]
      exact inv_mem hd₀_mem
  have hcard_fib : Nat.card fib * Nat.card S = Nat.card GalV := by
    let toFib : GalV ⧸ S → fib :=
      Quotient.lift (fun γ : GalV => actD (hψ_surj γ).choose) (fun γ₁ γ₂ hrel => by
        have hrel' : γ₁⁻¹ * γ₂ ∈ S := QuotientGroup.leftRel_apply.mp hrel
        rw [hactD_eq_iff, map_inv, (hψ_surj γ₁).choose_spec, (hψ_surj γ₂).choose_spec]
        exact hrel')
    have htoFib_bij : Function.Bijective toFib := by
      constructor
      · intro q₁ q₂ hq
        refine Quotient.inductionOn' q₁ (fun γ₁ => Quotient.inductionOn' q₂ fun γ₂ h => ?_) hq
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        have h' := (hactD_eq_iff _ _).mp h
        rwa [map_inv, (hψ_surj γ₁).choose_spec, (hψ_surj γ₂).choose_spec] at h'
      · intro y
        obtain ⟨d, rfl⟩ := hactD_surj y
        refine ⟨QuotientGroup.mk (ψ d), ?_⟩
        change actD (hψ_surj (ψ d)).choose = actD d
        rw [hactD_eq_iff, map_inv, (hψ_surj (ψ d)).choose_spec, inv_mul_cancel]
        exact one_mem S
    have h1 : Nat.card fib = Nat.card (GalV ⧸ S) := (Nat.card_congr (Equiv.ofBijective toFib htoFib_bij)).symm
    rw [h1]
    have hlag := Subgroup.card_mul_index S
    rw [mul_comm, Subgroup.index_eq_card] at hlag
    exact hlag
  haveI : IsScalarTower (𝓞 K ⧸ v.asIdeal) (𝓞 K' ⧸ w.asIdeal) (𝓞 L ⧸ Q') :=
    IsScalarTower.of_algebraMap_eq fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk Q' (algebraMap (𝓞 K) (𝓞 L) a) =
        Ideal.Quotient.mk Q' (algebraMap (𝓞 K') (𝓞 L) (algebraMap (𝓞 K) (𝓞 K') a))
      rw [← IsScalarTower.algebraMap_apply]
  -- Step 2: Compute `Nat.card S = Nat.card GalW` by conjugating with `g : (𝓞 L ⧸ Q') ≃ₐ[𝓞 K ⧸ v] (𝓞 L ⧸ fd.Q)`
  let gRing : 𝓞 L ≃ₐ[𝓞 K] 𝓞 L := MulSemiringAction.toAlgEquiv (𝓞 K) (𝓞 L) g
  have hmapQ' : Ideal.map gRing.toRingHom Q' = fd.Q := by
    change g • (g⁻¹ • fd.Q) = fd.Q
    rw [smul_inv_smul]
  let e_g : (𝓞 L ⧸ Q') ≃ₐ[𝓞 K ⧸ v.asIdeal] (𝓞 L ⧸ fd.Q) :=
    { toRingEquiv := Ideal.quotientEquiv Q' fd.Q gRing.toRingEquiv hmapQ'.symm
      commutes' := fun a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.Quotient.mk fd.Q (g • algebraMap (𝓞 K) (𝓞 L) a) =
          Ideal.Quotient.mk fd.Q (algebraMap (𝓞 K) (𝓞 L) a)
        congr 1
        apply Subtype.ext
        exact AlgEquiv.commutes g a.1 }
  have he_g_mk : ∀ x : 𝓞 L, e_g (Ideal.Quotient.mk Q' x) = Ideal.Quotient.mk fd.Q (g • x) :=
    fun _ => rfl
  have he_g_symm_mk : ∀ x : 𝓞 L, e_g.symm (Ideal.Quotient.mk fd.Q x) = Ideal.Quotient.mk Q' (g⁻¹ • x) := by
    intro x
    apply e_g.injective
    rw [AlgEquiv.apply_symm_apply, he_g_mk, smul_inv_smul]
  -- Define `conjMap : GalW → S` sending `γ ↦ e_g.symm.trans (γ.trans e_g)`
  let ψW := Ideal.Quotient.stabilizerHom Q' w.asIdeal H
  have hψW_surj : Function.Surjective ψW := Ideal.Quotient.stabilizerHom_surjective H w.asIdeal Q'
  let conjToGalV : GalW → GalV := fun γ =>
    { toRingEquiv := e_g.symm.toRingEquiv.trans (γ.toRingEquiv.trans e_g.toRingEquiv)
      commutes' := fun a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change e_g (γ (e_g.symm (algebraMap (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ fd.Q) (Ideal.Quotient.mk v.asIdeal a)))) = _
        have h1 : e_g.symm (algebraMap (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ fd.Q) (Ideal.Quotient.mk v.asIdeal a)) =
            algebraMap (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ Q') (Ideal.Quotient.mk v.asIdeal a) :=
          AlgEquiv.commutes e_g.symm _
        rw [h1]
        have h2 : algebraMap (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ Q') (Ideal.Quotient.mk v.asIdeal a) =
            algebraMap (𝓞 K' ⧸ w.asIdeal) (𝓞 L ⧸ Q')
              (algebraMap (𝓞 K ⧸ v.asIdeal) (𝓞 K' ⧸ w.asIdeal) (Ideal.Quotient.mk v.asIdeal a)) := by
          rw [← IsScalarTower.algebraMap_apply]
        rw [h2, AlgEquiv.commutes γ, ← h2, AlgEquiv.commutes e_g] }
  have hconj_mem_S : ∀ γ : GalW, conjToGalV γ ∈ S := by
    intro γ
    obtain ⟨⟨h, hhQ'⟩, hγ⟩ := hψW_surj γ
    let d : G := g * h.1 * g⁻¹
    have hdD : d ∈ D := by
      rw [MulAction.mem_stabilizer_iff]
      have hQ'fix : h.1 • Q' = Q' := MulAction.mem_stabilizer_iff.mp hhQ'
      change (g * h.1 * g⁻¹) • fd.Q = fd.Q
      rw [mul_smul, mul_smul]
      change g • (h.1 • Q') = fd.Q
      rw [hQ'fix, smul_inv_smul]
    have hdH : (⟨d, hdD⟩ : D) ∈ D_H := by
      change g⁻¹ * (g * h.1 * g⁻¹) * g ∈ H
      have : g⁻¹ * (g * h.1 * g⁻¹) * g = h.1 := by group
      rw [this]; exact h.2
    refine ⟨⟨d, hdD⟩, hdH, ?_⟩
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk fd.Q (d • a) = e_g (γ (e_g.symm (Ideal.Quotient.mk fd.Q a)))
    rw [he_g_symm_mk, ← hγ, Ideal.Quotient.stabilizerHom_apply, he_g_mk]
    change Ideal.Quotient.mk fd.Q ((g * h.1 * g⁻¹) • a) = Ideal.Quotient.mk fd.Q (g • (h.1 • (g⁻¹ • a)))
    rw [mul_smul, mul_smul]
  have hconj_bij : Function.Bijective (fun γ : GalW => (⟨conjToGalV γ, hconj_mem_S γ⟩ : S)) := by
    constructor
    · intro γ₁ γ₂ h
      have heq : conjToGalV γ₁ = conjToGalV γ₂ := congrArg Subtype.val h
      ext x
      have hx := AlgEquiv.congr_fun heq (e_g x)
      change e_g (γ₁ (e_g.symm (e_g x))) = e_g (γ₂ (e_g.symm (e_g x))) at hx
      rw [AlgEquiv.symm_apply_apply] at hx
      exact e_g.injective hx
    · rintro ⟨α, ⟨d, hdH, rfl⟩⟩
      let h : H := ⟨g⁻¹ * d.1 * g, hdH⟩
      have hhQ' : h ∈ MulAction.stabilizer H Q' := by
        rw [MulAction.mem_stabilizer_iff]
        have hdQ : d.1 • fd.Q = fd.Q := MulAction.mem_stabilizer_iff.mp d.2
        change (g⁻¹ * d.1 * g) • (g⁻¹ • fd.Q) = g⁻¹ • fd.Q
        rw [mul_smul, mul_smul, smul_inv_smul, hdQ]
      refine ⟨ψW ⟨h, hhQ'⟩, Subtype.ext ?_⟩
      ext x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change e_g (ψW ⟨h, hhQ'⟩ (e_g.symm (Ideal.Quotient.mk fd.Q a))) = Ideal.Quotient.mk fd.Q (d.1 • a)
      rw [he_g_symm_mk, Ideal.Quotient.stabilizerHom_apply, he_g_mk]
      change Ideal.Quotient.mk fd.Q (g • ((g⁻¹ * d.1 * g) • (g⁻¹ • a))) = Ideal.Quotient.mk fd.Q (d.1 • a)
      rw [mul_smul, mul_smul, smul_inv_smul, smul_inv_smul]
  have hcard_S : Nat.card S = Nat.card GalW :=
    (Nat.card_congr (Equiv.ofBijective _ hconj_bij)).symm
  -- Step 3: Tower law of finite field dimensions gives `Nat.card fib = finrank (𝓞 K ⧸ v) (𝓞 K' ⧸ w)`
  have hgalV_card : Nat.card GalV = Module.finrank (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ fd.Q) :=
    IsGalois.card_aut_eq_finrank (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ fd.Q)
  have hgalW_card : Nat.card GalW = Module.finrank (𝓞 K' ⧸ w.asIdeal) (𝓞 L ⧸ Q') :=
    IsGalois.card_aut_eq_finrank (𝓞 K' ⧸ w.asIdeal) (𝓞 L ⧸ Q')
  have hfin_eq : Module.finrank (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ fd.Q) =
      Module.finrank (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ Q') :=
    LinearEquiv.finrank_eq e_g.symm.toLinearEquiv
  have htower : Module.finrank (𝓞 K ⧸ v.asIdeal) (𝓞 K' ⧸ w.asIdeal) *
      Module.finrank (𝓞 K' ⧸ w.asIdeal) (𝓞 L ⧸ Q') =
      Module.finrank (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ Q') :=
    Module.finrank_mul_finrank (𝓞 K ⧸ v.asIdeal) (𝓞 K' ⧸ w.asIdeal) (𝓞 L ⧸ Q')
  have hfib_eq_fin : Nat.card fib = Module.finrank (𝓞 K ⧸ v.asIdeal) (𝓞 K' ⧸ w.asIdeal) := by
    have hmul : Nat.card fib * Module.finrank (𝓞 K' ⧸ w.asIdeal) (𝓞 L ⧸ Q') =
        Module.finrank (𝓞 K ⧸ v.asIdeal) (𝓞 K' ⧸ w.asIdeal) *
          Module.finrank (𝓞 K' ⧸ w.asIdeal) (𝓞 L ⧸ Q') := by
      calc Nat.card fib * Module.finrank (𝓞 K' ⧸ w.asIdeal) (𝓞 L ⧸ Q')
          = Nat.card fib * Nat.card S := by rw [hcard_S, hgalW_card]
        _ = Nat.card GalV := hcard_fib
        _ = Module.finrank (𝓞 K ⧸ v.asIdeal) (𝓞 L ⧸ Q') := hgalV_card.trans hfin_eq
        _ = Module.finrank (𝓞 K ⧸ v.asIdeal) (𝓞 K' ⧸ w.asIdeal) *
              Module.finrank (𝓞 K' ⧸ w.asIdeal) (𝓞 L ⧸ Q') := htower.symm
    exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos hmul
  -- Step 4: `absNorm v ^ finrank (𝓞 K ⧸ v) (𝓞 K' ⧸ w) = absNorm w`
  have habs_v : Ideal.absNorm v.asIdeal = Fintype.card (𝓞 K ⧸ v.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]
    change Nat.card (𝓞 K ⧸ v.asIdeal) = Fintype.card (𝓞 K ⧸ v.asIdeal)
    exact Nat.card_eq_fintype_card
  have habs_w : Ideal.absNorm w.asIdeal = Fintype.card (𝓞 K' ⧸ w.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]
    change Nat.card (𝓞 K' ⧸ w.asIdeal) = Fintype.card (𝓞 K' ⧸ w.asIdeal)
    exact Nat.card_eq_fintype_card
  change Ideal.absNorm v.asIdeal ^ Nat.card fib = Ideal.absNorm w.asIdeal
  rw [hfib_eq_fin, habs_v, habs_w,
    Module.card_eq_pow_finrank (K := 𝓞 K ⧸ v.asIdeal) (V := 𝓞 K' ⧸ w.asIdeal)]

/-- **Dedekind zeta as Artin L-function of the coset permutation representation**:
For any intermediate field `K'` of a finite Galois extension `L / K` of number fields,
the Artin Euler product of `ℂ[Gal(L/K) / Gal(L/K')]` converges to `dedekindZeta K' s` for `1 < s.re`. -/
theorem hasProd_eulerPoly_permRep_cosets [IsGalois K L]
    (K' : IntermediateField K L) [NumberField K']
    (fd : ∀ v : HeightOneSpectrum (𝓞 K), FrobData K L v)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
      (eulerPoly (permRep (L ≃ₐ[K] L) ((L ≃ₐ[K] L) ⧸ K'.fixingSubgroup)) (fd v)
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (NumberField.dedekindZeta K' s) := by
  have hEP := dedekindZeta_eulerProduct_hasProd K' hs
  have hfib := hasProd_prod_fiberwise hEP
    (fun w : HeightOneSpectrum (𝓞 K') => w.under (𝓞 K))
    (finite_heightOneSpectrum_under K K')
  convert hfib using 1
  ext v
  rw [eulerPoly_permRep_cosets_eval K' v (fd v) s, Finset.prod_inv_distrib]

end CosetEulerProduct

end Reductions.Analytic

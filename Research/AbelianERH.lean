import Mathlib
import Research.StageBBridges
import Reductions.Analytic.ArtinFrobenius

/-!
# Unconditional `DirichletGRH` / `DirichletLZerosOnLine` ⇒ `ExtendedRiemannHypothesis` for Abelian Number Fields

This module closes GitHub Issue #1 by proving unconditionally (with no local Euler-factor
hypothesis) that `DirichletGRH` and `DirichletLZerosOnLine` (from `Research/StageBBridges.lean`)
imply `ERHFor F` (i.e. `ExtendedRiemannHypothesis` for `F`) for:

1. Every cyclotomic field `CyclotomicField n ℚ` and any `IsCyclotomicExtension {n} ℚ F`;
2. Every subfield of a cyclotomic field (any number field `F` admitting a ring homomorphism
   `ι : F →+* CyclotomicField n ℚ`);
3. Every quadratic number field (`Module.finrank ℚ F = 2`).

## Proof outline

* **Artin–Dedekind Euler product:** By `Reductions.Analytic.hasProd_eulerPoly_permRep_cosets`,
  for any intermediate field `K'` of the finite Galois extension `L / ℚ` where
  `L = CyclotomicField n ℚ` and `G = Gal(L / ℚ) ≃* (ZMod n)ˣ`, `dedekindZeta K' s` has an
  Euler product whose local factor at `v : HeightOneSpectrum (𝓞 ℚ)` is
  `(eulerPoly (permRep G (G ⧸ K'.fixingSubgroup)) (fd v) (N(v) ^ (-s)))⁻¹`.
* **Abelian character decomposition:** Since `G` is finite abelian, `permRep G (G ⧸ H)` is
  equivariantly isomorphic to the diagonal representation `piCharRep n Y` on the dual subgroup
  `Y = (IsCyclotomicExtension.Rat.subgroupGalEquivSubgroupChar n L ℂ H).ofDual`, decomposing
  `eulerPoly` into a product of 1-dimensional factors over `χ ∈ Y`.
* **Cyclotomic Frobenius and inertia law:** At a rational prime `p`, writing `n = p ^ a * m`
  with `p.Coprime m`, root-of-unity separation modulo `Q` and `𝓞 L = ℤ[ζ_n]` yield
  `ZMod.unitsMap (m ∣ n) (galEquivZMod n L fd.σ) = p` and
  `τ ∈ fd.Q.inertia G ↔ ZMod.unitsMap (m ∣ n) (galEquivZMod n L τ) = 1`.
  Consequently, for every `χ : DirichletCharacter ℂ n`, the 1-dimensional Artin Euler factor
  matches `1 - χ.primitiveCharacter p * p ^ (-s)` at *every* prime `p` (both unramified and
  ramified).
* **Quadratic fields:** Every nonzero integer `d` has a square root in
  `CyclotomicField (8 * d.natAbs) ℚ` (via `ζ₈`, quadratic Gauss sums `gaussSum_sq` for odd
  primes, and multiplicativity), yielding an explicit embedding `F →+* CyclotomicField n ℚ`
  for every quadratic number field `F`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Research.AbelianERH

open NumberField IsDedekindDomain ArtinHolomorphy ArtinHolomorphy.ArtinLSeries
open Reductions.Analytic Research.StageB
open scoped BigOperators Pointwise Polynomial IntermediateField

-- Ensure typeclass search resolves `IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ)`
-- consistently with `DivisionRing.toRatAlgebra`.
local instance (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

/-! ## Section 1: Bijection between `Nat.Primes` and `HeightOneSpectrum (𝓞 ℚ)` -/

section RatPrimes

private lemma map_asIdeal_rat_eq_span_absNorm (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom =
      Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)} := by
  let e := Rat.ringOfIntegersEquiv
  obtain ⟨z, hz⟩ := Submodule.IsPrincipal.principal (v.asIdeal.map e.toRingHom)
  have hspan_z : v.asIdeal.map e.toRingHom = Ideal.span {z} := by
    simpa [Submodule.span_singleton_eq_range] using hz
  have hcard_eq : Ideal.absNorm v.asIdeal = z.natAbs := by
    have h1 : Ideal.absNorm v.asIdeal = Nat.card (𝓞 ℚ ⧸ v.asIdeal) := Ideal.absNorm_apply v.asIdeal
    have h2 : (𝓞 ℚ ⧸ v.asIdeal) ≃+* (ℤ ⧸ v.asIdeal.map e.toRingHom) :=
      Ideal.quotientEquiv v.asIdeal (v.asIdeal.map e.toRingHom) e rfl
    have h3 : (ℤ ⧸ Ideal.span {z}) ≃+* ZMod z.natAbs := Int.quotientSpanEquivZMod z
    rw [h1, Nat.card_congr h2.toEquiv, hspan_z, Nat.card_congr h3.toEquiv, Nat.card_zmod]
  rw [hspan_z, hcard_eq]
  exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs z)

private lemma absNorm_heightOneSpectrum_rat_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.Prime (Ideal.absNorm v.asIdeal) := by
  let e := Rat.ringOfIntegersEquiv
  let I : Ideal ℤ := v.asIdeal.map e.toRingHom
  have hIprime : I.IsPrime := Ideal.map_isPrime_of_equiv e
  have hIne : I ≠ ⊥ := by
    intro hbot
    apply v.ne_bot
    have := congrArg (Ideal.map e.symm.toRingHom) hbot
    simpa [I, Ideal.map_map] using this
  have hspan : I = Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)} :=
    map_asIdeal_rat_eq_span_absNorm v
  have hne0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    intro h0
    apply hIne
    rw [hspan, h0, Ideal.span_singleton_zero]
  have hz_prime : Prime ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) := by
    rw [← Ideal.span_singleton_prime hne0, ← hspan]
    exact hIprime
  simpa using Int.prime_iff_natAbs_prime.mp hz_prime

/-- Explicit bijection between `Nat.Primes` and `HeightOneSpectrum (𝓞 ℚ)`. -/
noncomputable def ratPrimesEquiv : Nat.Primes ≃ HeightOneSpectrum (𝓞 ℚ) where
  toFun p :=
    { asIdeal := Ideal.map (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) (Ideal.span {(p.1 : ℤ)})
      isPrime := by
        have hpZ : Prime (p.1 : ℤ) := Nat.prime_iff_prime_int.mp p.2
        have : (Ideal.span {(p.1 : ℤ)} : Ideal ℤ).IsPrime :=
          (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr p.2.ne_zero)).mpr hpZ
        exact Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv.symm
      ne_bot := by
        intro hbot
        have h1 : Ideal.span {(p.1 : ℤ)} = (⊥ : Ideal ℤ) := by
          have := congrArg (Ideal.map Rat.ringOfIntegersEquiv.toRingHom) hbot
          simpa [Ideal.map_map] using this
        have hmem : (p.1 : ℤ) ∈ (⊥ : Ideal ℤ) := h1 ▸ Ideal.subset_span (Set.mem_singleton _)
        exact p.2.ne_zero (Int.natCast_eq_zero.mp (Ideal.mem_bot.mp hmem)) }
  invFun v := ⟨Ideal.absNorm v.asIdeal, absNorm_heightOneSpectrum_rat_prime v⟩
  left_inv p := by
    apply Subtype.ext
    dsimp only
    let eZ : ℤ ≃+* 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm
    let I : Ideal (𝓞 ℚ) := Ideal.map (eZ : ℤ →+* 𝓞 ℚ) (Ideal.span {(p.1 : ℤ)})
    have hq : (ℤ ⧸ Ideal.span {(p.1 : ℤ)}) ≃+* (𝓞 ℚ ⧸ I) :=
      Ideal.quotientEquiv (Ideal.span {(p.1 : ℤ)}) I eZ rfl
    rw [Ideal.absNorm_apply, Submodule.cardQuot, AddSubgroup.index_eq_card]
    change Nat.card (𝓞 ℚ ⧸ I) = p.1
    rw [← Nat.card_congr hq.toEquiv,
      Nat.card_congr (Int.quotientSpanEquivZMod (p.1 : ℤ)).toEquiv, Nat.card_zmod]
    simp
  right_inv v := by
    apply HeightOneSpectrum.ext
    dsimp only
    rw [← map_asIdeal_rat_eq_span_absNorm v, Ideal.map_map]
    have hid : (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ).comp Rat.ringOfIntegersEquiv.toRingHom =
        RingHom.id (𝓞 ℚ) := by
      ext x; simp
    rw [hid, Ideal.map_id]

@[simp]
lemma absNorm_ratPrimesEquiv (p : Nat.Primes) :
    Ideal.absNorm (ratPrimesEquiv p).asIdeal = p.1 :=
  congrArg Subtype.val (ratPrimesEquiv.left_inv p)

lemma natCast_absNorm_mem_asIdeal (v : HeightOneSpectrum (𝓞 ℚ)) :
    ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
  have h := map_asIdeal_rat_eq_span_absNorm v
  have hmem : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∈ v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom := by
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨x, hx, hxe⟩ :=
    (Ideal.mem_map_iff_of_surjective Rat.ringOfIntegersEquiv.toRingHom
      Rat.ringOfIntegersEquiv.surjective).mp hmem
  have hpre : Rat.ringOfIntegersEquiv.symm ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∈ v.asIdeal := by
    have : x = Rat.ringOfIntegersEquiv.symm ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) := by
      rw [← hxe]
      exact (Rat.ringOfIntegersEquiv.symm_apply_apply x).symm
    rwa [← this]
  simpa using hpre

end RatPrimes

/-! ## Section 2: Abelian character decomposition of `permRep G (G ⧸ H)` -/

section AbelianDecomposition

/-- Diagonal representation of `Gal(CyclotomicField n ℚ / ℚ)` on functions `Y → ℂ`,
where `Y` is a subgroup of `DirichletCharacter ℂ n`. -/
noncomputable def piCharRep (n : ℕ) [NeZero n] (Y : Subgroup (DirichletCharacter ℂ n)) :
    Representation ℂ (CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ) (Y → ℂ) where
  toFun g :=
    { toFun := fun c χ =>
        χ.1 (IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ) g) * c χ
      map_add' := fun _ _ => by funext χ; simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => by
        funext χ
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_one' := by
    apply LinearMap.ext; intro c; funext χ
    simp
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro c; funext χ
    change χ.1 (IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ) (g₁ * g₂)) * c χ =
      χ.1 (IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ) g₁) *
        (χ.1 (IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ) g₂) * c χ)
    simp only [map_mul, Units.val_mul]
    ring

/-- For any subgroup `H ≤ Gal(CyclotomicField n ℚ / ℚ)`, the permutation representation
`permRep G (G ⧸ H)` is equivariantly isomorphic to `piCharRep n Y` on the dual subgroup
`Y` of Dirichlet characters trivial on `H`. -/
lemma exists_equiv_piCharRep_permRep (n : ℕ) [NeZero n]
    (H : Subgroup (CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ)) :
    ∃ e : ((IsCyclotomicExtension.Rat.subgroupGalEquivSubgroupChar n (CyclotomicField n ℚ) ℂ H).ofDual → ℂ) ≃ₗ[ℂ]
        ((CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ) ⧸ H → ℂ),
      ∀ g c,
        e (piCharRep n
            (IsCyclotomicExtension.Rat.subgroupGalEquivSubgroupChar n (CyclotomicField n ℚ) ℂ H).ofDual g c) =
          permRep (CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ)
            ((CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ) ⧸ H) g (e c) := by
  classical
  let L := CyclotomicField n ℚ
  let G := L ≃ₐ[ℚ] L
  let eG : G ≃* (ZMod n)ˣ := IsCyclotomicExtension.Rat.galEquivZMod n L
  let Y : Subgroup (DirichletCharacter ℂ n) :=
    (IsCyclotomicExtension.Rat.subgroupGalEquivSubgroupChar n L ℂ H).ofDual
  have : IsMulCommutative G := IsCyclotomicExtension.isMulCommutative {n} ℚ L
  have : H.Normal := ⟨fun h hh g => by
    have : g * h * g⁻¹ = h := eG.injective (by
      rw [map_mul, map_mul, map_inv, mul_comm (eG g) (eG h), mul_assoc, mul_inv_cancel, mul_one])
    rwa [this]⟩
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let : Fintype Y := Fintype.ofFinite Y
  have : Nonempty Y := ⟨1⟩
  let f₀ : Y → (G →* ℂ) := fun χ =>
    { toFun := fun g => ((χ.1.toUnitHom (eG g))⁻¹ : ℂˣ)
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        simp only [map_mul, mul_inv, Units.val_mul] }
  have hf₀_ker : ∀ (χ : Y) (h : G), h ∈ H → f₀ χ h = 1 := by
    intro χ h hh
    have h1 : χ.1 (eG h) = 1 :=
      (IsCyclotomicExtension.Rat.mem_subgroupGalEquivSubgroupChar_iff n L ℂ χ.1 H).mp χ.2 h hh
    have hu : χ.1.toUnitHom (eG h) = 1 := by
      apply Units.ext
      simpa using h1
    simp only [f₀, MonoidHom.coe_mk, OneHom.coe_mk, hu, inv_one, Units.val_one]
  let φHom : Y → ((G ⧸ H) →* ℂ) := fun χ => QuotientGroup.lift H (f₀ χ) (hf₀_ker χ)
  have hφ_inj : Function.Injective φHom := by
    intro χ₁ χ₂ hEq
    apply Subtype.ext
    rw [← DirichletCharacter.toUnitHom_inj]
    ext u
    obtain ⟨g, rfl⟩ := eG.surjective u
    have hg : φHom χ₁ (QuotientGroup.mk g) = φHom χ₂ (QuotientGroup.mk g) :=
      congrFun (congrArg DFunLike.coe hEq) (QuotientGroup.mk g)
    simp only [φHom, f₀] at hg
    have hu : (χ₁.1.toUnitHom (eG g))⁻¹ = (χ₂.1.toUnitHom (eG g))⁻¹ := Units.ext hg
    exact congrArg Units.val (inv_injective hu)
  have hli : LinearIndependent ℂ (fun χ : Y => (φHom χ : (G ⧸ H) → ℂ)) :=
    (linearIndependent_monoidHom (G ⧸ H) ℂ).comp φHom hφ_inj
  have hcard : Fintype.card Y = Module.finrank ℂ ((G ⧸ H) → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact IsCyclotomicExtension.Rat.card_subgroupGalEquivSubgroupChar n L ℂ H
  let b : Module.Basis Y ℂ ((G ⧸ H) → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb_apply : ∀ (χ : Y) (x : G ⧸ H), b χ x = φHom χ x := fun χ x => by
    have : b χ = (φHom χ : (G ⧸ H) → ℂ) :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) χ
    exact congrFun this x
  have hb_eigen : ∀ (g : G) (χ : Y),
      permRep G (G ⧸ H) g (b χ) = χ.1 (eG g) • b χ := by
    intro g χ
    funext x
    refine QuotientGroup.induction_on x fun a => ?_
    change b χ (QuotientGroup.mk (g⁻¹ * a)) = χ.1 (eG g) * b χ (QuotientGroup.mk a)
    rw [hb_apply, hb_apply]
    change ((χ.1.toUnitHom (eG (g⁻¹ * a)))⁻¹ : ℂˣ) =
      χ.1 (eG g) * ((χ.1.toUnitHom (eG a))⁻¹ : ℂˣ)
    rw [map_mul, map_inv, map_mul, map_inv, mul_inv_rev, inv_inv, Units.val_mul]
    have hval : ((χ.1.toUnitHom (eG g) : ℂˣ) : ℂ) = χ.1 (eG g) := by simp
    rw [hval, mul_comm]
  refine ⟨b.equivFun.symm, fun g c => ?_⟩
  rw [b.equivFun_symm_apply, b.equivFun_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [map_smul, hb_eigen g χ, smul_smul]
  change (χ.1 (eG g) * c χ) • b χ = (c χ * χ.1 (eG g)) • b χ
  rw [mul_comm]

private lemma det_diagEnd {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    LinearMap.det
      ({ toFun := fun (f : ι → ℂ) i => d i * f i
         map_add' := fun _ _ => by funext i; simp only [Pi.add_apply]; ring
         map_smul' := fun _ _ => by
           funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
        Module.End ℂ (ι → ℂ)) = ∏ i, d i := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ ι)]
  have hmat : LinearMap.toMatrix (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι)
      ({ toFun := fun (f : ι → ℂ) i => d i * f i
         map_add' := fun _ _ => by funext i; simp only [Pi.add_apply]; ring
         map_smul' := fun _ _ => by
           funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
        Module.End ℂ (ι → ℂ)) = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
    simp [Matrix.diagonal, Pi.single_apply]
  rw [hmat, Matrix.det_diagonal]

open scoped Classical in
/-- Explicit product formula for `eulerPoly (piCharRep n Y) fd z`. -/
lemma eulerPoly_piCharRep (n : ℕ) [NeZero n] (Y : Subgroup (DirichletCharacter ℂ n))
    [Fintype Y]
    {v : HeightOneSpectrum (𝓞 ℚ)} (fd : FrobData ℚ (CyclotomicField n ℚ) v) (z : ℂ) :
    eulerPoly (piCharRep n Y) fd z =
      ∏ χ : Y,
        if (∀ τ ∈ fd.Q.inertia (CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ),
            χ.1 (IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ) τ) = 1)
        then (1 - χ.1 (IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ) fd.σ) * z)
        else 1 := by
  let L := CyclotomicField n ℚ
  let G := L ≃ₐ[ℚ] L
  let eG : G ≃* (ZMod n)ˣ := IsCyclotomicExtension.Rat.galEquivZMod n L
  let I : Subgroup G := fd.Q.inertia G
  let P : Y → Prop := fun χ => ∀ τ ∈ I, χ.1 (eG τ) = 1
  let S := {χ : Y // P χ}
  have hinv_zero : ∀ (c : inertiaInvariants (piCharRep n Y) fd.Q) (χ : Y), ¬ P χ → c.1 χ = 0 := by
    intro c χ h
    dsimp only [P] at h
    push Not at h
    obtain ⟨τ, hτ, hne⟩ := h
    have hc := congrFun (c.2 ⟨τ, hτ⟩) χ
    change χ.1 (eG τ) * c.1 χ = c.1 χ at hc
    have hzero : (χ.1 (eG τ) - 1) * c.1 χ = 0 := by
      rw [sub_mul, one_mul, hc, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
  let e : (S → ℂ) ≃ₗ[ℂ] inertiaInvariants (piCharRep n Y) fd.Q :=
    { toFun := fun f =>
        ⟨fun χ => if h : P χ then f ⟨χ, h⟩ else 0, fun ⟨τ, hτ⟩ => by
          funext χ
          change χ.1 (eG τ) * (if h : P χ then f ⟨χ, h⟩ else 0) =
            (if h : P χ then f ⟨χ, h⟩ else 0)
          split_ifs with h
          · rw [h τ hτ, one_mul]
          · rw [mul_zero]⟩
      invFun := fun c χ => c.1 χ.1
      left_inv := fun f => by
        funext ⟨χ, hχ⟩
        change (if h : P χ then f ⟨χ, h⟩ else 0) = f ⟨χ, hχ⟩
        exact dite_eq_left hχ
      right_inv := fun c => by
        apply Subtype.ext
        funext χ
        change (if h : P χ then c.1 χ else 0) = c.1 χ
        split_ifs with h
        · rfl
        · exact (hinv_zero c χ h).symm
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext
        funext χ
        change (if h : P χ then f₁ ⟨χ, h⟩ + f₂ ⟨χ, h⟩ else 0) =
          (if h : P χ then f₁ ⟨χ, h⟩ else 0) + (if h : P χ then f₂ ⟨χ, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun a f => by
        apply Subtype.ext
        funext χ
        change (if h : P χ then a * f ⟨χ, h⟩ else 0) = a * (if h : P χ then f ⟨χ, h⟩ else 0)
        split_ifs <;> simp }
  let d : S → ℂ := fun χ => 1 - χ.1.1 (eG fd.σ) * z
  let D : Module.End ℂ (S → ℂ) :=
    { toFun := fun f χ => d χ * f χ
      map_add' := fun _ _ => by funext χ; simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ => by
        funext χ
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hconj : (1 - z • frobEnd (piCharRep n Y) fd) =
      e.toLinearMap ∘ₗ D ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext; intro c; apply Subtype.ext; funext χ
    change c.1 χ - z * (χ.1 (eG fd.σ) * c.1 χ) =
      if h : P χ then d ⟨χ, h⟩ * c.1 χ else 0
    split_ifs with h
    · dsimp only [d]; ring
    · rw [hinv_zero c χ h]; ring
  have hdet_eq : eulerPoly (piCharRep n Y) fd z = ∏ χ : S, d χ := by
    unfold eulerPoly
    rw [hconj, LinearMap.det_conj]
    exact det_diagEnd d
  rw [hdet_eq]
  have hsplit := Fintype.prod_subtype_mul_prod_subtype (p := P)
    (fun χ : Y => if P χ then (1 - χ.1 (eG fd.σ) * z) else 1)
  rw [← hsplit]
  have htrue : (∏ χ : S, if P χ.1 then (1 - χ.1.1 (eG fd.σ) * z) else 1) = ∏ χ : S, d χ := by
    refine Finset.prod_congr rfl fun χ _ => ?_
    exact ite_eq_left χ.2
  have hfalse : (∏ χ : {χ : Y // ¬ P χ}, if P χ.1 then (1 - χ.1.1 (eG fd.σ) * z) else 1) = 1 := by
    refine Finset.prod_eq_one fun χ _ => ?_
    exact ite_eq_right χ.2
  rw [htrue, hfalse, mul_one]

end AbelianDecomposition

/-! ## Section 3: Cyclotomic Frobenius and inertia law at every prime `p` -/

section CyclotomicFrobeniusLaw

private lemma isPrimitiveRoot_pow_eq_pow_iff_modEq {M : Type*} [CommMonoid M] {ζ : M} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (a b : ℕ) :
    ζ ^ a = ζ ^ b ↔ a ≡ b [MOD m] := by
  have hmod : ∀ k : ℕ, ζ ^ k = ζ ^ (k % m) := fun k => by
    conv_lhs => rw [← Nat.div_add_mod k m]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  constructor
  · intro h
    rw [hmod a, hmod b] at h
    exact hζ.pow_inj (Nat.mod_lt a hm) (Nat.mod_lt b hm) h
  · intro h
    rw [hmod a, hmod b, h]

private lemma isUnit_of_pow_eq_one' {M : Type*} [CommMonoid M] {x : M} {m : ℕ}
    (hpow : x ^ m = 1) (hm : m ≠ 0) : IsUnit x :=
  isUnit_iff_exists_inv.mpr ⟨x ^ (m - 1), by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm), hpow]⟩

/-- Root-of-unity separation modulo `fd.Q`: if `ξ ^ m = 1` in `𝓞 L`, `p.Coprime m`,
and `ξ - 1 ∈ fd.Q`, then `ξ = 1`. -/
private lemma root_of_unity_eq_one_of_sub_mem {n m : ℕ} [NeZero n]
    {v : HeightOneSpectrum (𝓞 ℚ)} (fd : FrobData ℚ (CyclotomicField n ℚ) v)
    (hcop : (Ideal.absNorm v.asIdeal).Coprime m)
    {ξ : 𝓞 (CyclotomicField n ℚ)} (hξm : ξ ^ m = 1) (hsub : ξ - 1 ∈ fd.Q) :
    ξ = 1 := by
  by_contra hne
  have hsum : ∑ i ∈ Finset.range m, ξ ^ i = 0 := by
    have hgeom : (∑ i ∈ Finset.range m, ξ ^ i) * (ξ - 1) = 0 := by
      rw [geom_sum_mul, hξm, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)
  let π := Ideal.Quotient.mk fd.Q
  have hπξ : π ξ = 1 := by
    have h0 : π (ξ - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hsub
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0
  have hmQ : (m : 𝓞 (CyclotomicField n ℚ)) ∈ fd.Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h0 : π (∑ i ∈ Finset.range m, ξ ^ i) = 0 := by rw [hsum, map_zero]
    rw [map_sum] at h0
    have h1 : ∑ i ∈ Finset.range m, π (ξ ^ i) = (m : 𝓞 (CyclotomicField n ℚ) ⧸ fd.Q) := by
      simp [map_pow, hπξ]
    rw [h1] at h0
    change π (m : 𝓞 (CyclotomicField n ℚ)) = 0
    rw [map_natCast]
    exact h0
  have hpQ : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 (CyclotomicField n ℚ)) ∈ fd.Q := by
    have hv : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ) ∈
        fd.Q.comap (algebraMap (𝓞 ℚ) (𝓞 (CyclotomicField n ℚ))) := by
      rw [fd.hQover]
      exact natCast_absNorm_mem_asIdeal v
    rw [Ideal.mem_comap, map_natCast] at hv
    exact hv
  obtain ⟨u, t, hut⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have h1Q : (1 : 𝓞 (CyclotomicField n ℚ)) ∈ fd.Q := by
    have hc := congrArg (Int.cast : ℤ → 𝓞 (CyclotomicField n ℚ)) hut
    push_cast at hc
    rw [← hc]
    exact add_mem (Ideal.mul_mem_left _ _ hpQ) (Ideal.mul_mem_left _ _ hmQ)
  exact fd.hQprime.ne_top ((Ideal.eq_top_iff_one _).mpr h1Q)

/-- Frobenius congruence modulo the `p`-free part `m = n / p ^ v_p(n)`:
`ZMod.unitsMap hm_dvd (galEquivZMod n L fd.σ) = ZMod.unitOfCoprime p hcop`. -/
private lemma frob_unitsMap_ordCompl {n : ℕ} [NeZero n]
    {v : HeightOneSpectrum (𝓞 ℚ)} (fd : FrobData ℚ (CyclotomicField n ℚ) v) :
    let p := Ideal.absNorm v.asIdeal
    let m := n / p ^ (n.factorization p)
    have hm_dvd : m ∣ n := Nat.div_dvd_of_dvd (Nat.ordProj_dvd n p)
    have hcop : p.Coprime m :=
      Nat.coprime_ordCompl (absNorm_heightOneSpectrum_rat_prime v) (NeZero.ne n)
    ZMod.unitsMap hm_dvd (IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ) fd.σ) =
      ZMod.unitOfCoprime p hcop := by
  intro p m hm_dvd hcop
  let L := CyclotomicField n ℚ
  let eG := IsCyclotomicExtension.Rat.galEquivZMod n L
  let q := p ^ (n.factorization p)
  have hqm : q * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hqm; exact NeZero.ne n hqm.symm
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hqm; exact NeZero.ne n hqm.symm
  have : NeZero m := ⟨hm0⟩
  let hζL := IsCyclotomicExtension.zeta_spec n ℚ L
  let ζ : 𝓞 L := hζL.toInteger
  have hζ : IsPrimitiveRoot ζ n := hζL.toInteger_isPrimitiveRoot
  let ζm : 𝓞 L := ζ ^ q
  have hζm : IsPrimitiveRoot ζm m := hζ.pow_of_dvd hq0 (Nat.ordProj_dvd n p)
  have hζm_pow_n : ζm ^ n = 1 := by
    change (ζ ^ q) ^ n = 1
    rw [← pow_mul, mul_comm q n, pow_mul, hζ.pow_eq_one, one_pow]
  have hfrob_smul : fd.σ • ζm = ζm ^ (eG fd.σ).val.val :=
    IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq n L fd.σ hζm_pow_n
  have hfrob_mem : ζm ^ (eG fd.σ).val.val - ζm ^ p ∈ fd.Q := by
    have h := fd.hFrob ζm
    have hcard : Nat.card (𝓞 ℚ ⧸ v.asIdeal) = p := (Ideal.absNorm_apply v.asIdeal).symm
    rwa [hcard, hfrob_smul] at h
  have hu_ζm : IsUnit ζm := isUnit_of_pow_eq_one' hζm.pow_eq_one hm0
  let u := hu_ζm.unit
  have hu_val : (u : 𝓞 L) = ζm := hu_ζm.unit_spec
  let ξ_u : (𝓞 L)ˣ := u ^ (eG fd.σ).val.val * (u ^ p)⁻¹
  have hξm : (ξ_u : 𝓞 L) ^ m = 1 := by
    have hu_m : u ^ m = 1 := Units.ext (by simp [hu_val, hζm.pow_eq_one])
    have : ξ_u ^ m = 1 := by
      dsimp only [ξ_u]
      rw [mul_pow, ← pow_mul, mul_comm _ m, pow_mul, hu_m, one_pow, one_mul,
        inv_pow, ← pow_mul, mul_comm p m, pow_mul, hu_m, one_pow, inv_one]
    exact congrArg Units.val this
  have hξ_sub : (ξ_u : 𝓞 L) - 1 ∈ fd.Q := by
    have hmul : ((u ^ p)⁻¹ : (𝓞 L)ˣ) * (ζm ^ (eG fd.σ).val.val - ζm ^ p) = (ξ_u : 𝓞 L) - 1 := by
      have h1 : ζm ^ (eG fd.σ).val.val = ((u ^ (eG fd.σ).val.val : (𝓞 L)ˣ) : 𝓞 L) := by
        simp [hu_val]
      have h2 : ζm ^ p = ((u ^ p : (𝓞 L)ˣ) : 𝓞 L) := by simp [hu_val]
      rw [h1, h2, mul_sub]
      congr 1
      · rw [← Units.val_mul, mul_comm]
      · rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [← hmul]
    exact Ideal.mul_mem_left _ _ hfrob_mem
  have hξ1 : (ξ_u : 𝓞 L) = 1 := root_of_unity_eq_one_of_sub_mem fd hcop hξm hξ_sub
  have hpow_eq : ζm ^ (eG fd.σ).val.val = ζm ^ p := by
    have hu1 : ξ_u = 1 := Units.ext hξ1
    have h2 : u ^ (eG fd.σ).val.val = u ^ p := eq_of_mul_inv_eq_one hu1
    have h3 := congrArg Units.val h2
    simpa [hu_val] using h3
  have hmod : (eG fd.σ).val.val ≡ p [MOD m] :=
    (isPrimitiveRoot_pow_eq_pow_iff_modEq hζm (Nat.pos_of_ne_zero hm0) _ _).mp hpow_eq
  apply Units.ext
  rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime]
  have hcast : ((eG fd.σ).val : ZMod n).cast = ((eG fd.σ).val.val : ZMod m) := by
    rw [← ZMod.cast_natCast hm_dvd ((eG fd.σ).val.val), ZMod.natCast_zmod_val]
  rw [hcast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

/-- Exact characterization of the inertia subgroup `fd.Q.inertia Gal(L / ℚ)`:
`τ ∈ fd.Q.inertia G ↔ ZMod.unitsMap hm_dvd (galEquivZMod n L τ) = 1`. -/
private lemma mem_inertia_iff_unitsMap_ordCompl {n : ℕ} [NeZero n]
    {v : HeightOneSpectrum (𝓞 ℚ)} (fd : FrobData ℚ (CyclotomicField n ℚ) v)
    (τ : CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ) :
    let p := Ideal.absNorm v.asIdeal
    let m := n / p ^ (n.factorization p)
    have hm_dvd : m ∣ n := Nat.div_dvd_of_dvd (Nat.ordProj_dvd n p)
    τ ∈ fd.Q.inertia (CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ) ↔
      ZMod.unitsMap hm_dvd (IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ) τ) = 1 := by
  intro p m hm_dvd
  let L := CyclotomicField n ℚ
  let G := L ≃ₐ[ℚ] L
  let eG := IsCyclotomicExtension.Rat.galEquivZMod n L
  let a := n.factorization p
  let q := p ^ a
  have hp : p.Prime := absNorm_heightOneSpectrum_rat_prime v
  have hqm : q * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hqm; exact NeZero.ne n hqm.symm
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hqm; exact NeZero.ne n hqm.symm
  have : NeZero m := ⟨hm0⟩
  have hcop_pm : p.Coprime m := Nat.coprime_ordCompl hp (NeZero.ne n)
  let hζL := IsCyclotomicExtension.zeta_spec n ℚ L
  let ζ : 𝓞 L := hζL.toInteger
  have hζ : IsPrimitiveRoot ζ n := hζL.toInteger_isPrimitiveRoot
  let ζm : 𝓞 L := ζ ^ q
  let ζq : 𝓞 L := ζ ^ m
  have hζm : IsPrimitiveRoot ζm m := hζ.pow_of_dvd hq0 (Nat.ordProj_dvd n p)
  have hζm_pow_n : ζm ^ n = 1 := by
    change (ζ ^ q) ^ n = 1
    rw [← pow_mul, mul_comm q n, pow_mul, hζ.pow_eq_one, one_pow]
  have hζq_pow_q : ζq ^ q = 1 := by
    change (ζ ^ m) ^ q = 1
    rw [← pow_mul, mul_comm m q, hqm, hζ.pow_eq_one]
  have hζq_pow_n : ζq ^ n = 1 := by
    change (ζ ^ m) ^ n = 1
    rw [← pow_mul, mul_comm m n, pow_mul, hζ.pow_eq_one, one_pow]
  constructor
  · intro hτ
    have hmem : τ • ζm - ζm ∈ fd.Q := hτ ζm
    have hsmul : τ • ζm = ζm ^ (eG τ).val.val :=
      IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq n L τ hζm_pow_n
    rw [hsmul] at hmem
    have hu_ζm : IsUnit ζm := isUnit_of_pow_eq_one' hζm.pow_eq_one hm0
    let u := hu_ζm.unit
    have hu_val : (u : 𝓞 L) = ζm := hu_ζm.unit_spec
    let ξ_u : (𝓞 L)ˣ := u ^ (eG τ).val.val * u⁻¹
    have hξm : (ξ_u : 𝓞 L) ^ m = 1 := by
      have hu_m : u ^ m = 1 := Units.ext (by simp [hu_val, hζm.pow_eq_one])
      have : ξ_u ^ m = 1 := by
        dsimp only [ξ_u]
        rw [mul_pow, ← pow_mul, mul_comm _ m, pow_mul, hu_m, one_pow, one_mul,
          inv_pow, hu_m, inv_one]
      exact congrArg Units.val this
    have hξ_sub : (ξ_u : 𝓞 L) - 1 ∈ fd.Q := by
      have hmul : (u⁻¹ : (𝓞 L)ˣ) * (ζm ^ (eG τ).val.val - ζm) = (ξ_u : 𝓞 L) - 1 := by
        have h1 : ζm ^ (eG τ).val.val = ((u ^ (eG τ).val.val : (𝓞 L)ˣ) : 𝓞 L) := by
          simp [hu_val]
        rw [h1, ← hu_val, mul_sub]
        congr 1
        · rw [← Units.val_mul, mul_comm]
        · rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [← hmul]
      exact Ideal.mul_mem_left _ _ hmem
    have hξ1 : (ξ_u : 𝓞 L) = 1 := root_of_unity_eq_one_of_sub_mem fd hcop_pm hξm hξ_sub
    have hpow_eq : ζm ^ (eG τ).val.val = ζm ^ 1 := by
      have hu1 : ξ_u = 1 := Units.ext hξ1
      have h2 : u ^ (eG τ).val.val = u := eq_of_mul_inv_eq_one hu1
      have h3 := congrArg Units.val h2
      simpa [hu_val] using h3
    have hmod : (eG τ).val.val ≡ 1 [MOD m] :=
      (isPrimitiveRoot_pow_eq_pow_iff_modEq hζm (Nat.pos_of_ne_zero hm0) _ _).mp hpow_eq
    apply Units.ext
    rw [ZMod.unitsMap_val, Units.val_one]
    have hcast : ((eG τ).val : ZMod n).cast = ((eG τ).val.val : ZMod m) := by
      rw [← ZMod.cast_natCast hm_dvd ((eG τ).val.val), ZMod.natCast_zmod_val]
    rw [hcast]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  · intro hτ1
    let R := 𝓞 L ⧸ fd.Q
    let π : 𝓞 L →+* R := Ideal.Quotient.mk fd.Q
    have : IsDomain R := Ideal.Quotient.isDomain fd.Q
    have : Fact p.Prime := ⟨hp⟩
    have hpR : (p : R) = 0 := by
      have hv : (p : 𝓞 ℚ) ∈ v.asIdeal := natCast_absNorm_mem_asIdeal v
      rw [← fd.hQover, Ideal.mem_comap, map_natCast] at hv
      have h0 : π (p : 𝓞 L) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
      rwa [map_natCast] at h0
    have : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr hpR
    -- Step 1: `π ζq = 1` via `(π ζq - 1) ^ (p ^ a) = (π ζq) ^ (p ^ a) - 1 = 0`.
    have hπ_ζq : π ζq = 1 := by
      have hpow0 : (π ζq - 1) ^ q = 0 := by
        dsimp only [q]
        rw [sub_pow_char_pow, one_pow, ← map_pow, show ζq ^ (p ^ a) = 1 from hζq_pow_q,
          map_one, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
    -- Step 2: `τ • ζm = ζm` on the nose since `(eG τ).val.val ≡ 1 [MOD m]`.
    have hmod : (eG τ).val.val ≡ 1 [MOD m] := by
      have h1 : ((eG τ).val : ZMod n).cast = (1 : ZMod m) := by
        have := congrArg Units.val hτ1
        rwa [ZMod.unitsMap_val, Units.val_one] at this
      have hcast : ((eG τ).val : ZMod n).cast = ((eG τ).val.val : ZMod m) := by
        rw [← ZMod.cast_natCast hm_dvd ((eG τ).val.val), ZMod.natCast_zmod_val]
      rw [hcast] at h1
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h1)
    have hτ_ζm : τ • ζm = ζm := by
      rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq n L τ hζm_pow_n]
      simpa using (isPrimitiveRoot_pow_eq_pow_iff_modEq hζm (Nat.pos_of_ne_zero hm0) _ 1).mpr hmod
    -- Step 3: `π (τ • ζq) = π ζq` (both equal `1`).
    have hπ_τ_ζq : π (τ • ζq) = π ζq := by
      rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq n L τ hζq_pow_n,
        map_pow, hπ_ζq, one_pow]
    -- Step 4: Combine via Bezout `r * q + s * m = 1` in `(𝓞 L)ˣ` to get `π (τ • ζ) = π ζ`.
    let f₁ : 𝓞 L →+* R := π.comp (MulSemiringAction.toRingAut G (𝓞 L) τ).toRingHom
    have hf₁_apply : ∀ x : 𝓞 L, f₁ x = π (τ • x) := fun _ => rfl
    have hu_ζ : IsUnit ζ := isUnit_of_pow_eq_one' hζ.pow_eq_one (NeZero.ne n)
    let uζ : (𝓞 L)ˣ := hu_ζ.unit
    have huζ_val : (uζ : 𝓞 L) = ζ := hu_ζ.unit_spec
    have hcop_qm : q.Coprime m := hcop_pm.pow_left a
    have hbez : ((q : ℤ) * q.gcdA m + (m : ℤ) * q.gcdB m) = 1 := by
      have h := Nat.gcd_eq_gcd_ab q m
      rw [hcop_qm.gcd_eq_one] at h
      simpa using h.symm
    have huζ_decomp : uζ = (uζ ^ q) ^ (q.gcdA m) * (uζ ^ m) ^ (q.gcdB m) := by
      rw [← zpow_natCast uζ q, ← zpow_natCast uζ m, ← zpow_mul, ← zpow_mul, ← zpow_add,
        hbez, zpow_one]
    have hmap_q : Units.map f₁.toMonoidHom (uζ ^ q) = Units.map π.toMonoidHom (uζ ^ q) := by
      apply Units.ext
      change f₁ ((uζ : 𝓞 L) ^ q) = π ((uζ : 𝓞 L) ^ q)
      rw [huζ_val, hf₁_apply]
      exact congrArg π hτ_ζm
    have hmap_m : Units.map f₁.toMonoidHom (uζ ^ m) = Units.map π.toMonoidHom (uζ ^ m) := by
      apply Units.ext
      change f₁ ((uζ : 𝓞 L) ^ m) = π ((uζ : 𝓞 L) ^ m)
      rw [huζ_val, hf₁_apply]
      exact hπ_τ_ζq
    have hf₁_ζ : f₁ ζ = π ζ := by
      have hmap_u : Units.map f₁.toMonoidHom uζ = Units.map π.toMonoidHom uζ := by
        conv_lhs => rw [huζ_decomp]
        conv_rhs => rw [huζ_decomp]
        rw [map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow, hmap_q, hmap_m]
      have hval := congrArg Units.val hmap_u
      simpa [huζ_val] using hval
    -- Step 5: Since `ℤ[ζ] = ⊤` in `𝓞 L`, `f₁ = π` everywhere, so `τ ∈ fd.Q.inertia G`.
    have htop : Algebra.adjoin ℤ ({ζ} : Set (𝓞 L)) = ⊤ :=
      IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζL
    have heq_hom : f₁ = π := by
      have hf₁_alg : f₁.toIntAlgHom = π.toIntAlgHom := by
        apply AlgHom.ext_of_adjoin_eq_top htop
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hf₁_ζ
      ext x
      exact congrArg (fun φ : 𝓞 L →ₐ[ℤ] R => φ x) hf₁_alg
    intro x
    change τ • x - x ∈ fd.Q
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact congrArg (fun φ : 𝓞 L →+* R => φ x) heq_hom

open scoped Classical in
/-- **Local Artin-to-Dirichlet Euler factor identity** at every prime `v : HeightOneSpectrum (𝓞 ℚ)`
and every `χ : DirichletCharacter ℂ n` (both unramified and ramified primes). -/
lemma eulerFactor_char_eq_primitive {n : ℕ} [NeZero n]
    {v : HeightOneSpectrum (𝓞 ℚ)} (fd : FrobData ℚ (CyclotomicField n ℚ) v)
    (χ : DirichletCharacter ℂ n) (z : ℂ) :
    (if (∀ τ ∈ fd.Q.inertia (CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ),
        χ (IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ) τ) = 1)
      then (1 - χ (IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ) fd.σ) * z)
      else 1) =
      1 - χ.primitiveCharacter (Ideal.absNorm v.asIdeal) * z := by
  let L := CyclotomicField n ℚ
  let G := L ≃ₐ[ℚ] L
  let eG := IsCyclotomicExtension.Rat.galEquivZMod n L
  let p := Ideal.absNorm v.asIdeal
  let m := n / p ^ (n.factorization p)
  have hp : p.Prime := absNorm_heightOneSpectrum_rat_prime v
  have hm_dvd : m ∣ n := Nat.div_dvd_of_dvd (Nat.ordProj_dvd n p)
  have hqm : p ^ (n.factorization p) * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hinertia_iff : (∀ τ ∈ fd.Q.inertia G, χ (eG τ) = 1) ↔ χ.conductor ∣ m := by
    rw [← χ.mem_conductorSet_iff_conductor_dvd hm_dvd, χ.mem_conductorSet_iff,
      DirichletCharacter.factorsThrough_iff_ker_unitsMap hm_dvd]
    constructor
    · intro h u hu
      obtain ⟨τ, rfl⟩ := eG.surjective u
      rw [MonoidHom.mem_ker] at hu ⊢
      have hτ : τ ∈ fd.Q.inertia G := (mem_inertia_iff_unitsMap_ordCompl fd τ).mpr hu
      apply Units.ext
      simpa using h τ hτ
    · intro h τ hτ
      have hu : eG τ ∈ (ZMod.unitsMap hm_dvd).ker :=
        (mem_inertia_iff_unitsMap_ordCompl fd τ).mp hτ
      have hker := h hu
      rw [MonoidHom.mem_ker] at hker
      simpa using congrArg Units.val hker
  by_cases hcond : χ.conductor ∣ m
  · rw [ite_eq_left (hinertia_iff.mpr hcond)]
    congr 2
    have hch := DirichletCharacter.changeLevel_primitiveCharacter χ
    conv_lhs => rw [← hch]
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ χ.conductor_dvd_level (eG fd.σ)]
    have hcomp : ZMod.unitsMap χ.conductor_dvd_level (eG fd.σ) =
        ZMod.unitsMap hcond (ZMod.unitsMap hm_dvd (eG fd.σ)) := by
      have := congrArg (fun φ : (ZMod n)ˣ →* (ZMod χ.conductor)ˣ => φ (eG fd.σ))
        (ZMod.unitsMap_comp hcond hm_dvd)
      exact this.symm
    have hfrob := frob_unitsMap_ordCompl fd
    have hval : ((eG fd.σ : (ZMod n)ˣ) : ZMod n).cast = (p : ZMod χ.conductor) := by
      have h1 := congrArg Units.val hcomp
      rw [ZMod.unitsMap_val, ZMod.unitsMap_val, hfrob, ZMod.coe_unitOfCoprime,
        ZMod.cast_natCast hcond] at h1
      exact h1
    rw [hval]
  · rw [ite_eq_right (mt hinertia_iff.mp hcond)]
    have hpdvd : p ∣ χ.conductor := by
      by_contra hndvd
      have hcop_pc : p.Coprime χ.conductor := (hp.coprime_iff_not_dvd).mpr hndvd
      have hcop_qc : (p ^ (n.factorization p)).Coprime χ.conductor := hcop_pc.pow_left _
      have hdvd_qm : χ.conductor ∣ p ^ (n.factorization p) * m := by
        rw [hqm]; exact χ.conductor_dvd_level
      exact hcond (hcop_qc.symm.dvd_of_dvd_mul_left hdvd_qm)
    have hncop : ¬ IsCoprime (p : ℤ) (χ.conductor : ℤ) := by
      intro hcop
      have hcopN : p.Coprime χ.conductor := Int.isCoprime_iff_nat_coprime.mp hcop
      have hp1 : p ∣ 1 := by
        rw [← hcopN.gcd_eq_one]
        exact Nat.dvd_gcd (dvd_refl p) hpdvd
      exact hp.not_dvd_one hp1
    have hzero : χ.primitiveCharacter (p : ℤ) = 0 :=
      (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter (p : ℤ)).mpr hncop
    have hzeroN : χ.primitiveCharacter (p : ℕ) = 0 := by simpa using hzero
    rw [hzeroN, zero_mul, sub_zero]

end CyclotomicFrobeniusLaw

/-! ## Section 4: Unconditional `DirichletFactorization` and `ERHFor` for subfields of cyclotomic fields -/

section CyclotomicSubfields

/-- **Unconditional Dirichlet factorization** for any intermediate field `K'` of
`CyclotomicField n ℚ`:
`ζ_{K'}(s) = ζ(s) * ∏_{χ ∈ Y \ {1}} L(s, χ.primitiveCharacter)` for `1 < s.re`. -/
noncomputable def dirichletFactorization_intermediateField_cyclotomic (n : ℕ) [NeZero n]
    (K' : IntermediateField ℚ (CyclotomicField n ℚ)) :
    DirichletFactorization K' := by
  classical
  let L := CyclotomicField n ℚ
  let G := L ≃ₐ[ℚ] L
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  let H : Subgroup G := K'.fixingSubgroup
  let Y : Subgroup (DirichletCharacter ℂ n) :=
    (IsCyclotomicExtension.Rat.subgroupGalEquivSubgroupChar n L ℂ H).ofDual
  letI : Fintype Y := Fintype.ofFinite Y
  let ι := {χ : Y // χ ≠ 1}
  letI : Fintype ι := Fintype.ofFinite ι
  have hNeZero : ∀ i : ι, NeZero i.1.1.conductor := fun i =>
    ⟨DirichletCharacter.conductor_ne_zero i.1.1⟩
  letI : ∀ i : ι, NeZero i.1.1.conductor := hNeZero
  refine
    { ι := ι
      N := fun i => i.1.1.conductor
      χ := fun i => i.1.1.primitiveCharacter
      nontrivial := fun i h1 => i.2 (Subtype.ext (by
        have hch := DirichletCharacter.changeLevel_primitiveCharacter i.1.1
        rw [h1, DirichletCharacter.changeLevel_one] at hch
        exact hch.symm))
      eq := fun s hs => ?_ }
  let fd : ∀ v : HeightOneSpectrum (𝓞 ℚ), FrobData ℚ L v := chooseFrobData ℚ L
  have hArtin : HasProd (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      (eulerPoly (permRep G (G ⧸ H)) (fd v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (NumberField.dedekindZeta K' s) :=
    hasProd_eulerPoly_permRep_cosets K' fd hs
  have hArtinP := hasProd_equiv ratPrimesEquiv hArtin
  have hDirP : HasProd (fun p : Nat.Primes =>
      (1 - (p.1 : ℂ) ^ (-s))⁻¹ *
        ∏ i : ι, (1 - i.1.1.primitiveCharacter p.1 * (p.1 : ℂ) ^ (-s))⁻¹)
      (riemannZeta s * ∏ i : ι, LSeries (fun k => i.1.1.primitiveCharacter k) s) :=
    (riemannZeta_eulerProduct_hasProd hs).mul
      (hasProd_prod fun i _ => DirichletCharacter.LSeries_eulerProduct_hasProd i.1.1.primitiveCharacter hs)
  obtain ⟨e, he⟩ := exists_equiv_piCharRep_permRep n H
  refine hArtinP.unique (hDirP.congr_fun fun p => ?_)
  symm
  change (1 - (p.1 : ℂ) ^ (-s))⁻¹ *
      ∏ i : ι, (1 - i.1.1.primitiveCharacter p.1 * (p.1 : ℂ) ^ (-s))⁻¹ =
    (eulerPoly (permRep G (G ⧸ H)) (fd (ratPrimesEquiv p))
      ((Ideal.absNorm (ratPrimesEquiv p).asIdeal : ℂ) ^ (-s)))⁻¹
  rw [← eulerPoly_congr e he (fd (ratPrimesEquiv p)), eulerPoly_piCharRep n Y (fd (ratPrimesEquiv p))]
  have hprod :
      (∏ χ : Y,
        if (∀ τ ∈ (fd (ratPrimesEquiv p)).Q.inertia G,
            χ.1 (IsCyclotomicExtension.Rat.galEquivZMod n L τ) = 1)
        then (1 - χ.1 (IsCyclotomicExtension.Rat.galEquivZMod n L (fd (ratPrimesEquiv p)).σ) *
          ((Ideal.absNorm (ratPrimesEquiv p).asIdeal : ℂ) ^ (-s)))
        else 1) =
      ∏ χ : Y, (1 - χ.1.primitiveCharacter p.1 * (p.1 : ℂ) ^ (-s)) := by
    refine Finset.prod_congr rfl fun χ _ => ?_
    rw [eulerFactor_char_eq_primitive (fd (ratPrimesEquiv p)) χ.1, absNorm_ratPrimesEquiv p]
  rw [hprod]
  have hsplit : (∏ χ : Y, (1 - χ.1.primitiveCharacter p.1 * (p.1 : ℂ) ^ (-s))) =
      (1 - (1 : DirichletCharacter ℂ n).primitiveCharacter p.1 * (p.1 : ℂ) ^ (-s)) *
        ∏ i : ι, (1 - i.1.1.primitiveCharacter p.1 * (p.1 : ℂ) ^ (-s)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Y))]
    congr 1
    refine Finset.prod_bij (fun χ hχ => ⟨χ, (Finset.mem_erase.mp hχ).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun i _ => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hsplit, mul_inv, Finset.prod_inv_distrib]
  congr 2
  have hprim1 : (1 : DirichletCharacter ℂ n).primitiveCharacter = 1 :=
    DirichletCharacter.primitiveCharacter_one
  rw [hprim1]
  have hcond1 : (1 : DirichletCharacter ℂ n).conductor = 1 :=
    DirichletCharacter.conductor_one
  have hunit : IsUnit ((p.1 : ℕ) : ZMod (1 : DirichletCharacter ℂ n).conductor) := by
    rw [hcond1]
    exact isUnit_of_subsingleton _
  rw [MulChar.one_apply hunit, one_mul]

/-- **Unconditional Dirichlet factorization** for any number field `F` admitting a ring homomorphism
`ι : F →+* CyclotomicField n ℚ`. -/
noncomputable def dirichletFactorization_of_ringHom_cyclotomicField (n : ℕ) [NeZero n]
    (F : Type) [Field F] [NumberField F] (ι : F →+* CyclotomicField n ℚ) :
    DirichletFactorization F := by
  let φ : F →ₐ[ℚ] CyclotomicField n ℚ := ι.toRatAlgHom
  let K' : IntermediateField ℚ (CyclotomicField n ℚ) := φ.fieldRange
  let e : F ≃+* K' := (AlgEquiv.ofInjectiveField φ).toRingEquiv
  let df := dirichletFactorization_intermediateField_cyclotomic n K'
  exact
    { ι := df.ι
      N := df.N
      χ := df.χ
      nontrivial := df.nontrivial
      eq := fun s hs => by
        rw [dedekindZeta_eq_of_ringEquiv e s]
        exact df.eq s hs }

/-- **Unconditional Dirichlet factorization** for `CyclotomicField n ℚ` (`n ≠ 0`). -/
noncomputable def dirichletFactorization_cyclotomicField (n : ℕ) [NeZero n] :
    DirichletFactorization (CyclotomicField n ℚ) :=
  dirichletFactorization_of_ringHom_cyclotomicField n (CyclotomicField n ℚ) (RingHom.id _)

/-- **Main Theorem (Subfields of cyclotomic fields, `DirichletGRH` form):**
`DirichletGRH` unconditionally implies `ERHFor F` for every number field `F` admitting a ring
homomorphism `ι : F →+* CyclotomicField n ℚ`. -/
theorem erhFor_of_ringHom_cyclotomicField (h : DirichletGRH) (n : ℕ) [NeZero n]
    (F : Type) [Field F] [NumberField F] (ι : F →+* CyclotomicField n ℚ) :
    ERHFor F :=
  erhFor_of_dirichletGRH h (dirichletFactorization_of_ringHom_cyclotomicField n F ι)

/-- **Main Theorem (Subfields of cyclotomic fields, `DirichletLZerosOnLine` form):**
`DirichletLZerosOnLine` unconditionally implies `ERHFor F` for every number field `F` admitting
a ring homomorphism `ι : F →+* CyclotomicField n ℚ`. -/
theorem erhFor_of_ringHom_cyclotomicField_of_dirichletLZerosOnLine (h : DirichletLZerosOnLine)
    (n : ℕ) [NeZero n] (F : Type) [Field F] [NumberField F] (ι : F →+* CyclotomicField n ℚ) :
    ERHFor F :=
  erhFor_of_ringHom_cyclotomicField (dirichletGRH_of_dirichletLZerosOnLine h) n F ι

/-- **Main Theorem (Cyclotomic fields, `DirichletGRH` form):**
`DirichletGRH` unconditionally implies `ERHFor (CyclotomicField n ℚ)` for all `n ≠ 0`. -/
theorem erhFor_cyclotomicField_of_dirichletGRH (h : DirichletGRH) (n : ℕ) [NeZero n] :
    ERHFor (CyclotomicField n ℚ) :=
  erhFor_of_ringHom_cyclotomicField h n (CyclotomicField n ℚ) (RingHom.id _)

/-- **Main Theorem (Cyclotomic fields, `DirichletLZerosOnLine` form):**
`DirichletLZerosOnLine` unconditionally implies `ERHFor (CyclotomicField n ℚ)` for all `n ≠ 0`. -/
theorem erhFor_cyclotomicField_of_dirichletLZerosOnLine (h : DirichletLZerosOnLine)
    (n : ℕ) [NeZero n] : ERHFor (CyclotomicField n ℚ) :=
  erhFor_cyclotomicField_of_dirichletGRH (dirichletGRH_of_dirichletLZerosOnLine h) n

/-- **Main Theorem (General `IsCyclotomicExtension {n} ℚ F`, `DirichletGRH` form):**
`DirichletGRH` unconditionally implies `ERHFor F` for any `n`-th cyclotomic extension `F / ℚ`. -/
theorem erhFor_isCyclotomicExtension_of_dirichletGRH (h : DirichletGRH) (n : ℕ) [NeZero n]
    (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {n} ℚ F] :
    ERHFor F :=
  erhFor_of_ringHom_cyclotomicField h n F
    ((IsCyclotomicExtension.algEquiv {n} ℚ F (CyclotomicField n ℚ)).toRingHom)

/-- **Main Theorem (General `IsCyclotomicExtension {n} ℚ F`, `DirichletLZerosOnLine` form):**
`DirichletLZerosOnLine` unconditionally implies `ERHFor F` for any `n`-th cyclotomic extension
`F / ℚ`. -/
theorem erhFor_isCyclotomicExtension_of_dirichletLZerosOnLine (h : DirichletLZerosOnLine)
    (n : ℕ) [NeZero n] (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {n} ℚ F] :
    ERHFor F :=
  erhFor_isCyclotomicExtension_of_dirichletGRH (dirichletGRH_of_dirichletLZerosOnLine h) n F

end CyclotomicSubfields

/-! ## Section 5: Quadratic number fields embed into cyclotomic fields -/

section QuadraticFields

private lemma exists_isPrimitiveRoot_of_dvd {K : Type*} [Field K] {n d : ℕ}
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) (hdvd : d ∣ n) :
    ∃ ξ : K, IsPrimitiveRoot ξ d := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : q ≠ 0 := right_ne_zero_of_mul hn
  refine ⟨ζ ^ q, ?_⟩
  have h := hζ.pow_of_dvd hq (dvd_mul_left q d)
  rwa [Nat.mul_div_cancel d (Nat.pos_of_ne_zero hq)] at h

private lemma isSquare_neg_one_and_two_of_isPrimitiveRoot_eight {K : Type*} [Field K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 8) :
    IsSquare (-1 : K) ∧ IsSquare (2 : K) := by
  have h8 : ξ ^ 8 = 1 := hξ.pow_eq_one
  have h4_ne : ξ ^ 4 ≠ 1 := by
    intro h
    have hdvd := hξ.dvd_of_pow_eq_one 4 h
    omega
  have h4_sq : (ξ ^ 4) ^ 2 = 1 := by
    rw [← pow_mul]
    exact h8
  have h4 : ξ ^ 4 = -1 := (sq_eq_one_iff.mp h4_sq).resolve_left h4_ne
  refine ⟨⟨ξ ^ 2, ?_⟩, ⟨ξ - ξ ^ 3, ?_⟩⟩
  · linear_combination -h4
  · linear_combination -(ξ ^ 2 - 2) * h4

private lemma isSquare_prime_of_isPrimitiveRoot {K : Type*} [Field K] [CharZero K]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hneg1 : IsSquare (-1 : K))
    {ξ : K} (hξ : IsPrimitiveRoot ξ p) :
    IsSquare (p : K) := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  let χ : MulChar (ZMod p) K := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom K)
  have hχ_quad : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hχ_ne_one : χ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hchar
    intro h1
    have hval : χ (a : ZMod p) = (1 : MulChar (ZMod p) K) (a : ZMod p) := by
      rw [h1]
    simp only [χ, MulChar.ringHomComp_apply, ha, eq_intCast, Int.cast_neg, Int.cast_one,
      MulChar.one_apply_coe] at hval
    have htwo : (2 : K) = 0 := by linear_combination -hval
    exact two_ne_zero htwo
  let ψ : AddChar (ZMod p) K := AddChar.zmodChar p hξ.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hξ
  have hgs : gaussSum χ ψ ^ 2 = χ (-1) * (Fintype.card (ZMod p) : K) :=
    gaussSum_sq hχ_ne_one hχ_quad hψ
  rw [ZMod.card p] at hgs
  have hneg_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rcases quadraticChar_dichotomy hneg_ne with hpos | hneg
  · have hχneg : χ (-1) = 1 := by
      simp [χ, hpos]
    rw [hχneg, one_mul] at hgs
    exact ⟨gaussSum χ ψ, by rw [← pow_two, hgs]⟩
  · have hχneg : χ (-1) = -1 := by
      simp [χ, hneg]
    rw [hχneg] at hgs
    rcases hneg1 with ⟨i, hi⟩
    refine ⟨i * gaussSum χ ψ, ?_⟩
    have hi2 : i ^ 2 = -1 := by rw [pow_two, ← hi]
    linear_combination (p : K) * hi2 - i ^ 2 * hgs

private lemma isSquare_int_in_cyclotomicField (d : ℤ) (hd : d ≠ 0) (n : ℕ) [NeZero n]
    (hdvd : 8 * d.natAbs ∣ n) :
    IsSquare (d : CyclotomicField n ℚ) := by
  have hn_ne : n ≠ 0 := NeZero.ne n
  let ζ : CyclotomicField n ℚ := IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  obtain ⟨ξ₈, hξ₈⟩ :=
    exists_isPrimitiveRoot_of_dvd hζ hn_ne (dvd_trans (dvd_mul_right 8 d.natAbs) hdvd)
  obtain ⟨hneg1, htwo⟩ := isSquare_neg_one_and_two_of_isPrimitiveRoot_eight hξ₈
  have hnat : ∀ m : ℕ, m ∣ d.natAbs → IsSquare (m : CyclotomicField n ℚ) := by
    intro m
    refine Nat.recOnMul
      (motive := fun m => m ∣ d.natAbs → IsSquare (m : CyclotomicField n ℚ)) ?_ ?_ ?_ ?_ m
    · intro h0
      exact absurd (zero_dvd_iff.mp h0) (Int.natAbs_ne_zero.mpr hd)
    · intro _
      simp
    · intro p hp hp_dvd
      by_cases hp2 : p = 2
      · subst hp2
        simpa using htwo
      · obtain ⟨ξp, hξp⟩ :=
          exists_isPrimitiveRoot_of_dvd hζ hn_ne
            (dvd_trans (dvd_mul_of_dvd_right hp_dvd 8) hdvd)
        exact isSquare_prime_of_isPrimitiveRoot hp hp2 hneg1 hξp
    · intro a b ha hb hab
      have hsq : IsSquare ((a : CyclotomicField n ℚ) * (b : CyclotomicField n ℚ)) :=
        (ha (dvd_of_mul_right_dvd hab)).mul (hb (dvd_of_mul_left_dvd hab))
      simpa [Nat.cast_mul] using hsq
  have habs : IsSquare ((d.natAbs : ℕ) : CyclotomicField n ℚ) := hnat d.natAbs dvd_rfl
  rcases Int.natAbs_eq d with hd_pos | hd_neg
  · rw [hd_pos]
    simpa using habs
  · rw [hd_neg]
    have hmul : IsSquare ((-1 : CyclotomicField n ℚ) * ((d.natAbs : ℕ) : CyclotomicField n ℚ)) :=
      hneg1.mul habs
    simpa using hmul

private lemma minpoly_natDegree_eq_two {F : Type} [Field F] [NumberField F]
    (hd : Module.finrank ℚ F = 2) {x : F} (hx : x ∉ (⊥ : IntermediateField ℚ F)) :
    (minpoly ℚ x).natDegree = 2 := by
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hpos : 0 < (minpoly ℚ x).natDegree := minpoly.natDegree_pos hint
  have hle : (minpoly ℚ x).natDegree ≤ 2 := by
    rw [← hd]
    exact minpoly.natDegree_le x
  have hne1 : (minpoly ℚ x).natDegree ≠ 1 := by
    intro h1
    rw [minpoly.natDegree_eq_one_iff] at h1
    exact hx (IntermediateField.mem_bot.mpr h1)
  omega

private lemma exists_quadratic_generator {F : Type} [Field F] [NumberField F]
    (hd : Module.finrank ℚ F = 2) :
    ∃ (α : F) (d : ℤ), d ≠ 0 ∧ α ∉ (⊥ : IntermediateField ℚ F) ∧
      α ^ 2 = algebraMap ℚ F (d : ℚ) := by
  have hv_exists : ∃ v : F, v ∉ (⊥ : IntermediateField ℚ F) := by
    by_contra hall
    push Not at hall
    have htop : (⊥ : IntermediateField ℚ F) = ⊤ := by
      ext x
      simp [hall x]
    have h1 : Module.finrank ℚ (⊥ : IntermediateField ℚ F) = 1 :=
      IntermediateField.finrank_bot
    rw [htop, IntermediateField.finrank_top', hd] at h1
    norm_num at h1
  obtain ⟨v, hv⟩ := hv_exists
  have hint_v : IsIntegral ℚ v := Algebra.IsIntegral.isIntegral v
  have hdeg_v : (minpoly ℚ v).natDegree = 2 := minpoly_natDegree_eq_two hd hv
  let p := minpoly ℚ v
  have hp_monic : p.Monic := minpoly.monic hint_v
  have hp_coeff2 : p.coeff 2 = 1 := by
    rw [← hdeg_v]
    exact hp_monic.leadingCoeff
  have hp_expand : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.X ^ 2 := by
    have hsum := Polynomial.as_sum_range_C_mul_X_pow p
    rw [hdeg_v, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    simp only [hp_coeff2, map_one, one_mul, pow_zero, mul_one, pow_one] at hsum
    exact hsum
  have hp_root : Polynomial.aeval v p = 0 := minpoly.aeval ℚ v
  rw [hp_expand] at hp_root
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] at hp_root
  let b : ℚ := p.coeff 1
  let c : ℚ := p.coeff 0
  let w : F := v + algebraMap ℚ F (b / 2)
  have hw_not_bot : w ∉ (⊥ : IntermediateField ℚ F) := by
    intro hw
    rw [IntermediateField.mem_bot] at hw
    rcases hw with ⟨r, hr⟩
    apply hv
    rw [IntermediateField.mem_bot]
    refine ⟨r - b / 2, ?_⟩
    rw [map_sub, hr]
    ring
  let q : ℚ := b ^ 2 / 4 - c
  have hw_sq : w ^ 2 = algebraMap ℚ F q := by
    have h2 : algebraMap ℚ F (b / 2) * 2 = algebraMap ℚ F b := by
      rw [← map_ofNat (algebraMap ℚ F) 2, ← map_mul]
      congr 1
      ring
    have h4 : algebraMap ℚ F (b / 2) ^ 2 = algebraMap ℚ F (b ^ 2 / 4) := by
      rw [← map_pow]
      congr 1
      ring
    have hq_map : algebraMap ℚ F q = algebraMap ℚ F (b ^ 2 / 4) - algebraMap ℚ F c := by
      simp [q, map_sub]
    rw [hq_map]
    dsimp only [w]
    linear_combination hp_root + v * h2 + h4
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hw_not_bot
    rw [h0]
    exact zero_mem _
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hw_ne
    have hsq0 : w ^ 2 = 0 := by rw [hw_sq, hq0, map_zero]
    exact sq_eq_zero_iff.mp hsq0
  let α : F := algebraMap ℚ F (q.den : ℚ) * w
  let d : ℤ := q.num * (q.den : ℤ)
  have hden_ne_nat : q.den ≠ 0 := q.den_nz
  have hden_ne_rat : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_ne_nat
  have hd_ne : d ≠ 0 := by
    apply mul_ne_zero
    · exact Rat.num_ne_zero.mpr hq_ne
    · exact Int.natCast_ne_zero.mpr hden_ne_nat
  have hα_not_bot : α ∉ (⊥ : IntermediateField ℚ F) := by
    intro hα
    rw [IntermediateField.mem_bot] at hα
    rcases hα with ⟨r, hr⟩
    apply hw_not_bot
    rw [IntermediateField.mem_bot]
    refine ⟨r / (q.den : ℚ), ?_⟩
    have hden_ne_F : algebraMap ℚ F (q.den : ℚ) ≠ 0 := by
      simp
    rw [map_div₀, div_eq_iff hden_ne_F, hr]
    dsimp only [α]
    ring
  have hα_sq : α ^ 2 = algebraMap ℚ F (d : ℚ) := by
    dsimp only [α]
    rw [mul_pow, hw_sq, ← map_pow, ← map_mul]
    congr 1
    calc
      (q.den : ℚ) ^ 2 * q = (q.den : ℚ) ^ 2 * ((q.num : ℚ) / (q.den : ℚ)) := by
        rw [Rat.num_div_den]
      _ = (q.num : ℚ) * (q.den : ℚ) := by
        field_simp [hden_ne_rat]
      _ = (d : ℚ) := by
        dsimp only [d]
        push_cast
        ring
  exact ⟨α, d, hd_ne, hα_not_bot, hα_sq⟩

/-- Every quadratic number field embeds into a cyclotomic field over `ℚ` (Kronecker–Weber for
degree 2). -/
theorem exists_ringHom_cyclotomicField_of_finrank_eq_two (F : Type) [Field F] [NumberField F]
    (hd : Module.finrank ℚ F = 2) :
    ∃ (n : ℕ) (_ : NeZero n), Nonempty (F →+* CyclotomicField n ℚ) := by
  obtain ⟨α, d, hd_ne, hα_not_bot, hα_sq⟩ := exists_quadratic_generator hd
  let n : ℕ := 8 * d.natAbs
  have hn_ne : n ≠ 0 := by
    have : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd_ne
    positivity
  have : NeZero n := ⟨hn_ne⟩
  refine ⟨n, inferInstance, ?_⟩
  have hsq : IsSquare (d : CyclotomicField n ℚ) :=
    isSquare_int_in_cyclotomicField d hd_ne n dvd_rfl
  rcases hsq with ⟨β, hβ⟩
  have hβ_sq : β ^ 2 = (d : CyclotomicField n ℚ) := by
    rw [pow_two, ← hβ]
  have hint_α : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hdeg_α : (minpoly ℚ α).natDegree = 2 := minpoly_natDegree_eq_two hd hα_not_bot
  let f : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (d : ℚ)
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C (d : ℚ) (by decide)
  have hf_deg : f.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (d : ℚ)
  have hf_root : Polynomial.aeval α f = 0 := by
    simp [f, hα_sq]
  have hminpoly_eq : minpoly ℚ α = f :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic hint_α) hf_monic (minpoly.dvd ℚ α hf_root) (by omega)).symm
  have htop : ℚ⟮α⟯ = (⊤ : IntermediateField ℚ F) := by
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [IntermediateField.adjoin.finrank hint_α, hdeg_α, IntermediateField.finrank_top', hd]
  let pb : PowerBasis ℚ ℚ⟮α⟯ := IntermediateField.adjoin.powerBasis hint_α
  have hβ_root : Polynomial.aeval β (minpoly ℚ pb.gen) = 0 := by
    change Polynomial.aeval β (minpoly ℚ (IntermediateField.AdjoinSimple.gen ℚ α)) = 0
    rw [IntermediateField.minpoly_gen ℚ α, hminpoly_eq]
    simp [f, hβ_sq]
  let φ : ℚ⟮α⟯ →ₐ[ℚ] CyclotomicField n ℚ := pb.lift β hβ_root
  let e : F ≃ₐ[ℚ] ℚ⟮α⟯ :=
    (IntermediateField.topEquiv (F := ℚ) (E := F)).symm.trans
      (IntermediateField.equivOfEq htop).symm
  exact ⟨(φ.comp e.toAlgHom).toRingHom⟩

/-- **Unconditional Dirichlet factorization** for every quadratic number field `F`. -/
noncomputable def dirichletFactorization_quadratic (F : Type) [Field F] [NumberField F]
    (hd : Module.finrank ℚ F = 2) :
    DirichletFactorization F := by
  have hex := exists_ringHom_cyclotomicField_of_finrank_eq_two F hd
  let n : ℕ := hex.choose
  haveI : NeZero n := hex.choose_spec.choose
  let ι : F →+* CyclotomicField n ℚ := Classical.choice hex.choose_spec.choose_spec
  exact dirichletFactorization_of_ringHom_cyclotomicField n F ι

/-- **Main Theorem (Quadratic number fields, `DirichletGRH` form):**
`DirichletGRH` unconditionally implies `ERHFor F` for every quadratic number field `F`. -/
theorem erhFor_quadratic_of_dirichletGRH (h : DirichletGRH)
    (F : Type) [Field F] [NumberField F] (hd : Module.finrank ℚ F = 2) :
    ERHFor F :=
  erhFor_of_dirichletGRH h (dirichletFactorization_quadratic F hd)

/-- **Main Theorem (Quadratic number fields, `DirichletLZerosOnLine` form):**
`DirichletLZerosOnLine` unconditionally implies `ERHFor F` for every quadratic number field `F`. -/
theorem erhFor_quadratic_of_dirichletLZerosOnLine (h : DirichletLZerosOnLine)
    (F : Type) [Field F] [NumberField F] (hd : Module.finrank ℚ F = 2) :
    ERHFor F :=
  erhFor_quadratic_of_dirichletGRH (dirichletGRH_of_dirichletLZerosOnLine h) F hd

end QuadraticFields

end Research.AbelianERH

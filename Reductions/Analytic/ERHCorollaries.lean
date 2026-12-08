import StatementsOnly.ExtendedRiemannHypothesis
import StatementsOnly.ArtinHolomorphy
import StatementsOnly.DedekindConjecture
import Reductions.Analytic.ArtinFrobenius

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reductions.Analytic

open NumberField IsDedekindDomain ArtinHolomorphy ArtinHolomorphy.ArtinLSeries Filter Topology
open scoped Pointwise

section AnalyticContinuationHelpers

/-- Identity theorem on `ℂ`: two entire functions agreeing on `{s | 1 < s.re}` are equal everywhere. -/
theorem entire_eq_of_eqOn_re_gt_one {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (heq : ∀ s : ℂ, 1 < s.re → f s = g s) : ∀ s : ℂ, f s = g s := by
  have hAf : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hAg : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp
  have hev : f =ᶠ[𝓝 (2 : ℂ)] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨{s : ℂ | 1 < s.re}, hopen.mem_nhds hmem2, heq⟩
  intro s
  exact hAf.eqOn_of_preconnected_of_eventuallyEq hAg isPreconnected_univ (Set.mem_univ (2 : ℂ)) hev
    (Set.mem_univ s)

/-- The value at `s = 1` of the entire function `Z(s) = (s - 1) * dedekindZeta F s` is
`dedekindZeta_residue F`. -/
theorem entire_dedekind_val_one {F : Type} [Field F] [NumberField F]
    {Z : ℂ → ℂ} (hZ : Differentiable ℂ Z)
    (hZeq : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) :
    Z 1 = (NumberField.dedekindZeta_residue F : ℂ) := by
  have hcont : ContinuousAt (fun x : ℝ => Z (x : ℂ)) (1 : ℝ) :=
    (hZ.continuous.comp Complex.continuous_ofReal).continuousAt
  have h1 : Tendsto (fun x : ℝ => Z (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (Z 1)) := by
    have ht : Tendsto (fun x : ℝ => Z (x : ℂ)) (𝓝 (1 : ℝ)) (𝓝 (Z ((1 : ℝ) : ℂ))) := hcont.tendsto
    simpa using ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have h2 : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * NumberField.dedekindZeta F (x : ℂ))
      (𝓝[>] 1) (𝓝 (NumberField.dedekindZeta_residue F : ℂ)) :=
    NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT F
  have hEq : (fun x : ℝ => Z (x : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun x : ℝ => ((x : ℂ) - 1) * NumberField.dedekindZeta F (x : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hZeq (x : ℂ) (by simpa using hx)
  exact tendsto_nhds_unique (h1.congr' hEq) h2

end AnalyticContinuationHelpers

section ERHCorollaries

/-- **ERH implies the classical Riemann Hypothesis** for Mathlib's `riemannZeta`. -/
theorem erh_implies_riemann_hypothesis (hERH : ExtendedRiemannHypothesis.Statement) :
    ∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s = 0 → s.re = 1 / 2 := by
  obtain ⟨Z, hZdiff, hZeq, hZzeros⟩ := hERH ℚ
  let U : Set ℂ := {(1 : ℂ)}ᶜ
  have hU_open : IsOpen U := isOpen_compl_singleton
  have hU_conn : IsPreconnected U := by
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]
      norm_num
    exact (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected
  let W : ℂ → ℂ := fun s => (s - 1) * riemannZeta s
  have hW_diffOn : DifferentiableOn ℂ W U := by
    intro s hs
    have hs1 : s ≠ 1 := hs
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hs1)).differentiableWithinAt
  have hAZ : AnalyticOnNhd ℂ Z U := (hZdiff.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ U)
  have hAW : AnalyticOnNhd ℂ W U := hW_diffOn.analyticOnNhd hU_open
  have hmem2 : (2 : ℂ) ∈ U := by
    change (2 : ℂ) ≠ 1
    norm_num
  have hopen_gt : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : Z =ᶠ[𝓝 (2 : ℂ)] W := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{s : ℂ | 1 < s.re},
      hopen_gt.mem_nhds (by simp), fun s hs => ?_⟩
    rw [hZeq s hs, dedekindZeta_rat_eq_riemannZeta hs]
  have heqU : Set.EqOn Z W U := hAZ.eqOn_of_preconnected_of_eventuallyEq hAW hU_conn hmem2 hev
  intro s hs_pos hs1 hzeta0
  have hZs : Z s = 0 := by
    rw [heqU hs1]
    simp [W, hzeta0]
  exact hZzeros s hs_pos hZs

/-- **ERH + Dedekind Quotient implies critical-line zeros and nonvanishing at `s = 1`**
for every entire Dedekind zeta quotient `g(s) = ζ_K(s) / ζ_k(s)`. -/
theorem dedekind_quotient_zeros_and_val_one_of_erh
    (hERH : ExtendedRiemannHypothesis.Statement)
    {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hgeq : ∀ s : ℂ, 1 < s.re → g s * NumberField.dedekindZeta k s = NumberField.dedekindZeta K s) :
    (∀ s : ℂ, 0 < s.re → g s = 0 → s.re = 1 / 2) ∧
    g 1 = (NumberField.dedekindZeta_residue K : ℂ) / (NumberField.dedekindZeta_residue k : ℂ) ∧
    g 1 ≠ 0 := by
  obtain ⟨Zk, hZk_diff, hZk_eq, _⟩ := hERH k
  obtain ⟨ZK, hZK_diff, hZK_eq, hZK_zeros⟩ := hERH K
  have hmul : ∀ s : ℂ, g s * Zk s = ZK s :=
    entire_eq_of_eqOn_re_gt_one (hg.mul hZk_diff) hZK_diff fun s hs => by
      rw [hZk_eq s hs, hZK_eq s hs, ← mul_assoc, mul_comm (g s) (s - 1), mul_assoc, hgeq s hs]
  have hZk1 : Zk 1 = (NumberField.dedekindZeta_residue k : ℂ) :=
    entire_dedekind_val_one hZk_diff hZk_eq
  have hZK1 : ZK 1 = (NumberField.dedekindZeta_residue K : ℂ) :=
    entire_dedekind_val_one hZK_diff hZK_eq
  have hresk_ne : (NumberField.dedekindZeta_residue k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero k)
  have hresK_ne : (NumberField.dedekindZeta_residue K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)
  have hg1 : g 1 = (NumberField.dedekindZeta_residue K : ℂ) / (NumberField.dedekindZeta_residue k : ℂ) := by
    have h1 := hmul 1
    rw [hZk1, hZK1] at h1
    exact eq_div_of_mul_eq hresk_ne h1
  refine ⟨fun s hs_pos hgs => ?_, hg1, ?_⟩
  · have hZKs : ZK s = 0 := by rw [← hmul s, hgs, zero_mul]
    exact hZK_zeros s hs_pos hZKs
  · rw [hg1]
    exact div_ne_zero hresK_ne hresk_ne

/-- **Descent of ERH along Dedekind zeta divisibility**:
If `ζ_K(s) = g(s) * ζ_k(s)` with entire `g`, `Z_k(s) = (s - 1) * ζ_k(s)` is entire, and ERH holds
for `K`, then ERH holds for `Z_k`. -/
theorem erh_descends_of_dedekind_quotient
    {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    {g Zk ZK : ℂ → ℂ} (hg : Differentiable ℂ g) (hZk : Differentiable ℂ Zk) (hZK : Differentiable ℂ ZK)
    (hgeq : ∀ s : ℂ, 1 < s.re → g s * NumberField.dedekindZeta k s = NumberField.dedekindZeta K s)
    (hZkeq : ∀ s : ℂ, 1 < s.re → Zk s = (s - 1) * NumberField.dedekindZeta k s)
    (hZKeq : ∀ s : ℂ, 1 < s.re → ZK s = (s - 1) * NumberField.dedekindZeta K s)
    (hZK_zeros : ∀ s : ℂ, 0 < s.re → ZK s = 0 → s.re = 1 / 2) :
    ∀ s : ℂ, 0 < s.re → Zk s = 0 → s.re = 1 / 2 := by
  have hmul : ∀ s : ℂ, g s * Zk s = ZK s :=
    entire_eq_of_eqOn_re_gt_one (hg.mul hZk) hZK fun s hs => by
      rw [hZkeq s hs, hZKeq s hs, ← mul_assoc, mul_comm (g s) (s - 1), mul_assoc, hgeq s hs]
  intro s hs_pos hZks
  have hZKs : ZK s = 0 := by rw [← hmul s, hZks, mul_zero]
  exact hZK_zeros s hs_pos hZKs

/-- **Uniqueness of the local Artin Euler factor**:
In a Galois extension `L / K` of number fields, any `P` satisfying `ArtinLSeries.IsEulerFactor ρ v P`
equals `eulerPoly ρ fd` for any fixed `FrobData K L v`. -/
theorem isEulerFactor_eq_eulerPoly {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    {v : HeightOneSpectrum (𝓞 K)} (fd : FrobData K L v)
    {P : ℂ → ℂ} (hP : IsEulerFactor ρ v P) :
    P = eulerPoly ρ fd := by
  have : Algebra.IsInvariant (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) := galois_isInvariant_ringOfIntegers K L
  obtain ⟨Q, hQprime, hQover, σ, hFrob, A, hA, hPdet⟩ := hP
  -- Choose `τ : L ≃ₐ[K] L` with `Q = τ • fd.Q`
  have hunder : fd.Q.under (𝓞 K) = Q.under (𝓞 K) := fd.hQover.trans hQover.symm
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) fd.Q Q hunder
  -- `τ * fd.σ * τ⁻¹` is also an arithmetic Frobenius at `Q`
  have hFrob_conj : IsArithFrobAt (𝓞 K) (τ * fd.σ * τ⁻¹) Q := by
    rw [hτ]
    exact fd.isArithFrobAt.conj τ
  have hFrob_σ : IsArithFrobAt (𝓞 K) σ Q := by
    intro x
    have hx := hFrob x
    change σ • x - x ^ Nat.card (𝓞 K ⧸ Q.comap (algebraMap (𝓞 K) (𝓞 L))) ∈ Q
    rwa [hQover]
  have hdiff_inertia : σ * (τ * fd.σ * τ⁻¹)⁻¹ ∈ Q.inertia (L ≃ₐ[K] L) :=
    hFrob_σ.mul_inv_mem_inertia hFrob_conj
  -- `ρ τ` induces a linear equivalence `inertiaInvariants ρ fd.Q ≃ₗ[ℂ] inertiaInvariants ρ Q`
  have hconj_in : ∀ g ∈ fd.Q.inertia (L ≃ₐ[K] L), τ * g * τ⁻¹ ∈ Q.inertia (L ≃ₐ[K] L) := by
    intro g hg x
    change (τ * g * τ⁻¹) • x - x ∈ Q
    rw [hτ, Ideal.pointwise_smul_eq_comap, Ideal.mem_comap]
    have h1 : g • (τ⁻¹ • x) - τ⁻¹ • x ∈ fd.Q := hg (τ⁻¹ • x)
    have h2 : (MulSemiringAction.toRingAut (L ≃ₐ[K] L) (𝓞 L) τ).symm ((τ * g * τ⁻¹) • x - x) =
        g • (τ⁻¹ • x) - τ⁻¹ • x := by
      change τ⁻¹ • ((τ * g * τ⁻¹) • x - x) = g • (τ⁻¹ • x) - τ⁻¹ • x
      rw [smul_sub, ← mul_smul, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_smul]
    rwa [h2]
  have hconj_out : ∀ g ∈ Q.inertia (L ≃ₐ[K] L), τ⁻¹ * g * τ ∈ fd.Q.inertia (L ≃ₐ[K] L) := by
    intro g hg x
    have h1 : g • (τ • x) - τ • x ∈ Q := hg (τ • x)
    rw [hτ, Ideal.pointwise_smul_eq_comap, Ideal.mem_comap] at h1
    have h2 : (MulSemiringAction.toRingAut (L ≃ₐ[K] L) (𝓞 L) τ).symm (g • (τ • x) - τ • x) =
        (τ⁻¹ * g * τ) • x - x := by
      change τ⁻¹ • (g • (τ • x) - τ • x) = (τ⁻¹ * g * τ) • x - x
      rw [smul_sub, inv_smul_smul, ← mul_smul, ← mul_smul, mul_assoc]
    rwa [h2] at h1
  let e : inertiaInvariants ρ fd.Q ≃ₗ[ℂ] inertiaInvariants ρ Q :=
    { toFun := fun x => ⟨ρ τ x.1, fun ⟨g, hg⟩ => by
        have hx : ρ (τ⁻¹ * g * τ) x.1 = x.1 := x.2 ⟨τ⁻¹ * g * τ, hconj_out g hg⟩
        change ρ g (ρ τ x.1) = ρ τ x.1
        calc ρ g (ρ τ x.1) = ρ (g * τ) x.1 := by rw [map_mul, mul_apply_eq_comp]
          _ = ρ (τ * (τ⁻¹ * g * τ)) x.1 := by group
          _ = ρ τ (ρ (τ⁻¹ * g * τ) x.1) := by rw [map_mul, mul_apply_eq_comp]
          _ = ρ τ x.1 := by rw [hx]⟩
      invFun := fun y => ⟨ρ τ⁻¹ y.1, fun ⟨g, hg⟩ => by
        have hy : ρ (τ * g * τ⁻¹) y.1 = y.1 := y.2 ⟨τ * g * τ⁻¹, hconj_in g hg⟩
        change ρ g (ρ τ⁻¹ y.1) = ρ τ⁻¹ y.1
        calc ρ g (ρ τ⁻¹ y.1) = ρ (g * τ⁻¹) y.1 := by rw [map_mul, mul_apply_eq_comp]
          _ = ρ (τ⁻¹ * (τ * g * τ⁻¹)) y.1 := by group
          _ = ρ τ⁻¹ (ρ (τ * g * τ⁻¹) y.1) := by rw [map_mul, mul_apply_eq_comp]
          _ = ρ τ⁻¹ y.1 := by rw [hy]⟩
      left_inv := fun x => Subtype.ext (by
        change ρ τ⁻¹ (ρ τ x.1) = x.1
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self])
      right_inv := fun y => Subtype.ext (by
        change ρ τ (ρ τ⁻¹ y.1) = y.1
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self])
      map_add' := fun x₁ x₂ => Subtype.ext (map_add (ρ τ) x₁.1 x₂.1)
      map_smul' := fun c x => Subtype.ext (map_smul (ρ τ) c x.1) }
  -- `A` equals `e ∘ frobEnd ρ fd ∘ e⁻¹` because `σ` and `τ * fd.σ * τ⁻¹` differ by `Q.inertia`
  have hA_conj : A = e.toLinearMap ∘ₗ frobEnd ρ fd ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext; intro y; apply Subtype.ext
    rw [hA y]
    change ρ σ y.1 = ρ τ (ρ fd.σ (ρ τ⁻¹ y.1))
    have hτ_eq : ρ τ (ρ fd.σ (ρ τ⁻¹ y.1)) = ρ (τ * fd.σ * τ⁻¹) y.1 := by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    rw [hτ_eq]
    have hγ := y.2 ⟨σ * (τ * fd.σ * τ⁻¹)⁻¹, hdiff_inertia⟩
    change ρ (σ * (τ * fd.σ * τ⁻¹)⁻¹) y.1 = y.1 at hγ
    -- Apply `ρ (τ * fd.σ * τ⁻¹)`? No: `σ = (σ * (τ*fd.σ*τ⁻¹)⁻¹) * (τ * fd.σ * τ⁻¹)`,
    -- and `(τ * fd.σ * τ⁻¹) y ∈ inertiaInvariants ρ Q`!
    have hmem : ρ (τ * fd.σ * τ⁻¹) y.1 ∈ inertiaInvariants ρ Q := by
      have h1 : (e (frobEnd ρ fd (e.symm y))).1 = ρ (τ * fd.σ * τ⁻¹) y.1 := hτ_eq
      rw [← h1]
      exact (e (frobEnd ρ fd (e.symm y))).2
    have hfix : ρ (σ * (τ * fd.σ * τ⁻¹)⁻¹) (ρ (τ * fd.σ * τ⁻¹) y.1) = ρ (τ * fd.σ * τ⁻¹) y.1 :=
      hmem ⟨σ * (τ * fd.σ * τ⁻¹)⁻¹, hdiff_inertia⟩
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right] at hfix
    exact hfix
  funext z
  rw [hPdet z, eulerPoly, hA_conj]
  have h1 : 1 - z • (e.toLinearMap ∘ₗ frobEnd ρ fd ∘ₗ e.symm.toLinearMap) =
      e.toLinearMap ∘ₗ (1 - z • frobEnd ρ fd) ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext; intro y; apply Subtype.ext
    change y.1 - z • (e (frobEnd ρ fd (e.symm y))).1 =
      (e (e.symm y - z • frobEnd ρ fd (e.symm y))).1
    rw [map_sub, map_smul, LinearEquiv.apply_symm_apply]
    rfl
  rw [h1, LinearMap.det_conj]

/-- **Artin-GRH from ERH + Artin Holomorphy**:
Assuming both `ExtendedRiemannHypothesis.Statement` and `ArtinHolomorphy.Statement`,
for EVERY Galois extension `L / K` of number fields, EVERY nontrivial irreducible non-trivial-action
complex representation `ρ : Representation ℂ (L ≃ₐ[K] L) V`, and EVERY valid Euler factor family
`P` (`∀ v, IsEulerFactor ρ v (P v)`), ANY entire Artin L-function `f` matching the Euler product
of `P` on `1 < s.re` satisfies the Generalized Riemann Hypothesis: all zeros of `f` in `Re(s) > 0`
lie on the critical line `Re(s) = 1 / 2` (and `f` exists!). -/
theorem artin_grh_of_erh_and_artin
    (hERH : ExtendedRiemannHypothesis.Statement)
    (hArtin : ArtinHolomorphy.Statement) :
    ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
      [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nontrivial V →
      (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∃ g, ρ g ≠ 1) →
      ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
        (∃ f : ℂ → ℂ, Differentiable ℂ f ∧
          (∀ s : ℂ, 1 < s.re →
            HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)) ∧
          (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2)) ∧
        (∀ f : ℂ → ℂ, Differentiable ℂ f →
          (∀ s : ℂ, 1 < s.re →
            HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)) →
          ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) := by
  classical
  intro K L _ _ _ _ _ _ V _ _ _ ρ hnt hirred hnonid P hP
  -- First show that ANY entire `f` matching the Euler product of `P` on `1 < s.re` satisfies GRH
  have hGRH_all : ∀ f : ℂ → ℂ, Differentiable ℂ f →
      (∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)) →
      ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2 := by
    intro f hf_diff hf_prod
    let G := L ≃ₐ[K] L
    have : Fintype G := Fintype.ofFinite _
    -- Embed `V` `G`-equivariantly into the regular representation `G → ℂ`
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    let B := Module.Basis.ofVectorSpace ℂ V
    have hcoord_ne : ∃ i, B.repr v₀ i ≠ 0 := by
      by_contra h
      push Not at h
      apply hv₀
      exact B.repr.injective (Finsupp.ext fun i => by simpa using h i)
    obtain ⟨i₀, hi₀⟩ := hcoord_ne
    let dualF : V →ₗ[ℂ] ℂ := (B.repr v₀ i₀)⁻¹ • B.coord i₀
    have hdualF : dualF v₀ = 1 := by
      change (B.repr v₀ i₀)⁻¹ * B.repr v₀ i₀ = 1
      exact inv_mul_cancel₀ hi₀
    let Ψ : V →ₗ[ℂ] (G → ℂ) :=
      { toFun := fun v g => dualF (ρ g⁻¹ v)
        map_add' := fun v₁ v₂ => funext fun g => by simp
        map_smul' := fun c v => funext fun g => by simp }
    have hΨ_equiv : ∀ (g : G) (v : V), Ψ (ρ g v) = permRep G G g (Ψ v) := by
      intro g v
      funext h
      change dualF (ρ h⁻¹ (ρ g v)) = dualF (ρ (g⁻¹ * h)⁻¹ v)
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_inv]
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]
      have hker_inv : ∀ g : G, ∀ x ∈ LinearMap.ker Ψ, ρ g x ∈ LinearMap.ker Ψ := by
        intro g x hx
        rw [LinearMap.mem_ker] at hx ⊢
        rw [hΨ_equiv, hx, map_zero]
      rcases hirred (LinearMap.ker Ψ) hker_inv with hbot | htop
      · intro x hx
        rw [← Submodule.mem_bot (R := ℂ), ← hbot]
        exact hx
      · exfalso
        have hv0_ker : v₀ ∈ LinearMap.ker Ψ := by rw [htop]; trivial
        have h1 := congrFun (LinearMap.mem_ker.mp hv0_ker) (1 : G)
        change dualF (ρ 1⁻¹ v₀) = 0 at h1
        rw [inv_one, map_one, one_apply_eq_self, hdualF] at h1
        exact one_ne_zero h1
    -- `V` has no nonzero `G`-invariants (since `V` is irreducible and `∃ g, ρ g ≠ 1`)
    have hV_noinv : ∀ v : V, (∀ g : G, ρ g v = v) → v = 0 := by
      let Vinv : Submodule ℂ V :=
        { carrier := {v | ∀ g : G, ρ g v = v}
          add_mem' := fun {a b} ha hb g => by rw [map_add, ha g, hb g]
          zero_mem' := fun g => map_zero _
          smul_mem' := fun c {a} ha g => by rw [map_smul, ha g] }
      have hVinv_inv : ∀ g : G, ∀ x ∈ Vinv, ρ g x ∈ Vinv := fun g x hx h => by
        rw [hx g]; exact hx h
      rcases hirred Vinv hVinv_inv with hbot | htop
      · intro v hv
        have : v ∈ Vinv := hv
        rw [hbot, Submodule.mem_bot] at this
        exact this
      · exfalso
        obtain ⟨g, hg⟩ := hnonid
        apply hg
        apply LinearMap.ext
        intro v
        have hv : v ∈ Vinv := by rw [htop]; trivial
        exact hv g
    -- Embed `V × ℂ` `G`-equivariantly and injectively into `G → ℂ` via `(v, c) ↦ Ψ v + const c`
    let ρReg := permRep G G
    let ρVC := prodRep ρ (Representation.trivial ℂ G ℂ)
    let Φ : (V × ℂ) →ₗ[ℂ] (G → ℂ) :=
      { toFun := fun p g => Ψ p.1 g + p.2
        map_add' := fun p₁ p₂ => funext fun g => by
          change Ψ (p₁.1 + p₂.1) g + (p₁.2 + p₂.2) = (Ψ p₁.1 g + p₁.2) + (Ψ p₂.1 g + p₂.2)
          rw [map_add, Pi.add_apply]
          ring
        map_smul' := fun c p => funext fun g => by
          change Ψ (c • p.1) g + c * p.2 = c * (Ψ p.1 g + p.2)
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
          ring }
    have hΦ_equiv : ∀ (g : G) (p : V × ℂ), Φ (ρVC g p) = ρReg g (Φ p) := by
      intro g ⟨v, c⟩
      funext h
      change Ψ (ρ g v) h + c = Ψ v (g⁻¹ * h) + c
      rw [hΨ_equiv]
      rfl
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨v, c⟩ h0
      have hΨv : ∀ g : G, Ψ v g = -c := fun g => eq_neg_of_add_eq_zero_left (congrFun h0 g)
      have hv_fix : ∀ g : G, ρ g v = v := fun g => hΨ_inj (by
        rw [hΨ_equiv]
        funext h
        change Ψ v (g⁻¹ * h) = Ψ v h
        rw [hΨv, hΨv])
      have hv0 : v = 0 := hV_noinv v hv_fix
      have hc0 : c = 0 := by
        have h1 := hΨv 1
        rw [hv0, map_zero] at h1
        exact neg_eq_zero.mp h1.symm
      exact Prod.ext hv0 hc0
    -- Take a `G`-equivariant complement `W` of `range Φ` in `G → ℂ`; since constants lie in `range Φ`, `W^G = 0`
    let U : Submodule ℂ (G → ℂ) := LinearMap.range Φ
    have hU_inv : ∀ g : G, ∀ x ∈ U, ρReg g x ∈ U := by
      rintro g _ ⟨p, rfl⟩
      exact ⟨ρVC g p, hΦ_equiv g p⟩
    let eU : (V × ℂ) ≃ₗ[ℂ] ↥U := LinearEquiv.ofInjective Φ hΦ_inj
    have heU : ∀ (g : G) (p : V × ℂ), eU (ρVC g p) = restrictRep ρReg U hU_inv g (eU p) :=
      fun g p => Subtype.ext (hΦ_equiv g p)
    obtain ⟨W, hW_inv, hcompl, eReg, heReg⟩ := exists_equivariant_compl ρReg U hU_inv
    have hW_noinv : ∀ w : W, (∀ g : G, restrictRep ρReg W hW_inv g w = w) → w = 0 := by
      intro w hw
      have hconst : ∀ g : G, w.1 g = w.1 1 := by
        intro g
        have hact := congrFun (congrArg Subtype.val (hw g)) g
        change w.1 (g⁻¹ * g) = w.1 g at hact
        rw [inv_mul_cancel] at hact
        exact hact.symm
      have hwU : w.1 ∈ U := ⟨(0, w.1 1), funext fun g => by
        change Ψ 0 g + w.1 1 = w.1 g
        rw [map_zero, Pi.zero_apply, zero_add, hconst g]⟩
      have hwBot : w.1 ∈ U ⊓ W := ⟨hwU, w.2⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hwBot
      exact Subtype.ext hwBot
    -- Identify `G → ℂ` with the coset permutation representation for `K' = ⊤ : IntermediateField K L`
    let topF : IntermediateField K L := ⊤
    have : NumberField topF := by
      have : FiniteDimensional ℚ topF :=
        Module.Finite.of_injective (IsScalarTower.toAlgHom ℚ topF L).toLinearMap Subtype.val_injective
      exact ⟨⟩
    have htop_fix : topF.fixingSubgroup = ⊥ := by
      ext g
      simp only [IntermediateField.mem_fixingSubgroup_iff, Subgroup.mem_bot]
      constructor
      · intro hg; ext x; exact hg x trivial
      · rintro rfl x _; rfl
    let eCoset : G ≃ (G ⧸ topF.fixingSubgroup) :=
      { toFun := QuotientGroup.mk
        invFun := Quotient.lift id (fun g₁ g₂ hrel => by
          have h1 : g₁⁻¹ * g₂ ∈ topF.fixingSubgroup := QuotientGroup.leftRel_apply.mp hrel
          rw [htop_fix, Subgroup.mem_bot] at h1
          exact inv_mul_eq_one.mp h1)
        left_inv := fun _ => rfl
        right_inv := fun x => Quotient.inductionOn' x fun _ => rfl }
    let eRegTop : (G → ℂ) ≃ₗ[ℂ] ((G ⧸ topF.fixingSubgroup) → ℂ) :=
      LinearEquiv.funCongrLeft ℂ ℂ eCoset.symm
    have heRegTop : ∀ (g : G) (φ : G → ℂ),
        eRegTop (ρReg g φ) = permRep G (G ⧸ topF.fixingSubgroup) g (eRegTop φ) := by
      intro g φ
      funext x
      refine Quotient.inductionOn' x fun h => rfl
    let eTopL : ↥topF ≃+* L :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    -- Apply Artin holomorphy to `W` and multiply Euler products
    let fd : ∀ v : HeightOneSpectrum (𝓞 K), FrobData K L v := chooseFrobData K L
    obtain ⟨hW_fn, hW_diff, hW_prod⟩ :=
      exists_entire_artinL_of_no_invariants hArtin fd (restrictRep ρReg W hW_inv) hW_noinv
    -- Relate `f * (dedekindZeta K * hW_fn)` to `dedekindZeta L` on `1 < s.re`
    have hprod_eq : ∀ s : ℂ, 1 < s.re →
        f s * (NumberField.dedekindZeta K s * hW_fn s) = NumberField.dedekindZeta L s := by
      intro s hs
      have hP_eq : ∀ v, P v = eulerPoly ρ (fd v) := fun v => isEulerFactor_eq_eulerPoly ρ (fd v) (hP v)
      have hprod_K := dedekindZeta_eulerProduct_hasProd K hs
      have hprod_top := hasProd_eulerPoly_permRep_cosets topF fd hs
      have hprod_LHS := (hf_prod s hs).mul (hprod_K.mul (hW_prod s hs))
      have heq_fac : (fun v : HeightOneSpectrum (𝓞 K) =>
          (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
            ((1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ *
              (eulerPoly (restrictRep ρReg W hW_inv) (fd v) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)) =
          (fun v : HeightOneSpectrum (𝓞 K) =>
            (eulerPoly (permRep G (G ⧸ topF.fixingSubgroup)) (fd v)
              ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) := by
        ext v
        let z : ℂ := (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
        have hpoly :
            P v z * ((1 - z) * eulerPoly (restrictRep ρReg W hW_inv) (fd v) z) =
            eulerPoly (permRep G (G ⧸ topF.fixingSubgroup)) (fd v) z := by
          have h0 := congrFun (hP_eq v) z
          have h1 := eulerPoly_trivial (fd v) z
          have h2 := eulerPoly_prod ρ (Representation.trivial ℂ G ℂ) (fd v) z
          have h3 := eulerPoly_congr eU heU (fd v) z
          have h4 := eulerPoly_prod (restrictRep ρReg U hU_inv) (restrictRep ρReg W hW_inv) (fd v) z
          have h5 := eulerPoly_congr eReg heReg (fd v) z
          have h6 := eulerPoly_congr eRegTop heRegTop (fd v) z
          calc P v z * ((1 - z) * eulerPoly (restrictRep ρReg W hW_inv) (fd v) z)
              = (eulerPoly ρ (fd v) z * eulerPoly (Representation.trivial ℂ G ℂ) (fd v) z) *
                  eulerPoly (restrictRep ρReg W hW_inv) (fd v) z := by
                  rw [h0, ← h1, mul_assoc]
            _ = eulerPoly ρVC (fd v) z * eulerPoly (restrictRep ρReg W hW_inv) (fd v) z := by
                  rw [← h2]
            _ = eulerPoly (restrictRep ρReg U hU_inv) (fd v) z *
                  eulerPoly (restrictRep ρReg W hW_inv) (fd v) z := by
                  rw [h3]
            _ = eulerPoly (prodRep (restrictRep ρReg U hU_inv) (restrictRep ρReg W hW_inv)) (fd v) z := h4.symm
            _ = eulerPoly ρReg (fd v) z := h5.symm
            _ = eulerPoly (permRep G (G ⧸ topF.fixingSubgroup)) (fd v) z := h6
        change (P v z)⁻¹ * ((1 - z)⁻¹ * (eulerPoly (restrictRep ρReg W hW_inv) (fd v) z)⁻¹) =
          (eulerPoly (permRep G (G ⧸ topF.fixingSubgroup)) (fd v) z)⁻¹
        rw [← mul_inv, ← mul_inv, hpoly]
      rw [heq_fac] at hprod_LHS
      rw [← dedekindZeta_eq_of_ringEquiv eTopL s]
      exact hprod_LHS.unique hprod_top
    -- Apply ERH to `K` and `L`, and extend the product identity to all of `ℂ`
    obtain ⟨ZK, hZK_diff, hZK_eq, _⟩ := hERH K
    obtain ⟨ZL, hZL_diff, hZL_eq, hZL_zeros⟩ := hERH L
    have hglobal : ∀ s : ℂ, f s * (ZK s * hW_fn s) = ZL s :=
      entire_eq_of_eqOn_re_gt_one (hf_diff.mul (hZK_diff.mul hW_diff)) hZL_diff fun s hs => by
        rw [hZK_eq s hs, hZL_eq s hs, ← hprod_eq s hs]
        ring
    intro s hs_pos hfs
    have hZLs : ZL s = 0 := by rw [← hglobal s, hfs, zero_mul]
    exact hZL_zeros s hs_pos hZLs
  obtain ⟨f, hf_diff, hf_prod⟩ := (hArtin K L V ρ hnt hirred hnonid).2 P hP
  exact ⟨⟨f, hf_diff, hf_prod, hGRH_all f hf_diff hf_prod⟩, hGRH_all⟩

end ERHCorollaries

end Reductions.Analytic

import StatementsOnly.ExtendedRiemannHypothesis
import StatementsOnly.DedekindConjecture
import StatementsOnly.ArtinHolomorphy
import StatementsOnly.ClassGroupsAndFields
import StatementsOnly.SerreUniformityQuestion

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Track 2 Formal Audit Witnesses & Bridges — Shard A

Zero-`sorry`, zero-custom-axiom audit theorems for the 5 Shard A files:
1. `StatementsOnly.ExtendedRiemannHypothesis`
2. `StatementsOnly.DedekindConjecture`
3. `StatementsOnly.ArtinHolomorphy`
4. `StatementsOnly.ClassGroupsAndFields`
5. `StatementsOnly.SerreUniformityQuestion`
-/

namespace Audit.ShardA

/-! ## 1. ExtendedRiemannHypothesis -/

section ERH

/-- The entire analytic continuation `Z` in `ExtendedRiemannHypothesis.Statement`
is uniquely determined on all of `ℂ` by its values on `{s : ℂ | 1 < s.re}`. -/
theorem erh_Z_unique (F : Type) [Field F] [NumberField F] (Z₁ Z₂ : ℂ → ℂ)
    (h₁ : Differentiable ℂ Z₁) (h₂ : Differentiable ℂ Z₂)
    (heq₁ : ∀ s : ℂ, 1 < s.re → Z₁ s = (s - 1) * NumberField.dedekindZeta F s)
    (heq₂ : ∀ s : ℂ, 1 < s.re → Z₂ s = (s - 1) * NumberField.dedekindZeta F s) :
    Z₁ = Z₂ := by
  have hA₁ : AnalyticOnNhd ℂ Z₁ Set.univ :=
    h₁.differentiableOn.analyticOnNhd isOpen_univ
  have hA₂ : AnalyticOnNhd ℂ Z₂ Set.univ :=
    h₂.differentiableOn.analyticOnNhd isOpen_univ
  have hev : Z₁ =ᶠ[nhds (2 : ℂ)] Z₂ := by
    have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {s : ℂ | (1 : ℝ) < s.re} := by norm_num
    filter_upwards [hopen.mem_nhds hmem] with s hs
    rw [heq₁ s hs, heq₂ s hs]
  funext s
  exact hA₁.eqOn_of_preconnected_of_eventuallyEq hA₂ isPreconnected_univ (Set.mem_univ (2 : ℂ)) hev
    (Set.mem_univ s)

/-- Helper: For every `n ≠ 0`, there is a unique ideal of `𝓞 ℚ` of absolute norm `n`. -/
theorem card_rat_ideals_absNorm_eq {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (NumberField.RingOfIntegers ℚ) // Ideal.absNorm I = n} = 1 := by
  have hfin : Module.finrank ℤ (NumberField.RingOfIntegers ℚ) = 1 := by
    simpa using NumberField.RingOfIntegers.rank ℚ
  have hspan_norm : Ideal.absNorm (Ideal.span {(n : NumberField.RingOfIntegers ℚ)}) = n := by
    rw [Ideal.absNorm_span_natCast, hfin, pow_one]
  have : IsPrincipalIdealRing (NumberField.RingOfIntegers ℚ) :=
    IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm.toRingHom
      Rat.ringOfIntegersEquiv.symm.surjective
  have : Unique {I : Ideal (NumberField.RingOfIntegers ℚ) // Ideal.absNorm I = n} :=
    { default := ⟨Ideal.span {(n : NumberField.RingOfIntegers ℚ)}, hspan_norm⟩
      uniq := fun ⟨I, hI⟩ => by
        ext1
        have hle : Ideal.span {(n : NumberField.RingOfIntegers ℚ)} ≤ I := by
          rw [← hI]
          exact Ideal.span_singleton_absNorm_le I
        obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal I
        have hdvd : a ∣ (n : NumberField.RingOfIntegers ℚ) :=
          Ideal.span_singleton_le_span_singleton.mp hle
        obtain ⟨b, hb⟩ := hdvd
        have hmul : Ideal.span {(n : NumberField.RingOfIntegers ℚ)} =
            Ideal.span {a} * Ideal.span {b} := by
          rw [Ideal.span_singleton_mul_span_singleton, ← hb]
        have hbnorm : Ideal.absNorm (Ideal.span {b}) = 1 := by
          have h1 : n = n * Ideal.absNorm (Ideal.span {b}) := by
            calc n = Ideal.absNorm (Ideal.span {(n : NumberField.RingOfIntegers ℚ)}) := hspan_norm.symm
              _ = Ideal.absNorm (Ideal.span {a} * Ideal.span {b}) := by rw [hmul]
              _ = Ideal.absNorm (Ideal.span {a}) * Ideal.absNorm (Ideal.span {b}) := map_mul _ _ _
              _ = n * Ideal.absNorm (Ideal.span {b}) := by rw [hI]
          exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) (by omega)
        have hbtop : Ideal.span {b} = ⊤ := Ideal.absNorm_eq_one_iff.mp hbnorm
        change Ideal.span {a} = Ideal.span {(n : NumberField.RingOfIntegers ℚ)}
        rw [hmul, hbtop, Ideal.mul_top] }
  exact Nat.card_unique

/-- For `1 < s.re`, `NumberField.dedekindZeta ℚ s` agrees with Mathlib's `riemannZeta s`. -/
theorem dedekindZeta_rat_eq_riemannZeta (s : ℂ) (hs : 1 < s.re) :
    NumberField.dedekindZeta ℚ s = riemannZeta s := by
  rw [NumberField.dedekindZeta, LSeries, zeta_eq_tsum_one_div_nat_cpow hs]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs)]
  · simp [LSeries.term_of_ne_zero hn, card_rat_ideals_absNorm_eq hn, one_div]

/-- **Textbook-equivalence bridge:** `ExtendedRiemannHypothesis.Statement`
directly implies Mathlib's official `RiemannHypothesis`. -/
theorem erh_implies_riemannHypothesis :
    ExtendedRiemannHypothesis.Statement → RiemannHypothesis := by
  intro hERH
  obtain ⟨Z, hZdiff, hZeq, hZzeros⟩ := hERH ℚ
  have hZ_compl : ∀ s : ℂ, s ≠ 1 → Z s = (s - 1) * riemannZeta s := by
    have hA₁ : AnalyticOnNhd ℂ Z ({1}ᶜ : Set ℂ) :=
      (hZdiff.differentiableOn.mono (Set.subset_univ _)).analyticOnNhd isOpen_compl_singleton
    have hA₂ : AnalyticOnNhd ℂ (fun s : ℂ => (s - 1) * riemannZeta s) ({1}ᶜ : Set ℂ) :=
      ((analyticOnNhd_id.sub analyticOnNhd_const).mul analyticOn_riemannZeta)
    have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
    have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
    have hev : Z =ᶠ[nhds (2 : ℂ)] (fun s : ℂ => (s - 1) * riemannZeta s) := by
      have hopen : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hmem : (2 : ℂ) ∈ {s : ℂ | (1 : ℝ) < s.re} := by norm_num
      filter_upwards [hopen.mem_nhds hmem] with s hs
      rw [hZeq s hs, dedekindZeta_rat_eq_riemannZeta s hs]
    intro s hs
    exact hA₁.eqOn_of_preconnected_of_eventuallyEq hA₂ hconn h2 hev hs
  intro s hs0 hntriv hs1
  by_cases hpos : 0 < s.re
  · apply hZzeros s hpos
    rw [hZ_compl s hs1, hs0, mul_zero]
  · exfalso
    have hs_re : s.re ≤ 0 := not_lt.mp hpos
    have hs_ne0 : s ≠ 0 := by
      intro h0
      subst h0
      rw [riemannZeta_zero] at hs0
      norm_num at hs0
    set w : ℂ := 1 - s
    have hw_re : 1 ≤ w.re := by
      simp [w]
      linarith
    have hw_ne_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := by
      intro n hwn
      have : w.re = -(n : ℝ) := by simpa using congrArg Complex.re hwn
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne1 : w ≠ 1 := by
      intro hw1
      apply hs_ne0
      linear_combination -hw1
    have hfe := riemannZeta_one_sub hw_ne_neg hw_ne1
    have h1w : 1 - w = s := by simp [w]
    rw [h1w, hs0] at hfe
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    have hpi_ne : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero]
      · exact Complex.exp_ne_zero _
      · exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hGam : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hZw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw_re
    have hcos : Complex.cos (Real.pi * w / 2) = 0 := by
      have hmul : 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
          Complex.cos (Real.pi * w / 2) * riemannZeta w = 0 := hfe.symm
      rcases mul_eq_zero.mp hmul with hmul | hZw0
      · rcases mul_eq_zero.mp hmul with hmul | hcos0
        · rcases mul_eq_zero.mp hmul with hmul | hGam0
          · rcases mul_eq_zero.mp hmul with h2 | hpi
            · exact absurd h2 h2ne
            · exact absurd hpi hpi_ne
          · exact absurd hGam0 hGam
        · exact hcos0
      · exact absurd hZw0 hZw
    rw [Complex.cos_eq_zero_iff] at hcos
    obtain ⟨k, hk⟩ := hcos
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hw_eq : w = 2 * (k : ℂ) + 1 := by
      have hmul2 : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
        linear_combination 2 * hk
      exact mul_left_cancel₀ hpi0 hmul2
    have hs_eq : s = -2 * (k : ℂ) := by
      linear_combination -hw_eq
    have hk_pos : 0 < k := by
      have hk_re : s.re = -2 * (k : ℝ) := by
        simpa using congrArg Complex.re hs_eq
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by linarith
      have hk_ne0 : k ≠ 0 := by
        intro hk0
        apply hs_ne0
        simp [hs_eq, hk0]
      have : (0 : ℤ) ≤ k := by exact_mod_cast hk_nonneg
      omega
    refine hntriv ⟨(k - 1).toNat, ?_⟩
    have hk_cast : ((k - 1).toNat : ℤ) + 1 = k := by omega
    have hk_castC : (((k - 1).toNat : ℂ) + 1) = (k : ℂ) := by
      exact_mod_cast hk_cast
    rw [hk_castC, hs_eq]

end ERH

/-! ## 2. DedekindConjecture -/

section Dedekind

/-- Non-vacuity witness for `DedekindConjecture.Quotient` in the degree-1 case `K = k`. -/
theorem dedekind_quotient_refl (k : Type) [Field k] [NumberField k] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * NumberField.dedekindZeta k s = NumberField.dedekindZeta k s :=
  ⟨fun _ => 1, differentiable_const 1, fun _ _ => one_mul _⟩

/-- Non-vacuity witness for `DedekindConjecture.Compositum`:
for any finite subfields `K, M ⊆ AlgebraicClosure ℚ`, the typeclass hypotheses
`[NumberField ↥(K ⊔ M)]` and `[NumberField ↥(K ⊓ M)]` are always constructible. -/
theorem dedekind_compositum_instances (K M : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField K] [NumberField M] :
    Nonempty (NumberField ↥(K ⊔ M)) ∧ Nonempty (NumberField ↥(K ⊓ M)) := by
  have hsup : FiniteDimensional ℚ ↥(K ⊔ M) := IntermediateField.finiteDimensional_sup K M
  have hinf : FiniteDimensional ℚ ↥(K ⊓ M) :=
    FiniteDimensional.of_injective
      (IntermediateField.inclusion (inf_le_left : K ⊓ M ≤ K)).toLinearMap
      (fun _ _ h => Subtype.ext (congrArg (fun z : K => (z : AlgebraicClosure ℚ)) h))
  exact ⟨⟨@NumberField.mk _ _ inferInstance hsup⟩, ⟨@NumberField.mk _ _ inferInstance hinf⟩⟩

/-- Non-vacuity witness for `DedekindConjecture.Compositum` when `K = M`. -/
theorem dedekind_compositum_refl (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField K] [NumberField ↥(K ⊔ K)] [NumberField ↥(K ⊓ K)] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (NumberField.dedekindZeta K s * NumberField.dedekindZeta K s) =
          NumberField.dedekindZeta ↥(K ⊔ K) s * NumberField.dedekindZeta ↥(K ⊓ K) s := by
  refine ⟨fun _ => 1, differentiable_const 1, fun s _ => ?_⟩
  have hzeta : ∀ (A B : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField A] [NumberField B],
      A = B → NumberField.dedekindZeta A s = NumberField.dedekindZeta B s := by
    rintro A _ _ _ rfl
    rfl
  rw [one_mul, hzeta (K ⊔ K) K (sup_idem K), hzeta (K ⊓ K) K (inf_idem K)]

end Dedekind

/-! ## 3. ArtinHolomorphy -/

section Artin

/-- Confirm that `ArtinHolomorphy.lean`'s `module` + `@[expose] public section`
exposes `Statement` definitionally to downstream importers. -/
theorem artin_module_exposed :
    ArtinHolomorphy.Statement = ArtinHolomorphy.ArtinLSeries.ArtinConjecture :=
  rfl

/-- Every Euler factor polynomial `P` satisfying `IsEulerFactor ρ v P` satisfies `P 0 = 1`. -/
theorem artin_eulerFactor_eval_zero
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (P : ℂ → ℂ)
    (hP : ArtinHolomorphy.ArtinLSeries.IsEulerFactor ρ v P) :
    P 0 = 1 := by
  rcases hP with ⟨Q, _, _, σ, _, A, _, hdet⟩
  rw [hdet 0, zero_smul, sub_zero, map_one]

/-- Every 1-dimensional complex representation on `ℂ` is automatically irreducible
in the sense of `ArtinHolomorphy.ArtinLSeries.ArtinConjecture`. -/
theorem artin_one_dim_irred {G : Type} [Group G] (ρ : Representation ℂ G ℂ) :
    Nontrivial ℂ ∧
    (∀ W : Submodule ℂ ℂ, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) := by
  refine ⟨inferInstance, fun W _ => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    rw [Submodule.eq_top_iff']
    obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    intro y
    have hsmul : (y * x⁻¹) • x ∈ W := W.smul_mem (y * x⁻¹) hxW
    simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0] using hsmul

end Artin

/-! ## 4. ClassGroupsAndFields -/

section ClassGroups

open ClassGroupsAndFields

/-- Kernel check that `(1 / (g + 1) : ℝ)` and `(1 / (a : ℝ) + 1 / (g + 1))`
in `ClassGroupsAndFields.lean` elaborate as real division, NOT truncating `ℕ` division. -/
theorem classGroups_exponent_no_nat_trunc (a g : ℕ) :
    (1 / (g + 1) : ℝ) = (1 : ℝ) / ((g : ℝ) + 1) ∧
    (1 / (a : ℝ) + 1 / (g + 1)) = (1 : ℝ) / (a : ℝ) + (1 : ℝ) / ((g : ℝ) + 1) :=
  ⟨rfl, rfl⟩

/-- `CountingFields.AtMost` explicitly enforces `S.Finite`, preventing the
`Set.ncard = 0` infinite-set vacuity trap. -/
theorem classGroups_atMost_finite (S : Set CountingFields.Subfields) (x : ℝ)
    (h : CountingFields.AtMost S x) : S.Finite :=
  h.1

/-- Concrete witness: the base field `ℚ` (`⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)`)
has Malle index `0` for every `σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ`. -/
theorem classGroups_index_rat_eq_zero (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    CountingFields.index
      ⟨⊥, (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).symm.toLinearEquiv.finiteDimensional⟩
      σ = 0 := by
  unfold CountingFields.index
  have hsub : Subsingleton ((⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) →ₐ[ℚ] AlgebraicClosure ℚ) := by
    refine ⟨fun f g => ?_⟩
    ext ⟨x, hx⟩
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
    have hf : f ⟨algebraMap ℚ (AlgebraicClosure ℚ) q, hx⟩ = algebraMap ℚ (AlgebraicClosure ℚ) q :=
      f.commutes q
    have hg : g ⟨algebraMap ℚ (AlgebraicClosure ℚ) q, hx⟩ = algebraMap ℚ (AlgebraicClosure ℚ) q :=
      g.commutes q
    exact hf.trans hg.symm
  have hperm : (AlgEquiv.arrowCongr (AlgEquiv.refl : ↥(⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ≃ₐ[ℚ] _) σ) = 1 :=
    Subsingleton.elim _ _
  simp [hperm]

/-- Monotonicity of `AbcStatement.tower` in its second argument. -/
theorem tower_mono (h : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    AbcStatement.tower h x ≤ AbcStatement.tower h y := by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right (by norm_num) ih

/-- Helper bound: `fiveExponentialsConstant d g ≤ towerConst g` whenever `d ≤ g`. -/
theorem fiveExp_le_towerConst {d g : ℕ} (hdg : d ≤ g) :
    ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant d g ≤
      ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g := by
  unfold ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
    ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst
  rw [show AbcStatement.tower 6 ((g + 2) ^ 27) = AbcStatement.tower 5 (2 ^ ((g + 2) ^ 27)) from rfl]
  apply tower_mono 5
  have h1 : (g + 1) ^ 6 ≤ 2 ^ (6 * (g + 1)) := by
    calc (g + 1) ^ 6 ≤ (2 ^ (g + 1)) ^ 6 :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 6
      _ = 2 ^ ((g + 1) * 6) := (Nat.pow_mul 2 (g + 1) 6).symm
      _ = 2 ^ (6 * (g + 1)) := by ring_nf
  calc 2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6
      ≤ 2 ^ (7 * (g + 4) ^ 4) * 2 ^ (6 * (g + 1)) := by
        apply Nat.mul_le_mul
        · exact Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left (by omega) 4))
        · exact h1
    _ = 2 ^ (7 * (g + 4) ^ 4 + 6 * (g + 1)) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ ((g + 2) ^ 27) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have hbase : 2 ≤ g + 2 := by omega
        have hstep1 : 7 * (g + 4) ^ 4 + 6 * (g + 1) ≤ 7 * (2 * (g + 2)) ^ 4 + 6 * (g + 2) := by
          gcongr <;> omega
        have hstep2 : 7 * (2 * (g + 2)) ^ 4 + 6 * (g + 2) ≤ 118 * (g + 2) ^ 4 := by
          have : g + 2 ≤ (g + 2) ^ 4 := le_self_pow₀ (by omega) (by norm_num)
          nlinarith
        have hstep3 : 118 ≤ (g + 2) ^ 7 := by
          calc 118 ≤ 2 ^ 7 := by norm_num
            _ ≤ (g + 2) ^ 7 := Nat.pow_le_pow_left hbase 7
        have hstep4 : 118 * (g + 2) ^ 4 ≤ (g + 2) ^ 11 := by
          calc 118 * (g + 2) ^ 4 ≤ (g + 2) ^ 7 * (g + 2) ^ 4 :=
                Nat.mul_le_mul_right _ hstep3
            _ = (g + 2) ^ 11 := by ring
        calc 7 * (g + 4) ^ 4 + 6 * (g + 1) ≤ (g + 2) ^ 11 := le_trans hstep1 (le_trans hstep2 hstep4)
          _ ≤ (g + 2) ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)

/-- Helper bound for the class-group torsion constant:
`fiveExponentialsConstant ((d + 1) * l) g ≤ towerConst g` whenever `d ≤ g` and `l ≤ g`. -/
theorem fiveExp_torsion_le_towerConst {d l g : ℕ} (hdg : d ≤ g) (hlg : l ≤ g) :
    ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ((d + 1) * l) g ≤
      ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g := by
  unfold ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
    ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst
  rw [show AbcStatement.tower 6 ((g + 2) ^ 27) = AbcStatement.tower 5 (2 ^ ((g + 2) ^ 27)) from rfl]
  apply tower_mono 5
  have h1 : (g + 1) ^ 6 ≤ 2 ^ (6 * (g + 1)) := by
    calc (g + 1) ^ 6 ≤ (2 ^ (g + 1)) ^ 6 :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) 6
      _ = 2 ^ ((g + 1) * 6) := (Nat.pow_mul 2 (g + 1) 6).symm
      _ = 2 ^ (6 * (g + 1)) := by ring_nf
  have hdl : (d + 1) * l + 4 ≤ 2 * (g + 2) ^ 2 := by
    have : (d + 1) * l ≤ (g + 1) * g := Nat.mul_le_mul (by omega) hlg
    nlinarith
  calc 2 ^ (7 * ((d + 1) * l + 4) ^ 4) * (g + 1) ^ 6
      ≤ 2 ^ (7 * (2 * (g + 2) ^ 2) ^ 4) * 2 ^ (6 * (g + 1)) := by
        apply Nat.mul_le_mul
        · exact Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hdl 4))
        · exact h1
    _ = 2 ^ (7 * (2 * (g + 2) ^ 2) ^ 4 + 6 * (g + 1)) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ ((g + 2) ^ 27) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have hbase : 2 ≤ g + 2 := by omega
        have hstep1 : 7 * (2 * (g + 2) ^ 2) ^ 4 + 6 * (g + 1) ≤ 118 * (g + 2) ^ 8 := by
          have : g + 1 ≤ (g + 2) ^ 8 := le_trans (by omega) (le_self_pow₀ (by omega) (by norm_num))
          nlinarith
        have hstep2 : 118 ≤ (g + 2) ^ 7 := by
          calc 118 ≤ 2 ^ 7 := by norm_num
            _ ≤ (g + 2) ^ 7 := Nat.pow_le_pow_left hbase 7
        have hstep3 : 118 * (g + 2) ^ 8 ≤ (g + 2) ^ 15 := by
          calc 118 * (g + 2) ^ 8 ≤ (g + 2) ^ 7 * (g + 2) ^ 8 :=
                Nat.mul_le_mul_right _ hstep2
            _ = (g + 2) ^ 15 := by ring
        calc 7 * (2 * (g + 2) ^ 2) ^ 4 + 6 * (g + 1) ≤ (g + 2) ^ 15 := le_trans hstep1 hstep3
          _ ≤ (g + 2) ^ 27 := Nat.pow_le_pow_right (by omega) (by norm_num)

/-- `CountsFiveExponentials` strictly implies `countsSixExponentials`. -/
theorem classGroups_five_implies_six :
    ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials →
      ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials := by
  rintro ⟨hUnram, hDisc, hNear, hMalle, hTors⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g d hdg m hm
    obtain ⟨hfin, hcard⟩ := hUnram d g m hm
    refine ⟨hfin, le_trans hcard ?_⟩
    gcongr
    exact fiveExp_le_towerConst hdg
  · intro g d hdg D hD
    obtain ⟨hfin, hcard⟩ := hDisc d g D hD
    refine ⟨hfin, le_trans hcard ?_⟩
    gcongr
    exact fiveExp_le_towerConst hdg
  · intro g d hdg X hX
    obtain ⟨hfin, hcard⟩ := hNear d g X hX
    refine ⟨hfin, le_trans hcard ?_⟩
    gcongr
    exact fiveExp_le_towerConst hdg
  · intro g d a hdg ha X hX
    obtain ⟨hfin, hcard⟩ := hMalle d a g ha X hX
    refine ⟨hfin, le_trans hcard ?_⟩
    gcongr
    exact fiveExp_le_towerConst hdg
  · intro g l hl hlg K _ _ hfinrank
    have hcard := hTors (Module.finrank ℚ K) l g hl K rfl
    refine le_trans hcard ?_
    gcongr
    exact fiveExp_torsion_le_towerConst hfinrank hlg

end ClassGroups

/-! ## 5. SerreUniformityQuestion -/

section Serre

open SerreUniformityQuestion
open scoped Classical

/-- Algebraic verification of the Weierstrass invariants scaling in
`SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication`:
`((W.map σ).c₄ / 12)^3 - 27 * ((W.map σ).c₆ / 216)^2 = (W.map σ).Δ`. -/
theorem serre_weierstrass_invariants_discriminant
    {F : Type} [Field F] (W : WeierstrassCurve F) (σ : F →+* ℂ) :
    ((W.map σ).c₄ / 12) ^ 3 - 27 * ((W.map σ).c₆ / 216) ^ 2 = (W.map σ).Δ := by
  set E := W.map σ
  have hΔ : E.c₄ ^ 3 - E.c₆ ^ 2 = 1728 * E.Δ := by
    simp [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  linear_combination hΔ / 1728

/-- `GaloisImages.Full W p` is equivalent to the full-image conclusion of `SerreUniformity`. -/
theorem serre_full_iff {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) :
    GaloisImages.Full W p ↔
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
          WeierstrassCurve.Affine.Point.map (W' := W)
            (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
  unfold GaloisImages.Full GaloisImages.Points GaloisImages.arithmeticAction
  constructor
  · rintro ⟨e, hinj, hsurj, hact⟩
    exact ⟨e, ⟨hinj, hsurj⟩, hact⟩
  · rintro ⟨e, ⟨hinj, hsurj⟩, hact⟩
    exact ⟨e, hinj, hsurj, hact⟩

/-- Elementary bound: for any `m ≤ 360 * d ^ 2 + 12` and `1 ≤ d`,
`2 ^ 2 ^ 2 ^ m * d ^ 4 ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13)`. -/
theorem serre_bound_le {m d : ℕ} (hd : 1 ≤ d) (hm : m ≤ 360 * d ^ 2 + 12) :
    2 ^ 2 ^ 2 ^ m * d ^ 4 ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13) := by
  have hd_pow : d ^ 4 ≤ 2 ^ (4 * d) := by
    calc d ^ 4 ≤ (2 ^ d) ^ 4 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
      _ = 2 ^ (d * 4) := (Nat.pow_mul 2 d 4).symm
      _ = 2 ^ (4 * d) := by rw [mul_comm]
  have h12 : 2 ^ 2 ^ m + 4 * d ≤ 2 ^ 2 ^ (360 * d ^ 2 + 13) := by
    set k := 2 ^ (360 * d ^ 2 + 12)
    have hk1 : 2 ^ m ≤ k := Nat.pow_le_pow_right (by norm_num) hm
    have hk2 : 4 * d ≤ k := by
      calc 4 * d ≤ 360 * d ^ 2 + 12 := by nlinarith
        _ ≤ 2 ^ (360 * d ^ 2 + 12) := Nat.lt_two_pow_self.le
    have h1 : 2 ^ 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    have h2 : 4 * d ≤ 2 ^ k := le_trans hk2 Nat.lt_two_pow_self.le
    have hk_pos : 1 ≤ k := Nat.one_le_two_pow
    have hkk : k + 1 ≤ 2 * k := (Nat.add_le_add_left hk_pos k).trans_eq (two_mul k).symm
    have h2k : 2 * k = 2 ^ (360 * d ^ 2 + 13) := (pow_succ' 2 (360 * d ^ 2 + 12)).symm
    calc 2 ^ 2 ^ m + 4 * d ≤ 2 ^ k + 2 ^ k := Nat.add_le_add h1 h2
      _ = 2 * 2 ^ k := (two_mul (2 ^ k)).symm
      _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) hkk
      _ = 2 ^ 2 ^ (360 * d ^ 2 + 13) := congrArg (2 ^ ·) h2k
  calc 2 ^ 2 ^ 2 ^ m * d ^ 4
      ≤ 2 ^ 2 ^ 2 ^ m * 2 ^ (4 * d) := Nat.mul_le_mul_left _ hd_pow
    _ = 2 ^ (2 ^ 2 ^ m + 4 * d) := (Nat.pow_add 2 (2 ^ 2 ^ m) (4 * d)).symm
    _ ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13) := Nat.pow_le_pow_right (by norm_num) h12

/-- `LargeImageAbove (2 ^ 2 ^ 2 ^ 20)` formally implies `StrongUniformity`,
including the quantifier-order bridge from `ContainsSpecialLinear W p ∧ (¬ p ∣ discr F → Full W p)`
to `StrongUniformity`'s single `∃ e` statement. -/
theorem serre_largeImage_implies_strongUniformity :
    LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → StrongUniformity := by
  intro hLarge F _ _ W p hΔ hNoCM hp hbound
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have hd_pos : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have hp_large : 2 ^ 2 ^ 2 ^ 20 * Module.finrank ℚ F ^ 4 < p :=
    lt_of_le_of_lt (serre_bound_le hd_pos (by nlinarith)) hbound
  obtain ⟨hSL, hFull⟩ := hLarge F W hNoCM p hp hp_large
  by_cases hdiv : (p : ℤ) ∣ NumberField.discr F
  · obtain ⟨e, hinj, hsurj, hact⟩ := hSL
    refine ⟨e, ⟨hinj, hsurj⟩, fun g hg => ?_⟩
    rcases hg with hdet | hndiv
    · exact hact ⟨(g : Matrix (Fin 2) (Fin 2) (ZMod p)), hdet⟩
    · exact absurd hdiv hndiv
  · obtain ⟨e, hinj, hsurj, hact⟩ := hFull hdiv
    exact ⟨e, ⟨hinj, hsurj⟩, fun g _ => hact g⟩

end Serre

end Audit.ShardA

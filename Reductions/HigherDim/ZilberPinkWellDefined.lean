import Reductions.HigherDim.ZilberPink

/-!
# Zilber–Pink Well-Definedness Discharges and Cross-File Bridges

Discharges mathematically provable components of `ZilberPinkConjecture.PureShimura.WellDefined`
and `ZilberPinkConjecture.MixedShimura.ZilberPink`, and establishes sharpened cross-file
reductions from `ZilberPinkHeights.Statement` (`StatementsOnly/ZilberPinkHeights.lean`) to
`ZilberPinkConjecture` (`StatementsOnly/ZilberPinkConjecture.lean`).

## Main results

### Pure Shimura varieties
- `exists_isFrame_of_mem_hermitianDomain`: Unconditional proof that every point
  `J ∈ hermitianDomain L J₀` admits a frame `B : FrameMatrix L J₀` with `IsFrame L J₀ J B`.
- `leastSpecial_of_zilberPinkHeights`: Full discharge of Conjunct 4 (`LeastSpecialContainer`)
  of `PureShimura.WellDefined` from `ZilberPinkHeights.Statement`.
- `orbit_subvariety_of_zilberPinkHeights`: Full discharge of Conjunct 1 (`OrbitSubvariety`)
  of `PureShimura.WellDefined` from `ZilberPinkHeights.Statement`.
- `pureShimura_zilberPink_of_zilberPinkHeights_and_bailyBorel`: Sharpened cross-file reduction
  showing `ZilberPinkHeights.Statement` plus only Conjuncts 2 & 3 (`SpecialSubvariety` and
  `MaxChainDim`) implies full `ZilberPinkConjecture.PureShimura.ZilberPink`.

### Mixed Shimura varieties
- `mixedShimura_exists_isFrame_of_mem_hermitianDomain`: Unconditional proof that every point
  `μ ∈ MixedShimura.hermitianDomain D μ₀` admits a frame `B` with `MixedShimura.IsFrame D μ₀ μ B`.
- `mixedShimura_hull_eq_self_of_closed`: Unconditional full discharge of Conjunct 2 of
  `MixedShimura.ZilberPink` (`hull (OrbitEquivalent D Γ) W = W` for every closed `W`).
- `mixedShimura_special_eq_arithmetic_orbit`: Unconditional proof that `D.u`-translation acts
  inside `MixedShimura.domain D μ₀ U` for every Lie subalgebra `U ≥ D.u`.
- `mixedShimura_heights_bridge_of_zilberPinkHeights` and
  `mixedShimura_optFinite_congruence_of_zilberPinkHeights`: Cross-file bridges from
  `ZilberPinkHeights.Statement` (`MixedShimuraBounds.Models.Heights`) to
  `ZilberPinkConjecture.MixedShimura` (`Special` integer equations and `Optimal` finiteness).
- `mixedShimura_zilberPink_of_effectiveBound_and_four_conjuncts`: Sharpened mixed-Shimura
  reduction removing Conjunct 2 (`hull (OrbitEquivalent D Γ) W = W`) unconditionally.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace Reductions.HigherDim.ZilberPinkWellDefined

open Matrix Complex
open ZilberPinkConjecture.PureShimura
open Reductions.HigherDim.ZilberPink

/-! ### Part A: linear algebra of period points and frames -/

section Rank

variable {K : Type} [Field K] {m : Type} [Fintype m] [DecidableEq m]

/-- The rank of an idempotent matrix equals its trace. -/
lemma rank_eq_trace_of_mul_self (P : Matrix m m K) (hP : P * P = P) :
    (P.rank : K) = P.trace := by
  have hidem : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hidem).trace]
  rfl

end Rank

variable {n : ℕ} (L : LieLattice n)

lemma rank_adj_eq_trace {J : Fin n → ℝ}
    (h3 : adjointMatrix L ℝ J ^ 3 = -adjointMatrix L ℝ J) :
    ((adjointMatrix L ℝ J).rank : ℝ) = (-(adjointMatrix L ℝ J ^ 2)).trace := by
  set A := adjointMatrix L ℝ J with hA
  have hPA : -(A ^ 2) * A = A := by
    rw [neg_mul, ← pow_succ, h3, neg_neg]
  have hP : -(A ^ 2) * -(A ^ 2) = -(A ^ 2) := by
    rw [neg_mul_neg, ← pow_add, show 2 + 2 = 1 + 3 from rfl, pow_add, h3, pow_one, mul_neg,
      ← sq]
  have hle1 : A.rank ≤ (-(A ^ 2)).rank := by
    conv_lhs => rw [← hPA]
    exact Matrix.rank_mul_le_left _ _
  have hle2 : (-(A ^ 2)).rank ≤ A.rank := by
    rw [sq, ← mul_neg]
    exact Matrix.rank_mul_le_left _ _
  rw [le_antisymm hle1 hle2]
  exact rank_eq_trace_of_mul_self _ hP

lemma continuous_trace_adj :
    Continuous fun J : Fin n → ℝ => (-(adjointMatrix L ℝ J ^ 2)).trace := by
  unfold adjointMatrix
  fun_prop

lemma mem_periodPoints_of_mem_hermitianDomain {J₀ J : Fin n → ℝ}
    (hJ : J ∈ hermitianDomain L J₀) : J₀ ∈ periodPoints L := by
  by_contra h
  rw [hermitianDomain, connectedComponentIn_eq_empty h] at hJ
  exact hJ

lemma rank_adj_eq_of_mem_hermitianDomain {J₀ J : Fin n → ℝ}
    (hJ : J ∈ hermitianDomain L J₀) :
    (adjointMatrix L ℝ J).rank = (adjointMatrix L ℝ J₀).rank := by
  have hJ₀ := mem_periodPoints_of_mem_hermitianDomain L hJ
  have hcont : ContinuousOn (fun J => (adjointMatrix L ℝ J).rank) (periodPoints L) := by
    rw [Nat.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff]
    refine (continuous_trace_adj L).continuousOn.congr ?_
    intro J hJ
    exact rank_adj_eq_trace L hJ.1
  exact isPreconnected_connectedComponentIn.constant
    (hcont.mono (connectedComponentIn_subset _ _)) hJ (mem_connectedComponentIn hJ₀)

/-- Complexified adjoint matrix. -/
def adjC (J : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := (adjointMatrix L ℝ J).map ofReal

/-- Projector onto the `+i`-eigenspace of `adjC`. -/
def projC (J : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (-1 / 2 : ℂ) • adjC L J ^ 2 + (-I / 2) • adjC L J

lemma map_ofReal_eq (M : Matrix (Fin n) (Fin n) ℝ) :
    M.map ofReal = Complex.ofRealHom.mapMatrix M := rfl

lemma adjC_cube {J : Fin n → ℝ} (h3 : adjointMatrix L ℝ J ^ 3 = -adjointMatrix L ℝ J) :
    adjC L J ^ 3 = -adjC L J := by
  rw [adjC, map_ofReal_eq, ← map_pow, h3, map_neg]

lemma projC_mul_self {J : Fin n → ℝ} (h3 : adjointMatrix L ℝ J ^ 3 = -adjointMatrix L ℝ J) :
    projC L J * projC L J = projC L J := by
  have hX3 := adjC_cube L h3
  have hX4 : adjC L J ^ 2 * adjC L J ^ 2 = -adjC L J ^ 2 := by
    rw [← pow_add, show 2 + 2 = 1 + 3 from rfl, pow_add, hX3, pow_one, mul_neg, ← sq]
  have hX3a : adjC L J ^ 2 * adjC L J = -adjC L J := by rw [← pow_succ, hX3]
  have hX3b : adjC L J * adjC L J ^ 2 = -adjC L J := by rw [← pow_succ', hX3]
  have hX2 : adjC L J * adjC L J = adjC L J ^ 2 := (sq _).symm
  unfold projC
  simp only [add_mul, mul_add, smul_mul_smul_comm, hX4, hX3a, hX3b, hX2]
  have h1 : (-1 / 2 * (-1 / 2) : ℂ) = 1 / 4 := by ring
  have h2 : (-I / 2 * (-I / 2) : ℂ) = -1 / 4 := by ring_nf; rw [I_sq]; ring
  have h3' : (-1 / 2 * (-I / 2) : ℂ) = I / 4 := by ring
  have h4' : (-I / 2 * (-1 / 2) : ℂ) = I / 4 := by ring
  rw [h1, h2, h3', h4']
  module

lemma adjC_mul_projC {J : Fin n → ℝ} (h3 : adjointMatrix L ℝ J ^ 3 = -adjointMatrix L ℝ J) :
    adjC L J * projC L J = I • projC L J := by
  have hX3 := adjC_cube L h3
  have hX3b : adjC L J * adjC L J ^ 2 = -adjC L J := by rw [← pow_succ', hX3]
  have hX2 : adjC L J * adjC L J = adjC L J ^ 2 := (sq _).symm
  unfold projC
  simp only [mul_add, mul_smul_comm, hX3b, hX2, smul_add, smul_smul]
  have h1 : (I * (-1 / 2) : ℂ) = -I / 2 := by ring
  have h2 : (I * (-I / 2) : ℂ) = 1 / 2 := by ring_nf; rw [I_sq]; ring
  rw [h1, h2]
  module

/-- The `+i`-eigenspace of the complexified adjoint matrix. -/
def eig (J : Fin n → ℝ) : Submodule ℂ (Fin n → ℂ) := LinearMap.range (projC L J).mulVecLin

lemma mem_eig_iff {J : Fin n → ℝ} (h3 : adjointMatrix L ℝ J ^ 3 = -adjointMatrix L ℝ J)
    (v : Fin n → ℂ) : v ∈ eig L J ↔ adjC L J *ᵥ v = I • v := by
  constructor
  · rintro ⟨w, rfl⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, adjC_mul_projC L h3,
      Matrix.smul_mulVec]
  · intro hv
    refine ⟨v, ?_⟩
    simp only [Matrix.mulVecLin_apply, projC, Matrix.add_mulVec, Matrix.smul_mulVec, sq,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, smul_smul]
    have h1 : (-1 / 2 * (I * I) : ℂ) = 1 / 2 := by ring_nf; rw [I_sq]; ring
    have h2 : (-I / 2 * I : ℂ) = 1 / 2 := by ring_nf; rw [I_sq]; ring
    rw [h1, h2, ← add_smul]
    norm_num

lemma two_mul_finrank_eig {J : Fin n → ℝ}
    (h3 : adjointMatrix L ℝ J ^ 3 = -adjointMatrix L ℝ J) :
    2 * Module.finrank ℂ (eig L J) = (adjointMatrix L ℝ J).rank := by
  have hQ := rank_eq_trace_of_mul_self (projC L J) (projC_mul_self L h3)
  have hrank : (projC L J).rank = Module.finrank ℂ (eig L J) := rfl
  have htr : (projC L J).trace =
      (-1 / 2 : ℂ) * (((adjointMatrix L ℝ J) ^ 2).trace : ℂ) +
        (-I / 2) * ((adjointMatrix L ℝ J).trace : ℂ) := by
    simp only [projC, Matrix.trace_add, Matrix.trace_smul, adjC, smul_eq_mul]
    rw [map_ofReal_eq, ← map_pow, ← map_ofReal_eq]
    simp [Matrix.trace, Complex.ofReal_sum]
  rw [htr, hrank] at hQ
  have hre := congrArg Complex.re hQ
  simp at hre
  have hA := rank_adj_eq_trace L h3
  rw [Matrix.trace_neg] at hA
  have : ((2 * Module.finrank ℂ (eig L J) : ℕ) : ℝ) = ((adjointMatrix L ℝ J).rank : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

lemma finrank_eig_of_mem_hermitianDomain {J₀ J : Fin n → ℝ}
    (hJ : J ∈ hermitianDomain L J₀) :
    Module.finrank ℂ (eig L J) = complexDimension L J₀ := by
  have hJp : J ∈ periodPoints L := connectedComponentIn_subset _ _ hJ
  have h := two_mul_finrank_eig L hJp.1
  rw [complexDimension, ← rank_adj_eq_of_mem_hermitianDomain L hJ, ← h]
  omega

variable (J₀ : Fin n → ℝ)

lemma mulVec_mem_eig_of_isFrame {J : Fin n → ℝ} {B : FrameMatrix L J₀}
    (hB : IsFrame L J₀ J B) (w : Fin (complexDimension L J₀) → ℂ) :
    Matrix.of B *ᵥ w ∈ eig L J := by
  have hJp : J ∈ periodPoints L := connectedComponentIn_subset _ _ hB.1
  rw [mem_eig_iff L hJp.1, Matrix.mulVec_mulVec]
  have h := hB.2.1
  rw [adjC, h, Matrix.smul_mulVec]

lemma range_eq_eig_of_isFrame {J : Fin n → ℝ} {B : FrameMatrix L J₀}
    (hB : IsFrame L J₀ J B) :
    LinearMap.range (Matrix.of B).mulVecLin = eig L J := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨w, rfl⟩
    exact mulVec_mem_eig_of_isFrame L J₀ hB w
  · rw [finrank_eig_of_mem_hermitianDomain L hB.1]
    exact hB.2.2

lemma det_ne_zero_of_rank_eq {d : ℕ} (g : Matrix (Fin d) (Fin d) ℂ) (hg : g.rank = d) :
    g.det ≠ 0 := by
  have htop : LinearMap.range g.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hg
  have hsurj : Function.Surjective g.mulVec := by
    intro v
    have hv : v ∈ LinearMap.range g.mulVecLin := htop ▸ Submodule.mem_top
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, hw⟩
  have hunit : IsUnit g := Matrix.mulVec_surjective_iff_isUnit.mp hsurj
  exact ((Matrix.isUnit_iff_isUnit_det g).mp hunit).ne_zero

/-- Two frames at the same point differ by an invertible matrix. -/
lemma frame_eq_mul {J : Fin n → ℝ} {X Y : FrameMatrix L J₀}
    (hX : IsFrame L J₀ J X) (hY : IsFrame L J₀ J Y) :
    ∃ g : Matrix (Fin (complexDimension L J₀)) (Fin (complexDimension L J₀)) ℂ,
      g.det ≠ 0 ∧ Matrix.of Y = Matrix.of X * g := by
  have hcol : ∀ j, ∃ w, Matrix.of X *ᵥ w = fun i => Y i j := by
    intro j
    have hmem : (fun i => Y i j) ∈ LinearMap.range (Matrix.of X).mulVecLin := by
      rw [range_eq_eig_of_isFrame L J₀ hX, ← range_eq_eig_of_isFrame L J₀ hY]
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp
    obtain ⟨w, hw⟩ := hmem
    exact ⟨w, hw⟩
  choose w hw using hcol
  set g : Matrix (Fin (complexDimension L J₀)) (Fin (complexDimension L J₀)) ℂ :=
    Matrix.of fun i j => w j i with hgdef
  have hXg : Matrix.of Y = Matrix.of X * g := by
    ext i j
    have := congrFun (hw j) i
    simp only [Matrix.mulVec, dotProduct] at this
    simp only [Matrix.mul_apply, hgdef, Matrix.of_apply]
    rw [← this]
    rfl
  refine ⟨g, det_ne_zero_of_rank_eq g (le_antisymm ?_ ?_), hXg⟩
  · simpa using Matrix.rank_le_width g
  · calc complexDimension L J₀ = (Matrix.of Y).rank := hY.2.2.symm
      _ = (Matrix.of X * g).rank := by rw [hXg]
      _ ≤ g.rank := Matrix.rank_mul_le_right _ _

/-- Every point of the Hermitian domain admits a frame. -/
theorem exists_isFrame_of_mem_hermitianDomain {J : Fin n → ℝ}
    (hJ : J ∈ hermitianDomain L J₀) : ∃ B : FrameMatrix L J₀, IsFrame L J₀ J B := by
  have hJp : J ∈ periodPoints L := connectedComponentIn_subset _ _ hJ
  let b := Module.finBasisOfFinrankEq ℂ (eig L J) (finrank_eig_of_mem_hermitianDomain L hJ)
  let B : FrameMatrix L J₀ := fun i j => (b j : Fin n → ℂ) i
  refine ⟨B, hJ, ?_, ?_⟩
  · ext i j
    have hmem := (mem_eig_iff L hJp.1 (b j : Fin n → ℂ)).mp (b j).2
    have := congrFun hmem i
    simp only [adjC, Matrix.mulVec, dotProduct] at this
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, B]
    exact this
  · rw [Matrix.rank_eq_finrank_span_cols]
    have hcols : Set.range (Matrix.of B).col = Set.range fun j => (b j : Fin n → ℂ) := by
      congr 1
    rw [hcols, finrank_span_eq_card]
    · simp
    · exact b.linearIndependent.map' (eig L J).subtype (Submodule.ker_subtype _)

/-! ### Part B: the arithmetic action on frames -/

omit J₀ in
lemma map_intCast_int (M : Matrix (Fin n) (Fin n) ℤ) : M.map (Int.cast : ℤ → ℤ) = M := by
  ext a b; simp

omit J₀ in
lemma adjointMatrix_int_single (i : Fin n) : adjointMatrix L ℤ (Pi.single i 1) = L.c i := by
  unfold adjointMatrix
  simp [map_intCast_int, Pi.single_apply]

omit J₀ in
lemma adjointMatrix_int_mulVec_single (γ : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    adjointMatrix L ℤ (γ *ᵥ Pi.single i 1) = ∑ k, γ k i • L.c k := by
  unfold adjointMatrix
  simp [map_intCast_int]

lemma isAut_conj_int {γ : GL (Fin n) ℤ} (hγ : IsAut L J₀ γ) (i : Fin n) :
    γ.1 * L.c i = (∑ k, γ.1 k i • L.c k) * γ.1 := by
  have h := hγ.1 (Pi.single i 1)
  rwa [adjointMatrix_int_single, adjointMatrix_int_mulVec_single] at h

lemma isAut_conj {R : Type} [CommRing R] {γ : GL (Fin n) ℤ} (hγ : IsAut L J₀ γ)
    (x : Fin n → R) :
    γ.1.map (Int.cast : ℤ → R) * adjointMatrix L R x =
      adjointMatrix L R (γ.1.map (Int.cast : ℤ → R) *ᵥ x) * γ.1.map (Int.cast : ℤ → R) := by
  have hiR : ∀ i, γ.1.map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
      (∑ k, (γ.1 k i : R) • (L.c k).map (Int.cast : ℤ → R)) * γ.1.map (Int.cast : ℤ → R) := by
    intro i
    have h := congrArg (Int.castRingHom R).mapMatrix (isAut_conj_int L J₀ hγ i)
    simp only [map_mul, map_sum, map_zsmul] at h
    simpa [RingHom.mapMatrix_apply, ← Int.cast_smul_eq_zsmul R] using h
  unfold adjointMatrix
  simp only [Finset.mul_sum, mul_smul_comm, hiR, Finset.sum_mul, smul_mul_assoc,
    Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.map_apply, mul_comm]

omit J₀ in
lemma map_int_real_complex (γ : Matrix (Fin n) (Fin n) ℤ) :
    (γ.map (Int.cast : ℤ → ℝ)).map ofReal = γ.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp

omit J₀ in
lemma map_int_mul {R : Type} [CommRing R] (γ δ : GL (Fin n) ℤ) :
    (γ * δ).1.map (Int.cast : ℤ → R) = γ.1.map (Int.cast : ℤ → R) * δ.1.map (Int.cast : ℤ → R) := by
  rw [Units.val_mul]
  exact map_mul (Int.castRingHom R).mapMatrix γ.1 δ.1

omit J₀ in
lemma map_int_one {R : Type} [CommRing R] :
    (1 : GL (Fin n) ℤ).1.map (Int.cast : ℤ → R) = 1 := by
  simp

omit J₀ in
lemma map_int_inv_mul {R : Type} [CommRing R] (γ : GL (Fin n) ℤ) :
    γ⁻¹.1.map (Int.cast : ℤ → R) * γ.1.map (Int.cast : ℤ → R) = 1 := by
  rw [← map_int_mul, inv_mul_cancel, map_int_one]

omit J₀ in
lemma map_int_mul_inv {R : Type} [CommRing R] (γ : GL (Fin n) ℤ) :
    γ.1.map (Int.cast : ℤ → R) * γ⁻¹.1.map (Int.cast : ℤ → R) = 1 := by
  rw [← map_int_mul, mul_inv_cancel, map_int_one]

omit J₀ in
lemma isUnit_det_map_int {R : Type} [CommRing R] (γ : GL (Fin n) ℤ) :
    IsUnit (γ.1.map (Int.cast : ℤ → R)).det := by
  have h : IsUnit (γ.1.map (Int.cast : ℤ → R)) :=
    ⟨⟨γ.1.map Int.cast, γ⁻¹.1.map Int.cast, map_int_mul_inv γ, map_int_inv_mul γ⟩, rfl⟩
  exact (Matrix.isUnit_iff_isUnit_det _).mp h

omit J₀ in
lemma arithmeticAction_mul (γ δ : GL (Fin n) ℤ) (J : Fin n → ℝ) :
    arithmeticAction (γ * δ) J = arithmeticAction γ (arithmeticAction δ J) := by
  simp only [arithmeticAction, map_int_mul, Matrix.mulVec_mulVec]

omit J₀ in
lemma arithmeticAction_one (J : Fin n → ℝ) : arithmeticAction (1 : GL (Fin n) ℤ) J = J := by
  simp only [arithmeticAction, map_int_one, Matrix.one_mulVec]

omit J₀ in
lemma arithmeticAction_inv_smul (γ : GL (Fin n) ℤ) (J : Fin n → ℝ) :
    arithmeticAction γ⁻¹ (arithmeticAction γ J) = J := by
  rw [← arithmeticAction_mul, inv_mul_cancel, arithmeticAction_one]

/-- An arithmetic automorphism maps frames to frames. -/
lemma isFrame_mul {γ : GL (Fin n) ℤ} (hγ : IsAut L J₀ γ) {J : Fin n → ℝ} {B : FrameMatrix L J₀}
    (hB : IsFrame L J₀ J B) :
    IsFrame L J₀ (arithmeticAction γ J) (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hγ.2]
    exact ⟨J, hB.1, rfl⟩
  · have hc := isAut_conj L J₀ hγ J
    have hcC := congrArg Complex.ofRealHom.mapMatrix hc
    simp only [map_mul, ← map_ofReal_eq, map_int_real_complex] at hcC
    have hB2 := hB.2.1
    change (adjointMatrix L ℝ (arithmeticAction γ J)).map ofReal *
      (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) =
      I • (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B)
    rw [arithmeticAction, ← Matrix.mul_assoc, ← hcC, Matrix.mul_assoc, hB2, Matrix.mul_smul]
  · change (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B).rank = complexDimension L J₀
    rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_map_int γ)]
    exact hB.2.2

/-- Every Lie-lattice automorphism preserves the Killing matrix over `ℤ`. -/
lemma killingMatrix_inv_int {γ : GL (Fin n) ℤ} (hγ : IsAut L J₀ γ) :
    γ.1ᵀ * killingMatrix L ℤ * γ.1 = killingMatrix L ℤ := by
  have hsum : ∀ i, ∑ k, γ.1 k i • L.c k = γ.1 * L.c i * γ⁻¹.1 := by
    intro i
    have h := congrArg (· * γ⁻¹.1) (isAut_conj_int L J₀ hγ i)
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h
    rw [← Matrix.mul_assoc] at h
    exact h.symm
  ext i j
  have hprod : (∑ a, γ.1 a i • L.c a) * (∑ b, γ.1 b j • L.c b) =
      γ.1 * (L.c i * L.c j) * γ⁻¹.1 := by
    rw [hsum i, hsum j]
    simp only [Matrix.mul_assoc]
    have hinv : γ⁻¹.1 * (γ.1 * (L.c j * γ⁻¹.1)) = L.c j * γ⁻¹.1 := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [hinv]
  have htr := congrArg Matrix.trace hprod
  rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul] at htr
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul] at htr
  simp only [Matrix.mul_apply, Matrix.transpose_apply, killingMatrix, Matrix.of_apply, Int.cast_id]
  rw [← htr]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- Every Lie-lattice automorphism preserves the Hermitian Killing form on frames. -/
lemma hermitian_killing_mul {γ : GL (Fin n) ℤ} (hγ : IsAut L J₀ γ) (B : FrameMatrix L J₀) :
    (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B)ᴴ * killingMatrix L ℂ *
      (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) =
      (Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B := by
  have hK : (γ.1.map (Int.cast : ℤ → ℂ))ᴴ * killingMatrix L ℂ * γ.1.map (Int.cast : ℤ → ℂ) =
      killingMatrix L ℂ := by
    have h := congrArg (Int.castRingHom ℂ).mapMatrix (killingMatrix_inv_int L J₀ hγ)
    simp only [map_mul] at h
    have hct : (γ.1.map (Int.cast : ℤ → ℂ))ᴴ = (Int.castRingHom ℂ).mapMatrix γ.1ᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply, RingHom.mapMatrix_apply]
    have hKc : killingMatrix L ℂ = (Int.castRingHom ℂ).mapMatrix (killingMatrix L ℤ) := by
      ext i j
      simp [killingMatrix, RingHom.mapMatrix_apply]
    rw [hct, hKc]
    simpa [RingHom.mapMatrix_apply] using h
  rw [Matrix.conjTranspose_mul]
  calc (Matrix.of B)ᴴ * (γ.1.map (Int.cast : ℤ → ℂ))ᴴ * killingMatrix L ℂ *
        (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B)
      = (Matrix.of B)ᴴ * ((γ.1.map (Int.cast : ℤ → ℂ))ᴴ * killingMatrix L ℂ *
          γ.1.map (Int.cast : ℤ → ℂ)) * Matrix.of B := by simp only [Matrix.mul_assoc]
    _ = (Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B := by rw [hK]

/-! ### Part C: Discharge of Conjunct 4 (`LeastSpecialContainer`) of `PureShimura.WellDefined` -/

/-- Every subvariety is optimal inside itself. -/
lemma optimal_self {Γ : Subgroup (GL (Fin n) ℤ)} {W : Set (Fin n → ℝ)}
    (hW : Subvariety L J₀ Γ W) : Optimal L J₀ Γ W W :=
  ⟨hW, subset_rfl, fun _ _ hlt hle => absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)⟩

/-- Full discharge of Conjunct 4 (`LeastSpecialContainer`) of `PureShimura.WellDefined`
from `ZilberPinkHeights.Statement`. -/
theorem leastSpecial_of_zilberPinkHeights
    (h : ZilberPinkHeights.Statement)
    {Γ : Subgroup (GL (Fin n) ℤ)}
    (hJ₀ : J₀ ∈ periodPoints L) (hΓ : Arithmetic L J₀ Γ)
    {W : Set (Fin n → ℝ)} (hW : Subvariety L J₀ Γ W) :
    ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S := by
  rcases exists_small_and_index_of_arithmetic L J₀ Γ hΓ with ⟨s, hs3, hSmall, hIdx⟩
  rcases h.1 n (toHeightsLattice L) J₀ 3 s hJ₀ hSmall (by decide) (dvd_refl 3) hs3 Γ hIdx with
    ⟨r, θ, ζ, _, hMB, _⟩
  have hWc : ZilberPinkHeights.PureShimura.Closed (toHeightsLattice L) J₀ Γ W :=
    (closed_iff L J₀ Γ W).mp hW.1
  rcases hMB W hWc with ⟨⟨δ, D, K, hFG, hζ, hCut⟩, hFew⟩
  have hOpt : ZilberPinkHeights.PureShimura.Optimal (toHeightsLattice L) J₀ Γ W W :=
    (optimal_iff L J₀ Γ W W).mp (optimal_self L J₀ hW)
  rcases ((hFew δ D 1 K Nat.zero_lt_one hFG hζ hCut).2.2 W hOpt).2 with ⟨S, hSleast, _⟩
  exact ⟨S, by simpa only [special_iff] using hSleast⟩

/-! ### Part D: Discharge of Conjunct 1 (`OrbitSubvariety`) of `PureShimura.WellDefined` -/

section LinearAvoidance

/-- A vector space over an infinite field is not a finite union of proper subspaces. -/
lemma exists_not_mem_finset_submodules {K V : Type} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] {ι : Type} [DecidableEq ι] (s : Finset ι)
    (N : ι → Submodule K V) (hN : ∀ i ∈ s, N i ≠ ⊤) :
    ∃ v : V, ∀ i ∈ s, v ∉ N i := by
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih (fun i hi => hN i (Finset.mem_insert_of_mem hi))
    by_cases hxa : x ∉ N a
    · refine ⟨x, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hxa
      · exact hx i hi'
    · push Not at hxa
      have hNa : N a ≠ ⊤ := hN a (Finset.mem_insert_self a s)
      have ⟨y, hy⟩ : ∃ y : V, y ∉ N a := by
        by_contra hall
        push Not at hall
        exact hNa (Submodule.eq_top_iff'.mpr hall)
      let bad : ι → Set K := fun i => {t : K | x + t • y ∈ N i}
      have hsub : ∀ i ∈ s, (bad i).Subsingleton := by
        intro i hi t₁ ht₁ t₂ ht₂
        by_contra hne
        have hdiff : (t₁ - t₂) • y ∈ N i := by
          have h := (N i).sub_mem ht₁ ht₂
          simpa [sub_smul] using h
        have hyNi : y ∈ N i := by
          have h := (N i).smul_mem (t₁ - t₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h
        have hxNi : x ∈ N i := by
          have h := (N i).sub_mem ht₁ ((N i).smul_mem t₁ hyNi)
          simpa using h
        exact hx i hi hxNi
      have hfin : ({(0 : K)} ∪ ⋃ i ∈ s, bad i).Finite :=
        (Set.finite_singleton 0).union (s.finite_toSet.biUnion fun i hi => (hsub i hi).finite)
      obtain ⟨t, ht⟩ := hfin.exists_notMem
      have ht0 : t ≠ 0 := fun h0 => ht (Or.inl h0)
      refine ⟨x + t • y, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with hia | hi'
      · rw [hia]
        intro hmem
        have hty : t • y ∈ N a := by
          have h := (N a).sub_mem hmem hxa
          simpa using h
        have hyNa : y ∈ N a := by
          have h := (N a).smul_mem t⁻¹ hty
          rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at h
        exact hy hyNa
      · intro hmem
        exact ht (Or.inr (Set.mem_biUnion hi' hmem))

/-- Given a nonzero vector `v₀` and finitely many vectors `v c` none of which is a scalar multiple
of `v₀`, there is a linear functional vanishing on `v₀` and nonzero on every `v c`. -/
lemma exists_linearForm_vanish_ne {r : ℕ} {v₀ : Fin r → ℂ} (hv₀ : v₀ ≠ 0)
    {ι : Type} [Fintype ι] (v : ι → Fin r → ℂ)
    (hnot : ∀ c : ι, ∀ s : ℂ, v c ≠ s • v₀) :
    ∃ α : Fin r → ℂ, (∑ i, α i * v₀ i = 0) ∧ ∀ c : ι, ∑ i, α i * v c i ≠ 0 := by
  classical
  let φ : (Fin r → ℂ) → (Fin r → ℂ) →ₗ[ℂ] ℂ := fun w =>
    { toFun := fun α => ∑ i, α i * w i
      map_add' := fun α β => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α => by simp [mul_assoc, Finset.mul_sum] }
  let W : Submodule ℂ (Fin r → ℂ) := LinearMap.ker (φ v₀)
  let N : ι → Submodule ℂ W := fun c => LinearMap.ker ((φ (v c)).comp W.subtype)
  have hN : ∀ c ∈ (Finset.univ : Finset ι), N c ≠ ⊤ := by
    intro c _ htop
    have ⟨i₀, hi₀⟩ : ∃ i₀, v₀ i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv₀ (funext hall)
    apply hnot c (v c i₀ / v₀ i₀)
    ext j
    let α : Fin r → ℂ := v₀ i₀ • Pi.single j 1 - v₀ j • Pi.single i₀ 1
    have hαW : α ∈ W := by
      change ∑ i, α i * v₀ i = 0
      simp only [α, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
      simp [Pi.single_apply, mul_comm]
    have hαN : (⟨α, hαW⟩ : W) ∈ N c := htop.symm ▸ Submodule.mem_top
    change ∑ i, α i * v c i = 0 at hαN
    simp only [α, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum] at hαN
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hαN
    have heq : v₀ i₀ * v c j = v₀ j * v c i₀ := sub_eq_zero.mp hαN
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hi₀]
    linear_combination heq
  obtain ⟨⟨α, hαW⟩, hα⟩ := exists_not_mem_finset_submodules Finset.univ N hN
  refine ⟨α, hαW, fun c hc => hα c (Finset.mem_univ c) hc⟩

end LinearAvoidance

/-- Left-multiplication by a complex matrix as a continuous linear map on `FrameMatrix`. -/
def leftMulFrameCLM (M : Matrix (Fin n) (Fin n) ℂ) :
    FrameMatrix L J₀ →L[ℂ] FrameMatrix L J₀ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => (M * Matrix.of B : Matrix _ _ ℂ)
      map_add' := fun X Y => by
        change M * (Matrix.of X + Matrix.of Y) = M * Matrix.of X + M * Matrix.of Y
        exact Matrix.mul_add M (Matrix.of X) (Matrix.of Y)
      map_smul' := fun c X => by
        change M * (c • Matrix.of X) = c • (M * Matrix.of X)
        exact Matrix.mul_smul M c (Matrix.of X) }

/-- The congruence subgroup `Γ ⊓ Γ(M)` has finite index in `Γ` for `M > 0`. -/
lemma finiteIndex_congruenceSubgroup {Γ : Subgroup (GL (Fin n) ℤ)}
    (hΓ : Arithmetic L J₀ Γ) {M : ℕ} (hM : 0 < M) :
    (Subgroup.comap Γ.subtype
      (Γ ⊓ ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup (toHeightsLattice L) J₀ M)).FiniteIndex := by
  have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  let modHom : Γ →* GL (Fin n) (ZMod M) :=
    (Units.map (Int.castRingHom (ZMod M)).mapMatrix.toMonoidHom).comp Γ.subtype
  have : modHom.ker.FiniteIndex := Subgroup.finiteIndex_ker modHom
  refine Subgroup.finiteIndex_of_le (H := modHom.ker) fun γ hγ => ?_
  refine ⟨γ.2, Subgroup.subset_closure ⟨hΓ.1 γ.1 γ.2, fun i j => ?_⟩⟩
  have h1 : (Units.map (Int.castRingHom (ZMod M)).mapMatrix.toMonoidHom γ.1).1 = 1 :=
    congrArg Units.val hγ
  have hij : ((γ.1.1 i j : ZMod M)) = (1 : Matrix (Fin n) (Fin n) (ZMod M)) i j := by
    simpa [RingHom.mapMatrix_apply] using congrFun (congrFun h1 i) j
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Matrix.sub_apply, Matrix.one_apply, Int.cast_sub, Int.cast_ite, Int.cast_one,
    Int.cast_zero, sub_eq_zero]
  simpa [Matrix.one_apply] using hij

/-- Every closed set in a pure Shimura variety is `Γ`-invariant. -/
lemma closed_arithmeticAction_mem {Γ : Subgroup (GL (Fin n) ℤ)}
    (hΓ : Arithmetic L J₀ Γ) {A : Set (Fin n → ℝ)} (hA : Closed L J₀ Γ A)
    {γ : GL (Fin n) ℤ} (hγ : γ ∈ Γ) {J : Fin n → ℝ} (hJ : J ∈ A) :
    arithmeticAction γ J ∈ A := by
  rcases hA with ⟨T, hT, rfl⟩
  refine ⟨?_, fun f hf B hB => ?_⟩
  · rw [← (hΓ.1 γ hγ).2]
    exact ⟨J, hJ.1, rfl⟩
  · rcases hT f hf with ⟨k, hfk⟩
    have hγinv : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
    have hB' := isFrame_mul L J₀ (hΓ.1 γ⁻¹ hγinv) hB
    rw [arithmeticAction_inv_smul] at hB'
    have hinv := hfk.inv γ hγ J _ hB'
    have hmul : γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of (γ⁻¹.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) =
        Matrix.of B := by
      change γ.1.map (Int.cast : ℤ → ℂ) * (γ⁻¹.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = Matrix.of B
      rw [← Matrix.mul_assoc, map_int_mul_inv, Matrix.one_mul]
    rw [hmul] at hinv
    exact hinv.trans (hJ.2 f hf _ hB')

/-- Averaging a linear combination of `Γ'`-modular forms over `Γ ⧸ H` yields a `Γ`-modular form. -/
lemma isForm_cosetProd {Γ : Subgroup (GL (Fin n) ℤ)} (hΓ : Arithmetic L J₀ Γ)
    {Γ' : Subgroup (GL (Fin n) ℤ)}
    [Fintype (Γ ⧸ Subgroup.comap Γ.subtype Γ')]
    {r k : ℕ} {θ : Fin r → FrameMatrix L J₀ → ℂ} (hθ : ∀ i, IsForm L J₀ Γ' k (θ i))
    (α : Fin r → ℂ) :
    IsForm L J₀ Γ (k * Fintype.card (Γ ⧸ Subgroup.comap Γ.subtype Γ'))
      (fun B => ∏ c : Γ ⧸ Subgroup.comap Γ.subtype Γ',
        ∑ i : Fin r, α i * θ i ((Quotient.out c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B)) := by
  let H := Subgroup.comap Γ.subtype Γ'
  let rep : Γ ⧸ H → Γ := Quotient.out
  let term : (Γ ⧸ H) → FrameMatrix L J₀ → ℂ :=
    fun c B => ∑ i : Fin r, α i * θ i ((rep c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- holo
    have hterm : ∀ c ∈ (Finset.univ : Finset (Γ ⧸ H)),
        AnalyticOn ℂ (term c) {B | ∃ J, IsFrame L J₀ J B} := by
      intro c _
      let fi : Fin r → FrameMatrix L J₀ → ℂ :=
        fun i B => α i * θ i ((rep c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B)
      have hsum : AnalyticOn ℂ (∑ i : Fin r, fi i) {B | ∃ J, IsFrame L J₀ J B} := by
        refine Finset.analyticOn_sum (𝕜 := ℂ) Finset.univ fun i _ => ?_
        refine analyticOn_const.mul ?_
        have hL := (leftMulFrameCLM L J₀ ((rep c)⁻¹.1.1.map (Int.cast : ℤ → ℂ))).analyticOn
          {B | ∃ J, IsFrame L J₀ J B}
        have hmaps : Set.MapsTo (leftMulFrameCLM L J₀ ((rep c)⁻¹.1.1.map (Int.cast : ℤ → ℂ)))
            {B | ∃ J, IsFrame L J₀ J B} {B | ∃ J, IsFrame L J₀ J B} := by
          rintro B ⟨J, hJB⟩
          exact ⟨arithmeticAction (rep c)⁻¹.1 J, isFrame_mul L J₀ (hΓ.1 _ (rep c)⁻¹.2) hJB⟩
        exact (hθ i).holo.comp hL hmaps
      have heq : (∑ i : Fin r, fi i) = term c := by
        ext B
        simp [Finset.sum_apply, fi, term]
      rwa [heq] at hsum
    have hprod := Finset.analyticOn_prod (𝕜 := ℂ) (s := {B | ∃ J, IsFrame L J₀ J B}) Finset.univ hterm
    have heq : (∏ c : Γ ⧸ H, term c) =
        fun B => ∏ c : Γ ⧸ H, ∑ i : Fin r, α i * θ i ((Quotient.out c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) := by
      ext B
      simp only [Finset.prod_apply]
      rfl
    rwa [heq] at hprod
  · -- wt
    intro J B hB g hg
    have hcard : Fintype.card (Γ ⧸ H) = (Finset.univ : Finset (Γ ⧸ H)).card := rfl
    rw [pow_mul, hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hBc : IsFrame L J₀ (arithmeticAction (rep c)⁻¹.1 J)
        ((rep c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) :=
      isFrame_mul L J₀ (hΓ.1 _ (rep c)⁻¹.2) hB
    have hassoc : (rep c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of (Matrix.of B * g) =
        Matrix.of ((rep c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) * g := by
      change (rep c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * (Matrix.of B * g) =
        ((rep c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) * g
      exact (Matrix.mul_assoc _ _ _).symm
    rw [hassoc, mul_assoc, (hθ i).wt _ _ hBc g hg]
  · -- inv
    intro δ hδ J B hB
    let δG : Γ := ⟨δ, hδ⟩
    refine Fintype.prod_equiv (MulAction.toPerm δG⁻¹) _ _ fun c => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hq : QuotientGroup.mk (δG⁻¹ * rep c) = (MulAction.toPerm δG⁻¹ c : Γ ⧸ H) := by
      change QuotientGroup.mk (δG⁻¹ * rep c) = δG⁻¹ • c
      conv_rhs => rw [← QuotientGroup.out_eq' c]
      rfl
    have hq' : (QuotientGroup.mk (rep (MulAction.toPerm δG⁻¹ c)) : Γ ⧸ H) =
        QuotientGroup.mk (δG⁻¹ * rep c) := by
      rw [QuotientGroup.out_eq', hq]
    have hmemH : (rep (MulAction.toPerm δG⁻¹ c))⁻¹ * (δG⁻¹ * rep c) ∈ H :=
      QuotientGroup.eq.mp hq'
    let h : Γ := (rep (MulAction.toPerm δG⁻¹ c))⁻¹ * (δG⁻¹ * rep c)
    have hhinv : h⁻¹.1 ∈ Γ' := Γ'.inv_mem hmemH
    have heqG : (rep c)⁻¹ * δG = h⁻¹ * (rep (MulAction.toPerm δG⁻¹ c))⁻¹ := by
      simp [h, mul_assoc]
    have hB' : IsFrame L J₀ (arithmeticAction (rep (MulAction.toPerm δG⁻¹ c))⁻¹.1 J)
        ((rep (MulAction.toPerm δG⁻¹ c))⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) :=
      isFrame_mul L J₀ (hΓ.1 _ (rep (MulAction.toPerm δG⁻¹ c))⁻¹.2) hB
    have hmat : (rep c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of (δ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) =
        h⁻¹.1.1.map (Int.cast : ℤ → ℂ) *
          Matrix.of ((rep (MulAction.toPerm δG⁻¹ c))⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) := by
      change (rep c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * (δ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) =
        h⁻¹.1.1.map (Int.cast : ℤ → ℂ) *
          ((rep (MulAction.toPerm δG⁻¹ c))⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B)
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_int_mul, ← map_int_mul]
      have hval : (rep c)⁻¹.1 * δ = h⁻¹.1 * (rep (MulAction.toPerm δG⁻¹ c))⁻¹.1 :=
        congrArg Subtype.val heqG
      rw [hval]
    rw [hmat]
    exact (hθ i).inv h⁻¹.1 hhinv _ _ hB'
  · -- bdd
    choose Ci hCi using fun i => (hθ i).bdd
    let M : ℝ := (r : ℝ) * ∑ i : Fin r, ‖α i‖ ^ 2 * max (Ci i) 0
    refine ⟨M ^ Fintype.card (Γ ⧸ H), fun J B hB => ?_⟩
    set D : ℝ := ‖((Matrix.of B)ᴴ * killingMatrix L ℂ * Matrix.of B).det‖
    have hD0 : 0 ≤ D := norm_nonneg _
    rw [norm_prod, ← Finset.prod_pow, pow_mul]
    have hcard : Fintype.card (Γ ⧸ H) = (Finset.univ : Finset (Γ ⧸ H)).card := rfl
    rw [hcard, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun c _ => mul_nonneg (sq_nonneg _) (pow_nonneg hD0 _)) fun c _ => ?_
    let Bc : FrameMatrix L J₀ := (rep c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B
    have hBc : IsFrame L J₀ (arithmeticAction (rep c)⁻¹.1 J) Bc :=
      isFrame_mul L J₀ (hΓ.1 _ (rep c)⁻¹.2) hB
    have hDc : ‖((Matrix.of Bc)ᴴ * killingMatrix L ℂ * Matrix.of Bc).det‖ = D := by
      change ‖(((rep c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B)ᴴ * killingMatrix L ℂ *
        ((rep c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B)).det‖ = D
      rw [hermitian_killing_mul L J₀ (hΓ.1 _ (rep c)⁻¹.2) B]
    have htri : ‖∑ i : Fin r, α i * θ i Bc‖ ≤ ∑ i : Fin r, ‖α i‖ * ‖θ i Bc‖ := by
      calc ‖∑ i : Fin r, α i * θ i Bc‖ ≤ ∑ i : Fin r, ‖α i * θ i Bc‖ := norm_sum_le _ _
        _ = ∑ i : Fin r, ‖α i‖ * ‖θ i Bc‖ := by simp only [norm_mul]
    have hsq : ‖∑ i : Fin r, α i * θ i Bc‖ ^ 2 ≤ (r : ℝ) * ∑ i : Fin r, (‖α i‖ * ‖θ i Bc‖) ^ 2 := by
      calc ‖∑ i : Fin r, α i * θ i Bc‖ ^ 2
          ≤ (∑ i : Fin r, ‖α i‖ * ‖θ i Bc‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ ((Finset.univ : Finset (Fin r)).card : ℝ) * ∑ i : Fin r, (‖α i‖ * ‖θ i Bc‖) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ = (r : ℝ) * ∑ i : Fin r, (‖α i‖ * ‖θ i Bc‖) ^ 2 := by simp
    calc ‖∑ i : Fin r, α i * θ i Bc‖ ^ 2 * D ^ k
        ≤ ((r : ℝ) * ∑ i : Fin r, (‖α i‖ * ‖θ i Bc‖) ^ 2) * D ^ k :=
          mul_le_mul_of_nonneg_right hsq (pow_nonneg hD0 k)
      _ = (r : ℝ) * ∑ i : Fin r, ‖α i‖ ^ 2 * (‖θ i Bc‖ ^ 2 * D ^ k) := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ (r : ℝ) * ∑ i : Fin r, ‖α i‖ ^ 2 * max (Ci i) 0 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg r)
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← hDc]
          exact (hCi i _ Bc hBc).trans (le_max_left _ _)

/-- Full discharge of Conjunct 1 (`OrbitSubvariety`) of `PureShimura.WellDefined`
from `ZilberPinkHeights.Statement`. -/
theorem orbit_subvariety_of_zilberPinkHeights
    (h : ZilberPinkHeights.Statement)
    {Γ : Subgroup (GL (Fin n) ℤ)}
    (hJ₀ : J₀ ∈ periodPoints L) (hΓ : Arithmetic L J₀ Γ)
    {J : Fin n → ℝ} (hJ : J ∈ hermitianDomain L J₀) :
    Subvariety L J₀ Γ {J' | ∃ γ ∈ Γ, J' = arithmeticAction γ J} := by
  rcases exists_small_and_index_of_arithmetic L J₀ Γ hΓ with ⟨s, hs3, hSmall, hIdx⟩
  rcases h.1 n (toHeightsLattice L) J₀ 3 s hJ₀ hSmall (by decide) (dvd_refl 3) hs3 Γ hIdx with
    ⟨r, θ, ζ, hPM, _, _⟩
  let Γ' : Subgroup (GL (Fin n) ℤ) :=
    Γ ⊓ ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup (toHeightsLattice L) J₀ 3
  let H : Subgroup Γ := Subgroup.comap Γ.subtype Γ'
  have hFin : H.FiniteIndex := finiteIndex_congruenceSubgroup L J₀ hΓ (by decide)
  let : Fintype (Γ ⧸ H) := Fintype.ofFinite (Γ ⧸ H)
  rcases hPM.form with ⟨k, _, _, hθh, _⟩
  have hθ : ∀ i, IsForm L J₀ Γ' k (θ i) := fun i => (isForm_iff L J₀ Γ' k (θ i)).mpr (hθh i)
  obtain ⟨B₀, hB₀⟩ := exists_isFrame_of_mem_hermitianDomain L J₀ hJ
  let v₀ : Fin r → ℂ := fun i => θ i B₀
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    apply hPM.ne
    exact ⟨J, hJ, B₀, hB₀, 1, one_ne_zero, by ext i; simpa [v₀] using (congrFun h0 i).symm⟩
  let F : (Fin r → ℂ) → FrameMatrix L J₀ → ℂ :=
    fun α B => ∏ c : Γ ⧸ H, ∑ i : Fin r, α i * θ i ((Quotient.out c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B)
  have hClosed : Closed L J₀ Γ {J' | ∃ γ ∈ Γ, J' = arithmeticAction γ J} := by
    refine ⟨{f | ∃ α : Fin r → ℂ, (∑ i, α i * v₀ i = 0) ∧ f = F α}, ?_, ?_⟩
    · rintro _ ⟨α, _, rfl⟩
      exact ⟨k * Fintype.card (Γ ⧸ H), isForm_cosetProd L J₀ hΓ hθ α⟩
    · ext J'
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [← (hΓ.1 γ hγ).2]
          exact ⟨J, hJ, rfl⟩
        · rintro _ ⟨α, hα, rfl⟩ B hB
          let γG : Γ := ⟨γ, hγ⟩
          let c : Γ ⧸ H := QuotientGroup.mk γG
          have hmemH : γG⁻¹ * Quotient.out c ∈ H :=
            QuotientGroup.eq.mp (QuotientGroup.out_eq' c).symm
          let hEl : Γ := γG⁻¹ * Quotient.out c
          have hhinv : hEl⁻¹.1 ∈ Γ' := Γ'.inv_mem hmemH
          have hBγ : IsFrame L J₀ J (γ⁻¹.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) := by
            have := isFrame_mul L J₀ (hΓ.1 γ⁻¹ (Γ.inv_mem hγ)) hB
            rwa [arithmeticAction_inv_smul] at this
          obtain ⟨g, hgdet, hBg⟩ := frame_eq_mul L J₀ hB₀ hBγ
          have hfactor : ∑ i : Fin r, α i * θ i ((Quotient.out c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = 0 := by
            have heq : (Quotient.out c)⁻¹ = hEl⁻¹ * γG⁻¹ := by simp [hEl]
            have hθeq : ∀ i, θ i ((Quotient.out c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) =
                (g.det ^ k)⁻¹ * v₀ i := by
              intro i
              have hmat : (Quotient.out c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B =
                  hEl⁻¹.1.1.map (Int.cast : ℤ → ℂ) *
                    Matrix.of (γ⁻¹.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) := by
                change (Quotient.out c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B =
                  hEl⁻¹.1.1.map (Int.cast : ℤ → ℂ) * (γ⁻¹.1.map (Int.cast : ℤ → ℂ) * Matrix.of B)
                rw [← Matrix.mul_assoc, ← map_int_mul]
                have hval : (Quotient.out c)⁻¹.1 = hEl⁻¹.1 * γ⁻¹ := congrArg Subtype.val heq
                rw [hval]
              rw [hmat, (hθ i).inv hEl⁻¹.1 hhinv _ _ hBγ]
              have hwt := (hθ i).wt J B₀ hB₀ g hgdet
              have hgpow : g.det ^ k ≠ 0 := pow_ne_zero k hgdet
              rw [← hBg] at hwt
              have : θ i (γ⁻¹.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) * g.det ^ k = v₀ i := hwt
              rw [← this]
              field_simp [hgpow]
            simp only [hθeq]
            calc ∑ i : Fin r, α i * ((g.det ^ k)⁻¹ * v₀ i)
                = (g.det ^ k)⁻¹ * ∑ i : Fin r, α i * v₀ i := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => by ring
              _ = 0 := by rw [hα, mul_zero]
          exact Finset.prod_eq_zero (Finset.mem_univ c) hfactor
      · rintro ⟨hJ'dom, hall⟩
        obtain ⟨B', hB'⟩ := exists_isFrame_of_mem_hermitianDomain L J₀ hJ'dom
        let vc : (Γ ⧸ H) → Fin r → ℂ :=
          fun c i => θ i ((Quotient.out c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B')
        have ⟨c, s₀, hvc⟩ : ∃ c : Γ ⧸ H, ∃ s₀ : ℂ, vc c = s₀ • v₀ := by
          by_contra hnot
          push Not at hnot
          obtain ⟨α, hα0, hαne⟩ := exists_linearForm_vanish_ne hv₀ vc hnot
          have hzero := hall (F α) ⟨α, hα0, rfl⟩ B' hB'
          have hne : F α B' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => hαne c
          exact hne hzero
        let J'' : Fin n → ℝ := arithmeticAction (Quotient.out c)⁻¹.1 J'
        let B'' : FrameMatrix L J₀ := (Quotient.out c)⁻¹.1.1.map (Int.cast : ℤ → ℂ) * Matrix.of B'
        have hB'' : IsFrame L J₀ J'' B'' := isFrame_mul L J₀ (hΓ.1 _ (Quotient.out c)⁻¹.2) hB'
        have hs₀ : s₀ ≠ 0 := by
          intro h0
          apply hPM.ne
          refine ⟨J'', hB''.1, B'', hB'', 1, one_ne_zero, ?_⟩
          ext i
          have hi := congrFun hvc i
          simp only [vc, h0, zero_smul, Pi.zero_apply] at hi
          exact ((one_mul _).trans hi).symm
        have hcone : ZilberPinkHeights.PureShimuraBounds.cone (toHeightsLattice L) J₀ θ {J} =
            ZilberPinkHeights.PureShimuraBounds.cone (toHeightsLattice L) J₀ θ {J''} := by
          ext x
          constructor
          · rintro ⟨J₁, hJ₁, B₁, hB₁, t, ht, rfl⟩
            rw [Set.mem_singleton_iff] at hJ₁
            rw [hJ₁] at hB₁
            obtain ⟨g, hgdet, hBg⟩ := frame_eq_mul L J₀ hB₀ hB₁
            refine ⟨J'', Set.mem_singleton J'', B'', hB'', t * (g.det ^ k)⁻¹ * s₀⁻¹, ?_, ?_⟩
            · exact mul_ne_zero (mul_ne_zero ht (inv_ne_zero (pow_ne_zero k hgdet))) (inv_ne_zero hs₀)
            · ext i
              have hwt := (hθ i).wt J B₀ hB₀ g hgdet
              rw [← hBg] at hwt
              change θ i B₁ * g.det ^ k = v₀ i at hwt
              have h1 : θ i B₁ = (g.det ^ k)⁻¹ * v₀ i := by
                have hgpow : g.det ^ k ≠ 0 := pow_ne_zero k hgdet
                rw [← hwt]; field_simp [hgpow]
              have h2 : θ i B'' = s₀ * v₀ i := by
                have hi := congrFun hvc i
                simpa only [vc, B'', Pi.smul_apply, smul_eq_mul] using hi
              rw [h1, h2]
              field_simp [hs₀]
          · rintro ⟨J₁, hJ₁, B₁, hB₁, t, ht, rfl⟩
            rw [Set.mem_singleton_iff] at hJ₁
            rw [hJ₁] at hB₁
            obtain ⟨g, hgdet, hBg⟩ := frame_eq_mul L J₀ hB'' hB₁
            refine ⟨J, Set.mem_singleton J, B₀, hB₀, t * (g.det ^ k)⁻¹ * s₀, ?_, ?_⟩
            · exact mul_ne_zero (mul_ne_zero ht (inv_ne_zero (pow_ne_zero k hgdet))) hs₀
            · ext i
              have hwt := (hθ i).wt J'' B'' hB'' g hgdet
              rw [← hBg] at hwt
              change θ i B₁ * g.det ^ k = θ i B'' at hwt
              have h1 : θ i B₁ = (g.det ^ k)⁻¹ * θ i B'' := by
                have hgpow : g.det ^ k ≠ 0 := pow_ne_zero k hgdet
                rw [← hwt]; field_simp [hgpow]
              have h2 : θ i B'' = s₀ * v₀ i := by
                have hi := congrFun hvc i
                simpa only [vc, B'', Pi.smul_apply, smul_eq_mul] using hi
              rw [h1, h2]
              dsimp only [v₀]
              ring
        obtain ⟨γ', hγ', hJ''eq⟩ := hPM.sep J hJ J'' hB''.1 hcone
        change J'' = arithmeticAction γ' J at hJ''eq
        refine ⟨(Quotient.out c).1 * γ', Γ.mul_mem (Quotient.out c).2 hγ'.1, ?_⟩
        rw [arithmeticAction_mul, ← hJ''eq]
        dsimp [J'']
        rw [← arithmeticAction_mul, mul_inv_cancel, arithmeticAction_one]
  refine ⟨hClosed, ⟨J, 1, Γ.one_mem, (arithmeticAction_one J).symm⟩, fun A B hA hB hsub => ?_⟩
  have hJmem : J ∈ A ∪ B := hsub ⟨1, Γ.one_mem, (arithmeticAction_one J).symm⟩
  rcases hJmem with hJA | hJB
  · left
    rintro _ ⟨γ, hγ, rfl⟩
    exact closed_arithmeticAction_mem L J₀ hΓ hA hγ hJA
  · right
    rintro _ ⟨γ, hγ, rfl⟩
    exact closed_arithmeticAction_mem L J₀ hΓ hB hγ hJB

/-- Sharpened cross-file reduction for pure Shimura varieties:
`ZilberPinkHeights.Statement` together with ONLY Conjuncts 2 and 3 of `PureShimura.WellDefined`
(`SpecialSubvariety` and `MaxChainDim`) implies the full `ZilberPinkConjecture.PureShimura.ZilberPink`. -/
theorem pureShimura_zilberPink_of_zilberPinkHeights_and_bailyBorel
    (hH : ZilberPinkHeights.Statement)
    (hSpecSub : ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
      J₀ ∈ periodPoints L → Arithmetic L J₀ Γ →
      ∀ S, Special L J₀ Γ S → Subvariety L J₀ Γ S)
    (hMaxDim : ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
      J₀ ∈ periodPoints L → Arithmetic L J₀ Γ →
      IsGreatest (chains L J₀ Γ (hermitianDomain L J₀)) (complexDimension L J₀)) :
    ZilberPinkConjecture.PureShimura.ZilberPink :=
  pureShimura_zilberPink_of_zilberPinkHeights_and_wellDefined hH fun n L J₀ Γ hJ₀ hΓ =>
    ⟨fun _ hJ => orbit_subvariety_of_zilberPinkHeights L J₀ hH hJ₀ hΓ hJ,
     hSpecSub n L J₀ Γ hJ₀ hΓ,
     hMaxDim n L J₀ Γ hJ₀ hΓ,
     fun _ hW => leastSpecial_of_zilberPinkHeights L J₀ hH hJ₀ hΓ hW⟩

/-! ### Part E: MixedShimura Lie-algebra identities, frames, orbit invariance, and cross-file bridges -/

section MixedShimuraSection

open ZilberPinkConjecture.MixedShimura

omit J₀ in
/-- The Jacobi identity for `adjointMatrix` over any commutative ring. -/
lemma adjointMatrix_commutator (R : Type) [CommRing R] (x y : Fin n → R) :
    adjointMatrix L R x * adjointMatrix L R y - adjointMatrix L R y * adjointMatrix L R x =
      adjointMatrix L R (adjointMatrix L R x *ᵥ y) := by
  have hjacR : ∀ i j,
      (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
      ∑ k, (L.c i k j : R) • (L.c k).map (Int.cast : ℤ → R) := by
    intro i j
    have h := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    simp only [map_sub, map_mul, map_sum, map_zsmul] at h
    simpa [RingHom.mapMatrix_apply, ← Int.cast_smul_eq_zsmul R] using h
  have hjac_entry : ∀ i j a b,
      ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) a b -
        ((L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) a b =
      ∑ k, (L.c i k j : R) * (L.c k a b : R) := by
    intro i j a b
    have := congrFun (congrFun (hjacR i j) a) b
    simpa [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] using this
  ext a b
  simp only [adjointMatrix, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.mulVec, dotProduct]
  calc ∑ r, (∑ i, x i * (L.c i a r : R)) * (∑ j, y j * (L.c j r b : R)) -
        ∑ r, (∑ j, y j * (L.c j a r : R)) * (∑ i, x i * (L.c i r b : R))
      = ∑ i, ∑ j, x i * y j *
          (∑ r, (L.c i a r : R) * (L.c j r b : R) - ∑ r, (L.c j a r : R) * (L.c i r b : R)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_sub]
        simp_rw [Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        · trans (∑ j, ∑ i, ∑ r, y j * x i * ((L.c j a r : R) * (L.c i r b : R)))
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ i, ∑ j, x i * y j * (∑ k, (L.c i k j : R) * (L.c k a b : R)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simpa [Matrix.mul_apply, Matrix.map_apply] using hjac_entry i j a b
    _ = ∑ k, (∑ j, (∑ i, x i * (L.c i k j : R)) * y j) * (L.c k a b : R) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        trans (∑ j, ∑ k, ∑ i, x i * (L.c i k j : R) * y j * (L.c k a b : R))
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
        · rw [Finset.sum_comm]

omit J₀ in
/-- Linearity of `adjointMatrix` in the vector argument. -/
lemma adjointMatrix_add (R : Type) [CommRing R] (x y : Fin n → R) :
    adjointMatrix L R (x + y) = adjointMatrix L R x + adjointMatrix L R y := by
  unfold adjointMatrix
  simp [add_smul, Finset.sum_add_distrib]

omit J₀ in
lemma adjointMatrix_smul (R : Type) [CommRing R] (c : R) (x : Fin n → R) :
    adjointMatrix L R (c • x) = c • adjointMatrix L R x := by
  unfold adjointMatrix
  simp [Finset.smul_sum, smul_smul]

omit J₀ in
lemma adjointMatrix_zero (R : Type) [CommRing R] :
    adjointMatrix L R 0 = 0 := by
  unfold adjointMatrix
  simp

omit J₀ in
lemma adjointMatrix_map_ofReal (x : Fin n → ℝ) :
    (adjointMatrix L ℝ x).map ofReal = adjointMatrix L ℂ (fun i => (x i : ℂ)) := by
  ext a b
  simp [adjointMatrix, Complex.ofReal_sum]

omit J₀ in
lemma adjointMatrix_map_rat (R : Type) [Field R] [CharZero R] (x : Fin n → ℚ) :
    (adjointMatrix L ℚ x).map (Rat.cast : ℚ → R) = adjointMatrix L R (ZilberPinkConjecture.MixedShimura.cast R x) := by
  ext a b
  simp [adjointMatrix, ZilberPinkConjecture.MixedShimura.cast]

lemma datum_deg_complex (D : Datum n) :
    let W := adjointMatrix D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w)
    W * (W - 1) * (W - 2) = 0 := by
  have h := congrArg (Rat.castHom ℂ).mapMatrix D.deg
  simp only [map_mul, map_sub, map_one, map_ofNat, map_zero] at h
  have hW : (Rat.castHom ℂ).mapMatrix (adjointMatrix D.L ℚ D.w) =
      adjointMatrix D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w) := by
    simpa [RingHom.mapMatrix_apply] using adjointMatrix_map_rat D.L ℂ D.w
  simpa [hW] using h

lemma gradedPart_zero_of_ge_three (D : Datum n) {k : ℕ} (hk : 3 ≤ k)
    {z : Fin n → ℂ} (hz : z ∈ gradedPart D.L D.w ℂ k) : z = 0 := by
  set W := adjointMatrix D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w)
  have hdeg : W * (W - 1) * (W - 2) = 0 := datum_deg_complex D
  have hWz : W *ᵥ z = (k : ℂ) • z := hz
  have h2mat : (2 : Matrix (Fin n) (Fin n) ℂ) = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp [Matrix.one_apply, Matrix.ofNat_apply]
  have h1 : (W - 2) *ᵥ z = ((k : ℂ) - 2) • z := by
    rw [Matrix.sub_mulVec, hWz, h2mat, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  have h2 : (W - 1) *ᵥ z = ((k : ℂ) - 1) • z := by
    rw [Matrix.sub_mulVec, hWz, Matrix.one_mulVec, sub_smul, one_smul]
  have h0 : (W * (W - 1) * (W - 2)) *ᵥ z = 0 := by rw [hdeg, Matrix.zero_mulVec]
  rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, h2,
    Matrix.mulVec_smul, hWz, smul_smul, smul_smul] at h0
  have hne : ((k : ℂ) - 2) * ((k : ℂ) - 1) * (k : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact sub_ne_zero.mpr (by exact_mod_cast (show k ≠ 2 by omega))
    · exact sub_ne_zero.mpr (by exact_mod_cast (show k ≠ 1 by omega))
    · exact_mod_cast (show k ≠ 0 by omega)
  have h0' : (((k : ℂ) - 2) * ((k : ℂ) - 1) * (k : ℂ)) • z = 0 := by
    simpa [mul_assoc] using h0
  exact (smul_eq_zero.mp h0').resolve_left hne

lemma adjointMatrix_mulVec_mem_gradedPart (D : Datum n) {a b : ℕ}
    {x y : Fin n → ℂ} (hx : x ∈ gradedPart D.L D.w ℂ a) (hy : y ∈ gradedPart D.L D.w ℂ b) :
    adjointMatrix D.L ℂ x *ᵥ y ∈ gradedPart D.L D.w ℂ (a + b) := by
  set W := adjointMatrix D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w)
  change W *ᵥ (adjointMatrix D.L ℂ x *ᵥ y) = ((a + b : ℕ) : ℂ) • (adjointMatrix D.L ℂ x *ᵥ y)
  have hcomm := adjointMatrix_commutator D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w) x
  have hWx : W *ᵥ x = (a : ℂ) • x := hx
  rw [hWx, adjointMatrix_smul] at hcomm
  have hcomm' : W * adjointMatrix D.L ℂ x =
      adjointMatrix D.L ℂ x * W + (a : ℂ) • adjointMatrix D.L ℂ x :=
    eq_add_of_sub_eq' hcomm
  rw [Matrix.mulVec_mulVec, hcomm', Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hy,
    Matrix.mulVec_smul, Matrix.smul_mulVec, Nat.cast_add, add_smul, add_comm]

/-- Decomposition of any complex vector into its weight-0, weight-1, and weight-2 components. -/
lemma exists_graded_decomp (D : Datum n) (x : Fin n → ℂ) :
    ∃ x₀ x₁ x₂ : Fin n → ℂ,
      x₀ ∈ gradedPart D.L D.w ℂ 0 ∧
      x₁ ∈ gradedPart D.L D.w ℂ 1 ∧
      x₂ ∈ gradedPart D.L D.w ℂ 2 ∧
      x = x₀ + x₁ + x₂ := by
  set W := adjointMatrix D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w)
  have hdeg : W * (W - 1) * (W - 2) = 0 := datum_deg_complex D
  have h2mat : (2 : Matrix (Fin n) (Fin n) ℂ) = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp [Matrix.one_apply, Matrix.ofNat_apply]
  let E₀ : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • ((W - 1) * (W - 2))
  let E₁ : Matrix (Fin n) (Fin n) ℂ := -(W * (W - 2))
  let E₂ : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • (W * (W - 1))
  refine ⟨E₀ *ᵥ x, E₁ *ᵥ x, E₂ *ᵥ x, ?_, ?_, ?_, ?_⟩
  · change W *ᵥ (E₀ *ᵥ x) = (0 : ℂ) • (E₀ *ᵥ x)
    rw [Matrix.mulVec_mulVec, zero_smul]
    have : W * E₀ = 0 := by
      simp only [E₀, mul_smul_comm, ← Matrix.mul_assoc, hdeg, smul_zero]
    rw [this, Matrix.zero_mulVec]
  · change W *ᵥ (E₁ *ᵥ x) = (1 : ℂ) • (E₁ *ᵥ x)
    rw [Matrix.mulVec_mulVec, one_smul]
    have : (W - 1) * E₁ = 0 := by
      simp only [E₁, mul_neg, neg_eq_zero]
      calc (W - 1) * (W * (W - 2)) = W * (W - 1) * (W - 2) := by noncomm_ring
        _ = 0 := hdeg
    have hWE₁ : W * E₁ = E₁ := sub_eq_zero.mp (by rwa [Matrix.sub_mul, Matrix.one_mul] at this)
    rw [hWE₁]
  · change W *ᵥ (E₂ *ᵥ x) = (2 : ℂ) • (E₂ *ᵥ x)
    rw [Matrix.mulVec_mulVec]
    have : (W - 2) * E₂ = 0 := by
      simp only [E₂, mul_smul_comm]
      have hcomm : (W - 2) * (W * (W - 1)) = W * (W - 1) * (W - 2) := by noncomm_ring
      rw [hcomm, hdeg, smul_zero]
    have hWE₂ : W * E₂ = (2 : ℂ) • E₂ := by
      rw [Matrix.sub_mul, h2mat, smul_mul_assoc, Matrix.one_mul] at this
      exact sub_eq_zero.mp this
    rw [hWE₂, Matrix.smul_mulVec]
  · have hsum : E₀ + E₁ + E₂ = 1 := by
      simp only [E₀, E₁, E₂, h2mat, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        mul_smul_comm, smul_sub, smul_smul]
      module
    rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, hsum, Matrix.one_mulVec]

lemma adjointMatrix_mulVec_mem_gradedPart_two (D : Datum n)
    {s : Fin n → ℂ} (hs : s ∈ gradedPart D.L D.w ℂ 2) (x : Fin n → ℂ) :
    adjointMatrix D.L ℂ s *ᵥ x ∈ gradedPart D.L D.w ℂ 2 := by
  obtain ⟨x₀, x₁, x₂, hx₀, hx₁, hx₂, rfl⟩ := exists_graded_decomp D x
  rw [Matrix.mulVec_add, Matrix.mulVec_add]
  have h1 : adjointMatrix D.L ℂ s *ᵥ x₁ = 0 :=
    gradedPart_zero_of_ge_three D (by omega) (adjointMatrix_mulVec_mem_gradedPart D hs hx₁)
  have h2 : adjointMatrix D.L ℂ s *ᵥ x₂ = 0 :=
    gradedPart_zero_of_ge_three D (by omega) (adjointMatrix_mulVec_mem_gradedPart D hs hx₂)
  rw [h1, h2, add_zero, add_zero]
  simpa using adjointMatrix_mulVec_mem_gradedPart D hs hx₀

lemma adjointMatrix_graded2_mul_eq_zero (D : Datum n)
    {s₁ s₂ : Fin n → ℂ} (hs₁ : s₁ ∈ gradedPart D.L D.w ℂ 2)
    (hs₂ : s₂ ∈ gradedPart D.L D.w ℂ 2) :
    adjointMatrix D.L ℂ s₁ * adjointMatrix D.L ℂ s₂ = 0 := by
  ext i j
  have h := congrFun (gradedPart_zero_of_ge_three D (by omega)
    (adjointMatrix_mulVec_mem_gradedPart D hs₁
      (adjointMatrix_mulVec_mem_gradedPart_two D hs₂ (Pi.single j 1)))) i
  rw [Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single_one] using h

lemma one_add_ad_graded2_conj (D : Datum n)
    {s : Fin n → ℂ} (hs : s ∈ gradedPart D.L D.w ℂ 2) (x : Fin n → ℂ) :
    (1 + adjointMatrix D.L ℂ s) * adjointMatrix D.L ℂ x =
      adjointMatrix D.L ℂ ((1 + adjointMatrix D.L ℂ s) *ᵥ x) * (1 + adjointMatrix D.L ℂ s) := by
  have hcomm := adjointMatrix_commutator D.L ℂ s x
  have hzero : adjointMatrix D.L ℂ (adjointMatrix D.L ℂ s *ᵥ x) * adjointMatrix D.L ℂ s = 0 :=
    adjointMatrix_graded2_mul_eq_zero D (adjointMatrix_mulVec_mem_gradedPart_two D hs x) hs
  rw [Matrix.add_mulVec, Matrix.one_mulVec, adjointMatrix_add]
  have hcomm' : adjointMatrix D.L ℂ s * adjointMatrix D.L ℂ x =
      adjointMatrix D.L ℂ x * adjointMatrix D.L ℂ s +
        adjointMatrix D.L ℂ (adjointMatrix D.L ℂ s *ᵥ x) := eq_add_of_sub_eq' hcomm
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hcomm', hzero, add_zero]
  abel

lemma exp_ad_graded1_conj (D : Datum n)
    {v : Fin n → ℂ} (hv : v ∈ gradedPart D.L D.w ℂ 1) (x : Fin n → ℂ) :
    let h := 1 + adjointMatrix D.L ℂ v + (2 : ℂ)⁻¹ • adjointMatrix D.L ℂ v ^ 2
    h * adjointMatrix D.L ℂ x = adjointMatrix D.L ℂ (h *ᵥ x) * h := by
  intro h
  set V := adjointMatrix D.L ℂ v
  have hV_der : ∀ a b : Fin n → ℂ,
      V *ᵥ (adjointMatrix D.L ℂ a *ᵥ b) =
        adjointMatrix D.L ℂ (V *ᵥ a) *ᵥ b + adjointMatrix D.L ℂ a *ᵥ (V *ᵥ b) := by
    intro a b
    have hc := adjointMatrix_commutator D.L ℂ v a
    have hc' : V * adjointMatrix D.L ℂ a =
        adjointMatrix D.L ℂ (V *ᵥ a) + adjointMatrix D.L ℂ a * V := by
      have := eq_add_of_sub_eq' hc; rw [add_comm] at this; exact this
    rw [Matrix.mulVec_mulVec, hc', Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  have hV2_der : ∀ a b : Fin n → ℂ,
      (V ^ 2) *ᵥ (adjointMatrix D.L ℂ a *ᵥ b) =
        adjointMatrix D.L ℂ ((V ^ 2) *ᵥ a) *ᵥ b +
        (2 : ℂ) • (adjointMatrix D.L ℂ (V *ᵥ a) *ᵥ (V *ᵥ b)) +
        adjointMatrix D.L ℂ a *ᵥ ((V ^ 2) *ᵥ b) := by
    intro a b
    rw [sq, ← Matrix.mulVec_mulVec, hV_der a b, Matrix.mulVec_add, hV_der (V *ᵥ a) b,
      hV_der a (V *ᵥ b)]
    simp only [Matrix.mulVec_mulVec, ← sq]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hV2_mem2 : ∀ a : Fin n → ℂ, (V ^ 2) *ᵥ a ∈ gradedPart D.L D.w ℂ 2 := by
    intro a
    obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, rfl⟩ := exists_graded_decomp D a
    rw [sq, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_add, Matrix.mulVec_add]
    have h1 : V *ᵥ (V *ᵥ a₁) = 0 :=
      gradedPart_zero_of_ge_three D (by omega)
        (adjointMatrix_mulVec_mem_gradedPart D hv (adjointMatrix_mulVec_mem_gradedPart D hv ha₁))
    have h2 : V *ᵥ a₂ = 0 :=
      gradedPart_zero_of_ge_three D (by omega) (adjointMatrix_mulVec_mem_gradedPart D hv ha₂)
    rw [h1, h2, Matrix.mulVec_zero, add_zero, add_zero]
    simpa using adjointMatrix_mulVec_mem_gradedPart D hv (adjointMatrix_mulVec_mem_gradedPart D hv ha₀)
  have hV_im : ∀ b : Fin n → ℂ, ∃ b₁ b₂, b₁ ∈ gradedPart D.L D.w ℂ 1 ∧ b₂ ∈ gradedPart D.L D.w ℂ 2 ∧
      V *ᵥ b = b₁ + b₂ := by
    intro b
    obtain ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, rfl⟩ := exists_graded_decomp D b
    have h2 : V *ᵥ b₂ = 0 :=
      gradedPart_zero_of_ge_three D (by omega) (adjointMatrix_mulVec_mem_gradedPart D hv hb₂)
    refine ⟨V *ᵥ b₀, V *ᵥ b₁, ?_, ?_, ?_⟩
    · simpa using adjointMatrix_mulVec_mem_gradedPart D hv hb₀
    · simpa using adjointMatrix_mulVec_mem_gradedPart D hv hb₁
    · rw [Matrix.mulVec_add, Matrix.mulVec_add, h2, add_zero]
  have hkill1 : ∀ a b : Fin n → ℂ, adjointMatrix D.L ℂ ((V ^ 2) *ᵥ a) *ᵥ (V *ᵥ b) = 0 := by
    intro a b
    obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := hV_im b
    rw [hb, Matrix.mulVec_add,
      gradedPart_zero_of_ge_three D (by omega) (adjointMatrix_mulVec_mem_gradedPart D (hV2_mem2 a) hb₁),
      gradedPart_zero_of_ge_three D (by omega) (adjointMatrix_mulVec_mem_gradedPart D (hV2_mem2 a) hb₂),
      add_zero]
  have hkill2 : ∀ a b : Fin n → ℂ, adjointMatrix D.L ℂ (V *ᵥ a) *ᵥ ((V ^ 2) *ᵥ b) = 0 := by
    intro a b
    obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := hV_im a
    rw [ha, adjointMatrix_add, Matrix.add_mulVec,
      gradedPart_zero_of_ge_three D (by omega) (adjointMatrix_mulVec_mem_gradedPart D ha₁ (hV2_mem2 b)),
      gradedPart_zero_of_ge_three D (by omega) (adjointMatrix_mulVec_mem_gradedPart D ha₂ (hV2_mem2 b)),
      add_zero]
  have hkill3 : ∀ a b : Fin n → ℂ, adjointMatrix D.L ℂ ((V ^ 2) *ᵥ a) *ᵥ ((V ^ 2) *ᵥ b) = 0 := by
    intro a b
    exact gradedPart_zero_of_ge_three D (by omega)
      (adjointMatrix_mulVec_mem_gradedPart D (hV2_mem2 a) (hV2_mem2 b))
  have hvec : ∀ y : Fin n → ℂ, h *ᵥ (adjointMatrix D.L ℂ x *ᵥ y) =
      adjointMatrix D.L ℂ (h *ᵥ x) *ᵥ (h *ᵥ y) := by
    intro y
    have hh : h = 1 + V + (2 : ℂ)⁻¹ • V ^ 2 := rfl
    rw [hh]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, adjointMatrix_add,
      adjointMatrix_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hV_der, hV2_der,
      hkill1, hkill2, hkill3, smul_zero, add_zero, smul_add, smul_smul]
    have hhalf : ((2 : ℂ)⁻¹ * 2) = 1 := inv_mul_cancel₀ two_ne_zero
    rw [hhalf, one_smul]
    abel
  ext i j
  have := congrFun (hvec (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at this
  simpa [Matrix.mulVec_single_one] using this

lemma ad_cube_eq_ad_pure (D : Datum n) {J : Fin n → ℝ} (hJ : Pure D J) :
    let μp : Fin n → ℂ := fun i => -I * (J i : ℂ) - (D.w i : ℂ) / 2
    adjointMatrix D.L ℂ μp ^ 3 = adjointMatrix D.L ℂ μp := by
  intro μp
  set X := adjointMatrix D.L ℂ μp
  set W := adjointMatrix D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w)
  set AJ := adjointMatrix D.L ℂ (fun i => (J i : ℂ))
  have hX : X = (-I) • AJ + (-1 / 2 : ℂ) • W := by
    have hμp : μp = (-I) • (fun i => (J i : ℂ)) + (-1 / 2 : ℂ) • ZilberPinkConjecture.MixedShimura.cast ℂ D.w := by
      ext i; simp [μp, ZilberPinkConjecture.MixedShimura.cast]; ring
    rw [show X = adjointMatrix D.L ℂ μp from rfl, hμp, adjointMatrix_add,
      adjointMatrix_smul, adjointMatrix_smul]
  have hAJ_real : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℂ),
      M.map ofReal *ᵥ y = fun i =>
        ((M *ᵥ (fun j => (y j).re)) i : ℂ) + ((M *ᵥ (fun j => (y j).im)) i : ℂ) * I := by
    intro M y; ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    calc ∑ j, ((M i j : ℝ) : ℂ) * y j
        = ∑ j, (((M i j * (y j).re : ℝ) : ℂ) + ((M i j * (y j).im : ℝ) : ℂ) * I) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_lhs => rw [← Complex.re_add_im (y j)]
          push_cast; ring
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          simp [Complex.ofReal_sum]
  have hWmap : W = (adjointMatrix D.L ℝ (ZilberPinkConjecture.MixedShimura.cast ℝ D.w)).map ofReal := by
    rw [adjointMatrix_map_ofReal]; rfl
  have hJ_real_grad : ∀ k (y : Fin n → ℂ), y ∈ gradedPart D.L D.w ℂ k →
      (fun i => (y i).re) ∈ gradedPart D.L D.w ℝ k ∧ (fun i => (y i).im) ∈ gradedPart D.L D.w ℝ k := by
    intro k y hy
    constructor
    · ext i
      have hi := congrArg Complex.re (congrFun hy i)
      change ((W *ᵥ y) i).re = (((k : ℂ) • y) i).re at hi
      rw [hWmap, hAJ_real] at hi
      simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hi
    · ext i
      have hi := congrArg Complex.im (congrFun hy i)
      change ((W *ᵥ y) i).im = (((k : ℂ) • y) i).im at hi
      rw [hWmap, hAJ_real] at hi
      simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using hi
  have hAJ_map : AJ = (adjointMatrix D.L ℝ J).map ofReal := (adjointMatrix_map_ofReal D.L J).symm
  have hAJ_W : W * AJ = AJ * W := by
    have hcomm := adjointMatrix_commutator D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w) (fun i => (J i : ℂ))
    have hWJ : W *ᵥ (fun i => (J i : ℂ)) = 0 := by
      have hJr : adjointMatrix D.L ℝ (ZilberPinkConjecture.MixedShimura.cast ℝ D.w) *ᵥ J = 0 := by
        simpa [gradedPart] using hJ.1
      rw [hWmap, hAJ_real]
      ext i
      have h0im : (fun j : Fin n => ((J j : ℂ)).im) = 0 := by ext j; simp
      have hre : (fun j : Fin n => ((J j : ℂ)).re) = J := by ext j; simp
      rw [h0im, hre, hJr, Matrix.mulVec_zero]
      simp
    rw [hWJ, adjointMatrix_zero] at hcomm
    exact sub_eq_zero.mp hcomm
  have hX_cube_vec : ∀ y : Fin n → ℂ, (X ^ 3) *ᵥ y = X *ᵥ y := by
    intro y
    obtain ⟨y₀, y₁, y₂, hy₀, hy₁, hy₂, rfl⟩ := exists_graded_decomp D y
    have h0 : (X ^ 3) *ᵥ y₀ = X *ᵥ y₀ := by
      have hAJ_mem0 : ∀ z ∈ gradedPart D.L D.w ℂ 0, AJ *ᵥ z ∈ gradedPart D.L D.w ℂ 0 := by
        intro z hz
        change W *ᵥ (AJ *ᵥ z) = ((0 : ℕ) : ℂ) • (AJ *ᵥ z)
        rw [Matrix.mulVec_mulVec, hAJ_W, ← Matrix.mulVec_mulVec, hz, Nat.cast_zero, zero_smul,
          Matrix.mulVec_zero, zero_smul]
      have hXy : ∀ z ∈ gradedPart D.L D.w ℂ 0, X *ᵥ z = (-I) • (AJ *ᵥ z) := by
        intro z hz
        rw [hX, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hz,
          Nat.cast_zero, zero_smul, smul_zero, add_zero]
      have h3 : (AJ ^ 3) *ᵥ y₀ = -(AJ *ᵥ y₀) := by
        obtain ⟨hre, him⟩ := hJ_real_grad 0 y₀ hy₀
        have hAJ3 : AJ ^ 3 = (adjointMatrix D.L ℝ J ^ 3).map ofReal := by
          rw [hAJ_map, map_ofReal_eq, ← map_pow, ← map_ofReal_eq]
        rw [hAJ3, hAJ_map, hAJ_real, hAJ_real, (hJ.2.1 _ hre).1, (hJ.2.1 _ him).1]
        ext i; simp; ring
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec, pow_one,
        hXy y₀ hy₀, Matrix.mulVec_smul, hXy _ (hAJ_mem0 y₀ hy₀),
        Matrix.mulVec_smul, Matrix.mulVec_smul, hXy _ (hAJ_mem0 _ (hAJ_mem0 y₀ hy₀)),
        smul_smul, smul_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← sq AJ, ← pow_succ AJ 2, h3, smul_neg]
      have hI3 : (-I) * (-I) * (-I) = I := by rw [neg_mul_neg, I_mul_I, neg_one_mul, neg_neg]
      rw [hI3, neg_smul]
    have h1 : (X ^ 3) *ᵥ y₁ = X *ᵥ y₁ := by
      have hAJ_mem1 : ∀ z ∈ gradedPart D.L D.w ℂ 1, AJ *ᵥ z ∈ gradedPart D.L D.w ℂ 1 := by
        intro z hz
        change W *ᵥ (AJ *ᵥ z) = ((1 : ℕ) : ℂ) • (AJ *ᵥ z)
        rw [Matrix.mulVec_mulVec, hAJ_W, ← Matrix.mulVec_mulVec, hz, Nat.cast_one, one_smul, one_smul]
      have hXy : ∀ z ∈ gradedPart D.L D.w ℂ 1, X *ᵥ z = (-I) • (AJ *ᵥ z) + (-1 / 2 : ℂ) • z := by
        intro z hz
        rw [hX, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hz, Nat.cast_one, one_smul]
      have hAJ2 : (AJ ^ 2) *ᵥ y₁ = (-1 / 4 : ℂ) • y₁ := by
        obtain ⟨hre, him⟩ := hJ_real_grad 1 y₁ hy₁
        rcases hJ.2.2.1 with ⟨χ, hχ⟩
        have hre4 := (hχ _ hre).1
        have him4 := (hχ _ him).1
        have hAJ2m : AJ ^ 2 = (adjointMatrix D.L ℝ J ^ 2).map ofReal := by
          rw [hAJ_map, map_ofReal_eq, ← map_pow, ← map_ofReal_eq]
        rw [hAJ2m, hAJ_real]
        ext i
        have h1r := congrFun hre4 i
        have h1i := congrFun him4 i
        simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h1r h1i
        have hr' : (adjointMatrix D.L ℝ J ^ 2 *ᵥ fun j => (y₁ j).re) i = -(y₁ i).re / 4 := by linarith
        have hi' : (adjointMatrix D.L ℝ J ^ 2 *ᵥ fun j => (y₁ j).im) i = -(y₁ i).im / 4 := by linarith
        rw [hr', hi']
        simp only [Pi.smul_apply, smul_eq_mul]
        conv_rhs => rw [← Complex.re_add_im (y₁ i)]
        push_cast; ring
      have hX2 : (X ^ 2) *ᵥ y₁ = -(X *ᵥ y₁) := by
        rw [sq, ← Matrix.mulVec_mulVec, hXy y₁ hy₁, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hXy _ (hAJ_mem1 y₁ hy₁), hXy y₁ hy₁,
          smul_add, smul_smul, smul_smul, Matrix.mulVec_mulVec, ← sq AJ, hAJ2,
          smul_add, smul_smul, smul_smul, smul_smul]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring_nf; rw [I_sq]; ring
      rw [pow_succ', ← Matrix.mulVec_mulVec, hX2, Matrix.mulVec_neg,
        show X *ᵥ (X *ᵥ y₁) = (X ^ 2) *ᵥ y₁ by rw [sq, ← Matrix.mulVec_mulVec], hX2, neg_neg]
    have h2 : (X ^ 3) *ᵥ y₂ = X *ᵥ y₂ := by
      have hAJ0 : AJ *ᵥ y₂ = 0 := by
        obtain ⟨hre, him⟩ := hJ_real_grad 2 y₂ hy₂
        rw [hAJ_map, hAJ_real, hJ.2.2.2 _ hre, hJ.2.2.2 _ him]
        ext i; simp
      have hXy2 : X *ᵥ y₂ = -y₂ := by
        rw [hX, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hAJ0, smul_zero,
          zero_add, hy₂, smul_smul]
        norm_num
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec, pow_one,
        hXy2, Matrix.mulVec_neg, hXy2, neg_neg, hXy2]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, h0, h1, h2]
  ext i j
  have := congrFun (hX_cube_vec (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

lemma ad_cube_eq_ad_of_mem_periodPoints (D : Datum n) {μ : Fin n → ℂ}
    (hμ : μ ∈ ZilberPinkConjecture.MixedShimura.periodPoints D) :
    adjointMatrix D.L ℂ μ ^ 3 = adjointMatrix D.L ℂ μ := by
  rcases hμ with ⟨J, v, s, hJ, hv, hs, rfl⟩
  let vC : Fin n → ℂ := fun i => (v i : ℂ)
  have hvC : vC ∈ gradedPart D.L D.w ℂ 1 := by
    change adjointMatrix D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w) *ᵥ vC = (1 : ℂ) • vC
    have hvr : adjointMatrix D.L ℝ (ZilberPinkConjecture.MixedShimura.cast ℝ D.w) *ᵥ v = (1 : ℝ) • v := hv
    ext i
    have hi := congrFun hvr i
    have hmap := congrArg ofReal hi
    have hWmap : adjointMatrix D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w) =
        (adjointMatrix D.L ℝ (ZilberPinkConjecture.MixedShimura.cast ℝ D.w)).map ofReal := by
      rw [adjointMatrix_map_ofReal]; rfl
    rw [hWmap]
    simpa [vC, Matrix.mulVec, dotProduct, Complex.ofReal_sum] using hmap
  let g₁ : Matrix (Fin n) (Fin n) ℂ := 1 + adjointMatrix D.L ℂ s
  let g₂ : Matrix (Fin n) (Fin n) ℂ :=
    1 + adjointMatrix D.L ℂ vC + (2 : ℂ)⁻¹ • adjointMatrix D.L ℂ vC ^ 2
  have hg₂eq : (1 + adjointMatrix D.L ℝ v + (2 : ℝ)⁻¹ • adjointMatrix D.L ℝ v ^ 2).map ofReal = g₂ := by
    have hsq : (adjointMatrix D.L ℝ v ^ 2).map ofReal = adjointMatrix D.L ℂ vC ^ 2 := by
      rw [map_ofReal_eq, map_pow, ← map_ofReal_eq, adjointMatrix_map_ofReal]
    rw [map_ofReal_eq, map_add, map_add, map_one]
    have hsm : Complex.ofRealHom.mapMatrix ((2 : ℝ)⁻¹ • adjointMatrix D.L ℝ v ^ 2) =
        (2 : ℂ)⁻¹ • adjointMatrix D.L ℂ vC ^ 2 := by
      ext i j
      have hsq' := congrFun (congrFun hsq i) j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofRealHom_eq_coe] at hsq' ⊢
      push_cast
      rw [hsq']
    rw [hsm, ← map_ofReal_eq, adjointMatrix_map_ofReal]
  have hg₁_inv : (1 - adjointMatrix D.L ℂ s) * g₁ = 1 := by
    simp only [g₁, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      adjointMatrix_graded2_mul_eq_zero D hs hs, sub_zero, sub_add_cancel]
  have hg₁_inv' : g₁ * (1 - adjointMatrix D.L ℂ s) = 1 := by
    simp only [g₁, Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
      adjointMatrix_graded2_mul_eq_zero D hs hs, add_zero, add_sub_cancel_right]
  have hV3 : adjointMatrix D.L ℂ vC ^ 3 = 0 := by
    ext i j
    have hV2 : (adjointMatrix D.L ℂ vC ^ 2) *ᵥ (Pi.single j 1) ∈ gradedPart D.L D.w ℂ 2 := by
      obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha⟩ := exists_graded_decomp D (Pi.single j 1)
      rw [ha, sq, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_add, Matrix.mulVec_add]
      have h1 : adjointMatrix D.L ℂ vC *ᵥ (adjointMatrix D.L ℂ vC *ᵥ a₁) = 0 :=
        gradedPart_zero_of_ge_three D (by omega)
          (adjointMatrix_mulVec_mem_gradedPart D hvC
            (adjointMatrix_mulVec_mem_gradedPart D hvC ha₁))
      have h2 : adjointMatrix D.L ℂ vC *ᵥ a₂ = 0 :=
        gradedPart_zero_of_ge_three D (by omega)
          (adjointMatrix_mulVec_mem_gradedPart D hvC ha₂)
      rw [h1, h2, Matrix.mulVec_zero, add_zero, add_zero]
      simpa using adjointMatrix_mulVec_mem_gradedPart D hvC
        (adjointMatrix_mulVec_mem_gradedPart D hvC ha₀)
    have h3 : adjointMatrix D.L ℂ vC *ᵥ ((adjointMatrix D.L ℂ vC ^ 2) *ᵥ Pi.single j 1) = 0 :=
      gradedPart_zero_of_ge_three D (by omega) (adjointMatrix_mulVec_mem_gradedPart D hvC hV2)
    rw [Matrix.mulVec_mulVec, ← pow_succ'] at h3
    have := congrFun h3 i
    simpa [Matrix.mulVec_single_one] using this
  have hV4 : adjointMatrix D.L ℂ vC ^ 2 * adjointMatrix D.L ℂ vC ^ 2 = 0 := by
    rw [← pow_add, show 2 + 2 = 1 + 3 from rfl, pow_add, hV3, mul_zero]
  have hV3a : adjointMatrix D.L ℂ vC ^ 2 * adjointMatrix D.L ℂ vC = 0 := by rw [← pow_succ, hV3]
  have hV3b : adjointMatrix D.L ℂ vC * adjointMatrix D.L ℂ vC ^ 2 = 0 := by rw [← pow_succ', hV3]
  have hV2 : adjointMatrix D.L ℂ vC * adjointMatrix D.L ℂ vC = adjointMatrix D.L ℂ vC ^ 2 := (sq _).symm
  have hg₂_inv : (1 - adjointMatrix D.L ℂ vC + (2 : ℂ)⁻¹ • adjointMatrix D.L ℂ vC ^ 2) * g₂ = 1 := by
    simp only [g₂, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      smul_mul_assoc, mul_smul_comm, hV4, hV3a, hV3b, hV2, smul_zero, add_zero, sub_zero]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hg₂_inv' : g₂ * (1 - adjointMatrix D.L ℂ vC + (2 : ℂ)⁻¹ • adjointMatrix D.L ℂ vC ^ 2) = 1 := by
    simp only [g₂, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      smul_mul_assoc, mul_smul_comm, hV4, hV3a, hV3b, hV2, smul_zero, add_zero]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let μp : Fin n → ℂ := fun i => -I * (J i : ℂ) - (D.w i : ℂ) / 2
  set G : Matrix (Fin n) (Fin n) ℂ := g₁ * g₂
  have hconj : G * adjointMatrix D.L ℂ μp =
      adjointMatrix D.L ℂ (G *ᵥ μp) * G := by
    show (g₁ * g₂) * adjointMatrix D.L ℂ μp = adjointMatrix D.L ℂ ((g₁ * g₂) *ᵥ μp) * (g₁ * g₂)
    rw [Matrix.mul_assoc, exp_ad_graded1_conj D hvC μp, ← Matrix.mul_assoc,
      one_add_ad_graded2_conj D hs (g₂ *ᵥ μp), Matrix.mul_assoc, Matrix.mulVec_mulVec]
  let ginv := (1 - adjointMatrix D.L ℂ vC + (2 : ℂ)⁻¹ • adjointMatrix D.L ℂ vC ^ 2) *
    (1 - adjointMatrix D.L ℂ s)
  have hginv_mul : ginv * G = 1 := by
    change ginv * (g₁ * g₂) = 1
    simp only [ginv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 - adjointMatrix D.L ℂ s) g₁ g₂, hg₁_inv, Matrix.one_mul, hg₂_inv]
  have hmul_ginv : G * ginv = 1 := by
    change (g₁ * g₂) * ginv = 1
    simp only [ginv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g₂ _ _, hg₂_inv', Matrix.one_mul, hg₁_inv']
  have had_eq : adjointMatrix D.L ℂ (G *ᵥ μp) = G * adjointMatrix D.L ℂ μp * ginv := by
    have h1 := congrArg (· * ginv) hconj
    rw [Matrix.mul_assoc (adjointMatrix D.L ℂ (G *ᵥ μp)) G ginv, hmul_ginv, Matrix.mul_one] at h1
    exact h1.symm
  rw [hg₂eq]
  change adjointMatrix D.L ℂ (G *ᵥ μp) ^ 3 = adjointMatrix D.L ℂ (G *ᵥ μp)
  rw [had_eq]
  set A := adjointMatrix D.L ℂ μp
  calc (G * A * ginv) ^ 3
      = G * (A ^ 3) * ginv := by
        simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
        have h1 : ginv * (G * (A * ginv)) = A * ginv := by
          rw [← Matrix.mul_assoc ginv G, hginv_mul, Matrix.one_mul]
        rw [h1]
        have h2 : ginv * (G * (A * (A * ginv))) = A * (A * ginv) := by
          rw [← Matrix.mul_assoc ginv G, hginv_mul, Matrix.one_mul]
        rw [h2]
    _ = G * A * ginv := by rw [ad_cube_eq_ad_pure D hJ]

/-- Unconditional existence of a frame for every point in a mixed Shimura Hermitian domain. -/
theorem mixedShimura_exists_isFrame_of_mem_hermitianDomain (D : Datum n) {μ₀ μ : Fin n → ℂ}
    (hμ : μ ∈ ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀) :
    ∃ B : ZilberPinkConjecture.MixedShimura.FrameMatrix D μ₀,
      ZilberPinkConjecture.MixedShimura.IsFrame D μ₀ μ B := by
  have hμ₀ : μ₀ ∈ ZilberPinkConjecture.MixedShimura.periodPoints D := by
    by_contra h
    rw [ZilberPinkConjecture.MixedShimura.hermitianDomain, connectedComponentIn_eq_empty h] at hμ
    exact hμ
  let P : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
    fun x => (1 / 2 : ℂ) • ((adjointMatrix D.L ℂ x)ᵀ ^ 2 - (adjointMatrix D.L ℂ x)ᵀ)
  have hP_props : ∀ x ∈ ZilberPinkConjecture.MixedShimura.periodPoints D,
      P x * P x = P x ∧
      (adjointMatrix D.L ℂ x)ᵀ * P x = -P x ∧
      LinearMap.range (P x).mulVecLin = LinearMap.ker ((adjointMatrix D.L ℂ x)ᵀ + 1).mulVecLin := by
    intro x hx
    set X := (adjointMatrix D.L ℂ x)ᵀ
    have hPx : P x = (1 / 2 : ℂ) • (X ^ 2 - X) := rfl
    have hX3 : X ^ 3 = X := by
      have := congrArg Matrix.transpose (ad_cube_eq_ad_of_mem_periodPoints D hx)
      simpa [X, Matrix.transpose_pow] using this
    have hX4 : X ^ 2 * X ^ 2 = X ^ 2 := by
      rw [← pow_add, show 2 + 2 = 1 + 3 from rfl, pow_add, hX3, pow_one, ← sq]
    have hX3a : X ^ 2 * X = X := by rw [← pow_succ, hX3]
    have hX3b : X * X ^ 2 = X := by rw [← pow_succ', hX3]
    have hX2 : X * X = X ^ 2 := (sq X).symm
    have hidem : P x * P x = P x := by
      rw [hPx]
      simp only [smul_mul_smul_comm, Matrix.sub_mul, Matrix.mul_sub, hX4, hX3a, hX3b, hX2]
      ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    have heig : X * P x = -P x := by
      rw [hPx]
      simp only [mul_smul_comm, Matrix.mul_sub, hX3b, hX2]
      ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
    refine ⟨hidem, heig, ?_⟩
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨w, rfl⟩
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, heig, Matrix.neg_mulVec,
        neg_add_cancel]
    · intro hv
      rw [Matrix.add_mulVec, Matrix.one_mulVec] at hv
      have hXv : X *ᵥ v = -v := eq_neg_of_add_eq_zero_left hv
      refine ⟨v, ?_⟩
      rw [hPx, Matrix.smul_mulVec, Matrix.sub_mulVec, sq, ← Matrix.mulVec_mulVec, hXv,
        Matrix.mulVec_neg, hXv, neg_neg, sub_neg_eq_add]
      ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hP_rank : ∀ x ∈ ZilberPinkConjecture.MixedShimura.periodPoints D,
      (P x).rank = n - (adjointMatrix D.L ℂ x + 1).rank := by
    intro x hx
    obtain ⟨_, _, hrange⟩ := hP_props x hx
    have h1 : (P x).rank = Module.finrank ℂ (LinearMap.ker ((adjointMatrix D.L ℂ x)ᵀ + 1).mulVecLin) := by
      change Module.finrank ℂ (LinearMap.range (P x).mulVecLin) = _
      rw [hrange]
    have hrn := LinearMap.finrank_range_add_finrank_ker ((adjointMatrix D.L ℂ x)ᵀ + 1).mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    have htr : ((adjointMatrix D.L ℂ x)ᵀ + 1).rank = (adjointMatrix D.L ℂ x + 1).rank := by
      rw [show (adjointMatrix D.L ℂ x)ᵀ + 1 = (adjointMatrix D.L ℂ x + 1)ᵀ by
        rw [Matrix.transpose_add, Matrix.transpose_one]]
      exact Matrix.rank_transpose _
    have hrank_eq : Module.finrank ℂ (LinearMap.range ((adjointMatrix D.L ℂ x)ᵀ + 1).mulVecLin) =
        (adjointMatrix D.L ℂ x + 1).rank := htr
    omega
  have hP_trace : ∀ x ∈ ZilberPinkConjecture.MixedShimura.periodPoints D,
      ((P x).rank : ℝ) = ((P x).trace).re := by
    intro x hx
    have h := congrArg Complex.re (rank_eq_trace_of_mul_self (P x) (hP_props x hx).1)
    simpa using h
  have hcont_trace : Continuous fun x : Fin n → ℂ => ((P x).trace).re := by
    unfold P adjointMatrix Matrix.trace Matrix.diag
    fun_prop
  have hcont_rank : ContinuousOn (fun x => (P x).rank)
      (ZilberPinkConjecture.MixedShimura.periodPoints D) := by
    rw [Nat.isClosedEmbedding_coe_real.isEmbedding.continuousOn_iff]
    exact hcont_trace.continuousOn.congr fun x hx => hP_trace x hx
  have hrank_eq : (P μ).rank = ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ := by
    have hconst := isPreconnected_connectedComponentIn.constant
      (hcont_rank.mono (connectedComponentIn_subset _ _)) hμ (mem_connectedComponentIn hμ₀)
    rw [hconst, hP_rank μ₀ hμ₀]
    rfl
  have hμp : μ ∈ ZilberPinkConjecture.MixedShimura.periodPoints D :=
    connectedComponentIn_subset _ _ hμ
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.range (P μ).mulVecLin) hrank_eq
  let B : ZilberPinkConjecture.MixedShimura.FrameMatrix D μ₀ := fun i j => (b j : Fin n → ℂ) i
  refine ⟨B, hμ, ?_, ?_⟩
  · ext i j
    have hker : (b j : Fin n → ℂ) ∈ LinearMap.ker ((adjointMatrix D.L ℂ μ)ᵀ + 1).mulVecLin := by
      rw [← (hP_props μ hμp).2.2]
      exact (b j).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.one_mulVec] at hker
    have heq := eq_neg_of_add_eq_zero_left hker
    have hi := congrFun heq i
    simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
  · rw [Matrix.rank_eq_finrank_span_cols]
    have hcols : Set.range (Matrix.of B).col = Set.range fun j => (b j : Fin n → ℂ) := by congr 1
    rw [hcols, finrank_span_eq_card]
    · simp
    · exact b.linearIndependent.map' (LinearMap.range (P μ).mulVecLin).subtype
        (Submodule.ker_subtype _)

/-! ### Part E2: Unconditional discharge of Conjunct 2 of `MixedShimura.ZilberPink` -/

lemma spanOver_u_subset_gradedPart_two (D : Datum n) {s : Fin n → ℂ}
    (hs : s ∈ ZilberPinkConjecture.OptimalSubvarieties.spanOver ℂ (D.u : Set (Fin n → ℚ))) :
    s ∈ gradedPart D.L D.w ℂ 2 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨x, hx, rfl⟩
    have hx2 : adjointMatrix D.L ℚ D.w *ᵥ x = (2 : ℚ) • x := D.low hx
    change adjointMatrix D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w) *ᵥ
      (fun i => (x i : ℂ)) = (2 : ℂ) • (fun i => (x i : ℂ))
    rw [← adjointMatrix_map_rat D.L ℂ D.w]
    ext i
    have hi := congrArg (Rat.cast : ℚ → ℂ) (congrFun hx2 i)
    simpa [Matrix.mulVec, dotProduct, map_sum] using hi
  · change adjointMatrix D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w) *ᵥ 0 = (2 : ℂ) • 0
    simp
  · intro x y _ _ hx hy
    change adjointMatrix D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w) *ᵥ (x + y) =
      ((2 : ℕ) : ℂ) • (x + y)
    rw [Matrix.mulVec_add, hx, hy, smul_add]
  · intro c x _ hx
    change adjointMatrix D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w) *ᵥ (c • x) =
      ((2 : ℕ) : ℂ) • (c • x)
    rw [Matrix.mulVec_smul, hx, smul_comm]

/-- Translation by `1 + ad s` (for `s ∈ gradedPart ℂ 2`) preserves `MixedShimura.hermitianDomain`. -/
lemma one_add_ad_graded2_mem_hermitianDomain (D : Datum n) {μ₀ μ s : Fin n → ℂ}
    (hμ : μ ∈ ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
    (hs : s ∈ gradedPart D.L D.w ℂ 2) :
    (1 + adjointMatrix D.L ℂ s) *ᵥ μ ∈ ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀ := by
  have hμp : μ ∈ ZilberPinkConjecture.MixedShimura.periodPoints D :=
    connectedComponentIn_subset _ _ hμ
  rcases hμp with ⟨J, v, s₀, hJ, hv, hs₀, hμeq⟩
  let p : ℝ → Fin n → ℂ := fun t => (1 + adjointMatrix D.L ℂ ((t : ℂ) • s)) *ᵥ μ
  have hp_cont : Continuous p := by
    unfold p adjointMatrix
    fun_prop
  have hp_mem : ∀ t : ℝ, p t ∈ ZilberPinkConjecture.MixedShimura.periodPoints D := by
    intro t
    have hts : (t : ℂ) • s ∈ gradedPart D.L D.w ℂ 2 := by
      change adjointMatrix D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w) *ᵥ ((t : ℂ) • s) =
        ((2 : ℕ) : ℂ) • ((t : ℂ) • s)
      rw [Matrix.mulVec_smul, hs, smul_comm]
    refine ⟨J, v, (t : ℂ) • s + s₀, hJ, hv, ?_, ?_⟩
    · change adjointMatrix D.L ℂ (ZilberPinkConjecture.MixedShimura.cast ℂ D.w) *ᵥ
        ((t : ℂ) • s + s₀) = ((2 : ℕ) : ℂ) • ((t : ℂ) • s + s₀)
      rw [Matrix.mulVec_add, hts, hs₀, smul_add]
    · simp only [p, hμeq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      congr 2
      rw [adjointMatrix_add]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        adjointMatrix_graded2_mul_eq_zero D hts hs₀, add_zero, add_assoc]
  have hconn : IsPreconnected (Set.range p) := by
    simpa using isPreconnected_univ.image p hp_cont.continuousOn
  have hsub : Set.range p ⊆ ZilberPinkConjecture.MixedShimura.periodPoints D := by
    rintro _ ⟨t, rfl⟩
    exact hp_mem t
  have hp0 : p 0 = μ := by
    simp [p, adjointMatrix_zero]
  have hp1 : p 1 = (1 + adjointMatrix D.L ℂ s) *ᵥ μ := by
    simp [p]
  have hmem_cc : Set.range p ⊆ connectedComponentIn (ZilberPinkConjecture.MixedShimura.periodPoints D) μ :=
    hconn.subset_connectedComponentIn ⟨0, hp0⟩ hsub
  have hcc_eq : connectedComponentIn (ZilberPinkConjecture.MixedShimura.periodPoints D) μ =
      ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀ :=
    (connectedComponentIn_eq hμ).symm
  rw [← hcc_eq, ← hp1]
  exact hmem_cc ⟨1, rfl⟩

lemma mixed_isAut_conj_complex (D : Datum n) {μ₀ : Fin n → ℂ} {a : Matrix (Fin n) (Fin n) ℝ}
    (ha : ZilberPinkConjecture.MixedShimura.IsAut D μ₀ a) (x : Fin n → ℂ) :
    a.map ofReal * adjointMatrix D.L ℂ x = adjointMatrix D.L ℂ (a.map ofReal *ᵥ x) * a.map ofReal := by
  have hre := congrArg Complex.ofRealHom.mapMatrix (ha.2.1 (fun i => (x i).re))
  have him := congrArg Complex.ofRealHom.mapMatrix (ha.2.1 (fun i => (x i).im))
  simp only [map_mul, ← map_ofReal_eq, adjointMatrix_map_ofReal] at hre him
  have hx : x = (fun i => ((x i).re : ℂ)) + I • (fun i => ((x i).im : ℂ)) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm I, Complex.re_add_im]
  have hax : a.map ofReal *ᵥ x =
      (fun i => ((a *ᵥ fun j => (x j).re) i : ℂ)) +
      I • (fun i => ((a *ᵥ fun j => (x j).im) i : ℂ)) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j, (a i j : ℂ) * x j
        = ∑ j, ((a i j * (x j).re : ℝ) : ℂ) + I * ∑ j, ((a i j * (x j).im : ℝ) : ℂ) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_lhs => rw [← Complex.re_add_im (x j)]
          push_cast; ring
      _ = _ := by simp [Complex.ofReal_sum]
  rw [hax, adjointMatrix_add, adjointMatrix_smul, Matrix.add_mul, smul_mul_assoc]
  conv_lhs => rw [hx, adjointMatrix_add, adjointMatrix_smul, Matrix.mul_add, mul_smul_comm]
  rw [hre, him]

/-- Unconditional full discharge of Conjunct 2 of `MixedShimura.ZilberPink`:
every closed subset of a mixed Shimura variety is invariant under `OrbitEquivalent`. -/
theorem mixedShimura_hull_eq_self_of_closed (D : Datum n) {μ₀ : Fin n → ℂ}
    {Γ : Subgroup (GL (Fin n) ℤ)}
    (hΓ : ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Γ)
    {W : Set (Fin n → ℂ)}
    (hW : ZilberPinkConjecture.OptimalSubvarieties.Closed
      (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
      (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) W) :
    ZilberPinkConjecture.OptimalSubvarieties.hull (OrbitEquivalent D Γ) W = W := by
  ext μ'
  constructor
  · rintro ⟨μ, hμW, γ, hγ, s, hs, rfl⟩
    rcases hW with ⟨T, hT, rfl⟩
    rcases hμW with ⟨hμdom, hμT⟩
    have hs2 : s ∈ gradedPart D.L D.w ℂ 2 := spanOver_u_subset_gradedPart_two D hs
    let μ₁ : Fin n → ℂ := (1 + adjointMatrix D.L ℂ s) *ᵥ μ
    have hμ₁dom : μ₁ ∈ ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀ :=
      one_add_ad_graded2_mem_hermitianDomain D hμdom hs2
    have hγAut := hΓ.1 γ hγ
    have hμ'dom : (γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s)) *ᵥ μ ∈
        ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀ := by
      rw [← Matrix.mulVec_mulVec, ← map_int_real_complex]
      rw [← hγAut.2.2.2]
      exact ⟨μ₁, hμ₁dom, rfl⟩
    refine ⟨hμ'dom, fun F hFT => ?_⟩
    rcases hT hFT with ⟨k, S, f, hfSpec, hFzero⟩
    let μ'' := (γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s)) *ᵥ μ
    obtain ⟨B', hB'⟩ := mixedShimura_exists_isFrame_of_mem_hermitianDomain D hμ'dom
    let B₁ : ZilberPinkConjecture.MixedShimura.FrameMatrix D μ₀ :=
      (γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B'
    have hB₁ : ZilberPinkConjecture.MixedShimura.IsFrame D μ₀ μ₁ B₁ := by
      refine ⟨hμ₁dom, ?_, ?_⟩
      · have hc := mixed_isAut_conj_complex D hγAut μ₁
        rw [map_int_real_complex] at hc
        have hμ''eq : γ.1.map (Int.cast : ℤ → ℂ) *ᵥ μ₁ = μ'' := Matrix.mulVec_mulVec _ _ _
        rw [hμ''eq] at hc
        have hcT := congrArg Matrix.transpose hc
        simp only [Matrix.transpose_mul] at hcT
        change (adjointMatrix D.L ℂ μ₁)ᵀ * ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B') =
          -((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B')
        rw [← Matrix.mul_assoc, hcT, Matrix.mul_assoc, hB'.2.1, Matrix.mul_neg]
      · change ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B').rank =
          ZilberPinkConjecture.MixedShimura.complexDimension D μ₀
        have hunit : IsUnit (γ.1.map (Int.cast : ℤ → ℂ))ᵀ.det := by
          rw [Matrix.det_transpose]
          exact isUnit_det_map_int γ
        rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hunit]
        exact hB'.2.2
    let B : ZilberPinkConjecture.MixedShimura.FrameMatrix D μ₀ :=
      (1 + adjointMatrix D.L ℂ s)ᵀ * Matrix.of B₁
    have hB : ZilberPinkConjecture.MixedShimura.IsFrame D μ₀ μ B := by
      refine ⟨hμdom, ?_, ?_⟩
      · have hcT := congrArg Matrix.transpose (one_add_ad_graded2_conj D hs2 μ)
        simp only [Matrix.transpose_mul] at hcT
        change (adjointMatrix D.L ℂ μ)ᵀ * ((1 + adjointMatrix D.L ℂ s)ᵀ * Matrix.of B₁) =
          -((1 + adjointMatrix D.L ℂ s)ᵀ * Matrix.of B₁)
        rw [← Matrix.mul_assoc, hcT, Matrix.mul_assoc, hB₁.2.1, Matrix.mul_neg]
      · change ((1 + adjointMatrix D.L ℂ s)ᵀ * Matrix.of B₁).rank =
          ZilberPinkConjecture.MixedShimura.complexDimension D μ₀
        have hmul1 : (1 + adjointMatrix D.L ℂ s)ᵀ * (1 - adjointMatrix D.L ℂ s)ᵀ = 1 := by
          rw [← Matrix.transpose_mul]
          have : (1 - adjointMatrix D.L ℂ s) * (1 + adjointMatrix D.L ℂ s) = 1 := by
            simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
              adjointMatrix_graded2_mul_eq_zero D hs2 hs2, sub_zero, sub_add_cancel]
          rw [this, Matrix.transpose_one]
        have hmul2 : (1 - adjointMatrix D.L ℂ s)ᵀ * (1 + adjointMatrix D.L ℂ s)ᵀ = 1 := by
          rw [← Matrix.transpose_mul]
          have : (1 + adjointMatrix D.L ℂ s) * (1 - adjointMatrix D.L ℂ s) = 1 := by
            simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
              adjointMatrix_graded2_mul_eq_zero D hs2 hs2, add_zero, add_sub_cancel_right]
          rw [this, Matrix.transpose_one]
        have hunit : IsUnit (1 + adjointMatrix D.L ℂ s)ᵀ.det :=
          (Matrix.isUnit_iff_isUnit_det _).mp ⟨⟨_, _, hmul1, hmul2⟩, rfl⟩
        rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hunit]
        exact hB₁.2.2
    have hFμ0 : ∑ χ ∈ S, f χ B = 0 := (hFzero μ B hB).mp (hμT F hFT)
    rw [hFzero μ'' B' hB']
    by_cases hSne : S.Nonempty
    · obtain ⟨χ₀, hχ₀S⟩ := hSne
      have hdot : ∀ χ ∈ S,
          ZilberPinkConjecture.MixedShimura.cast ℂ χ ⬝ᵥ s =
            ZilberPinkConjecture.MixedShimura.cast ℂ χ₀ ⬝ᵥ s := by
        intro χ hχS
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
        · rintro _ ⟨x, hx, rfl⟩
          have heq := (hfSpec χ hχS).2 χ₀ hχ₀S x hx
          have := congrArg (Rat.cast : ℚ → ℂ) heq
          simpa [dotProduct, ZilberPinkConjecture.MixedShimura.cast, map_sum] using this
        · simp
        · intro x y _ _ hx hy
          rw [dotProduct_add, dotProduct_add, hx, hy]
        · intro c x _ hx
          rw [dotProduct_smul, dotProduct_smul, hx]
      have hsum : ∑ χ ∈ S, f χ B =
          ZilberPinkConjecture.OptimalSubvarieties.exponentialCharacter
            (ZilberPinkConjecture.MixedShimura.cast ℂ χ₀ ⬝ᵥ s) * ∑ χ ∈ S, f χ B' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ hχS => ?_
        have hidx := (hfSpec χ hχS).1.index s hs2 μ₁ B₁ hB₁
        have hinv := (hfSpec χ hχS).1.inv γ hγ μ'' B' hB'
        rw [hdot χ hχS] at hidx
        rw [hidx, hinv]
      rw [hsum] at hFμ0
      exact (mul_eq_zero.mp hFμ0).resolve_left (Complex.exp_ne_zero _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
  · intro hμ'W
    refine ⟨μ', hμ'W, 1, Γ.one_mem, 0, Submodule.zero_mem _, ?_⟩
    simp [adjointMatrix_zero]

/-! ### Part E3: Cross-file `MixedShimura` bridges from `ZilberPinkHeights.Statement` -/

/-- Convert `ZilberPinkConjecture.MixedShimura.Datum` to `ZilberPinkHeights.MixedShimura.Datum`. -/
def toHeightsDatum (D : Datum n) : ZilberPinkHeights.MixedShimura.Datum n where
  L := toHeightsLattice D.L
  w := D.w
  u := D.u
  deg := D.deg
  cen := D.cen
  low := D.low

lemma mixed_periodPoints_eq (D : Datum n) :
    ZilberPinkConjecture.MixedShimura.periodPoints D =
      ZilberPinkHeights.MixedShimura.periodPoints (toHeightsDatum D) := rfl

lemma mixed_hermitianDomain_eq (D : Datum n) (μ₀ : Fin n → ℂ) :
    ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀ =
      ZilberPinkHeights.MixedShimura.hermitianDomain (toHeightsDatum D) μ₀ := rfl

lemma mixed_isAut_iff (D : Datum n) (μ₀ : Fin n → ℂ) (a : Matrix (Fin n) (Fin n) ℝ) :
    ZilberPinkConjecture.MixedShimura.IsAut D μ₀ a ↔
      ZilberPinkHeights.MixedShimura.IsAut (toHeightsDatum D) μ₀ a := Iff.rfl

lemma mixed_arithmetic_iff (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) :
    ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Γ ↔
      ZilberPinkHeights.MixedShimura.Arithmetic (toHeightsDatum D) μ₀ Γ := Iff.rfl

lemma mixed_isForm_iff (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))
    (k : ℕ) (χ : Fin n → ℚ) (f : ZilberPinkConjecture.MixedShimura.FrameMatrix D μ₀ → ℂ) :
    ZilberPinkConjecture.MixedShimura.IsForm D μ₀ Γ k χ f ↔
      ZilberPinkHeights.MixedShimura.IsForm (toHeightsDatum D) μ₀ Γ k χ f := by
  constructor <;> intro h <;> exact ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩

lemma mixed_forms_eq (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) :
    ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ =
      ZilberPinkHeights.MixedShimura.forms (toHeightsDatum D) μ₀ Γ := by
  ext F
  unfold ZilberPinkConjecture.MixedShimura.forms ZilberPinkHeights.MixedShimura.forms
  simp only [Set.mem_ofPred_eq, mixed_isForm_iff]
  rfl

lemma mixed_special_iff (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))
    (S : Set (Fin n → ℂ)) :
    ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ S ↔
      ZilberPinkHeights.MixedShimura.Special (toHeightsDatum D) μ₀ Γ S := Iff.rfl

lemma mixed_closed_iff (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))
    (W : Set (Fin n → ℂ)) :
    ZilberPinkConjecture.OptimalSubvarieties.Closed
      (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
      (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) W ↔
    ZilberPinkHeights.OptimalSubvarieties.Closed
      (ZilberPinkHeights.MixedShimura.hermitianDomain (toHeightsDatum D) μ₀)
      (ZilberPinkHeights.MixedShimura.forms (toHeightsDatum D) μ₀ Γ) W := by
  unfold ZilberPinkConjecture.OptimalSubvarieties.Closed ZilberPinkHeights.OptimalSubvarieties.Closed
  rw [mixed_hermitianDomain_eq, mixed_forms_eq]

lemma mixed_subvariety_iff (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))
    (W : Set (Fin n → ℂ)) :
    ZilberPinkConjecture.OptimalSubvarieties.Subvariety
      (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
      (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) W ↔
    ZilberPinkHeights.OptimalSubvarieties.Subvariety
      (ZilberPinkHeights.MixedShimura.hermitianDomain (toHeightsDatum D) μ₀)
      (ZilberPinkHeights.MixedShimura.forms (toHeightsDatum D) μ₀ Γ) W := by
  unfold ZilberPinkConjecture.OptimalSubvarieties.Subvariety ZilberPinkHeights.OptimalSubvarieties.Subvariety
  simp only [mixed_closed_iff]

lemma mixed_chains_eq (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))
    (W : Set (Fin n → ℂ)) :
    ZilberPinkConjecture.OptimalSubvarieties.chains
      (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
      (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) W =
    ZilberPinkHeights.OptimalSubvarieties.chains
      (ZilberPinkHeights.MixedShimura.hermitianDomain (toHeightsDatum D) μ₀)
      (ZilberPinkHeights.MixedShimura.forms (toHeightsDatum D) μ₀ Γ) W := by
  ext m
  unfold ZilberPinkConjecture.OptimalSubvarieties.chains ZilberPinkHeights.OptimalSubvarieties.chains
  simp only [Set.mem_ofPred_eq, mixed_subvariety_iff]

lemma mixed_krullDimension_eq (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))
    (W : Set (Fin n → ℂ)) :
    ZilberPinkConjecture.OptimalSubvarieties.krullDimension
      (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
      (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) W =
    ZilberPinkHeights.OptimalSubvarieties.krullDimension
      (ZilberPinkHeights.MixedShimura.hermitianDomain (toHeightsDatum D) μ₀)
      (ZilberPinkHeights.MixedShimura.forms (toHeightsDatum D) μ₀ Γ) W := by
  unfold ZilberPinkConjecture.OptimalSubvarieties.krullDimension
    ZilberPinkHeights.OptimalSubvarieties.krullDimension
  rw [mixed_chains_eq]

lemma mixed_defect_eq (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))
    (W : Set (Fin n → ℂ)) :
    ZilberPinkConjecture.OptimalSubvarieties.defect
      (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
      (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ)
      (ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ) W =
    ZilberPinkHeights.OptimalSubvarieties.defect
      (ZilberPinkHeights.MixedShimura.hermitianDomain (toHeightsDatum D) μ₀)
      (ZilberPinkHeights.MixedShimura.forms (toHeightsDatum D) μ₀ Γ)
      (ZilberPinkHeights.MixedShimura.Special (toHeightsDatum D) μ₀ Γ) W := by
  unfold ZilberPinkConjecture.OptimalSubvarieties.defect ZilberPinkHeights.OptimalSubvarieties.defect
  simp only [mixed_special_iff, mixed_krullDimension_eq]

lemma mixed_optimal_iff (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))
    (V W : Set (Fin n → ℂ)) :
    ZilberPinkConjecture.OptimalSubvarieties.Optimal
      (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
      (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ)
      (ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ) V W ↔
    ZilberPinkHeights.MixedShimuraBounds.OptimalWithin (toHeightsDatum D) μ₀ Γ V W := by
  unfold ZilberPinkConjecture.OptimalSubvarieties.Optimal
    ZilberPinkHeights.MixedShimuraBounds.OptimalWithin
    ZilberPinkHeights.OptimalSubvarieties.Optimal
  simp only [mixed_subvariety_iff, mixed_defect_eq]

/-- For a Lie subalgebra `U ≥ D.u`, `D.u`-translation preserves `MixedShimura.domain D μ₀ U`,
so the `OrbitEquivalent` hull of `domain D μ₀ U` equals its `Γ`-orbit. -/
lemma mixedShimura_special_eq_arithmetic_orbit (D : Datum n) (μ₀ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (U : Submodule ℚ (Fin n → ℚ))
    (hUlie : ∀ x ∈ U, ∀ y ∈ U, adjointMatrix D.L ℚ x *ᵥ y ∈ U)
    (huU : D.u ≤ U) :
    ZilberPinkConjecture.OptimalSubvarieties.hull (OrbitEquivalent D Γ)
      (ZilberPinkConjecture.MixedShimura.domain D μ₀ U) =
    {μ | ∃ γ ∈ Γ, ∃ μ' ∈ ZilberPinkConjecture.MixedShimura.domain D μ₀ U,
      μ = γ.1.map (Int.cast : ℤ → ℂ) *ᵥ μ'} := by
  ext μ
  constructor
  · rintro ⟨μ', hμ'dom, γ, hγ, s, hs, rfl⟩
    have hs2 : s ∈ gradedPart D.L D.w ℂ 2 := spanOver_u_subset_gradedPart_two D hs
    have hsU : s ∈ ZilberPinkConjecture.OptimalSubvarieties.spanOver ℂ (U : Set (Fin n → ℚ)) :=
      Submodule.span_mono (Set.image_mono huU) hs
    have had_mem : adjointMatrix D.L ℂ s *ᵥ μ' ∈
        ZilberPinkConjecture.OptimalSubvarieties.spanOver ℂ (U : Set (Fin n → ℚ)) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hsU
      · rintro _ ⟨x, hx, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hμ'dom.2
        · rintro _ ⟨y, hy, rfl⟩
          have hxy : adjointMatrix D.L ℂ (fun i => (x i : ℂ)) *ᵥ (fun i => (y i : ℂ)) =
              fun i => ((adjointMatrix D.L ℚ x *ᵥ y) i : ℂ) := by
            rw [show (fun i => (x i : ℂ)) = ZilberPinkConjecture.MixedShimura.cast ℂ x from rfl,
              ← adjointMatrix_map_rat D.L ℂ x]
            ext i; simp [Matrix.mulVec, dotProduct]
          rw [hxy]
          exact Submodule.subset_span ⟨adjointMatrix D.L ℚ x *ᵥ y, hUlie x hx y hy, rfl⟩
        · simp
        · intro a b _ _ ha hb; rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c ha
      · simp [adjointMatrix_zero]
      · intro a b _ _ ha hb
        rw [adjointMatrix_add, Matrix.add_mulVec]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [adjointMatrix_smul, Matrix.smul_mulVec]; exact Submodule.smul_mem _ c ha
    have hμ₁ : (1 + adjointMatrix D.L ℂ s) *ᵥ μ' ∈
        ZilberPinkConjecture.MixedShimura.domain D μ₀ U := by
      refine ⟨one_add_ad_graded2_mem_hermitianDomain D hμ'dom.1 hs2, ?_⟩
      rw [Matrix.add_mulVec, Matrix.one_mulVec]
      exact Submodule.add_mem _ hμ'dom.2 had_mem
    exact ⟨γ, hγ, (1 + adjointMatrix D.L ℂ s) *ᵥ μ', hμ₁, (Matrix.mulVec_mulVec _ _ _).symm⟩
  · rintro ⟨γ, hγ, μ', hμ'dom, rfl⟩
    refine ⟨μ', hμ'dom, γ, hγ, 0, Submodule.zero_mem _, ?_⟩
    simp [adjointMatrix_zero]

lemma mixedShimura_exists_small_of_datum (D : Datum n) (N : ℕ) :
    ∃ s : ℕ, N ≤ s ∧ ZilberPinkHeights.MixedShimuraBounds.Small (toHeightsDatum D) s := by
  have : Module.Finite ℚ D.u := inferInstance
  rcases Module.Finite.fg_top (R := ℚ) (M := D.u) with ⟨S, hSspan⟩
  let hRat : (Fin n → ℚ) → ℕ := fun x =>
    Finset.univ.sup fun i : Fin n => max (x i).num.natAbs (x i).den
  let cMax : ℕ := Finset.univ.sup fun i : Fin n =>
    Finset.univ.sup fun j : Fin n =>
      Finset.univ.sup fun k : Fin n => (D.L.c i j k).natAbs
  let s : ℕ := max N (max n (max cMax (max (hRat D.w) (S.sup fun x => hRat x.1))))
  have hRat_le : ∀ (x : Fin n → ℚ), hRat x ≤ s →
      ZilberPinkHeights.MixedShimuraBounds.HeightAtMost s x := by
    intro x hx i
    have hi : max (x i).num.natAbs (x i).den ≤ hRat x :=
      Finset.le_sup (f := fun i : Fin n => max (x i).num.natAbs (x i).den) (Finset.mem_univ i)
    exact ⟨(le_max_left _ _).trans (hi.trans hx), (le_max_right _ _).trans (hi.trans hx)⟩
  refine ⟨s, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), fun i j k => ?_, ?_, ?_⟩
  · have hc : (D.L.c i j k).natAbs ≤ cMax := by
      refine le_trans ?_ (Finset.le_sup (f := fun i : Fin n =>
        Finset.univ.sup fun j : Fin n =>
          Finset.univ.sup fun k : Fin n => (D.L.c i j k).natAbs) (Finset.mem_univ i))
      refine le_trans ?_ (Finset.le_sup (f := fun j : Fin n =>
        Finset.univ.sup fun k : Fin n => (D.L.c i j k).natAbs) (Finset.mem_univ j))
      exact Finset.le_sup (f := fun k : Fin n => (D.L.c i j k).natAbs) (Finset.mem_univ k)
    have hle : (D.L.c i j k).natAbs ≤ s :=
      hc.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    simpa only [toHeightsDatum, toHeightsLattice, ← Int.natCast_natAbs] using Int.ofNat_le.mpr hle
  · exact hRat_le D.w
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · intro x hx
    have hxTop : (⟨x, hx⟩ : D.u) ∈ (⊤ : Submodule ℚ D.u) := trivial
    rw [← hSspan] at hxTop
    have hmap : (⟨x, hx⟩ : D.u).1 ∈
        Submodule.map D.u.subtype (Submodule.span ℚ (S : Set D.u)) :=
      ⟨⟨x, hx⟩, hxTop, rfl⟩
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨y, hyS, rfl⟩
    refine ⟨y.2, hRat_le y.1 ?_⟩
    exact (Finset.le_sup (f := fun x : D.u => hRat x.1) hyS).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

/-- Cross-file bridge from `ZilberPinkHeights.Statement` (`MixedShimuraBounds.Models.Heights`)
to `ZilberPinkConjecture.MixedShimura`: for every mixed Shimura datum, basepoint, and level `N > 0`,
there exists a level-`N` arithmetic subgroup `Λ` and a projective model `θ` such that:
1. every `ZilberPinkConjecture.MixedShimura.Special` subvariety of `(D, μ₀, Λ)` is cut out over
   integers in `θ`, and
2. for every arithmetic `Γ ≥ Λ` and every closed `V` cut out over integers in `θ`, the set of
   `ZilberPinkConjecture.OptimalSubvarieties.Optimal` subvarieties of `V` is finite (with explicit
   Ackermann cardinality bound). -/
theorem mixedShimura_heights_bridge_of_zilberPinkHeights
    (h : ZilberPinkHeights.Statement) (D : Datum n) {μ₀ : Fin n → ℂ}
    (hμ₀ : μ₀ ∈ ZilberPinkConjecture.MixedShimura.periodPoints D) {N : ℕ} (hN : 0 < N) :
    ∃ (s : ℕ) (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ),
      ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Λ ∧
      (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      (∀ S, ZilberPinkConjecture.MixedShimura.Special D μ₀ Λ S →
        ∃ b, ZilberPinkHeights.MixedShimuraBounds.Models.CutOutOverIntegers (toHeightsDatum D) μ₀ θ b S) ∧
      ∀ Γ, Λ ≤ Γ → ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Γ →
        ∀ V b,
          ZilberPinkConjecture.OptimalSubvarieties.Closed
            (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
            (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) V →
          ZilberPinkHeights.MixedShimuraBounds.Models.CutOutOverIntegers (toHeightsDatum D) μ₀ θ b V →
          {W | ZilberPinkConjecture.OptimalSubvarieties.Optimal
            (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
            (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ)
            (ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ) V W}.Finite ∧
          {W | ZilberPinkConjecture.OptimalSubvarieties.Optimal
            (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
            (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ)
            (ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ) V W}.ncard ≤
            ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (b + s) := by
  rcases mixedShimura_exists_small_of_datum D N with ⟨s, hNs, hSmall⟩
  rcases h.2.2 n (toHeightsDatum D) μ₀ N s hμ₀ hSmall hN hNs with
    ⟨Λ, κ, hκ, θ, hIdx, hCong, _, hEqns, hHeights⟩
  refine ⟨s, Λ, κ, hκ, θ, ?_, hCong, ?_, ?_⟩
  · rcases hIdx with ⟨hAut, T, _, hTcov⟩
    exact ⟨hAut, (T : Set (GL (Fin n) ℤ)), T.finite_toSet, hTcov⟩
  · rintro S ⟨U, hUlie, huU, _, rfl⟩
    have : Module.Finite ℚ U := inferInstance
    rcases Module.Finite.fg_top (R := ℚ) (M := U) with ⟨SU, hSUspan⟩
    let hRat : (Fin n → ℚ) → ℕ := fun x =>
      Finset.univ.sup fun i : Fin n => max (x i).num.natAbs (x i).den
    let ω : ℕ := SU.sup fun x => hRat x.1
    have hUspan : U ≤ Submodule.span ℚ {x ∈ U | ZilberPinkHeights.MixedShimuraBounds.HeightAtMost ω x} := by
      intro x hx
      have hxTop : (⟨x, hx⟩ : U) ∈ (⊤ : Submodule ℚ U) := trivial
      rw [← hSUspan] at hxTop
      have hmap : (⟨x, hx⟩ : U).1 ∈ Submodule.map U.subtype (Submodule.span ℚ (SU : Set U)) :=
        ⟨⟨x, hx⟩, hxTop, rfl⟩
      rw [Submodule.map_span] at hmap
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨y, hySU, rfl⟩
      refine ⟨y.2, fun i => ?_⟩
      have hi : max (y.1 i).num.natAbs (y.1 i).den ≤ hRat y.1 :=
        Finset.le_sup (f := fun i : Fin n => max (y.1 i).num.natAbs (y.1 i).den) (Finset.mem_univ i)
      have hω : hRat y.1 ≤ ω := Finset.le_sup (f := fun x : U => hRat x.1) hySU
      exact ⟨(le_max_left _ _).trans (hi.trans hω), (le_max_right _ _).trans (hi.trans hω)⟩
    refine ⟨ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (ω + s), ?_⟩
    rw [mixedShimura_special_eq_arithmetic_orbit D μ₀ Λ U hUlie huU]
    exact hEqns ω U hUlie hUspan
  · intro Γ hΛΓ hΓ V b hV hCut
    have hRes := hHeights Γ hΛΓ ((mixed_arithmetic_iff D μ₀ Γ).mp hΓ) V b
      ((mixed_closed_iff D μ₀ Γ V).mp hV) hCut
    exact ⟨by simpa only [mixed_optimal_iff] using hRes.1,
           by simpa only [mixed_optimal_iff] using hRes.2.1⟩

/-- Cross-file corollary for congruence subgroups: for any mixed Shimura arithmetic subgroup `Γ`
containing a principal congruence subgroup of level `N > 0`, `ZilberPinkHeights.Statement` yields
a projective model `θ` in which every closed subset cut out over integers has finitely many
optimal subvarieties. -/
theorem mixedShimura_optFinite_congruence_of_zilberPinkHeights
    (h : ZilberPinkHeights.Statement) (D : Datum n) {μ₀ : Fin n → ℂ}
    {Γ : Subgroup (GL (Fin n) ℤ)}
    (hμ₀ : μ₀ ∈ ZilberPinkConjecture.MixedShimura.periodPoints D)
    (hΓ : ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Γ)
    {N : ℕ} (hN : 0 < N)
    (hCongΓ : ∀ γ : GL (Fin n) ℤ,
      ZilberPinkConjecture.MixedShimura.IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) →
      (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) :
    ∃ (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ),
      ∀ V,
        ZilberPinkConjecture.OptimalSubvarieties.Closed
          (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
          (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) V →
        (∃ b, ZilberPinkHeights.MixedShimuraBounds.Models.CutOutOverIntegers (toHeightsDatum D) μ₀ θ b V) →
        {W | ZilberPinkConjecture.OptimalSubvarieties.Optimal
          (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
          (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ)
          (ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ) V W}.Finite := by
  rcases mixedShimura_heights_bridge_of_zilberPinkHeights h D hμ₀ hN with
    ⟨_, Λ, κ, hκ, θ, hΛ, hCongΛ, _, hOpt⟩
  have hΛΓ : Λ ≤ Γ := fun γ hγ => hCongΓ γ (hΛ.1 γ hγ) (hCongΛ γ hγ)
  refine ⟨κ, hκ, θ, fun V hV ⟨b, hCut⟩ => (hOpt Γ hΛΓ hΓ V b hV hCut).1⟩

/-- Sharpened mixed-Shimura reduction: `MixedShimuraBounds.EffectiveBound` together with ONLY
4 of the 5 well-definedness conjuncts (discharging Conjunct 2, `hull (OrbitEquivalent D Γ) W = W`,
unconditionally via `mixedShimura_hull_eq_self_of_closed`) implies full
`ZilberPinkConjecture.MixedShimura.ZilberPink`. -/
theorem mixedShimura_zilberPink_of_effectiveBound_and_four_conjuncts
    (hE : ZilberPinkConjecture.MixedShimuraBounds.EffectiveBound)
    (hWD4 : ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)),
      μ₀ ∈ ZilberPinkConjecture.MixedShimura.periodPoints D →
      ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Γ →
      (∀ p ∈ ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀,
        ZilberPinkConjecture.OptimalSubvarieties.Subvariety
          (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
          (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ)
          (ZilberPinkConjecture.OptimalSubvarieties.hull (OrbitEquivalent D Γ) {p})) ∧
      (∀ S, ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ S →
        ZilberPinkConjecture.OptimalSubvarieties.Subvariety
          (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
          (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) S) ∧
      IsGreatest
        (ZilberPinkConjecture.OptimalSubvarieties.chains
          (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
          (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ)
          (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀))
        (ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ - Module.finrank ℚ D.u) ∧
      ∀ W, ZilberPinkConjecture.OptimalSubvarieties.Subvariety
          (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
          (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) W →
        ∃ S, IsLeast {S | ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ S ∧ W ⊆ S} S) :
    ZilberPinkConjecture.MixedShimura.ZilberPink :=
  mixedShimura_zilberPink_of_effectiveBound_and_wellDefined hE fun n D μ₀ Γ hμ₀ hΓ =>
    let ⟨h1, h3, h4, h5⟩ := hWD4 n D μ₀ Γ hμ₀ hΓ
    ⟨h1, fun _ hW => mixedShimura_hull_eq_self_of_closed D hΓ hW, h3, h4, h5⟩

end MixedShimuraSection

end Reductions.HigherDim.ZilberPinkWellDefined

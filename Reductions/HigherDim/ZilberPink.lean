import StatementsOnly.ZilberPinkConjecture
import StatementsOnly.ZilberPinkHeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Reductions.HigherDim.ZilberPink

open Matrix Complex

/-! ### Part 1: PureShimura bridge between `ZilberPinkConjecture` and `ZilberPinkHeights` -/

/-- Convert `ZilberPinkConjecture.PureShimura.LieLattice` to
`ZilberPinkHeights.PureShimura.LieLattice`. -/
def toHeightsLattice {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n) :
    ZilberPinkHeights.PureShimura.LieLattice n where
  c := L.c
  alt := L.alt
  jac := L.jac

lemma periodPoints_eq {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n) :
    ZilberPinkConjecture.PureShimura.periodPoints L =
      ZilberPinkHeights.PureShimura.periodPoints (toHeightsLattice L) := rfl

lemma hermitianDomain_eq {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) :
    ZilberPinkConjecture.PureShimura.hermitianDomain L J₀ =
      ZilberPinkHeights.PureShimura.hermitianDomain (toHeightsLattice L) J₀ := rfl

lemma isAut_iff {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (γ : GL (Fin n) ℤ) :
    ZilberPinkConjecture.PureShimura.IsAut L J₀ γ ↔
      ZilberPinkHeights.PureShimura.IsAut (toHeightsLattice L) J₀ γ := Iff.rfl

lemma isForm_iff {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (k : ℕ)
    (f : ZilberPinkConjecture.PureShimura.FrameMatrix L J₀ → ℂ) :
    ZilberPinkConjecture.PureShimura.IsForm L J₀ Γ k f ↔
      ZilberPinkHeights.PureShimura.IsForm (toHeightsLattice L) J₀ Γ k f := by
  constructor <;> intro h <;> exact ⟨h.holo, h.wt, h.inv, h.bdd⟩

lemma closed_iff {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.Closed L J₀ Γ W ↔
      ZilberPinkHeights.PureShimura.Closed (toHeightsLattice L) J₀ Γ W := by
  unfold ZilberPinkConjecture.PureShimura.Closed ZilberPinkHeights.PureShimura.Closed
  simp only [isForm_iff]
  rfl

lemma subvariety_iff {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ W ↔
      ZilberPinkHeights.PureShimura.Subvariety (toHeightsLattice L) J₀ Γ W := by
  unfold ZilberPinkConjecture.PureShimura.Subvariety ZilberPinkHeights.PureShimura.Subvariety
  simp only [closed_iff]

lemma chains_eq {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.chains L J₀ Γ W =
      ZilberPinkHeights.PureShimura.chains (toHeightsLattice L) J₀ Γ W := by
  ext m
  unfold ZilberPinkConjecture.PureShimura.chains ZilberPinkHeights.PureShimura.chains
  simp only [Set.mem_ofPred_eq, subvariety_iff]

lemma krullDimension_eq {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.krullDimension L J₀ Γ W =
      ZilberPinkHeights.PureShimura.krullDimension (toHeightsLattice L) J₀ Γ W := by
  unfold ZilberPinkConjecture.PureShimura.krullDimension ZilberPinkHeights.PureShimura.krullDimension
  rw [chains_eq]

lemma special_iff {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (S : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.Special L J₀ Γ S ↔
      ZilberPinkHeights.PureShimura.Special (toHeightsLattice L) J₀ Γ S := Iff.rfl

lemma defect_eq {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.defect L J₀ Γ W =
      ZilberPinkHeights.PureShimura.defect (toHeightsLattice L) J₀ Γ W := by
  unfold ZilberPinkConjecture.PureShimura.defect ZilberPinkHeights.PureShimura.defect
  simp only [special_iff, krullDimension_eq]

lemma optimal_iff {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (V W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W ↔
      ZilberPinkHeights.PureShimura.Optimal (toHeightsLattice L) J₀ Γ V W := by
  unfold ZilberPinkConjecture.PureShimura.Optimal ZilberPinkHeights.PureShimura.Optimal
  simp only [subvariety_iff, defect_eq]

lemma exists_small_and_index_of_arithmetic {n : ℕ}
    (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ))
    (hΓ : ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ) :
    ∃ s : ℕ, 3 ≤ s ∧
      ZilberPinkHeights.PureShimuraBounds.Small (toHeightsLattice L) s ∧
      ZilberPinkHeights.PureShimuraBounds.Index (toHeightsLattice L) J₀ Γ s := by
  rcases hΓ with ⟨hAut, T, hTfin, hTcov⟩
  let Tf : Finset (GL (Fin n) ℤ) := hTfin.toFinset
  let cMax : ℕ := Finset.univ.sup fun i : Fin n =>
    Finset.univ.sup fun j : Fin n =>
      Finset.univ.sup fun k : Fin n => (L.c i j k).natAbs
  refine ⟨max 3 (max n (max Tf.card cMax)), le_max_left _ _, ?_, ?_⟩
  · refine ⟨(le_max_left _ _).trans (le_max_right _ _), fun i j k => ?_⟩
    have hc : (L.c i j k).natAbs ≤ cMax := by
      refine le_trans ?_ (Finset.le_sup (f := fun i : Fin n =>
        Finset.univ.sup fun j : Fin n =>
          Finset.univ.sup fun k : Fin n => (L.c i j k).natAbs) (Finset.mem_univ i))
      refine le_trans ?_ (Finset.le_sup (f := fun j : Fin n =>
        Finset.univ.sup fun k : Fin n => (L.c i j k).natAbs) (Finset.mem_univ j))
      exact Finset.le_sup (f := fun k : Fin n => (L.c i j k).natAbs) (Finset.mem_univ k)
    have hle : (L.c i j k).natAbs ≤ max 3 (max n (max Tf.card cMax)) :=
      hc.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    simpa only [toHeightsLattice, ← Int.natCast_natAbs] using Int.ofNat_le.mpr hle
  · refine ⟨hAut, Tf, (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      fun γ hγ => ?_⟩
    rcases hTcov γ hγ with ⟨t, ht, htγ⟩
    exact ⟨t, hTfin.mem_toFinset.mpr ht, htγ⟩

/-- Cross-file reduction: `ZilberPinkHeights.Statement` implies finiteness of optimal
subvarieties for every closed subset of every pure Shimura variety. -/
theorem pureShimura_optFinite_of_zilberPinkHeights
    (h : ZilberPinkHeights.Statement) :
    ∀ (n : ℕ) (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
      (Γ : Subgroup (GL (Fin n) ℤ)),
      J₀ ∈ ZilberPinkConjecture.PureShimura.periodPoints L →
      ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ →
      ∀ V, ZilberPinkConjecture.PureShimura.Closed L J₀ Γ V →
        {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite := by
  intro n L J₀ Γ hJ₀ hΓ V hV
  rcases exists_small_and_index_of_arithmetic L J₀ Γ hΓ with ⟨s, hs3, hSmall, hIdx⟩
  rcases h.1 n (toHeightsLattice L) J₀ 3 s hJ₀ hSmall (by decide) (dvd_refl 3) hs3 Γ hIdx with
    ⟨r, θ, ζ, _, hMB, _⟩
  have hVh : ZilberPinkHeights.PureShimura.Closed (toHeightsLattice L) J₀ Γ V :=
    (closed_iff L J₀ Γ V).mp hV
  rcases hMB V hVh with ⟨⟨δ, D, K, hFG, hζ, hCut⟩, hFew⟩
  have hfin : {W | ZilberPinkHeights.PureShimura.Optimal (toHeightsLattice L) J₀ Γ V W}.Finite :=
    (hFew δ D 1 K Nat.zero_lt_one hFG hζ hCut).1
  simpa only [optimal_iff] using hfin

/-! ### Part 2: Habegger–Pila / Daw–Ren combinatorial reduction (`OptFinite + WellDefined → AtypFinite`) -/

section AbstractCombinatorial

variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet : Set A → Prop)

lemma closed_subset_X {W : Set A}
    (hW : ZilberPinkConjecture.OptimalSubvarieties.Closed X 𝓕 W) : W ⊆ X := by
  rcases hW with ⟨T, _, rfl⟩
  intro x hx
  exact hx.1

lemma chains_nonempty_of_subvariety {W : Set A}
    (hW : ZilberPinkConjecture.OptimalSubvarieties.Subvariety X 𝓕 W) :
    (ZilberPinkConjecture.OptimalSubvarieties.chains X 𝓕 W).Nonempty :=
  ⟨0, fun _ => W, fun i j hij => by omega,
    fun _ => ⟨hW, subset_rfl⟩⟩

lemma chains_mono {W₁ W₂ : Set A} (h : W₁ ⊆ W₂) :
    ZilberPinkConjecture.OptimalSubvarieties.chains X 𝓕 W₁ ⊆
      ZilberPinkConjecture.OptimalSubvarieties.chains X 𝓕 W₂ := by
  rintro m ⟨c, hmono, hc⟩
  exact ⟨c, hmono, fun i => ⟨(hc i).1, (hc i).2.trans h⟩⟩

lemma chains_bddAbove_of_isGreatest {N : ℕ}
    (hMax : IsGreatest (ZilberPinkConjecture.OptimalSubvarieties.chains X 𝓕 X) N)
    {W : Set A} (hWX : W ⊆ X) :
    BddAbove (ZilberPinkConjecture.OptimalSubvarieties.chains X 𝓕 W) :=
  ⟨N, fun _ hm => hMax.2 (chains_mono X 𝓕 hWX hm)⟩

lemma krullDimension_mono {N : ℕ}
    (hMax : IsGreatest (ZilberPinkConjecture.OptimalSubvarieties.chains X 𝓕 X) N)
    {W₁ W₂ : Set A}
    (hW₁ : ZilberPinkConjecture.OptimalSubvarieties.Subvariety X 𝓕 W₁)
    (hW₂X : W₂ ⊆ X) (h : W₁ ⊆ W₂) :
    ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 W₁ ≤
      ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 W₂ :=
  csSup_le_csSup (chains_bddAbove_of_isGreatest X 𝓕 hMax hW₂X)
    (chains_nonempty_of_subvariety X 𝓕 hW₁) (chains_mono X 𝓕 h)

lemma krullDimension_le_max {N : ℕ}
    (hMax : IsGreatest (ZilberPinkConjecture.OptimalSubvarieties.chains X 𝓕 X) N)
    {W : Set A} (hW : ZilberPinkConjecture.OptimalSubvarieties.Subvariety X 𝓕 W) :
    ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 W ≤ N := by
  have hWX : W ⊆ X := closed_subset_X X 𝓕 hW.1
  exact csSup_le (chains_nonempty_of_subvariety X 𝓕 hW) (fun _ hm => hMax.2 (chains_mono X 𝓕 hWX hm))

lemma krullDimension_strictMono {N : ℕ}
    (hMax : IsGreatest (ZilberPinkConjecture.OptimalSubvarieties.chains X 𝓕 X) N)
    {W₁ W₂ : Set A}
    (hW₁ : ZilberPinkConjecture.OptimalSubvarieties.Subvariety X 𝓕 W₁)
    (hW₂ : ZilberPinkConjecture.OptimalSubvarieties.Subvariety X 𝓕 W₂)
    (h : W₁ ⊂ W₂) :
    ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 W₁ <
      ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 W₂ := by
  set m := ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 W₁
  have hm : m ∈ ZilberPinkConjecture.OptimalSubvarieties.chains X 𝓕 W₁ :=
    Nat.sSup_mem (chains_nonempty_of_subvariety X 𝓕 hW₁)
      (chains_bddAbove_of_isGreatest X 𝓕 hMax (closed_subset_X X 𝓕 hW₁.1))
  rcases hm with ⟨c, hmono, hc⟩
  let c' : Fin (m + 2) → Set A := Fin.snoc c W₂
  have hc'mono : StrictMono c' := by
    intro i j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hij; exact absurd hij (lt_irrefl _)
      · intro _
        simp only [c', Fin.snoc_castSucc, Fin.snoc_last]
        exact lt_of_le_of_lt (hc i').2 h
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last _))
      · intro hij
        simp only [c', Fin.snoc_castSucc]
        exact hmono (Fin.castSucc_lt_castSucc_iff.mp hij)
  have hc'mem : ∀ i, ZilberPinkConjecture.OptimalSubvarieties.Subvariety X 𝓕 (c' i) ∧ c' i ⊆ W₂ := by
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [c', Fin.snoc_last]
      exact ⟨hW₂, subset_rfl⟩
    · simp only [c', Fin.snoc_castSucc]
      exact ⟨(hc i').1, (hc i').2.trans h.1⟩
  have hmem : m + 1 ∈ ZilberPinkConjecture.OptimalSubvarieties.chains X 𝓕 W₂ :=
    ⟨c', hc'mono, hc'mem⟩
  exact Nat.lt_of_succ_le (le_csSup (chains_bddAbove_of_isGreatest X 𝓕 hMax (closed_subset_X X 𝓕 hW₂.1)) hmem)

lemma defect_eq_of_isLeast {N : ℕ}
    (hSpecSub : ∀ S, SpecialSet S → ZilberPinkConjecture.OptimalSubvarieties.Subvariety X 𝓕 S)
    (hMax : IsGreatest (ZilberPinkConjecture.OptimalSubvarieties.chains X 𝓕 X) N)
    {W S₀ : Set A}
    (hLeast : IsLeast {S | SpecialSet S ∧ W ⊆ S} S₀) :
    ZilberPinkConjecture.OptimalSubvarieties.defect X 𝓕 SpecialSet W =
      (ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 S₀ : ℤ) -
        (ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 W : ℤ) := by
  unfold ZilberPinkConjecture.OptimalSubvarieties.defect
  congr 2
  have hIsLeast : IsLeast
      {n | ∃ S, SpecialSet S ∧ W ⊆ S ∧
        ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 S = n}
      (ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 S₀) := by
    refine ⟨⟨S₀, hLeast.1.1, hLeast.1.2, rfl⟩, ?_⟩
    rintro m ⟨S, hS, hWS, rfl⟩
    exact krullDimension_mono X 𝓕 hMax (hSpecSub S₀ hLeast.1.1)
      (closed_subset_X X 𝓕 (hSpecSub S hS).1) (hLeast.2 ⟨hS, hWS⟩)
  exact hIsLeast.csInf_eq

/-- Abstract Habegger–Pila / Daw–Ren reduction: in the `OptimalSubvarieties` framework,
well-definedness and finiteness of optimal subvarieties imply `AtypFinite`. -/
theorem optimalSubvarieties_atypFinite_of_optFinite {N : ℕ}
    (hSpecSub : ∀ S, SpecialSet S → ZilberPinkConjecture.OptimalSubvarieties.Subvariety X 𝓕 S)
    (hMax : IsGreatest (ZilberPinkConjecture.OptimalSubvarieties.chains X 𝓕 X) N)
    (hLeast : ∀ W, ZilberPinkConjecture.OptimalSubvarieties.Subvariety X 𝓕 W →
      ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S)
    (hOptFin : ZilberPinkConjecture.OptimalSubvarieties.OptFinite X 𝓕 SpecialSet) :
    ZilberPinkConjecture.OptimalSubvarieties.AtypFinite X 𝓕 SpecialSet := by
  intro S V hS hV hVS
  refine ⟨{Q | ZilberPinkConjecture.OptimalSubvarieties.Optimal X 𝓕 SpecialSet V Q ∧
    ZilberPinkConjecture.OptimalSubvarieties.Atypical X 𝓕 SpecialSet S V Q}, ?_, ?_, ?_⟩
  · exact (hOptFin V hV).subset fun Q hQ => hQ.1
  · intro Q hQ; exact hQ.2
  · intro W hW
    rcases hW with ⟨T, hT, hTS, hWmax, hdim⟩
    have hWsub : ZilberPinkConjecture.OptimalSubvarieties.Subvariety X 𝓕 W := hWmax.prop.1
    have hWV : W ⊆ V := fun x hx => (hWmax.prop.2 hx).1
    have hWT : W ⊆ T := fun x hx => (hWmax.prop.2 hx).2
    let 𝒮 : Set (Set A) :=
      {W' | ZilberPinkConjecture.OptimalSubvarieties.Subvariety X 𝓕 W' ∧
        W ⊆ W' ∧ W' ⊆ V ∧
        ZilberPinkConjecture.OptimalSubvarieties.defect X 𝓕 SpecialSet W' ≤
          ZilberPinkConjecture.OptimalSubvarieties.defect X 𝓕 SpecialSet W}
    have hWmem : W ∈ 𝒮 := ⟨hWsub, subset_rfl, hWV, le_rfl⟩
    let D : Set ℕ :=
      {d | ∃ W' ∈ 𝒮, ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 W' = d}
    have hDne : D.Nonempty := ⟨_, W, hWmem, rfl⟩
    have hDbdd : BddAbove D := ⟨N, by rintro d ⟨W', hW', rfl⟩; exact krullDimension_le_max X 𝓕 hMax hW'.1⟩
    rcases Nat.sSup_mem hDne hDbdd with ⟨W', hW'mem, hW'dim⟩
    rcases hW'mem with ⟨hW'sub, hWW', hW'V, hW'def⟩
    have hOptW' : ZilberPinkConjecture.OptimalSubvarieties.Optimal X 𝓕 SpecialSet V W' := by
      refine ⟨hW'sub, hW'V, fun W'' hW''sub hlt hW''V => ?_⟩
      by_contra hnot
      push Not at hnot
      have hW''mem : W'' ∈ 𝒮 := ⟨hW''sub, hWW'.trans hlt.1, hW''V, hnot.trans hW'def⟩
      have hle : ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 W'' ≤
          ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 W' := by
        rw [hW'dim]
        exact le_csSup hDbdd ⟨W'', hW''mem, rfl⟩
      exact absurd (krullDimension_strictMono X 𝓕 hMax hW'sub hW''sub hlt) (not_lt.mpr hle)
    rcases hLeast W' hW'sub with ⟨T', hT'least⟩
    rcases hLeast W hWsub with ⟨SW, hSWleast⟩
    have hAtypW' : ZilberPinkConjecture.OptimalSubvarieties.Atypical X 𝓕 SpecialSet S V W' := by
      refine ⟨T', hT'least.1.1, hT'least.2 ⟨hS, hW'V.trans hVS⟩, ?_, ?_⟩
      · refine ⟨⟨hW'sub, Set.subset_inter hW'V hT'least.1.2⟩, fun Y hY hW'Y => ?_⟩
        by_contra hnot
        have hlt : W' ⊂ Y := lt_of_le_not_ge hW'Y hnot
        have hdef_lt : ZilberPinkConjecture.OptimalSubvarieties.defect X 𝓕 SpecialSet W' <
            ZilberPinkConjecture.OptimalSubvarieties.defect X 𝓕 SpecialSet Y :=
          hOptW'.2.2 Y hY.1 hlt (fun x hx => (hY.2 hx).1)
        rcases hLeast Y hY.1 with ⟨SY, hSYleast⟩
        have hSYle : ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 SY ≤
            ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 T' :=
          krullDimension_mono X 𝓕 hMax (hSpecSub SY hSYleast.1.1)
            (closed_subset_X X 𝓕 (hSpecSub T' hT'least.1.1).1)
            (hSYleast.2 ⟨hT'least.1.1, fun x hx => (hY.2 hx).2⟩)
        have hdim_lt := krullDimension_strictMono X 𝓕 hMax hW'sub hY.1 hlt
        rw [defect_eq_of_isLeast X 𝓕 SpecialSet hSpecSub hMax hT'least,
            defect_eq_of_isLeast X 𝓕 SpecialSet hSpecSub hMax hSYleast] at hdef_lt
        omega
      · have hSWle : ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 SW ≤
            ZilberPinkConjecture.OptimalSubvarieties.krullDimension X 𝓕 T :=
          krullDimension_mono X 𝓕 hMax (hSpecSub SW hSWleast.1.1)
            (closed_subset_X X 𝓕 (hSpecSub T hT).1) (hSWleast.2 ⟨hT, hWT⟩)
        rw [defect_eq_of_isLeast X 𝓕 SpecialSet hSpecSub hMax hT'least,
            defect_eq_of_isLeast X 𝓕 SpecialSet hSpecSub hMax hSWleast] at hW'def
        omega
    exact ⟨W', ⟨hOptW', hAtypW'⟩, hWW'⟩

end AbstractCombinatorial

/-! ### Part 3: PureShimura and MixedShimura corollaries -/

/-- Auxiliary set of `FrameMatrix`-induced functions on `Fin n → ℝ` witnessing that
`PureShimura` is an exact instance of `OptimalSubvarieties`. -/
noncomputable def pureForms {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) : Set ((Fin n → ℝ) → ℂ) :=
  {F | ∃ (k : ℕ) (f : ZilberPinkConjecture.PureShimura.FrameMatrix L J₀ → ℂ),
    ZilberPinkConjecture.PureShimura.IsForm L J₀ Γ k f ∧
      ∀ J, F J = 0 ↔ ∀ B, ZilberPinkConjecture.PureShimura.IsFrame L J₀ J B → f B = 0}

lemma pure_closed_iff_optClosed {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.Closed L J₀ Γ W ↔
      ZilberPinkConjecture.OptimalSubvarieties.Closed
        (ZilberPinkConjecture.PureShimura.hermitianDomain L J₀) (pureForms L J₀ Γ) W := by
  classical
  constructor
  · rintro ⟨T, hT, rfl⟩
    let ind : (ZilberPinkConjecture.PureShimura.FrameMatrix L J₀ → ℂ) → (Fin n → ℝ) → ℂ :=
      fun f J => if ∀ B, ZilberPinkConjecture.PureShimura.IsFrame L J₀ J B → f B = 0 then 0 else 1
    refine ⟨ind '' T, ?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      rcases hT f hf with ⟨k, hfk⟩
      refine ⟨k, f, hfk, fun J => ?_⟩
      simp [ind]
    · ext J
      simp [ind]
  · rintro ⟨T, hT, rfl⟩
    choose k f hf hzero using fun F (hF : F ∈ T) => hT hF
    refine ⟨Set.range fun F : T => f F.1 F.2, ?_, ?_⟩
    · rintro _ ⟨F, rfl⟩
      exact ⟨k F.1 F.2, hf F.1 F.2⟩
    · ext J
      constructor
      · rintro ⟨hJ, hall⟩
        refine ⟨hJ, ?_⟩
        rintro _ ⟨F, rfl⟩ B hB
        exact (hzero F.1 F.2 J).mp (hall F.1 F.2) B hB
      · rintro ⟨hJ, hall⟩
        refine ⟨hJ, fun F hF => (hzero F hF J).mpr fun B hB => hall _ ⟨⟨F, hF⟩, rfl⟩ B hB⟩

lemma pure_subvariety_iff_optSubvariety {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ W ↔
      ZilberPinkConjecture.OptimalSubvarieties.Subvariety
        (ZilberPinkConjecture.PureShimura.hermitianDomain L J₀) (pureForms L J₀ Γ) W := by
  unfold ZilberPinkConjecture.PureShimura.Subvariety ZilberPinkConjecture.OptimalSubvarieties.Subvariety
  simp only [pure_closed_iff_optClosed]

lemma pure_chains_eq_optChains {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.chains L J₀ Γ W =
      ZilberPinkConjecture.OptimalSubvarieties.chains
        (ZilberPinkConjecture.PureShimura.hermitianDomain L J₀) (pureForms L J₀ Γ) W := by
  ext m
  unfold ZilberPinkConjecture.PureShimura.chains ZilberPinkConjecture.OptimalSubvarieties.chains
  simp only [Set.mem_ofPred_eq, pure_subvariety_iff_optSubvariety]

lemma pure_krullDimension_eq_optKrullDimension {n : ℕ}
    (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.krullDimension L J₀ Γ W =
      ZilberPinkConjecture.OptimalSubvarieties.krullDimension
        (ZilberPinkConjecture.PureShimura.hermitianDomain L J₀) (pureForms L J₀ Γ) W := by
  unfold ZilberPinkConjecture.PureShimura.krullDimension
    ZilberPinkConjecture.OptimalSubvarieties.krullDimension
  rw [pure_chains_eq_optChains]

lemma pure_defect_eq_optDefect {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.defect L J₀ Γ W =
      ZilberPinkConjecture.OptimalSubvarieties.defect
        (ZilberPinkConjecture.PureShimura.hermitianDomain L J₀) (pureForms L J₀ Γ)
        (ZilberPinkConjecture.PureShimura.Special L J₀ Γ) W := by
  unfold ZilberPinkConjecture.PureShimura.defect ZilberPinkConjecture.OptimalSubvarieties.defect
  simp only [pure_krullDimension_eq_optKrullDimension]

lemma pure_optimal_iff_optOptimal {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (V W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W ↔
      ZilberPinkConjecture.OptimalSubvarieties.Optimal
        (ZilberPinkConjecture.PureShimura.hermitianDomain L J₀) (pureForms L J₀ Γ)
        (ZilberPinkConjecture.PureShimura.Special L J₀ Γ) V W := by
  unfold ZilberPinkConjecture.PureShimura.Optimal ZilberPinkConjecture.OptimalSubvarieties.Optimal
  simp only [pure_subvariety_iff_optSubvariety, pure_defect_eq_optDefect]

lemma pure_atypical_iff_optAtypical {n : ℕ} (L : ZilberPinkConjecture.PureShimura.LieLattice n)
    (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (S V W : Set (Fin n → ℝ)) :
    ZilberPinkConjecture.PureShimura.Atypical L J₀ Γ S V W ↔
      ZilberPinkConjecture.OptimalSubvarieties.Atypical
        (ZilberPinkConjecture.PureShimura.hermitianDomain L J₀) (pureForms L J₀ Γ)
        (ZilberPinkConjecture.PureShimura.Special L J₀ Γ) S V W := by
  unfold ZilberPinkConjecture.PureShimura.Atypical ZilberPinkConjecture.OptimalSubvarieties.Atypical
  simp only [pure_subvariety_iff_optSubvariety, pure_krullDimension_eq_optKrullDimension]

/-- Habegger–Pila / Daw–Ren reduction for pure Shimura varieties:
`WellDefined` + finiteness of optimal subvarieties implies `AtypFinite`. -/
theorem pureShimura_atypFinite_of_wellDefined_and_optFinite {n : ℕ}
    (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ))
    (hWD : ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ)
    (hOpt : ∀ V, ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ V →
      {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite) :
    ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ := by
  have hAtyp := optimalSubvarieties_atypFinite_of_optFinite
    (ZilberPinkConjecture.PureShimura.hermitianDomain L J₀)
    (pureForms L J₀ Γ)
    (ZilberPinkConjecture.PureShimura.Special L J₀ Γ)
    (fun S hS => (pure_subvariety_iff_optSubvariety L J₀ Γ S).mp (hWD.2.1 S hS))
    (by rw [← pure_chains_eq_optChains]; exact hWD.2.2.1)
    (fun W hW => hWD.2.2.2 W ((pure_subvariety_iff_optSubvariety L J₀ Γ W).mpr hW))
    (fun V hV => by
      have h := hOpt V ((pure_subvariety_iff_optSubvariety L J₀ Γ V).mpr hV)
      simpa only [pure_optimal_iff_optOptimal] using h)
  intro S V hS hV hVS
  rcases hAtyp S V hS ((pure_subvariety_iff_optSubvariety L J₀ Γ V).mp hV) hVS with
    ⟨𝒬, h𝒬fin, h𝒬atyp, h𝒬cov⟩
  refine ⟨𝒬, h𝒬fin, fun Q hQ => (pure_atypical_iff_optAtypical L J₀ Γ S V Q).mpr (h𝒬atyp Q hQ),
    fun W hW => h𝒬cov W ((pure_atypical_iff_optAtypical L J₀ Γ S V W).mp hW)⟩

/-- Cross-file reduction: `ZilberPinkHeights.Statement` together with `PureShimura.WellDefined`
implies the full `ZilberPinkConjecture.PureShimura.ZilberPink` (including `AtypFinite`). -/
theorem pureShimura_zilberPink_of_zilberPinkHeights_and_wellDefined
    (hH : ZilberPinkHeights.Statement)
    (hWD : ∀ (n : ℕ) (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
      (Γ : Subgroup (GL (Fin n) ℤ)),
      J₀ ∈ ZilberPinkConjecture.PureShimura.periodPoints L →
      ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ →
      ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ) :
    ZilberPinkConjecture.PureShimura.ZilberPink := by
  intro n L J₀ Γ hJ₀ hΓ
  have hwd := hWD n L J₀ Γ hJ₀ hΓ
  have hopt : ∀ V, ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ V →
      {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite :=
    fun V hV => pureShimura_optFinite_of_zilberPinkHeights hH n L J₀ Γ hJ₀ hΓ V hV.1
  exact ⟨hwd, hopt, pureShimura_atypFinite_of_wellDefined_and_optFinite L J₀ Γ hwd hopt⟩

/-- Within `ZilberPinkConjecture`: `PureShimuraBounds.EffectiveBound` implies finiteness of
optimal subvarieties for every closed subset of every pure Shimura variety. -/
theorem pureShimura_optFinite_of_effectiveBound
    (h : ZilberPinkConjecture.PureShimuraBounds.EffectiveBound) :
    ∀ (n : ℕ) (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
      (Γ : Subgroup (GL (Fin n) ℤ)),
      J₀ ∈ ZilberPinkConjecture.PureShimura.periodPoints L →
      ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ →
      ∀ V, ZilberPinkConjecture.PureShimura.Closed L J₀ Γ V →
        {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite := by
  intro n L J₀ Γ hJ₀ hΓ V hV
  rcases exists_small_and_index_of_arithmetic L J₀ Γ hΓ with ⟨s, _, hSmall, hIdx⟩
  rcases h n L J₀ Γ s hJ₀ hSmall hIdx V hV with ⟨⟨δ, hCut⟩, hBound⟩
  exact (hBound δ hCut).1

/-- Within `ZilberPinkConjecture`: `MixedShimuraBounds.EffectiveBound` implies `OptFinite`
for every mixed Shimura variety. -/
theorem mixedShimura_optFinite_of_effectiveBound
    (h : ZilberPinkConjecture.MixedShimuraBounds.EffectiveBound) :
    ∀ (n : ℕ) (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ₀ : Fin n → ℂ)
      (Γ : Subgroup (GL (Fin n) ℤ)),
      μ₀ ∈ ZilberPinkConjecture.MixedShimura.periodPoints D →
      ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Γ →
      ZilberPinkConjecture.OptimalSubvarieties.OptFinite
        (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
        (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ)
        (ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ) := by
  intro n D μ₀ Γ hμ₀ hΓ V hV
  rcases hΓ with ⟨hAut, T, hTfin, hTcov⟩
  let Tf : Finset (GL (Fin n) ℤ) := hTfin.toFinset
  have : Module.Finite ℚ D.u := inferInstance
  rcases Module.Finite.fg_top (R := ℚ) (M := D.u) with ⟨S, hSspan⟩
  let hRat : (Fin n → ℚ) → ℕ := fun x =>
    Finset.univ.sup fun i : Fin n => max (x i).num.natAbs (x i).den
  let cMax : ℕ := Finset.univ.sup fun i : Fin n =>
    Finset.univ.sup fun j : Fin n =>
      Finset.univ.sup fun k : Fin n => (D.L.c i j k).natAbs
  let s : ℕ := max n (max Tf.card (max cMax (max (hRat D.w) (S.sup fun x => hRat x.1))))
  have hRat_le : ∀ (x : Fin n → ℚ), hRat x ≤ s →
      ZilberPinkConjecture.MixedShimuraBounds.HeightAtMost s x := by
    intro x hx i
    have hi : max (x i).num.natAbs (x i).den ≤ hRat x :=
      Finset.le_sup (f := fun i : Fin n => max (x i).num.natAbs (x i).den) (Finset.mem_univ i)
    exact ⟨(le_max_left _ _).trans (hi.trans hx), (le_max_right _ _).trans (hi.trans hx)⟩
  have hSmall : ZilberPinkConjecture.MixedShimuraBounds.Small D s := by
    refine ⟨le_max_left _ _, fun i j k => ?_, ?_, ?_⟩
    · have hc : (D.L.c i j k).natAbs ≤ cMax := by
        refine le_trans ?_ (Finset.le_sup (f := fun i : Fin n =>
          Finset.univ.sup fun j : Fin n =>
            Finset.univ.sup fun k : Fin n => (D.L.c i j k).natAbs) (Finset.mem_univ i))
        refine le_trans ?_ (Finset.le_sup (f := fun j : Fin n =>
          Finset.univ.sup fun k : Fin n => (D.L.c i j k).natAbs) (Finset.mem_univ j))
        exact Finset.le_sup (f := fun k : Fin n => (D.L.c i j k).natAbs) (Finset.mem_univ k)
      have hle : (D.L.c i j k).natAbs ≤ s :=
        hc.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      simpa only [← Int.natCast_natAbs] using Int.ofNat_le.mpr hle
    · exact hRat_le D.w ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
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
  have hIdx : ZilberPinkConjecture.MixedShimuraBounds.Index D μ₀ Γ s := by
    refine ⟨hAut, Tf, (le_max_left _ _).trans (le_max_right _ _), fun γ hγ => ?_⟩
    rcases hTcov γ hγ with ⟨t, ht, htγ⟩
    exact ⟨t, hTfin.mem_toFinset.mpr ht, htγ⟩
  rcases h n D μ₀ Γ s hμ₀ hSmall hIdx V hV.1 with ⟨⟨δ, hCut⟩, hBound⟩
  exact (hBound δ hCut).1

/-- Within `ZilberPinkConjecture`: `PureShimuraBounds.EffectiveBound` together with
`PureShimura.WellDefined` implies the full `PureShimura.ZilberPink`. -/
theorem pureShimura_zilberPink_of_effectiveBound_and_wellDefined
    (hE : ZilberPinkConjecture.PureShimuraBounds.EffectiveBound)
    (hWD : ∀ (n : ℕ) (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ)
      (Γ : Subgroup (GL (Fin n) ℤ)),
      J₀ ∈ ZilberPinkConjecture.PureShimura.periodPoints L →
      ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ →
      ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ) :
    ZilberPinkConjecture.PureShimura.ZilberPink := by
  intro n L J₀ Γ hJ₀ hΓ
  have hwd := hWD n L J₀ Γ hJ₀ hΓ
  have hopt : ∀ V, ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ V →
      {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite :=
    fun V hV => pureShimura_optFinite_of_effectiveBound hE n L J₀ Γ hJ₀ hΓ V hV.1
  exact ⟨hwd, hopt, pureShimura_atypFinite_of_wellDefined_and_optFinite L J₀ Γ hwd hopt⟩

/-- Within `ZilberPinkConjecture`: `MixedShimuraBounds.EffectiveBound` together with
mixed-Shimura well-definedness implies the full `MixedShimura.ZilberPink`. -/
theorem mixedShimura_zilberPink_of_effectiveBound_and_wellDefined
    (hE : ZilberPinkConjecture.MixedShimuraBounds.EffectiveBound)
    (hWD : ∀ (n : ℕ) (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ₀ : Fin n → ℂ)
      (Γ : Subgroup (GL (Fin n) ℤ)),
      μ₀ ∈ ZilberPinkConjecture.MixedShimura.periodPoints D →
      ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Γ →
      (∀ p ∈ ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀,
        ZilberPinkConjecture.OptimalSubvarieties.Subvariety
          (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
          (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ)
          (ZilberPinkConjecture.OptimalSubvarieties.hull
            (ZilberPinkConjecture.MixedShimura.OrbitEquivalent D Γ) {p})) ∧
      (∀ W, ZilberPinkConjecture.OptimalSubvarieties.Closed
          (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀)
          (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) W →
        ZilberPinkConjecture.OptimalSubvarieties.hull
          (ZilberPinkConjecture.MixedShimura.OrbitEquivalent D Γ) W = W) ∧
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
    ZilberPinkConjecture.MixedShimura.ZilberPink := by
  intro n D μ₀ Γ hμ₀ hΓ
  have hwd := hWD n D μ₀ Γ hμ₀ hΓ
  have hopt := mixedShimura_optFinite_of_effectiveBound hE n D μ₀ Γ hμ₀ hΓ
  exact ⟨hwd, hopt, optimalSubvarieties_atypFinite_of_optFinite _ _ _ hwd.2.2.1 hwd.2.2.2.1 hwd.2.2.2.2 hopt⟩

end Reductions.HigherDim.ZilberPink

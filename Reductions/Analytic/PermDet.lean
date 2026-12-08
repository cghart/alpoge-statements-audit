import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reductions.Analytic

open scoped BigOperators

section LinearAlgebraHelpers

/-- Permutation endomorphism on `Y → ℂ` induced by `π : Equiv.Perm Y`:
`(permEnd π f) y = f (π⁻¹ y)`. -/
def permEnd {Y : Type*} (π : Equiv.Perm Y) : Module.End ℂ (Y → ℂ) where
  toFun f y := f (π⁻¹ y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma permEnd_apply {Y : Type*} (π : Equiv.Perm Y) (f : Y → ℂ) (y : Y) :
    permEnd π f y = f (π⁻¹ y) := rfl

lemma permEnd_one {Y : Type*} : permEnd (1 : Equiv.Perm Y) = 1 := by
  ext f y; rfl

lemma permEnd_mul {Y : Type*} (π₁ π₂ : Equiv.Perm Y) :
    permEnd (π₁ * π₂) = permEnd π₁ * permEnd π₂ := by
  ext f y; simp [permEnd, mul_inv_rev]

/-- Conjugating `permEnd` along an equivalence `e : Y₁ ≃ Y₂`. -/
lemma permEnd_conj {Y₁ Y₂ : Type*} (e : Y₁ ≃ Y₂) (π₁ : Equiv.Perm Y₁) (π₂ : Equiv.Perm Y₂)
    (h : ∀ y, e (π₁ y) = π₂ (e y)) :
    (LinearEquiv.funCongrLeft ℂ ℂ e.symm).toLinearMap ∘ₗ permEnd π₁ ∘ₗ
      (LinearEquiv.funCongrLeft ℂ ℂ e).toLinearMap = permEnd π₂ := by
  ext f y
  change f (e (π₁⁻¹ (e.symm y))) = f (π₂⁻¹ y)
  congr 1
  apply π₂.injective
  have h1 : π₂ (e (π₁⁻¹ (e.symm y))) = e (π₁ (π₁⁻¹ (e.symm y))) := (h _).symm
  rw [h1, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, Equiv.apply_symm_apply,
    ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- Determinant of a finite product of endomorphisms. -/
lemma det_piMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (f : ∀ i, Module.End ℂ (V i)) :
    LinearMap.det (LinearMap.pi fun i => (f i).comp (LinearMap.proj i)) =
      ∏ i : ι, LinearMap.det (f i) := by
  classical
  suffices ∀ (s : Finset ι),
      LinearMap.det (LinearMap.pi fun i : {x // x ∈ s} => (f i.1).comp (LinearMap.proj i)) =
        ∏ i ∈ s, LinearMap.det (f i) by
    let e : (∀ i : {x // x ∈ (Finset.univ : Finset ι)}, V i.1) ≃ₗ[ℂ] (∀ i : ι, V i) :=
      { toFun := fun x i => x ⟨i, Finset.mem_univ i⟩
        invFun := fun x i => x i.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hconj : LinearMap.pi (fun i => (f i).comp (LinearMap.proj i)) =
        e.toLinearMap ∘ₗ
          (LinearMap.pi fun i : {x // x ∈ (Finset.univ : Finset ι)} =>
            (f i.1).comp (LinearMap.proj i)) ∘ₗ
          e.symm.toLinearMap := by
      ext x i; rfl
    rw [hconj, LinearMap.det_conj, this Finset.univ]
  intro s
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    have : Subsingleton (∀ i : {x // x ∈ (∅ : Finset ι)}, V i.1) :=
      ⟨fun x y => funext fun ⟨_, hi⟩ => absurd hi (Finset.notMem_empty _)⟩
    have h1 : LinearMap.pi (fun i : {x // x ∈ (∅ : Finset ι)} =>
        (f i.1).comp (LinearMap.proj i)) = 1 :=
      Subsingleton.elim _ _
    rw [h1, map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih]
    let e : (V a × (∀ i : {x // x ∈ s}, V i.1)) ≃ₗ[ℂ] (∀ i : {x // x ∈ insert a s}, V i.1) :=
      { toFun := fun p i =>
          if h : i.1 = a then Eq.rec p.1 h.symm else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        invFun := fun x =>
          (x ⟨a, Finset.mem_insert_self a s⟩, fun i => x ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        left_inv := fun ⟨va, xs⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨i, hi⟩
            have hne : i ≠ a := fun h => ha (h ▸ hi)
            simp [hne]
        right_inv := fun x => by
          funext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        map_add' := fun ⟨v₁, x₁⟩ ⟨v₂, x₂⟩ => by
          funext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia]
        map_smul' := fun c ⟨v, x⟩ => by
          funext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia; simp
          · simp [hia] }
    have hconj : LinearMap.pi (fun i : {x // x ∈ insert a s} => (f i.1).comp (LinearMap.proj i)) =
        e.toLinearMap ∘ₗ
          ((f a).prodMap (LinearMap.pi fun i : {x // x ∈ s} => (f i.1).comp (LinearMap.proj i))) ∘ₗ
          e.symm.toLinearMap := by
      apply LinearMap.ext; intro x; funext ⟨i, hi⟩
      by_cases hia : i = a
      · subst hia; simp [e]
      · simp [e, hia]
    rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap]

/-- Determinant of `1 - z • permEnd (Equiv.addRight 1)` on `ZMod m → ℂ` equals `1 - z ^ m`. -/
lemma det_one_sub_smul_addRight_one (m : ℕ) [NeZero m] (z : ℂ) :
    LinearMap.det (1 - z • permEnd (Equiv.addRight (1 : ZMod m))) = 1 - z ^ m := by
  classical
  let b := Pi.basisFun ℂ (ZMod m)
  rw [← LinearMap.det_toMatrix b]
  let M : Matrix (ZMod m) (ZMod m) ℂ :=
    LinearMap.toMatrix b b (1 - z • permEnd (Equiv.addRight (1 : ZMod m)))
  have hM : ∀ i j : ZMod m,
      M i j = (if i = j then 1 else 0) - z * (if i = j + 1 then 1 else 0) := by
    intro i j
    change ((1 - z • permEnd (Equiv.addRight (1 : ZMod m))) (Pi.single j (1 : ℂ))) i = _
    simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply, permEnd_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    · rw [Pi.single_apply]
    · congr 1
      have hinv : (Equiv.addRight (1 : ZMod m))⁻¹ i = i - 1 := by
        change i + -(1 : ZMod m) = i - 1
        ring
      rw [hinv, Pi.single_apply]
      have hiff : i - 1 = j ↔ i = j + 1 := by
        constructor <;> intro h <;> linear_combination h
      by_cases hij : i = j + 1
      · simp [hij]
      · simp [mt hiff.mp hij, hij]
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [Matrix.det_unique]
    have h01 : (0 : ZMod 1) = (0 : ZMod 1) + 1 := Subsingleton.elim _ _
    have hM0 : M 0 0 = 1 - z := by
      rw [hM, ← h01]
      simp
    change M 0 0 = 1 - z ^ 1
    rw [hM0, pow_one]
  · have hm2 : 2 ≤ m := by
      have hpos := NeZero.pos m
      omega
    have h10 : (1 : ZMod m) ≠ 0 := by
      intro h
      have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h)
      have := Nat.le_of_dvd Nat.one_pos hdvd
      omega
    let c : Equiv.Perm (ZMod m) := Equiv.addRight (1 : ZMod m)
    have hc_ne : c ≠ 1 := by
      intro h
      have := Equiv.congr_fun h 0
      simp [c] at this
      exact h10 this
    have hterm_zero : ∀ τ : Equiv.Perm (ZMod m), τ ≠ 1 → τ ≠ c →
        ∏ i : ZMod m, M (τ i) i = 0 := by
      intro τ hτ1 hτc
      by_contra hne
      have hall : ∀ i : ZMod m, τ i = i ∨ τ i = i + 1 := by
        intro i
        have hi : M (τ i) i ≠ 0 := fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
        rw [hM] at hi
        by_contra hnor
        push Not at hnor
        simp [hnor.1, hnor.2] at hi
      by_cases hfix : ∃ i₀ : ZMod m, τ i₀ = i₀
      · obtain ⟨i₀, hi₀⟩ := hfix
        have hstep : ∀ k : ℕ, τ (i₀ - k) = i₀ - k := by
          intro k
          induction k with
          | zero => simpa using hi₀
          | succ k ih =>
            rcases hall (i₀ - ((k + 1 : ℕ) : ZMod m)) with h1 | h2
            · exact h1
            · exfalso
              have hadd : i₀ - ((k + 1 : ℕ) : ZMod m) + 1 = i₀ - (k : ZMod m) := by
                push_cast; ring
              rw [hadd, ← ih] at h2
              have heq := τ.injective h2
              have : (1 : ZMod m) = 0 := by
                have h3 : (i₀ - ((k : ZMod m) + 1)) - (i₀ - (k : ZMod m)) = 0 := by
                  rw [show ((k + 1 : ℕ) : ZMod m) = (k : ZMod m) + 1 by push_cast; ring] at heq
                  exact sub_eq_zero.mpr heq
                have h4 : (i₀ - ((k : ZMod m) + 1)) - (i₀ - (k : ZMod m)) = -1 := by ring
                rw [h4] at h3
                exact neg_eq_zero.mp h3
              exact h10 this
        apply hτ1
        ext x
        have hx : x = i₀ - ((i₀ - x).val : ZMod m) := by simp
        rw [hx, hstep]
        rfl
      · push Not at hfix
        apply hτc
        ext i
        exact (hall i).resolve_left (hfix i)
    rw [Matrix.det_apply]
    have hsum : ∑ τ : Equiv.Perm (ZMod m), Equiv.Perm.sign τ • ∏ i : ZMod m, M (τ i) i =
        Equiv.Perm.sign (1 : Equiv.Perm (ZMod m)) • (∏ i : ZMod m, M i i) +
        Equiv.Perm.sign c • (∏ i : ZMod m, M (c i) i) := by
      rw [← Finset.sum_subset (s₁ := {1, c}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hc_ne.symm]
        rfl
      · intro τ _ hτ
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hτ
        rw [hterm_zero τ hτ.1 hτ.2, smul_zero]
    rw [hsum]
    have hprod1 : ∏ i : ZMod m, M i i = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      have hne : i ≠ i + 1 := fun h => h10 (by linear_combination -h)
      simp [hM, hne]
    have hprodc : ∏ i : ZMod m, M (c i) i = (-z) ^ m := by
      have heach : ∀ i : ZMod m, M (c i) i = -z := by
        intro i
        have hne : i + 1 ≠ i := fun h => h10 (by linear_combination h)
        simp [hM, c, hne]
      simp [heach, ZMod.card]
    have hcyc : c.IsCycle := by
      refine ⟨0, by simp [c, h10], fun x _ => ?_⟩
      refine ⟨(x.val : ℤ), ?_⟩
      have hpow : ∀ n : ℕ, (c ^ n) (0 : ZMod m) = (n : ZMod m) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          simp [c]
      rw [zpow_natCast, hpow, ZMod.natCast_zmod_val]
    have hsupp : c.support = Finset.univ := by
      ext i
      simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      intro h
      have hi : i + 1 = i := h
      exact h10 (by linear_combination hi)
    have hsign_c : Equiv.Perm.sign c = -((-1 : ℤˣ) ^ m) := by
      rw [hcyc.sign, hsupp, Finset.card_univ, ZMod.card]
    rw [map_one, one_smul, hprod1, hprodc, hsign_c]
    rw [Units.smul_def, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_pow, Int.cast_one]
    rw [neg_eq_neg_one_mul z, mul_pow, neg_mul, ← mul_assoc, ← mul_pow]
    norm_num
    ring

open scoped Classical in
/-- Determinant of `1 - z • permEnd π` on `Y → ℂ` is the product over `⟨π⟩`-orbits `O` of
`1 - z ^ |O|`. -/
theorem det_one_sub_smul_permEnd {Y : Type*} [Fintype Y] [DecidableEq Y]
    (π : Equiv.Perm Y) (z : ℂ) :
    LinearMap.det (1 - z • permEnd π) =
      ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers π) Y,
        (1 - z ^ Nat.card {y : Y // Quotient.mk'' y = O}) := by
  let G := Subgroup.zpowers π
  let Q := MulAction.orbitRel.Quotient G Y
  let fib (O : Q) := {y : Y // Quotient.mk'' y = O}
  have hπ_mem : ∀ y : Y, (Quotient.mk'' (π y) : Q) = Quotient.mk'' y := by
    intro y
    exact Quotient.sound' ⟨⟨π, Subgroup.mem_zpowers π⟩, rfl⟩
  let πO (O : Q) : Equiv.Perm (fib O) :=
    { toFun := fun y => ⟨π y.1, (hπ_mem y.1).trans y.2⟩
      invFun := fun y => ⟨π⁻¹ y.1, by
        have h := hπ_mem (π⁻¹ y.1)
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
        exact h.symm.trans y.2⟩
      left_inv := fun y => Subtype.ext (π.symm_apply_apply y.1)
      right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) }
  let eLin : (Y → ℂ) ≃ₗ[ℂ] (∀ O : Q, fib O → ℂ) :=
    { toFun := fun f O y => f y.1
      invFun := fun g y => g (Quotient.mk'' y) ⟨y, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun g => by
        funext O y
        rcases y with ⟨y, hy⟩
        subst hy; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hconj : LinearMap.pi (fun O : Q => (1 - z • permEnd (πO O)).comp (LinearMap.proj O)) =
      eLin.toLinearMap ∘ₗ (1 - z • permEnd π) ∘ₗ eLin.symm.toLinearMap := by
    apply LinearMap.ext; intro g; funext O ⟨y, hy⟩
    subst hy
    simp only [LinearMap.pi_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.proj_apply, LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
      permEnd_apply, Pi.sub_apply, Pi.smul_apply, eLin, LinearMap.coe_mk, AddHom.coe_mk]
    congr 2
    have hinv_eq : (Quotient.mk'' (π⁻¹ y) : Q) = Quotient.mk'' y := by
      have h := hπ_mem (π⁻¹ y)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
      exact h.symm
    change g (Quotient.mk'' y) ⟨π⁻¹ y, hinv_eq⟩ = g (Quotient.mk'' (π⁻¹ y)) ⟨π⁻¹ y, rfl⟩
    have hgen : ∀ (O₁ O₂ : Q) (h1 : Quotient.mk'' (π⁻¹ y) = O₁) (h2 : Quotient.mk'' (π⁻¹ y) = O₂),
        g O₁ ⟨π⁻¹ y, h1⟩ = g O₂ ⟨π⁻¹ y, h2⟩ := by
      intro O₁ O₂ h1 h2; subst h1; subst h2; rfl
    exact hgen _ _ hinv_eq rfl
  rw [← LinearMap.det_conj (1 - z • permEnd π) eLin, ← hconj, det_piMap]
  refine Finset.prod_congr rfl fun O _ => ?_
  obtain ⟨y₀, hy₀⟩ := Quotient.exists_rep O
  let m := Nat.card (fib O)
  have : Nonempty (fib O) := ⟨⟨y₀, hy₀⟩⟩
  have hm_pos : 0 < m := Nat.card_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have htrans : ∀ y : fib O, ∃ n : ℤ, (πO O ^ n) ⟨y₀, hy₀⟩ = y := by
    intro y
    have hrel : MulAction.orbitRel G Y y.1 y₀ := Quotient.exact' (y.2.trans hy₀.symm)
    obtain ⟨⟨g, hg⟩, hgy⟩ := hrel
    rw [Subgroup.mem_zpowers_iff] at hg
    obtain ⟨n, rfl⟩ := hg
    refine ⟨n, Subtype.ext ?_⟩
    have hpow_nat : ∀ k : ℕ, ((πO O ^ k) ⟨y₀, hy₀⟩).1 = (π ^ k) y₀ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
        exact congrArg π ih
    have hpow_inv : ∀ k : ℕ, ((πO O ^ (-(k : ℤ))) ⟨y₀, hy₀⟩).1 = (π ^ (-(k : ℤ))) y₀ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, neg_add]
        have h1 : (πO O ^ (-(k : ℤ) + -1)) = (πO O)⁻¹ * (πO O ^ (-(k : ℤ))) := by
          rw [add_comm, zpow_add, zpow_neg_one]
        have h2 : (π ^ (-(k : ℤ) + -1)) = π⁻¹ * (π ^ (-(k : ℤ))) := by
          rw [add_comm, zpow_add, zpow_neg_one]
        calc ((πO O ^ (-(k : ℤ) + -1)) ⟨y₀, hy₀⟩).1
            = (((πO O)⁻¹ * (πO O ^ (-(k : ℤ)))) ⟨y₀, hy₀⟩).1 := by rw [h1]
          _ = π⁻¹ ((πO O ^ (-(k : ℤ))) ⟨y₀, hy₀⟩).1 := rfl
          _ = π⁻¹ ((π ^ (-(k : ℤ))) y₀) := by rw [ih]
          _ = (π⁻¹ * π ^ (-(k : ℤ))) y₀ := rfl
          _ = (π ^ (-(k : ℤ) + -1)) y₀ := by rw [h2]
    cases n with
    | ofNat k => exact (hpow_nat k).trans hgy
    | negSucc k =>
      have heq : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
      rw [heq]
      exact (hpow_inv (k + 1)).trans (by simpa [heq] using hgy)
  have hord : orderOf (πO O) = m := by
    have hfin_ord : IsOfFinOrder (πO O) := isOfFinOrder_of_finite _
    set k := orderOf (πO O)
    have hk_pos : 0 < k := hfin_ord.orderOf_pos
    let f : Fin k → fib O := fun i => (πO O ^ i.1) ⟨y₀, hy₀⟩
    have hf_surj : Function.Surjective f := by
      intro y
      obtain ⟨n, rfl⟩ := htrans y
      let r : ℕ := (n % (k : ℤ)).toNat
      have hr_lt : r < k := by
        have hmod := Int.emod_lt_of_pos n (Int.natCast_pos.mpr hk_pos)
        have hnn := Int.emod_nonneg n (Int.natCast_ne_zero.mpr hk_pos.ne')
        omega
      refine ⟨⟨r, hr_lt⟩, ?_⟩
      dsimp [f]
      have hdiv : n = (k : ℤ) * (n / (k : ℤ)) + (r : ℤ) := by
        have hnn := Int.emod_nonneg n (Int.natCast_ne_zero.mpr hk_pos.ne')
        have hr_eq : (r : ℤ) = n % (k : ℤ) := Int.toNat_of_nonneg hnn
        rw [hr_eq]
        exact (Int.mul_ediv_add_emod n k).symm
      rw [hdiv, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, one_zpow,
        one_mul]
    have hf_inj : Function.Injective f := by
      intro i j hij
      wlog hle : i.1 ≤ j.1 generalizing i j
      · exact (this hij.symm (le_of_not_ge hle)).symm
      have hfix : (πO O ^ (j.1 - i.1)) ⟨y₀, hy₀⟩ = ⟨y₀, hy₀⟩ := by
        have hsub : (πO O ^ i.1) ((πO O ^ (j.1 - i.1)) ⟨y₀, hy₀⟩) = (πO O ^ i.1) ⟨y₀, hy₀⟩ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]
          exact hij.symm
        exact (πO O ^ i.1).injective hsub
      have hpow_one : πO O ^ (j.1 - i.1) = 1 := by
        ext x
        obtain ⟨n, rfl⟩ := htrans x
        rw [Equiv.Perm.one_apply, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm,
          zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hfix]
      have hdvd : k ∣ j.1 - i.1 := orderOf_dvd_of_pow_eq_one hpow_one
      have hlt : j.1 - i.1 < k := by omega
      have hzero : j.1 - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact Fin.ext (by omega)
    have heq := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hcard := Nat.card_congr heq
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    exact hcard
  let φ : ZMod m ≃ fib O :=
    Equiv.ofBijective (fun a : ZMod m => (πO O ^ a.val) ⟨y₀, hy₀⟩) (by
      have hinj : Function.Injective (fun a : ZMod m => (πO O ^ a.val) ⟨y₀, hy₀⟩) := by
        intro a b hab
        wlog hle : a.val ≤ b.val generalizing a b
        · exact (this hab.symm (le_of_not_ge hle)).symm
        have hfix : (πO O ^ (b.val - a.val)) ⟨y₀, hy₀⟩ = ⟨y₀, hy₀⟩ := by
          have hsub : (πO O ^ a.val) ((πO O ^ (b.val - a.val)) ⟨y₀, hy₀⟩) =
              (πO O ^ a.val) ⟨y₀, hy₀⟩ := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]
            exact hab.symm
          exact (πO O ^ a.val).injective hsub
        have hpow_one : πO O ^ (b.val - a.val) = 1 := by
          ext x
          obtain ⟨n, rfl⟩ := htrans x
          rw [Equiv.Perm.one_apply, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm,
            zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hfix]
        have hdvd : m ∣ b.val - a.val := by
          have h1 := orderOf_dvd_of_pow_eq_one hpow_one
          rwa [hord] at h1
        have hlt : b.val - a.val < m := by
          have := ZMod.val_lt b
          omega
        have hzero : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact ZMod.val_injective m (by omega)
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by
        simp [m, Nat.card_eq_fintype_card, ZMod.card]⟩)
  have hφ_conj : ∀ a : ZMod m, φ (Equiv.addRight (1 : ZMod m) a) = πO O (φ a) := by
    intro a
    change (πO O ^ (a + 1).val) ⟨y₀, hy₀⟩ = πO O ((πO O ^ a.val) ⟨y₀, hy₀⟩)
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hmod : (a + 1).val = (a.val + 1) % m := by
      have hcast : ((a.val + 1 : ℕ) : ZMod m) = a + 1 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← hcast, ZMod.val_natCast]
    rw [hmod]
    have hpow_m : πO O ^ m = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
    have hdiv := Nat.div_add_mod (a.val + 1) m
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hpow_m, one_pow, one_mul]
  let eLinO : (ZMod m → ℂ) ≃ₗ[ℂ] (fib O → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ φ.symm
  have hconjO : (1 - z • permEnd (πO O)) =
      eLinO.toLinearMap ∘ₗ (1 - z • permEnd (Equiv.addRight (1 : ZMod m))) ∘ₗ
        eLinO.symm.toLinearMap := by
    have hp := permEnd_conj φ (Equiv.addRight (1 : ZMod m)) (πO O) hφ_conj
    apply LinearMap.ext; intro f; funext y
    have hpy : (eLinO.toLinearMap ∘ₗ permEnd (Equiv.addRight (1 : ZMod m)) ∘ₗ
        eLinO.symm.toLinearMap) f y = permEnd (πO O) f y := by
      have := LinearMap.congr_fun hp f
      exact congrFun this y
    simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, Pi.sub_apply, Pi.smul_apply, ← hpy]
    simp [eLinO]
  rw [hconjO, LinearMap.det_conj, det_one_sub_smul_addRight_one]

end LinearAlgebraHelpers

section MaschkeDecomposition

variable {G : Type} [Group G] [Fintype G]

/-- A `G`-invariant submodule of a representation `(V, ρ)` carries a restricted representation. -/
def restrictRep {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (U : Submodule ℂ V)
    (hU : ∀ g : G, ∀ x ∈ U, ρ g x ∈ U) : Representation ℂ G U where
  toFun g :=
    { toFun := fun x => ⟨ρ g x.1, hU g x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (ρ g) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (ρ g) c x.1) }
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

/-- Product of two representations on `V₁ × V₂`. -/
def prodRep {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) :
    Representation ℂ G (V₁ × V₂) where
  toFun g := (ρ₁ g).prodMap (ρ₂ g)
  map_one' := by ext x <;> simp
  map_mul' g h := by ext x <;> simp

/-- Direct Maschke complement for a `G`-invariant submodule of a complex representation of a
finite group `G`. -/
theorem exists_equivariant_compl {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (U : Submodule ℂ V)
    (hU : ∀ g : G, ∀ x ∈ U, ρ g x ∈ U) :
    ∃ (W : Submodule ℂ V) (hW : ∀ g : G, ∀ x ∈ W, ρ g x ∈ W),
      IsCompl U W ∧
      ∃ e : V ≃ₗ[ℂ] (↥U × ↥W),
        ∀ g v, e (ρ g v) = prodRep (restrictRep ρ U hU) (restrictRep ρ W hW) g (e v) := by
  classical
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
  let p : V →ₗ[ℂ] U := U.projectionOnto U' hU'
  have hp_id : ∀ u : U, p u.1 = u := fun u => Submodule.projectionOnto_apply_left hU' u
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let ρU := restrictRep ρ U hU
  let q : V →ₗ[ℂ] U :=
    (Fintype.card G : ℂ)⁻¹ • ∑ g : G, (ρU g).comp (p.comp (ρ g⁻¹))
  have hq_apply : ∀ v : V, q v = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, ρU g (p (ρ g⁻¹ v)) := by
    intro v
    simp [q, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  have hq_id : ∀ u : U, q u.1 = u := by
    intro u
    rw [hq_apply]
    have hterm : ∀ g : G, ρU g (p (ρ g⁻¹ u.1)) = u := by
      intro g
      have hmem : ρ g⁻¹ u.1 ∈ U := hU g⁻¹ u.1 u.2
      have hp' : p (ρ g⁻¹ u.1) = ⟨ρ g⁻¹ u.1, hmem⟩ := hp_id ⟨ρ g⁻¹ u.1, hmem⟩
      rw [hp']
      apply Subtype.ext
      change ρ g (ρ g⁻¹ u.1) = u.1
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    simp only [hterm, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  have hq_equiv : ∀ (h : G) (v : V), q (ρ h v) = ρU h (q v) := by
    intro h v
    rw [hq_apply, hq_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h).symm _ _ fun g => ?_
    change ρU g (p (ρ g⁻¹ (ρ h v))) = ρU h (ρU (h⁻¹ * g) (p (ρ (h⁻¹ * g)⁻¹ v)))
    rw [← mul_apply_eq_comp (ρU h), ← map_mul, mul_inv_cancel_left]
    congr 2
    rw [← mul_apply_eq_comp (ρ g⁻¹), ← map_mul, mul_inv_rev, inv_inv]
  let W : Submodule ℂ V := LinearMap.ker q
  have hW : ∀ g : G, ∀ x ∈ W, ρ g x ∈ W := by
    intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hq_equiv, hx, map_zero]
  have hcompl : IsCompl U W := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      intro x ⟨hxU, hxW⟩
      rw [Submodule.mem_bot]
      have h1 : q x = ⟨x, hxU⟩ := hq_id ⟨x, hxU⟩
      have h2 : q x = 0 := LinearMap.mem_ker.mp hxW
      exact congrArg Subtype.val (h1.symm.trans h2)
    · rw [eq_top_iff]
      intro v _
      have hdecomp : v = (q v).1 + (v - (q v).1) := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup (q v).2 ?_
      rw [LinearMap.mem_ker, map_sub, hq_id, sub_self]
  let e : V ≃ₗ[ℂ] (↥U × ↥W) :=
    { toFun := fun v => (q v, ⟨v - (q v).1, by rw [LinearMap.mem_ker, map_sub, hq_id, sub_self]⟩)
      invFun := fun p => p.1.1 + p.2.1
      left_inv := fun v => by simp
      right_inv := fun ⟨u, w⟩ => by
        apply Prod.ext
        · simp [hq_id, LinearMap.mem_ker.mp w.2]
        · apply Subtype.ext
          simp [hq_id, LinearMap.mem_ker.mp w.2]
      map_add' := fun v₁ v₂ => by
        apply Prod.ext
        · simp
        · apply Subtype.ext; simp; abel
      map_smul' := fun c v => by
        apply Prod.ext
        · simp
        · apply Subtype.ext; simp [smul_sub] }
  refine ⟨W, hW, hcompl, e, fun g v => ?_⟩
  apply Prod.ext
  · exact hq_equiv g v
  · apply Subtype.ext
    change ρ g v - (q (ρ g v)).1 = ρ g (v - (q v).1)
    rw [hq_equiv, map_sub]
    rfl

/-- Induction principle for finite-dimensional complex representations of a finite group `G`
having no nonzero `G`-invariant vectors (`V^G = 0`). -/
theorem rep_induction_no_invariants
    (P : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Representation ℂ G V → Prop)
    (h_congr : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
      (e : V₁ ≃ₗ[ℂ] V₂), (∀ g x, e (ρ₁ g x) = ρ₂ g (e x)) → P V₁ ρ₁ → P V₂ ρ₂)
    (h_subsingleton : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Subsingleton V → P V ρ)
    (h_prod : ∀ {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂),
      P V₁ ρ₁ → P V₂ ρ₂ → P (V₁ × V₂) (prodRep ρ₁ ρ₂))
    (h_irred : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Nontrivial V →
      (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∃ g, ρ g ≠ 1) → P V ρ)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)
    (hnoinv : ∀ v : V, (∀ g : G, ρ g v = v) → v = 0) :
    P V ρ := by
  classical
  suffices ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V),
      Module.finrank ℂ V = n →
      (∀ v : V, (∀ g : G, ρ g v = v) → v = 0) → P V ρ by
    exact this (Module.finrank ℂ V) V ρ rfl hnoinv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ ρ hdim hnoinv
    rcases eq_or_ne n 0 with rfl | hn0
    · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
      exact h_subsingleton V ρ hsub
    · have hpos : 0 < Module.finrank ℂ V := by omega
      have hex : ∃ k : ℕ, 0 < k ∧ ∃ U : Submodule ℂ V,
          (∀ g, ∀ x ∈ U, ρ g x ∈ U) ∧ Module.finrank ℂ U = k :=
        ⟨Module.finrank ℂ V, hpos, ⊤, fun _ _ _ => trivial, finrank_top ℂ V⟩
      let k := Nat.find hex
      obtain ⟨hk_pos, U, hU_inv, hU_dim⟩ := Nat.find_spec hex
      have hU_nt : Nontrivial U := Module.nontrivial_of_finrank_pos (hU_dim.symm ▸ hk_pos)
      have hU_irred : ∀ W : Submodule ℂ U,
          (∀ g, ∀ x ∈ W, restrictRep ρ U hU_inv g x ∈ W) → W = ⊥ ∨ W = ⊤ := by
        intro W hW_inv
        by_cases hW0 : Module.finrank ℂ W = 0
        · left
          have : Subsingleton W := Module.finrank_zero_iff.mp hW0
          rw [eq_bot_iff]
          intro x hx
          exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : W) 0)
        · right
          have hW_pos : 0 < Module.finrank ℂ W := Nat.pos_of_ne_zero hW0
          let W' : Submodule ℂ V := W.map U.subtype
          have hW'_inv : ∀ g, ∀ x ∈ W', ρ g x ∈ W' := by
            intro g x hx
            rw [Submodule.mem_map] at hx ⊢
            obtain ⟨u, huW, rfl⟩ := hx
            exact ⟨restrictRep ρ U hU_inv g u, hW_inv g u huW, rfl⟩
          have hW'_dim : Module.finrank ℂ W' = Module.finrank ℂ W :=
            LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype U.injective_subtype W).symm
          have hW_le : Module.finrank ℂ W ≤ Module.finrank ℂ U := Submodule.finrank_le W
          have hmin : k ≤ Module.finrank ℂ W :=
            Nat.find_min' hex ⟨hW_pos, W', hW'_inv, hW'_dim⟩
          exact Submodule.eq_top_of_finrank_eq (le_antisymm hW_le (hU_dim.symm ▸ hmin))
      have hU_nonid : ∃ g : G, restrictRep ρ U hU_inv g ≠ 1 := by
        by_contra hall
        push Not at hall
        obtain ⟨u, hu⟩ := exists_ne (0 : U)
        have hfix : ∀ g : G, ρ g u.1 = u.1 := fun g =>
          congrArg Subtype.val (LinearMap.congr_fun (hall g) u)
        exact hu (Subtype.ext (hnoinv u.1 hfix))
      have hPU : P U (restrictRep ρ U hU_inv) := h_irred U _ hU_nt hU_irred hU_nonid
      obtain ⟨W, hW_inv, hcompl, e, he⟩ := exists_equivariant_compl ρ U hU_inv
      have hW_dim_lt : Module.finrank ℂ W < n := by
        have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
        omega
      have hW_noinv : ∀ w : W, (∀ g : G, restrictRep ρ W hW_inv g w = w) → w = 0 := by
        intro w hw
        apply Subtype.ext
        exact hnoinv w.1 (fun g => congrArg Subtype.val (hw g))
      have hPW : P W (restrictRep ρ W hW_inv) :=
        ih (Module.finrank ℂ W) hW_dim_lt W (restrictRep ρ W hW_inv) rfl hW_noinv
      have hPprod : P (↥U × ↥W) (prodRep (restrictRep ρ U hU_inv) (restrictRep ρ W hW_inv)) :=
        h_prod _ _ hPU hPW
      refine h_congr e.symm (fun g x => ?_) hPprod
      apply e.injective
      rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end MaschkeDecomposition

end Reductions.Analytic

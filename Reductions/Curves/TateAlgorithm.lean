import Mathlib
import StatementsOnly.SzpiroConjecture
import StatementsOnly.AbcInequalityRationals
import StatementsOnly.AbcInequalityFields
import Reductions.Curves.AbcToSzpiro
import Reductions.Curves.Szpiro

/-!
# Tate's Algorithm and the Rational `abc ⇒ Szpiro` Reduction

This module proves zero-`sorry`, zero-custom-axiom theorems completing the conditional
reduction from the rational and number-field `abc` conjectures to the full Szpiro conjecture:

1. `oggValues_nonempty`: Tate's algorithm produces an integral Tate-form model over `ℚ_[p]`
   for every elliptic curve over `ℚ_[p]` and every prime `p` (including `p = 2, 3`), so the
   set of Ogg-Saito conductor candidates is nonempty.
2. `conductorExponent_eq_zero_of_not_dvd`, `one_le_conductorExponent`,
   `two_le_conductorExponent`: local conductor bounds at good, bad, and additive primes for
   globally minimal integral Weierstrass models.
3. `szpiroOverRationals_of_abcRationals`: `AbcInequalityRationals.Statement → SzpiroConjecture.OverRationals`.
4. `szpiro_of_abcFields_and_abcRationals`:
   `AbcInequalityFields.Statement → AbcInequalityRationals.Statement → SzpiroConjecture.Statement`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Reductions.Curves

open SzpiroConjecture.Corollaries SzpiroConjecture.Corollaries.ConductorCount

section TateDivisibility

variable {p : ℕ} [Fact p.Prime]

/-! ### Divisibility bookkeeping -/

lemma tlm_dvd_mono {x : ℤ_[p]} {a b : ℕ} (h : (p : ℤ_[p]) ^ a ∣ x) (hb : b ≤ a) :
    (p : ℤ_[p]) ^ b ∣ x :=
  (pow_dvd_pow _ hb).trans h

lemma tlm_dvd_mul {x y : ℤ_[p]} {a b n : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x)
    (hy : (p : ℤ_[p]) ^ b ∣ y) (hn : n ≤ a + b) : (p : ℤ_[p]) ^ n ∣ x * y :=
  tlm_dvd_mono (by rw [pow_add]; exact mul_dvd_mul hx hy) hn

lemma tlm_dvd_sq {x : ℤ_[p]} {a n : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (hn : n ≤ 2 * a) :
    (p : ℤ_[p]) ^ n ∣ x ^ 2 := by
  rw [sq]; exact tlm_dvd_mul hx hx (by omega)

lemma tlm_dvd_cube {x : ℤ_[p]} {a n : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (hn : n ≤ 3 * a) :
    (p : ℤ_[p]) ^ n ∣ x ^ 3 := by
  rw [pow_succ]; exact tlm_dvd_mul (tlm_dvd_sq hx le_rfl) hx (by omega)

lemma tlm_dvd_iff_le_valuation {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← PadicInt.mem_span_pow_iff_le_valuation x hx, Ideal.mem_span_singleton]

lemma tlm_dvd_of_dvd_sq {x : ℤ_[p]} {n : ℕ} (h : (p : ℤ_[p]) ^ (2 * n - 1) ∣ x ^ 2) :
    (p : ℤ_[p]) ^ n ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  rw [tlm_dvd_iff_le_valuation (pow_ne_zero _ hx), PadicInt.valuation_pow] at h
  rw [tlm_dvd_iff_le_valuation hx]
  omega

variable (W : WeierstrassCurve ℤ_[p])

lemma tlm_b₂_dvd {i₁ i₂ n : ℕ} (h₁ : (p : ℤ_[p]) ^ i₁ ∣ W.a₁) (h₂ : (p : ℤ_[p]) ^ i₂ ∣ W.a₂)
    (n₁ : n ≤ 2 * i₁) (n₂ : n ≤ i₂) : (p : ℤ_[p]) ^ n ∣ W.b₂ := by
  rw [WeierstrassCurve.b₂]
  exact dvd_add (tlm_dvd_sq h₁ n₁) (Dvd.dvd.mul_left (tlm_dvd_mono h₂ n₂) _)

lemma tlm_b₄_dvd {i₁ i₃ i₄ n : ℕ} (h₁ : (p : ℤ_[p]) ^ i₁ ∣ W.a₁)
    (h₃ : (p : ℤ_[p]) ^ i₃ ∣ W.a₃) (h₄ : (p : ℤ_[p]) ^ i₄ ∣ W.a₄)
    (n₁ : n ≤ i₄) (n₂ : n ≤ i₁ + i₃) : (p : ℤ_[p]) ^ n ∣ W.b₄ := by
  rw [WeierstrassCurve.b₄]
  exact dvd_add (Dvd.dvd.mul_left (tlm_dvd_mono h₄ n₁) _) (tlm_dvd_mul h₁ h₃ n₂)

lemma tlm_b₆_dvd {i₃ i₆ n : ℕ} (h₃ : (p : ℤ_[p]) ^ i₃ ∣ W.a₃) (h₆ : (p : ℤ_[p]) ^ i₆ ∣ W.a₆)
    (n₁ : n ≤ 2 * i₃) (n₂ : n ≤ i₆) : (p : ℤ_[p]) ^ n ∣ W.b₆ := by
  rw [WeierstrassCurve.b₆]
  exact dvd_add (tlm_dvd_sq h₃ n₁) (Dvd.dvd.mul_left (tlm_dvd_mono h₆ n₂) _)

lemma tlm_b₈_dvd {i₁ i₂ i₃ i₄ i₆ n : ℕ} (h₁ : (p : ℤ_[p]) ^ i₁ ∣ W.a₁)
    (h₂ : (p : ℤ_[p]) ^ i₂ ∣ W.a₂) (h₃ : (p : ℤ_[p]) ^ i₃ ∣ W.a₃)
    (h₄ : (p : ℤ_[p]) ^ i₄ ∣ W.a₄) (h₆ : (p : ℤ_[p]) ^ i₆ ∣ W.a₆)
    (n₁ : n ≤ 2 * i₁ + i₆) (n₂ : n ≤ i₂ + i₆) (n₃ : n ≤ i₁ + i₃ + i₄) (n₄ : n ≤ i₂ + 2 * i₃)
    (n₅ : n ≤ 2 * i₄) : (p : ℤ_[p]) ^ n ∣ W.b₈ := by
  rw [WeierstrassCurve.b₈]
  refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
  · exact tlm_dvd_mul (tlm_dvd_sq h₁ le_rfl) h₆ n₁
  · rw [mul_assoc]; exact Dvd.dvd.mul_left (tlm_dvd_mul h₂ h₆ n₂) _
  · exact tlm_dvd_mul (tlm_dvd_mul h₁ h₃ le_rfl) h₄ n₃
  · exact tlm_dvd_mul h₂ (tlm_dvd_sq h₃ le_rfl) (by omega)
  · exact tlm_dvd_sq h₄ n₅

lemma tlm_Δ_dvd {e₂ e₄ e₆ e₈ n : ℕ} (h₂ : (p : ℤ_[p]) ^ e₂ ∣ W.b₂)
    (h₄ : (p : ℤ_[p]) ^ e₄ ∣ W.b₄) (h₆ : (p : ℤ_[p]) ^ e₆ ∣ W.b₆)
    (h₈ : (p : ℤ_[p]) ^ e₈ ∣ W.b₈)
    (n₁ : n ≤ 2 * e₂ + e₈) (n₂ : n ≤ 3 * e₄) (n₃ : n ≤ 2 * e₆) (n₄ : n ≤ e₂ + e₄ + e₆) :
    (p : ℤ_[p]) ^ n ∣ W.Δ := by
  rw [WeierstrassCurve.Δ]
  refine dvd_add (dvd_sub (dvd_sub ?_ ?_) ?_) ?_
  · rw [neg_mul]; exact (tlm_dvd_mul (tlm_dvd_sq h₂ le_rfl) h₈ n₁).neg_right
  · exact Dvd.dvd.mul_left (tlm_dvd_cube h₄ n₂) _
  · exact Dvd.dvd.mul_left (tlm_dvd_sq h₆ n₃) _
  · rw [mul_assoc, mul_assoc]
    exact Dvd.dvd.mul_left (tlm_dvd_mul h₂ (tlm_dvd_mul h₄ h₆ le_rfl) (by omega)) _

lemma tlm_Δ_dvd_of_orders {i₁ i₂ i₃ i₄ i₆ : ℕ} (h : HasCoefficientOrders W i₁ i₂ i₃ i₄ i₆)
    (e₂ e₄ e₆ e₈ n : ℕ)
    (c₂₁ : e₂ ≤ 2 * i₁) (c₂₂ : e₂ ≤ i₂) (c₄₁ : e₄ ≤ i₄) (c₄₂ : e₄ ≤ i₁ + i₃)
    (c₆₁ : e₆ ≤ 2 * i₃) (c₆₂ : e₆ ≤ i₆)
    (c₈₁ : e₈ ≤ 2 * i₁ + i₆) (c₈₂ : e₈ ≤ i₂ + i₆) (c₈₃ : e₈ ≤ i₁ + i₃ + i₄)
    (c₈₄ : e₈ ≤ i₂ + 2 * i₃) (c₈₅ : e₈ ≤ 2 * i₄)
    (n₁ : n ≤ 2 * e₂ + e₈) (n₂ : n ≤ 3 * e₄) (n₃ : n ≤ 2 * e₆) (n₄ : n ≤ e₂ + e₄ + e₆) :
    (p : ℤ_[p]) ^ n ∣ W.Δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact tlm_Δ_dvd W (tlm_b₂_dvd W h₁ h₂ c₂₁ c₂₂) (tlm_b₄_dvd W h₁ h₃ h₄ c₄₁ c₄₂)
    (tlm_b₆_dvd W h₃ h₆ c₆₁ c₆₂) (tlm_b₈_dvd W h₁ h₂ h₃ h₄ h₆ c₈₁ c₈₂ c₈₃ c₈₄ c₈₅) n₁ n₂ n₃ n₄

lemma tlm_pow_one {x : ℤ_[p]} (h : (p : ℤ_[p]) ∣ x) : (p : ℤ_[p]) ^ 1 ∣ x := by
  rwa [pow_one]

lemma tlm_pow_zero (x : ℤ_[p]) : (p : ℤ_[p]) ^ 0 ∣ x := by
  rw [pow_zero]; exact one_dvd x

variable {W} in
/-- Every non-`I_n` Tate form has `p ^ (componentCount + 1) ∣ Δ`. -/
lemma tate_pow_dvd_Δ_of_isTateForm {κ : KodairaSymbol} (h : IsTateForm W κ)
    (hκ : ∀ n, κ ≠ .typeI n) :
    (p : ℤ_[p]) ^ (κ.componentCount + 1) ∣ W.Δ := by
  have z₁ := tlm_pow_zero W.a₁
  have z₂ := tlm_pow_zero W.a₂
  cases κ with
  | typeI n => exact absurd rfl (hκ n)
  | typeII =>
    obtain ⟨⟨h₃, h₄, h₆, hb₂⟩, -⟩ := h
    have h₃ := tlm_pow_one h₃
    have h₄ := tlm_pow_one h₄
    have h₆ := tlm_pow_one h₆
    exact tlm_Δ_dvd W (tlm_pow_one hb₂) (tlm_b₄_dvd W z₁ h₃ h₄ le_rfl le_rfl)
      (tlm_b₆_dvd W h₃ h₆ (by omega) le_rfl)
      (tlm_b₈_dvd W z₁ z₂ h₃ h₄ h₆ (n := 1) (by omega) (by omega) (by omega) (by omega)
        (by omega)) (n := 2) (by omega) (by omega) (by omega) (by omega)
  | typeIII =>
    obtain ⟨⟨h₃, h₄, -, hb₂⟩, h₆, -⟩ := h
    have h₃ := tlm_pow_one h₃
    have h₄ := tlm_pow_one h₄
    exact tlm_Δ_dvd W (tlm_pow_one hb₂) (tlm_b₄_dvd W z₁ h₃ h₄ le_rfl le_rfl)
      (tlm_b₆_dvd W h₃ h₆ (n := 2) (by omega) le_rfl)
      (tlm_b₈_dvd W z₁ z₂ h₃ h₄ h₆ (n := 2) (by omega) (by omega) (by omega) (by omega)
        (by omega)) (n := 3) (by omega) (by omega) (by omega) (by omega)
  | typeIV =>
    obtain ⟨⟨h₃, h₄, -, hb₂⟩, h₆, hb₈, -⟩ := h
    have h₃ := tlm_pow_one h₃
    have h₄ := tlm_pow_one h₄
    have hb₂ := tlm_pow_one hb₂
    have hb₆ := tlm_b₆_dvd W h₃ h₆ (n := 2) (by omega) le_rfl
    have hb₄ : (p : ℤ_[p]) ^ 2 ∣ W.b₄ := by
      apply tlm_dvd_of_dvd_sq
      have : W.b₄ ^ 2 = W.b₂ * W.b₆ - 4 * W.b₈ := by rw [W.b_relation]; ring
      rw [this]
      exact dvd_sub (tlm_dvd_mul hb₂ hb₆ (by omega)) (Dvd.dvd.mul_left hb₈ _)
    exact tlm_Δ_dvd W hb₂ hb₄ hb₆ hb₈ (n := 4) (by omega) (by omega) (by omega) (by omega)
  | typeIStar n =>
    cases n with
    | zero =>
      exact tlm_Δ_dvd_of_orders W h.1 1 2 3 4 6 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    | succ m =>
      exact tlm_Δ_dvd_of_orders W h.1.1 1 ((m + 1 + 5) / 2) (m + 1 + 3) (m + 1 + 4) _
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp only [KodairaSymbol.componentCount]; omega)
        (by simp only [KodairaSymbol.componentCount]; omega)
        (by simp only [KodairaSymbol.componentCount]; omega)
        (by simp only [KodairaSymbol.componentCount]; omega)
  | typeIVStar =>
    exact tlm_Δ_dvd_of_orders W h.1 2 3 4 6 8 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  | typeIIIStar =>
    exact tlm_Δ_dvd_of_orders W h.1 2 3 5 6 9 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  | typeIIStar =>
    exact tlm_Δ_dvd_of_orders W h.1 2 4 5 7 10 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)

end TateDivisibility

namespace TateAux

/-! ### Residue-field root lemmas -/

section Residue

variable {p : ℕ} [hp : Fact p.Prime]

private lemma two_eq_zero_or_ne : p = 2 ∨ (2 : ZMod p) ≠ 0 := by
  by_cases h : p = 2
  · exact Or.inl h
  · right
    intro h2
    have : p ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h2)
    exact h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)

private lemma three_ne_of_ne (h : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h3
  have : p ∣ 3 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h3)
  exact h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 this)

private lemma quad_root_two : ∀ α β : ZMod 2, α ^ 2 + 4 * β = 0 →
    ∃ τ : ZMod 2, α + 2 * τ = 0 ∧ β - τ * α - τ ^ 2 = 0 := by decide

private lemma cubic_root_two : ∀ a b c : ZMod 2,
    a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2 = 0 →
    ∃ x : ZMod 2, c + x * b + x ^ 2 * a + x ^ 3 = 0 ∧ b + 2 * x * a + 3 * x ^ 2 = 0 := by decide

private lemma cubic_root_three : ∀ a b c : ZMod 3,
    a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2 = 0 →
    ∃ x : ZMod 3, c + x * b + x ^ 2 * a + x ^ 3 = 0 ∧ b + 2 * x * a + 3 * x ^ 2 = 0 := by decide

private lemma sing_point_two : ∀ a₁ a₂ a₃ a₄ a₆ : ZMod 2,
    (⟨a₁, a₂, a₃, a₄, a₆⟩ : WeierstrassCurve (ZMod 2)).Δ = 0 →
    ∃ r t : ZMod 2, a₃ + r * a₁ + 2 * t = 0 ∧ a₄ + 2 * r * a₂ - t * a₁ + 3 * r ^ 2 = 0 ∧
      a₆ + r * a₄ + r ^ 2 * a₂ + r ^ 3 - t * a₃ - t ^ 2 - r * t * a₁ = 0 := by
  decide

/-- Double root of a monic quadratic with vanishing discriminant. -/
lemma quad_root (α β : ZMod p) (h : α ^ 2 + 4 * β = 0) :
    ∃ τ : ZMod p, α + 2 * τ = 0 ∧ β - τ * α - τ ^ 2 = 0 := by
  rcases two_eq_zero_or_ne (p := p) with h2 | h2
  · subst h2
    exact quad_root_two α β h
  · have h4 : (4 : ZMod p) ≠ 0 := by
      have : (4 : ZMod p) = 2 ^ 2 := by norm_num
      rw [this]; exact pow_ne_zero _ h2
    refine ⟨-α / 2, ?_, ?_⟩
    · field_simp; ring
    · have : β - -α / 2 * α - (-α / 2) ^ 2 = (α ^ 2 + 4 * β) / 4 := by
        field_simp; ring
      rw [this, h, zero_div]

/-- Double root of a quadratic `γ X² + α X + β` with vanishing discriminant. -/
lemma quad_root' (γ α β : ZMod p) (hγ : γ ≠ 0) (h : α ^ 2 - 4 * γ * β = 0) :
    ∃ ρ : ZMod p, α + 2 * γ * ρ = 0 ∧ β + ρ * α + γ * ρ ^ 2 = 0 := by
  obtain ⟨τ, h1, h2⟩ := quad_root α (-(γ * β)) (by linear_combination h)
  refine ⟨τ / γ, ?_, ?_⟩
  · field_simp; linear_combination h1
  · field_simp; linear_combination (-1 : ZMod p) * h2

/-- A monic cubic with vanishing discriminant has a multiple root. -/
lemma cubic_root (a b c : ZMod p)
    (h : a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2 = 0) :
    ∃ x : ZMod p, c + x * b + x ^ 2 * a + x ^ 3 = 0 ∧ b + 2 * x * a + 3 * x ^ 2 = 0 := by
  rcases two_eq_zero_or_ne (p := p) with h2 | h2
  · subst h2; exact cubic_root_two a b c h
  by_cases h3' : p = 3
  · subst h3'; exact cubic_root_three a b c h
  have h3 := three_ne_of_ne h3'
  have h27 : (27 : ZMod p) ≠ 0 := by
    have : (27 : ZMod p) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero _ h3
  have h4 : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  have h8 : (8 : ZMod p) ≠ 0 := by
    have : (8 : ZMod p) = 2 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  set A := b - a ^ 2 / 3 with hA
  set B := 2 * a ^ 3 / 27 - a * b / 3 + c with hB
  have hd : -4 * A ^ 3 - 27 * B ^ 2 = 0 := by
    rw [hA, hB]; field_simp; linear_combination (729 : ZMod p) * h
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      rw [hA0] at hd
      have : (27 : ZMod p) * B ^ 2 = 0 := by linear_combination -hd
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 this).resolve_left h27)
    refine ⟨-a / 3, ?_, ?_⟩
    · have e : c + -a / 3 * b + (-a / 3) ^ 2 * a + (-a / 3) ^ 3 = B := by
        rw [hB]; field_simp; ring
      rw [e, hB0]
    · have e : b + 2 * (-a / 3) * a + 3 * (-a / 3) ^ 2 = A := by
        rw [hA]; field_simp; ring
      rw [e, hA0]
  · refine ⟨-3 * B / (2 * A) - a / 3, ?_, ?_⟩
    · have e : c + (-3 * B / (2 * A) - a / 3) * b + (-3 * B / (2 * A) - a / 3) ^ 2 * a +
          (-3 * B / (2 * A) - a / 3) ^ 3 = B * (-4 * A ^ 3 - 27 * B ^ 2) / (8 * A ^ 3) := by
        have hc : c = B - 2 * a ^ 3 / 27 + a * b / 3 := by rw [hB]; ring
        have hb : b = A + a ^ 2 / 3 := by rw [hA]; ring
        rw [hc, hb]
        field_simp
        ring
      rw [e, hd]; ring
    · have e : b + 2 * (-3 * B / (2 * A) - a / 3) * a + 3 * (-3 * B / (2 * A) - a / 3) ^ 2 =
          -(-4 * A ^ 3 - 27 * B ^ 2) / (4 * A ^ 2) := by
        have hb : b = A + a ^ 2 / 3 := by rw [hA]; ring
        rw [hb]
        field_simp
        ring
      rw [e, hd]; ring

/-- A singular Weierstrass curve over `𝔽_p` has a singular point, which a change of variables
`(1, r, 0, t)` moves to the origin. -/
lemma sing_point (W : WeierstrassCurve (ZMod p)) (h : W.Δ = 0) :
    ∃ r t : ZMod p, W.a₃ + r * W.a₁ + 2 * t = 0 ∧
      W.a₄ + 2 * r * W.a₂ - t * W.a₁ + 3 * r ^ 2 = 0 ∧
      W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ = 0 := by
  rcases two_eq_zero_or_ne (p := p) with h2 | h2
  · subst h2; exact sing_point_two _ _ _ _ _ h
  have h4 : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  have h16 : (16 : ZMod p) ≠ 0 := by
    have : (16 : ZMod p) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero _ h2
  have hd : (W.b₂ / 4) ^ 2 * (W.b₄ / 2) ^ 2 - 4 * (W.b₄ / 2) ^ 3 - 4 * (W.b₂ / 4) ^ 3 * (W.b₆ / 4)
      + 18 * (W.b₂ / 4) * (W.b₄ / 2) * (W.b₆ / 4) - 27 * (W.b₆ / 4) ^ 2 = 0 := by
    have e : (W.b₂ / 4) ^ 2 * (W.b₄ / 2) ^ 2 - 4 * (W.b₄ / 2) ^ 3 -
        4 * (W.b₂ / 4) ^ 3 * (W.b₆ / 4) + 18 * (W.b₂ / 4) * (W.b₄ / 2) * (W.b₆ / 4) -
        27 * (W.b₆ / 4) ^ 2 = W.Δ / 16 := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      field_simp
      ring
    rw [e, h, zero_div]
  obtain ⟨x, hx1, hx2⟩ := cubic_root _ _ _ hd
  refine ⟨x, -(W.a₁ * x + W.a₃) / 2, ?_, ?_, ?_⟩
  · field_simp; ring
  · rw [← hx2]
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    field_simp
    ring
  · rw [← hx1]
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    field_simp
    ring

end Residue

/-! ### `ℤ_[p]` divisibility and residue helpers -/

section PadicHelpers

variable {p : ℕ} [hp : Fact p.Prime]

private lemma p_ne_zero : (p : ℤ_[p]) ≠ 0 := by
  exact_mod_cast hp.out.ne_zero

private lemma p_pow_ne_zero (n : ℕ) : (p : ℤ_[p]) ^ n ≠ 0 :=
  pow_ne_zero n p_ne_zero

private lemma dvd_iff_toZMod_eq_zero (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker]

private noncomputable def liftZMod (z : ZMod p) : ℤ_[p] := (z.val : ℤ_[p])

private lemma toZMod_liftZMod (z : ZMod p) : PadicInt.toZMod (liftZMod z) = z := by
  simp [liftZMod]

private lemma dvd_pow_cancel {k : ℕ} {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ (k + 1) ∣ (p : ℤ_[p]) ^ k * x) :
    (p : ℤ_[p]) ∣ x := by
  rw [pow_succ] at h
  exact (mul_dvd_mul_iff_left (p_pow_ne_zero k)).1 h

private lemma dvd_mul_pow_of_dvd {k : ℕ} {x : ℤ_[p]} (h : (p : ℤ_[p]) ∣ x) :
    (p : ℤ_[p]) ^ (k + 1) ∣ (p : ℤ_[p]) ^ k * x := by
  rw [pow_succ]
  exact mul_dvd_mul_left _ h

private lemma dvd_pow_iff_le_val {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma dvd_of_dvd_sq_odd {x : ℤ_[p]} {n : ℕ} (h : (p : ℤ_[p]) ^ (2 * n - 1) ∣ x ^ 2) :
    (p : ℤ_[p]) ^ n ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  rw [dvd_pow_iff_le_val (pow_ne_zero _ hx), PadicInt.valuation_pow] at h
  rw [dvd_pow_iff_le_val hx]
  omega

private lemma dvd_mono' {x : ℤ_[p]} {a b : ℕ} (h : (p : ℤ_[p]) ^ a ∣ x) (hb : b ≤ a) :
    (p : ℤ_[p]) ^ b ∣ x :=
  (pow_dvd_pow _ hb).trans h

private lemma dvd_mul' {x y : ℤ_[p]} {a b n : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x)
    (hy : (p : ℤ_[p]) ^ b ∣ y) (hn : n ≤ a + b) : (p : ℤ_[p]) ^ n ∣ x * y :=
  dvd_mono' (by rw [pow_add]; exact mul_dvd_mul hx hy) hn

private lemma dvd_sq' {x : ℤ_[p]} {a n : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (hn : n ≤ 2 * a) :
    (p : ℤ_[p]) ^ n ∣ x ^ 2 := by
  rw [sq]; exact dvd_mul' hx hx (by omega)

private lemma dvd_cube' {x : ℤ_[p]} {a n : ℕ} (hx : (p : ℤ_[p]) ^ a ∣ x) (hn : n ≤ 3 * a) :
    (p : ℤ_[p]) ^ n ∣ x ^ 3 := by
  rw [pow_succ]; exact dvd_mul' (dvd_sq' hx le_rfl) hx (by omega)

/-- Model equivalence relation over `ℚ_[p]` between two `ℤ_[p]`-Weierstrass curves. -/
private def IsEquiv (W W' : WeierstrassCurve ℤ_[p]) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange ℚ_[p], C • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p]

private lemma isEquiv_refl (W : WeierstrassCurve ℤ_[p]) : IsEquiv W W :=
  ⟨1, one_smul _ _⟩

private lemma isEquiv_trans {W₁ W₂ W₃ : WeierstrassCurve ℤ_[p]}
    (h₁ : IsEquiv W₁ W₂) (h₂ : IsEquiv W₂ W₃) : IsEquiv W₁ W₃ := by
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  exact ⟨C₂ * C₁, by rw [mul_smul, hC₁, hC₂]⟩

private lemma isEquiv_of_intChange (C : WeierstrassCurve.VariableChange ℤ_[p])
    (W : WeierstrassCurve ℤ_[p]) : IsEquiv W (C • W) :=
  ⟨C.baseChange ℚ_[p], WeierstrassCurve.map_variableChange W C (algebraMap ℤ_[p] ℚ_[p])⟩

private lemma unitChange_Δ (r s t : ℤ_[p]) (W : WeierstrassCurve ℤ_[p]) :
    ((⟨1, r, s, t⟩ : WeierstrassCurve.VariableChange ℤ_[p]) • W).Δ = W.Δ := by
  simp [WeierstrassCurve.variableChange_Δ]

private lemma unitChange_c₄ (r s t : ℤ_[p]) (W : WeierstrassCurve ℤ_[p]) :
    ((⟨1, r, s, t⟩ : WeierstrassCurve.VariableChange ℤ_[p]) • W).c₄ = W.c₄ := by
  simp [WeierstrassCurve.variableChange_c₄]

private lemma unitChange_r0_b₆ (s t : ℤ_[p]) (W : WeierstrassCurve ℤ_[p]) :
    ((⟨1, 0, s, t⟩ : WeierstrassCurve.VariableChange ℤ_[p]) • W).b₆ = W.b₆ := by
  simp [WeierstrassCurve.variableChange_b₆]

private lemma unitChange_r0_b₈ (s t : ℤ_[p]) (W : WeierstrassCurve ℤ_[p]) :
    ((⟨1, 0, s, t⟩ : WeierstrassCurve.VariableChange ℤ_[p]) • W).b₈ = W.b₈ := by
  simp [WeierstrassCurve.variableChange_b₈]

/-! ### Discriminant order bound for `HasStarOrders` -/

private lemma starOrders_pow_dvd_Δ {W : WeierstrassCurve ℤ_[p]} {n : ℕ} (hn : 1 ≤ n)
    (h : HasStarOrders W n) : (p : ℤ_[p]) ^ (n + 6) ∣ W.Δ := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, -⟩ := h
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [WeierstrassCurve.b₂]
    exact dvd_add (dvd_sq' h₁ (by omega)) (Dvd.dvd.mul_left h₂ _)
  have hb₄ : (p : ℤ_[p]) ^ ((n + 5) / 2) ∣ W.b₄ := by
    rw [WeierstrassCurve.b₄]
    exact dvd_add (Dvd.dvd.mul_left h₄ _) (dvd_mul' h₁ h₃ (by omega))
  have hb₆ : (p : ℤ_[p]) ^ (n + 3) ∣ W.b₆ := by
    rw [WeierstrassCurve.b₆]
    exact dvd_add (dvd_sq' h₃ (by omega)) (Dvd.dvd.mul_left h₆ _)
  have hb₈ : (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ := by
    rw [WeierstrassCurve.b₈]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact dvd_mul' (dvd_sq' h₁ le_rfl) h₆ (by omega)
    · rw [mul_assoc]; exact Dvd.dvd.mul_left (dvd_mul' h₂ h₆ (by omega)) _
    · exact dvd_mul' (dvd_mul' h₁ h₃ le_rfl) h₄ (by omega)
    · exact dvd_mul' h₂ (dvd_sq' h₃ le_rfl) (by omega)
    · exact dvd_sq' h₄ (by omega)
  rw [WeierstrassCurve.Δ]
  refine dvd_add (dvd_sub (dvd_sub ?_ ?_) ?_) ?_
  · rw [neg_mul]; exact (dvd_mul' (dvd_sq' hb₂ le_rfl) hb₈ (by omega)).neg_right
  · exact Dvd.dvd.mul_left (dvd_cube' hb₄ (by omega)) _
  · exact Dvd.dvd.mul_left (dvd_sq' hb₆ (by omega)) _
  · rw [mul_assoc, mul_assoc]
    exact Dvd.dvd.mul_left (dvd_mul' hb₂ (dvd_mul' hb₄ hb₆ le_rfl) (by omega)) _

/-! ### Step 7: `I_n^*` loop -/

private lemma starOrders_step_odd {W : WeierstrassCurve ℤ_[p]} {n : ℕ}
    (hodd : Odd n) (hstar : HasStarOrders W n)
    (hnot : ¬ SatisfiesStarCondition W n) :
    ∃ W' : WeierstrassCurve ℤ_[p], IsEquiv W W' ∧ W'.Δ = W.Δ ∧ HasStarOrders W' (n + 1) := by
  obtain ⟨k, rfl⟩ := hodd
  simp only [SatisfiesStarCondition, show Odd (2 * k + 1) from ⟨k, rfl⟩, ite_true, not_not] at hnot
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h₂_not⟩ := hstar
  have h₃' : (p : ℤ_[p]) ^ (k + 2) ∣ W.a₃ := by
    convert h₃ using 2; omega
  have h₄' : (p : ℤ_[p]) ^ (k + 3) ∣ W.a₄ := by
    convert h₄ using 2; omega
  have h₆' : (p : ℤ_[p]) ^ (2 * k + 4) ∣ W.a₆ := by
    convert h₆ using 2
  obtain ⟨α₃, hα₃⟩ := h₃'
  obtain ⟨α₆, hα₆⟩ := h₆'
  have hquad : (p : ℤ_[p]) ∣ α₃ ^ 2 + 4 * α₆ := by
    apply dvd_pow_cancel (k := 2 * k + 4)
    have hb₆ : W.b₆ = (p : ℤ_[p]) ^ (2 * k + 4) * (α₃ ^ 2 + 4 * α₆) := by
      rw [WeierstrassCurve.b₆, hα₃, hα₆]; ring
    rw [← hb₆]
    convert hnot using 2
  have hquad_z : (PadicInt.toZMod α₃) ^ 2 + 4 * PadicInt.toZMod α₆ = 0 := by
    have := (dvd_iff_toZMod_eq_zero _).1 hquad
    simpa [map_add, map_mul, map_pow, map_ofNat] using this
  obtain ⟨τ₀, hτ₁, hτ₂⟩ := quad_root (PadicInt.toZMod α₃) (PadicInt.toZMod α₆) hquad_z
  set τ : ℤ_[p] := liftZMod τ₀
  set t : ℤ_[p] := (p : ℤ_[p]) ^ (k + 2) * τ
  set C : WeierstrassCurve.VariableChange ℤ_[p] := ⟨1, 0, 0, t⟩
  refine ⟨C • W, isEquiv_of_intChange C W, unitChange_Δ 0 0 t W, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [C, WeierstrassCurve.variableChange_a₁] using h₁
  · simpa [C, WeierstrassCurve.variableChange_a₂] using h₂
  · have hdiv : (p : ℤ_[p]) ∣ α₃ + 2 * τ := by
      rw [dvd_iff_toZMod_eq_zero]
      simpa [map_add, map_mul, map_ofNat, τ, toZMod_liftZMod] using hτ₁
    have ha₃ : (C • W).a₃ = (p : ℤ_[p]) ^ (k + 2) * (α₃ + 2 * τ) := by
      simp only [C, WeierstrassCurve.variableChange_a₃, inv_one, Units.val_one, one_pow,
        one_mul, zero_mul, add_zero, hα₃, t]
      ring
    rw [ha₃]
    convert dvd_mul_pow_of_dvd hdiv using 2; omega
  · have ha₄ : (C • W).a₄ = W.a₄ - t * W.a₁ := by
      simp [C, WeierstrassCurve.variableChange_a₄]
    rw [ha₄]
    have ht₁ : (p : ℤ_[p]) ^ (k + 3) ∣ t * W.a₁ := by
      rw [show t * W.a₁ = (p : ℤ_[p]) ^ (k + 2) * (τ * W.a₁) by simp [t]; ring]
      exact dvd_mul_pow_of_dvd (Dvd.dvd.mul_left (by simpa using h₁) τ)
    convert dvd_sub h₄' ht₁ using 2; omega
  · have hdiv : (p : ℤ_[p]) ∣ α₆ - τ * α₃ - τ ^ 2 := by
      rw [dvd_iff_toZMod_eq_zero]
      simpa [map_sub, map_mul, map_pow, τ, toZMod_liftZMod] using hτ₂
    have ha₆ : (C • W).a₆ = (p : ℤ_[p]) ^ (2 * k + 4) * (α₆ - τ * α₃ - τ ^ 2) := by
      simp only [C, WeierstrassCurve.variableChange_a₆, inv_one, Units.val_one, one_pow,
        one_mul, zero_mul, add_zero, zero_pow (by norm_num : 3 ≠ 0), sub_zero, hα₃, hα₆, t]
      ring
    rw [ha₆]
    convert dvd_mul_pow_of_dvd hdiv using 2
  · simpa [C, WeierstrassCurve.variableChange_a₂] using h₂_not

private lemma starOrders_step_even {W : WeierstrassCurve ℤ_[p]} {n : ℕ}
    (hn : 1 ≤ n) (heven : ¬ Odd n) (hstar : HasStarOrders W n)
    (hnot : ¬ SatisfiesStarCondition W n) :
    ∃ W' : WeierstrassCurve ℤ_[p], IsEquiv W W' ∧ W'.Δ = W.Δ ∧ HasStarOrders W' (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.1 heven
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hev' : ¬ Odd (k + 1 + (k + 1)) := by
    rw [Nat.not_odd_iff_even]; exact ⟨k + 1, rfl⟩
  simp only [SatisfiesStarCondition, hev', ite_false, not_not] at hnot
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h₂_not⟩ := hstar
  have h₂' : (p : ℤ_[p]) ∣ W.a₂ := by simpa using h₂
  have h₃' : (p : ℤ_[p]) ^ (k + 3) ∣ W.a₃ := by
    convert h₃ using 2; omega
  have h₄' : (p : ℤ_[p]) ^ (k + 3) ∣ W.a₄ := by
    convert h₄ using 2; omega
  have h₆' : (p : ℤ_[p]) ^ (2 * k + 5) ∣ W.a₆ := by
    convert h₆ using 2; omega
  obtain ⟨α₂, hα₂⟩ := h₂'
  obtain ⟨α₄, hα₄⟩ := h₄'
  obtain ⟨α₆, hα₆⟩ := h₆'
  have hα₂_nz : PadicInt.toZMod α₂ ≠ 0 := by
    intro h0
    apply h₂_not
    have : (p : ℤ_[p]) ∣ α₂ := (dvd_iff_toZMod_eq_zero _).2 h0
    rw [hα₂, sq]
    exact mul_dvd_mul_left _ this
  have hquad : (p : ℤ_[p]) ∣ α₄ ^ 2 - 4 * α₂ * α₆ := by
    apply dvd_pow_cancel (k := 2 * k + 6)
    have heq : W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ = (p : ℤ_[p]) ^ (2 * k + 6) * (α₄ ^ 2 - 4 * α₂ * α₆) := by
      rw [hα₂, hα₄, hα₆]; ring
    rw [← heq]
    convert hnot using 2; omega
  have hquad_z : (PadicInt.toZMod α₄) ^ 2 - 4 * PadicInt.toZMod α₂ * PadicInt.toZMod α₆ = 0 := by
    have := (dvd_iff_toZMod_eq_zero _).1 hquad
    simpa [map_sub, map_mul, map_pow, map_ofNat] using this
  obtain ⟨ρ₀, hρ₁, hρ₂⟩ := quad_root' _ _ _ hα₂_nz hquad_z
  set ρ : ℤ_[p] := liftZMod ρ₀
  set r : ℤ_[p] := (p : ℤ_[p]) ^ (k + 2) * ρ
  set C : WeierstrassCurve.VariableChange ℤ_[p] := ⟨1, r, 0, 0⟩
  have hr2 : (p : ℤ_[p]) ^ 2 ∣ 3 * r := by
    refine Dvd.dvd.mul_left ?_ _
    exact (pow_dvd_pow (p : ℤ_[p]) (by omega : 2 ≤ k + 2)).trans (dvd_mul_right _ _)
  refine ⟨C • W, isEquiv_of_intChange C W, unitChange_Δ r 0 0 W, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [C, WeierstrassCurve.variableChange_a₁] using h₁
  · have ha₂ : (C • W).a₂ = W.a₂ + 3 * r := by
      simp [C, WeierstrassCurve.variableChange_a₂]
    rw [ha₂]
    exact dvd_add h₂ (dvd_mono' hr2 (by omega))
  · have ha₃ : (C • W).a₃ = W.a₃ + r * W.a₁ := by
      simp [C, WeierstrassCurve.variableChange_a₃]
    rw [ha₃]
    have hr₁ : (p : ℤ_[p]) ^ (k + 3) ∣ r * W.a₁ := by
      rw [show r * W.a₁ = (p : ℤ_[p]) ^ (k + 2) * (ρ * W.a₁) by simp [r]; ring]
      exact dvd_mul_pow_of_dvd (Dvd.dvd.mul_left (by simpa using h₁) ρ)
    convert dvd_add h₃' hr₁ using 2; omega
  · have hdiv : (p : ℤ_[p]) ∣ α₄ + 2 * α₂ * ρ := by
      rw [dvd_iff_toZMod_eq_zero]
      simpa [map_add, map_mul, map_ofNat, ρ, toZMod_liftZMod] using hρ₁
    have ha₄ : (C • W).a₄ = (p : ℤ_[p]) ^ (k + 3) * (α₄ + 2 * α₂ * ρ) + 3 * r ^ 2 := by
      simp only [C, WeierstrassCurve.variableChange_a₄, inv_one, Units.val_one, one_pow,
        one_mul, zero_mul, sub_zero, add_zero, mul_zero, hα₂, hα₄, r]
      ring
    rw [ha₄]
    have hterm1 : (p : ℤ_[p]) ^ (k + 4) ∣ (p : ℤ_[p]) ^ (k + 3) * (α₄ + 2 * α₂ * ρ) :=
      dvd_mul_pow_of_dvd hdiv
    have hterm2 : (p : ℤ_[p]) ^ (k + 4) ∣ 3 * r ^ 2 := by
      refine Dvd.dvd.mul_left ?_ _
      rw [show r ^ 2 = (p : ℤ_[p]) ^ (2 * k + 4) * ρ ^ 2 by simp [r]; ring]
      exact (pow_dvd_pow (p : ℤ_[p]) (by omega : k + 4 ≤ 2 * k + 4)).trans (dvd_mul_right _ _)
    convert dvd_add hterm1 hterm2 using 2; omega
  · have hdiv : (p : ℤ_[p]) ∣ α₆ + ρ * α₄ + α₂ * ρ ^ 2 := by
      rw [dvd_iff_toZMod_eq_zero]
      simpa [map_add, map_mul, map_pow, ρ, toZMod_liftZMod] using hρ₂
    have ha₆ : (C • W).a₆ = (p : ℤ_[p]) ^ (2 * k + 5) * (α₆ + ρ * α₄ + α₂ * ρ ^ 2) + r ^ 3 := by
      simp only [C, WeierstrassCurve.variableChange_a₆, inv_one, Units.val_one, one_pow,
        one_mul, zero_mul, sub_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), hα₂, hα₄, hα₆, r]
      ring
    rw [ha₆]
    have hterm1 : (p : ℤ_[p]) ^ (2 * k + 6) ∣ (p : ℤ_[p]) ^ (2 * k + 5) * (α₆ + ρ * α₄ + α₂ * ρ ^ 2) :=
      dvd_mul_pow_of_dvd hdiv
    have hterm2 : (p : ℤ_[p]) ^ (2 * k + 6) ∣ r ^ 3 := by
      rw [show r ^ 3 = (p : ℤ_[p]) ^ (3 * k + 6) * ρ ^ 3 by simp [r]; ring]
      exact (pow_dvd_pow (p : ℤ_[p]) (by omega : 2 * k + 6 ≤ 3 * k + 6)).trans (dvd_mul_right _ _)
    convert dvd_add hterm1 hterm2 using 2; omega
  · have ha₂ : (C • W).a₂ = W.a₂ + 3 * r := by
      simp [C, WeierstrassCurve.variableChange_a₂]
    rw [ha₂]
    intro hdiv
    exact h₂_not ((dvd_add_left hr2).1 hdiv)

private lemma starOrders_loop : ∀ (fuel : ℕ) (n : ℕ) (W : WeierstrassCurve ℤ_[p]),
    1 ≤ n → W.Δ ≠ 0 → HasStarOrders W n → W.Δ.valuation - n ≤ fuel →
    ∃ (W' : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), IsEquiv W W' ∧ IsTateForm W' κ
  | 0, n, W, hn, hΔ, hstar, hfuel => by
    exfalso
    have hdvd := starOrders_pow_dvd_Δ hn hstar
    have hval := (dvd_pow_iff_le_val hΔ (n + 6)).1 hdvd
    omega
  | fuel + 1, n, W, hn, hΔ, hstar, hfuel => by
    by_cases hsat : SatisfiesStarCondition W n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact ⟨W, .typeIStar (m + 1), isEquiv_refl W, hstar, hsat⟩
    · have hstep : ∃ W' : WeierstrassCurve ℤ_[p],
          IsEquiv W W' ∧ W'.Δ = W.Δ ∧ HasStarOrders W' (n + 1) := by
        by_cases hodd : Odd n
        · exact starOrders_step_odd hodd hstar hsat
        · exact starOrders_step_even hn hodd hstar hsat
      obtain ⟨W', heq, hΔeq, hstar'⟩ := hstep
      have hΔ' : W'.Δ ≠ 0 := by rw [hΔeq]; exact hΔ
      have hdvd' := starOrders_pow_dvd_Δ (by omega) hstar'
      have hval' := (dvd_pow_iff_le_val hΔ' (n + 1 + 6)).1 hdvd'
      obtain ⟨W'', κ, heq', htate⟩ :=
        starOrders_loop fuel (n + 1) W' (by omega) hΔ' hstar' (by rw [hΔeq] at hval' ⊢; omega)
      exact ⟨W'', κ, isEquiv_trans heq heq', htate⟩

/-! ### Step 6, 8–11 and main strong induction -/

private lemma step6_prepare {W : WeierstrassCurve ℤ_[p]}
    (hcusp : HasCuspAtOrigin W) (ha₆ : (p : ℤ_[p]) ^ 2 ∣ W.a₆)
    (hb₈ : (p : ℤ_[p]) ^ 3 ∣ W.b₈) (hb₆ : (p : ℤ_[p]) ^ 3 ∣ W.b₆) :
    ∃ W' : WeierstrassCurve ℤ_[p], IsEquiv W W' ∧ W'.Δ = W.Δ ∧
      HasCoefficientOrders W' 1 1 2 2 3 := by
  obtain ⟨ha₃, ha₄, -, hb₂⟩ := hcusp
  -- First shift s so p ∣ a₁ and p ∣ a₂.
  have hq₁ : (PadicInt.toZMod W.a₁) ^ 2 + 4 * PadicInt.toZMod W.a₂ = 0 := by
    have := (dvd_iff_toZMod_eq_zero _).1 hb₂
    simpa [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat] using this
  obtain ⟨s₀, hs₁, hs₂⟩ := quad_root _ _ hq₁
  set s : ℤ_[p] := liftZMod s₀
  set C₁ : WeierstrassCurve.VariableChange ℤ_[p] := ⟨1, 0, s, 0⟩
  set W₁ := C₁ • W
  have h1_a₁ : (p : ℤ_[p]) ∣ W₁.a₁ := by
    rw [dvd_iff_toZMod_eq_zero]
    simpa [W₁, C₁, WeierstrassCurve.variableChange_a₁, map_add, map_mul, map_ofNat, s,
      toZMod_liftZMod] using hs₁
  have h1_a₂ : (p : ℤ_[p]) ∣ W₁.a₂ := by
    rw [dvd_iff_toZMod_eq_zero]
    simpa [W₁, C₁, WeierstrassCurve.variableChange_a₂, map_sub, map_mul, map_pow, s,
      toZMod_liftZMod] using hs₂
  have h1_a₃ : (p : ℤ_[p]) ∣ W₁.a₃ := by
    simpa [W₁, C₁, WeierstrassCurve.variableChange_a₃] using ha₃
  have h1_a₄ : (p : ℤ_[p]) ∣ W₁.a₄ := by
    have : W₁.a₄ = W.a₄ - s * W.a₃ := by simp [W₁, C₁, WeierstrassCurve.variableChange_a₄]
    rw [this]; exact dvd_sub ha₄ (Dvd.dvd.mul_left ha₃ s)
  have h1_a₆ : (p : ℤ_[p]) ^ 2 ∣ W₁.a₆ := by
    simpa [W₁, C₁, WeierstrassCurve.variableChange_a₆] using ha₆
  have h1_b₆ : (p : ℤ_[p]) ^ 3 ∣ W₁.b₆ := by
    rwa [show W₁.b₆ = W.b₆ from unitChange_r0_b₆ s 0 W]
  have h1_b₈ : (p : ℤ_[p]) ^ 3 ∣ W₁.b₈ := by
    rwa [show W₁.b₈ = W.b₈ from unitChange_r0_b₈ s 0 W]
  -- Next shift t = p * τ so p² ∣ a₃ and p³ ∣ a₆; then p³ ∣ b₈ forces p² ∣ a₄.
  obtain ⟨α₃, hα₃⟩ := h1_a₃
  obtain ⟨α₆, hα₆⟩ := h1_a₆
  have hq₂ : (p : ℤ_[p]) ∣ α₃ ^ 2 + 4 * α₆ := by
    apply dvd_pow_cancel (k := 2)
    have : W₁.b₆ = (p : ℤ_[p]) ^ 2 * (α₃ ^ 2 + 4 * α₆) := by
      rw [WeierstrassCurve.b₆, hα₃, hα₆]; ring
    rwa [← this]
  have hq₂_z : (PadicInt.toZMod α₃) ^ 2 + 4 * PadicInt.toZMod α₆ = 0 := by
    have := (dvd_iff_toZMod_eq_zero _).1 hq₂
    simpa [map_add, map_mul, map_pow, map_ofNat] using this
  obtain ⟨τ₀, hτ₁, hτ₂⟩ := quad_root _ _ hq₂_z
  set τ : ℤ_[p] := liftZMod τ₀
  set t : ℤ_[p] := (p : ℤ_[p]) * τ
  set C₂ : WeierstrassCurve.VariableChange ℤ_[p] := ⟨1, 0, 0, t⟩
  set W₂ := C₂ • W₁
  have h2_a₁ : (p : ℤ_[p]) ^ 1 ∣ W₂.a₁ := by
    simpa [W₂, C₂, WeierstrassCurve.variableChange_a₁] using h1_a₁
  have h2_a₂ : (p : ℤ_[p]) ^ 1 ∣ W₂.a₂ := by
    simpa [W₂, C₂, WeierstrassCurve.variableChange_a₂] using h1_a₂
  have h2_a₃ : (p : ℤ_[p]) ^ 2 ∣ W₂.a₃ := by
    have hdiv : (p : ℤ_[p]) ∣ α₃ + 2 * τ := by
      rw [dvd_iff_toZMod_eq_zero]
      simpa [map_add, map_mul, map_ofNat, τ, toZMod_liftZMod] using hτ₁
    have : W₂.a₃ = (p : ℤ_[p]) ^ 1 * (α₃ + 2 * τ) := by
      simp only [W₂, C₂, WeierstrassCurve.variableChange_a₃, inv_one, Units.val_one, one_pow,
        one_mul, zero_mul, add_zero, hα₃, t]; ring
    rw [this]; exact dvd_mul_pow_of_dvd hdiv
  have h2_a₆ : (p : ℤ_[p]) ^ 3 ∣ W₂.a₆ := by
    have hdiv : (p : ℤ_[p]) ∣ α₆ - τ * α₃ - τ ^ 2 := by
      rw [dvd_iff_toZMod_eq_zero]
      simpa [map_sub, map_mul, map_pow, τ, toZMod_liftZMod] using hτ₂
    have : W₂.a₆ = (p : ℤ_[p]) ^ 2 * (α₆ - τ * α₃ - τ ^ 2) := by
      simp only [W₂, C₂, WeierstrassCurve.variableChange_a₆, inv_one, Units.val_one, one_pow,
        one_mul, zero_mul, add_zero, zero_pow (by norm_num : 3 ≠ 0), sub_zero, hα₃, hα₆, t]; ring
    rw [this]; exact dvd_mul_pow_of_dvd hdiv
  have h2_a₄_1 : (p : ℤ_[p]) ^ 1 ∣ W₂.a₄ := by
    have : W₂.a₄ = W₁.a₄ - t * W₁.a₁ := by simp [W₂, C₂, WeierstrassCurve.variableChange_a₄]
    rw [pow_one, this]
    exact dvd_sub h1_a₄ (dvd_mul_of_dvd_right h1_a₁ t)
  have h2_b₈ : (p : ℤ_[p]) ^ 3 ∣ W₂.b₈ := by
    rwa [show W₂.b₈ = W₁.b₈ from unitChange_r0_b₈ 0 t W₁]
  have h2_a₄ : (p : ℤ_[p]) ^ 2 ∣ W₂.a₄ := by
    apply dvd_of_dvd_sq_odd (n := 2)
    have heq : W₂.a₄ ^ 2 = W₂.a₁ ^ 2 * W₂.a₆ + 4 * W₂.a₂ * W₂.a₆ - W₂.a₁ * W₂.a₃ * W₂.a₄ +
        W₂.a₂ * W₂.a₃ ^ 2 - W₂.b₈ := by
      rw [WeierstrassCurve.b₈]; ring
    rw [show 2 * 2 - 1 = 3 by norm_num, heq]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) h2_b₈
    · exact dvd_mul' (dvd_sq' h2_a₁ le_rfl) h2_a₆ (by omega)
    · rw [mul_assoc]; exact Dvd.dvd.mul_left (dvd_mul' h2_a₂ h2_a₆ (by omega)) _
    · exact dvd_mul' (dvd_mul' h2_a₁ h2_a₃ le_rfl) h2_a₄_1 (by omega)
    · exact dvd_mul' h2_a₂ (dvd_sq' h2_a₃ le_rfl) (by omega)
  refine ⟨W₂, isEquiv_trans (isEquiv_of_intChange C₁ W) (isEquiv_of_intChange C₂ W₁), ?_,
    h2_a₁, h2_a₂, h2_a₃, h2_a₄, h2_a₆⟩
  rw [show W₂.Δ = W₁.Δ from unitChange_Δ 0 0 t W₁, show W₁.Δ = W.Δ from unitChange_Δ 0 s 0 W]

private lemma step7_branch {W : WeierstrassCurve ℤ_[p]}
    (hord : HasCoefficientOrders W 1 1 2 2 3) (hcd : (p : ℤ_[p]) ^ 7 ∣ cubicDisc W) :
    ∃ W' : WeierstrassCurve ℤ_[p], IsEquiv W W' ∧ W'.Δ = W.Δ ∧
      HasCoefficientOrders W' 1 1 2 3 4 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hord
  obtain ⟨α₂, hα₂⟩ : (p : ℤ_[p]) ∣ W.a₂ := by simpa using h₂
  obtain ⟨α₄, hα₄⟩ := h₄
  obtain ⟨α₆, hα₆⟩ := h₆
  have hcd' : (p : ℤ_[p]) ∣
      α₂ ^ 2 * α₄ ^ 2 - 4 * α₄ ^ 3 - 4 * α₂ ^ 3 * α₆ + 18 * α₂ * α₄ * α₆ - 27 * α₆ ^ 2 := by
    apply dvd_pow_cancel (k := 6)
    have : cubicDisc W = (p : ℤ_[p]) ^ 6 *
        (α₂ ^ 2 * α₄ ^ 2 - 4 * α₄ ^ 3 - 4 * α₂ ^ 3 * α₆ + 18 * α₂ * α₄ * α₆ - 27 * α₆ ^ 2) := by
      rw [cubicDisc, hα₂, hα₄, hα₆]; ring
    rwa [← this]
  have hcd_z : (PadicInt.toZMod α₂) ^ 2 * (PadicInt.toZMod α₄) ^ 2 - 4 * (PadicInt.toZMod α₄) ^ 3 -
      4 * (PadicInt.toZMod α₂) ^ 3 * PadicInt.toZMod α₆ +
      18 * PadicInt.toZMod α₂ * PadicInt.toZMod α₄ * PadicInt.toZMod α₆ -
      27 * (PadicInt.toZMod α₆) ^ 2 = 0 := by
    have := (dvd_iff_toZMod_eq_zero _).1 hcd'
    simpa [map_sub, map_add, map_mul, map_pow, map_ofNat] using this
  obtain ⟨x₀, hx₁, hx₂⟩ := cubic_root _ _ _ hcd_z
  set x : ℤ_[p] := liftZMod x₀
  set r : ℤ_[p] := (p : ℤ_[p]) * x
  set C : WeierstrassCurve.VariableChange ℤ_[p] := ⟨1, r, 0, 0⟩
  refine ⟨C • W, isEquiv_of_intChange C W, unitChange_Δ r 0 0 W, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [C, WeierstrassCurve.variableChange_a₁] using h₁
  · have : (C • W).a₂ = W.a₂ + 3 * r := by simp [C, WeierstrassCurve.variableChange_a₂]
    rw [this, pow_one]
    exact dvd_add (by simpa using h₂) (Dvd.dvd.mul_left (dvd_mul_right _ _) _)
  · have : (C • W).a₃ = W.a₃ + r * W.a₁ := by simp [C, WeierstrassCurve.variableChange_a₃]
    rw [this]
    refine dvd_add h₃ ?_
    rw [show r * W.a₁ = (p : ℤ_[p]) ^ 1 * (x * W.a₁) by simp [r]; ring]
    exact dvd_mul_pow_of_dvd (Dvd.dvd.mul_left (by simpa using h₁) x)
  · have hdiv : (p : ℤ_[p]) ∣ α₄ + 2 * x * α₂ + 3 * x ^ 2 := by
      rw [dvd_iff_toZMod_eq_zero]
      simpa [map_add, map_mul, map_pow, map_ofNat, x, toZMod_liftZMod] using hx₂
    have : (C • W).a₄ = (p : ℤ_[p]) ^ 2 * (α₄ + 2 * x * α₂ + 3 * x ^ 2) := by
      simp only [C, WeierstrassCurve.variableChange_a₄, inv_one, Units.val_one, one_pow,
        one_mul, zero_mul, sub_zero, add_zero, mul_zero, hα₂, hα₄, r]; ring
    rw [this]; exact dvd_mul_pow_of_dvd hdiv
  · have hdiv : (p : ℤ_[p]) ∣ α₆ + x * α₄ + x ^ 2 * α₂ + x ^ 3 := by
      rw [dvd_iff_toZMod_eq_zero]
      simpa [map_add, map_mul, map_pow, x, toZMod_liftZMod] using hx₁
    have : (C • W).a₆ = (p : ℤ_[p]) ^ 3 * (α₆ + x * α₄ + x ^ 2 * α₂ + x ^ 3) := by
      simp only [C, WeierstrassCurve.variableChange_a₆, inv_one, Units.val_one, one_pow,
        one_mul, zero_mul, sub_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), hα₂, hα₄, hα₆, r]
      ring
    rw [this]; exact dvd_mul_pow_of_dvd hdiv

private lemma step8_shift {W : WeierstrassCurve ℤ_[p]}
    (hord : HasCoefficientOrders W 1 2 2 3 4) (hb₆ : (p : ℤ_[p]) ^ 5 ∣ W.b₆) :
    ∃ W' : WeierstrassCurve ℤ_[p], IsEquiv W W' ∧ W'.Δ = W.Δ ∧
      HasCoefficientOrders W' 1 2 3 3 5 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hord
  obtain ⟨α₃, hα₃⟩ := h₃
  obtain ⟨α₆, hα₆⟩ := h₆
  have hq : (p : ℤ_[p]) ∣ α₃ ^ 2 + 4 * α₆ := by
    apply dvd_pow_cancel (k := 4)
    have : W.b₆ = (p : ℤ_[p]) ^ 4 * (α₃ ^ 2 + 4 * α₆) := by
      rw [WeierstrassCurve.b₆, hα₃, hα₆]; ring
    rwa [← this]
  have hq_z : (PadicInt.toZMod α₃) ^ 2 + 4 * PadicInt.toZMod α₆ = 0 := by
    have := (dvd_iff_toZMod_eq_zero _).1 hq
    simpa [map_add, map_mul, map_pow, map_ofNat] using this
  obtain ⟨τ₀, hτ₁, hτ₂⟩ := quad_root _ _ hq_z
  set τ : ℤ_[p] := liftZMod τ₀
  set t : ℤ_[p] := (p : ℤ_[p]) ^ 2 * τ
  set C : WeierstrassCurve.VariableChange ℤ_[p] := ⟨1, 0, 0, t⟩
  refine ⟨C • W, isEquiv_of_intChange C W, unitChange_Δ 0 0 t W, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [C, WeierstrassCurve.variableChange_a₁] using h₁
  · simpa [C, WeierstrassCurve.variableChange_a₂] using h₂
  · have hdiv : (p : ℤ_[p]) ∣ α₃ + 2 * τ := by
      rw [dvd_iff_toZMod_eq_zero]
      simpa [map_add, map_mul, map_ofNat, τ, toZMod_liftZMod] using hτ₁
    have : (C • W).a₃ = (p : ℤ_[p]) ^ 2 * (α₃ + 2 * τ) := by
      simp only [C, WeierstrassCurve.variableChange_a₃, inv_one, Units.val_one, one_pow,
        one_mul, zero_mul, add_zero, hα₃, t]; ring
    rw [this]; exact dvd_mul_pow_of_dvd hdiv
  · have : (C • W).a₄ = W.a₄ - t * W.a₁ := by simp [C, WeierstrassCurve.variableChange_a₄]
    rw [this]
    refine dvd_sub h₄ ?_
    rw [show t * W.a₁ = (p : ℤ_[p]) ^ 2 * (τ * W.a₁) by simp [t]; ring]
    exact dvd_mul_pow_of_dvd (Dvd.dvd.mul_left (by simpa using h₁) τ)
  · have hdiv : (p : ℤ_[p]) ∣ α₆ - τ * α₃ - τ ^ 2 := by
      rw [dvd_iff_toZMod_eq_zero]
      simpa [map_sub, map_mul, map_pow, τ, toZMod_liftZMod] using hτ₂
    have : (C • W).a₆ = (p : ℤ_[p]) ^ 4 * (α₆ - τ * α₃ - τ ^ 2) := by
      simp only [C, WeierstrassCurve.variableChange_a₆, inv_one, Units.val_one, one_pow,
        one_mul, zero_mul, add_zero, zero_pow (by norm_num : 3 ≠ 0), sub_zero, hα₃, hα₆, t]; ring
    rw [this]; exact dvd_mul_pow_of_dvd hdiv

private lemma step11_rescale {W : WeierstrassCurve ℤ_[p]} (hΔ : W.Δ ≠ 0)
    (hord : HasCoefficientOrders W 1 2 3 4 6) :
    ∃ W' : WeierstrassCurve ℤ_[p], IsEquiv W W' ∧ W'.Δ ≠ 0 ∧
      W'.Δ.valuation < W.Δ.valuation := by
  obtain ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, ⟨b₃, hb₃⟩, ⟨b₄, hb₄⟩, ⟨b₆, hb₆⟩⟩ := hord
  let W' : WeierstrassCurve ℤ_[p] := ⟨b₁, b₂, b₃, b₄, b₆⟩
  have hpQ : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  let C : WeierstrassCurve.VariableChange ℚ_[p] := ⟨Units.mk0 (p : ℚ_[p]) hpQ, 0, 0, 0⟩
  have hC : C • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p] := by
    have map_eq (x : ℤ_[p]) : algebraMap ℤ_[p] ℚ_[p] x = (x : ℚ_[p]) := rfl
    ext <;> simp only [C, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      Units.val_inv_eq_inv_val, Units.val_mk0, zero_mul, mul_zero, add_zero, sub_zero,
      zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), map_eq, W']
    · rw [hb₁]; push_cast; field_simp
    · rw [hb₂]; push_cast; field_simp
    · rw [hb₃]; push_cast; field_simp
    · rw [hb₄]; push_cast; field_simp
    · rw [hb₆]; push_cast; field_simp
  have hΔeq : (p : ℤ_[p]) ^ 12 * W'.Δ = W.Δ := by
    apply PadicInt.coe_inj.1
    have h1 : (W'.Δ : ℚ_[p]) = (p : ℚ_[p])⁻¹ ^ 12 * (W.Δ : ℚ_[p]) := by
      have := congrArg WeierstrassCurve.Δ hC
      simpa [C, WeierstrassCurve.variableChange_Δ, WeierstrassCurve.map_Δ,
        WeierstrassCurve.baseChange] using this.symm
    push_cast
    rw [h1]
    field_simp
  have hΔ' : W'.Δ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hΔeq; exact hΔ hΔeq.symm
  have hval : W'.Δ.valuation < W.Δ.valuation := by
    rw [← hΔeq, PadicInt.valuation_p_pow_mul 12 W'.Δ hΔ']
    omega
  exact ⟨W', ⟨C, hC⟩, hΔ', hval⟩

private lemma exists_tateForm_of_integral : ∀ (v : ℕ) (W : WeierstrassCurve ℤ_[p]),
    W.Δ ≠ 0 → W.Δ.valuation = v →
    ∃ (W' : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), IsEquiv W W' ∧ IsTateForm W' κ := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro W hΔ hv
    -- Step 1 & 2: Type I_n if good or multiplicative
    have hdvd_v : (p : ℤ_[p]) ^ v ∣ W.Δ := (dvd_pow_iff_le_val hΔ v).2 hv.ge
    have hndvd_v : ¬ (p : ℤ_[p]) ^ (v + 1) ∣ W.Δ := by
      rw [dvd_pow_iff_le_val hΔ (v + 1), hv]; omega
    by_cases hv0 : v = 0
    · exact ⟨W, .typeI 0, isEquiv_refl W, hv0 ▸ hdvd_v, hv0 ▸ hndvd_v, Or.inl rfl⟩
    by_cases hc₄ : (p : ℤ_[p]) ∣ W.c₄
    · -- Move singular point to origin
      have hΔ_p : (p : ℤ_[p]) ∣ W.Δ := by
        simpa [pow_one] using (pow_dvd_pow (p : ℤ_[p]) (by omega : 1 ≤ v)).trans hdvd_v
      have hΔ_z : (W.map PadicInt.toZMod).Δ = 0 := by
        rw [WeierstrassCurve.map_Δ]
        exact (dvd_iff_toZMod_eq_zero _).1 hΔ_p
      obtain ⟨r₀, t₀, hr₁, hr₂, hr₃⟩ := sing_point (W.map PadicInt.toZMod) hΔ_z
      set r : ℤ_[p] := liftZMod r₀
      set t : ℤ_[p] := liftZMod t₀
      set C₀ : WeierstrassCurve.VariableChange ℤ_[p] := ⟨1, r, 0, t⟩
      set W₁ := C₀ • W
      have heq₁ : IsEquiv W W₁ := isEquiv_of_intChange C₀ W
      have hΔ₁_eq : W₁.Δ = W.Δ := unitChange_Δ r 0 t W
      have hΔ₁ : W₁.Δ ≠ 0 := by rw [hΔ₁_eq]; exact hΔ
      have hc₄₁ : (p : ℤ_[p]) ∣ W₁.c₄ := by rwa [show W₁.c₄ = W.c₄ from unitChange_c₄ r 0 t W]
      have h1_a₃ : (p : ℤ_[p]) ∣ W₁.a₃ := by
        rw [dvd_iff_toZMod_eq_zero]
        simpa [W₁, C₀, WeierstrassCurve.variableChange_a₃, WeierstrassCurve.map,
          map_add, map_mul, map_ofNat, r, t, toZMod_liftZMod] using hr₁
      have h1_a₄ : (p : ℤ_[p]) ∣ W₁.a₄ := by
        rw [dvd_iff_toZMod_eq_zero]
        simpa [W₁, C₀, WeierstrassCurve.variableChange_a₄, WeierstrassCurve.map,
          map_add, map_sub, map_mul, map_pow, map_ofNat, r, t, toZMod_liftZMod] using hr₂
      have h1_a₆ : (p : ℤ_[p]) ∣ W₁.a₆ := by
        rw [dvd_iff_toZMod_eq_zero]
        simpa [W₁, C₀, WeierstrassCurve.variableChange_a₆, WeierstrassCurve.map,
          map_add, map_sub, map_mul, map_pow, r, t, toZMod_liftZMod] using hr₃
      have h1_b₄ : (p : ℤ_[p]) ∣ W₁.b₄ := by
        rw [WeierstrassCurve.b₄]
        exact dvd_add (Dvd.dvd.mul_left h1_a₄ _) (Dvd.dvd.mul_left h1_a₃ _)
      have h1_b₂ : (p : ℤ_[p]) ∣ W₁.b₂ := by
        rw [dvd_iff_toZMod_eq_zero]
        have hsq : (PadicInt.toZMod W₁.b₂) ^ 2 = 0 := by
          have : (p : ℤ_[p]) ∣ W₁.b₂ ^ 2 := by
            rw [show W₁.b₂ ^ 2 = W₁.c₄ + 24 * W₁.b₄ by rw [WeierstrassCurve.c₄]; ring]
            exact dvd_add hc₄₁ (Dvd.dvd.mul_left h1_b₄ _)
          simpa [map_pow] using (dvd_iff_toZMod_eq_zero _).1 this
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
      have hcusp : HasCuspAtOrigin W₁ := ⟨h1_a₃, h1_a₄, h1_a₆, h1_b₂⟩
      -- Step 3: Type II
      by_cases ha₆₂ : (p : ℤ_[p]) ^ 2 ∣ W₁.a₆
      · -- Step 4: Type III
        by_cases hb₈₃ : (p : ℤ_[p]) ^ 3 ∣ W₁.b₈
        · -- Step 5: Type IV
          by_cases hb₆₃ : (p : ℤ_[p]) ^ 3 ∣ W₁.b₆
          · -- Step 6: Prepare I_0^*
            obtain ⟨W₂, heq₂, hΔ₂_eq, hord₂⟩ := step6_prepare hcusp ha₆₂ hb₈₃ hb₆₃
            have heq12 := isEquiv_trans heq₁ heq₂
            have hΔ₂ : W₂.Δ ≠ 0 := by rw [hΔ₂_eq]; exact hΔ₁
            by_cases hcd : (p : ℤ_[p]) ^ 7 ∣ cubicDisc W₂
            · -- Step 7: Branch to I_n^* or IV^*
              obtain ⟨W₃, heq₃, hΔ₃_eq, hord₃⟩ := step7_branch hord₂ hcd
              have heq13 := isEquiv_trans heq12 heq₃
              have hΔ₃ : W₃.Δ ≠ 0 := by rw [hΔ₃_eq]; exact hΔ₂
              by_cases ha₂₂ : (p : ℤ_[p]) ^ 2 ∣ W₃.a₂
              · -- Step 8: Type IV^*
                have hord₃' : HasCoefficientOrders W₃ 1 2 2 3 4 :=
                  ⟨hord₃.1, ha₂₂, hord₃.2.2.1, hord₃.2.2.2.1, hord₃.2.2.2.2⟩
                by_cases hb₆₅ : (p : ℤ_[p]) ^ 5 ∣ W₃.b₆
                · obtain ⟨W₄, heq₄, hΔ₄_eq, hord₄⟩ := step8_shift hord₃' hb₆₅
                  have heq14 := isEquiv_trans heq13 heq₄
                  have hΔ₄ : W₄.Δ ≠ 0 := by rw [hΔ₄_eq]; exact hΔ₃
                  -- Step 9: Type III^*
                  by_cases ha₄₄ : (p : ℤ_[p]) ^ 4 ∣ W₄.a₄
                  · have hord₄' : HasCoefficientOrders W₄ 1 2 3 4 5 :=
                      ⟨hord₄.1, hord₄.2.1, hord₄.2.2.1, ha₄₄, hord₄.2.2.2.2⟩
                    -- Step 10: Type II^*
                    by_cases ha₆₆ : (p : ℤ_[p]) ^ 6 ∣ W₄.a₆
                    · -- Step 11: Rescale and recurse
                      have hord₄'' : HasCoefficientOrders W₄ 1 2 3 4 6 :=
                        ⟨hord₄'.1, hord₄'.2.1, hord₄'.2.2.1, hord₄'.2.2.2.1, ha₆₆⟩
                      obtain ⟨W₅, heq₅, hΔ₅, hval₅⟩ := step11_rescale hΔ₄ hord₄''
                      have hlt : W₅.Δ.valuation < v := by
                        rw [← hv, ← hΔ₁_eq, ← hΔ₂_eq, ← hΔ₃_eq, ← hΔ₄_eq]; exact hval₅
                      obtain ⟨Wf, κ, heqf, htate⟩ := ih W₅.Δ.valuation hlt W₅ hΔ₅ rfl
                      exact ⟨Wf, κ, isEquiv_trans (isEquiv_trans heq14 heq₅) heqf, htate⟩
                    · exact ⟨W₄, .typeIIStar, heq14, hord₄', ha₆₆⟩
                  · exact ⟨W₄, .typeIIIStar, heq14, hord₄, ha₄₄⟩
                · exact ⟨W₃, .typeIVStar, heq13, hord₃', hb₆₅⟩
              · -- Enter I_n^* loop at n = 1
                have hstar1 : HasStarOrders W₃ 1 := ⟨hord₃, ha₂₂⟩
                obtain ⟨Wf, κ, heqf, htate⟩ :=
                  starOrders_loop (W₃.Δ.valuation - 1) 1 W₃ le_rfl hΔ₃ hstar1 le_rfl
                exact ⟨Wf, κ, isEquiv_trans heq13 heqf, htate⟩
            · exact ⟨W₂, .typeIStar 0, heq12, hord₂, hcd⟩
          · exact ⟨W₁, .typeIV, heq₁, hcusp, ha₆₂, hb₈₃, hb₆₃⟩
        · exact ⟨W₁, .typeIII, heq₁, hcusp, ha₆₂, hb₈₃⟩
      · exact ⟨W₁, .typeII, heq₁, hcusp, ha₆₂⟩
    · exact ⟨W, .typeI v, isEquiv_refl W, hdvd_v, hndvd_v, Or.inr hc₄⟩

/-- Every elliptic curve over `ℚ_[p]` has an integral `ℤ_[p]`-model in Tate form. -/
theorem exists_tateForm (E : WeierstrassCurve ℚ_[p]) (hΔ : E.Δ ≠ 0) :
    ∃ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), IsModelOf W E ∧ IsTateForm W κ := by
  obtain ⟨C₀, hInt⟩ := WeierstrassCurve.exists_isIntegral ℤ_[p] E
  let W₀ : WeierstrassCurve ℤ_[p] := @WeierstrassCurve.integralModel ℤ_[p] _ ℚ_[p] _ _ (C₀ • E) hInt
  have hW₀ : C₀ • E = W₀.baseChange ℚ_[p] :=
    (@WeierstrassCurve.baseChange_integralModel_eq ℤ_[p] _ ℚ_[p] _ _ (C₀ • E) hInt).symm
  have hΔ₀ : W₀.Δ ≠ 0 := by
    intro h0
    have h1 : (C₀ • E).Δ = 0 := by
      rw [hW₀, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, h0, map_zero]
    rw [WeierstrassCurve.variableChange_Δ] at h1
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ h1
  obtain ⟨W, κ, ⟨C₁, hC₁⟩, htate⟩ := exists_tateForm_of_integral W₀.Δ.valuation W₀ hΔ₀ rfl
  exact ⟨W, κ, ⟨C₁ * C₀, by rw [mul_smul, hW₀, hC₁]⟩, htate⟩

end PadicHelpers

end TateAux

/-- Tate's algorithm terminates over `ℚ_[p]` for every prime `p` (including `p = 2, 3`),
so `oggValues E` is nonempty for every elliptic curve `E` over `ℚ_[p]`. -/
theorem oggValues_nonempty {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve ℚ_[p])
    (hΔ : E.Δ ≠ 0) :
    (SzpiroConjecture.Corollaries.ConductorCount.oggValues E).Nonempty := by
  obtain ⟨W, κ, hmodel, htate⟩ := TateAux.exists_tateForm E hΔ
  have hWΔ : W.Δ ≠ 0 := by
    obtain ⟨C, hC⟩ := hmodel
    intro h0
    have h1 : (C • E).Δ = 0 := by
      rw [hC, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, h0, map_zero]
    rw [WeierstrassCurve.variableChange_Δ] at h1
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ h1
  have hle : κ.componentCount ≤ W.Δ.valuation + 1 := by
    cases κ with
    | typeI n =>
      rcases n with _ | n
      · simp [KodairaSymbol.componentCount]
      · have hdvd : (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ := htate.1
        have hv : n + 1 ≤ W.Δ.valuation := by
          rwa [← PadicInt.mem_span_pow_iff_le_valuation W.Δ hWΔ, Ideal.mem_span_singleton]
        simp only [KodairaSymbol.componentCount]
        omega
    | _ =>
      have hdvd := tate_pow_dvd_Δ_of_isTateForm htate (by intro n h; cases h)
      have hv := (PadicInt.mem_span_pow_iff_le_valuation W.Δ hWΔ _).1
        (Ideal.mem_span_singleton.2 hdvd)
      omega
  exact ⟨W.Δ.valuation + 1 - κ.componentCount, W, κ, hmodel, htate, Nat.sub_add_cancel hle⟩

section LocalMinB

open WeierstrassCurve

lemma tlm_scale {K : Type*} [Field K] (W : WeierstrassCurve K) (v : Kˣ) :
    (⟨v, 0, 0, 0⟩ : VariableChange K) • W =
      ⟨(v : K)⁻¹ * W.a₁, (v : K)⁻¹ ^ 2 * W.a₂, (v : K)⁻¹ ^ 3 * W.a₃, (v : K)⁻¹ ^ 4 * W.a₄,
        (v : K)⁻¹ ^ 6 * W.a₆⟩ := by
  rw [variableChange_def]; ext <;> simp

lemma tlm_baseChange_int {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ) :
    (W.baseChange ℤ_[p]).baseChange ℚ_[p] = W.baseChange ℚ_[p] := by
  simp only [baseChange, map_map]
  congr 1

/-- Transfer of a congruence modulo `p ^ 6` to divisibility in `ℤ`. -/
lemma tlm_int_dvd {p : ℕ} [Fact p.Prime] {x : ℤ} {y : ℤ_[p]} {i : ℕ} (hi : i ≤ 6)
    (hφ : PadicInt.toZModPow 6 (x : ℤ_[p]) = PadicInt.toZModPow 6 y)
    (hy : (p : ℤ_[p]) ^ i ∣ y) : (p : ℤ) ^ i ∣ x := by
  have hmem : (x : ℤ_[p]) - y ∈ RingHom.ker (PadicInt.toZModPow (p := p) 6) := by
    rw [RingHom.mem_ker, map_sub, hφ, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
  have h6 : (p : ℤ_[p]) ^ i ∣ (x : ℤ_[p]) - y := (pow_dvd_pow _ hi).trans hmem
  have : (p : ℤ_[p]) ^ i ∣ (x : ℤ_[p]) := by simpa using dvd_add h6 hy
  exact_mod_cast (PadicInt.pow_p_dvd_int_iff i x).1 this

/-- Local minimality at `p` of a globally minimal integral model: any `ℚ_[p]`-change of
variables landing on a `ℤ_[p]`-integral curve has `‖u‖ ≥ 1`. -/
lemma tate_one_le_norm_u {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    {p : ℕ} [Fact p.Prime] (C : WeierstrassCurve.VariableChange ℚ_[p])
    (W' : WeierstrassCurve ℤ_[p])
    (hC : C • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p]) :
    1 ≤ ‖((C.u : ℚ_[p]ˣ) : ℚ_[p])‖ := by
  by_contra hlt
  push Not at hlt
  set uZ : ℤ_[p] := ⟨(C.u : ℚ_[p]), hlt.le⟩ with huZ
  have hpu : (p : ℤ_[p]) ∣ uZ := (PadicInt.norm_lt_one_iff_dvd uZ).1 hlt
  -- the curve `C • W` rescaled by `u`
  set W₁' : WeierstrassCurve ℤ_[p] :=
    ⟨uZ * W'.a₁, uZ ^ 2 * W'.a₂, uZ ^ 3 * W'.a₃, uZ ^ 4 * W'.a₄, uZ ^ 6 * W'.a₆⟩ with hW₁'
  set CK : VariableChange ℚ_[p] := ⟨C.u⁻¹, 0, 0, 0⟩ * C with hCK
  have h1 : CK • W.baseChange ℚ_[p] = W₁'.baseChange ℚ_[p] := by
    rw [hCK, mul_smul, hC, tlm_scale]
    ext <;> simp [hW₁', baseChange, PadicInt.algebraMap_apply]
    all_goals simp [huZ]
  have : IsIntegral ℤ_[p] (W.baseChange ℚ_[p]) := ⟨⟨W.baseChange ℤ_[p], (tlm_baseChange_int W).symm⟩⟩
  have : IsIntegral ℤ_[p] (W₁'.baseChange ℚ_[p]) := ⟨⟨W₁', rfl⟩⟩
  obtain ⟨CR, hCR⟩ := variableChange_integral_of_u_integral (R := ℤ_[p]) h1 (u := 1)
    (by simp [hCK, VariableChange.mul_def])
  have hCRu : CR.u = 1 := by
    have := congrArg (fun C : VariableChange ℚ_[p] => (C.u : ℚ_[p])) hCR
    simp only [VariableChange.baseChange, VariableChange.map_u, Units.coe_map, hCK,
      VariableChange.mul_def, Units.val_mul, MonoidHom.coe_ofClass] at this
    rw [PadicInt.algebraMap_apply, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (by simp)] at this
    ext; exact_mod_cast this
  have hW₁ : CR • W.baseChange ℤ_[p] = W₁' := by
    apply map_injective (f := algebraMap ℤ_[p] ℚ_[p]) (FaithfulSMul.algebraMap_injective _ _)
    change (CR • W.baseChange ℤ_[p]).baseChange ℚ_[p] = W₁'.baseChange ℚ_[p]
    rw [← h1, ← hCR, baseChange, ← map_variableChange, ← tlm_baseChange_int W]
    rfl
  -- approximate `r, s, t` by integers modulo `p ^ 6`
  set φ : ℤ_[p] →+* ZMod (p ^ 6) := PadicInt.toZModPow 6 with hφ
  set C₀ : VariableChange ℤ :=
    ⟨1, ((φ CR.r).val : ℤ), ((φ CR.s).val : ℤ), ((φ CR.t).val : ℤ)⟩ with hC₀
  set W₀ : WeierstrassCurve ℤ := C₀ • W with hW₀
  have hmap : (W₀.baseChange ℤ_[p]).map φ = W₁'.map φ := by
    rw [← hW₁, ← map_variableChange, hW₀, baseChange, map_map, ← map_variableChange,
      baseChange, map_map]
    congr 1
    ext
    · simp [hC₀, hCRu]
    · simp [hC₀]
    · simp [hC₀]
    · simp [hC₀]
  have e₁ := congrArg WeierstrassCurve.a₁ hmap
  have e₂ := congrArg WeierstrassCurve.a₂ hmap
  have e₃ := congrArg WeierstrassCurve.a₃ hmap
  have e₄ := congrArg WeierstrassCurve.a₄ hmap
  have e₆ := congrArg WeierstrassCurve.a₆ hmap
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, baseChange, algebraMap_int_eq,
    eq_intCast] at e₁ e₂ e₃ e₄ e₆
  have d₁ : (p : ℤ) ^ 1 ∣ W₀.a₁ := tlm_int_dvd (by norm_num) e₁
    (by rw [hW₁']; exact Dvd.dvd.mul_right (by simpa using hpu) _)
  have d₂ : (p : ℤ) ^ 2 ∣ W₀.a₂ := tlm_int_dvd (by norm_num) e₂
    (by rw [hW₁']; exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hpu _) _)
  have d₃ : (p : ℤ) ^ 3 ∣ W₀.a₃ := tlm_int_dvd (by norm_num) e₃
    (by rw [hW₁']; exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hpu _) _)
  have d₄ : (p : ℤ) ^ 4 ∣ W₀.a₄ := tlm_int_dvd (by norm_num) e₄
    (by rw [hW₁']; exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hpu _) _)
  have d₆ : (p : ℤ) ^ 6 ∣ W₀.a₆ := tlm_int_dvd (by norm_num) e₆
    (by rw [hW₁']; exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hpu _) _)
  -- the smaller global model
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  set W'' : WeierstrassCurve ℤ := ⟨W₀.a₁ / (p : ℤ) ^ 1, W₀.a₂ / (p : ℤ) ^ 2, W₀.a₃ / (p : ℤ) ^ 3,
    W₀.a₄ / (p : ℤ) ^ 4, W₀.a₆ / (p : ℤ) ^ 6⟩ with hW''
  set Cq : VariableChange ℚ := ⟨Units.mk0 (p : ℚ) hp0, 0, 0, 0⟩ * C₀.baseChange ℚ with hCq
  have hq : W''.baseChange ℚ = Cq • W.baseChange ℚ := by
    rw [hCq, mul_smul, VariableChange.baseChange, baseChange, baseChange, map_variableChange,
      ← hW₀, tlm_scale]
    ext <;> simp only [hW'', map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, algebraMap_int_eq,
      eq_intCast, Units.val_mk0]
    · rw [Int.cast_div d₁ (by simpa using hp0)]; push_cast; field_simp
    · rw [Int.cast_div d₂ (by simpa using hp0)]; push_cast; field_simp
    · rw [Int.cast_div d₃ (by simpa using hp0)]; push_cast; field_simp
    · rw [Int.cast_div d₄ (by simpa using hp0)]; push_cast; field_simp
    · rw [Int.cast_div d₆ (by simpa using hp0)]; push_cast; field_simp
  have hΔq := congrArg WeierstrassCurve.Δ hq
  rw [variableChange_Δ, baseChange, baseChange, map_Δ, map_Δ] at hΔq
  have hΔ' : W.Δ = (p : ℤ) ^ 12 * W''.Δ := by
    have : ((W.Δ : ℤ) : ℚ) = (((p : ℤ) ^ 12 * W''.Δ : ℤ) : ℚ) := by
      rw [algebraMap_int_eq, eq_intCast, eq_intCast] at hΔq
      rw [hCq] at hΔq
      simp only [VariableChange.mul_def, VariableChange.baseChange,
        VariableChange.map_u, hC₀, map_one, mul_one, Units.val_inv_eq_inv_val,
        Units.val_mk0] at hΔq
      push_cast
      rw [hΔq]
      field_simp
    exact_mod_cast this
  have hle := hW Cq W'' hq
  have hne : W''.Δ ≠ 0 := by rintro h; rw [h, mul_zero] at hΔ'; exact hΔ hΔ'
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpow : (2 : ℤ) ≤ (p : ℤ) ^ 12 :=
    le_trans hp2 (le_self_pow₀ (by omega) (by norm_num))
  rw [hΔ', abs_mul, abs_of_pos (by positivity)] at hle
  have : 0 < |W''.Δ| := abs_pos.2 hne
  nlinarith

end LocalMinB

section LocalMinCD

open WeierstrassCurve

private lemma tlm_model_dvd {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    {p : ℕ} [Fact p.Prime] {W' : WeierstrassCurve ℤ_[p]}
    (hmod : IsModelOf W' (W.baseChange ℚ_[p])) :
    W'.Δ ≠ 0 ∧
      ((p : ℤ) ∣ W.Δ → (p : ℤ_[p]) ∣ W'.Δ) ∧
      ((p : ℤ) ∣ W.c₄ → (p : ℤ_[p]) ∣ W'.c₄) := by
  obtain ⟨C, hC⟩ := hmod
  have hu : 1 ≤ ‖((C.u : ℚ_[p]ˣ) : ℚ_[p])‖ := tate_one_le_norm_u hΔ hW C W' hC
  have hinv_le : ‖(((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]))‖ ≤ 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv]
    exact inv_le_one_of_one_le₀ hu
  set v : ℤ_[p] := ⟨((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]), hinv_le⟩ with hv
  have hΔeq : W'.Δ = v ^ 12 * (W.Δ : ℤ_[p]) := by
    apply PadicInt.coe_inj.1
    have hq := congrArg WeierstrassCurve.Δ hC
    rw [variableChange_Δ, baseChange, baseChange, map_Δ, map_Δ, PadicInt.algebraMap_apply,
      algebraMap_int_eq, eq_intCast] at hq
    rw [← hq]
    push_cast [hv]
    rfl
  have hc₄eq : W'.c₄ = v ^ 4 * (W.c₄ : ℤ_[p]) := by
    apply PadicInt.coe_inj.1
    have hq := congrArg WeierstrassCurve.c₄ hC
    rw [variableChange_c₄, baseChange, baseChange, map_c₄, map_c₄, PadicInt.algebraMap_apply,
      algebraMap_int_eq, eq_intCast] at hq
    rw [← hq]
    push_cast [hv]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hΔeq]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Int.cast_ne_zero.2 hΔ)
    intro hv0
    have : ((C.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) = 0 := congrArg Subtype.val hv0
    exact Units.ne_zero _ this
  · intro hpΔ
    rw [hΔeq]
    have : (p : ℤ_[p]) ∣ (W.Δ : ℤ_[p]) := by
      simpa using (PadicInt.pow_p_dvd_int_iff (p := p) 1 W.Δ).2 (by simpa using hpΔ)
    exact dvd_mul_of_dvd_right this _
  · intro hpc₄
    rw [hc₄eq]
    have : (p : ℤ_[p]) ∣ (W.c₄ : ℤ_[p]) := by
      simpa using (PadicInt.pow_p_dvd_int_iff (p := p) 1 W.c₄).2 (by simpa using hpc₄)
    exact dvd_mul_of_dvd_right this _

theorem conductorExponent_eq_zero_of_not_dvd {W : WeierstrassCurve ℤ} {p : ℕ} [Fact p.Prime]
    (h : ¬ (p : ℤ) ∣ W.Δ) : conductorExponent (W.baseChange ℚ_[p]) = 0 := by
  have h0 : 0 ∈ oggValues (W.baseChange ℚ_[p]) := by
    refine ⟨W.baseChange ℤ_[p], .typeI 0, ⟨1, by rw [one_smul, tlm_baseChange_int]⟩, ?_, ?_⟩
    · refine ⟨by simp, ?_, Or.inl rfl⟩
      rw [pow_one, baseChange, map_Δ, algebraMap_int_eq, eq_intCast]
      intro hd
      exact h (by simpa using (PadicInt.pow_p_dvd_int_iff (p := p) 1 W.Δ).1 (by simpa using hd))
    · have hnd : ¬ (p : ℤ_[p]) ^ 1 ∣ (W.baseChange ℤ_[p]).Δ := by
        rw [pow_one, baseChange, map_Δ, algebraMap_int_eq, eq_intCast]
        intro hd
        exact h (by simpa using (PadicInt.pow_p_dvd_int_iff (p := p) 1 W.Δ).1 (by simpa using hd))
      have hne : (W.baseChange ℤ_[p]).Δ ≠ 0 := fun hz => hnd (hz ▸ dvd_zero _)
      have hv0 : (W.baseChange ℤ_[p]).Δ.valuation = 0 := by
        have := (tlm_dvd_iff_le_valuation hne 1).not.1 hnd
        omega
      simp [KodairaSymbol.componentCount, hv0]
  exact Nat.sInf_eq_zero.2 (Or.inl h0)

theorem one_le_conductorExponent {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0)
    (hW : IsGloballyMinimal W) {p : ℕ} [Fact p.Prime] (h : (p : ℤ) ∣ W.Δ) :
    1 ≤ conductorExponent (W.baseChange ℚ_[p]) := by
  have hΔq : (W.baseChange ℚ_[p]).Δ ≠ 0 := by
    rw [baseChange, map_Δ, algebraMap_int_eq, eq_intCast]
    exact Int.cast_ne_zero.2 hΔ
  refine le_csInf (oggValues_nonempty _ hΔq) ?_
  rintro f ⟨W', κ, hmod, htate, hogg⟩
  obtain ⟨hW'ne, hW'Δ, -⟩ := tlm_model_dvd hΔ hW hmod
  have hpΔ : (p : ℤ_[p]) ∣ W'.Δ := hW'Δ h
  by_cases hI : ∃ n, κ = .typeI n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨hn, hn1, -⟩ := htate
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      exact hn1 (by simpa using hpΔ)
    have hval : n ≤ W'.Δ.valuation := (tlm_dvd_iff_le_valuation hW'ne n).1 hn
    simp only [KodairaSymbol.componentCount, max_eq_left hn_pos] at hogg
    omega
  · push Not at hI
    have hdvd := tate_pow_dvd_Δ_of_isTateForm htate hI
    have hval := (tlm_dvd_iff_le_valuation hW'ne _).1 hdvd
    omega

theorem two_le_conductorExponent {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0)
    (hW : IsGloballyMinimal W) {p : ℕ} [Fact p.Prime] (h : (p : ℤ) ∣ W.Δ)
    (h₄ : (p : ℤ) ∣ W.c₄) :
    2 ≤ conductorExponent (W.baseChange ℚ_[p]) := by
  have hΔq : (W.baseChange ℚ_[p]).Δ ≠ 0 := by
    rw [baseChange, map_Δ, algebraMap_int_eq, eq_intCast]
    exact Int.cast_ne_zero.2 hΔ
  refine le_csInf (oggValues_nonempty _ hΔq) ?_
  rintro f ⟨W', κ, hmod, htate, hogg⟩
  obtain ⟨hW'ne, hW'Δ, hW'c₄⟩ := tlm_model_dvd hΔ hW hmod
  have hpΔ : (p : ℤ_[p]) ∣ W'.Δ := hW'Δ h
  have hpc₄ : (p : ℤ_[p]) ∣ W'.c₄ := hW'c₄ h₄
  have hκ : ∀ n, κ ≠ .typeI n := by
    rintro n rfl
    obtain ⟨-, hn1, h0 | hnc₄⟩ := htate
    · subst h0; exact hn1 (by simpa using hpΔ)
    · exact hnc₄ hpc₄
  have hdvd := tate_pow_dvd_Δ_of_isTateForm htate hκ
  have hval := (tlm_dvd_iff_le_valuation hW'ne _).1 hdvd
  omega

private lemma tlm_short_weierstrass_contradiction {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0)
    (hW : IsGloballyMinimal W) {p : ℕ} [Fact p.Prime] {k : ℕ}
    (h₄ : (p : ℤ) ^ (4 * k) ∣ 27 * W.c₄)
    (h₆ : (p : ℤ) ^ (6 * k) ∣ 54 * W.c₆)
    (hu : ‖(p : ℚ_[p]) ^ k / 6‖ < 1) : False := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hu0 : (p : ℚ) ^ k / 6 ≠ 0 := div_ne_zero (pow_ne_zero k hp0) (by norm_num)
  set r : ℚ := -(W.b₂ : ℚ) / 12 with hr
  set s : ℚ := -(W.a₁ : ℚ) / 2 with hs
  set t : ℚ := -((W.a₃ : ℚ) + r * (W.a₁ : ℚ)) / 2 with ht
  set Cq : VariableChange ℚ := ⟨Units.mk0 ((p : ℚ) ^ k / 6) hu0, r, s, t⟩ with hCq
  set W' : WeierstrassCurve ℤ :=
    ⟨0, 0, 0, -(27 * W.c₄ / (p : ℤ) ^ (4 * k)), -(54 * W.c₆ / (p : ℤ) ^ (6 * k))⟩ with hW'
  have hq : Cq • W.baseChange ℚ = W'.baseChange ℚ := by
    ext
    · simp only [hCq, hs, variableChange_a₁, baseChange, map_a₁, algebraMap_int_eq, eq_intCast, hW']
      push_cast; ring
    · simp only [hCq, hr, hs, variableChange_a₂, baseChange, map_a₁, map_a₂, algebraMap_int_eq,
        eq_intCast, hW', WeierstrassCurve.b₂]
      push_cast; ring
    · simp only [hCq, ht, variableChange_a₃, baseChange, map_a₁, map_a₃, algebraMap_int_eq,
        eq_intCast, hW']
      push_cast; ring
    · simp only [hCq, hr, hs, ht, variableChange_a₄, baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
        algebraMap_int_eq, eq_intCast, hW', Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [Int.cast_neg, Int.cast_div h₄ (by exact_mod_cast pow_ne_zero (4 * k) hp0)]
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      push_cast
      have : (p : ℚ) ^ (4 * k) = ((p : ℚ) ^ k) ^ 4 := by rw [← pow_mul, mul_comm]
      rw [this]
      field_simp
      ring
    · simp only [hCq, hr, hs, ht, variableChange_a₆, baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
        map_a₆, algebraMap_int_eq, eq_intCast, hW', Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [Int.cast_neg, Int.cast_div h₆ (by exact_mod_cast pow_ne_zero (6 * k) hp0)]
      simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]
      push_cast
      have : (p : ℚ) ^ (6 * k) = ((p : ℚ) ^ k) ^ 6 := by rw [← pow_mul, mul_comm]
      rw [this]
      field_simp
      ring
  have hp_eq : Cq.baseChange ℚ_[p] • W.baseChange ℚ_[p] = (W'.baseChange ℤ_[p]).baseChange ℚ_[p] := by
    have h1 := congrArg (fun E => E.map (algebraMap ℚ ℚ_[p])) hq
    rw [← map_variableChange] at h1
    rw [tlm_baseChange_int]
    simp only [VariableChange.baseChange, baseChange, map_map] at h1 ⊢
    have hcomp : (algebraMap ℚ ℚ_[p]).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℚ_[p] :=
      Subsingleton.elim _ _
    rwa [hcomp] at h1
  have hge := tate_one_le_norm_u hΔ hW (Cq.baseChange ℚ_[p]) (W'.baseChange ℤ_[p]) hp_eq
  have hval : ((Cq.baseChange ℚ_[p]).u : ℚ_[p]) = (p : ℚ_[p]) ^ k / 6 := by
    simp [hCq, VariableChange.baseChange]
  rw [hval] at hge
  linarith

lemma tate_minimal_ge_five {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ ((p : ℤ) ^ 4 ∣ W.c₄ ∧ (p : ℤ) ^ 6 ∣ W.c₆) := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨h₄, h₆⟩
  refine tlm_short_weierstrass_contradiction hΔ hW (p := p) (k := 1)
    (by simpa using dvd_mul_of_dvd_right h₄ 27)
    (by simpa using dvd_mul_of_dvd_right h₆ 54) ?_
  rw [pow_one, norm_div, Padic.norm_p]
  have h6 : ‖(6 : ℚ_[p])‖ = 1 := by
    have hcop : p.Coprime 6 := hp.coprime_iff_not_dvd.2 (fun hd => by
      have hle := Nat.le_of_dvd (by norm_num) hd
      have : p = 5 ∨ p = 6 := by omega
      rcases this with rfl | rfl
      · norm_num at hd
      · exact absurd hp (by decide))
    exact_mod_cast (Padic.norm_natCast_eq_one_iff (p := p) (n := 6)).2 hcop
  rw [h6, div_one]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

lemma tate_minimal_two {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) :
    ¬ ((2 : ℤ) ^ 8 ∣ W.c₄ ∧ (2 : ℤ) ^ 11 ∣ W.c₆) := by
  rintro ⟨h₄, h₆⟩
  refine tlm_short_weierstrass_contradiction hΔ hW (p := 2) (k := 2)
    (by simpa using dvd_mul_of_dvd_right h₄ 27)
    (by
      have h54 : ((2 : ℕ) : ℤ) ^ (6 * 2) = 2 * (2 : ℤ) ^ 11 := by norm_num
      have : (54 : ℤ) * W.c₆ = 27 * (2 * W.c₆) := by ring
      rw [h54, this]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left 2 h₆) 27) ?_
  have heq : ((2 : ℕ) : ℚ_[2]) ^ 2 / 6 = ((2 : ℕ) : ℚ_[2]) / 3 := by push_cast; ring
  rw [heq, norm_div, Padic.norm_p]
  have h3 : ‖(3 : ℚ_[2])‖ = 1 := by
    exact_mod_cast (Padic.norm_natCast_eq_one_iff (p := 2) (n := 3)).2 (by decide)
  rw [h3, div_one]
  norm_num

lemma tate_minimal_three {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) :
    ¬ ((3 : ℤ) ^ 5 ∣ W.c₄ ∧ (3 : ℤ) ^ 9 ∣ W.c₆) := by
  rintro ⟨h₄, h₆⟩
  refine tlm_short_weierstrass_contradiction hΔ hW (p := 3) (k := 2)
    (by
      have h27 : ((3 : ℕ) : ℤ) ^ (4 * 2) = 27 * (3 : ℤ) ^ 5 := by norm_num
      rw [h27]
      exact mul_dvd_mul_left 27 h₄)
    (by
      have h54 : ((3 : ℕ) : ℤ) ^ (6 * 2) = 27 * (3 : ℤ) ^ 9 := by norm_num
      have : (54 : ℤ) * W.c₆ = 2 * (27 * W.c₆) := by ring
      rw [h54, this]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left 27 h₆) 2) ?_
  have heq : ((3 : ℕ) : ℚ_[3]) ^ 2 / 6 = ((3 : ℕ) : ℚ_[3]) / 2 := by push_cast; ring
  rw [heq, norm_div, Padic.norm_p]
  have h2 : ‖(2 : ℚ_[3])‖ = 1 := by
    exact_mod_cast (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).2 (by decide)
  rw [h2, div_one]
  norm_num

end LocalMinCD


section TateAbcCore

/-! ### Tower compatibility -/

private lemma tateAbc_tower_eq : ∀ h x : ℕ,
    SzpiroConjecture.AbcStatement.tower h x = AbcInequalityRationals.AbcStatement.tower h x
  | 0, _ => rfl
  | h + 1, x => by
    simp only [SzpiroConjecture.AbcStatement.tower, AbcInequalityRationals.AbcStatement.tower,
      tateAbc_tower_eq h x]

/-! ### Real-analytic steps -/

private lemma tateAbc_abc_step {ε K c r Q D : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 6)
    (hc : 1 ≤ c) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (habc : c ≤ K * r ^ (1 + ε)) (hrQ : r ^ 6 ≤ Q * D) (hQ : Q ≤ c ^ 5) :
    c ≤ (K ^ 6 * D ^ (1 + ε)) ^ (1 / (1 - 5 * ε)) := by
  have hc0 : 0 < c := by linarith
  have h5 : 0 < 1 - 5 * ε := by linarith
  have h1 : c ^ 6 ≤ K ^ 6 * (r ^ 6) ^ (1 + ε) := by
    have : (r ^ 6) ^ (1 + ε) = (r ^ (1 + ε)) ^ 6 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr, ← Real.rpow_mul hr,
        mul_comm]
    rw [this, ← mul_pow]
    exact pow_le_pow_left₀ hc0.le habc 6
  have h2 : (r ^ 6) ^ (1 + ε) ≤ (c ^ 5) ^ (1 + ε) * D ^ (1 + ε) := by
    rw [← Real.mul_rpow (by positivity) hD]
    exact Real.rpow_le_rpow (by positivity) (hrQ.trans (mul_le_mul_of_nonneg_right hQ hD))
      (by linarith)
  have h3 : c ^ 6 = c ^ (1 - 5 * ε) * (c ^ 5) ^ (1 + ε) := by
    rw [← Real.rpow_natCast c 5, ← Real.rpow_mul hc0.le, ← Real.rpow_add hc0,
      ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have h4 : c ^ (1 - 5 * ε) ≤ K ^ 6 * D ^ (1 + ε) := by
    have hpos : 0 < (c ^ 5) ^ (1 + ε) := by positivity
    have : c ^ (1 - 5 * ε) * (c ^ 5) ^ (1 + ε) ≤ (K ^ 6 * D ^ (1 + ε)) * (c ^ 5) ^ (1 + ε) := by
      rw [← h3]
      calc c ^ 6 ≤ K ^ 6 * (r ^ 6) ^ (1 + ε) := h1
        _ ≤ K ^ 6 * ((c ^ 5) ^ (1 + ε) * D ^ (1 + ε)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hpos
  calc c = (c ^ (1 - 5 * ε)) ^ (1 / (1 - 5 * ε)) := by
        rw [← Real.rpow_mul hc0.le, mul_one_div_cancel h5.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h4 (by positivity)

private lemma tateAbc_rpow_eq_mul_rpow_sub_one {x : ℝ} (hx : 0 < x) (t : ℝ) :
    x ^ t = x * x ^ (t - 1) := by
  rw [Real.rpow_sub_one hx.ne']; field_simp

private lemma tateAbc_final_bound {M g D K N ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 6)
    (hK : 1 ≤ K) (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hgD : g * D ≤ 6 ^ 24 * N ^ 6) (hD' : D ≤ 36 ^ 6 * N ^ 6)
    (hM : M ≤ g * (K ^ 6 * D ^ (1 + ε)) ^ (1 / (1 - 5 * ε))) :
    M ≤ (6 * (K * (36 * N) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))) ^ 12 := by
  have h5 : 0 < 1 - 5 * ε := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = 1 / (1 - 5 * ε) := ⟨_, rfl⟩
  have hμ1 : 1 ≤ μ := by rw [hμ, le_div_iff₀ h5]; linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 + ε) * μ := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by rw [ht]; nlinarith
  have hK0 : 0 ≤ K := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hL : (K ^ 6 * D ^ (1 + ε)) ^ (1 / (1 - 5 * ε)) = K ^ (6 * μ) * D ^ t := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast K 6,
      ← Real.rpow_mul hK0, ← Real.rpow_mul hD0, ← hμ, ht]
    push_cast; ring_nf
  have hR : (6 * (K * (36 * N) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))) ^ 12
      = 6 ^ 12 * (K ^ (6 * μ) * (36 * N) ^ (6 * t)) := by
    rw [mul_pow, ← Real.rpow_natCast ((K * (36 * N) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))) 12,
      ← Real.rpow_mul (by positivity), Real.mul_rpow hK0 (by positivity),
      ← Real.rpow_mul (by positivity)]
    have e : 1 / (2 * (1 - 5 * ε)) * ((12 : ℕ) : ℝ) = 6 * μ := by
      rw [hμ]; push_cast; field_simp; ring
    rw [e, ht]
    congr 3
    ring
  have hkey : g * D ^ t ≤ 6 ^ 12 * (36 * N) ^ (6 * t) := by
    have hA : (36 * N) ^ (6 * t) = (36 ^ 6 * N ^ 6) ^ t := by
      rw [show (6 : ℝ) * t = ((6 : ℕ) : ℝ) * t by norm_num, Real.rpow_mul (by positivity),
        Real.rpow_natCast, mul_pow]
    have hApos : (0 : ℝ) < 36 ^ 6 * N ^ 6 := by positivity
    rw [hA, tateAbc_rpow_eq_mul_rpow_sub_one hApos,
      tateAbc_rpow_eq_mul_rpow_sub_one (by linarith : (0 : ℝ) < D)]
    calc g * (D * D ^ (t - 1)) = (g * D) * D ^ (t - 1) := by ring
      _ ≤ (6 ^ 24 * N ^ 6) * D ^ (t - 1) :=
          mul_le_mul_of_nonneg_right hgD (Real.rpow_nonneg hD0 _)
      _ ≤ (6 ^ 24 * N ^ 6) * (36 ^ 6 * N ^ 6) ^ (t - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD0 hD' (by linarith)) (by positivity)
      _ = _ := by ring
  rw [hR]
  calc M ≤ g * (K ^ 6 * D ^ (1 + ε)) ^ (1 / (1 - 5 * ε)) := hM
    _ = K ^ (6 * μ) * (g * D ^ t) := by rw [hL]; ring
    _ ≤ K ^ (6 * μ) * (6 ^ 12 * (36 * N) ^ (6 * t)) :=
        mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg hK0 _)
    _ = _ := by ring

/-! ### Factorization helpers -/

private lemma tateAbc_fact_mul_apply {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb]; rfl

private lemma tateAbc_fact_pow_apply (a k p : ℕ) :
    (a ^ k).factorization p = k * a.factorization p := by
  rw [Nat.factorization_pow]; rfl

private lemma tateAbc_factorization_prod_pow_apply (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (q : ℕ) : (∏ p ∈ S, p ^ e p).factorization q = if q ∈ S then e q else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ r ∈ s, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hprod_ne : (∏ r ∈ s, r ^ e r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r hr => pow_ne_zero _ (hs_prime r hr).ne_zero)
    rw [Finset.prod_insert hp,
      tateAbc_fact_mul_apply (pow_ne_zero _ hp_prime.ne_zero) hprod_ne,
      hp_prime.factorization_pow, Finsupp.single_apply, ih hs_prime]
    by_cases hqp : p = q
    · subst hqp; simp [hp]
    · simp [hqp, Ne.symm hqp]

private lemma tateAbc_dvd_six_pow_mul (n N a : ℕ) (hn : n ≠ 0) (hN : N ≠ 0)
    (h : ∀ p : ℕ, p.Prime → n.factorization p ≤ a * (6).factorization p + 6 * N.factorization p) :
    n ∣ 6 ^ a * N ^ 6 := by
  rw [← Nat.factorization_le_iff_dvd hn (by positivity), Finsupp.le_def]
  intro p
  rw [tateAbc_fact_mul_apply (by positivity) (by positivity), tateAbc_fact_pow_apply,
    tateAbc_fact_pow_apply]
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime n hp]

private lemma tateAbc_int_pow_dvd_iff {p : ℕ} (hp : p.Prime) {c : ℤ} (hc : c ≠ 0) (k : ℕ) :
    (p : ℤ) ^ k ∣ c ↔ k ≤ c.natAbs.factorization p := by
  rw [← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc), ← Int.natCast_dvd]
  push_cast; rfl

private lemma tateAbc_int_dvd_iff {p : ℕ} (hp : p.Prime) {c : ℤ} (hc : c ≠ 0) :
    (p : ℤ) ∣ c ↔ 1 ≤ c.natAbs.factorization p := by
  rw [← tateAbc_int_pow_dvd_iff hp hc 1, pow_one]

private lemma tateAbc_six_fact (p : ℕ) (hp : p.Prime) :
    (5 ≤ p → (6).factorization p = 0) ∧ (p < 5 → (p = 2 ∨ p = 3) ∧ 1 ≤ (6).factorization p) := by
  constructor
  · intro h
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hd
    have hp56 : p = 5 ∨ p = 6 := by omega
    rcases hp56 with rfl | rfl
    · norm_num at hd
    · norm_num at hp
  · intro h
    interval_cases p
    · norm_num at hp
    · norm_num at hp
    · exact ⟨Or.inl rfl, (hp.dvd_iff_one_le_factorization (by norm_num)).mp (by norm_num)⟩
    · exact ⟨Or.inr rfl, (hp.dvd_iff_one_le_factorization (by norm_num)).mp (by norm_num)⟩
    · norm_num at hp

private lemma tateAbc_fact_1728_le (p : ℕ) : (1728).factorization p ≤ 6 * (6).factorization p := by
  have h : (1728).factorization ≤ (6 ^ 6).factorization :=
    (Nat.factorization_le_iff_dvd (by norm_num) (by norm_num)).mpr (by norm_num)
  have := Finsupp.le_def.mp h p
  rwa [tateAbc_fact_pow_apply] at this

/-! ### Conductor factorization from finprod -/

private lemma tateAbc_conductor_props (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (f : ℕ → ℕ)
    (N : ℕ) (hN : N = ∏ᶠ p : Nat.Primes, (p : ℕ) ^ f p)
    (hf0 : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W.Δ → f p = 0) :
    N ≠ 0 ∧ ∀ p : ℕ, p.Prime → N.factorization p = f p := by
  let PΔ : Finset ℕ := W.Δ.natAbs.primeFactors
  have hPΔ_prime : ∀ p ∈ PΔ, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let S : Finset Nat.Primes := PΔ.subtype Nat.Prime
  have hsupp : Function.mulSupport (fun p : Nat.Primes => (p : ℕ) ^ f p) ⊆ (S : Set Nat.Primes) := by
    intro p hp
    rw [Function.mem_mulSupport] at hp
    have hfp : f p ≠ 0 := fun h0 => hp (by simp [h0])
    have hdvd : (p : ℤ) ∣ W.Δ := by
      by_contra hndvd
      exact hfp (hf0 p p.2 hndvd)
    rw [Finset.mem_coe]
    exact (Finset.mem_subtype (s := PΔ) (p := Nat.Prime) (a := p)).mpr
      (Nat.mem_primeFactors.mpr ⟨p.2, Int.natCast_dvd.mp hdvd, Int.natAbs_ne_zero.mpr hΔ⟩)
  have hN_eq : N = ∏ p ∈ PΔ, p ^ f p := by
    rw [hN, finprod_eq_prod_of_mulSupport_subset _ hsupp]
    have hsub : ∏ p ∈ PΔ.subtype Nat.Prime, (p : ℕ) ^ f (p : ℕ) =
        ∏ p ∈ PΔ.filter Nat.Prime, p ^ f p :=
      Finset.prod_subtype_eq_prod_filter (s := PΔ) (fun x : ℕ => x ^ f x)
    calc ∏ p ∈ S, (p : ℕ) ^ f (p : ℕ) = ∏ p ∈ PΔ.filter Nat.Prime, p ^ f p := hsub
      _ = ∏ p ∈ PΔ, p ^ f p := by rw [Finset.filter_true_of_mem hPΔ_prime]
  have hN_ne : N ≠ 0 := by
    rw [hN_eq]
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hPΔ_prime p hp).ne_zero)
  refine ⟨hN_ne, fun p hp => ?_⟩
  rw [hN_eq, tateAbc_factorization_prod_pow_apply PΔ hPΔ_prime f p]
  split_ifs with hmem
  · rfl
  · symm
    apply hf0 p hp
    intro hdvd
    exact hmem (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hdvd, Int.natAbs_ne_zero.mpr hΔ⟩)

/-! ### Per-prime arithmetic -/

private lemma tateAbc_local_bound (p α β δ s k m A Bv C f Dp : ℕ)
    (hm : m = min (3 * α) (2 * β))
    (hA : 3 * α = m + A) (hB : 2 * β = m + Bv) (hC : k + δ = m + C) (hk : k ≤ 6 * s)
    (hs5 : 5 ≤ p → s = 0) (hs23 : p < 5 → (p = 2 ∨ p = 3) ∧ 1 ≤ s)
    (hD1 : Dp ≤ 6 - (2 * A + 3 * Bv)) (hD0 : A + Bv + C = 0 → Dp = 0)
    (hf1 : 1 ≤ δ → 1 ≤ f) (hf2 : 1 ≤ δ → 1 ≤ α → 2 ≤ f)
    (h5 : 5 ≤ p → ¬ (4 ≤ α ∧ 6 ≤ β)) (h2 : p = 2 → ¬ (8 ≤ α ∧ 11 ≤ β))
    (h3 : p = 3 → ¬ (5 ≤ α ∧ 9 ≤ β)) :
    m + Dp ≤ 24 * s + 6 * f ∧ Dp ≤ 12 * s + 6 * f := by
  have hD6 : Dp ≤ 6 := le_trans hD1 (Nat.sub_le _ _)
  have hm3 : m ≤ 3 * α := by rw [hm]; exact min_le_left _ _
  have hm2 : m ≤ 2 * β := by rw [hm]; exact min_le_right _ _
  have hm_or : m = 3 * α ∨ m = 2 * β := by
    rw [hm]; exact min_choice (3 * α) (2 * β)
  clear hm
  rcases Nat.lt_or_ge p 5 with hp | hp
  · obtain ⟨hp23, hs⟩ := hs23 hp
    clear hD1 hD0 hA hB hs5 hs23 h5 hm_or
    rcases hp23 with rfl | rfl
    · have hmin : α ≤ 7 ∨ β ≤ 10 := by
        by_contra h; push Not at h; exact h2 rfl ⟨by omega, by omega⟩
      by_cases hδ : δ = 0
      · omega
      · by_cases hα : α = 0
        · omega
        · have hf2' := hf2 (by omega) (by omega)
          rcases hmin with hα' | hβ' <;> omega
    · have hmin : α ≤ 4 ∨ β ≤ 8 := by
        by_contra h; push Not at h; exact h3 rfl ⟨by omega, by omega⟩
      by_cases hδ : δ = 0
      · omega
      · by_cases hα : α = 0
        · omega
        · have hf2' := hf2 (by omega) (by omega)
          rcases hmin with hα' | hβ' <;> omega
  · have hs0 : s = 0 := hs5 hp
    have hk0 : k = 0 := by omega
    have hmin : α ≤ 3 ∨ β ≤ 5 := by
      by_contra h; push Not at h; exact h5 hp ⟨by omega, by omega⟩
    clear hs5 hs23 h5 h2 h3
    by_cases hδ : δ = 0
    · have hm0 : m = 0 := by omega
      have hC0 : C = 0 := by omega
      by_cases hA0 : A = 0
      · by_cases hB0 : Bv = 0
        · have hDp0 : Dp = 0 := hD0 (by omega)
          omega
        · have hBv2 : 2 ≤ Bv := by omega
          have hDp0 : Dp = 0 := by omega
          omega
      · have hA3 : 3 ≤ A := by omega
        have hDp0 : Dp = 0 := by omega
        omega
    · have hf1' : 1 ≤ f := hf1 (by omega)
      by_cases hα : α = 0
      · have hm0 : m = 0 := by omega
        omega
      · have hf2' : 2 ≤ f := hf2 (by omega) (by omega)
        clear hD0 hf1 hf2 hC hk
        rcases hm_or with hmeq | hmeq <;> rcases hmin with hα' | hβ' <;> omega

/-! ### Sum relation from `1728 Δ = c₄³ - c₆²` -/

private lemma tateAbc_sum_relation (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    let X : ℕ := W.c₄.natAbs ^ 3
    let Y : ℕ := W.c₆.natAbs ^ 2
    let Z : ℕ := 1728 * W.Δ.natAbs
    Y + Z = X ∨ X + Z = Y ∨ X + Y = Z := by
  intro X Y Z
  have hrel : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := WeierstrassCurve.c_relation W
  have hY : W.c₆ ^ 2 = (Y : ℤ) := by
    change W.c₆ ^ 2 = ((W.c₆.natAbs ^ 2 : ℕ) : ℤ)
    rw [Nat.cast_pow, Int.natAbs_sq]
  have hX : W.c₄ ^ 3 = (X : ℤ) ∨ W.c₄ ^ 3 = -(X : ℤ) := by
    change W.c₄ ^ 3 = ((W.c₄.natAbs ^ 3 : ℕ) : ℤ) ∨ W.c₄ ^ 3 = -((W.c₄.natAbs ^ 3 : ℕ) : ℤ)
    rcases Int.natAbs_eq W.c₄ with h | h
    · left; rw [Nat.cast_pow, ← h]
    · right
      rw [Nat.cast_pow]
      conv_lhs => rw [h]
      ring
  have hZ : 1728 * W.Δ = (Z : ℤ) ∨ 1728 * W.Δ = -(Z : ℤ) := by
    change 1728 * W.Δ = ((1728 * W.Δ.natAbs : ℕ) : ℤ) ∨
      1728 * W.Δ = -((1728 * W.Δ.natAbs : ℕ) : ℤ)
    rcases Int.natAbs_eq W.Δ with h | h
    · left; rw [Nat.cast_mul, ← h]; norm_num
    · right
      rw [Nat.cast_mul]
      conv_lhs => rw [h]
      norm_num
  have hZpos : 0 < Z := Nat.mul_pos (by norm_num) (Int.natAbs_pos.mpr hΔ)
  rcases hX with hX | hX <;> rcases hZ with hZ | hZ <;> omega

end TateAbcCore

/-! ## Part 3 arithmetic core -/

theorem tate_szpiro_bound_of_local_data (habc : AbcInequalityRationals.Statement) (n : ℕ)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (f : ℕ → ℕ)
    (hN : conductor (W.baseChange ℚ) = ∏ᶠ p : Nat.Primes, (p : ℕ) ^ f p)
    (hf0 : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W.Δ → f p = 0)
    (hf1 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → 1 ≤ f p)
    (hf2 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → (p : ℤ) ∣ W.c₄ → 2 ≤ f p)
    (hmin5 : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ W.c₄ ∧ (p : ℤ) ^ 6 ∣ W.c₆))
    (hmin2 : ¬ ((2 : ℤ) ^ 8 ∣ W.c₄ ∧ (2 : ℤ) ^ 11 ∣ W.c₆))
    (hmin3 : ¬ ((3 : ℤ) ^ 5 ∣ W.c₄ ∧ (3 : ℤ) ^ 9 ∣ W.c₆))
    (B : ℝ) (hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1))
      (SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (conductor (W.baseChange ℚ))) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 := by
  set N : ℕ := conductor (W.baseChange ℚ)
  obtain ⟨hN_ne, hN_fact⟩ := tateAbc_conductor_props W hΔ f N hN hf0
  have hN_one : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN_ne
  set ε : ℝ := 1 / (((n + 5 : ℕ) : ℝ) + 1)
  have hε0 : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 6 := by
    show 1 / (((n + 5 : ℕ) : ℝ) + 1) ≤ 1 / 6
    apply one_div_le_one_div_of_le (by positivity)
    push_cast; linarith
  set K_nat : ℕ := SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5)
  have hK_eq : K_nat = AbcInequalityRationals.AbcStatement.tower 3 (12 * (n + 5) + 90) :=
    tateAbc_tower_eq 3 (12 * (n + 5) + 90)
  have hK_one : 1 ≤ (K_nat : ℝ) := by
    have : 1 ≤ K_nat := by
      rw [hK_eq]
      exact Nat.one_le_two_pow
    exact_mod_cast this
  have hB_eq : B = 6 * ((K_nat : ℝ) * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε))) := by
    rw [hB]; rfl
  set X : ℕ := W.c₄.natAbs ^ 3
  set Y : ℕ := W.c₆.natAbs ^ 2
  set Z : ℕ := 1728 * W.Δ.natAbs
  set M : ℕ := max (max X Y) Z
  have hZ_ne : Z ≠ 0 := mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr hΔ)
  have hLHS : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) = (M : ℝ) := by
    have h1 : (|W.c₄| ^ 3 : ℤ) = (X : ℤ) := by
      change |W.c₄| ^ 3 = ((W.c₄.natAbs ^ 3 : ℕ) : ℤ)
      rw [Nat.cast_pow, Int.natCast_natAbs]
    have h2 : (W.c₆ ^ 2 : ℤ) = (Y : ℤ) := by
      change W.c₆ ^ 2 = ((W.c₆.natAbs ^ 2 : ℕ) : ℤ)
      rw [Nat.cast_pow, Int.natAbs_sq]
    have h3 : (1728 * |W.Δ| : ℤ) = (Z : ℤ) := by
      change 1728 * |W.Δ| = ((1728 * W.Δ.natAbs : ℕ) : ℤ)
      rw [Nat.cast_mul, Int.natCast_natAbs]; norm_num
    rw [h1, h2, h3]
    simp only [M, Int.cast_max, Int.cast_natCast, Nat.cast_max]
  rw [hLHS, hB_eq]
  have hsum : Y + Z = X ∨ X + Z = Y ∨ X + Y = Z := tateAbc_sum_relation W hΔ
  have hN_oneR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_one
  -- Helper to close degenerate cases from `M ∣ 6^24 * N^6`
  have hdegen : M ≠ 0 → M ∣ 6 ^ 24 * N ^ 6 →
      (M : ℝ) ≤ (6 * ((K_nat : ℝ) * (36 * (N : ℝ)) ^ (1 + ε)) ^
        (1 / (2 * (1 - 5 * ε)))) ^ 12 := by
    intro hM_ne hMdvd
    have hMle : M ≤ 6 ^ 24 * N ^ 6 := Nat.le_of_dvd (by positivity) hMdvd
    have hMleR : (M : ℝ) * 1 ≤ 6 ^ 24 * (N : ℝ) ^ 6 := by
      rw [mul_one]; exact_mod_cast hMle
    have h1le : (1 : ℝ) ≤ ((K_nat : ℝ) ^ 6 * (1 : ℝ) ^ (1 + ε)) ^ (1 / (1 - 5 * ε)) := by
      apply Real.one_le_rpow
      · rw [Real.one_rpow, mul_one]
        exact one_le_pow₀ hK_one
      · have : 0 < 1 - 5 * ε := by linarith
        positivity
    have h1le36 : (1 : ℝ) ≤ 36 ^ 6 * (N : ℝ) ^ 6 := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ 36 ^ 6 * (N : ℝ) ^ 6 :=
            mul_le_mul (by norm_num) (one_le_pow₀ hN_oneR) (by norm_num) (by positivity)
    exact tateAbc_final_bound hε0 hε_le hK_one hN_oneR le_rfl hMleR h1le36
      (le_mul_of_one_le_right (Nat.cast_nonneg M) h1le)
  -- Split on degenerate cases c₄ = 0 or c₆ = 0
  by_cases hc₄ : W.c₄ = 0
  · have hX0 : X = 0 := by simp [X, hc₄]
    have hYZ : Y = Z := by omega
    have hM_eq : M = Y := by omega
    have hM_ne : M ≠ 0 := by omega
    have hc₆ : W.c₆ ≠ 0 := by
      intro h0
      have : Y = 0 := by simp [Y, h0]
      omega
    apply hdegen hM_ne
    apply tateAbc_dvd_six_pow_mul M N 24 hM_ne hN_ne
    intro p hp
    rw [hN_fact p hp]
    have hMY : M.factorization p = 2 * W.c₆.natAbs.factorization p := by
      rw [hM_eq]; exact tateAbc_fact_pow_apply _ 2 p
    have hMZ : M.factorization p = (1728).factorization p + W.Δ.natAbs.factorization p := by
      rw [hM_eq, hYZ]
      exact tateAbc_fact_mul_apply (by norm_num) (Int.natAbs_ne_zero.mpr hΔ) p
    have hk : (1728).factorization p ≤ 6 * (6).factorization p := tateAbc_fact_1728_le p
    obtain ⟨hs5, hs23⟩ := tateAbc_six_fact p hp
    rcases Nat.lt_or_ge p 5 with hp5 | hp5
    · obtain ⟨hp23, hs1⟩ := hs23 hp5
      rcases hp23 with rfl | rfl
      · have hβ : ¬ (11 ≤ W.c₆.natAbs.factorization 2) := by
          intro h11
          exact hmin2 ⟨by simp [hc₄], (tateAbc_int_pow_dvd_iff hp hc₆ 11).mpr h11⟩
        omega
      · have hβ : ¬ (9 ≤ W.c₆.natAbs.factorization 3) := by
          intro h9
          exact hmin3 ⟨by simp [hc₄], (tateAbc_int_pow_dvd_iff hp hc₆ 9).mpr h9⟩
        omega
    · have hs0 := hs5 hp5
      have hβ : ¬ (6 ≤ W.c₆.natAbs.factorization p) := by
        intro h6
        exact hmin5 p hp hp5 ⟨by simp [hc₄], (tateAbc_int_pow_dvd_iff hp hc₆ 6).mpr h6⟩
      by_cases hδ : W.Δ.natAbs.factorization p = 0
      · omega
      · have hf2' : 2 ≤ f p := hf2 p hp
          ((tateAbc_int_dvd_iff hp hΔ).mpr (by omega)) (by simp [hc₄])
        omega
  by_cases hc₆ : W.c₆ = 0
  · have hY0 : Y = 0 := by simp [Y, hc₆]
    have hXZ : X = Z := by omega
    have hM_eq : M = X := by omega
    have hM_ne : M ≠ 0 := by omega
    apply hdegen hM_ne
    apply tateAbc_dvd_six_pow_mul M N 24 hM_ne hN_ne
    intro p hp
    rw [hN_fact p hp]
    have hMX : M.factorization p = 3 * W.c₄.natAbs.factorization p := by
      rw [hM_eq]; exact tateAbc_fact_pow_apply _ 3 p
    have hMZ : M.factorization p = (1728).factorization p + W.Δ.natAbs.factorization p := by
      rw [hM_eq, hXZ]
      exact tateAbc_fact_mul_apply (by norm_num) (Int.natAbs_ne_zero.mpr hΔ) p
    have hk : (1728).factorization p ≤ 6 * (6).factorization p := tateAbc_fact_1728_le p
    obtain ⟨hs5, hs23⟩ := tateAbc_six_fact p hp
    rcases Nat.lt_or_ge p 5 with hp5 | hp5
    · obtain ⟨hp23, hs1⟩ := hs23 hp5
      rcases hp23 with rfl | rfl
      · have hα : ¬ (8 ≤ W.c₄.natAbs.factorization 2) := by
          intro h8
          exact hmin2 ⟨(tateAbc_int_pow_dvd_iff hp hc₄ 8).mpr h8, by simp [hc₆]⟩
        omega
      · have hα : ¬ (5 ≤ W.c₄.natAbs.factorization 3) := by
          intro h5
          exact hmin3 ⟨(tateAbc_int_pow_dvd_iff hp hc₄ 5).mpr h5, by simp [hc₆]⟩
        omega
    · have hs0 := hs5 hp5
      have hα : ¬ (4 ≤ W.c₄.natAbs.factorization p) := by
        intro h4
        exact hmin5 p hp hp5 ⟨(tateAbc_int_pow_dvd_iff hp hc₄ 4).mpr h4, by simp [hc₆]⟩
      by_cases hδ : W.Δ.natAbs.factorization p = 0
      · omega
      · have hα1 : 1 ≤ W.c₄.natAbs.factorization p := by omega
        have hf2' : 2 ≤ f p := hf2 p hp
          ((tateAbc_int_dvd_iff hp hΔ).mpr (by omega))
          ((tateAbc_int_dvd_iff hp hc₄).mpr hα1)
        omega
  -- Generic case: c₄ ≠ 0 and c₆ ≠ 0
  have hX_ne : X ≠ 0 := pow_ne_zero 3 (Int.natAbs_ne_zero.mpr hc₄)
  have hY_ne : Y ≠ 0 := pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hc₆)
  set g : ℕ := X.gcd Y
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left Y (Nat.pos_of_ne_zero hX_ne)
  have hg_ne : g ≠ 0 := hg_pos.ne'
  have hgX : g ∣ X := Nat.gcd_dvd_left X Y
  have hgY : g ∣ Y := Nat.gcd_dvd_right X Y
  have hgZ : g ∣ Z := by
    rcases hsum with h | h | h
    · have : Z = X - Y := by omega
      rw [this]; exact Nat.dvd_sub hgX hgY
    · have : Z = Y - X := by omega
      rw [this]; exact Nat.dvd_sub hgY hgX
    · rw [← h]; exact dvd_add hgX hgY
  set x : ℕ := X / g
  set y : ℕ := Y / g
  set z : ℕ := Z / g
  have hgx : g * x = X := Nat.mul_div_cancel' hgX
  have hgy : g * y = Y := Nat.mul_div_cancel' hgY
  have hgz : g * z = Z := Nat.mul_div_cancel' hgZ
  have hx_ne : x ≠ 0 := fun h0 => hX_ne (by rw [← hgx, h0, mul_zero])
  have hy_ne : y ≠ 0 := fun h0 => hY_ne (by rw [← hgy, h0, mul_zero])
  have hz_ne : z ≠ 0 := fun h0 => hZ_ne (by rw [← hgz, h0, mul_zero])
  have hx_pos : 0 < x := Nat.pos_of_ne_zero hx_ne
  have hy_pos : 0 < y := Nat.pos_of_ne_zero hy_ne
  have hz_pos : 0 < z := Nat.pos_of_ne_zero hz_ne
  have hcop_xy : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg_pos
  have hsum_red : y + z = x ∨ x + z = y ∨ x + y = z := by
    rcases hsum with h | h | h
    · left; exact Nat.eq_of_mul_eq_mul_left hg_pos (by rw [mul_add, hgy, hgz, hgx, h])
    · right; left; exact Nat.eq_of_mul_eq_mul_left hg_pos (by rw [mul_add, hgx, hgz, hgy, h])
    · right; right; exact Nat.eq_of_mul_eq_mul_left hg_pos (by rw [mul_add, hgx, hgy, hgz, h])
  set m : ℕ := max (max x y) z
  have hM_eq : M = g * m := by
    show max (max X Y) Z = g * max (max x y) z
    rw [← hgx, ← hgy, ← hgz, Nat.mul_max_mul_left, Nat.mul_max_mul_left]
  have hm_pos : 0 < m := lt_of_lt_of_le hx_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  -- Apply rational abc to the coprime triple summing to m
  set r : ℕ := AbcInequalityRationals.AbcStatement.naturalRadical (x * y * z)
  have habc_m : (m : ℝ) ≤ (K_nat : ℝ) * (r : ℝ) ^ (1 + ε) := by
    have habc_n := habc (n + 5)
    rw [← hK_eq] at habc_n
    rcases hsum_red with h | h | h
    · have hm_eq : m = x := by omega
      have hcop : y.Coprime z := by
        have h1 : (y + z).Coprime y := h ▸ hcop_xy
        exact (Nat.coprime_self_add_left.mp h1).symm
      have hprod : y * z * x = x * y * z := by ring
      have hres := habc_n y z x hy_pos hz_pos hcop h
      rw [hprod] at hres
      rwa [hm_eq]
    · have hm_eq : m = y := by omega
      have hcop : x.Coprime z := by
        have h1 : x.Coprime (x + z) := h ▸ hcop_xy
        exact Nat.coprime_self_add_right.mp h1
      have hprod : x * z * y = x * y * z := by ring
      have hres := habc_n x z y hx_pos hz_pos hcop h
      rw [hprod] at hres
      rwa [hm_eq]
    · have hm_eq : m = z := by omega
      have hres := habc_n x y z hx_pos hy_pos hcop_xy h
      rwa [hm_eq]
  -- Define D and check r^6 ≤ x^2 * y^3 * D
  set P : Finset ℕ := (x * y * z).primeFactors
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set D : ℕ := ∏ p ∈ P, p ^ (6 - (2 * x.factorization p + 3 * y.factorization p))
  have hD_ne : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hP_prime p hp).ne_zero)
  have hD_one : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hD_ne
  have hr_ne : r ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hP_prime p hp).ne_zero)
  have hr_fact : ∀ q : ℕ, r.factorization q = if q ∈ P then 1 else 0 := by
    intro q
    have hr_eq : r = ∏ p ∈ P, p ^ (1 : ℕ) := by
      simp [r, AbcInequalityRationals.AbcStatement.naturalRadical, P]
    rw [hr_eq]
    exact tateAbc_factorization_prod_pow_apply P hP_prime (fun _ => 1) q
  have hD_fact : ∀ q : ℕ, D.factorization q =
      if q ∈ P then 6 - (2 * x.factorization q + 3 * y.factorization q) else 0 :=
    fun q => tateAbc_factorization_prod_pow_apply P hP_prime _ q
  have hr6_dvd : r ^ 6 ∣ x ^ 2 * y ^ 3 * D := by
    have hrhs_ne : x ^ 2 * y ^ 3 * D ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx_ne) (pow_ne_zero 3 hy_ne)) hD_ne
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 6 hr_ne) hrhs_ne, Finsupp.le_def]
    intro q
    rw [tateAbc_fact_pow_apply, hr_fact q,
      tateAbc_fact_mul_apply (mul_ne_zero (pow_ne_zero 2 hx_ne) (pow_ne_zero 3 hy_ne)) hD_ne,
      tateAbc_fact_mul_apply (pow_ne_zero 2 hx_ne) (pow_ne_zero 3 hy_ne),
      tateAbc_fact_pow_apply, tateAbc_fact_pow_apply, hD_fact q]
    split_ifs <;> omega
  have hr6_le : r ^ 6 ≤ x ^ 2 * y ^ 3 * D :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx_ne) (pow_ne_zero 3 hy_ne)) hD_ne)) hr6_dvd
  have hxy_le : x ^ 2 * y ^ 3 ≤ m ^ 5 := by
    have hx_le : x ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have hy_le : y ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    calc x ^ 2 * y ^ 3 ≤ m ^ 2 * m ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hx_le 2) (Nat.pow_le_pow_left hy_le 3)
      _ = m ^ 5 := by ring
  -- Apply abc_step
  have hr6_leR : (r : ℝ) ^ 6 ≤ ((x ^ 2 * y ^ 3 : ℕ) : ℝ) * (D : ℝ) := by exact_mod_cast hr6_le
  have hxy_leR : ((x ^ 2 * y ^ 3 : ℕ) : ℝ) ≤ (m : ℝ) ^ 5 := by exact_mod_cast hxy_le
  have hm_bound : (m : ℝ) ≤ ((K_nat : ℝ) ^ 6 * (D : ℝ) ^ (1 + ε)) ^ (1 / (1 - 5 * ε)) :=
    tateAbc_abc_step hε0 hε_le (by exact_mod_cast hm_pos) (Nat.cast_nonneg r)
      (Nat.cast_nonneg D) habc_m hr6_leR hxy_leR
  have hM_bound : (M : ℝ) ≤ (g : ℝ) * ((K_nat : ℝ) ^ 6 * (D : ℝ) ^ (1 + ε)) ^
      (1 / (1 - 5 * ε)) := by
    rw [hM_eq, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hm_bound (Nat.cast_nonneg g)
  -- Per-prime bounds on g * D and D
  have hlocal : ∀ p : ℕ, p.Prime →
      g.factorization p + D.factorization p ≤ 24 * (6).factorization p + 6 * f p ∧
      D.factorization p ≤ 12 * (6).factorization p + 6 * f p := by
    intro p hp
    have hg_fact : g.factorization p =
        min (3 * W.c₄.natAbs.factorization p) (2 * W.c₆.natAbs.factorization p) := by
      have h1 := Nat.factorization_gcd hX_ne hY_ne
      have h2 : g.factorization p = min (X.factorization p) (Y.factorization p) := by
        rw [show g = X.gcd Y from rfl, h1]; rfl
      rw [h2, tateAbc_fact_pow_apply, tateAbc_fact_pow_apply]
    have hA : 3 * W.c₄.natAbs.factorization p = g.factorization p + x.factorization p := by
      have := congrArg (fun u => u p) (Nat.factorization_mul hg_ne hx_ne)
      change (g * x).factorization p = g.factorization p + x.factorization p at this
      rw [hgx, tateAbc_fact_pow_apply] at this
      exact this
    have hBv : 2 * W.c₆.natAbs.factorization p = g.factorization p + y.factorization p := by
      have := congrArg (fun u => u p) (Nat.factorization_mul hg_ne hy_ne)
      change (g * y).factorization p = g.factorization p + y.factorization p at this
      rw [hgy, tateAbc_fact_pow_apply] at this
      exact this
    have hC : (1728).factorization p + W.Δ.natAbs.factorization p =
        g.factorization p + z.factorization p := by
      have := congrArg (fun u => u p) (Nat.factorization_mul hg_ne hz_ne)
      change (g * z).factorization p = g.factorization p + z.factorization p at this
      rw [hgz, tateAbc_fact_mul_apply (by norm_num) (Int.natAbs_ne_zero.mpr hΔ)] at this
      exact this
    have hD1 : D.factorization p ≤ 6 - (2 * x.factorization p + 3 * y.factorization p) := by
      rw [hD_fact p]; split_ifs <;> omega
    have hD0 : x.factorization p + y.factorization p + z.factorization p = 0 →
        D.factorization p = 0 := by
      intro h0
      rw [hD_fact p]
      split_ifs with hmem
      · exfalso
        have hne : x * y * z ≠ 0 := mul_ne_zero (mul_ne_zero hx_ne hy_ne) hz_ne
        have hdvd : p ∣ x * y * z := Nat.dvd_of_mem_primeFactors hmem
        have hpos : 1 ≤ (x * y * z).factorization p :=
          (hp.dvd_iff_one_le_factorization hne).mp hdvd
        rw [tateAbc_fact_mul_apply (mul_ne_zero hx_ne hy_ne) hz_ne,
          tateAbc_fact_mul_apply hx_ne hy_ne] at hpos
        omega
      · rfl
    obtain ⟨hs5, hs23⟩ := tateAbc_six_fact p hp
    exact tateAbc_local_bound p (W.c₄.natAbs.factorization p) (W.c₆.natAbs.factorization p)
      (W.Δ.natAbs.factorization p) ((6).factorization p) ((1728).factorization p)
      (g.factorization p) (x.factorization p) (y.factorization p) (z.factorization p)
      (f p) (D.factorization p)
      hg_fact hA hBv hC (tateAbc_fact_1728_le p) hs5 hs23 hD1 hD0
      (fun hδ => hf1 p hp ((tateAbc_int_dvd_iff hp hΔ).mpr hδ))
      (fun hδ hα => hf2 p hp ((tateAbc_int_dvd_iff hp hΔ).mpr hδ)
        ((tateAbc_int_dvd_iff hp hc₄).mpr hα))
      (fun hp5 ⟨hα, hβ⟩ => hmin5 p hp hp5
        ⟨(tateAbc_int_pow_dvd_iff hp hc₄ 4).mpr hα, (tateAbc_int_pow_dvd_iff hp hc₆ 6).mpr hβ⟩)
      (fun hp2 ⟨hα, hβ⟩ => by
        subst hp2
        exact hmin2
          ⟨(tateAbc_int_pow_dvd_iff hp hc₄ 8).mpr hα, (tateAbc_int_pow_dvd_iff hp hc₆ 11).mpr hβ⟩)
      (fun hp3 ⟨hα, hβ⟩ => by
        subst hp3
        exact hmin3
          ⟨(tateAbc_int_pow_dvd_iff hp hc₄ 5).mpr hα, (tateAbc_int_pow_dvd_iff hp hc₆ 9).mpr hβ⟩)
  have hgD_dvd : g * D ∣ 6 ^ 24 * N ^ 6 := by
    apply tateAbc_dvd_six_pow_mul (g * D) N 24 (mul_ne_zero hg_ne hD_ne) hN_ne
    intro p hp
    rw [tateAbc_fact_mul_apply hg_ne hD_ne, hN_fact p hp]
    exact (hlocal p hp).1
  have hD_dvd : D ∣ 6 ^ 12 * N ^ 6 := by
    apply tateAbc_dvd_six_pow_mul D N 12 hD_ne hN_ne
    intro p hp
    rw [hN_fact p hp]
    exact (hlocal p hp).2
  have hgD_le : g * D ≤ 6 ^ 24 * N ^ 6 := Nat.le_of_dvd (by positivity) hgD_dvd
  have hD_le : D ≤ 36 ^ 6 * N ^ 6 := by
    have : 6 ^ 12 * N ^ 6 = 36 ^ 6 * N ^ 6 := by norm_num
    rw [← this]
    exact Nat.le_of_dvd (by positivity) hD_dvd
  have hD_oneR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_one
  have hgD_leR : (g : ℝ) * (D : ℝ) ≤ 6 ^ 24 * (N : ℝ) ^ 6 := by exact_mod_cast hgD_le
  have hD_leR : (D : ℝ) ≤ 36 ^ 6 * (N : ℝ) ^ 6 := by exact_mod_cast hD_le
  exact tateAbc_final_bound hε0 hε_le hK_one hN_oneR hD_oneR hgD_leR hD_leR hM_bound


section MainReductions

private lemma baseChange_rat_padic {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ) :
    (W.baseChange ℚ).baseChange ℚ_[p] = W.baseChange ℚ_[p] := by
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- The rational `abc` conjecture implies the rational Szpiro conjecture. -/
theorem szpiroOverRationals_of_abcRationals
    (h : AbcInequalityRationals.Statement) :
    SzpiroConjecture.OverRationals := by
  intro n W hΔ hW B hB
  classical
  let f : ℕ → ℕ := fun p =>
    if hp : p.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      conductorExponent (W.baseChange ℚ_[p])
    else 0
  have hN : conductor (W.baseChange ℚ) = ∏ᶠ p : Nat.Primes, (p : ℕ) ^ f p := by
    unfold SzpiroConjecture.Corollaries.ConductorCount.conductor
    congr 1
    ext p
    have hp : (p : ℕ).Prime := p.2
    have : Fact (p : ℕ).Prime := ⟨hp⟩
    simp [f, hp, baseChange_rat_padic]
  refine tate_szpiro_bound_of_local_data h n W hΔ f hN ?_ ?_ ?_ ?_ ?_ ?_ B hB
  · intro p hp hndvd
    have : Fact p.Prime := ⟨hp⟩
    simp only [f, dite_eq_left_of_eq_true (eq_true hp)]
    exact conductorExponent_eq_zero_of_not_dvd hndvd
  · intro p hp hdvd
    have : Fact p.Prime := ⟨hp⟩
    simp only [f, dite_eq_left_of_eq_true (eq_true hp)]
    exact one_le_conductorExponent hΔ hW hdvd
  · intro p hp hdvd hc₄
    have : Fact p.Prime := ⟨hp⟩
    simp only [f, dite_eq_left_of_eq_true (eq_true hp)]
    exact two_le_conductorExponent hΔ hW hdvd hc₄
  · intro p hp hp5
    exact tate_minimal_ge_five hΔ hW hp hp5
  · exact tate_minimal_two hΔ hW
  · exact tate_minimal_three hΔ hW

/-- Full conditional reduction: the number-field and rational `abc` conjectures imply the full
`SzpiroConjecture.Statement` (`OverField`, `ConstantComputable`, and `OverRationals`). -/
theorem szpiro_of_abcFields_and_abcRationals
    (hF : AbcInequalityFields.Statement)
    (hQ : AbcInequalityRationals.Statement) :
    SzpiroConjecture.Statement :=
  ⟨szpiroOverField_of_abcFields hF,
   szpiroConstantComputable,
   szpiroOverRationals_of_abcRationals hQ⟩

end MainReductions

end Reductions.Curves

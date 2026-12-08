import StatementsOnly.SkolemProblem
import StatementsOnly.SkolemPositivity

/-!
# Conditional Reductions: SkolemProblem and SkolemPositivity

## Cross-file reductions
1. `skolemPositivity_positivitySimple_of_skolemProblem`:
   `SkolemProblem.Statement → SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple`
2. `skolemProblem_positivityDecision_of_skolemPositivity`:
   `SkolemPositivity.Statement → SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision`
3. `skolemPositivity_ultimatePositivitySimple_of_skolemProblem`:
   `SkolemProblem.Statement → SkolemPositivity.Arithmetic.Roth.Positivity.ultimatePositivitySimple`

## Intra-file collapses for `SkolemProblem` (7 conjuncts → 3)
4. `skolemProblem_computable_skolemExplicit`: unconditional proof of `computable_skolemExplicit`.
5. `skolemProblem_skolemDecidable_of_skolemZeroSet`: `SkolemZeroSet → SkolemDecidable`.
6. `skolemProblem_skolemDecidable_of_skolemBound`: `skolemBound_explicit → SkolemDecidable`.
7. `skolemProblem_skolemZeroSet_of_skolemZerosPeriodic`:
   `skolemZerosPeriodic_explicit → SkolemZeroSet`.
8. `skolemProblem_positivityDecision_of_positivityExplicit`:
   `positivity_explicit → positivityDecision`.
9. `skolemProblem_statement_of_three_core`: collapses `SkolemProblem.Statement` to
   `skolemBound_explicit ∧ skolemZerosPeriodic_explicit ∧ positivity_explicit`.

## Intra-file collapses for `SkolemPositivity`
10. `skolemPositivity_stableOrOscillating_of_tame`:
    `PositivityTame → PositivityStableOrOscillating`.
11. `skolemPositivity_orderFive_of_tame`:
    `ClassFormCount → PositivityTame → PositivityOrderFive`.
12. `skolemPositivity_simple_of_simpleDominant`:
    `PositivitySimpleDominant → simpleListDominant → positivitySimple ∧ ultimatePositivitySimple`.
-/

namespace Reductions.Diophantine

/-! ## Bridging duplicated definitions between `SkolemProblem` and `SkolemPositivity` -/

private lemma listRecurrence_eq (a init : List ℤ) (m : ℕ) :
    SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence a init m =
      SkolemPositivity.Arithmetic.Roth.Subspace.listRecurrence a init m := rfl

private lemma isSimpleList_iff (a init : List ℤ) :
    SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleList a init ↔
      SkolemPositivity.Arithmetic.Roth.Subspace.IsSimpleList a init := Iff.rfl

/-! ## Cross-file exact reductions: `positivityDecision` ↔ `positivitySimple` -/

theorem skolemPositivity_positivitySimple_of_skolemProblem
    (h : SkolemProblem.Statement) :
    SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple :=
  h.2.2.2.2.1

theorem skolemProblem_positivityDecision_of_skolemPositivity
    (h : SkolemPositivity.Statement) :
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision :=
  h.2.2.2.2.2.2.2.2.1

/-! ## Elementary `Primrec` building blocks for `ℕ`, `ℤ`, and `List` -/

private lemma primrec_nat_pow : Primrec₂ (· ^ · : ℕ → ℕ → ℕ) := by
  have h : (fun p : ℕ × ℕ => p.1 ^ p.2) =
      fun p => (fun x => p.1 * x)^[p.2] 1 := by
    funext ⟨a, b⟩
    induction b with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ← ih, pow_succ']
  change Primrec (fun p : ℕ × ℕ => p.1 ^ p.2)
  rw [h]
  exact Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

private lemma primrec_pow2 : Primrec (fun x : ℕ => 2 ^ x) :=
  primrec_nat_pow.comp (Primrec.const 2) Primrec.id

private lemma primrec_tower : ∀ h : ℕ, Primrec (SkolemProblem.AbcStatement.tower h)
  | 0 => Primrec.id
  | h + 1 => primrec_pow2.comp (primrec_tower h)

private lemma primrec_factorial : Primrec Nat.factorial := by
  have h : (Nat.factorial : ℕ → ℕ) = Nat.rec 1 (fun k ih => (k + 1) * ih) := by
    funext n
    induction n with
    | zero => rfl
    | succ k ih => simp [Nat.factorial, ih]
  rw [h]
  exact Primrec.nat_rec₁ 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)

private lemma encode_int_ofNat (n : ℕ) :
    Encodable.encode (Int.ofNat n) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = 2 * n
  change Equiv.natSumNatEquivNat (Sum.inl n) = 2 * n
  simp [Equiv.natSumNatEquivNat, Equiv.boolProdNatEquivNat, Equiv.boolProdEquivSum, Nat.bit, two_mul]

private lemma encode_int_negSucc (n : ℕ) :
    Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1
  simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat, Equiv.natSumNatEquivNat, Nat.bit, two_mul]

private lemma primrec_of_encode {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β}
    (hf : Primrec (fun a => Encodable.encode (f a))) : Primrec f := by
  have hsome : Primrec (fun a => some (f a)) := by
    have heq : (fun a => some (f a)) = fun a => Encodable.decode (α := β) (Encodable.encode (f a)) := by
      funext a; simp [Encodable.encodek]
    rw [heq]
    exact Primrec.decode.comp hf
  exact Primrec.option_some_iff.mp hsome

private lemma primrec_int_natAbs : Primrec Int.natAbs := by
  have h : Int.natAbs = fun z : ℤ =>
      if Encodable.encode z % 2 = 0 then Encodable.encode z / 2
      else Encodable.encode z / 2 + 1 := by
    funext z
    cases z with
    | ofNat n =>
      rw [encode_int_ofNat]
      have h2 : 2 * n / 2 = n := by omega
      simp [h2]
    | negSucc n =>
      rw [encode_int_negSucc]
      have h2 : (2 * n + 1) / 2 = n := by omega
      simp [h2]
  rw [h]
  exact Primrec.ite
    (PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
    (Primrec.nat_div.comp Primrec.encode (Primrec.const 2))
    (Primrec.succ.comp (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)))

private lemma primrec_int_nonneg : PrimrecPred (fun z : ℤ => 0 ≤ z) := by
  have h : (fun z : ℤ => 0 ≤ z) = fun z : ℤ => Encodable.encode z % 2 = 0 := by
    funext z
    apply propext
    cases z with
    | ofNat n => rw [encode_int_ofNat]; simp
    | negSucc n =>
      rw [encode_int_negSucc]
      constructor
      · intro h0; omega
      · intro hm; omega
  rw [h]
  exact PrimrecRel.comp Primrec.eq
    (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)

private lemma primrec_int_add : Primrec₂ (· + · : ℤ → ℤ → ℤ) := by
  apply primrec_of_encode
  have h : (fun p : ℤ × ℤ => Encodable.encode (p.1 + p.2)) = fun p =>
      let a := Encodable.encode p.1 / 2
      let b := Encodable.encode p.2 / 2
      if Encodable.encode p.1 % 2 = 0 then
        if Encodable.encode p.2 % 2 = 0 then 2 * (a + b)
        else if b + 1 ≤ a then 2 * (a - (b + 1)) else 2 * (b - a) + 1
      else
        if Encodable.encode p.2 % 2 = 0 then
          if a + 1 ≤ b then 2 * (b - (a + 1)) else 2 * (a - b) + 1
        else 2 * (a + b + 1) + 1 := by
    funext ⟨x, y⟩
    cases x with
    | ofNat m =>
      cases y with
      | ofNat n =>
        simp only [encode_int_ofNat]
        have hm : 2 * m % 2 = 0 := by omega
        have hn : 2 * n % 2 = 0 := by omega
        have hm2 : 2 * m / 2 = m := by omega
        have hn2 : 2 * n / 2 = n := by omega
        simp only [hm, hn, hm2, hn2, ↓reduceIte]
        have heq : Int.ofNat m + Int.ofNat n = Int.ofNat (m + n) := rfl
        rw [heq, encode_int_ofNat]
      | negSucc n =>
        simp only [encode_int_ofNat, encode_int_negSucc]
        have hm : 2 * m % 2 = 0 := by omega
        have hn : (2 * n + 1) % 2 ≠ 0 := by omega
        have hm2 : 2 * m / 2 = m := by omega
        have hn2 : (2 * n + 1) / 2 = n := by omega
        simp only [hm, hn, hm2, hn2, ↓reduceIte]
        by_cases hle : n + 1 ≤ m
        · simp only [hle, ↓reduceIte]
          have heq : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [heq, encode_int_ofNat]
        · simp only [hle, ↓reduceIte]
          have heq : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [heq, encode_int_negSucc]
    | negSucc m =>
      cases y with
      | ofNat n =>
        simp only [encode_int_negSucc, encode_int_ofNat]
        have hm : (2 * m + 1) % 2 ≠ 0 := by omega
        have hn : 2 * n % 2 = 0 := by omega
        have hm2 : (2 * m + 1) / 2 = m := by omega
        have hn2 : 2 * n / 2 = n := by omega
        simp only [hm, hn, hm2, hn2, ↓reduceIte]
        by_cases hle : m + 1 ≤ n
        · simp only [hle, ↓reduceIte]
          have heq : Int.negSucc m + Int.ofNat n = Int.ofNat (n - (m + 1)) := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [heq, encode_int_ofNat]
        · simp only [hle, ↓reduceIte]
          have heq : Int.negSucc m + Int.ofNat n = Int.negSucc (m - n) := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [heq, encode_int_negSucc]
      | negSucc n =>
        simp only [encode_int_negSucc]
        have hm : (2 * m + 1) % 2 ≠ 0 := by omega
        have hn : (2 * n + 1) % 2 ≠ 0 := by omega
        have hm2 : (2 * m + 1) / 2 = m := by omega
        have hn2 : (2 * n + 1) / 2 = n := by omega
        simp only [hm, hn, hm2, hn2, ↓reduceIte]
        have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
          simp only [Int.negSucc_eq]; omega
        rw [heq, encode_int_negSucc]
  rw [h]
  have ha : Primrec (fun p : ℤ × ℤ => Encodable.encode p.1 / 2) :=
    Primrec.nat_div.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2)
  have hb : Primrec (fun p : ℤ × ℤ => Encodable.encode p.2 / 2) :=
    Primrec.nat_div.comp (Primrec.encode.comp Primrec.snd) (Primrec.const 2)
  have hp1 : PrimrecPred (fun p : ℤ × ℤ => Encodable.encode p.1 % 2 = 0) :=
    PrimrecRel.comp Primrec.eq
      (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2)) (Primrec.const 0)
  have hp2 : PrimrecPred (fun p : ℤ × ℤ => Encodable.encode p.2 % 2 = 0) :=
    PrimrecRel.comp Primrec.eq
      (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.snd) (Primrec.const 2)) (Primrec.const 0)
  exact Primrec.ite hp1
    (Primrec.ite hp2
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp ha hb))
      (Primrec.ite (PrimrecRel.comp Primrec.nat_le (Primrec.succ.comp hb) ha)
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp ha (Primrec.succ.comp hb)))
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hb ha)))))
    (Primrec.ite hp2
      (Primrec.ite (PrimrecRel.comp Primrec.nat_le (Primrec.succ.comp ha) hb)
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hb (Primrec.succ.comp ha)))
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp ha hb))))
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_add.comp ha hb)))))

private lemma primrec_int_mul : Primrec₂ (· * · : ℤ → ℤ → ℤ) := by
  apply primrec_of_encode
  have h : (fun p : ℤ × ℤ => Encodable.encode (p.1 * p.2)) = fun p =>
      let m := p.1.natAbs * p.2.natAbs
      if m = 0 then 0
      else if (Encodable.encode p.1 % 2 = 0) ↔ (Encodable.encode p.2 % 2 = 0) then 2 * m
      else 2 * (m - 1) + 1 := by
    funext ⟨x, y⟩
    cases x with
    | ofNat a =>
      cases y with
      | ofNat b =>
        dsimp only
        rw [encode_int_ofNat, encode_int_ofNat]
        have hna : (Int.ofNat a).natAbs = a := rfl
        have hnb : (Int.ofNat b).natAbs = b := rfl
        rw [hna, hnb]
        have ha : 2 * a % 2 = 0 := by omega
        have hb : 2 * b % 2 = 0 := by omega
        by_cases h0 : a * b = 0
        · simp only [h0, ↓reduceIte]
          have : Int.ofNat a * Int.ofNat b = Int.ofNat 0 := by
            change (a : ℤ) * (b : ℤ) = (0 : ℤ); exact_mod_cast h0
          rw [this, encode_int_ofNat]
        · have hiff : (2 * a % 2 = 0) ↔ (2 * b % 2 = 0) := by omega
          simp only [h0, hiff, ↓reduceIte]
          have : Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := rfl
          rw [this, encode_int_ofNat]
      | negSucc b =>
        dsimp only
        rw [encode_int_ofNat, encode_int_negSucc]
        have hna : (Int.ofNat a).natAbs = a := rfl
        have hnb : (Int.negSucc b).natAbs = b + 1 := rfl
        rw [hna, hnb]
        by_cases h0 : a * (b + 1) = 0
        · simp only [h0, ↓reduceIte]
          have ha0 : a = 0 := (mul_eq_zero.mp h0).resolve_right (Nat.succ_ne_zero b)
          subst ha0
          have : Int.ofNat 0 * Int.negSucc b = Int.ofNat 0 := by simp
          rw [this, encode_int_ofNat]
        · have hiff : ¬((2 * a % 2 = 0) ↔ ((2 * b + 1) % 2 = 0)) := by omega
          simp only [h0, hiff, ↓reduceIte]
          have h1 : 1 ≤ a * (b + 1) := Nat.pos_of_ne_zero h0
          have hmul : Int.ofNat a * Int.negSucc b = Int.negSucc (a * (b + 1) - 1) := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
            have hcast : ((a * (b + 1) - 1 : ℕ) : ℤ) = (a : ℤ) * ((b : ℤ) + 1) - 1 := by
              rw [Nat.cast_sub h1]; push_cast; ring
            linarith
          rw [hmul, encode_int_negSucc]
    | negSucc a =>
      cases y with
      | ofNat b =>
        dsimp only
        rw [encode_int_negSucc, encode_int_ofNat]
        have hna : (Int.negSucc a).natAbs = a + 1 := rfl
        have hnb : (Int.ofNat b).natAbs = b := rfl
        rw [hna, hnb]
        by_cases h0 : (a + 1) * b = 0
        · simp only [h0, ↓reduceIte]
          have hb0 : b = 0 := (mul_eq_zero.mp h0).resolve_left (Nat.succ_ne_zero a)
          subst hb0
          have : Int.negSucc a * Int.ofNat 0 = Int.ofNat 0 := by simp
          rw [this, encode_int_ofNat]
        · have hiff : ¬(((2 * a + 1) % 2 = 0) ↔ (2 * b % 2 = 0)) := by omega
          simp only [h0, hiff, ↓reduceIte]
          have h1 : 1 ≤ (a + 1) * b := Nat.pos_of_ne_zero h0
          have hmul : Int.negSucc a * Int.ofNat b = Int.negSucc ((a + 1) * b - 1) := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
            have hcast : (((a + 1) * b - 1 : ℕ) : ℤ) = ((a : ℤ) + 1) * (b : ℤ) - 1 := by
              rw [Nat.cast_sub h1]; push_cast; ring
            linarith
          rw [hmul, encode_int_negSucc]
      | negSucc b =>
        dsimp only
        rw [encode_int_negSucc, encode_int_negSucc]
        have hna : (Int.negSucc a).natAbs = a + 1 := rfl
        have hnb : (Int.negSucc b).natAbs = b + 1 := rfl
        rw [hna, hnb]
        have h0 : (a + 1) * (b + 1) ≠ 0 := by positivity
        have hiff : ((2 * a + 1) % 2 = 0) ↔ ((2 * b + 1) % 2 = 0) := by omega
        simp only [h0, hiff, ↓reduceIte]
        have hmul : Int.negSucc a * Int.negSucc b = Int.ofNat ((a + 1) * (b + 1)) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring
        rw [hmul, encode_int_ofNat]
  rw [h]
  have hm : Primrec (fun p : ℤ × ℤ => p.1.natAbs * p.2.natAbs) :=
    Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst) (primrec_int_natAbs.comp Primrec.snd)
  have hp1 : PrimrecPred (fun p : ℤ × ℤ => Encodable.encode p.1 % 2 = 0) :=
    PrimrecRel.comp Primrec.eq
      (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2)) (Primrec.const 0)
  have hp2 : PrimrecPred (fun p : ℤ × ℤ => Encodable.encode p.2 % 2 = 0) :=
    PrimrecRel.comp Primrec.eq
      (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.snd) (Primrec.const 2)) (Primrec.const 0)
  have hiff : PrimrecPred (fun p : ℤ × ℤ =>
      (Encodable.encode p.1 % 2 = 0) ↔ (Encodable.encode p.2 % 2 = 0)) :=
    ((hp1.and hp2).or (hp1.not.and hp2.not)).of_eq fun p => by tauto
  exact Primrec.ite (PrimrecRel.comp Primrec.eq hm (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite hiff
      (Primrec.nat_mul.comp (Primrec.const 2) hm)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.pred.comp hm))))

/-! ## Unconditional proof of `computable_skolemExplicit` -/

theorem skolemProblem_computable_skolemExplicit :
    SkolemProblem.Arithmetic.Roth.Subspace.computable_skolemExplicit := by
  unfold SkolemProblem.Arithmetic.Roth.Subspace.computable_skolemExplicit
    SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit
  apply Primrec₂.to_comp
  change Primrec (fun p : ℕ × ℕ =>
    let F := p.1.factorial
    let P := ((2 * F) ^ (F + 1)).factorial
    let R := p.1 ^ 2 * (p.2 + 1) ^ P * (2 * P) ^ p.1 * (F * (p.1 ^ p.1 * (p.2 + 1) ^ p.1) ^ p.1)
    let T := (p.1 + 1) * ((F + 1) * 2 ^ 2 ^ SkolemProblem.AbcStatement.tower 4 (p.1 + p.1 + F + 440)) *
        (1 + P * (p.2 + 1) + p.1 * R + (p.1 + 1) * ((F + 1) * (2 * F ^ 3)) * (p.2 + 2)) + R + 1
    (p.1 + 1) * (P * (T + 1)) + p.1 + P)
  have hN : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hM : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hF : Primrec (fun p : ℕ × ℕ => p.1.factorial) := primrec_factorial.comp hN
  have hP : Primrec (fun p : ℕ × ℕ => ((2 * p.1.factorial) ^ (p.1.factorial + 1)).factorial) :=
    primrec_factorial.comp (primrec_nat_pow.comp
      (Primrec.nat_mul.comp (Primrec.const 2) hF)
      (Primrec.succ.comp hF))
  have hM1 : Primrec (fun p : ℕ × ℕ => p.2 + 1) := Primrec.succ.comp hM
  have hN1 : Primrec (fun p : ℕ × ℕ => p.1 + 1) := Primrec.succ.comp hN
  have hR : Primrec (fun p : ℕ × ℕ =>
      let F := p.1.factorial
      let P := ((2 * F) ^ (F + 1)).factorial
      p.1 ^ 2 * (p.2 + 1) ^ P * (2 * P) ^ p.1 * (F * (p.1 ^ p.1 * (p.2 + 1) ^ p.1) ^ p.1)) := by
    have h1 := primrec_nat_pow.comp hN (Primrec.const 2)
    have h2 := primrec_nat_pow.comp hM1 hP
    have h3 := primrec_nat_pow.comp (Primrec.nat_mul.comp (Primrec.const 2) hP) hN
    have h4 := Primrec.nat_mul.comp hF (primrec_nat_pow.comp
      (Primrec.nat_mul.comp (primrec_nat_pow.comp hN hN) (primrec_nat_pow.comp hM1 hN)) hN)
    exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h2) h3) h4
  have hT : Primrec (fun p : ℕ × ℕ =>
      let F := p.1.factorial
      let P := ((2 * F) ^ (F + 1)).factorial
      let R := p.1 ^ 2 * (p.2 + 1) ^ P * (2 * P) ^ p.1 * (F * (p.1 ^ p.1 * (p.2 + 1) ^ p.1) ^ p.1)
      (p.1 + 1) * ((F + 1) * 2 ^ 2 ^ SkolemProblem.AbcStatement.tower 4 (p.1 + p.1 + F + 440)) *
        (1 + P * (p.2 + 1) + p.1 * R + (p.1 + 1) * ((F + 1) * (2 * F ^ 3)) * (p.2 + 2)) + R + 1) := by
    have hF1 := Primrec.succ.comp hF
    have hM2 := Primrec.nat_add.comp hM (Primrec.const 2)
    have hTow := primrec_pow2.comp (primrec_pow2.comp ((primrec_tower 4).comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hN hN) hF) (Primrec.const 440))))
    have hA := Primrec.nat_mul.comp hN1 (Primrec.nat_mul.comp hF1 hTow)
    have hB1 := Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hP hM1)
    have hB2 := Primrec.nat_add.comp hB1 (Primrec.nat_mul.comp hN hR)
    have hB3 := Primrec.nat_mul.comp (Primrec.nat_mul.comp hN1
      (Primrec.nat_mul.comp hF1 (Primrec.nat_mul.comp (Primrec.const 2)
        (primrec_nat_pow.comp hF (Primrec.const 3))))) hM2
    have hB := Primrec.nat_add.comp hB2 hB3
    exact Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hA hB) hR)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hN1 (Primrec.nat_mul.comp hP (Primrec.succ.comp hT))) hN) hP

private lemma primrec_skolemPeriod :
    Primrec SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod := by
  unfold SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod
    SkolemProblem.Arithmetic.Roth.Subspace.torsionBound
  exact primrec_factorial.comp (primrec_nat_pow.comp
    (Primrec.nat_mul.comp (Primrec.const 2) primrec_factorial)
    (Primrec.succ.comp primrec_factorial))

private lemma primrec_signsExplicit :
    Primrec₂ SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit := by
  unfold SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit
  have h7 : Primrec (fun x : ℕ => (fun y : ℕ => 2 ^ y)^[7] x) := by
    have heq : (fun x : ℕ => (fun y : ℕ => 2 ^ y)^[7] x) =
        fun x => 2 ^ (2 ^ (2 ^ (2 ^ (2 ^ (2 ^ (2 ^ x)))))) := rfl
    rw [heq]
    exact primrec_pow2.comp (primrec_pow2.comp (primrec_pow2.comp (primrec_pow2.comp
      (primrec_pow2.comp (primrec_pow2.comp primrec_pow2)))))
  exact h7.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (primrec_factorial.comp Primrec.fst) Primrec.snd) (Primrec.const 490))

/-! ## Computable list operations for `recSeqList` and `listRecurrence` -/

private lemma primrec_list_sum_int : Primrec (List.sum : List ℤ → ℤ) := by
  have h : (List.sum : List ℤ → ℤ) = fun l => List.foldr (· + ·) 0 l := by
    funext l
    induction l with
    | nil => rfl
    | cons a t ih => simp [ih]
  rw [h]
  have hstep : Primrec₂ (fun (_ : List ℤ) (p : ℤ × ℤ) => p.1 + p.2) :=
    primrec_int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) hstep

private lemma primrec_list_zipWith_mul :
    Primrec₂ (List.zipWith (· * ·) : List ℤ → List ℤ → List ℤ) := by
  have h : (fun p : List ℤ × List ℤ => List.zipWith (· * ·) p.1 p.2) =
      fun p => (List.range (min p.1.length p.2.length)).map
        (fun i => (p.1[i]?).getD 0 * (p.2[i]?).getD 0) := by
    funext ⟨a, b⟩
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
      simp [List.getElem?_eq_getElem (lt_of_lt_of_le (by simpa using hi1) (Nat.min_le_left _ _)),
        List.getElem?_eq_getElem (lt_of_lt_of_le (by simpa using hi1) (Nat.min_le_right _ _))]
  change Primrec (fun p : List ℤ × List ℤ => List.zipWith (· * ·) p.1 p.2)
  rw [h]
  have hmin : Primrec (fun p : List ℤ × List ℤ => min p.1.length p.2.length) := by
    have : (fun p : List ℤ × List ℤ => min p.1.length p.2.length) =
        fun p => if p.1.length ≤ p.2.length then p.1.length else p.2.length := by
      funext p; simp [min_def]
    rw [this]
    exact Primrec.ite (PrimrecRel.comp Primrec.nat_le (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd))
      (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)
  have hgetD1 : Primrec (fun q : (List ℤ × List ℤ) × ℕ => (q.1.1[q.2]?).getD 0) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const 0)
  have hgetD2 : Primrec (fun q : (List ℤ × List ℤ) × ℕ => (q.1.2[q.2]?).getD 0) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const 0)
  exact Primrec.list_map (Primrec.list_range.comp hmin) (primrec_int_mul.comp hgetD1 hgetD2)

private lemma primrec_recurrenceStep :
    Primrec₂ SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep := by
  unfold SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep
  change Primrec (fun p : List ℤ × List ℤ => p.2.tail ++ [(List.zipWith (· * ·) p.1 p.2).sum])
  exact Primrec.list_append.comp
    (Primrec.list_tail.comp Primrec.snd)
    (Primrec.list_cons.comp (primrec_list_sum_int.comp primrec_list_zipWith_mul) (Primrec.const []))

private lemma primrec_list_headD : Primrec (fun l : List ℤ => l.headD 0) := by
  have h : (fun l : List ℤ => l.headD 0) = fun l => (l[0]?).getD 0 := by
    funext l; cases l <;> rfl
  rw [h]
  exact Primrec.option_getD.comp
    (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0)) (Primrec.const 0)

private lemma primrec_listRecurrence :
    Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence q.1.1 q.1.2 q.2) := by
  unfold SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence
  have hiter : Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      (SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep q.1.1)^[q.2] q.1.2) :=
    Primrec.nat_iterate Primrec.snd (Primrec.snd.comp Primrec.fst)
      (primrec_recurrenceStep.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  exact primrec_list_headD.comp hiter

private lemma list_sum_eq_fin_sum (l : List ℤ) :
    l.sum = ∑ i : Fin l.length, l[i.val] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, ih]
    simp [Fin.sum_univ_succ]

/-! ## Bridging `recSeqList` to a computable list iteration -/

private lemma recSeqList_eq_listRecurrence (c u0 : List ℤ) (k : ℕ) :
    SkolemProblem.Arithmetic.Roth.Subspace.recSeqList c u0 k =
      if c.length = 0 then 0
      else SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence
        c.reverse ((List.range c.length).map (fun i => u0.getD i 0)) k := by
  unfold SkolemProblem.Arithmetic.Roth.Subspace.recSeqList
    SkolemProblem.Arithmetic.Roth.Subspace.recSeq
    SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence
  by_cases hc : c.length = 0
  · simp [hc]
  · have hpos : 0 < c.length := Nat.pos_of_ne_zero hc
    simp only [hc, ↓reduceIte, hpos, ↓reduceDIte]
    set initL : List ℤ := (List.range c.length).map (fun i => u0.getD i 0)
    have hstate : ∀ m : ℕ,
        ((SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep c.reverse)^[m] initL).length = c.length ∧
        ∀ i : Fin c.length,
          ((SkolemProblem.Arithmetic.Roth.Subspace.recStep c.length (fun j => c.get j))^[m]
            (fun j => u0.getD j 0)) i =
          ((SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep c.reverse)^[m] initL).getD i.val 0 := by
      intro m
      induction m with
      | zero =>
        refine ⟨by simp [initL], fun i => ?_⟩
        simp [initL, List.getD_eq_getElem?_getD, i.isLt]
      | succ m ih =>
        rcases ih with ⟨hlen, hget⟩
        set wL := (SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep c.reverse)^[m] initL
        set wF := (SkolemProblem.Arithmetic.Roth.Subspace.recStep c.length (fun j => c.get j))^[m]
          (fun j => u0.getD j 0)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hlen' : (SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep c.reverse wL).length = c.length := by
          unfold SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep
          simp [hlen]
          omega
        refine ⟨hlen', fun i => ?_⟩
        change SkolemProblem.Arithmetic.Roth.Subspace.recStep c.length (fun j => c.get j) wF i =
          (SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep c.reverse wL).getD i.val 0
        rw [SkolemProblem.Arithmetic.Roth.Subspace.recStep,
          SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep]
        by_cases hi : i.val + 1 < c.length
        · simp only [hi, ↓reduceDIte]
          rw [hget ⟨i.val + 1, hi⟩]
          have htail_len : wL.tail.length = c.length - 1 := by simp [hlen]
          have hi_tail : i.val < wL.tail.length := by omega
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left hi_tail, List.getElem?_eq_getElem hi_tail,
            Option.getD_some, List.getElem_tail,
            List.getElem?_eq_getElem (by omega : i.val + 1 < wL.length), Option.getD_some]
        · simp only [hi, ↓reduceDIte]
          have htail_len : wL.tail.length = c.length - 1 := by simp [hlen]
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega : wL.tail.length ≤ i.val)]
          have hidx0 : i.val - wL.tail.length = 0 := by omega
          rw [hidx0]
          simp only [List.getElem?_cons_zero, Option.getD_some]
          have hzip_len : (List.zipWith (· * ·) c.reverse wL).length = c.length := by
            simp [hlen]
          rw [list_sum_eq_fin_sum]
          have hsum_fin : (∑ j : Fin (List.zipWith (· * ·) c.reverse wL).length,
              (List.zipWith (· * ·) c.reverse wL)[j.val]) =
              ∑ j : Fin c.length, c.get ⟨c.length - 1 - j.val, by omega⟩ * wL.get ⟨j.val, by omega⟩ := by
            refine Finset.sum_equiv (finCongr hzip_len) (by simp) (fun j _ => ?_)
            simp only [List.getElem_zipWith, List.getElem_reverse, List.get_eq_getElem]
            rfl
          rw [hsum_fin]
          rw [← Equiv.sum_comp Fin.revPerm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Fin.revPerm_apply, Fin.rev_rev, List.get_eq_getElem]
          have hgj := hget j
          have hrev_idx : (Fin.rev j).val = c.length - 1 - j.val := by
            simp only [Fin.val_rev]; omega
          rw [hgj]
          congr 1
          · simp only [hrev_idx]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j.val < wL.length),
              Option.getD_some]
    rcases hstate k with ⟨hlen, hget⟩
    have h0 := hget ⟨0, hpos⟩
    rw [h0]
    cases hl : (SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep c.reverse)^[k] initL with
    | nil => simp [hl] at hlen; omega
    | cons x xs => rfl

private lemma primrec_recSeqList :
    Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      SkolemProblem.Arithmetic.Roth.Subspace.recSeqList q.1.1 q.1.2 q.2) := by
  have h : (fun q : (List ℤ × List ℤ) × ℕ =>
      SkolemProblem.Arithmetic.Roth.Subspace.recSeqList q.1.1 q.1.2 q.2) =
      fun q => if q.1.1.length = 0 then 0
        else SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence
          q.1.1.reverse ((List.range q.1.1.length).map (fun i => (q.1.2[i]?).getD 0)) q.2 := by
    funext ⟨⟨c, u0⟩, k⟩
    rw [recSeqList_eq_listRecurrence]
    simp [List.getD_eq_getElem?_getD]
  rw [h]
  have hgetD : Primrec (fun p : ((List ℤ × List ℤ) × ℕ) × ℕ => (p.1.1.2[p.2]?).getD 0) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.const 0)
  have hinit : Primrec (fun q : (List ℤ × List ℤ) × ℕ =>
      (List.range q.1.1.length).map (fun i => (q.1.2[i]?).getD 0)) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))) hgetD
  have hrec := primrec_listRecurrence.comp
    (Primrec.pair (Primrec.pair (Primrec.list_reverse.comp (Primrec.fst.comp Primrec.fst)) hinit) Primrec.snd)
  exact Primrec.ite
    (PrimrecRel.comp Primrec.eq (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 0))
    (Primrec.const 0) hrec

private def listAbsSum (l : List ℤ) : ℕ := (l.map Int.natAbs).sum

private lemma primrec_list_sum_nat : Primrec (List.sum : List ℕ → ℕ) := by
  have h : (List.sum : List ℕ → ℕ) = fun l => List.foldr (· + ·) 0 l := by
    funext l
    induction l with
    | nil => rfl
    | cons a t ih => simp [ih]
  rw [h]
  have hstep : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => p.1 + p.2) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) hstep

private lemma primrec_listAbsSum : Primrec listAbsSum := by
  unfold listAbsSum
  exact primrec_list_sum_nat.comp (Primrec.list_map Primrec.id (primrec_int_natAbs.comp Primrec.snd))

private lemma abs_getElem_le_listAbsSum (l : List ℤ) (i : ℕ) (hi : i < l.length) :
    |l[i]| ≤ (listAbsSum l : ℤ) := by
  unfold listAbsSum
  have hmem : l[i].natAbs ∈ l.map Int.natAbs :=
    List.mem_map_of_mem (List.getElem_mem hi)
  have hle : l[i].natAbs ≤ (l.map Int.natAbs).sum := List.le_sum_of_mem hmem
  have habs : |l[i]| = (l[i].natAbs : ℤ) := Int.abs_eq_natAbs _
  rw [habs]
  exact_mod_cast hle

private lemma abs_getD_le_listAbsSum (l : List ℤ) (i : ℕ) :
    |l.getD i 0| ≤ (listAbsSum l : ℤ) := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem l 0 hi]
    exact abs_getElem_le_listAbsSum l i hi
  · rw [List.getD_eq_default l 0 (by omega)]
    simp

/-! ## Intra-file collapses for `SkolemProblem` -/

theorem skolemProblem_skolemDecidable_of_skolemZeroSet
    (hZ : SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet) :
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable := by
  rcases hZ with ⟨Z, hZcomp, hZspec⟩
  unfold SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable
  have hiff : ∀ p : List ℤ × List ℤ,
      (∃ k, SkolemProblem.Arithmetic.Roth.Subspace.recSeqList p.1 p.2 k = 0) ↔
        ((Z p).1.length ≠ 0 ∨ (Z p).2.length ≠ 0) := by
    intro p
    constructor
    · rintro ⟨k, hk⟩
      rw [hZspec p k] at hk
      rcases hk with h1 | ⟨prog, hprog, _, _⟩
      · left; exact (List.length_pos_of_mem h1).ne'
      · right; exact (List.length_pos_of_mem hprog).ne'
    · rintro (h1 | h2)
      · obtain ⟨k, hk⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero h1)
        exact ⟨k, (hZspec p k).mpr (Or.inl hk)⟩
      · obtain ⟨prog, hprog⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero h2)
        exact ⟨prog.1, (hZspec p prog.1).mpr (Or.inr ⟨prog, hprog, le_rfl, rfl⟩)⟩
  have hdec_prim : Primrec (fun q : List ℕ × List (ℕ × ℕ) =>
      decide (q.1.length ≠ 0 ∨ q.2.length ≠ 0)) := by
    have h1 : PrimrecPred (fun q : List ℕ × List (ℕ × ℕ) => q.1.length ≠ 0) :=
      (PrimrecRel.comp Primrec.eq (Primrec.list_length.comp Primrec.fst) (Primrec.const 0)).not
    have h2 : PrimrecPred (fun q : List ℕ × List (ℕ × ℕ) => q.2.length ≠ 0) :=
      (PrimrecRel.comp Primrec.eq (Primrec.list_length.comp Primrec.snd) (Primrec.const 0)).not
    exact (h1.or h2).decide
  have hcomp_dec : Computable (fun p : List ℤ × List ℤ =>
      decide ((Z p).1.length ≠ 0 ∨ (Z p).2.length ≠ 0)) :=
    hdec_prim.to_comp.comp hZcomp
  have hpred : ComputablePred (fun p : List ℤ × List ℤ =>
      decide ((Z p).1.length ≠ 0 ∨ (Z p).2.length ≠ 0) = true) :=
    ComputablePred.computable_iff.mpr ⟨_, hcomp_dec, rfl⟩
  exact hpred.of_eq fun p => by rw [decide_eq_true_eq, ← hiff p]

private def hasZeroInList (p : List ℤ × List ℤ) (l : List ℕ) : Bool :=
  l.foldr (fun k acc => cond (decide (SkolemProblem.Arithmetic.Roth.Subspace.recSeqList p.1 p.2 k = 0)) true acc) false

private lemma hasZeroInList_eq_true_iff (p : List ℤ × List ℤ) (l : List ℕ) :
    hasZeroInList p l = true ↔ ∃ k ∈ l, SkolemProblem.Arithmetic.Roth.Subspace.recSeqList p.1 p.2 k = 0 := by
  induction l with
  | nil => simp [hasZeroInList]
  | cons a t ih =>
    unfold hasZeroInList at ih ⊢
    simp only [List.foldr_cons, List.mem_cons, exists_eq_or_imp]
    cases h : decide (SkolemProblem.Arithmetic.Roth.Subspace.recSeqList p.1 p.2 a = 0)
    · have hne : SkolemProblem.Arithmetic.Roth.Subspace.recSeqList p.1 p.2 a ≠ 0 := by simpa using h
      simp only [Bool.cond_false, ih, hne, false_or]
    · have heq : SkolemProblem.Arithmetic.Roth.Subspace.recSeqList p.1 p.2 a = 0 := by simpa using h
      simp only [Bool.cond_true, heq, true_or]

private lemma primrec₂_hasZeroInList : Primrec₂ hasZeroInList := by
  unfold hasZeroInList
  have hdec : Primrec (fun r : ((List ℤ × List ℤ) × List ℕ) × (ℕ × Bool) =>
      decide (SkolemProblem.Arithmetic.Roth.Subspace.recSeqList r.1.1.1 r.1.1.2 r.2.1 = 0)) :=
    (PrimrecRel.comp Primrec.eq
      (primrec_recSeqList.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
      (Primrec.const 0)).decide
  have hstep : Primrec₂ (fun (q : (List ℤ × List ℤ) × List ℕ) (r : ℕ × Bool) =>
      cond (decide (SkolemProblem.Arithmetic.Roth.Subspace.recSeqList q.1.1 q.1.2 r.1 = 0)) true r.2) :=
    Primrec.cond hdec (Primrec.const true) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const false) hstep

private lemma skolemDecidable_of_bound (B : ℕ → ℕ → ℕ) (hBcomp : Computable₂ B)
    (hB : SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound B) :
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable := by
  unfold SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable
  let bound : List ℤ × List ℤ → ℕ := fun p => B p.1.length (listAbsSum p.1 + listAbsSum p.2)
  have hbound_comp : Computable bound :=
    hBcomp.comp
      (Primrec.list_length.comp Primrec.fst).to_comp
      (Primrec.nat_add.comp (primrec_listAbsSum.comp Primrec.fst)
        (primrec_listAbsSum.comp Primrec.snd)).to_comp
  have hcomp_bool : Computable (fun p : List ℤ × List ℤ => hasZeroInList p (List.range (bound p + 1))) :=
    primrec₂_hasZeroInList.to_comp.comp Computable.id
      ((Primrec.list_range.comp Primrec.succ).to_comp.comp hbound_comp)
  have hcomp_pred : ComputablePred (fun p : List ℤ × List ℤ =>
      hasZeroInList p (List.range (bound p + 1)) = true) :=
    ComputablePred.computable_iff.mpr ⟨_, hcomp_bool, rfl⟩
  refine hcomp_pred.of_eq fun p => ?_
  rw [hasZeroInList_eq_true_iff]
  simp only [List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    have hc : ∀ i : Fin p.1.length, |p.1.get i| ≤ (listAbsSum p.1 + listAbsSum p.2 : ℕ) := by
      intro i
      have h1 := abs_getElem_le_listAbsSum p.1 i.val i.isLt
      simp only [List.get_eq_getElem]
      have : (listAbsSum p.1 : ℤ) ≤ (listAbsSum p.1 + listAbsSum p.2 : ℕ) := by omega
      linarith
    have hu : ∀ i : Fin p.1.length, |p.2.getD i 0| ≤ (listAbsSum p.1 + listAbsSum p.2 : ℕ) := by
      intro i
      have h1 := abs_getD_le_listAbsSum p.2 i.val
      have : (listAbsSum p.2 : ℤ) ≤ (listAbsSum p.1 + listAbsSum p.2 : ℕ) := by omega
      linarith
    exact hB p.1.length (listAbsSum p.1 + listAbsSum p.2) (fun i => p.1.get i)
      (fun i => p.2.getD i 0) hc hu ⟨k, hk⟩

theorem skolemProblem_skolemDecidable_of_skolemBound
    (hB : SkolemProblem.Arithmetic.Roth.Subspace.skolemBound_explicit) :
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable :=
  skolemDecidable_of_bound _ skolemProblem_computable_skolemExplicit hB

private def filterZeros (p : List ℤ × List ℤ) (l : List ℕ) : List ℕ :=
  l.foldr (fun k acc => cond (decide (SkolemProblem.Arithmetic.Roth.Subspace.recSeqList p.1 p.2 k = 0)) (k :: acc) acc) []

private lemma mem_filterZeros (p : List ℤ × List ℤ) (l : List ℕ) (k : ℕ) :
    k ∈ filterZeros p l ↔ k ∈ l ∧ SkolemProblem.Arithmetic.Roth.Subspace.recSeqList p.1 p.2 k = 0 := by
  induction l with
  | nil => simp [filterZeros]
  | cons a t ih =>
    unfold filterZeros at ih ⊢
    simp only [List.foldr_cons, List.mem_cons]
    cases h : decide (SkolemProblem.Arithmetic.Roth.Subspace.recSeqList p.1 p.2 a = 0)
    · have hne : SkolemProblem.Arithmetic.Roth.Subspace.recSeqList p.1 p.2 a ≠ 0 := by simpa using h
      simp only [Bool.cond_false, ih]
      constructor
      · rintro ⟨hk, h0⟩; exact ⟨Or.inr hk, h0⟩
      · rintro ⟨rfl | hk, h0⟩
        · exact absurd h0 hne
        · exact ⟨hk, h0⟩
    · have heq : SkolemProblem.Arithmetic.Roth.Subspace.recSeqList p.1 p.2 a = 0 := by simpa using h
      simp only [Bool.cond_true, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hk, h0⟩)
        · exact ⟨Or.inl rfl, heq⟩
        · exact ⟨Or.inr hk, h0⟩
      · rintro ⟨rfl | hk, h0⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hk, h0⟩

private lemma skolemZeroSet_of_periodic (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ)
    (hPcomp : Computable P) (hBcomp : Computable₂ B)
    (hP : SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic P B) :
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet := by
  unfold SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet
  let bound : List ℤ × List ℤ → ℕ := fun p => B p.1.length (listAbsSum p.1 + listAbsSum p.2)
  let per : List ℤ × List ℤ → ℕ := fun p => P p.1.length
  let Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ) := fun p =>
    (filterZeros p (List.range (bound p + 1)),
     (filterZeros p ((List.range (per p)).map (fun r => bound p + 1 + r))).map (fun k => (k, per p)))
  refine ⟨Z, ?_, ?_⟩
  · have hbound_comp : Computable bound :=
      hBcomp.comp
        (Primrec.list_length.comp Primrec.fst).to_comp
        (Primrec.nat_add.comp (primrec_listAbsSum.comp Primrec.fst)
          (primrec_listAbsSum.comp Primrec.snd)).to_comp
    have hper_comp : Computable per :=
      hPcomp.comp (Primrec.list_length.comp Primrec.fst).to_comp
    have hfilt_prim : Primrec₂ filterZeros := by
      unfold filterZeros
      have hdec : Primrec (fun r : ((List ℤ × List ℤ) × List ℕ) × (ℕ × List ℕ) =>
          decide (SkolemProblem.Arithmetic.Roth.Subspace.recSeqList r.1.1.1 r.1.1.2 r.2.1 = 0)) :=
        (PrimrecRel.comp Primrec.eq
          (primrec_recSeqList.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
          (Primrec.const 0)).decide
      have hstep : Primrec₂ (fun (q : (List ℤ × List ℤ) × List ℕ) (r : ℕ × List ℕ) =>
          cond (decide (SkolemProblem.Arithmetic.Roth.Subspace.recSeqList q.1.1 q.1.2 r.1 = 0))
            (r.1 :: r.2) r.2) :=
        Primrec.cond hdec
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd)
      exact Primrec.list_foldr Primrec.snd (Primrec.const []) hstep
    have hfin_comp : Computable (fun p : List ℤ × List ℤ => (Z p).1) :=
      hfilt_prim.to_comp.comp Computable.id ((Primrec.list_range.comp Primrec.succ).to_comp.comp hbound_comp)
    have hshift_prim : Primrec (fun q : ℕ × ℕ => (List.range q.2).map (fun r => q.1 + 1 + r)) :=
      Primrec.list_map (Primrec.list_range.comp Primrec.snd)
        (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
    have hmap_pair_prim : Primrec (fun q : ℕ × List ℕ => q.2.map (fun k => (k, q.1))) :=
      Primrec.list_map Primrec.snd (Primrec.pair Primrec.snd (Primrec.fst.comp Primrec.fst))
    have hperPart_comp : Computable (fun p : List ℤ × List ℤ => (Z p).2) := by
      have hshifted : Computable (fun p : List ℤ × List ℤ => (List.range (per p)).map (fun r => bound p + 1 + r)) :=
        hshift_prim.to_comp.comp (hbound_comp.pair hper_comp)
      have hfilt_c : Computable (fun p : List ℤ × List ℤ =>
          filterZeros p ((List.range (per p)).map (fun r => bound p + 1 + r))) :=
        hfilt_prim.to_comp.comp Computable.id hshifted
      exact hmap_pair_prim.to_comp.comp (hper_comp.pair hfilt_c)
    exact hfin_comp.pair hperPart_comp
  · intro p k
    have hc : ∀ i : Fin p.1.length, |p.1.get i| ≤ (listAbsSum p.1 + listAbsSum p.2 : ℕ) := by
      intro i
      have h1 := abs_getElem_le_listAbsSum p.1 i.val i.isLt
      simp only [List.get_eq_getElem]
      have : (listAbsSum p.1 : ℤ) ≤ (listAbsSum p.1 + listAbsSum p.2 : ℕ) := by omega
      linarith
    have hu : ∀ i : Fin p.1.length, |p.2.getD i 0| ≤ (listAbsSum p.1 + listAbsSum p.2 : ℕ) := by
      intro i
      have h1 := abs_getD_le_listAbsSum p.2 i.val
      have : (listAbsSum p.2 : ℤ) ≤ (listAbsSum p.1 + listAbsSum p.2 : ℕ) := by omega
      linarith
    have ⟨hPpos, hper⟩ := hP p.1.length (listAbsSum p.1 + listAbsSum p.2)
      (fun i => p.1.get i) (fun i => p.2.getD i 0) hc hu
    change 0 < per p at hPpos
    change SkolemProblem.Arithmetic.Roth.Subspace.ZerosPeriodicFrom
      (SkolemProblem.Arithmetic.Roth.Subspace.recSeqList p.1 p.2) (per p) (bound p) at hper
    constructor
    · intro hk0
      by_cases hle : k ≤ bound p
      · left
        dsimp only [Z]
        rw [mem_filterZeros, List.mem_range]
        exact ⟨by omega, hk0⟩
      · right
        push Not at hle
        set r := (k - (bound p + 1)) % per p
        have hr_lt : r < per p := Nat.mod_lt _ hPpos
        set k₀ := bound p + 1 + r
        have hk0_gt : bound p < k₀ := by omega
        have hmod : k % per p = k₀ % per p := by
          have hk_eq : k = bound p + 1 + (k - (bound p + 1)) := by omega
          conv_lhs => rw [hk_eq]
          rw [Nat.add_mod, Nat.add_mod (bound p + 1) r, Nat.mod_mod]
        have hk₀_zero : SkolemProblem.Arithmetic.Roth.Subspace.recSeqList p.1 p.2 k₀ = 0 :=
          (hper k k₀ hle hk0_gt hmod).mp hk0
        have hk₀_le_k : k₀ ≤ k := by
          have : r ≤ k - (bound p + 1) := Nat.mod_le _ _
          omega
        refine ⟨(k₀, per p), ?_, hk₀_le_k, hmod⟩
        dsimp only [Z]
        rw [List.mem_map]
        refine ⟨k₀, ?_, rfl⟩
        rw [mem_filterZeros, List.mem_map]
        exact ⟨⟨r, List.mem_range.mpr hr_lt, rfl⟩, hk₀_zero⟩
    · rintro (hfin | ⟨prog, hprog, hle, hmod⟩)
      · dsimp only [Z] at hfin
        exact (mem_filterZeros _ _ _).mp hfin |>.2
      · dsimp only [Z] at hprog
        rw [List.mem_map] at hprog
        rcases hprog with ⟨k₀, hk₀_mem, rfl⟩
        rw [mem_filterZeros, List.mem_map] at hk₀_mem
        rcases hk₀_mem with ⟨⟨r, _, rfl⟩, hk₀_zero⟩
        have hk₀_gt : bound p < bound p + 1 + r := by omega
        have hk_gt : bound p < k := by omega
        exact (hper k (bound p + 1 + r) hk_gt hk₀_gt hmod).mpr hk₀_zero

theorem skolemProblem_skolemZeroSet_of_skolemZerosPeriodic
    (hP : SkolemProblem.Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit) :
    SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet :=
  skolemZeroSet_of_periodic _ _ primrec_skolemPeriod.to_comp
    skolemProblem_computable_skolemExplicit hP

/-! ## Bridging `listRecurrence` to `IsSimpleRecurrence` -/

private lemma recurrenceStep_length (a w : List ℤ) (ha : 0 < a.length) (hw : w.length = a.length) :
    (SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep a w).length = a.length := by
  unfold SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep
  simp [hw]
  omega

private lemma recurrenceStep_iter_length (a init : List ℤ) (ha : 0 < a.length)
    (hinit : init.length = a.length) (m : ℕ) :
    ((SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep a)^[m] init).length = a.length := by
  induction m with
  | zero => exact hinit
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact recurrenceStep_length a _ ha ih

private lemma listRecurrence_getElem (a init : List ℤ) (ha : 0 < a.length)
    (hinit : init.length = a.length) :
    ∀ (i : ℕ) (_hi : i < a.length) (m : ℕ),
      ((SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep a)^[m] init).getD i 0 =
        SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence a init (m + i) := by
  intro i
  induction i with
  | zero =>
    intro _ m
    unfold SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence
    simp only [add_zero]
    have hlen := recurrenceStep_iter_length a init ha hinit m
    cases hl : (SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep a)^[m] init with
    | nil => simp [hl] at hlen; omega
    | cons x xs => rfl
  | succ i ih =>
    intro hi m
    have hlen := recurrenceStep_iter_length a init ha hinit m
    have hstep : ((SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep a)^[m + 1] init).getD i 0 =
        ((SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep a)^[m] init).getD (i + 1) 0 := by
      rw [Function.iterate_succ_apply']
      set w := (SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep a)^[m] init
      unfold SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep
      have htail_len : w.tail.length = a.length - 1 := by simp [hlen]
      have hi_tail : i < w.tail.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi_tail,
        List.getElem?_eq_getElem hi_tail, Option.getD_some, List.getElem_tail]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i + 1 < w.length),
        Option.getD_some]
    rw [← hstep, ih (by omega) (m + 1)]
    congr 1
    omega

private lemma isLinearRecurrence_listRecurrence (a init : List ℤ) (hinit : init.length = a.length) :
    SkolemProblem.Arithmetic.Roth.Subspace.IsLinearRecurrence (fun i : Fin a.length => a.get i)
      (SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence a init) := by
  intro m
  by_cases ha : a.length = 0
  · have ha0 : a = [] := List.eq_nil_of_length_eq_zero ha
    have hi0 : init = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha0; subst hi0
    have hzero : ∀ n, SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence [] [] n = 0 := by
      intro n
      unfold SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence
      cases n with
      | zero => rfl
      | succ k =>
        have h1 : ∀ j, ((SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep [])^[j + 1] []) = [0] := by
          intro j
          induction j with
          | zero => simp [SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep]
          | succ r ihr =>
            rw [Function.iterate_succ_apply', ihr]
            rfl
        rw [h1 k]
        rfl
    simp [hzero]
  · have hpos : 0 < a.length := Nat.pos_of_ne_zero ha
    have hlen := recurrenceStep_iter_length a init hpos hinit m
    set w := (SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep a)^[m] init
    have hlast := listRecurrence_getElem a init hpos hinit (a.length - 1) (by omega) (m + 1)
    have hidx : m + 1 + (a.length - 1) = m + a.length := by omega
    rw [hidx] at hlast
    rw [← hlast, Function.iterate_succ_apply']
    change (SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep a w).getD (a.length - 1) 0 = _
    unfold SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep
    have htail_len : w.tail.length = a.length - 1 := by simp [hlen]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : w.tail.length ≤ a.length - 1)]
    have hsub0 : a.length - 1 - w.tail.length = 0 := by omega
    rw [hsub0]
    simp only [List.getElem?_cons_zero, Option.getD_some]
    have hzip_len : (List.zipWith (· * ·) a w).length = a.length := by simp [hlen]
    rw [list_sum_eq_fin_sum]
    refine Finset.sum_equiv (finCongr hzip_len) (by simp) (fun i _ => ?_)
    simp only [List.getElem_zipWith, finCongr_apply, Fin.val_cast, List.get_eq_getElem]
    congr 1
    have hget := listRecurrence_getElem a init hpos hinit i.val (by omega) m
    rw [← hget, List.getD_eq_getElem w 0 (by omega)]

private lemma isSimpleRecurrence_of_isSimpleList (a init : List ℤ)
    (hS : SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleList a init) :
    SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleRecurrence a.length
      (listAbsSum a + listAbsSum init) (fun i : Fin a.length => a.get i)
      (SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence a init) := by
  refine ⟨isLinearRecurrence_listRecurrence a init hS.1, hS.2.1, hS.2.2, ?_, ?_⟩
  · intro i
    have h1 := abs_getElem_le_listAbsSum a i.val i.isLt
    simp only [List.get_eq_getElem]
    have : (listAbsSum a : ℤ) ≤ (listAbsSum a + listAbsSum init : ℕ) := by omega
    linarith
  · intro i hi
    have hpos : 0 < a.length := by omega
    have hget := listRecurrence_getElem a init hpos hS.1 i hi 0
    simp only [Function.iterate_zero_apply, zero_add] at hget
    rw [← hget]
    have h1 := abs_getD_le_listAbsSum init i
    have : (listAbsSum init : ℤ) ≤ (listAbsSum a + listAbsSum init : ℕ) := by omega
    linarith

private lemma positivityDecision_of_finite (N : ℕ → ℕ → ℕ) (hNprim : Primrec₂ N)
    (hFin : SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith N) :
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision := by
  unfold SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision
  let bound : List ℤ × List ℤ → ℕ := fun p => N p.1.length (listAbsSum p.1 + listAbsSum p.2)
  let f : List ℤ × List ℤ → Bool := fun p =>
    (List.range (bound p + 1)).foldr
      (fun m acc => cond (decide (0 ≤ SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence p.1 p.2 m)) acc false)
      true
  refine ⟨f, ?_, ?_⟩
  · have hbound_prim : Primrec bound :=
      hNprim.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.nat_add.comp (primrec_listAbsSum.comp Primrec.fst)
          (primrec_listAbsSum.comp Primrec.snd))
    have hdec : Primrec (fun r : (List ℤ × List ℤ) × (ℕ × Bool) =>
        decide (0 ≤ SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence r.1.1 r.1.2 r.2.1)) :=
      (primrec_int_nonneg.comp
        (primrec_listRecurrence.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))).decide
    have hstep : Primrec₂ (fun (p : List ℤ × List ℤ) (r : ℕ × Bool) =>
        cond (decide (0 ≤ SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence p.1 p.2 r.1)) r.2 false) :=
      Primrec.cond hdec (Primrec.snd.comp Primrec.snd) (Primrec.const false)
    exact (Primrec.list_foldr (Primrec.list_range.comp (Primrec.succ.comp hbound_prim))
      (Primrec.const true) hstep).to_comp
  · intro a init hS
    have hfold_iff : ∀ l : List ℕ,
        (l.foldr (fun m acc => cond (decide (0 ≤ SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence a init m)) acc false) true = true) ↔
          ∀ m ∈ l, 0 ≤ SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence a init m := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp, ← ih]
        cases h : decide (0 ≤ SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence a init x)
        · have hne : ¬ (0 ≤ SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence a init x) := by simpa using h
          simp [hne]
        · have heq : 0 ≤ SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence a init x := by simpa using h
          simp [heq]
    dsimp only [f]
    rw [hfold_iff]
    constructor
    · intro hle
      have hfin := hFin a.length (listAbsSum a + listAbsSum init)
        (fun i => a.get i) (SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence a init)
        (isSimpleRecurrence_of_isSimpleList a init hS)
      apply hfin
      intro m hm
      exact hle m (List.mem_range.mpr (Nat.lt_succ_of_le hm))
    · intro hall m _
      exact hall m

theorem skolemProblem_positivityDecision_of_positivityExplicit
    (hP : SkolemProblem.Arithmetic.Roth.Subspace.positivity_explicit) :
    SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision :=
  positivityDecision_of_finite _ primrec_signsExplicit hP.2

theorem skolemProblem_statement_of_three_core
    (hB : SkolemProblem.Arithmetic.Roth.Subspace.skolemBound_explicit)
    (hP : SkolemProblem.Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit)
    (hPos : SkolemProblem.Arithmetic.Roth.Subspace.positivity_explicit) :
    SkolemProblem.Statement :=
  ⟨skolemProblem_skolemDecidable_of_skolemBound hB,
   skolemProblem_skolemZeroSet_of_skolemZerosPeriodic hP,
   hB,
   skolemProblem_computable_skolemExplicit,
   skolemProblem_positivityDecision_of_positivityExplicit hPos,
   hP,
   hPos⟩

/-! ## Cross-file reduction: `SkolemProblem.Statement → SkolemPositivity.ultimatePositivitySimple` -/

private lemma ultimatePositivitySimple_of_positivityDecision_and_threshold
    (hDec : SkolemProblem.Arithmetic.Roth.Subspace.positivityDecision)
    (N : ℕ → ℕ → ℕ) (hNprim : Primrec₂ N)
    (hThresh : SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith N) :
    SkolemPositivity.Arithmetic.Roth.Positivity.ultimatePositivitySimple := by
  obtain ⟨f, hf_comp, hf_spec⟩ := hDec
  let bound : List ℤ × List ℤ → ℕ := fun p => N p.1.length (listAbsSum p.1 + listAbsSum p.2)
  let shift : List ℤ × List ℤ → List ℤ × List ℤ := fun p =>
    (p.1, (SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep p.1)^[bound p] p.2)
  let g : List ℤ × List ℤ → Bool := fun p =>
    cond (decide (p.1.length = 0)) true (f (shift p))
  refine ⟨g, ?_, ?_⟩
  · have hbound_prim : Primrec bound :=
      hNprim.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.nat_add.comp (primrec_listAbsSum.comp Primrec.fst)
          (primrec_listAbsSum.comp Primrec.snd))
    have hiter_prim : Primrec (fun p : List ℤ × List ℤ =>
        (SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep p.1)^[bound p] p.2) :=
      Primrec.nat_iterate hbound_prim Primrec.snd
        (primrec_recurrenceStep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    have hshift_comp : Computable shift := (Primrec.fst.pair hiter_prim).to_comp
    have hfg : Computable (fun p => f (shift p)) := hf_comp.comp hshift_comp
    have hcond : Computable (fun p : List ℤ × List ℤ => decide (p.1.length = 0)) :=
      ((PrimrecRel.comp Primrec.eq (Primrec.list_length.comp Primrec.fst) (Primrec.const 0)).decide).to_comp
    exact Computable.cond hcond (Computable.const true) hfg
  · intro a init hS
    have hS' : SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleList a init := (isSimpleList_iff a init).mpr hS
    by_cases ha : a.length = 0
    · dsimp only [g]
      simp only [ha, decide_true, Bool.cond_true, true_iff]
      have ha0 : a = [] := List.eq_nil_of_length_eq_zero ha
      have hi0 : init = [] := List.eq_nil_of_length_eq_zero (by have := hS'.1; omega)
      subst ha0; subst hi0
      refine Filter.Eventually.of_forall fun m => ?_
      rw [← listRecurrence_eq]
      have hlin := isLinearRecurrence_listRecurrence [] [] rfl m
      simp at hlin
      omega
    · dsimp only [g]
      simp only [ha, decide_false, Bool.cond_false]
      have hpos : 0 < a.length := Nat.pos_of_ne_zero ha
      have hS_shift : SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleList a
          ((SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep a)^[bound (a, init)] init) :=
        ⟨recurrenceStep_iter_length a init hpos hS'.1 (bound (a, init)), hS'.2.1, hS'.2.2⟩
      dsimp only [shift]
      rw [hf_spec a _ hS_shift]
      have hshift_eq : ∀ m,
          SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence a
            ((SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep a)^[bound (a, init)] init) m =
          SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence a init (m + bound (a, init)) := by
        intro m
        unfold SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence
        rw [← Function.iterate_add_apply]
      simp_rw [hshift_eq, ← listRecurrence_eq]
      constructor
      · intro hall
        rw [Filter.eventually_atTop]
        refine ⟨bound (a, init), fun m hm => ?_⟩
        have hsub : m - bound (a, init) + bound (a, init) = m := Nat.sub_add_cancel hm
        rw [← hsub]
        exact hall (m - bound (a, init))
      · intro hev m
        have ht := hThresh a.length (listAbsSum a + listAbsSum init)
          (fun i => a.get i) (SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence a init)
          (isSimpleRecurrence_of_isSimpleList a init hS') hev
        exact ht (m + bound (a, init)) (Nat.le_add_left _ _)

theorem skolemPositivity_ultimatePositivitySimple_of_skolemProblem
    (h : SkolemProblem.Statement) :
    SkolemPositivity.Arithmetic.Roth.Positivity.ultimatePositivitySimple :=
  ultimatePositivitySimple_of_positivityDecision_and_threshold h.2.2.2.2.1 _
    primrec_signsExplicit h.2.2.2.2.2.2.1

/-! ## Intra-file collapses for `SkolemPositivity` -/

theorem skolemPositivity_stableOrOscillating_of_tame
    (hTame : SkolemPositivity.Arithmetic.Roth.Positivity.PositivityTame) :
    SkolemPositivity.Arithmetic.Roth.Positivity.PositivityStableOrOscillating := by
  rcases hTame with ⟨⟨N, N', hN, hN', hDich⟩, ⟨f, hf, hfspec⟩, ⟨g, hg, hgspec⟩⟩
  have hweaken : ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → Polynomial ℂ),
      (SkolemPositivity.Arithmetic.Roth.Positivity.IsStableClass β Q ∨
        SkolemPositivity.Arithmetic.Roth.Positivity.IsOscillatingClass β Q) →
      SkolemPositivity.Arithmetic.Roth.Positivity.IsTameClass β Q := by
    intro s β Q h
    rcases h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  refine ⟨⟨N, N', hN, hN', fun k H a u hrec r hr s β Q hcf hs hSO =>
      hDich k H a u hrec r hr s β Q hcf hs (hweaken s β Q hSO)⟩,
    ⟨f, hf, fun a init hrec hcs => hfspec a init hrec (fun r hr s β Q hcf hs =>
      hweaken s β Q (hcs r hr s β Q hcf hs))⟩,
    ⟨g, hg, fun a init hrec hcs => hgspec a init hrec (fun r hr s β Q hcf hs =>
      hweaken s β Q (hcs r hr s β Q hcf hs))⟩⟩

theorem skolemPositivity_orderFive_of_tame
    (hCount : SkolemPositivity.Arithmetic.Roth.Positivity.ClassFormCount)
    (hTame : SkolemPositivity.Arithmetic.Roth.Positivity.PositivityTame) :
    SkolemPositivity.Arithmetic.Roth.Positivity.PositivityOrderFive := by
  rcases hTame with ⟨_, ⟨f, hf, hfspec⟩, ⟨g, hg, hgspec⟩⟩
  refine ⟨f, g, hf, hg, fun a init hrec hlen => ?_⟩
  have hcs : SkolemPositivity.Arithmetic.Roth.Positivity.ClassesSatisfy
      (fun _ β Q => SkolemPositivity.Arithmetic.Roth.Positivity.IsTameClass β Q)
      a.length (SkolemPositivity.Arithmetic.Roth.Subspace.listRecurrence a init) := by
    intro r hr s β Q hcf _hs
    have hrec_seq : SkolemPositivity.Arithmetic.Roth.Positivity.IsRecurrence
        a.length (listAbsSum a + listAbsSum init) (fun i => a.get i)
        (SkolemPositivity.Arithmetic.Roth.Subspace.listRecurrence a init) := by
      refine ⟨isLinearRecurrence_listRecurrence a init hrec.1, hrec.2, ?_, ?_⟩
      · intro i
        have h1 := abs_getElem_le_listAbsSum a i.val i.isLt
        simp only [List.get_eq_getElem]
        have : (listAbsSum a : ℤ) ≤ (listAbsSum a + listAbsSum init : ℕ) := by omega
        linarith
      · intro i hi
        have hpos : 0 < a.length := by omega
        have hget := listRecurrence_getElem a init hpos hrec.1 i hi 0
        simp only [Function.iterate_zero_apply, zero_add] at hget
        rw [← listRecurrence_eq, ← hget]
        have h1 := abs_getD_le_listAbsSum init i
        have : (listAbsSum init : ℤ) ≤ (listAbsSum a + listAbsSum init : ℕ) := by omega
        linarith
    have hsum_le : ∑ i : Fin s, ((Q i).natDegree + 1) ≤ a.length :=
      hCount a.length (listAbsSum a + listAbsSum init) (fun i => a.get i)
        (SkolemPositivity.Arithmetic.Roth.Subspace.listRecurrence a init)
        hrec_seq r hr s β Q hcf
    have hdom_le : SkolemPositivity.Arithmetic.Roth.Positivity.dominantCount β Q ≤ 5 := by
      unfold SkolemPositivity.Arithmetic.Roth.Positivity.dominantCount
      calc ∑ i ∈ SkolemPositivity.Arithmetic.Roth.Positivity.dominantIndices β, ((Q i).natDegree + 1)
          ≤ ∑ i : Fin s, ((Q i).natDegree + 1) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ ≤ a.length := hsum_le
        _ ≤ 5 := hlen
    exact Or.inr (Or.inr (Or.inl hdom_le))
  exact ⟨hfspec a init hrec hcs, hgspec a init hrec hcs⟩

theorem skolemPositivity_simple_of_simpleDominant
    (hDom : SkolemPositivity.Arithmetic.Roth.Positivity.PositivitySimpleDominant)
    (hSimp : SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant) :
    SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple ∧
      SkolemPositivity.Arithmetic.Roth.Positivity.ultimatePositivitySimple := by
  rcases hDom with ⟨⟨f, hf, hfspec⟩, ⟨g, hg, hgspec⟩⟩
  refine ⟨⟨f, hf, fun a init hS => ?_⟩, ⟨g, hg, fun a init hS => ?_⟩⟩
  · obtain ⟨hrec, hcs⟩ := hSimp a init hS
    exact hfspec a init hrec hcs
  · obtain ⟨hrec, hcs⟩ := hSimp a init hS
    exact hgspec a init hrec hcs

end Reductions.Diophantine

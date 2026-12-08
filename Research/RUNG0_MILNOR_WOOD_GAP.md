# Rung 0: Genus-0 `Arithmetic.MilnorWood` → Elementary *abc* over ℚ — Gap Report

Workstream 3 (`milnor-wood-reducer`), Stage A, branch `phase2-research`.
Lean companion: [Rung0AbcSkeleton.lean](file:///home/user/alpoge-statements/Research/Rung0AbcSkeleton.lean). It has no `sorry` and no custom `axiom`, `lake build` passes, and the `#print axioms` output is in §6.

> [!IMPORTANT]
> **Scope.** Everything below comes from the Lean text in `StatementsOnly/` plus classical, published mathematics (Mason–Stothers, Thue–Siegel–Roth, Dyson/Esnault–Viehweg, Buium's p-derivations). I had no access to any external "Nov 2026" proof, theta-lift code, or shtuka paper. I do not claim to know how the hidden constants were actually produced. §4 reverse-engineers them, and every hypothesis there is labelled **[H]**. The checks in §4 are numerical consistency checks, not derivations.

---

## 0. Summary

| Question | Answer |
|---|---|
| Where does genus-0 content live in `SharpMordellConjecture.lean`? | **Not** in the Laurent-disc machine. At `g = 0`, `IsDisc` and `IsMarkedDisc` only constrain the rescaling. `PointHeightAt 0` and `MarkedHeightAt 0` are **trivially true** for `B ≥ 0` (proved in Lean). This explains why `PointHeightDiagonal` and `PairHeightWith` require `0 < g`. The genus-0 content sits in `LineHeightWith` (`diffHeight`), `DiscLe` (first conjunct), `DivisorFormsAt 0 n`/`CanonicalLe` (pluriform pairing), and `SharpMordell`/`PsiFibre` at `(γ, n) = (0, 4)`. |
| The single minimal elementary Rung-0 lemma | **Arithmetic Stepanov/Wronskian operator** `Θ(a,b) ∈ ℕ` satisfying (S0) `Θ ≠ 0`, (S1) `abc ∣ Θ·rad(abc)`, and (S2) `Θ ≤ K·a·b·c^ε`. This is the integer transcription of the Wronskian `W = ab′ − a′b` that proves Mason–Stothers over ℚ[X]. |
| Strength | Proved in Lean: Rung-0`(ε, K)` ⇒ abc`(ε/(1−ε), K^{1/(1−ε)})`, and abc`(ε, K)` ⇒ Rung-0`(ε/(1+ε), K^{1/(1+ε)})`. With `ε = 1/(n+2) ↔ 1/(n+1)` the exponent translation is **exact**. So the lemma is *equivalent* to rational abc, i.e. minimal. Both directions are also wired to `AbcInequalityRationals.Statement` with constant `tower 3 (12n+90)`. |
| Roth fingerprint `2^{2^{64}(n+1)^6 L^5}` | Consistent with **m ≍ ε⁻²·L auxiliary variables** (classical Roth count) and a log-threshold **polynomial (cubic) in m**: `E = m³L²`. The cost is polynomial in `m`, not exponential. That points to a polynomial-loss zero estimate (Dyson / Esnault–Viehweg / Faltings product theorem type), not Roth's lemma. By contrast, `ridoutExplicit` really does contain the exponential-in-m signature `(2d+4)^{24(t+1)^2+2}`. The factor `(n+1)^6 = ε⁻⁶` also appears in `EffectiveSubspace.singleBound`, so it is a shared engine invariant. |
| abc fingerprint `tower₃(12n+90)` | `log₂log₂log₂ K = 12(n+1) + 78`. The additive height constant is `log K ≈ 2^{2^{12/ε+78}}`: three exponentials applied to a quantity **linear in 1/ε**, with slope 12 bits per unit of `1/ε`. The same shape appears in `AbcInequalityFields` (`InequalityFixedDegree`: `tower₂(2^{16}(t+2))` additive, slope `2^{16}`). [H1]: feeding EffectiveRoth with `ε_Roth = 4^{−1/ε}` reproduces slope `12 = 6·2` exactly and the intercept to within about 2–10 bits for `n ≤ 11`. |
| Missing step for naive `d/dX` over ℤ | **`Der(ℤ, M) = 0`** (proved in Lean): no additive Leibniz operator exists on ℤ. Each partial substitute breaks one of Mason's four properties. Arithmetic derivative: not additive. Fermat quotient `δ_p`: only one prime at a time, non-additive, and archimedean blow-up `|x|^p`. Hasse/divided powers on ℤ[X]: archimedean growth `2^{deg}` instead of the drop `deg − 1`. The missing ingredient is an **operator that contracts at the archimedean place** (the "−1") **while dropping multiplicity by exactly one at every prime simultaneously**. |

---

## 1. Specializing `Arithmetic.MilnorWood` to `g = 0`, `F = ℚ`, `(ℙ¹; ∞; 0, 1, λ)`

All references are to [SharpMordellConjecture.lean](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean).

### 1.1 The pointed affine line inside ℚ⸨X⸩

`IsPointedCurve g A` ([L44–45](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L44-L45)) requires: `A` is smooth, every `f ∈ A` has `ord f ≤ 0`, and the Weierstrass gap set has `encard = g`. At `g = 0` there are no gaps, so some `t ∈ A` has `ord t = −1`. Then `A = F[t]`, with `t = X⁻¹ + c₀ + c₁X + …`: the affine line `ℙ¹ ∖ {x}`, where `X` is a formal parameter at `x = ∞`.

### 1.2 The Laurent-disc machine is vacuous at `g = 0` (formal)

`IsDisc g v ι μ` ([L47–50](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L47-L50)) and `IsMarkedDisc g χ v ι μ` ([L144–147](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L144-L147)) quantify over `k ∈ Set.Icc (2g) (4g)`. At `g = 0` that set is `{0}`, and the constant `1 = ι 1` witnesses the clause, with `χᵢ(1) = 1`. Hence:

* `isMarkedDisc_zero_iff`, `isDisc_zero_iff`: `IsMarkedDisc 0 χ v ι μ ↔ μ ≠ 0 ∧ (ι rescales X ↦ μX)`.
* `markedHeightAt_zero`, `pointHeightAt_zero`: for every `ε ≥ −1` and `B ≥ 0`, `MarkedHeightAt 0 n r ε B` ([L160–163](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L160-L163)) and `PointHeightAt 0 r ε B` ([L62–64](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L62-L64)) hold. Witness: `E = F`, `ι = A.val`, all radii `μ_v = ν_v = 1`, so the Arakelov sum is `0 ≤ bound`.

So a genus-0 curve has *no* disc capacity to measure. The source is consistent with this: `PointHeightDiagonal` ([L74–75](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L74-L75)) and `PairHeightWith` ([L200–201](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L200-L201)) assume `0 < g`, and `Pair.DiscLe` ([L638–642](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L638-L642)) uses its disc conjunct only under `0 < P.C.genus`. **At `g = 0` the "ℚ⸨X⸩ disc" formulation must be replaced by root-difference heights or by pluriform pairings.**

### 1.3 Where the genus-0 content actually is

| Carrier | Lines | Genus-0 meaning |
|---|---|---|
| `LineHeightWith n r a b B` | [L391–393](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L391-L393) | `diffHeight α / [E:F] ≤ a·Σ_{l∈S} log Nl + b·log|d_F| + B`, where `α` = roots of the monic `f` cutting out `Δ` in a coordinate `u` with a pole at `x`. |
| `HeightAckermannBounds` | [L667–668](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L667-L668) | asserts `LineHeightWith n s (1+1/(s+1)) (1+1/(s+1)) (ack 16 (s+5))` for all `n ≤ s`. |
| `Pair.DiscLe`, `discHeight`, `SharpMordellDisc` | [L638–642](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L638-L642), [L727](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L727), [L731–733](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L731-L733) | At genus 0, only the first (`diffHeight`) conjunct is active. |
| `CanonicalLe`, `IsLogarithmic`, `mass` | [L436–441](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L436-L441), [L413–414](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L413-L414), [L426–427](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L426-L427) | Pairing against pluricanonical forms with poles on `Δ`. |
| `DivisorFormsAt 0 n` | [L582–583](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L582-L583), used at [L592–594](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L592-L594) (`nestedBound 24 s + 4s`) and [L676–678](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L676-L678) (`ack 16 (s+5) + 4s`) | genus 0, `2 ≤ n ≤ s`. |
| `SharpMordell`, `PsiFibre`, `Pair.conductor` | [L624–626](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L624-L626), [L628](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L628), [L619–620](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L619-L620) | `(γ, n) = (0, 4)`: `P.degree = 3`, i.e. the λ-line `M̄_{0,4}`. |

**Dictionary for `a + b = c` (coprime, positive).** Take the pair `P = (ℙ¹_ℚ, x = ∞, Δ = {0, 1, λ})` with `λ = a/c`, so `1 − λ = b/c`.

* `IsPolynomial u f` ([L349–350](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L349-L350)): `u = z`, `f = X(X−1)(X−λ)`, and `α = (0, 1, λ)`.
* `diffHeight α` ([L27](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L27)) is Mathlib's **projective** height of the 9-vector `(αᵢ − αⱼ)`. It equals `h([1 : λ : 1−λ]) = h([c : a : b]) = log c`, because `gcd(a,b,c) = 1`. It is invariant under `u ↦ αu + β`.
* `IsGoodAt` ([L344](file:///home/user/alpoge-statements/StatementsOnly/SharpMordellConjecture.lean#L344)): étale reduction of `{∞, 0, 1, λ}` at `p` holds iff the four points stay distinct mod `p`, iff `p ∤ abc`. So the minimal `S` is `{p ∣ abc}` and `Σ_{p∈S} log p = log rad(abc)`. Also `log|d_ℚ| = 0`.
* Hence **`LineHeightWith 3 1 (1+ε) (1+ε) B` at `F = E = ℚ` is exactly `LogAbcOverQ ε B`**. This is a pen-and-paper dictionary: formalizing it would require building `ℙ¹_ℚ` as a `SmoothCurve` together with its étale models, which I did not do. What Lean does prove is `LogAbcOverQ ε B ⇔ TextbookAbcOverQ ε e^B` (`textbookAbcOverQ_iff_log`). Consequence: `HeightAckermannBounds` gives rational abc with `ε = 1/(s+1)` (`s ≥ 3`) and `K = exp(ack 16 (s+5))`. That is astronomically weaker than `tower₃(12n+90)`, so `AbcInequalityRationals` is a separate and much sharper claim.
* `Pair.conductor` at `F = ℚ` is `log rad(abc)`. The ψ-class on `M̄_{0,4} ≅ ℙ¹` has degree 1, so `h_ψ(λ) = h(λ) + O(1)`. Therefore `SharpMordell(γ=0, n=4)` is ineffective rational abc.

**Pluriform view (`CanonicalLe` at g = 0).** Elements of `pluriforms Δ m` are `η = Q(z)·dz^{⊗m}/(z(z−1)(z−λ))^m`, with `deg Q ≤ m` so that `η` is regular at `x = ∞`. In the parameter `X = 1/z` at `x`:

`η = (−1)^m·X^{m}Q(1/X)·dX^{⊗m}/((1−X)(1−λX))^m`,

so the value at `x` is `a = (−1)^m·q_m`, where `q_m` is the top coefficient of `Q`. The archimedean condition `mass ≤ 1` requires `∫|η|^{2/m} < ∞`. An order-`m` pole gives `|z|^{−2}d²z`, which diverges logarithmically. So at the archimedean places the admissible `η` lie in `H⁰(ℙ¹, mK + (m−1)Δ)`, which has degree `m − 3 = m(1 − 3/m)`. At the finite places `IsLogarithmic` allows full log poles `(du/u)^{⊗m}`. **[H0]** This archimedean/finite asymmetry is a natural source of a `(1 + O(1/m))` loss, i.e. `ε ≍ 1/m` in a pluriform approach. I have not verified this beyond the degree count.

---

## 2. The Rung-0 elementary lemma

### 2.1 The function-field model (proved: Mason–Stothers, in Mathlib)

For coprime `a + b + c = 0` in `k[X]` (char 0), put `W = W(a,b) = ab′ − a′b` (`Polynomial.wronskian`). Mason's proof uses four properties:

| | Property of `W` | Property of `d/dX` it uses |
|---|---|---|
| (M0) | `W ≠ 0` unless `a′ = b′ = c′ = 0` | the kernel of `d/dX` is the constants (char 0) |
| (M1) | `divRadical(abc) ∣ W`, i.e. `π^{e−1} ∣ W` whenever `π^e ∥ abc` | **Leibniz**: `π^e ∣ f ⇒ π^{e−1} ∣ f′` |
| (M1′) | `W(a,b) = W(b,c) = W(c,a)` (needed to get the `c` part of M1) | **additivity**: `c′ = −a′ − b′` |
| (M2) | `deg W ≤ deg a + deg b − 1` | **contraction at ∞**: `deg f′ = deg f − 1` |

Then `deg(abc) − deg rad(abc) = deg divRadical(abc) ≤ deg W ≤ deg a + deg b − 1`, so `deg c ≤ deg rad(abc) − 1`.

In log-form language, with `λ = −a/b`: `dλ/(λ(1−λ)) = ±W/(ac)·dX`, where the sign depends on the convention `a + b = c` vs `a + b + c = 0`. So `W` is the pullback of the generator of `Ω¹_{ℙ¹}(log{0,1,∞})` (degree `−2 + 3 = 1`) along `λ : ℙ¹_X → ℙ¹_λ`. Mason's inequality is the degree comparison `deg λ^*Ω(log) ≤ deg Ω_{ℙ¹_X}(log λ⁻¹{0,1,∞})`. This is the function-field `SharpMordell(0,4)` with `ε = 0` and constant `−1`, and the λ-line is precisely `PsiFibre`.

Lean: `polynomial_wronskian_interface` proves (M1), (M1′) and (M2) for any field, and `functionField_rung0` restates Mathlib's `Polynomial.abc` over ℚ[X].

### 2.2 The integer transcription (the Rung-0 lemma)

> **Definition (`ArithmeticStepanovOperator ε K`, `ElementaryGenusZeroMilnorWood ε K`).** There is `Θ : ℕ × ℕ → ℕ` such that for all coprime `a, b > 0`, with `c = a + b`:
> * **(S0)** `Θ(a,b) ≠ 0`;
> * **(S1)** `a·b·c ∣ Θ(a,b)·rad(abc)`, i.e. `v_p(Θ) ≥ v_p(abc) − 1` at every prime;
> * **(S2)** `Θ(a,b) ≤ K·a·b·c^ε`.

The model `ℚ[X]` ↔ ℤ correspondence: the place `∞` of `k(X)` ↔ `|·|_∞`; `deg` ↔ `log`; irreducible `π` ↔ prime `p`; `W` ↔ `Θ`; and the "−1" in (M2) ↔ the "`+ε log c + log K`" in (S2). As in Mason, (S0) is independent of (S1), since `Θ = 0` satisfies (S1).

### 2.3 Theorems (all in Lean, no `sorry`)

**(i) Rung 0 ⇒ abc** (`textbookAbc_of_elementary`, for `ε < 1`). From (S1), `abc ≤ Θ·r` with `r = rad(abc)`. From (S2), `abc ≤ K·ab·c^ε·r`. Divide by `ab` to get `c ≤ K c^ε r`, so `c^{1−ε} ≤ K r` and

`c ≤ K^{1/(1−ε)} · r^{1/(1−ε)} = K^{1/(1−ε)} · r^{1 + ε/(1−ε)}`.

**(ii) abc ⇒ Rung 0** (`elementary_of_textbookAbc`, for `ε ≥ 0`, `K ≥ 0`). Take `Θ := abc / rad(abc)`. From `c ≤ K r^{1+ε}` we get `c^{1/(1+ε)} ≤ K^{1/(1+ε)} r`. Hence

`Θ = ab·c^{1/(1+ε)}·c^{ε/(1+ε)}/r ≤ K^{1/(1+ε)}·ab·c^{ε/(1+ε)}`.

**(iii) Exact bookkeeping.** `(1/(n+2))/(1 − 1/(n+2)) = 1/(n+1)` and `(1/(n+1))/(1 + 1/(n+1)) = 1/(n+2)` (`exponent_shift`, `exponent_shift'`). So:

* `abcInequalityRationals_of_rung0`: `(∀ n, Rung0(1/(n+2), √tower₃(12n+90))) → AbcInequalityRationals.Statement`, using `K^{(n+2)/(n+1)} ≤ K² = tower₃(12n+90)`.
* `rung0_of_abcInequalityRationals`: `AbcInequalityRationals.Statement → ∀ n, Rung0(1/(n+2), tower₃(12n+90)^{(n+1)/(n+2)})`.
* `textbookAbcOverQ_iff_naturalInequalityAt` is `Iff.rfl`: the statement shape matches `StatementsOnly` definitionally, and nothing in `StatementsOnly/` was modified.

> [!WARNING]
> **Minimality cuts both ways.** By (ii), the Rung-0 interface carries *exactly* the content of abc. A Stage-B attempt is only non-tautological if `Θ` is produced by a mechanism that does not already know `rad(abc)`. §3 lists the extra structural axioms (Θ4–Θ6) that rule out the tautological witness `abc/rad(abc)`.

---

## 3. The exact missing step: why `d^k/dX^k` over ℤ fails, and what must replace it

### 3.1 The formal obstruction

`int_derivation_eq_zero`: if `D : ℤ →+ M` satisfies `D(xy) = x•Dy + y•Dx`, then `D = 0`. The proof is `D1 = D(1·1) = 2·D1`, so `D1 = 0` and `Dn = n·D1 = 0`. `derivation_int_eq_zero` is the same statement for Mathlib's `Derivation ℤ ℤ M`. **So (M1) and (M1′) cannot both hold for any nonzero operator into a ℤ-module.** The Wronskian step of Mason's proof has no literal analogue.

### 3.2 Each standard substitute fails at one identifiable property

| Substitute over ℤ | (M0) ≠ 0 | (M1) multiplicity drop | (M1′) additivity/S₃ | (M2) archimedean contraction |
|---|---|---|---|---|
| Arithmetic derivative `n′` (`p′ = 1`, Leibniz) | ✓ | ✓ `v_p(n′) ≥ v_p(n) − 1` | ✗ `(a+b)′ ≠ a′ + b′`, so the `c` part of (S1) is lost | ✗ `n′ = n·Σ e_p/p` can exceed `n` |
| Buium p-derivation / Fermat quotient `δ_p x = (x − x^p)/p` | ✓ | ✓ at **one** prime: `v_p(δ_p(p^e u)) = e − 1` for `e ≥ 1` | ✗ `δ_p(a+b) = δ_p a + δ_p b + C_p(a,b)`, where `C_p = (a^p + b^p − (a+b)^p)/p` | ✗✗ `|δ_p x| ≈ |x|^p/p`: size is **raised to the p-th power** |
| Hasse/divided-power `D^{(k)} = (1/k!)d^k/dX^k` on an auxiliary `P ∈ ℤ[X]` (Thue–Siegel–Roth) | needs a zero estimate | ✓ integral (no `p`-adic denominators) | ✓ linear | ✗ `‖D^{(k)}P‖ ≤ 2^{deg P}‖P‖`: **growth** `2^{deg}` where `ℚ[X]` has a drop `deg − k` |
| Plain `d^k/dX^k` on `ℤ[X]` | — | ✗ the factor `k!` adds `v_p(k!) ≈ k/(p−1)`: divisibility gets smeared, the denominator-loss problem | ✓ | ✗ factor `k!·2^{deg}` |

**The precise gap.** In `ℚ[X]` one operator does both jobs. It drops multiplicity by exactly one at every finite place (Leibniz), and it contracts at the infinite place by exactly one unit (`deg f′ = deg f − 1`). Additivity ties the three points `0, 1, ∞` together. Over ℤ, every known operator that drops `p`-adic multiplicity *expands* at `∞`: by `|x|^{p−1}` for `δ_p`, by `2^{deg}` for Hasse derivatives. Every additive one is zero. **No operator contracts at ∞.**

### 3.3 Axioms an "arithmetic Stepanov / shtuka operator" must satisfy

Let `Θ` be indexed by `λ = a/c ∈ ℙ¹(ℚ) ∖ {0, 1, ∞}`.

* **(Θ1) Global one-step truncation.** `v_p(Θ(λ)) ≥ v_p(abc) − 1` for **every** `p` simultaneously, including `p = 2, 3`. This is (S1).
* **(Θ2) Archimedean contraction with ε-loss.** `log|Θ(λ)|_∞ ≤ log(ab) + ε log c + log K`. This replaces the "−1" and is (S2). It is the exact quantitative content missing from all the substitutes in §3.2.
* **(Θ3) Non-degeneracy.** `Θ(λ) ≠ 0`, the analogue of "λ non-constant"/char 0. This is (S0).
* **(Θ4) Anharmonic (S₃) equivariance.** Under `λ ↦ 1−λ, 1/λ, …` (which permutes `{0, 1, ∞}`), `Θ` changes only by a unit. This replaces additivity (M1′) and makes truncation at `c` automatic.
* **(Θ5) Non-tautology / constructibility.** `Θ` comes from a uniform construction that does not use the factorization of `abc`, for example as the leading coefficient of a pluricanonical form (`CanonicalLe`) or as a product-formula-normalized local datum. Without (Θ5), `Θ = abc/rad(abc)` satisfies (Θ1)–(Θ4) whenever abc holds (Lean (ii)).
* **(Θ6) Target and product formula.** Since `Der(ℤ, M) = 0`, `Θ` must take values in a richer object than a ℤ-module derivation. Example: a family of `p`-typical data (Witt-vector/δ-ring jets, i.e. Frobenius lifts `φ_p` at each `p`) together with an archimedean datum (a flow/rescaling at `∞`), glued by a **product formula** `Σ_v log|Θ|_v = 0` (or bounded). The product formula turns the local bounds (Θ1, Θ2) into the global inequality. This is the exact interface any "absolute shtuka" proposal (Frobenius at `p` plus `ℝ_{≥1}`-flow at `∞`) must meet. Cross-reference: `Research/ABSOLUTE_SHTUKA_SYNTHESIS.md` (not modified here).

Equivalently, in Mason's log-form terms: we need an "arithmetic Kodaira–Spencer" class `λ^*(dλ/(λ(1−λ)))` along `Spec ℤ → ℙ¹_λ`, with log poles of multiplicity drop exactly one at every bad prime and archimedean norm at most `c^{−1+ε}` relative to the trivial bound.

---

## 4. Quantitative exponent fingerprints

### 4.1 EffectiveRoth: `T(d,n) = 2^{E}`, `E = 2^{64}(n+1)^6(⌊log₂(d(n+1))⌋+2)^5`

[EffectiveRoth.lean L12–20](file:///home/user/alpoge-statements/StatementsOnly/EffectiveRoth.lean#L12-L20): if `log y ≥ T(d,n)·(1 + log‖f‖₁)`, then `|α − x/y| > y^{−2−1/(n+1)}`. Write `ε = 1/(n+1)` and `L = ⌊log₂(d/ε)⌋ + 2`.

1. **Single exponential in `poly(1/ε, log d)`.** `log₂ log(threshold)` is `E = 2^{64}ε^{−6}L^5`. Roth's original lemma has index loss `~ω^{2^{−m}}`, which gives a double exponential in `m`, i.e. `2^{2^{cε^{−2}L}}` for `log y`. That shape is **excluded**. The engine has to use a zero estimate with polynomial loss in `m` (Dyson's lemma à la Esnault–Viehweg, or Faltings' product theorem).
2. **Contrast with Ridout.** `ridoutExplicit d t = 2^{((d+t+2)^{(2d+4)^{24(t+1)^2+2}} + 2)^{16000}}` ([EffectiveRidout.lean L44](file:///home/user/alpoge-statements/StatementsOnly/EffectiveRidout.lean#L44)) explicitly contains `(2d+4)^m` with **m = 24(t+1)² + 2 = 24ε⁻² + 2 variables**. That is the classical exponential-in-m, Roth's-lemma signature, and it confirms the variable count `m ∝ ε⁻²`. (`Reductions/Diophantine/RothRidout.lean` proves `rothExplicitThreshold ≤ ridoutExplicit`.)
3. **Cross-file invariant.** `EffectiveSubspace.singleBound` = `2^{(16(n+R+1))^{3n+70}(d+1)^7(t+1)^6(log₂((d+1)(t+1))+1)^7}` ([EffectiveSubspace.lean L50–51](file:///home/user/alpoge-statements/StatementsOnly/EffectiveSubspace.lean#L50-L51)) has the **same** `(t+1)^6 = ε⁻⁶`. So `ε⁻⁶` is a property of the shared engine, not of dimension 2.
4. **Canonical decomposition [H-Roth].** The classical variable count is `m ≍ ε⁻² log(d/ε)`: by Chernoff, the proportion of index-`< m(1/2 − ε)` monomials is `≤ e^{−cε²m}`, and this must beat the `d`-fold count of equations. With `m = (n+1)²L`,

   **E = m³·L² = (n+1)^6 L^5.**

   One reading: an `m`-step ladder whose gap exponent is `log₂ R ≍ m²L²`, so that the threshold is `R^m = 2^{m³L²}`. Another: Siegel's lemma in `m` variables with height `≍ m³L²` bits. The decomposition is **not unique**; for example `E = (ε⁻¹L)^5·ε⁻¹` (Bombieri–van der Poorten-type `m ≍ ε⁻¹L`) also fits. The `ε⁻⁶` shared with Subspace favours `m ∝ ε⁻²`, cubed.
5. Numbers (`log₂ E`, from the scratch script): for `d = 2`, `n = 0..7` → `71.9, 80.0, 83.5, 87.6, 89.5, 91.1, 92.5, 94.9`.

### 4.2 AbcInequalityRationals: `K = tower₃(12n+90)`

[AbcInequalityRationals.lean L28–40](file:///home/user/alpoge-statements/StatementsOnly/AbcInequalityRationals.lean#L28-L40): `c ≤ tower₃(12n+90)·rad^{1+1/(n+1)}`. Equivalently `log c ≤ (1+ε) log rad + B` with

`B = ln K = ln2 · 2^{2^{12(n+1)+78}}`, so `log₂log₂(B/ln2) = 12/ε + 78`.

1. **Shape.** The additive height constant is `tower₂(linear in 1/ε)`, and the slope is **12 bits per unit of 1/ε**. Each increment of `1/ε` multiplies `log₂ B` by `2^{12} = 4096`.
2. **Same shape elsewhere.** `AbcInequalityFields.InequalityFixedDegree` ([L76–78](file:///home/user/alpoge-statements/StatementsOnly/AbcInequalityFields.lean#L76-L78)) at `F = ℚ` has additive constant `tower₂(2^{16}(t+2))`, so `log₂ log₂ B = 2^{16}(t+2)`: also linear in `1/ε`, with slope `2^{16}`. `SharpInequalityFixedDegree` at `d = 1` has additive `2^{2^{24^{160}(n+2)^2}}`, i.e. `log₂log₂ B ≈ 2^{733.6}(n+2)²`, polynomial and far weaker. **"tower₃ of something linear in 1/ε" is the canonical output shape of the abc engine**, and the rational file has the best slope (12).
3. **[H1] Roth composition reproduces slope 12 = 6·2.** Feed the EffectiveRoth exponent with `n_R + 1 = 4^{n+1}` (`ε_Roth = 4^{−1/ε}`). Then `log₂ E = 64 + 12(n+1) + 5 log₂ L_R + …`, and `y ≤ 2^{2^E} = tower₃(log₂ E)`:

   | n | 12n+90 | log₂E (d=2) | gap (bits) |
   |---|---|---|---|
   | 0 | 90 | 87.6 | +2.4 |
   | 1 | 102 | 102.0 | −0.0 |
   | 3 | 126 | 129.3 | −3.3 |
   | 6 | 162 | 168.4 | −6.4 |
   | 11 | 222 | 231.8 | −9.8 |

   The slope matches exactly. The intercept drifts by `5 log₂ L ≈ 5 log₂(2n)`, so **this is not an exact derivation**: an exact source would need an `L`-free exponent or an `n`-dependent intercept. What [H1] predicts is a mechanism that loses ε **exponentially**, `ε_aux = 4^{−1/ε}`. One way to get that is `1/ε` iterated degree-4 (or 2×2) covering/squaring steps, each of which squares the effective multiplicity.
4. **[H2] Stepanov-dimension reading.** `K = 2^{2^{2^m}}` with `m = 12/ε + 78` levels: dimension `D = 2^m` (for example multilinear in `m` variables, or `m` doublings of vanishing multiplicity), and Siegel/height constant `B ≍ 2^D`. Then "12 Stepanov/theta doublings per unit of 1/ε" gives the slope. Numerology only: `12 = 2·6` with `6 = |S₃|` (the anharmonic group of `{0,1,∞}`) `= [PSL₂(ℤ):Γ(2)] = deg(j : X(2) → X(1))`, and `12` is also the weight of `Δ`. Through the Frey/Legendre curve, `Δ_min ≈ (abc)²/2^8` and `N ≈ rad(abc)`, which converts abc-ε into Szpiro with a factor 6.
5. **Falsifiable consequences.** [H1] predicts that any Stage-B mechanism reaching `tower₃(12n+90)` consumes Roth/Stepanov-type input at precision exponentially small in `1/ε`. [H2] predicts an auxiliary space of dimension `≈ 2^{12/ε}`. Either can be tested in `falsify_harness.py` by tracking how the auxiliary parameters must scale with `ε` on the extremal triples (Reyssat, de Weger).

---

## 5. Stage-B hooks from this workstream

1. **Candidate L1 (pluriform Rung 0).** Prove `CanonicalLe` for `(ℙ¹; ∞; 0, 1, λ)` with forms in `H⁰(mK + (m−1)Δ)`, with loss `ε ≍ 3/m` [H0]. Test: compute `Σ_v log|a_v|` numerically for explicit `Q` and extremal triples.
2. **Candidate L2 (arithmetic Wronskian with Θ4–Θ6).** Exhibit `Θ` satisfying (Θ1)–(Θ6). Test (Θ2) first on the extremal triples, where `Θ_taut = abc/rad` attains `log Θ − log(ab) = log c − log rad`, i.e. about `0.39·log c` for Reyssat (`c = 23^5`, `rad = 15042`, quality `1.6299`).
3. **Candidate L3 (Roth composition [H1]).** Derive rational abc from EffectiveRoth-type input with `ε_Roth = 4^{−1/ε}`. Falsifiable by the intercept drift in §4.2.3.

---

## 6. Lean verification record

File: [Rung0AbcSkeleton.lean](file:///home/user/alpoge-statements/Research/Rung0AbcSkeleton.lean), registered in `lakefile.toml` as `[[lean_lib]] name = "Research"`, `roots = ["Research.Rung0AbcSkeleton"]`, and added to `defaultTargets`. Explicit roots are used so that the external clones in `Research/sources/` are never compiled.

| Declaration | Content |
|---|---|
| `TextbookAbcOverQ`, `textbookAbcOverQ_iff_naturalInequalityAt` | `Iff.rfl` with `StatementsOnly`'s `NaturalInequalityAt` |
| `LogAbcOverQ`, `textbookAbcOverQ_iff_log` | `LineHeightWith`-shaped log form |
| `ArithmeticStepanovOperator`, `ElementaryGenusZeroMilnorWood` | Rung-0 lemma (S0–S2) |
| `textbookAbc_of_elementary`, `elementary_of_textbookAbc` | equivalence with exact exponents |
| `abcInequalityRationals_of_rung0`, `rung0_of_abcInequalityRationals` | link to `AbcInequalityRationals.Statement` |
| `polynomial_wronskian_interface`, `functionField_rung0` | ℚ[X] model (M1, M1′, M2), Mason–Stothers |
| `int_derivation_eq_zero`, `derivation_int_eq_zero` | `Der(ℤ, M) = 0` |
| `isMarkedDisc_zero_iff`, `isDisc_zero_iff`, `markedHeightAt_zero`, `pointHeightAt_zero` | genus-0 vacuity of the disc machine |

`lake build`: `Build completed successfully (18401 jobs)`. The Research module itself produces no Lean warnings and no `sorry`. The only message for it is lake's repo-wide advisory "imports `Mathlib` … designed for use with the module system", which also appears for every `StatementsOnly/` and `Reductions/` file.

`#print axioms` (verbatim):

```
'Research.Rung0.textbookAbcOverQ_iff_naturalInequalityAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research.Rung0.textbookAbcOverQ_iff_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research.Rung0.textbookAbc_of_elementary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research.Rung0.elementary_of_textbookAbc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research.Rung0.abcInequalityRationals_of_rung0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research.Rung0.rung0_of_abcInequalityRationals' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research.Rung0.polynomial_wronskian_interface' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research.Rung0.functionField_rung0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research.Rung0.int_derivation_eq_zero' depends on axioms: [propext, Quot.sound]
'Research.Rung0.derivation_int_eq_zero' depends on axioms: [propext, Quot.sound]
'Research.Rung0.isMarkedDisc_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research.Rung0.isDisc_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research.Rung0.markedHeightAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Research.Rung0.pointHeightAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`shasum -a 256 -c SHA256SUMS.txt`: 41/41 `OK`.

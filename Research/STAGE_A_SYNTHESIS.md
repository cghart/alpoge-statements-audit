# Stage A Synthesis — GRH Engine × Absolute Shtukas × Genus-0 `MilnorWood` → Stage B Plan

Joint synthesis: milnor-wood-reducer and coordinator. Branch phase2-research.

Inputs:
- [GRH_STEPANOV_MECHANISM.md](file:///home/user/alpoge-statements/Research/GRH_STEPANOV_MECHANISM.md) (WS1, `grh-forensics`)
- [ABSOLUTE_SHTUKA_SYNTHESIS.md](file:///home/user/alpoge-statements/Research/ABSOLUTE_SHTUKA_SYNTHESIS.md) (WS2, `shtuka-recon`)
- [RUNG0_MILNOR_WOOD_GAP.md](file:///home/user/alpoge-statements/Research/RUNG0_MILNOR_WOOD_GAP.md) and [Rung0AbcSkeleton.lean](file:///home/user/alpoge-statements/Research/Rung0AbcSkeleton.lean) (WS3, `milnor-wood-reducer`)
- [falsify_harness.py](file:///home/user/alpoge-statements/Research/falsify_harness.py) and [HARNESS_BASELINE.md](file:///home/user/alpoge-statements/Research/HARNESS_BASELINE.md) (WS4, `falsification-harness`)

> [!IMPORTANT]
> **Epistemic tags used throughout this document**
> - **[L]** Lean-checked in this repository (`lake build`, `#print axioms` showing only standard axioms).
> - **[V]** Re-verified by the synthesis author against a primary artifact, with the check described.
> - **[S]** Reported by a Stage A workstream from its primary sources, not independently re-derived here.
> - **[H]** Hypothesis or conjectural bridge. These are the only things Stage B should try to prove or falsify.

---

## 1. Executive verdict

1. **The genus-0 `MilnorWood` gap is precisely located [L].** At `g = 0` the Laurent-disc capacity machine (`IsDisc`, `IsMarkedDisc`, `PointHeightAt`, `MarkedHeightAt`) is *formally vacuous*. All genus-0 content lives in `LineHeightWith` (root-difference heights) and in the pluriform pairing `DivisorFormsAt 0 n`/`CanonicalLe`. Rational abc is *equivalent* to an elementary "arithmetic Wronskian" interface, with exact exponent bookkeeping `1/(n+2) ↔ 1/(n+1)`. The literal Mason–Stothers operator cannot exist over ℤ, because `Der(ℤ, M) = 0`.
2. **The GRH engine bypasses exactly that obstruction, structurally [V/S].** `grh-lean` never uses a global derivation. It uses *place-local* operators (a CM formal-group Frobenius congruence inside each `ℂ ≃ ℚ̄_ℓ`) applied to *one fixed global algebraic number* (a Gram determinant), and closes with the product formula (`HeightLe.nonneg_of_one`). Over ℚ none of its CM/complex-place obstructions to general ERH fire. That is the main reason the genus-0 abc gap and the GRH engine belong in the same programme.
3. **Absolute shtukas are not executable in Stage B [S].** Scholze/Aoki/Chojecki give the right *geometry*: Berkovich Gauss-point discs, étale non-collision of legs, `d log`/`Ḡ_m`, and an Arakelov degree at `κ = 0`. But they contain no quantitative height inequality, the global covers (Atlas Conj. 13.3, `Mon` Conj. 13.7) are open, and four obstructions are proved. They serve as **sanity filters** for Stage B, not as tools.
4. **Recommended Stage B primary target: genus-0 rational abc through a *per-prime local Frobenius + product-formula* interface (Candidate 1).** Run a scoping track on **dihedral (totally real S₃) ERH** (Candidate 3) and a fingerprint-only side track on **EffectiveRoth** (Candidate 2).

---

## 2. Verification ledger (what was actually re-checked)

| Item | Check performed | Result |
|---|---|---|
| `Rung0AbcSkeleton.lean` | `lake build` (18401 jobs), `#print axioms` on 14 theorems | **[L]** only `propext`, `Classical.choice`, `Quot.sound` (the `Der(ℤ)` theorems: `propext`, `Quot.sound`); no `sorry`, no custom axiom |
| `StatementsOnly/` immutability | `shasum -a 256 -c SHA256SUMS.txt` | **[V]** 41/41 OK |
| Harness baseline | `python3 Research/falsify_harness.py` | **[V]** `ALL SELF-TESTS PASSED in 0.221s` |
| `grh-lean` citations (8 sampled) | `grep` in `Research/sources/grh-lean/grh/src` | **[V]** 8/8 at the cited file:line: `nonneg_of_one` (Heights.lean:191), `star_inequality` (MainInequality.lean:87), `exists_hasNormalForm` (ThetaProducts.lean:443), `CMLattice.exists_exponent_tsum` (Exponent.lean:702), `covolume_add_index_nonneg` (TwistedLattice.lean:477), `seesaw_identity` (SeesawIdentity.lean:624), `stepanov_count` (RootLemma.lean:61), `exists_rescale_theta_eq_pow_mul_one_add_smul` (FrobeniusCongruence.lean:224) |
| `grh-lean` `HeightLe` semantics | read `Heights.lean` L1–60, L180–200 | **[V]** "the multiplier `H`, and so the bound at infinity, does not depend on `ι`, while `y ι` may; so each prime may use its own twist" |
| Shtuka sources | `grep` in `Research/sources/shtukas/*.txt` | **[V]** Chojecki Prop. 2.7 and 2.9 present (lines 342, 377); Gestalten Thm. 9.12 and the `R_{≥1}`-action (lines 3607–3673) present |
| WS1 analytic and automorphic content (seesaw chain, Theorems A–C, six ERH obstructions) | not re-derived | **[S]** |

### 2.1 Cross-workstream reconciliations (inconsistencies found)

1. **The harness's "genus-0 `IsMarkedDisc`" is a surrogate, not the Lean predicate.** `evaluate_marked_disc_g0` (`falsify_harness.py` L494–540) tests a **`k = 1`** separating-disc condition. In Lean at `g = 0`, `Set.Icc (2g) (4g) = {0}`, and `isMarkedDisc_zero_iff` **[L]** shows the clause is witnessed by the constant `1`, so the Lean predicate constrains nothing. The surrogate's `disc_h = log c − log 2` is a useful *geometric* model of the intended disc capacity (it reproduces `diffHeight − log 2`), but it is not a test of `StatementsOnly` semantics. **Action:** rename it `separating_disc_g0_surrogate` in Stage B, or document the difference.
2. **WS2's "`IsDisc` ⇒ `FormsLe` place-by-place" pairing cannot supply genus-0 content.** That argument runs through the integrality clause of `IsDisc`, which is vacuous at `g = 0` **[L]**. This is consistent with the source: genus-0 bounds are routed through `LineHeightWith` (`ack 16 (s+5)`) and `DivisorFormsAt 0 n` (`ack 16 (s+5) + 4s`), never through `PairHeightWith` (`0 < g`). WS2's reading of `+4s` as "archimedean mean-value slack × `[F:ℚ] ≤ s`" is **[H]**.
3. **The harness's "`PolarFormsLe` LHS/m exceeds log rad" is a consistency check, not evidence for abc.** `PolarFormsLe`/`CanonicalLe` assert an *upper* bound on the sum over places of `log|η_v(0)|`. Admissible forms give *lower* bounds for any valid bound `h`. Since `h_ψ(λ) = log c + O(1)` (with `log c > log rad` for high-quality triples), the measured `LHS/m` (Reyssat: `9.08` at `m = 3`, `11.42` at `m = 6`, vs `log c = 15.68`) shows the pluriform side measures the height with deficit `δ(m) := log c − LHS/m` (`= 4.26` at `m = 6`). Whether `DivisorFormsAt 0 3` is abc-strength depends on `δ(m) ≤ (C/m)·log c + O(1)` uniformly **[H0]**. That is measurable, and it is Gate G1 below.
4. **What `IsDisc` constrains, all workstreams agree [L/S].** `IsDisc`'s first clause fixes only `ord` and the leading coefficient (the linear term `μ` of a coordinate change `X = μz + O(z²)`, as WS2 notes), not a pure rescaling. WS3's Lean statement `isDisc_zero_iff` is phrased exactly in those terms, so there is no conflict.

---

## 3. The three cross-workstream discoveries

### 3.1 `grh-lean`'s engine, and why it stops at Dirichlet `L`-functions over ℚ ([S], spot-checked [V])

- **Local arithmetic vanishing without a global Frobenius.** For a CM curve with `K = ℚ(√−d)` and an inert `p`, the supersingular congruence `θ(π_p z) = θ(z)^{q_p}(1 + π_p H)` (FrobeniusCongruence.lean:224) gives the normal form `θ(ϖz) = W(z)·exp(c_ϖ Ξ(z))` (Exponent.lean:702). Coupled across the places of `E = K(ζ_{q₁})` (ThetaProducts.lean:443), this yields the ramp divisibility `(a/p^e − κ(−p^eτ))₊` (Count.lean:707). Literal finite-field Stepanov (`stepanov_count`, RootLemma.lean:61) appears only at exceptional colliding primes.
- **Archimedean matching.** Bargmann–Fock norms and Chowla–Selberg cancel `a log a`, `−a`, `−γa` and `a·Re L′/L(1,χ_K)` identically. A level prime `N` absorbs the linear excess (WS1 §3.5).
- **Amplification and closure.** An `m`-step definite/indefinite unitary theta-lift chain linked by the seesaw identity (SeesawIdentity.lean:624) gives linear gain `m·rem` against quadratic costs `O(fm²b log²b)`, so `m ≍ √x`. Hadamard bounds on a `TwistedLattice` Gram determinant are compared with the product formula (TwistedLattice.lean:477, Heights.lean:191). The baseline `h_main` cancels (`star_inequality`, MainInequality.lean:87).
- **Why it stops.** WS1's six obstructions: CM-subfield (`ℚ(∛2)` embeds in no CM field); no totally definite unitary groups at complex places; non-abelian Frobenius partner pairing; thin rational-`d` twist families for `[F:ℚ] ≥ 3`; non-abelian Colmez; abelian-only `OddSha`. `ArtinHolomorphy` is orthogonal: holomorphy is an *input* to Landau's criterion. **Over ℚ, for genus-0 abc and EffectiveRoth, none of the CM/complex-place obstructions (1, 2, 4, 5) apply.**

### 3.2 Absolute shtukas vs `Arithmetic.MilnorWood` ([S])

- **Matches.** Berkovich Gauss-point/closed-disc geometry ↔ `∀ n, v (f.coeff n) ≤ 1`. Étale non-collision discriminant of moving legs ↔ `MarkedReduction`/`HasEtaleReduction`/`diffHeight`. `d log u`/`Ḡ_m` ↔ `IsLogarithmic`/`IsIntegralForm`. Arakelov degree at `κ = 0` (Chojecki Prop. 5.11) ↔ `HeightLe`/`discHeight`.
- **Divergences.** The `ℝ_{≥1}`-flow rescales **norm exponents** `N ↦ N^t`, while `IsDisc` modifies the **spatial uniformizer**. `StatementsOnly` contains no Frobenius primitives. Chojecki proves four obstructions: fixed legs (Prop. 2.7, Thm. 5.12), Rees/twistor coboundaries (Prop. 2.9), the abelian-only `FMod` (Rem. 6.13), and resonance primes (Thm. 8.7). Atlas 13.3 and `Mon` 13.7 are open.
- **Verdict.** Do **not** formalize Gestalten in Stage B. Use Chojecki's obstructions as filters: reject any candidate whose "Frobenius" is a fixed-leg or Rees-type modification, or a single fixed localization.

### 3.3 Genus-0 synthesis ([L] and [H])

- **[L]** `markedHeightAt_zero` and `pointHeightAt_zero`: the disc machine is vacuous at `g = 0`.
- **[L]** `textbookAbc_of_elementary` and `elementary_of_textbookAbc`: abc ⇔ the arithmetic Stepanov operator (S0) `Θ ≠ 0`, (S1) `abc ∣ Θ·rad(abc)`, (S2) `Θ ≤ K·ab·c^ε`. Both are wired to `AbcInequalityRationals.Statement` (`tower₃(12n+90)`).
- **[L]** `int_derivation_eq_zero`: `Der(ℤ, M) = 0`. Mason's additivity + Leibniz step is impossible over ℤ.
- **[L]** `polynomial_wronskian_interface`: over `k[X]` the Wronskian satisfies (S1), the `S₃` symmetry, and (S2) with the "−1".
- **[H0]** Archimedean `HasUnitMass` caps pole orders at `m−1`, while finite `IsLogarithmic` allows `m`. The resulting `(1 − 3/m)` degree loss on `H⁰(mK + (m−1)Δ)` makes the natural pluriform route lose `ε ≍ 1/m`. The harness numbers are consistent with this but have not been fitted.

### 3.4 Cross-check: can the GRH mechanism bypass `Der(ℤ, M) = 0` in Rung-0 abc?

**The obstruction does not bite the GRH-type architecture, structurally.** `Der(ℤ, M) = 0` forbids a *global additive* operator. In `grh-lean`:

1. The **global object** is one fixed nonzero algebraic number, `Gram(1)`.
2. At each prime `ℓ` it is *refactored* as `Gram(1) = (|γ|^{2n′}·Gram(ξ_ι))·(|γ|^{−2})^{n′}·Z(1)/Z(ξ_ι)`, with a **prime-dependent twist** `ξ_ι`.
3. The `p`-adic size is controlled by a **local** Frobenius congruence that is never evaluated at `∞`. This sidesteps the archimedean blow-up `|δ_p x| ≈ |x|^p` of Fermat quotients (RUNG0 §3.2).
4. One archimedean multiplier `H` serves all primes, and the product formula closes.

Additivity, which Mason needs to see the third point `c`, is replaced by "*the same global number at every prime*".

**The transfer dictionary for abc [H]:**

| `grh-lean` (Dirichlet `L`, over ℚ) | Genus-0 abc (λ = a/c) |
|---|---|
| CM curve, inert `p`: supersingular, height-2 formal group, `[π_p](T) ≡ T^{q_p}` | Legendre/Frey curve `E_λ: y² = x(x−1)(x−λ)`, `p ∣ abc`: **multiplicative** reduction (Tate curve; for odd `p`, and at `p = 2` with the standard Frey normalization), height-1 formal group `Ĝ_m`, canonical Frobenius lift `[p](T) = (1+T)^p − 1` |
| ramp `(a/p^e − κ)₊`: odd powers of inert primes | **conductor exponent `f_p = 1`** for multiplicative reduction, independent of `v_p(Δ) = v_p(q_Tate) ≈ 2v_p(abc)`. This is exactly (Θ1) "multiplicity drops to one" |
| Bargmann–Fock norm + Chowla–Selberg period `Ω` + level prime `N` matching the linear term `c₁` | Faltings height `h_F(E_λ) = (1/12)·h(j(E_λ)) + O(log(2 + h(j)))` (Silverman), whose archimedean part can be large when `λ` is archimedeanly near `{0, 1, ∞}`; the matching must hold to a `(1+ε)` factor |
| amplification by `m ≍ √x` lifts, averaged over primes `n ≤ y` | pointwise control at the primes dividing **one** triple; no prime-sum averaging is available. **This is the main non-transferable step.** |
| `nonneg_of_one` product formula on `Gram(1)` | product formula on `G(λ) ∈ ℚ̄^×`. For `G ∈ ℚ` this is literally the Rung-0 interface (S1)+(S2) |

> [!CAUTION]
> Theta functions on Tate curves of Frey curves are exactly the ingredients of Mochizuki's IUT approach. Its key step was disputed by Scholze–Stix ("Why abc is still a conjecture", 2018). Kill-criterion K-SS for every Candidate-1 variant: the argument must never compare heights or `q`-parameters computed in two different "copies" of `ℝ`/`ℚ̄_p` that are identified only up to an unspecified scaling. Concretely, every local bound must refer to the **same** global `G(λ)`, as in `grh-lean`'s `HeightLe`.

---

## 4. Three Stage B candidates, ranked

| Rank | Candidate | Target | Testability | Plausibility of real progress | Lean-ready now? |
|---|---|---|---|---|---|
| 1 | Per-prime twisted Stepanov / pluriform capacity lemma | `AbcInequalityRationals` (via `Rung0AbcSkeleton`) | **High**: every local quantity is computable for the 28 triples | Low–medium (abc is famous and open; a mechanism transplant from a verified engine is new) | **Yes**: the interface theorem is provable now with no `sorry` |
| 2 | Polynomial-loss diagonal zero estimate | `EffectiveRoth` | Medium: index computations at diagonal points | Low (effective Roth has been open since 1955) | Partial |
| 3 | Dihedral ERH (totally real S₃ cubic) | `ExtendedRiemannHypothesis` (one new field class) | Medium: L-function numerics exist in the harness | **Medium–highest** (incremental extension of an engine verified in `grh-lean`) | No (needs `grh-lean` integration) |

### Candidate 1: Per-prime twisted Stepanov / pluriform capacity lemma (genus-0 abc)

**Statement C1 (interface, provable now) [to be formalized].** Let `λ = a/c`. Suppose that for every coprime triple there are a number field `E`, an element `G = G(λ) ∈ E^×` and weights `w > 0`, such that:
- **(C1-∞)** `Σ_{σ: E→ℂ} log|σG| ≤ [E:ℚ]·w·(log(ab) + ε log c + log K)`;
- **(C1-p)** for each prime `p ∣ abc` and each place `𝔭 | p`, a *`p`-local* bound gives `Σ_{𝔭|p} log|G|_𝔭 ≤ −[E:ℚ]·w·(v_p(abc) − 1)·log p`;
- **(C1-int)** `|G|_𝔭 ≤ 1` for `𝔭 ∤ abc`.

**Per-prime refactoring (matching `grh-lean`'s `HeightLe`).** (C1-p) need not be proved by bounding `|G|_𝔭` directly. At each `p` one may use a `p`-dependent algebraic refactoring `G = G_p·R_p`. The `p`-adic size of `G_p` is controlled by a `p`-local Frobenius congruence, for example the canonical lift on `Ĝ_m` of the Tate curve; the ratio `R_p` is charged to a local ratio budget. This mirrors `Gram(1) = (|γ|^{2n′}Gram(ξ_ι))·(|γ|^{−2})^{n′}·Z(1)/Z(ξ_ι)` in `covolume_add_index_nonneg` (TwistedLattice.lean:477). The non-negotiable constraint is that every place refers to the **same fixed global** `G ∈ E^×`, with one common archimedean multiplier. Otherwise the argument violates K-SS (§3.4).

Then `abc(ε/(1−ε), K^{1/(1−ε)})` follows. Proof: use absolute values normalized so that `Σ_{𝔭|p} log|G|_𝔭 = log|N_{E/ℚ}G|_p`. Apply the product formula to `N_{E/ℚ}(G) ∈ ℚ^×` and divide by `[E:ℚ]·w`; this gives exactly the inequality `c^{1−ε} ≤ K·rad(abc)` used in `textbookAbc_of_elementary`. For `E = ℚ`, `w = 1` this is the existing Lean interface, so C1 strictly generalizes it. *Lean task B0.1:* state `PerPrimeTwistedStepanov` over number fields and prove `→ TextbookAbcOverQ` (no `sorry`).

**Statement C1′ (the mathematical conjecture to attack) [H].** `G(λ)` can be taken as a Gram determinant (or Faltings-height-normalized period) of sections of `ω(log Δ)^{⊗m}` on `(ℙ¹; ∞; 0, 1, λ)` and/or theta functions of the Tate uniformization of `E_λ` at `p ∣ abc`. (C1-p) is proved from the canonical Frobenius lift of `Ĝ_m` at each `p ∣ abc`, so that `f_p = 1` produces the drop to `v_p − 1`. (C1-∞) holds with `ε ≍ 1/m` [H0].

**Falsification protocol (Python first).**
1. For each of the 28 triples and `m ∈ {3, …, 20}`, compute the deficit `δ(m) = log c − sup LHS/m` over admissible pluriforms. Extend `evaluate_polar_forms_abc` to optimize the exponents `(r₁, r₂, r₃)`.
2. Fit `δ(m) ≈ α·log c/m + β`.
3. For explicit candidate `G` constructions, compute the slack `S(G) := log|G|_∞ − log(ab) − ε log c` and check (C1-p) exactly in rational arithmetic.

**Kill criteria.**
- **K1a.** If `δ(m)/log c` does not decrease like `O(1/m)` (fitted exponent `> −0.5` over `m ≤ 20` on the top-10 quality triples), the pluriform route cannot give `(1+ε)` and C1′ is dead.
- **K1b.** If a candidate `G` violates (C1-p) at any `p ∣ abc` for any tested triple, that construction is dead.
- **K1c.** If `S(G)` grows proportionally to `log c` on the Mersenne family `1 + (2^k − 1) = 2^k` (`k ≤ 60`), the construction is dead.
- **K-SS.** See §3.4.

### Candidate 2: Polynomial-loss diagonal zero estimate (EffectiveRoth)

**Fingerprint input [L-text / H].** The exponent `E = 2^{64}(n+1)^6 L^5 = m³L²` with `m ≍ ε⁻²L` is polynomial in `m`, which excludes Roth's lemma. `ridoutExplicit` really contains the exponential signature `(2d+4)^{24(t+1)²+2}`. `ε⁻⁶` is shared with `EffectiveSubspace.singleBound` (RUNG0 §4.1).

**Statement C2 [H].** Let `α` be algebraic of degree `d`, `m = ⌈Cε⁻²L⌉`, and let `P ∈ ℤ[X₁..X_m]` be the Siegel auxiliary polynomial of index `≥ m(1/2 − ε)` at `(α, …, α)`. Then for every rational `x/y` with `log y ≥ 2^{C′m³L²}(1 + log‖f‖₁)`, some derivative of `P` of total weighted order `≤ εm` is nonzero at the **diagonal** point `(x/y, …, x/y)`, with a loss polynomial in `m`. Any such lemma must avoid the diagonal ideal `(X_i − X_j)`, because products of `(X_i − X_j)^k` vanish on the diagonal to arbitrary order. This is the precise reason classical Roth needs `m` *distinct* approximations, and why it is ineffective.

**Falsification protocol.** Use the harness's convergents for `√2`, `∛2`, `2^{1/d}`, and roots of `x^d − x − 1`. For small `m ≤ 4` and degrees `r_h ≤ 12`, compute Siegel solutions and their diagonal indices exactly (sympy).

**Kill criteria.**
- **K2a.** Diagonal index `≥ m(1/2 − ε)` for generic Siegel solutions at small parameters: the polynomial-loss claim fails.
- **K2b.** H1 (`EffectiveRoth → abc` with `ε_Roth = 4^{−1/ε}`) has a verified slope of 12 but an intercept drift of about `5 log₂(2n)` bits (RUNG0 §4.2). If the drift cannot be absorbed by any `L`-free variant, H1 is retired as numerology.

### Candidate 3: Dihedral ERH, a totally real S₃ cubic

**Statement C3 [precise target].** Let `F = ℚ[x]/(x³ − 4x − 1)` (discriminant 229 > 0, totally real, Galois group S₃; `h(ℚ(√229)) = 3`, re-checked by a reduced-form cycle count: narrow class number 3, with a unit of norm −1). Then `ζ_F(s) = ζ(s)·L(s, ψ)`, with `ψ` a cubic class-group character of the **real** quadratic field `ℚ(√229)` (so `ρ₂ = Ind ψ`). ERH for `F` is therefore GRH for one ring-class Hecke `L`-function of a real quadratic field: the smallest step beyond Dirichlet characters. The Galois closure `L` is totally real, so `E = L·K(ζ_{q₁})` is CM and WS1 Obstructions 1 and 2 do **not** fire; Obstructions 3, 5 and 6 do.

**Obstruction 4 (family size vs conductor), made precise [S/H; heuristic bookkeeping only].**
- *For `ζ_F` directly* (`[F:ℚ] = 3`), rational-`d` twists (`d ≤ X`) have analytic conductor `q ≍ X³`. The family of size `X` is **thin**: `X ≪ √q = X^{3/2}`.
- *After factoring out `ζ(s)`*, the target is the degree-2 Hecke `L`-function `L(s, ψ)` over `ℚ(√229)`. Rational-`d` twists have `q ≍ 229·d² ≍ X²`, so the family sits at the **critical boundary** `X ≍ √q = X`.
- *Quadratic CM twists over `ℚ(√229)`* (twisting `ψ` by quadratic characters of `ℚ(√229)` of norm conductor `≤ X`) give `q ≍ X`. That restores the comfortable regime `X ≫ √q = X^{1/2}`, which is the analogue of `grh-lean`'s situation.

So Obstruction 4 is *removable* for C3 by working with `L(s, ψ)` and CM twists over the real quadratic base. The cost is replacing the CM elliptic curve over `ℚ(√−d)` by CM data over `ℚ(√229)(√−d)`.

**Protocol.**
1. Classify every `grh-lean` module by whether it uses `Φ ≅ (ℤ/q₁)^×` abelianness (partner map `τ ↦ −p^eτ`, Behrend set, `OddSha`). Produce counts per directory.
2. Extend the harness with `L(s, ψ)` for `ℚ(√229)` (class-number residue and functional equation checks).

**Kill criteria.**
- **K3a.** If more than about 30% of `New/` modules depend on the cyclic structure of `Φ` and `OddSha` has no Hecke-character analogue, C3 is a multi-month project and is deferred.
- **K3b.** Any numerical failure of the `L(s, ψ)` functional equation or Euler product points to a mis-specified field or character (an infrastructure bug, not a kill).

`ArtinHolomorphy` is **explicitly deferred**. Per WS1 §5.3 it is orthogonal to Landau-type engines (Langlands automorphy territory).

---

## 5. Battle plan and go/no-go gates

| Phase | Work | Owner type | Output | Gate |
|---|---|---|---|---|
| **B0** (infra) | Lean: add `PerPrimeTwistedStepanov` (number-field product-formula interface) and prove `→ TextbookAbcOverQ` in `Research/Rung0AbcSkeleton.lean` or a sibling file listed in `lakefile.toml` `roots`. Python: rename the `k=1` surrogate; add Legendre/Frey local data (`v_p(Δ_min)`, `f_p`, Tate `q`); add pluriform exponent optimizer; add `L(s, ψ)` for `ℚ(√229)`. | 1 Lean + 1 Python | compiled interface, harness v2 | **G0:** `lake build` with zero `sorry`/custom axioms; harness self-test < 1 s; 41/41 shasum |
| **B1** (C1 numerics) | Fit `δ(m)` on 28 triples and `m ≤ 20`; test 2–3 explicit `G(λ)` constructions against (C1-∞), (C1-p), (C1-int). | Python + math | slack tables | **G1:** pass K1a–K1c for at least one construction, else stop C1′ and keep only the Lean interface |
| **B2** (C3 scoping) | Module dependency census of `grh-lean` for abelianness; `ψ`-`L`-function numerics. | forensics | census report | **G2:** K3a decides go/defer |
| **B3** (C2 side track) | Diagonal index experiments; H1 drift analysis. | Python/sympy | index tables | **G3:** K2a/K2b decide whether C2 continues |
| **B4** (proof attempt) | Only for candidates passing their gate: write the local lemma (C1-p via the `Ĝ_m` Frobenius lift) as an explicit hypothesis-free Lean statement over `ℚ_p` power series, and attempt a proof. | Lean + math | partial formal proofs | **G4:** every new `.lean` file has no `sorry` and no custom axioms; unproved steps passed as explicit hypotheses |

**Recommended allocation:** about 50% on C1 (B0, B1), about 30% on C3 scoping (B2), and about 20% on C2 (B3). Re-plan after G1 and G2.

### 5.1 Five-target triage

| Target | Status after Stage A | Stage B role | Effort |
|---|---|---|---|
| Genus-0 `MilnorWood` / `AbcInequalityRationals` | Gap located and formalized [L]; abc ⇔ the Rung-0 interface; the GRH-style per-prime bypass of `Der(ℤ,M)=0` identified [H] | **Primary track** (C1) | 50% |
| `ERH` (a): abelian `F/ℚ` | Implied by `grh-lean` (Dirichlet GRH) + Kronecker–Weber factorization `ζ_F = ∏ L(s,χ)` [S] | Engineering bridge only (port statement and glue); not research | — |
| `ERH` (b): totally real non-abelian `F` (`ℚ[x]/(x³−4x−1)`) | Obstructions 1, 2 and 4 avoidable (§4 C3); 3, 5 and 6 remain | **Scoping track** (C3) | 30% |
| `ERH` (c): general `F` with complex places (`ℚ(∛2)`) | Blocked by the CM-subfield obstruction and the absence of definite unitary groups at complex places [S] | Deferred | 0% |
| `EffectiveRoth` | Fingerprint `E = m³L²` (polynomial loss) [H]; open since 1955 | **Side track** (C2) | 20% |
| `ArtinHolomorphy` | Orthogonal to Landau/Stepanov engines (holomorphy is an input) [S] | Explicitly deferred | 0% |

---

## 6. What Stage A did *not* establish

- No new inequality toward abc, Roth or ERH was proved. Every Lean result is either a reduction/equivalence or a vacuity/obstruction theorem.
- The RUNG0 §4 exponent-fingerprint decompositions (`E = m³L²`, H1, H2) are consistency fits, not reconstructions of any hidden proof.
- WS1's analytic/automorphic architecture is **[S]**. Only the eight declaration locations and the `HeightLe` semantics were re-verified.
- The `LineHeightWith 3 1 ↔ LogAbcOverQ` dictionary (RUNG0 §1.3) is pen-and-paper. Formalizing it requires building `ℙ¹_ℚ` as a `SmoothCurve` with étale models.

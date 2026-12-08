# Stage B Verdict — Gate Sprint G0–G3 and Hard Stop

Branch `phase2-research`. Inputs: merged commits `a532124..980dfde`. The two referees were Claude Opus 5.5 High (board #18, with helpers `referee-b2` and `referee-b3`) and Codex GPT-6.2 Astra high (board #19, `/tmp/codex_referee_stageb.md`). The full verification suite was run by b2-astra-erh (board #15).

> [!IMPORTANT]
> **Epistemic tags** (as in `STAGE_A_SYNTHESIS.md`, plus one new tag)
> - **[L]** Lean-checked in this repository: `lake build`, `Audit/VerifyAxioms.lean`, with only `propext`, `Classical.choice`, `Quot.sound`.
> - **[V]** Re-verified by a referee against a primary artifact (rerun, independent recomputation, or re-derivation).
> - **[S]** Reported by a gate from its sources or tools and not independently re-run here.
> - **[H]** Hypothesis or conjecture.
> - **[EXT/unverified]** External literature or repositories, cited but not replayed. Nothing in this repository depends on them.

---

## 1. Executive verdict and hard-stop decision

**STOP after B3. Do not launch B4.** No gate produced a surviving closed-form local lemma that passes all of its kill criteria. That was the only condition under which `STAGE_B_BRIEF.md` (Hard Stop Rule 4) allowed B4.

1. **G0 passes [L].** `Research/StageBBridges.lean` proves two bridges with no proof holes and no custom axioms.
   - **B0.1:** the number-field per-prime twisted-Stepanov interface implies textbook abc and `AbcInequalityRationals.Statement`. Its `E = ℚ` specialization is *equivalent* to the Rung-0 interface.
   - **B0.2:** `DirichletGRH` (implied by `grh-lean`'s `DirichletLZerosOnLine`) implies the exact `ExtendedRiemannHypothesis` conclusion for every number field whose Dedekind zeta factors into Dirichlet `L`-functions. The factorization is proved unconditionally for `ℚ` (and fields `≃+* ℚ`). The quadratic and cyclotomic cases are reduced to the prime-by-prime splitting law.
2. **G1 is a KILL of the three tested surrogate `G(λ)`, but not of the pluriform route [V].**
   - K1a fails *as literally stated*. However, the gate's own uniform bound `δ*(m) ≤ (log c)/m + ½ log(32πm)` proves [H0] in its abc-relevant form, with an additive constant depending on `m`.
   - All three tested elements are `E = ℚ` surrogates. C1′ proper remains untested [H].
3. **G2: DEFER the direct port [V], conditional GO for scoping only.**
   - The first conjunct of K3a fires.
   - The odd-Selmer/`OddSha` replacement for non-abelian stage fields exists only in un-replayed external work [EXT/unverified].
   - K3b passes, with no infrastructure bug.
4. **G3: H1 RETIRED; C2 INCONCLUSIVE and parked [V].**
   - K2a kills only the unrestricted, small-parameter selection rule. That is the regime where Siegel's lemma is empty, and C2 already excludes it.
   - K2b retires the H1 exponent fingerprint.

---

## 2. Scoreboard

| Gate | Criterion as prescribed (Stage A §4–§5) | Raw gate result | Dual-lab qualified verdict (Opus × Astra) | Status |
|---|---|---|---|---|
| **G0 / B0.1** | Interface `PerPrimeTwistedStepanov → TextbookAbcOverQ` without `sorry` | Proved; also `↔` Rung-0 at `E = ℚ` | **PASS** | [L] |
| **G0 / B0.2** | `DirichletGRH →` abelian ERH; unconditional for `ℚ` | Proved: (a) for any factorization; (b) for `ℚ` and `F ≃+* ℚ`; quadratic and cyclotomic reduced to the splitting law | **PASS (scoped):** ERH stays conditional on `DirichletGRH`; no nontrivial quadratic or cyclotomic splitting law is discharged | [L] |
| **G1 / K1a** | `δ(m)/log c` must decay like `O(1/m)`, i.e. fitted exponent below `−0.5`, top 10, `m ≤ 20` | Top-10 log-log slope certified in `[−0.3618, −0.2263]`; positive plateau at fixed `λ` | **Literal KILL.** The criterion is mis-specified (it uses fixed-triple asymptotics in `m`). The uniform bound `δ* ≤ (log c)/m + ½ log(32πm)` **establishes [H0]** with an `O_m(1)` constant. Pluriform route **not** falsified | [V] |
| **G1 / K1b** | (C1-p) at every `p ∣ abc` | `G`: 37/137 failures. `D`: 0. `J`: 0 | `G` **KILL**. `D` and `J` **PASS** K1b. (The GATE_B1 headline wrongly folded `J`'s C1-int failure into K1b.) | [V] |
| **G1 / (C1-int)** | `|G|_𝔭 ≤ 1` at `𝔭 ∤ abc` | `G`: 0/28. `D`: 0/28. `J`: 28/28 failures (at `p ∣ H`) | `J` **KILL** | [V] |
| **G1 / K1c** | Slack `S(G)` not proportional to `+log c` on Mersenne `k ≤ 60` | Slopes `S(G) = −2.05`, `S(D) = +0.95`, `S(J) → −2.05` (in units of `log c`) | `D` **KILL** (no fixed weight rescues it); `G` and `J` PASS | [V] |
| **G1 / K-SS** | One fixed global `G`, same normalization at every place | All 3 PASS | PASS, but **trivially** for `E = ℚ` rational elements | [V] |
| **G1 overall** | Pass K1a–K1c for at least one construction | No construction passes all gates | **KILL of the 3 tested `E = ℚ` surrogates only**; C1′ untested | [V]/[H] |
| **G2 / K3a** | More than ~30% of `New/` depends on abelian `Φ`, **and** `OddSha` has no Hecke analogue ⇒ defer | Report: "GO" on the second conjunct | **DEFER.** First conjunct **fires** (Φ-action 34.6% / 37.4%; All-B 40.8% / 43.8%). Second conjunct is met only by [EXT/unverified] work. Conditional GO for scoping only if 3 external axioms are accepted | [V] + [EXT/unverified] |
| **G2 / K3b** | No failure of the `L(s,ψ)` functional equation or Euler product | 95/95 Euler factors; FE to 43–50 digits; 8 zeros | **PASS** (no infrastructure bug). Zeros and Riesz sums are numerical only | [V] |
| **G3 / K2a** | Generic Siegel solutions have diagonal index `≥ m(1/2 − ε)` ⇒ polynomial-loss claim fails | Fires at every tested `d ≥ 3` row | **KILL** of the unrestricted / min-height small-parameter rule. **INCONCLUSIVE** for asymptotic C2 | [V] |
| **G3 / K2b** | Intercept drift of H1 not absorbable by any `L`-free variant ⇒ retire H1 | `Δ(n,d) = 5 log₂(2n+4+⌊log₂d⌋) − 14 > 0` | **H1 RETIRED** as an exact fingerprint (an epistemic downgrade, not an impossibility theorem) | [V] |

---

## 3. Gate G0 — verified Lean 4 bridges (`Research/StageBBridges.lean`) [L]

The file is 739 lines, in namespace `Research.StageB`. It is registered in the `lakefile.toml` `Research` roots and verified by `Audit/VerifyAxioms.lean`, which uses an explicit `researchModules` list so that `Research/sources/` clones are never scanned. There are 31 `#print axioms` lines and every one reports `[propext, Classical.choice, Quot.sound]`.

### 3.1 B0.1 — number-field Candidate 1 implies abc

**`TwistedStepanovCertificate ε K a b`** formalizes Statement C1 for one coprime pair `(a, b)`, `c = a + b`. It consists of:
- `E : Type` with `[NumberField E]`;
- one global element `G : E` with `G ≠ 0`;
- a weight `wt > 0`;
- **(C1-∞)** `∑_{σ : E →ₐ[ℚ] ℂ} log ‖σ G‖ ≤ [E:ℚ]·wt·(log(ab) + ε log c + log K)`;
- **(C1-p)** for every prime `p ∣ abc`, a refactoring `refactor : G = localFactor p * ratio p`, which is an identity in `E` of the **same** `G`. This carries a local Frobenius bound on `∑_{𝔭∣p} log|G_p|_𝔭` and a ratio budget on `∑_{𝔭∣p} log|R_p|_𝔭`. Places are Mathlib `FinitePlace E`, and `𝔭 ∣ p` means `p ∈ 𝔭`;
- **(C1-int)** `|G|_𝔭 ≤ 1` at every finite place above no prime dividing `abc`.

**K-SS enforcement.** One fixed `E`, one `G`, one weight and one archimedean budget apply to all places. Every per-prime refactoring is an equation in `E`. As Astra notes, `G = G·1` is permitted, so `frobenius` certifies the inequality, not *how* it was proved; the mechanism belongs to C1′.

| Theorem | Content |
|---|---|
| `certificate_bound` | A certificate gives `c ≤ K·c^ε·rad(abc)`. Proof: field norm (`Algebra.norm_eq_prod_embeddings`), the finite half of the product formula (`FinitePlace.prod_eq_inv_abs_norm`), partition of places by residue characteristic, then division by `[E:ℚ]·wt` |
| `elementary_of_perPrimeTwistedStepanov` | `PerPrimeTwistedStepanov ε K → ElementaryGenusZeroMilnorWood ε K` (`K > 0`, with `W = abc/rad`) |
| `textbookAbc_of_perPrimeTwistedStepanov` | `→ TextbookAbcOverQ (ε/(1−ε)) (K^{1/(1−ε)})` (`ε < 1`, `K > 0`) |
| `abcInequalityRationals_of_perPrimeTwistedStepanov` | `ε = 1/(n+2)`, `K = √(tower 3 (12n+90))` gives `AbcInequalityRationals.Statement` |
| `perPrimeTwistedStepanov_of_elementary` | The `E = ℚ`, `G = W`, `w = 1`, `G_p = G`, `R_p = 1` specialization |
| `perPrimeTwistedStepanov_iff_elementary` | For `K > 0`, C1 `↔` the Rung-0 interface. So C1 at `E = ℚ` carries exactly the content of abc |
| `perPrimeTwistedStepanov_of_textbookAbc` | Converse from textbook abc |
| Helper lemmas | `finsum_le_sum_placesOver`, `finsum_placesOver_log_natCast` (`∑_{𝔭∣p} log|n|_𝔭 = −[E:ℚ]·v_p(n)·log p`), `sum_log_embeddings`, `finsum_log_finitePlace`, `TwistedStepanovCertificate.local_bound` |

### 3.2 B0.2 — `DirichletGRH` implies abelian ERH

| Declaration | Content |
|---|---|
| `DirichletLZerosOnLine` | Byte-for-byte copy of `grh-lean/grh/src/Statements.lean:10–12`. That statement is proved in `grh-lean` as `LFunction_eq_zero_re` [S, external]; it is not imported here |
| `DirichletGRH` | (i) An entire `Z` with `Z = (s−1)ζ(s)` on `re s > 1`; (ii) for every `χ ≠ 1`, an entire `L` equal to the Dirichlet series on `re s > 1`. In both, zeros with `re s > 0` lie on `re s = 1/2` |
| `dirichletGRH_of_dirichletLZerosOnLine` | Uses Mathlib's continuation (`LFunctionTrivChar₁ 1`, `differentiable_LFunction`) and non-vanishing on `re s ≥ 1` |
| `ERHFor F`, `erh_statement_iff_forall_erhFor` | Verbatim body of `StatementsOnly/ExtendedRiemannHypothesis.lean:8–12`; the equivalence is `Iff.rfl` |
| `erhFor_of_dirichletGRH` (a) | For any `DirichletFactorization F` (`ζ_F = ζ·∏ᵢ L(·,χᵢ)` on `re s > 1`, finitely many `χᵢ ≠ 1`), `DirichletGRH → ERHFor F` |
| `dirichletFactorizationRat`, `dirichletFactorizationOfRingEquiv` (b) | Factorization unconditional for `ℚ` and `F ≃+* ℚ` (via `Reductions.Analytic.dedekindZeta_rat_eq_riemannZeta`) |
| `erhFor_rat_of_dirichletGRH`, `erhFor_rat_of_dirichletLZerosOnLine`, `erhFor_of_ringEquiv_rat` | `ERH(ℚ)` conditional on `DirichletGRH` (or on `grh-lean`'s statement) |
| `dirichletFactorization_of_eulerFactors`, `erhFor_of_eulerFactors` | The per-prime Euler-factor identity implies the factorization. Proof: the Dedekind Euler product grouped by `residueChar`, plus Mathlib's Euler products for `ζ` and `L(·,χ)` |

**Scope qualifications (Astra and Opus).**
- Only `DirichletFactorization` is unconditional, and only for `ℚ` and `F ≃+* ℚ`. ERH itself remains **conditional on `DirichletGRH`**.
- No nontrivial quadratic or cyclotomic splitting law is discharged.
- `StatementsOnly/` keeps its 41 immutable `theorem statement : Statement := sorry` placeholders; the bridges use only the `Statement` *definitions*. Do **not** claim repository-wide zero `sorry`.
- All 1,654 constants across 33 modules verified by `Audit/VerifyAxioms.lean` use only `[propext, Classical.choice, Quot.sound]`.

---

## 4. Gate G1 — abc pluriform deficit and `G(λ)` stress test

### 4.1 Harness upgrade (`Research/falsify_harness.py`)

- `evaluate_marked_disc_g0` was renamed `separating_disc_g0_surrogate`, keeping an alias. The docstring states that it is a `k = 1` geometric surrogate, not the Lean `IsMarkedDisc` predicate (vacuous at `g = 0`, `isMarkedDisc_zero_iff` [L]).
- Frey local invariants were added: `v_p(Δ_min)`, `f_p`, `v_p(q_p)`. At odd `p ∣ abc` the reduction is multiplicative with `v = 2e` and `f = 1`. At `2`, `f₂ = 5/3/3/0/1` for `v₂(B) = 1/2/3/4/≥5`. This includes the `f₂ = 3` fix at `v₂(B) ∈ {2,3}`, which is the standard Frey table [V].
- The PARI/GP cross-check (2,182 local entries) is **[S]**: `gp` is not installed here.
- The small-`λ` quadrature was replaced by the exact star–triangle/complex-beta formula `M = π ∏ Γ(tᵢ)/Γ(1−tᵢ) · λ^{−2t₃}(1−λ)^{−2t₁}`. Opus re-derived it: `Σtᵢ = 1`, scaling weight `−2` [V].
- Self-tests pass in 0.22 s.

### 4.2 K1a — deficit scaling

The run covered 28 corpus rows (27 distinct triples; `1+8=9` appears twice) × `m = 3..20`, i.e. 504 cases.

| Sample | Offset fit `α, γ, β` | Pure power `A, γ₀` | log-log `γ₀` | Certified log-log `γ₀` |
|---|---|---|---|---|
| Top 10 | 1.07584, 1.59619, 0.25652 | 0.53121, 0.25488 | 0.26989 | `[0.2263, 0.3618]` |
| All 28 | 1.19179, 1.57919, 0.33917 | 0.64044, 0.22210 | 0.29533 | `[0.2500, 0.3867]` |

- The Jensen lower bound `M* ≥ π[m/(m−2)e^{2L/m} + m·expm1(2L/m) + 1]` sits below the marked value in every row; this is asserted in code.
- Continuous and integer searches found **0** improvements over the best marked monomial.
- At fixed `λ`, `liminf M* ≥ 2π(1+L)` gives a positive plateau.

**Referee qualification (Opus, endorsed by Astra).** The literal Stage A K1a test fails. However, that test measures fixed-triple asymptotics in `m`, which abc never requires. The report itself proves the uniform bound

  `δ*(m) ≤ (log c)/m + ½ log(32πm)`.

It holds for all triples because `ρ = min(λ, 1−λ) ≥ 1/c`. Opus re-derived it from `Γ(1/m)/Γ(1−1/m) ≤ m`, `Γ(t)/Γ(1−t) ≤ 4` on `[¼, ½]`, and `(1−λ)^{−1} ≤ 2`. The report also gives `δ* = L/m + ½ log m + O(1)` for `L ≥ m`.

Hence **[H0] holds in its abc-relevant uniform form** `δ(m) ≤ (C/m)·log c + O_m(1)`, with `C = 1`. The fitted `γ₀ ≈ 0.25` is an artifact of the `O_m(1)` plateau at fixed `c`. The pluriform route is **not falsified**. It does not decide abc either: all the content lies in the conjectural upper bound (`CanonicalLe` / `DivisorFormsAt`) [H].

### 4.3 K1b, (C1-int), K1c, K-SS — three `E = ℚ` surrogates (exact rational arithmetic, `w = 2`, `ε = 1/20`)

Write `λ = a/c` and `H = a² − ac + c²`. Counts are over 137 (triple, prime) pairs and 28 rows. The Tate refactoring was checked at all 130 multiplicative places.

| Element | K1b (C1-p) failures | (C1-int) failures | (C1-∞) failures at `K = 1` | K1c (Mersenne slope / `log c`) | K-SS | Verdict |
|---|---:|---:|---:|---|---|---|
| `G = λ²(1−λ)²` (evaluation Gram of quadratic log-differentials) | **37** (every `p ∣ c`; e.g. `v₃ = −8` vs required 2 for `1+8=9`) | 0 | 0 | −2.05, PASS | PASS | **KILL (K1b)** |
| `D = (abc)²` (Frey `Δ_raw/16`, refactored `D = G_p R_p` with `G_p = x/L_p(x)²`, `x = 1/j`, `v_p(L_p(x)) = 1 = f_p`) | 0 | 0 | **28** | **+0.95, KILL**: `S(D) = (1−ε) log c`. `v₂(D) = 2k` forces `w ≤ 2`, so the slope is `≥ 4/w − 1 − ε ≥ 0.95` | PASS | **KILL (K1c, C1-∞)** |
| `J = 256/j(λ) = (abc)²/H³` (S₃-invariant) | **0 — passes K1b** | **28** (e.g. `v₇₃(J) = −3` for `1+8=9`) | 0 | −2.05, PASS | PASS | **KILL (C1-int)** |

**Correction to the `GATE_B1` headline:** `J` passes literal K1b and fails only (C1-int).

**Structural observation (Opus).** By `perPrimeTwistedStepanov_iff_elementary` [L], any `E = ℚ` element passing all gates *uniformly* would literally be a Rung-0 operator, and so a proof of abc. Killing naive rational elements is therefore expected and carries little information, and K-SS is trivially satisfied for `E = ℚ`. **C1′ proper is untested [H]:** number-field `G` built from the `m`-pluriform Gram of `ω(log Δ)^{⊗m}` under `HasUnitMass`, or from Tate-curve theta functions over `E ≠ ℚ`.

---

## 5. Gate G2 — S₃ cubic ERH census and `ℚ(√229)` numerics

### 5.1 K3a — `grh-lean` abelianness census

The census covers 1,599 `.lean` files and 589,991 LOC across `grh/` and `grh-compact/`.

| Directory | Files | A (transfers) | All B | Φ-action (incl. partner map) | Narrow cyclic/tower witness |
|---|---:|---:|---:|---:|---:|
| `grh/src/New` | 306 | 181 (59.2%) | 125 (**40.8%**) | 106 (**34.6%**) | 21 (6.9%) |
| `grh/src/Lib` | 495 | 446 (90.1%) | 49 (9.9%) | — | — |
| `grh-compact/src/New` | 219 | 123 (56.2%) | 96 (**43.8%**) | 82 (**37.4%**) | 17 (7.8%) |
| `grh-compact/src/Lib` | 573 | 531 (92.7%) | 42 (7.3%) | — | — |

**Method caveats [V].** The A/B labels are manual judgments: the classifier is gone, and `check_census` only re-verifies file sets, LOC and subtotals. A spot-check of 16 files (8 A, 8 B) found all labels defensible. Import propagation was ignored. Under transitive import closure, 141 of the 181 `New` A-files import a B module, an upper bound of **87% B**.

**Dual-lab verdict: DEFER the direct kernel-only port.**
- The first conjunct of K3a **fires** under the operative Stage A reading (line 155: Φ-abelianness *including* the partner map). Both the Φ-action and All-B shares exceed 30%; only the narrow witness count falls below. ("Cyclic" in Stage A means abelian.)
- The in-tree `OddSha` (`Lib/Cyclotomic/OddSha.lean:645`) requires `E ⊂ ℚ(μ_N)`, which fails for the S₃ closure.
- The Hecke-character odd-Selmer replacement exists only in **[EXT/unverified]** sources: Axiom Math 2611.01389 Prop. 4.9; Jaswal Thm. 7.3 / Cor. 7.6; `AxiomMath/erh-totally-real`. The last is conditional on 3 external axioms: averaged Colmez (Yuan–Zhang), Dasgupta–Kakde Brumer–Stark, and DKSW. None of these appears in the repository outside the G2 report.
- That external project already claims *conditional ERH for all totally real fields*, including this `F`. This undercuts C3's novelty and is a decision input.
- **Conditional GO for scoping only**, if the project accepts those 3 axioms. This gives neither a local axiom-free cubic ERH theorem nor a B4 pass.

### 5.2 K3b — `ℚ(√229)` cubic ring-class `L(s, ψ)`: PASS, no infrastructure bug [V]

- `F = ℚ[x]/(x³−4x−1)` has discriminant 229, and `x³−4x−1 ≡ (x−58)(x+29)² mod 229`. `h⁺ = h = 3` (7 reduced forms in 3 cycles). `ε = (15+√229)/2` has norm `−1`.
- Euler factors match for **95/95** primes `p ≤ 500`: 12 split (`a_p = 2`), 48 of type `1+2` (`a_p = 0`), 34 inert (`a_p = −1`), and `229 = 𝔭₁²𝔭₂` with **`a₂₂₉ = 1`** (`(√229)` is principal, so `ψ = 1` on it).
- The asymmetric functional equation `Λ(s,ψ) = Λ(1−s,ψ)` holds with `Γ_ℝ(s)²`, conductor 229 and root number `+1`. It agrees to 43–50 digits (max relative error `5.526e−44`). The test is non-tautological because the two splitting parameters `b = 1` and `b = 1.7` must agree.
- `L(1,ψ) = 4R_F/√229` to `1.069e−50`.
- Eight critical-line zeros (`γ₁ ≈ 2.61412345…` to `γ₈ ≈ 11.01832128…`) are found by sign changes plus a winding count of 8.0. This is **numerical only, with no interval certificate**.
- The inert-prime Riesz sum matches the kernel in `grh-lean` `PrimeError.lean:45–68` but is a loose analogue: quadratic characters over `K`, `Re ψ` weights. It serves as a signed diagnostic over 8 CM twists, with `max √y·|R_ψ(y)| = 5.91379`.
- Note: `ψ` is totally even, so `Ind ψ` is an even **Maass form** (`λ = 1/4`), not a weight-1 form.

---

## 6. Gate G3 — EffectiveRoth diagonal Siegel zero-index and H1 drift

### 6.1 K2a [V]

**Construction.** The weighted index is `Σ i_h/r_h ≥ θm`, and `α` enters through exact arithmetic in `ℚ[T]/(f)`.

**Confirmed by independent sympy:**
- At `r = (2,2)`, `θ = 9/20`, the nullspace collapses to `span{(X₁−X₂)²}` for `∛2`, for the root of `x³−x−1`, and for `2^{1/4}`. For `√2` it is 3-dimensional, and exhaustive enumeration shows all minimum-height vectors lie in `I_diag`.
- The diagonal index is `1 > 9/10` at every convergent, with similar results at `(2,2,2)` and `(2,2,2,2)`.
- At `2^{1/4}`, `r = (6,2,1)`, `θ = 1/3`: `V ∩ I = ⟨G, xG⟩` and `max ind = 2/3 < 1`. So a nonzero `V ∩ I` does not force a high index.

**Dual-lab verdict:**
- **KILL** of the unrestricted / minimum-height *small-parameter* selection rule.
- **INCONCLUSIVE** for asymptotic C2 (`m ≍ ε⁻²L`), for three reasons:
  - Every row where K2a fires has Siegel excess `≤ 0` (`(2,2)`: `0/−3`; `(12,12)`: `−29/−95`; `(2,2,2)`: `−3/−13`; `(2,2,2,2)`: `−12/−43`). There Siegel's lemma gives nothing, and solutions are forced into `I_diag`, which C2 already excludes.
  - In the positive-excess rows (`d = 2`), the generic index is `0` at all convergents.
  - `m ≤ 4` cannot reach C2's regime.
- Real caveat: minimum-height selection can land in `I_diag`.

### 6.2 K2b [V]

Re-derived from the Lean constants with `s = n_R + 1 = 4^{n+1}`:
- `E = 2⁶⁴s⁶L⁵ = 2^{12n+76}L⁵`, `L = 2n + 4 + ⌊log₂ d⌋`, `U = 12n + 90`;
- hence `Δ(n,d) = 5 log₂ L − 14`.

This is positive for all `n ≥ 1`, `d ≥ 2`: `+0.03677` bits at `n = 1`, `d = 2,3`; `+1.0` at `d = 4,6`; `+40.85` at `n = 1000`.

Absorbing the drift would need a tuned precision schedule or a changed Roth constant, which the `StatementsOnly` hierarchy does not supply. **H1 RETIRED as an exact fingerprint.** This is an epistemic downgrade (RUNG0 §4.2 already called H1 a non-derivation), not a universal impossibility of Roth → abc reductions.

---

## 7. Cross-lab referee audit log

| # | Qualification | Source | Adopted |
|---|---|---|---|
| 1 | No repository-wide zero-`sorry` claim (41 immutable `StatementsOnly` placeholders); zero `sorry` and zero custom axioms in `Audit`/`Reductions`/`Research` | Astra | ✔ §3.2 |
| 2 | B0.2: only the factorization is unconditional (`ℚ`, `F ≃+* ℚ`); ERH stays conditional on `DirichletGRH`; no nontrivial splitting law discharged | Astra | ✔ §3.2 |
| 3 | B0.1: `G = G·1` allowed; `frobenius` certifies the inequality, not its mechanism | Astra | ✔ §3.1 |
| 4 | K1a literal fail, but the uniform bound proves [H0] with an `O_m(1)` constant; pluriform route not falsified | Opus (Astra concurs) | ✔ §4.2 |
| 5 | `J` passes K1b and fails (C1-int); fixes the GATE_B1 headline | Astra | ✔ §4.3 |
| 6 | The 3 G1 candidates are `E = ℚ` surrogates; a uniform survivor would itself be abc; C1′ untested; K-SS trivial | Opus | ✔ §4.3 |
| 7 | 28 rows = 27 distinct triples | Astra | ✔ §4.2 |
| 8 | PARI `f₂` cross-check is [S] (no `gp`) | Opus | ✔ §4.1 |
| 9 | K3a first conjunct fires; "GO" becomes DEFER / conditional GO; external sources tagged [EXT/unverified]; novelty undercut | Opus (Astra: "scoping only") | ✔ §5.1 |
| 10 | Census labels are manual; transitive-closure upper bound 87% | Opus | ✔ §5.1 |
| 11 | K3b zeros and Riesz sums are numerical / diagnostic only; `Ind ψ` is a Maass form | Opus, Astra | ✔ §5.2 |
| 12 | K2a: KILL small-parameter rule only; asymptotic C2 inconclusive (excess ≤ 0 rows) | Opus, Astra | ✔ §6.1 |
| 13 | K2b retires the fingerprint, not Roth → abc in general | Opus, Astra | ✔ §6.2 |

**Unresolved blocking issues: none.** Both referees sign off with these qualifications.

---

## 8. Final verification ledger

All commands were run in `/home/user/alpoge-statements` at `980dfde` (board #15; read-only, clean `git status`).

| Command | Exit | Time | Result |
|---|---:|---:|---|
| `shasum -a 256 -c SHA256SUMS.txt` | 0 | — | **41/41 OK** |
| `lake build` | 0 | 9.26 s | `Build completed successfully (18403 jobs)` |
| `lake env lean Audit/VerifyAxioms.lean` | 0 | 3.48 s | `verified 1654 constant(s) across 33 module(s)`; all within `[propext, Classical.choice, Quot.sound]` (`Research.Rung0AbcSkeleton` 46, `Research.StageBBridges` 116) |
| `python3 Research/falsify_harness.py` | 0 | 0.54 s | `ALL SELF-TESTS PASSED in 0.219s` |
| `python3 Research/gate_b1_abc.py` | 0 | 5.51 s | stdout byte-identical to `GATE_B1_ABC_RESULTS.md` |
| `python3 Research/gate_b2_s3_erh.py` | 0 | 4.48 s | `Census verified: 1599 source files, 589991 lines, 322 directory totals` |
| `python3 Research/gate_b3_roth.py` | 0 | 8.11 s | `K2a KILL (unrestricted diagonal selection); K2b KILL (H1 as stated); G3 KILL` (raw verdicts, qualified in §6) |
| `grep -rnE '\bsorry\b\|\badmit\b\|^axiom \|native_decide' Research/StageBBridges.lean Research/Rung0AbcSkeleton.lean Audit/VerifyAxioms.lean` | — | — | 0 code matches (1 docstring mention) |

**Commit inventory (`phase2-research`):**
- `a532124`: Gate B0, `StageBBridges.lean`, `lakefile.toml` roots, `Audit/VerifyAxioms.lean` Research coverage.
- `3ac0289`: Gate G1, `falsify_harness.py`, `gate_b1_abc.py`, `GATE_B1_ABC_RESULTS.md`.
- `dddfb08`: Gate G2, `gate_b2_s3_erh.py`, `GATE_B2_ERH_RESULTS.md`.
- `980dfde`: Gate G3, `gate_b3_roth.py`, `GATE_B3_ROTH_RESULTS.md`.
- One further commit adds this file, `Research/STAGE_B_VERDICT.md`.

---

## 9. Recommended next steps (post–hard-stop; Stage C options, none started)

1. **C1′ proper (highest value, abc).**
   - Construct an actual number-field `G(λ) ∈ E^×`, `E ≠ ℚ`: the Gram determinant of the `m`-pluriform sections of `ω(log Δ)^{⊗m}` under `HasUnitMass`, or Tate-theta values.
   - Test it against `TwistedStepanovCertificate` in exact arithmetic.
   - Since [H0] (uniform) is now established, the open question is solely the per-prime (C1-p) mechanism with an archimedean budget at the `(1+ε)` level.
2. **Lean: discharge the splitting law for quadratic fields.** Prove `dirichletFactorization_of_eulerFactors`'s hypothesis for `ℚ(√d)` (Kronecker symbol) using Mathlib's quadratic reciprocity and the `Ideal` splitting API. This would make `ERH(ℚ(√d))` follow from `DirichletGRH` with no further hypotheses. Cyclotomic `ℚ(ζ_n)` would follow via Mathlib's cyclotomic ramification and inertia data.
3. **C3 decision.** Decide explicitly whether to accept averaged Colmez + Brumer–Stark (+ DKSW) as axioms. If yes, replay `AxiomMath/erh-totally-real` locally before any porting; if no, C3 stays deferred.
4. **C2.** Resume only with a selection rule that provably avoids `I_diag` with height control, tested at large `m` (and positive Siegel excess). Otherwise keep it parked.
5. **Housekeeping.**
   - Move the G2 A/B classifier into the repository, so that the labels, not just the counts, are reproducible.
   - Add interval certificates for the `L(s,ψ)` zeros if C3 is resumed.
   - Re-run the PARI `f₂` cross-check where `gp` is available.

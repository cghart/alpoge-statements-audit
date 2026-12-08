# Track 2 Adversarial Red-Team Audit Report — Shard D (Higher-Dimensional Hyperbolicity & Vojta)

## 1. Executive Summary & Exact Declaration Counts

Shard D covers 6 files in `StatementsOnly/` totaling **215** definitions, abbreviations, structures, and inductives (matching the 1,121 corpus-wide count of `def` + `abbrev` + `structure` + `inductive`), plus 3 `instance` declarations and 6 `theorem statement : Statement := sorry` declarations.

| File | `def` | `abbrev` | `structure` | `inductive` | **Total Decls** | `instance` | `theorem` | Overall Verdict |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `VojtaConjecture.lean` | 45 | 3 | 5 | 0 | **53** | 1 | 1 | **FAITHFUL** (non-vacuous; calibrated `dim = 0` & `S_∞` edge cases) |
| `BombieriLangConjecture.lean` | 27 | 2 | 2 | 0 | **31** | 1 | 1 | **FAITHFUL** (non-vacuous; `n = 0` guarded in `BombieriLang`, safe in `BombieriLangWith`) |
| `BombieriLangHeights.lean` | 60 | 3 | 2 | 1 | **66** | 0 | 1 | **FAITHFUL** (non-vacuous; boundary `∑ᶠ = 0` safely guarded across all 10 statements) |
| `BombieriLangHypersurface.lean` | 22 | 2 | 1 | 0 | **25** | 1 | 1 | **FAITHFUL** (non-vacuous; `d = 0, D = 0` & `n = 0` verified safe) |
| `UniformBombieriLang.lean` | 12 | 0 | 0 | 0 | **12** | 0 | 1 | **FAITHFUL** (non-vacuous; `GeneralType k k` needed for `Count`; infinite `t` geometrically valid) |
| `ShafarevichVarieties.lean` | 27 | 0 | 1 | 0 | **28** | 0 | 1 | **FAITHFUL** (non-vacuous; `3 ≤ d` & `n = 0, N = 1` verified safe) |
| **Shard D Total** | **193** | **10** | **11** | **1** | **215** | **3** | **6** | **0 vacuity traps, 0 false edge-case bugs** |

### Key Adversarial Findings (Summary)
1. **Zero vacuity traps and zero false edge-case bugs** were found across all 215 declarations in Shard D. Every `Statement` is mathematically faithful to its textbook/effective conjecture.
2. **Notable calibrated subtleties audited and cleared:**
   - **`VojtaConjecture.lean` (`Variety.dim = 0`, `LocalHeight.truncatedCount`, `HasNormalCrossings`, `Z ≠ ⊤`):**
     - `HasNormalCrossings` uses an étale/formally smooth flat local extension `R` with `𝔪_A R = 𝔪_R` and `AdicCompletion (maximalIdeal R) R`, allowing `r = 0` (points outside `D`), `r = 1` (smooth points), and `r ≥ 2` (normal crossings) while enforcing effectivity and reducedness. Universe `R : Type` matches `X : Scheme.{0}` cleanly.
     - `VojtaBothDegrees` enforces `Z ≠ ⊤` (proper Zariski-closed exceptional locus) and `VojtaExplicitWith` asserts both `(∃ g, Nonempty (Data K D A g))` and `Δ.exceptional e ≠ Set.univ`, completely defeating any `Z = X` or empty-`Data` vacuity trap.
     - `LocalHeight.truncatedCount` uses `min (l F P w) w.logNorm` summed via `∑ᶠ` over `w` not lying over `S`. At finite places outside `S`, `l F P w = 0` for almost all `w` (by `IsWeilFunction` at `N = 1`), so the support is genuinely finite. At archimedean places not in `S`, `w.logNorm = 0`, giving `min (l F P w) 0 ≤ 0`; since `D` is effective, `lD F P w ≥ -O(1)`, so this remains mathematically valid even when `S` omits archimedean places.
     - `V = Spec ℚ` (`dim = 0`) satisfies `Variety ℚ`, `IsCanonical`, `IsNormalCrossings`, `IsBig`, `IsWeilFunction`, `Atlas`, `Data`, and `Data.IsModulus`, and the `weilTerm` constant `(8 + ε) log N` together with the `1 < ε → -log N ≤ lA.height P / [k:ℚ]` clause in `IsModulus` is specifically calibrated so `VojtaExplicitWith` holds even at `dim = 0`.
   - **`BombieriLangConjecture.lean` & `BombieriLangHypersurface.lean` (`IsDivisorial` `n - 1` & `n = 0`):**
     - `IsDivisorial k n O` uses `Fin (n - 1)`. For `n = 1`, `n - 1 = 0`, so `IsDivisorial k 1 O` reduces to `k ⊆ O ∧ O ≠ ⊤`, which is exact for curves. For `n ≥ 2`, it characterizes rank-1 divisorial valuations by Abhyankar's inequality.
     - For `n = 0`, `IsGeneralType k k 0` is **provably `True`** (witnessed formally in `Audit/ShardD.lean`). `BombieriLang`, `LangVojtaGenerated`, `OneHypersurface`, and `OneHypersurfaceOver` explicitly guard with `0 < n`. `BombieriLangWith`, `GeneralOver`, and `SizedDataExist` omit `0 < n`, which is **safe** because `∀ o, AlgOfSize g t (w o)` bounds the height of a 0-dimensional point by `O(g) ≪ ack 17 (g + 6)`.
     - In `OneHypersurface` and `OneHypersurfaceOver`, `d = 0` or `D = 0` makes the number-field quantifier vacuous, while the existence of `Ψ ∉ V.ideal` is satisfied by `Ψ = X b` (`hb : X b ∉ V.ideal`).
   - **`BombieriLangHeights.lean` (`finsum` on boundary `B`, `Partrec` computability, `HyperbolicModulo`):**
     - In `Pair.truncCount`, `HeightTransfer.count`, and `Brody.boundary`, if `y` lies in the boundary `B` (`∀ j, aeval y (B j) = 0`), then infinitely many finite places `v` satisfy the condition, causing Mathlib's `∑ᶠ` to return `0`. We verified every single consumer: in `LangBound`/`LangVojtaWith`/`ProjectiveHeights.LevelWith`/`LogarithmicHeights.GeneralWith`, points on `B` satisfy `Exceptional (G g) (y ∘ T)` by elimination (since `∃ j, aeval X.x (B j) ≠ 0` and `G g ≥ ack 17 (g + 5)`); in `LogarithmicHeights.SpecialWith`, `(∃ j, aeval y (B j) ≠ 0)` explicitly excludes `B`; in `LogarithmicHeights.HyperbolicWith`, `y ∈ cone θ E B` explicitly excludes `B`.
     - `SearchProcedure` (`List (Bool × List ℕ)`) and `HyperbolicAlgorithm` (`Partrec f`) have **no computability vacuity**: `∃ C ∈ f ((N, w, G, H), d)` requires `f` to halt and return an explicit height constant `C` uniform over all number fields of degree `d` and all rational points in `V(G) \ V(H)`.
     - `Hyperbolic.Chain` uses exact Poincaré disc distance `Real.log ((1 + ‖a‖) / (1 - ‖a‖))`, and `HyperbolicModulo S Δ` faithfully encodes Kiernan-Kobayashi hyperbolicity modulo `Δ`.
   - **`UniformBombieriLang.lean` (`GeneralType k k` & infinite `t : Set k`):**
     - `BirationalTypes.GeneralType k k` is **provably `True`** (witnessed formally in `Audit/ShardD.lean`). This is **essential**, not a bug: in `UniformPoints.PointBounds.Count`, the hypothesis quantifies over all `ξ` specializing `X` (including closed points where `adjoin k (range ξ) = k`), so `GeneralType k k` prevents `Count` from being vacuously true on varieties with closed points.
     - In `Uniformly`, `t : Set k` is an arbitrary (possibly infinite) algebraically independent set over `ℚ`. Because `X` is cut out by polynomials of degree `≤ σ` (Noetherianity implies `X` is defined over a finite subset of `t`), passing to a purely transcendental extension of `ℚ(t₀)` adds no new points to a variety of general type, and a degree-`≤ σ` algebraic extension over `ℚ(t)` still obeys uniform Caporaso-Harris-Mazur / Lang-Bombieri bounds depending only on `σ`.
   - **`ShafarevichVarieties.lean` (`3 ≤ d`, `n = 0`, `N = 0` vs `N = 1`, `SameModel`, `Generate`):**
     - `SmoothHypersurfaces.EffectiveCase.Szpiro` and `Count` require `3 ≤ d`, matching the exact threshold for finite automorphism groups and separated moduli of smooth hypersurfaces. Edge cases `n = 0` (`F = 0`), `n = 1` (`F = c X_0^d` with `c ∈ Aˣ`), and `n = 2` (binary forms of degree `d ≥ 3`, Birch-Merriman) are all mathematically valid.
     - For `ProjectiveVarieties.SmoothCase.IsSmooth`, `N = 0` is unsatisfiable (every `f` is vacuously saturated, forcing `I = ⊤`, which is not prime); `n = 0` is satisfiable only at `N = 1, I = ⊥`, where `GeneralCase.General` holds cleanly.
     - `SmoothCase.IsSmooth` forces `n + 1 ≤ N` via `LinearIndependent k (w : Fin (n + 1) → Fin N → k)`, which explains why `κ = (2 * [K:ℚ]) ^ G (N + d)` needs only `N + d` without explicit `n`.

---

## 2. Per-Definition Audit Tables (All 215 Declarations)

### 2.1 `StatementsOnly/VojtaConjecture.lean` (53 Declarations)

| # | Line | Kind | Declaration | Verdict & Forensic Notes |
| :-: | :-: | :--- | :--- | :--- |
| 1 | L12 | `def` | `AbcStatement.tower` | **FAITHFUL** — Base-2 exponential tower `tower 0 x = x`, `tower (h+1) x = 2 ^ tower h x`. |
| 2 | L22 | `def` | `EffectiveForm.Bounded` | **FAITHFUL** — Total degree `≤ g` and ℓ¹ coefficient norm `≤ 2^g`. |
| 3 | L25 | `def` | `EffectiveForm.Exceptional` | **FAITHFUL** — Vanishing of nonzero bounded `ℤ`-polynomial; `False` for `e = 0` or `σ = Fin 0` in char 0. |
| 4 | L28 | `def` | `EffectiveForm.AlgOfSize` | **FAITHFUL** — Algebraic over `y` of size `≤ g`; always paired with `AlgebraicIndependent ℚ y`. |
| 5 | L39 | `abbrev` | `EffectiveForm.generatedField` | **FAITHFUL** — `IntermediateField.adjoin ℚ (Set.range w)`. |
| 6 | L54 | `def` | `SchemeSetting.IsRegularAt` | **FAITHFUL** — `y` in range of `𝒪_{X,x} → K(X)` for integral `X`. |
| 7 | L69 | `abbrev` | `CompleteVarieties.Place` | **FAITHFUL** — `InfinitePlace F ⊕ FinitePlace F`. |
| 8 | L75 | `def` | `Place.norm` | **FAITHFUL** — Normalized absolute value (`v x ^ v.mult` at ∞, `v x` at finite places) satisfying product formula. |
| 9 | L79 | `def` | `Place.logNorm` | **FAITHFUL** — `0` at ∞, `log (N(p))` at finite places. |
| 10 | L83 | `def` | `Place.bound` | **FAITHFUL** — `max ‖N‖_w ‖N‖_w⁻¹ ≥ 1`, equals `1` for almost all finite `w`; encodes `M_K`-constants cleanly. |
| 11 | L85 | `def` | `Place.LiesOver` | **FAITHFUL** — `|c|_w < 1 ↔ |c|_v < 1` characterizes place restriction. |
| 12 | L90 | `def` | `CompleteVarieties.IsPartOfParameters` | **FAITHFUL** — Elements of `𝔪` linearly independent in `𝔪 / 𝔪²`; vacuously true for `r = 0`. |
| 13 | L93 | `def` | `CompleteVarieties.HasNormalCrossings` | **FAITHFUL** — Flat formally smooth Noetherian local `R / A` with `𝔪_A R = 𝔪_R` where `h ~ ∏ z_i` in `R̂`. |
| 14 | L99 | `structure` | `CompleteVarieties.Variety` | **FAITHFUL** — Smooth proper integral `Scheme.{0}` over `k` of relative dimension `dim`; non-vacuous (`Spec ℚ`). |
| 15 | L116 | `abbrev` | `Variety.K` | **FAITHFUL** — Function field `V.X.functionField`. |
| 16 | L118 | `structure` | `Variety.Point` | **FAITHFUL** — `F`-point as local ring hom `𝒪_{X,pt} →+* F` respecting `k`. |
| 17 | L126 | `def` | `Variety.Point.value` | **FAITHFUL** — Evaluation of `f ∈ K(X)` via `Function.extend`; exact on `IsRegularAt P.pt f`. |
| 18 | L129 | `def` | `Variety.IsUnitAt` | **FAITHFUL** — `f ≠ 0 ∧ IsRegularAt x f ∧ IsRegularAt x f⁻¹`. |
| 19 | L131 | `def` | `Variety.IsCoordinates` | **FAITHFUL** — `t` generates `𝒪_X(U)` as a `k`-algebra. |
| 20 | L134 | `def` | `Variety.wedge` | **FAITHFUL** — `dz_1 ∧ ... ∧ dz_d ∈ ⋀^d Ω_{K/k}`. |
| 21 | L137 | `def` | `Variety.IsRegularFormAt` | **FAITHFUL** — Regular `d`-form at `x` as `𝒪_{X,x}`-linear combination of `wedge z`. |
| 22 | L142 | `structure` | `Variety.Divisor` | **FAITHFUL** — Cartier divisor given by local equations `eqn : V.X → V.K` compatible up to units. |
| 23 | L150 | `def` | `Divisor.IsEquationOn` | **FAITHFUL** — `f / D.eqn x` is a unit at every `x ∈ U`. |
| 24 | L152 | `def` | `Divisor.support` | **FAITHFUL** — `{x | ¬ IsUnitAt x (D.eqn x)}`. |
| 25 | L154 | `def` | `Divisor.IsSection` | **FAITHFUL** — `f ∈ H^0(X, 𝒪_X(mD))`, i.e., `f * (D.eqn x)^m` regular everywhere. |
| 26 | L156 | `def` | `Divisor.IsBig` | **FAITHFUL** — `∃ c > 0, ∃ᶠ m, c * m^dim ≤ h^0(mD)`. |
| 27 | L159 | `def` | `Divisor.IsDivisorOf` | **FAITHFUL** — `D = div(ω)` for nonzero top differential form `ω`. |
| 28 | L162 | `def` | `Divisor.IsCanonical` | **FAITHFUL** — `∃ ω, D.IsDivisorOf ω`. |
| 29 | L164 | `def` | `Divisor.IsNormalCrossings` | **FAITHFUL** — At every closed point `x`, `D.eqn x` lifts to `h ∈ 𝒪_{X,x}` with `HasNormalCrossings h` (effective & reduced). |
| 30 | L170 | `def` | `Variety.LocalHeight` | **FAITHFUL** — Family of local height functions `λ(P, w)` over all number fields `F / k`. |
| 31 | L172 | `def` | `Divisor.IsWeilFunction` | **FAITHFUL** — Local boundedness `|λ(P, w) + log ‖f(P)‖_w| ≤ log(bound N')` on bounded affine charts. |
| 32 | L182 | `def` | `LocalHeight.height` | **FAITHFUL** — Global height `(∑ᶠ w, l F P w) / [F:k]`; divided by `[k:ℚ]` in `Inequality` to give absolute height. |
| 33 | L186 | `def` | `LocalHeight.truncatedCount` | **FAITHFUL** — Truncated counting function `N_S^{(1)}(D, P)` using `min (l F P w) w.logNorm`; finite support verified. |
| 34 | L202 | `def` | `CompleteVarieties.factorial` | **FAITHFUL** — Positive factorial `⟨g!, g.factorial_pos⟩ : ℕ+`. |
| 35 | L218 | `structure` | `Variety.Atlas` | **FAITHFUL** — Finite affine cover with nonzero coordinates, generating `K(X)` over `ℚ`, and transcendence basis `t 0 ∘ base`. |
| 36 | L230 | `def` | `Atlas.τ` | **FAITHFUL** — Transcendence basis `t 0 ∘ base`. |
| 37 | L232 | `def` | `Atlas.Size` | **FAITHFUL** — `q + s ≤ g` and all chart coordinates `AlgOfSize g τ`. |
| 38 | L234 | `def` | `Atlas.IsEquation` | **FAITHFUL** — Local equation of `D` on `U i` of algebraic size `≤ g`. |
| 39 | L237 | `def` | `Divisor.IsBigBy` | **FAITHFUL** — Effective witness of bigness via `dim + 1` sections of `mA` with algebraically independent ratios. |
| 40 | L252 | `def` | `SharpForm.fiveExponentials` | **FAITHFUL** — `tower 5 (10^16 * (b + 1)^5)`. |
| 41 | L262 | `def` | `SharpForm.threeFold` | **FAITHFUL** — `tower 3 ((j + 2) ^ 2 ^ (2 * 10^15 * (b + 1)^5))`. |
| 42 | L274 | `def` | `TowerBounds.HasModulus` | **FAITHFUL** — Quantitative Weil function modulus `(M, N)` on an atlas `𝒜`. |
| 43 | L294 | `structure` | `TowerBounds.Data` | **FAITHFUL** — Explicit effective presentation of `(V, K, D, A)` of size `g`; non-vacuous (`Spec ℚ`). |
| 44 | L312 | `def` | `Data.exceptional` | **FAITHFUL** — Explicit proper Zariski-closed exceptional locus of complexity `e`. |
| 45 | L316 | `def` | `Data.IsModulus` | **FAITHFUL** — Joint Weil modulus for `lK, lD, lA` plus lower bound on `lA.height` when `1 < ε`. |
| 46 | L322 | `def` | `TowerBounds.Inequality` | **FAITHFUL** — `h_K(P) + h_D(P) ≤ N_S^{(1)}(D, P) + ε h_A(P) + err`. |
| 47 | L327 | `def` | `TowerBounds.weilTerm` | **FAITHFUL** — `(8 + ε) log N + 2 (log 2 + ∑_{v ∈ S} log N(v))`. |
| 48 | L332 | `def` | `TowerBounds.logRoot` | **FAITHFUL** — Logarithmic root discriminant `log |discr F| / [F : ℚ]`. |
| 49 | L334 | `def` | `TowerBounds.VojtaExplicitWith` | **FAITHFUL** — Explicit Vojta conjecture asserting existence of `Data`, properness of `exceptional`, existence of `IsModulus`, and both fixed-degree and all-degree bounds. |
| 50 | L347 | `def` | `TowerBounds.VojtaBothDegrees` | **FAITHFUL** — Qualitative Vojta conjecture (fixed degree `≤ r` and all degrees) with `Z ≠ ⊤`. |
| 51 | L376 | `def` | `TowerBounds.vojtaExplicit` | **FAITHFUL** — `VojtaExplicitWith fiveExponentials threeFold`. |
| 52 | L378 | `def` | `TowerBounds.vojtaBothDegrees` | **FAITHFUL** — `VojtaBothDegrees`. |
| 53 | L384 | `def` | `VojtaConjecture.Statement` | **FAITHFUL** — Conjunction `vojtaExplicit ∧ vojtaBothDegrees`. |

*(Plus 1 `instance : CharZero V.K` at L216 and `theorem statement : Statement := sorry` at L388.)*

---

### 2.2 `StatementsOnly/BombieriLangConjecture.lean` (31 Declarations)

| # | Line | Kind | Declaration | Verdict & Forensic Notes |
| :-: | :-: | :--- | :--- | :--- |
| 1 | L13 | `def` | `EffectiveForm.Bounded` | **FAITHFUL** — Same as `VojtaConjecture.lean`. |
| 2 | L16 | `def` | `EffectiveForm.Exceptional` | **FAITHFUL** — Same as `VojtaConjecture.lean`. |
| 3 | L19 | `def` | `EffectiveForm.AlgOfSize` | **FAITHFUL** — Same as `VojtaConjecture.lean`. |
| 4 | L22 | `def` | `EffectiveForm.QuotOfSize` | **FAITHFUL** — Rational expression `a(w)/b(w)` of size `≤ g` with `b(w) ≠ 0`. |
| 5 | L31 | `structure` | `SchemeSetting.ProjVariety` | **FAITHFUL** — Integral projective variety via homogeneous prime ideal in `k[X_0,...,X_M]` with `∃ b, X b ∉ ideal`. |
| 6 | L44 | `abbrev` | `ProjVariety.FracField` | **FAITHFUL** — Fraction field of homogeneous coordinate ring. |
| 7 | L46 | `def` | `ProjVariety.coord` | **FAITHFUL** — Image of `X i` in `FracField`. |
| 8 | L49 | `def` | `ProjVariety.functionField` | **FAITHFUL** — Degree-0 subfield `k(V) ⊂ FracField`. |
| 9 | L52 | `def` | `ProjVariety.IsPoint` | **FAITHFUL** — Nonzero homogeneous coordinate tuple vanishing on `V.ideal`. |
| 10 | L55 | `def` | `ProjVariety.PointsNotDense` | **FAITHFUL** — Exists homogeneous `G ∉ V.ideal` vanishing on all `V(F)`. |
| 11 | L64 | `structure` | `SchemeSetting.Model` | **FAITHFUL** — Projective model of `K / k` with `x 0 = 1`, `∀ b, x b ≠ 0`, `adjoin k (range x) = ⊤`. |
| 12 | L73 | `def` | `SchemeSetting.wedgeD` | **FAITHFUL** — `dz_1 ∧ ... ∧ dz_n ∈ ⋀^n Ω_{K/k}`. |
| 13 | L77 | `abbrev` | `SchemeSetting.PluriForm` | **FAITHFUL** — `TensorPower K m (⋀^n Ω_{K/k})`. |
| 14 | L79 | `def` | `SchemeSetting.IsRegularOn` | **FAITHFUL** — `S`-linear combination of `⊗_e wedgeD (z_e)` with coefficients & coordinates in `S`. |
| 15 | L85 | `def` | `SchemeSetting.HasTrdeg` | **FAITHFUL** — `∃ s : Fin n → K, IsTranscendenceBasis k s`. |
| 16 | L87 | `def` | `SchemeSetting.IsDivisorial` | **FAITHFUL** — Divisorial valuation of `K / k` via `trdeg_k κ(O) ≥ n - 1`; exact for `n = 1` (`n - 1 = 0`) and `n ≥ 2`. |
| 17 | L91 | `def` | `SchemeSetting.IndependentRatios` | **FAITHFUL** — `ω 0 ≠ 0` and `ω (i+1) / ω 0` algebraically independent over `k`. |
| 18 | L95 | `def` | `SchemeSetting.IsGeneralType` | **FAITHFUL (edge-case note)** — Faithful for `n > 0` (`m = 0` impossible for `n > 0`); `True` for `n = 0, K = k` (guarded by `0 < n` in `BombieriLang`). |
| 19 | L105 | `def` | `SchemeSetting.BombieriLang` | **FAITHFUL** — Textbook Bombieri-Lang conjecture (`0 < n`, `IsGeneralType`, `PointsNotDense F`). |
| 20 | L118 | `def` | `SchemeSetting.indeterminateValues` | **FAITHFUL** — Packs `θ` and affine coordinates `x_i / x_b`. |
| 21 | L132 | `def` | `SchemeSetting.BigDivisorial` | **FAITHFUL** — Explicit `m`-pluricanonical forms `f_i • (dt)^⊗m` regular at all divisorial valuations with independent ratios. |
| 22 | L138 | `def` | `SchemeSetting.BombieriLangWith` | **FAITHFUL** — Effective height/exceptional-locus bound; `n = 0` safe (`AlgOfSize` bounds height by `O(g)`). |
| 23 | L161 | `def` | `Special.IsPointOf` | **FAITHFUL** — Homogeneous specialization of `Y.x`. |
| 24 | L174 | `def` | `Hyperbolic.HyperbolicFinite` | **FAITHFUL** — Brody-hyperbolic projective variety over `k` has finite `F`-points; lifting to `ℂ^N \ {0}` is exact on `ℂ`. |
| 25 | L193 | `def` | `Hyperbolic.Log.OffBoundary` | **FAITHFUL** — Center of valuation `O` lies outside boundary `V(g_1, ..., g_s)`. |
| 26 | L196 | `def` | `Hyperbolic.Log.IsLogOn` | **FAITHFUL** — Regular off boundary, at most logarithmic poles along boundary. |
| 27 | L201 | `def` | `Hyperbolic.Log.IsLogGeneralType` | **FAITHFUL** — Log general type for `(Y, B)`. |
| 28 | L205 | `def` | `Hyperbolic.Log.LangVojtaGenerated` | **FAITHFUL** — Lang-Vojta finiteness for `S`-integral points over finitely generated fields (`0 < n`, `∃ l, g_l(Y.x) ≠ 0`). |
| 29 | L217 | `def` | `BombieriLangBound` | **FAITHFUL** — `BombieriLang ∧ BombieriLangWith (fun g => ack 17 (g + 5))`. |
| 30 | L220 | `def` | `LangVojtaFiniteness` | **FAITHFUL** — `LangVojtaGenerated ∧ HyperbolicFinite`. |
| 31 | L223 | `def` | `BombieriLangConjecture.Statement` | **FAITHFUL** — `BombieriLangBound ∧ LangVojtaFiniteness`. |

*(Plus 1 `instance [CharZero k] : CharZero V.functionField` at L59 and `theorem statement : Statement := sorry` at L226.)*

---

### 2.3 `StatementsOnly/BombieriLangHeights.lean` (66 Declarations)

| # | Line | Kind | Declaration | Verdict & Forensic Notes |
| :-: | :-: | :--- | :--- | :--- |
| 1–4 | L13–L22 | `def` | `EffectiveForm.{Bounded, Exceptional, AlgOfSize, QuotOfSize}` | **FAITHFUL** — Identical to `BombieriLangConjecture.lean`. |
| 5 | L25 | `def` | `EffectiveForm.Specialises` | **FAITHFUL** — `∀ f ∈ ℤ[τ], f(w) = 0 → f(w') = 0`. |
| 6–12 | L36–L58 | `def`/`abbrev` | `SchemeSetting.{wedgeD, PluriForm, IsRegularOn, HasTrdeg, IsDivisorial, IndependentRatios, IsGeneralType}` | **FAITHFUL** — Identical to `BombieriLangConjecture.lean`. |
| 13 | L68 | `structure` | `AbcStatement.Pair` | **FAITHFUL** — Projective model over `ℚ` with derivation basis `der` and proper homogeneous boundary `g`. |
| 14 | L91 | `def` | `Pair.chart` | **FAITHFUL** — Affine coordinate ring `ℚ[x_i / x_b]`. |
| 15 | L93 | `def` | `Pair.RegularAt` | **FAITHFUL** — Membership in localization `(chart b)_q`. |
| 16 | L96 | `def` | `Pair.UnitOff` | **FAITHFUL** — Unit away from boundary `V(g_j)` at `q`. |
| 17 | L100 | `def` | `Pair.logJacobian` | **FAITHFUL** — `det (der_j(u_i) / u_i)`. |
| 18 | L102 | `def` | `Pair.IsLogForm` | **FAITHFUL** — Logarithmic pluricanonical form on every chart `b` and prime `q`. |
| 19 | L107 | `def` | `Pair.truncCount` | **FAITHFUL (edge-case note)** — Truncated boundary counting function; `∑ᶠ = 0` on `B`, safely covered by `Exceptional` disjunct in `LangBound`. |
| 20 | L122 | `def` | `EffectiveForm.PairBounded` | **FAITHFUL** — Effective complexity bound on `Pair` and transcendence basis `x ∘ T`. |
| 21 | L135 | `def` | `ExplicitHeights.FormsBounded` | **FAITHFUL** — Complexity bound on `Pair` + rational ratios of pluricanonical forms. |
| 22 | L138 | `def` | `ExplicitHeights.LangBound` | **FAITHFUL** — Generic effective Lang-Vojta height bound template. |
| 23 | L156 | `def` | `DivisorialModels.IsDivisorialForm` | **FAITHFUL** — Divisorial-valuation regularity condition for logarithmic forms. |
| 24 | L163 | `def` | `DivisorialModels.LangVojtaWith` | **FAITHFUL** — `LangBound` specialized to `IsDivisorialForm`. |
| 25 | L176 | `structure` | `HeightTransfer.Site` | **FAITHFUL** — Coordinate site with dual derivation basis `D i (x (T j)) = δ_{ij}`; non-vacuous. |
| 26 | L193 | `def` | `Site.Size` | **FAITHFUL** — `∀ b, AlgOfSize g (X.x ∘ X.T) (X.x b)`. |
| 27 | L195 | `def` | `Site.volume` | **FAITHFUL** — `det (D_j(u_i) / u_i)`. |
| 28 | L197 | `def` | `Site.IsSection` | **FAITHFUL** — Divisorial logarithmic section on `Site`. |
| 29 | L202 | `def` | `HeightTransfer.count` | **FAITHFUL (edge-case note)** — Unnormalized truncated count; `∑ᶠ = 0` on `B`, safely handled in all consumers. |
| 30 | L207 | `def` | `HeightTransfer.Data` | **FAITHFUL** — Complexity bound on boundary `B` and polynomials `p`. |
| 31 | L217 | `abbrev` | `Hyperbolic.Space` | **FAITHFUL** — `Fin n → ℂ`. |
| 32 | L223 | `def` | `Hyperbolic.NoEntireCurve` | **FAITHFUL** — Brody hyperbolicity (every entire curve `ℂ → S` is projectively constant). |
| 33 | L236 | `inductive` | `Hyperbolic.Chain` | **FAITHFUL** — Kobayashi holomorphic disc chain with exact Poincaré length `log((1 + ‖a‖)/(1 - ‖a‖))`. |
| 34 | L242 | `def` | `Hyperbolic.HyperbolicModulo` | **FAITHFUL** — Kiernan-Kobayashi hyperbolicity modulo `Δ`. |
| 35–37 | L257–L265 | `def` | `Hyperbolic.Log.{OffBoundary, IsLogOn, IsLogGeneralType}` | **FAITHFUL** — Identical to `BombieriLangConjecture.lean`. |
| 38 | L281 | `def` | `Brody.value` | **FAITHFUL** — Evaluation of polynomial in `(θ, y_0, ..., y_M)`. |
| 39 | L284 | `def` | `Brody.IsForm` | **FAITHFUL** — Weighted homogeneous of degree `e` in `y` (weight 0 on `θ`) and `Bounded g`. |
| 40 | L287 | `def` | `Brody.cone` | **FAITHFUL** — `{y | y ≠ 0 ∧ ∀ i, E_i(θ,y) = 0 ∧ ∃ j, B_j(θ,y) ≠ 0}` (explicitly off boundary `B`). |
| 41 | L291 | `def` | `Brody.boundary` | **FAITHFUL** — Truncated counting function for `(θ, B)`; finite support guaranteed on `cone`. |
| 42 | L306 | `def` | `ProjectiveHeights.zerosAt` | **FAITHFUL** — Nonzero affine cone `V(E)` at `θ`. |
| 43 | L311 | `def` | `ProjectiveHeights.LevelWith` | **FAITHFUL** — Effective logarithmic height bound from explicit `Site.IsSection` forms. |
| 44 | L317 | `def` | `ProjectiveHeights.GeneralWith` | **FAITHFUL** — Effective height bound for general-type `Site`; `X.n = 0` safe. |
| 45 | L321 | `def` | `ProjectiveHeights.SpecialWith` | **FAITHFUL** — Effective Lang-Campana special-subvariety dichotomy (`0 < X.n` and `¬ IsGeneralType`). |
| 46 | L325 | `def` | `ProjectiveHeights.HyperbolicWith` | **FAITHFUL** — Effective height bound for Brody-hyperbolic or Kobayashi-hyperbolic-mod-`V(h)` varieties. |
| 47–50 | L331–L337 | `def` | `ProjectiveHeights.{Level, General, Special, Hyperbolic}` | **FAITHFUL** — Ackermann instantiations (`ack 19 (g+5)`, `ack 21 (g+5)`, `ack 21 (g+6)`). |
| 51 | L349 | `def` | `LogarithmicHeights.LogGeneral` | **FAITHFUL** — `Log.IsLogGeneralType` over `ℚ` for `Site`. |
| 52 | L354 | `def` | `LogarithmicHeights.GeneralWith` | **FAITHFUL** — Effective height bound for log-general-type `Site`. |
| 53 | L359 | `def` | `LogarithmicHeights.SpecialWith` | **FAITHFUL** — Effective log-special dichotomy (explicitly guards `∃ j, aeval y (B j) ≠ 0`). |
| 54 | L365 | `def` | `LogarithmicHeights.HyperbolicWith` | **FAITHFUL** — Effective log-hyperbolic height bound (`θ : 𝓞 F`, `y ∈ cone (θ : F) E B`). |
| 55–57 | L372–L376 | `def` | `LogarithmicHeights.{General, Special, Hyperbolic}` | **FAITHFUL** — Ackermann instantiations (`ack 19 (g+5)`, `ack 21 (g+5)`). |
| 58 | L384 | `abbrev` | `SchemeSetting.SearchProcedure` | **FAITHFUL** — `List (Bool × List ℕ)` encoding `ℤ`-polynomials (`Primcodable`). |
| 59 | L388 | `def` | `SearchProcedure.val` | **FAITHFUL** — Ring evaluation of signed monomial list. |
| 60 | L399 | `def` | `SearchHeights.zerosOf` | **FAITHFUL** — Common zero set in `Fin N → R` with parameter `θ` at index 0. |
| 61 | L402 | `def` | `SearchHeights.HyperbolicAlgorithm` | **FAITHFUL** — `Partrec` height-bound algorithm for varieties hyperbolic modulo `V(H)`; halting (`∃ C ∈ f ...`) prevents vacuity. |
| 62 | L412 | `def` | `LogFormsAreDivisorial` | **FAITHFUL** — `Pair.IsLogForm m k f → IsDivisorialForm P m k f`. |
| 63 | L415 | `def` | `WithForms` | **FAITHFUL** — `LangVojtaWith (ack 17 (· + 5)) ∧ LogFormsAreDivisorial`. |
| 64 | L418 | `def` | `FromEquations` | **FAITHFUL** — Conjunction of all 7 projective & logarithmic height statements. |
| 65 | L422 | `def` | `ExplicitlyComputed` | **FAITHFUL** — `SearchHeights.HyperbolicAlgorithm`. |
| 66 | L424 | `def` | `BombieriLangHeights.Statement` | **FAITHFUL** — `WithForms ∧ FromEquations ∧ ExplicitlyComputed`. |

*(Plus `theorem statement : Statement := sorry` at L426.)*

---

### 2.4 `StatementsOnly/BombieriLangHypersurface.lean` (25 Declarations)

| # | Line | Kind | Declaration | Verdict & Forensic Notes |
| :-: | :-: | :--- | :--- | :--- |
| 1–4 | L13–L22 | `def` | `EffectiveForm.{Bounded, Exceptional, AlgOfSize, QuotOfSize}` | **FAITHFUL** — Identical to `BombieriLangConjecture.lean`. |
| 5–9 | L31–L52 | `structure`/`abbrev`/`def` | `SchemeSetting.{ProjVariety, FracField, coord, functionField, IsPoint}` | **FAITHFUL** — Identical to `BombieriLangConjecture.lean`. |
| 10–18 | L62–L110 | `def`/`abbrev` | `SchemeSetting.{wedgeD, PluriForm, IsRegularOn, HasTrdeg, IsDivisorial, IndependentRatios, IsGeneralType, indeterminateValues, BigDivisorial}` | **FAITHFUL** — Identical to `BombieriLangConjecture.lean`. |
| 19 | L124 | `def` | `DivisorialModels.OneHypersurface` | **FAITHFUL** — Single bounded homogeneous `Ψ ∉ V.ideal` vanishing on all `V(F)` with `[F:ℚ] ≤ d, |discr F| ≤ D`; `0 < n` guarded, `d = 0`/`D = 0` safe (`Ψ = X b`). |
| 20 | L143 | `def` | `ProjectiveHeights.GeneralOver` | **FAITHFUL** — Uniform height bound for `IsGeneralType k V.functionField n`; `n = 0` safe. |
| 21 | L154 | `def` | `ProjectiveHeights.OneHypersurfaceOver` | **FAITHFUL** — Single hypersurface version from `IsGeneralType` directly; `0 < n` guarded. |
| 22 | L173 | `def` | `SchemeSetting.SizedDataExist` | **FAITHFUL** — Existence of effective sized `BigDivisorial` data for any general-type `ProjVariety`. |
| 23 | L184 | `def` | `WithForms` | **FAITHFUL** — `OneHypersurface (fun g => ack 17 (g + 5))`. |
| 24 | L186 | `def` | `FromEquations` | **FAITHFUL** — `GeneralOver (ack 19 (· + 6)) ∧ OneHypersurfaceOver (ack 19 (· + 6))`. |
| 25 | L190 | `def` | `BombieriLangHypersurface.Statement` | **FAITHFUL** — `WithForms ∧ FromEquations ∧ SizedDataExist`. |

*(Plus 1 `instance [CharZero k] : CharZero V.functionField` at L55 and `theorem statement : Statement := sorry` at L192.)*

---

### 2.5 `StatementsOnly/UniformBombieriLang.lean` (12 Declarations)

| # | Line | Kind | Declaration | Verdict & Forensic Notes |
| :-: | :-: | :--- | :--- | :--- |
| 1 | L19 | `def` | `DynamicalSetting.Closed` | **FAITHFUL** — Zariski-closed subset of `U ⊆ k^ι`. |
| 2 | L21 | `def` | `DynamicalSetting.Irred` | **FAITHFUL** — Nonempty irreducible Zariski-closed subset of `U`. |
| 3 | L42 | `def` | `BirationalTypes.Regular` | **FAITHFUL** — Pluricanonical form `g (dz)^⊗m` regular at every DVR `O / k` of `K`. |
| 4 | L46 | `def` | `BirationalTypes.GeneralType` | **FAITHFUL (edge-case note)** — Finitely generated `K / k` of general type; `True` for `K = k` (`n = 0`), which is **required** for `Count` to be non-vacuous on varieties with closed points. |
| 5 | L66 | `def` | `GeneralPosition.CutOutInWeight` | **FAITHFUL** — Cut out by polynomials of total degree `≤ δ`. |
| 6 | L69 | `def` | `GeneralPosition.Dominates` | **FAITHFUL** — Generic point `ξ` of `X` dominates a positive-dimensional (`W ≠ ⊥`) general-type subfield `W` via degree-`≤ δ` rational map. |
| 7 | L74 | `def` | `GeneralPosition.points` | **FAITHFUL** — `K`-rational points `{x ∈ X | ∀ i, x i ∈ K}`. |
| 8 | L86 | `def` | `PointBounds.Uniformly` | **FAITHFUL (edge-case note)** — Quantifies over algebraically closed char-0 `k`, `N ≤ σ`, algebraically independent `t : Set k` (possibly infinite), `[K : ℚ(t)] ≤ σ`, and `CutOutInWeight σ X`. Infinite `t` is geometrically sound by Noetherianity + Caporaso-Harris-Mazur. |
| 9 | L90 | `def` | `PointBounds.Uniform` | **FAITHFUL** — Uniform Bombieri-Lang hypersurface degree bound `≤ ack 23 (σ + 1)`. |
| 10 | L92 | `def` | `PointBounds.Lang` | **FAITHFUL** — Uniform decomposition of `points K X` into `≤ B` irreducible non-dominating subvarieties of degree `≤ B`. |
| 11 | L94 | `def` | `PointBounds.Count` | **FAITHFUL** — Uniform point count `≤ B` when every subvariety of `X` is of general type. |
| 12 | L99 | `def` | `UniformBombieriLang.Statement` | **FAITHFUL** — `Uniform ∧ Lang ∧ Count`. |

*(Plus `theorem statement : Statement := sorry` at L102.)*

---

### 2.6 `StatementsOnly/ShafarevichVarieties.lean` (28 Declarations)

| # | Line | Kind | Declaration | Verdict & Forensic Notes |
| :-: | :-: | :--- | :--- | :--- |
| 1 | L15 | `def` | `SmoothHypersurfaces.IsSmoothForm` | **FAITHFUL** — Jacobian smoothness over every field `φ : A →+* k`; verified on Fermat cubic vs cuspidal cubic. |
| 2 | L18 | `def` | `SmoothHypersurfaces.subst` | **FAITHFUL** — Linear change of variables `g ∈ M_n(A)`. |
| 3 | L31 | `def` | `Quantitative.GoodReduction` | **FAITHFUL** — `GL_n(K)`- and `Kˣ`-equivalent to an `𝒪_v`-integral smooth form. |
| 4 | L46 | `def` | `EffectiveCase.cond` | **FAITHFUL** — Conductor term `1 + ∑_{v ∈ S} log N(v) + log |discr K|`. |
| 5 | L49 | `def` | `EffectiveCase.Szpiro` | **FAITHFUL** — Computable height bound for smooth hypersurfaces of degree `d ≥ 3` with good reduction outside `S`. |
| 6 | L54 | `def` | `EffectiveCase.Count` | **FAITHFUL** — Computable orbit count bound `exp((2 [K:ℚ])^{G(n+d)} * cond S)` for `d ≥ 3`. |
| 7–8 | L74–L78 | `def` | `BirationalTypes.{Regular, GeneralType}` | **FAITHFUL** — Identical to `UniformBombieriLang.lean`. |
| 9 | L96 | `def` | `ProjectiveVarieties.IsSaturated` | **FAITHFUL** — Saturation w.r.t. `(X_0, ..., X_{N-1})`. |
| 10 | L98 | `def` | `ProjectiveVarieties.tangent` | **FAITHFUL** — Affine cone tangent space `{w | ∀ f ∈ I, ∑ ∂_i f(x) w_i = 0}`. |
| 11 | L101 | `def` | `ProjectiveVarieties.move` | **FAITHFUL** — `GL_N(A)` action on homogeneous ideals. |
| 12 | L116 | `structure` | `SmoothCase.IsSmooth` | **FAITHFUL** — Geometrically integral, non-degenerate (no nonzero linear forms), and smooth of projective dimension `n`; forces `n + 1 ≤ N`. |
| 13 | L135 | `def` | `BirationalCase.IsFunctionField` | **FAITHFUL** — Function field `R` generated by homogeneous ratios `x_i / x_j`. |
| 14 | L139 | `def` | `BirationalCase.Birational` | **FAITHFUL** — Birational equivalence over `L`. |
| 15 | L155 | `def` | `FieldCase.Smooth` | **FAITHFUL** — Smoothness of relative dimension `n` over base ring `A`. |
| 16 | L160 | `def` | `FieldCase.GoodOutside` | **FAITHFUL** — Good reduction outside `S` via `GL_N(K)`-conjugate Zariski closure over `𝒪_v`. |
| 17 | L164 | `def` | `FieldCase.IsGeneral` | **FAITHFUL** — Smooth, cut out in degree `d`, general type. |
| 18 | L180 | `def` | `GeneralTypeCase.Local` | **FAITHFUL** — Local ring of projective model `x` at the center of valuation `O`. |
| 19 | L184 | `def` | `GeneralTypeCase.SameModel` | **FAITHFUL** — Equality of local rings at all valuations (isomorphism of proper models). |
| 20 | L187 | `def` | `GeneralTypeCase.Generate` | **FAITHFUL** — Basepoint-free pluricanonical system `|m K_X|` generated by `ψ`. |
| 21 | L194 | `def` | `GeneralTypeCase.Isomorphic` | **FAITHFUL** — Isomorphism of projective varieties via `SameModel`. |
| 22 | L197 | `def` | `GeneralTypeCase.IsCanonicallyPolarised` | **FAITHFUL** — `K_X` ample (`Generate` + `SameModel`). |
| 23 | L202 | `def` | `GeneralTypeCase.IsMinimalSurface` | **FAITHFUL** — Smooth general-type surface with basepoint-free `|m K_X|` (`K_X` nef). |
| 24 | L205 | `def` | `GeneralTypeCase.IsRigid` | **FAITHFUL** — Canonically polarised OR minimal surface of general type. |
| 25 | L218 | `def` | `GeneralCase.General` | **FAITHFUL** — Effective Shafarevich conjecture for general-type (up to birationality) and rigid (up to isomorphism) varieties. |
| 26 | L234 | `def` | `Hypersurfaces` | **FAITHFUL** — `EffectiveCase.Count ∧ EffectiveCase.Szpiro`. |
| 27 | L237 | `def` | `Varieties` | **FAITHFUL** — `GeneralCase.General`. |
| 28 | L240 | `def` | `ShafarevichVarieties.Statement` | **FAITHFUL** — `Hypersurfaces ∧ Varieties`. |

*(Plus `theorem statement : Statement := sorry` at L243.)*

---

## 3. Formal Lean Verification in `Audit/ShardD.lean`

All **17 formal theorems** (plus `noncomputable def projLineRat`) in `Audit/ShardD.lean` compiled cleanly via `lake build Audit.ShardD` with **zero warnings**, **zero `sorry`s**, and **zero custom axioms**:

1. **`VojtaConjecture` non-vacuity & edge-case witnesses (4 theorems):**
   - `Audit.ShardD.vojta_hasNormalCrossings_one` — non-vacuity witness for `HasNormalCrossings (1 : ℚ)` (`R = ℚ`, `r = 0`).
   - `Audit.ShardD.vojta_exceptional_zero_false` — proves `¬ Exceptional 0 t` in any nontrivial commutative ring.
   - `Audit.ShardD.vojta_exceptional_fin0_false` — proves `¬ Exceptional e (Fin.elim0 : Fin 0 → F)` in characteristic 0 (no vacuous exceptional locus in dimension 0).
   - `Audit.ShardD.vojta_place_bound_ge_one` — proves `1 ≤ w.bound N` for all places `w` and `N : ℕ+`.
2. **`BombieriLangConjecture` & `BombieriLangHypersurface` edge-case & textbook bridges (3 theorems + 1 def):**
   - `Audit.ShardD.bombieriLang_isGeneralType_zero` — formally proves `IsGeneralType ℚ ℚ 0`, certifying why `0 < n` is required in `BombieriLang`, `OneHypersurface`, and `OneHypersurfaceOver`.
   - `Audit.ShardD.bombieriLang_hyperbolic_hypersurface_finite` — textbook-equivalence bridge from `BombieriLangConjecture.Statement` to finiteness of `F`-rational points on any Brody-hyperbolic projective hypersurface `V(P) ⊂ ℙ^{N-1}_k`.
   - `Audit.ShardD.projLineRat` & `Audit.ShardD.projLineRat_has_point` — non-vacuity witness for `BombieriLangHypersurface.ProjVariety ℚ` (`ℙ^1_ℚ`) and `ProjVariety.IsPoint`.
3. **`BombieriLangHeights` non-vacuity & Kobayashi/Brody hyperbolicity bridges (5 theorems):**
   - `Audit.ShardD.noEntireCurve_point` & `Audit.ShardD.not_noEntireCurve_projLine` — proves `NoEntireCurve` holds on a point in `ℙ^1(ℂ)` and fails on all of `ℙ^1(ℂ)` (`z ↦ [1 : z]`).
   - `Audit.ShardD.hyperbolicModulo_point` & `Audit.ShardD.not_hyperbolicModulo_projLine` — proves `HyperbolicModulo _ ∅` holds on a point and fails on `ℙ^1(ℂ)` via explicit Poincaré holomorphic disc chains of length `< ε`, certifying `Chain` and `HyperbolicModulo` faithfully capture Kobayashi hyperbolicity.
   - `Audit.ShardD.searchProcedure_eval_witness` — non-vacuity witness for `SearchProcedure.val` and `SearchHeights.zerosOf`.
4. **`UniformBombieriLang` non-vacuity & `GeneralType k k` certification (2 theorems):**
   - `Audit.ShardD.uniform_generalType_self` — proves `UniformBombieriLang.BirationalTypes.GeneralType k k` for any field `k` (certifying `Count` is non-vacuous on varieties with closed points).
   - `Audit.ShardD.uniform_origin_cutOut_irred` — non-vacuity witness for `CutOutInWeight 1` and `Irred`.
5. **`ShafarevichVarieties` smoothness discrimination & `n = 0, N = 1` witness (3 theorems):**
   - `Audit.ShardD.fermatCubic_isSmoothForm` — proves `IsSmoothForm (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ)`.
   - `Audit.ShardD.cuspidalCubic_not_isSmoothForm` — proves `¬ IsSmoothForm (X 0 ^ 2 * X 2 - X 1 ^ 3 : MvPolynomial (Fin 3) ℚ)` at `[0 : 0 : 1]`.
   - `Audit.ShardD.projectivePoint_isSmooth` — proves `ProjectiveVarieties.SmoothCase.IsSmooth 0 (⊥ : Ideal (MvPolynomial (Fin 1) ℚ))`.

### Kernel & Integrity Verification
- `lake build Audit.ShardD`: `Build completed successfully (18263 jobs).` (0 errors, 0 warnings in `Audit/ShardD.lean`)
- `#print axioms` on all 17 theorems: every theorem depends strictly on `[propext, Classical.choice, Quot.sound]` (0 `sorryAx`, 0 custom axioms).
- `sha256sum -c SHA256SUMS.txt`: `41/41 OK`.

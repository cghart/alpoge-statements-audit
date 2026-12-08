# Shard C1 Adversarial Red-Team Audit Report

**Scope:** 7 files in `StatementsOnly/` (Abc, Szpiro, Effective Shafarevich & Bogomolov–Miyaoka–Yau):
1. `AbcInequalityRationals.lean`
2. `AbcInequalityFields.lean`
3. `AbcInequalityRelative.lean`
4. `SzpiroConjecture.lean`
5. `SzpiroConjectureSharp.lean`
6. `EffectiveShafarevich.lean`
7. `BogomolovMiyaokaYau.lean`

**Declaration Count Summary (exact match to the 1,121-definition repo census):**

| File | `def` | `abbrev` | `structure` | `inductive` | **Total (Audit Count)** | `instance` | `theorem` | Overall Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `AbcInequalityRationals.lean` | 5 | 0 | 0 | 0 | **5** | 0 | 1 | **FAITHFUL** |
| `AbcInequalityFields.lean` | 8 | 0 | 0 | 0 | **8** | 0 | 1 | **FAITHFUL** |
| `AbcInequalityRelative.lean` | 12 | 0 | 0 | 0 | **12** | 0 | 1 | **FAITHFUL** |
| `SzpiroConjecture.lean` | 30 | 0 | 0 | 1 | **31** | 0 | 1 | **FAITHFUL** |
| `SzpiroConjectureSharp.lean` | 37 | 0 | 0 | 1 | **38** | 0 | 1 | **FAITHFUL** |
| `EffectiveShafarevich.lean` | 12 | 1 | 1 | 0 | **14** | 2 | 1 | **FAITHFUL** |
| `BogomolovMiyaokaYau.lean` | 41 | 4 | 3 | 0 | **48** | 2 | 1 | **FAITHFUL** |
| **Shard C1 Total** | **145** | **5** | **4** | **2** | **156** | **4** | **7** | **7/7 FAITHFUL** |

---

## Executive Summary of Red-Team Findings

- **Zero vacuity bugs or false edge-case bugs found** across all 156 definitions/structures/abbrevs/inductives in Shard C1.
- **Key traps explicitly checked and cleared:**
  1. **Division elaboration (`1 / (n + 1)` and `(12 / k : ℝ)`):** All occurrences of `1 / (n + 1)` in `AbcInequalityRationals`, `AbcInequalityFields`, `AbcInequalityRelative`, `SzpiroConjecture`, `SzpiroConjectureSharp`, and `BogomolovMiyaokaYau`, as well as `(12 / k : ℝ)` in `SzpiroConjectureSharp.OverRationals` and `(2 * g + 1) / (g - 1)` in `BogomolovMiyaokaYau.BoundsWith`, sit in expected type `ℝ` and elaborate as real division (formally certified in `Audit/ShardC1.lean`).
  2. **Radical zero/unit traps (`a = 0`, `b = 0`, `x = 0, 1`):** In `AbcInequalityRationals`, `0 < a`, `0 < b`, `a + b = c` forces `a * b * c ≥ 2`, so `naturalRadical (a * b * c) ≥ 2 > 0`. In `AbcInequalityFields` and `AbcInequalityRelative`, `x ≠ 0` and `x ≠ 1` ensure `{v | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}` is finite so `∑ᶠ` never degenerates to `0` by infinite support.
  3. **Bad reduction & conductor at primes dividing `2, 3`:**
     - Over number fields (`SzpiroConjecture`, `SzpiroConjectureSharp`), `condExp` defines the *tame* conductor exponent (`0`, `1`, `2`), which satisfies `condExp v W ≤ f_v` at all primes (including wild additive reduction at `v ∣ 2, 3`). Using `logTameCond` on the RHS makes the inequality *stronger* than using the full conductor, while remaining true because wild ramification contributes only $O_d(1)$, absorbed into `C d m`.
     - Over `ℚ`, `Corollaries.ConductorCount` encodes **Tate's algorithm** (`IsTateForm`) and **Ogg's formula** (`oggValues`, `conductorExponent`) over `ℤ_[p]` for *all* primes `p` (including `p = 2, 3`). Every non-`typeI` / non-`typeIStar (n+1)` condition forces minimality; `HasStarOrders` uses `ℕ` division `((n + 4) / 2)` and `((n + 5) / 2)` which matches Silverman *Advanced Topics* IV.9 Step 7 for both odd and even $n \ge 1$.
  4. **Faltings height & Tamagawa product (`SzpiroConjectureSharp`):** `curveArea` integrates `2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹` (locally $L^1$ at simple roots and $O(|x|^{-3})$ at $\infty$), matching $\frac{i}{2}\int_{E(\mathbb{C})} \omega \wedge \bar\omega$. `nonsingularPoints W` accurately captures $E_0(\mathbb{Q}_p)$ (including `.zero`), so `localIndex W = [E(ℚ_p) : E_0(ℚ_p)] = c_p` for globally minimal $W / \mathbb{Z}$.
  5. **`Scheme.{0}` universe restrictions (`EffectiveShafarevich`, `BogomolovMiyaokaYau`):** Since base fields `F : Type` live in universe `0`, all smooth projective curves over `F` and their integral models over `𝓞 F` or `Local l` admit representatives in `Scheme.{0}`. No vacuity.
  6. **Arithmetic BMY self-certification (`BogomolovMiyaokaYau`):** `Statement` bundles 6 explicit consistency/characterization certificates (`SectionIdentities`, `DegreeIdentities`, `NodeIdentities`, `RankEq`, `FibreIdentities`, `GlobalModel`) alongside `ComputableBounds`. In particular, `GlobalModel` asserts the existence of a genus $g \ge 2$ curve over `ℚ` with a stable model over `𝓞 ℚ` (true e.g. for modular curves $X_0(N)$ of squarefree level such as $X_0(23)$), ruling out vacuity of `IsStable` / `SmoothCurve`.
  7. **`ℕ` subtraction & `ℕ∞.toNat` checks:** `8 * C.genus - 8` in `EffectiveShafarevich` is guarded by `2 ≤ C.genus` ($\ge 8$). `(min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat` in `BogomolovMiyaokaYau.BoundsWith` is guarded by `2 ≤ g` and capped at `2 * g - 2`, so `.toNat` never truncates `⊤` to `0`.

---

## Detailed File-by-File & Per-Definition Audit

### 1. `StatementsOnly/AbcInequalityRationals.lean` (5 defs, 1 theorem)

| # | Line | Kind | Declaration | Verdict | Audit Notes |
|---:|---:|---|---|---|---|
| 1 | 15 | `def` | `AbcStatement.naturalRadical` | FAITHFUL | `∏ p ∈ m.primeFactors, p`. Equals $\operatorname{rad}(m)$ for all $m \ge 1$; returns `1` for $m = 0, 1$ (never called at $0$ since $a, b > 0, a+b=c \implies abc \ge 2$). |
| 2 | 17 | `def` | `AbcStatement.NaturalInequalityAt` | FAITHFUL | Quantifies over `a b c : ℕ` with `0 < a`, `0 < b`, `a.Coprime b`, `a + b = c` (which implies pairwise coprimality). |
| 3 | 28 | `def` | `AbcStatement.tower` | FAITHFUL | Iterated base-2 exponentiation $2 \uparrow\uparrow h$ starting from `x`; strictly positive for all `h, x`. |
| 4 | 40 | `def` | `AbcStatement.AbcInequality` | FAITHFUL | Effective abc for $\varepsilon = 1/(n+1)$ (elaborated in `ℝ`) with explicit constant `tower 3 (12 * n + 90)`. Strictly implies textbook abc for all $\varepsilon > 0$. |
| 5 | 46 | `def` | `Statement` | FAITHFUL | Alias for `AbcStatement.AbcInequality`. |

### 2. `StatementsOnly/AbcInequalityFields.lean` (8 defs, 1 theorem)

| # | Line | Kind | Declaration | Verdict | Audit Notes |
|---:|---:|---|---|---|---|
| 1 | 17 | `def` | `AbcStatement.absoluteLogHeight` | FAITHFUL | `logHeight₁ x / finrank ℚ F` — normalized absolute logarithmic Weil height $h(x)$ (verified against Mathlib's `Height.logHeight₁`). |
| 2 | 19 | `def` | `AbcStatement.logarithmicRadical` | FAITHFUL | Normalized sum of $\log N(\mathfrak{p}_v)$ over finite places where $v(x) \ne 1$ or $v(x-1) \ne 1$. Finite support for $x \ne 0, 1$. Exact Vojta/Elkies radical. |
| 3 | 31 | `def` | `AbcStatement.tower` | FAITHFUL | Same as in `AbcInequalityRationals`. |
| 4 | 45 | `def` | `AbcStatement.SharpInequalityAt` | FAITHFUL | Exact number-field abc inequality for degree `d` with $\frac{1}{d}\log|D_F|$. `d = 0` is vacuously true since `0 < finrank ℚ F`. |
| 5 | 57 | `def` | `AbcStatement.SharpInequalityAllDegrees` | FAITHFUL | Explicit triple-exponential constant in `d, n`. |
| 6 | 68 | `def` | `Arithmetic.FixedDegree.SharpInequalityFixedDegree` | FAITHFUL | Explicit double-exponential constant in `d, n`. |
| 7 | 76 | `def` | `Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree` | FAITHFUL | Uniform-in-degree form with explicit `(1 + Real.log (finrank ℚ F)) ^ (2 ^ (2 ^ 13 * (t + 2)))` dependence. |
| 8 | 82 | `def` | `Statement` | FAITHFUL | Conjunction of all three forms. |

### 3. `StatementsOnly/AbcInequalityRelative.lean` (12 defs, 1 theorem)

| # | Line | Kind | Declaration | Verdict | Audit Notes |
|---:|---:|---|---|---|---|
| 1 | 14 | `def` | `AbcStatement.absoluteLogHeight` | FAITHFUL | Identical to `AbcInequalityFields`. |
| 2 | 16 | `def` | `AbcStatement.logarithmicRadical` | FAITHFUL | Identical to `AbcInequalityFields`. |
| 3 | 25 | `def` | `Arithmetic.RelativeForm.RelativeAt` | FAITHFUL | Relative-degree `r = [F : k]` abc inequality over base field `k`; specializes at `k = ℚ` to fixed-degree number-field abc. |
| 4 | 35 | `def` | `Arithmetic.FixedDegree.AbcRelativeFixedDegree` | FAITHFUL | Explicit double-exponential `C`, exponential `E` in `r, n`. |
| 5 | 43 | `def` | `Arithmetic.ConstantSlope.AllFieldsAt` | FAITHFUL | All-fields abc with radical slope `A`, discriminant slope `B`, and polylog-degree additive error `C * (1 + log d)^E`. |
| 6 | 46 | `def` | `Arithmetic.ConstantSlope.SlopeTwoWith` | FAITHFUL | Slope $2 + 1/(t+1)$ on both radical and discriminant. |
| 7 | 48 | `def` | `Arithmetic.ConstantSlope.SlopeOneWith` | FAITHFUL | Slope $1 + 1/(t+1)$ on radical, explicit `B t` on discriminant. |
| 8 | 54 | `def` | `Arithmetic.ConstantSlope.SlopeTwoExplicit` | FAITHFUL | Explicit constants for slope $2 + \varepsilon$. |
| 9 | 56 | `def` | `Arithmetic.ConstantSlope.SlopeOneExplicit` | FAITHFUL | Explicit constants for slope $1 + \varepsilon$. |
| 10 | 61 | `def` | `RelativeForm` | FAITHFUL | Alias for `AbcRelativeFixedDegree`. |
| 11 | 64 | `def` | `AllDegrees` | FAITHFUL | Conjunction `SlopeTwoExplicit ∧ SlopeOneExplicit`. |
| 12 | 67 | `def` | `Statement` | FAITHFUL | Conjunction `RelativeForm ∧ AllDegrees`. |

### 4. `StatementsOnly/SzpiroConjecture.lean` (30 defs + 1 inductive = 31, 1 theorem)

| # | Line | Kind | Declaration | Verdict | Audit Notes |
|---:|---:|---|---|---|---|
| 1 | 11 | `def` | `AbcStatement.tower` | FAITHFUL | Standard. |
| 2 | 21 | `def` | `Arithmetic.ExplicitConstantsForm.integerConstant` | FAITHFUL | `tower 3 (12 * n + 90)`. |
| 3 | 23 | `def` | `Arithmetic.ExplicitConstantsForm.sharpConstant` | FAITHFUL | `tower (100 * (d + 1)) (d + n)`. |
| 4 | 31 | `def` | `Corollaries.IsGloballyMinimal` | FAITHFUL | Minimizes `|W.Δ|` among all `ℤ`-models isomorphic to `W` over `ℚ`; exact over PID `ℤ`. |
| 5 | 39 | `def` | `Corollaries.DivAt` | FAITHFUL | `v.valuation F x ≤ WithZero.exp (-(n : ℤ))`, i.e., $\operatorname{ord}_v(x) \ge n$. |
| 6 | 42 | `def` | `Corollaries.IntegralAt` | FAITHFUL | All five Weierstrass coefficients $a_i$ have $\operatorname{ord}_v(a_i) \ge 0$. |
| 7 | 45 | `def` | `Corollaries.IsModelAt` | FAITHFUL | `F`-isomorphic `v`-integral model. |
| 8 | 48 | `def` | `Corollaries.minDiscOrd` | FAITHFUL | `sInf` of $\operatorname{ord}_v(W'.\Delta)$ over `v`-integral models; nonempty when `W.Δ ≠ 0`. |
| 9 | 52 | `def` | `Corollaries.condExp` | FAITHFUL | Tame conductor exponent: `0` (good), `1` (multiplicative: $v(\Delta_{\min})>0, v(c_4)=0$), `2` (additive). Always $\le f_v$, strengthening the inequality. |
| 10 | 57 | `def` | `Corollaries.logMinDisc` | FAITHFUL | Normalized minimal discriminant log-norm. |
| 11 | 61 | `def` | `Corollaries.logTameCond` | FAITHFUL | Normalized tame conductor log-norm. |
| 12 | 79 | `def` | `Corollaries.szpiroIndex` | FAITHFUL | `36 * m + 40`. |
| 13 | 81 | `def` | `Corollaries.SzpiroFieldSharpWith` | FAITHFUL | Number-field Szpiro inequality with slope $6 + 1/(m+1)$ on `logTameCond + log|D_F|/d`. |
| 14 | 87 | `def` | `Corollaries.szpiroFieldSharpConst` | FAITHFUL | `7 * C d (szpiroIndex m) + 72`. |
| 15 | 95 | `inductive` | `Corollaries.ConductorCount.KodairaSymbol` | FAITHFUL | All 8 Kodaira families (`I_n, II, III, IV, I_n^*, IV^*, III^*, II^*`). |
| 16 | 105 | `def` | `KodairaSymbol.componentCount` | FAITHFUL | Exact Néron special fiber component counts $m_p$: $\max(n,1), 1, 2, 3, n+5, 7, 8, 9$. |
| 17 | 117 | `def` | `HasCoefficientOrders` | FAITHFUL | $p^{i_k} \mid a_k$ in `ℤ_[p]`. |
| 18 | 121 | `def` | `HasCuspAtOrigin` | FAITHFUL | $p \mid a_3, a_4, a_6, b_2$ (Tate Step 3). |
| 19 | 124 | `def` | `cubicDisc` | FAITHFUL | $p^6 \cdot \operatorname{disc}(T^3 + a_{2,1} T^2 + a_{4,2} T + a_{6,3})$ (Tate Step 6). |
| 20 | 128 | `def` | `HasStarOrders` | FAITHFUL | $i_1=1, i_2=1, i_3=\lfloor(n+4)/2\rfloor, i_4=\lfloor(n+5)/2\rfloor, i_6=n+3$ and $p^2 \nmid a_2$; exact for Tate Step 7 ($I_n^*$, $n \ge 1$). |
| 21 | 131 | `def` | `SatisfiesStarCondition` | FAITHFUL | Odd $n$: $p^{n+4} \nmid b_6$; even $n$: $p^{n+5} \nmid (a_4^2 - 4a_2 a_6)$. Exact for Tate Step 7. |
| 22 | 135 | `def` | `IsTateForm` | FAITHFUL | Full Tate algorithm classification in all residue characteristics including $p = 2, 3$. |
| 23 | 148 | `def` | `IsModelOf` | FAITHFUL | `ℤ_[p]`-model of `E / ℚ_[p]`. |
| 24 | 151 | `def` | `oggValues` | FAITHFUL | Set of `f` satisfying Ogg's formula `f + m_p = v_p(Δ) + 1` for a Tate-form model. |
| 25 | 155 | `def` | `conductorExponent` | FAITHFUL | `sInf (oggValues E)`, equals exact $f_p$. |
| 26 | 157 | `def` | `conductor` | FAITHFUL | `∏ᶠ p : Nat.Primes, p ^ conductorExponent (E.baseChange ℚ_[p])`, exact conductor $N_E$. |
| 27 | 170 | `def` | `Corollaries.sizeRoot` | FAITHFUL | $6 (K (36 N)^{1+\varepsilon})^{1/(2(1-5\varepsilon))}$; since $\varepsilon = 1/(n+6) \le 1/6 < 1/5$, $B^{12} \asymp N^{6(1+\varepsilon)/(1-5\varepsilon)} \to N^6$. |
| 28 | 175 | `def` | `OverField` | FAITHFUL | Effective Szpiro over all number fields. |
| 29 | 178 | `def` | `ConstantComputable` | FAITHFUL | `Computable₂` of the explicit constant. |
| 30 | 182 | `def` | `OverRationals` | FAITHFUL | Effective generalized Szpiro (`max(|c₄|³, c₆², 1728|Δ|) ≤ B^12`) over `ℚ`. |
| 31 | 188 | `def` | `Statement` | FAITHFUL | Conjunction `OverField ∧ ConstantComputable ∧ OverRationals`. |

### 5. `StatementsOnly/SzpiroConjectureSharp.lean` (37 defs + 1 inductive = 38, 1 theorem)

Reuses 25 identical definitions from `SzpiroConjecture.lean` (`tower`, `integerConstant`, `IsGloballyMinimal`, `DivAt`, `IntegralAt`, `IsModelAt`, `minDiscOrd`, `condExp`, `logMinDisc`, `logTameCond`, `SzpiroFieldSharpWith`, `KodairaSymbol`, `componentCount`, `HasCoefficientOrders`, `HasCuspAtOrigin`, `cubicDisc`, `HasStarOrders`, `SatisfiesStarCondition`, `IsTateForm`, `IsModelOf`, `oggValues`, `conductorExponent`, `conductor`, `sizeRoot`, plus `absoluteLogHeight` from `AbcInequalityFields`). The 13 new/modified definitions are:

| # | Line | Kind | Declaration | Verdict | Audit Notes |
|---:|---:|---|---|---|---|
| 1 | 73 | `def` | `Corollaries.jInv` | FAITHFUL | `W.c₄ ^ 3 / W.Δ`, exact $j$-invariant. |
| 2 | 89 | `def` | `Corollaries.twoCubic` | FAITHFUL | `4 x^3 + b₂ x^2 + 2 b₄ x + b₆ = (2y + a₁x + a₃)^2`. |
| 3 | 92 | `def` | `Corollaries.curveArea` | FAITHFUL | `2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹ = (i/2) ∫_{E(ℂ)} ω ∧ ω̄`; finite and positive for $\Delta \ne 0$. |
| 4 | 94 | `def` | `Corollaries.faltingsHeightInt` | FAITHFUL | `-(1/2) * log (curveArea W_ℂ)`, Faltings height of a globally minimal `ℤ`-model. |
| 5 | 101 | `def` | `Corollaries.naiveCurveHeight` | FAITHFUL | `logMinDisc W + (∑ σ, log (max 1 ‖σ (jInv W)‖)) / [F : ℚ]`. |
| 6 | 118 | `def` | `Corollaries.JInvariantHeightFieldSharpWith` | FAITHFUL | Sharp bound on $h(j(E))$ with slope $6 + 1/(m+1)$. |
| 7 | 124 | `def` | `Corollaries.GeneralisedSzpiroFieldSharpWith` | FAITHFUL | Sharp bound on `naiveCurveHeight W` with slope $6 + 1/(m+1)$. |
| 8 | 221 | `def` | `Corollaries.nonsingularPoints` | FAITHFUL | Exact $E_0(\mathbb{Q}_p)$ (`.zero` included; affine $(x,y)$ excluded iff $\|x\| \le 1$ and both partials have norm $< 1$). |
| 9 | 226 | `def` | `Corollaries.localIndex` | FAITHFUL | `[E(ℚ_p) : E_0(ℚ_p)] = c_p`, exact local Tamagawa number. |
| 10 | 229 | `def` | `Corollaries.tamagawaProduct` | FAITHFUL | `∏ᶠ p, c_p`, exact Tamagawa product. |
| 11 | 237 | `def` | `OverField` | FAITHFUL | Sharp double-exponential constant for all three field bounds. |
| 12 | 242 | `def` | `OverRationals` | FAITHFUL | Generalized Szpiro + Faltings height bound `≤ log B` + subpolynomial Tamagawa bound `≤ (2k)^(2^k) * B^(12/k)` (real division `12 / (k : ℝ)` verified!). |
| 13 | 249 | `def` | `Statement` | FAITHFUL | Conjunction `OverField ∧ OverRationals`. |

### 6. `StatementsOnly/EffectiveShafarevich.lean` (12 defs + 1 abbrev + 1 structure = 14, 2 instances, 1 theorem)

| # | Line | Kind | Declaration | Verdict | Audit Notes |
|---:|---:|---|---|---|---|
| 1 | 15 | `def` | `AbcStatement.absoluteLogHeight` | FAITHFUL | Identical to `AbcInequalityFields`. |
| 2 | 25 | `def` | `Arithmetic.CurveReduction.HasPlaneModel` | FAITHFUL | Irreducible bivariate polynomial `G` of degree `≤ n` generating `K/F` with `∑ h(G_m) ≤ B`. By Northcott, implies finiteness of isomorphism classes. |
| 3 | 29 | `def` | `Arithmetic.CurveReduction.conductorSize` | FAITHFUL | `1 + (∑_{l ∈ S} log N(l)) / [F : ℚ] + log |D_F| ≥ 1`. |
| 4 | 42 | `def` | `Arithmetic.SmoothCurve.formsOn` | FAITHFUL | $F$-span of $\{c\,du : c, u \in A\}$ in $\Omega^1_{K/F}$. |
| 5 | 45 | `def` | `Arithmetic.SmoothCurve.constants` | FAITHFUL | Structure map $R \to K(X)$. |
| 6 | 49 | `def` | `Arithmetic.SmoothCurve.localRing` | FAITHFUL | Stalk $\mathcal{O}_{X, x}$ embedded in $K(X)$. |
| 7 | 52 | `structure` | `Arithmetic.SmoothCurve` | FAITHFUL | Smooth of rel. dim 1, proper, geometrically integral `Scheme.{0}` over `Spec F`. |
| 8 | 67 | `abbrev` | `Arithmetic.SmoothCurve.field` | FAITHFUL | Function field $F(C)$. (Instances at L65, L69 are faithful.) |
| 9 | 71 | `def` | `Arithmetic.SmoothCurve.forms` | FAITHFUL | $\bigcap_x \Omega^1_{\mathcal{O}_{C,x}/F} = H^0(C, \Omega^1_{C/F})$. |
| 10 | 73 | `def` | `Arithmetic.SmoothCurve.genus` | FAITHFUL | `finrank F C.forms`, exact geometric genus $g(C)$. |
| 11 | 75 | `def` | `Arithmetic.SmoothCurve.HasGoodReduction` | FAITHFUL | Existence of smooth proper model over `Spec O` with pullback generic fiber `C`. |
| 12 | 80 | `def` | `Arithmetic.SmoothCurve.IsGoodOutside` | FAITHFUL | Good reduction at all finite places `l ∉ S`. |
| 13 | 93 | `def` | `Arithmetic.SmoothCurve.SmallModel` | FAITHFUL | For `2 ≤ C.genus` and `C.IsGoodOutside S`, plane model of degree `≤ 8g - 8` (no underflow since `g ≥ 2`) and height `≤ A(g + d) * conductorSize F S`. |
| 14 | 99 | `def` | `Statement` | FAITHFUL | `SmallModel (fun b => ack 28 (b + 5))`. |

### 7. `StatementsOnly/BogomolovMiyaokaYau.lean` (41 defs + 4 abbrevs + 3 structures = 48, 2 instances, 1 theorem)

Reuses 7 `SmoothCurve` declarations from `EffectiveShafarevich.lean` (`formsOn`, `constants`, `localRing`, `SmoothCurve`, `field`, `forms`, `genus`, plus the 2 instances). The 41 additional declarations (total 48) are:

| # | Line | Kind | Declaration | Verdict | Audit Notes |
|---:|---:|---|---|---|---|
| 1 | 68 | `def` | `SmoothCurve.power` | FAITHFUL | $\omega^{\otimes m} \in \bigotimes_K^m \Omega^1_{K/k}$. |
| 2 | 70 | `def` | `SmoothCurve.pluriformsOn` | FAITHFUL | Regular $m$-pluricanonical forms on $A \subset K$. |
| 3 | 75 | `def` | `SmoothCurve.HasValue` | FAITHFUL | Evaluation $f(p) = z \in \mathbb{C}$ via stalk at closed point. |
| 4 | 80 | `def` | `SmoothCurve.pluriforms` | FAITHFUL | $H^0(C \setminus T, \Omega^{\otimes m})$. |
| 5 | 83 | `def` | `SmoothCurve.mass` | FAITHFUL | $\int_{C_\sigma(\mathbb{C})} |s|^{2/m} |dt|^2$ via fiberwise sum over $t(q) = T$. |
| 6 | 88 | `def` | `SmoothCurve.IsBaseChange` | FAITHFUL | Pullback square $C' \cong C \times_F E$. |
| 7 | 105 | `def` | `SmoothCurve.jacobianWith` | FAITHFUL | $(n+1)\times(n+1)$ Jacobian determinant $\det \partial(p, f_1, \dots, f_n)/\partial(x_0, \dots, x_n)$. |
| 8 | 108 | `def` | `SmoothCurve.IsDualising` | FAITHFUL | Derivation given by `jacobianWith` for a codim-$n$ presentation; encodes local basis of $\omega_{B/A}$. |
| 9 | 111 | `def` | `SmoothCurve.IsNodal` | FAITHFUL | `FormallyUnramified A (B ⧸ span (range δ))`; characterizes at-worst nodal singularities. |
| 10 | 121 | `abbrev` | `SmoothCurve.PlaneRing` | FAITHFUL | $A[X_0, X_1] / (f)$. |
| 11 | 135 | `def` | `Parshin.SchemeSetting.IsChart` | FAITHFUL | Affine open $U$ over affine $V$ with dualising nodal derivation $\delta$. |
| 12 | 143 | `def` | `Parshin.SchemeSetting.restrict` | FAITHFUL | Restriction $\Gamma(\mathcal{X}, U) \to E(C)$ via generic point. |
| 13 | 146 | `structure` | `Parshin.SchemeSetting.IsModel` | FAITHFUL | Proper, flat, geometrically reduced model with generic fiber $C$, covered by nodal dualising charts. |
| 14 | 154 | `def` | `Parshin.SchemeSetting.IsGenerator` | FAITHFUL | Local basis $\vartheta$ of $\omega_{\mathcal{X}/T}$ on $U$. |
| 15 | 158 | `def` | `Parshin.SchemeSetting.IsStable` | FAITHFUL | `IsModel` + ampleness of $\omega_{\mathcal{X}/R}$ (affine non-vanishing open neighborhoods). |
| 16 | 162 | `def` | `Parshin.SchemeSetting.integral` | FAITHFUL | $L^{2/m}$ integral of linear combination $\sum c_j s_j$ against `a • volume`. |
| 17 | 166 | `def` | `Parshin.SchemeSetting.wedgeNorm` | FAITHFUL | Hadamard-type determinant norm $\inf_{\det\gamma = 1} \prod_k \operatorname{integral}(\gamma_k)^{m/2}$. |
| 18 | 171 | `def` | `Parshin.SchemeSetting.GlobalSections` | FAITHFUL | $H^0(\mathcal{X}, \omega_{\mathcal{X}/\mathcal{O}_E}^{\otimes m})$ as intersection over local dualising charts. |
| 19 | 174 | `structure` | `Parshin.SchemeSetting.IsFrame` | FAITHFUL | Full-rank $\mathcal{O}_E$-independent frame of `GlobalSections` written against transcendental coordinate $t$. |
| 20 | 182 | `def` | `Parshin.SchemeSetting.wedgeIndex` | FAITHFUL | Lattice index $[\bigwedge^n M : R \cdot (\xi_1 \wedge \dots \wedge \xi_n)]$. |
| 21 | 185 | `def` | `Parshin.SchemeSetting.detDegree` | FAITHFUL | Arakelov degree $\log(\text{wedgeIndex}) - \sum_\sigma \log(\text{wedgeNorm})$. |
| 22 | 189 | `def` | `Parshin.SchemeSetting.ForModels` | FAITHFUL | Universal quantifier over number fields, curves, and semistable models with $m > 0$. |
| 23 | 194 | `def` | `Parshin.SchemeSetting.SectionIdentities` | FAITHFUL | Self-certification of `GlobalSections` (chart injectivity, local/global equivalence, finite rank, generic-fiber span). |
| 24 | 201 | `def` | `Parshin.SchemeSetting.DegreeIdentities` | FAITHFUL | Self-certification of `detDegree` (frame existence, finiteness/positivity, mass identity, scaling law). |
| 25 | 211 | `abbrev` | `Parshin.SchemeSetting.NodeRing` | FAITHFUL | $A[X_0, X_1] / (X_0 X_1 - b)$. |
| 26 | 213 | `def` | `Parshin.SchemeSetting.IsNode` | FAITHFUL | Étale-local isomorphism to `Spec (NodeRing b)` at $(X_0, X_1)$. |
| 27 | 222 | `def` | `Parshin.SchemeSetting.IsThick` | FAITHFUL | Node of thickness $m$: `IsNode f y (π^m)` for uniformizer $\pi \in P \setminus P^2$. |
| 28 | 224 | `def` | `Parshin.SchemeSetting.Node` | FAITHFUL | Geometric nodes over prime $P$ with their thickness $m$. |
| 29 | 229 | `def` | `Parshin.SchemeSetting.NodeIdentities` | FAITHFUL | Self-certification of `IsThick`/`Node` (exact non-smooth locus, unique $m > 0$, uniformizer independence, finiteness). |
| 30 | 240 | `abbrev` | `Parshin.SchemeSetting.Local` | FAITHFUL | Valuation ring $\mathcal{O}_{F, l}$. |
| 31 | 242 | `def` | `Parshin.SchemeSetting.nu` | FAITHFUL | Minimum node count $\nu(C, l) \in \mathbb{N}_\infty$ over semistable local models. |
| 32 | 245 | `def` | `Parshin.SchemeSetting.rho` | FAITHFUL | Piecewise-smooth concave function $\rho_g(s) \in [0, 2g-2]$ (continuous at $3s = g-1$, real arithmetic). |
| 33 | 247 | `def` | `Parshin.SchemeSetting.tau` | FAITHFUL | Local thickness invariant $\tau(C, l) \in [0, 2g-2]$. |
| 34 | 250 | `def` | `Parshin.SchemeSetting.nodeSum` | FAITHFUL | $\sum_P \sum_q m_q \log N(P)$, total weighted node thickness. |
| 35 | 265 | `def` | `Parshin.SchemeSetting.ForCurves` | FAITHFUL | Quantifies over curve $C/F$ and base change $C'/E$ with semistable model $\mathcal{X}/\mathcal{O}_E$. |
| 36 | 271 | `def` | `Parshin.SchemeSetting.RankEq` | FAITHFUL | Riemann–Roch rank identities: $\operatorname{rank} H^0(\omega) = g$, $\operatorname{rank} H^0(\omega^{\otimes m}) = (2m-1)(g-1)$ ($m \ge 2$). |
| 37 | 274 | `def` | `Parshin.SchemeSetting.FibreIdentities` | FAITHFUL | Equivalence of `IsModel` with proper flat models having smooth-or-nodal geometric fibers. |
| 38 | 280 | `def` | `Parshin.SchemeSetting.BoundsWith` | FAITHFUL | All 4 arithmetic BMY inequalities for $\kappa$ and $\delta$ with Parshin/Miyaoka–Yau slopes $2g-2$ and $4g+2$, plus finiteness of bad places. |
| 39 | 300 | `def` | `Parshin.SchemeSetting.GlobalModel` | FAITHFUL | Built-in non-vacuity certificate: existence of genus $g \ge 2$ curve over `ℚ` with stable model over `𝓞 ℚ`. |
| 40 | 313 | `def` | `Parshin.SchemeSetting.ComputableBounds` | FAITHFUL | Computable constant $A(g, d, n)$ for `BoundsWith g d ε (A (g, d, n))` whenever $g \ge 2, \varepsilon \ge 1/(n+1)$. |
| 41 | 320 | `def` | `Statement` | FAITHFUL | 7-way conjunction of `ComputableBounds` and the 6 self-certification properties. |

---

## Formal Lean Verification (`Audit/ShardC1.lean`)

- **Build:** `lake build Audit.ShardC1` — **PASS** (`Build completed successfully (18265 jobs)`, 0 errors, 0 warnings in `Audit/ShardC1.lean`).
- **Integrity:** `sha256sum -c SHA256SUMS.txt` — **41/41 OK**.
- **Mathlib API check:** Confirmed `Height.logHeight₁ x = Real.log (Height.mulHeight₁ x)` is the relative logarithmic Weil height $[F:\mathbb{Q}] \cdot h(x)$ in Mathlib `v4.36.0`, so `absoluteLogHeight x = logHeight₁ x / finrank ℚ F` is the exact absolute logarithmic Weil height $h(x)$.
- **20 Zero-`sorry` Public Theorems Verified via `#print axioms`** (zero `sorryAx`, zero custom axioms; every theorem uses at most `{propext, Classical.choice, Quot.sound}`):
  1. `Audit.ShardC1.abcRationals_radical_pos` — `[propext, Classical.choice, Quot.sound]`
  2. `Audit.ShardC1.abcRationals_tower_pos` — `[propext]`
  3. `Audit.ShardC1.abcRationals_witness_1_8_9` — `[propext, Classical.choice, Quot.sound]`
  4. `Audit.ShardC1.abcRationals_implies_textbook` — `[propext, Classical.choice, Quot.sound]`
  5. `Audit.ShardC1.abcFields_nonvacuous_Q` — `[propext, Classical.choice, Quot.sound]`
  6. `Audit.ShardC1.abcFields_implies_textbook` — `[propext, Classical.choice, Quot.sound]`
  7. `Audit.ShardC1.abcRelative_implies_fixedDegree_textbook` — `[propext, Classical.choice, Quot.sound]`
  8. `Audit.ShardC1.abcRelative_slopeTwo_implies_textbook` — `[propext, Classical.choice, Quot.sound]`
  9. `Audit.ShardC1.szpiro_kodaira_componentCount_pos` — `[propext, Classical.choice, Quot.sound]`
  10. `Audit.ShardC1.szpiro_conductor_pos` — `[propext, Classical.choice, Quot.sound]`
  11. `Audit.ShardC1.szpiro_overRationals_implies_textbook` — `[propext, Classical.choice, Quot.sound]`
  12. `Audit.ShardC1.szpiro_overField_implies_textbook` — `[propext, Classical.choice, Quot.sound]`
  13. `Audit.ShardC1.szpiroSharp_conductor_pos` — `[propext, Classical.choice, Quot.sound]`
  14. `Audit.ShardC1.szpiroSharp_implies_tamagawa_subpoly` — `[propext, Classical.choice, Quot.sound]`
  15. `Audit.ShardC1.effectiveShafarevich_conductorSize_ge_one` — `[propext, Classical.choice, Quot.sound]`
  16. `Audit.ShardC1.effectiveShafarevich_statement_degree_ge_eight` — `[propext, Classical.choice, Quot.sound]`
  17. `Audit.ShardC1.bmy_nonvacuous_global_model` — `[propext, Classical.choice, Quot.sound]`
  18. `Audit.ShardC1.bmy_implies_textbook_bounds` — `[propext, Classical.choice, Quot.sound]`
  19. `Audit.ShardC1.bmy_rho_zero` — `[propext, Classical.choice, Quot.sound]`
  20. `Audit.ShardC1.bmy_rho_bounds` — `[propext, Classical.choice, Quot.sound]`

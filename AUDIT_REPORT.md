# Formal Audit Report — Alpöge's 41 Number Theory Statements (`StatementsOnly/`)

## 1. Executive Verdict

We conducted a complete, adversarial, line-by-line formal audit of all **41 Lean 4 statement files** in [`StatementsOnly/`](StatementsOnly/) (**7,424 lines**, **1,121** `def`/`abbrev`/`structure`/`inductive` declarations, and **41** `theorem statement : Statement := sorry` declarations), backed by **118 zero-`sorry`, zero-custom-axiom Lean audit theorems** (**298** kernel-checked constants across six domain shards in [`Audit/`](Audit/)) and **91+ conditional corollary reduction theorems** (**1,194** kernel-checked constants across four clusters in [`Reductions/`](Reductions/), including **7 complete cross-file `Statement → Statement` formal reductions**), all independently verified by an automated Lean 4 kernel axiom checker ([`Audit/VerifyAxioms.lean`](Audit/VerifyAxioms.lean)).

- **Overall Faithfulness Verdict:** **41 / 41 FILES FAITHFUL** (**1,121 / 1,121** declarations audited; **0** vacuity traps, **0** false edge cases, **0** weakening/misformalization bugs found).
- **Cryptographic Baseline Integrity:** `sha256sum -c SHA256SUMS.txt` passes **41 / 41 OK** byte-for-byte.
- **Toolchain & Full Repository Build:** Lean `v4.36.0` / Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`); `lake build` (**18,398 jobs**) compiles all 41 `StatementsOnly/*.lean` files, all `Audit/*` modules, and all `Reductions/*` modules cleanly with zero errors.
- **Kernel Honesty (`Audit/VerifyAxioms.lean` on `main` @ `fc9d7f7`):** Independently verified **1,492 constants across all 31 `Audit.*` and `Reductions.*` modules** (**298** in `Audit/` + **1,194** in `Reductions/`). Every single constant depends strictly on axioms within `{propext, Classical.choice, Quot.sound}` — **zero `sorryAx`**, **zero custom axioms**, and **zero `native_decide`**.

---

## 2. Shard-by-Shard Summary & Kernel Verification Matrix

| Shard | Domain | Files | Audited Decls | Verdict | Public Audit Theorems | Kernel-Checked Constants | Axioms Used | Detailed Report & Lean Module |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **Shard A** | Analytic / $L$-Functions / Fields | 5 | 39 | **5/5 FAITHFUL** | 21 | 37 | `⊆ {propext, Classical.choice, Quot.sound}` | [ReportShardA.md](Audit/ReportShardA.md), [ShardA.lean](Audit/ShardA.lean) |
| **Shard B** | Diophantine Approx / Recurrences / Pairings | 10 | 180 | **10/10 FAITHFUL** | 17 | 33 | `⊆ {propext, Classical.choice, Quot.sound}` | [ReportShardB.md](Audit/ReportShardB.md), [ShardB.lean](Audit/ShardB.lean) |
| **Shard C1** | *abc*, Szpiro, Shafarevich & BMY | 7 | 156 | **7/7 FAITHFUL** | 20 | 45 | `⊆ {propext, Classical.choice, Quot.sound}` | [ReportShardC1.md](Audit/ReportShardC1.md), [ShardC1.lean](Audit/ShardC1.lean) |
| **Shard C2** | Mordell Family & `SharpMordellConjecture` | 6 | 200 | **6/6 FAITHFUL** | 18 | 46 | `⊆ {propext, Classical.choice, Quot.sound}` | [ReportShardC2.md](Audit/ReportShardC2.md), [ShardC2.lean](Audit/ShardC2.lean) |
| **Shard D** | Higher-Dim Hyperbolicity & Vojta | 6 | 215 | **6/6 FAITHFUL** | 17 (+1 def) | 42 | `⊆ {propext, Classical.choice, Quot.sound}` | [ReportShardD.md](Audit/ReportShardD.md), [ShardD.lean](Audit/ShardD.lean) |
| **Shard E** | Abelian & Shimura Varieties | 7 | 331 | **7/7 FAITHFUL** | 25 (+10 defs) | 95 | `⊆ {propext, Classical.choice, Quot.sound}` | [ReportShardE.md](Audit/ReportShardE.md), [ShardE.lean](Audit/ShardE.lean) |
| **Total** | **All 6 Shards** | **41** | **1,121** | **41/41 FAITHFUL** | **118** | **298** *(incl. Basic)* | **0 `sorryAx`, 0 custom axioms** | [VerifyAxioms.lean](Audit/VerifyAxioms.lean) |

---

## 3. Complete 41-File Faithfulness Verdict Table

| # | File | Shard | Lines | Decls | Verdict | Key Forensic Checks & Verified Lean Certificates |
| :---: | :--- | :---: | :---: | :---: | :---: | :--- |
| 1 | [ExtendedRiemannHypothesis.lean](StatementsOnly/ExtendedRiemannHypothesis.lean) | A | 16 | 1 | **FAITHFUL** | Strict `0 < s.re` properly excludes trivial zero at $s=0$ (for $r_1+r_2 \ge 2$). `erh_implies_riemannHypothesis` proves Mathlib's official `RiemannHypothesis` via `dedekindZeta ℚ = riemannZeta` and `riemannZeta_one_sub`. |
| 2 | [DedekindConjecture.lean](StatementsOnly/DedekindConjecture.lean) | A | 26 | 3 | **FAITHFUL** | Both `Quotient` and `Compositum` are genuine and follow from Artin Holomorphy (Grassmann's inequality $\dim V^{H_1}+\dim V^{H_2} \le \dim V^{H_1\cap H_2}+\dim V^{\langle H_1,H_2\rangle}$). `dedekind_compositum_instances` certifies non-vacuity. |
| 3 | [ArtinHolomorphy.lean](StatementsOnly/ArtinHolomorphy.lean) | A | 62 | 5 | **FAITHFUL** | Sole Lean 4 `module` file; `@[expose] public section` verified transparent (`artin_module_exposed`). Explicitly asserts Euler factor existence at every prime to prevent vacuity; `IsFrobeniusAt` forces $\sigma \in D_Q$. |
| 4 | [ClassGroupsAndFields.lean](StatementsOnly/ClassGroupsAndFields.lean) | A | 142 | 20 | **FAITHFUL** | `AtMost` requires `S.Finite ∧`, defeating `Set.ncard = 0` on infinite sets. Weak Malle exponent $+1/(g+1)$ avoids Klüners' counterexample. Real division `1 / (g + 1)` verified by `rfl`; `classGroups_five_implies_six` proved. |
| 5 | [SerreUniformityQuestion.lean](StatementsOnly/SerreUniformityQuestion.lean) | A | 113 | 10 | **FAITHFUL** | Weierstrass invariants `c₄/12, c₆/216` verified (`serre_weierstrass_invariants_discriminant`). Weil-pairing cyclotomic obstruction at $p \mid D_F$ properly guarded (`SL₂` always, `GL₂` off $p \mid D_F$). `serre_largeImage_implies_strongUniformity` proved. |
| 6 | [EffectiveRoth.lean](StatementsOnly/EffectiveRoth.lean) | B | 29 | 3 | **FAITHFUL** | Real division `(x : ℝ) / (y : ℝ)` verified; `effectiveRoth_implies_textbook_roth` bridges to `∀ ε > 0` classical Roth; `√2` witness proved. |
| 7 | [EffectiveRidout.lean](StatementsOnly/EffectiveRidout.lean) | B | 55 | 7 | **FAITHFUL** | `x ≠ 0` prevents `padicNorm l 0 = 0` collapse; large `|x| ≫ y` checked safe. `effectiveRidout_implies_textbook_ridout` bridges to `∀ ε > 0`. |
| 8 | [EffectiveSubspace.lean](StatementsOnly/EffectiveSubspace.lean) | B | 77 | 11 | **FAITHFUL** | Exact Vojta-refined (1989) $T$-independent exceptional hyperplane bound; `r = 2` collapses cleanly to non-existence. Concrete `Frames` witness over `ℚ` and `singleBound > 0` proved. |
| 9 | [SkolemProblem.lean](StatementsOnly/SkolemProblem.lean) | B | 183 | 27 | **FAITHFUL** | `N = 0`, `k = 0`, `progression.2 = 0` all safe; `skolemPeriod N ≥ 24 > 0`. Fibonacci `IsSimpleRecurrence` witness and decidability bridge proved. |
| 10 | [SkolemPositivity.lean](StatementsOnly/SkolemPositivity.lean) | B | 215 | 38 | **FAITHFUL** | `0 < s` guards empty classes; `skolemPeriod k` kills root-of-unity ratios so strict `0 < u * dominantPart` is sound; order-6 `IsCriticalClass` matches Ouaknine–Worrell. Concrete `IsClassForm`/`IsTameClass` witness proved. |
| 11 | [ErdosSzemeredi.lean](StatementsOnly/ErdosSzemeredi.lean) | B | 65 | 8 | **FAITHFUL** | `0 ∉ A, C` guards multiplicative collapse; unbalanced and smooth-number sets verified safe. Symmetric `max(|A+A|, |A·A|) > |A|^{2-ε}` and `h`-fold bridges proved. |
| 12 | [FueterPolyaConjecture.lean](StatementsOnly/FueterPolyaConjecture.lean) | B | 284 | 68 | **FAITHFUL** | Exact Cantor pairing signs verified; `Odd n` guards `(-x)^n = x^n`; all 40 `kappa2`..`kappa41` combinators audited (benign slicer-retained total `ℕ` constants). Cantor witness + classical bridge proved. |
| 13 | [FueterPolyaExplicit.lean](StatementsOnly/FueterPolyaExplicit.lean) | B | 21 | 2 | **FAITHFUL** | Explicit `(2^·)^[6] 421` threshold; eventual injectivity bridge proved. |
| 14 | [PolynomialValues.lean](StatementsOnly/PolynomialValues.lean) | B | 58 | 11 | **FAITHFUL** | `X₀² + X₁²` `BddBelow` witness proved; `polynomialValues_implies_notOntoNat` formally proves `FewIfBelow → NotOntoNat`. |
| 15 | [FourTermEquation.lean](StatementsOnly/FourTermEquation.lean) | B | 39 | 5 | **FAITHFUL** | No-2-term-subsum guard excludes `x = 0` and all $3N^2$ trivial lines; `N ≠ 8` leaves $N=7$ and all $N \ge 9$. Off-line witness `(1,1,1,1)` with `![1,1,1,-3]` and $N$-uniform bridge proved. |
| 16 | [AbcInequalityRationals.lean](StatementsOnly/AbcInequalityRationals.lean) | C1 | 51 | 5 | **FAITHFUL** | `0 < a, 0 < b, a+b=c` forces `rad(abc) ≥ 2`; `(1,8,9)` witness and full `∀ ε > 0` textbook bridge `abcRationals_implies_textbook` proved. |
| 17 | [AbcInequalityFields.lean](StatementsOnly/AbcInequalityFields.lean) | C1 | 89 | 8 | **FAITHFUL** | `x ≠ 0, 1` ensures finite `∑ᶠ` support; Mathlib `Height.logHeight₁ / [F:ℚ]` verified as exact absolute height $h(x)$. Non-vacuity and `∀ ε > 0` bridge proved. |
| 18 | [AbcInequalityRelative.lean](StatementsOnly/AbcInequalityRelative.lean) | C1 | 72 | 12 | **FAITHFUL** | Fixed-degree relative and slope-$1$/slope-$2$ all-degrees forms faithful; textbook bridges proved. |
| 19 | [SzpiroConjecture.lean](StatementsOnly/SzpiroConjecture.lean) | C1 | 195 | 31 | **FAITHFUL** | Full Tate algorithm (`IsTateForm`) + Ogg's formula (`oggValues`) verified including $p=2,3$ and `HasStarOrders` Step 7; tame `condExp ≤ f_v` strengthens field bound. Textbook `|Δ| ≤ K N^{6+ε}` bridge proved via exact `6(1+ε)/(1-5ε)` algebra. |
| 20 | [SzpiroConjectureSharp.lean](StatementsOnly/SzpiroConjectureSharp.lean) | C1 | 255 | 38 | **FAITHFUL** | `curveArea` equals $(i/2)\int \omega \wedge \bar\omega$; `nonsingularPoints` exact for $E_0(\mathbb{Q}_p)$; real division `12 / (k : ℝ)` certified via `szpiroSharp_implies_tamagawa_subpoly`. |
| 21 | [EffectiveShafarevich.lean](StatementsOnly/EffectiveShafarevich.lean) | C1 | 104 | 14 | **FAITHFUL** | `2 ≤ C.genus` guards `8 * C.genus - 8 ≥ 8` (no underflow); `Scheme.{0}` non-restrictive over `F : Type 0`. `conductorSize ≥ 1` and degree bound proved. |
| 22 | [BogomolovMiyaokaYau.lean](StatementsOnly/BogomolovMiyaokaYau.lean) | C1 | 331 | 48 | **FAITHFUL** | Bundles 6 self-certification identities including `GlobalModel` (anti-vacuity over `𝓞 ℚ`); `min (2g-2) (3*nu)` prevents `ℕ∞.toNat` truncation of `⊤`. `0 ≤ rho g s ≤ 2g - 2` and textbook BMY bridge proved. |
| 23 | [EffectiveMordell.lean](StatementsOnly/EffectiveMordell.lean) | C2 | 123 | 17 | **FAITHFUL** | `HasLargeHeight` forces geometric irreducibility and $g \ge 2$ ($\delta \ge 4$). `effectiveMordell_jointStatement_of_statement` bridges `Plane ∧ PlaneGenus → JointStatement`. |
| 24 | [EffectiveMordellSharp.lean](StatementsOnly/EffectiveMordellSharp.lean) | C2 | 126 | 18 | **FAITHFUL** | `Smooth N G` omits `G(P)=0`, proven 100% equivalent to classical projective smoothness in char 0 (`N ≥ 1`) via Euler's identity (`smooth_iff_classical_of_charZero`). `SuperellipticCondition` matches $g \ge 2$ via Riemann–Hurwitz (`fermatQuartic_smooth`, `fieldTerm ≥ 1` proved). |
| 25 | [MordellPlaneCurves.lean](StatementsOnly/MordellPlaneCurves.lean) | C2 | 72 | 7 | **FAITHFUL** | Exact `max(h x, h y)` restatement of `EffectiveMordell.Plane`; no vacuity or edge-case bugs. |
| 26 | [UniformMordellCount.lean](StatementsOnly/UniformMordellCount.lean) | C2 | 75 | 12 | **FAITHFUL** | Finite `ENat` RHS implies both `Finite C.Point` and `Nat.card C.Point ≤ degreeBound (g + d)` (`uniformMordellCount_finite_and_natCard`). |
| 27 | [UniformMordellCountSharp.lean](StatementsOnly/UniformMordellCountSharp.lean) | C2 | 118 | 18 | **FAITHFUL** | `IsModel` transcendence + `natDegree = finrank` forces irreducibility in `k(t)[Y]`; finite point-count bridge proved. |
| 28 | [SharpMordellConjecture.lean](StatementsOnly/SharpMordellConjecture.lean) | C2 | 787 | 128 | **FAITHFUL** | All 8 blocks & `MilnorWood` Laurent-disc / pluriform duality verified. `Least` defeats `Real.sInf` vacuity; `FiniteBad` defeats `∑ᶠ` vacuity; `diffHeight = 0` for `d ≤ 2` explains `DiscMordell`; `ℚ[X⁻¹]` witness (`isPointedCurve_zero_witness`), `IsLogarithmic` witness, `nestedBound_computable`, and `sharpMordell_textbook_bridge` proved. |
| 29 | [VojtaConjecture.lean](StatementsOnly/VojtaConjecture.lean) | D | 390 | 53 | **FAITHFUL** | `Z ≠ ⊤` and `(∃ g, Nonempty Data) ∧ exceptional ≠ univ` defeat `Z = X` and empty-`Data` vacuity. `HasNormalCrossings` witness (`1 : ℚ`), `¬ Exceptional 0`, `¬ Exceptional e Fin.elim0`, and `1 ≤ w.bound N` proved. |
| 30 | [BombieriLangConjecture.lean](StatementsOnly/BombieriLangConjecture.lean) | D | 228 | 31 | **FAITHFUL** | `0 < n` guards `IsGeneralType k k 0 = True` (`bombieriLang_isGeneralType_zero`); `BombieriLangWith` safe at `n = 0` via `AlgOfSize`. Textbook Brody-hyperbolic hypersurface finiteness bridge proved. |
| 31 | [BombieriLangHeights.lean](StatementsOnly/BombieriLangHeights.lean) | D | 428 | 66 | **FAITHFUL** | Boundary `∑ᶠ = 0` safely guarded across all 10 statements; `Partrec` halting `∃ C ∈ f ...` prevents computability vacuity. Explicit Poincaré disc chains certify `not_hyperbolicModulo_projLine` vs `hyperbolicModulo_point`; `SearchProcedure` witnessed. |
| 32 | [BombieriLangHypersurface.lean](StatementsOnly/BombieriLangHypersurface.lean) | D | 194 | 25 | **FAITHFUL** | `0 < n` guarded in `OneHypersurface*`; `d = 0`/`D = 0` safe via `Ψ = X b`. `projLineRat` non-vacuity witness proved. |
| 33 | [UniformBombieriLang.lean](StatementsOnly/UniformBombieriLang.lean) | D | 104 | 12 | **FAITHFUL** | `GeneralType k k = True` (`uniform_generalType_self`) is **essential** so `Count` is non-vacuous at closed points; arbitrary `t : Set k` sound by Noetherianity + CHM. |
| 34 | [ShafarevichVarieties.lean](StatementsOnly/ShafarevichVarieties.lean) | D | 245 | 28 | **FAITHFUL** | `3 ≤ d` exact for finite automorphisms; `IsSmooth` forces `n + 1 ≤ N`. Smoothness discrimination proved (`fermatCubic_isSmoothForm` vs `cuspidalCubic_not_isSmoothForm`, `projectivePoint_isSmooth`). |
| 35 | [TorsionConjecture.lean](StatementsOnly/TorsionConjecture.lean) | E | 90 | 14 | **FAITHFUL** | `IsCM` exact for $\mathbb{Q}^{\mathrm{CM}}$; `Spec K` abelian variety witness and `roots_of_unity_isCM` (proving conjunct 1 of `CMFieldProperties` unconditionally!) proved. |
| 36 | [HeightConjecture.lean](StatementsOnly/HeightConjecture.lean) | E | 312 | 41 | **FAITHFUL** | `archSqNorm` carries exact $(i/2)^g$ factor from Lebesgue measure on $\mathbb{C}^g$; `AllVarietiesOccurInFamilies` certifies non-vacuity; `height_statement_slope_sharp_real_div` certifies real division `a < (g : ℝ) / 2`. |
| 37 | [LangSilvermanConjecture.lean](StatementsOnly/LangSilvermanConjecture.lean) | E | 381 | 51 | **FAITHFUL** | `lim h(nP)/n²` isolates symmetric quadratic part without assuming symmetric embedding; `Generates` eliminates torsion and non-simple abelian subvariety traps. `langSilverman_statement_implies_height_gap` and `rank0_ball_bound` proved. |
| 38 | [EffectiveFaltings.lean](StatementsOnly/EffectiveFaltings.lean) | E | 124 | 15 | **FAITHFUL** | `AdditionLawsExist` bundled; `Spec K` charts witness and textbook bridge proved. |
| 39 | [EffectiveFaltingsCosets.lean](StatementsOnly/EffectiveFaltingsCosets.lean) | E | 433 | 62 | **FAITHFUL** | Nontrivial 1-dimensional `𝔾_m ⊂ ℙ²` (`x₁ x₂ = x₀²`) proved to satisfy `LogForms`, `Homogeneous`, `Spanning`, and Cartan `Closed` (`gmLogForms_spanning`, `gmLogForms_closed`). |
| 40 | [ZilberPinkConjecture.lean](StatementsOnly/ZilberPinkConjecture.lean) | E | 315 | 70 | **FAITHFUL** | Petersson-norm `IsForm.bdd` selects cusp forms generating Zariski topology on $\Gamma \backslash X^+$; `defect : ℤ` avoids underflow; `complexDimension - finrank ℚ D.u` never underflows; `T = S` ruled out (`zp_not_atypical_from_ambient`). Nontrivial `SL₂` pure Shimura & `aff(1)` mixed Shimura witnesses proved. |
| 41 | [ZilberPinkHeights.lean](StatementsOnly/ZilberPinkHeights.lean) | E | 397 | 78 | **FAITHFUL** | `3 ∣ M` guarantees neatness of `Γ ⊓ Γ(M)`; `0 < e` guards `1 / (e : ℝ)`; `x_j = 0` safe in `OptimalHeights`. `SL₂` & `aff(1)` witnesses + `zph_statement_instantiates_sl2` proved. |

---

## 4. Cross-Cutting Adversarial Stress-Test Synthesis

Every systematic formalization failure mode in Lean 4 / Mathlib was hunted adversarially across all 1,121 declarations:

1. **`ℕ` Truncating Division & Subtraction (`/` and `-`):**
   - **Real divisions with `ℕ` leaves:** Every occurrence of `1 / (n + 1)`, `1 / (g + 1)`, `1 / (a : ℝ) + 1 / (g + 1)`, `12 / (k : ℝ)`, `a < g / 2`, and `(2 * g + 1) / (g - 1)` sits in expected type `ℝ` (elaborated via Lean 4 `binop%` into real division, never truncating `ℕ` division). Kernel-verified by `rfl` / explicit real-division theorems in `Audit/ShardA.lean`, `Audit/ShardC1.lean`, and `Audit/ShardE.lean`.
   - **Intentional `ℕ` divisions (all exact):** `((n + 4) / 2)` and `((n + 5) / 2)` in `SzpiroConjecture*.HasStarOrders` (exact Tate Step 7 floor formulas); `(adjointMatrix L ℝ J₀).rank / 2` in `PureShimura.complexDimension` (`ad(J₀)` has even rank because `ad(J₀)³ = -ad(J₀)` pairs $\pm i$-eigenspaces).
   - **`ℕ` subtractions (all guarded):** `8 * C.genus - 8` (`2 ≤ C.genus`), `N - 1` (`2 ≤ N`), `n - 1` (`1 ≤ n`), `complexDimension - finrank ℚ D.u` (`D.u ⊆ ker(ad(μ₀) + 1)`), and `defect : ℤ` (cast to `ℤ` before subtracting).
2. **`Set.ncard`, `Real.sInf`, `ENat.toNat`, and `finsum` (`∑ᶠ`) Silent-Zero Traps:**
   - `ClassGroupsAndFields.AtMost` explicitly conjoins `S.Finite ∧` before `(S.ncard : ℝ) ≤ x`.
   - `SharpMordellConjecture.Statement` explicitly bundles `Least` (`IsGLB {h | P.DiscLe h} (discHeight F P)`) and `FiniteBad` (`∀ F P, P.bad.Finite`), eliminating both `Real.sInf` empty/unbounded vacuity and `∑ᶠ` infinite-support collapse.
   - `BogomolovMiyaokaYau.BoundsWith` caps `3 * nu C l` by `min ((2 * g - 2 : ℕ) : ℕ∞)` before calling `.toNat`, so `nu = ⊤` never truncates to `0`.
   - `BombieriLangHeights` boundary counting functions (`truncCount`, `count`, `boundary`) return `0` via `∑ᶠ` if `y` lies on the boundary `B`, and every single consumer either covers `y ∈ B` via `Exceptional` or explicitly requires `∃ j, aeval y (B j) ≠ 0` / `y ∈ cone`.
3. **Universe Restrictions (`Scheme.{0}`, `F : Type`):**
   - Every number field $F$ is countable and embeds in `AlgebraicClosure ℚ : Type 0`, and every variety of finite type over `F` or `𝓞 F` admits an isomorphic representative in `Scheme.{0}`. Zero vacuity.
4. **Subtle Edge Cases Verified Sound (Not Bugs):**
   - **Weil pairing cyclotomic determinant trap (`SerreUniformityQuestion`):** For $p \mid D_F$, $\det(\operatorname{Im}\bar\rho_{E,p})$ can fail to be surjective; properly guarded by `SL(2, ZMod p)` unconditionally and `GL(2, ZMod p)` only when `¬ (p : ℤ) ∣ discr F`.
   - **Euler-identity smoothness (`EffectiveMordellSharp.Arithmetic.D.Smooth`):** Omits `G(P) = 0`, which is equivalent to classical projective smoothness in characteristic 0 for `N ≥ 1` (formally proved in `Audit/ShardC2.lean`).
   - **`GeneralType k k = True` (`UniformBombieriLang`, `BombieriLang*`):** Guarded by `0 < n` wherever dimension 0 would be false (`BombieriLang`, `LangVojtaGenerated`, `OneHypersurface*`), and deliberately **required** for `UniformBombieriLang.Count` so closed points do not vacate the hypothesis.
   - **Self-certifying anti-vacuity conjuncts:** Heavy custom-definition files consistently bundle internal consistency certificates (`GlobalModel` & 5 identity suites in `BogomolovMiyaokaYau`, `AllVarietiesOccurInFamilies` & `DegreeIsStable` in `HeightConjecture`, `WellDefined` in `ZilberPinkConjecture`, `SizedDataExist` in `BombieriLangHypersurface`, `AdditionLawsExist` in `EffectiveFaltings`, `Least`/`FiniteBad`/`PsiExists` in `SharpMordellConjecture`, `∃ P, IsEulerFactor` in `ArtinHolomorphy`, `∃ g, Nonempty Data` & `Z ≠ ⊤` in `VojtaConjecture`).

---

## 5. Independent Kernel Verification (`Audit/VerifyAxioms.lean`)

[`Audit/VerifyAxioms.lean`](Audit/VerifyAxioms.lean) provides a build-failing Lean 4 metaprogram (`#verify_audit_and_reductions`) that:
1. Scans `Audit/` and `Reductions/` on disk and throws a build error if any `.lean` module is omitted from its imports;
2. Iterates over every constant in `env.header.moduleData` for every imported `Audit.*` and `Reductions.*` module (including private and auxiliary constants) and runs `Lean.collectAxioms`;
3. Rejects the build via `throwError` if ANY constant transitively depends on `sorryAx`, `Lean.ofReduceBool` (`native_decide`), or any custom axiom outside `{propext, Classical.choice, Quot.sound}`.

On `main` (`fc9d7f7`), full-repository `lake build` (**18,398 jobs**) and `Audit.VerifyAxioms` succeeded with **0 errors**, confirming **1,492 / 1,492 verified constants across all 31 `Audit.*` and `Reductions.*` modules** (0 unimported `.lean` modules on disk):

| Track / Suite | Modules | Kernel-Checked Constants | Axioms Used | Highlights |
| :--- | :---: | :---: | :--- | :--- |
| **Track 2 — `Audit/`** (`Basic`, `ShardA`, `ShardB`, `ShardC1`, `ShardC2`, `ShardD`, `ShardE`) | 7 | **298** | `⊆ {propext, Classical.choice, Quot.sound}` | 118 public zero-`sorry` non-vacuity witnesses & full-strength textbook bridges across all 41 files (`ShardA`: 37, `ShardB`: 33, `ShardC1`: 45, `ShardC2`: 46, `ShardD`: 42, `ShardE`: 95). |
| **Track 3 — `Reductions.Analytic*`** (7 modules) | 7 | **254** | `⊆ {propext, Classical.choice, Quot.sound}` | Full `ArtinHolomorphy → DedekindConjecture` (`Quotient ∧ Compositum`), `ERH + ArtinHolomorphy → Artin-GRH`, `ClassGroupsAndFields` 10-to-3 collapse, `SerreUniformityQuestion` threshold obstructions. |
| **Track 3 — `Reductions.Curves*`** (5 modules) | 5 | **262** | `⊆ {propext, Classical.choice, Quot.sound}` | 4 full `Statement → Statement` reductions (`AbcRelative → AbcFields`, `SzpiroSharp → Szpiro`, `EffectiveMordell → MordellPlaneCurves`, `UniformMordellCountSharp → UniformMordellCount`) + exact-constant `AbcFields → SzpiroSharp.OverField` & unconditional `ConstantComputable`. |
| **Track 3 — `Reductions.Diophantine*`** (5 modules) | 5 | **497** | `⊆ {propext, Classical.choice, Quot.sound}` | Full `EffectiveSubspace → FueterPolyaExplicit`, `PolynomialValues → PairingUnique ∧ NotOntoNat`, `SkolemProblem ↔ SkolemPositivity` + unconditional `Computable₂ skolemExplicit`, formal `EffectiveRidout ↛ EffectiveRoth` threshold obstruction. |
| **Track 3 — `Reductions.HigherDim*`** (6 modules + `Basic`) | 7 | **181** | `⊆ {propext, Classical.choice, Quot.sound}` | Full `EffectiveFaltingsCosets → EffectiveFaltings`, `BombieriLangHeights → GeneralOver ∧ BombieriLang ∧ HyperbolicFinite`, unconditional `SizedDataExist`, `ZilberPinkHeights → PureShimura.OptFinite` + Habegger–Pila `OptFinite → AtypFinite`, `vojtaExplicit → VojtaConjecture.Statement`. |
| **Grand Total (`Audit/` + `Reductions/`)** | **31** | **1,492** | **0 `sorryAx`, 0 custom axioms, 0 `native_decide`** | **41/41 `SHA256SUMS.txt` OK; 7 complete cross-file `Statement → Statement` formal reductions.** |

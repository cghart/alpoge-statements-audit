# Red-Team Audit Report — Shard E (Abelian Varieties & Shimura Varieties)

**Auditor:** `audit-e` (Track 2 — Shard E)
**Scope:** 7 files in `StatementsOnly/` totaling **331** definitions/abbrevs/structures (+ 11 instances + 7 `sorry` theorems = **349** declarations total).
**Integrity Check:** `sha256sum -c SHA256SUMS.txt` — **PASS** (zero modifications to `StatementsOnly/` or `SHA256SUMS.txt`).

---

## Executive Summary

| File | `def` | `abbrev` | `structure` | **Total (`def`+`abbrev`+`struct`)** | `instance` | `theorem` | Overall Verdict |
|---|---:|---:|---:|---:|---:|---:|---|
| [TorsionConjecture.lean](file:///home/user/.gemini/antigravity-cli/worktrees/570e7d8b-8668-4cea-b8e5-28708798e3c8/swarm-audit-e-90003158/StatementsOnly/TorsionConjecture.lean) | 8 | 5 | 1 | **14** | 0 | 1 | **FAITHFUL / SOUND** |
| [HeightConjecture.lean](file:///home/user/.gemini/antigravity-cli/worktrees/570e7d8b-8668-4cea-b8e5-28708798e3c8/swarm-audit-e-90003158/StatementsOnly/HeightConjecture.lean) | 33 | 5 | 3 | **41** | 5 | 1 | **FAITHFUL / SOUND** |
| [LangSilvermanConjecture.lean](file:///home/user/.gemini/antigravity-cli/worktrees/570e7d8b-8668-4cea-b8e5-28708798e3c8/swarm-audit-e-90003158/StatementsOnly/LangSilvermanConjecture.lean) | 42 | 5 | 4 | **51** | 5 | 1 | **FAITHFUL / SOUND** |
| [EffectiveFaltings.lean](file:///home/user/.gemini/antigravity-cli/worktrees/570e7d8b-8668-4cea-b8e5-28708798e3c8/swarm-audit-e-90003158/StatementsOnly/EffectiveFaltings.lean) | 9 | 4 | 2 | **15** | 0 | 1 | **FAITHFUL / SOUND** |
| [EffectiveFaltingsCosets.lean](file:///home/user/.gemini/antigravity-cli/worktrees/570e7d8b-8668-4cea-b8e5-28708798e3c8/swarm-audit-e-90003158/StatementsOnly/EffectiveFaltingsCosets.lean) | 54 | 4 | 4 | **62** | 1 | 1 | **FAITHFUL / SOUND** |
| [ZilberPinkConjecture.lean](file:///home/user/.gemini/antigravity-cli/worktrees/570e7d8b-8668-4cea-b8e5-28708798e3c8/swarm-audit-e-90003158/StatementsOnly/ZilberPinkConjecture.lean) | 64 | 2 | 4 | **70** | 0 | 1 | **FAITHFUL / SOUND** |
| [ZilberPinkHeights.lean](file:///home/user/.gemini/antigravity-cli/worktrees/570e7d8b-8668-4cea-b8e5-28708798e3c8/swarm-audit-e-90003158/StatementsOnly/ZilberPinkHeights.lean) | 70 | 2 | 6 | **78** | 0 | 1 | **FAITHFUL / SOUND** |
| **Shard E Total** | **280** | **27** | **24** | **331** | **11** | **7** | **ALL 7 FAITHFUL / SOUND** |

### Key Adversarial Findings & Subtleties Verified

1. **Zero vacuity bugs and zero false edge-case bugs found across all 7 Shard E files.**
   Every potential trap checked (`ℕ` truncating division/subtraction, `Scheme.{0}` universe restrictions, `g = 0` / `d = 0` / `n = 0` / `r = 0`, torsion points with `ĥ(P) = 0`, non-simple abelian varieties, `sInf ∅ = 0`, trivial `T = S` in `Atypical`, division by `0` in `OptimalHeights`) is handled cleanly.
2. **Notable mathematical subtleties confirmed sound:**
   - **Petersson-norm boundedness in `PureShimura.IsForm.bdd` (`ZilberPinkConjecture.lean:59-60`, `ZilberPinkHeights.lean:55-56`):**
     For `SL_2` (`n = 3`), a holomorphic frame `v(τ) = [[-τ, τ²], [-1, τ]]` has `v(τ)ᴴ K v(τ) = 16 (Im τ)²`, so `‖f B‖² · ‖det(Bᴴ K B)‖^k = 16^k |f(τ)|² (Im τ)^{2k}`, which selects **cusp forms** (for `k > 0`) and constants (for `k = 0`). Because cusp forms generate the canonical bundle on the open Shimura variety `Γ \ X` (e.g., `Δ²` and `Δ E₄³` embed `Y(1) ↪ ℙ¹`), every Zariski-closed subset of `Γ \ X` is cut out by `IsForm` cusp forms, and `ProjectiveModel` is genuinely satisfiable.
   - **Non-symmetric embeddings in `LangSilvermanConjecture.CanonicalHeights.Embedding.canon` (`L330`):**
     Taking `lim_{n→∞} h(n P) / n²` automatically kills the linear antisymmetric part `n ĥ_{L_-}(P)` and isolates the positive-definite quadratic form `ĥ_{L_+}(P)` without needing to assume the embedding is symmetric.
   - **Eliminating torsion & non-simple traps in `LangSilvermanConjecture.CanonicalHeights.Generates` (`L319-323`):**
     `Generates S` requires `End_K(A) · S` to be Zariski-dense in `A` (up to multiplication by `n ≠ 0`), which is impossible for torsion points or points supported in a proper abelian subvariety when `A.dim ≠ 0`.
   - **Archimedean `(i/2)^g` factor in `TopFormModel.archSqNorm` (`HeightConjecture.lean:30-33`, `LangSilvermanConjecture.lean:30-33`):**
     Lebesgue measure `dx dy` on `ℂ ≅ ℝ²` intrinsically equals `(i/2) dz ∧ d z̄`, and `Fin 0 → ℂ` has Dirac mass `1`, so `archSqNorm` is exact for all `g ≥ 0`.
   - **No underflow in `MixedShimura` (`complexDimension D μ₀ - Module.finrank ℚ D.u`):**
     Since `D.u ⊆ 𝔤₂` and `ad(μ₀)|_{𝔤₂} = -1`, `D.u ⊆ ker(ad(μ₀) + 1)`, so `finrank ℚ D.u ≤ complexDimension D μ₀` always holds.
   - **No `ad(s) = 0` degeneracy in `MixedShimura.IsForm.index`:**
     For `0 ≠ s ∈ 𝔤₂`, `[s, w] = -2 s ≠ 0`, so `ad(s)` is never zero.
   - **Total space vs quotient in `MixedShimuraBounds.Models.Model` (`ZilberPinkHeights.lean:360-370`):**
     `Model.sep` separates orbits of `Λ` on `X_D` (the quasi-projective total space before quotienting by `D.u_ℂ`), while `forms D μ₀ Γ` imposes `∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x` to descend closed subvarieties to `Γ \ (X_D / D.u_ℂ)`.
3. **Formal non-vacuity witnesses and textbook bridges verified in `Audit/ShardE.lean`:**
   - **0-dimensional abelian variety** (`Spec K`) witnessing `AbelianVariety`, `Charts`, and `TopFormModel.Regular` across `TorsionConjecture`, `HeightConjecture`, and `EffectiveFaltings`.
   - **Roots of unity are CM** (`∀ ζ, IsOfFinOrder ζ → TorsionConjecture.TorsionPoints.IsCM ζ`), proving the first conjunct of `CMFieldProperties` directly.
   - **Nontrivial 1-dimensional `𝔾_m ⊂ ℙ²`** (`x₁ x₂ = x₀²`) witnessing `EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms` (`r = 2, M = 1, g = 1`), `Homogeneous`, `Spanning`, and `Closed`.
   - **Nontrivial Pure Shimura datum `SL₂`** (`n = 3, complexDimension = 1`) witnessing `PureShimura.LieLattice`, `periodPoints`, `complexDimension = 1`, and `Small L 3` in both `ZilberPinkConjecture` and `ZilberPinkHeights`.
   - **Nontrivial Mixed Shimura datum `aff(1)` (`𝔾_m`)** (`n = 2, complexDimension = 1`) witnessing `MixedShimura.Datum`, `Pure`, `periodPoints`, `complexDimension = 1`, and `Small D 2` in both `ZilberPinkConjecture` and `ZilberPinkHeights`.
   - **Anti-vacuity & textbook bridges** for `TorsionConjecture`, `HeightConjecture` (confirming `a < (g : ℝ) / 2` elaboration), `LangSilvermanConjecture` (uniform height gap & `r = 0` uniform torsion bound), `EffectiveFaltings`, `ZilberPinkConjecture` (non-self-atypicality `T = S`), and `ZilberPinkHeights` (`SL₂` instantiation + `x_j = 0` safety).

---

## File-by-File, Declaration-by-Declaration Audit

### 1. `StatementsOnly/TorsionConjecture.lean` (14 defs/abbrevs/structs, 1 theorem)

| Line | Kind | Declaration | Audit Verdict & Notes |
|---:|---|---|---|
| 13 | `abbrev` | `AbelianSetting.Algebraic` | **OK** — `AlgebraicClosure ℚ` (`ℚ̄`), Type 0. |
| 15 | `abbrev` | `AbelianSetting.Ground` | **OK** — `IntermediateField ℚ Algebraic`. |
| 17 | `structure` | `AbelianSetting.AbelianVariety` | **OK** — `Grp (Over (Spec (.of K)))` + `IsProper` + `GeometricallyIntegral`; standard scheme-theoretic definition (smoothness automatic in char 0, commutativity by rigidity). Non-vacuous (`Spec K`). |
| 23 | `abbrev` | `AbelianSetting.specMap` | **OK** — `Spec.map (CommRingCat.ofHom i)`. |
| 27 | `abbrev` | `AbelianSetting.AbelianVariety.Point` | **OK** — `Over.mk (specMap i) ⟶ A.X`, carries `Group` structure from `Grp`. |
| 31 | `def` | `AbelianSetting.AbelianVariety.dimension` | **OK** — `((topologicalKrullDim A.X.left).unbotD 0).toNat`; equals `g` for a `g`-dim variety, `0` for `Spec K`. |
| 43 | `def` | `TorsionPoints.bound` | **OK** — `(ack 6 (g + 9) * d) ^ ack 6 (g + 9)`, polynomial in `d` for fixed `g`; `d ≥ 1` forced by `finrank ℚ K ≤ d`. |
| 59 | `abbrev` | `TorsionPoints.GeometricPoint` | **OK** — `A(ℚ̄)`. |
| 62 | `def` | `TorsionPoints.arithmeticAction` | **OK** — Galois action of `s : ℚ̄ ≃ₐ[K] ℚ̄` on `A(ℚ̄)`. |
| 68 | `def` | `TorsionPoints.IsCM` | **OK** — `∃ y, ∀ e : ℚ̄ →+* ℂ, e y = conj (e x)`; exact definition of `ℚ^{CM}`. |
| 70 | `def` | `TorsionPoints.TorsionCM` | **OK** — bounds both `A(K · ℚ^{CM})_tors.encard` and `A(K)_tors.encard` by `X`. |
| 74 | `def` | `TorsionPoints.CMFieldProperties` | **OK** — roots of unity and totally real / CM number fields lie in `ℚ^{CM}`. |
| 82 | `def` | `Torsion` | **OK** — uniform torsion bound for all `A/K` with `[K:ℚ] ≤ d`, `dim A ≤ g`. |
| 85 | `def` | `Statement` | **OK** — `Torsion ∧ CMFieldProperties`. |
| 88 | `theorem` | `statement` | `sorry` (target conjecture). |

---

### 2. `StatementsOnly/HeightConjecture.lean` (41 defs/abbrevs/structs, 5 instances, 1 theorem)

| Line | Kind | Declaration | Audit Verdict & Notes |
|---:|---|---|---|
| 17 | `structure` | `Arithmetic.AbelianHeights.TopFormModel` | **OK** — affine model `ring ⊆ K` with transcendence basis `coord : Fin g → ring` and nonzero `coeff`. |
| 30 | `def` | `TopFormModel.archSqNorm` | **OK** — `∫⁻ z, ∑' φ, ‖φ coeff‖₊^2`; Lebesgue measure on `ℂ` carries `(i/2) dz ∧ d z̄`; works for `g = 0`. |
| 35 | `def` | `TopFormModel.Regular` | **OK** — `∀ s : L →+* ℂ, 0 < archSqNorm s < ⊤`; characterizes nonzero holomorphic top forms. |
| 43 | `def` | `TopFormModel.formIn` | **OK** — `coeff • d(coord 0) ∧ ... ∧ d(coord (g-1))` in `⋀^g Ω[K'/L']`. |
| 59 | `structure` | `AbelianVariety` | **OK** — `toOver : Over (Spec (.of F))`, `GrpObj`, `IsProper`, `GeometricallyIntegral`. |
| 71 | `abbrev` | `AbelianVariety.specOver` | **OK** — `Over.mk (Spec.map (CommRingCat.ofHom i))`. |
| 74,81,94,99,102 | `instance` (×5) | `IsCommMonObj`, `AddCommGroup`, `IsIntegral`, `Nonempty ⊤`, `Algebra F functionField` | **OK** — standard derived instances. |
| 77 | `def` | `AbelianVariety.points` | **OK** — `Additive (specOver i ⟶ A.toOver)`. |
| 84 | `def` | `AbelianVariety.pointsMap` | **OK** — functorial `AddMonoidHom` on points. |
| 92 | `def` | `AbelianVariety.dim` | **OK** — topological Krull dimension. |
| 97 | `abbrev` | `AbelianVariety.functionField` | **OK** — `A.toOver.left.functionField`. |
| 110 | `abbrev` | `AbelianVariety.geometricPoints` | **OK** — `A(ℚ̄)`. |
| 112 | `def` | `AbelianVariety.galoisAct` | **OK** — Galois action on `A(ℚ̄)`. |
| 116 | `def` | `AbelianVariety.IsInertiaAt` | **OK** — inertia subgroup `I_w` via `PadicAlgCl p`; implies valuation preservation automatically. |
| 122 | `def` | `AbelianVariety.HasGoodReductionAt` | **OK** — Néron-Ogg-Shafarevich criterion on prime-to-`w` torsion. |
| 130 | `def` | `IsCompositum` | **OK** — linearly disjoint compositum `E' = L · E` over `K`. |
| 153 | `def` | `Neron.RegularOn` | **OK** — `ω` is an `R`-linear combination of `df_1 ∧ ... ∧ df_g` with `f_i ∈ R`. |
| 157 | `def` | `Neron.IsSmoothPlace` | **OK** — valuation subalgebra `O / 𝓞 L` of `K`, essentially of finite type and formally smooth. |
| 160 | `def` | `Neron.smoothMultipliers` | **OK** — `{c ∈ L | ∀ smooth places O over R, RegularOn O (c • ω)}`. |
| 168 | `structure` | `Neron.SmoothModel` | **OK** — smooth, separated, quasi-compact `R`-model `𝒩` with generic fiber `A`. |
| 181 | `def` | `SmoothModel.IsNeron` | **OK** — Néron mapping property over `Scheme.{0}`. |
| 185 | `def` | `SmoothModel.localRing` | **OK** — stalk image of `𝒪_{𝒩, z}` in `A.functionField`. |
| 189 | `def` | `SmoothModel.multipliers` | **OK** — `{c ∈ L | ∀ z, RegularOn (localRing z) (c • ω)}`. |
| 196 | `def` | `Neron.DegreeBelow` | **OK** — scaling-invariant Faltings height `-(log N(I)/[L':ℚ] + ∑ log(archSqNorm)/2/[L:ℚ]) ≤ H`. |
| 201 | `def` | `Neron.Eventually` | **OK** — holds over all composita above some finite extension `L₁ / L`. |
| 217 | `def` | `Dual.ForAllVarieties` | **OK** — universal quantifier over `n, K, A, S, m` with slope `g/2 + 1/(n+1)`. |
| 225 | `def` | `Dual.StableNeronHeightWith` | **OK** — Faltings height bound on Néron/proper models after base change. |
| 232 | `def` | `Dual.AllVarietiesOccurInFamilies` | **OK** — finite bad reduction set `S` + existence/uniqueness (up to `Kˣ`) of regular top form. |
| 250 | `abbrev` | `Semiabelian.GroupScheme` | **OK** — `Grp (Over (Spec (.of R)))`. |
| 252 | `abbrev` | `Semiabelian.baseChange` | **OK** — pullback of group scheme along `Spec S → Spec R`. |
| 255 | `def` | `Semiabelian.splitTorus` | **OK** — `Spec R[ℤ^r] = 𝔾_m^r`. |
| 260 | `def` | `Semiabelian.IsTorus` | **OK** — geometrically isomorphic to `splitTorus`. |
| 263 | `def` | `Semiabelian.IsSemiabelian` | **OK** — extension `1 → T → G → B → 1` with `T` torus, `B` abelian variety. |
| 266 | `def` | `Semiabelian.HasSemiabelianComponent` | **OK** — open semiabelian subgroup scheme `G₀ ↪ G`. |
| 271 | `def` | `Semiabelian.IsLaw` | **OK** — group law on `𝒩` compatible with `A`. |
| 275 | `def` | `Semiabelian.HasSemiabelianReduction` | **OK** — `𝒩` has group law with semiabelian identity component on all fibers. |
| 279 | `def` | `Semiabelian.bounds` | **OK** — set of upper bounds `H` holding `Eventually` for `smoothMultipliers`. |
| 282 | `def` | `Semiabelian.stableHeight` | **OK** — `sInf (bounds m)` (stable Faltings height). |
| 284 | `def` | `Semiabelian.DegreeIsStable` | **OK** — `DegreeBelow ↔ stableHeight ≤ H` once semiabelian reduction is achieved. |
| 291 | `def` | `Semiabelian.StableHeightWith` | **OK** — `IsGLB (bounds m) (stableHeight m)` and `stableHeight m ≤ H`. |
| 294 | `def` | `Semiabelian.SlopeSharp` | **OK** — `0 < g → a < (g : ℝ) / 2 → ∃ A, S, m` with `a · (...) + C < stableHeight m`; confirmed `ℝ` division (no `ℕ` truncation). |
| 303 | `def` | `Statement` | **OK** — conjunction of all 5 properties with `ack 28 (g + n + d + 5)`. |
| 310 | `theorem` | `statement` | `sorry`. |

---

### 3. `StatementsOnly/LangSilvermanConjecture.lean` (51 defs/abbrevs/structs, 5 instances, 1 theorem)

Lines 17–37, 105–260 are identical to `HeightConjecture.lean` (27 defs/abbrevs/structs + 5 instances, all **OK**). The 24 additional declarations are:

| Line | Kind | Declaration | Audit Verdict & Notes |
|---:|---|---|---|
| 39 | `def` | `placeOrder` | **OK** — `-WithZero.log (w.valuation L c) : ℤ`, exact valuation order `v_w(c)`. |
| 42 | `def` | `IsAbovePlace` | **OK** — `w' ∣ w` via `< 1` equivalence. |
| 46 | `def` | `normalizedLogAbs` | **OK** — `-(v_{w'}(c) / e(w'/w)) log N(w)`. |
| 53 | `def` | `InLogLattice` | **OK** — `ω ∈ c · O · ⟨du_1/u_1 ∧ ... ∧ du_g/u_g⟩` (log-canonical lattice). |
| 68 | `def` | `TopFormModel.logNormSet` | **OK** — set of `normalizedLogAbs w w' c` for `c ≠ 0` with `InLogLattice`. |
| 75 | `def` | `TopFormModel.finLogNorm` | **OK** — `⨅ L', K', w' ⨆ O, sInf (logNormSet)` in `EReal`. |
| 86 | `def` | `TopFormModel.finLogNormSum` | **OK** — sum over finite places via positive/negative `toENNReal` parts. |
| 90 | `def` | `TopFormModel.relFaltingsHeight` | **OK** — `-(finLogNormSum + ∑ (1/2) log archSqNorm)`. |
| 155 | `def` | `AbelianVariety.sectionValue` | **OK** — evaluates section `s ∈ Γ(Y, U)` at `P : Spec R ⟶ Y` (0 if `P ∉ U`). |
| 270 | `def` | `Semistable.IsSemistable` | **OK** — surjective `𝒩.hom` + locally quasi-finite `[n]`-endomorphism for all `n > 0`. |
| 284 | `def` | `RelativeForm.HeightBelow` | **OK** — `DegreeBelow` for both `smoothMultipliers` and Néron `multipliers`. |
| 300 | `abbrev` | `CanonicalHeights.Ground` | **OK** — `IntermediateField ℚ (AlgebraicClosure ℚ)`. |
| 304 | `def` | `CanonicalHeights.IsMember` | **OK** — `⊤ ≤ P⁻¹ U`. |
| 306 | `structure` | `CanonicalHeights.Embedding` | **OK** — projective embedding via affine cover `U_j` and coordinate ratios `s j i = X_i / X_j`. |
| 317 | `abbrev` | `CanonicalHeights.RationalPoint` | **OK** — `A(K)`. |
| 319 | `def` | `CanonicalHeights.module` | **OK** — `End_K(A)`-submodule generated by `S`. |
| 322 | `def` | `CanonicalHeights.Generates` | **OK** — `∃ n ≠ 0`, `n⁻¹ · module S` is Zariski-dense in `A`; eliminates torsion and non-simple traps. |
| 327 | `def` | `Embedding.height` | **OK** — `(⨆ j, logHeight (s j ·)) / [K:ℚ]`; `s j j = 1` ensures `≥ 0` on charts containing `P`. |
| 330 | `def` | `Embedding.canon` | **OK** — `lim_{n→∞} height (n • P) / n²`; automatically extracts symmetric Néron-Tate height. |
| 332 | `def` | `Embedding.reg` | **OK** — regulator determinant `det ((ĥ(P_i + P_j) - ĥ(P_i) - ĥ(P_j))/2)`. |
| 335 | `def` | `CanonicalHeights.Below` | **OK** — `1 ≤ H`, good reduction outside `S` with `∑ log N(w) ≤ H`, and Faltings height `≤ H`. |
| 352 | `def` | `PolynomialBounds.ForAllData` | **OK** — universal quantifier with `B = (2 [K:ℚ])^{ack 32 g}`. |
| 355 | `def` | `PolynomialBounds.LangSilverman` | **OK** — `A.dim ≠ 0 → Generates {P} → Below A (B * ĥ(P))`. |
| 357 | `def` | `PolynomialBounds.HeightGap` | **OK** — uniform Lehmer lower bound `1 ≤ B * ĥ(P)` for non-torsion `P` + ball count `≤ B (√(B T) + 1)^r`. |
| 367 | `def` | `PolynomialBounds.Over` | **OK** — `1 ≤ H` and `RelativeForm.HeightBelow K A ω H`. |
| 370 | `def` | `PolynomialBounds.OverGround` | **OK** — Lang-Silverman for single generator, height ball, and regulator `det`. |
| 376 | `def` | `Statement` | **OK** — `LangSilverman ∧ OverGround ∧ HeightGap`. |
| 379 | `theorem` | `statement` | `sorry`. |

---

### 4. `StatementsOnly/EffectiveFaltings.lean` (15 defs/abbrevs/structs, 1 theorem)

| Line | Kind | Declaration | Audit Verdict & Notes |
|---:|---|---|---|
| 14–33 | `abbrev`/`def`/`struct` (×6) | `Algebraic`, `Ground`, `AbelianVariety`, `specMap`, `value`, `Point` | **OK** — same core setup as `TorsionConjecture.lean`. |
| 38 | `structure` | `AbelianVariety.Charts` | **OK** — affine projective cover `domain j`, ratios `ratio j i`, cocycle, and polynomial generation (`generate`). |
| 53 | `def` | `Charts.Coordinates` | **OK** — projective coordinates `y` for `P ∈ A(ℚ̄)`. |
| 67 | `def` | `Corollaries.LogCotangent.Homogeneous` | **OK** — each `ρ i` is homogeneous. |
| 78 | `def` | `Corollaries.LogCotangent.coeffHeight` | **OK** — `∑ α ∈ p.support, logHeight₁ (p.coeff α)`. |
| 89 | `def` | `Charts.IsLawOn` | **OK** — complete system of subtraction laws `(P, Q) ↦ P * Q⁻¹` on `X × X`. |
| 95 | `def` | `OffCosetsWith` | **OK** — every `P ∈ X(F)` either lies in `P * H ⊆ X` for an infinite subgroup `H ⊆ A(ℚ̄)`, or has effectively bounded `logHeight z`. |
| 107 | `def` | `AdditionLawsExist` | **OK** — every closed `X ⊆ A` has homogeneous defining equations and subtraction laws. |
| 116 | `def` | `StatementWith` | **OK** — `Computable a ∧ OffCosetsWith a (fun g d => a (g+d)) ∧ ∀ b, a b ≤ ack 17 (b+5)`. |
| 119 | `def` | `Statement` | **OK** — `(∃ a, StatementWith a) ∧ AdditionLawsExist`. |
| 122 | `theorem` | `statement` | `sorry`. |

---

### 5. `StatementsOnly/EffectiveFaltingsCosets.lean` (62 defs/abbrevs/structs, 1 instance, 1 theorem)

| Line | Kind | Declaration | Audit Verdict & Notes |
|---:|---|---|---|
| 14–53 | ×8 | `AbelianSetting` (`Algebraic`..`Charts.Coordinates`) | **OK** — identical to `EffectiveFaltings.lean`. |
| 65 | `def` | `VojtaInequality.EffectiveForm.jump` | **OK** — `G^[G^[99] b] b`; pure `ℕ` iteration, no subtraction/division. |
| 67 | `def` | `Bounded` | **OK** — `totalDegree ≤ g ∧ ∑ |coeff| ≤ 2^g`. |
| 70 | `def` | `Exceptional` | **OK** — nonzero `Bounded e` polynomial over `ℤ` vanishing at `t`. |
| 73 | `def` | `AlgOfSize` | **OK** — `x` satisfies a `Bounded g` polynomial over `ℤ[y]`. |
| 83 | `def` | `AmpleCotangent.Tangent` | **OK** — `x ≠ 0` on `V(ρ)` with `∑ y_l ∂_l ρ_i(x) = 0`. |
| 94 | `def` | `GeneratedCotangent.specialise` | **OK** — substitutes `θ` into the `Option.none` variable. |
| 107 | `def` | `LogCotangent.Homogeneous` | **OK** — each `ρ i` is homogeneous. |
| 110 | `def` | `LogCotangent.Interior` | **OK** — `∃ o, Λ o = ∅ ∧ x o ≠ 0`. |
| 113 | `def` | `LogCotangent.logValue` | **OK** — scale-invariant pairing of log 1-form `∑ c_l (x_b/x_l)^{1_{l∈Λ}} y_l / x_b^{M+1}`. |
| 117 | `structure` | `LogCotangent.LogForms` | **OK** — `M, g, c, Λ` + `homogeneous`, `unit`, `radial` (Euler descent), `glue` (chart compatibility). Non-vacuous via `𝔾_m ⊂ ℙ²`! |
| 133 | `def` | `LogForms.InChart` | **OK** — `Λ o = ∅ ∧ x o = 1 ∧ ∀ i, ρ_i(x) = 0`. |
| 136 | `def` | `LogForms.value` | **OK** — `∑ l, c_{a,o,l}(x) * D(x_l)`. |
| 139 | `def` | `LogForms.Spanning` | **OK** — `ω_a` span the cotangent space at every interior point. |
| 143 | `def` | `LogForms.Closed` | **OK** — Cartan's formula `dω_a = 0`. |
| 148 | `def` | `LogForms.boundaryCount` | **OK** — truncated counting function over finite places where `z` hits the boundary. |
| 152–160 | `def` (×3) | `Point`, `Point.Has`, `Point.On` | **OK** — projective interior points, representatives, and vanishing on `σ`. |
| 162 | `structure` | `LogForms.GroupLaw` | **OK** — `AddCommGroup (ω.Point L)` with complete subtraction laws and translation-invariant `ω`. |
| 174, 176 | `def`, `instance` | `GroupLaw.Point`, `AddCommGroup` | **OK**. |
| 181, 184 | `def` (×2) | `Sized`, `DataOfSize` | **OK** — bounds primitive element `θ`, `ι`, `r`, `M`, `g`, `ρ`, `ω.c`. |
| 202 | `def` | `LogForms.IsGenericPoint` | **OK** — Zariski-generic point `ξ` in chart `o`. |
| 222 | `def` | `Point.Specialises` | **OK** — specialization of projective points over `E`. |
| 235 | `def` | `GroupLaw.SizedSubgroup` | **OK** — subgroup cut out by specializations of a generic point of bounded algebraic size. |
| 243 | `def` | `GroupLaw.LawsOfSize` | **OK** — subtraction laws specialized from `Bounded g` integer polynomials. |
| 248 | `def` | `CosetListWith` | **OK** — effective coset covering `P ∈ Q + H ⊆ X` with bounded `[F':F]` and `logHeight y`. |
| 270 | `def` | `coeffHeight` | **OK** — same as `EffectiveFaltings.lean`. |
| 273 | `def` | `CosetsUniform` | **OK** — uniform height bound off infinite cosets for `LogForms` + `GroupLaw`. |
| 293–311 | `def` (×3) | `IsLawOn`, `OffCosetsWith`, `AdditionLawsExist` | **OK** — identical to `EffectiveFaltings.lean`. |
| 322–384 | `def` (×16) | `constantSizeC` .. `vojtaConst` | **OK** — explicit primitive-recursive/Ackermann constant tower using only `+`, `*`, `^`, `∑`, `^[·]`. Zero subtraction/division. |
| 392 | `def` | `Charts.IsCutOut` | **OK** — cut out by homogeneous polynomials over `ℚ̄` of degree `≤ e`. |
| 397 | `def` | `OffCutCosetsWith` | **OK** — strengthens `OffCosetsWith` with degree-bounded defining equations for `H` and `P * H`. |
| 412–428 | `def` (×4) | `ExplicitWith`, `AckermannBounds`, `CutOutInWeight`, `Statement` | **OK** — combines explicit `vojtaConst`, Ackermann bounds, and degree-bounded cosets. |
| 431 | `theorem` | `statement` | `sorry`. |

---

### 6. `StatementsOnly/ZilberPinkConjecture.lean` (70 defs/abbrevs/structs, 1 theorem)

| Line | Kind | Declaration | Audit Verdict & Notes |
|---:|---|---|---|
| 15 | `structure` | `PureShimura.LieLattice` | **OK** — `ℤ`-Lie algebra structure constants `c i k j`, `alt`, `jac`. Non-vacuous (`SL₂`, `n = 3`). |
| 22–26 | `def` (×2) | `adjointMatrix`, `killingMatrix` | **OK** — `ad(x)` and Killing form `Tr(ad(e_i) ad(e_j))`. |
| 28 | `def` | `periodPoints` | **OK** — `ad(J)³ = -ad(J)` and `-B(·, (1 + 2 ad(J)²)·) > 0`; exact Hermitian symmetric space condition. |
| 33–35 | `def` (×2) | `hermitianDomain`, `complexDimension` | **OK** — connected component of `J₀`; `rank(ad(J₀))` is always even, so `/ 2` is exact. |
| 37–40 | `abbrev`, `def` | `FrameMatrix`, `IsFrame` | **OK** — basis of `+i`-eigenspace of `ad(J)`. |
| 42–49 | `def` (×3) | `arithmeticAction`, `IsAut`, `Arithmetic` | **OK** — finite-index subgroup `Γ` of integer Lie automorphisms preserving `X^+`. |
| 53 | `structure` | `PureShimura.IsForm` | **OK** — holomorphic weight-`k` `Γ`-invariant cusp forms (Petersson-norm bounded; generates Zariski topology on `Γ \ X^+`). |
| 62–73 | `def` (×4) | `Closed`, `Subvariety`, `chains`, `krullDimension` | **OK** — Zariski topology, irreducible subvarieties, Krull dimension. |
| 75–80 | `def` (×2) | `domain`, `Special` | **OK** — `Γ`-orbit of `U_ℝ ∩ X^+` for a `ℚ`-Lie subalgebra `U`; `U = ⊤` always special, Cartan-involution stability ensures irreducibility. |
| 82–95 | `def` (×4) | `defect`, `Optimal`, `Atypical`, `AtypFinite` | **OK** — `defect : ℤ` avoids `ℕ` underflow; `T = S` never satisfies `dim V + dim S < dim W + dim S`. |
| 97–106 | `def` (×2) | `WellDefined`, `ZilberPink` | **OK** — points and specials are subvarieties, `dim X^+ = complexDimension`, smallest special hull exists, finite optimal/atypical components. |
| 120–159 | `def` (×13) | `OptimalSubvarieties.*` (`Closed`..`spanOver`) | **OK** — abstract Zilber-Pink framework for `MixedShimura`; exact parallel of `PureShimura`. |
| 168–171 | `def` (×2) | `MixedShimura.cast`, `gradedPart` | **OK** — `ad(w)`-eigenspaces `𝔤_0, 𝔤_1, 𝔤_2`. |
| 173 | `structure` | `MixedShimura.Datum` | **OK** — `L, w, u` with `ad(w)` eigenvalues in `{0,1,2}`, `cen`, `u ⊆ 𝔤₂`. Non-vacuous (`aff(1)`, `n = 2`). |
| 183–200 | `def` (×4) | `Pure`, `periodPoints`, `hermitianDomain`, `complexDimension` | **OK** — mixed period domain `exp(𝔤₂(ℂ)) exp(𝔤₁(ℝ)) (-i J - w/2)`; `complexDimension = n - rank(ad(μ₀) + 1)`. |
| 202–213 | `abbrev`, `def` (×3) | `FrameMatrix`, `IsFrame`, `IsAut`, `Arithmetic` | **OK** — `-1`-eigenspace of `ad(μ)ᵀ`, real automorphisms fixing `𝔤₂`. |
| 217 | `structure` | `MixedShimura.IsForm` | **OK** — Jacobi/automorphic forms with character `χ` on `𝔤₂(ℂ)`. |
| 226–243 | `def` (×5) | `forms`, `OrbitEquivalent`, `domain`, `Special`, `ZilberPink` | **OK** — `u`-invariant forms, `Γ · exp(u_ℂ)` orbits, `complexDimension - finrank ℚ u` never underflows. |
| 253–269 | `def` (×6) | `PureShimuraBounds.*` (`Small`..`EffectiveBound`) | **OK** — Ackermann bound `ack 22 (δ + s + 1)` on count and weight of optimal subvarieties. |
| 279–306 | `def` (×8) | `MixedShimuraBounds.*` (`HeightAtMost`..`EffectiveBound`) | **OK** — Ackermann bound `ack 26 (δ + s + 1)` on count and weight of mixed optimal subvarieties. |
| 310 | `def` | `Statement` | **OK** — conjunction of Pure + Mixed Zilber-Pink + Pure + Mixed EffectiveBounds. |
| 313 | `theorem` | `statement` | `sorry`. |

---

### 7. `StatementsOnly/ZilberPinkHeights.lean` (78 defs/abbrevs/structs, 1 theorem)

Lines 15–201 duplicate 45 core definitions from `ZilberPinkConjecture.lean` (`PureShimura`, `OptimalSubvarieties`, `MixedShimura` — all **OK**). The 33 additional declarations are:

| Line | Kind | Declaration | Audit Verdict & Notes |
|---:|---|---|---|
| 208 | `def` | `PureShimuraBounds.iteratedTower` | **OK** — `2^2^...^x`, pure `ℕ` recursion. |
| 214–219 | `def` (×3) | `Small`, `Index`, `Comp` | **OK** — identical to `ZilberPinkConjecture.lean`. |
| 221 | `def` | `congruenceSubgroup` | **OK** — principal congruence subgroup `Γ(M)` inside `IsAut`. |
| 224 | `def` | `SizeAtMost` | **OK** — `totalDegree ≤ R ∧ ∀ m, |coeff m| ≤ R`. |
| 228–233 | `def` (×2) | `cone`, `CutOutOverField` | **OK** — affine cone of `θ` and vanishing locus over `K` in degree `≤ δ`. |
| 235 | `def` | `FinitelyGeneratedOfDegree` | **OK** — `K` finite of degree `≤ D` over `ℚ(t_1,...,t_m)`. |
| 240–248 | `def` (×2) | `ComplexityAtMost`, `FewOptimal` | **OK** — integer complexity of special hull + `D^{1/e}` count and degree bounds. |
| 250–255 | `def` (×3) | `ackermannBound`, `towerBound`, `ForAllData` | **OK** — `0 < M ∧ 3 ∣ M ∧ M ≤ s` guarantees neatness of `Γ ⊓ Γ(M)`. |
| 265 | `def` | `CutOutOverIntegers` | **OK** — cut out over `ℤ[η]` with `η` algebraic of bounded size `b`. |
| 278 | `structure` | `ProjectiveModel` | **OK** — projective embedding of `Γ \ X^+` by weight-`k` forms `θ` with algebraic equations over `ℤ[ζ]`. |
| 290 | `def` | `ModelBound` | **OK** — `0 < e` guards `1 / (e : ℝ)`; Pila-Wilkie / Binyamini-style `D^{1/e}` bound. |
| 304 | `def` | `OptimalHeights` | **OK** — height bounds on optimal subvarieties and algebraic coordinates `x_i / x_j` of 0-dim optimal points (`x_j = 0` safe: `0` annihilated by `X ()`). |
| 310, 320 | `def` (×2) | `ModelHeights`, `AnyModelBounds` | **OK** — existence of bounded projective model + transfer to any given model. |
| 333–344 | `def` (×4) | `MixedShimuraBounds.{HeightAtMost,Small,Index,OptimalWithin}` | **OK** — identical to `ZilberPinkConjecture.lean`. |
| 352–358 | `def` (×3) | `Models.{SizeAtMost,AlgebraicOfSize,cone}` | **OK**. |
| 360 | `structure` | `Models.Model` | **OK** — projective model of `Λ \ X_D` via Jacobi forms `f_i` separating `Λ`-orbits. |
| 372–385 | `def` (×5) | `CutOutOverIntegers`, `Eqns`, `HeightsAtMost`, `ackermannBound`, `Heights` | **OK** — existence of neat `Λ ≤ Γ(N)` and model with effective equations for specials and optimal heights. |
| 392 | `def` | `Statement` | **OK** — `ModelHeights ∧ AnyModelBounds ∧ Models.Heights`. |
| 395 | `theorem` | `statement` | `sorry`. |

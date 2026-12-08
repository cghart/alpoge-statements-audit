# Dependency DAG & Verified Formal Reduction Map Across All 41 Statements

This document maps the complete mathematical and kernel-verified Lean 4 implication graph across all **41 files** in `StatementsOnly/`. Arrow styles strictly distinguish verified Lean proofs from classical mathematical implications:

- **Bold solid arrows (`==>`)**: **7 complete cross-file `Statement → Statement` formal Lean reductions**, proved with zero `sorry`s and zero custom axioms in [`Reductions/`](Reductions/) and independently kernel-verified via [`Audit/VerifyAxioms.lean`](Audit/VerifyAxioms.lean).
- **Thin solid arrows (`-->`)**: **Verified cross-file conjunct / arithmetic-geometry formal Lean reductions** (`Upstream.Statement → Downstream.<Conjunct>` or combined hypotheses like `ERH + ArtinHolomorphy → Artin-GRH`), kernel-verified in [`Reductions/`](Reductions/).
- **Dashed arrows (`-.->`)**: **Classical mathematical implications** requiring substantial external machinery not yet formalized in Mathlib (e.g., Tate's algorithm, Baily–Borel, Pila–Wilkie, resolution of singularities, Kodaira–Parshin covers) or tighter explicit constants.

> **Kernel Verification Status (`main` @ `fc9d7f7`):** `lake build` (**18,398 jobs**, 0 errors) and `Audit.VerifyAxioms` independently verified **1,492 constants across all 31 `Audit.*` and `Reductions.*` modules** (**298** in `Audit/` + **1,194** in `Reductions/`: `Analytic*` 254, `Curves*` 262, `Diophantine*` 497, `HigherDim*` 181). Every constant uses axioms strictly within `{propext, Classical.choice, Quot.sound}` — **0 `sorryAx`**, **0 custom axioms**, **0 `native_decide`**, and `sha256sum -c SHA256SUMS.txt` **41/41 OK**.

---

## 1. Master Dependency DAG (All 41 Files)

```mermaid
flowchart TD
    %% Legend:
    %% ==>  VERIFIED Full Statement -> Statement Formal Lean Reduction (7 arrows)
    %% -->  VERIFIED Cross-File Conjunct / Arithmetic-Geometry Lean Reduction
    %% -.-> Classical Mathematical Implication (external machinery or sharper constants)

    subgraph C1["1. Analytic, L-Functions & Galois Images"]
        Artin["ArtinHolomorphy"]
        Dedekind["DedekindConjecture"]
        ERH["ExtendedRiemannHypothesis"]
        ClassGrp["ClassGroupsAndFields"]
        SerreUnif["SerreUniformityQuestion"]
    end

    subgraph C2["2. Diophantine Approximation, Recurrences & Pairings"]
        Subspace["EffectiveSubspace"]
        Ridout["EffectiveRidout"]
        Roth["EffectiveRoth"]
        Skolem["SkolemProblem"]
        SkolemPos["SkolemPositivity"]
        ErdosSzem["ErdosSzemeredi"]
        FPExp["FueterPolyaExplicit"]
        FPConj["FueterPolyaConjecture"]
        PolyVal["PolynomialValues"]
        FourTerm["FourTermEquation"]
    end

    subgraph C3["3. Abc & Szpiro"]
        AbcRel["AbcInequalityRelative"]
        AbcFields["AbcInequalityFields"]
        AbcRat["AbcInequalityRationals"]
        SzpiroSharp["SzpiroConjectureSharp"]
        Szpiro["SzpiroConjecture"]
    end

    subgraph C4["4. Curves: Mordell, Shafarevich & Arithmetic BMY"]
        SharpMordell["SharpMordellConjecture"]
        BMY["BogomolovMiyaokaYau"]
        EffMordSharp["EffectiveMordellSharp"]
        EffMord["EffectiveMordell"]
        MordPlane["MordellPlaneCurves"]
        UnifMordSharp["UniformMordellCountSharp"]
        UnifMord["UniformMordellCount"]
        EffShaf["EffectiveShafarevich"]
    end

    subgraph C5["5. Higher-Dimensional: Vojta, Bombieri-Lang & Shafarevich"]
        Vojta["VojtaConjecture"]
        BLHeights["BombieriLangHeights"]
        BLHyper["BombieriLangHypersurface"]
        BLConj["BombieriLangConjecture"]
        UnifBL["UniformBombieriLang"]
        ShafVar["ShafarevichVarieties"]
    end

    subgraph C6["6. Abelian & Shimura Varieties"]
        Torsion["TorsionConjecture"]
        EffFaltCosets["EffectiveFaltingsCosets"]
        EffFalt["EffectiveFaltings"]
        HeightConj["HeightConjecture"]
        LangSilv["LangSilvermanConjecture"]
        ZPHeights["ZilberPinkHeights"]
        ZPConj["ZilberPinkConjecture"]
    end

    %% === VERIFIED FULL STATEMENT -> STATEMENT FORMAL LEAN REDUCTIONS (7) ===
    Artin ==> Dedekind
    Subspace ==> FPExp
    AbcRel ==> AbcFields
    SzpiroSharp ==> Szpiro
    EffMord ==> MordPlane
    UnifMordSharp ==> UnifMord
    EffFaltCosets ==> EffFalt

    %% === VERIFIED CROSS-FILE CONJUNCT / ARITHMETIC-GEOMETRY LEAN REDUCTIONS ===
    AbcFields -->|"OverField (exact const)"| SzpiroSharp
    AbcFields -->|"OverField"| Szpiro
    AbcFields -->|"tower 3 (2^16(n+2)+1)"| AbcRat
    EffMordSharp -->|"d >= 2^420"| MordPlane
    Roth -->|"S = empty"| Ridout
    Ridout -->|"at ridoutExplicit"| Roth
    FPExp -->|"RatInjective"| FPConj
    PolyVal -->|"NotOntoNat & PairingUnique"| FPConj
    FourTerm -->|"exists N0, RatInjective"| FPConj
    Skolem <-->|"positivitySimple / ultimate / decision"| SkolemPos
    BLHeights -->|"GeneralOver (ack 19 (g+6))"| BLHyper
    BLHeights -->|"BombieriLang & HyperbolicFinite"| BLConj
    BLHyper -->|"BombieriLang"| BLConj
    ZPHeights -->|"OptFinite & Pure ZP mod WellDefined"| ZPConj

    %% === CLASSICAL MATHEMATICAL IMPLICATIONS ===
    Vojta -.->|"dim 1 / P1-{0,1,inf}"| AbcRel
    Vojta -.->|"general type"| BLHeights
    Vojta -.->|"general type"| BLHyper
    Vojta -.->|"linear forms"| Subspace
    Vojta -.->|"pointed curves"| SharpMordell
    Vojta -.->|"semistable surfaces"| BMY
    Vojta -.->|"abelian subvarieties"| EffFaltCosets

    SharpMordell -.->|"PsiFibre (0,4)"| AbcRel
    SharpMordell -.->|"g >= 2"| EffMordSharp
    SharpMordell -.->|"Arakelov / Parshin"| BMY
    BMY -.->|"Kodaira-Parshin"| AbcFields
    BMY -.->|"Parshin trick"| EffShaf

    AbcRat -.->|"c4^3 - c6^2 = 1728 Delta"| SzpiroSharp
    AbcFields -.->|"Belyi / Elkies"| EffMordSharp
    AbcFields -.->|"Malle / Ellenberg-Venkatesh"| ClassGrp
    SzpiroSharp -.->|"g = 1"| HeightConj

    EffMordSharp -.->|"X_ns^+(p)"| SerreUnif
    UnifBL -.->|"dim 1 curves"| UnifMordSharp
    BLHeights -.->|"family induction"| UnifBL
    BLHeights -.->|"moduli / Matsusaka"| ShafVar
    ShafVar -.->|"dim 1"| EffShaf

    Subspace -.->|"r = 2, S-adic"| Ridout
    Subspace -.->|"S-unit / SML"| Skolem
    Subspace -.->|"dominant roots"| SkolemPos
    Subspace -.->|"sum-product"| ErdosSzem
    Vojta -.->|"LevelSeven / PlaneOctic"| FourTerm

    EffFaltCosets -.->|"C -> Jac(C)"| EffMord
    ZPHeights -.->|"A_g / Siegel moduli"| HeightConj
    ZPConj -.->|"A_g / modular curves"| SerreUnif
    ZPConj -.->|"mixed Shimura"| UnifMordSharp
    HeightConj -.->|"upper vs lower duality"| LangSilv
    Torsion -.->|"torsion bound"| LangSilv
    ERH -.->|"analytic conditional"| ClassGrp
```

---

## 2. Domain-Focused Sub-DAGs

### 2A. *abc*, Szpiro, Curves & Arithmetic BMY (`Reductions/Curves*.lean`)

```mermaid
flowchart LR
    Vojta["VojtaConjecture"] -.-> SharpMordell["SharpMordellConjecture"]
    Vojta -.-> BMY["BogomolovMiyaokaYau"]
    SharpMordell -.->|"PsiFibre (gamma=0, n=4)"| AbcRel["AbcInequalityRelative"]
    AbcRel ==>|"abcFields_of_abcRelative"| AbcFields["AbcInequalityFields"]
    AbcFields -->|"abcRationals_explicit (tower 3)"| AbcRat["AbcInequalityRationals"]
    AbcFields -->|"szpiroSharpOverField_of_abcFields"| SzpiroSharp["SzpiroConjectureSharp"]
    AbcRat -.->|"Tate alg -> OverRationals"| SzpiroSharp
    SzpiroSharp ==>|"szpiro_of_szpiroSharp"| Szpiro["SzpiroConjecture"]

    SharpMordell -.->|"g >= 2"| EffMordSharp["EffectiveMordellSharp"]
    EffMordSharp -->|"largeDegree (d >= 2^420)"| MordPlane["MordellPlaneCurves"]
    EffMord["EffectiveMordell"] ==>|"mordellPlaneCurves_of_effectiveMordell"| MordPlane
    UnifMordSharp["UniformMordellCountSharp"] ==>|"uniformMordellCount_of_uniformMordellCountSharp"| UnifMord["UniformMordellCount"]
    BMY -.-> EffShaf["EffectiveShafarevich"]
    EffMordSharp -.->|"modular curves"| SerreUnif["SerreUniformityQuestion"]
    AbcFields -.->|"field counting"| ClassGrp["ClassGroupsAndFields"]
```

### 2B. Higher-Dimensional Hyperbolicity, Abelian & Shimura Varieties (`Reductions/HigherDim*.lean`)

```mermaid
flowchart LR
    Vojta["VojtaConjecture"] -.-> BLHeights["BombieriLangHeights"]
    Vojta -.-> BLHyper["BombieriLangHypersurface"]
    Vojta -.-> EffFaltCosets["EffectiveFaltingsCosets"]

    BLHeights -->|"generalOver_of_bombieriLangHeights"| BLHyper
    BLHeights -->|"bombieriLang_and_hyperbolicFinite"| BLConj["BombieriLangConjecture"]
    BLHyper -->|"bombieriLang_of_bombieriLangHypersurface"| BLConj
    BLHeights -.-> UnifBL["UniformBombieriLang"]
    UnifBL -.-> UnifMordSharp["UniformMordellCountSharp"]
    BLHeights -.-> ShafVar["ShafarevichVarieties"]
    ShafVar -.-> EffShaf["EffectiveShafarevich"]

    EffFaltCosets ==>|"effectiveFaltings_of_effectiveFaltingsCosets"| EffFalt["EffectiveFaltings"]
    ZPHeights["ZilberPinkHeights"] -->|"pureShimura_optFinite & ZP mod WellDefined"| ZPConj["ZilberPinkConjecture"]
    ZPHeights -.-> HeightConj["HeightConjecture"]
    HeightConj -.-> LangSilv["LangSilvermanConjecture"]
    Torsion["TorsionConjecture"] -.-> LangSilv
```

### 2C. Diophantine Approximation, Recurrences & Polynomial Pairings (`Reductions/Diophantine*.lean`)

```mermaid
flowchart LR
    Vojta["VojtaConjecture"] -.-> Subspace["EffectiveSubspace"]
    Vojta -.-> FourTerm["FourTermEquation"]
    Subspace ==>|"fueterPolyaExplicit_of_effectiveSubspace"| FPExp["FueterPolyaExplicit"]
    Subspace -->|"ratInjective_of_effectiveSubspace"| FPConj["FueterPolyaConjecture"]
    Subspace -.-> Ridout["EffectiveRidout"]
    Roth["EffectiveRoth"] -->|"S = empty"| Ridout
    Ridout -->|"at ridoutExplicit"| Roth
    Subspace -.-> Skolem["SkolemProblem"]
    Subspace -.-> SkolemPos["SkolemPositivity"]
    Skolem -->|"positivitySimple & ultimatePositivitySimple"| SkolemPos
    SkolemPos -->|"positivityDecision"| Skolem
    Subspace -.-> ErdosSzem["ErdosSzemeredi"]
    FPExp -->|"ratInjective_of_fueterPolyaExplicit"| FPConj
    PolyVal["PolynomialValues"] -->|"notOntoNat & pairingUnique"| FPConj
    FourTerm -->|"ratInjective_exists_of_fourTermEquation"| FPConj
```

### 2D. Analytic & $L$-Functions (`Reductions/Analytic*.lean`)

```mermaid
flowchart LR
    Artin["ArtinHolomorphy"] ==>|"dedekind_of_artin"| Dedekind["DedekindConjecture"]
    Artin -->|"artin_grh_of_erh_and_artin"| ArtinGRH["Artin-GRH (ERH + Artin)"]
    ERH["ExtendedRiemannHypothesis"] -->|"artin_grh_of_erh_and_artin"| ArtinGRH
    ERH -.->|"effective Chebotarev"| ClassGrp["ClassGroupsAndFields"]
    ERH -.->|"analytic Serre"| SerreUnif["SerreUniformityQuestion"]
```

---

## 3. Verified Formal Lean Reduction Catalog (`Reductions/`)

All theorems below are **independently kernel-verified** on `main` (`fc9d7f7`) via `lake build Audit.VerifyAxioms` with **0 `sorryAx`**, **0 custom axioms**, and **0 `native_decide`** (all axioms strictly within `{propext, Classical.choice, Quot.sound}`).

### 3A. Complete Cross-File `Statement → Statement` Reductions (7 Full Arrows)

| # | Formal Lean Implication | Verified Lean Theorem & Module | Status & Proof Method |
| :---: | :--- | :--- | :--- |
| **1** | `ArtinHolomorphy.Statement` $\implies$ `DedekindConjecture.Statement` | `Reductions.Analytic.dedekind_of_artin` ([ArtinToDedekind.lean](Reductions/Analytic/ArtinToDedekind.lean)) | **VERIFIED** (`[propext, Classical.choice, Quot.sound]`). Proves both `Quotient` and `Compositum` from first principles via `dedekindZeta` Euler product (`EulerProduct.lean`), permutation characteristic determinants & Maschke averaging (`PermDet.lean`), Frobenius/inertia Euler factors of coset representations (`ArtinFrobenius.lean`), and an explicit $G$-equivariant injection $(\mathbb{C}[G/H_K]\oplus\mathbb{C}[G/H_M]) \hookrightarrow (\mathbb{C}[G/H_{KM}]\oplus\mathbb{C})$ with invariant-free complement for `Compositum`. |
| **2** | `EffectiveSubspace.Statement` $\implies$ `FueterPolyaExplicit.Statement` | `Reductions.Diophantine.fueterPolyaExplicit_of_effectiveSubspace` ([SubspaceToFueterPolya.lean](Reductions/Diophantine/SubspaceToFueterPolya.lean)) | **VERIFIED** (`[propext, Classical.choice, Quot.sound]`). Proved over $K = \mathbb{Q}$ via a unified $(r+1)$-term $n$-th power Subspace lemma (`NumberField.FinitePlace.apply_mul_absNorm_pow_eq_one` + product formula), parity of 3 odd coefficients, 2-term divisibility descent, and symbolic tower bound $10^8(\mathtt{singleBound}\ 2\ 3\ 1\ 1 + \mathtt{singleBound}\ 3\ 4\ 1\ 1 + 1) \le (2^\cdot)^{[6]}(421)$. |
| **3** | `AbcInequalityRelative.Statement` $\implies$ `AbcInequalityFields.Statement` | `Reductions.Curves.abcFields_of_abcRelative` ([Abc.lean](Reductions/Curves/Abc.lean)) | **VERIFIED** (`[propext, Classical.choice, Quot.sound]`). Specializes `AbcRelativeFixedDegree` to $k = \mathbb{Q}, r = d$ (exact `SharpInequalityFixedDegree`), derives `SharpInequalityAllDegrees` via exponent monotonicity, and derives `InequalityFixedDegree` from `SlopeOneExplicit` using $0 \le \log|D_F|$. |
| **4** | `SzpiroConjectureSharp.Statement` $\implies$ `SzpiroConjecture.Statement` | `Reductions.Curves.szpiro_of_szpiroSharp` ([Szpiro.lean](Reductions/Curves/Szpiro.lean)) | **VERIFIED** (`[propext, Classical.choice, Quot.sound]`). Combines `szpiroOverField_of_szpiroSharpOverField` (tower-height domination), unconditional `szpiroConstantComputable` (`Primrec₂`), and `szpiroOverRationals_of_szpiroSharpOverRationals` (exact conjunct-1 projection). |
| **5** | `EffectiveMordell.Statement` $\implies$ `MordellPlaneCurves.Statement` | `Reductions.Curves.mordellPlaneCurves_of_effectiveMordell` ([Mordell.lean](Reductions/Curves/Mordell.lean)) | **VERIFIED** (`[propext, Classical.choice, Quot.sound]`). Instantiates `EffectiveMordell.Arithmetic.CurveHeights.Plane` at $d = [K:\mathbb{Q}]$, $P = ![x, y]$ with `max_le_iff`. |
| **6** | `UniformMordellCountSharp.Statement` $\implies$ `UniformMordellCount.Statement` | `Reductions.Curves.uniformMordellCount_of_uniformMordellCountSharp` ([Mordell.lean](Reductions/Curves/Mordell.lean)) | **VERIFIED** (`[propext, Classical.choice, Quot.sound]`). Transports `SmoothCurve` with definitionally equal `genus` and `Point`, plus monotonicity $\operatorname{ack}(11, b+5) \le \operatorname{jump}^{[16]}(x \mapsto \operatorname{ack}(4x+21, x+5))(b)$. |
| **7** | `EffectiveFaltingsCosets.Statement` $\implies$ `EffectiveFaltings.Statement` | `Reductions.HigherDim.effectiveFaltings_of_effectiveFaltingsCosets` ([Faltings.lean](Reductions/HigherDim/Faltings.lean)) | **VERIFIED** (`[propext, Classical.choice, Quot.sound]`). Witness $a := \operatorname{jump}^{[5]}(\mathtt{vojtaConst})$ extracted from `ExplicitWith` at $j = 5$ ($12 + 5 = 17$), transporting byte-for-byte identical `AbelianSetting` structures. |

---

### 3B. Verified Cross-File Arithmetic-Geometry & Conjunct Reductions

| Cluster | Formal Lean Implication | Verified Lean Theorem(s) & Module |
| :--- | :--- | :--- |
| **Analytic** | `ERH + ArtinHolomorphy` $\implies$ **Artin-GRH** (all zeros in $\operatorname{Re}(s)>0$ on $\operatorname{Re}(s)=1/2$) | `Reductions.Analytic.artin_grh_of_erh_and_artin` ([ERHCorollaries.lean](Reductions/Analytic/ERHCorollaries.lean)) |
| **Analytic** | `ERH` $\implies$ classical RH, zero-line & residue for Dedekind quotients, ERH descent | `erh_implies_riemann_hypothesis`, `dedekind_quotient_zeros_and_val_one_of_erh`, `erh_descends_of_dedekind_quotient` ([ERHCorollaries.lean](Reductions/Analytic/ERHCorollaries.lean)) |
| **Curves** | `AbcInequalityFields.Statement` (and `AbcInequalityRelative.Statement`) $\implies$ `SzpiroConjectureSharp.OverField` (all 3 conjuncts with **exact** constant $7\cdot 2^{2^{(d+3)!^{160}(36m+42)^2}}+72$) & `SzpiroConjecture.OverField` | `szpiroSharpOverField_of_abcFields`, `generalisedSzpiroFieldSharp_of_abcFields`, `szpiroOverField_of_abcFields`, `szpiroSharpOverField_of_abcRelative`, `szpiroOverField_of_abcRelative` ([AbcToSzpiro.lean](Reductions/Curves/AbcToSzpiro.lean)) |
| **Curves** | `AbcInequalityFields` / `AbcInequalityRelative` $\implies$ rational *abc* at `tower 3 (2^16*(n+2)+1)` | `abcRationals_explicit_of_abcFields`, `abcRationals_explicit_of_abcRelative` ([Abc.lean](Reductions/Curves/Abc.lean)) |
| **Curves** | `EffectiveMordellSharp.Statement` $\implies$ `MordellPlaneCurves` for $[K:\mathbb{Q}] \ge 2^{420}$; `MordellPlaneCurves` $\implies$ `EffectiveMordell.Plane` | `mordellPlaneCurves_largeDegree_of_effectiveMordellSharp`, `effectiveMordellPlane_of_mordellPlaneCurves` ([Mordell.lean](Reductions/Curves/Mordell.lean)) |
| **Diophantine** | `EffectiveSubspace` & `FueterPolyaExplicit` $\implies$ `FueterPolyaConjecture.RatInjective (24 + 2 * termsConst)` | `fueterPolyaConjecture_ratInjective_of_effectiveSubspace` ([SubspaceToFueterPolya.lean](Reductions/Diophantine/SubspaceToFueterPolya.lean)), `fueterPolyaConjecture_ratInjective_of_fueterPolyaExplicit` ([FueterPolya.lean](Reductions/Diophantine/FueterPolya.lean)) |
| **Diophantine** | `PolynomialValues.Statement` $\implies$ `FueterPolyaConjecture.NotOntoNat` & full quadratic `PairingUnique` | `fueterPolyaConjecture_notOntoNat_of_polynomialValues`, `fueterPolyaConjecture_pairingUnique_of_polynomialValues` ([FueterPolya.lean](Reductions/Diophantine/FueterPolya.lean)) |
| **Diophantine** | `FourTermEquation.Statement` $\implies$ `∃ N₀, FueterPolyaConjecture.RatInjective N₀` | `fueterPolyaConjecture_ratInjective_exists_of_fourTermEquation` ([FueterPolya.lean](Reductions/Diophantine/FueterPolya.lean)) |
| **Diophantine** | `SkolemProblem` $\implies$ `SkolemPositivity.{positivitySimple, ultimatePositivitySimple}`; `SkolemPositivity` $\implies$ `SkolemProblem.positivityDecision` | `skolemPositivity_positivitySimple_of_skolemProblem`, `skolemPositivity_ultimatePositivitySimple_of_skolemProblem`, `skolemProblem_positivityDecision_of_skolemPositivity` ([Skolem.lean](Reductions/Diophantine/Skolem.lean)) |
| **Diophantine** | `EffectiveRoth` $\implies$ `EffectiveRidout` ($S = \emptyset$); `EffectiveRidout` $\implies$ coprime nonzero Roth at `ridoutExplicit` | `effectiveRidout_empty_of_effectiveRoth`, `effectiveRoth_at_ridoutExplicit_of_effectiveRidout` ([RothRidout.lean](Reductions/Diophantine/RothRidout.lean)) |
| **HigherDim** | `BombieriLangHeights.Statement` $\implies$ `BombieriLangHypersurface.GeneralOver (ack 19 (·+6))`, `BombieriLangConjecture.BombieriLang`, & `BombieriLangConjecture.HyperbolicFinite` | `generalOver_of_bombieriLangHeights`, `bombieriLang_of_bombieriLangHeights`, `hyperbolicFinite_of_bombieriLangHeights`, `bombieriLang_and_hyperbolicFinite_of_bombieriLangHeights` ([BombieriLang.lean](Reductions/HigherDim/BombieriLang.lean), [BombieriLangGeneral.lean](Reductions/HigherDim/BombieriLangGeneral.lean)) |
| **HigherDim** | `BombieriLangHypersurface.Statement` $\implies$ `BombieriLangConjecture.BombieriLang` | `bombieriLang_of_bombieriLangHypersurface`, `bombieriLang_of_withForms`, `bombieriLang_of_oneHypersurface`, `bombieriLang_of_oneHypersurfaceOver` ([BombieriLang.lean](Reductions/HigherDim/BombieriLang.lean), [BombieriLangGeneral.lean](Reductions/HigherDim/BombieriLangGeneral.lean)) |
| **HigherDim** | `ZilberPinkHeights.Statement` $\implies$ `PureShimura.OptFinite` & `→ (PureShimura.WellDefined → PureShimura.ZilberPink)` (via abstract Habegger–Pila / Daw–Ren `OptFinite → AtypFinite`) | `pureShimura_optFinite_of_zilberPinkHeights`, `optimalSubvarieties_atypFinite_of_optFinite`, `pureShimura_zilberPink_of_zilberPinkHeights_and_wellDefined` ([ZilberPink.lean](Reductions/HigherDim/ZilberPink.lean)) |

---

### 3C. Unconditional Discharges & Internal Collapses Verified in `Reductions/`

- **Unconditionally proved conjuncts of `StatementsOnly/` (zero upstream assumptions!):**
  1. `Reductions.Curves.szpiroConstantComputable : SzpiroConjecture.ConstantComputable` ([Szpiro.lean](Reductions/Curves/Szpiro.lean))
  2. `Reductions.Diophantine.skolemProblem_computable_skolemExplicit : Computable₂ skolemExplicit` ([Skolem.lean](Reductions/Diophantine/Skolem.lean))
  3. `Reductions.HigherDim.sizedDataExist : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist` ([BombieriLangGeneral.lean](Reductions/HigherDim/BombieriLangGeneral.lean))
- **Internal statement collapses:**
  - `ClassGroupsAndFields.Statement` (10 conjuncts) collapsed to 3 five-exponential bounds: `classGroupsAndFields_of_three_bounds` ([ClassGroupsAndSerre.lean](Reductions/Analytic/ClassGroupsAndSerre.lean)).
  - `SerreUniformityQuestion`: `strongUniformity_of_largeImageAbove`, `serreUniformityRatAbove_of_largeImageAbove`, `serreUniformityRatAbove_of_serreUniformity` ([ClassGroupsAndSerre.lean](Reductions/Analytic/ClassGroupsAndSerre.lean)).
  - `SkolemProblem.Statement` (7 conjuncts) collapsed to 3 core bounds: `skolemProblem_statement_of_three_core` ([Skolem.lean](Reductions/Diophantine/Skolem.lean)); `SkolemPositivity`: `tame → stableOrOscillating`, `tame → orderFive`, `simpleDominant → simple`.
  - `ErdosSzemeredi`: `ThreeSets → ManyTerms (h = 2)` (`erdosSzemeredi_manyTerms_two_of_threeSets`, [RothRidout.lean](Reductions/Diophantine/RothRidout.lean)).
  - `VojtaConjecture`: `vojtaExplicit → VojtaConjecture.Statement` (`vojtaStatement_of_vojtaExplicit`, [Vojta.lean](Reductions/HigherDim/Vojta.lean)).
  - `BombieriLangConjecture`: `BombieriLangWith G → BombieriLang` (`bombieriLang_of_bombieriLangWith`, [BombieriLangGeneral.lean](Reductions/HigherDim/BombieriLangGeneral.lean)).
  - `ZilberPinkConjecture`: `EffectiveBound + WellDefined → ZilberPink` for both Pure and Mixed Shimura ([ZilberPink.lean](Reductions/HigherDim/ZilberPink.lean)).

---

## 4. Verified Constant & Definitional Obstructions (Non-Implications in Lean)

The following pairs represent classical mathematical implications that **cannot** be proved as direct formal Lean implications `Upstream.Statement → Downstream.Statement` due to verified numerical, quantifier, or definitional obstructions (two of which are **formally proved in Lean** in `Reductions/`!):

| Pair | Verified Obstruction |
| :--- | :--- |
| `EffectiveRidout` $\not\to$ `EffectiveRoth` | **Formally proved in Lean** (`Reductions.Diophantine.rothExplicitThreshold_le_ridoutExplicit`): $C_{\mathrm{Roth}}(d, t) \le C_{\mathrm{Rid}}(d, t)$ for $d \ge 2$, and smaller threshold in the hypothesis is logically stronger, leaving $\log y \in [C_{\mathrm{Roth}}, C_{\mathrm{Rid}})$ uncovered. |
| `EffectiveSubspace` $\not\to$ `EffectiveRoth` / `EffectiveRidout` | Over $K = \mathbb{Q}(\alpha)$ of degree $d \ge 2$, `EffectiveSubspace` requires $\mathrm{LHS} \le H(x)^{-(r + \varepsilon)d}$ (exponent scaled by $d$), whereas $x = (p, q) \in \mathbb{Q}^2$ at a single real place only achieves $q^{-(2+\varepsilon)}$ and cannot meet $q^{-(2+\varepsilon')d}$ for $d \ge 2$; additionally $\log_2 C_{\mathrm{sub}}(2,3,2,0) \approx 10^{156} \gg \log_2 C_{\mathrm{Roth}}(2,0) \approx 4.5 \times 10^{21}$. |
| `SerreUniformityQuestion.LargeImageAbove` $\not\to$ `SerreUniformity` / `SerreUniformityRatAbove` | **Formally proved in Lean** (`Reductions.Analytic.serre_rat_threshold_obstructions`): $2^{2^{161}} < 2^{2^{505008}}\cdot 2^{120} < 2^{2^{2^{20}}} < 2^{2^{2^{373}}}$, so `LargeImageAbove` implies `StrongUniformity` but leaves the finite prime window $p \in [2^{2^{161}}, 2^{2^{2^{20}}}]$ uncovered. |
| `AbcInequalityFields` $\not\to$ `AbcInequalityRationals` | Specializing `AbcInequalityFields` to $\mathbb{Q}$ proves `NaturalInequalityAt` with `tower 3 (2^16*(n+2)+1)` (`abcRationals_explicit_of_abcFields`), strictly looser than `tower 3 (12*n+90)` in `AbcInequalityRationals`. |
| `AbcInequalityRationals` $\not\to$ `SzpiroConjecture.OverRationals` | Formally requires proving `(oggValues (W.baseChange ℚ_[p])).Nonempty` for every prime $p$ (full Tate's algorithm over $\mathbb{Q}_2, \mathbb{Q}_3, \mathbb{Q}_p$) so `sInf (oggValues E)` cannot default to `0` in `ℕ`. |
| `EffectiveMordellSharp` $\not\to$ `EffectiveMordell` / `MordellPlaneCurves` | Two independent obstructions: (a) for small degree $d < 2^{420}$ (e.g. $d = 1$), $\delta^{2^{420}} > (15\delta d)^{2\cdot 10^9 d}$ (for $d \ge 2^{420}$ the implication holds and is proved in `mordellPlaneCurves_largeDegree_of_effectiveMordellSharp`!); (b) `EffectiveMordell.Statement` also contains `PlaneGenus`, absent from `EffectiveMordellSharp`. |
| `FourTermEquation` / `FueterPolyaConjecture` $\not\to$ `FueterPolyaExplicit` | `FourTermEquation` uses $\operatorname{ack}(13, 30) \gg (2^\cdot)^{[6]}(421)$ (yielding `∃ N₀, RatInjective N₀` rather than `InjectiveFrom 421`), and `FueterPolyaConjecture`'s `24 + 2 * termsConst` has tower height $\ge 9 > 6$ (reverse direction proved on `RatInjective`). |
| `SkolemPositivity` $\not\leftrightarrow$ `SkolemProblem` | `SkolemPositivity` lacks `skolemBound_explicit` and `skolemZerosPeriodic_explicit`; `SkolemProblem` lacks `PositivityTame`, `PositivitySimpleDominant`, and `PositivityOrderFive` (cross-implications on simple positivity/ultimate positivity are all proved). |
| `BombieriLangHeights` $\not\to$ `BombieriLangConjecture.BombieriLangWith (ack 17 (·+5))` | `LangVojtaWith` requires `P.M + P.r ≤ g'` with `P.x 0 = 1` and `θ` embedded, forcing $g' > g$ so $\operatorname{ack}(17, g'+5) > \operatorname{ack}(17, g+5)$ (whereas shifting $g \mapsto g+1$ matches `ack 19 (g+6)` exactly in `generalOver_of_bombieriLangHeights`). |
| `VojtaConjecture` $\not\to$ `BombieriLangConjecture` | `VojtaConjecture` requires smooth proper `Variety k` (`SmoothOfRelativeDimension`), whereas `BombieriLangConjecture` quantifies over arbitrary (possibly singular) `ProjVariety k` (requiring resolution of singularities). |
| `UniformBombieriLang` $\not\to$ `BombieriLangConjecture` | `UniformBombieriLang` uses `BirationalTypes.GeneralType` (all DVRs over algebraically closed $k$), while `BombieriLangConjecture` uses divisorial valuations `IsGeneralType` on possibly geometrically reducible `ProjVariety` over a number field $k$. |
| `ZilberPinkHeights` $\not\to$ `ZilberPinkConjecture` | `ZilberPinkHeights` does not assert `WellDefined` (required for `PureShimura.ZilberPink` and proved sufficient in `pureShimura_zilberPink_of_zilberPinkHeights_and_wellDefined`), and `MixedShimuraBounds.Models.Heights` restricts to `CutOutOverIntegers` rather than arbitrary complex `Closed` varieties. |
| `LangSilvermanConjecture` $\not\to$ `TorsionConjecture` | `HeightGap` at $r = 0, T = 0$ gives $(2d)^{\operatorname{ack}(32, g)}$ (strictly looser than `TorsionConjecture`'s $(\operatorname{ack}(6, g+9)d)^{\operatorname{ack}(6, g+9)}$), requires an explicit `Embedding A m`, and does not bound $K \cdot \mathbb{Q}^{\mathrm{CM}}$-torsion. |
| `HeightConjecture` $\not\leftrightarrow$ `LangSilvermanConjecture` | Opposite inequality directions: `HeightConjecture` upper-bounds $h_F^{\mathrm{st}}(A)$ by conductor, while `LangSilvermanConjecture` lower-bounds $\hat{h}(P)$ by $h_F^{\mathrm{st}}(A)$ and conductor. |

---

## 5. Classical Mathematical Reduction Notes

1. **Vojta's Main Conjecture (`VojtaConjecture`) as the Apex Organiser:**
   - **Dimension 1 ($V = \mathbb{P}^1$, $D = \{0\} + \{1\} + \{\infty\}$):** Since $K_{\mathbb{P}^1} + D \sim \mathcal{O}(1)$ and $N^{(1)}_S(D, x) = \operatorname{rad}_F(x)$, Vojta's inequality with 1-truncated counting function specializes to sharp *abc* over number fields (`AbcInequalityFields`, `AbcInequalityRelative`, `AbcInequalityRationals`).
   - **Pointed Curves (`SharpMordellConjecture`) & Arithmetic Surfaces (`BogomolovMiyaokaYau`):** For a smooth curve $C$ with divisor $\Delta$ ($2g - 2 + \deg\Delta > 0$), $K_C + \Delta$ is ample and $h_{K+\Delta}(x) \approx h_\psi(C, x, \Delta)$ on $\overline{\mathcal{M}}_{g,n}$ (`SharpMordellConjecture`). Parshin's covering trick and Kodaira fibrations connect `SharpMordellConjecture`, `BogomolovMiyaokaYau`, `AbcInequalityFields`, and `EffectiveShafarevich`.
   - **General Type & Logarithmic Varieties (`BombieriLang*`, `UniformBombieriLang`, `ShafarevichVarieties`):** Taking $A = K_V$ (or $K_V + D$) absorbs $\varepsilon h_A(P)$, yielding `BombieriLang*`, family/Chow-variety `UniformBombieriLang` (which specializes in dimension 1 to `UniformMordellCountSharp`), and moduli-stack `ShafarevichVarieties`.
   - **Subvarieties of Abelian Varieties (`EffectiveFaltings`, `EffectiveFaltingsCosets`):** By Ueno's structure theorem and `LogCotangent` descent, subvarieties off positive-dimensional cosets are of general type.
   - **Linear Forms (`EffectiveSubspace` $\to$ `EffectiveRidout` $\to$ `EffectiveRoth`):** $V = \mathbb{P}^{r-1}$ with hyperplanes in general position reduces Vojta's conjecture to Schmidt's Subspace Theorem.

2. **From *abc* & Curves to Szpiro, Class Groups, Mordell & Serre Uniformity:**
   - **Frey–Szpiro–Ogg–Tate:** Applying *abc* to $c_4^3 - c_6^2 = 1728\Delta$ ($x = j(E)/1728$) yields Szpiro's conjecture, $j$-height, Faltings height, and Tamagawa bounds (now **formally proved over all number fields** in `Reductions/Curves/AbcToSzpiro.lean`!).
   - **Belyi–Elkies:** Belyi maps $C \to \mathbb{P}^1$ transfer *abc* bounds to `EffectiveMordellSharp` and `EffectiveMordell`.
   - **Ellenberg–Venkatesh / Malle & Modular Curves $X_{\mathrm{ns}}^+(p)$:** Effective *abc* / Shafarevich / Mordell on modular curves yield `ClassGroupsAndFields` and `SerreUniformityQuestion`.

3. **From Subspace Theorem to Recurrences, Sum-Product & Polynomial Pairings:**
   - **Skolem–Mahler–Lech & Positivity (`SkolemProblem`, `SkolemPositivity`):** Effective Subspace Theorem bounds non-degenerate zeros of exponential polynomials and separates dominant roots.
   - **Sum-Product (`ErdosSzemeredi`):** Bourgain–Chang / Evertse–Schlickewei $S$-unit bounds yield the $h$-fold Erdős–Szemerédi conjecture over number fields.
   - **Binary Polynomial Pairings (`FueterPolyaConjecture`, `FueterPolyaExplicit`, `PolynomialValues`, `FourTermEquation`):** Injectivity of $(x, y) \mapsto x^n + 3y^n$ on $\mathbb{Q}^2$ is now **formally reduced in Lean** from `EffectiveSubspace.Statement` (`fueterPolyaExplicit_of_effectiveSubspace`), and integer uniqueness (`PairingUnique`, `NotOntoNat`) is **formally reduced in Lean** from `PolynomialValues.Statement`!

4. **Abelian & Shimura Varieties (`ZilberPink*`, `HeightConjecture`, `LangSilvermanConjecture`, `TorsionConjecture`):**
   - **Zilber–Pink:** Baily–Borel projective models (`ZilberPinkHeights`) and Habegger–Pila / Daw–Ren optimal-to-atypical combinatorics (now **formally proved in Lean** in `Reductions/HigherDim/ZilberPink.lean`!) yield `ZilberPinkConjecture`.
   - **Faltings Height, Torsion & Lang–Silverman:** Moduli bounds on $\mathcal{A}_g$ yield the sharp $g/2$-slope `HeightConjecture`, which together with `TorsionConjecture` and Mordell–Weil lattice geometry governs `LangSilvermanConjecture`.

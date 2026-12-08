import Reductions.Curves.Abc
import Reductions.Curves.Mordell
import Reductions.Curves.Szpiro
import Reductions.Curves.AbcToSzpiro

/-!
# Conditional Corollary Reductions for Curves, ABC, Szpiro, and Mordell

This umbrella module re-exports all zero-`sorry`, zero-custom-axiom formal Lean reductions
across the 13 curves/abc/Szpiro/Mordell statement files in `StatementsOnly/`.

## Full `Statement → Statement` Reductions
1. `Reductions.Curves.abcFields_of_abcRelative :
     AbcInequalityRelative.Statement → AbcInequalityFields.Statement`
2. `Reductions.Curves.szpiro_of_szpiroSharp :
     SzpiroConjectureSharp.Statement → SzpiroConjecture.Statement`
3. `Reductions.Curves.mordellPlaneCurves_of_effectiveMordell :
     EffectiveMordell.Statement → MordellPlaneCurves.Statement`
4. `Reductions.Curves.uniformMordellCount_of_uniformMordellCountSharp :
     UniformMordellCountSharp.Statement → UniformMordellCount.Statement`

## Cross-Family Arithmetic-Geometry & Sub-Conjunct Reductions
5. `Reductions.Curves.szpiroSharpOverField_of_abcFields :
     AbcInequalityFields.Statement → SzpiroConjectureSharp.OverField`
   (and `generalisedSzpiroFieldSharp_of_abcFields`, `szpiroFieldSharp_of_generalised`,
    `jInvariantHeightFieldSharp_of_generalised`)
6. `Reductions.Curves.szpiroOverField_of_abcFields :
     AbcInequalityFields.Statement → SzpiroConjecture.OverField`
7. `Reductions.Curves.szpiroSharpOverField_of_abcRelative :
     AbcInequalityRelative.Statement → SzpiroConjectureSharp.OverField`
8. `Reductions.Curves.szpiroOverField_of_abcRelative :
     AbcInequalityRelative.Statement → SzpiroConjecture.OverField`
9. `Reductions.Curves.szpiroConstantComputable :
     SzpiroConjecture.ConstantComputable` (unconditional)
10. `Reductions.Curves.abcRationals_explicit_of_abcFields` and
    `Reductions.Curves.abcRationals_explicit_of_abcRelative`
    (rational ABC for every `ε = 1 / (n + 1)` with explicit constant `tower 3 (2 ^ 16 * (n + 2) + 1)`)
11. `Reductions.Curves.effectiveMordellPlane_of_mordellPlaneCurves :
     MordellPlaneCurves.Statement → EffectiveMordell.Arithmetic.CurveHeights.Plane`
12. `Reductions.Curves.effectiveMordellJoint_of_effectiveMordell :
     EffectiveMordell.Statement → EffectiveMordell.JointStatement`
13. `Reductions.Curves.mordellPlaneCurves_largeDegree_of_effectiveMordellSharp`
    (`EffectiveMordellSharp.Statement` implies the `MordellPlaneCurves` bound for `2 ^ 420 ≤ finrank ℚ K`)
-/

import Reductions.Diophantine.RothRidout
import Reductions.Diophantine.Skolem
import Reductions.Diophantine.FueterPolya
import Reductions.Diophantine.SubspaceToFueterPolya

/-!
# Diophantine, Recurrence, Sum-Product, and Pairing Conditional Reductions

Top-level aggregator for Track 3 Diophantine reductions covering the 10 target statements:
`EffectiveRoth`, `EffectiveRidout`, `EffectiveSubspace`, `SkolemProblem`, `SkolemPositivity`,
`ErdosSzemeredi`, `FueterPolyaConjecture`, `FueterPolyaExplicit`, `PolynomialValues`, and
`FourTermEquation`.

## Submodules

- `Reductions.Diophantine.RothRidout`:
  - `rothExplicitThreshold_le_ridoutExplicit` (formal threshold obstruction `EffectiveRidout ↛ EffectiveRoth`)
  - `effectiveRidout_empty_of_effectiveRoth` (`EffectiveRoth.Statement →` `S = ∅` case of `EffectiveRidout`)
  - `effectiveRoth_at_ridoutExplicit_of_effectiveRidout` (`EffectiveRidout.Statement →` Roth bound at `ridoutExplicit`)
  - `erdosSzemeredi_manyTerms_two_of_threeSets` (`ErdosSzemeredi.ThreeSets →` `h = 2` case of `ManyTerms`)
- `Reductions.Diophantine.Skolem`:
  - Cross-file `SkolemProblem.Statement → SkolemPositivity...positivitySimple` and `ultimatePositivitySimple`
  - Cross-file `SkolemPositivity.Statement → SkolemProblem...positivityDecision`
  - Unconditional `skolemProblem_computable_skolemExplicit` (`Computable₂ skolemExplicit`)
  - Internal collapsing of all 7 conjuncts of `SkolemProblem.Statement` to 3 core bounds, plus 3 internal
    `SkolemPositivity` reductions (`tame → stableOrOscillating`, `tame → orderFive`, `simpleDominant → simple`)
- `Reductions.Diophantine.FueterPolya`:
  - `fueterPolyaConjecture_ratInjective_of_fueterPolyaExplicit` (`FueterPolyaExplicit.Statement → RatInjective (24 + 2 * termsConst)`)
  - `fueterPolyaConjecture_notOntoNat_of_polynomialValues` (`PolynomialValues.Statement → NotOntoNat`)
  - `fueterPolyaConjecture_pairingUnique_of_polynomialValues` (`PolynomialValues.Statement → PairingUnique`, full
    quadratic pairing classification from scratch)
  - `fueterPolyaConjecture_ratInjective_exists_of_fourTermEquation` (`FourTermEquation.Statement → ∃ N₀, RatInjective N₀`)
- `Reductions.Diophantine.SubspaceToFueterPolya`:
  - `fueterPolyaExplicit_of_effectiveSubspace` (**full `EffectiveSubspace.Statement → FueterPolyaExplicit.Statement`**)
  - `fueterPolyaConjecture_ratInjective_of_effectiveSubspace` (transitive `EffectiveSubspace.Statement → RatInjective (24 + 2 * termsConst)`)
-/

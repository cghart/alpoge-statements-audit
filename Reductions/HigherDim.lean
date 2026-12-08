import Reductions.HigherDim.Faltings
import Reductions.HigherDim.ZilberPink
import Reductions.HigherDim.ZilberPinkWellDefined
import Reductions.HigherDim.Vojta
import Reductions.HigherDim.BombieriLang
import Reductions.HigherDim.BombieriLangGeneral

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Track 3: Higher-Dimensional, Abelian Variety, and Shimura Conditional Reductions

Umbrella module importing and re-exporting all zero-`sorry`, zero-custom-axiom formal
reductions across the 13 higher-dimensional, abelian variety, and Shimura statements:

- `Reductions.HigherDim.Faltings`:
  - Full `EffectiveFaltingsCosets.Statement → EffectiveFaltings.Statement`
  - `EffectiveFaltingsCosets.ExplicitWith V → EffectiveFaltings.Statement`
  - Component reductions (`offCosetsWith_of_cosets`, `additionLawsExist_of_cosets`,
    `offCosets_ackermann_of_cutOutInWeight`)
- `Reductions.HigherDim.BombieriLang` & `Reductions.HigherDim.BombieriLangGeneral`:
  - Cross-file `BombieriLangHeights.Statement → BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver (fun g => ack 19 (g + 6))`
  - Cross-file `BombieriLangHeights.Statement → BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`
  - Cross-file `BombieriLangHeights.Statement → BombieriLangConjecture.Arithmetic.Hyperbolic.HyperbolicFinite`
  - Cross-file `BombieriLangHypersurface.Statement → BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`
  - Cross-file `BombieriLangHypersurface.WithForms → BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang`
  - Cross-file `GeneralOver G → BombieriLang`, `OneHypersurface G → BombieriLang`, `OneHypersurfaceOver G → BombieriLang`
  - Internal `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G → BombieriLang`
  - Unconditional `BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist`
  - Northcott's theorem for `Projectivization` over number fields (`finite_projectivization_logHeight_le`)
- `Reductions.HigherDim.ZilberPink`:
  - Cross-file `ZilberPinkHeights.Statement → PureShimura.OptFinite`
  - Formal Habegger–Pila / Daw–Ren combinatorial reduction (`WellDefined + OptFinite → AtypFinite`)
  - Cross-file `ZilberPinkHeights.Statement → (PureShimura.WellDefined) → PureShimura.ZilberPink`
  - Effective-bound to finiteness reductions for both `PureShimura` and `MixedShimura`
- `Reductions.HigherDim.ZilberPinkWellDefined`:
  - Unconditional frame existence on `PureShimura.hermitianDomain` and `MixedShimura.hermitianDomain`
  - Full discharge of Conjunct 1 (`OrbitSubvariety`) and Conjunct 4 (`LeastSpecialContainer`) of `PureShimura.WellDefined` from `ZilberPinkHeights.Statement`
  - Sharpened pure Shimura reduction (`ZilberPinkHeights.Statement` + ONLY Conjuncts 2 & 3 ⇒ `PureShimura.ZilberPink`)
  - Unconditional discharge of Conjunct 2 (`hull (OrbitEquivalent D Γ) W = W`) of `MixedShimura.ZilberPink` and sharpened 4-conjunct reduction
  - Cross-file `ZilberPinkHeights.Statement` bridges to `MixedShimura` (`Special` integer equations and `Optimal` finiteness/Ackermann bounds)
- `Reductions.HigherDim.Vojta`:
  - `VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit → VojtaConjecture.Statement`
  - `VojtaExplicitWith G T → VojtaBothDegrees`
-/

namespace Reductions.HigherDim

export Faltings (
  offCosetsWith_of_cosets
  additionLawsExist_of_cosets
  offCosets_ackermann_of_cutOutInWeight
  effectiveFaltings_of_explicitWith
  effectiveFaltings_of_effectiveFaltingsCosets
)

export BombieriLang (
  bombieriLang_of_bombieriLangHypersurface
  finite_projectivization_logHeight_le
  hyperbolicFinite_of_bombieriLangHeights
  generalOver_of_bombieriLangHeights
  bombieriLang_of_generalOver
  bombieriLang_of_bombieriLangHeights
  bombieriLang_and_hyperbolicFinite_of_bombieriLangHeights
  sizedDataExist
  bombieriLang_of_oneHypersurface
  bombieriLang_of_withForms
  bombieriLang_of_oneHypersurfaceOver
  bombieriLang_of_bombieriLangWith
)

export ZilberPink (
  pureShimura_optFinite_of_zilberPinkHeights
  optimalSubvarieties_atypFinite_of_optFinite
  pureShimura_atypFinite_of_wellDefined_and_optFinite
  pureShimura_zilberPink_of_zilberPinkHeights_and_wellDefined
  pureShimura_optFinite_of_effectiveBound
  mixedShimura_optFinite_of_effectiveBound
  pureShimura_zilberPink_of_effectiveBound_and_wellDefined
  mixedShimura_zilberPink_of_effectiveBound_and_wellDefined
)

export ZilberPinkWellDefined (
  exists_isFrame_of_mem_hermitianDomain
  leastSpecial_of_zilberPinkHeights
  orbit_subvariety_of_zilberPinkHeights
  pureShimura_zilberPink_of_zilberPinkHeights_and_bailyBorel
  mixedShimura_exists_isFrame_of_mem_hermitianDomain
  mixedShimura_hull_eq_self_of_closed
  mixedShimura_special_eq_arithmetic_orbit
  mixedShimura_heights_bridge_of_zilberPinkHeights
  mixedShimura_optFinite_congruence_of_zilberPinkHeights
  mixedShimura_zilberPink_of_effectiveBound_and_four_conjuncts
)

export Vojta (
  vojtaBothDegrees_of_vojtaExplicitWith
  vojtaBothDegrees_of_vojtaExplicit
  vojtaStatement_of_vojtaExplicit
)

end Reductions.HigherDim

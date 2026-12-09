import Lean
import Audit.Basic
import Audit.ShardA
import Audit.ShardB
import Audit.ShardC1
import Audit.ShardC2
import Audit.ShardD
import Audit.ShardE
import Reductions.Basic
import Reductions.Analytic
import Reductions.Analytic.ArtinFrobenius
import Reductions.Analytic.ArtinToDedekind
import Reductions.Analytic.ClassGroupsAndSerre
import Reductions.Analytic.ERHCorollaries
import Reductions.Analytic.EulerProduct
import Reductions.Analytic.PermDet
import Reductions.Curves
import Reductions.Curves.Abc
import Reductions.Curves.AbcToSzpiro
import Reductions.Curves.Mordell
import Reductions.Curves.Szpiro
import Reductions.Curves.TateAlgorithm
import Reductions.Diophantine
import Reductions.Diophantine.FueterPolya
import Reductions.Diophantine.RothRidout
import Reductions.Diophantine.Skolem
import Reductions.Diophantine.SubspaceToFueterPolya
import Reductions.HigherDim
import Reductions.HigherDim.BombieriLang
import Reductions.HigherDim.BombieriLangGeneral
import Reductions.HigherDim.Faltings
import Reductions.HigherDim.Vojta
import Reductions.HigherDim.ZilberPink
import Reductions.HigherDim.ZilberPinkWellDefined
import Research.Rung0AbcSkeleton
import Research.StageBBridges
import Research.AbelianERH

/-!
# Automated Kernel Axiom Verification (`Audit.VerifyAxioms`)

Checks every constant declared in every imported `Audit.*`, `Reductions.*` and (explicitly
rooted) `Research.*` module (regardless of namespace, including private/auxiliary declarations)
using `Lean.collectAxioms`.

Build-failing invariants enforced:
1. Every `.lean` file under `Audit/` and `Reductions/` (other than `Audit/VerifyAxioms.lean`)
   must be imported here so no merged module can silently bypass verification.
2. Every Lean root of the `Research` library (`researchModules`, mirroring `lakefile.toml`;
   `Research/sources/` holds external clones and is deliberately not scanned) must be imported.
3. Zero `sorryAx` and zero custom axioms: every constant in `Audit.*`, `Reductions.*` and
   `Research.*` must depend ONLY on axioms in `{propext, Classical.choice, Quot.sound}`.
4. Prints the exact list of verified modules, declaration counts, and every verified
   theorem/definition/instance with its axiom set.
-/

namespace Audit.VerifyAxioms

open Lean Elab Command

/-- The only axioms permitted in `Audit.*` and `Reductions.*`. -/
def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

/-- The explicit Lean roots of the `Research` library (must match `lakefile.toml`). -/
def researchModules : Array Name :=
  #[`Research.Rung0AbcSkeleton, `Research.StageBBridges, `Research.AbelianERH]

/-- Collect all `.lean` module names under `dir` with root prefix `root`. -/
partial def discoverModules (dir : System.FilePath) (root : Name) : IO (Array Name) := do
  if !(← dir.pathExists) then
    return #[]
  let mut mods : Array Name := #[]
  for entry in (← dir.readDir) do
    let path := entry.path
    if ← path.isDir then
      let sub ← discoverModules path (root.str entry.fileName)
      mods := mods ++ sub
    else if path.extension == some "lean" then
      let stem := path.fileStem.getD ""
      if !stem.isEmpty then
        mods := mods.push (root.str stem)
  return mods

/-- Core verification routine over a list of target `(moduleName, constNames)` pairs. -/
def verifyConstants (env : Environment) (targets : Array (Name × Array Name)) :
    CommandElabM Unit := do
  let mut failures : Array String := #[]
  let mut totalChecked : Nat := 0
  let mut reportLines : Array String := #[]

  for (modName, constNames) in targets do
    let mut modChecked : Nat := 0
    let mut modReport : Array String := #[]
    for declName in constNames do
      -- Collect all axioms transitively used by `declName`
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      totalChecked := totalChecked + 1
      modChecked := modChecked + 1

      let forbidden := axioms.filter (fun ax => !allowedAxioms.contains ax)
      if !forbidden.isEmpty then
        let forbStr := ", ".intercalate (forbidden.toList.map toString)
        failures := failures.push s!"[{modName}] `{declName}` uses forbidden axiom(s): [{forbStr}]"

      -- Record non-internal declarations for the audit log
      if !declName.isInternal && !declName.isInternalDetail then
        let kind :=
          match env.find? declName with
          | some (.thmInfo _) => "theorem"
          | some (.defnInfo _) => "def"
          | some (.axiomInfo _) => "axiom"
          | some (.opaqueInfo _) => "opaque"
          | some (.inductInfo _) => "inductive"
          | some (.ctorInfo _) => "ctor"
          | some (.recInfo _) => "rec"
          | some (.quotInfo _) => "quot"
          | none => "unknown"
        if kind == "theorem" || kind == "def" || kind == "axiom" || kind == "opaque" then
          let axList := axioms.toList.map toString |>.mergeSort (· < ·)
          let axStr := if axList.isEmpty then "[]" else s!"[{", ".intercalate axList}]"
          modReport := modReport.push s!"  - {kind} `{declName}` : {axStr}"

    reportLines := reportLines.push s!"Module `{modName}`: checked {modChecked} constant(s)"
    reportLines := reportLines ++ modReport

  if !failures.isEmpty then
    let msg := "AXIOM VERIFICATION FAILED:\n" ++ "\n".intercalate failures.toList
    throwError msg

  let header :=
    s!"[VerifyAxioms] OK: verified {totalChecked} constant(s) across {targets.size} module(s). " ++
    s!"All axioms within {allowedAxioms.toList}."
  let body := "\n".intercalate (header :: reportLines.toList)
  logInfo body

/-- Verify all imported `Audit.*` and `Reductions.*` modules and check coverage against disk. -/
elab "#verify_audit_and_reductions" : command => do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData

  -- 1. Check that every `.lean` file in `Audit/` and `Reductions/` (except `Audit.VerifyAxioms`)
  --    is actually imported in this verification module.
  let diskAudit ← discoverModules (System.FilePath.mk "Audit") `Audit
  let diskRed ← discoverModules (System.FilePath.mk "Reductions") `Reductions
  let expected := (diskAudit ++ diskRed).filter (· != `Audit.VerifyAxioms) ++ researchModules
  let mut missing : Array Name := #[]
  for m in expected do
    if !modNames.contains m then
      missing := missing.push m
  if !missing.isEmpty then
    let missingStr := ", ".intercalate (missing.toList.map toString)
    throwError s!"[VerifyAxioms] Missing imports for on-disk modules: {missingStr}. Add `import <mod>` to `Audit/VerifyAxioms.lean`."

  -- 2. Gather all imported `Audit.*` and `Reductions.*` modules and their constants.
  let mut targets : Array (Name × Array Name) := #[]
  for idx in [:modNames.size] do
    let modName := modNames[idx]!
    let root := modName.getRoot
    if root == `Audit || root == `Reductions || root == `Research then
      let data := modData[idx]!
      targets := targets.push (modName, data.constNames)

  verifyConstants env targets

#verify_audit_and_reductions

end Audit.VerifyAxioms

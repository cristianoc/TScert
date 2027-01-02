import Verification.Model.Denotational.Reach.EntryConfined
import Verification.Verifier.Facts.ConfinementFraming
import Verification.Verifier.Facts.TolerantFrameBridge
import Verification.Verifier.Facts.StepRelationComposer
import Verification.Model.Denotational.Footprints.LinearSpec
import Verification.Model.Denotational.Safety.SafeGraph
import Verification.Model.Operational.ControlFlowMachine
import Verification.Verifier.Programs.ArgumentPathTracking
import Verification.Verifier.Programs.ArgumentRegionCertificates
import Verification.Verifier.Programs.ArgumentRegionFresh
import Verification.Verifier.Programs.ArgumentRegionGraph
import Verification.Verifier.Programs.BranchRefinement
import Verification.Model.Denotational.Types.CallableObjects
import Verification.Source.CellClaims
import Verification.Verifier.Programs.CertificateProducer
import Verification.Verifier.Programs.CodeConditions
import Verification.Verifier.Programs.ComputedKey
import Verification.Verifier.Programs.ControlFlow
import Verification.Verifier.Programs.DebugText
import Verification.Source.DirectObligation
import Verification.Verifier.Programs.DirectProof
import Verification.Verifier.Programs.EffectSpecCheck
import Verification.Verifier.Programs.EffectSpecCheck.Checker
import Verification.Verifier.Programs.EffectSpecCheck.Defs
import Verification.Verifier.Programs.EffectSpecCheck.PlainFresh
import Verification.Verifier.Programs.EffectSpecCheck.Preservation
import Verification.Verifier.Programs.EffectSpecCheck.Propose
import Verification.Verifier.Programs.EffectSpecCheck.SoundnessNode
import Verification.Verifier.Programs.EffectSpecCheck.SoundnessStep
import Verification.Source.ExpressionClaims
import Verification.Verifier.Programs.ExpressionEffects
import Verification.Verifier.Programs.FrameChecks
import Verification.Verifier.Programs.GraphCode
import Verification.Verifier.Programs.HeapExpressionRules
import Verification.Verifier.Programs.HeapExpressionRules.Defs
import Verification.Verifier.Programs.HeapExpressionRules.WriteChanges
import Verification.Verifier.Programs.HeapExpressionRules.SpineApartness
import Verification.Verifier.Programs.HeapExpressionRules.WeakUpdate
import Verification.Verifier.Programs.HeapExpressionRules.StableLinks
import Verification.Verifier.Programs.IndexWrites
import Verification.Verifier.Programs.JsonTraversal
import Verification.Verifier.Programs.LocalConfinement
import Verification.Verifier.Programs.LocalConfinement.Defs
import Verification.Verifier.Programs.LocalConfinement.NoConfined
import Verification.Verifier.Programs.LocalConfinement.Propose
import Verification.Verifier.Programs.LocalConfinement.Soundness
import Verification.Source.ModuleConfinement
import Verification.Verifier.Programs.ObjectMerge
import Verification.Verifier.Programs.OperatorTyping
import Verification.Verifier.Programs.Parametricity
import Verification.Verifier.Programs.PointClaims
import Verification.Verifier.Programs.PolyCalls
import Verification.Verifier.Programs.PolyCalls.Checkers
import Verification.Verifier.Programs.PolyCalls.Defs
import Verification.Verifier.Programs.PolyCalls.EntryCheckers
import Verification.Verifier.Programs.PolyCalls.GoalCheckers
import Verification.Verifier.Programs.PolyCalls.Propose
import Verification.Verifier.Programs.ProgramCertificates
import Verification.Verifier.Programs.ProgramTyping
import Verification.Verifier.Programs.PromiseCalls
import Verification.Model.Denotational.Safety.RestCalls
import Verification.Verifier.Programs.ScopedCallbacks
import Verification.Verifier.Programs.SinglePass
import Verification.Verifier.Programs.SinglePass.GraphSafety
import Verification.Verifier.Programs.SinglePassClose
import Verification.Verifier.Programs.SinglePassDiagnosis
import Verification.Verifier.Programs.SinglePassStats
import Verification.Verifier.Programs.TolerantFramesComposeEdges
import Verification.Verifier.Programs.TolerantFramesComposeRunSound
import Verification.Verifier.Programs.TolerantFramesComposeShape
import Verification.Verifier.Programs.TolerantFramesComposeYields
import Verification.Verifier.Programs.TolerantFramesConfined
import Verification.Verifier.Programs.TolerantFramesDelta
import Verification.Verifier.Programs.TolerantFramesDriverChecks
import Verification.Verifier.Programs.TolerantFramesDriverEntry
import Verification.Verifier.Programs.TolerantFramesDriverExitGrowth
import Verification.Verifier.Programs.TolerantFramesDriverExitTrace
import Verification.Verifier.Programs.TolerantFramesDriverExits
import Verification.Verifier.Programs.TolerantFramesDriverHeads
import Verification.Verifier.Programs.TolerantFramesDriverHeadsFuel
import Verification.Verifier.Programs.TolerantFramesDriverNames
import Verification.Verifier.Programs.TolerantFramesDriverReached
import Verification.Verifier.Programs.TolerantFramesDriverRecords
import Verification.Verifier.Programs.TolerantFramesDriverSettle
import Verification.Verifier.Programs.TolerantFramesDriverSettleEntry
import Verification.Verifier.Programs.TolerantFramesDriverSetup
import Verification.Verifier.Programs.TolerantFramesDriverSummaries
import Verification.Verifier.Programs.TolerantFramesDriverVisit
import Verification.Verifier.Programs.TolerantFramesDriverVisitRest
import Verification.Verifier.Programs.TolerantFramesDriverWalk
import Verification.Verifier.Programs.TolerantFramesEdge
import Verification.Verifier.Programs.TolerantFramesEntry
import Verification.Verifier.Programs.TolerantFramesExitAux
import Verification.Verifier.Programs.TolerantFramesExitChecks
import Verification.Verifier.Programs.TolerantFramesExitDelivers
import Verification.Verifier.Programs.TolerantFramesExitExecution
import Verification.Verifier.Programs.TolerantFramesExitFresh
import Verification.Verifier.Programs.TolerantFramesExitHeadChecks
import Verification.Verifier.Programs.TolerantFramesExitHeadExtraction
import Verification.Verifier.Programs.TolerantFramesExitNonHeadExtraction
import Verification.Verifier.Programs.TolerantFramesExitRecords
import Verification.Verifier.Programs.TolerantFramesExitStart
import Verification.Verifier.Programs.TolerantFramesExitStructural
import Verification.Verifier.Programs.TolerantFramesExitTypeChecks
import Verification.Verifier.Programs.TolerantFramesExitTyped
import Verification.Verifier.Programs.TolerantFramesExitTypes
import Verification.Verifier.Programs.TolerantFramesExitVacuity
import Verification.Verifier.Programs.TolerantFramesExitWidths
import Verification.Verifier.Programs.TolerantFramesExitYieldCache
import Verification.Verifier.Programs.TolerantFramesExitsYield
import Verification.Verifier.Programs.TolerantFramesFootprint
import Verification.Verifier.Programs.TolerantFramesGuarantee
import Verification.Verifier.Programs.TolerantFramesGuaranteeRuns
import Verification.Verifier.Programs.TolerantFramesGuaranteeTarget
import Verification.Verifier.Programs.TolerantFramesGuaranteeWalk
import Verification.Verifier.Programs.TolerantFramesInvocation
import Verification.Verifier.Programs.TolerantFramesMapNames
import Verification.Verifier.Programs.TolerantFramesMaterialize
import Verification.Verifier.Programs.TolerantFramesMerge
import Verification.Verifier.Programs.TolerantFramesMergeBelow
import Verification.Verifier.Programs.TolerantFramesMergeChecked
import Verification.Verifier.Programs.TolerantFramesMergeEntailed
import Verification.Verifier.Programs.TolerantFramesMergeExits
import Verification.Verifier.Programs.TolerantFramesMergeGraph
import Verification.Verifier.Programs.TolerantFramesMergeGuarded
import Verification.Verifier.Programs.TolerantFramesMergeHead
import Verification.Verifier.Programs.TolerantFramesMergeHolds
import Verification.Verifier.Programs.TolerantFramesMergeJoin
import Verification.Verifier.Programs.TolerantFramesPoly
import Verification.Verifier.Programs.TolerantFramesPoly.CallInstBounds
import Verification.Verifier.Programs.TolerantFramesPoly.CallInstCallbacks
import Verification.Verifier.Programs.TolerantFramesPoly.CallInstCtx
import Verification.Verifier.Programs.TolerantFramesPoly.CallInstEmbed
import Verification.Verifier.Programs.TolerantFramesPoly.CallInstHelpers
import Verification.Verifier.Programs.TolerantFramesPoly.CallInstSound
import Verification.Verifier.Programs.TolerantFramesPoly.Helpers
import Verification.Verifier.Programs.TolerantFramesPoly.SelfPolySteps
import Verification.Verifier.Programs.TolerantFramesPoly.WalkSound
import Verification.Verifier.Programs.TolerantFramesMergeMeet
import Verification.Verifier.Programs.TolerantFramesMergeMirror
import Verification.Verifier.Programs.TolerantFramesMergeNames
import Verification.Verifier.Programs.TolerantFramesMergeNear
import Verification.Verifier.Programs.TolerantFramesMergeNearRounds
import Verification.Verifier.Programs.TolerantFramesMergeWritten
import Verification.Verifier.Programs.TolerantFramesNamed
import Verification.Verifier.Programs.TolerantFramesNodeAsserted
import Verification.Verifier.Programs.TolerantFramesNodeAsserts
import Verification.Verifier.Programs.TolerantFramesNodeBound
import Verification.Verifier.Programs.TolerantFramesNodeCallFresh
import Verification.Verifier.Programs.TolerantFramesNodeEdges
import Verification.Verifier.Programs.TolerantFramesNodeExitTrace
import Verification.Verifier.Programs.TolerantFramesNodeGoals
import Verification.Verifier.Programs.TolerantFramesNodeJoined
import Verification.Verifier.Programs.TolerantFramesNodeLabels
import Verification.Verifier.Programs.TolerantFramesNodePromise
import Verification.Verifier.Programs.TolerantFramesNodeRefined
import Verification.Verifier.Programs.TolerantFramesNodeReturns
import Verification.Verifier.Programs.TolerantFramesNodeSound
import Verification.Verifier.Programs.TolerantFramesNodeWalk
import Verification.Verifier.Programs.TolerantFramesNodeYieldChecks
import Verification.Verifier.Programs.TolerantFramesNodeYielded
import Verification.Verifier.Programs.TolerantFramesNodeYields
import Verification.Verifier.Programs.TolerantFramesRegionalAlignment
import Verification.Verifier.Programs.TolerantFramesRegionalFacts
import Verification.Verifier.Programs.TolerantFramesRegionalHeld
import Verification.Verifier.Programs.TolerantFramesRegionalInputs
import Verification.Verifier.Programs.TolerantFramesRegionalNode
import Verification.Verifier.Programs.TolerantFramesRegionalReadback
import Verification.Verifier.Programs.TolerantFramesRegionalRecorded
import Verification.Verifier.Programs.TolerantFramesRegionalRuns
import Verification.Verifier.Programs.TolerantFramesRegionalTyping
import Verification.Verifier.Programs.TolerantFramesRunSound
import Verification.Verifier.Programs.TolerantFramesSelect
import Verification.Verifier.Programs.TolerantFramesSinglePassSound
import Verification.Verifier.Programs.TolerantFramesSpec
import Verification.Verifier.Programs.TolerantFramesState
import Verification.Verifier.Programs.TolerantFramesStepLink
import Verification.Verifier.Programs.TolerantFramesStepLinkReturns
import Verification.Verifier.Programs.TolerantFramesStepLinkSound
import Verification.Verifier.Programs.TolerantFramesStepSummaries
import Verification.Verifier.Programs.TolerantFramesSteps
import Verification.Verifier.Programs.TolerantFramesStore
import Verification.Verifier.Programs.TolerantFramesStoreOpsBelow
import Verification.Verifier.Programs.TolerantFramesStoreOpsBelowNames
import Verification.Verifier.Programs.TolerantFramesStoreOpsDrop
import Verification.Verifier.Programs.TolerantFramesStoreOpsEdge
import Verification.Verifier.Programs.TolerantFramesStoreOpsNames
import Verification.Verifier.Programs.TolerantFramesVisitSummaries
import Verification.Verifier.Programs.TolerantFramesWalkExtends
import Verification.Verifier.Programs.TolerantFramesWalkJoined
import Verification.Verifier.Programs.TolerantFramesWalkReassign
import Verification.Verifier.Programs.TolerantFramesWalkReassignCall
import Verification.Verifier.Programs.TolerantFramesWalkReassignChecks
import Verification.Verifier.Programs.TolerantFramesWalkReassignNodes
import Verification.Verifier.Programs.TolerantFramesWalkReassignSelect
import Verification.Verifier.Programs.TolerantFramesWalkReassignStep
import Verification.Verifier.Programs.TolerantFramesWalkReassignWalk
import Verification.Verifier.Programs.TolerantFramesWrites
import Verification.Verifier.Programs.TypingBasics
import Verification.Verifier.Programs.VariadicTyping
import Verification.Util.WorkTable
import Verification.Model.Operational.Bindings
import Verification.Model.Operational.Calculus
import Verification.Model.Operational.CallArguments
import Verification.Model.Operational.IndexNumbers
import Verification.Model.Operational.ObjectCoherence
import Verification.Util.PointerEquality
import Verification.Model.Operational.Purity
import Verification.Model.Operational.SafeIntegers
import Verification.Model.Operational.ViewFormats
import Verification.Model.Denotational.Exits.AssertionScopes
import Verification.Model.Denotational.Exits.CallEffects
import Verification.Model.Denotational.Exits.ContractExits
import Verification.Model.Denotational.Exits.EffectSignatures
import Verification.Model.Denotational.Exits.EffectSpec
import Verification.Model.Denotational.Exits.ExitComposition
import Verification.Model.Denotational.Exits.ExitConjunction
import Verification.Model.Denotational.Exits.ExitPosts
import Verification.Model.Denotational.Exits.ExitRenaming
import Verification.Model.Denotational.Exits.ExitSchemas
import Verification.Model.Denotational.Exits.ExitScopes
import Verification.Model.Denotational.Exits.ExitSummaries
import Verification.Model.Denotational.Exits.ExitWorlds
import Verification.Model.Denotational.Exits.FootprintJoin
import Verification.Model.Denotational.Exits.ForgetActuals
import Verification.Model.Denotational.Exits.FormulaScopes
import Verification.Model.Denotational.Exits.TwoStateFormulas
import Verification.Util.CanonicalLists
import Verification.Verifier.Facts.HeapAtoms
import Verification.Verifier.Facts.HeapFacts
import Verification.Verifier.Facts.HeapKnowledge
import Verification.Verifier.Facts.HeapLinks
import Verification.Verifier.Facts.HeapSeparation
import Verification.Verifier.Facts.KnowledgeExpand
import Verification.Verifier.Facts.KnowledgeNormal
import Verification.Verifier.Facts.LinkClasses
import Verification.Util.Partitions
import Verification.Verifier.Facts.SeparationNormal
import Verification.Verifier.Facts.ValueSets
import Verification.Verifier.Facts.ArithmeticRules
import Verification.Model.Denotational.Footprints.ClosedFootprints
import Verification.Model.Denotational.Footprints.ElementWrites
import Verification.Model.Denotational.Footprints.FootprintProvenance
import Verification.Model.Denotational.Footprints.FootprintRebase
import Verification.Model.Denotational.Footprints.Footprints
import Verification.Model.Denotational.Footprints.IndexFacts
import Verification.Verifier.Facts.Linear
import Verification.Model.Denotational.Footprints.RegionBounds
import Verification.Model.Denotational.Footprints.SpineRegions
import Verification.Model.Denotational.Footprints.StepRelations
import Verification.Model.Denotational.Footprints.StringPostconditions
import Verification.Model.Denotational.Footprints.Support
import Verification.Model.Denotational.Framing.AdmissibleCells
import Verification.Model.Denotational.Framing.ApartSupport
import Verification.Model.Denotational.Framing.ArgumentSpineRegions
import Verification.Model.Denotational.Framing.FootprintNatives
import Verification.Verifier.Facts.FootprintStability
import Verification.Model.Denotational.Framing.IndexedStates
import Verification.Model.Denotational.Framing.KindsCalls
import Verification.Model.Denotational.Framing.KindsEffects
import Verification.Model.Denotational.Framing.KindsNatives
import Verification.Verifier.Facts.SeparationEvidence
import Verification.Verifier.Facts.Survival
import Verification.Verifier.Facts.SurvivalSeparation
import Verification.Model.Denotational.Reach.Confinement
import Verification.Model.Denotational.Reach.ModuleOwnership
import Verification.Model.Denotational.Reach.Runs
import Verification.Model.Denotational.Reach.Scoped
import Verification.Model.Denotational.Reach.Steps
import Verification.Model.Denotational.Reach.Values
import Verification.Model.Denotational.Safety.AllocationWorlds
import Verification.Model.Denotational.Safety.ArgumentContracts
import Verification.Model.Denotational.Safety.ComponentTags
import Verification.Model.Denotational.Safety.ExceptionalPosts
import Verification.Model.Denotational.Safety.HeapObservations
import Verification.Model.Denotational.Safety.OperationResults
import Verification.Model.Denotational.Safety.OperationWorlds
import Verification.Model.Denotational.Safety.Rules
import Verification.Model.Denotational.Safety.SafeRet
import Verification.Model.Denotational.Safety.SafeUnder
import Verification.Model.Denotational.Safety.Safety
import Verification.Model.Denotational.Safety.Tower
import Verification.Model.Denotational.Worlds.Heaps
import Verification.Model.Denotational.Worlds.Kinds
import Verification.Model.Denotational.Worlds.KindsAllocation
import Verification.Model.Denotational.Worlds.KindsCapabilities
import Verification.Model.Denotational.Worlds.KindsWrites
import Verification.Model.Denotational.Worlds.StorageRoles
import Verification.Model.Denotational.Worlds.ViewConversion
import Verification.Model.Denotational.Worlds.ViewSpines
import Verification.Model.Denotational.Worlds.Worlds
import Verification.Source.BindingPlan
import Verification.Source.Claims.CallbackPost
import Verification.Source.Claims.Diagnostics
import Verification.Source.Claims.Elaboration
import Verification.Source.Claims.FragmentFront
import Verification.Source.Claims.GraphAssertions
import Verification.Source.Claims.HeadDiagnosis
import Verification.Source.Claims.HeadInference
import Verification.Source.Claims.Imports
import Verification.Source.Claims.InterfaceRows
import Verification.Source.Claims.LoweredModules
import Verification.Source.Claims.MemberRun
import Verification.Source.Claims.MemberSettle
import Verification.Source.Claims.ModuleInterfaces
import Verification.Source.Claims.PassMemberPrepared
import Verification.Source.Claims.PassProposals
import Verification.Source.Claims.PassUnit
import Verification.Source.Claims.PassUnitCodes
import Verification.Source.Claims.PassUnitCross
import Verification.Source.Claims.PassUnitFile
import Verification.Source.Claims.PassUnitHeadline
import Verification.Source.Claims.PassUnitInferred
import Verification.Source.Claims.PassUnitInit
import Verification.Source.Claims.PassUnitInterfaces
import Verification.Source.Claims.PassUnitLink
import Verification.Source.Claims.PassUnitMember
import Verification.Source.Claims.PassUnitMemberRun
import Verification.Source.Claims.PassUnitModules
import Verification.Source.Claims.PassUnitObligations
import Verification.Source.Claims.PassUnitPlans
import Verification.Source.Claims.PassUnitRealize
import Verification.Source.Claims.PassUnitRun
import Verification.Source.Claims.PassUnitSafe
import Verification.Source.Claims.PassUnitSignatures
import Verification.Source.Claims.PassUnitVerdict
import Verification.Source.Claims.PassUnitWrapper
import Verification.Source.Claims.Plans
import Verification.Source.Claims.Preparation
import Verification.Source.Claims.RefusalReport
import Verification.Source.Claims.RegionInference
import Verification.Source.Claims.Schemes
import Verification.Source.Claims.Sites
import Verification.Source.Claims.TypeComparison
import Verification.Source.Claims.Wire
import Verification.Source.EffectCodec
import Verification.Source.EffectJson
import Verification.Source.Equations.Annotations
import Verification.Source.Equations.ClaimWire
import Verification.Source.Equations.Core
import Verification.Source.Equations.Declarations
import Verification.Source.Equations.Finishing
import Verification.Source.Equations.Instances
import Verification.Source.Equations.Interning
import Verification.Source.Equations.Lowering
import Verification.Source.Equations.Source
import Verification.Source.Equations.State
import Verification.Source.Equations.Store
import Verification.Source.Equations.Trees
import Verification.Source.ExecutionRoots
import Verification.Source.ExpressionPlan
import Verification.Source.FlowGraph
import Verification.Source.FlowJson
import Verification.Source.Fragment
import Verification.Source.FragmentTypes
import Verification.Source.GroupProjection
import Verification.Verifier.Programs.LabelStore
import Verification.Source.Lowering
import Verification.Source.Lowering.Atoms
import Verification.Source.Lowering.Bindings
import Verification.Source.Lowering.Callbacks
import Verification.Source.Lowering.ClosureSetup
import Verification.Source.Lowering.Closures
import Verification.Source.Lowering.Compact
import Verification.Source.Lowering.Control
import Verification.Source.Lowering.EffectResolve
import Verification.Source.Lowering.Execution
import Verification.Source.Lowering.Expression
import Verification.Source.Lowering.Flow
import Verification.Source.Lowering.Observations
import Verification.Source.Lowering.Operands
import Verification.Source.Lowering.Plans
import Verification.Source.Lowering.State
import Verification.Source.Lowering.Types
import Verification.Source.ReplayCodec
import Verification.Source.ReplayEffectCodec
import Verification.Source.ReplayText
import Verification.Source.RequestCli
import Verification.Source.RequestJson
import Verification.Source.ResolutionCapabilities
import Verification.Source.ResolutionWire
import Verification.Source.RuleExport
import Verification.Source.RuleExportMeta
import Verification.Source.SliceWire
import Verification.Source.SourceClaims
import Verification.Source.SourceFacts
import Verification.Source.SourceRequests
import Verification.Source.SourceResolution
import Verification.Source.SourceTypes
import Verification.Source.Synthesis
import Verification.Source.Synthesis.ExitProposals
import Verification.Source.UnitCheck
import Verification.Source.WorkerWire
import Verification.Tests.BaseWorldControls
import Verification.Tests.ConfinementControls
import Verification.Tests.EffectCodecControls
import Verification.Tests.ExecutionModelTests
import Verification.Tests.FootprintControls
import Verification.Tests.LinkControls
import Verification.Tests.SelectionControls
import Verification.Tests.SeparationControls
import Verification.Tests.StableKeyControls
import Verification.Tests.StringControls
import Verification.Tests.WireTextControls
import Verification.Model.Denotational.Types.CallableConjunctions
import Verification.Source.CellUnion
import Verification.Source.Claim
import Verification.Verifier.Subtyping.ClauseSelection
import Verification.Source.Decode
import Verification.Verifier.Subtyping.EquationCertificates
import Verification.Verifier.Subtyping.EquationCongruence
import Verification.Verifier.Subtyping.EquationDomains
import Verification.Verifier.Subtyping.EquationFamilies
import Verification.Model.Denotational.Types.EquationGraphs
import Verification.Source.EquationJson
import Verification.Verifier.Subtyping.EquationMeets
import Verification.Verifier.Subtyping.EquationSubstitution
import Verification.Verifier.Subtyping.EquationSupport
import Verification.Source.EquationValidator
import Verification.Model.Denotational.Types.GraphRows
import Verification.Util.ListEquality
import Verification.Model.Denotational.Types.MethodMembers
import Verification.Verifier.Subtyping.NativePromiseSeparation
import Verification.Verifier.Subtyping.PairFamilies
import Verification.Verifier.Subtyping.PositiveCertificates
import Verification.Model.Denotational.Types.PositiveGraphs
import Verification.Model.Denotational.Types.PositiveNormalization
import Verification.Verifier.Subtyping.PositiveRules
import Verification.Model.Denotational.Types.ProtoFree
import Verification.Verifier.Subtyping.QualifiedGraphs
import Verification.Verifier.Subtyping.QualifiedTemplateEmbedding
import Verification.Model.Denotational.Types.ReferenceConjunctions
import Verification.Model.Denotational.Types.ResolutionDescriptors
import Verification.Verifier.Subtyping.SchemeInstances
import Verification.Verifier.Subtyping.SelectionPreservation
import Verification.Verifier.Subtyping.StoreMaps
import Verification.Verifier.Subtyping.StoreMapsBuiltins
import Verification.Verifier.Subtyping.StoreMapsCheck
import Verification.Model.Denotational.Worlds.SemanticTypes
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
The library rests on Lean's standard axioms alone. The build fails when a safe
declaration of any module of `Verification` depends on an axiom other than
`propext`, `Classical.choice` and `Quot.sound` (`sorryAx`, or one the project
declares). This module imports every other module of `Verification`, which
`tests/axiom-check-imports.mts` checks.

These declarations include the acceptance theorem
`SourceClaimJson.PassUnit.unitAccepted_sound` and every theorem it rests on,
and each `@[csimp]` lemma, whose right-hand side the compiled verifier runs in
place of the definition the proofs reason about. An unsafe declaration (the
runtime implementation an `@[implemented_by]` attribute names) is outside the
check: safe code cannot refer to it, so no proof rests on it. Because this file
is not a `module`, all transitive private proof bodies are loaded into the
kernel environment; a single shared traversal visits each reachable constant
once instead of re-walking the dependency graph per declaration.
-/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let kenv := env.checked.get
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let library := `Verification
  let imported := env.header.moduleNames
  -- Verify the headline acceptance theorem directly through Lean's `collectAxioms`.
  for axiom_ in ← liftCoreM <| collectAxioms ``Verification.SourceClaimJson.PassUnit.unitAccepted_sound do
    unless standard.contains axiom_ do
      throwError "Verification.SourceClaimJson.PassUnit.unitAccepted_sound depends on the axiom {axiom_}"
  -- Every safe declaration of the library rests on the standard axioms alone.
  let mut checked := 0
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[]
  for module in imported, data in env.header.moduleData do
    unless library.isPrefixOf module do continue
    for info in data.constants do
      if info.isUnsafe then continue
      let decl := info.name
      checked := checked + 1
      unless visited.contains decl do
        stack := stack.push decl
        while !stack.isEmpty do
          let c := stack.back!
          stack := stack.pop
          if visited.contains c then continue
          visited := visited.insert c
          match kenv.find? c with
          | some (.axiomInfo v) =>
            unless standard.contains c do
              throwError "{decl} depends on the axiom {c}"
            for u in v.type.getUsedConstants do
              if !visited.contains u then stack := stack.push u
          | some (.defnInfo v) =>
            for u in v.type.getUsedConstants do
              if !visited.contains u then stack := stack.push u
            for u in v.value.getUsedConstants do
              if !visited.contains u then stack := stack.push u
          | some (.thmInfo v) =>
            for u in v.type.getUsedConstants do
              if !visited.contains u then stack := stack.push u
            for u in v.value.getUsedConstants do
              if !visited.contains u then stack := stack.push u
          | some (.opaqueInfo v) =>
            for u in v.type.getUsedConstants do
              if !visited.contains u then stack := stack.push u
            for u in v.value.getUsedConstants do
              if !visited.contains u then stack := stack.push u
          | some (.quotInfo _) => pure ()
          | some (.ctorInfo v) =>
            for u in v.type.getUsedConstants do
              if !visited.contains u then stack := stack.push u
          | some (.recInfo v) =>
            for u in v.type.getUsedConstants do
              if !visited.contains u then stack := stack.push u
          | some (.inductInfo v) =>
            for u in v.type.getUsedConstants do
              if !visited.contains u then stack := stack.push u
            for u in v.ctors do
              if !visited.contains u then stack := stack.push u
          | none =>
            throwError "{decl} depends on missing kernel constant {c}"
  if checked == 0 then throwError "no declaration of the library found"

-- Exporting plans requires the exact expression plans executed by each source action.
module

public import Verification.Source.FlowGraph
public import Verification.Source.ExpressionPlan

@[expose] public section

/-! Expression plans owned by a source execution point, matching the exact
    `SourceExecution.build` / `SourceExecution.buildCondition` calls that
    `Lowering/Flow.lean` executes. Destructuring actions run `bindingAction`
    (exported as `bindingPlan`) and expression-bodied closure defaults run
    `bindingPrologue` (exported as `prologue`), so neither duplicates plans
    into `executions`. -/
namespace Verification.SourceExecution
open Fragment SourceFlow ProgramTyping

/-- The exact root expression plans lowered at an action, matching
    `Lowering/Flow.lean`: `buildCondition` for branches, `build` for every
    other expression-evaluating action, and `[]` when an action runs no
    standalone expression plan (or runs a `bindingPlan`). -/
def actionPlans : Action → List (Span × Plan)
  | .declaration _ _ binding _ => [(binding.init.span, build binding.init)]
  | .statement (.effect _ e) _ | .statement (.throw _ e) _
  | .returnValue (.ret _ e) | .saveReturn (.ret _ e) _ _
  | .iteratorStart (.forOf _ _ _ _ e _) _ _ => [(e.span, build e)]
  | .branch (.ite _ cond _ _) _ _ | .branch (.loop _ cond _ _ _) _ _ =>
      [(cond.span, buildCondition cond)]
  | _ => []

end Verification.SourceExecution

module

public import Verification.Model.Denotational.Safety.Safety

@[expose] public section

namespace Verification.OperationResults

/-- A concrete configuration of the existing calculus and its world. -/
structure Config where
  level : Nat
  world : WorldT level
  heap : Heap
  term : Tm

end Verification.OperationResults

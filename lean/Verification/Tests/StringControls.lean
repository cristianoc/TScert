module

public import Verification.Model.Operational.Calculus
meta import Verification.Model.Operational.Calculus

@[expose] public section

/-! Controls for strings holding half of a surrogate pair (SEMANTICS.md,
"Operational language"), which no source literal writes and no type names:
what indexing, concatenation, equality, conversion and a computed key give,
each as JavaScript gives it. -/
namespace Verification.StringControls

/-- The number of a small natural. -/
def index (n : Nat) : UInt64 := bitsOfNat n

def high : JsString := ⟨[0xD83D]⟩
def low : JsString := ⟨[0xDE00]⟩

-- `"😀"[0]` and `"😀"[1]` are its two halves, and nothing is at 2.
#guard codeUnitAt "😀" (index 0) == .str high
#guard codeUnitAt "😀" (index 1) == .str low
#guard codeUnitAt "😀" (index 2) == .undef
-- `"😀"[0] + "😀"[1] === "😀"`, and the halves the other way are not it.
#guard binop .add (.str high) (.str low) == some (.str "😀")
#guard binop .add (.str low) (.str high) != some (.str "😀")
-- A half is not the replacement character, nor the other half.
#guard tagHolds (.strEq "\uFFFD") (.str high) == false
#guard high != low
-- `Number("\uD83D")` is NaN, equal to no number, and a half is truthy.
#guard primitiveEquals (.str high) (.num (index 0)) == false
#guard tagHolds .truthy (.str high)
-- As keys, the halves, the pair and the replacement character are distinct.
#guard ([high, low, "😀", "\uFFFD"].map (propertyKey ∘ Tm.str)).eraseDups.length == 4

end Verification.StringControls

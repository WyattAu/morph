import Morph.Runtime

namespace Tests.RuntimeABI

open Morph Morph.Runtime

/-!
# The ABI byte encoding, pinned

The general correctness lemmas live with the definitions
(`Runtime.bytesNat_natBytes`, `Runtime.natToInt_intToNat`,
`Runtime.intToNat_natToInt`, `Runtime.bytesInt_intBytes`); these examples
pin the executable encoding at the i64 boundaries and every marshaled
type end to end, so a change to the representation is caught here.
-/

/-! ## The integer byte encoding at the boundaries -/

example : bytesInt (intBytes 0) = 0 := by native_decide

example : bytesInt (intBytes 42) = 42 := by native_decide

example : bytesInt (intBytes (-42)) = -42 := by native_decide

example : bytesInt (intBytes (-9223372036854775808)) =
    -9223372036854775808 := by native_decide

example : bytesInt (intBytes 9223372036854775807) =
    9223372036854775807 := by native_decide

/-! ## The marshaled values, end to end -/

example : ((do let b ← marshal (.int 7) .intType
               unmarshal b .intType) == some (.int 7)) = true := by native_decide

example : ((do let b ← marshal (.int (-7)) .intType
               unmarshal b .intType) == some (.int (-7))) = true := by native_decide

example : ((do let b ← marshal (.bool true) .boolType
               unmarshal b .boolType) == some (.bool true)) = true := by native_decide

example : ((do let b ← marshal (.bool false) .boolType
               unmarshal b .boolType) == some (.bool false)) = true := by native_decide

example : ((do let b ← marshal (.string "hello") .stringType
               unmarshal b .stringType) == some (.string "hello")) = true := by native_decide

example : ((do let b ← marshal (.pointer { block := ⟨3⟩, offset := 5, provenance := none })
                     .pointerType
               unmarshal b .pointerType) ==
    some (.pointer { block := ⟨3⟩, offset := 5, provenance := none })) = true := by
  native_decide

example : ((do let b ← marshal (.unit) .unitType
               unmarshal b .unitType) == some (.unit)) = true := by native_decide

/-! ## The mismatch and NUL cases -/

example : marshal (.int 1) .boolType = none := by native_decide

example : (unmarshal (ByteArray.mk #[97, 98, 0, 99]) .stringType ==
    some (.string "ab")) = true := by native_decide

end Tests.RuntimeABI

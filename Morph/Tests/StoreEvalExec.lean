import Morph.StoreEval
import Morph.Proofs.Memory.Safety

namespace Tests.StoreEvalExec

open Morph Morph.StoreEval Morph.Executable Morph.Syntax Morph.Core

/-!
# The store evaluator, pinned end to end

The store programs the differential corpus will drive: create, store,
load, free, cast, and the refusal cases (a freed block's read, a cast to
an unheld capability, a missing id).

The whole-store record has no `BEq` (the bytes are an `Array`), so the
pins name the value part and the observable readbacks, which is what the
differential compares anyway; the `==`-form matches `Morph.Tests.Driver`.
-/

/-- Creation mints location 0. -/
example : ((evalStore 4 Memory.empty Context.empty
    (.refCreate (.lit (.int 1)) .iso .intType)).map (fun p => p.1) ==
    some (.lit (.loc 0))) = true := by
  native_decide

/-- Storing then loading the byte round-trips. -/
example : (((do
    let (_, m) ← evalStore 4 Memory.empty Context.empty
      (.refCreate (.lit (.int 1)) .iso .intType)
    let (_, m2) ← evalStore 4 m Context.empty
      (.refStore (.lit (.loc 0)) (.lit (.int 42)) .intType)
    evalStore 4 m2 Context.empty (.refLoad (.lit (.loc 0)))) :
    Option (Expr × Memory)).map (fun p => p.1) ==
    some (.lit (.int 42))) = true := by
  native_decide

/-- A freed block's read refuses. -/
example : (((do
    let (_, m) ← evalStore 4 Memory.empty Context.empty
      (.refCreate (.lit (.int 1)) .iso .intType)
    let (_, m2) ← evalStore 4 m Context.empty (.refFree (.lit (.loc 0)))
    evalStore 4 m2 Context.empty (.refLoad (.lit (.loc 0)))) :
    Option (Expr × Memory)).isNone) = true := by
  native_decide

/-- A cast to a held capability keeps reads working. -/
example : (((do
    let (_, m) ← evalStore 4 Memory.empty Context.empty
      (.refCreate (.lit (.int 1)) .iso .intType)
    let (_, m2) ← evalStore 4 m Context.empty (.refCast (.lit (.loc 0)) .val)
    evalStore 4 m2 Context.empty (.refLoad (.lit (.loc 0)))) :
    Option (Expr × Memory)).map (fun p => p.1) ==
    some (.lit (.int 0))) = true := by
  native_decide

/-- A cast to a held capability attenuates: the write right is gone, so a
store on the attenuated reference silently drops the byte (the checked
write is a no-op) and a later load reads 0, not 42. -/
example : (((do
    let (_, m) ← evalStore 4 Memory.empty Context.empty
      (.refCreate (.lit (.int 1)) .iso .intType)
    let (_, m2) ← evalStore 4 m Context.empty (.refCast (.lit (.loc 0)) .val)
    let (_, m3) ← evalStore 4 m2 Context.empty
      (.refStore (.lit (.loc 0)) (.lit (.int 42)) .intType)
    evalStore 4 m3 Context.empty (.refLoad (.lit (.loc 0)))) :
    Option (Expr × Memory)).map (fun p => p.1) ==
    some (.lit (.int 0))) = true := by
  native_decide

/-- A missing id's read refuses. -/
example : (evalStore 4 Memory.empty Context.empty
    (.refLoad (.lit (.loc 7)))).isNone = true := by
  native_decide

/-- A cast to an unheld capability refuses (the attenuation to `.val`
removed `.iso`, so re-acquiring it is refused). -/
example : (((do
    let (_, m) ← evalStore 4 Memory.empty Context.empty
      (.refCreate (.lit (.int 1)) .iso .intType)
    let (_, m2) ← evalStore 4 m Context.empty (.refCast (.lit (.loc 0)) .val)
    evalStore 4 m2 Context.empty (.refCast (.lit (.loc 0)) .iso)) :
    Option (Expr × Memory)).isNone) = true := by
  native_decide

end Tests.StoreEvalExec

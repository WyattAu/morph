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

/-! ## The two-axis pins (M3 slice 1)

Block 0's byte is the secret: the two runs below build stores that
differ on it (7 vs 200). A ref-free program cannot tell — the same
value comes back — and each run's store threads through unchanged
(the frame's store-threading, `Morph/Proofs/Memory/Agree.lean`'s
`evalStore_two_axis`). -/

/-- The two runs' values agree although the hidden byte differs. -/
example : ((((do
    let (_, m) ← evalStore 4 Memory.empty Context.empty
      (.refCreate (.lit (.int 1)) .iso .intType)
    let (_, m7) ← evalStore 4 m Context.empty
      (.refStore (.lit (.loc 0)) (.lit (.int 7)) .intType)
    evalStore 4 m7 Context.empty
      (.binop .add (.lit (.int 1)) (.lit (.int 2)))) :
    Option (Expr × Memory)).map (fun p => p.1)) ==
    (((do
    let (_, m) ← evalStore 4 Memory.empty Context.empty
      (.refCreate (.lit (.int 1)) .iso .intType)
    let (_, m200) ← evalStore 4 m Context.empty
      (.refStore (.lit (.loc 0)) (.lit (.int 200)) .intType)
    evalStore 4 m200 Context.empty
      (.binop .add (.lit (.int 1)) (.lit (.int 2)))) :
    Option (Expr × Memory)).map (fun p => p.1))) = true := by
  native_decide

/-- The two stores genuinely differ on the hidden byte. -/
example : (((do
    let (_, m) ← evalStore 4 Memory.empty Context.empty
      (.refCreate (.lit (.int 1)) .iso .intType)
    let (_, m7) ← evalStore 4 m Context.empty
      (.refStore (.lit (.loc 0)) (.lit (.int 7)) .intType)
    pure (m7.readByte ⟨0⟩ 0)) : Option (Option MemByte)) ==
    some (some (MemByte.value 7))) = true := by
  native_decide

example : (((do
    let (_, m) ← evalStore 4 Memory.empty Context.empty
      (.refCreate (.lit (.int 1)) .iso .intType)
    let (_, m200) ← evalStore 4 m Context.empty
      (.refStore (.lit (.loc 0)) (.lit (.int 200)) .intType)
    pure (m200.readByte ⟨0⟩ 0)) : Option (Option MemByte)) ==
    some (some (MemByte.value 200))) = true := by
  native_decide

/-- The ref-free run threads the store unchanged: the secret byte
survives the evaluation (the frame's store-threading, observably). -/
example : (((do
    let (_, m) ← evalStore 4 Memory.empty Context.empty
      (.refCreate (.lit (.int 1)) .iso .intType)
    let (_, m7) ← evalStore 4 m Context.empty
      (.refStore (.lit (.loc 0)) (.lit (.int 7)) .intType)
    let (_, m7') ← evalStore 4 m7 Context.empty
      (.binop .add (.lit (.int 1)) (.lit (.int 2)))
    pure (m7'.readByte ⟨0⟩ 0)) : Option (Option MemByte)) ==
    some (some (MemByte.value 7))) = true := by
  native_decide

/-! ## The two-axis pins, the value axis (M3 slice 2)

The theorem's executable boundary (`evalStore_low_agree_full`): the
contexts differ on a secret binding (never read — the fvars are pub),
the stores agree — the same value comes back. -/

example :
    ((evalStore 10 Memory.empty
        { bvs := [], fvs := [("x", Expr.lit (Value.int 5)), ("s", Expr.lit (Value.int 100))] }
        (Expr.binop Operator.add (Expr.fvar "x") (Expr.lit (Value.int 1)))).map
        (fun p => p.1) ==
    (evalStore 10 Memory.empty
        { bvs := [], fvs := [("x", Expr.lit (Value.int 5)), ("s", Expr.lit (Value.int 200))] }
        (Expr.binop Operator.add (Expr.fvar "x") (Expr.lit (Value.int 1)))).map
        (fun p => p.1)) = true := by
  native_decide

/-- The secret binding differing does not disturb a ref-chain either:
both runs mint location 0 and read it back. -/
example :
    ((evalStore 10 Memory.empty
        { bvs := [], fvs := [("s", Expr.lit (Value.int 100))] }
        (.refCreate (.lit (.int 1)) .iso .intType)).map (fun p => p.1) ==
    (evalStore 10 Memory.empty
        { bvs := [], fvs := [("s", Expr.lit (Value.int 200))] }
        (.refCreate (.lit (.int 1)) .iso .intType)).map (fun p => p.1)) = true := by
  native_decide

/-! ## The nested-address case (fixed by the real `let_` arm)

The design finding this section once pinned: a ref hidden inside a
container used to evaluate through `evalStore`'s catch-all, whose ref
arms were D-9 placeholders -- the location was 0 regardless of the
policy, so a hidden block 0 diverged across runs. The real `let_` arm
now threads the store, so the nested `refCreate` mints a fresh block and
the hidden block 0 is never read: both runs below return the fresh
block's byte (0), whatever block 0 holds. -/

/-- Run 1: block 0 holds 7; the nested address mints and reads block 1. -/
example : ((((do
    let (_, m) ← evalStore 4 Memory.empty Context.empty
      (.refCreate (.lit (.int 1)) .iso .intType)
    let (_, m2) ← evalStore 4 m Context.empty
      (.refStore (.lit (.loc 0)) (.lit (.int 7)) .intType)
    let (v, _) ← evalStore 4 m2 Context.empty
      (.refLoad (.let_ (.refCreate (.lit (.int 1)) .iso .intType) (.bvar 0)))
    pure v) : Option Expr)) == some (.lit (.int 0))) = true := by
  native_decide

/-- Run 2: block 0 holds 200; the same program still reads 0 -- the
hidden difference does not reach the value. -/
example : ((((do
    let (_, m) ← evalStore 4 Memory.empty Context.empty
      (.refCreate (.lit (.int 1)) .iso .intType)
    let (_, m2) ← evalStore 4 m Context.empty
      (.refStore (.lit (.loc 0)) (.lit (.int 200)) .intType)
    let (v, _) ← evalStore 4 m2 Context.empty
      (.refLoad (.let_ (.refCreate (.lit (.int 1)) .iso .intType) (.bvar 0)))
    pure v) : Option Expr)) == some (.lit (.int 0))) = true := by
  native_decide

/-- The allowed regime (the general theorem's): the address is minted
in-run (`refLoad (refCreate ...)`), so the hidden block 0's difference
never reaches the value -- both runs read the fresh block identically. -/
example : ((((do
    let (_, m) ← evalStore 4 Memory.empty Context.empty
      (.refCreate (.lit (.int 1)) .iso .intType)
    let (_, m2) ← evalStore 4 m Context.empty
      (.refStore (.lit (.loc 0)) (.lit (.int 7)) .intType)
    let (v, _) ← evalStore 4 m2 Context.empty
      (.refLoad (.refCreate (.lit (.int 1)) .iso .intType))
    pure v) : Option Expr)) ==
  (((do
    let (_, m) ← evalStore 4 Memory.empty Context.empty
      (.refCreate (.lit (.int 1)) .iso .intType)
    let (_, m2) ← evalStore 4 m Context.empty
      (.refStore (.lit (.loc 0)) (.lit (.int 200)) .intType)
    let (v, _) ← evalStore 4 m2 Context.empty
      (.refLoad (.refCreate (.lit (.int 1)) .iso .intType))
    pure v) : Option Expr))) = true := by
  native_decide

end Tests.StoreEvalExec

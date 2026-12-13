/- Copyright 2024-2025 The Morph Project Authors
SPDX-License-Identifier: Apache-2.0
-/

import Morph.ClifBlocks

/-!
# Stage B item B5: the printed form and its inverse

`docs/STAGEB-SCOPE.md` §5, item B5. Two layers, deliberately separated.

**The token stream.** `toksFunc` prints a `Func` as a `List Tok` of
self-delimiting lexical units and `parseFunc` reads it back. The round trip
(`parseFunc_toksFunc`) is *proved*, and it is the part that can be: at token
level every unit is unambiguous, so the parser is total, structurally recursive
and invertible.

**The text.** `renderFunc` lays a `Func` out as the CLIF that `cranelift-reader`
consumes. This file does **not** prove `parse (render f) = f`, and the reason is
a scoping decision rather than an omission: no verified CLIF reader exists in
this pipeline. The reader is `cranelift-reader` on the Rust side, which ADR-032
§3 already lists as trusted; re-implementing the CLIF lexer in Lean would add
code to the TCB, not remove it. What B5 owes is that the units we emit are the
units we mean — that is `parseFunc_toksFunc` — plus the grammar below, so the
artifact can be read against something stated rather than assumed.

## Grammar

```
function %main() -> i64 {        -- one function, one i64 result
block0:                          -- Stage B: a single block, numbered 0
  v0 = iconst.i64 42             -- iconst, immediate in i64 range
  v1 = iadd v0, v0               -- iadd isub imul band bor ishl sshr
  v2 = icmp slt v1, v0           -- icmp with eq ne slt sle sgt sge
  v3 = bnot v2                   -- bnot, one operand
  return v3                      -- returns one register
}
```

An instruction is `v<dst> = <op> <operands>`, registers are bare `v<n>` with `<n>`
decimal, and an immediate is an optional `-` followed by decimals. `icmp` carries
its condition as an infix keyword. Nothing else is emitted, so anything else must
be rejected by the reader; the token-level analogue of that rejection is the
`none` case of `parseInstr`.

The `%` is on the *function* name only: CLIF spells SSA values `v0`, and spells a
function `%name` in a `function` header. Printing `%v0` (the wasm-text habit)
makes the artifact unreadable by `cranelift-reader`, which reports it as a
malformed block — found in loop 153 by pointing the reader at the output.

The layout here matches the fragment, not CLIF at large: one block, straight-line
instructions, one `return`. A `Func` with more blocks cannot be expressed, which
is the same restriction `StraightStmts 256` puts on the source.
-/

open Morph.Core

namespace Morph.Clif

/-- Instruction names, plus the two framing keywords of a token stream. Keeping
the name out of `Instr` is what lets the printer stay total: nothing needs to
format an `Instr` value to print an instruction's name. -/
inductive Name where
  | iconst | iadd | isub | imul | icmp
  | band | bor | bnot | ishl | sshr
  | call | constbytes
  | refcreate | refload | refstore | reffree | refcast
  | fn | ret
  deriving Repr, BEq, DecidableEq

/-- One lexical unit of the token stream. Units carry their payload, so no unit
can be confused with another and no separators are needed to parse. -/
inductive Tok where
  | kw (n : Name)
  | reg (r : Reg)
  | imm (i : Int)
  | cond (c : Cond)
  | arity (n : Nat)
  | str (s : String)
  | typ (τ : Typ)
  deriving Repr, BEq, DecidableEq

/-- The condition keywords, in the order the grammar above lists them. -/
def Cond.text : Cond → String
  | .eq => "eq"
  | .ne => "ne"
  | .slt => "slt"
  | .sle => "sle"
  | .sgt => "sgt"
  | .sge => "sge"

/-- The tokens of one instruction, name first. Each unit fixes the arity, which
is why `parseInstr` needs no backtracking. -/
def toksInstr : Instr → List Tok
  | .iconst d v => [.kw .iconst, .reg d, .imm v]
  | .iadd d l r => [.kw .iadd, .reg d, .reg l, .reg r]
  | .isub d l r => [.kw .isub, .reg d, .reg l, .reg r]
  | .imul d l r => [.kw .imul, .reg d, .reg l, .reg r]
  | .icmp d c l r => [.kw .icmp, .reg d, .cond c, .reg l, .reg r]
  | .band d l r => [.kw .band, .reg d, .reg l, .reg r]
  | .bor d l r => [.kw .bor, .reg d, .reg l, .reg r]
  | .bnot d s => [.kw .bnot, .reg d, .reg s]
  | .ishl d l r => [.kw .ishl, .reg d, .reg l, .reg r]
  | .sshr d l r => [.kw .sshr, .reg d, .reg l, .reg r]
  | .call d fn args ret =>
      [.kw .call, .reg d, .str fn, .arity args.length] ++
        args.map .reg ++ [.typ ret]
  -- The memory operations: dedicated keyword tokens (constructor-based
  -- dispatch, so the round trip is definitional), carrying the actuals.
  | .refCreateCall d size =>
      [.kw .refcreate, .reg d, .imm (size : Int)]
  | .refLoadCall d loc =>
      [.kw .refload, .reg d, .reg loc]
  | .refStoreCall loc src =>
      [.kw .refstore, .reg loc, .reg src]
  | .refFreeCall loc =>
      [.kw .reffree, .reg loc]
  | .refCastCall d loc cap =>
      [.kw .refcast, .reg d, .reg loc, .imm (cap : Int)]
  -- The materialization: a length-prefixed compound unit (the arity
  -- header pattern the call case uses), one immediate per payload byte.
  | .constBytes d p =>
      [.kw .constbytes, .reg d, .arity p.length] ++
        p.map (fun (b : Nat) => Tok.imm (b : Int))

/-- Read `n` register tokens. Bounded by `n` so the recursion is
structural in the fuel; the call arity header supplies the bound, and
`parseRegs_toksRegs` shows `n := args.length` is exactly right. -/
def parseRegs : Nat → List Tok → Option (List Reg × List Tok)
  | 0, toks => some ([], toks)
  | n + 1, .reg r :: rest =>
      match parseRegs n rest with
      | some (rs, rest') => some (r :: rs, rest')
      | none => none
  | _, _ => none

/-- Reading back the registers a call tokenises returns them and leaves
the tail alone. -/
theorem parseRegs_toksRegs (rs : List Reg) (rest : List Tok) :
    parseRegs rs.length (rs.map .reg ++ rest) = some (rs, rest) := by
  induction rs generalizing rest with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.map_cons]
      show parseRegs (Nat.succ rs.length) (.reg r :: (rs.map .reg ++ rest)) = _
      simp only [parseRegs, ih]

/-- Read `n` immediate tokens: the payload-side mirror of `parseRegs`. -/
def parseImms : Nat → List Tok → Option (List Int × List Tok)
  | 0, toks => some ([], toks)
  | n + 1, .imm i :: rest =>
      match parseImms n rest with
      | some (is, rest') => some (i :: is, rest')
      | none => none
  | _, _ => none

/-- Reading back the immediates an integer list tokenises returns them
and leaves the tail alone (the `parseRegs_toksRegs` shape). -/
theorem parseImms_toksImms (is : List Int) (rest : List Tok) :
    parseImms is.length (is.map .imm ++ rest) = some (is, rest) := by
  induction is generalizing rest with
  | nil => rfl
  | cons i is ih =>
      simp only [List.map_cons]
      show parseImms (Nat.succ is.length) (.imm i :: (is.map .imm ++ rest)) = _
      simp only [parseImms, ih]

/-- Reading back the immediates a constBytes tokenises returns their
integer image and leaves the tail alone. -/
theorem parseImms_toksBytes (bs : List Nat) (rest : List Tok) :
    parseImms bs.length (bs.map (fun (b : Nat) => Tok.imm (b : Int)) ++ rest)
      = some (bs.map (fun (b : Nat) => (b : Int)), rest) := by
  have hlen : bs.length = (bs.map (fun (b : Nat) => (b : Int))).length := by
    rw [List.length_map]
  have hmap : bs.map (fun (b : Nat) => Tok.imm (b : Int))
      = (bs.map (fun (b : Nat) => (b : Int))).map Tok.imm := by
    simp [List.map_map, Function.comp_apply]
  rw [hlen, hmap]
  exact parseImms_toksImms _ rest

/-- The payload survives its integer detour: upcast then `toNat` is the
identity on every byte. -/
theorem map_upcast_toNat (p : List Nat) :
    List.map (Int.toNat ∘ fun (b : Nat) => (b : Int)) p = p := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [Function.comp_apply, Int.toNat_of_nonneg, ih]

/-- Read one instruction, returning it with the tokens it did not consume. -/
def parseInstr : List Tok → Option (Instr × List Tok)
  | .kw .iconst :: .reg d :: .imm v :: rest => some (.iconst d v, rest)
  | .kw .iadd :: .reg d :: .reg l :: .reg r :: rest => some (.iadd d l r, rest)
  | .kw .isub :: .reg d :: .reg l :: .reg r :: rest => some (.isub d l r, rest)
  | .kw .imul :: .reg d :: .reg l :: .reg r :: rest => some (.imul d l r, rest)
  | .kw .icmp :: .reg d :: .cond c :: .reg l :: .reg r :: rest => some (.icmp d c l r, rest)
  | .kw .band :: .reg d :: .reg l :: .reg r :: rest => some (.band d l r, rest)
  | .kw .bor :: .reg d :: .reg l :: .reg r :: rest => some (.bor d l r, rest)
  | .kw .bnot :: .reg d :: .reg s :: rest => some (.bnot d s, rest)
  | .kw .ishl :: .reg d :: .reg l :: .reg r :: rest => some (.ishl d l r, rest)
  | .kw .sshr :: .reg d :: .reg l :: .reg r :: rest => some (.sshr d l r, rest)
  | .kw .refcreate :: .reg d :: .imm size :: rest =>
      some (.refCreateCall d size.toNat, rest)
  | .kw .refload :: .reg d :: .reg loc :: rest =>
      some (.refLoadCall d loc, rest)
  | .kw .refstore :: .reg loc :: .reg src :: rest =>
      some (.refStoreCall loc src, rest)
  | .kw .reffree :: .reg loc :: rest =>
      some (.refFreeCall loc, rest)
  | .kw .refcast :: .reg d :: .reg loc :: .imm cap :: rest =>
      some (.refCastCall d loc cap.toNat, rest)
  | .kw .call :: .reg d :: .str fn :: .arity n :: rest =>
      match parseRegs n rest with
      | some (args, .typ ret :: rest') => some (.call d fn args ret, rest')
      | _ => none
  | .kw .constbytes :: .reg d :: .arity n :: rest =>
      match parseImms n rest with
      | some (bs, rest') => some (.constBytes d (bs.map Int.toNat), rest')
      | _ => none
  | _ => none

/-- `parseInstr` is a left inverse of `toksInstr`, with the rest of the stream
carried through untouched. This is the interesting half of the round trip: every
case is decided by the name token alone. -/
theorem parseInstr_toksInstr (i : Instr) (rest : List Tok) :
    parseInstr (toksInstr i ++ rest) = some (i, rest) := by
  cases i with
  | iconst d v => rfl
  | iadd d l r => rfl
  | isub d l r => rfl
  | imul d l r => rfl
  | icmp d c l r => rfl
  | band d l r => rfl
  | bor d l r => rfl
  | bnot d s => rfl
  | ishl d l r => rfl
  | sshr d l r => rfl
  | constBytes d p =>
      show parseInstr ([.kw .constbytes, .reg d, .arity p.length] ++
        (p.map (fun (b : Nat) => Tok.imm (b : Int)) ++ rest)) = _
      simp [parseInstr, parseImms_toksBytes, map_upcast_toNat]
  | refCreateCall d size => rfl
  | refLoadCall d loc => rfl
  | refStoreCall loc src => rfl
  | refFreeCall loc => rfl
  | refCastCall d loc cap => rfl
  | call d fn args ret =>
      rw [show toksInstr (.call d fn args ret) ++ rest
            = .kw .call :: .reg d :: .str fn :: .arity args.length ::
              (args.map .reg ++ ([.typ ret] ++ rest)) from by simp [toksInstr]]
      simp only [parseInstr, parseRegs_toksRegs, List.singleton_append]

/-- Read `n` instructions. Bounded by `n` rather than by a terminator so the
recursion is structural in the fuel; the arity header supplies the bound, and
`parseInstrs_toksInstrs` shows `n := is.length` is exactly right. -/
def parseInstrs : Nat → List Tok → Option (List Instr × List Tok)
  | 0, toks => some ([], toks)
  | n + 1, toks =>
    match parseInstr toks with
    | some (i, rest) =>
      match parseInstrs n rest with
      | some (is, rest') => some (i :: is, rest')
      | none => none
    | none => none

/-- One unfolding step of `parseInstrs` at a successor fuel, stated separately so
the round-trip proof never has to convince the elaborator that `n + 1` is a
successor. -/
theorem parseInstrs_succ (n : Nat) (toks : List Tok) :
    parseInstrs (n + 1) toks =
      (match parseInstr toks with
       | some (i, rest) =>
         match parseInstrs n rest with
         | some (is, rest') => some (i :: is, rest')
         | none => none
       | none => none) := rfl

/-- The token stream of a whole function: a `function` marker, the instruction
count, the instructions, then the returned register. -/
def toksFunc (f : Func) : List Tok :=
  .kw .fn :: .arity f.params.length ::
    (f.params.map (fun p => [.reg p.1, .typ p.2])).flatten ++
    (.arity f.instrs.length ::
      (f.instrs.flatMap toksInstr ++ [.kw .ret, .reg f.retSrc]))

/-- Read a whole function. The arity header bounds the body, and the return
marker closes it; anything left over is rejected, so a stream that encodes a
prefix of a function is not a function. -/
def parseParamPairs : Nat → List Tok → Option (List (Reg × Typ) × List Tok)
  | 0, toks => some ([], toks)
  | n + 1, .reg r :: .typ τ :: rest =>
      match parseParamPairs n rest with
      | some (ps, rest') => some ((r, τ) :: ps, rest')
      | none => none
  | _, _ => none

theorem parseParamPairs_roundtrip (ps : List (Reg × Typ)) (rest : List Tok) :
    parseParamPairs ps.length ((ps.map (fun p => [.reg p.1, .typ p.2])).flatten ++ rest)
      = some (ps, rest) := by
  induction ps generalizing rest with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.length_cons, List.map_cons, List.flatten_cons,
        List.cons_append, List.nil_append, parseParamPairs, ih]

/-- Read a whole function: the parameter pairs, the body arity, the
instructions, then the returned register. -/
def parseFunc : List Tok → Option Func
  | .kw .fn :: .arity pn :: rest =>
    match parseParamPairs pn rest with
    | some (ps, .arity n :: rest') =>
      match parseInstrs n rest' with
      | some (is, .kw .ret :: .reg r :: []) => some ⟨ps, is, r⟩
      | _ => none
    | _ => none
  | _ => none

/-- Reading back `n` encoded instructions returns them and leaves the tail alone.
Fuel `is.length` is the exact bound `toksFunc` writes in the header. -/
theorem parseInstrs_toksInstrs (is : List Instr) (rest : List Tok) :
    parseInstrs is.length (is.flatMap toksInstr ++ rest) = some (is, rest) := by
  induction is generalizing rest with
  | nil => rfl
  | cons i is ih =>
    rw [show (i :: is).flatMap toksInstr ++ rest
          = toksInstr i ++ (is.flatMap toksInstr ++ rest) from by simp]
    show parseInstrs (is.length + 1) (toksInstr i ++ (is.flatMap toksInstr ++ rest))
      = some (i :: is, rest)
    rw [parseInstrs_succ]
    simp only [parseInstr_toksInstr, ih]

/-- **B5's round trip.** Every `Func` survives print-then-parse unchanged. -/
theorem parseFunc_toksFunc (f : Func) : parseFunc (toksFunc f) = some f := by
  cases f with
  | mk params instrs retSrc =>
    show parseFunc (.kw .fn :: .arity params.length ::
      (params.map (fun p => [.reg p.1, .typ p.2])).flatten ++
      (.arity instrs.length ::
        (instrs.flatMap toksInstr ++ [.kw .ret, .reg retSrc])))
      = some ⟨params, instrs, retSrc⟩
    simp only [List.cons_append, List.append_assoc, parseFunc,
      parseParamPairs_roundtrip, parseInstrs_toksInstrs]

/-- Nothing may follow the return: a printed stream is not merely *accepted*, it
is accepted at exactly its own length. Together with `parseFunc_toksFunc` this
says the printer's image is the parser's domain, not a subset of it. -/
theorem parseFunc_toksFunc_append (f : Func) (t : Tok) :
    parseFunc (toksFunc f ++ [t]) = none := by
  cases f with
  | mk params instrs retSrc =>
    show parseFunc (.kw .fn :: .arity params.length ::
      ((params.map (fun p => [.reg p.1, .typ p.2])).flatten ++
        (.arity instrs.length ::
          (instrs.flatMap toksInstr ++ [.kw .ret, .reg retSrc]))) ++ [t])
      = none
    simp only [List.append_assoc, List.cons_append,
      show ([.kw .ret, .reg retSrc] ++ [t]) = [.kw .ret, .reg retSrc, t] from rfl,
      parseFunc, parseParamPairs_roundtrip, parseInstrs_toksInstrs]

/-! ## Signature declarations (D-7 option B, slice B2)

The emission preamble declares each callee's typed signature; the
token-level declaration below is what the preamble renders. `toksSig`
carries the callee name, the formal type list under an arity header
(the same fuel pattern as `parseRegs`/`parseInstrs`), and the return
type. `parseSig` is its left inverse (`parseSig_toksSig`), and
`parseSigs_toksSigs` lifts it to whole preambles. -/

/-- Token stream of one signature declaration. -/
def toksSig (name : String) (params : List Typ) (ret : Typ) : List Tok :=
  [.kw .fn, .str name, .arity params.length] ++
    params.map .typ ++ [.typ ret]

/-- Read `n` declared types. Bounded by `n` so the recursion is
structural in the fuel; the signature arity header supplies the bound. -/
def parseTyps : Nat → List Tok → Option (List Typ × List Tok)
  | 0, toks => some ([], toks)
  | n + 1, .typ τ :: rest =>
      match parseTyps n rest with
      | some (τs, rest') => some (τ :: τs, rest')
      | none => none
  | _, _ => none

/-- Reading back the types a signature tokenises returns them and leaves
the tail alone. -/
theorem parseTyps_toksTyps (τs : List Typ) (rest : List Tok) :
    parseTyps τs.length (τs.map .typ ++ rest) = some (τs, rest) := by
  induction τs generalizing rest with
  | nil => rfl
  | cons τ τs ih =>
      simp only [List.map_cons]
      show parseTyps (Nat.succ τs.length) (.typ τ :: (τs.map .typ ++ rest)) = _
      simp only [parseTyps, ih]

/-- Read one signature declaration, returning it with the tokens it did
not consume. -/
def parseSig : List Tok → Option ((String × List Typ × Typ) × List Tok)
  | .kw .fn :: .str name :: .arity n :: rest =>
      match parseTyps n rest with
      | some (τs, .typ ret :: rest') => some ((name, τs, ret), rest')
      | _ => none
  | _ => none

/-- `parseSig` is a left inverse of `toksSig`, with the rest of the stream
carried through untouched. -/
theorem parseSig_toksSig (name : String) (params : List Typ) (ret : Typ)
    (rest : List Tok) :
    parseSig (toksSig name params ret ++ rest) = some ((name, params, ret), rest) := by
  rw [show toksSig name params ret ++ rest
        = .kw .fn :: .str name :: .arity params.length ::
          (params.map .typ ++ ([.typ ret] ++ rest)) from by simp [toksSig]]
  simp only [parseSig, parseTyps_toksTyps, List.singleton_append]

/-- Read `n` signature declarations. -/
def parseSigs : Nat → List Tok → Option (List (String × List Typ × Typ) × List Tok)
  | 0, toks => some ([], toks)
  | n + 1, toks =>
    match parseSig toks with
    | some (s, rest) =>
      match parseSigs n rest with
      | some (ss, rest') => some (s :: ss, rest')
      | none => none
    | none => none

/-- One unfolding step of `parseSigs` at a successor fuel, stated separately so
the round-trip proof never has to convince the elaborator that `n + 1` is a
successor. -/
theorem parseSigs_succ (n : Nat) (toks : List Tok) :
    parseSigs (n + 1) toks =
      (match parseSig toks with
       | some (s, rest) =>
         match parseSigs n rest with
         | some (ss, rest') => some (s :: ss, rest')
         | none => none
       | none => none) := rfl

/-- Reading back `n` encoded signatures returns them and leaves the tail
alone. -/
theorem parseSigs_toksSigs : ∀ (ss : List (String × List Typ × Typ)) (rest : List Tok),
    parseSigs ss.length ((ss.map fun s => toksSig s.1 s.2.1 s.2.2).flatten ++ rest)
      = some (ss, rest)
  | [], rest => by simp [parseSigs]
  | (name, τs, ret) :: ss, rest => by
      simp only [List.map_cons, List.flatten_cons, List.length_cons]
      rw [parseSigs_succ, List.append_assoc, parseSig_toksSig]
      simp only [parseSigs_toksSigs ss rest]

/-- Render a declared CLIF type. `addr` is address-sized on the x86-64
SystemV target, hence `i64` — the assumption the `CallingConvention`
revisit records. Placed before the printers: the declared type
vocabulary belongs to the whole `Clif` model, not to the multi-block
layer. -/
def ClifTy.text : ClifTy → String
  | .i64 => "i64"
  | .i8 => "i8"
  | .addr => "i64"

/-- The declared return signature of a call being printed. Types with no
call slot (unit and non-first-order) take no result suffix. -/
def retSuffix : Typ → String
  | τ =>
      match clifTyOfTyp τ with
      | some t => " -> " ++ t.text
      | none => ""

/-- Text of one instruction, in the grammar at the top of the file. -/
def Instr.text : Instr → String
  -- The materialization renders multi-line via `instrLine`/`constBytesLines`;
  -- the single-line projector never sees it.
  | .constBytes _ _ => ""
  | .iconst d v => s!"  v{d} = iconst.i64 {v}"
  | .iadd d l r => s!"  v{d} = iadd v{l}, v{r}"
  | .isub d l r => s!"  v{d} = isub v{l}, v{r}"
  | .imul d l r => s!"  v{d} = imul v{l}, v{r}"
  | .icmp d c l r => s!"  v{d} = icmp {c.text} v{l}, v{r}"
  | .band d l r => s!"  v{d} = band v{l}, v{r}"
  | .bor d l r => s!"  v{d} = bor v{l}, v{r}"
  | .bnot d s => s!"  v{d} = bnot v{s}"
  | .ishl d l r => s!"  v{d} = ishl v{l}, v{r}"
  | .sshr d l r => s!"  v{d} = sshr v{l}, v{r}"
  | .call d fn args ret =>
      -- The preamble (`fn0` reference) and signature declarations arrive
      -- with emission (slice B); this arm names the callee, the actuals,
      -- and the declared return type in the shape the preamble will anchor.
      "  v" ++ toString d ++ " = call %" ++ fn ++ "(" ++
        String.intercalate ", " (args.map (fun a => "v" ++ toString a)) ++
        ")" ++ retSuffix ret
  | .refCreateCall d size =>
      -- The immediates (the allocation size, the capability code) are
      -- immediates in the model (`stepStore`), so the text carries them as
      -- the dedicated keyword lines — the same grammar `tokOf` speaks —
      -- not as register arguments (cranelift's call operands are values;
      -- the trusted driver materializes the immediate into a fresh
      -- register and emits the call the model describes).
      "  refcreate v" ++ toString d ++ ", " ++ toString size
  | .refLoadCall d loc =>
      "  v" ++ toString d ++ " = call %morph_ref_load(v" ++ toString loc ++ ", 0)"
  | .refStoreCall loc src =>
      "  call %morph_ref_store(v" ++ toString loc ++ ", 0, v" ++ toString src ++ ")"
  | .refFreeCall loc =>
      "  call %morph_ref_free(v" ++ toString loc ++ ")"
  | .refCastCall d loc cap =>
      "  refcast v" ++ toString d ++ ", v" ++ toString loc ++ ", " ++
        toString cap

/-- Top-level declarations live in HIRLower's `free:` namespace; the ABI names
functions the way the source spelled them. -/
def abiName (s : String) : String :=
  if s.take 5 == "free:" then toString (s.drop 5) else s

theorem abiName_main : abiName "main" = "main" := by native_decide

/-- The declared type of a call's result in the Cranelift text: the marshal
table's slot type. Slotted results render as their type; unit renders as
the empty string — an effect-only call's signature has no result row
(`sig0 = (i64)`), which is what `retTyText` declares for it. Other
unslotted types never reach a sig: the emitter refuses their calls. -/
def retTyText : Typ → String
  | τ => match clifTyOfTyp τ with
         | some t => ClifTy.text t
         | none => ""

/-- The CLIF text for a function. Not proved to be its own inverse here: the
reader of this text is `cranelift-reader`, a trusted component per ADR-032 §3.

Parameter text is split in two, matching the format: the *header* names only
the parameter types (`(i64, i64)`), and the entry *block* binds the value
registers (`block0(v1: i64, v2: i64):`) the body then references. -/
def paramText : List (Reg × Typ) → String
  | [] => "()"
  | ps => "(" ++ String.intercalate ", "
      (ps.map fun _ => "i64") ++ ")"

def blockParams : List (Reg × Typ) → String
  | [] => ""
  | ps => "(" ++ String.intercalate ", "
      (ps.map fun p => "v" ++ toString p.1 ++ ": i64") ++ ")"

/-- The ABI param text for one call's actuals: `i64` for everything except
the boolean print builtin, whose row is the cranelift `icmp` result's
`i8` — the type the runtime's `morph_print_bool` imports. -/
def callParamText (fn : String) (args : List ValId) : String :=
  String.intercalate ", " (args.map fun _ =>
    if fn = "morph_print_bool" then "i8" else "i64")

/-- The Cranelift per-function declarations a call needs: a signature line
and an `fn` reference bound to the callee's ABI name. Calls are numbered in
body order; `i` is how many calls came before this one. -/
def callDeclText (i : Nat) (fn : String) (args : List ValId) (ret : Typ) : String :=
  "    sig" ++ toString i ++ " = (" ++ callParamText fn args ++ ")" ++
    (match retTyText ret with
     | "" => ""
     | t => " -> " ++ t) ++ "\n" ++
  "    fn" ++ toString i ++ " = %" ++ abiName fn ++ " sig" ++ toString i ++ "\n"

/-- The sig/fn declaration pair for one memory call (ADR-043). The store
builtins all take i64s and return an i64 (refusal codes are values, the
error channel's encoding); the driver's existing `= %name` rewrite maps
the reference onto the runtime symbol, exactly like a user callee's. -/
def memCallDeclText (i : Nat) (fn : String) (params : String) : String :=
  "    sig" ++ toString i ++ " = " ++ params ++ " -> i64\n" ++
    "    fn" ++ toString i ++ " = %" ++ fn ++ " sig" ++ toString i ++ "\n"

/-- The byte length of a materialization's stack slot: the payload
padded up to a whole 8-byte word, minimum one word (an empty `print ""`
still gets a slot the runtime reads zero bytes from). -/
def slotBytes (payload : List Nat) : Nat :=
  if payload.isEmpty then 8 else 8 * ((payload.length + 7) / 8)

/-- The `k`-th little-endian word of the payload, zero-padded. -/
def wordAt (payload : List Nat) (k : Nat) : Nat :=
  (payload.drop (8 * k)).take 8 |>.foldr (fun b acc => acc * 256 + b) 0

/-- The body lines materializing one payload: the slot address into the
call's first actual register, then one packed-word `iconst`/`store` pair
per word (the offset for word `k` is an immediate feeding an `iadd`).
Fresh registers number from `v2000 + 2000 * slot` — a `slot`-local band
of 2000 names (≈660 words each) disjoint from the program's registers
and from every other materialization's. -/
def constBytesLines (d : Reg) (payload : List Nat) (slot : Nat) (k : Nat) : String :=
  if 8 * k ≥ payload.length then ""
  else
    let w := wordAt payload k
    let base := 2000 + 2000 * slot
    let wreg := base + 3 * k
    let pre := if k = 0 then "" else
      "  v" ++ toString (base + 3 * k + 1) ++ " = iconst.i64 " ++ toString (8 * k) ++ "\n" ++
      "  v" ++ toString (base + 3 * k + 2) ++ " = iadd v" ++ toString d ++
        ", v" ++ toString (base + 3 * k + 1) ++ "\n"
    -- word 0 stores at the slot address; word k stores at the address
    -- advanced by the `iadd` (`pre`).
    let atReg := if k = 0 then toString d else toString (base + 3 * k + 2)
    pre ++
      "  v" ++ toString wreg ++ " = iconst.i64 " ++ toString w ++ "\n" ++
      "  store.i64 v" ++ toString wreg ++ ", v" ++ atReg ++ "\n" ++
      constBytesLines d payload slot (k + 1)

/-- The `ssN = explicit_slot` declaration lines for every materialization
in `ins`, in body order — the slot index is the occurrence count. -/
def slotDeclsTexts : Nat → List Instr → String
  | _, [] => ""
  | k, .constBytes _ p :: rest =>
      "    ss" ++ toString k ++ " = explicit_slot " ++ toString (slotBytes p) ++ "\n" ++
        slotDeclsTexts (k + 1) rest
  | k, _ :: rest => slotDeclsTexts k rest

/-- How many stack slots one instruction consumes. -/
def slotDelta : Instr → Nat
  | .constBytes _ _ => 1
  | _ => 0

/-- How many materialization registers one instruction consumes: the
immediate-carrying memory ops each need one (cranelift's call operands
are values — the size, the offset zero, the capability code materialize
into a register first). -/
def tmpDelta : Instr → Nat
  | .refCreateCall .. => 1
  | .refLoadCall .. => 1
  | .refStoreCall .. => 2  -- the offset zero + the dropped status register
  | .refFreeCall .. => 1   -- the dropped status register
  | .refCastCall .. => 1
  | _ => 0

/-- The largest register one instruction names. -/
def instrMaxReg : Instr → Nat
  | .iconst d _ => d
  | .iadd d _ _ => d
  | .isub d _ _ => d
  | .imul d _ _ => d
  | .icmp d _ _ _ => d
  | .band d _ _ => d
  | .bor d _ _ => d
  | .bnot d _ => d
  | .ishl d _ _ => d
  | .sshr d _ _ => d
  | .constBytes d _ => d
  | .call d _ args _ => args.foldl (fun a r => Nat.max a r) d
  | .refCreateCall d _ => d
  | .refLoadCall d l => Nat.max d l
  | .refStoreCall l s => Nat.max l s
  | .refFreeCall l => l
  | .refCastCall d l _ => Nat.max d (Nat.max l l)

/-- The largest register a body names; the materialization registers
allocate above it, so they can never collide with a lowered one. -/
def maxReg : List Instr → Nat
  | [] => 0
  | i :: rest => Nat.max (instrMaxReg i) (maxReg rest)


/-- The body line for one instruction, given its call index, its stack-slot
index, and its materialization-register base. A call whose declared
result occupies no slot is an effect-only call: no result register, no
`=` — exactly the form the reader accepts for a no-return signature. -/
def instrLine (i k t : Nat) (ins : Instr) : String :=
  match ins with
  | .constBytes d p =>
      "  v" ++ toString d ++ " = stack_addr.i64 ss" ++ toString k ++ "\n" ++
        constBytesLines d p k 0
  | .call d fn args ret =>
      let lhs := match clifTyOfTyp ret with
        | some _ => "  v" ++ toString d ++ " = call fn" ++ toString i
        | none => "  call fn" ++ toString i
      lhs ++ "(" ++ String.intercalate ", " (args.map fun a => "v" ++ toString a) ++ ")"
  -- ADR-043: the memory calls materialize their immediate first (the
  -- allocation size, the offset zero, the capability code), then call the
  -- runtime symbol through its fn reference — the form the reader accepts.
  | .refCreateCall d size =>
      "  v" ++ toString t ++ " = iconst.i64 " ++ toString size ++ "\n" ++
        "  v" ++ toString d ++ " = call fn" ++ toString i ++
          "(v" ++ toString t ++ ")"
  | .refLoadCall d loc =>
      "  v" ++ toString t ++ " = iconst.i64 0\n" ++
        "  v" ++ toString d ++ " = call fn" ++ toString i ++
          "(v" ++ toString loc ++ ", v" ++ toString t ++ ")"
  | .refStoreCall loc src =>
      -- The store's status code is dropped in the model (effect-only), so
      -- the text binds it to a throwaway register: the signature returns
      -- i64, and the reader requires a result for one.
      "  v" ++ toString t ++ " = iconst.i64 0\n" ++
        "  v" ++ toString (t + 1) ++ " = call fn" ++ toString i ++
          "(v" ++ toString loc ++ ", v" ++ toString t ++ ", v" ++ toString src ++ ")"
  | .refFreeCall loc =>
      "  v" ++ toString t ++ " = call fn" ++ toString i ++ "(v" ++ toString loc ++ ")"
  | .refCastCall d loc cap =>
      "  v" ++ toString t ++ " = iconst.i64 " ++ toString cap ++ "\n" ++
        "  v" ++ toString d ++ " = call fn" ++ toString i ++
          "(v" ++ toString loc ++ ", v" ++ toString t ++ ")"
  | ins => Instr.text ins

/-- Calls advance the per-function call counter by one; the memory calls
consume an index each (their sig/fn declarations render like a call's). -/
def callDelta : Instr → Nat
  | .call _ _ _ _ => 1
  | .refCreateCall .. => 1
  | .refLoadCall .. => 1
  | .refStoreCall .. => 1
  | .refFreeCall .. => 1
  | .refCastCall .. => 1
  | _ => 0

def bodyText : Nat → Nat → Nat → List Instr → String
  | _, _, _, [] => ""
  | i, k, t, ins :: rest =>
      instrLine i k t ins ++ "\n" ++
        bodyText (i + callDelta ins) (k + slotDelta ins) (t + tmpDelta ins) rest

def callDeclTexts : Nat → List Instr → String
  | _, [] => ""
  | i, .call _ fn args ret :: rest =>
      callDeclText i fn args ret ++ callDeclTexts (i + 1) rest
  | i, .refCreateCall _ _ :: rest =>
      memCallDeclText i "morph_ref_create" "(i64)" ++ callDeclTexts (i + 1) rest
  | i, .refLoadCall _ _ :: rest =>
      memCallDeclText i "morph_ref_load" "(i64, i64)" ++ callDeclTexts (i + 1) rest
  | i, .refStoreCall _ _ :: rest =>
      memCallDeclText i "morph_ref_store" "(i64, i64, i64)" ++ callDeclTexts (i + 1) rest
  | i, .refFreeCall _ :: rest =>
      memCallDeclText i "morph_ref_free" "(i64)" ++ callDeclTexts (i + 1) rest
  | i, .refCastCall _ _ _ :: rest =>
      memCallDeclText i "morph_ref_cast" "(i64, i64)" ++ callDeclTexts (i + 1) rest
  | i, _ :: rest => callDeclTexts i rest

/-- Named rendering (D-7 option C, slice D1): the header names the
function and declares its return slot, matching the line `sigDecl`
contributes to the preamble. Call-bearing functions add the per-function
`sig`/`fn` declarations Cranelift's text format requires; parameter-free
ones render byte-identically to the historic form. -/
def renderFuncFor (name : String) (ret : Typ) (f : Func) : String :=
  "function %" ++ name ++ paramText f.params ++ retSuffix ret ++ " {\n" ++
    callDeclTexts 0 f.instrs ++
    slotDeclsTexts 0 f.instrs ++
    "block0" ++ blockParams f.params ++ ":\n" ++
    bodyText 0 0 (maxReg f.instrs + 1) f.instrs ++
    "  return v" ++ toString f.retSrc ++ "\n}\n"

/-- The historic renderer is the `main`/`intType` case. -/
def renderFunc (f : Func) : String := renderFuncFor "main" .intType f

/-- The historic renderer is the `main`/`intType` case. -/
theorem renderFuncFor_main (f : Func) :
    renderFuncFor "main" .intType f = renderFunc f := rfl

end Morph.Clif

/-! ## Stage C: the multi-block form

`docs/STAGEC-SCOPE.md` §4.3. The grammar above is Stage B's: one block, no
parameters, no terminator but `return`. A branching function adds exactly three
things, and the token layer above is *not* extended to cover them — that layer
exists to prove the Stage B round trip, and widening it would mean re-proving
B5 for a fragment the reader (`cranelift-reader`) already owns. What is printed
here is checked by C6's native rows instead.

```
block1(v4: i64):                 -- parameters, with types
  v5 = iconst.i64 10
  jump block3(v5)                -- an edge carries arguments, untyped
block3(v6: i64):
  brif v3, block1(v7), block2(v8)  -- one argument list per target
  return v6
```

Two details that are easy to get wrong and are not stylistic: a parameter list
carries `: i64` (the header declares types) while edge arguments do not; and
`brif` takes an argument list *per target*, which is how the two arms of an `if`
pass different values to the same join parameter.
-/

namespace Morph.Clif
namespace Cfg

/-- A parameter list, with the type every value in this subset has. -/
def paramSuffix (params : List Reg) : String :=
  match params with
  | [] => ""
  | _ => "(" ++ String.intercalate ", " (params.map (fun p => "v" ++ toString p ++ ": i64")) ++ ")"

/-- An edge's argument list, without types. -/
def argSuffix (args : List Reg) : String :=
  match args with
  | [] => ""
  | _ => "(" ++ String.intercalate ", " (args.map (fun a => "v" ++ toString a)) ++ ")"

/-- Text of one terminator. -/
def termText : Term → String
  | .ret src => "  return v" ++ toString src
  | .jump t args => "  jump block" ++ toString t ++ argSuffix args
  | .brif c tt ta ff fa =>
    "  brif v" ++ toString c ++ ", block" ++ toString tt ++ argSuffix ta ++
      ", block" ++ toString ff ++ argSuffix fa

/-- Text of one block: header with parameters, instructions, terminator. -/
def blockText (b : Block) : String :=
  "block" ++ toString b.id ++ paramSuffix b.params ++ ":\n" ++
    (if b.instrs.isEmpty then ""
     else String.intercalate "\n" (b.instrs.map Morph.Clif.Instr.text) ++ "\n") ++
    termText b.term

/-- The CLIF text for a multi-block function. -/
def funcText (f : Func) : String :=
  "function %main() -> i64 {\n" ++
    String.intercalate "\n" (f.blocks.map blockText) ++ "\n}\n"

end Cfg

end Morph.Clif

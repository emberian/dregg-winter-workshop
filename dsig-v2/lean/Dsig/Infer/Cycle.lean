import Dsig.Infer.Words
import Dsig.Infer.Emit
import Dsig.Compiler.SlabKeccak

/-! # `Dsig.Infer.Cycle`: one token as a step of the recursive cycle

A block of tokens is folded into one receipt by the recursive cycle of `dsig-sheetpan`
(`transition::join::prefix::Cycle`): a registered step program advanced once per token, every
receipt the same size. This module writes the token step as that program.

**The step.** `cycleProg cfg seed` is the integer program of `Dsig.Infer.Model` (the same
`mkCtx`, `trunk` and `sample`, drawing the same weights from the same seed) with its position
and its fed-back token carried in the state:

* state: `hot` (the one-hot token sampled last), `pos` (one-hot position), `mask`
  (`mask[t] = 1` for `t ≤` the position), then every layer's state as `stepProg` has it;
* public inputs, in order: `forced ∈ {0, 1}`, `prompt` (a token index), `draw`, `invT`;
* the token fed in is the one-hot of `prompt` when `forced = 1` and `hot` when `forced = 0`;
* outputs: the next state (`pos` moved up by one, `mask` gaining it, `hot` the sampled token),
  the sampled token `tok`, and the record `[forced, fed token, draw, invT]`.

**The circuit.** `circuit cfg seed` lowers the program to AND rows (`Dsig.Infer.Words.lower`) and
adds a transcript: four state words `T`, and the 300 chi rows of one `Keccak-p[1600, 12]`
(`Dsig.Compiler.SlabKeccak.emitTurboShake12OneBlock`) with
`T' = keccakP12 (block T record)` limbs `0..3` (`block`: `T`, the record, the domain byte
`0x1c` after it, the last rate bit of a 168-byte rate). Its public words are
`state ‖ T ‖ forced, prompt, draw, invT ‖ tok ‖ state' ‖ T'`: what
`Program::from_lean_slbc(bytes, state + 4)` reads as the state it starts from, the words a step
publishes, and the state it ends in.

**What a receipt says.** The cycle registers the first state `initial` (zero layer state, no
token, position `0`, transcript zero). A receipt at count `n` says there are `n` steps of this
relation from it. Its state ends in `T`, so a receiver that recomputes `T` from the prompt, the
generated tokens and the draws (`transcript`) holds that the generated tokens are the session
`Dsig.Infer.session` of the program's model, by the collision resistance of the transcript: the
fed token of every step is in its record, and the last sampled token is the published `tok`.

The emitter checks, before it writes, that the program passes the interval analysis and is
closed, that the lowering is refused nowhere, and that the cycle program's known-answer session
gives the tokens `session (stepProg cfg seed)` gives (the same weights, the same tokens).
-/
namespace Dsig.Infer.Cycle

open Dsig.Infer
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabKeccak

set_option autoImplicit false

open Dsig.Infer.PB in
/-- The one-hot vector of `p ∈ [0, n)`: `ge_i = [p ≥ i]` saturated, `e_i = ge_i - ge_{i+1}`. -/
def oneHotOf (one p n : Nat) : PB Regs := do
  let mut ge : Regs := #[one]
  for i in [1:n] do
    ge := ge.push (← clamp (← lin #[(1, p), (1 - (i : Int), one)]) 0 1)
  let mut out : Regs := Array.mkEmpty n
  for i in [0:n] do
    out := out.push (← if i + 1 < n then clamp (← sub (ge.getD i 0) (ge.getD (i + 1) 0)) 0 1
      else pure (ge.getD i 0))
  pure out

open Dsig.Infer.PB in
def build (cfg : Cfg) : PB Unit := do
  let c ← mkCtx cfg
  let hot ← stateInputs "hot" cfg.vocab 0 1
  let pos ← stateInputs "pos" cfg.ctx 0 1
  let mask ← stateInputs "mask" cfg.ctx 0 1
  let forced ← inputs "forced" 1 0 1
  let prompt ← inputs "prompt" 1 0 (cfg.vocab - 1)
  let draw ← inputs "draw" 1 0 (2 ^ 32 - 1)
  let invT ← inputs "invT" 1 0 1024
  let f := forced.getD 0 0
  let ph ← oneHotOf c.one (prompt.getD 0 0) cfg.vocab
  let mut tok : Regs := Array.mkEmpty cfg.vocab
  for i in [0:cfg.vocab] do
    tok := tok.push (← sel f (ph.getD i 0) (hot.getD i 0))
  let fed ← lin ((Array.range cfg.vocab).map fun (i : Nat) => ((i : Int), tok.getD i 0))
  let logits ← trunk c tok pos mask
  let (t, hot') ← sample c logits (draw.getD 0 0) (invT.getD 0 0)
  stateOutput "hot" hot'
  let z0 ← const 0
  let pos' := #[z0] ++ pos.extract 0 (cfg.ctx - 1)
  stateOutput "pos" pos'
  let mut mask' : Regs := Array.mkEmpty cfg.ctx
  for i in [0:cfg.ctx] do
    mask' := mask'.push (← if i = 0 then pure (mask.getD 0 0)
      else clamp (← add (mask.getD i 0) (pos'.getD i 0)) 0 1)
  stateOutput "mask" mask'
  output "tok" #[t]
  output "record" #[f, fed, draw.getD 0 0, invT.getD 0 0]

/-- The cycle program and its layout. -/
structure CStep where
  prog : Prog
  /-- Input segments in program order. -/
  ins : Array (String × Nat)
  /-- State segments: their input registers. -/
  stateIn : Array (String × Regs)
  outs : Array (String × Regs)
  bnds : Array Bnd
  closed : Bool
  err : Option String

def cycleProg (cfg : Cfg) (seed : UInt64) : CStep :=
  let st := ((build cfg).run { rng := seed }).2
  let closed := st.stateIn.all fun (name, regs) =>
    match st.outs.find? (·.1 == name) with
    | some (_, outs) =>
      outs.size == regs.size && (Array.range regs.size).all fun i =>
        let bi := st.bnds.getD (regs.getD i 0) (0, 0)
        let bo := st.bnds.getD (outs.getD i 0) (0, 0)
        decide (bi.1 ≤ bo.1 ∧ bo.2 ≤ bi.2)
    | none => false
  { prog := { tables := st.tables, code := st.code, outs := st.outs.flatMap (·.2) }
    ins := st.ins, stateIn := st.stateIn, outs := st.outs, bnds := st.bnds, closed, err := st.err }

/-! ## The transcript -/

/-- Domain byte of a transcript block. -/
def domain : Nat := 0x1c

/-- The block absorbing `record` after the transcript `T`: limbs `0..3` are `T`, then the
record, then the domain byte; the last limb of a 168-byte rate carries the final bit. -/
def block (T record : Array (BitVec 64)) : Array (BitVec 64) :=
  (Array.range 25).map fun j =>
    if j < 4 then T.getD j 0
    else if j < 4 + record.size then record.getD (j - 4) 0
    else (if j = 4 + record.size then BitVec.ofNat 64 domain else 0) ^^^
      (if j = 20 then BitVec.ofNat 64 (2 ^ 63) else 0)

/-- `Keccak-p[1600, 12]` on an array of 25 limbs, a round at a time. -/
def p12 (s : Array (BitVec 64)) : Array (BitVec 64) :=
  (List.range 12).foldl (fun st k => (Array.range 25).map fun i =>
    keccakRoundBV (rc12 k) (fun j => st.getD j 0) i) s

/-- One transcript step. -/
def absorb (T record : Array (BitVec 64)) : Array (BitVec 64) := (p12 (block T record)).extract 0 4

/-! ## The circuit -/

open Dsig.Infer.Words

structure Circuit where
  slab : SlabCircuit
  /-- State words, the transcript included. -/
  state : Nat
  /-- Public inputs after the state. -/
  given : Nat
  /-- Computed words published after them. -/
  published : Nat
  /-- The registered first state. -/
  initial : Array (BitVec 64)
  err : Option String

def circuit (cs : CStep) : Circuit := Id.run do
  let low := lower cs.prog 4
  let tIn := #[0, 1, 2, 3]
  let wordAt := fun (r : Nat) => match low.locs.getD r (.const 0) with
    | .word i => i
    | .const _ => 0
  -- Input words by segment, in program order.
  let mut segWords : Array (String × Array Nat) := #[]
  let mut off := 0
  for (name, n) in cs.ins do
    segWords := segWords.push (name, low.ins.extract off (off + n))
    off := off + n
  let stateIns := cs.stateIn.flatMap fun (_, regs) => regs.map wordAt
  let pubIns := (segWords.filter fun s => !s.1.startsWith "state:").flatMap (·.2)
  let outRegs := fun (name : String) => ((cs.outs.find? (·.1 == name)).map (·.2)).getD #[]
  let finish : LM (Array Nat × Array Nat × Nat) := do
    let copy := fun (r : Nat) => do defn (← getLoc r).lin
    let stateOuts ← (cs.stateIn.flatMap fun (name, _) => outRegs name).mapM copy
    let tok ← (outRegs "tok").mapM copy
    let record ← (outRegs "record").mapM getLoc
    let base := (← get).next
    modify fun s => { s with next := base + 325 }
    let limbs := block (tIn.map fun _ => 0) (record.map fun _ => 0)
    for j in [0:25] do
      let l : SlabLin :=
        if j < 4 then lw (tIn.getD j 0)
        else if j < 4 + record.size then (record.getD (j - 4) (.const 0)).lin
        else lc (limbs.getD j 0)
      emit (SlabAndRow.eqLin (lw (base + j)) l)
    for r in emitTurboShake12OneBlock base do
      emit r
    pure (stateOuts, tok, base)
  let ((stateOuts, tok, base), fin) := finish.run low
  let tOut := (Array.range 4).map (base + 300 + ·)
  let pubIo := stateIns ++ tIn ++ pubIns ++ tok ++ stateOuts ++ tOut
  let initial := cs.stateIn.flatMap fun (name, regs) =>
    if name == "state:pos" || name == "state:mask" then regs.mapIdx fun i _ => if i = 0 then 1#64 else 0
    else regs.map fun _ => 0
  let consistent := stateIns.size == stateOuts.size && tok.size == 1
  { slab := { numWords := fin.next, pubIoWords := pubIo.toList, andRows := fin.rows.toList }
    state := stateIns.size + 4
    given := pubIns.size
    published := tok.size
    initial := initial ++ #[0, 0, 0, 0]
    err := fin.err <|> (if consistent then none else some "state or token ports are malformed") }

/-! ## The known-answer session -/

/-- The program's inputs in program order, from values by segment name. -/
def inputsOf (cs : CStep) (vals : String → Array Int) : List Int :=
  cs.ins.toList.flatMap fun (name, n) => (vals name).toList ++ List.replicate (n - (vals name).size) 0

/-- A session of the cycle program: prompt tokens `prompt`, then `n` sampled, each step's draw
as `Dsig.Infer.chain` gives it. Returns the per-step draws, the sampled tokens (from the last
prompt step on) and the transcript at the end. -/
def session (cs : CStep) (invT : Int) (prompt : List Nat) (draws : List Int) :
    Array Int × List Nat × Array (BitVec 64) := Id.run do
  let k := prompt.length
  let steps := k + draws.length - 1
  let mut state : Array (String × Array Int) := cs.stateIn.map fun (name, regs) =>
    (name, if name == "state:pos" || name == "state:mask" then regs.mapIdx (fun i _ => if i = 0 then 1 else 0)
      else regs.map fun _ => 0)
  let mut T : Array (BitVec 64) := #[0, 0, 0, 0]
  let mut stepDraws : Array Int := #[]
  let mut toks : List Nat := []
  for t in [0:steps] do
    let draw : Int := if k ≤ t + 1 then draws.getD (t + 1 - k) 0 else 0
    stepDraws := stepDraws.push draw
    let vals := fun (name : String) =>
      if name == "forced" then #[if t < k then 1 else 0]
      else if name == "prompt" then #[if t < k then (prompt.getD t 0 : Int) else 0]
      else if name == "draw" then #[draw]
      else if name == "invT" then #[invT]
      else ((state.find? (·.1 == name)).map (·.2)).getD #[]
    let regs := cs.prog.regs (inputsOf cs vals)
    let outv := fun (name : String) => ((cs.outs.find? (·.1 == name)).map fun (_, rs) =>
      rs.map fun r => regs.getD r 0).getD #[]
    state := state.map fun (name, _) => (name, outv name)
    T := absorb T ((outv "record").map bv)
    if k ≤ t + 1 then toks := toks ++ [((outv "tok").getD 0 0).toNat]
  (stepDraws, toks, T)

/-! ## The emitted files -/

def u32le (v : Nat) (b : ByteArray) : ByteArray :=
  b.push (UInt8.ofNat v) |>.push (UInt8.ofNat (v >>> 8)) |>.push (UInt8.ofNat (v >>> 16))
    |>.push (UInt8.ofNat (v >>> 24))

def u64le (w : BitVec 64) (b : ByteArray) : ByteArray :=
  u32le (w.toNat % 2 ^ 32) b |> u32le (w.toNat / 2 ^ 32)

/-- The ports file `INFC` v1 beside the circuit, little-endian `u32`s: magic, version, the state,
public-input and published word counts, the first state (`u64` each); then a known-answer
session: `invT`, the prompt length and tokens, the step count and each step's draw (`u64`),
the sampled token count and tokens, and the final transcript (four `u64`). -/
def portsBytes (c : Circuit) (invT : Int) (prompt : List Nat) (draws : Array Int) (toks : List Nat)
    (T : Array (BitVec 64)) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  b := u32le 0x43464E49 b
  b := u32le 1 b
  b := u32le c.state b
  b := u32le c.given b
  b := u32le c.published b
  for w in c.initial do b := u64le w b
  b := u32le invT.toNat b
  b := u32le prompt.length b
  for p in prompt do b := u32le p b
  b := u32le draws.size b
  for d in draws do b := u64le (bv d) b
  b := u32le toks.length b
  for t in toks do b := u32le t b
  for w in T do b := u64le w b
  return b

structure Emitted where
  slbc : ByteArray
  ports : ByteArray
  checks : List (String × Bool)
  report : List String

def emitted (cfg : Cfg) (seed : UInt64) (k n : Nat) : Emitted :=
  let cs := cycleProg cfg seed
  let c := circuit cs
  let kt := kat cfg k n
  let (draws, toks, T) := session cs kt.invT kt.prompt kt.draws
  let step := stepProg cfg seed
  let ref := Dsig.Infer.session step kt.invT kt.prompt kt.draws
  { slbc := encodeSlabCircuitSlbc c.slab
    ports := portsBytes c kt.invT kt.prompt draws toks T
    checks :=
      [("cycle program", cs.err.isNone && cs.prog.ok && cs.closed),
       ("lowering", c.err.isNone),
       ("the cycle session gives the step program's session", toks == ref && toks.length == n)]
    report :=
      [s!"cycle step: instrs={cs.prog.code.size} words={c.slab.numWords} rows={c.slab.andRows.length} state={c.state} public_in={c.given} published={c.published}",
       s!"kat: prompt={kt.prompt} draws={draws} tokens={toks} reference={ref}",
       s!"errors: program={cs.err} lowering={c.err}"] }

end Dsig.Infer.Cycle

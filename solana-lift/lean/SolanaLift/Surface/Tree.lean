-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Ir

/-!
# Terms over the machine's registers, and their allocation

An `A` has the shape of a `T`, with sBPF instructions on registers in the place of instructions on variables.
`T.alloc φ` makes it, where `φ` says which register or stack word holds each variable. Nothing is assumed of `φ`, nor of
`Ins.code`, which chooses the instructions: `Ins.checks` goes through them with what is known to be in each place (`Held`)
and accepts them when the result, and everything read later, is where `φ` says. An instruction whose result nobody reads
is left out.
-/

namespace SolanaLift.Surface
open Trjitt.Sbpf

set_option autoImplicit false

inductive Src where
  | reg (r : Reg)
  | imm (i : Int32)
  deriving Repr, DecidableEq, Inhabited

inductive A where
  | ops (is : List Insn) (k : A)
  | jcc (op : JmpCond) (r : Reg) (s : Src) (t e : A)
  | jmp (j : Nat)
  | join (b k : A)
  | loop (b : A)
  | fail (c : Nat)
  | exit
  /-- A function of the runtime on the first `n` argument registers. -/
  | sys (f : UInt32) (n : Nat) (k : A)
  deriving Repr, Inhabited

inductive Loc where
  | reg (r : Reg)
  /-- The `i`-th word below the end of the stack frame. -/
  | slot (i : Nat)
  deriving Repr, DecidableEq, Inhabited

abbrev Alloc := Var → Loc

def toImm (c : UInt64) : Int32 := Int32.ofInt (Int64.ofUInt64 c).toInt
def fits (c : UInt64) : Bool := decide (sext32To64 (toImm c) = c)

abbrev rFp : Reg := 10
def slotOff (i : Nat) : Int16 := Int16.ofInt (-(8 * (i + 1) : Nat))

def slotLd (r : Reg) (i : Nat) : Insn := .ldx .b8 r rFp (slotOff i)
def slotSt (i : Nat) (r : Reg) : Insn := .stx .b8 rFp r (slotOff i)

def constInto (r : Reg) (c : UInt64) : Insn := if fits c then .alu64Imm .mov r (toImm c) else .lddw r c

/-- A register that holds none of `vs` and is none of `rs`. -/
def scratch (φ : Alloc) (vs : List Var) (rs : List Reg) (at_ : Nat := 0) : Option Reg :=
  let l : List Reg := [0, 2, 3, 4, 5, 6, 7, 8, 9, 1]
  (l.drop (at_ % 10) ++ l.take (at_ % 10)).find? fun r => !rs.contains r && vs.all fun v => decide (φ v ≠ .reg r)

/-- Code after which a register holds the operand: its own, or `s`. -/
def fetch (φ : Alloc) (s : Reg) : Opd → List Insn × Reg
  | .v x => match φ x with
    | .reg r => ([], r)
    | .slot i => ([slotLd s i], s)
  | .k c => ([constInto s c], s)

/-- Code that brings the operand into `r`. -/
def bring (φ : Alloc) (r : Reg) : Opd → List Insn
  | .v x => match φ x with
    | .reg q => if q = r then [] else [.alu64Reg .mov r q]
    | .slot i => [slotLd r i]
  | .k c => [constInto r c]

/-- `Opd` is held in a register or an instruction, not in the stack. -/
def Opd.inReg (φ : Alloc) : Opd → Bool
  | .v x => match φ x with | .reg _ => true | .slot _ => false
  | .k _ => false

/-- The number of the operand's word of the stack; what a scratch register is chosen by. -/
def Opd.slotNo (φ : Alloc) : Opd → Nat
  | .v x => match φ x with | .reg _ => 0 | .slot i => i + 1
  | .k _ => 0

/-- The operand is a variable that is kept there. -/
def Opd.isAt (φ : Alloc) (l : Loc) : Opd → Bool
  | .v x => decide (φ x = l)
  | .k _ => false

def Op.alu : Op → AluOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod | .and => .and | .or => .or | .xor => .xor
  | .lsh => .lsh | .rsh => .rsh | .arsh => .arsh | .lo32 => .mov

/-- `r := r op b`; `s` is free. -/
def opInto (φ : Alloc) (r s : Reg) (op : Op) (b : Opd) : List Insn :=
  match op, b with
  | .lo32, _ => [.alu32Imm .and r (-1)]
  | op, .k c => if fits c then [.alu64Imm op.alu r (toImm c)] else [.lddw s c, .alu64Reg op.alu r s]
  | op, .v y => match φ y with
    | .reg q => [.alu64Reg op.alu r q]
    | .slot i => [slotLd s i, .alu64Reg op.alu r s]

def addVars (l : List Var) (vs : List Var) : List Var := vs.foldl (fun l v => if l.contains v then l else v :: l) l

/-- The instruction may be left out when nobody reads its result. -/
def Ins.idle : Ins → Bool
  | .mov .. => true
  | .bin _ op _ b => match op with
    | .div | .mod => (match b with | .k c => c != 0 | _ => false)
    | _ => true
  | _ => false

/-- Is `r` free for the result `x`: no other variable read later is there. -/
def clear (φ : Alloc) (out : List Var) (x : Var) (r : Reg) : Bool := out.all fun y => y == x || decide (φ y ≠ .reg r)

def width (w : MemWidth) (o : Nat) : Bool := decide (o < 32768) && (match w with | _ => true)

/-- Where to compute `x`, and what stores it afterwards. -/
def target (φ : Alloc) (out : List Var) (x : Var) (avoid : List Reg) : Option (Reg × List Insn) :=
  if out.contains x then match φ x with
    | .reg r => if r < 10 && clear φ out x r then some (r, []) else none
    | .slot i => if out.all fun y => y == x || decide (φ y ≠ .slot i) then (scratch φ out avoid (i + 1)).map fun r => (r, [slotSt i r]) else none
  else (scratch φ out avoid).map fun r => (r, [])

def Opd.regs (φ : Alloc) : Opd → List Reg
  | .v x => match φ x with | .reg r => [r] | .slot _ => []
  | .k _ => []

/-- `args` into `r`, `r + 1` and so on; none of them is in a register written before it is read. -/
def argCode (φ : Alloc) : Nat → List Opd → List Insn
  | _, [] => []
  | r, a :: as => bring φ (.ofNat r) a ++ argCode φ (r + 1) as

def argOk (φ : Alloc) : Nat → List Opd → Bool
  | _, [] => true
  | r, _ :: as => as.all (fun b => !(b.regs φ).contains (.ofNat r)) && argOk φ (r + 1) as

/-- The code of `i`, where `out` is read after it. -/
def Ins.code (φ : Alloc) (out : List Var) (i : Ins) : Option (List Insn) :=
  if i.dest.any (fun x => decide (x < 3)) then none else
  match i with
  | .mov x a =>
    if !out.contains x then some []
    else match φ x with
      | .reg r =>
        if r < 10 && out.all (fun y => y == x || decide (φ y ≠ .reg r) || (decide (a = .v y))) then some (bring φ r a) else none
      | .slot i =>
        if out.all (fun y => y == x || decide (φ y ≠ .slot i) || decide (a = .v y)) then
          if a.isAt φ (.slot i) then some []
          else if a.inReg φ then some ((fetch φ 0 a).1 ++ [slotSt i (fetch φ 0 a).2])
          else (scratch φ out [] (a.slotNo φ)).map fun s => (fetch φ s a).1 ++ [slotSt i (fetch φ s a).2]
        else none
  | .bin x op a b =>
    if !out.contains x && i.idle then some []
    else
      (target φ out x (a.regs φ ++ b.regs φ)).bind fun (r, post) =>
      let s := (scratch φ (addVars out b.vars) (r :: a.regs φ) (b.slotNo φ + a.slotNo φ)).getD 0
      -- The second operand is where the result goes: compute beside it.
      let apart := (scratch φ (addVars out b.vars) (r :: a.regs φ) (b.slotNo φ + a.slotNo φ)).map fun s => bring φ s a ++ opInto φ s s op b ++ [.alu64Reg .mov r s] ++ post
      let needs := match b with
        | .k c => op != .lo32 && !fits c
        | .v _ => op != .lo32 && !b.inReg φ
      if needs && (scratch φ (addVars out b.vars) (r :: a.regs φ) (b.slotNo φ + a.slotNo φ)).isNone then none
      else if op == .lo32 || !(b.regs φ).contains r then some (bring φ r a ++ opInto φ r s op b ++ post)
      else if (a.regs φ).contains r then some (opInto φ r s op b ++ post)
      else if op == .add || op == .mul || op == .and || op == .or || op == .xor then
        match a with
        | .k c => if fits c then some (opInto φ r s op a ++ post) else none
        | .v _ => if a.inReg φ || (scratch φ (addVars out b.vars) (r :: a.regs φ) (b.slotNo φ + a.slotNo φ)).isSome then some (opInto φ r s op a ++ post) else none
      else if op == .sub then
        match a with
        | .k c => if fits c then some ([.alu64Imm .neg r 0, .alu64Imm .add r (toImm c)] ++ post) else none
        | _ => apart
      else apart
  | .ld x w b o =>
    if o < 32768 then
      (target φ out x []).bind fun (r, post) =>
      match φ b with
      | .reg q => some ([.ldx w r q (.ofNat o)] ++ post)
      | .slot i => some ([slotLd r i, .ldx w r r (.ofNat o)] ++ post)
    else none
  | .st w b o a =>
    if o < 32768 then match φ b with
      | .slot _ => none
      | .reg q => match a with
        | .k c => if fits c then some [.stImm w q (.ofNat o) (toImm c)]
            else (scratch φ out [q]).map fun s => [.lddw s c, .stx w q s (.ofNat o)]
        | .v y => match φ y with
          | .reg r => some [.stx w q r (.ofNat o)]
          | .slot i => (scratch φ out [q] (i + 1)).map fun s => [slotLd s i, .stx w q s (.ofNat o)]
    else none
  | _ => none

/-- What is read from before `i` on, when `out` is read after it. -/
def Ins.live (out : List Var) (i : Ins) : List Var :=
  match i.dest with
  | some x => if !out.contains x && i.idle then out else addVars (out.filter fun y => y != x) i.uses
  | none => addVars out i.uses

/-- What is read from the start of the term on; `L` says it for the labels. -/
def T.live : T → List (List Var) → List Var
  | .ins i k, L => i.live (k.live L)
  | .ite c t e, L => addVars (addVars (t.live L) (e.live L)) c.uses
  | .jmp j, L => L.getD j []
  | .join b k, L => k.live (b.live L :: L)
  | .loop b, L => b.live (b.live (b.live ([] :: L) :: L) :: L)
  | .acc z, _ => if z then [vZ] else []
  | .fail _, _ => []
  | .sure _ k, L => k.live L

/-! ## Checking the code of an instruction -/

/-- What a place is known to hold: an operand, its negative, or the result of the instruction. -/
inductive Sym where
  | is (a : Opd)
  | neg (a : Opd)
  | new
  deriving Repr, DecidableEq, Inhabited

abbrev Held := List (Loc × Sym)

/-- The instruction's result is `op a b`: `a` is in the register, `b` is the other side. -/
def Ins.isOp (i : Ins) (o : AluOp) (a b : Sym) : Bool :=
  match i with
  | .bin _ op x y =>
    decide (op ≠ .lo32) && ((decide (op.alu = o) && a == .is x && b == .is y) ||
      (decide (op.alu = o) && (op == .add || op == .mul || op == .and || op == .or || op == .xor) && a == .is y && b == .is x) ||
      (op == .sub && decide (o = .add) && a == .neg y && b == .is x))
  | _ => false

/-- The slot at this offset from the end of the frame. -/
def slotAt (o : Int16) : Option Nat :=
  let i := ((-o.toInt) / 8 - 1).toNat
  if i < 64 ∧ slotOff i = o then some i else none

def Held.drop (K : Held) (l : Loc) : Held := K.filter fun p => p.1 != l

/-- `r` gets what each of the facts `f` picks. -/
def Held.into (K : Held) (l : Loc) (ss : List Sym) : Held := ss.map (fun s => (l, s)) ++ K.drop l

def Held.at_ (K : Held) (l : Loc) : List Sym := K.filterMap fun p => if p.1 = l then some p.2 else none

/-- One machine instruction of the code of `i`. The flag says that the result has been computed or the store made, which
is to happen once. -/
def Ins.track (i : Ins) (s : Bool) (m : Insn) (K : Held) (did : Bool) : Option (Held × Bool) :=
  match m with
  | .alu64Reg .mov d r => if d < 10 ∧ r < 11 then some (K.into (.reg d) (K.at_ (.reg r)), did) else none
  | .alu64Imm .mov d c => if d < 10 then some (K.into (.reg d) [.is (.k (sext32To64 c))], did) else none
  | .lddw d c => if d < 10 then some (K.into (.reg d) [.is (.k c)], did) else none
  | .alu64Imm .neg d _ =>
    if d < 10 then some (K.into (.reg d) ((K.at_ (.reg d)).filterMap fun s => match s with | .is a => some (.neg a) | _ => none), did) else none
  | .alu64Reg o d r =>
    if d < 10 ∧ r < 11 ∧ did = false ∧ (K.at_ (.reg d)).any (fun a => (K.at_ (.reg r)).any fun b => i.isOp o a b) then
      some (K.into (.reg d) [.new], true) else none
  | .alu64Imm o d c =>
    if d < 10 ∧ did = false ∧ (K.at_ (.reg d)).any (fun a => i.isOp o a (.is (.k (sext32To64 c)))) then
      some (K.into (.reg d) [.new], true) else none
  | .alu32Imm .and d c =>
    match i with
    | .bin _ .lo32 a _ => if d < 10 ∧ c = -1 ∧ did = false ∧ (K.at_ (.reg d)).contains (.is a) then some (K.into (.reg d) [.new], true) else none
    | _ => none
  | .ldx w d r o =>
    if r = rFp ∧ w = .b8 ∧ s = true then
      match slotAt o with
      | some n => if d < 10 then some (K.into (.reg d) (K.at_ (.slot n)), did) else none
      | none => none
    else match i with
      | .ld _ w' b o' => if d < 10 ∧ r < 11 ∧ did = false ∧ w = w' ∧ o = .ofNat o' ∧ o' < 32768 ∧ (s = true → b = vIn) ∧ (K.at_ (.reg r)).contains (.is (.v b)) then
          some (K.into (.reg d) [.new], true) else none
      | _ => none
  | .stx w q r o =>
    if q = rFp ∧ w = .b8 ∧ s = true then
      match slotAt o with
      | some n => if r < 11 then some (K.into (.slot n) (K.at_ (.reg r)), did) else none
      | none => none
    else match i with
      | .st w' b o' a => if q < 11 ∧ r < 11 ∧ did = false ∧ w = w' ∧ o = .ofNat o' ∧ o' < 32768 ∧ (s = true → b = vIn) ∧
            (K.at_ (.reg q)).contains (.is (.v b)) ∧ (K.at_ (.reg r)).contains (.is a) then some (K, true) else none
      | _ => none
  | .stImm w q o c =>
    match i with
    | .st w' b o' a => if q < 11 ∧ did = false ∧ w = w' ∧ o = .ofNat o' ∧ o' < 32768 ∧ (s = true → b = vIn) ∧
          (K.at_ (.reg q)).contains (.is (.v b)) ∧ a = .k (sext32To64 c) then some (K, true) else none
    | _ => none
  | _ => none

def Ins.tracks (i : Ins) (s : Bool) : List Insn → Held → Bool → Option (Held × Bool)
  | [], K, did => some (K, did)
  | m :: ms, K, did => (i.track s m K did).bind fun (K, did) => i.tracks s ms K did

/-- The variables where `φ` says. -/
def held (φ : Alloc) (vs : List Var) : Held := vs.map fun x => (φ x, .is (.v x))

/-- Everything read later is in its place; `x` is the variable with the new value. -/
def Held.has (φ : Alloc) (K : Held) (out : List Var) (x : Option Var) (now : Sym) : Bool :=
  out.all fun y => if x = some y then K.contains (φ y, now) else K.contains (φ y, .is (.v y))

/-- The instructions that `Ins.checks` can accept. -/
def Ins.plain : Ins → Bool
  | .mov .. | .bin .. | .ld .. | .st .. => true
  | _ => false

/-- The code does what the instruction does. A copy has its result from the start. -/
def Ins.checks (φ : Alloc) (s : Bool) (out : List Var) (i : Ins) (ms : List Insn) : Bool :=
  i.plain && i.dest.all (fun x => decide (3 ≤ x)) &&
  match i.tracks s ms (held φ (i.live out)) false with
  | none => false
  | some (K, did) => match i with
    | .mov x a => K.has φ out (some x) (.is a)
    | i => (did || (i.idle && i.dest.all fun x => !out.contains x)) && K.has φ out i.dest .new

/-- `ops`, with those that come after it. -/
def A.pre (is : List Insn) (k : A) : A :=
  match is, k with
  | [], k => k
  | is, .ops js k => .ops (is ++ js) k
  | is, k => .ops is k

/-- The code that puts the two sides of a condition into registers, and these. -/
def Cond.code (φ : Alloc) (vs : List Var) (c : Cond) : Option (List Insn × Reg × Src) :=
  let s := (scratch φ vs [] (c.a.slotNo φ)).getD 0
  let (ca, ra) := fetch φ s c.a
  match c.b with
  | .k n =>
    if fits n then some (ca, ra, .imm (toImm n))
    else (scratch φ vs [ra]).map fun s' => (ca ++ [.lddw s' n], ra, .reg s')
  | .v y => match φ y with
    | .reg q => some (ca, ra, .reg q)
    | .slot i => (scratch φ vs [ra] (i + 1)).map fun s' => (ca ++ [slotLd s' i], ra, .reg s')

def Src.held (K : Held) (a : Opd) : Src → Bool
  | .reg q => decide (q < 11) && K.contains (.reg q, .is a)
  | .imm i => decide (a = .k (sext32To64 i))

/-- The arguments of a function of the runtime: the register each goes to is read by no later one. -/
def argCode' (φ : Alloc) (as : List Opd) : List Insn := argCode φ 1 as

/-- The first registers from `r` on hold the arguments. -/
def argsHeld (K : Held) : Nat → List Opd → Bool
  | _, [] => true
  | r, a :: as => K.contains (.reg (.ofNat r), .is a) && argsHeld K (r + 1) as

/-- `L`: what is read at each label. `s`: some variables are in the stack. The result comes with what is read from its
start on. -/
def T.alloc (φ : Alloc) (s : Bool) : T → List (List Var) → Option (A × List Var)
  | .ins i k, L => (k.alloc φ s L).bind fun (k, out) =>
    let inn := i.live out
    match i with
    | .sys x f as =>
      -- Its pointers may be to the stack, so nothing else is kept there.
      if s = false ∧ as.length ≤ 5 ∧ 3 ≤ x then
        let pre := argCode φ 1 as
        let post : List Insn := if out.contains x then bring (fun _ => .reg 0) (match φ x with | .reg r => r | _ => 0) (.v x) else []
        match i.tracks s pre (held φ inn) false with
        | some (K, false) =>
          if argsHeld K 1 as then
            match i.tracks s post ((.reg 0, .new) :: K.filter fun p => match p.1 with | .reg r => r != 0 | _ => false) true with
            | some (K, _) => if K.has φ out (some x) .new then some (.pre pre (.sys f as.length (.pre post k)), inn) else none
            | none => none
          else none
        | _ => none
      else none
    | i => (i.code φ out).bind fun ms => if i.checks φ s out ms then some (.pre ms k, inn) else none
  | .ite c t e, L =>
    (t.alloc φ s L).bind fun (t, lt) => (e.alloc φ s L).bind fun (e, le) =>
    let out := addVars lt le
    let inn := addVars out c.uses
    (c.code φ inn).bind fun (ms, r, q) =>
    -- as for a copy: code that only moves
    match (Ins.mov 3 (.k 0)).tracks s ms (held φ inn) false with
    | some (K, _) => if r < 11 ∧ K.contains (.reg r, .is c.a) ∧ q.held K c.b ∧ K.has φ out none .new then some (.pre ms (.jcc c.op r q t e), inn) else none
    | none => none
  | .jmp j, L => (L[j]?).map fun l => (.jmp j, l)
  | .join b k, L => (b.alloc φ s L).bind fun (b, lb) => (k.alloc φ s (lb :: L)).map fun (k, lk) => (.join b k, lk)
  | .loop b, L =>
    let l := b.live (b.live (b.live ([] :: L) :: L) :: L)
    (b.alloc φ s (l :: L)).bind fun (b, lb) => if lb.all l.contains then some (.loop b, l) else none
  | .acc z, _ =>
    if z then if φ vZ = .reg 0 then some (.exit, [vZ]) else none
    else some (.ops [.alu64Imm .mov 0 0] .exit, [])
  | .fail c, _ => some (.fail c, [])
  | .sure .., _ => none

/-! ## Words of the stack that a register still holds -/

/-- The register and the word of the stack an instruction loads. -/
def isLd : Insn → Option (Reg × Int16)
  | .ldx .b8 r q o => if q = rFp ∧ r ≠ rFp then some (r, o) else none
  | _ => none

def isSt : Insn → Option (Reg × Int16)
  | .stx .b8 q r o => if q = rFp then some (r, o) else none
  | _ => none

/-- The register an instruction writes, for those that write no memory and call nothing. -/
def writes : Insn → Option Reg
  | .alu64Imm _ d _ | .alu64Reg _ d _ | .alu32Imm _ d _ | .alu32Reg _ d _ | .lddw d _ | .ldx _ d _ _ => some d
  | _ => none

/-- `H` says which registers hold which words of the stack. A load of a word into the register that holds it is left out. -/
def tidyOps : List Insn → List (Reg × Int16) → List Insn × List (Reg × Int16)
  | [], H => ([], H)
  | i :: is, H =>
    match isLd i with
    | some p =>
      if H.contains p then tidyOps is H
      else let (js, H) := tidyOps is (p :: H.filter fun q => q.1 != p.1); (i :: js, H)
    | none => match isSt i with
      | some p => let (js, H) := tidyOps is (p :: H.filter fun q => decide (q.2.toInt + 8 ≤ p.2.toInt ∨ p.2.toInt + 8 ≤ q.2.toInt)); (i :: js, H)
      | none => match writes i with
        | some d => let (js, H) := tidyOps is (if d = rFp then [] else H.filter fun q => q.1 != d); (i :: js, H)
        | none => let (js, H) := tidyOps is []; (i :: js, H)

def A.tidy : A → List (Reg × Int16) → A
  | .ops is k, H => let (js, H) := tidyOps is H; if js.isEmpty then k.tidy H else .ops js (k.tidy H)
  | .jcc c r s t e, H => .jcc c r s (t.tidy H) (e.tidy H)
  | .join b k, H => .join (b.tidy []) (k.tidy H)
  | .loop b, _ => .loop (b.tidy [])
  | .sys f n k, _ => .sys f n (k.tidy [])
  | a, _ => a

/-- The whole program: at its start `r1` is the address of the input, `r0` is zero and `r10` the end of the frame. -/
def T.compile (φ : Alloc) (s : Bool) (t : T) : Option A :=
  (t.alloc φ s []).bind fun (a, l) =>
    if l.all fun x => (x == vIn && φ x == .reg 1) || (x == vZ && φ x == .reg 0) || (x == vFp && φ x == .reg 10) then some a else none

end SolanaLift.Surface

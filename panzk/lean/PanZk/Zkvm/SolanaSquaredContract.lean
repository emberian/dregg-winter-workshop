-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.SemVmBook
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgram
import PanZk.Zkvm.ProofFission.Program

/-!
# A contract with a bounty, as a program whose proof a batch's proof takes in

The account pays its owner's payments and whoever makes its circuit cheaper (`PanZk.ZkLean.ParetoBountyAccount`). Its key names the proofs of
the book here and the hash of its terms, so a closing (`SolanaSquaredClosing`) shows its legs and no committee's word does.

The book is the kernel's (`zkLeanSemBook`, regions `0` to `24`) with six regions after it. One run makes one move:

* `fund` lets anybody add to the principal or the bounty. When principal comes in, the release counter must have room for all the resulting principal.
  It must be a whole number of payments of a size that the circuit in force or the first one accepts next. The bounty is capped by what all the rows in force earn.
* `pay`: the owner takes lamports out of the principal. The gates of the circuit in force, or of the first circuit, are evaluated on the
  wires that the heap has. The two accept the same payments, so an owner who cannot find the wires of a stranger's circuit pays by the first;
* `improve`: the kernel's regions check a derivation of `Ratchets (Step.mk old new) ∧ f = f`, where `f` are the bits of the account that found it. The book counts the rows of
  both circuits itself, and that account is paid for those saved.

**Who agreed.** `pay` and `improve` are done in a transaction of two accounts alone, this one and the owner's or the finder's, and no exit. The digest of the transaction is an output, which the closing
compares with the leg's. The other account's leg is under its own key, so its holder signed for this transaction. A transaction's digest does not say what fee it pays, so whoever makes the batch could give the other
account what it signed for, take more than that from this one, and keep the rest. The salt says it: it is of this account, its commitments before and after, its count and its gain.

**What the heap has.** Constants of the interface by their hashes from cell `dict` on, which the entry checks once; every other region reads them there.
-/

namespace PanZk.Zkvm.SolanaSquared.Contract

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW readD allocD sameD hashD chainM dwAt muxD amountM)
open PanZk.ZkLean.SemVmBook (domLvlNode domExprNode domZoleanPre domZoleanGoal)

set_option autoImplicit false

/-! ## The regions after the kernel's -/

def entryId : Nat := 25
def bitsId : Nat := 26
def indexId : Nat := 27
def measureId : Nat := 28
def evalId : Nat := 29
def finderId : Nat := 30

/-! ## Hashes of terms of the interface -/

/-- The constants, by the numbers that `zklean_ratchet.zlnames` gives them, in the order of their hashes in the heap. -/
inductive K where
  | nil | b0 | b1 | num | zero | succ | circuit | noGates | gates | mul | add | inp | out | wit | lit | step | ratchets | and | eqBits
  deriving DecidableEq, Repr

def K.id : K → Nat
  | .nil => 20 | .b0 => 21 | .b1 => 22 | .num => 25 | .zero => 16 | .succ => 17 | .circuit => 30 | .noGates => 33 | .gates => 34 | .mul => 37 | .add => 38
  | .inp => 41 | .out => 42 | .wit => 43 | .lit => 44 | .step => 27 | .ratchets => 65 | .and => 6 | .eqBits => 1

/-- The constant alone, and the term that the heap has for it: `Eq` is there with the type `Bits` of its two sides. -/
def K.constE (c : K) : PanZk.ZkLean.Expr := .const c.id []
def K.term : K → PanZk.ZkLean.Expr
  | .eqBits => .app (.const 1 [.succ .zero]) (.const 19 [])
  | c => c.constE

/-- Constants without a universe. -/
def plain : List K := [.nil, .b0, .b1, .num, .zero, .succ, .circuit, .noGates, .gates, .mul, .add, .inp, .out, .wit, .lit, .step, .ratchets, .and]
def K.at (c : K) : Nat := if c = .eqBits then plain.length else plain.idxOf c

/-- The cell of the first of them. -/
def dict : Nat := 64

def constK (c : K) : SemM DW := do
  let p ← constW (BitVec.ofNat 64 (dict + 2 * c.at))
  readD p

/-- The hash of an application, neither side of which has a free or a bound variable. -/
def appM (f a : DW) : SemM DW := do
  let p ← hashD f a
  let dom ← constW domExprNode
  let tag ← constW 4#64
  let zero ← constW 0#64
  hashD ⟨dom, tag, p.a, p.b⟩ ⟨p.c, p.d, zero, zero⟩

/-- Check constants without a universe; `none_` is the hash of the empty list of universes. -/
def plainM (expr three zero : W .u64) (none_ : DW) : List K → SemM Unit
  | [] => pure ()
  | c :: l => do
    let i ← constW (BitVec.ofNat 64 c.id)
    let x ← hashD ⟨expr, three, i, zero⟩ none_
    let y ← constK c
    sameD y x
    plainM expr three zero none_ l

/-- Check the constants in the heap. The last is `Eq.{1} Bits`, a term that every named goal has. -/
def dictM : SemM Unit := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let three ← constW 3#64
  let five ← constW 5#64
  let six ← constW 6#64
  let lvl ← constW domLvlNode
  let expr ← constW domExprNode
  let z : DW := ⟨zero, zero, zero, zero⟩
  let none_ ← hashD ⟨lvl, five, zero, zero⟩ z
  plainM expr three zero none_ plain
  -- The universe list `[1]`.
  let l0 ← hashD ⟨lvl, zero, zero, zero⟩ z
  let l1 ← hashD ⟨lvl, one, l0.a, l0.b⟩ ⟨l0.c, l0.d, zero, zero⟩
  let p ← hashD l1 none_
  let us ← hashD ⟨lvl, six, p.a, p.b⟩ ⟨p.c, p.d, zero, zero⟩
  let eq ← constW 1#64
  let e ← hashD ⟨expr, three, eq, one⟩ us
  let bits ← constW 19#64
  let b ← hashD ⟨expr, three, bits, zero⟩ none_
  let x ← appM e b
  let y ← constK .eqBits
  sameD y x

/-- `26`: the hash of a number by its bits, the low one outside. -/
def bitsProg : SemM (W .u64) := do
  let v ← arg0W
  let zero ← constW 0#64
  let self ← constW (BitVec.ofNat 64 bitsId)
  let more ← neZeroW v
  let r ← withGuard more (do
    let h ← shrW v 1
    let t ← readD (← callW self h zero)
    let odd ← bit0W v
    let f ← muxD odd (← constK .b1) (← constK .b0)
    allocD (← appM f t))
  let last ← ~w more
  let e ← withGuard last (do allocD (← constK .nil))
  muxW more (⟨r.id⟩ : W .u64) ⟨e.id⟩

/-- `27`: the hash of a wire's number, which is written in ones. -/
def indexProg : SemM (W .u64) := do
  let k ← arg0W
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 indexId)
  let more ← neZeroW k
  let r ← withGuard more (do
    let j ← k -w one
    let t ← readD (← callW self j zero)
    allocD (← appM (← constK .succ) t))
  let last ← ~w more
  let e ← withGuard last (do allocD (← constK .zero))
  muxW more (⟨r.id⟩ : W .u64) ⟨e.id⟩

/-- A number as the circuits have it. -/
def numM (v : W .u64) : SemM DW := do
  let zero ← constW 0#64
  let k ← constW (BitVec.ofNat 64 bitsId)
  appM (← constK .num) (← readD (← callW k v zero))

/-! ## Gates

A gate has `gateCells` cells: `(1 for a product, 1 if another follows)` and a cell that is not read; the hashes of its three wires; that of the gates after it; what each of the three wires is; and a cell that is not read. -/

def gateCells : Nat := 14

structure GateW where
  product : W .mask
  more : W .mask
  a : DW
  b : DW
  c : DW
  rest : DW

/-- The first gate of the gates whose hash is `gs`, at `p`. If none follows, those after it are none. -/
def gateM (p : W .u64) (gs : DW) : SemM GateW := do
  let h ← consReadW p.toConsPtr
  let one ← constW 1#64
  requireLeW h.1 one
  requireLeW h.2 one
  let product ← bit0W h.1
  let more ← bit0W h.2
  let a ← readD (← addKW p 2#64)
  let b ← readD (← addKW p 4#64)
  let c ← readD (← addKW p 6#64)
  let rest ← readD (← addKW p 8#64)
  let f ← muxD product (← constK .mul) (← constK .add)
  let g ← appM (← appM (← appM f a) b) c
  sameD gs (← appM (← appM (← constK .gates) g) rest)
  let last ← ~w more
  withGuard last (do sameD rest (← constK .noGates))
  pure ⟨product, more, a, b, c, rest⟩

/-- The hash of the wire that a cell `(which, i)` says: `which` is `0` for the count before the row, `1` for the one after, `2` for the private wire `i`, and `3` for the number `i`. -/
def nameM (w : W .u64 × W .u64) : SemM DW := do
  let one ← constW 1#64
  let two ← constW 2#64
  let three ← constW 3#64
  requireLeW w.1 three
  let isIn ← isZeroW w.1
  let isOut ← eqW w.1 one
  let isWit ← eqW w.1 two
  let isLit ← eqW w.1 three
  let hw ← withGuard isWit (do
    let zero ← constW 0#64
    let k ← constW (BitVec.ofNat 64 indexId)
    let r ← callW k w.2 zero
    let i ← readD r
    let f ← constK .wit
    appM f i)
  let hl ← withGuard isLit (do
    let i ← numM w.2
    let f ← constK .lit
    appM f i)
  let hi ← constK .inp
  let ho ← constK .out
  let x ← muxD isWit hw hl
  let y ← muxD isOut ho x
  muxD isIn hi y

/-- The cell at `p` says the wire with the hash `x`. -/
def argM (p : W .u64) (x : DW) : SemM (W .u64 × W .u64) := do
  let w ← consReadW p.toConsPtr
  let y ← nameM w
  sameD x y
  pure w

/-- What the wire of the cell `w` holds, the private wires being in the cells from `ws` on. -/
def valueM (w : W .u64 × W .u64) (before after ws : W .u64) : SemM (W .u64) := do
  let one ← constW 1#64
  let two ← constW 2#64
  let isIn ← isZeroW w.1
  let isOut ← eqW w.1 one
  let isWit ← eqW w.1 two
  let v ← withGuard isWit (do
    let q ← ws +w w.2
    let c ← consReadW q.toConsPtr
    pure c.1)
  let x ← muxW isWit v w.2
  let y ← muxW isOut after x
  muxW isIn before y

/-- `28`: the rows that one row of a circuit costs, one for a product and two for a sum. Carried are the hash of the gates left and the count. Every wire is one that a circuit
can have, so whoever has the gates has the circuit. -/
def measureProg : SemM (W .u64) := do
  let p ← arg0W
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let n ← carryInW 4
  let g ← gateM p (dwAt 2)
  let _ ← argM (← addKW p 10#64) g.a
  let _ ← argM (← addKW p 11#64) g.b
  let _ ← argM (← addKW p 12#64) g.c
  let n' ← n +w (← muxW g.product one two)
  amountM n'
  let r ← withGuard g.more (do
    let self ← constW (BitVec.ofNat 64 measureId)
    callNextW self (← addKW p (BitVec.ofNat 64 gateCells)) zero (g.rest.wires ++ [n']))
  muxW g.more r n'

/-- `29`: one gate of one row. Carried are the hash of the gates left in the row, that of all gates, the counts before the row and after it, where the row's private wires are, where the gates begin,
the rows left with this one, and the count that the last has to end at. `arg1` is the cell with the next row's `(wires, count after it)`. -/
def evalProg : SemM (W .u64) := do
  let p ← arg0W
  let q ← arg1W
  let zero ← constW 0#64
  let one ← constW 1#64
  let all : DW := dwAt 6
  let before ← carryInW 8
  let after ← carryInW 9
  let ws ← carryInW 10
  let first ← carryInW 11
  let rows ← carryInW 12
  let target ← carryInW 13
  let g ← gateM p (dwAt 2)
  let a ← valueM (← argM (← addKW p 10#64) g.a) before after ws
  let b ← valueM (← argM (← addKW p 11#64) g.b) before after ws
  let c ← valueM (← argM (← addKW p 12#64) g.c) before after ws
  withGuard g.product (do
    let m ← ProofFission.Book.mulW a b
    requireEqW m.2 zero
    requireEqW m.1 c)
  let sum ← ~w g.product
  withGuard sum (do
    let s ← a +w b
    requireLeW a s
    requireEqW s c)
  let self ← constW (BitVec.ofNat 64 evalId)
  let r ← withGuard g.more (do
    callNextW self (← addKW p (BitVec.ofNat 64 gateCells)) q (g.rest.wires ++ all.wires ++ [before, after, ws, first, rows, target]))
  let last ← ~w g.more
  let left ← rows -w one
  let again ← neZeroW left
  let r' ← withGuard last (do
    let r' ← withGuard again (do
      let n ← consReadW q.toConsPtr
      callW self first (← addKW q 1#64) (all.wires ++ all.wires ++ [after, n.2, n.1, first, left, target]))
    let done ← ~w again
    withGuard done (requireEqW after target)
    pure r')
  muxW g.more r r'

/-- `30`: the hash of the bits of an account, the low one outside; `arg0` bits of `x` are left. -/
def finderProg : SemM (W .u64) := do
  let n ← arg0W
  let x : DW := dwAt 2
  let zero ← constW 0#64
  let one ← constW 1#64
  let more ← neZeroW n
  let r ← withGuard more (do
    let a ← (← shrW x.a 1) ||w (← shlW x.b 63)
    let b ← (← shrW x.b 1) ||w (← shlW x.c 63)
    let c ← (← shrW x.c 1) ||w (← shlW x.d 63)
    let d ← shrW x.d 1
    let self ← constW (BitVec.ofNat 64 finderId)
    let t ← readD (← callW self (← n -w one) zero [a, b, c, d])
    let odd ← bit0W x.a
    let f ← muxD odd (← constK .b1) (← constK .b0)
    allocD (← appM f t))
  let last ← ~w more
  let e ← withGuard last (do allocD (← constK .nil))
  muxW more (⟨r.id⟩ : W .u64) ⟨e.id⟩

/-! ## The entry -/

/-- A circuit of `rows` rows with the gates at `p`, whose hash is `gs`. -/
def circuitM (rows : W .u64) (gs : DW) : SemM DW := do appM (← appM (← constK .circuit) (← numM rows)) gs

/-- The rows that such a circuit costs in all. -/
def costM (p rows : W .u64) (gs : DW) : SemM (W .u64) := do
  let zero ← constW 0#64
  let k ← constW (BitVec.ofNat 64 measureId)
  let n ← callW k p zero (gs.wires ++ [zero])
  let m ← ProofFission.Book.mulW n rows
  requireEqW m.2 zero
  pure m.1

/-- The settled root of a closed derivation of the goal with the hash `goal` in the environment whose root is `er` (with `e4`, `e5` and its depth), and that the kernel's root region returns it. -/
def derivedM (hdr : W .u64) (er : DW) (e4 e5 depth : W .u64) (goal : DW) : SemM Unit := do
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let root ← readD (← callW zero hdr zero)
  let dg ← constW domZoleanGoal
  let dg' ← constW (domZoleanGoal ^^^ 1#64)
  let hi ← hashD ⟨dg', goal.a, goal.b, goal.c⟩ ⟨goal.d, zero, zero, zero⟩
  let dp ← constW domZoleanPre
  let p ← hashD ⟨dp, er.a, er.b, er.c⟩ ⟨er.d, e4, e5, depth⟩
  let bp ← hashD p z
  let bph ← hashD bp ⟨zero, zero, depth, zero⟩
  let bg ← hashD ⟨dg, goal.a, goal.b, goal.c⟩ ⟨goal.d, hi.a, hi.b, zero⟩
  sameD root (← hashD bph bg)

/-- The first word of the salt that the other account of a move signs: `SSQPORT1`. -/
def portTag : Word := 0x3154524f50515353#64

/-- The gates of the circuit in force, or of the first one if `y` is not zero, accept the counts `before` and `after`, on the wires in the heap. -/
def acceptM (y before after : W .u64) (circuit first new newGates : DW) : SemM Unit := do
  let c ← circuitM new.a newGates
  let byFirst ← neZeroW y
  let c' ← muxD byFirst first circuit
  sameD c c'
  let some_ ← neZeroW new.a
  requireW some_
  let row ← consReadW new.c.toConsPtr
  let k ← constW (BitVec.ofNat 64 evalId)
  let q ← addKW new.c 1#64
  let _ ← callW k new.b q (newGates.wires ++ newGates.wires ++ [before, row.2, row.1, new.b, new.a, after])
  pure ()

/-- A payment of `x` lamports by the circuit in force, or by the first one if `y` is not zero: the owner's account is the other one of the transaction, and the circuit accepts the counts `before` and `after`. -/
def payM (x y before after : W .u64) (circuit first owner other new newGates : DW) : SemM Unit := do
  let nz ← neZeroW x
  requireW nz
  sameD other owner
  acceptM y before after circuit first new newGates

/-- What `saved` rows earn at `reward` lamports a row, out of `bounty`. -/
def prizeM (reward saved bounty : W .u64) : SemM (W .u64) := do
  let m ← ProofFission.Book.mulW reward saved
  let small ← isZeroW m.2
  let less ← m.1 <w bounty
  let all ← small &&w less
  muxW all m.1 bounty

/-- The principal is `k` payments of `q` lamports, and the circuit in force, or the first one if `y` is not zero, accepts such a payment next. -/
def wholeM (q k y released principal : W .u64) (circuit first new newGates : DW) : SemM Unit := do
  let zero ← constW 0#64
  let m ← ProofFission.Book.mulW k q
  requireEqW m.2 zero
  requireEqW m.1 principal
  amountM q
  -- A single payment fitting would leave later payments unchecked.
  let last ← released +w principal
  amountM last
  let after ← released +w q
  acceptM y released after circuit first new newGates

/-- The bounty is no more than what all rows of the circuit in force earn. -/
def earnedM (reward bounty : W .u64) (circuit old oldGates : DW) : SemM Unit := do
  let c ← circuitM old.a oldGates
  sameD circuit c
  let rows ← costM old.b old.a oldGates
  let most ← prizeM reward rows bounty
  requireEqW most bounty

/-- Money that comes in, `p` for the principal and `b` for the bounty. -/
def fundM (reward p b q k y released principal bounty : W .u64) (circuit first new newGates old oldGates : DW) : SemM Unit := do
  let principal' ← principal +w p
  let bounty' ← bounty +w b
  let someP ← neZeroW p
  withGuard someP (wholeM q k y released principal' circuit first new newGates)
  let someB ← neZeroW b
  withGuard someB (earnedM reward bounty' circuit old oldGates)

/-- `Ratchets (Step.mk circuit c') ∧ f = f`, with `f` the bits of the account `other`. -/
def goalM (circuit c' other : DW) : SemM DW := do
  let zero ← constW 0#64
  let kStep ← constK .step
  let s1 ← appM kStep circuit
  let step ← appM s1 c'
  let n ← constW 256#64
  let k ← constW (BitVec.ofNat 64 finderId)
  let r ← callW k n zero other.wires
  let f ← readD r
  let kEq ← constK .eqBits
  let e1 ← appM kEq f
  let same ← appM e1 f
  let kR ← constK .ratchets
  let ratchets ← appM kR step
  let kAnd ← constK .and
  let a1 ← appM kAnd ratchets
  appM a1 same

/-- An improvement found by the account `other`: the circuit put in force, and what it earns. -/
def betterM (reward bounty hdr : W .u64) (er : DW) (e4 e5 depth : W .u64) (circuit other new newGates old oldGates : DW) : SemM (DW × W .u64) := do
  let c' ← circuitM new.a newGates
  let c ← circuitM old.a oldGates
  sameD circuit c
  let before ← costM old.b old.a oldGates
  let after ← costM new.b new.a newGates
  requireLtW after before
  let goal ← goalM circuit c' other
  derivedM hdr er e4 e5 depth goal
  let saved ← before -w after
  let prize ← prizeM reward saved bounty
  pure (c', prize)

/-- The block `i` of a move. -/
def blockM (i : Nat) : SemM DW := do
  let p ← constW (BitVec.ofNat 64 (2 * i + 2))
  readD p

/-- The list of `l` before the list at `t`. -/
def listM (t : W .u64) : List (W .u64) → SemM (W .u64)
  | [] => pure t
  | x :: l => do
    let r ← listM t l
    let c ← consAllocW x r
    pure c.fromConsPtr

/-- The words carried are the commitment of the contract in the heap and the hash of its terms, and every amount is one. -/
def openM (zero : W .u64) (circuit s owner first t er depth at_ : DW) : SemM Unit := do
  let held ← hashD circuit ⟨s.a, s.b, s.c, zero⟩
  sameD (dwAt 2) held
  let terms ← chainM ⟨zero, zero, zero, zero⟩ [owner, first, t, er, depth]
  sameD (dwAt 6) terms
  amountM s.a
  amountM s.b
  amountM s.c
  amountM at_.c
  amountM at_.d

/-- The transaction is between this account and one other, whichever comes first; and the salt, which the other signs, has the whole move in it. -/
def agreeM (zero : W .u64) (alone : W .mask) (flip nonce gain : W .u64) (other me vk before after salt tx : DW) : SemM Unit := do
  let otherFirst ← neZeroW flip
  let left ← muxD otherFirst other me
  let right ← muxD otherFirst me other
  let tag ← constW portTag
  withGuard alone (do
    let c ← chainM ⟨zero, zero, zero, zero⟩ [⟨tag, zero, zero, zero⟩, me, vk, before, after, ⟨nonce, gain, zero, zero⟩]
    sameD salt c
    let salted ← hashD salt ⟨zero, zero, zero, zero⟩
    let c ← chainM ⟨zero, zero, zero, zero⟩ [salted, left, right]
    sameD tx c)

/-- The result of a run: the commitment after, and the words of the leg. -/
def resultM (zero gain : W .u64) (after tx at_ me inst : DW) : SemM (W .u64) := do
  let post ← allocD after
  let l ← listM zero ([zero, gain, zero] ++ tx.wires ++ [at_.a, at_.b] ++ me.wires ++ inst.wires)
  let ret ← consAllocW post.fromHashPtr l
  pure ret.fromConsPtr

/-- `25`: one move. Carried are the commitment before and the hash of the terms. In the heap from cell `2` on (the kernel's tables have nothing at `0` and `1`), two cells each: the circuit in force; `(released, principal, bounty, move)`; the terms, which are the owner's account, the
first circuit, `(reward, number, e4, e5)`, the root of the environment and `(its depth, 0, 0, 0)`; the transaction; `(count, slot, x, y)`; this account; the instance; the account that the move is with; the
transaction's salt; the circuit that is evaluated or put in force, by `(rows, gates' cell, rows' cell, how many payments the principal comes to)` and the hash of its gates; the same of the circuit in force, for an improvement and for
money into the bounty; and `(the derivation's header, 1 if the other account comes first in the transaction, a payment of which the principal has a whole number, 1 if the first circuit accepts it)`; and the account's key, which the salt has. -/
def entryProg : SemM (W .u64) := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  dictM
  let circuit ← blockM 0
  let s ← blockM 1
  let owner ← blockM 2
  let first ← blockM 3
  let t ← blockM 4
  let er ← blockM 5
  let depth ← blockM 6
  let tx ← blockM 7
  let at_ ← blockM 8
  let me ← blockM 9
  let inst ← blockM 10
  let other ← blockM 11
  let salt ← blockM 12
  let new ← blockM 13
  let newGates ← blockM 14
  let old ← blockM 15
  let oldGates ← blockM 16
  let hdr ← blockM 17
  let vk ← blockM 18
  openM zero circuit s owner first t er depth at_
  let isFund ← isZeroW s.d
  let isPay ← eqW s.d one
  let isBetter ← eqW s.d two
  requireLeW s.d two
  -- Money that comes in, and a payment.
  let toPrincipal ← muxW isFund at_.c zero
  let toBounty ← muxW isFund at_.d zero
  let paid ← muxW isPay at_.c zero
  requireLeW paid s.b
  let released ← s.a +w paid
  withGuard isPay (payM at_.c at_.d s.a released circuit first owner other new newGates)
  withGuard isFund (fundM t.a at_.c at_.d hdr.c new.d hdr.d s.a s.b s.c circuit first new newGates old oldGates)
  let b ← withGuard isBetter (betterM t.a s.c hdr.a er t.c t.d depth.a circuit other new newGates old oldGates)
  let prize ← muxW isBetter b.2 zero
  let circuit' ← muxD isBetter b.1 circuit
  let p1 ← s.b +w toPrincipal
  let principal' ← p1 -w paid
  let b1 ← s.c +w toBounty
  let bounty' ← b1 -w prize
  amountM released
  amountM principal'
  amountM bounty'
  let held' ← hashD circuit' ⟨released, principal', bounty', zero⟩
  let g1 ← toPrincipal +w toBounty
  let g2 ← g1 -w paid
  let gain ← g2 -w prize
  let alone ← ~w isFund
  agreeM zero alone hdr.b at_.a gain other me vk (dwAt 2) held' salt tx
  resultM zero gain held' tx at_ me inst

/-! ## The book -/

def entrySrc : SemSrc := SemM.regionC entryId "ssq_contract" 1 8 entryProg
def bitsSrc : SemSrc := SemM.regionC bitsId "ssq_contract_bits" 1 0 bitsProg
def indexSrc : SemSrc := SemM.regionC indexId "ssq_contract_index" 1 0 indexProg
def measureSrc : SemSrc := SemM.regionC measureId "ssq_contract_measure" 1 5 measureProg
def evalSrc_ : SemSrc := SemM.regionC evalId "ssq_contract_eval" 1 14 evalProg
def finderSrc : SemSrc := SemM.regionC finderId "ssq_contract_finder" 1 4 finderProg

/-- **The book of a contract with a bounty.** -/
def contractBook : SemBook :=
  { name := "solana_squared_contract", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := PanZk.ZkLean.SemVmBook.zkLeanSemBook.srcs ++ [entrySrc, bitsSrc, indexSrc, measureSrc, evalSrc_, finderSrc] }

/-- The terms; and the seventeen words of a leg that names its transaction. -/
def contractAbi : StateAbi := ⟨4, 17⟩

/-- `ssq-contract-emit <dir>`: `solana_squared_contract`. -/
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: ssq-contract-emit <dir>")
  Fold.writeBook dir "solana_squared_contract" contractBook contractAbi

end PanZk.Zkvm.SolanaSquared.Contract

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaProof
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaJointInner

/-!
# A separate span entry that returns the V3 statement and a joint digest

Region 24 calls the complete original region 9, including its committee
and force-window branches. Its first 20 outputs come from that return.
Regions 19–23 check the records and absorb both inputs. Region 25 walks
the padding of the variable-length input. No keys or shapes are registered.

Cell 9 is (extension, names). The four pairs at extension are
(records, count), (private pairs, records output), (joint input, joint
output), (records blocks, post accounts pointer). All addresses count
cells. The records and account hashes start at even cells. The two sponge
outputs use ordinary consecutive pairs at stride 11, including odd cells.

The 39 context words include a claimed history. This program binds the
instance of the verified child and the cursor read from cell 7. Identifying
the latter with the original opening uses the ledger binding condition. Comparing
the rest against a separately authenticated predecessor, headers and
policy remains essential. The digest alone gives no authority.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.DirectoryWebChild (byteAtM)
open PanZk.Zkvm.MlDsaBook (loopW cellsW)

set_option autoImplicit false

abbrev Wire := W .u64

/-- One byte of domain 1 padding. When both markers occupy the
same byte, that byte has to be 129. -/
def padProg : SemM Wire := do
  let p : Wire := ⟨0⟩
  let i : Wire := ⟨1⟩
  let start : Wire := ⟨2⟩
  let past : Wire := ⟨3⟩
  requireLtW i past
  let b ← byteAtM p i
  let next ← addKW i 1#64
  let first ← eqW i start
  let more ← ltW next past
  let zero ← constW 0#64
  let one ← constW 1#64
  let stop ← constW 128#64
  let low ← muxW first one zero
  let high ← muxW more zero stop
  let expected ← low +w high
  requireEqW b expected
  loopW 25#64 more p next [start, past] zero

def padSrc : SemSrc := SemM.regionC 25 "ssq_joint_pad" 1 2 padProg

/-- With both counts below 2^32 the comparisons are exact even at
the maximum. The padding has between one and 136 bytes. -/
def paddingM (p count blocks : Wire) : SemM Unit := do
  let bound ← constW 0x100000000#64
  requireLtW count bound
  requireLtW blocks bound
  let hi ← shlW count 7
  let lo ← shlW count 6
  let head ← addKW count 128#64
  let whole ← hi +w lo
  let size ← whole +w head
  let a ← shlW blocks 7
  let b ← shlW blocks 3
  let past ← a +w b
  let cap ← addKW size 137#64
  requireLtW size past
  requireLtW past cap
  let check ← constW 25#64
  let _ ← callW check p size [size, past]
  pure ()

/-- The two three-block chains of a ledger header. -/
def headerM (root acc done reg counts sums : DW) (zero : Wire) : SemM Unit := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let a ← chainM z [acc, done, counts]
  let b ← chainM z [a, reg, sums]
  sameD b root

def beforeM (pre : DW) (zero : Wire) : SemM (DW × Wire) := do
  let acc ← readD zero
  let done ← readD (← constW 2#64)
  let reg ← readD (← constW 4#64)
  let (held, fees) ← consReadW (← constW 6#64).toConsPtr
  let (inbox, slot) ← consReadW (← constW 7#64).toConsPtr
  let (bond, _) ← consReadW (← constW 8#64).toConsPtr
  headerM pre acc done reg ⟨fees, inbox, zero, zero⟩ ⟨held, slot, bond, zero⟩ zero
  pure (acc, inbox)

def afterM (post acc : DW) (p zero : Wire) : SemM Unit := do
  let odd ← bit0W p
  requireW (← ~w odd)
  let done ← readD p
  let reg ← readD (← addKW p 2#64)
  let counts ← readD (← addKW p 4#64)
  let sums ← readD (← addKW p 6#64)
  headerM post acc done reg counts sums zero

/-- For no updates read back the initial accounts digest at cell zero. -/
def updatesM (a b : DW) (p count witness zero : Wire) : SemM Unit := do
  let start ← addKW p 8#64
  let x ← shlW count 3
  let y ← shlW count 2
  let size ← x +w y
  let flags ← start +w size
  let run ← constW 22#64
  let more ← neZeroW count
  let ptr ← withGuard more (callW run start count
    (a.wires ++ [zero, zero, zero, zero, flags, zero, witness]))
  let last ← muxW more ptr zero
  let actual ← readD last
  sameD actual b

def absorbM (p blocks out zero : Wire) : SemM DW := do
  let all ← constW 0xffffffffffffffff#64
  let region ← constW 23#64
  let _ ← callW region p blocks (List.replicate 25 zero ++ [zero, all, out])
  let one ← constW 1#64
  let i ← blocks -w one
  let x ← shlW i 3
  let y ← shlW i 1
  let ten ← x +w y
  let off ← ten +w i
  readPair (← out +w off)

/-- Return the checked records digest and starting inbox. -/
def recordsM (pre post : DW) (ext zero : Wire) : SemM (DW × Wire) := do
  let (p, count) ← consReadW ext.toConsPtr
  let (privatePairs, out) ← consReadW (← addKW ext 1#64).toConsPtr
  let (blocks, ptr) ← consReadW (← addKW ext 3#64).toConsPtr
  paddingM p count blocks
  let (a, inbox) ← beforeM pre zero
  let b ← readD ptr
  afterM post b p zero
  updatesM a b p count privatePairs zero
  let kept ← absorbM p blocks out zero
  pure (kept, inbox)

/-- Read precisely the original twenty cells, following each tail. -/
def readOutsM : Nat → Wire → SemM (List Wire)
  | 0, _ => pure []
  | k + 1, p => do
    let (word, tail) ← consReadW p.toConsPtr
    return word :: (← readOutsM k tail)

/-- As in GiftLeg.spineM, build the tail first. Keeping the pair of
spine operations here avoids importing the directory and gift books. -/
def writeOutsM : List Wire → Wire → SemM Wire
  | [], t => pure t
  | x :: xs, t => do
    let r ← writeOutsM xs t
    return (← consAllocW x r).fromConsPtr

/-- Same main-block stream and instance offset as the span child. -/
def installedM (names : Wire) : SemM DW := do
  let (base, _) ← consReadW (← addKW names 19#64).toConsPtr
  let (_, off) ← consReadW (← addKW base 4#64).toConsPtr
  let stream ← base +w off
  Fold.fourM (fun j => Fold.wordM stream (Fold.nameWords + j)) Fold.instAt

/-- Replace context words 3 and 20–23 with checked values. The final
four words come only from the first sponge, never from the opening. -/
def fields {α : Type} (f : Nat → α) (cursor : α) (inst kept : List α) : List α :=
  (List.range 3).map f ++ [cursor] ++ (List.range 16).map (fun i => f (4+i)) ++
    inst ++ (List.range 15).map (fun i => f (24+i)) ++ kept

def digestM (ext names cursor zero : Wire) (kept : DW) (statement : List Wire) : SemM DW := do
  let (p, out) ← consReadW (← addKW ext 2#64).toConsPtr
  let inst ← installedM names
  -- Read words 32..71. Word 32 is the last word of S and is skipped.
  let ctx ← cellsW p 16 20
  jointM p out statement (fields (fun i => ctx.getD (i+1) zero) cursor inst.wires kept.wires)

def entry : SemM Wire := do
  let pre := dwAt 2
  let vault := dwAt 6
  let zero ← constW 0#64
  let span ← constW (w64 rSpanSettle)
  let ret ← callW span zero zero (pre.wires ++ vault.wires)
  let (root, spine) ← consReadW ret.toConsPtr
  let post ← readD root
  let outs ← readOutsM 20 spine
  let (ext, names) ← consReadW (← constW 9#64).toConsPtr
  let (kept, cursor) ← recordsM pre post ext zero
  let digest ← digestM ext names cursor zero kept (vault.wires ++ pre.wires ++ post.wires ++ outs)
  let tail ← writeOutsM (outs ++ digest.wires) zero
  return (← consAllocW root tail).fromConsPtr

def src : SemSrc := SemM.regionC 24 "ssq_span_joint" 1 8 entry

def book (fixed : Dg) : SemBook :=
  let span := custodySpanBook fixed
  { span with name := "solana_squared_custody_span_joint_candidate"
              srcs := span.srcs ++ Keep.sources ++ [src, padSrc] }

def abi : StateAbi := ⟨4, 24⟩

#assert_std_axioms padProg recordsM digestM entry book abi

end PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller

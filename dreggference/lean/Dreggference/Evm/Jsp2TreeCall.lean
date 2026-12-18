-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Jsp2Tree
import Dreggference.Evm.Zku1KeccakCall

/-!
# The merged opening of `Jsp2Tree`, from the first byte

`Jsp2Tree.prog`'s one route, `binVerifyJsp2Tree(bytes)`, checks a merged Merkle opening of tree 0,
height 17, in the Keccak suite at 32-byte digests. This module relates the bytecode to
`BinPcsVerify.rootFromOpening (.keccak 32) 0 17`.

The pure half: the program compacts each level in place over rows `(index, digest)` with plain
indices; `passRows` is that pass as a list function and `levels` the 17 passes.
`climb_rows` and `climbAll_rows` show they are `BinPcsVerify.climb` / `climbAll` on the heap
indices `2^r + index` the specification uses, and `rootFromOpening_rows` reduces
`rootFromOpening` to `levels`.
-/

namespace Dreggference.Evm.Jsp2TreeCall
open Jaune Dreggference.Evm
open Dsig.Spine.BinPcsVerify (hashNode hashLeaf climbOne climb climbAll rootFromOpening increasing)
set_option autoImplicit false

/-! ## The compaction as a list function -/

theorem xor_one (x : Nat) : x ^^^ 1 = 2 * (x / 2) + (1 - x % 2) := by
  have h1 : (x ^^^ 1) / 2 = x / 2 := by rw [Nat.xor_div_two]; simp
  have h2 : (x ^^^ 1) % 2 = 1 - x % 2 := by
    by_cases hx : x % 2 = 1
    · have : ¬ ((x ^^^ 1) % 2 = 1) := by rw [Nat.xor_mod_two_eq_one]; simp [hx]
      omega
    · have : (x ^^^ 1) % 2 = 1 := by rw [Nat.xor_mod_two_eq_one]; simp [hx]
      omega
  have := Nat.div_add_mod (x ^^^ 1) 2
  omega

theorem heap_xor {H : Nat} (hH : H % 2 = 0) (i : Nat) : (H + i) ^^^ 1 = H + (i ^^^ 1) := by
  rw [xor_one, xor_one]; omega

/-- The parent of a row and a calldata sibling, on the side the row's low bit names. -/
def one (lvl i : Nat) (d s : Bytes) : Nat × Bytes :=
  (i / 2, if i % 2 = 0 then hashNode (.keccak 32) 0 lvl (i / 2) d s
    else hashNode (.keccak 32) 0 lvl (i / 2) s d)

/-- One level of the program's in-place compaction: a row and the next one pair when the next
index is its own with the low bit flipped, otherwise the next sibling joins it. -/
def passRows (lvl : Nat) : List (Nat × Bytes) → List Bytes → Option (List (Nat × Bytes) × List Bytes)
  | [], sibs => some ([], sibs)
  | [(_, _)], [] => none
  | [(i, d)], s :: ss => some ([one lvl i d s], ss)
  | (i, d) :: (j, e) :: rest, sibs =>
    if j = i ^^^ 1 then
      (passRows lvl rest sibs).map fun (l, s) => ((i / 2, hashNode (.keccak 32) 0 lvl (i / 2) d e) :: l, s)
    else match sibs with
      | [] => none
      | s :: ss => (passRows lvl ((j, e) :: rest) ss).map fun (l, s') => (one lvl i d s :: l, s')

/-- `r` levels from level `lvl`. -/
def levels : Nat → Nat → List (Nat × Bytes) → List Bytes → Option (List (Nat × Bytes) × List Bytes)
  | 0, _, L, S => some (L, S)
  | r + 1, lvl, L, S => match passRows lvl L S with
    | some (L', S') => levels r (lvl + 1) L' S'
    | none => none

/-- Rows at heap offset `H`. -/
def hp (H : Nat) (L : List (Nat × Bytes)) : List (Nat × Bytes) := L.map fun (i, d) => (H + i, d)

theorem climbOne_rows (lvl half i : Nat) (d : Bytes) (S : List Bytes) :
    climbOne (.keccak 32) 0 lvl half (2 * half + i) d S =
      match S with
      | [] => none
      | s :: ss => some ((half + (one lvl i d s).1, (one lvl i d s).2), ss) := by
  cases S with
  | nil => rfl
  | cons s ss =>
    have e1 : (2 * half + i) / 2 = half + i / 2 := by omega
    have e2 : (2 * half + i) % 2 = i % 2 := by omega
    simp only [climbOne, one, e1, e2, Nat.add_sub_cancel_left]
    by_cases h : i % 2 = 0 <;> simp [h]

theorem climb_rows (lvl half : Nat) :
    ∀ L S, climb (.keccak 32) 0 lvl half (hp (2 * half) L) S =
      (passRows lvl L S).map fun (l, s) => (hp half l, s)
  | [], S => by simp only [hp, List.map_nil, climb, passRows]; rfl
  | [(i, d)], S => by
    cases S with
    | nil => simp only [hp, List.map_cons, List.map_nil, climb, climbOne_rows, passRows]; rfl
    | cons s ss => simp only [hp, List.map_cons, List.map_nil, climb, climbOne_rows, passRows]; rfl
  | (i, d) :: (j, e) :: rest, S => by
    have hx : ((2 * half + j) == (2 * half + i) ^^^ 1) = decide (j = i ^^^ 1) := by
      rw [heap_xor (by omega)]
      by_cases h : j = i ^^^ 1 <;> simp [h]
    have e1 : (2 * half + i) / 2 = half + i / 2 := by omega
    simp only [hp, List.map_cons] at *
    simp only [climb, passRows, hx]
    by_cases h : j = i ^^^ 1
    · simp only [h, decide_true, ↓reduceIte, e1, Nat.add_sub_cancel_left]
      have ih := climb_rows lvl half rest S
      simp only [hp] at ih
      rw [ih]
      cases passRows lvl rest S <;> rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, climbOne_rows]
      cases S with
      | nil => rfl
      | cons s ss =>
        have ih := climb_rows lvl half ((j, e) :: rest) ss
        simp only [hp, List.map_cons] at ih
        simp only [ih]
        cases passRows lvl ((j, e) :: rest) ss <;> rfl

theorem climbAll_rows : ∀ (r lvl : Nat) (L : List (Nat × Bytes)) (S : List Bytes),
    climbAll (.keccak 32) 0 r lvl (hp (2 ^ r) L) S = (levels r lvl L S).map fun (l, s) => (hp 1 l, s)
  | 0, lvl, L, S => rfl
  | r + 1, lvl, L, S => by
    simp only [climbAll, levels]
    rw [show 2 ^ (r + 1) = 2 * 2 ^ r by rw [Nat.pow_succ, Nat.mul_comm], climb_rows]
    cases passRows lvl L S with
    | none => rfl
    | some p => obtain ⟨L', S'⟩ := p; exact climbAll_rows r (lvl + 1) L' S'

/-- **`rootFromOpening` of tree 0 at height 17 is the 17 compaction passes**: for a nonempty
opening with strictly increasing indices below `2^17`, the root is the one digest the passes leave
when they use up the siblings, and `none` otherwise. -/
theorem rootFromOpening_rows (L : List (Nat × Bytes)) (S : List Bytes) (hne : L ≠ [])
    (hinc : increasing (L.map (·.1)) = true)
    (hlast : ((L.getLast?.map (·.1)).getD 0) < 2 ^ 17) :
    rootFromOpening (.keccak 32) 0 17 L S =
      match levels 17 1 L S with
      | some (l, []) => some (l.headD (0, [])).2
      | _ => none := by
  unfold rootFromOpening
  have hs : ((L.getLast?.map (·.1)).getD 0) >>> 17 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlast
  have he : L.isEmpty = false := by cases L with | nil => exact absurd rfl hne | cons _ _ => rfl
  simp only [he, hinc, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    show (17 : Nat) ≠ 0 by decide, show ¬ (64 ≤ 17) by decide, hs, ne_eq, not_true_eq_false,
    or_false]
  have h := climbAll_rows 17 1 L S
  simp only [hp] at h
  rw [h]
  cases levels 17 1 L S with
  | none => rfl
  | some p =>
    obtain ⟨l, s⟩ := p
    cases s with
    | nil => cases l <;> rfl
    | cons _ _ => rfl

/-! ## Checks that revert -/

open Dreggference.Evm.Straight Dreggference.Evm.ViewCall Dreggference.Evm.Zku1KeccakCall
open Dreggference.Evm.Tactics (EvmHoare hoare_seq)

/-- A result predicate that holds of every ending other than a normal return. -/
def NoFinOk (R : Except Fault Frame.Exit → Prop) : Prop :=
  ∀ e, (∀ o t, e ≠ .ok (.finished o t)) → R e

theorem NoFinOk.haltOk {R : Except Fault Frame.Exit → Prop} (h : NoFinOk R) : HaltOk R :=
  fun _ _ => h _ (fun _ _ e => by cases e)

theorem NoFinOk.err {R : Except Fault Frame.Exit → Prop} (h : NoFinOk R) (f : Fault) : R (.error f) :=
  h _ (fun _ _ e => by cases e)

theorem revert_nofin (hidden : Nat) (ctx : CallContext) (s : Frame.State) (o : Bytes)
    (t : Frame.State) : evalHaltOp hidden .revertOp ctx s ≠ .ok (.finished o t) := by
  simp only [evalHaltOp, HaltOp.step, Frame.Exit.catchHalt, bind, Except.bind]
  split
  · intro e; cases e
  · rename_i r hr
    split at hr
    · cases hr
    · rename_i x _
      split at hr
      · cases hr
      · rename_i y _
        split at hr
        · cases hr
        · cases hr; intro e; cases e

section Checks
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem hoare_assume {φ : Prop} {P Q : Frame.State → Prop} {stmt : EvmStmt}
    (h : φ → EvmHoare fns ctx rank hidden P Q R stmt) :
    EvmHoare fns ctx rank hidden (fun s => φ ∧ P s) Q R stmt :=
  fun s ⟨hφ, hs⟩ => h hφ s hs

set_option maxRecDepth 100000 in
theorem revert_line (hR : NoFinOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds) {F : Nat → UInt8}
    {Q : Frame.State → Prop} :
    EvmHoare fns ctx rank hidden (Line w F []) Q R (EvmDsl.revertErr "InvalidOpening()") := by
  have e : ∃ G, krun cv cds ctx.calldata
      (EvmDsl.mstore (EvmDsl.pushNat 0x0e00) (EvmDsl.pushWord (abiSelectorLeftWord "InvalidOpening()")))
      (F, []) = some (G, []) := ⟨_, rfl⟩
  obtain ⟨G, e⟩ := e
  have hH := hR.haltOk
  show EvmHoare _ _ _ _ _ _ _ (.seq _ (.seq _ (.seq _ (.halt .revertOp))))
  exact hoare_seq (krun_sound (w := w) hH hc _ e)
    (hoare_seq (krun_sound hH hc _ (krun_pushNat cv cds ctx.calldata 4 G []))
    (hoare_seq (krun_sound hH hc _ (krun_pushNat cv cds ctx.calldata 0x0e00 G _))
    (Tactics.hoare_halt (fun s _ => hR _ (revert_nofin hidden ctx s)))))

/-- `require x "InvalidOpening()"`: it continues, knowing `x` pushed a nonzero word, or reverts. -/
theorem chk_line (hR : NoFinOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds) {x : EvmStmt}
    {F : Nat → UInt8} {v : Nat} (hx : krun cv cds ctx.calldata x (F, []) = some (F, [v])) :
    EvmHoare fns ctx rank hidden (Line w F []) (fun s => v ≠ 0 ∧ Line w F [] s) R
      (EvmDsl.require x "InvalidOpening()") := by
  refine hoare_seq (Tactics.hoare_weaken (fun _ h => h)
    (fun _ h => branch_line (Ib := fun s => v ≠ 0 ∧ Line w F [] s) (Q := Line w F [])
      (fun hv t ht => ⟨hv, ht⟩) (fun _ _ ht => ht) h) (fun _ h => h)
      (krun_sound hR.haltOk hc _ hx)) ?_
  exact hoare_if hR.haltOk (fun s t h k e => ⟨h.1, line_stable w F [] s t h.2 k e⟩)
    (Tactics.hoare_skip fun _ h => h) (revert_line hR hc)

end Checks

/-! ## The program's text

`Jsp2Tree`'s helpers are private; these are the same statements, and `prog_main` checks that the
program is built from them. -/

section Text
open EvmDsl Zku1
def ld (a : Nat) : EvmStmt := eMload (pushNat a)
def put (a : Nat) (x : EvmStmt) : EvmStmt := mstore (pushNat a) x
def plus (x : EvmStmt) (n : Nat) : EvmStmt := eAdd x (pushNat n)
def adv (a n : Nat) : EvmStmt := put a (plus (ld a) n)
def chk (cond : EvmStmt) : EvmStmt := require cond "InvalidOpening()"
def appendRow (idx : EvmStmt) : EvmStmt := seqList [
  mstore (ld 0x440) idx, mstore (plus (ld 0x440) 32) (ld kCUR), adv 0x440 64]

def leavesS : EvmStmt := seqList [
  put kTREE (pushNat 0), put kLL (pushNat 512),
  put 0x440 (pushNat 0x500), put 0x460 (pushNat 132),
  whileDo (eLt (ld 0x440) (ld 0x400)) (seqList [
    whenDo (eGt (ld 0x440) (pushNat 0x500)) (chk (eGt (eCalldataLoad (ld 0x460)) (ld kIDX))),
    put kIDX (eCalldataLoad (ld 0x460)),
    chk (eLt (ld kIDX) (pushNat (2 ^ 17))),
    put kLP (plus (ld 0x460) 32), kLeaf, appendRow (ld kIDX), adv 0x460 544])]

def pairS : EvmStmt := seqList [put kR (eMload (plus (ld 0x420) 32)), adv 0x420 64]
def sibS : EvmStmt := seqList [
  chk (eLe (plus (ld 0x460) 32) (ld 0x480)),
  put kR (eCalldataLoad (ld 0x460)), adv 0x460 32,
  put kA (eMul (eAnd (ld kIDX) (pushNat 1)) (eXor (ld kL) (ld kR))),
  put kL (eXor (ld kL) (ld kA)),
  put kR (eXor (ld kR) (ld kA))]
def pcond : EvmStmt :=
  eAnd (eLt (ld 0x420) (ld 0x400)) (eEq (eMload (ld 0x420)) (eXor (ld kIDX) (pushNat 1)))

def parentS : EvmStmt := seqList [
  put kIDX (eMload (ld 0x420)),
  put kL (eMload (plus (ld 0x420) 32)),
  adv 0x420 64,
  ifThenElse pcond pairS sibS,
  put kPIDX (eShr (ld kIDX) (pushNat 1)),
  .callFn fnKNode,
  appendRow (ld kPIDX)]

def climbS : EvmStmt := seqList [
  put 0x4a0 (pushNat 1),
  whileDo (eLe (ld 0x4a0) (pushNat 17)) (seqList [
    put kLVL (ld 0x4a0),
    put 0x420 (pushNat 0x500), put 0x440 (pushNat 0x500),
    whileDo (eLt (ld 0x420) (ld 0x400)) parentS,
    put 0x400 (ld 0x440), adv 0x4a0 1])]

def verifyS : EvmStmt := seqList [
  chk (eIsZero eCallvalue),
  chk (eEq (eCalldataLoad (pushNat 4)) (pushNat 32)),
  chk (eLe (eCalldataLoad (pushNat 36)) (pushNat (64 + 58 * (544 + 17 * 32)))),
  put 0x480 (plus (eCalldataLoad (pushNat 36)) 68),
  chk (eLe (ld 0x480) eCalldataSize),
  chk (eAnd (eGt (eCalldataLoad (pushNat 100)) (pushNat 0))
    (eLe (eCalldataLoad (pushNat 100)) (pushNat 58))),
  chk (eLe (eAdd (pushNat 132) (eMul (eCalldataLoad (pushNat 100)) (pushNat 544))) (ld 0x480)),
  chk (eIsZero (eAnd (eSub (ld 0x480)
    (eAdd (pushNat 132) (eMul (eCalldataLoad (pushNat 100)) (pushNat 544)))) (pushNat 31))),
  put 0x400 (eAdd (pushNat 0x500) (eMul (eCalldataLoad (pushNat 100)) (pushNat 64))),
  leavesS, climbS,
  chk (eEq (ld 0x460) (ld 0x480)),
  chk (eEq (ld 0x400) (pushNat (0x500 + 64))),
  put kA (eEq (ld (0x500 + 32)) (eCalldataLoad (pushNat 68))),
  pushNat 32, pushNat kA, .halt .returnOp]
end Text

theorem prog_main : Jsp2Tree.prog.main =
    EvmDsl.selectorDispatch [("binVerifyJsp2Tree(bytes)", verifyS)]
      (EvmDsl.revertErr "InvalidOpening()") := rfl

theorem prog_fn10 : Jsp2Tree.prog.fns[10]? = some Zku1.fKNode := rfl

theorem prog_size : Jsp2Tree.prog.fns.size = 11 := rfl

/-! ## One parent -/

def p1 (G : Nat → UInt8) : Nat → UInt8 := upd G 224 (word (val G (val G 1056)))
def p2 (G : Nat → UInt8) : Nat → UInt8 := upd G 64 (word (val G ((val G 1056 + 32) % 2 ^ 256)))
def p3 (G : Nat → UInt8) : Nat → UInt8 := upd G 1056 (word ((val G 1056 + 64) % 2 ^ 256))
/-- The pairing test: a next row exists and its index is this one's with the low bit flipped. -/
def pc (G : Nat → UInt8) : Nat :=
  (if val G 1056 < val G 1024 then 1 else 0) &&& (if val G (val G 1056) = val G 224 ^^^ 1 then 1 else 0)
def t1 (G : Nat → UInt8) : Nat → UInt8 := upd G 96 (word (val G ((val G 1056 + 32) % 2 ^ 256)))
def e1 (cd : Bytes) (G : Nat → UInt8) : Nat → UInt8 := upd G 96 (word (cw cd (val G 1120)))
def e2 (G : Nat → UInt8) : Nat → UInt8 := upd G 1120 (word ((val G 1120 + 32) % 2 ^ 256))
def e3 (G : Nat → UInt8) : Nat → UInt8 :=
  upd G 352 (word (((val G 224 &&& 1) * (val G 64 ^^^ val G 96)) % 2 ^ 256))
def e4 (G : Nat → UInt8) : Nat → UInt8 := upd G 64 (word (val G 64 ^^^ val G 352))
def e5 (G : Nat → UInt8) : Nat → UInt8 := upd G 96 (word (val G 96 ^^^ val G 352))
def q1 (G : Nat → UInt8) : Nat → UInt8 := upd G 192 (word (val G 224 >>> 1))
def a1 (G : Nat → UInt8) : Nat → UInt8 := upd G (val G 1088) (word (val G 192))
def a2 (G : Nat → UInt8) : Nat → UInt8 := upd G ((val G 1088 + 32) % 2 ^ 256) (word (val G 32))
def a3 (G : Nat → UInt8) : Nat → UInt8 := upd G 1088 (word ((val G 1088 + 64) % 2 ^ 256))

def sibMem (cd : Bytes) (G : Nat → UInt8) : Nat → UInt8 := e5 (e4 (e3 (e2 (e1 cd G))))
def ifMem (cd : Bytes) (X : Nat → UInt8) : Nat → UInt8 :=
  if pc X ≠ 0 then p3 (t1 X) else sibMem cd X
/-- Memory after one `parent`. -/
def parentMem (cd : Bytes) (G : Nat → UInt8) : Nat → UInt8 :=
  a3 (a2 (a1 (knodeMem (q1 (ifMem cd (p3 (p2 (p1 G))))))))

/-- The sibling branch's check: a sibling is left in the call data. -/
def sibOk (G : Nat → UInt8) : Prop := pc G = 0 → (val G 1120 + 32) % 2 ^ 256 ≤ val G 1152

section Parent
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem parent_line (hR : NoFinOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds)
    (hfn : fns[10]? = some Zku1.fKNode) (hrank : 10 < rank) (G : Nat → UInt8) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => sibOk (p3 (p2 (p1 G))) ∧ Line w (parentMem ctx.calldata G) [] s) R parentS := by
  let cd := ctx.calldata
  let X := p3 (p2 (p1 G))
  have hH := hR.haltOk
  have k1 : krun cv cds cd (put Zku1.kIDX (EvmDsl.eMload (ld 0x420))) (G, []) = some (p1 G, []) := rfl
  have k2 : krun cv cds cd (put Zku1.kL (EvmDsl.eMload (plus (ld 0x420) 32))) (p1 G, []) =
      some (p2 (p1 G), []) := rfl
  have k3 : krun cv cds cd (adv 0x420 64) (p2 (p1 G), []) = some (X, []) := rfl
  have kc : krun cv cds cd pcond (X, []) = some (X, [pc X]) := rfl
  have kt : krun cv cds cd pairS (X, []) = some (p3 (t1 X), []) := rfl
  have kchk : krun cv cds cd (EvmDsl.eLe (plus (ld 0x460) 32) (ld 0x480)) (X, []) =
      some (X, [if (if val X 1152 < (val X 1120 + 32) % 2 ^ 256 then 1 else 0) = 0 then 1 else 0]) := rfl
  have ke : krun cv cds cd (EvmDsl.seqList [
      put Zku1.kR (EvmDsl.eCalldataLoad (ld 0x460)), adv 0x460 32,
      put Zku1.kA (EvmDsl.eMul (EvmDsl.eAnd (ld Zku1.kIDX) (EvmDsl.pushNat 1))
        (EvmDsl.eXor (ld Zku1.kL) (ld Zku1.kR))),
      put Zku1.kL (EvmDsl.eXor (ld Zku1.kL) (ld Zku1.kA)),
      put Zku1.kR (EvmDsl.eXor (ld Zku1.kR) (ld Zku1.kA))]) (X, []) = some (sibMem cd X, []) := rfl
  have kq : krun cv cds cd (put Zku1.kPIDX (EvmDsl.eShr (ld Zku1.kIDX) (EvmDsl.pushNat 1)))
      (ifMem cd X, []) = some (q1 (ifMem cd X), []) := rfl
  have ka : ∀ M, krun cv cds cd (appendRow (ld Zku1.kPIDX)) (M, []) = some (a3 (a2 (a1 M)), []) :=
    fun _ => rfl
  let Q : Frame.State → Prop := fun s => sibOk X ∧ Line w (ifMem cd X) [] s
  have hif : EvmHoare fns ctx rank hidden (Line w X []) Q R (EvmDsl.ifThenElse pcond pairS sibS) := by
    refine hoare_seq (Tactics.hoare_weaken (fun _ h => h)
      (fun _ h => branch_line (Ib := fun s => pc X ≠ 0 ∧ Line w X [] s)
        (Q := fun s => pc X = 0 ∧ Line w X [] s) (fun hv t ht => ⟨hv, ht⟩) (fun hv t ht => ⟨hv, ht⟩) h)
      (fun _ h => h) (krun_sound hH hc _ kc)) ?_
    refine hoare_if hH (fun s t h k e => ⟨h.1, line_stable _ _ _ s t h.2 k e⟩) ?_ ?_
    · refine hoare_assume fun hne => Tactics.hoare_weaken (fun _ h => h) (fun _ h => ?_) (fun _ h => h)
        (krun_line hH hc kt)
      refine ⟨fun h0 => absurd h0 hne, ?_⟩
      show Line w (if pc X ≠ 0 then _ else _) [] _
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]; exact h
    · refine hoare_assume fun h0 => hoare_seq (chk_line hR hc kchk) (hoare_assume fun hv =>
        Tactics.hoare_weaken (fun _ h => h) (fun _ h => ?_) (fun _ h => h) (krun_line hH hc ke))
      refine ⟨fun _ => ?_, ?_⟩
      · exact Nat.le_of_not_lt fun hlt => hv (by simp [hlt])
      · show Line w (if pc X ≠ 0 then _ else _) [] _
        simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]; exact h
  exact hoare_seq (krun_line hH hc k1) (hoare_seq (krun_line hH hc k2) (hoare_seq (krun_line hH hc k3)
    (hoare_seq hif (hoare_assume fun hok => Tactics.hoare_weaken (fun _ h => h)
      (fun _ h => ⟨hok, h⟩) (fun _ h => h)
      (hoare_seq (krun_line hH hc kq) (hoare_seq (call_knode hfn hH hc hrank _)
        (krun_line hH hc (ka _))))))))

end Parent

/-! ## Rows in memory -/

/-- The rows `L` at `base`, 64 bytes each: the index word, then the 32-byte digest. -/
def RowsAt (F : Nat → UInt8) (base : Nat) (L : List (Nat × Bytes)) : Prop :=
  ∀ k (hk : k < L.length), val F (base + 64 * k) = (L[k]'hk).1 ∧ rd F (base + 64 * k + 32) 32 = (L[k]'hk).2

theorem RowsAt.upd {F : Nat → UInt8} {base : Nat} {L : List (Nat × Bytes)} (h : RowsAt F base L)
    {a : Nat} (bs : List UInt8) (hd : a + bs.length ≤ base ∨ base + 64 * L.length ≤ a) :
    RowsAt (ViewCall.upd F a bs) base L := by
  intro k hk
  have hk' : 64 * k + 64 ≤ 64 * L.length := by omega
  rw [val, rd_upd_apart _ _ _ _ _ (by omega), rd_upd_apart _ _ _ _ _ (by omega)]
  exact h k hk

theorem RowsAt.knode {F : Nat → UInt8} {base : Nat} {L : List (Nat × Bytes)} (h : RowsAt F base L)
    (hb : 538 ≤ base) : RowsAt (knodeMem F) base L := by
  simp only [knodeMem]
  exact (((h.upd _ (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega)).upd _
    (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega)

theorem RowsAt.cons {F : Nat → UInt8} {base : Nat} {x : Nat × Bytes} {L : List (Nat × Bytes)}
    (h : RowsAt F base (x :: L)) : (val F base = x.1 ∧ rd F (base + 32) 32 = x.2) ∧ RowsAt F (base + 64) L := by
  refine ⟨by have := h 0 (by simp); simpa only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] using this, fun k hk => ?_⟩
  have := h (k + 1) (by simp; omega)
  simp only [List.getElem_cons_succ] at this
  rw [show base + 64 + 64 * k = base + 64 * (k + 1) by omega]
  exact this

theorem RowsAt.snoc {F : Nat → UInt8} {base : Nat} {L : List (Nat × Bytes)} (h : RowsAt F base L)
    {x : Nat × Bytes} (hv : val F (base + 64 * L.length) = x.1)
    (hd : rd F (base + 64 * L.length + 32) 32 = x.2) : RowsAt F base (L ++ [x]) := by
  intro k hk
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hkl : k < L.length
  · rw [List.getElem_append_left hkl]; exact h k hkl
  · have : k = L.length := by omega
    subst this
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact ⟨hv, hd⟩

theorem knode_high (G : Nat → UInt8) {a : Nat} (h : 538 ≤ a) : val (knodeMem G) a = val G a := by
  simp only [knodeMem]
  rw [val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega),
    val_upd_apart _ _ (word_length _) (by omega), val_upd_apart _ _ (word_length _) (by omega)]

theorem vap {F : Nat → UInt8} {a b v : Nat} (h : b + 32 ≤ a ∨ a + 32 ≤ b) :
    val (ViewCall.upd F a (word v)) b = val F b := val_upd_apart _ _ (word_length _) h

theorem rap {F : Nat → UInt8} {a b v : Nat} (h : b + 32 ≤ a ∨ a + 32 ≤ b) :
    rd (ViewCall.upd F a (word v)) b 32 = rd F b 32 := rd_upd_apart _ _ _ _ _ (by rw [word_length]; omega)

/-- The common tail of a parent: the parent index, one node, the row appended at `writePtr`. -/
theorem tail_spec (Y : Nat → UInt8) {i lvl wp base : Nat} {Out rest : List (Nat × Bytes)}
    (hi : val Y 224 = i) (hi' : i < 2 ^ 17) (h128 : val Y 128 = 0) (h160 : val Y 160 = lvl)
    (hlvl : lvl < 2 ^ 64) (hwp : val Y 1088 = wp) (hwpv : wp = 1280 + 64 * Out.length)
    (hbase : wp + 64 ≤ base) (hwp' : wp + 64 < 2 ^ 256)
    (hOut : RowsAt Y 1280 Out) (hrest : RowsAt Y base rest) :
    let T := a3 (a2 (a1 (knodeMem (q1 Y))))
    val T 1088 = wp + 64 ∧
      RowsAt T 1280 (Out ++ [(i / 2, hashNode (.keccak 32) 0 lvl (i / 2) (rd Y 64 32) (rd Y 96 32))]) ∧
      RowsAt T base rest ∧
      (∀ b, b + 32 ≤ 1088 ∨ (1120 ≤ b ∧ b + 32 ≤ 1280) → b + 32 ≤ 192 ∨ 224 ≤ b →
        (b + 32 ≤ 32 ∨ (64 ≤ b ∧ b + 32 ≤ 448) ∨ 538 ≤ b) → val T b = val Y b) := by
  intro T
  have hsh : i >>> 1 = i / 2 := by rw [Nat.shiftRight_eq_div_pow]
  let Z := q1 Y
  have z192 : val Z 192 = i / 2 := by
    show val (ViewCall.upd Y 192 _) 192 = _
    rw [val_upd_same _ _ (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (val_lt _ _)), hi, hsh]
  have z128 : val Z 128 = 0 := by
    show val (ViewCall.upd Y 192 _) 128 = 0; rw [vap (by omega)]; exact h128
  have z160 : val Z 160 = lvl := by
    show val (ViewCall.upd Y 192 _) 160 = lvl; rw [vap (by omega)]; exact h160
  have node := knode_hash Z z128 z160 z192 (by decide) hlvl (by omega)
  have zl : rd Z 64 32 = rd Y 64 32 := by show rd (ViewCall.upd Y 192 _) 64 32 = _; exact rap (by omega)
  have zr : rd Z 96 32 = rd Y 96 32 := by show rd (ViewCall.upd Y 192 _) 96 32 = _; exact rap (by omega)
  rw [zl, zr] at node
  let K := knodeMem Z
  have k1088 : val K 1088 = wp := by
    rw [knode_high _ (by omega)]; show val (ViewCall.upd Y 192 _) 1088 = wp; rw [vap (by omega), hwp]
  have k192 : val K 192 = i / 2 := by rw [knode_apart _ (by omega) (by omega), z192]
  let A1 := a1 K
  have a1e : A1 = ViewCall.upd K wp (word (i / 2)) := by show ViewCall.upd K _ _ = _; rw [k1088, k192]
  have a11088 : val A1 1088 = wp := by rw [a1e, vap (by omega), k1088]
  have a132 : val A1 32 = val K 32 := by rw [a1e, vap (by omega)]
  let A2 := a2 A1
  have a2e : A2 = ViewCall.upd A1 (wp + 32) (word (val K 32)) := by
    show ViewCall.upd A1 _ _ = _; rw [a11088, a132, Nat.mod_eq_of_lt (by omega)]
  have a21088 : val A2 1088 = wp := by rw [a2e, vap (by omega), a11088]
  have te : T = ViewCall.upd A2 1088 (word (wp + 64)) := by
    show ViewCall.upd A2 _ _ = _; rw [a21088, Nat.mod_eq_of_lt hwp']
  have wK : word (val K 32) = hashNode (.keccak 32) 0 lvl (i / 2) (rd Y 64 32) (rd Y 96 32) := by
    rw [← node]; exact word_toNat (rd_length _ _ _)
  refine ⟨by rw [te, val_upd_same _ _ (by omega)], ?_, ?_, ?_⟩
  · have r1 : RowsAt K 1280 Out := RowsAt.knode (F := Z) (hOut.upd _ (by rw [word_length]; omega)) (by omega)
    have r2 : RowsAt T 1280 Out := by
      rw [te, a2e, a1e]
      exact ((r1.upd _ (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega)).upd _
        (by rw [word_length]; omega)
    refine r2.snoc ?_ ?_
    · rw [← hwpv, te, vap (by omega), a2e, vap (by omega), a1e, val_upd_same _ _ (by omega)]
    · rw [← hwpv, te, rap (by omega), a2e, rd_upd_word, wK]
  · have r1 : RowsAt K base rest := RowsAt.knode (F := Z) (hrest.upd _ (by rw [word_length]; omega)) (by omega)
    rw [te, a2e, a1e]
    exact ((r1.upd _ (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega)).upd _
      (by rw [word_length]; omega)
  · intro b hb1 hb2 hb3
    rw [te, vap (by omega), a2e, vap (by omega), a1e, vap (by omega)]
    show val (knodeMem Z) b = val Y b
    rcases hb3 with h | h | h
    · rw [knode_apart _ (by omega) (by omega)]; exact vap (by omega)
    · rw [knode_apart _ (by omega) (by omega)]; exact vap (by omega)
    · rw [knode_high _ h]; exact vap (by omega)

#assert_std_axioms climb_rows climbAll_rows rootFromOpening_rows

end Dreggference.Evm.Jsp2TreeCall

-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Jsp2Tree
import Dreggference.Evm.Zku1KeccakCall

/-!
# The merged opening of `Jsp2Tree`, from the first byte

`Jsp2Tree.prog`'s one route, `binVerifyJsp2Tree(bytes)`, checks a merged Merkle opening of tree 0,
height 17, in the Keccak suite at 32-byte digests. `binVerifyJsp2Tree_call` runs the bytes
`EvmProg.compile` returns in Jaune from `pc = 0` and says: whenever the call returns normally,
`rootFromOpening (.keccak 32) 0 17` of the opening's leaves and siblings is `some r`, and the
output is the word `1` exactly when the call data's root is `r`, `0` otherwise. A return of `1`
therefore means the opening reaches the root.

The pure half: the program compacts each level in place over rows `(index, digest)` with plain
indices; `passRows` is that pass as a list function and `levels` the 17 passes. `climb_rows` and
`climbAll_rows` show they are `BinPcsVerify.climb` / `climbAll` on the heap indices `2^r + index`
the specification uses, and `rootFromOpening_rows` reduces `rootFromOpening` to `levels`.

The program half, through `Tactics.hoare_to_jaune_run`: `parent_line`/`parent_spec` (one parent is
one `passRows` step on the rows in memory, `RowsAt`), `pass_line` (a level), `climb_line` (17
levels), `leaf_step`/`leaves_line` (the records hashed into rows, indices checked below `2^17` and
increasing), `verify_body` (the checks and the comparison with the root), `main_line` (dispatch).

Not proved: that the call returns (gas is not bounded, and the loops allow the evaluator's fuel
fault), nor the converse direction, that every well-formed opening whose `rootFromOpening` is
`some r` gets a normal return rather than a revert or halt. Checks that fail revert, and the
result predicate allows every ending other than a normal return.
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

/-- The actual word left by the sibling branch's `eLe` is nonzero
after its `chk`. The addition here has EVM wraparound. -/
theorem sibOk_of_check {X : Nat → UInt8}
    (hv : (if (if val X 1152 < (val X 1120 + 32) % 2 ^ 256 then 1 else 0) = 0 then 1 else 0) ≠ 0) :
    sibOk X :=
  fun _ => Nat.le_of_not_lt fun hlt => hv (by simp [hlt])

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
      refine ⟨sibOk_of_check hv, ?_⟩
      show Line w (if pc X ≠ 0 then _ else _) [] _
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

/-- The 32-byte call-data siblings from `cp` to `E`. -/
def sibsAt (cd : Bytes) (cp E : Nat) : List Bytes :=
  (List.range ((E - cp) / 32)).map fun k => cd.sliceD (cp + 32 * k) 32 0

theorem sibsAt_cons (cd : Bytes) {cp E : Nat} (h : cp + 32 ≤ E) (hm : (E - cp) % 32 = 0) :
    sibsAt cd cp E = cd.sliceD cp 32 0 :: sibsAt cd (cp + 32) E := by
  unfold sibsAt
  rw [show (E - cp) / 32 = (E - (cp + 32)) / 32 + 1 by omega, List.range_succ_eq_map, List.map_cons,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp]
  congr 1
  omega

theorem sibsAt_nil (cd : Bytes) (E : Nat) : sibsAt cd E E = [] := by simp [sibsAt]

theorem passRows_pair (lvl i j : Nat) (d e : Bytes) (rest : List (Nat × Bytes)) (S : List Bytes)
    (h : j = i ^^^ 1) :
    passRows lvl ((i, d) :: (j, e) :: rest) S =
      (passRows lvl rest S).map fun (l, s) => ((i / 2, hashNode (.keccak 32) 0 lvl (i / 2) d e) :: l, s) := by
  simp [passRows, h]

theorem passRows_sib (lvl i : Nat) (d s : Bytes) (rest : List (Nat × Bytes)) (ss : List Bytes)
    (h : ∀ j e rest', rest = (j, e) :: rest' → j ≠ i ^^^ 1) :
    passRows lvl ((i, d) :: rest) (s :: ss) =
      (passRows lvl rest ss).map fun (l, s') => (one lvl i d s :: l, s') := by
  rcases rest with _ | ⟨⟨j, e⟩, rest'⟩
  · rfl
  · simp [passRows, h j e rest' rfl]

/-- The words and rows during a level's pass: `r` rows read, `Out` written, `Rem` unread, the
sibling pointer at `cp`, the level's end `E` of the call data. -/
structure PState (lvl N E : Nat) (G : Nat → UInt8) (Out Rem : List (Nat × Bytes)) (r cp : Nat) : Prop where
  rp : val G 1056 = 1280 + 64 * r
  wp : val G 1088 = 1280 + 64 * Out.length
  out_le : Out.length ≤ r
  count : r + Rem.length = N
  stop : val G 1024 = 1280 + 64 * N
  nmax : N ≤ 58
  outRows : RowsAt G 1280 Out
  remRows : RowsAt G (1280 + 64 * r) Rem
  cdp : val G 1120 = cp
  cp_le : cp ≤ E
  cp_mod : (E - cp) % 32 = 0
  cde : val G 1152 = E
  e_lt : E < 2 ^ 32
  tree : val G 128 = 0
  lvlw : val G 160 = lvl
  lvl_lt : lvl < 2 ^ 64
  idx : ∀ x ∈ Rem, x.1 < 2 ^ 17

theorem and_one (i : Nat) : i &&& 1 = i % 2 := Nat.and_one_is_mod i

/-- The digests the sibling branch hands to the node: the row's and the sibling's, ordered by the
row's low bit. -/
theorem sib_order (i : Nat) (d s : Bytes) (hd : d.length = 32) (hs : s.length = 32) :
    let A := ((i &&& 1) * (Bytes.toNat d ^^^ Bytes.toNat s)) % 2 ^ 256
    (if i % 2 = 0 then (d, s) else (s, d)) =
      (word (Bytes.toNat d ^^^ A), word (Bytes.toNat s ^^^ A)) := by
  intro A
  have ld := Bytes.toNat_lt d
  have ls := Bytes.toNat_lt s
  rw [hd] at ld; rw [hs] at ls
  have wd := word_toNat hd
  have ws := word_toNat hs
  have hA : A = if i % 2 = 0 then 0 else Bytes.toNat d ^^^ Bytes.toNat s := by
    show ((i &&& 1) * _) % 2 ^ 256 = _
    rw [and_one]
    by_cases hb : i % 2 = 0
    · rw [hb, ite_eq_left rfl, Nat.zero_mul, Nat.zero_mod]
    · rw [show i % 2 = 1 by omega, ite_eq_right (by decide), Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ld ls)]
  rw [hA]
  by_cases hb : i % 2 = 0
  · simp only [hb, ↓reduceIte, Nat.xor_zero, wd, ws]
  · simp only [hb, ↓reduceIte]
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_comm (Bytes.toNat d), ← Nat.xor_assoc,
      Nat.xor_self, Nat.zero_xor, wd, ws]

theorem one_eq (lvl i : Nat) (d s : Bytes) :
    one lvl i d s = (i / 2, hashNode (.keccak 32) 0 lvl (i / 2)
      (if i % 2 = 0 then (d, s) else (s, d)).1 (if i % 2 = 0 then (d, s) else (s, d)).2) := by
  unfold one; by_cases h : i % 2 = 0 <;> simp [h]

/-- **One parent is one step of `passRows`**: from a pass state with unread rows `(i, d) :: rest`,
the memory `parentMem` leaves is the pass state after the step `passRows` takes there. -/
theorem parent_spec (cd : Bytes) {lvl N E r cp i : Nat} {d : Bytes} {G : Nat → UInt8}
    {Out rest : List (Nat × Bytes)} (P : PState lvl N E G Out ((i, d) :: rest) r cp)
    (hok : sibOk (p3 (p2 (p1 G)))) :
    ∃ o rest2 r2 cp2, passRows lvl ((i, d) :: rest) (sibsAt cd cp E) =
        (passRows lvl rest2 (sibsAt cd cp2 E)).map (fun (l, s) => (o :: l, s)) ∧
      PState lvl N E (parentMem cd G) (Out ++ [o]) rest2 r2 cp2 ∧
      val (parentMem cd G) 1184 = val G 1184 := by
  obtain ⟨⟨hi, hdd⟩, hrest⟩ := P.remRows.cons
  simp only at hi hdd
  have hd32 : d.length = 32 := by rw [← hdd, rd_length]
  have iB : i < 2 ^ 17 := P.idx _ List.mem_cons_self
  have hN := P.count
  have hN58 := P.nmax
  have hOl := P.out_le
  simp only [List.length_cons] at hN
  have q1e : p1 G = ViewCall.upd G 224 (word i) := by
    show ViewCall.upd G 224 (word (val G (val G 1056))) = _; rw [P.rp, hi]
  have q2e : p2 (p1 G) = ViewCall.upd (p1 G) 64 (word (Bytes.toNat d)) := by
    show ViewCall.upd (p1 G) 64 (word (val (p1 G) ((val (p1 G) 1056 + 32) % 2 ^ 256))) = _
    rw [q1e, vap (b := 1056) (by omega), P.rp, Nat.mod_eq_of_lt (by omega), vap (by omega)]
    show ViewCall.upd _ 64 (word (Bytes.toNat (rd G (1280 + 64 * r + 32) 32))) = _
    rw [hdd]
  have q3e : p3 (p2 (p1 G)) = ViewCall.upd (p2 (p1 G)) 1056 (word (1280 + 64 * r + 64)) := by
    show ViewCall.upd _ 1056 (word ((val (p2 (p1 G)) 1056 + 64) % 2 ^ 256)) = _
    rw [q2e, vap (by omega), q1e, vap (by omega), P.rp, Nat.mod_eq_of_lt (by omega)]
  generalize hX : p3 (p2 (p1 G)) = X at hok
  have hXX : X = ViewCall.upd (ViewCall.upd (ViewCall.upd G 224 (word i)) 64 (word (Bytes.toNat d))) 1056
      (word (1280 + 64 * r + 64)) := by rw [← hX, q3e, q2e, q1e]
  have xv : ∀ b, b + 32 ≤ 64 ∨ (96 ≤ b ∧ b + 32 ≤ 224) ∨ (256 ≤ b ∧ b + 32 ≤ 1056) ∨ 1088 ≤ b →
      val X b = val G b := by
    intro b hb; rw [hXX, vap (by omega), vap (by omega), vap (by omega)]
  have x1056 : val X 1056 = 1280 + 64 * r + 64 := by rw [hXX, val_upd_same _ _ (by omega)]
  have x224 : val X 224 = i := by rw [hXX, vap (by omega), vap (by omega), val_upd_same _ _ (by omega)]
  have x64 : rd X 64 32 = d := by rw [hXX, rap (by omega), rd_upd_word, word_toNat hd32]
  have xOut : RowsAt X 1280 Out := by
    rw [hXX]; exact ((P.outRows.upd _ (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega)).upd _
      (by rw [word_length]; omega)
  have xrest : RowsAt X (1280 + 64 * r + 64) rest := by
    rw [hXX]; exact ((hrest.upd _ (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega)).upd _
      (by rw [word_length]; omega)
  have hpm : parentMem cd G = a3 (a2 (a1 (knodeMem (q1 (ifMem cd X))))) := by
    rw [parentMem, hX]
  have hpc : pc X = (if 1280 + 64 * r + 64 < 1280 + 64 * N then 1 else 0) &&&
      (if val X (1280 + 64 * r + 64) = i ^^^ 1 then 1 else 0) := by
    unfold pc; rw [x1056, xv _ (by omega), P.stop, x224]
  have hiB := Nat.lt_of_lt_of_le iB (by decide : 2 ^ 17 ≤ 2 ^ 256)
  by_cases hpair : ∃ j e rest', rest = (j, e) :: rest' ∧ j = i ^^^ 1
  · obtain ⟨j, e, rest', rfl, hj⟩ := hpair
    obtain ⟨⟨hjv, hev⟩, hrest'⟩ := xrest.cons
    simp only at hjv hev
    have he32 : e.length = 32 := by rw [← hev, rd_length]
    simp only [List.length_cons] at hN
    have pc1 : pc X ≠ 0 := by
      rw [hpc, hjv, ite_eq_left (by omega), ite_eq_left hj]; decide
    have hif : ifMem cd X = p3 (t1 X) := by unfold ifMem; rw [ite_eq_left pc1]
    have et1 : t1 X = ViewCall.upd X 96 (word (Bytes.toNat e)) := by
      show ViewCall.upd X 96 (word (val X ((val X 1056 + 32) % 2 ^ 256))) = _
      rw [x1056, Nat.mod_eq_of_lt (by omega)]
      show ViewCall.upd X 96 (word (Bytes.toNat (rd X (1280 + 64 * r + 64 + 32) 32))) = _
      rw [hev]
    have eY : p3 (t1 X) = ViewCall.upd (t1 X) 1056 (word (1280 + 64 * r + 128)) := by
      show ViewCall.upd _ 1056 (word ((val (t1 X) 1056 + 64) % 2 ^ 256)) = _
      rw [et1, vap (by omega), x1056, Nat.mod_eq_of_lt (by omega)]
    generalize hY : p3 (t1 X) = Y at hif
    have hYY : Y = ViewCall.upd (ViewCall.upd X 96 (word (Bytes.toNat e))) 1056
        (word (1280 + 64 * r + 128)) := by rw [← hY, eY, et1]
    have yv : ∀ b, b + 32 ≤ 96 ∨ (128 ≤ b ∧ b + 32 ≤ 1056) ∨ 1088 ≤ b → val Y b = val X b := by
      intro b hb; rw [hYY, vap (by omega), vap (by omega)]
    have T := tail_spec Y (i := i) (lvl := lvl) (wp := 1280 + 64 * Out.length)
      (base := 1280 + 64 * r + 128) (Out := Out) (rest := rest')
      (by rw [yv _ (by omega), x224]) iB (by rw [yv _ (by omega), xv _ (by omega), P.tree])
      (by rw [yv _ (by omega), xv _ (by omega), P.lvlw]) P.lvl_lt
      (by rw [yv _ (by omega), xv _ (by omega), P.wp]) rfl (by omega) (by omega)
      (by rw [hYY]; exact (xOut.upd _ (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega))
      (by rw [hYY]; exact ((hrest'.upd _ (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega)))
    obtain ⟨t1088, tOut, tRest, tv⟩ := T
    have y64 : rd Y 64 32 = d := by rw [hYY, rap (by omega), rap (by omega), x64]
    have y96 : rd Y 96 32 = e := by rw [hYY, rap (by omega), rd_upd_word, word_toNat he32]
    rw [y64, y96] at tOut
    rw [hpm, hif]
    refine ⟨_, rest', r + 2, cp, passRows_pair lvl i j d e rest' _ hj, ?_, ?_⟩
    · exact { rp := by rw [tv _ (by omega) (by omega) (by omega), hYY, val_upd_same _ _ (by omega)]; omega
              wp := by rw [t1088]; simp; omega
              out_le := by simp; omega
              count := by omega
              stop := by rw [tv _ (by omega) (by omega) (by omega), yv _ (by omega), xv _ (by omega), P.stop]
              nmax := P.nmax
              outRows := tOut
              remRows := by rw [show 1280 + 64 * (r + 2) = 1280 + 64 * r + 128 by omega]; exact tRest
              cdp := by rw [tv _ (by omega) (by omega) (by omega), yv _ (by omega), xv _ (by omega), P.cdp]
              cp_le := P.cp_le
              cp_mod := P.cp_mod
              cde := by rw [tv _ (by omega) (by omega) (by omega), yv _ (by omega), xv _ (by omega), P.cde]
              e_lt := P.e_lt
              tree := by rw [tv _ (by omega) (by omega) (by omega), yv _ (by omega), xv _ (by omega), P.tree]
              lvlw := by rw [tv _ (by omega) (by omega) (by omega), yv _ (by omega), xv _ (by omega), P.lvlw]
              lvl_lt := P.lvl_lt
              idx := fun x hx => P.idx x (by simp [hx]) }
    · rw [tv _ (by omega) (by omega) (by omega), yv _ (by omega), xv _ (by omega)]
  · have pc0 : pc X = 0 := by
      rw [hpc]
      rcases rest with _ | ⟨⟨j, e⟩, rest'⟩
      · simp only [List.length_nil] at hN
        rw [ite_eq_right (by omega), Nat.zero_and]
      · obtain ⟨⟨hjv, _⟩, _⟩ := xrest.cons
        simp only at hjv
        rw [hjv, ite_eq_right (fun h => hpair ⟨j, e, rest', rfl, h⟩), Nat.and_zero]
    have hsib := hok pc0
    rw [xv _ (by omega), xv _ (by omega), P.cdp, P.cde, Nat.mod_eq_of_lt (by have := P.e_lt; have := P.cp_le; omega)] at hsib
    have hif : ifMem cd X = sibMem cd X := by unfold ifMem; rw [ite_eq_right (by simpa using pc0)]
    let sN := cw cd cp
    have s32 : (cd.sliceD cp 32 0).length = 32 := sliceD_length _ _ _
    let A := ((i &&& 1) * (Bytes.toNat d ^^^ sN)) % 2 ^ 256
    have hYY : sibMem cd X = ViewCall.upd (ViewCall.upd (ViewCall.upd (ViewCall.upd
        (ViewCall.upd X 96 (word sN)) 1120 (word (cp + 32))) 352 (word A)) 64
          (word (Bytes.toNat d ^^^ A))) 96 (word (sN ^^^ A)) := by
      have f1 : e1 cd X = ViewCall.upd X 96 (word sN) := by
        show ViewCall.upd X 96 (word (cw cd (val X 1120))) = _; rw [xv _ (by omega), P.cdp]
      have f2 : e2 (e1 cd X) = ViewCall.upd (e1 cd X) 1120 (word (cp + 32)) := by
        show ViewCall.upd _ 1120 (word ((val (e1 cd X) 1120 + 32) % 2 ^ 256)) = _
        rw [f1, vap (by omega), xv _ (by omega), P.cdp, Nat.mod_eq_of_lt (by have := P.e_lt; have := P.cp_le; omega)]
      have g64 : val (e2 (e1 cd X)) 64 = Bytes.toNat d := by
        rw [f2, vap (by omega), f1, vap (by omega)]
        show Bytes.toNat (rd X 64 32) = _; rw [x64]
      have g96 : val (e2 (e1 cd X)) 96 = sN := by
        rw [f2, vap (by omega), f1, val_upd_same _ _ (cw_lt _ _)]
      have g224 : val (e2 (e1 cd X)) 224 = i := by rw [f2, vap (by omega), f1, vap (by omega), x224]
      have f3 : e3 (e2 (e1 cd X)) = ViewCall.upd (e2 (e1 cd X)) 352 (word A) := by
        show ViewCall.upd _ 352 (word (((val _ 224 &&& 1) * (val _ 64 ^^^ val _ 96)) % 2 ^ 256)) = _
        rw [g224, g64, g96]
      have hA : A < 2 ^ 256 := Nat.mod_lt _ (by decide)
      have f4 : e4 (e3 (e2 (e1 cd X))) = ViewCall.upd (e3 (e2 (e1 cd X))) 64
          (word (Bytes.toNat d ^^^ A)) := by
        show ViewCall.upd _ 64 (word (val _ 64 ^^^ val _ 352)) = _
        rw [f3, vap (by omega), g64, val_upd_same _ _ hA]
      have f5 : e5 (e4 (e3 (e2 (e1 cd X)))) = ViewCall.upd (e4 (e3 (e2 (e1 cd X)))) 96
          (word (sN ^^^ A)) := by
        show ViewCall.upd _ 96 (word (val _ 96 ^^^ val _ 352)) = _
        rw [f4, vap (by omega), vap (by omega), f3, vap (by omega), g96, val_upd_same _ _ hA]
      show e5 (e4 (e3 (e2 (e1 cd X)))) = _
      rw [f5, f4, f3, f2, f1]
    generalize hY : sibMem cd X = Y at hif hYY
    have yv : ∀ b, b + 32 ≤ 64 ∨ (128 ≤ b ∧ b + 32 ≤ 352) ∨ (384 ≤ b ∧ b + 32 ≤ 1120) ∨ 1152 ≤ b →
        val Y b = val X b := by
      intro b hb; rw [hYY, vap (by omega), vap (by omega), vap (by omega), vap (by omega), vap (by omega)]
    have T := tail_spec Y (i := i) (lvl := lvl) (wp := 1280 + 64 * Out.length)
      (base := 1280 + 64 * r + 64) (Out := Out) (rest := rest)
      (by rw [yv _ (by omega), x224]) iB (by rw [yv _ (by omega), xv _ (by omega), P.tree])
      (by rw [yv _ (by omega), xv _ (by omega), P.lvlw]) P.lvl_lt
      (by rw [yv _ (by omega), xv _ (by omega), P.wp]) rfl (by omega) (by omega)
      (by rw [hYY]; exact ((((xOut.upd _ (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega)).upd _
        (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega))
      (by rw [hYY]; exact ((((xrest.upd _ (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega)).upd _
        (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega))
    obtain ⟨t1088, tOut, tRest, tv⟩ := T
    have y64 : rd Y 64 32 = word (Bytes.toNat d ^^^ A) := by rw [hYY, rap (by omega), rd_upd_word]
    have y96 : rd Y 96 32 = word (sN ^^^ A) := by rw [hYY, rd_upd_word]
    have ord := sib_order i d (cd.sliceD cp 32 0) hd32 s32
    have hnode : (i / 2, hashNode (.keccak 32) 0 lvl (i / 2) (rd Y 64 32) (rd Y 96 32)) =
        one lvl i d (cd.sliceD cp 32 0) := by
      rw [one_eq, y64, y96, ord]; rfl
    rw [hnode] at tOut
    rw [hpm, hif]
    refine ⟨one lvl i d (cd.sliceD cp 32 0), rest, r + 1, cp + 32, ?_, ?_, ?_⟩
    · rw [sibsAt_cons cd hsib P.cp_mod]
      exact passRows_sib lvl i d _ rest _ (fun j e rest' h hj => hpair ⟨j, e, rest', h, hj⟩)
    · exact { rp := by rw [tv _ (by omega) (by omega) (by omega), yv _ (by omega), x1056]; omega
              wp := by rw [t1088]; simp; omega
              out_le := by simp; omega
              count := by omega
              stop := by rw [tv _ (by omega) (by omega) (by omega), yv _ (by omega), xv _ (by omega), P.stop]
              nmax := P.nmax
              outRows := tOut
              remRows := by rw [show 1280 + 64 * (r + 1) = 1280 + 64 * r + 64 by omega]; exact tRest
              cdp := by rw [tv _ (by omega) (by omega) (by omega), hYY, vap (by omega), vap (by omega),
                vap (by omega), val_upd_same _ _ (by have := P.e_lt; have := P.cp_le; omega)]
              cp_le := hsib
              cp_mod := by have := P.cp_mod; omega
              cde := by rw [tv _ (by omega) (by omega) (by omega), yv _ (by omega), xv _ (by omega), P.cde]
              e_lt := P.e_lt
              tree := by rw [tv _ (by omega) (by omega) (by omega), yv _ (by omega), xv _ (by omega), P.tree]
              lvlw := by rw [tv _ (by omega) (by omega) (by omega), yv _ (by omega), xv _ (by omega), P.lvlw]
              lvl_lt := P.lvl_lt
              idx := fun x hx => P.idx x (by simp [hx]) }
    · rw [tv _ (by omega) (by omega) (by omega), yv _ (by omega), xv _ (by omega)]

/-! ## One level's pass -/

/-- The pass state, with the level's result `spec` read off what is left. -/
def PassInv (cd : Bytes) (w : World) (lvl N E lv0 : Nat)
    (spec : Option (List (Nat × Bytes) × List Bytes)) (s : Frame.State) : Prop :=
  ∃ G Out Rem r cp, Line w G [] s ∧ PState lvl N E G Out Rem r cp ∧
    spec = (passRows lvl Rem (sibsAt cd cp E)).map (fun (l, s) => (Out ++ l, s)) ∧ val G 1184 = lv0

section Pass
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- **A level's pass**: the loop of parents runs `passRows` to the end of the level's rows. -/
theorem pass_line (hR : NoFinOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds)
    (hfn : fns[10]? = some Zku1.fKNode) (hrank : 10 < rank) {lvl N E lv0 : Nat}
    {spec : Option (List (Nat × Bytes) × List Bytes)} :
    EvmHoare fns ctx rank hidden (PassInv ctx.calldata w lvl N E lv0 spec)
      (fun s => ∃ G Out r cp, Line w G [] s ∧ PState lvl N E G Out [] r cp ∧
        spec = some (Out, sibsAt ctx.calldata cp E) ∧ val G 1184 = lv0) R
      (EvmDsl.whileDo (EvmDsl.eLt (ld 0x420) (ld 0x400)) parentS) := by
  let cd := ctx.calldata
  refine hoare_while hR.haltOk hR.err (Ib := fun s => ∃ G Out i d rest r cp, Line w G [] s ∧
      PState lvl N E G Out ((i, d) :: rest) r cp ∧
      spec = (passRows lvl ((i, d) :: rest) (sibsAt cd cp E)).map (fun (l, s) => (Out ++ l, s)) ∧
      val G 1184 = lv0)
    (fun s t ⟨G, Out, Rem, r, cp, hs, P, hsp, hl⟩ k e =>
      ⟨G, Out, Rem, r, cp, line_stable _ _ _ s t hs k e, P, hsp, hl⟩) ?_ ?_
  · intro s ⟨G, Out, Rem, r, cp, hs, P, hsp, hl⟩
    have kc : krun cv cds cd (EvmDsl.eLt (ld 0x420) (ld 0x400)) (G, []) =
        some (G, [if val G 1056 < val G 1024 then 1 else 0]) := rfl
    have h := (krun_sound (fns := fns) (rank := rank) (hidden := hidden) (w := w) hR.haltOk hc _ kc) s hs
    revert h
    cases evalStmt fns ctx rank (EvmDsl.eLt (ld 0x420) (ld 0x400)) hidden s with
    | halt o => exact id
    | cont t =>
      intro ht
      have hc' := P.count
      rw [P.rp, P.stop] at ht
      refine branch_line (fun hne u hu => ?_) (fun h0 u hu => ?_) ht
      · rcases Rem with _ | ⟨⟨i, d⟩, rest⟩
        · simp at hc'; subst hc'; simp at hne
        · exact ⟨G, Out, i, d, rest, r, cp, hu, P, hsp, hl⟩
      · rcases Rem with _ | ⟨⟨i, d⟩, rest⟩
        · refine ⟨G, Out, r, cp, hu, P, ?_, hl⟩
          rw [hsp]; simp [passRows]
        · simp at hc' h0; omega
  · intro s ⟨G, Out, i, d, rest, r, cp, hs, P, hsp, hl⟩
    refine Tactics.hoare_weaken (fun _ h => h) (fun t ht => ?_) (fun _ h => h)
      (parent_line (w := w) (hidden := hidden) hR hc hfn hrank G) s hs
    obtain ⟨hok, ht⟩ := ht
    obtain ⟨o, rest2, r2, cp2, hstep, P2, h1184⟩ := parent_spec cd P hok
    refine ⟨parentMem cd G, Out ++ [o], rest2, r2, cp2, ht, P2, ?_, by rw [h1184, hl]⟩
    rw [hsp, hstep]
    cases passRows lvl rest2 (sibsAt cd cp2 E) with
    | none => rfl
    | some p => obtain ⟨l, s⟩ := p; simp

end Pass

theorem passRows_idx (lvl B : Nat) : ∀ (L : List (Nat × Bytes)) (S : List Bytes) l s',
    passRows lvl L S = some (l, s') → (∀ x ∈ L, x.1 < B) → ∀ x ∈ l, x.1 < B
  | [], S, l, s', h, _ => by simp [passRows] at h; obtain ⟨rfl, -⟩ := h; simp
  | [(i, d)], [], l, s', h, _ => by simp [passRows] at h
  | [(i, d)], s :: ss, l, s', h, hb => by
    simp [passRows] at h; obtain ⟨rfl, -⟩ := h
    intro x hx; simp at hx; subst hx
    have := hb (i, d) (by simp); simp [one]; omega
  | (i, d) :: (j, e) :: rest, S, l, s', h, hb => by
    have hi := hb (i, d) (by simp)
    simp only at hi
    by_cases hj : j = i ^^^ 1
    · rw [passRows_pair lvl i j d e rest S hj] at h
      obtain ⟨⟨l', s''⟩, h', he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp; omega
      · exact passRows_idx lvl B rest S l' _ h' (fun y hy => hb y (by simp [hy])) x hx
    · cases S with
      | nil => simp [passRows, hj] at h
      | cons s ss =>
        rw [passRows_sib lvl i d s _ ss (fun j' e' r' h' hj' => hj (by
          injection h' with h1 _; injection h1 with h3 _; rw [h3]; exact hj'))] at h
        obtain ⟨⟨l', s''⟩, h', he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp [one]; omega
        · exact passRows_idx lvl B ((j, e) :: rest) ss l' _ h' (fun y hy => hb y (List.mem_cons_of_mem _ hy)) x hx

/-! ## The 17 levels -/

/-- Between levels: the level word `ℓ`, its rows `L` at `0x500`, `stopPtr` after them, the sibling
pointer, and the whole climb's result `top` read off what is left. -/
structure LState (E ℓ : Nat) (G : Nat → UInt8) (L : List (Nat × Bytes)) (cp : Nat) : Prop where
  lvl : val G 1184 = ℓ
  rows : RowsAt G 1280 L
  stop : val G 1024 = 1280 + 64 * L.length
  lmax : L.length ≤ 58
  cdp : val G 1120 = cp
  cp_le : cp ≤ E
  cp_mod : (E - cp) % 32 = 0
  cde : val G 1152 = E
  e_lt : E < 2 ^ 32
  tree : val G 128 = 0
  idx : ∀ x ∈ L, x.1 < 2 ^ 17

def ClimbInv (cd : Bytes) (w : World) (E : Nat) (top : Option (List (Nat × Bytes) × List Bytes))
    (s : Frame.State) : Prop :=
  ∃ G L cp ℓ, Line w G [] s ∧ 1 ≤ ℓ ∧ ℓ ≤ 18 ∧ LState E ℓ G L cp ∧
    top = levels (18 - ℓ) ℓ L (sibsAt cd cp E)

section Climb
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem level_body (hR : NoFinOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds)
    (hfn : fns[10]? = some Zku1.fKNode) (hrank : 10 < rank) {E : Nat}
    {top : Option (List (Nat × Bytes) × List Bytes)} :
    EvmHoare fns ctx rank hidden (fun s => ClimbInv ctx.calldata w E top s ∧
        ∃ G, Line w G [] s ∧ val G 1184 ≤ 17)
      (ClimbInv ctx.calldata w E top) R
      (EvmDsl.seqList [
        put Zku1.kLVL (ld 0x4a0),
        put 0x420 (EvmDsl.pushNat 0x500), put 0x440 (EvmDsl.pushNat 0x500),
        EvmDsl.whileDo (EvmDsl.eLt (ld 0x420) (ld 0x400)) parentS,
        put 0x400 (ld 0x440), adv 0x4a0 1]) := by
  have hH := hR.haltOk
  intro s ⟨⟨G, L, cp, ℓ, hs, h1, h18, P, htop⟩, G', hs', hle⟩
  have hGG : G' = G := hs'.2.1.symm.trans hs.2.1
  rw [hGG, P.lvl] at hle
  let G3 := ViewCall.upd (ViewCall.upd (ViewCall.upd G 160 (word ℓ)) 1056 (word 1280)) 1088 (word 1280)
  have k1 : krun cv cds ctx.calldata (put Zku1.kLVL (ld 0x4a0)) (G, []) =
      some (ViewCall.upd G 160 (word (val G 1184)), []) := rfl
  rw [P.lvl] at k1
  have k2 : krun cv cds ctx.calldata (put 0x420 (EvmDsl.pushNat 0x500)) (ViewCall.upd G 160 (word ℓ), []) =
      some (ViewCall.upd (ViewCall.upd G 160 (word ℓ)) 1056 (word 1280), []) := rfl
  have k3 : krun cv cds ctx.calldata (put 0x440 (EvmDsl.pushNat 0x500))
      (ViewCall.upd (ViewCall.upd G 160 (word ℓ)) 1056 (word 1280), []) = some (G3, []) := rfl
  have g3v : ∀ b, b + 32 ≤ 160 ∨ (192 ≤ b ∧ b + 32 ≤ 1056) ∨ 1120 ≤ b → val G3 b = val G b := by
    intro b hb; rw [vap (by omega), vap (by omega), vap (by omega)]
  have PS : PState ℓ L.length E G3 [] L 0 cp :=
    { rp := by rw [vap (by omega), val_upd_same _ _ (by decide)]
      wp := by rw [val_upd_same _ _ (by decide)]; rfl
      out_le := Nat.zero_le _
      count := by simp
      stop := by rw [g3v _ (by omega), P.stop]
      nmax := P.lmax
      outRows := fun k hk => by simp at hk
      remRows := by
        simp only [Nat.mul_zero, Nat.add_zero]
        exact ((P.rows.upd _ (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega)).upd _
          (by rw [word_length]; omega)
      cdp := by rw [g3v _ (by omega), P.cdp]
      cp_le := P.cp_le
      cp_mod := P.cp_mod
      cde := by rw [g3v _ (by omega), P.cde]
      e_lt := P.e_lt
      tree := by rw [g3v _ (by omega), P.tree]
      lvlw := by rw [vap (by omega), vap (by omega), val_upd_same _ _ (by omega)]
      lvl_lt := by omega
      idx := P.idx }
  have H : EvmHoare fns ctx rank hidden (Line w G []) (ClimbInv ctx.calldata w E top) R
      (EvmDsl.seqList [
        put Zku1.kLVL (ld 0x4a0),
        put 0x420 (EvmDsl.pushNat 0x500), put 0x440 (EvmDsl.pushNat 0x500),
        EvmDsl.whileDo (EvmDsl.eLt (ld 0x420) (ld 0x400)) parentS,
        put 0x400 (ld 0x440), adv 0x4a0 1]) := by
    refine hoare_seq (krun_line hH hc k1) (hoare_seq (krun_line hH hc k2) (hoare_seq (krun_line hH hc k3)
      (hoare_seq (Tactics.hoare_weaken (fun t ht => ⟨G3, [], L, 0, cp, ht, PS, by simp,
        by rw [g3v _ (by omega), P.lvl]⟩) (fun _ h => h) (fun _ h => h)
        (pass_line (spec := passRows ℓ L (sibsAt ctx.calldata cp E)) hR hc hfn hrank)) ?_)))
    intro t ⟨G', Out, r, cp', ht, P', hsp, hl⟩
    have k4 : krun cv cds ctx.calldata (.seq (put 0x400 (ld 0x440)) (adv 0x4a0 1)) (G', []) =
        some (ViewCall.upd (ViewCall.upd G' 1024 (word (val G' 1088))) 1184
          (word ((val (ViewCall.upd G' 1024 (word (val G' 1088))) 1184 + 1) % 2 ^ 256)), []) := rfl
    rw [P'.wp, vap (show 1184 + 32 ≤ 1024 ∨ 1024 + 32 ≤ 1184 by omega), hl,
      Nat.mod_eq_of_lt (show ℓ + 1 < 2 ^ 256 by omega)] at k4
    refine Tactics.hoare_weaken (fun _ h => h) (fun u hu => ?_) (fun _ h => h) (krun_line hH hc k4) t ht
    have hcount := P'.count
    have hol := P'.out_le
    simp only [List.length_nil, Nat.add_zero] at hcount
    have hlm := P.lmax
    have hcpE := P'.cp_le
    have heE := P'.e_lt
    refine ⟨_, Out, cp', ℓ + 1, hu, by omega, by omega, ?_, ?_⟩
    · exact { lvl := val_upd_same _ _ (by omega)
              rows := (P'.outRows.upd _ (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega)
              stop := by rw [vap (by omega), val_upd_same _ _ (by omega)]
              lmax := by have := P.lmax; omega
              cdp := by rw [vap (by omega), vap (by omega), P'.cdp]
              cp_le := P'.cp_le
              cp_mod := P'.cp_mod
              cde := by rw [vap (by omega), vap (by omega), P'.cde]
              e_lt := P'.e_lt
              tree := by rw [vap (by omega), vap (by omega), P'.tree]
              idx := passRows_idx ℓ _ L _ Out _ hsp P.idx }
    · rw [htop, show 18 - ℓ = (18 - (ℓ + 1)) + 1 by omega, levels, hsp]
  exact H s hs

/-- **The 17 levels**: from rows `L` and the sibling pointer, the climb either stops without a
normal return or leaves the rows and siblings `levels 17 1` returns. -/
theorem climb_line (hR : NoFinOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds)
    (hfn : fns[10]? = some Zku1.fKNode) (hrank : 10 < rank) {E : Nat}
    {top : Option (List (Nat × Bytes) × List Bytes)} :
    EvmHoare fns ctx rank hidden
      (fun s => ∃ G L cp, Line w G [] s ∧ LState E (val G 1184) G L cp ∧
        top = levels 17 1 L (sibsAt ctx.calldata cp E))
      (fun s => ∃ G L cp, Line w G [] s ∧ LState E 18 G L cp ∧ top = some (L, sibsAt ctx.calldata cp E))
      R climbS := by
  have hH := hR.haltOk
  intro s ⟨G, L, cp, hs, P, htop⟩
  have k0 : krun cv cds ctx.calldata (put 0x4a0 (EvmDsl.pushNat 1)) (G, []) =
      some (ViewCall.upd G 1184 (word 1), []) := rfl
  have P1 : LState E 1 (ViewCall.upd G 1184 (word 1)) L cp :=
    { lvl := val_upd_same _ _ (by decide)
      rows := P.rows.upd _ (by rw [word_length]; omega)
      stop := by rw [vap (by omega), P.stop]
      lmax := P.lmax
      cdp := by rw [vap (by omega), P.cdp]
      cp_le := P.cp_le
      cp_mod := P.cp_mod
      cde := by rw [vap (by omega), P.cde]
      e_lt := P.e_lt
      tree := by rw [vap (by omega), P.tree]
      idx := P.idx }
  refine (hoare_seq (krun_line hH hc k0) (Tactics.hoare_weaken
    (fun t ht => (⟨_, L, cp, 1, ht, le_refl _, by omega, P1, htop⟩ : ClimbInv ctx.calldata w E top t))
    (fun _ h => h) (fun _ h => h) ?_)) s hs
  refine hoare_while hH hR.err
    (fun s t ⟨G, L, cp, ℓ, hs, h1, h2, P, ht⟩ k e => ⟨G, L, cp, ℓ, line_stable _ _ _ s t hs k e, h1, h2, P, ht⟩)
    ?_ (level_body hR hc hfn hrank)
  intro s ⟨G, L, cp, ℓ, hs, h1, h18, P, htop⟩
  have kc : krun cv cds ctx.calldata (EvmDsl.eLe (ld 0x4a0) (EvmDsl.pushNat 17)) (G, []) =
      some (G, [if (if 17 < val G 1184 then 1 else 0) = 0 then 1 else 0]) := rfl
  refine Tactics.hoare_weaken (fun _ h => h) (fun t ht => ?_) (fun _ h => h)
    (krun_sound (fns := fns) (rank := rank) (hidden := hidden) (w := w) hH hc _ kc) s hs
  refine branch_line (fun hne u hu => ⟨⟨G, L, cp, ℓ, hu, h1, h18, P, htop⟩, G, hu, by
      rw [P.lvl] at hne ⊢
      exact Nat.le_of_not_lt fun hgt => hne (by simp [hgt])⟩)
    (fun h0 u hu => by
      rw [P.lvl] at h0
      have : ℓ = 18 := by
        by_cases h : 17 < ℓ
        · omega
        · simp [h] at h0
      subst this
      exact ⟨G, L, cp, hu, P, htop⟩) ht

end Climb

/-! ## The leaves -/

/-- Record `k`'s index word and 512 leaf bytes, at `132 + 544 k`. -/
def recIdx (cd : Bytes) (k : Nat) : Nat := cw cd (132 + 544 * k)
def recLeaf (cd : Bytes) (k : Nat) : Bytes := cd.sliceD (164 + 544 * k) 512 0
/-- Record `k`'s row: its index and its leaf digest. -/
def leafRow (cd : Bytes) (k : Nat) : Nat × Bytes :=
  (recIdx cd k, hashLeaf (.keccak 32) 0 (recIdx cd k) (recLeaf cd k))

theorem leaf_e (cd : Bytes) (F : Nat → UInt8) (h416 : val F 416 = 512) :
    leafMem cd F = ViewCall.upd (ViewCall.upd (ViewCall.upd F 448 (word (lhdW (val F 128) (val F 224))))
      474 (cd.sliceD (val F 384) 512 0)) 32 (word (Bytes.keccak (rd (ViewCall.upd (ViewCall.upd F 448
        (word (lhdW (val F 128) (val F 224)))) 474 (cd.sliceD (val F 384) 512 0)) 448 538)).toNat) := by
  have a384 : val (ViewCall.upd F 448 (word (lhdW (val F 128) (val F 224)))) 384 = val F 384 := vap (by omega)
  have a416 : val (ViewCall.upd F 448 (word (lhdW (val F 128) (val F 224)))) 416 = 512 := by
    rw [vap (by omega), h416]
  have b416 : val (ViewCall.upd (ViewCall.upd F 448 (word (lhdW (val F 128) (val F 224)))) 474
      (cd.sliceD (val F 384) 512 0)) 416 = 512 := by
    rw [val, rd_upd_apart _ _ _ _ _ (by omega)]; exact a416
  simp only [leafMem]
  rw [a384, a416, b416]

theorem leaf_high (cd : Bytes) (F : Nat → UInt8) (h416 : val F 416 = 512) {a : Nat} (h : 986 ≤ a) :
    val (leafMem cd F) a = val F a := by
  rw [leaf_e cd F h416, vap (by omega), val, rd_upd_apart _ _ _ _ _ (by rw [sliceD_length]; omega)]
  exact vap (by omega)

theorem RowsAt.leaf {F : Nat → UInt8} {base : Nat} {L : List (Nat × Bytes)} (h : RowsAt F base L)
    (cd : Bytes) (h416 : val F 416 = 512) (hb : 986 ≤ base) : RowsAt (leafMem cd F) base L := by
  rw [leaf_e cd F h416]
  exact ((h.upd _ (by rw [word_length]; omega)).upd _ (by rw [sliceD_length]; omega)).upd _
    (by rw [word_length]; omega)

/-- The leaf loop after `k` records: `k` leaf rows at `0x500`, the record pointer at record `k`. -/
structure KState (cd : Bytes) (q E : Nat) (G : Nat → UInt8) (k : Nat) : Prop where
  wp : val G 1088 = 1280 + 64 * k
  cdp : val G 1120 = 132 + 544 * k
  stop : val G 1024 = 1280 + 64 * q
  kq : k ≤ q
  qmax : q ≤ 58
  rows : RowsAt G 1280 ((List.range k).map (leafRow cd))
  tree : val G 128 = 0
  ll : val G 416 = 512
  last : 0 < k → val G 224 = recIdx cd (k - 1)
  lt17 : ∀ j < k, recIdx cd j < 2 ^ 17
  inc : ∀ j, j + 1 < k → recIdx cd j < recIdx cd (j + 1)
  cde : val G 1152 = E
  e_lt : E < 2 ^ 32

section Leaves
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

def leafBody : EvmStmt := EvmDsl.seqList [
  EvmDsl.whenDo (EvmDsl.eGt (ld 0x440) (EvmDsl.pushNat 0x500))
    (chk (EvmDsl.eGt (EvmDsl.eCalldataLoad (ld 0x460)) (ld Zku1.kIDX))),
  put Zku1.kIDX (EvmDsl.eCalldataLoad (ld 0x460)),
  chk (EvmDsl.eLt (ld Zku1.kIDX) (EvmDsl.pushNat (2 ^ 17))),
  put Zku1.kLP (plus (ld 0x460) 32), Zku1.kLeaf, appendRow (ld Zku1.kIDX), adv 0x460 544]

theorem leaf_step (hR : NoFinOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds) {q E k : Nat}
    {G : Nat → UInt8} (K : KState ctx.calldata q E G k) (hk : k < q) :
    EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => ∃ G', Line w G' [] s ∧ KState ctx.calldata q E G' (k + 1)) R leafBody := by
  have hH := hR.haltOk
  have hq := K.qmax
  have heE := K.e_lt
  -- the order check on the index
  have kc : krun cv cds ctx.calldata (EvmDsl.eGt (ld 0x440) (EvmDsl.pushNat 0x500)) (G, []) =
      some (G, [if 1280 < val G 1088 then 1 else 0]) := rfl
  have ko : krun cv cds ctx.calldata (EvmDsl.eGt (EvmDsl.eCalldataLoad (ld 0x460)) (ld Zku1.kIDX)) (G, []) =
      some (G, [if val G 224 < cw ctx.calldata (val G 1120) then 1 else 0]) := rfl
  have hw : EvmHoare fns ctx rank hidden (Line w G [])
      (fun s => (0 < k → recIdx ctx.calldata (k - 1) < recIdx ctx.calldata k) ∧ Line w G [] s) R
      (EvmDsl.whenDo (EvmDsl.eGt (ld 0x440) (EvmDsl.pushNat 0x500))
        (chk (EvmDsl.eGt (EvmDsl.eCalldataLoad (ld 0x460)) (ld Zku1.kIDX)))) := by
    refine hoare_seq (Tactics.hoare_weaken (fun _ h => h)
      (fun _ h => branch_line (Ib := Line w G []) (Q := fun s => k = 0 ∧ Line w G [] s)
        (fun _ t ht => ht) (fun h0 t ht => ⟨by rw [K.wp] at h0; simp at h0; omega, ht⟩) h)
      (fun _ h => h) (krun_sound hH hc _ kc)) ?_
    refine hoare_if hH (fun s t h k' e => ⟨h.1, line_stable _ _ _ s t h.2 k' e⟩) ?_ ?_
    · refine Tactics.hoare_weaken (fun _ h => h) (fun t ht => ⟨fun hk0 => ?_, ht.2⟩) (fun _ h => h)
        (chk_line hR hc ko)
      have hv := ht.1
      rw [K.cdp, K.last hk0] at hv
      simp at hv
      unfold recIdx at hv ⊢
      rw [show 132 + 544 * k = 132 + 544 * k from rfl] at hv
      simpa [show k - 1 + 1 = k by omega] using hv
    · exact hoare_assume fun h0 => Tactics.hoare_skip fun s hs => ⟨fun hk0 => by omega, hs⟩
  let wp := 1280 + 64 * k
  have hwp : wp = 1280 + 64 * k := rfl
  have hr := cw_lt ctx.calldata (132 + 544 * k)
  let G1 := ViewCall.upd G 224 (word (recIdx ctx.calldata k))
  let G2 := ViewCall.upd G1 384 (word (164 + 544 * k))
  have k2 : krun cv cds ctx.calldata (put Zku1.kIDX (EvmDsl.eCalldataLoad (ld 0x460))) (G, []) = some (G1, []) := by
    show some (ViewCall.upd G 224 (word (cw ctx.calldata (val G 1120))), []) = _; rw [K.cdp]; rfl
  have k3 : krun cv cds ctx.calldata (EvmDsl.eLt (ld Zku1.kIDX) (EvmDsl.pushNat (2 ^ 17))) (G1, []) =
      some (G1, [if val G1 224 < 2 ^ 17 then 1 else 0]) := rfl
  have g1r : val G1 224 = (recIdx ctx.calldata k) := val_upd_same _ _ hr
  have k4 : krun cv cds ctx.calldata (put Zku1.kLP (plus (ld 0x460) 32)) (G1, []) = some (G2, []) := by
    show some (ViewCall.upd G1 384 (word ((val G1 1120 + 32) % 2 ^ 256)), []) = _
    rw [vap (by omega), K.cdp, Nat.mod_eq_of_lt (by omega), show 132 + 544 * k + 32 = 164 + 544 * k by omega]
  have g2 : ∀ b, b + 32 ≤ 224 ∨ (256 ≤ b ∧ b + 32 ≤ 384) ∨ 416 ≤ b → val G2 b = val G b := by
    intro b hb; rw [vap (by omega), vap (by omega)]
  have g2ll : val G2 416 = 512 := by rw [g2 _ (by omega), K.ll]
  let G3 := leafMem ctx.calldata G2
  have g3 : ∀ b, 986 ≤ b → val G3 b = val G b := by
    intro b hb; rw [leaf_high ctx.calldata G2 g2ll hb, g2 _ (by omega)]
  have g3r : val G3 224 = (recIdx ctx.calldata k) := by
    rw [leaf_apart ctx.calldata G2 (by omega) (by omega), vap (by omega), g1r]
  have g3t : val G3 128 = 0 := by rw [leaf_apart ctx.calldata G2 (by omega) (by omega), g2 _ (by omega), K.tree]
  have g3ll : val G3 416 = 512 := by rw [leaf_apart ctx.calldata G2 (by omega) (by omega), g2ll]
  have g3wp : val G3 1088 = wp := by rw [g3 _ (by omega), K.wp]
  have g3cdp : val G3 1120 = 132 + 544 * k := by rw [g3 _ (by omega), K.cdp]
  let G6 := ViewCall.upd (ViewCall.upd (ViewCall.upd G3 wp (word (recIdx ctx.calldata k))) (wp + 32) (word (val G3 32))) 1088
    (word (wp + 64))
  have k6 : krun cv cds ctx.calldata (appendRow (ld Zku1.kIDX)) (G3, []) = some (G6, []) := by
    show some (ViewCall.upd (ViewCall.upd (ViewCall.upd G3 (val G3 1088) (word (val G3 224)))
      ((val (ViewCall.upd G3 (val G3 1088) (word (val G3 224))) 1088 + 32) % 2 ^ 256)
      (word (val (ViewCall.upd G3 (val G3 1088) (word (val G3 224))) 32))) 1088 (word ((val
      (ViewCall.upd (ViewCall.upd G3 (val G3 1088) (word (val G3 224)))
      ((val (ViewCall.upd G3 (val G3 1088) (word (val G3 224))) 1088 + 32) % 2 ^ 256)
      (word (val (ViewCall.upd G3 (val G3 1088) (word (val G3 224))) 32))) 1088 + 64) % 2 ^ 256)), []) = _
    simp (disch := omega) only [vap, g3wp, g3r, Nat.mod_eq_of_lt]
    rfl
  have g6 : ∀ b, b + 32 ≤ 1088 ∨ (1120 ≤ b ∧ b + 32 ≤ wp) → val G6 b = val G3 b := by
    intro b hb; rw [vap (by omega), vap (by omega), vap (by omega)]
  let G7 := ViewCall.upd G6 1120 (word (132 + 544 * (k + 1)))
  have k7 : krun cv cds ctx.calldata (adv 0x460 544) (G6, []) = some (G7, []) := by
    show some (ViewCall.upd G6 1120 (word ((val G6 1120 + 544) % 2 ^ 256)), []) = _
    rw [g6 _ (by omega), g3cdp, Nat.mod_eq_of_lt (by omega), show 132 + 544 * k + 544 = 132 + 544 * (k + 1) by omega]
  have g7 : ∀ b, b + 32 ≤ 1088 → val G7 b = val G3 b := by
    intro b hb; rw [vap (by omega), g6 _ (by omega)]
  have hleaf : (recIdx ctx.calldata k) < 2 ^ 17 → rd G3 32 32 =
      hashLeaf (.keccak 32) 0 (recIdx ctx.calldata k) (ctx.calldata.sliceD (164 + 544 * k) 512 0) := fun h17 =>
    leaf_hash ctx.calldata G2 (t := 0) (i := (recIdx ctx.calldata k)) (p := 164 + 544 * k) (L := 512)
      (by rw [g2 _ (by omega), K.tree]) (by rw [vap (by omega), g1r])
      (val_upd_same _ _ (by omega)) g2ll (by decide) (by omega) (by decide)
  have hlen : ((List.range k).map (leafRow ctx.calldata)).length = k := by simp
  refine hoare_seq hw (hoare_assume fun hord => hoare_seq (krun_line hH hc k2)
    (hoare_seq (chk_line hR hc k3) (hoare_assume fun h17 => hoare_seq (krun_line hH hc k4)
    (hoare_seq (krun_line hH hc (leaf_run cv cds ctx.calldata G2)) (hoare_seq (krun_line hH hc k6)
    (Tactics.hoare_weaken (fun _ h => h) (fun t ht => ⟨G7, ht, ?_⟩) (fun _ h => h)
      (krun_line hH hc k7)))))))
  rw [g1r] at h17
  have h17' : (recIdx ctx.calldata k) < 2 ^ 17 := by simpa using h17
  have r3 : RowsAt G3 1280 ((List.range k).map (leafRow ctx.calldata)) :=
    RowsAt.leaf ((K.rows.upd _ (by rw [word_length]; omega)).upd _ (by rw [word_length]; omega)) ctx.calldata g2ll
      (by omega)
  have r7 : RowsAt G7 1280 ((List.range k).map (leafRow ctx.calldata)) := by
    refine (((r3.upd _ ?_).upd _ ?_).upd _ ?_).upd _ ?_ <;> rw [word_length] <;> rw [hlen] <;> omega
  exact {
    wp := by rw [vap (by omega), val_upd_same _ _ (by omega)]; omega
    cdp := val_upd_same _ _ (by omega)
    stop := by rw [g7 _ (by omega), g3 _ (by omega), K.stop]
    kq := hk
    qmax := hq
    rows := by
      rw [List.range_succ, List.map_append, List.map_singleton]
      refine r7.snoc ?_ ?_
      · rw [hlen, vap (by omega), vap (by omega), vap (by omega), val_upd_same _ _ (by omega)]; rfl
      · rw [hlen, rap (by omega), rap (by omega), show 1280 + 64 * k + 32 = wp + 32 from rfl, rd_upd_word]
        show word (Bytes.toNat (rd G3 32 32)) = _
        rw [word_toNat (rd_length _ _ _), hleaf h17']; simp only [leafRow, recLeaf]
    tree := by rw [g7 _ (by omega), g3t]
    ll := by rw [g7 _ (by omega), g3ll]
    last := fun _ => by rw [g7 _ (by omega), g3r]; simp
    lt17 := fun j hj => by
      by_cases hjk : j < k
      · exact K.lt17 j hjk
      · rw [show j = k by omega]; exact h17'
    inc := fun j hj => by
      by_cases hjk : j + 1 < k
      · exact K.inc j hjk
      · have := hord (by omega); rw [show j = k - 1 by omega, show k - 1 + 1 = k by omega]; exact this
    cde := by rw [vap (by omega), g6 _ (by omega), g3 _ (by omega), K.cde]
    e_lt := K.e_lt }
/-- **The leaf loop**: from `stopPtr = 0x500 + 64 q`, the program hashes the `q` records into
rows, or stops without a normal return; at the end the indices are below `2^17` and strictly
increase. -/
theorem leaves_line (hR : NoFinOk R) {cv cds : Nat} (hc : CtxVals ctx cv cds) {q E : Nat}
    (hq : q ≤ 58) (hE : E < 2 ^ 32) :
    EvmHoare fns ctx rank hidden
      (fun s => ∃ G, Line w G [] s ∧ val G 1024 = 1280 + 64 * q ∧ val G 1152 = E)
      (fun s => ∃ G, Line w G [] s ∧ KState ctx.calldata q E G q) R leavesS := by
  have hH := hR.haltOk
  intro s ⟨G, hs, h1024, h1152⟩
  let G0 := ViewCall.upd (ViewCall.upd (ViewCall.upd (ViewCall.upd G 128 (word 0)) 416 (word 512)) 1088
    (word 1280)) 1120 (word 132)
  have K0 : KState ctx.calldata q E G0 0 :=
    { wp := by rw [vap (by omega), val_upd_same _ _ (by decide)]
      cdp := by rw [val_upd_same _ _ (by decide)]
      stop := by rw [vap (by omega), vap (by omega), vap (by omega), vap (by omega), h1024]
      kq := Nat.zero_le _
      qmax := hq
      rows := fun k hk => by simp at hk
      tree := by rw [vap (by omega), vap (by omega), vap (by omega), val_upd_same _ _ (by decide)]
      ll := by rw [vap (by omega), vap (by omega), val_upd_same _ _ (by decide)]
      last := fun h => absurd h (Nat.lt_irrefl 0)
      lt17 := fun j hj => absurd hj (Nat.not_lt_zero _)
      inc := fun j hj => absurd hj (Nat.not_lt_zero _)
      cde := by rw [vap (by omega), vap (by omega), vap (by omega), vap (by omega), h1152]
      e_lt := hE }
  have k1 : krun cv cds ctx.calldata (put Zku1.kTREE (EvmDsl.pushNat 0)) (G, []) =
      some (ViewCall.upd G 128 (word 0), []) := rfl
  have k2 : krun cv cds ctx.calldata (put Zku1.kLL (EvmDsl.pushNat 512)) (ViewCall.upd G 128 (word 0), []) =
      some (ViewCall.upd (ViewCall.upd G 128 (word 0)) 416 (word 512), []) := rfl
  have k3 : krun cv cds ctx.calldata (put 0x440 (EvmDsl.pushNat 0x500))
      (ViewCall.upd (ViewCall.upd G 128 (word 0)) 416 (word 512), []) =
      some (ViewCall.upd (ViewCall.upd (ViewCall.upd G 128 (word 0)) 416 (word 512)) 1088 (word 1280), []) := rfl
  have k4 : krun cv cds ctx.calldata (put 0x460 (EvmDsl.pushNat 132))
      (ViewCall.upd (ViewCall.upd (ViewCall.upd G 128 (word 0)) 416 (word 512)) 1088 (word 1280), []) =
      some (G0, []) := rfl
  refine (hoare_seq (krun_line hH hc k1) (hoare_seq (krun_line hH hc k2) (hoare_seq (krun_line hH hc k3)
    (hoare_seq (Tactics.hoare_weaken (fun _ h => h)
      (fun t ht => (⟨G0, 0, ht, K0⟩ : ∃ G k, Line w G [] t ∧ KState ctx.calldata q E G k))
      (fun _ h => h) (krun_line hH hc k4)) ?_)))) s hs
  refine hoare_while hH hR.err (Ib := fun s => ∃ G k, Line w G [] s ∧ KState ctx.calldata q E G k ∧ k < q)
    (fun s t ⟨G, k, hs, K⟩ k' e => ⟨G, k, line_stable _ _ _ s t hs k' e, K⟩) ?_ ?_
  · intro s ⟨G, k, hs, K⟩
    have kc : krun cv cds ctx.calldata (EvmDsl.eLt (ld 0x440) (ld 0x400)) (G, []) =
        some (G, [if val G 1088 < val G 1024 then 1 else 0]) := rfl
    refine Tactics.hoare_weaken (fun _ h => h) (fun t ht => ?_) (fun _ h => h)
      (krun_sound (fns := fns) (rank := rank) (hidden := hidden) (w := w) hH hc _ kc) s hs
    rw [K.wp, K.stop] at ht
    have kq := K.kq
    exact branch_line (fun hne u hu => ⟨G, k, hu, K, by simp at hne; omega⟩)
      (fun h0 u hu => ⟨G, hu, by
        have : k = q := by simp at h0; omega
        exact this ▸ K⟩) ht
  · intro s ⟨G, k, hs, K, hk⟩
    exact Tactics.hoare_weaken (fun _ h => h) (fun t ⟨G', ht, K'⟩ => ⟨G', k + 1, ht, K'⟩) (fun _ h => h)
      (leaf_step (w := w) hR hc K hk) s hs

end Leaves

/-! ## The handler -/

/-- What a normal return of `verify` says about the call data: `q` records with indices below
`2^17` strictly increasing, the 17 levels of `passRows` from their leaf rows use up the siblings
and leave one row whose digest is `r`, and the output is the word `1` exactly when the call data's
root is `r`. -/
def JOk (cd : Bytes) (o : Bytes) : Prop :=
  ∃ q E L, q = cw cd 100 ∧ 1 ≤ q ∧ q ≤ 58 ∧ E = cw cd 36 + 68 ∧ 132 + 544 * q ≤ E ∧
    (E - (132 + 544 * q)) % 32 = 0 ∧ (∀ j < q, recIdx cd j < 2 ^ 17) ∧
    (∀ j, j + 1 < q → recIdx cd j < recIdx cd (j + 1)) ∧
    levels 17 1 ((List.range q).map (leafRow cd)) (sibsAt cd (132 + 544 * q) E) = some (L, []) ∧
    o = Zku1.w32 (if cd.sliceD 68 32 0 = (L.headD (0, [])).2 then 1 else 0)

def JExit (cd : Bytes) (w0 : World) : Except Fault Frame.Exit → Prop
  | .ok (.finished o t) => JOk cd o ∧ t.world = w0
  | _ => True

theorem jexit_nofin (cd : Bytes) (w0 : World) : NoFinOk (JExit cd w0) := by
  intro e he
  rcases e with f | x
  · trivial
  · cases x with
    | finished o t => exact absurd rfl (he o t)
    | reverted _ _ => trivial
    | halted _ _ => trivial

theorem jexit_obs {cd : Bytes} {w0 : World} (e₁ e₂ : Except Fault Frame.Exit)
    (h : ExitObsEq e₁ e₂) (h2 : JExit cd w0 e₂) : JExit cd w0 e₁ := by
  rcases e₁ with f₁ | x₁ <;> rcases e₂ with f₂ | x₂
  · trivial
  · cases x₂ <;> exact h.elim
  · cases x₁ <;> exact h.elim
  · cases x₁ <;> cases x₂ <;> first | exact h.elim | trivial | skip
    exact ⟨h.1 ▸ h2.1, h.2.world.trans h2.2⟩

theorem w32_word {v : Nat} (h : v < 2 ^ 256) : Zku1.w32 v = word v := (word_eq_w32 h).symm

section Verify
variable {ctx : CallContext} {w : World}

theorem verify_body {cds : Nat} (hc : CtxVals ctx 0 cds) (G : Nat → UInt8) :
    EvmHoare Jsp2Tree.prog.fns ctx Jsp2Tree.prog.fns.size 0 (Line w G []) (fun _ => False)
      (JExit ctx.calldata w) verifyS := by
  have hR := jexit_nofin ctx.calldata w
  have hH := hR.haltOk
  have hfn := prog_fn10
  have hrank : 10 < Jsp2Tree.prog.fns.size := by rw [prog_size]; decide
  let cd := ctx.calldata
  let q := cw cd 100
  let len := cw cd 36
  have c1 : krun 0 cds cd (EvmDsl.eIsZero EvmDsl.eCallvalue) (G, []) = some (G, [1]) := rfl
  have c2 : krun 0 cds cd (EvmDsl.eEq (EvmDsl.eCalldataLoad (EvmDsl.pushNat 4)) (EvmDsl.pushNat 32)) (G, []) =
      some (G, [if cw cd 4 = 32 then 1 else 0]) := rfl
  have c3 : krun 0 cds cd (EvmDsl.eLe (EvmDsl.eCalldataLoad (EvmDsl.pushNat 36))
      (EvmDsl.pushNat (64 + 58 * (544 + 17 * 32)))) (G, []) =
      some (G, [if (if 63168 < len then 1 else 0) = 0 then 1 else 0]) := rfl
  refine hoare_seq (chk_line hR hc c1) (hoare_assume fun _ =>
    hoare_seq (chk_line hR hc c2) (hoare_assume fun _ => hoare_seq (chk_line hR hc c3)
      (hoare_assume fun h3 => ?_)))
  have hlen : len ≤ 63168 := Nat.le_of_not_lt fun h => h3 (by simp [h])
  let E := len + 68
  let G1 := ViewCall.upd G 1152 (word E)
  have s4 : krun 0 cds cd (put 0x480 (plus (EvmDsl.eCalldataLoad (EvmDsl.pushNat 36)) 68)) (G, []) =
      some (G1, []) := by
    show some (ViewCall.upd G 1152 (word ((len + 68) % 2 ^ 256)), []) = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have g1E : val G1 1152 = E := val_upd_same _ _ (by omega)
  have c5 : krun 0 cds cd (EvmDsl.eLe (ld 0x480) EvmDsl.eCalldataSize) (G1, []) =
      some (G1, [if (if cds < val G1 1152 then 1 else 0) = 0 then 1 else 0]) := rfl
  have c6 : krun 0 cds cd (EvmDsl.eAnd (EvmDsl.eGt (EvmDsl.eCalldataLoad (EvmDsl.pushNat 100)) (EvmDsl.pushNat 0))
      (EvmDsl.eLe (EvmDsl.eCalldataLoad (EvmDsl.pushNat 100)) (EvmDsl.pushNat 58))) (G1, []) =
      some (G1, [(if 0 < q then 1 else 0) &&& (if (if 58 < q then 1 else 0) = 0 then 1 else 0)]) := rfl
  refine hoare_seq (krun_line hH hc s4) (hoare_seq (chk_line hR hc c5) (hoare_assume fun _ =>
    hoare_seq (chk_line hR hc c6) (hoare_assume fun h6 => ?_)))
  have hq1 : 0 < q := Nat.pos_of_ne_zero fun h => h6 (by simp [h])
  have hq58 : q ≤ 58 := Nat.le_of_not_lt fun h => h6 (by simp [h])
  have c7 : krun 0 cds cd (EvmDsl.eLe (EvmDsl.eAdd (EvmDsl.pushNat 132)
      (EvmDsl.eMul (EvmDsl.eCalldataLoad (EvmDsl.pushNat 100)) (EvmDsl.pushNat 544))) (ld 0x480)) (G1, []) =
      some (G1, [if (if val G1 1152 < (132 + q * 544 % 2 ^ 256) % 2 ^ 256 then 1 else 0) = 0 then 1 else 0]) :=
    rfl
  have c8 : krun 0 cds cd (EvmDsl.eIsZero (EvmDsl.eAnd (EvmDsl.eSub (ld 0x480)
      (EvmDsl.eAdd (EvmDsl.pushNat 132) (EvmDsl.eMul (EvmDsl.eCalldataLoad (EvmDsl.pushNat 100))
        (EvmDsl.pushNat 544)))) (EvmDsl.pushNat 31))) (G1, []) =
      some (G1, [if ((2 ^ 256 + val G1 1152 - (132 + q * 544 % 2 ^ 256) % 2 ^ 256) % 2 ^ 256) &&& 31 = 0
        then 1 else 0]) := rfl
  refine hoare_seq (chk_line hR hc c7) (hoare_assume fun h7 => hoare_seq (chk_line hR hc c8)
    (hoare_assume fun h8 => ?_))
  rw [g1E, Nat.mod_eq_of_lt (show q * 544 < 2 ^ 256 by omega),
    Nat.mod_eq_of_lt (show 132 + q * 544 < 2 ^ 256 by omega)] at h7 h8
  have hrec : 132 + 544 * q ≤ E := by
    have : ¬ (E < 132 + q * 544) := fun h => h7 (by simp [h])
    omega
  have hmod : (E - (132 + 544 * q)) % 32 = 0 := by
    have h8' : (2 ^ 256 + E - (132 + q * 544)) % 2 ^ 256 &&& 31 = 0 := by simpa using h8
    rw [show (2 ^ 256 + E - (132 + q * 544)) % 2 ^ 256 = E - (132 + 544 * q) by omega,
      show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h8'
    omega
  let G2 := ViewCall.upd G1 1024 (word (1280 + 64 * q))
  have s9 : krun 0 cds cd (put 0x400 (EvmDsl.eAdd (EvmDsl.pushNat 0x500)
      (EvmDsl.eMul (EvmDsl.eCalldataLoad (EvmDsl.pushNat 100)) (EvmDsl.pushNat 64)))) (G1, []) =
      some (G2, []) := by
    show some (ViewCall.upd G1 1024 (word ((1280 + q * 64 % 2 ^ 256) % 2 ^ 256)), []) = _
    rw [Nat.mod_eq_of_lt (show q * 64 < 2 ^ 256 by omega),
      Nat.mod_eq_of_lt (show 1280 + q * 64 < 2 ^ 256 by omega), Nat.mul_comm q 64]
  have hE32 : E < 2 ^ 32 := by omega
  refine hoare_seq (krun_line hH hc s9) (hoare_seq (Tactics.hoare_weaken
    (fun t ht => ⟨G2, ht, val_upd_same _ _ (by omega), by rw [vap (by omega), g1E]⟩)
    (fun t ⟨G3, ht, K⟩ => (⟨⟨K.lt17, K.inc⟩, G3, ht, K⟩ : ((∀ j < q, recIdx cd j < 2 ^ 17) ∧
      (∀ j, j + 1 < q → recIdx cd j < recIdx cd (j + 1))) ∧ ∃ G3, Line w G3 [] t ∧ KState cd q E G3 q))
    (fun _ h => h) (leaves_line (q := q) (E := E) hR hc hq58 hE32))
    (hoare_assume fun hidx => ?_))
  let top := levels 17 1 ((List.range q).map (leafRow cd)) (sibsAt cd (132 + 544 * q) E)
  refine hoare_seq (Tactics.hoare_weaken (fun t ⟨G3, ht, K⟩ => (⟨G3, (List.range q).map (leafRow cd),
      132 + 544 * q, ht, ?_, rfl⟩ : ∃ G L cp, Line w G [] t ∧ LState E (val G 1184) G L cp ∧
        top = levels 17 1 L (sibsAt cd cp E))) (fun _ h => h) (fun _ h => h)
    (climb_line (top := top) hR hc hfn hrank)) ?_
  · intro t ⟨G4, L', cp', ht, P, htop⟩
    have c10 : krun 0 cds cd (EvmDsl.eEq (ld 0x460) (ld 0x480)) (G4, []) =
        some (G4, [if val G4 1120 = val G4 1152 then 1 else 0]) := rfl
    have c11 : krun 0 cds cd (EvmDsl.eEq (ld 0x400) (EvmDsl.pushNat (0x500 + 64))) (G4, []) =
        some (G4, [if val G4 1024 = 1344 then 1 else 0]) := rfl
    let G5 := ViewCall.upd G4 352 (word (if val G4 1312 = cw cd 68 then 1 else 0))
    have s12 : krun 0 cds cd (put Zku1.kA (EvmDsl.eEq (ld (0x500 + 32))
        (EvmDsl.eCalldataLoad (EvmDsl.pushNat 68)))) (G4, []) = some (G5, []) := rfl
    have r1 : krun 0 cds cd (EvmDsl.pushNat 32) (G5, []) = some (G5, [32]) := rfl
    have r2 : krun 0 cds cd (EvmDsl.pushNat Zku1.kA) (G5, [32]) = some (G5, [352, 32]) := rfl
    refine (hoare_seq (chk_line hR hc c10) (hoare_assume fun h10 => hoare_seq (chk_line hR hc c11)
      (hoare_assume fun h11 => hoare_seq (krun_line hH hc s12) (hoare_seq (krun_sound hH hc _ r1)
        (hoare_seq (krun_sound hH hc _ r2) (Tactics.hoare_weaken (fun _ h => h) (fun _ h => h)
          (fun o ho => ?_) (line_ret (out := rd G5 352 32) rfl))))))) t ht
    rcases o with f | x
    · trivial
    · cases x with
      | finished o u =>
        refine ⟨?_, ho.2⟩
        have hcp : cp' = E := by rw [← P.cdp, ← P.cde]; simpa using h10
        have hone : L'.length = 1 := by
          have := P.stop; rw [show val G4 1024 = 1344 by simpa using h11] at this; omega
        obtain ⟨⟨i0, d0⟩, hL⟩ : ∃ x, L' = [x] := by
          match L', hone with
          | [x], _ => exact ⟨x, rfl⟩
        subst hL
        have hrow := (P.rows 0 (by simp)).2
        simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hrow
        rw [hcp, sibsAt_nil] at htop
        refine ⟨q, E, [(i0, d0)], rfl, hq1, hq58, rfl, hrec, hmod,
          hidx.1, hidx.2, htop, ?_⟩
        have hrow' : rd G4 1312 32 = d0 := hrow
        have hd0 : d0.length = 32 := by rw [← hrow', rd_length]
        have hv : val G4 1312 = Bytes.toNat d0 := by show Bytes.toNat (rd G4 1312 32) = _; rw [hrow']
        rw [ho.1]
        show rd (ViewCall.upd G4 352 (word (if val G4 1312 = cw cd 68 then 1 else 0))) 352 32 = _
        rw [rd_upd_word]
        by_cases e : cd.sliceD 68 32 0 = d0
        · have h1 : val G4 1312 = cw cd 68 := by rw [hv, cw, e]
          rw [show ([(i0, d0)].headD (0, [])).2 = d0 from rfl]
          have e' : ctx.calldata.sliceD 68 32 0 = d0 := e
          simp only [h1, e', ↓reduceIte]
          exact word_eq_w32 (v := 1) (by decide)
        · have h0 : val G4 1312 ≠ cw cd 68 := fun h =>
            e (toNat_inj (by rw [sliceD_length, hd0]) (by rw [← hv]; exact h.symm))
          rw [show ([(i0, d0)].headD (0, [])).2 = d0 from rfl]
          have e' : ¬ ctx.calldata.sliceD 68 32 0 = d0 := e
          simp only [h0, e', ↓reduceIte]
          exact word_eq_w32 (v := 0) (by decide)
      | reverted _ _ => trivial
      | halted _ _ => trivial
  · exact { lvl := rfl
            rows := K.rows
            stop := by rw [K.stop]; simp
            lmax := by simp; omega
            cdp := K.cdp
            cp_le := hrec
            cp_mod := hmod
            cde := K.cde
            e_lt := hE32
            tree := K.tree
            idx := fun x hx => by
              simp only [List.mem_map, List.mem_range] at hx
              obtain ⟨j, hj, rfl⟩ := hx
              exact K.lt17 j hj }
end Verify

/-! ## The call data -/

theorem drop_flatMap {α : Type} (f : α → Bytes) (n : Nat) :
    ∀ (k : Nat) (l : List α) (rest : Bytes), (∀ x ∈ l, (f x).length = n) → k ≤ l.length →
      (l.flatMap f ++ rest).drop (n * k) = (l.drop k).flatMap f ++ rest
  | 0, l, rest, _, _ => by simp
  | k + 1, [], rest, _, h => by simp at h
  | k + 1, x :: l, rest, hf, h => by
    rw [List.flatMap_cons, List.append_assoc,
      show n * (k + 1) = (f x).length + n * k by rw [hf x List.mem_cons_self, Nat.mul_succ, Nat.add_comm],
      List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
      drop_flatMap f n k l rest (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (by simp at h; omega)]
    rfl

theorem increasing_of : ∀ (l : List Nat), (∀ j (h : j + 1 < l.length), l[j] < l[j + 1]) →
    increasing l = true
  | [], _ => by simp [increasing]
  | [_], _ => by simp [increasing]
  | a :: b :: t, h => by
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h 0 (by simp), increasing_of (b :: t) fun j hj => h (j + 1) (by simp at hj ⊢; omega)⟩

/-- The merged opening: root, count, records (index word, 512 leaf bytes), 32-byte siblings. -/
def jsp2Opening (root : Bytes) (recs : List (Nat × Bytes)) (sibs : List Bytes) : Bytes :=
  root ++ (Zku1.w32 recs.length ++ (recs.flatMap (fun x => Zku1.w32 x.1 ++ x.2) ++ sibs.flatten))

/-- `binVerifyJsp2Tree(bytes)`'s call data for the opening, as `Jsp2Tree.call` lays it out. -/
def jsp2Call (root : Bytes) (recs : List (Nat × Bytes)) (sibs : List Bytes) : Bytes :=
  Zku1.sel "binVerifyJsp2Tree(bytes)" ++ (Zku1.w32 0x20 ++
    (Zku1.w32 (jsp2Opening root recs sibs).length ++ Zku1.pad32 (jsp2Opening root recs sibs)))

theorem rec_slices (recs : List (Nat × Bytes)) (hrecs : ∀ x ∈ recs, x.2.length = 512) (rest : Bytes)
    (k : Nat) (hk : k < recs.length) :
    (recs.flatMap (fun x => Zku1.w32 x.1 ++ x.2) ++ rest).sliceD (544 * k) 32 0 = Zku1.w32 (recs[k]).1 ∧
    (recs.flatMap (fun x => Zku1.w32 x.1 ++ x.2) ++ rest).sliceD (544 * k + 32) 512 0 = (recs[k]).2 := by
  have hf : ∀ x ∈ recs, (Zku1.w32 x.1 ++ x.2).length = 544 := by
    intro x hx; rw [List.length_append, w32_length, hrecs x hx]
  have hd := drop_flatMap _ 544 k recs rest hf (Nat.le_of_lt hk)
  rw [List.drop_eq_getElem_cons hk, List.flatMap_cons] at hd
  have hl := hrecs _ (List.getElem_mem hk)
  constructor
  · rw [List.sliceD, hd, List.append_assoc, List.append_assoc,
      List.takeD_eq_take _ (by simp [w32_length]), List.take_left' (w32_length _)]
  · rw [List.sliceD, ← List.drop_drop, hd, List.append_assoc, List.append_assoc,
      List.drop_left' (w32_length _), List.takeD_eq_take _ (by simp [hl]), List.take_left' hl]

theorem sib_slices (sibs : List Bytes) (hs : ∀ x ∈ sibs, x.length = 32) (rest : Bytes) (j : Nat)
    (hj : j < sibs.length) : (sibs.flatten ++ rest).sliceD (32 * j) 32 0 = sibs[j] := by
  have hd := drop_flatMap id 32 j sibs rest hs (Nat.le_of_lt hj)
  rw [List.drop_eq_getElem_cons hj, List.flatMap_cons] at hd
  rw [List.flatMap_id] at hd
  have hl := hs _ (List.getElem_mem hj)
  rw [List.sliceD, hd, List.append_assoc, List.takeD_eq_take _ (by simp [hl]), id, List.take_left' hl]

theorem len_flatMap {α : Type} (f : α → Bytes) (n : Nat) :
    ∀ l : List α, (∀ x ∈ l, (f x).length = n) → (l.flatMap f).length = n * l.length
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      len_flatMap f n l (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.mul_succ,
      Nat.add_comm]

theorem route : ∃ L fb, Jsp2Tree.prog.main = EvmDsl.selectorDispatch L fb ∧
    firstMatch (selVal "binVerifyJsp2Tree(bytes)") L = some verifyS :=
  ⟨_, _, prog_main, by unfold firstMatch; exact ite_eq_left rfl⟩

/-- A call through the selector establishes the parser's postcondition
before any assumption on the layout of the opening. -/
theorem jexit_of_run {code : ByteArray} (hComp : Jsp2Tree.prog.compile = .ok code)
    {ctx : CallContext} (hCode : ctx.code = code) {cds : Nat} (hc : CtxVals ctx 0 cds)
    (h4 : 4 ≤ cds) (hsel : Bytes.toNat (ctx.calldata.sliceD 0 32 0) >>> 224 =
      (abiSelector32 "binVerifyJsp2Tree(bytes)").toNat)
    (s : Frame.State) (hEmpty : s.machine.stack = []) :
    JExit ctx.calldata s.world (Frame.run ⟨0, ctx, s⟩) :=
  Tactics.hoare_to_jaune_run hComp hCode jexit_obs (fun _ f => f.elim)
    (main_line (jexit_nofin ctx.calldata s.world).haltOk hc route h4 hsel
      (fun G => verify_body hc G)) s hEmpty ⟨rfl, hEmpty⟩

/-- The outcome of a `binVerifyJsp2Tree` call: a normal return is the word `1` or `0` and says
the opening's root is `some r` and whether the call data's root is `r`; any other ending is
allowed. -/
def JResult (root : Bytes) (recs : List (Nat × Bytes)) (sibs : List Bytes) (w0 : World) :
    Except Fault Frame.Exit → Prop
  | .ok (.finished o t) =>
    (∃ r, rootFromOpening (.keccak 32) 0 17
        (recs.map fun x => (x.1, hashLeaf (.keccak 32) 0 x.1 x.2)) sibs = some r ∧
      o = Zku1.w32 (if root = r then 1 else 0)) ∧ t.world = w0
  | _ => True

/-- **`binVerifyJsp2Tree` of the emitted bytecode, on every opening it returns from.** Run the
bytes `EvmProg.compile` returns for `Jsp2Tree.prog` in Jaune from `pc = 0` with an empty stack and
any memory, gas and world, on the call data `Jsp2Tree.call` lays out for the opening
`root | count | records (index word, 512 leaf bytes) | 32-byte siblings` with zero value. Whenever
the frame returns normally, the merged opening of tree 0 at height 17,
`rootFromOpening (.keccak 32) 0 17` of the leaves `(index, hashLeaf (.keccak 32) 0 index leaf)` and
the siblings, is `some r`, and the output is the word `1` exactly when `root = r` (the word `0`
otherwise), with the world unchanged. So a return of the word `1` means the opening's root is
`root`, which is what a receiver relies on. The caller's call data discharges every hypothesis: a
32-byte root, record indices below `2^256` with 512-byte leaves, 32-byte siblings, call data
shorter than `2^256` bytes, no value. That the call returns on every well-formed opening is not
stated here. -/
theorem binVerifyJsp2Tree_call (code : ByteArray) (hComp : Jsp2Tree.prog.compile = .ok code)
    (ctx : CallContext) (hCode : ctx.code = code) (root : Bytes) (recs : List (Nat × Bytes))
    (sibs : List Bytes) (hr : root.length = 32) (hrecs : ∀ x ∈ recs, x.1 < 2 ^ 256 ∧ x.2.length = 512)
    (hsibs : ∀ x ∈ sibs, x.length = 32) (hsize : (jsp2Opening root recs sibs).length + 68 < 2 ^ 256)
    (hcd : ctx.calldata = jsp2Call root recs sibs) (hval : ctx.value = 0)
    (s : Frame.State) (hEmpty : s.machine.stack = []) :
    JResult root recs sibs s.world (Frame.run ⟨0, ctx, s⟩) := by
  let g : Nat × Bytes → Bytes := fun x => Zku1.w32 x.1 ++ x.2
  have hg : ∀ x ∈ recs, (g x).length = 544 := by
    intro x hx; show (Zku1.w32 x.1 ++ x.2).length = 544; rw [List.length_append, w32_length, (hrecs x hx).2]
  have hRl : (recs.flatMap g).length = 544 * recs.length := len_flatMap g 544 recs hg
  have hSl : sibs.flatten.length = 32 * sibs.length := by
    rw [← List.flatMap_id, len_flatMap id 32 sibs hsibs]
  have hop : (jsp2Opening root recs sibs).length = 64 + 544 * recs.length + 32 * sibs.length := by
    show (root ++ (Zku1.w32 recs.length ++ (recs.flatMap g ++ sibs.flatten))).length = _
    simp only [List.length_append, hr, w32_length, hRl, hSl]; omega
  let len := (jsp2Opening root recs sibs).length
  have hpad : Zku1.pad32 (jsp2Opening root recs sibs) = jsp2Opening root recs sibs := by
    rw [Zku1.pad32, hop]; simp; omega
  have hcd' : ctx.calldata = (Zku1.sel "binVerifyJsp2Tree(bytes)" ++ (Zku1.w32 0x20 ++ (Zku1.w32 len ++
      (root ++ Zku1.w32 recs.length)))) ++ (recs.flatMap g ++ sibs.flatten) := by
    rw [hcd, jsp2Call, hpad]; simp only [jsp2Opening, List.append_assoc]; rfl
  have hP : (Zku1.sel "binVerifyJsp2Tree(bytes)" ++ (Zku1.w32 0x20 ++ (Zku1.w32 len ++
      (root ++ Zku1.w32 recs.length)))).length = 132 := by simp [sel_length, w32_length, hr]
  have hcdl : ctx.calldata.length = 132 + 544 * recs.length + 32 * sibs.length := by
    rw [hcd']; simp only [List.length_append] at hP ⊢; rw [hRl, hSl]; omega
  have hc : CtxVals ctx 0 ctx.calldata.length := ⟨by rw [hval]; try rfl, Nat.mod_eq_of_lt (by omega)⟩
  have hcdA : ctx.calldata = Zku1.sel "binVerifyJsp2Tree(bytes)" ++ (Zku1.w32 0x20 ++ (Zku1.w32 len ++
      (root ++ (Zku1.w32 recs.length ++ (recs.flatMap g ++ sibs.flatten))))) := by
    rw [hcd']; simp only [List.append_assoc]
  have e36 : ctx.calldata.sliceD 36 32 0 = Zku1.w32 len := by
    rw [hcdA, slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length])
  have e68 : ctx.calldata.sliceD 68 32 0 = root := by
    rw [hcdA, slice_skip, slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length, hr])
  have e100 : ctx.calldata.sliceD 100 32 0 = Zku1.w32 recs.length := by
    rw [hcdA, slice_skip, slice_skip, slice_skip, slice_skip, slice_head]
    all_goals (try simp [sel_length, w32_length, hr])
  have c36 : cw ctx.calldata 36 = len := by rw [cw, e36, toNat_w32 (by omega)]
  have c100 : cw ctx.calldata 100 = recs.length := by rw [cw, e100, toNat_w32 (by omega)]
  have h512 : ∀ x ∈ recs, x.2.length = 512 := fun x hx => (hrecs x hx).2
  have hrow : ∀ k (hk : k < recs.length), leafRow ctx.calldata k =
      ((recs[k]).1, hashLeaf (.keccak 32) 0 (recs[k]).1 (recs[k]).2) := by
    intro k hk
    have sl := rec_slices recs h512 sibs.flatten k hk
    have ri : recIdx ctx.calldata k = (recs[k]).1 := by
      rw [recIdx, cw, hcd', slice_skip _ _ _ (by rw [hP]; omega), hP,
        show 132 + 544 * k - 132 = 544 * k by omega, sl.1, toNat_w32 (hrecs _ (List.getElem_mem hk)).1]
    have rl : recLeaf ctx.calldata k = (recs[k]).2 := by
      rw [recLeaf, hcd', slice_skip _ _ _ (by rw [hP]; omega), hP,
        show 164 + 544 * k - 132 = 544 * k + 32 by omega, sl.2]
    rw [leafRow, ri, rl]
  have hrows : (List.range recs.length).map (leafRow ctx.calldata) =
      recs.map fun x => (x.1, hashLeaf (.keccak 32) 0 x.1 x.2) := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact hrow k (by simpa using h1)
  have hsib : sibsAt ctx.calldata (132 + 544 * recs.length) (len + 68) = sibs := by
    apply List.ext_getElem (by simp [sibsAt]; omega)
    intro j h1 h2
    simp only [sibsAt, List.getElem_map, List.getElem_range]
    rw [hcd', slice_skip _ _ _ (by rw [hP]; omega), hP,
      show 132 + 544 * recs.length + 32 * j - 132 = (recs.flatMap g).length + 32 * j by rw [hRl]; omega,
      ← List.append_nil sibs.flatten, slice_skip _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.append_nil]
    rw [← List.append_nil sibs.flatten]
    exact sib_slices sibs hsibs [] j h2
  have hsel : Bytes.toNat (ctx.calldata.sliceD 0 32 0) >>> 224 =
      (abiSelector32 "binVerifyJsp2Tree(bytes)").toNat := by
    rw [hcdA]; exact selector_of _ _ (by simp [w32_length, hr]; omega)
  have run := jexit_of_run hComp hCode hc (by omega) hsel s hEmpty
  revert run
  generalize Frame.run ⟨0, ctx, s⟩ = e
  rcases e with f | x
  · intro _; trivial
  · cases x with
    | reverted _ _ => intro _; trivial
    | halted _ _ => intro _; trivial
    | finished o t =>
      rintro ⟨⟨q', E, L, hq', h1, h58, hE, hrec, hmod, hlt, hinc, hlev, ho⟩, hw⟩
      refine ⟨?_, hw⟩
      obtain rfl : q' = recs.length := hq'.trans c100
      obtain rfl : E = len + 68 := hE.trans (by rw [c36])
      rw [hrows, hsib] at hlev
      have hne : recs.map (fun x => (x.1, hashLeaf (.keccak 32) 0 x.1 x.2)) ≠ [] :=
        List.ne_nil_of_length_pos (by rw [List.length_map]; omega)
      have hidx : ∀ k (hk : k < recs.length), (recs[k]).1 = recIdx ctx.calldata k := by
        intro k hk; have := hrow k hk; rw [leafRow] at this
        exact (congrArg Prod.fst this).symm
      have hinc' : increasing ((recs.map fun x => (x.1, hashLeaf (.keccak 32) 0 x.1 x.2)).map (·.1)) = true := by
        apply increasing_of
        intro j hj
        simp only [List.map_map, List.length_map] at hj ⊢
        simp only [List.getElem_map, Function.comp]
        rw [hidx j (by omega), hidx (j + 1) hj]
        exact hinc j hj
      have hlast : (((recs.map fun x => (x.1, hashLeaf (.keccak 32) 0 x.1 x.2)).getLast?.map (·.1)).getD 0) <
          2 ^ 17 := by
        rw [List.getLast?_eq_getElem?]
        simp only [List.length_map, List.getElem?_map]
        rw [List.getElem?_eq_getElem (by omega)]
        simp only [Option.map_some, Option.getD_some]
        rw [hidx _ (by omega)]
        exact hlt _ (by omega)
      have hro := rootFromOpening_rows _ sibs hne hinc' hlast
      rw [hlev] at hro
      refine ⟨_, hro, ?_⟩
      rw [ho, e68]
#assert_std_axioms binVerifyJsp2Tree_call

#assert_std_axioms climb_rows climbAll_rows rootFromOpening_rows parent_spec pass_line climb_line
  leaves_line verify_body

end Dreggference.Evm.Jsp2TreeCall

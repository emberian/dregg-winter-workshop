import PanZk.WitnessedCall.ResponseWords
import PanZk.WitnessedCall.ResponseLayout

/-! # `PanZk.WitnessedCall.ResponseTree` — the parsed response as the prover lays it in the arena

The JSON documents of a response are hidden, and so is their shape. The prover lays each
document's parse tree in arena cells it chooses, and the regions of `ResponseJson.lean` check that
tree against the plaintext stream, node by node. This file says what a checked tree is.

A *value node* at cell `t` is two cells: `(start, end)` and `(kind, child)`. `start .. end` are the
value's bytes in the stream (`Ext`); the kind is `0` null, `1` true, `2` false, `3` a number, `4` a
string, `5` an array, `6` an object. An array's child is a list cell `(node, next)`, node `0` at
the end; an object's child is a member cell `(node, next)` followed by a cell `(key start, key
length)`, the key's escaped bytes in the stream.

`Tree mem sb v t` says node `t` holds the JSON value `v` over the stream at cell `sb`: its bytes
are `ser v`, the canonical serialization (`tree_ser`), every number is an RFC 8259 lexeme
(`tree_numsOk`), every string is UTF-8, and its children hold its elements or members. A document
with a tree is therefore one `parse` reads back (`parse_ser`); the reveal regions walk the same
cells.

Also here: the second byte automaton of the response (`respStep`, in the scanner table's second
column): the RFC 8259 number grammar in an encoding whose accepting states are `8 .. 11`, the run
of `tchar` bytes of a header name (state `12`), and an event's lines before its data (states `6`
and `7`, `respRun_pre`). -/

namespace PanZk.WitnessedCall.Resp

open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text

set_option autoImplicit false

/-! ## The number and token automaton -/

/-- A state of `numStep` as a state of `respStep`: accepting states are `8 .. 11`, refused is `5`. -/
def numEnc : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 8 | 3 => 9 | 4 => 2 | 5 => 10 | 6 => 3 | 7 => 4 | 8 => 11 | _ => 5

/-- The `numStep` state a `respStep` state stands for. -/
def numDec : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 6 | 4 => 7 | 8 => 2 | 9 => 3 | 10 => 5 | 11 => 8 | _ => 9

/-- One byte of the response's second automaton: states `0 .. 4` and `8 .. 11` are the RFC 8259
number grammar (`numStep` through `numEnc`), state `12` stays on RFC 9110 `tchar` bytes, state
`14` stays on hexadecimal digits of either case (a chunk size), states `6` and `7` read an event's
lines before its data (`6` at a line's start: a printable byte other than `d`; `7` in the line:
printable bytes, then the line feed back to `6`), `5` is refused. Row `13` is no automaton state
but a lookup: the value of a hexadecimal digit (`0` for any other byte). -/
def respStep (s b : Nat) : Nat :=
  if s = 12 then (if isTchar b then 12 else 5)
  else if s = 13 then (hexAny b).getD 0
  else if s = 14 then (if (hexAny b).isSome then 14 else 5)
  else if s = 6 then (if 32 ≤ b ∧ b ≤ 126 ∧ b ≠ 100 then 7 else 5)
  else if s = 7 then (if 32 ≤ b ∧ b ≤ 126 then 7 else if b = 10 then 6 else 5)
  else if s ≤ 11 then numEnc (numStep (numDec s) b) else 5

/-- Row `256 s + b` of the automaton, the scanner table's second column. -/
def respAux (v : Nat) : BitVec 64 := BitVec.ofNat 64 (respStep (v / 256) (v % 256))

def respRun (s : Nat) (l : Bytes) : Nat := l.foldl respStep s

theorem numEnc_lt (s : Nat) : numEnc s < 16 := by unfold numEnc; split <;> omega

theorem hexAny_getD_lt (b : Nat) : (hexAny b).getD 0 < 16 := by
  unfold hexAny
  split
  · simp; omega
  · split
    · simp; omega
    · split
      · simp; omega
      · simp

theorem respStep_lt (s b : Nat) : respStep s b < 16 := by
  unfold respStep
  split
  · split <;> omega
  · split
    · exact hexAny_getD_lt b
    · split
      · split <;> omega
      · split
        · split <;> omega
        · split
          · split <;> (try split) <;> omega
          · split
            · exact numEnc_lt _
            · omega

theorem respRun_lt (s : Nat) (hs : s < 16) (l : Bytes) : respRun s l < 16 := by
  induction l generalizing s with
  | nil => exact hs
  | cons x l ih => exact ih _ (respStep_lt _ _)

theorem respStep_num : ∀ s < 10, ∀ b < 256, respStep (numEnc s) b = numEnc (numStep s b) := by
  decide +kernel

theorem numStep_closed : ∀ s < 10, ∀ b < 256, numStep s b < 10 := by decide +kernel

theorem numStep_nonnum : ∀ s < 10, ∀ b < 256, isNumByte b = false → numStep s b = 9 := by
  decide +kernel

theorem numEnc_accept : ∀ s < 10, (numEnc s / 4 = 2 ↔ (s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 8)) := by
  decide

theorem respRun_num (l : Bytes) (hl : ByteRange l) :
    ∀ s < 10, respRun (numEnc s) l = numEnc (l.foldl numStep s) ∧ l.foldl numStep s < 10 := by
  induction l with
  | nil => intro s hs; exact ⟨rfl, hs⟩
  | cons x l ih =>
    intro s hs
    have hx : x < 256 := hl x (by simp)
    have := ih (fun y hy => hl y (by simp [hy])) (numStep s x) (numStep_closed s hs x hx)
    simp only [respRun, List.foldl_cons] at this ⊢
    rw [respStep_num s hs x hx]
    exact this

theorem numRun_nine (l : Bytes) : l.foldl numStep 9 = 9 := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [numStep] using ih

theorem numRun_all (l : Bytes) (hl : ByteRange l) :
    ∀ s < 10, l.foldl numStep s ≠ 9 → l.all isNumByte = true := by
  induction l with
  | nil => intro _ _ _; rfl
  | cons x l ih =>
    intro s hs h
    have hx : x < 256 := hl x (by simp)
    simp only [List.foldl_cons] at h
    simp only [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, ih (fun y hy => hl y (by simp [hy])) _ (numStep_closed s hs x hx) h⟩
    cases hb : isNumByte x with
    | true => rfl
    | false => rw [numStep_nonnum s hs x hx hb, numRun_nine] at h; exact absurd rfl h

/-- **The number automaton decides RFC 8259 lexemes.** A run of bytes on which `respStep` ends,
from state `0`, in a state `8 .. 11` is a number lexeme. -/
theorem numLexOk_of_respRun (l : Bytes) (hl : ByteRange l) (h : respRun 0 l / 4 = 2) :
    numLexOk l = true := by
  obtain ⟨hrun, hlt⟩ := respRun_num l hl 0 (by decide)
  rw [show numEnc 0 = 0 from rfl] at hrun
  rw [hrun] at h
  have hacc := (numEnc_accept _ hlt).mp h
  have hall := numRun_all l hl 0 (by decide) (by omega)
  unfold numLexOk
  rw [hall]
  rcases hacc with h | h | h | h <;> simp [h]

theorem respStep_tchar (b : Nat) : respStep 12 b = if isTchar b then 12 else 5 := by
  simp [respStep]

theorem respRun_five (l : Bytes) : respRun 5 l = 5 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have : respStep 5 x = 5 := by
      have h9 : numStep 9 x = 9 := by simp [numStep]
      simp [respStep, numDec, h9, numEnc]
    simpa [respRun, this] using ih

/-- **The token automaton.** From state `12` the automaton stays in `12` exactly on runs of
`tchar` bytes. -/
theorem respRun_tchar (l : Bytes) : respRun 12 l = 12 ↔ l.all isTchar = true := by
  induction l with
  | nil => simp [respRun]
  | cons x l ih =>
    simp only [respRun, List.foldl_cons, List.all_cons, Bool.and_eq_true] at ih ⊢
    rw [respStep_tchar]
    cases hx : isTchar x with
    | true => simpa using ih
    | false =>
      have := respRun_five l
      simp only [respRun] at this
      simp [this]

/-! ## An event's lines before its data -/

theorem preLine_snoc (m : Bytes) (b : Nat) (hm : PreLine m) (hb : 32 ≤ b ∧ b ≤ 126) : PreLine (m ++ [b]) := by
  obtain ⟨hne, hp, hh⟩ := hm
  refine ⟨by simp, ?_, ?_⟩
  · simp only [List.all_append, hp, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and]
    simp [isPrint, hb.1, hb.2]
  · cases m with
    | nil => exact absurd rfl hne
    | cons y m => simpa using hh

theorem respRun_pre_aux : ∀ (l : Bytes),
    (respRun 6 l = 6 → ∃ ls : List Bytes, (∀ x ∈ ls, PreLine x) ∧ l = ls.flatMap (· ++ [10])) ∧
    (∀ m : Bytes, PreLine m → respRun 7 l = 6 →
      ∃ ls : List Bytes, (∀ x ∈ ls, PreLine x) ∧ m ++ l = ls.flatMap (· ++ [10]))
  | [] => ⟨fun _ => ⟨[], by simp, rfl⟩, fun _ _ h => by simp [respRun] at h⟩
  | b :: l => by
    obtain ⟨ih6, ih7⟩ := respRun_pre_aux l
    have hrun : ∀ s, respRun s (b :: l) = respRun (respStep s b) l := fun _ => rfl
    have h5 : respRun 5 l ≠ 6 := by rw [respRun_five]; decide
    refine ⟨fun h => ?_, fun m hm h => ?_⟩
    · rw [hrun] at h
      by_cases hb : 32 ≤ b ∧ b ≤ 126 ∧ b ≠ 100
      · rw [show respStep 6 b = 7 by simp [respStep, hb]] at h
        obtain ⟨ls, hls, he⟩ := ih7 [b] ⟨by simp, by simp [isPrint, hb.1, hb.2.1], by simpa using hb.2.2⟩ h
        exact ⟨ls, hls, by simpa using he⟩
      · rw [show respStep 6 b = 5 by simp [respStep, hb]] at h
        exact absurd h h5
    · rw [hrun] at h
      by_cases hp : 32 ≤ b ∧ b ≤ 126
      · rw [show respStep 7 b = 7 by simp [respStep, hp]] at h
        obtain ⟨ls, hls, he⟩ := ih7 (m ++ [b]) (preLine_snoc m b hm hp) h
        exact ⟨ls, hls, by simpa using he⟩
      · by_cases h10 : b = 10
        · subst h10
          rw [show respStep 7 10 = 6 by decide] at h
          obtain ⟨ls, hls, he⟩ := ih6 h
          refine ⟨m :: ls, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hm
            · exact hls x hx
          · rw [List.flatMap_cons, he]; simp
        · rw [show respStep 7 b = 5 by simp [respStep, hp, h10]] at h
          exact absurd h h5

/-- **The pre-line automaton reads lines.** A run on which `respStep` goes from state `6` back to
`6` is lines that are `PreLine`s, each ended by a line feed. -/
theorem respRun_pre (l : Bytes) (h : respRun 6 l = 6) :
    ∃ ls : List Bytes, (∀ x ∈ ls, PreLine x) ∧ l = ls.flatMap (· ++ [10]) :=
  (respRun_pre_aux l).1 h

/-! ## Serialization, cut where a container's first element starts -/

/-- An array after its `[`. -/
def serTail1 : JList → Bytes
  | .nil => [93]
  | .cons v rest => ser v ++ serTail rest

/-- An object after its `{`. -/
def serMembers1 : JObj → Bytes
  | .nil => [125]
  | .cons k v rest => 34 :: esc k ++ 34 :: 58 :: ser v ++ serMembers rest

theorem ser_arr (xs : JList) : ser (.arr xs) = 91 :: serTail1 xs := by
  cases xs <;> simp [ser, serTail1]

theorem ser_obj (ms : JObj) : ser (.obj ms) = 123 :: serMembers1 ms := by
  cases ms <;> simp [ser, serMembers1]

/-! ## Trees -/

/-- Positions in a stream are below this. -/
def posLimit : Nat := 2 ^ 60

/-- Node `t`, of kind `k` with child `c`, spans bytes `bs` of the stream at cell `sb`. -/
def Ext (mem : Heap) (sb t : BitVec 64) (k : Nat) (bs : Bytes) (c : BitVec 64) : Prop :=
  ∃ s e, mem t = (s, e) ∧ mem (t + 1#64) = (BitVec.ofNat 64 k, c) ∧ s.toNat ≤ e.toNat ∧
    e.toNat < posLimit ∧ streamBytes mem sb s.toNat (e.toNat - s.toNat) = bs

mutual
/-- Node `t` holds the value `v` over the stream at cell `sb`. -/
def Tree (mem : Heap) (sb : BitVec 64) : JVal → BitVec 64 → Prop
  | .null, t => ∃ c, Ext mem sb t 0 [110, 117, 108, 108] c
  | .bool true, t => ∃ c, Ext mem sb t 1 [116, 114, 117, 101] c
  | .bool false, t => ∃ c, Ext mem sb t 2 [102, 97, 108, 115, 101] c
  | .num l, t => numLexOk l = true ∧ ∃ c, Ext mem sb t 3 l c
  | .str s, t => Utf8 s ∧ ∃ c, Ext mem sb t 4 (34 :: esc s ++ [34]) c
  | .arr xs, t => ∃ c, Ext mem sb t 5 (91 :: serTail1 xs) c ∧ LTree mem sb xs c
  | .obj ms, t => ∃ c, Ext mem sb t 6 (123 :: serMembers1 ms) c ∧ OTree mem sb ms c
/-- List cell `c` holds the elements `xs`. -/
def LTree (mem : Heap) (sb : BitVec 64) : JList → BitVec 64 → Prop
  | .nil, c => (mem c).1 = 0#64
  | .cons v rest, c => (mem c).1 ≠ 0#64 ∧ Tree mem sb v (mem c).1 ∧ LTree mem sb rest (mem c).2
/-- Member cell `c` holds the members `ms`; the cell after it names each key's bytes. -/
def OTree (mem : Heap) (sb : BitVec 64) : JObj → BitVec 64 → Prop
  | .nil, c => (mem c).1 = 0#64
  | .cons k v rest, c => (mem c).1 ≠ 0#64 ∧
      streamBytes mem sb (mem (c + 1#64)).1.toNat (mem (c + 1#64)).2.toNat = esc k ∧
      Tree mem sb v (mem c).1 ∧ OTree mem sb rest (mem c).2
end

/-- The kind a value's node has. -/
def kindOf : JVal → Nat
  | .null => 0 | .bool true => 1 | .bool false => 2 | .num _ => 3 | .str _ => 4 | .arr _ => 5 | .obj _ => 6

/-- A value's node spans its canonical serialization. -/
theorem tree_ser (mem : Heap) (sb : BitVec 64) (v : JVal) (t : BitVec 64) (h : Tree mem sb v t) :
    ∃ c, Ext mem sb t (kindOf v) (ser v) c := by
  match v, h with
  | .null, h => exact h
  | .bool true, h => exact h
  | .bool false, h => exact h
  | .num l, h => exact h.2
  | .str s, h => exact h.2
  | .arr xs, ⟨c, he, _⟩ => exact ⟨c, by rw [ser_arr]; exact he⟩
  | .obj ms, ⟨c, he, _⟩ => exact ⟨c, by rw [ser_obj]; exact he⟩

mutual
theorem tree_numsOk (mem : Heap) (sb : BitVec 64) : ∀ (v : JVal) (t : BitVec 64), Tree mem sb v t → v.NumsOk
  | .null, _, _ => trivial
  | .bool _, _, _ => trivial
  | .num _, _, h => by unfold Tree at h; exact h.1
  | .str _, _, _ => trivial
  | .arr xs, _, h => by
    unfold Tree at h; obtain ⟨c, _, hl⟩ := h
    exact ltree_numsOk mem sb xs c hl
  | .obj ms, _, h => by
    unfold Tree at h; obtain ⟨c, _, hl⟩ := h
    exact otree_numsOk mem sb ms c hl
theorem ltree_numsOk (mem : Heap) (sb : BitVec 64) : ∀ (xs : JList) (c : BitVec 64), LTree mem sb xs c → xs.NumsOk
  | .nil, _, _ => trivial
  | .cons v rest, c, h => by
    unfold LTree at h
    exact ⟨tree_numsOk mem sb v _ h.2.1, ltree_numsOk mem sb rest _ h.2.2⟩
theorem otree_numsOk (mem : Heap) (sb : BitVec 64) : ∀ (ms : JObj) (c : BitVec 64), OTree mem sb ms c → ms.NumsOk
  | .nil, _, _ => trivial
  | .cons _ v rest, c, h => by
    unfold OTree at h
    exact ⟨tree_numsOk mem sb v _ h.2.2.1, otree_numsOk mem sb rest _ h.2.2.2⟩
end

/-- **A document with a tree is one the parser reads.** The bytes a value's node spans parse to
that value. -/
theorem tree_parse (mem : Heap) (sb : BitVec 64) (v : JVal) (t : BitVec 64) (h : Tree mem sb v t) :
    ∃ s e, mem t = (s, e) ∧ parse (streamBytes mem sb s.toNat (e.toNat - s.toNat)) = some v := by
  obtain ⟨c, s, e, hm, _, _, _, hb⟩ := tree_ser mem sb v t h
  exact ⟨s, e, hm, by rw [hb]; exact parse_ser v (tree_numsOk mem sb v t h)⟩

/-- Executable check that node `t` spans `bs` with kind `k` and child `(mem (t + 1#64)).2`. -/
def checkExt (mem : Heap) (sb t : BitVec 64) (k : Nat) (bs : Bytes) : Bool :=
  let s := (mem t).1
  let e := (mem t).2
  decide ((mem (t + 1#64)).1 = BitVec.ofNat 64 k) &&
  decide (s.toNat ≤ e.toNat) &&
  decide (e.toNat < posLimit) &&
  decide (streamBytes mem sb s.toNat (e.toNat - s.toNat) = bs)

theorem checkExt_ok {mem : Heap} {sb t : BitVec 64} {k : Nat} {bs : Bytes}
    (h : checkExt mem sb t k bs = true) :
    Ext mem sb t k bs (mem (t + 1#64)).2 := by
  simp only [checkExt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(mem t).1, (mem t).2, rfl, Prod.ext h.1.1.1 rfl, h.1.1.2, h.1.2, h.2⟩

mutual
/-- Executable heap-layout checks for `Tree`, `LTree`, and `OTree`. -/
def checkTree (mem : Heap) (sb : BitVec 64) : JVal → BitVec 64 → Bool
  | .null, t => checkExt mem sb t 0 [110, 117, 108, 108]
  | .bool true, t => checkExt mem sb t 1 [116, 114, 117, 101]
  | .bool false, t => checkExt mem sb t 2 [102, 97, 108, 115, 101]
  | .num l, t => numLexOk l && checkExt mem sb t 3 l
  | .str s, t => decide (utf8Run 0 s = 0) && checkExt mem sb t 4 (34 :: esc s ++ [34])
  | .arr xs, t => checkExt mem sb t 5 (91 :: serTail1 xs) && checkLTree mem sb xs (mem (t + 1#64)).2
  | .obj ms, t => checkExt mem sb t 6 (123 :: serMembers1 ms) && checkOTree mem sb ms (mem (t + 1#64)).2
def checkLTree (mem : Heap) (sb : BitVec 64) : JList → BitVec 64 → Bool
  | .nil, c => decide ((mem c).1 = 0#64)
  | .cons v rest, c =>
    decide ((mem c).1 ≠ 0#64) && checkTree mem sb v (mem c).1 && checkLTree mem sb rest (mem c).2
def checkOTree (mem : Heap) (sb : BitVec 64) : JObj → BitVec 64 → Bool
  | .nil, c => decide ((mem c).1 = 0#64)
  | .cons k v rest, c =>
    decide ((mem c).1 ≠ 0#64) &&
    decide (streamBytes mem sb (mem (c + 1#64)).1.toNat (mem (c + 1#64)).2.toNat = esc k) &&
    checkTree mem sb v (mem c).1 && checkOTree mem sb rest (mem c).2
end

mutual
theorem checkTree_ok (mem : Heap) (sb : BitVec 64) :
    ∀ (v : JVal) (t : BitVec 64), checkTree mem sb v t = true → Tree mem sb v t
  | .null, t, h => ⟨(mem (t + 1#64)).2, checkExt_ok h⟩
  | .bool true, t, h => ⟨(mem (t + 1#64)).2, checkExt_ok h⟩
  | .bool false, t, h => ⟨(mem (t + 1#64)).2, checkExt_ok h⟩
  | .num l, t, h => by
    simp only [checkTree, Bool.and_eq_true] at h
    exact ⟨h.1, (mem (t + 1#64)).2, checkExt_ok h.2⟩
  | .str s, t, h => by
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, (mem (t + 1#64)).2, checkExt_ok h.2⟩
  | .arr xs, t, h => by
    simp only [checkTree, Bool.and_eq_true] at h
    exact ⟨(mem (t + 1#64)).2, checkExt_ok h.1, checkLTree_ok mem sb xs _ h.2⟩
  | .obj ms, t, h => by
    simp only [checkTree, Bool.and_eq_true] at h
    exact ⟨(mem (t + 1#64)).2, checkExt_ok h.1, checkOTree_ok mem sb ms _ h.2⟩
theorem checkLTree_ok (mem : Heap) (sb : BitVec 64) :
    ∀ (xs : JList) (c : BitVec 64), checkLTree mem sb xs c = true → LTree mem sb xs c
  | .nil, c, h => by unfold LTree; exact of_decide_eq_true h
  | .cons v rest, c, h => by
    simp only [checkLTree, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, checkTree_ok mem sb v _ h.1.2, checkLTree_ok mem sb rest _ h.2⟩
theorem checkOTree_ok (mem : Heap) (sb : BitVec 64) :
    ∀ (ms : JObj) (c : BitVec 64), checkOTree mem sb ms c = true → OTree mem sb ms c
  | .nil, c, h => by unfold OTree; exact of_decide_eq_true h
  | .cons k v rest, c, h => by
    simp only [checkOTree, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, checkTree_ok mem sb v _ h.1.2, checkOTree_ok mem sb rest _ h.2⟩
end

theorem tree_parse_of_check (mem : Heap) (sb : BitVec 64) (v : JVal) (t : BitVec 64)
    (h : checkTree mem sb v t = true) :
    ∃ s e, mem t = (s, e) ∧ parse (streamBytes mem sb s.toNat (e.toNat - s.toNat)) = some v :=
  tree_parse mem sb v t (checkTree_ok mem sb v t h)

theorem ltree_numsOk_of_check (mem : Heap) (sb : BitVec 64) (xs : JList) (c : BitVec 64)
    (h : checkLTree mem sb xs c = true) : xs.NumsOk :=
  ltree_numsOk mem sb xs c (checkLTree_ok mem sb xs c h)

theorem otree_numsOk_of_check (mem : Heap) (sb : BitVec 64) (ms : JObj) (c : BitVec 64)
    (h : checkOTree mem sb ms c = true) : ms.NumsOk :=
  otree_numsOk mem sb ms c (checkOTree_ok mem sb ms c h)

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.tree_parse PanZk.WitnessedCall.Resp.numLexOk_of_respRun
  PanZk.WitnessedCall.Resp.respRun_tchar PanZk.WitnessedCall.Resp.respRun_pre
  PanZk.WitnessedCall.Resp.checkTree_ok PanZk.WitnessedCall.Resp.checkLTree_ok
  PanZk.WitnessedCall.Resp.checkOTree_ok PanZk.WitnessedCall.Resp.tree_parse_of_check
  PanZk.WitnessedCall.Resp.ltree_numsOk_of_check PanZk.WitnessedCall.Resp.otree_numsOk_of_check

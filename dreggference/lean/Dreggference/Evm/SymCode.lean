-- SPDX-License-Identifier: AGPL-3.0-or-later
import Jaune

/-!
# A decoded view of runtime bytecode that the kernel reads in logarithmic time

`Jaune.ByteArray.getOp code pc` reads the code array at `pc`, which the kernel pays for in the
length of the code at every instruction it decodes. `decodeAll` decodes every byte offset in
one pass over the byte list, `Tbl.ofList` places the results and Jaune's instruction-start scan
in complete binary trees, and `Code.getOp` and `Code.jumpOk` read them.

`Code.getOp_eq` states that the table lookup is `Jaune.ByteArray.getOp`, and `Code.jumpable`
that an accepted destination is one Jaune's `JUMP` accepts.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-! ## Decoding one instruction -/

/-- The instruction that starts with byte `b`, given the byte after it and the slices of the
bytes after it. This is the body of `Jaune.ByteArray.getOp`. -/
def decodeAt (b imm : UInt8) (sl : (n : Nat) → { xs : Bytes // xs.length = n }) : Option Op :=
  match h : b.toOpClass with
  | .plain =>
    match b with
    | 0xE6 => some (.next (.dupn imm))
    | 0xE7 => some (.next (.swapn imm))
    | 0xE8 => some (.next (.exchange imm))
    | _ => b.toPlainOp <&> (.next ∘ .plain)
  | .message => b.toMessageOp <&> (.next ∘ .message)
  | .jump => b.toJumpOp <&> .jump
  | .halt => b.toHaltOp <&> .halt
  | .push =>
    some (.next (.push (sl (b.toNat - 95)).1 (by
      rw [(sl _).2]
      have := Jaune.le_of_toOpClass_eq_push b h
      omega)))

theorem getOp_eq_decodeAt (code : ByteArray) (pc : Nat) (hpc : pc < code.size) :
    code.getOp pc = decodeAt code[pc] (code.byteD (pc + 1))
      (fun n => ⟨code.sliceD (pc + 1) n 0, ByteArray.length_sliceD _ _ _ _⟩) := by
  unfold ByteArray.getOp
  rw [dif_pos hpc]
  rfl

theorem decodeAt_congr (b imm : UInt8) (sl sl' : (n : Nat) → { xs : Bytes // xs.length = n })
    (h : ∀ n, (sl n).1 = (sl' n).1) : decodeAt b imm sl = decodeAt b imm sl' := by
  have : sl = sl' := funext fun n => Subtype.ext (h n)
  rw [this]

/-! ## Decoding every offset -/

/-- The first `n` bytes, zero-filled past the end. -/
def padTake : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | n + 1, [] => 0 :: padTake n []
  | n + 1, x :: xs => x :: padTake n xs

theorem length_padTake (n : Nat) (xs : List UInt8) : (padTake n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => cases xs <;> simp [padTake, ih]

theorem padTake_nil : ∀ n, padTake n [] = List.replicate n 0
  | 0 => rfl
  | n + 1 => by simp [padTake, padTake_nil n, List.replicate_succ]

/-- `getOp` at every byte offset of the code. -/
def decodeAll : List UInt8 → List (Option Op)
  | [] => []
  | b :: rest => decodeAt b (rest.headD 0) (fun n => ⟨padTake n rest, length_padTake n rest⟩) ::
      decodeAll rest

theorem length_decodeAll (l : List UInt8) : (decodeAll l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [decodeAll, ih]

theorem sliceD_eq_padTake (l : List UInt8) :
    ∀ (m n : Nat), ByteArray.sliceD ⟨⟨l⟩⟩ m n 0 = padTake n (l.drop m) := by
  intro m n
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    unfold ByteArray.sliceD
    split
    · rename_i h
      rw [ih (m + 1)]
      have hm : m < l.length := h
      rw [List.drop_eq_getElem_cons hm]
      rfl
    · rename_i h
      have hm : l.length ≤ m := Nat.le_of_not_lt h
      rw [List.drop_eq_nil_of_le hm, padTake_nil]

theorem byteD_eq_headD (l : List UInt8) (m : Nat) :
    ByteArray.byteD ⟨⟨l⟩⟩ m = (l.drop m).headD 0 := by
  unfold ByteArray.byteD
  split
  · rename_i h
    have hm : m < l.length := h
    rw [List.drop_eq_getElem_cons hm]
    rfl
  · rename_i h
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]
    rfl

theorem decodeAll_getD (l : List UInt8) :
    ∀ (pc : Nat), (decodeAll l).getD pc (some (.halt .stop)) = ByteArray.getOp ⟨⟨l⟩⟩ pc := by
  intro pc
  by_cases hpc : pc < l.length
  · rw [getOp_eq_decodeAt ⟨⟨l⟩⟩ pc hpc, byteD_eq_headD]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_decodeAll]; exact hpc),
      Option.getD_some]
    have key : ∀ (l : List UInt8) (pc : Nat) (h : pc < l.length) (h' : pc < (decodeAll l).length),
        (decodeAll l)[pc] = decodeAt l[pc] ((l.drop (pc + 1)).headD 0)
          (fun n => ⟨padTake n (l.drop (pc + 1)), length_padTake _ _⟩) := by
      intro l
      induction l with
      | nil => intro pc h; cases h
      | cons b l ih =>
        intro pc h h'
        cases pc with
        | zero => rfl
        | succ pc =>
          simp only [decodeAll, List.getElem_cons_succ]
          exact ih pc (by simpa using h) _
    rw [key l pc hpc]
    apply decodeAt_congr
    intro n
    exact (sliceD_eq_padTake l (pc + 1) n).symm
  · have hge : l.length ≤ pc := Nat.le_of_not_lt hpc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_decodeAll]; exact hge)]
    unfold ByteArray.getOp
    rw [dif_neg (show ¬ pc < (⟨⟨l⟩⟩ : ByteArray).size from hpc)]
    rfl

/-! ## Balanced tables -/

/-- A complete binary tree with `2 ^ depth` leaves. -/
inductive Tbl (α : Type) where
  | leaf (a : α)
  | node (l r : Tbl α)

/-- The first `2 ^ k` entries of `xs`, with `d` past its end. -/
def Tbl.ofList {α : Type} (d : α) : Nat → List α → Tbl α
  | 0, xs => .leaf (xs.headD d)
  | k + 1, xs => .node (ofList d k xs) (ofList d k (xs.drop (2 ^ k)))

def Tbl.get {α : Type} (d : α) : Tbl α → Nat → Nat → α
  | .leaf a, _, i => if i = 0 then a else d
  | .node l r, k, i =>
    if i < 2 ^ (k - 1) then l.get d (k - 1) i else r.get d (k - 1) (i - 2 ^ (k - 1))

theorem Tbl.get_ofList {α : Type} (d : α) :
    ∀ (k : Nat) (xs : List α) (i : Nat), i < 2 ^ k →
      (Tbl.ofList d k xs).get d k i = xs.getD i d := by
  intro k
  induction k with
  | zero =>
    intro xs i hi
    have : i = 0 := by simpa using hi
    subst this
    cases xs <;> rfl
  | succ k ih =>
    intro xs i hi
    simp only [Tbl.ofList, Tbl.get, Nat.add_sub_cancel]
    split
    · exact ih xs i (by assumption)
    · rename_i h
      rw [ih _ _ (by rw [Nat.pow_succ] at hi; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2
      omega

/-! ## A code table -/

/-- The decoded instructions and Jaune's instruction starts of a code of at most `2 ^ depth`
bytes. -/
structure Code where
  depth : Nat
  ops : Tbl (Option Op)
  starts : Tbl Bool
  /-- The code's length and bytes. -/
  size : Nat
  bytes : Tbl UInt8

def Code.ofBytes (depth : Nat) (bytes : List UInt8) : Code where
  depth := depth
  ops := Tbl.ofList (some (.halt .stop)) depth (decodeAll bytes)
  starts := Tbl.ofList false depth (Jaune.opStarts ⟨⟨bytes⟩⟩)
  size := bytes.length
  bytes := Tbl.ofList 0 depth bytes

def Code.getOp (c : Code) (pc : Nat) : Option Op :=
  if pc < 2 ^ c.depth then c.ops.get (some (.halt .stop)) c.depth pc else some (.halt .stop)

/-- The byte at `i`, zero past the end (`Jaune.ByteArray.byteD`). -/
def Code.byteAt (c : Code) (i : Nat) : UInt8 :=
  if i < c.size then c.bytes.get 0 c.depth i else 0

/-- The code table has the bytes of the code. -/
structure Code.Bytes (c : Code) (code : ByteArray) : Prop where
  size : c.size = code.size
  byteAt : ∀ i, c.byteAt i = code.byteD i

theorem Code.bytes_ofBytes (depth : Nat) (bytes : List UInt8) (h : bytes.length ≤ 2 ^ depth) :
    (Code.ofBytes depth bytes).Bytes ⟨⟨bytes⟩⟩ := by
  refine ⟨rfl, fun i => ?_⟩
  unfold Code.byteAt ByteArray.byteD
  show (if i < bytes.length then (Tbl.ofList 0 depth bytes).get 0 depth i else 0) =
    if h : i < bytes.length then _ else 0
  by_cases hi : i < bytes.length
  · rw [if_pos hi, dif_pos hi, Tbl.get_ofList 0 depth bytes i (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rfl
  · rw [if_neg hi, dif_neg hi]

def Code.jumpOk (c : Code) (d : Nat) : Bool :=
  (match c.getOp d with
    | some (.jump .jumpdest) => true
    | _ => false) && decide (d < 2 ^ c.depth) && c.starts.get false c.depth d

theorem Code.getOp_eq (depth : Nat) (bytes : List UInt8) (h : bytes.length ≤ 2 ^ depth) (pc : Nat) :
    (Code.ofBytes depth bytes).getOp pc = ByteArray.getOp ⟨⟨bytes⟩⟩ pc := by
  unfold Code.getOp
  split
  · rename_i hpc
    rw [show (Code.ofBytes depth bytes).depth = depth from rfl] at hpc ⊢
    rw [show (Code.ofBytes depth bytes).ops = Tbl.ofList (some (.halt .stop)) depth (decodeAll bytes)
      from rfl, Tbl.get_ofList _ _ _ _ hpc, decodeAll_getD]
  · rename_i hpc
    have hge : bytes.length ≤ pc := by
      have : ¬ pc < 2 ^ depth := hpc
      omega
    unfold ByteArray.getOp
    rw [dif_neg (by show ¬ pc < bytes.length; omega)]

theorem toJumpOp_jumpdest : ∀ b : UInt8, b.toJumpOp = some .jumpdest → b = JumpOp.toUInt8 .jumpdest := by
  decide

theorem decodeAt_jumpdest (b imm : UInt8) (sl : (n : Nat) → { xs : Bytes // xs.length = n })
    (h : decodeAt b imm sl = some (.jump .jumpdest)) : b = JumpOp.toUInt8 .jumpdest := by
  unfold decodeAt at h
  split at h
  · split at h
    · cases h
    · cases h
    · cases h
    · cases hp : b.toPlainOp <;> (rw [hp] at h; cases h)
  · cases hp : b.toMessageOp <;> (rw [hp] at h; cases h)
  · cases hp : b.toJumpOp with
    | none => rw [hp] at h; cases h
    | some j =>
      rw [hp] at h
      cases h
      exact toJumpOp_jumpdest b hp
  · cases hp : b.toHaltOp <;> (rw [hp] at h; cases h)
  · cases h

theorem jumpdest_byte (code : ByteArray) (d : Nat)
    (h : code.getOp d = some (.jump .jumpdest)) :
    ∃ hd : d < code.size, code[d] = JumpOp.toUInt8 .jumpdest := by
  by_cases hd : d < code.size
  · rw [getOp_eq_decodeAt code d hd] at h
    exact ⟨hd, decodeAt_jumpdest _ _ _ h⟩
  · unfold ByteArray.getOp at h
    rw [dif_neg hd] at h
    cases h

theorem Code.jumpable (depth : Nat) (bytes : List UInt8) (h : bytes.length ≤ 2 ^ depth) (d : Nat)
    (hj : (Code.ofBytes depth bytes).jumpOk d = true) : jumpable ⟨⟨bytes⟩⟩ d = true := by
  unfold Code.jumpOk at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  obtain ⟨⟨hop, hd⟩, hs⟩ := hj
  rw [Code.getOp_eq depth bytes h] at hop
  split at hop
  · rename_i heq
    obtain ⟨hlt, hb⟩ := jumpdest_byte _ _ heq
    rw [jumpable_eq_jumpdestOk]
    unfold jumpdestOk
    rw [dif_pos hlt]
    simp only [decide_eq_true_eq]
    refine ⟨hb, ?_⟩
    rw [show (Code.ofBytes depth bytes).starts = Tbl.ofList false depth (Jaune.opStarts ⟨⟨bytes⟩⟩)
      from rfl, show (Code.ofBytes depth bytes).depth = depth from rfl] at hs
    rw [Tbl.get_ofList false depth _ d (by exact hd)] at hs
    exact hs
  · cases hop

end Dreggference.Evm.Sym

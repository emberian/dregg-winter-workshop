-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Every
import Dsig.Tactics.StdAxioms

/-!
# `SolanaLift.LastProof.PathMerge` — the rows' climbs to the commitment

`pathF_spec`: `fPath` takes the node at `r4`, at place `r1`, up `r3` levels by the siblings at `r2`, as
`Dsig.LastProof.Multiproof.climb` does. `mergeF_spec`: `fMerge` takes the row of nodes from `r1` to `r2` up `r3` levels together, as
`Dsig.LastProof.Multiproof.levels` does, with the siblings read from `pool` on, and goes on only where every node it comes to is the
node of its place in the commitment at `r4`.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Multiproof

set_option autoImplicit false

theorem andi_step (d : Reg) (i : Int32) (s : St) : step (andi d i) s = s.set d (s.reg d &&& sext32To64 i) := (rfl)

/-! ## The slices of a digest -/

theorem slices_word : adr slices = 0x300000040 := by decide

/-- A word of the slices is in the slices' 32 bytes. -/
theorem slot_in_slices {a : UInt64} (ha : a = 0x300000040 ∨ a = 0x300000048 ∨ a = 0x300000050 ∨ a = 0x300000058) {z : UInt64}
    (h : z - a < 8) : Within slices 32 z := by
  unfold Within
  rw [slices_word]
  have e : z - 0x300000040 = (z - a) + (a - 0x300000040) := by grind
  have hk : (a - 0x300000040).toNat ≤ 24 := by rcases ha with rfl | rfl | rfl | rfl <;> decide
  rw [e, UInt64.toNat_add]
  have := UInt64.lt_iff_toNat_lt.mp h
  simp only [UInt64.reduceToNat] at this
  omega

theorem put64_slices (B : Bytes) {a : UInt64} (ha : a = 0x300000040 ∨ a = 0x300000048 ∨ a = 0x300000050 ∨ a = 0x300000058)
    (v : UInt64) {z : UInt64} (hz : ¬ Within slices 32 z) : put64 B a v z = B z :=
  put64_apart B fun h => hz (slot_in_slices ha h)

theorem putBytes_kept (B : Bytes) {a : Nat} {l : List UInt8} (hl : l.length = 32) {z : UInt64} (hz : ¬ Within a 32 z) :
    putBytes B (adr a) l z = B z := putBytes_out (by rw [hl]; exact hz)

/-- The input of a digest of two slices whose words are known, the bytes they name outside the slices. -/
theorem hash_two {B B' : Bytes} (hk : ∀ z, ¬ Within slices 32 z → B' z = B z) {p0 n0 p1 n1 : Nat}
    (h0 : get64 B' 0x300000040 = adr p0) (h1 : get64 B' 0x300000048 = adr n0)
    (h2 : get64 B' 0x300000050 = adr p1) (h3 : get64 B' 0x300000058 = adr n1) (hn0 : n0 < 2 ^ 64) (hn1 : n1 < 2 ^ 64)
    (d0 : p0 + n0 ≤ slices ∨ slices + 32 ≤ p0) (d1 : p1 + n1 ≤ slices ∨ slices + 32 ≤ p1) (b0 : p0 + n0 ≤ 2 ^ 64)
    (b1 : p1 + n1 ≤ 2 ^ 64) :
    hashInput B' 0x300000040 2 = bytesAt B (adr p0) n0 ++ bytesAt B (adr p1) n1 := by
  have e0 : slicePtr B' 0x300000040 0 = adr p0 := h0
  have e1 : sliceLen B' 0x300000040 0 = adr n0 := h1
  have e2 : slicePtr B' 0x300000040 1 = adr p1 := h2
  have e3 : sliceLen B' 0x300000040 1 = adr n1 := h3
  show (List.range 2).flatMap (fun i => bytesAt B' (slicePtr B' 0x300000040 i) (sliceLen B' 0x300000040 i).toNat) = _
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, e0, e1, e2, e3, adr_toNat hn0, adr_toNat hn1]
  have sl : slices + 32 ≤ 2 ^ 64 := by decide
  congr 1
  · exact bytesAt_kept (fun z hz => hk z (within_apart d0 b0 sl hz)) b0
  · exact bytesAt_kept (fun z hz => hk z (within_apart d1 b1 sl hz)) b1

/-- The input of a digest of one slice. -/
theorem hash_one {B B' : Bytes} (hk : ∀ z, ¬ Within slices 32 z → B' z = B z) {p0 n0 : Nat}
    (h0 : get64 B' 0x300000040 = adr p0) (h1 : get64 B' 0x300000048 = adr n0) (hn0 : n0 < 2 ^ 64)
    (d0 : p0 + n0 ≤ slices ∨ slices + 32 ≤ p0) (b0 : p0 + n0 ≤ 2 ^ 64) :
    hashInput B' 0x300000040 1 = bytesAt B (adr p0) n0 := by
  have e0 : slicePtr B' 0x300000040 0 = adr p0 := h0
  have e1 : sliceLen B' 0x300000040 0 = adr n0 := h1
  show (List.range 1).flatMap (fun i => bytesAt B' (slicePtr B' 0x300000040 i) (sliceLen B' 0x300000040 i).toNat) = _
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, e0, e1, adr_toNat hn0]
  exact bytesAt_kept (fun z hz => hk z (within_apart d0 b0 (by decide) hz)) b0

theorem sha_length (l : List UInt8) : (sha l).length = 32 := SolanaLift.Refine.sha256_length l

theorem chunks_succ (M : Bytes) (a j : Nat) : chunks M a (j + 1) = chunks M a j ++ [bytesAt M (adr (a + 32 * j)) 32] := by
  simp [chunks, List.range_succ]

theorem chunks_length (M : Bytes) (a j : Nat) : (chunks M a j).length = j := by simp [chunks]

theorem climb_snoc {α : Type} (H : α → α → α) (i : Nat) (x s : α) (p : List α) :
    climb H i x (p ++ [s]) = up H (i / 2 ^ p.length) (climb H i x p) s := by
  rw [climb_append]; rfl

theorem up_node2 (i : Nat) (x s : List UInt8) : up node2 i x s = if i % 2 = 0 then sha (x ++ s) else sha (s ++ x) := rfl

/-! ## `fPath` -/

def pathA : List Insn := [mov r6 r1, mov r7 r2, mov r8 r3, mov r9 r4, const r1 (.ofNat slices), movi r0 32, st64 r1 8 r0, st64 r1 24 r0]
def pathB1 : List Insn := [const r1 (.ofNat slices), mov r4 r9, mov r5 r7, mov r0 r6, andi r0 1]
def pathB2 : List Insn := [mov r4 r7, mov r5 r9]
def pathB3 : List Insn := [st64 r1 0 r4, st64 r1 16 r5, movi r2 2, mov r3 r9]
def pathB4 : List Insn := [rsh r6 1, addi r7 32, addi r8 (-1)]
def pathBody : Code := .seq pathB1 (.seq (.unless ⟨.eq, r0, .imm 0⟩ pathB2) (.seq pathB3 (.seq callHash pathB4)))

theorem pathF_eq : pathF = .seq pathA (.unless ⟨.eq, r8, .imm 0⟩ (.loop pathBody ⟨.ne, r8, .imm 0⟩)) := rfl

theorem reg_hi : ∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by decide

section
variable (u : St)
theorem pathA_r6 : (run pathA u).reg 6 = u.reg 1 := by simp only [pathA]; asm []
theorem pathA_r7 : (run pathA u).reg 7 = u.reg 2 := by simp only [pathA]; asm []
theorem pathA_r8 : (run pathA u).reg 8 = u.reg 3 := by simp only [pathA]; asm []
theorem pathA_r9 : (run pathA u).reg 9 = u.reg 4 := by simp only [pathA]; asm []
theorem pathA_mem : (run pathA u).mem.byte = put64 (put64 u.mem.byte 0x300000048 32) 0x300000058 32 := by
  simp only [pathA]; asm [slices, heap, UInt64.reduceOfNat]
theorem pathB1_mem : (run pathB1 u).mem.byte = u.mem.byte := by simp only [pathB1]; asm [andi_step]
theorem pathB1_r1 : (run pathB1 u).reg 1 = 0x300000040 := by simp only [pathB1]; asm [andi_step, slices, heap, UInt64.reduceOfNat]
theorem pathB1_r0 : (run pathB1 u).reg 0 = u.reg 6 &&& 1 := by simp only [pathB1]; asm [andi_step]
theorem pathB1_r4 : (run pathB1 u).reg 4 = u.reg 9 := by simp only [pathB1]; asm [andi_step]
theorem pathB1_r5 : (run pathB1 u).reg 5 = u.reg 7 := by simp only [pathB1]; asm [andi_step]
theorem pathB1_hi (q : Reg) (h : 6 ≤ q ∧ q ≤ 10) : (run pathB1 u).reg q = u.reg q := by
  rcases reg_hi q h with rfl | rfl | rfl | rfl | rfl <;> simp only [pathB1] <;> asm [andi_step]
theorem pathB2_mem : (run pathB2 u).mem.byte = u.mem.byte := by simp only [pathB2]; asm []
theorem pathB2_r4 : (run pathB2 u).reg 4 = u.reg 7 := by simp only [pathB2]; asm []
theorem pathB2_r5 : (run pathB2 u).reg 5 = u.reg 9 := by simp only [pathB2]; asm []
theorem pathB2_keep (q : Reg) (h : q ≠ 4 ∧ q ≠ 5) : (run pathB2 u).reg q = u.reg q := by
  simp only [pathB2]
  exact run_reg q _ u (by simp [List.all, Insn.dst, mov, h.1.symm, h.2.symm])
theorem pathB3_mem : (run pathB3 u).mem.byte = put64 (put64 u.mem.byte (u.reg 1) (u.reg 4)) (u.reg 1 + 16) (u.reg 5) := by
  simp only [pathB3]; asm []
theorem pathB3_r2 : (run pathB3 u).reg 2 = 2 := by simp only [pathB3]; asm []
theorem pathB3_r3 : (run pathB3 u).reg 3 = u.reg 9 := by simp only [pathB3]; asm []
theorem pathB3_r1 : (run pathB3 u).reg 1 = u.reg 1 := by simp only [pathB3]; asm []
theorem pathB3_hi (q : Reg) (h : 6 ≤ q ∧ q ≤ 10) : (run pathB3 u).reg q = u.reg q := by
  rcases reg_hi q h with rfl | rfl | rfl | rfl | rfl <;> simp only [pathB3] <;> asm []
theorem pathB4_mem : (run pathB4 u).mem.byte = u.mem.byte := by simp only [pathB4]; asm []
theorem pathB4_r6 : (run pathB4 u).reg 6 = u.reg 6 >>> 1 := by simp only [pathB4]; asm [UInt64.reduceAnd]
theorem pathB4_r7 : (run pathB4 u).reg 7 = u.reg 7 + 32 := by simp only [pathB4]; asm []
theorem pathB4_r8 : (run pathB4 u).reg 8 = u.reg 8 + 0xffffffffffffffff := by simp only [pathB4]; asm []
theorem pathB4_r9 : (run pathB4 u).reg 9 = u.reg 9 := by simp only [pathB4]; asm []
end

/-- What `fPath` has done after `j` levels. -/
structure PathInv (M : Bytes) (i S L X : Nat) (x0 : List UInt8) (j : Nat) (u : St) : Prop where
  r6 : u.reg 6 = adr (i / 2 ^ j)
  r7 : u.reg 7 = adr (S + 32 * j)
  r8 : u.reg 8 = adr (L - j)
  r9 : u.reg 9 = adr X
  len0 : get64 u.mem.byte 0x300000048 = 32
  len1 : get64 u.mem.byte 0x300000058 = 32
  node : bytesAt u.mem.byte (adr X) 32 = climb node2 i x0 (chunks M S j)
  keep : ∀ z, ¬ Within X 32 z → ¬ Within slices 32 z → u.mem.byte z = M z

theorem far_slots : (∀ i, i < 8 → ¬ ((0x300000048 : UInt64) + i - 0x300000040 < 8)) ∧
    (∀ i, i < 8 → ¬ ((0x300000048 : UInt64) + i - 0x300000050 < 8)) ∧
    (∀ i, i < 8 → ¬ ((0x300000058 : UInt64) + i - 0x300000040 < 8)) ∧
    (∀ i, i < 8 → ¬ ((0x300000058 : UInt64) + i - 0x300000050 < 8)) ∧
    (∀ i, i < 8 → ¬ ((0x300000040 : UInt64) + i - 0x300000050 < 8)) ∧
    (∀ i, i < 8 → ¬ ((0x300000050 : UInt64) + i - 0x300000040 < 8)) ∧
    (∀ i, i < 8 → ¬ ((0x300000048 : UInt64) + i - 0x300000058 < 8)) ∧
    (∀ i, i < 8 → ¬ ((0x300000040 : UInt64) + i - 0x300000048 < 8)) ∧
    (∀ i, i < 8 → ¬ ((0x300000050 : UInt64) + i - 0x300000048 < 8)) ∧
    (∀ i, i < 8 → ¬ ((0x300000040 : UInt64) + i - 0x300000058 < 8)) ∧
    (∀ i, i < 8 → ¬ ((0x300000050 : UInt64) + i - 0x300000058 < 8)) ∧
    (∀ i, i < 8 → ¬ ((0x300000058 : UInt64) + i - 0x300000048 < 8)) :=
  ⟨far8 _ _ (by decide), far8 _ _ (by decide), far8 _ _ (by decide), far8 _ _ (by decide), far8 _ _ (by decide),
    far8 _ _ (by decide), far8 _ _ (by decide), far8 _ _ (by decide), far8 _ _ (by decide), far8 _ _ (by decide),
    far8 _ _ (by decide), far8 _ _ (by decide)⟩

/-- A word of the slices read where the bytes outside the slices changed. -/
theorem get64_out_slices {B B' : Bytes} {a : UInt64} (ha : a = 0x300000040 ∨ a = 0x300000048 ∨ a = 0x300000050 ∨ a = 0x300000058)
    (hk : ∀ z, Within slices 32 z → B' z = B z) : get64 B' a = get64 B a :=
  get64_congr fun i hi => hk _ (slot_in_slices ha (by
    rw [show a + i - a = i by grind]; exact hi))

/-- A word of the slices, where a digest was written apart from them. -/
theorem get64_putBytes_slot {B : Bytes} {a : UInt64} (ha : a = 0x300000040 ∨ a = 0x300000048 ∨ a = 0x300000050 ∨ a = 0x300000058)
    {X : Nat} (dX : X + 32 ≤ slices ∨ slices + 32 ≤ X) (hX : X + 32 ≤ 2 ^ 64) (l : List UInt8) :
    get64 (putBytes B (adr X) (sha l)) a = get64 B a :=
  get64_out_slices ha fun z hz => putBytes_kept B (sha_length l) (within_apart (Or.symm dX) (by decide) hX hz)

theorem bytesAt_put_sha (B : Bytes) (a : UInt64) (l : List UInt8) : bytesAt (putBytes B a (sha l)) a 32 = sha l := by
  have := bytesAt_put B a (sha l) (by rw [sha_length]; decide)
  rwa [sha_length] at this

/-- One level of `fPath`. -/
theorem path_body {fs : List Code} {M : Bytes} {i S L X : Nat} {x0 : List UInt8} (hi : i < 2 ^ 64) (hL : L < 2 ^ 64)
    (hS : S + 32 * L ≤ 2 ^ 64) (hX : X + 32 ≤ 2 ^ 64) (dXS : X + 32 ≤ S ∨ S + 32 * L ≤ X) (dX : X + 32 ≤ slices ∨ slices + 32 ≤ X)
    (dS : S + 32 * L ≤ slices ∨ slices + 32 ≤ S) :
    Every fs pathBody (fun u => ∃ j, j < L ∧ PathInv M i S L X x0 j u) (fun u => ∃ j, 1 ≤ j ∧ j ≤ L ∧ PathInv M i S L X x0 j u) := by
  intro D u n v x ⟨j, hj, I⟩
  obtain ⟨u1, n1, n2, x1, x2, -⟩ := exec_seq x
  obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
  obtain ⟨u2, n3, n4, x3, x4, -⟩ := exec_seq x2
  obtain ⟨u3, n5, n6, x5, x6, -⟩ := exec_seq x4
  obtain ⟨-, rfl⟩ := exec_ops x5 (fun k e => by cases e)
  obtain ⟨u4, n7, n8, x7, x8, -⟩ := exec_seq x6
  obtain ⟨-, rfl⟩ := exec_ops x8 (fun k e => by cases e)
  obtain ⟨m, hs⟩ := exec_sys x7
  have e4 := sys_sha hs
  clear x x2 x4 x6 x7 x8 hs
  -- the place's bit, and the two digests in order
  have hyb : i / 2 ^ j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi
  have hSj : S + 32 * j + 32 ≤ 2 ^ 64 := by omega
  have b1r0 : (run pathB1 u).reg 0 = adr (i / 2 ^ j % 2) := by rw [pathB1_r0, I.r6, adr_and_one hyb]
  have u2s : u2.mem.byte = u.mem.byte ∧ u2.reg 1 = 0x300000040 ∧
      u2.reg 4 = adr (if i / 2 ^ j % 2 = 0 then X else S + 32 * j) ∧ u2.reg 5 = adr (if i / 2 ^ j % 2 = 0 then S + 32 * j else X) ∧
      ∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → u2.reg q = u.reg q := by
    cases x3 with
    | skip e =>
      rw [holds_eq_zero, b1r0] at e
      have e : i / 2 ^ j % 2 = 0 := (adr_eq0 (by omega)).mp (by simpa using e)
      refine ⟨pathB1_mem u, pathB1_r1 u, ?_, ?_, pathB1_hi u⟩
      · rw [pathB1_r4, I.r9, ite_eq_left e]
      · rw [pathB1_r5, I.r7, ite_eq_left e]
    | enter e r' =>
      rw [holds_eq_zero, b1r0] at e
      have e : ¬ i / 2 ^ j % 2 = 0 := fun h => by rw [h] at e; simp at e
      obtain ⟨-, rfl⟩ := exec_ops r' (fun k e => by cases e)
      refine ⟨(pathB2_mem _).trans (pathB1_mem u), (pathB2_keep _ 1 (by decide)).trans (pathB1_r1 u), ?_, ?_, fun q hq => ?_⟩
      · rw [pathB2_r4, pathB1_hi u 7 (by decide), I.r7, ite_eq_right e]
      · rw [pathB2_r5, pathB1_hi u 9 (by decide), I.r9, ite_eq_right e]
      · rw [pathB2_keep _ q (by obtain ⟨h1, _⟩ := hq; constructor <;> intro h <;> subst h <;> simp at h1), pathB1_hi u q hq]
  obtain ⟨m2, r21, r24, r25, r2hi⟩ := u2s
  generalize hl : (if i / 2 ^ j % 2 = 0 then X else S + 32 * j) = l at r24
  generalize hr : (if i / 2 ^ j % 2 = 0 then S + 32 * j else X) = r at r25
  -- the slices' words, and what is hashed
  have m3 : (run pathB3 u2).mem.byte = put64 (put64 u.mem.byte 0x300000040 (adr l)) 0x300000050 (adr r) := by
    rw [pathB3_mem, r21, r24, r25, m2]; rfl
  have keep3 : ∀ z, ¬ Within slices 32 z → (run pathB3 u2).mem.byte z = u.mem.byte z := fun z hz => by
    rw [m3, put64_slices _ (by simp) _ hz, put64_slices _ (by simp) _ hz]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := far_slots
  have hl' : l + 32 ≤ 2 ^ 64 := by rw [← hl]; split <;> omega
  have hr' : r + 32 ≤ 2 ^ 64 := by rw [← hr]; split <;> omega
  have dl : l + 32 ≤ slices ∨ slices + 32 ≤ l := by rw [← hl]; split <;> omega
  have dr : r + 32 ≤ slices ∨ slices + 32 ≤ r := by rw [← hr]; split <;> omega
  have inp : hashInput (run pathB3 u2).mem.byte 0x300000040 2 = bytesAt u.mem.byte (adr l) 32 ++ bytesAt u.mem.byte (adr r) 32 := by
    refine hash_two keep3 ?_ ?_ ?_ ?_ (by decide) (by decide) dl dr hl' hr'
    · rw [m3, get64_put64_far f5, get64_put64]
    · rw [m3, get64_put64_far f2, get64_put64_far f1, I.len0]; rfl
    · rw [m3, get64_put64]
    · rw [m3, get64_put64_far f4, get64_put64_far f3, I.len1]; rfl
  -- the sibling, and the bytes after the digest
  have hsib : bytesAt u.mem.byte (adr (S + 32 * j)) 32 = bytesAt M (adr (S + 32 * j)) 32 := by
    refine bytesAt_kept (fun z hz => I.keep z ?_ ?_) hSj
    · exact within_apart (by omega) hSj hX hz
    · exact within_apart (by omega) hSj (by decide) hz
  have hv : (run pathB3 u2).reg 3 = adr X := by rw [pathB3_r3, r2hi 9 (by decide), I.r9]
  have hv1 : (run pathB3 u2).reg 1 = 0x300000040 := by rw [pathB3_r1, r21]
  subst e4
  have hB : (run pathB4 (((run pathB3 u2).put ((run pathB3 u2).reg r3) (Dsig.Sha256.sha256 (hashInput (run pathB3 u2).mem.byte
      ((run pathB3 u2).reg r1) ((run pathB3 u2).reg r2).toNat))).set r0 0)).mem.byte =
      putBytes (put64 (put64 u.mem.byte 0x300000040 (adr l)) 0x300000050 (adr r)) (adr X)
        (sha (bytesAt u.mem.byte (adr l) 32 ++ bytesAt u.mem.byte (adr r) 32)) := by
    rw [pathB4_mem]
    show putBytes (run pathB3 u2).mem.byte ((run pathB3 u2).reg r3)
      (sha (hashInput (run pathB3 u2).mem.byte ((run pathB3 u2).reg r1) ((run pathB3 u2).reg r2).toNat)) = _
    rw [hv, hv1, pathB3_r2, show (2 : UInt64).toNat = 2 from rfl, inp, m3]
  have reg9 : ∀ q : Reg, 6 ≤ q ∧ q ≤ 10 → ((((run pathB3 u2).put ((run pathB3 u2).reg r3) (Dsig.Sha256.sha256
      (hashInput (run pathB3 u2).mem.byte ((run pathB3 u2).reg r1) ((run pathB3 u2).reg r2).toNat))).set r0 0)).reg q = u.reg q := by
    intro q hq
    show (if q = r0 then _ else _) = _
    rw [ite_eq_right (by obtain ⟨h1, _⟩ := hq; intro h; subst h; simp at h1)]
    exact (pathB3_hi u2 q hq).trans (r2hi q hq)
  refine ⟨j + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pathB4_r6, reg9 6 (by decide), I.r6, adr_shr1 hyb, Nat.pow_succ, Nat.div_div_eq_div_mul]
  · rw [pathB4_r7, reg9 7 (by decide), I.r7, show (32 : UInt64) = adr 32 from rfl, adr_add]; congr 1
  · rw [pathB4_r8, reg9 8 (by decide), I.r8, adr_pred (by omega) (by omega)]; congr 1
  · rw [pathB4_r9, reg9 9 (by decide), I.r9]
  · rw [hB, get64_putBytes_slot (by simp) dX hX, get64_put64_far f2, get64_put64_far f1]; exact I.len0
  · rw [hB, get64_putBytes_slot (by simp) dX hX, get64_put64_far f4, get64_put64_far f3]; exact I.len1
  · rw [hB, bytesAt_put_sha, chunks_succ, climb_snoc, chunks_length, ← I.node, ← hsib, up_node2, ← hl, ← hr]
    by_cases e : i / 2 ^ j % 2 = 0
    · simp [e]
    · simp [e]
  · intro z hzX hzs
    rw [hB, putBytes_kept _ (sha_length _) hzX, put64_slices _ (by simp) _ hzs, put64_slices _ (by simp) _ hzs, I.keep z hzX hzs]

/-- **`fPath`**: the node at `r4`, at place `r1`, becomes the node `r3` levels above it by the siblings at `r2`, as `climb` takes it; only
the node and the slices change. -/
theorem pathF_spec {fs : List Code} {D n : Nat} {s t : St} (h : Exec fs D pathF s n t) {i S L X : Nat}
    (h1 : s.reg 1 = adr i) (h2 : s.reg 2 = adr S) (h3 : s.reg 3 = adr L) (h4 : s.reg 4 = adr X) (hi : i < 2 ^ 64) (hL : L < 2 ^ 64)
    (hS : S + 32 * L ≤ 2 ^ 64) (hX : X + 32 ≤ 2 ^ 64) (dXS : X + 32 ≤ S ∨ S + 32 * L ≤ X) (dX : X + 32 ≤ slices ∨ slices + 32 ≤ X)
    (dS : S + 32 * L ≤ slices ∨ slices + 32 ≤ S) :
    bytesAt t.mem.byte (adr X) 32 = climb node2 i (bytesAt s.mem.byte (adr X) 32) (chunks s.mem.byte S L) ∧
    ∀ z, ¬ Within X 32 z → ¬ Within slices 32 z → t.mem.byte z = s.mem.byte z := by
  rw [pathF_eq] at h
  obtain ⟨u, n1, n2, x1, x2, -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := far_slots
  have I0 : PathInv s.mem.byte i S L X (bytesAt s.mem.byte (adr X) 32) 0 (run pathA s) := by
    have keepA : ∀ z, ¬ Within slices 32 z → (run pathA s).mem.byte z = s.mem.byte z := fun z hz => by
      rw [pathA_mem, put64_slices _ (by simp) _ hz, put64_slices _ (by simp) _ hz]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun z _ hz => keepA z hz⟩
    · rw [pathA_r6, h1, Nat.pow_zero, Nat.div_one]
    · rw [pathA_r7, h2]; rfl
    · rw [pathA_r8, h3]; rfl
    · rw [pathA_r9, h4]
    · rw [pathA_mem, get64_put64_far f7, get64_put64]
    · rw [pathA_mem, get64_put64]
    · show _ = climb node2 i _ []
      exact bytesAt_kept (fun z hz => keepA z (within_apart dX hX (by decide) hz)) hX
  have post : ∀ v, PathInv s.mem.byte i S L X (bytesAt s.mem.byte (adr X) 32) L v →
      bytesAt v.mem.byte (adr X) 32 = climb node2 i (bytesAt s.mem.byte (adr X) 32) (chunks s.mem.byte S L) ∧
      ∀ z, ¬ Within X 32 z → ¬ Within slices 32 z → v.mem.byte z = s.mem.byte z := fun v I => ⟨I.node, I.keep⟩
  cases x2 with
  | skip e =>
    rw [holds_eq_zero, I0.r8] at e
    have e : L = 0 := (adr_eq0 hL).mp (by simpa using e)
    subst e
    exact post _ I0
  | enter e r =>
    rw [holds_eq_zero, I0.r8] at e
    have e : L ≠ 0 := fun h => by subst h; simp at e
    refine every_loop (Q := fun v => bytesAt v.mem.byte (adr X) 32 = climb node2 i (bytesAt s.mem.byte (adr X) 32) (chunks s.mem.byte S L) ∧
      ∀ z, ¬ Within X 32 z → ¬ Within slices 32 z → v.mem.byte z = s.mem.byte z)
      (path_body hi hL hS hX dXS dX dS) ?_ ?_ D _ _ t r ⟨0, by omega, I0⟩
    · intro v ⟨j, _, hj, I⟩ c
      rw [holds_ne_zero, I.r8] at c
      refine ⟨j, Nat.lt_of_not_le fun hc => ?_, I⟩
      rw [show L - j = 0 by omega] at c
      simp at c
    · intro v ⟨j, _, hj, I⟩ c
      rw [holds_ne_zero, I.r8] at c
      have : L - j = 0 := (adr_eq0 (by omega)).mp (by simpa using c)
      rw [show j = L by omega] at I
      exact post v I

#assert_std_axioms pathF_spec

/-! ## The levels with the siblings as a stream

`levelS` is `level` reading the siblings from `sib k`, `sib (k + 1)`, …: it gives the row above and how far it read. Read so, the siblings
`level` takes are the stream's segment from `k` (`levelS_level`), and so for `m` levels (`levelsS_levels`). -/

section Stream
variable {α : Type} (H : α → α → α) (sib : Nat → α)

/-- The `n` siblings from `k` on. -/
def seg (k n : Nat) : List α := (List.range n).map fun j => sib (k + j)

theorem seg_zero (k : Nat) : seg sib k 0 = [] := rfl

theorem seg_succ (k n : Nat) : seg sib k (n + 1) = sib k :: seg sib (k + 1) n := by
  simp only [seg, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  exact List.map_congr_left fun j _ => by simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega

theorem seg_add (k a b : Nat) : seg sib k (a + b) = seg sib k a ++ seg sib (k + a) b := by
  simp only [seg, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun j _ => by simp only [Function.comp]; congr 1; omega

def levelS : List (Nat × α) → Nat → List (Nat × α) × Nat
  | [], k => ([], k)
  | [(i, x)], k => ([(i / 2, up H i x (sib k))], k + 1)
  | (i, x) :: (j, y) :: rest, k =>
    if i % 2 = 0 ∧ j = i + 1 then ((i / 2, H x y) :: (levelS rest k).1, (levelS rest k).2)
    else ((i / 2, up H i x (sib k)) :: (levelS ((j, y) :: rest) (k + 1)).1, (levelS ((j, y) :: rest) (k + 1)).2)

theorem levelS_level : ∀ (row : List (Nat × α)) (k : Nat) (more : List α),
    k ≤ (levelS H sib row k).2 ∧
      level H row (seg sib k ((levelS H sib row k).2 - k) ++ more) = some ((levelS H sib row k).1, more)
  | [], k, more => by simp [levelS, level, seg]
  | [(i, x)], k, more => by
    simp only [levelS]
    refine ⟨by omega, ?_⟩
    rw [show k + 1 - k = 0 + 1 by omega, seg_succ, seg_zero, List.cons_append, List.nil_append]
    rfl
  | (i, x) :: (j, y) :: rest, k, more => by
    by_cases hc : i % 2 = 0 ∧ j = i + 1
    · simp only [levelS, ite_eq_left hc]
      obtain ⟨h1, h2⟩ := levelS_level rest k more
      refine ⟨h1, ?_⟩
      simp only [level, ite_eq_left hc, h2, Option.map_some]
    · simp only [levelS, ite_eq_right hc]
      obtain ⟨h1, h2⟩ := levelS_level ((j, y) :: rest) (k + 1) more
      refine ⟨by omega, ?_⟩
      rw [show (levelS H sib ((j, y) :: rest) (k + 1)).2 - k = ((levelS H sib ((j, y) :: rest) (k + 1)).2 - (k + 1)) + 1 by omega,
        Nat.add_comm _ 1, seg_add, show seg sib k 1 = [sib k] from rfl, List.cons_append, List.nil_append, List.cons_append]
      simp only [level, ite_eq_right hc, h2, Option.map_some]

/-- What a level reads and makes: no more siblings than nodes, no more nodes, a node for a row that has one, each above a node below. -/
theorem levelS_props : ∀ (row : List (Nat × α)) (k : Nat),
    (levelS H sib row k).2 ≤ k + row.length ∧ (levelS H sib row k).1.length ≤ row.length ∧
      (row ≠ [] → (levelS H sib row k).1 ≠ []) ∧ ∀ p ∈ (levelS H sib row k).1, ∃ q ∈ row, p.1 = q.1 / 2
  | [], k => by simp [levelS]
  | [(i, x)], k => by
    simp only [levelS, List.length_cons, List.length_nil, List.mem_singleton]
    exact ⟨by omega, by omega, by simp, fun p hp => ⟨(i, x), by simp, by rw [hp]⟩⟩
  | (i, x) :: (j, y) :: rest, k => by
    by_cases hc : i % 2 = 0 ∧ j = i + 1
    · simp only [levelS, ite_eq_left hc]
      obtain ⟨a, b, -, d⟩ := levelS_props rest k
      simp only [List.length_cons]
      refine ⟨by omega, by omega, by simp, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨(i, x), by simp, rfl⟩
      · obtain ⟨q, hq, e⟩ := d p hp
        exact ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq), e⟩
    · simp only [levelS, ite_eq_right hc]
      obtain ⟨a, b, -, d⟩ := levelS_props ((j, y) :: rest) (k + 1)
      simp only [List.length_cons] at a b ⊢
      refine ⟨by omega, by omega, by simp, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨(i, x), by simp, rfl⟩
      · obtain ⟨q, hq, e⟩ := d p hp
        exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

def levelsS : Nat → List (Nat × α) → Nat → List (Nat × α) × Nat
  | 0, row, k => (row, k)
  | m + 1, row, k => levelsS m (levelS H sib row k).1 (levelS H sib row k).2

theorem levelsS_levels : ∀ (m : Nat) (row : List (Nat × α)) (k : Nat) (more : List α),
    k ≤ (levelsS H sib m row k).2 ∧
      levels H m row (seg sib k ((levelsS H sib m row k).2 - k) ++ more) = some ((levelsS H sib m row k).1, more)
  | 0, row, k, more => by simp [levelsS, levels, seg]
  | m + 1, row, k, more => by
    simp only [levelsS]
    obtain ⟨a1, a2⟩ := levelsS_levels m (levelS H sib row k).1 (levelS H sib row k).2 more
    obtain ⟨b1, b2⟩ := levelS_level H sib row k
      (seg sib (levelS H sib row k).2 ((levelsS H sib m (levelS H sib row k).1 (levelS H sib row k).2).2 - (levelS H sib row k).2) ++ more)
    refine ⟨by omega, ?_⟩
    rw [show (levelsS H sib m (levelS H sib row k).1 (levelS H sib row k).2).2 - k = ((levelS H sib row k).2 - k) +
      ((levelsS H sib m (levelS H sib row k).1 (levelS H sib row k).2).2 - (levelS H sib row k).2) by omega, seg_add,
      show k + ((levelS H sib row k).2 - k) = (levelS H sib row k).2 by omega, List.append_assoc, levels, b2, Option.bind_some]
    exact a2

theorem levelsS_props : ∀ (m : Nat) (row : List (Nat × α)) (k : Nat),
    (levelsS H sib m row k).2 ≤ k + m * row.length ∧ (levelsS H sib m row k).1.length ≤ row.length ∧
      (row ≠ [] → (levelsS H sib m row k).1 ≠ []) ∧ ∀ p ∈ (levelsS H sib m row k).1, ∃ q ∈ row, p.1 = q.1 / 2 ^ m
  | 0, row, k => by simp only [levelsS]; exact ⟨by omega, Nat.le_refl _, id, fun p hp => ⟨p, hp, by simp⟩⟩
  | m + 1, row, k => by
    simp only [levelsS]
    obtain ⟨a, b, c, d⟩ := levelS_props H sib row k
    obtain ⟨a', b', c', d'⟩ := levelsS_props m (levelS H sib row k).1 (levelS H sib row k).2
    refine ⟨?_, by omega, fun h => c' (c h), fun p hp => ?_⟩
    · have := Nat.mul_le_mul_left m b
      rw [Nat.succ_mul]; omega
    · obtain ⟨q, hq, e⟩ := d' p hp
      obtain ⟨r, hr, e'⟩ := d q hq
      exact ⟨r, hr, by rw [e, e', Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]⟩

/-- One node of a level: what it makes, what of the row is left, and from where the siblings are read on. -/
theorem levelS_cons (i : Nat) (x : α) (rest : List (Nat × α)) (k : Nat) :
    levelS H sib ((i, x) :: rest) k =
      match rest with
      | (j, y) :: rest' => if i % 2 = 0 ∧ j = i + 1 then ((i / 2, H x y) :: (levelS H sib rest' k).1, (levelS H sib rest' k).2)
          else ((i / 2, up H i x (sib k)) :: (levelS H sib rest (k + 1)).1, (levelS H sib rest (k + 1)).2)
      | [] => ((i / 2, up H i x (sib k)) :: (levelS H sib [] (k + 1)).1, (levelS H sib [] (k + 1)).2) := by
  cases rest with
  | nil => rfl
  | cons p rest' => obtain ⟨j, y⟩ := p; rfl

end Stream

#assert_std_axioms levelS_level levelsS_levels levelS_props levelsS_props

/-! ## Bytes and words -/

theorem put64_out (B : Bytes) {a : Nat} (v : UInt64) {z : UInt64} (h : ¬ Within a 8 z) : put64 B (adr a) v z = B z :=
  put64_apart B fun h' => h (by show (z - adr a).toNat < 8; have := UInt64.lt_iff_toNat_lt.mp h'; simpa using this)

theorem putBytes_out' (B : Bytes) {a : Nat} {l : List UInt8} {z : UInt64} (h : ¬ Within a l.length z) : putBytes B (adr a) l z = B z :=
  putBytes_out h

/-- Equal words have equal bytes. -/
theorem bytes_of_get64 {B B' : Bytes} {a a' : UInt64} (h : get64 B a = get64 B' a') (k : Nat) (hk : k < 8) :
    B (a + UInt64.ofNat k) = B' (a' + UInt64.ofNat k) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [← get64_bit B a hk hi, ← get64_bit B' a' hk hi, h]

/-- Four equal words are 32 equal bytes. -/
theorem bytesAt_of_words {B B' : Bytes} {a a' : UInt64} (h : ∀ i, i < 4 → get64 B (a + UInt64.ofNat (8 * i)) = get64 B' (a' + UInt64.ofNat (8 * i))) :
    bytesAt B a 32 = bytesAt B' a' 32 := by
  unfold bytesAt
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  have e (x : UInt64) : x + UInt64.ofNat j = (x + UInt64.ofNat (8 * (j / 8))) + UInt64.ofNat (j % 8) := by
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]; congr 2; omega
  rw [e a, e a']
  exact bytes_of_get64 (h (j / 8) (by omega)) (j % 8) (by omega)

/-! ## The stack's slots of `fMerge` -/

/-- A byte of a slot of the frame at `F` is in the stack. -/
theorem slot_stack {F : UInt64} (hF : 0x200000018 ≤ F.toNat ∧ F.toNat ≤ 0x300000000) {c : UInt64}
    (hc : c = 0xfffffffffffffff8 ∨ c = 0xfffffffffffffff0 ∨ c = 0xffffffffffffffe8) {z : UInt64} (h : z - (F + c) < 8) : InStack z := by
  have e : z = (F + c) + (z - (F + c)) := by grind
  have h' := UInt64.lt_iff_toNat_lt.mp h
  simp only [UInt64.reduceToNat] at h'
  have hc' : (F + c).toNat + 24 ≥ F.toNat ∧ (F + c).toNat + 8 ≤ F.toNat := by
    rcases hc with rfl | rfl | rfl <;> rw [UInt64.toNat_add] <;> simp only [UInt64.reduceToNat] <;> omega
  unfold InStack
  rw [e, UInt64.toNat_add]
  omega

theorem put64_slot_out (B : Bytes) {F : UInt64} (hF : 0x200000018 ≤ F.toNat ∧ F.toNat ≤ 0x300000000) {c : UInt64}
    (hc : c = 0xfffffffffffffff8 ∨ c = 0xfffffffffffffff0 ∨ c = 0xffffffffffffffe8) (v : UInt64) {z : UInt64} (hz : ¬ InStack z) :
    put64 B (F + c) v z = B z :=
  put64_apart B fun h => hz (slot_stack hF hc h)

/-- A slot, read where only bytes outside the stack changed. -/
theorem get64_slot_kept {B B' : Bytes} {F : UInt64} (hF : 0x200000018 ≤ F.toNat ∧ F.toNat ≤ 0x300000000) {c : UInt64}
    (hc : c = 0xfffffffffffffff8 ∨ c = 0xfffffffffffffff0 ∨ c = 0xffffffffffffffe8) (hk : ∀ z, InStack z → B' z = B z) :
    get64 B' (F + c) = get64 B (F + c) :=
  get64_congr fun i hi => hk _ (slot_stack hF hc (by rw [show F + c + i - (F + c) = i by grind]; exact hi))

/-! ## `fMerge` -/

def mergeN1 : List Insn := [ld64 r0 r6 0, mov r4 r6, addi r4 8, mov r5 r9, movi r3 32, mov r2 r0, andi r2 1]
def mergeN2 : List Insn := [mov r5 r4, mov r4 r9]
def mergeN3 : List Insn := [ld64 r1 r6 40, addi r1 (-1)]
def mergeN4 : List Insn := [mov r5 r6, addi r5 48, movi r3 0, addi r6 40]
def mergeN5 : List Insn :=
  [add r9 r3, rsh r0 1, st64 r7 0 r0, const r1 (.ofNat slices), st64 r1 0 r4, st64 r1 16 r5, movi r2 2, mov r3 r7, addi r3 8]
def mergeN6 : List Insn := [addi r6 40, addi r7 40, ld64 r0 fp (-8)]
def mergeNode : Code :=
  .seq mergeN1 (.seq (.unless ⟨.eq, r2, .imm 0⟩ mergeN2)
    (.seq (.unless ⟨.ne, r2, .imm 0⟩ (.seq mergeN3 (.unless ⟨.ne, r1, .reg r0⟩ mergeN4))) (.seq mergeN5 (.seq callHash mergeN6))))
def mergeA : List Insn := [st64 fp (-8) r2, st64 fp (-16) r4, st64 fp (-24) r1, mov r8 r3, const r0 (.ofNat pool), ld64 r9 r0 0,
  const r1 (.ofNat slices), movi r0 32, st64 r1 8 r0, st64 r1 24 r0]
def mergeLA : List Insn := [ld64 r1 fp (-8), movi r0 (-1), st64 r1 0 r0, ld64 r6 fp (-24), mov r7 r6, mov r0 r1]
def mergeLB : List Insn := [st64 fp (-8) r7, addi r8 (-1)]
def mergeLevel : Code := .seq mergeLA (.seq (.loop mergeNode ⟨.lt, r6, .reg r0⟩) mergeLB)
def mergeB : List Insn := [const r0 (.ofNat pool), st64 r0 0 r9, ld64 r6 fp (-24), ld64 r7 fp (-8), ld64 r8 fp (-16)]
def mergeC1 : List Insn := [ld64 r1 r6 0, lsh r1 5, add r1 r8]
def mergeWord (i : Nat) : Code := .seq [ld64 r0 r6 (i16 (8 + 8 * i)), ld64 r4 r1 (i16 (8 * i))] (require ⟨.eq, r0, .reg r4⟩)
def mergeCheck : Code := .seq mergeC1 (.seq (.all ((List.range 4).map mergeWord)) [addi r6 40])

theorem mergeF_eq : mergeF = .seq mergeA (.seq (.unless ⟨.eq, r8, .imm 0⟩ (.loop mergeLevel ⟨.ne, r8, .imm 0⟩))
    (.seq mergeB (.loop mergeCheck ⟨.lt, r6, .reg r7⟩))) := rfl

section
variable (u : St)
theorem mergeN1_mem : (run mergeN1 u).mem.byte = u.mem.byte := by simp only [mergeN1]; asm [andi_step]
theorem mergeN1_r0 : (run mergeN1 u).reg 0 = get64 u.mem.byte (u.reg 6) := by simp only [mergeN1]; asm [andi_step]
theorem mergeN1_r2 : (run mergeN1 u).reg 2 = get64 u.mem.byte (u.reg 6) &&& 1 := by simp only [mergeN1]; asm [andi_step]
theorem mergeN1_r3 : (run mergeN1 u).reg 3 = 32 := by simp only [mergeN1]; asm [andi_step]
theorem mergeN1_r4 : (run mergeN1 u).reg 4 = u.reg 6 + 8 := by simp only [mergeN1]; asm [andi_step]
theorem mergeN1_r5 : (run mergeN1 u).reg 5 = u.reg 9 := by simp only [mergeN1]; asm [andi_step]
theorem mergeN1_hi (q : Reg) (h : 6 ≤ q ∧ q ≤ 10) : (run mergeN1 u).reg q = u.reg q := by
  rcases reg_hi q h with rfl | rfl | rfl | rfl | rfl <;> simp only [mergeN1] <;> asm [andi_step]
theorem mergeN2_mem : (run mergeN2 u).mem.byte = u.mem.byte := by simp only [mergeN2]; asm []
theorem mergeN2_r4 : (run mergeN2 u).reg 4 = u.reg 9 := by simp only [mergeN2]; asm []
theorem mergeN2_r5 : (run mergeN2 u).reg 5 = u.reg 4 := by simp only [mergeN2]; asm []
theorem mergeN2_keep (q : Reg) (h : q ≠ 4 ∧ q ≠ 5) : (run mergeN2 u).reg q = u.reg q := by
  simp only [mergeN2]; exact run_reg q _ u (by simp [List.all, Insn.dst, mov, h.1.symm, h.2.symm])
theorem mergeN3_mem : (run mergeN3 u).mem.byte = u.mem.byte := by simp only [mergeN3]; asm []
theorem mergeN3_r1 : (run mergeN3 u).reg 1 = get64 u.mem.byte (u.reg 6 + 40) + 0xffffffffffffffff := by simp only [mergeN3]; asm []
theorem mergeN3_keep (q : Reg) (h : q ≠ 1) : (run mergeN3 u).reg q = u.reg q := by
  simp only [mergeN3]; exact run_reg q _ u (by simp [List.all, Insn.dst, ld64, addi, h.symm])
theorem mergeN4_mem : (run mergeN4 u).mem.byte = u.mem.byte := by simp only [mergeN4]; asm []
theorem mergeN4_r3 : (run mergeN4 u).reg 3 = 0 := by simp only [mergeN4]; asm []
theorem mergeN4_r5 : (run mergeN4 u).reg 5 = u.reg 6 + 48 := by simp only [mergeN4]; asm []
theorem mergeN4_r6 : (run mergeN4 u).reg 6 = u.reg 6 + 40 := by simp only [mergeN4]; asm []
theorem mergeN4_keep (q : Reg) (h : q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 6) : (run mergeN4 u).reg q = u.reg q := by
  simp only [mergeN4]; exact run_reg q _ u (by simp [List.all, Insn.dst, mov, addi, movi, h.1.symm, h.2.1.symm, h.2.2.symm])
theorem mergeN5_mem : (run mergeN5 u).mem.byte =
    put64 (put64 (put64 u.mem.byte (u.reg 7) (u.reg 0 >>> 1)) 0x300000040 (u.reg 4)) 0x300000050 (u.reg 5) := by
  simp only [mergeN5]; asm [slices, heap, UInt64.reduceOfNat, UInt64.reduceAnd]
theorem mergeN5_r1 : (run mergeN5 u).reg 1 = 0x300000040 := by simp only [mergeN5]; asm [slices, heap, UInt64.reduceOfNat]
theorem mergeN5_r2 : (run mergeN5 u).reg 2 = 2 := by simp only [mergeN5]; asm []
theorem mergeN5_r3 : (run mergeN5 u).reg 3 = u.reg 7 + 8 := by simp only [mergeN5]; asm []
theorem mergeN5_r6 : (run mergeN5 u).reg 6 = u.reg 6 := by simp only [mergeN5]; asm []
theorem mergeN5_r7 : (run mergeN5 u).reg 7 = u.reg 7 := by simp only [mergeN5]; asm []
theorem mergeN5_r8 : (run mergeN5 u).reg 8 = u.reg 8 := by simp only [mergeN5]; asm []
theorem mergeN5_r9 : (run mergeN5 u).reg 9 = u.reg 9 + u.reg 3 := by simp only [mergeN5]; asm []
theorem mergeN5_fp : (run mergeN5 u).reg 10 = u.reg 10 := by simp only [mergeN5]; asm []
theorem mergeN6_mem : (run mergeN6 u).mem.byte = u.mem.byte := by simp only [mergeN6]; asm []
theorem mergeN6_r0 : (run mergeN6 u).reg 0 = get64 u.mem.byte (u.reg 10 + 0xfffffffffffffff8) := by simp only [mergeN6]; asm []
theorem mergeN6_r6 : (run mergeN6 u).reg 6 = u.reg 6 + 40 := by simp only [mergeN6]; asm []
theorem mergeN6_r7 : (run mergeN6 u).reg 7 = u.reg 7 + 40 := by simp only [mergeN6]; asm []
theorem mergeN6_r8 : (run mergeN6 u).reg 8 = u.reg 8 := by simp only [mergeN6]; asm []
theorem mergeN6_r9 : (run mergeN6 u).reg 9 = u.reg 9 := by simp only [mergeN6]; asm []
theorem mergeN6_fp : (run mergeN6 u).reg 10 = u.reg 10 := by simp only [mergeN6]; asm []
theorem off_m8 : off (-8) = 0xfffffffffffffff8 := by decide
theorem off_m16 : off (-16) = 0xfffffffffffffff0 := by decide
theorem off_m24 : off (-24) = 0xffffffffffffffe8 := by decide
theorem off_0 : off 0 = 0 := by decide
theorem sext_m1 : sext32To64 (-1) = 0xffffffffffffffff := by decide
theorem slices_8 : UInt64.ofNat slices + off 8 = 0x300000048 := by decide
theorem slices_24 : UInt64.ofNat slices + off 24 = 0x300000058 := by decide
theorem pool_0 : UInt64.ofNat pool + off 0 = 0x300000060 := by decide
theorem sext_32 : sext32To64 32 = 32 := by decide

-- Two stores at negative offsets in one block do not finish under `asm`, and a run's equation proved by `rfl` where an immediate is
-- negative does not finish either: such blocks are cut into pieces by `simp only [run_cons]`, and the stores read off one by one.
theorem run_st64 (d : Reg) (o : Int16) (r : Reg) (u : St) :
    run [st64 d o r] u = { u with mem := { u.mem with byte := put64 u.mem.byte (u.reg d + off o) (u.reg r) } } := rfl
theorem run_ld64 (d r : Reg) (o : Int16) (u : St) : run [ld64 d r o] u = u.set d (get64 u.mem.byte (u.reg r + off o)) := rfl
theorem run_split (i : Insn) (is : List Insn) (u : St) : run (i :: is) u = run is (run [i] u) := rfl
def mergeA4 : List Insn := [mov r8 r3, const r0 (.ofNat pool), ld64 r9 r0 0, const r1 (.ofNat slices), movi r0 32, st64 r1 8 r0,
  st64 r1 24 r0]
theorem mergeA_eq : mergeA = st64 fp (-8) r2 :: st64 fp (-16) r4 :: st64 fp (-24) r1 :: mergeA4 := rfl
theorem mergeA_split : run mergeA u = run mergeA4 (run [st64 fp (-24) r1] (run [st64 fp (-16) r4] (run [st64 fp (-8) r2] u))) := by
  rw [mergeA_eq, run_split, run_split, run_split]
theorem mergeA4_mem : (run mergeA4 u).mem.byte = put64 (put64 u.mem.byte 0x300000048 32) 0x300000058 32 := by
  simp only [mergeA4]; asm [slices, pool, heap, UInt64.reduceOfNat]
theorem mergeA4_r8 : (run mergeA4 u).reg 8 = u.reg 3 := by simp only [mergeA4]; asm []
theorem mergeA4_r9 : (run mergeA4 u).reg 9 = get64 u.mem.byte 0x300000060 := by
  simp only [mergeA4]; asm [slices, pool, heap, UInt64.reduceOfNat]
theorem mergeA4_fp : (run mergeA4 u).reg 10 = u.reg 10 := by simp only [mergeA4]; asm []
/-- The frame's three slots after `mergeA`'s stores. -/
def frame3 (u : St) : Bytes := put64 (put64 (put64 u.mem.byte (u.reg 10 + 0xfffffffffffffff8) (u.reg 2))
    (u.reg 10 + 0xfffffffffffffff0) (u.reg 4)) (u.reg 10 + 0xffffffffffffffe8) (u.reg 1)
theorem st_byte (d : Reg) (o : Int16) (r : Reg) (u : St) :
    (run [st64 d o r] u).mem.byte = put64 u.mem.byte (u.reg d + off o) (u.reg r) := rfl
theorem st_reg (d : Reg) (o : Int16) (r : Reg) (u : St) : (run [st64 d o r] u).reg = u.reg := rfl
theorem mergeA_mem : (run mergeA u).mem.byte = put64 (put64 (frame3 u) 0x300000048 32) 0x300000058 32 := by
  rw [mergeA_split, mergeA4_mem, st_byte, st_byte, st_byte, st_reg, st_reg, off_m8, off_m16, off_m24]
  rfl
theorem mergeA_r8 : (run mergeA u).reg 8 = u.reg 3 := by
  rw [mergeA_split, mergeA4_r8, st_reg, st_reg, st_reg]
theorem mergeA_r9 : (run mergeA u).reg 9 = get64 (frame3 u) 0x300000060 := by
  rw [mergeA_split, mergeA4_r9, st_byte, st_byte, st_byte, st_reg, st_reg, off_m8, off_m16, off_m24]
  rfl
theorem mergeA_fp : (run mergeA u).reg 10 = u.reg 10 := by
  rw [mergeA_split, mergeA4_fp, st_reg, st_reg, st_reg]
def mergeLA1 : List Insn := [movi r0 (-1), st64 r1 0 r0]
def mergeLA2 : List Insn := [mov r7 r6, mov r0 r1]
theorem mergeLA_eq : mergeLA = ld64 r1 fp (-8) :: (mergeLA1 ++ ld64 r6 fp (-24) :: mergeLA2) := rfl
theorem mergeLA_split : run mergeLA u = run mergeLA2 (run [ld64 r6 fp (-24)] (run mergeLA1 (run [ld64 r1 fp (-8)] u))) := by
  rw [mergeLA_eq, run_split, run_append, run_split]
theorem mergeLA1_mem : (run mergeLA1 u).mem.byte = put64 u.mem.byte (u.reg 1) 0xffffffffffffffff := by simp only [mergeLA1]; asm []
theorem mergeLA1_r1 : (run mergeLA1 u).reg 1 = u.reg 1 := by simp only [mergeLA1]; asm []
theorem mergeLA1_keep (q : Reg) (h : q = 8 ∨ q = 9 ∨ q = 10) : (run mergeLA1 u).reg q = u.reg q := by
  rcases h with rfl | rfl | rfl <;> simp only [mergeLA1] <;> asm []
theorem mergeLA2_mem : (run mergeLA2 u).mem.byte = u.mem.byte := by simp only [mergeLA2]; asm []
theorem mergeLA2_r0 : (run mergeLA2 u).reg 0 = u.reg 1 := by simp only [mergeLA2]; asm []
theorem mergeLA2_r6 : (run mergeLA2 u).reg 6 = u.reg 6 := by simp only [mergeLA2]; asm []
theorem mergeLA2_r7 : (run mergeLA2 u).reg 7 = u.reg 6 := by simp only [mergeLA2]; asm []
theorem mergeLA2_keep (q : Reg) (h : q = 8 ∨ q = 9 ∨ q = 10) : (run mergeLA2 u).reg q = u.reg q := by
  rcases h with rfl | rfl | rfl <;> simp only [mergeLA2] <;> asm []
/-- What one level's start leaves: the end of the row as the place after its last node, `r6` and `r7` at its first node. -/
theorem mergeLA_facts : (run mergeLA u).mem.byte = put64 u.mem.byte (get64 u.mem.byte (u.reg 10 + 0xfffffffffffffff8)) 0xffffffffffffffff ∧
    (run mergeLA u).reg 0 = get64 u.mem.byte (u.reg 10 + 0xfffffffffffffff8) ∧
    (run mergeLA u).reg 6 = get64 (put64 u.mem.byte (get64 u.mem.byte (u.reg 10 + 0xfffffffffffffff8)) 0xffffffffffffffff)
      (u.reg 10 + 0xffffffffffffffe8) ∧
    (run mergeLA u).reg 7 = (run mergeLA u).reg 6 ∧ ∀ q : Reg, q = 8 ∨ q = 9 ∨ q = 10 → (run mergeLA u).reg q = u.reg q := by
  generalize hv : run [ld64 r1 fp (-8)] u = v
  have v1 : v.reg 1 = get64 u.mem.byte (u.reg 10 + 0xfffffffffffffff8) := by rw [← hv, run_ld64, off_m8]; rfl
  have vm : v.mem.byte = u.mem.byte := by rw [← hv, run_ld64]; rfl
  have vk : ∀ q : Reg, q = 8 ∨ q = 9 ∨ q = 10 → v.reg q = u.reg q := by
    intro q hq; rw [← hv, run_ld64]; rcases hq with rfl | rfl | rfl <;> rfl
  have m1 : (run mergeLA1 v).mem.byte = put64 u.mem.byte (get64 u.mem.byte (u.reg 10 + 0xfffffffffffffff8)) 0xffffffffffffffff := by
    rw [mergeLA1_mem, vm, v1]
  have k1 : (run mergeLA1 v).reg 10 = u.reg 10 := (mergeLA1_keep _ 10 (by decide)).trans (vk 10 (by decide))
  generalize hw : run mergeLA1 v = w at m1 k1
  have w1 : w.reg 1 = get64 u.mem.byte (u.reg 10 + 0xfffffffffffffff8) := by rw [← hw, mergeLA1_r1, v1]
  have wk : ∀ q : Reg, q = 8 ∨ q = 9 ∨ q = 10 → w.reg q = u.reg q := fun q hq => by
    rw [← hw, mergeLA1_keep _ q hq, vk q hq]
  rw [mergeLA_split, hv, hw]
  refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_⟩
  · rw [mergeLA2_mem, run_ld64]; exact m1
  · rw [mergeLA2_r0, run_ld64]
    show (w.set 6 _).reg 1 = _
    rw [St.set_reg, Regs.set_ne _ _ (by decide)]; exact w1
  · rw [mergeLA2_r6, run_ld64, St.set_reg, Regs.set_self]
    show get64 w.mem.byte (w.reg 10 + off (-24)) = _
    rw [m1, k1, off_m24]
  · rw [mergeLA2_r7, mergeLA2_r6]
  · rw [mergeLA2_keep _ q hq, run_ld64, St.set_reg]
    rcases hq with rfl | rfl | rfl
    · rw [Regs.set_ne _ _ (by decide)]; exact wk 8 (by decide)
    · rw [Regs.set_ne _ _ (by decide)]; exact wk 9 (by decide)
    · rw [Regs.set_ne _ _ (by decide)]; exact k1
theorem mergeLB_eq : mergeLB = st64 fp (-8) r7 :: [addi r8 (-1)] := rfl
theorem mergeLB_split : run mergeLB u = run [addi r8 (-1)] (run [st64 fp (-8) r7] u) := by
  rw [mergeLB_eq, run_split]
theorem mergeLB_mem : (run mergeLB u).mem.byte = put64 u.mem.byte (u.reg 10 + 0xfffffffffffffff8) (u.reg 7) := by
  rw [mergeLB_split, run_st64]; asm [off_m8]
theorem mergeLB_r8 : (run mergeLB u).reg 8 = u.reg 8 + 0xffffffffffffffff := by
  rw [mergeLB_split, run_st64]; asm []
theorem mergeLB_keep (q : Reg) (h : q = 9 ∨ q = 10) : (run mergeLB u).reg q = u.reg q := by
  rw [mergeLB_split, run_st64]; rcases h with rfl | rfl <;> asm []
def mergeB2 : List Insn := [ld64 r6 fp (-24), ld64 r7 fp (-8), ld64 r8 fp (-16)]
theorem mergeB_eq : mergeB = [const r0 (.ofNat pool), st64 r0 0 r9] ++ mergeB2 := rfl
theorem mergeB_split : run mergeB u = run mergeB2 (run [const r0 (.ofNat pool), st64 r0 0 r9] u) := by
  rw [mergeB_eq, run_append]
theorem mergeB1_mem : (run [const r0 (.ofNat pool), st64 r0 0 r9] u).mem.byte = put64 u.mem.byte 0x300000060 (u.reg 9) := by
  asm [pool, heap, UInt64.reduceOfNat]
theorem mergeB1_fp : (run [const r0 (.ofNat pool), st64 r0 0 r9] u).reg 10 = u.reg 10 := by asm []
theorem mergeB2_facts : (run mergeB2 u).mem.byte = u.mem.byte ∧ (run mergeB2 u).reg 6 = get64 u.mem.byte (u.reg 10 + 0xffffffffffffffe8) ∧
    (run mergeB2 u).reg 7 = get64 u.mem.byte (u.reg 10 + 0xfffffffffffffff8) ∧
    (run mergeB2 u).reg 8 = get64 u.mem.byte (u.reg 10 + 0xfffffffffffffff0) := by
  simp only [mergeB2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> asm [off_m8, off_m16, off_m24]
theorem mergeB_facts : (run mergeB u).mem.byte = put64 u.mem.byte 0x300000060 (u.reg 9) ∧
    (run mergeB u).reg 6 = get64 (put64 u.mem.byte 0x300000060 (u.reg 9)) (u.reg 10 + 0xffffffffffffffe8) ∧
    (run mergeB u).reg 7 = get64 (put64 u.mem.byte 0x300000060 (u.reg 9)) (u.reg 10 + 0xfffffffffffffff8) ∧
    (run mergeB u).reg 8 = get64 (put64 u.mem.byte 0x300000060 (u.reg 9)) (u.reg 10 + 0xfffffffffffffff0) := by
  obtain ⟨a, b, c, d⟩ := mergeB2_facts (run [const r0 (.ofNat pool), st64 r0 0 r9] u)
  rw [mergeB1_mem] at a
  rw [mergeB1_mem, mergeB1_fp] at b c d
  rw [mergeB_split]
  exact ⟨a, b, c, d⟩
theorem mergeC1_mem : (run mergeC1 u).mem.byte = u.mem.byte := by simp only [mergeC1]; asm []
theorem mergeC1_r1 : (run mergeC1 u).reg 1 = (get64 u.mem.byte (u.reg 6) <<< 5) + u.reg 8 := by
  simp only [mergeC1]; asm [UInt64.reduceAnd]
theorem mergeC1_keep (q : Reg) (h : q = 6 ∨ q = 7 ∨ q = 8) : (run mergeC1 u).reg q = u.reg q := by
  rcases h with rfl | rfl | rfl <;> simp only [mergeC1] <;> asm []
end

/-! ## A node of the row, and what writing one keeps -/

/-- Node `j` of the row at `N`: its place and its digest, 40 bytes. -/
def nodeAt (M : Bytes) (N j : Nat) : Nat × List UInt8 :=
  ((get64 M (adr (N + 40 * j))).toNat, bytesAt M (adr (N + 40 * j + 8)) 32)

theorem nodeAt_kept {B B' : Bytes} {N j : Nat} (h : ∀ z, Within (N + 40 * j) 40 z → B' z = B z) (hb : N + 40 * j + 40 ≤ 2 ^ 64) :
    nodeAt B' N j = nodeAt B N j := by
  unfold nodeAt
  rw [get64_kept (fun z hz => h z (within_in ⟨Nat.le_refl _, by omega⟩ hb hz)) (by omega),
    bytesAt_kept (fun z hz => h z (within_in ⟨by omega, by omega⟩ hb hz)) (by omega)]

theorem nodeAt_place {B : Bytes} {N j i : Nat} {d : List UInt8} (h : nodeAt B N j = (i, d)) : get64 B (adr (N + 40 * j)) = adr i := by
  have := congrArg Prod.fst h
  simp only [nodeAt] at this
  rw [← this]
  exact UInt64.ofNat_toNat.symm

theorem nodeAt_dig {B : Bytes} {N j i : Nat} {d : List UInt8} (h : nodeAt B N j = (i, d)) : bytesAt B (adr (N + 40 * j + 8)) 32 = d :=
  congrArg Prod.snd h

/-- The bytes after a node of the row above is written at `A`: its place, the slices' two addresses, then its digest. -/
def nodeWrite (U : Bytes) (A : Nat) (pl l r : UInt64) (dig : List UInt8) : Bytes :=
  putBytes (put64 (put64 (put64 U (adr A) pl) 0x300000040 l) 0x300000050 r) (adr (A + 8)) (sha dig)

section NodeWrite
variable {U : Bytes} {A : Nat} {pl l r : UInt64} {dig : List UInt8}

theorem nodeWrite_out (hA : A + 40 ≤ 2 ^ 64) : ∀ z, ¬ Within A 40 z → ¬ Within slices 32 z → nodeWrite U A pl l r dig z = U z := by
  intro z h1 h2
  unfold nodeWrite
  rw [putBytes_kept _ (sha_length _) (fun w => h1 (within_in ⟨by omega, by omega⟩ hA w)), put64_slices _ (by simp) _ h2,
    put64_slices _ (by simp) _ h2, put64_out _ _ (fun w => h1 (within_in ⟨Nat.le_refl _, by omega⟩ hA w))]

theorem nodeWrite_stack (hA : A + 40 ≤ 2 ^ 64) (hA' : 0x300000000 ≤ A) : ∀ z, InStack z → nodeWrite U A pl l r dig z = U z := by
  intro z hz
  refine nodeWrite_out hA z (fun w => within_stack w (.inl hA') hA hz) (fun w => within_stack w (.inl (by decide)) (by decide) hz)

theorem nodeWrite_place (hA : A + 40 ≤ 2 ^ 64) (hs : heap + 128 ≤ A) : get64 (nodeWrite U A pl l r dig) (adr A) = pl := by
  have k : ∀ z, Within A 8 z → nodeWrite U A pl l r dig z = put64 U (adr A) pl z := by
    intro z hz
    have ns : ¬ Within slices 32 z := within_apart (Or.inr (by unfold slices heap at *; omega)) (by omega) (by decide) hz
    unfold nodeWrite
    rw [putBytes_kept _ (sha_length _) (within_apart (Or.inl (by omega)) (by omega) (by omega) hz), put64_slices _ (by simp) _ ns,
      put64_slices _ (by simp) _ ns]
  rw [get64_kept k (by omega), get64_put64]

theorem nodeWrite_dig : bytesAt (nodeWrite U A pl l r dig) (adr (A + 8)) 32 = sha dig := bytesAt_put_sha _ _ _

theorem nodeWrite_lens (hA : A + 40 ≤ 2 ^ 64) (hs : heap + 128 ≤ A) :
    get64 (nodeWrite U A pl l r dig) 0x300000048 = get64 U 0x300000048 ∧
    get64 (nodeWrite U A pl l r dig) 0x300000058 = get64 U 0x300000058 := by
  obtain ⟨f1, f2, f3, f4, -⟩ := far_slots
  have na : ∀ z, Within slices 32 z → ¬ Within A 40 z := fun z hz =>
    within_apart (Or.inl (by unfold slices heap at *; omega)) (by decide) hA hz
  have k : ∀ z, Within slices 32 z → nodeWrite U A pl l r dig z = put64 (put64 (put64 U (adr A) pl) 0x300000040 l) 0x300000050 r z :=
    fun z hz => putBytes_kept _ (sha_length _) (fun w => na z hz (within_in ⟨by omega, by omega⟩ hA w))
  have kU : ∀ z, Within slices 32 z → put64 U (adr A) pl z = U z :=
    fun z hz => put64_out _ _ (fun w => na z hz (within_in ⟨Nat.le_refl _, by omega⟩ hA w))
  constructor
  · rw [get64_out_slices (by simp) k, get64_put64_far f2, get64_put64_far f1, get64_out_slices (by simp) kU]
  · rw [get64_out_slices (by simp) k, get64_put64_far f4, get64_put64_far f3, get64_out_slices (by simp) kU]

end NodeWrite

/-- What `fMerge` is given: the bytes, the row's place and number of nodes, the pool's first sibling, the commitment, its frame. -/
structure MP where
  M : Bytes
  N0 : Nat
  P0 : Nat
  C : Nat
  c0 : Nat
  F : UInt64

/-- The siblings read together, from the pool on. -/
def MP.sib (q : MP) (k : Nat) : List UInt8 := bytesAt q.M (adr (q.P0 + 32 * k)) 32

structure MP.Ok (q : MP) (m : Nat) : Prop where
  F : 0x200000018 ≤ q.F.toNat ∧ q.F.toNat ≤ 0x300000000
  N : heap + 128 ≤ q.N0
  NP : q.N0 + 40 * (q.c0 + 1) ≤ q.P0
  P : q.P0 + 32 * (q.c0 * m) ≤ 2 ^ 64
  mb : m < 2 ^ 32

/-- Within one level of `fMerge`: the nodes before `a` are taken, and those of the row above made, `done`, at the row's start; the
siblings read to `k`; what is left of the level makes the rest. -/
structure NodeInv (q : MP) (R OUT : List (Nat × List UInt8)) (KEND lv a w k : Nat) (done : List (Nat × List UInt8)) (u : St) : Prop where
  r6 : u.reg 6 = adr (q.N0 + 40 * a)
  r7 : u.reg 7 = adr (q.N0 + 40 * w)
  r8 : u.reg 8 = adr lv
  r9 : u.reg 9 = adr (q.P0 + 32 * k)
  fp : u.reg 10 = q.F
  s8 : get64 u.mem.byte (q.F + 0xfffffffffffffff8) = adr (q.N0 + 40 * R.length)
  s16 : get64 u.mem.byte (q.F + 0xfffffffffffffff0) = adr q.C
  s24 : get64 u.mem.byte (q.F + 0xffffffffffffffe8) = adr q.N0
  len0 : get64 u.mem.byte 0x300000048 = 32
  len1 : get64 u.mem.byte 0x300000058 = 32
  sent : get64 u.mem.byte (adr (q.N0 + 40 * R.length)) = 0xffffffffffffffff
  todo : ∀ j (h : j < R.length), a ≤ j → nodeAt u.mem.byte q.N0 j = R[j]
  made : ∀ j (h : j < done.length), nodeAt u.mem.byte q.N0 j = done[j]
  wd : done.length = w
  wa : w ≤ a
  aR : a ≤ R.length
  out : done ++ (levelS node2 q.sib (R.drop a) k).1 = OUT
  kend : (levelS node2 q.sib (R.drop a) k).2 = KEND
  frame : ∀ z, ¬ InStack z → ¬ Within q.N0 (40 * (q.c0 + 1)) z → ¬ Within slices 32 z → u.mem.byte z = q.M z

theorem holds_ne_reg (a b : Reg) (s : St) : Cond.holds ⟨.ne, a, .reg b⟩ s = (s.reg a != s.reg b) := rfl
theorem holds_lt_reg (a b : Reg) (s : St) : Cond.holds ⟨.lt, a, .reg b⟩ s = decide (s.reg a < s.reg b) := rfl

theorem adr_pred_eq {i j : Nat} (hi : i < 2 ^ 63) (hj : j < 2 ^ 63) : adr j + 0xffffffffffffffff = adr i ↔ j = i + 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · constructor
    · intro h
      have := congrArg UInt64.toNat h
      rw [adr_toNat (by omega)] at this
      simp at this
      omega
    · intro h; omega
  · rw [adr_pred hj0 (by omega)]
    constructor
    · intro h; have := adr_inj (by omega) (by omega) h; omega
    · intro h; rw [h]; rfl

theorem adr_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : adr a < adr b ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt, adr_toNat ha, adr_toNat hb]

/-- One node taken alone by a level: it reads a sibling. -/
theorem levelS_one {α : Type} (H : α → α → α) (sib : Nat → α) (R : List (Nat × α)) (a i : Nat) (x : α) (k : Nat)
    (hd : R.drop a = (i, x) :: R.drop (a + 1)) (hnp : ∀ h : a + 1 < R.length, ¬ (i % 2 = 0 ∧ R[a + 1].1 = i + 1)) :
    levelS H sib (R.drop a) k =
      ((i / 2, up H i x (sib k)) :: (levelS H sib (R.drop (a + 1)) (k + 1)).1, (levelS H sib (R.drop (a + 1)) (k + 1)).2) := by
  rw [hd]
  by_cases h : a + 1 < R.length
  · have hd2 := List.drop_eq_getElem_cons h
    have hn := hnp h
    generalize R[a + 1] = pr at hd2 hn
    obtain ⟨j, y⟩ := pr
    simp only at hn
    rw [hd2]
    simp only [levelS, ite_eq_right hn]
  · rw [List.drop_eq_nil_of_le (by omega)]
    rfl

/-- Two nodes at an even place and the next: they are hashed together. -/
theorem levelS_two {α : Type} (H : α → α → α) (sib : Nat → α) (R : List (Nat × α)) (a i : Nat) (x : α) (k : Nat)
    (hd : R.drop a = (i, x) :: R.drop (a + 1)) (h : a + 1 < R.length) (hc : i % 2 = 0 ∧ R[a + 1].1 = i + 1) :
    levelS H sib (R.drop a) k =
      ((i / 2, H x R[a + 1].2) :: (levelS H sib (R.drop (a + 1 + 1)) k).1, (levelS H sib (R.drop (a + 1 + 1)) k).2) := by
  have hd2 := List.drop_eq_getElem_cons h
  rw [hd, hd2]
  generalize R[a + 1] = pr at hc
  obtain ⟨j, y⟩ := pr
  simp only at hc ⊢
  simp only [levelS, ite_eq_left hc]

/-- **One node of a level of `fMerge`.** -/
theorem merge_node {fs : List Code} {q : MP} {m : Nat} (ok : q.Ok m) {R OUT : List (Nat × List UInt8)} {KEND lv : Nat}
    (hR : R.length ≤ q.c0) (hpl : ∀ p ∈ R, p.1 < 2 ^ 63) (hK : KEND ≤ q.c0 * m) :
    Every fs mergeNode (fun u => ∃ a w k done, a < R.length ∧ NodeInv q R OUT KEND lv a w k done u)
      (fun u => ∃ a w k done, NodeInv q R OUT KEND lv a w k done u ∧ u.reg 0 = adr (q.N0 + 40 * R.length)) := by
  intro D u n v x ⟨a, w, k, done, ha, I⟩
  obtain ⟨okF, okN, okNP, okP, -⟩ := ok
  have hN : heap + 128 ≤ q.N0 := okN
  have hb : q.N0 + 40 * (q.c0 + 1) ≤ 2 ^ 64 := by omega
  have hwa := I.wa
  -- the node taken
  have hm : R[a] ∈ R := List.getElem_mem ha
  have hd : R.drop a = R[a] :: R.drop (a + 1) := List.drop_eq_getElem_cons ha
  have hRa := I.todo a ha (Nat.le_refl a)
  have hkend := (levelS_level node2 q.sib (R.drop a) k []).1
  rw [I.kend] at hkend
  generalize hp : R[a] = p at hm hd hRa
  obtain ⟨i, xd⟩ := p
  have hi : i < 2 ^ 63 := hpl _ hm
  have pa := nodeAt_place hRa
  have da := nodeAt_dig hRa
  -- the code, piece by piece
  obtain ⟨u1, _, _, x1, x2, -⟩ := exec_seq x
  obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
  obtain ⟨u2, _, _, x3, x4, -⟩ := exec_seq x2
  obtain ⟨u3, _, _, x5, x6, -⟩ := exec_seq x4
  obtain ⟨u4, _, _, x7, x8, -⟩ := exec_seq x6
  obtain ⟨-, rfl⟩ := exec_ops x7 (fun k e => by cases e)
  obtain ⟨u5, _, _, x9, x10, -⟩ := exec_seq x8
  obtain ⟨-, rfl⟩ := exec_ops x10 (fun k e => by cases e)
  obtain ⟨_, hs⟩ := exec_sys x9
  have e5 := sys_sha hs
  clear x x2 x4 x6 x8 x9 x10 hs
  have h6 : u.reg 6 = adr (q.N0 + 40 * a) := I.r6
  have e40 : adr (q.N0 + 40 * a) + 40 = adr (q.N0 + 40 * (a + 1)) := by
    rw [show (40 : UInt64) = adr 40 from rfl, adr_add]; congr 1
  have e48 : adr (q.N0 + 40 * a) + 48 = adr (q.N0 + 40 * (a + 1) + 8) := by
    rw [show (48 : UInt64) = adr 48 from rfl, adr_add]; congr 1
  have e8 : adr (q.N0 + 40 * a) + 8 = adr (q.N0 + 40 * a + 8) := by rw [show (8 : UInt64) = adr 8 from rfl, adr_add]
  -- after the first block
  have n1m := mergeN1_mem u
  have n1r0 : (run mergeN1 u).reg 0 = adr i := by rw [mergeN1_r0, h6, pa]
  have n1r2 : (run mergeN1 u).reg 2 = adr (i % 2) := by rw [mergeN1_r2, h6, pa, adr_and_one (by omega)]
  have n1r3 : (run mergeN1 u).reg 3 = 32 := mergeN1_r3 u
  have n1r4 : (run mergeN1 u).reg 4 = adr (q.N0 + 40 * a + 8) := by rw [mergeN1_r4, h6, e8]
  have n1r5 : (run mergeN1 u).reg 5 = adr (q.P0 + 32 * k) := by rw [mergeN1_r5, I.r9]
  have n1hi := mergeN1_hi u
  -- the order of the two digests
  have s2 : u2.mem.byte = u.mem.byte ∧ u2.reg 0 = adr i ∧ u2.reg 2 = adr (i % 2) ∧ u2.reg 3 = 32 ∧
      u2.reg 4 = adr (if i % 2 = 0 then q.N0 + 40 * a + 8 else q.P0 + 32 * k) ∧
      u2.reg 5 = adr (if i % 2 = 0 then q.P0 + 32 * k else q.N0 + 40 * a + 8) ∧ ∀ q' : Reg, 6 ≤ q' ∧ q' ≤ 10 → u2.reg q' = u.reg q' := by
    cases x3 with
    | skip e =>
      rw [holds_eq_zero, n1r2] at e
      have e : i % 2 = 0 := (adr_eq0 (by omega)).mp (by simpa using e)
      exact ⟨n1m, n1r0, n1r2, n1r3, by rw [n1r4, ite_eq_left e], by rw [n1r5, ite_eq_left e], n1hi⟩
    | enter e r' =>
      rw [holds_eq_zero, n1r2] at e
      have e : ¬ i % 2 = 0 := fun h => by rw [h] at e; simp at e
      obtain ⟨-, rfl⟩ := exec_ops r' (fun k e => by cases e)
      refine ⟨(mergeN2_mem _).trans n1m, (mergeN2_keep _ 0 (by decide)).trans n1r0, (mergeN2_keep _ 2 (by decide)).trans n1r2,
        (mergeN2_keep _ 3 (by decide)).trans n1r3, ?_, ?_, fun q' hq => ?_⟩
      · rw [mergeN2_r4, n1hi 9 (by decide), I.r9, ite_eq_right e]
      · rw [mergeN2_r5, n1r4, ite_eq_right e]
      · rw [mergeN2_keep _ q' (by obtain ⟨h1, _⟩ := hq; constructor <;> intro h <;> subst h <;> simp at h1), n1hi q' hq]
  obtain ⟨m2, r20, r22, r23, r24, r25, r2hi⟩ := s2
  -- the next node: hashed with this one, or a sibling read
  have nxt : ∀ h : a + 1 < R.length, get64 u.mem.byte (adr (q.N0 + 40 * (a + 1))) = adr R[a + 1].1 :=
    fun h => nodeAt_place (I.todo (a + 1) h (by omega))
  have s3 : ∃ a1 k' L Rt, u3.mem.byte = u.mem.byte ∧ u3.reg 0 = adr i ∧ u3.reg 3 = adr (32 * (k' - k)) ∧ u3.reg 4 = adr L ∧
      u3.reg 5 = adr Rt ∧ u3.reg 6 = adr (q.N0 + 40 * a1) ∧ (∀ q' : Reg, q' = 7 ∨ q' = 8 ∨ q' = 9 ∨ q' = 10 → u3.reg q' = u.reg q') ∧
      a ≤ a1 ∧ a1 < R.length ∧ k ≤ k' ∧ k' ≤ k + 1 ∧ k' ≤ KEND ∧
      (L = q.N0 + 40 * a + 8 ∨ L = q.P0 + 32 * k ∧ k + 1 ≤ KEND) ∧
      (Rt = q.N0 + 40 * a1 + 8 ∨ Rt = q.P0 + 32 * k ∧ k + 1 ≤ KEND) ∧
      levelS node2 q.sib (R.drop a) k = ((i / 2, sha (bytesAt u.mem.byte (adr L) 32 ++ bytesAt u.mem.byte (adr Rt) 32)) ::
        (levelS node2 q.sib (R.drop (a1 + 1)) k').1, (levelS node2 q.sib (R.drop (a1 + 1)) k').2) := by
    -- a node alone
    have single : (∀ h : a + 1 < R.length, ¬ (i % 2 = 0 ∧ R[a + 1].1 = i + 1)) → ∀ u3' : St, u3'.mem.byte = u.mem.byte →
        u3'.reg 0 = adr i → u3'.reg 3 = 32 → u3'.reg 4 = adr (if i % 2 = 0 then q.N0 + 40 * a + 8 else q.P0 + 32 * k) →
        u3'.reg 5 = adr (if i % 2 = 0 then q.P0 + 32 * k else q.N0 + 40 * a + 8) → u3'.reg 6 = adr (q.N0 + 40 * a) →
        (∀ q' : Reg, q' = 7 ∨ q' = 8 ∨ q' = 9 ∨ q' = 10 → u3'.reg q' = u.reg q') →
        ∃ a1 k' L Rt, u3'.mem.byte = u.mem.byte ∧ u3'.reg 0 = adr i ∧ u3'.reg 3 = adr (32 * (k' - k)) ∧ u3'.reg 4 = adr L ∧
          u3'.reg 5 = adr Rt ∧ u3'.reg 6 = adr (q.N0 + 40 * a1) ∧
          (∀ q' : Reg, q' = 7 ∨ q' = 8 ∨ q' = 9 ∨ q' = 10 → u3'.reg q' = u.reg q') ∧
          a ≤ a1 ∧ a1 < R.length ∧ k ≤ k' ∧ k' ≤ k + 1 ∧ k' ≤ KEND ∧
          (L = q.N0 + 40 * a + 8 ∨ L = q.P0 + 32 * k ∧ k + 1 ≤ KEND) ∧
          (Rt = q.N0 + 40 * a1 + 8 ∨ Rt = q.P0 + 32 * k ∧ k + 1 ≤ KEND) ∧
          levelS node2 q.sib (R.drop a) k = ((i / 2, sha (bytesAt u.mem.byte (adr L) 32 ++ bytesAt u.mem.byte (adr Rt) 32)) ::
            (levelS node2 q.sib (R.drop (a1 + 1)) k').1, (levelS node2 q.sib (R.drop (a1 + 1)) k').2) := by
      intro hnp u3' m3 r0' r3' r4' r5' r6' hi'
      have e1 := levelS_one node2 q.sib R a i xd k hd hnp
      have kk : k + 1 ≤ KEND := by
        have := (levelS_level node2 q.sib (R.drop (a + 1)) (k + 1) []).1
        rw [← I.kend, e1]; exact this
      have hsib : bytesAt u.mem.byte (adr (q.P0 + 32 * k)) 32 = q.sib k := by
        refine bytesAt_kept (fun z hz => I.frame z ?_ ?_ ?_) (by have := Nat.mul_le_mul_left 32 (Nat.le_trans kk hK); omega)
        · exact within_stack hz (.inl (by unfold heap at hN; omega)) (by have := Nat.mul_le_mul_left 32 (Nat.le_trans kk hK); omega)
        · exact within_apart (Or.inr (by omega)) (by have := Nat.mul_le_mul_left 32 (Nat.le_trans kk hK); omega) hb hz
        · exact within_apart (Or.inr (by unfold slices heap at *; omega)) (by have := Nat.mul_le_mul_left 32 (Nat.le_trans kk hK); omega)
            (by decide) hz
      refine ⟨a, k + 1, _, _, m3, r0', by rw [r3', show k + 1 - k = 1 by omega]; rfl, r4', r5', r6', hi', Nat.le_refl _, ha, by omega, Nat.le_refl _, kk, ?_, ?_, ?_⟩
      · split
        · exact .inl rfl
        · exact .inr ⟨rfl, kk⟩
      · split
        · exact .inr ⟨rfl, kk⟩
        · exact .inl rfl
      · rw [e1, up_node2]
        by_cases ev : i % 2 = 0
        · simp only [ite_eq_left ev, da, hsib]
        · simp only [ite_eq_right ev, da, hsib]
    cases x5 with
    | skip e =>
      -- odd: alone
      rw [holds_ne_zero, r22] at e
      have odd : ¬ i % 2 = 0 := fun h => by rw [h] at e; simp at e
      exact single (fun _ h => odd h.1) u2 m2 r20 r23 r24 r25 ((r2hi 6 (by decide)).trans h6)
        (fun q' hq => r2hi q' (by rcases hq with rfl | rfl | rfl | rfl <;> decide))
    | enter e r' =>
      rw [holds_ne_zero, r22] at e
      have ev : i % 2 = 0 := (adr_eq0 (by omega)).mp (by simpa using e)
      obtain ⟨u2', _, _, y1, y2, -⟩ := exec_seq r'
      obtain ⟨-, rfl⟩ := exec_ops y1 (fun k e => by cases e)
      have n3m : (run mergeN3 u2).mem.byte = u.mem.byte := (mergeN3_mem _).trans m2
      have n3r1 : (run mergeN3 u2).reg 1 = get64 u.mem.byte (adr (q.N0 + 40 * (a + 1))) + 0xffffffffffffffff := by
        rw [mergeN3_r1, m2, r2hi 6 (by decide), h6, e40]
      have n3r0 : (run mergeN3 u2).reg 0 = adr i := (mergeN3_keep _ 0 (by decide)).trans r20
      have n3k : ∀ q' : Reg, q' ≠ 1 → (run mergeN3 u2).reg q' = u2.reg q' := mergeN3_keep _
      cases y2 with
      | skip e' =>
        rw [holds_ne_reg, n3r1, n3r0] at e'
        have hnp : ∀ h : a + 1 < R.length, ¬ (i % 2 = 0 ∧ R[a + 1].1 = i + 1) := by
          intro h hc
          rw [nxt h, hc.2, show adr (i + 1) + 0xffffffffffffffff = adr i from (adr_pred_eq hi (by omega)).mpr rfl] at e'
          simp at e'
        exact single hnp _ n3m n3r0 ((n3k 3 (by decide)).trans r23) ((n3k 4 (by decide)).trans r24) ((n3k 5 (by decide)).trans r25)
          ((n3k 6 (by decide)).trans ((r2hi 6 (by decide)).trans h6))
          (fun q' hq => (n3k q' (by rcases hq with rfl | rfl | rfl | rfl <;> decide)).trans
            (r2hi q' (by rcases hq with rfl | rfl | rfl | rfl <;> decide)))
      | enter e' r'' =>
        rw [holds_ne_reg, n3r1, n3r0] at e'
        have eq : get64 u.mem.byte (adr (q.N0 + 40 * (a + 1))) + 0xffffffffffffffff = adr i := by simpa using e'
        have h1 : a + 1 < R.length := by
          refine Nat.lt_of_not_le fun hle => ?_
          have hl : R.length = a + 1 := by omega
          have := I.sent
          rw [hl] at this
          rw [this] at eq
          have := congrArg UInt64.toNat eq
          rw [adr_toNat (by omega)] at this
          simp at this
          omega
        have hc : i % 2 = 0 ∧ R[a + 1].1 = i + 1 := by
          refine ⟨ev, (adr_pred_eq hi (hpl _ (List.getElem_mem h1))).mp ?_⟩
          rw [← nxt h1]; exact eq
        obtain ⟨-, rfl⟩ := exec_ops r'' (fun k e => by cases e)
        have e2 := levelS_two node2 q.sib R a i xd k hd h1 hc
        have dy := nodeAt_dig (I.todo (a + 1) h1 (by omega))
        refine ⟨a + 1, k, q.N0 + 40 * a + 8, q.N0 + 40 * (a + 1) + 8, (mergeN4_mem _).trans n3m,
          (mergeN4_keep _ 0 (by decide)).trans n3r0, by rw [mergeN4_r3, Nat.sub_self]; rfl, ?_, ?_, ?_, ?_, by omega, h1,
          Nat.le_refl _, by omega, ?_, .inl rfl, .inl rfl, ?_⟩
        · rw [mergeN4_keep _ 4 (by decide), n3k 4 (by decide), r24, ite_eq_left ev]
        · rw [mergeN4_r5, n3k 6 (by decide), r2hi 6 (by decide), h6, e48]
        · rw [mergeN4_r6, n3k 6 (by decide), r2hi 6 (by decide), h6, e40]
        · intro q' hq
          rw [mergeN4_keep _ q' (by rcases hq with rfl | rfl | rfl | rfl <;> decide),
            n3k q' (by rcases hq with rfl | rfl | rfl | rfl <;> decide), r2hi q' (by rcases hq with rfl | rfl | rfl | rfl <;> decide)]
        · rw [← I.kend, e2]; exact (levelS_level node2 q.sib _ k []).1
        · rw [e2, da, dy]
          rfl
  obtain ⟨a1, k', L, Rt, m3, r30, r33, r34, r35, r36, r3k, ha1, ha1R, hk1, hk2, hk3, hL, hRt, hlev⟩ := s3
  have hPk : ∀ j, j ≤ KEND → q.P0 + 32 * j ≤ 2 ^ 64 := fun j hj => by
    have := Nat.mul_le_mul_left 32 (Nat.le_trans hj hK); omega
  have hwR : w < R.length := by omega
  have hNw : q.N0 + 40 * w + 40 ≤ q.N0 + 40 * (q.c0 + 1) := by omega
  -- the two digests hashed lie apart from the node written and from the slices
  have rL : L + 32 ≤ 2 ^ 64 ∧ q.N0 + 40 * w + 8 ≤ L ∧ slices + 32 ≤ L := by
    rcases hL with rfl | ⟨rfl, hk⟩
    · unfold slices heap at *; omega
    · have := hPk (k + 1) hk; unfold slices heap at *; omega
  have rR : Rt + 32 ≤ 2 ^ 64 ∧ q.N0 + 40 * w + 8 ≤ Rt ∧ slices + 32 ≤ Rt := by
    rcases hRt with rfl | ⟨rfl, hk⟩
    · unfold slices heap at *; omega
    · have := hPk (k + 1) hk; unfold slices heap at *; omega
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := far_slots
  have h7 : u3.reg 7 = adr (q.N0 + 40 * w) := (r3k 7 (by decide)).trans I.r7
  have m4 : (run mergeN5 u3).mem.byte = put64 (put64 (put64 u.mem.byte (adr (q.N0 + 40 * w)) (adr (i / 2))) 0x300000040 (adr L)) 0x300000050 (adr Rt) := by
    rw [mergeN5_mem, h7, r30, adr_shr1 (by omega), r34, r35, m3]
  have nodeOut : ∀ z, Within slices 32 z → (put64 u.mem.byte (adr (q.N0 + 40 * w)) (adr (i / 2))) z = u.mem.byte z := fun z hz =>
    put64_out _ _ (within_apart (Or.inl (by unfold slices heap at *; omega)) (by decide) (by omega) hz)
  have keepB : ∀ {p : Nat}, q.N0 + 40 * w + 8 ≤ p → p + 32 ≤ 2 ^ 64 → bytesAt (put64 u.mem.byte (adr (q.N0 + 40 * w)) (adr (i / 2))) (adr p) 32 = bytesAt u.mem.byte (adr p) 32 :=
    fun {p} h1 h2 => bytesAt_kept (fun z hz => put64_out _ _ (within_apart (Or.inr h1) h2 (by omega) hz)) h2
  have inp : hashInput (run mergeN5 u3).mem.byte 0x300000040 2 = bytesAt u.mem.byte (adr L) 32 ++ bytesAt u.mem.byte (adr Rt) 32 := by
    rw [← keepB rL.2.1 rL.1, ← keepB rR.2.1 rR.1]
    refine hash_two (fun z hz => by rw [m4, put64_slices _ (by simp) _ hz, put64_slices _ (by simp) _ hz]) ?_ ?_ ?_ ?_
      (by decide) (by decide) (.inr rL.2.2) (.inr rR.2.2) rL.1 rR.1
    · rw [m4, get64_put64_far f5, get64_put64]
    · rw [m4, get64_put64_far f2, get64_put64_far f1, get64_out_slices (by simp) nodeOut, I.len0]; rfl
    · rw [m4, get64_put64]
    · rw [m4, get64_put64_far f4, get64_put64_far f3, get64_out_slices (by simp) nodeOut, I.len1]; rfl
  have hr3 : (run mergeN5 u3).reg 3 = adr (q.N0 + 40 * w + 8) := by
    rw [mergeN5_r3, h7, show (8 : UInt64) = adr 8 from rfl, adr_add]
  subst e5
  have B5 : (run mergeN6 (((run mergeN5 u3).put ((run mergeN5 u3).reg r3) (Dsig.Sha256.sha256 (hashInput (run mergeN5 u3).mem.byte
      ((run mergeN5 u3).reg r1) ((run mergeN5 u3).reg r2).toNat))).set r0 0)).mem.byte =
      nodeWrite u.mem.byte (q.N0 + 40 * w) (adr (i / 2)) (adr L) (adr Rt) (bytesAt u.mem.byte (adr L) 32 ++ bytesAt u.mem.byte (adr Rt) 32) := by
    rw [mergeN6_mem]
    show putBytes (run mergeN5 u3).mem.byte ((run mergeN5 u3).reg r3)
      (sha (hashInput (run mergeN5 u3).mem.byte ((run mergeN5 u3).reg r1) ((run mergeN5 u3).reg r2).toNat)) = _
    rw [hr3, mergeN5_r1, mergeN5_r2, show (2 : UInt64).toNat = 2 from rfl, inp, m4]
    rfl
  have u5r : ∀ q' : Reg, q' ≠ 0 → ((((run mergeN5 u3).put ((run mergeN5 u3).reg r3) (Dsig.Sha256.sha256 (hashInput (run mergeN5 u3).mem.byte
      ((run mergeN5 u3).reg r1) ((run mergeN5 u3).reg r2).toNat))).set r0 0)).reg q' = (run mergeN5 u3).reg q' := by
    intro q' h
    show (if q' = r0 then _ else _) = _
    rw [ite_eq_right h]
    rfl
  generalize ((run mergeN5 u3).put ((run mergeN5 u3).reg r3) (Dsig.Sha256.sha256 (hashInput (run mergeN5 u3).mem.byte
      ((run mergeN5 u3).reg r1) ((run mergeN5 u3).reg r2).toNat))).set r0 0 = u5 at B5 u5r
  have hA : q.N0 + 40 * w + 40 ≤ 2 ^ 64 := by omega
  have hA' : 0x300000000 ≤ q.N0 + 40 * w := by unfold heap at hN; omega
  have stk := nodeWrite_stack (U := u.mem.byte) (pl := adr (i / 2)) (l := adr L) (r := adr Rt) (dig := (bytesAt u.mem.byte (adr L) 32 ++ bytesAt u.mem.byte (adr Rt) 32)) hA hA'
  have outw : ∀ z, ¬ Within (q.N0 + 40 * w) 40 z → ¬ Within slices 32 z → (run mergeN6 u5).mem.byte z = u.mem.byte z := by
    intro z h1 h2; rw [B5]; exact nodeWrite_out hA z h1 h2
  have keepj : ∀ j, w < j → j ≤ q.c0 → nodeAt (run mergeN6 u5).mem.byte q.N0 j = nodeAt u.mem.byte q.N0 j := by
    intro j hj hjc
    refine nodeAt_kept (fun z hz => outw z ?_ ?_) (by omega)
    · exact within_apart (Or.inr (by omega)) (by omega) hA hz
    · exact within_apart (Or.inr (by unfold slices heap at *; omega)) (by omega) (by decide) hz
  have keepj' : ∀ j, j < w → nodeAt (run mergeN6 u5).mem.byte q.N0 j = nodeAt u.mem.byte q.N0 j := by
    intro j hj
    refine nodeAt_kept (fun z hz => outw z ?_ ?_) (by omega)
    · exact within_apart (Or.inl (by omega)) (by omega) hA hz
    · exact within_apart (Or.inr (by unfold slices heap at *; omega)) (by omega) (by decide) hz
  have slot : ∀ c : UInt64, (c = 0xfffffffffffffff8 ∨ c = 0xfffffffffffffff0 ∨ c = 0xffffffffffffffe8) →
      get64 (run mergeN6 u5).mem.byte (q.F + c) = get64 u.mem.byte (q.F + c) :=
    fun c hc => by rw [B5]; exact get64_slot_kept okF hc stk
  have rv10 : u5.reg 10 = q.F := by rw [u5r 10 (by decide), mergeN5_fp, r3k 10 (by decide), I.fp]
  refine ⟨a1 + 1, w + 1, k', done ++ [(i / 2, sha (bytesAt u.mem.byte (adr L) 32 ++ bytesAt u.mem.byte (adr Rt) 32))], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_⟩, ?_⟩
  · rw [mergeN6_r6, u5r 6 (by decide), mergeN5_r6, r36, show (40 : UInt64) = adr 40 from rfl, adr_add]; congr 1
  · rw [mergeN6_r7, u5r 7 (by decide), mergeN5_r7, h7, show (40 : UInt64) = adr 40 from rfl, adr_add]; congr 1
  · rw [mergeN6_r8, u5r 8 (by decide), mergeN5_r8, r3k 8 (by decide), I.r8]
  · rw [mergeN6_r9, u5r 9 (by decide), mergeN5_r9, r3k 9 (by decide), I.r9, r33, adr_add]; congr 1; omega
  · rw [mergeN6_fp, rv10]
  · rw [slot _ (.inl rfl), I.s8]
  · rw [slot _ (.inr (.inl rfl)), I.s16]
  · rw [slot _ (.inr (.inr rfl)), I.s24]
  · rw [B5, (nodeWrite_lens hA (by omega)).1, I.len0]
  · rw [B5, (nodeWrite_lens hA (by omega)).2, I.len1]
  · rw [get64_kept (fun z hz => outw z (within_apart (Or.inr (by omega)) (by omega) hA hz)
      (within_apart (Or.inr (by unfold slices heap at *; omega)) (by omega) (by decide) hz)) (by omega), I.sent]
  · intro j hj hj'
    rw [keepj j (by omega) (by omega)]
    exact I.todo j hj (by omega)
  · intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j done.length with hlt | hge
    · rw [List.getElem_append_left hlt, keepj' j (by rw [I.wd] at hlt; exact hlt)]
      exact I.made j hlt
    · obtain rfl : j = done.length := by omega
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      show ((get64 (run mergeN6 u5).mem.byte (adr (q.N0 + 40 * done.length))).toNat,
        bytesAt (run mergeN6 u5).mem.byte (adr (q.N0 + 40 * done.length + 8)) 32) = _
      rw [I.wd, B5, nodeWrite_place hA (by omega), nodeWrite_dig, adr_toNat (by omega)]
  · simp only [List.length_append, List.length_singleton, I.wd]
  · rw [List.append_assoc, List.singleton_append, ← I.out, hlev]
  · rw [← I.kend, hlev]
  · intro z h1 h2 h3
    rw [outw z (fun hz => h2 (within_in ⟨by omega, hNw⟩ (by omega) hz)) h3]
    exact I.frame z h1 h2 h3
  · rw [mergeN6_r0, rv10, ← mergeN6_mem u5, slot _ (.inl rfl), I.s8]

/-- Between levels of `fMerge`: the row of level `l` is at the row's start, and the levels left make the commitment's row. -/
structure LevelInv (q : MP) (m : Nat) (TOP : List (Nat × List UInt8)) (KTOT l : Nat) (R : List (Nat × List UInt8)) (k : Nat) (u : St) : Prop where
  r8 : u.reg 8 = adr (m - l)
  r9 : u.reg 9 = adr (q.P0 + 32 * k)
  fp : u.reg 10 = q.F
  s8 : get64 u.mem.byte (q.F + 0xfffffffffffffff8) = adr (q.N0 + 40 * R.length)
  s16 : get64 u.mem.byte (q.F + 0xfffffffffffffff0) = adr q.C
  s24 : get64 u.mem.byte (q.F + 0xffffffffffffffe8) = adr q.N0
  len0 : get64 u.mem.byte 0x300000048 = 32
  len1 : get64 u.mem.byte 0x300000058 = 32
  nodes : ∀ j (h : j < R.length), nodeAt u.mem.byte q.N0 j = R[j]
  ne : R ≠ []
  len : R.length ≤ q.c0
  places : ∀ p ∈ R, p.1 < 2 ^ 63
  goal : levelsS node2 q.sib (m - l) R k = (TOP, KTOT)
  lm : l ≤ m
  frame : ∀ z, ¬ InStack z → ¬ Within q.N0 (40 * (q.c0 + 1)) z → ¬ Within slices 32 z → u.mem.byte z = q.M z

theorem slices_not_stack {z : UInt64} (h : Within slices 32 z) : ¬ InStack z := within_stack h (.inl (by decide)) (by decide)

/-- A slot of the slices, read where a slot of the frame was written. -/
theorem get64_slices_slot {B : Bytes} {F : UInt64} (hF : 0x200000018 ≤ F.toNat ∧ F.toNat ≤ 0x300000000) {c : UInt64}
    (hc : c = 0xfffffffffffffff8 ∨ c = 0xfffffffffffffff0 ∨ c = 0xffffffffffffffe8) (v : UInt64) {a : UInt64}
    (ha : a = 0x300000040 ∨ a = 0x300000048 ∨ a = 0x300000050 ∨ a = 0x300000058) :
    get64 (put64 B (F + c) v) a = get64 B a :=
  get64_out_slices ha fun z hz => put64_slot_out B hF hc v (slices_not_stack hz)

/-- **One level of `fMerge`.** -/
theorem merge_level {fs : List Code} {q : MP} {m : Nat} (ok : q.Ok m) {TOP : List (Nat × List UInt8)} {KTOT : Nat}
    (hKT : KTOT ≤ q.c0 * m) :
    Every fs mergeLevel (fun u => ∃ l R k, l < m ∧ LevelInv q m TOP KTOT l R k u)
      (fun u => ∃ l R k, 1 ≤ l ∧ LevelInv q m TOP KTOT l R k u) := by
  intro D u n v x ⟨l, R, k, hl, I⟩
  have okF := ok.F
  have hN : heap + 128 ≤ q.N0 := ok.N
  have hb : q.N0 + 40 * (q.c0 + 1) ≤ 2 ^ 64 := by have := ok.NP; have := ok.P; omega
  have hRl := I.len
  obtain ⟨u1, _, _, x1, x2, -⟩ := exec_seq x
  obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
  obtain ⟨u2, _, _, x3, x4, -⟩ := exec_seq x2
  obtain ⟨-, rfl⟩ := exec_ops x4 (fun k e => by cases e)
  obtain ⟨la1, la0, la6, la7, lak⟩ := mergeLA_facts u
  rw [I.fp, I.s8] at la1 la0 la6
  -- the level's row above, and the siblings it reads
  have hml : m - l = (m - l - 1) + 1 := by omega
  have hgoal := I.goal
  rw [hml] at hgoal
  simp only [levelsS] at hgoal
  have hKE : (levelS node2 q.sib R k).2 ≤ q.c0 * m := by
    have := (levelsS_levels node2 q.sib (m - l - 1) (levelS node2 q.sib R k).1 (levelS node2 q.sib R k).2 []).1
    rw [hgoal] at this; omega
  -- the sentinel after the row, and what it keeps
  have hE : q.N0 + 40 * R.length + 8 ≤ q.N0 + 40 * (q.c0 + 1) := by omega
  have putE : ∀ z, ¬ Within (q.N0 + 40 * R.length) 8 z →
      put64 u.mem.byte (adr (q.N0 + 40 * R.length)) 0xffffffffffffffff z = u.mem.byte z := fun z hz => put64_out _ _ hz
  have stkE : ∀ z, InStack z → put64 u.mem.byte (adr (q.N0 + 40 * R.length)) 0xffffffffffffffff z = u.mem.byte z :=
    fun z hz => putE z (fun w => within_stack w (.inl (by unfold heap at hN; omega)) (by omega) hz)
  have slE : ∀ z, Within slices 32 z → put64 u.mem.byte (adr (q.N0 + 40 * R.length)) 0xffffffffffffffff z = u.mem.byte z :=
    fun z hz => putE z (within_apart (Or.inl (by unfold slices heap at *; omega)) (by decide) (by omega) hz)
  have J0 : NodeInv q R (levelS node2 q.sib R k).1 (levelS node2 q.sib R k).2 (m - l) 0 0 k [] (run mergeLA u) := by
    have r6 : (run mergeLA u).reg 6 = adr q.N0 := by rw [la6, get64_slot_kept okF (.inr (.inr rfl)) stkE, I.s24]
    refine ⟨by rw [r6]; rfl, by rw [la7, r6]; rfl, by rw [lak 8 (by decide), I.r8], by rw [lak 9 (by decide), I.r9],
      by rw [lak 10 (by decide), I.fp], ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j h => absurd h (Nat.not_lt_zero _), rfl, Nat.le_refl _,
      Nat.zero_le _, by simp, by simp, ?_⟩
    · rw [la1, get64_slot_kept okF (.inl rfl) stkE, I.s8]
    · rw [la1, get64_slot_kept okF (.inr (.inl rfl)) stkE, I.s16]
    · rw [la1, get64_slot_kept okF (.inr (.inr rfl)) stkE, I.s24]
    · rw [la1, get64_out_slices (by simp) slE, I.len0]
    · rw [la1, get64_out_slices (by simp) slE, I.len1]
    · rw [la1, get64_put64]
    · intro j hj _
      rw [la1, nodeAt_kept (fun z hz => putE z (within_apart (Or.inl (by omega)) (by omega) (by omega) hz)) (by omega)]
      exact I.nodes j hj
    · intro z h1 h2 h3
      rw [la1, putE z (fun w => h2 (within_in ⟨by omega, hE⟩ hb w))]
      exact I.frame z h1 h2 h3
  have hne : 0 < R.length := List.length_pos_iff.mpr I.ne
  have hloop := every_loop (Q := fun u' => ∃ w k' done, NodeInv q R (levelS node2 q.sib R k).1 (levelS node2 q.sib R k).2 (m - l)
      R.length w k' done u')
    (merge_node ok I.len I.places hKE)
    (fun u' ⟨a, w, k', done, J, r0⟩ c => by
      have := J.aR
      rw [holds_lt_reg, J.r6, r0, decide_eq_true_eq, adr_lt_iff (by omega) (by omega)] at c
      exact ⟨a, w, k', done, by omega, J⟩)
    (fun u' ⟨a, w, k', done, J, r0⟩ c => by
      have := J.aR
      rw [holds_lt_reg, J.r6, r0, decide_eq_false_iff_not, adr_lt_iff (by omega) (by omega)] at c
      have : a = R.length := by have := J.aR; omega
      subst this
      exact ⟨w, k', done, J⟩)
    D _ _ u2 x3 ⟨0, 0, k, [], hne, J0⟩
  obtain ⟨w, k', done, J⟩ := hloop
  -- the level is done: its nodes are the row above
  have hout : done = (levelS node2 q.sib R k).1 := by
    have := J.out; rw [List.drop_length] at this; simpa [levelS] using this
  have hk' : k' = (levelS node2 q.sib R k).2 := by
    have := J.kend; rw [List.drop_length] at this; simpa [levelS] using this
  obtain ⟨p1, p2, p3, p4⟩ := levelS_props node2 q.sib R k
  have hw : w = (levelS node2 q.sib R k).1.length := by rw [← J.wd, hout]
  have m5 := mergeLB_mem u2
  rw [J.fp, J.r7] at m5
  have stkB : ∀ z, ¬ InStack z → (run mergeLB u2).mem.byte z = u2.mem.byte z := fun z hz => by
    rw [m5]; exact put64_slot_out _ okF (.inl rfl) _ hz
  refine ⟨l + 1, (levelS node2 q.sib R k).1, k', by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, p3 I.ne, by omega, ?_, ?_, by omega, ?_⟩
  · have := ok.mb
    rw [mergeLB_r8, J.r8, adr_pred (by omega) (by omega)]; congr 1
  · rw [mergeLB_keep _ 9 (by decide), J.r9]
  · rw [mergeLB_keep _ 10 (by decide), J.fp]
  · rw [m5, get64_put64, hw]
  · rw [m5, get64_put64_slot _ _ _ _ _ (by decide), J.s16]
  · rw [m5, get64_put64_slot _ _ _ _ _ (by decide), J.s24]
  · rw [m5, get64_slices_slot okF (.inl rfl) _ (by simp), J.len0]
  · rw [m5, get64_slices_slot okF (.inl rfl) _ (by simp), J.len1]
  · intro j hj
    rw [nodeAt_kept (B := u2.mem.byte) (fun z hz => stkB z (within_stack hz (.inl (by unfold heap at hN; omega)) (by omega)))
      (by omega)]
    have := J.made j (by rw [hout]; exact hj)
    simp only [hout] at this
    exact this
  · intro p hp
    obtain ⟨r, hr, e⟩ := p4 p hp
    have := I.places r hr
    omega
  · rw [hk', show m - (l + 1) = m - l - 1 by omega]; exact hgoal
  · intro z h1 h2 h3
    rw [stkB z h1]; exact J.frame z h1 h2 h3

/-! ## The check against the commitment -/

theorem mergeWord_inv {fs : List Code} {D n : Nat} (i : Nat) {s t : St} (h : Exec fs D (mergeWord i) s n t)
    (hrej : ¬ s.mem.reads rejectAt 8) :
    get64 s.mem.byte (s.reg 6 + off (i16 (8 + 8 * i))) = get64 s.mem.byte (s.reg 1 + off (i16 (8 * i))) ∧ t.mem = s.mem ∧
    ∀ q : Reg, q ≠ 0 → q ≠ 4 → t.reg q = s.reg q := by
  obtain ⟨u, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops h1 (fun k e => by cases e)
  have hu : run [ld64 r0 r6 (i16 (8 + 8 * i)), ld64 r4 r1 (i16 (8 * i))] s =
      (s.set 0 (get64 s.mem.byte (s.reg 6 + off (i16 (8 + 8 * i))))).set 4 (get64 s.mem.byte (s.reg 1 + off (i16 (8 * i)))) := rfl
  rw [hu] at h2
  obtain ⟨hc, rfl⟩ := require_inv h2 hrej
  refine ⟨?_, rfl, fun q h0 h4 => ?_⟩
  · have h' := hc
    simp [Cond.holds, Src.val, evalJcc64, St.set, Regs.set] at h'
    exact h' (by decide)
  · simp [St.set, Regs.set, h0, h4]

theorem mergeWords_inv {fs : List Code} {D : Nat} :
    ∀ (L : List Nat) {s t : St} {n : Nat}, Exec fs D (.all (L.map mergeWord)) s n t → ¬ s.mem.reads rejectAt 8 →
      (∀ i ∈ L, get64 s.mem.byte (s.reg 6 + off (i16 (8 + 8 * i))) = get64 s.mem.byte (s.reg 1 + off (i16 (8 * i)))) ∧
      t.mem = s.mem ∧ ∀ q : Reg, q ≠ 0 → q ≠ 4 → t.reg q = s.reg q
  | [], s, t, n, h, _ => by
    obtain ⟨-, rfl⟩ := exec_ops h (fun k e => by cases e)
    exact ⟨fun _ h => absurd h List.not_mem_nil, rfl, fun _ _ _ => rfl⟩
  | [i], s, t, n, h, hrej => by
    obtain ⟨a, b, c⟩ := mergeWord_inv i h hrej
    exact ⟨fun j hj => by rw [List.mem_singleton.mp hj]; exact a, b, c⟩
  | i :: i' :: L, s, t, n, h, hrej => by
    obtain ⟨u, n1, n2, h1, h2, -⟩ := exec_seq h
    obtain ⟨a, b, c⟩ := mergeWord_inv i h1 hrej
    have hrej' : ¬ u.mem.reads rejectAt 8 := by rw [b]; exact hrej
    obtain ⟨a', b', c'⟩ := mergeWords_inv (i' :: L) h2 hrej'
    refine ⟨fun j hj => ?_, b'.trans b, fun q h0 h4 => (c' q h0 h4).trans (c q h0 h4)⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact a
    · have := a' j hj; rwa [b, c 6 (by decide) (by decide), c 1 (by decide) (by decide)] at this

theorem adr_shl5 {p : Nat} (h : p < 2 ^ 58) : adr p <<< 5 = adr (32 * p) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, adr_toNat (by omega), adr_toNat (by omega)]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem off_word (i : Nat) (hi : i < 4) : off (i16 (8 + 8 * i)) = UInt64.ofNat (8 + 8 * i) ∧ off (i16 (8 * i)) = UInt64.ofNat (8 * i) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide

/-- While `fMerge` checks the nodes it came to: those before `j` are the commitment's. -/
structure CheckInv (q : MP) (Bf : Bytes) (rd0 : UInt64 → Prop) (TOP : List (Nat × List UInt8)) (j : Nat) (u : St) : Prop where
  mem : u.mem.byte = Bf
  rd : u.mem.rd = rd0
  r6 : u.reg 6 = adr (q.N0 + 40 * j)
  r7 : u.reg 7 = adr (q.N0 + 40 * TOP.length)
  r8 : u.reg 8 = adr q.C
  ok : ∀ j' (h : j' < TOP.length), j' < j → bytesAt q.M (adr (q.C + 32 * TOP[j'].1)) 32 = TOP[j'].2

theorem merge_check {fs : List Code} {q : MP} {Bf : Bytes} {rd0 : UInt64 → Prop} {TOP : List (Nat × List UInt8)} {K : Nat}
    (hb : q.N0 + 40 * (TOP.length + 1) ≤ 2 ^ 64) (hC : q.C + 32 * 2 ^ K ≤ 2 ^ 64) (hK : K ≤ 58)
    (hrej : ¬ ∀ i : UInt64, i < 8 → rd0 (rejectAt + i))
    (hnodes : ∀ j (h : j < TOP.length), nodeAt Bf q.N0 j = TOP[j]) (hpl : ∀ p ∈ TOP, p.1 < 2 ^ K)
    (hcap : ∀ p, p < 2 ^ K → bytesAt Bf (adr (q.C + 32 * p)) 32 = bytesAt q.M (adr (q.C + 32 * p)) 32) :
    Every fs mergeCheck (fun u => ∃ j, j < TOP.length ∧ CheckInv q Bf rd0 TOP j u)
      (fun u => ∃ j, j ≤ TOP.length ∧ 1 ≤ j ∧ CheckInv q Bf rd0 TOP j u) := by
  intro D u n v x ⟨j, hj, I⟩
  obtain ⟨u1, _, _, x1, x2, -⟩ := exec_seq x
  obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
  obtain ⟨u2, _, _, x3, x4, -⟩ := exec_seq x2
  obtain ⟨-, rfl⟩ := exec_ops x4 (fun k e => by cases e)
  have hm := List.getElem_mem hj
  have hn := hnodes j hj
  generalize hp : TOP[j] = pr at hn hm
  obtain ⟨p, dg⟩ := pr
  have hpK : p < 2 ^ K := hpl _ hm
  have hp58 : p < 2 ^ 58 := Nat.lt_of_lt_of_le hpK (Nat.pow_le_pow_right (by decide) hK)
  have m1 : (run mergeC1 u).mem = u.mem := by simp only [mergeC1]; asm []
  have hr1 : (run mergeC1 u).reg 1 = adr (q.C + 32 * p) := by
    rw [mergeC1_r1, I.r6, I.mem, nodeAt_place hn, adr_shl5 hp58, I.r8, adr_add, Nat.add_comm]
  have hrej1 : ¬ (run mergeC1 u).mem.reads rejectAt 8 := by unfold Mem.reads; rw [m1, I.rd]; exact hrej
  obtain ⟨w, m2, k2⟩ := mergeWords_inv (List.range 4) x3 hrej1
  have hr6 : (run mergeC1 u).reg 6 = adr (q.N0 + 40 * j) := by rw [mergeC1_keep _ 6 (by decide), I.r6]
  have same : bytesAt Bf (adr (q.N0 + 40 * j + 8)) 32 = bytesAt Bf (adr (q.C + 32 * p)) 32 := by
    refine bytesAt_of_words fun i hi => ?_
    have := w i (List.mem_range.mpr hi)
    rw [hr6, hr1, m1, I.mem, (off_word i hi).1, (off_word i hi).2] at this
    rw [show adr (q.N0 + 40 * j + 8) + UInt64.ofNat (8 * i) = adr (q.N0 + 40 * j) + UInt64.ofNat (8 + 8 * i) by
      rw [adr_add, adr_add]; congr 1; omega]
    exact this
  have newok : bytesAt q.M (adr (q.C + 32 * p)) 32 = dg := by
    rw [← hcap p hpK, ← same, nodeAt_dig hn]
  refine ⟨j + 1, by omega, by omega, ⟨?_, ?_, ?_, ?_, ?_, fun j' h' hj' => ?_⟩⟩
  · show (run [addi r6 40] u2).mem.byte = Bf
    rw [show (run [addi r6 40] u2).mem = u2.mem by asm [], m2, m1, I.mem]
  · show (run [addi r6 40] u2).mem.rd = rd0
    rw [show (run [addi r6 40] u2).mem = u2.mem by asm [], m2, m1, I.rd]
  · rw [show (run [addi r6 40] u2).reg 6 = u2.reg 6 + 40 by asm [], k2 6 (by decide) (by decide), hr6,
      show (40 : UInt64) = adr 40 from rfl, adr_add]; congr 1
  · rw [show (run [addi r6 40] u2).reg 7 = u2.reg 7 by asm [], k2 7 (by decide) (by decide), mergeC1_keep _ 7 (by decide), I.r7]
  · rw [show (run [addi r6 40] u2).reg 8 = u2.reg 8 by asm [], k2 8 (by decide) (by decide), mergeC1_keep _ 8 (by decide), I.r8]
  · rcases Nat.lt_or_ge j' j with hlt | hge
    · exact I.ok j' h' hlt
    · obtain rfl : j' = j := by omega
      rw [hp]; exact newok

theorem seg_chunks (M : Bytes) (P0 n : Nat) :
    seg (fun k => bytesAt M (adr (P0 + 32 * k)) 32) 0 n = chunks M P0 n := by
  unfold seg chunks
  exact List.map_congr_left fun j _ => by rw [Nat.zero_add]

/-- **`fMerge`**: the row of `c0` nodes at `r1` (each its place and its digest, the row ending at `r2`), whose places are below
`2^(m + K)`, climbs `r3 = m` levels together (`Dsig.LastProof.Multiproof.levels`) by the siblings read from `pool` on; the run goes on only
where every node it comes to is the 32 bytes of its place in the commitment at `r4`; `pool` is then past the siblings read. Only the
stack, the row's room, the slices and `pool` change. -/
theorem mergeF_spec {fs : List Code} {D n : Nat} {s t : St} (h : Exec fs D mergeF s n t) {N0 c0 m C P0 K : Nat}
    (h1 : s.reg 1 = adr N0) (h2 : s.reg 2 = adr (N0 + 40 * c0)) (h3 : s.reg 3 = adr m) (h4 : s.reg 4 = adr C)
    (hpool : get64 s.mem.byte (adr pool) = adr P0) (hF : 0x200000018 ≤ (s.reg 10).toNat ∧ (s.reg 10).toNat ≤ 0x300000000)
    (hrej : ¬ s.mem.reads rejectAt 8) (hc0 : 1 ≤ c0) (hN : heap + 128 ≤ N0) (hNP : N0 + 40 * (c0 + 1) ≤ P0)
    (hP : P0 + 32 * (c0 * m) ≤ 2 ^ 64) (hmK : m + K ≤ 58) (hpl : ∀ j, j < c0 → (get64 s.mem.byte (adr (N0 + 40 * j))).toNat < 2 ^ (m + K))
    (hC : C + 32 * 2 ^ K ≤ 0x200000000 ∨ N0 + 40 * (c0 + 1) ≤ C ∧ C + 32 * 2 ^ K ≤ 2 ^ 64) :
    ∃ used top, used ≤ c0 * m ∧ levels node2 m ((List.range c0).map (nodeAt s.mem.byte N0)) (chunks s.mem.byte P0 used) = some (top, []) ∧
      (∀ p ∈ top, p.1 < 2 ^ K ∧ bytesAt s.mem.byte (adr (C + 32 * p.1)) 32 = p.2) ∧
      get64 t.mem.byte (adr pool) = adr (P0 + 32 * used) ∧
      ∀ z, ¬ InStack z → ¬ Within N0 (40 * (c0 + 1)) z → ¬ Within slices 32 z → ¬ Within pool 8 z → t.mem.byte z = s.mem.byte z := by
  let q : MP := ⟨s.mem.byte, N0, P0, C, c0, s.reg 10⟩
  have eN : q.N0 = N0 := rfl
  have eP : q.P0 = P0 := rfl
  have eC : q.C = C := rfl
  have ec : q.c0 = c0 := rfl
  have hm : m < 2 ^ 32 := by omega
  have ok : q.Ok m := ⟨hF, hN, hNP, hP, hm⟩
  have hb : N0 + 40 * (c0 + 1) ≤ 2 ^ 64 := by omega
  let R0 := (List.range c0).map (nodeAt s.mem.byte N0)
  have hR0 : R0.length = c0 := by simp [R0]
  let TOP := (levelsS node2 q.sib m R0 0).1
  let KTOT := (levelsS node2 q.sib m R0 0).2
  obtain ⟨pa, pb, pc, pd⟩ := levelsS_props node2 q.sib m R0 0
  have hKT : KTOT ≤ q.c0 * m := by
    show (levelsS node2 q.sib m R0 0).2 ≤ c0 * m
    rw [hR0] at pa; rw [Nat.mul_comm]; omega
  have hpl0 : ∀ p ∈ R0, p.1 < 2 ^ (m + K) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact hpl j (List.mem_range.mp hj)
  have h63 : 2 ^ (m + K) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [mergeF_eq] at h
  obtain ⟨u1, _, _, x1, x2, -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops x1 (fun k e => by cases e)
  obtain ⟨u2, _, _, x3, x4, -⟩ := exec_seq x2
  obtain ⟨u3, _, _, x5, x6, -⟩ := exec_seq x4
  obtain ⟨-, rfl⟩ := exec_ops x5 (fun k e => by cases e)
  -- the frame's slots and the slices' lengths
  have stkA : ∀ z, ¬ InStack z → frame3 s z = s.mem.byte z := by
    intro z hz
    unfold frame3
    rw [put64_slot_out _ hF (.inr (.inr rfl)) _ hz, put64_slot_out _ hF (.inr (.inl rfl)) _ hz, put64_slot_out _ hF (.inl rfl) _ hz]
  have memA : ∀ z, ¬ InStack z → ¬ Within slices 32 z → (run mergeA s).mem.byte z = s.mem.byte z := by
    intro z h1 h2
    rw [mergeA_mem, put64_slices _ (by simp) _ h2, put64_slices _ (by simp) _ h2, stkA z h1]
  have slotA : ∀ c : UInt64, (c = 0xfffffffffffffff8 ∨ c = 0xfffffffffffffff0 ∨ c = 0xffffffffffffffe8) →
      get64 (run mergeA s).mem.byte (s.reg 10 + c) = get64 (frame3 s) (s.reg 10 + c) := by
    intro c hc
    rw [mergeA_mem]
    exact get64_congr fun i hi => by
      have ns : ¬ Within slices 32 (s.reg 10 + c + i) := fun w =>
        slices_not_stack w (slot_stack hF hc (by rw [show s.reg 10 + c + i - (s.reg 10 + c) = i by grind]; exact hi))
      rw [put64_slices _ (by simp) _ ns, put64_slices _ (by simp) _ ns]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, -⟩ := far_slots
  have I0 : LevelInv q m TOP KTOT 0 R0 0 (run mergeA s) := by
    refine ⟨by rw [mergeA_r8, h3]; rfl, ?_, mergeA_fp s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hR0]; exact Nat.le_refl _, ?_, by simp [TOP, KTOT], Nat.zero_le _, ?_⟩
    · rw [mergeA_r9, show (0x300000060 : UInt64) = adr pool by decide,
        get64_kept (fun z hz => stkA z (within_stack hz (.inl (by decide)) (by decide))) (by decide), hpool]
      rfl
    · rw [slotA _ (.inl rfl), frame3, get64_put64_slot _ _ _ _ _ (by decide), get64_put64_slot _ _ _ _ _ (by decide), get64_put64,
        h2, hR0]
    · rw [slotA _ (.inr (.inl rfl)), frame3, get64_put64_slot _ _ _ _ _ (by decide), get64_put64, h4]
    · rw [slotA _ (.inr (.inr rfl)), frame3, get64_put64, h1]
    · rw [mergeA_mem, get64_put64_far f7, get64_put64]
    · rw [mergeA_mem, get64_put64]
    · intro j hj
      rw [nodeAt_kept (B := s.mem.byte) (fun z hz => memA z
        (within_stack hz (.inl (by unfold heap at hN; omega)) (by rw [hR0] at hj; omega))
        (within_apart (Or.inr (by unfold slices heap at *; omega)) (by rw [hR0] at hj; omega) (by decide) hz))
        (by rw [hR0] at hj; omega)]
      simp only [R0, List.getElem_map, List.getElem_range]
      rfl
    · intro h0; rw [List.eq_nil_iff_length_eq_zero, hR0] at h0; omega
    · intro p hp; exact Nat.lt_of_lt_of_le (hpl0 p hp) h63
    · intro z h1 h2 h3; exact memA z h1 h3
  -- the levels
  have hlv : ∃ R k, LevelInv q m TOP KTOT m R k u2 := by
    cases x3 with
    | skip e =>
      rw [holds_eq_zero, mergeA_r8, h3] at e
      have : m = 0 := (adr_eq0 (by omega)).mp (by simpa using e)
      exact ⟨R0, 0, by rw [this]; rw [this] at I0; exact I0⟩
    | enter e r =>
      rw [holds_eq_zero, mergeA_r8, h3] at e
      have e : m ≠ 0 := fun h => by subst h; simp at e
      exact every_loop (Q := fun u => ∃ R k, LevelInv q m TOP KTOT m R k u) (merge_level ok hKT)
        (fun u ⟨l, R, k, _, J⟩ c => by
          rw [holds_ne_zero, J.r8] at c
          refine ⟨l, R, k, Nat.lt_of_not_le fun hc => ?_, J⟩
          rw [show m - l = 0 by omega] at c; simp at c)
        (fun u ⟨l, R, k, _, J⟩ c => by
          rw [holds_ne_zero, J.r8] at c
          have : m - l = 0 := (adr_eq0 (by omega)).mp (by simpa using c)
          have hlm : l = m := by have := J.lm; omega
          subst hlm
          exact ⟨R, k, J⟩)
        D _ _ u2 r ⟨0, R0, 0, by omega, I0⟩
  obtain ⟨R, k, J⟩ := hlv
  have hgoal := J.goal
  rw [Nat.sub_self] at hgoal
  simp only [levelsS, Prod.mk.injEq] at hgoal
  obtain ⟨hRT, hkT⟩ := hgoal
  -- the pool's end, and the bytes the check reads
  obtain ⟨b1, b6, b7, b8⟩ := mergeB_facts u2
  have pw : (0x300000060 : UInt64) = adr pool := by decide
  rw [J.r9, pw, hkT] at b1
  rw [J.r9, J.fp, pw, hkT] at b6 b7 b8
  have poolOut : ∀ z, ¬ Within pool 8 z → put64 u2.mem.byte (adr pool) (adr (q.P0 + 32 * KTOT)) z = u2.mem.byte z :=
    fun z hz => put64_out _ _ hz
  have stkB : ∀ z, InStack z → put64 u2.mem.byte (adr pool) (adr (q.P0 + 32 * KTOT)) z = u2.mem.byte z :=
    fun z hz => poolOut z (fun w => within_stack w (.inl (by decide)) (by decide) hz)
  have hTl : 1 ≤ TOP.length := by rw [← hRT]; exact List.length_pos_iff.mpr J.ne
  have hTc : TOP.length ≤ c0 := by rw [← hRT]; exact J.len
  have hK58 : K ≤ 58 := by omega
  have hCb : C + 32 * 2 ^ K ≤ 2 ^ 64 := by rcases hC with h | ⟨_, h⟩ <;> omega
  have I1 : CheckInv q (put64 u2.mem.byte (adr pool) (adr (q.P0 + 32 * KTOT))) s.mem.rd TOP 0 (run mergeB u2) := by
    refine ⟨b1, ?_, ?_, ?_, ?_, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    · rw [show (run mergeB u2).mem.rd = u2.mem.rd from run_rd _ _, show u2.mem.rd = (run mergeA s).mem.rd from runs_rd x3,
        show (run mergeA s).mem.rd = s.mem.rd from run_rd _ _]
    · rw [b6, get64_slot_kept hF (.inr (.inr rfl)) stkB, J.s24]; rfl
    · rw [b7, get64_slot_kept hF (.inl rfl) stkB, J.s8, hRT]
    · rw [b8, get64_slot_kept hF (.inr (.inl rfl)) stkB, J.s16]
  have hcapB : ∀ p, p < 2 ^ K → bytesAt (put64 u2.mem.byte (adr pool) (adr (q.P0 + 32 * KTOT))) (adr (q.C + 32 * p)) 32 =
      bytesAt q.M (adr (q.C + 32 * p)) 32 := by
    intro p hp
    have hp32 : 32 * p + 32 ≤ 32 * 2 ^ K := by omega
    refine bytesAt_kept (fun z hz => ?_) (by show C + 32 * p + 32 ≤ 2 ^ 64; omega)
    have hz' : Within C (32 * 2 ^ K) z := within_in ⟨by show C ≤ C + 32 * p; omega, by show C + 32 * p + 32 ≤ C + 32 * 2 ^ K; omega⟩
      hCb hz
    rw [poolOut z (within_apart (by unfold pool heap at *; rcases hC with h | ⟨h, _⟩ <;> omega) hCb (by decide) hz')]
    refine J.frame z (within_stack hz' (by unfold heap at hN; rcases hC with h | ⟨h, _⟩ <;> omega) hCb)
      (within_apart (by show C + 32 * 2 ^ K ≤ N0 ∨ N0 + 40 * (c0 + 1) ≤ C; unfold heap at hN; rcases hC with h | ⟨h, _⟩ <;> omega) hCb hb hz')
      (within_apart (by unfold slices heap at *; rcases hC with h | ⟨h, _⟩ <;> omega) hCb (by decide) hz')
  have hTp : ∀ p ∈ TOP, p.1 < 2 ^ K := by
    intro p hp
    obtain ⟨r, hr, e⟩ := pd p hp
    rw [e]
    exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hpl0 r hr)
  have hnodesB : ∀ j (h : j < TOP.length), nodeAt (put64 u2.mem.byte (adr pool) (adr (q.P0 + 32 * KTOT))) q.N0 j = TOP[j] := by
    intro j hj
    rw [nodeAt_kept (B := u2.mem.byte) (fun z hz => poolOut z (within_apart (Or.inr (by unfold pool heap at *; omega)) (by omega)
      (by decide) hz)) (by omega)]
    have := J.nodes j (by rw [hRT]; exact hj)
    simp only [hRT] at this
    exact this
  have hrej0 : ¬ ∀ i : UInt64, i < 8 → s.mem.rd (rejectAt + i) := hrej
  obtain ⟨j, J2⟩ := every_loop (Q := fun u => ∃ j, j = TOP.length ∧ CheckInv q _ s.mem.rd TOP j u)
    (merge_check (by omega) hCb hK58 hrej0 hnodesB hTp hcapB)
    (fun u ⟨j, _, _, I⟩ c => by
      rw [holds_lt_reg, I.r6, I.r7, decide_eq_true_eq, adr_lt_iff (by omega) (by omega)] at c
      exact ⟨j, by omega, I⟩)
    (fun u ⟨j, hj, _, I⟩ c => by
      rw [holds_lt_reg, I.r6, I.r7, decide_eq_false_iff_not, adr_lt_iff (by omega) (by omega)] at c
      exact ⟨j, by omega, I⟩)
    D _ _ t x6 ⟨0, by omega, I1⟩
  obtain ⟨hjT, I2⟩ := J2
  have hlev := (levelsS_levels node2 q.sib m R0 0 []).2
  rw [Nat.sub_zero, List.append_nil] at hlev
  refine ⟨KTOT, TOP, hKT, ?_, fun p hp => ⟨hTp p hp, ?_⟩, ?_, fun z h1 h2 h3 h4 => ?_⟩
  · rw [← seg_chunks]; exact hlev
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact I2.ok i hi (by omega)
  · rw [I2.mem, get64_put64]
  · rw [I2.mem, poolOut z h4]; exact J.frame z h1 h2 h3

#assert_std_axioms mergeF_spec

end SolanaLift.LastProof

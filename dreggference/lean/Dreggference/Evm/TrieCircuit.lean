-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.StateTrie
import Dreggference.Evm.TrieKeccak
import Dreggference.Evm.LowerBase

/-!
# Merkle-Patricia node encodings in the circuit
-/

namespace Dreggference.Evm.TrieCircuit
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKeccak
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak
set_option autoImplicit false

/-! ## Minimal big-endian bytes of a word -/

theorem exists_snoc {bs : Raw} (h : bs ≠ []) : ∃ xs b, bs = xs ++ [b] :=
  ⟨bs.dropLast, bs.getLast h, (List.dropLast_concat_getLast h).symm⟩

theorem getD_snoc_lt (xs : Raw) (b : UInt8) {i : Nat} (h : i < xs.length) :
    (xs ++ [b]).getD i 0 = xs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_last (xs : Raw) (b : UInt8) : (xs ++ [b]).getD xs.length 0 = b := by
  simp [List.getD_eq_getElem?_getD]

theorem big_snoc (xs : Raw) (b : UInt8) : Osaka.big (xs ++ [b]) = 256 * Osaka.big xs + b.toNat :=
  big_append_one xs b

/-- A byte string whose byte `i` is digit `k - 1 - i` of `n` in base 256 reads back as `n`. -/
theorem big_of_getD : ∀ (k n : Nat) (bs : Raw), bs.length = k → n < 256 ^ k →
    (∀ i, i < k → (bs.getD i 0).toNat = n / 256 ^ (k - 1 - i) % 256) → Osaka.big bs = n
  | 0, n, bs, hl, hn, _ => by
    rw [List.length_eq_zero_iff] at hl; subst hl; simp at hn; subst hn; rfl
  | k + 1, n, bs, hl, hn, hb => by
    obtain ⟨xs, b, rfl⟩ := exists_snoc (bs := bs) (by intro h; subst h; simp at hl)
    simp only [List.length_append, List.length_singleton] at hl
    have hxs : Osaka.big xs = n / 256 := by
      refine big_of_getD k (n / 256) xs (by omega) (by rw [Nat.pow_succ] at hn; omega) ?_
      intro i hi
      have := hb i (by omega)
      rw [getD_snoc_lt _ _ (by omega)] at this
      rw [this, show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, Nat.pow_succ, Nat.mul_comm,
        ← Nat.div_div_eq_div_mul]
    have hlast := hb k (by omega)
    rw [show k = xs.length by omega, getD_snoc_last, show xs.length + 1 - 1 - xs.length = 0 by omega]
      at hlast
    simp at hlast
    rw [big_snoc, hxs, hlast]; omega

theorem big_toBytes (x : Jaune.U256) : Osaka.big x.toBytes = x.toNat := by
  refine big_of_getD 32 x.toNat x.toBytes (Jaune.U256.length_toBytes x) ?_ ?_
  · have h1 : x.toNat < 2 ^ 256 := by
      have := Jaune.U256.toNat_getD_toBytes x 0
      exact Jaune.U256.toNat_lt x
    simpa using h1
  · intro i hi
    rw [Jaune.U256.toNat_getD_toBytes, ite_eq_left hi, Nat.shiftRight_eq_div_pow,
      show 248 - 8 * i = 8 * (32 - 1 - i) by omega, Nat.pow_mul]

theorem big_zeros_append : ∀ (k : Nat) (bs : Raw), Osaka.big (List.replicate k 0 ++ bs) = Osaka.big bs
  | 0, bs => rfl
  | k + 1, bs => by
    simp only [List.replicate_succ, List.cons_append, Osaka.big, List.foldl_cons]
    have := big_zeros_append k bs
    simpa [Osaka.big] using this

/-- A byte string without a leading zero is the minimal big-endian bytes of its value. -/
theorem beBytes_big : ∀ (n : Nat) (bs : Raw), bs.length = n → bs ≠ [] → bs.headD 0 ≠ 0 →
    beBytes (Osaka.big bs) = bs
  | 0, bs, hl, h, _ => by rw [List.length_eq_zero_iff] at hl; exact absurd hl h
  | n + 1, bs, hl, h, hh => by
    obtain ⟨xs, b, rfl⟩ := exists_snoc h
    simp only [List.length_append, List.length_singleton] at hl
    have hb := UInt8.toNat_lt b
    rw [big_snoc]
    by_cases hx : xs = []
    · subst hx
      simp only [List.nil_append, List.headD_cons] at hh
      have hb0 : b.toNat ≠ 0 := fun h => hh (UInt8.toNat_inj.mp (by simpa using h))
      have : Osaka.big ([] : Raw) = 0 := rfl
      rw [this, beBytes, dite_eq_right (by omega)]
      rw [show (256 * 0 + b.toNat) / 256 = 0 by omega, show (256 * 0 + b.toNat) % 256 = b.toNat by omega,
        beBytes, dite_eq_left rfl]
      simp
    · have hh' : xs.headD 0 ≠ 0 := by
        obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hx
        simpa using hh
      have ih := beBytes_big n xs (by omega) hx hh'
      have hpos : 0 < Osaka.big xs := by
        rcases Nat.eq_zero_or_pos (Osaka.big xs) with h0 | h0
        · rw [h0] at ih; rw [← ih] at hx; simp [beBytes] at hx
        · exact h0
      rw [beBytes, dite_eq_right (by omega)]
      rw [show (256 * Osaka.big xs + b.toNat) / 256 = Osaka.big xs by omega,
        show (256 * Osaka.big xs + b.toNat) % 256 = b.toNat by omega, ih]
      simp

/-- **A word's minimal bytes from its 32 big-endian bytes.** When the first `32 - L` bytes are
zero and the next is not, the last `L` bytes are `beBytes` of the word. -/
theorem beBytes_toBytes (x : Jaune.U256) (L : Nat) (hL1 : 1 ≤ L) (hL : L ≤ 32)
    (hz : ∀ i, i < 32 - L → x.toBytes.getD i 0 = 0) (hnz : x.toBytes.getD (32 - L) 0 ≠ 0) :
    beBytes x.toNat = x.toBytes.drop (32 - L) := by
  have hsplit : x.toBytes = List.replicate (32 - L) 0 ++ x.toBytes.drop (32 - L) := by
    have e := (List.take_append_drop (32 - L) x.toBytes).symm
    refine e.trans (congrArg (· ++ _) ?_)
    apply List.ext_getElem (by simp [Jaune.U256.length_toBytes])
    intro i h1 h2
    simp only [List.length_take, Jaune.U256.length_toBytes] at h1
    have := hz i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [Jaune.U256.length_toBytes]; omega)] at this
    simp only [List.getElem_take, List.getElem_replicate]
    simpa using this
  have hb : Osaka.big x.toBytes = Osaka.big (List.drop (32 - L) x.toBytes) :=
    (congrArg Osaka.big hsplit).trans (big_zeros_append _ _)
  rw [← big_toBytes, hb]
  apply beBytes_big _ _ rfl
  · intro h; have := congrArg List.length h; simp [Jaune.U256.length_toBytes] at this; omega
  · rw [List.headD_eq_head?_getD, List.head?_drop, ← List.getD_eq_getElem?_getD]; exact hnz


/-! ## Segments: an encoding as constants and runs of witness words -/

/-- A piece of a message: constant bytes, or the bytes `s ..< s + m` of the little-endian
bytes of the words `ws` laid end to end. -/
inductive Seg where
  | c (bs : List UInt8)
  | r (ws : List Nat) (s m : Nat)
  deriving Repr, Inhabited

def wordBytes (w : Nat → BitVec 64) (ws : List Nat) : List UInt8 := (ws.map w).flatMap le8

def Seg.len : Seg → Nat
  | .c bs => bs.length
  | .r _ _ m => m

def Seg.eval (w : Nat → BitVec 64) : Seg → List UInt8
  | .c bs => bs
  | .r ws s m => ((wordBytes w ws).drop s).take m

/-- A run's words hold zero outside the bytes it takes, and it starts at or after byte `s` of
the message. -/
def Seg.Ok (w : Nat → BitVec 64) (pos : Nat) : Seg → Prop
  | .c _ => True
  | .r ws s m => s ≤ pos ∧ s + m ≤ 8 * ws.length ∧
      ∀ j, (j < s ∨ s + m ≤ j) → (wordBytes w ws).getD j 0 = 0

/-- Words placed from byte `b` on, 8 bytes apart. -/
def runPl (b : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => (b, x) :: runPl (b + 8) xs

/-- The layout of segments starting at message byte `pos`: constants relative to `pos`,
placements at absolute offsets. -/
def segLay (pos : Nat) : List Seg → Lay
  | [] => ⟨[], []⟩
  | .c bs :: rest =>
    let L := segLay (pos + bs.length) rest
    ⟨bs ++ L.cs, L.pl⟩
  | .r ws s m :: rest =>
    let L := segLay (pos + m) rest
    ⟨List.replicate m 0 ++ L.cs, runPl (pos - s) ws ++ L.pl⟩

def segsLen : List Seg → Nat
  | [] => 0
  | g :: gs => g.len + segsLen gs

def segsOk (w : Nat → BitVec 64) : Nat → List Seg → Prop
  | _, [] => True
  | pos, g :: gs => g.Ok w pos ∧ segsOk w (pos + g.len) gs

theorem placed_append (w : Nat → BitVec 64) (A B : List (Nat × Nat)) (p : Nat) :
    placed w (A ++ B) p = placed w A p ^^^ placed w B p := by
  unfold placed
  rw [List.foldl_append, foldl_xor_u8]

theorem placed_cons (w : Nat → BitVec 64) (o x : Nat) (B : List (Nat × Nat)) (p : Nat) :
    placed w ((o, x) :: B) p =
      (if o ≤ p ∧ p < o + 8 then byteOf (w x) (p - o) else 0) ^^^ placed w B p := by
  unfold placed
  rw [List.foldl_cons, foldl_xor_u8]
  simp

theorem placed_nil (w : Nat → BitVec 64) (p : Nat) : placed w [] p = 0 := rfl

theorem wordBytes_cons (w : Nat → BitVec 64) (x : Nat) (xs : List Nat) :
    wordBytes w (x :: xs) = le8 (w x) ++ wordBytes w xs := by
  simp [wordBytes]

theorem wordBytes_length (w : Nat → BitVec 64) (xs : List Nat) :
    (wordBytes w xs).length = 8 * xs.length := by
  unfold wordBytes; rw [flatMap_le8_length, List.length_map]

theorem getD_append_lt {A B : List UInt8} {i : Nat} (h : i < A.length) :
    (A ++ B).getD i 0 = A.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_ge {A B : List UInt8} {i : Nat} (h : A.length ≤ i) :
    (A ++ B).getD i 0 = B.getD (i - A.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- Placed words of a run read as the run's bytes. -/
theorem placed_runPl (w : Nat → BitVec 64) : ∀ (xs : List Nat) (b p : Nat),
    placed w (runPl b xs) p = if b ≤ p then (wordBytes w xs).getD (p - b) 0 else 0
  | [], b, p => by simp [runPl, placed_nil, wordBytes]
  | x :: xs, b, p => by
    rw [runPl, placed_cons, placed_runPl w xs (b + 8) p, wordBytes_cons]
    by_cases h1 : b ≤ p
    · rw [ite_eq_left h1]
      by_cases h2 : p < b + 8
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_right (by omega), UInt8.xor_zero,
          getD_append_lt (by simp [le8]; omega), ← byteAt_eq_getD, byteAt_le8 _ _ (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), UInt8.zero_xor,
          getD_append_ge (by simp [le8]; omega)]
        congr 1
    · rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega), UInt8.zero_xor]

/-- **Segments lay out their message.** If every run is `Ok`, byte `p` of the layout is byte
`p - pos` of the segments' bytes, and zero before `pos` and past their end. -/
theorem segLay_byte (w : Nat → BitVec 64) : ∀ (gs : List Seg) (pos : Nat), segsOk w pos gs →
    ∀ p, (if pos ≤ p then byteAt (segLay pos gs).cs (p - pos) else 0) ^^^ placed w (segLay pos gs).pl p =
      if pos ≤ p then ((gs.flatMap (Seg.eval w)).getD (p - pos) 0) else 0
  | [], pos, _, p => by
    simp only [segLay, placed_nil, UInt8.xor_zero, List.flatMap_nil]
    split <;> simp [byteAt]
  | .c bs :: gs, pos, hok, p => by
    have ih := segLay_byte w gs (pos + bs.length) hok.2 p
    simp only [segLay, List.flatMap_cons, Seg.eval]
    by_cases h1 : pos ≤ p
    · rw [ite_eq_left h1, ite_eq_left h1, byteAt_append]
      by_cases h2 : p - pos < bs.length
      · rw [ite_eq_left h2, getD_append_lt h2, ← byteAt_eq_getD]
        have hp : ¬ pos + bs.length ≤ p := by omega
        rw [ite_eq_right hp, ite_eq_right hp, UInt8.zero_xor] at ih
        rw [ih, UInt8.xor_zero]
      · rw [ite_eq_right h2, getD_append_ge (by omega)]
        have hp : pos + bs.length ≤ p := by omega
        rw [ite_eq_left hp, ite_eq_left hp] at ih
        rw [show p - pos - bs.length = p - (pos + bs.length) by omega, ih]
    · rw [ite_eq_right h1, ite_eq_right h1, UInt8.zero_xor]
      have hp : ¬ pos + bs.length ≤ p := by omega
      rw [ite_eq_right hp, ite_eq_right hp, UInt8.zero_xor] at ih
      exact ih
  | .r ws s m :: gs, pos, hok, p => by
    obtain ⟨⟨hs, hsm, hz⟩, hrest⟩ := hok
    have ih := segLay_byte w gs (pos + m) hrest p
    simp only [segLay, List.flatMap_cons, Seg.eval]
    rw [placed_append, placed_runPl]
    have hrun : (if pos - s ≤ p then (wordBytes w ws).getD (p - (pos - s)) 0 else 0) =
        if pos ≤ p ∧ p < pos + m then (wordBytes w ws).getD (p - (pos - s)) 0 else 0 := by
      by_cases h1 : pos - s ≤ p
      · rw [ite_eq_left h1]
        by_cases h2 : pos ≤ p ∧ p < pos + m
        · rw [ite_eq_left h2]
        · rw [ite_eq_right h2]; exact hz _ (by omega)
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
    rw [hrun]
    have hlen : (((wordBytes w ws).drop s).take m).length = m := by
      simp [wordBytes_length]; omega
    have hrl : (List.replicate m (0 : UInt8)).length = m := List.length_replicate
    by_cases h1 : pos ≤ p
    · rw [ite_eq_left h1, ite_eq_left h1, byteAt_append, hrl]
      by_cases h2 : p - pos < m
      · rw [ite_eq_left h2, getD_append_lt (by rw [hlen]; exact h2), ite_eq_left ⟨h1, by omega⟩]
        have hp : ¬ pos + m ≤ p := by omega
        rw [ite_eq_right hp, ite_eq_right hp, UInt8.zero_xor] at ih
        rw [ih, UInt8.xor_zero, byteAt_eq_getD (List.replicate m 0)]
        have hr0 : (List.replicate m (0 : UInt8)).getD (p - pos) 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, h2]
        rw [hr0, UInt8.zero_xor]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left h2, List.getElem?_drop]
        rw [show s + (p - pos) = p - (pos - s) by omega]
      · rw [ite_eq_right h2, getD_append_ge (by rw [hlen]; omega), ite_eq_right (by omega),
          UInt8.zero_xor, hlen]
        have hp : pos + m ≤ p := by omega
        rw [ite_eq_left hp, ite_eq_left hp] at ih
        rw [show p - pos - m = p - (pos + m) by omega, ih]
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (by omega), UInt8.zero_xor, UInt8.zero_xor]
      have hp : ¬ pos + m ≤ p := by omega
      rw [ite_eq_right hp, ite_eq_right hp, UInt8.zero_xor] at ih
      exact ih

theorem segLay_spells (w : Nat → BitVec 64) (gs : List Seg) (hok : segsOk w 0 gs) :
    ∀ p, (segLay 0 gs).byte w p = (gs.flatMap (Seg.eval w)).getD p 0 := by
  intro p
  have := segLay_byte w gs 0 hok p
  simp only [Nat.zero_le, ite_true, Nat.sub_zero] at this
  exact this


theorem segsLen_append : ∀ (A B : List Seg), segsLen (A ++ B) = segsLen A + segsLen B
  | [], B => by simp [segsLen]
  | g :: A, B => by simp only [List.cons_append, segsLen, segsLen_append A B]; omega

theorem segsOk_append (w : Nat → BitVec 64) : ∀ (A B : List Seg) (pos : Nat),
    segsOk w pos (A ++ B) ↔ segsOk w pos A ∧ segsOk w (pos + segsLen A) B
  | [], B, pos => by simp [segsOk, segsLen]
  | g :: A, B, pos => by
    simp only [List.cons_append, segsOk, segsLen_append, segsLen, segsOk_append w A B]
    rw [show pos + (g.len + segsLen A) = pos + g.len + segsLen A by omega]
    exact and_assoc.symm

theorem eval_length (w : Nat → BitVec 64) : ∀ (gs : List Seg) (pos : Nat), segsOk w pos gs →
    (gs.flatMap (Seg.eval w)).length = segsLen gs
  | [], _, _ => rfl
  | .c bs :: gs, pos, h => by
    simp only [List.flatMap_cons, List.length_append, Seg.eval, segsLen, Seg.len,
      eval_length w gs _ h.2]
  | .r ws s m :: gs, pos, h => by
    simp only [List.flatMap_cons, List.length_append, Seg.eval, segsLen, Seg.len,
      eval_length w gs _ h.2, List.length_take, List.length_drop, wordBytes_length]
    have := h.1.2.1; omega

/-! ## An opened path as segments -/

/-- A hashed child reference: `0xa0` and the 32 digest bytes held by `ws`. -/
def hashRef (ws : List Nat) : List Seg := [.c [0xa0], .r ws 0 32]

/-- An RLP list over the bytes of `body`. -/
def listSegs (body : List Seg) : List Seg := .c (rlpHeader 192 (segsLen body)) :: body

theorem hashRef_ok (w : Nat → BitVec 64) (ws : List Nat) (hl : ws.length = 4) (pos : Nat) :
    segsOk w pos (hashRef ws) := by
  refine ⟨trivial, ⟨Nat.zero_le _, by omega, fun j hj => ?_⟩, trivial⟩
  rcases hj with hj | hj
  · omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wordBytes_length, hl]; omega)]; rfl

theorem hashRef_eval (w : Nat → BitVec 64) (ws : List Nat) (hl : ws.length = 4) :
    (hashRef ws).flatMap (Seg.eval w) = rlpBytes (wordBytes w ws) := by
  have h32 : (wordBytes w ws).length = 32 := by rw [wordBytes_length, hl]
  simp only [hashRef, List.flatMap_cons, List.flatMap_nil, Seg.eval, List.drop_zero, List.append_nil]
  rw [List.take_of_length_le (by omega)]
  simp [rlpBytes, h32, rlpHeader]

theorem listSegs_eval (w : Nat → BitVec 64) (body : List Seg) (pos : Nat) (hok : segsOk w pos body)
    (items : List Raw) (h : body.flatMap (Seg.eval w) = items.flatten) :
    (listSegs body).flatMap (Seg.eval w) = rlpList items := by
  simp only [listSegs, List.flatMap_cons, Seg.eval, rlpList, h]
  rw [← eval_length w body pos hok, h]

theorem listSegs_ok (w : Nat → BitVec 64) (body : List Seg) (pos : Nat)
    (hok : segsOk w (pos + (rlpHeader 192 (segsLen body)).length) body) :
    segsOk w pos (listSegs body) :=
  ⟨trivial, hok⟩

/-- One level of an opened path: an extension with its path, or a branch whose child `idx` is
opened and whose other children are hashed stubs (`kids j`) or empty. -/
inductive Level where
  | branch (idx : Nat) (kids : List Bool)
  | ext (path : List Nat)
  deriving Repr, Inhabited, DecidableEq

/-- The witness words of the stub at level `d`, child `j`. -/
def stubWs (sb d j : Nat) : List Nat := (List.range 4).map (sb + 64 * d + 4 * j + ·)

theorem stubWs_length (sb d j : Nat) : (stubWs sb d j).length = 4 := by simp [stubWs]

/-- The stub digest at level `d`, child `j`. -/
def stubDig (w : Nat → BitVec 64) (sb d j : Nat) : Raw := wordBytes w (stubWs sb d j)

def kidNode (w : Nat → BitVec 64) (sb d i : Nat) (ks : List Bool) (below : Node) (j : Nat) : Node :=
  if j = i then below else if ks.getD j false then .stub (rlpBytes (stubDig w sb d j)) else .empty

/-- The opened path above a bottom node `n`, its stubs read from the witness. -/
def build (w : Nat → BitVec 64) (sb : Nat) : Nat → List Level → Node → Node
  | _, [], n => n
  | d, .ext p :: ls, n => .ext p (build w sb (d + 1) ls n)
  | d, .branch i ks :: ls, n => .branch ((List.range 16).map (kidNode w sb d i ks (build w sb (d + 1) ls n)))

def kidSegs (sb d i : Nat) (ks : List Bool) (below : List Nat) (j : Nat) : List Seg :=
  if j = i then hashRef below else if ks.getD j false then hashRef (stubWs sb d j) else [.c [0x80]]

def levelSegs (sb d : Nat) (below : List Nat) : Level → List Seg
  | .ext p => listSegs ([.c (rlpBytes (hp p false))] ++ hashRef below)
  | .branch i ks => listSegs (((List.range 16).flatMap (kidSegs sb d i ks below)) ++ [.c [0x80]])

theorem flatMap_range_congr {α : Type} (f g : Nat → List α) : ∀ (n : Nat), (∀ j, j < n → f j = g j) →
    (List.range n).flatMap f = (List.range n).flatMap g
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append,
      flatMap_range_congr f g n (fun j hj => h j (by omega))]
    simp [h n (by omega)]

theorem flatMap_range_assoc {α β : Type} (f : Nat → List α) (g : α → List β) : ∀ n : Nat,
    ((List.range n).flatMap f).flatMap g = (List.range n).flatMap (fun j => (f j).flatMap g)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_append,
      flatMap_range_assoc f g n]
    simp

theorem flatten_map {α β : Type} (f : α → List β) : ∀ L : List α, (L.map f).flatten = L.flatMap f
  | [] => rfl
  | a :: L => by simp [flatten_map f L]

theorem kidSegs_len (sb d i : Nat) (ks : List Bool) (below below' : List Nat) (sb' d' j : Nat) :
    segsLen (kidSegs sb d i ks below j) = segsLen (kidSegs sb' d' i ks below' j) := by
  unfold kidSegs hashRef; split
  · rfl
  · split <;> rfl

theorem segsLen_flatMap_range (f g : Nat → List Seg) (n : Nat) (h : ∀ j, segsLen (f j) = segsLen (g j)) :
    segsLen ((List.range n).flatMap f) = segsLen ((List.range n).flatMap g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, segsLen_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h n]

/-- The encoding length of a level, which does not depend on the words. -/
def levelLen (l : Level) : Nat := segsLen (levelSegs 0 0 [] l)

theorem levelSegs_len (sb d : Nat) (below : List Nat) (l : Level) :
    segsLen (levelSegs sb d below l) = levelLen l := by
  unfold levelLen
  cases l with
  | ext p => simp [levelSegs, listSegs, segsLen, hashRef, Seg.len]
  | branch i ks =>
    have h := segsLen_flatMap_range (kidSegs sb d i ks below) (kidSegs 0 0 i ks []) 16
      (fun j => kidSegs_len _ _ _ _ _ _ _ _ _)
    simp only [levelSegs, listSegs, segsLen, segsLen_append, h]

theorem kidSegs_ok (w : Nat → BitVec 64) (sb d i : Nat) (ks : List Bool) (below : List Nat)
    (hb : below.length = 4) (j pos : Nat) : segsOk w pos (kidSegs sb d i ks below j) := by
  unfold kidSegs; split
  · exact hashRef_ok w _ hb pos
  · split
    · exact hashRef_ok w _ (stubWs_length _ _ _) pos
    · exact ⟨trivial, trivial⟩

theorem flatMap_range_ok (w : Nat → BitVec 64) (f : Nat → List Seg) (hf : ∀ j pos, segsOk w pos (f j)) :
    ∀ n pos, segsOk w pos ((List.range n).flatMap f)
  | 0, _ => trivial
  | n + 1, pos => by
    rw [List.range_succ, List.flatMap_append, segsOk_append]
    exact ⟨flatMap_range_ok w f hf n pos, by simpa using hf n _⟩

theorem levelSegs_ok (w : Nat → BitVec 64) (sb d : Nat) (below : List Nat) (hb : below.length = 4)
    (l : Level) : segsOk w 0 (levelSegs sb d below l) := by
  cases l with
  | ext p =>
    refine listSegs_ok w _ _ ?_
    rw [segsOk_append]
    exact ⟨⟨trivial, trivial⟩, hashRef_ok w _ hb _⟩
  | branch i ks =>
    refine listSegs_ok w _ _ ?_
    rw [segsOk_append]
    exact ⟨flatMap_range_ok w _ (kidSegs_ok w sb d i ks below hb) 16 _, ⟨trivial, trivial⟩⟩

/-- A node with a hashed reference: its reference is the RLP string of its digest. -/
theorem childRef_hashed {c : Node} (hc : c.inner = true) (h32 : 32 ≤ c.enc.length) :
    childRef c c.enc = rlpBytes (kec c.enc) := by
  rw [childRef_inner hc]; unfold refOf; rw [ite_eq_right (by omega)]

theorem kidSegs_eval (w : Nat → BitVec 64) (sb d i : Nat) (ks : List Bool) (below : List Nat)
    (hb : below.length = 4) (c : Node) (hc : c.inner = true) (h32 : 32 ≤ c.enc.length)
    (hdig : wordBytes w below = kec c.enc) (j : Nat) :
    (kidSegs sb d i ks below j).flatMap (Seg.eval w) =
      childRef (kidNode w sb d i ks c j) (kidNode w sb d i ks c j).enc := by
  unfold kidSegs kidNode
  split
  · rw [hashRef_eval w _ hb, hdig, childRef_hashed hc h32]
  · split
    · rw [hashRef_eval w _ (stubWs_length _ _ _)]; rfl
    · simp [Seg.eval, childRef]

theorem levelSegs_eval (w : Nat → BitVec 64) (sb d : Nat) (below : List Nat) (hb : below.length = 4)
    (c : Node) (hc : c.inner = true) (h32 : 32 ≤ c.enc.length) (hdig : wordBytes w below = kec c.enc)
    (l : Level) :
    (levelSegs sb d below l).flatMap (Seg.eval w) = (build w sb d [l] c).enc := by
  cases l with
  | ext p =>
    simp only [levelSegs, build, Node.enc]
    refine listSegs_eval w _ 0 ?_ _ ?_
    · rw [segsOk_append]; exact ⟨⟨trivial, trivial⟩, hashRef_ok w _ hb _⟩
    · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil,
        hashRef_eval w _ hb, hdig, List.flatten_cons, List.flatten_nil]
      rw [← childRef_hashed hc h32]
  | branch i ks =>
    simp only [levelSegs, build, Node.enc]
    refine listSegs_eval w _ 0 ?_ _ ?_
    · rw [segsOk_append]
      exact ⟨flatMap_range_ok w _ (kidSegs_ok w sb d i ks below hb) 16 _, ⟨trivial, trivial⟩⟩
    · rw [List.flatMap_append, encKids_map, List.flatten_append, flatMap_range_assoc, List.map_map,
        flatten_map]
      simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil, List.flatten_cons,
        List.flatten_nil]
      congr 1
      exact flatMap_range_congr _ _ 16 fun j _ => kidSegs_eval w sb d i ks below hb c hc h32 hdig j


/-! ## The chain of digests up an opened path -/

theorem build_cons (w : Nat → BitVec 64) (sb d : Nat) (l : Level) (ls : List Level) (n : Node) :
    build w sb d (l :: ls) n = build w sb d [l] (build w sb (d + 1) ls n) := by
  cases l <;> rfl

theorem wordBytes_vals (w : Nat → BitVec 64) {k : Nat} (v : WVec k) :
    wordBytes w v.indices = (v.vals w).flatMap le8 := by
  rw [wordBytes, WVec.map_indices]

/-! ## Constant bytes as words -/

/-- Eight bytes as a little-endian number. -/
def pack8 (bs : List UInt8) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

theorem le8_pack8 (bs : List UInt8) (h : bs.length = 8) : le8 (BitVec.ofNat 64 (pack8 bs)) = bs := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
    have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
    simp only [le8, byteOf, pack8, List.foldr, BitVec.toNat_ofNat, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;> simp <;> omega

/-- Bytes as little-endian 64-bit words, eight to a word, the last one padded with zero bytes. -/
def packW (bs : Raw) : List (BitVec 64) :=
  if bs.isEmpty then [] else
    BitVec.ofNat 64 (pack8 (bs.take 8 ++ List.replicate (8 - (bs.take 8).length) 0)) :: packW (bs.drop 8)
termination_by bs.length
decreasing_by cases bs <;> simp_all <;> omega

theorem packW_bytes (bs : Raw) :
    (packW bs).flatMap le8 = bs ++ List.replicate (8 * ((bs.length + 7) / 8) - bs.length) 0 ∧
      (packW bs).length = (bs.length + 7) / 8 := by
  induction bs using packW.induct with
  | case1 bs h =>
    simp only [List.isEmpty_iff] at h; subst h
    simp [packW]
  | case2 bs h ih =>
    rw [packW, if_neg h, List.flatMap_cons, le8_pack8 _ (by simp; omega), ih.1, List.length_cons, ih.2]
    have hne : bs ≠ [] := by simpa using h
    have hl : 0 < bs.length := List.length_pos_iff.mpr hne
    by_cases h8 : 8 ≤ bs.length
    · have ht : (bs.take 8).length = 8 := by simp; omega
      rw [ht, Nat.sub_self, List.replicate_zero, List.append_nil, List.length_drop,
        ← List.append_assoc, List.take_append_drop,
        show 8 * ((bs.length - 8 + 7) / 8) - (bs.length - 8) = 8 * ((bs.length + 7) / 8) - bs.length by omega]
      exact ⟨rfl, by omega⟩
    · have hd : bs.drop 8 = [] := List.drop_eq_nil_of_le (by omega)
      rw [List.take_of_length_le (by omega), hd]
      simp only [List.length_nil, Nat.zero_add, Nat.reduceDiv, Nat.mul_zero, Nat.zero_sub,
        List.replicate_zero, List.append_nil, List.nil_append]
      refine ⟨?_, by omega⟩
      rw [show 8 - bs.length = 8 * ((bs.length + 7) / 8) - bs.length by omega]

/-- The digest words of a node hold the 32 bytes of its Keccak-256. -/
def Digest (w : Nat → BitVec 64) (v : WVec 4) (n : Node) : Prop := wordBytes w v.indices = kec n.enc

theorem keccakLayW_digest (w : Nat → BitVec 64) (gs : List Seg) (hok : segsOk w 0 gs) (n : Node)
    (he : gs.flatMap (Seg.eval w) = n.enc) :
    SlabSound w (keccakLayW (segsLen gs) (segLay 0 gs)) (fun out => Digest w out n) := by
  refine (keccakLayW_sound w _ _).weaken fun out h => ?_
  have hl : n.enc.length = segsLen gs := by rw [← he, eval_length w gs 0 hok]
  have := h n.enc hl (fun p => by rw [segLay_spells w gs hok p, he])
  unfold Digest
  rw [wordBytes_vals, this, KeccakBridge.keccak256Words_eq_jaune]
  rfl

/-- **The digest words of a hashed node, of one run of the layer.** From any state `s`, where the rows that the Keccak layer over the segments
`gs` leaves hold of `w` and the segments spell `n`'s encoding, the layer's four words are `n`'s Keccak-256. The permutation's rows are in the
circuit itself (`keccakLayW_sound`), so nothing outside it is asked. Every `Digest` that a theorem below or in `TrieKey`, `TrieAcct` and
`TrieOpen` takes as a premise is this one of a layer that the same circuit ran before (`SlabSound.step` hands it on). -/
theorem digest_of_rows (w : Nat → BitVec 64) (gs : List Seg) (hok : segsOk w 0 gs) (n : Node)
    (he : gs.flatMap (Seg.eval w) = n.enc) (s : SlabSt)
    (rows : ((keccakLayW (segsLen gs) (segLay 0 gs)).run s).2.RowsSat w) :
    Digest w ((keccakLayW (segsLen gs) (segLay 0 gs)).run s).1 n :=
  (keccakLayW_digest w gs hok n he).hold s rows

/-- Digests up the levels `ls` from the digest `bot` of the bottom node. -/
def chainW (sb : Nat) : Nat → List Level → WVec 4 → SlabM (WVec 4)
  | _, [], bot => pure bot
  | d, l :: ls, bot => do
    let below ← chainW sb (d + 1) ls bot
    keccakLayW (segsLen (levelSegs sb d below.indices l)) (segLay 0 (levelSegs sb d below.indices l))

/-- The encoding length of the node at the top of `ls` over a bottom node of length `b`. -/
def topLen (b : Nat) : List Level → Nat
  | [] => b
  | l :: _ => levelLen l

/-- Every node below the top is at least 32 bytes long, so its parent holds its digest. -/
def chainOk (b : Nat) : List Level → Bool
  | [] => true
  | _ :: ls => decide (32 ≤ topLen b ls) && chainOk b ls

theorem build_inner (w : Nat → BitVec 64) (sb : Nat) : ∀ (d : Nat) (ls : List Level) (n : Node),
    n.inner = true → (build w sb d ls n).inner = true
  | _, [], _, h => h
  | _, .ext _ :: _, _, _ => rfl
  | _, .branch _ _ :: _, _, _ => rfl

theorem chainW_sound (w : Nat → BitVec 64) (sb : Nat) : ∀ (ls : List Level) (d : Nat) (bot : WVec 4)
    (n : Node), n.inner = true → Digest w bot n → chainOk n.enc.length ls = true →
    SlabSound w (chainW sb d ls bot) (fun out => Digest w out (build w sb d ls n) ∧
      (build w sb d ls n).enc.length = topLen n.enc.length ls)
  | [], d, bot, n, _, hb, _ => SlabSound.pure w _ ⟨hb, rfl⟩
  | l :: ls, d, bot, n, hn, hb, hok => by
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold chainW
    apply (chainW_sound w sb ls (d + 1) bot n hn hb hok.2).step; intro below ⟨hbd, hbl⟩
    have hc := build_inner w sb (d + 1) ls n hn
    have h32 : 32 ≤ (build w sb (d + 1) ls n).enc.length := hbl ▸ hok.1
    have he := levelSegs_eval w sb d below.indices (WVec.indices_length below) _ hc h32 hbd l
    refine (keccakLayW_digest w _ (levelSegs_ok w sb d _ (WVec.indices_length below) l) _ he).weaken
      fun out hout => ?_
    rw [build_cons]
    refine ⟨hout, ?_⟩
    rw [← he, eval_length w _ 0 (levelSegs_ok w sb d _ (WVec.indices_length below) l), levelSegs_len]
    rfl

/-! ## The leaf and its value -/

/-- A leaf holding a value of `L ≥ 1` minimal bytes whose first byte is at least 128 when
`L = 1`: the value item is `0x81 + L, 0x80 + L` and the bytes, taken from the 32 big-endian
bytes of the value in the words `vw`. -/
def leafSegs (p : List Nat) (L : Nat) (vw : List Nat) : List Seg :=
  listSegs [.c (rlpBytes (hp p true)), .c [UInt8.ofNat (0x81 + L), UInt8.ofNat (0x80 + L)],
    .r vw (32 - L) L]

/-- The position of the value bytes in the leaf's encoding. -/
def leafValPos (p : List Nat) (L : Nat) : Nat :=
  (rlpHeader 192 (segsLen [.c (rlpBytes (hp p true)), .c [UInt8.ofNat (0x81 + L), UInt8.ofNat (0x80 + L)],
    .r [] (32 - L) L])).length + (rlpBytes (hp p true)).length + 2

/-- The value facts the circuit checks: zero before byte `32 - L`, a nonzero byte there, at
least 128 when it is the only byte. -/
structure ValOk (bs : List UInt8) (L : Nat) : Prop where
  zero : ∀ i, i < 32 - L → bs.getD i 0 = 0
  lead : bs.getD (32 - L) 0 ≠ 0
  big : L = 1 → 128 ≤ (bs.getD 31 0).toNat

theorem rlpBytes_long {b : Raw} (hl : b.length < 56)
    (hb : b.length = 1 → 128 ≤ (b.headD 0).toNat) : rlpBytes b = UInt8.ofNat (128 + b.length) :: b := by
  unfold rlpBytes rlpHeader
  rw [ite_eq_right (fun h => by have := hb h.1; omega), ite_eq_left hl]
  rfl

theorem valItem (x : Jaune.U256) (L : Nat) (hL1 : 1 ≤ L) (hL : L ≤ 32) (h : ValOk x.toBytes L) :
    rlpBytes (rlpBytes (beBytes x.toNat)) =
      [UInt8.ofNat (0x81 + L), UInt8.ofNat (0x80 + L)] ++ x.toBytes.drop (32 - L) := by
  rw [beBytes_toBytes x L hL1 hL h.zero h.lead]
  have hlen : (x.toBytes.drop (32 - L)).length = L := by simp [Jaune.U256.length_toBytes]; omega
  have hhead : (x.toBytes.drop (32 - L)).headD 0 = x.toBytes.getD (32 - L) 0 := by
    rw [List.headD_eq_head?_getD, List.head?_drop, ← List.getD_eq_getElem?_getD]
  have hin : rlpBytes (x.toBytes.drop (32 - L)) = UInt8.ofNat (128 + L) :: x.toBytes.drop (32 - L) := by
    rw [rlpBytes_long (by omega) (fun _ => by
      rw [hhead]; have := h.big (by omega); rwa [show 32 - L = 31 by omega]), hlen]
  rw [hin, rlpBytes_long (by simp [hlen]; omega) (fun h1 => by simp [hlen] at h1; omega)]
  simp only [List.length_cons, hlen, List.cons_append, List.nil_append]
  congr 2 <;> omega

/-- The leaf node a path ends in, holding the value `v`. -/
def leafNode (p : List Nat) (v : Nat) : Node := .leaf p (rlpBytes (beBytes v))

theorem leafValPos_eq (p : List Nat) (L : Nat) (vw : List Nat) :
    leafValPos p L = (rlpHeader 192 (segsLen [.c (rlpBytes (hp p true)),
      .c [UInt8.ofNat (0x81 + L), UInt8.ofNat (0x80 + L)], .r vw (32 - L) L])).length +
      (rlpBytes (hp p true)).length + 2 := by
  simp [leafValPos, segsLen, Seg.len]

theorem leafSegs_ok (w : Nat → BitVec 64) (p : List Nat) (L : Nat) (vw : List Nat) (hvw : vw.length = 4)
    (hL1 : 1 ≤ L) (hL : L ≤ 32) (hpos : 32 - L ≤ leafValPos p L)
    (hz : ∀ i, i < 32 - L → (wordBytes w vw).getD i 0 = 0) : segsOk w 0 (leafSegs p L vw) := by
  rw [leafValPos_eq p L vw] at hpos
  refine ⟨trivial, trivial, trivial, ⟨?_, by rw [hvw]; omega, fun j hj => ?_⟩, trivial⟩
  · simp only [Seg.len, List.length_cons, List.length_nil]
    omega
  · rcases hj with hj | hj
    · exact hz j hj
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wordBytes_length, hvw]; omega)]
      rfl

theorem leafSegs_eval (w : Nat → BitVec 64) (p : List Nat) (L : Nat) (vw : List Nat) (hvw : vw.length = 4)
    (x : Jaune.U256) (hx : wordBytes w vw = x.toBytes) (hL1 : 1 ≤ L) (hL : L ≤ 32)
    (hpos : 32 - L ≤ leafValPos p L) (hv : ValOk x.toBytes L) :
    (leafSegs p L vw).flatMap (Seg.eval w) = (leafNode p x.toNat).enc := by
  simp only [leafNode, Node.enc]
  refine listSegs_eval w _ _ (leafSegs_ok w p L vw hvw hL1 hL hpos (hx ▸ hv.zero)).2 _ ?_
  simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil, List.flatten_cons,
    List.flatten_nil, valItem x L hL1 hL hv, hx]
  rw [List.take_of_length_le (by simp [Jaune.U256.length_toBytes]; omega)]

/-! ### Checking the value bytes in the circuit -/

theorem wordBytes_getD (w : Nat → BitVec 64) : ∀ (ws : List Nat) (j : Nat), j < 8 * ws.length →
    (wordBytes w ws).getD j 0 = byteOf (w (ws.getD (j / 8) 0)) (j % 8)
  | [], j, h => by simp at h
  | x :: xs, j, h => by
    rw [wordBytes_cons]
    by_cases hj : j < 8
    · rw [getD_append_lt (by simp [le8]; omega), ← byteAt_eq_getD, byteAt_le8 _ _ hj,
        show j / 8 = 0 by omega, Nat.mod_eq_of_lt hj]
      rfl
    · rw [getD_append_ge (by simp [le8]; omega), show (le8 (w x)).length = 8 from rfl,
        wordBytes_getD w xs (j - 8) (by simp at h; omega),
        show j / 8 = (j - 8) / 8 + 1 by omega, show (j - 8) % 8 = j % 8 by omega]
      rfl

theorem byteOf_zero_of_shl (x : BitVec 64) (z : Nat) (hz : z < 8) (h : x <<< (64 - 8 * z) = 0#64)
    (j : Nat) (hj : j < z) : byteOf x j = 0 := by
  apply KeccakBridge.u8_ext
  intro u hu
  rw [byteOf_bit _ _ _ hu]
  have := congrArg (fun y : BitVec 64 => y.getLsbD (64 - 8 * z + 8 * j + u)) h
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero] at this
  rw [show 64 - 8 * z + 8 * j + u - (64 - 8 * z) = 8 * j + u by omega] at this
  simp only [show 64 - 8 * z + 8 * j + u < 64 by omega, decide_true,
    show ¬ (64 - 8 * z + 8 * j + u < 64 - 8 * z) by omega, decide_false, Bool.not_false,
    Bool.true_and] at this
  rw [this]; simp

theorem byteOf_ne_of_shl (x : BitVec 64) (r : Nat) (hr : r < 8)
    (hlow : ∀ j, j < r → byteOf x j = 0) (h : x <<< (56 - 8 * r) ≠ 0#64) : byteOf x r ≠ 0 := by
  intro hb
  apply h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  by_cases hs : i < 56 - 8 * r
  · simp [hs]
  · have hbit : x.getLsbD (i - (56 - 8 * r)) = false := by
      have hk : i - (56 - 8 * r) < 8 * r + 8 := by omega
      have e := byteOf_bit x ((i - (56 - 8 * r)) / 8) ((i - (56 - 8 * r)) % 8) (Nat.mod_lt _ (by decide))
      rw [show 8 * ((i - (56 - 8 * r)) / 8) + (i - (56 - 8 * r)) % 8 = i - (56 - 8 * r) by omega] at e
      rw [← e]
      by_cases hq : (i - (56 - 8 * r)) / 8 < r
      · rw [hlow _ hq]; simp
      · rw [show (i - (56 - 8 * r)) / 8 = r by omega, hb]; simp
    simp [hbit]

theorem byteOf_big_of_and (x : BitVec 64) (h : (x &&& (1#64 <<< 63)) ^^^ (1#64 <<< 63) = 0#64) :
    128 ≤ (byteOf x 7).toNat := by
  have h1 : x &&& (1#64 <<< 63) = 1#64 <<< 63 := by
    have := congrArg (· ^^^ (1#64 <<< 63)) h
    simpa [BitVec.xor_assoc] using this
  have hbit : x.getLsbD 63 = true := by
    have := congrArg (fun y : BitVec 64 => y.getLsbD 63) h1
    simpa using this
  have := byteOf_bit x 7 7 (by decide)
  rw [show 8 * 7 + 7 = 63 by rfl, hbit] at this
  have hlt := UInt8.toNat_lt (byteOf x 7)
  exact Nat.ge_two_pow_of_testBit this

/-- The number of zero bytes the check asks of word `k` (bytes `8 k ..< 8 k + 8`). -/
def zeroBytes (L k : Nat) : Nat := min 8 (32 - L - min (32 - L) (8 * k))

def zeroRows (L : Nat) (vw : List WWord) : List SlabAndRow :=
  (List.range 4).filterMap fun k =>
    let z := zeroBytes L k
    if z = 0 then none
    else if z = 8 then some (SlabAndRow.eqLin (vw.getD k default).lin SlabLin.zero)
    else some (SlabAndRow.eqLin ((vw.getD k default).shift (.sll (UInt8.ofNat (64 - 8 * z)))) SlabLin.zero)

/-- The value checks on the 32 big-endian bytes held by `vw`: `ValOk`. -/
def valCheckW (L : Nat) (vw : List WWord) : SlabM Unit := do
  emitRows (zeroRows L vw)
  let k := (32 - L) / 8
  let r := (32 - L) % 8
  let t ← allocPrivWord
  emitRows [SlabAndRow.eqLin t.lin ((vw.getD k default).shift (shlOp (56 - 8 * r)))]
  let m ← isNonZeroMaskW t
  emitRows [SlabAndRow.eqLin m.lin (SlabLin.const (BitVec.allOnes 64))]
  if L = 1 then
    emitRows [⟨(vw.getD 3 default).lin, SlabLin.const (1#64 <<< 63), SlabLin.const (1#64 <<< 63)⟩]


theorem zeroRows_bytes (w : Nat → BitVec 64) (L : Nat) (vw : List WWord) (hvw : vw.length = 4)
    (h : ∀ r ∈ zeroRows L vw, r.Sat w) :
    ∀ i, i < 32 - L → (wordBytes w (vw.map (·.idx))).getD i 0 = 0 := by
  intro i hi
  have hk : i / 8 < 4 := by omega
  rw [wordBytes_getD w _ i (by simp [hvw]; omega)]
  have hz : i % 8 < zeroBytes L (i / 8) := by unfold zeroBytes; omega
  have hgd : (vw.map (·.idx)).getD (i / 8) 0 = (vw.getD (i / 8) default).idx := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, show i / 8 < vw.length by omega]
  rw [hgd]
  have hmem : ∀ r, (if zeroBytes L (i / 8) = 0 then none
      else if zeroBytes L (i / 8) = 8 then some (SlabAndRow.eqLin (vw.getD (i / 8) default).lin SlabLin.zero)
      else some (SlabAndRow.eqLin ((vw.getD (i / 8) default).shift
        (.sll (UInt8.ofNat (64 - 8 * zeroBytes L (i / 8))))) SlabLin.zero)) = some r → r.Sat w := by
    intro r hr
    exact h r (List.mem_filterMap.mpr ⟨i / 8, List.mem_range.mpr hk, hr⟩)
  have hz8 : zeroBytes L (i / 8) ≤ 8 := by unfold zeroBytes; omega
  by_cases h8 : zeroBytes L (i / 8) = 8
  · have := hmem _ (by rw [ite_eq_right (by omega), ite_eq_left h8])
    rw [eqLin_sat_iff, WWord.eval_lin, eval_zero] at this
    rw [show (vw.getD (i / 8) default).val w = w (vw.getD (i / 8) default).idx from rfl] at this
    rw [this]
    apply KeccakBridge.u8_ext; intro u hu
    rw [byteOf_bit _ _ _ hu]; simp
  · have := hmem _ (by rw [ite_eq_right (by omega), ite_eq_right h8])
    rw [eqLin_sat_iff, WWord.eval_shift, eval_zero] at this
    simp only [SlabShiftOp.eval] at this
    rw [toNat_ofNat_lt (by omega), ite_eq_right (by omega)] at this
    exact byteOf_zero_of_shl _ _ (by omega) this _ hz

theorem valCheckW_sound (w : Nat → BitVec 64) (L : Nat) (hL1 : 1 ≤ L) (hL : L ≤ 32) (vw : List WWord)
    (hvw : vw.length = 4) :
    SlabSound w (valCheckW L vw) (fun _ => ValOk (wordBytes w (vw.map (·.idx))) L) := by
  unfold valCheckW
  apply (emitRows_sound w _).step; intro _ hz
  have hzero := zeroRows_bytes w L vw hvw hz
  apply (allocPrivWord_sound w).step; intro t _
  apply (emitRows_sound w _).step; intro _ ht
  apply (isNonZeroMaskW_sound w t).step; intro m hm
  apply (emitRows_sound w _).step; intro _ hmo
  have hk : (32 - L) / 8 < 4 := by omega
  have hgd : ∀ k, k < 4 → (vw.map (·.idx)).getD k 0 = (vw.getD k default).idx := by
    intro k hk
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, show k < vw.length by omega]
  have hlead : (wordBytes w (vw.map (·.idx))).getD (32 - L) 0 ≠ 0 := by
    rw [wordBytes_getD w _ _ (by simp [hvw]; omega), hgd _ hk]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at ht hmo
    rw [eqLin_sat_iff, WWord.eval_lin, WWord.eval_shift, shlOp_eval _ (by omega)] at ht
    rw [eqLin_sat_iff, WWord.eval_lin, eval_const, hm] at hmo
    have htne : t.val w ≠ 0#64 := by
      intro h0; rw [ite_eq_left h0] at hmo
      exact absurd hmo (by decide)
    rw [ht] at htne
    refine byteOf_ne_of_shl _ _ (Nat.mod_lt _ (by decide)) (fun j hj => ?_) htne
    have := hzero (8 * ((32 - L) / 8) + j) (by omega)
    rw [wordBytes_getD w _ _ (by simp [hvw]; omega), show (8 * ((32 - L) / 8) + j) / 8 = (32 - L) / 8 by omega,
      show (8 * ((32 - L) / 8) + j) % 8 = j by omega, hgd _ hk] at this
    exact this
  split
  · next h1 =>
    refine (emitRows_sound w _).weaken fun _ hb => ⟨hzero, hlead, fun _ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hb
    have hb' : (w (vw.getD 3 default).idx &&& (1#64 <<< 63)) ^^^ (1#64 <<< 63) = 0#64 := by
      have := hb
      simp only [SlabAndRow.Sat, WWord.eval_lin, eval_const] at this
      exact this
    rw [wordBytes_getD w _ _ (by simp [hvw]), hgd 3 (by decide)]
    exact byteOf_big_of_and _ hb'
  · next h1 => exact SlabSound.pure w _ ⟨hzero, hlead, fun h => absurd h h1⟩


/-! ## The opened path as a trie: reading, writing, well formed -/

/-- The nibbles a path of levels consumes. -/
def keyOf : List Level → List Nat
  | [] => []
  | .ext p :: ls => p ++ keyOf ls
  | .branch i _ :: ls => i :: keyOf ls

def Level.ok : Level → Bool
  | .branch i ks => decide (i < 16) && ks.length == 16
  | .ext p => !p.isEmpty && p.all (· < 16) && decide (p.length < 2 ^ 32)

theorem split_self (r : List Nat) : ∀ p : List Nat, split p (p ++ r) = (p, [], r)
  | [] => by cases r <;> rfl
  | a :: p => by simp [split, split_self r p]

theorem kidNode_getD (w : Nat → BitVec 64) (sb d i : Nat) (ks : List Bool) (b : Node) (j : Nat) (hj : j < 16) :
    ((List.range 16).map (kidNode w sb d i ks b)).getD j .empty = kidNode w sb d i ks b j := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, hj]

theorem get_build (w : Nat → BitVec 64) (sb : Nat) (k : List Nat) (n : Node) :
    ∀ (ls : List Level) (d : Nat), (∀ l ∈ ls, l.ok = true) →
      (build w sb d ls n).get (keyOf ls ++ k) = n.get k
  | [], _, _ => rfl
  | .ext p :: ls, d, h => by
    simp only [build, keyOf, List.append_assoc, get_ext, isPrefixOf_append, ite_true,
      List.drop_left]
    exact get_build w sb k n ls (d + 1) fun l hl => h l (List.mem_cons_of_mem _ hl)
  | .branch i ks :: ls, d, h => by
    have hi : i < 16 := by
      have := h _ List.mem_cons_self; simp [Level.ok] at this; omega
    simp only [build, keyOf, List.cons_append, get_branch_cons, kidNode_getD w sb d i ks _ i hi,
      kidNode, ite_true]
    exact get_build w sb k n ls (d + 1) fun l hl => h l (List.mem_cons_of_mem _ hl)

theorem set_kids (w : Nat → BitVec 64) (sb d i : Nat) (ks : List Bool) (b b' : Node) :
    ((List.range 16).map (kidNode w sb d i ks b)).set i b' = (List.range 16).map (kidNode w sb d i ks b') := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range, kidNode]
  by_cases hj : i = j
  · subst hj; simp
  · simp [hj, Ne.symm hj]

theorem put_build (w : Nat → BitVec 64) (sb : Nat) (k : List Nat) (v : Raw) (n n' : Node)
    (hn : n.put k v = some n') :
    ∀ (ls : List Level) (d : Nat), (∀ l ∈ ls, l.ok = true) →
      (build w sb d ls n).put (keyOf ls ++ k) v = some (build w sb d ls n')
  | [], _, _ => hn
  | .ext p :: ls, d, h => by
    simp only [build, keyOf, List.append_assoc, Node.put, split_self]
    rw [put_build w sb k v n n' hn ls (d + 1) fun l hl => h l (List.mem_cons_of_mem _ hl)]
    rfl
  | .branch i ks :: ls, d, h => by
    have hi : i < 16 := by
      have := h _ List.mem_cons_self; simp [Level.ok] at this; omega
    simp only [build, keyOf, List.cons_append, Node.put]
    rw [putKids_eq _ _ _ _ (by simpa using hi), kidNode_getD w sb d i ks _ i hi]
    simp only [kidNode, ite_true]
    rw [put_build w sb k v n n' hn ls (d + 1) fun l hl => h l (List.mem_cons_of_mem _ hl)]
    simp [set_kids w sb d i ks _ _]

theorem wf_build (w : Nat → BitVec 64) (sb : Nat) (n : Node) (hn : Wf true n) :
    ∀ (ls : List Level) (d : Nat), (∀ l ∈ ls, l.ok = true) → Wf true (build w sb d ls n)
  | [], _, _ => hn
  | .ext p :: ls, d, h => by
    have := h _ List.mem_cons_self
    simp only [Level.ok, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, decide_eq_true_eq] at this
    exact .ext (fun x hx => this.1.2 x hx) this.2
      (wf_build w sb n hn ls (d + 1) fun l hl => h l (List.mem_cons_of_mem _ hl))
  | .branch i ks :: ls, d, h => by
    refine .branch (by simp) fun j => ?_
    by_cases hj : j < 16
    · rw [kidNode_getD w sb d i ks _ j hj]
      unfold kidNode
      split
      · exact wf_build w sb n hn ls (d + 1) fun l hl => h l (List.mem_cons_of_mem _ hl)
      · split
        · exact .stub (by simp [stubDig, wordBytes_length, stubWs_length])
        · exact .empty true
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      exact .empty true

theorem build_not_stub (w : Nat → BitVec 64) (sb d : Nat) (ls : List Level) (n : Node) (hn : n.inner = true) :
    (build w sb d ls n).isStub = false := by
  have := build_inner w sb d ls n hn
  revert this; cases build w sb d ls n <;> simp [Node.inner, Node.isStub]

/-! ## The update circuit -/

/-- An in-place update of one storage leaf: the opened levels from the root, the leaf's path,
and the value lengths before (`len`) and after (`len'`), each 1 to 32 bytes (a 1-byte value at
least 128). -/
structure Update where
  levels : List Level
  leaf : List Nat
  len : Nat
  len' : Nat
  deriving Repr

def Update.key (U : Update) : List Nat := keyOf U.levels ++ U.leaf

def leafLen (p : List Nat) (L : Nat) : Nat := segsLen (leafSegs p L [])

def lenOk (p : List Nat) (L : Nat) : Bool :=
  decide (1 ≤ L) && decide (L ≤ 32) && decide (32 - L ≤ leafValPos p L)

def Update.ok (U : Update) : Bool :=
  U.levels.all Level.ok && U.leaf.all (· < 16) && decide (U.leaf.length < 2 ^ 32) &&
    lenOk U.leaf U.len && lenOk U.leaf U.len' &&
    chainOk (leafLen U.leaf U.len) U.levels && chainOk (leafLen U.leaf U.len') U.levels

/-- Public words: the storage root before (words 0-3, its 32 bytes little-endian per word) and
after (4-7), the value before (8-11) and after (12-15), little-endian limbs. `st` holds the
stub digests, 64 words per level (`stubWs`). -/
def updateBody (U : Update) (pub : WVec 16) (st : WVec (64 * U.levels.length)) : SlabM Unit := do
  let sb := (st.words.headD default).idx
  let ob ← Sym.wordMsgW (Sym.chunk pub.words 2)
  let nb ← Sym.wordMsgW (Sym.chunk pub.words 3)
  valCheckW U.len ob
  valCheckW U.len' nb
  let lp ← keccakLayW (segsLen (leafSegs U.leaf U.len (ob.map (·.idx))))
    (segLay 0 (leafSegs U.leaf U.len (ob.map (·.idx))))
  let lq ← keccakLayW (segsLen (leafSegs U.leaf U.len' (nb.map (·.idx))))
    (segLay 0 (leafSegs U.leaf U.len' (nb.map (·.idx))))
  let rp ← chainW sb 0 U.levels lp
  let rq ← chainW sb 0 U.levels lq
  emitRows (List.zipWith SlabAndRow.eqLin (rp.words.map (·.lin)) ((pub.words.take 4).map (·.lin)))
  emitRows (List.zipWith SlabAndRow.eqLin (rq.words.map (·.lin)) (((pub.words.drop 4).take 4).map (·.lin)))

def updateM (U : Update) : SlabM (WVec 16) := do
  let pub ← allocPubVec 16
  let st ← allocPrivVec (64 * U.levels.length)
  updateBody U pub st
  return pub

def updateCircuit (U : Update) : SlabCircuit := SlabM.build (updateM U)


/-! ## Soundness -/

/-- The word with little-endian limbs `ls`. -/
def u256Of (ls : List (BitVec 64)) : Jaune.U256 :=
  ((UInt64.ofBitVec (ls.getD 3 0), UInt64.ofBitVec (ls.getD 2 0)),
    (UInt64.ofBitVec (ls.getD 1 0), UInt64.ofBitVec (ls.getD 0 0)))

theorem holds_u256Of (w : Nat → BitVec 64) (ls : List SlabLin) (hl : ls.length = 4) :
    Sym.Holds w ls (u256Of (ls.map (·.eval w))) := by
  apply Sym.Holds.of_limbs
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, ls = [a, b, c, d] := by
    match ls, hl with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  rfl

theorem wordMsg_bytes (w : Nat → BitVec 64) (ls : List SlabLin) (hl : ls.length = 4) :
    SlabSound w (Sym.wordMsgW ls) (fun m => m.length = 4 ∧
      wordBytes w (m.map (·.idx)) = (u256Of (ls.map (·.eval w))).toBytes) := by
  refine (Sym.wordMsgW_sound w ls _ (holds_u256Of w ls hl)).weaken fun m hm => ?_
  have hwb : wordBytes w (m.map (·.idx)) = (m.map (·.val w)).flatMap le8 := by
    simp [wordBytes, List.map_map, Function.comp_def, WWord.val]
  rw [hwb]
  refine ⟨?_, hm⟩
  have := congrArg List.length hm
  rw [flatMap_le8_length, Jaune.U256.length_toBytes, List.length_map] at this
  omega

theorem eqRows_vals (w : Nat → BitVec 64) : ∀ (xs ys : List WWord), xs.length = ys.length →
    (∀ r ∈ List.zipWith SlabAndRow.eqLin (xs.map (·.lin)) (ys.map (·.lin)), r.Sat w) →
    xs.map (·.val w) = ys.map (·.val w)
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    rw [eqLin_sat_iff, WWord.eval_lin, WWord.eval_lin] at h
    simp only [List.map_cons, h.1, eqRows_vals w xs ys (by simpa using hl) h.2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem wordBytes_idx (w : Nat → BitVec 64) (xs : List WWord) :
    wordBytes w (xs.map (·.idx)) = (xs.map (·.val w)).flatMap le8 := by
  simp [wordBytes, List.map_map, Function.comp_def, WWord.val]

theorem leafLen_eq (p : List Nat) (L : Nat) (vw : List Nat) : segsLen (leafSegs p L vw) = leafLen p L := by
  simp [leafLen, leafSegs, listSegs, segsLen, Seg.len]

theorem wf_leafNode (p : List Nat) (v : Nat) (hp : Nibs p) (hl : p.length < 2 ^ 32) (hv : v < 2 ^ 256) :
    Wf true (leafNode p v) := by
  refine .leaf hp hl ?_
  have h1 := beBytes_length_le 32 v (by simpa using hv)
  have h2 := rlpBytes_length_le (beBytes v) (by omega)
  omega

/-- What an accepted update circuit says, before it is read off the public words. -/
def UpdateConcl (U : Update) (w : Nat → BitVec 64) (pub : List WWord) : Prop :=
  ∃ P P' : Node, Wf true P ∧ P.isStub = false ∧
    rootOf P = wordBytes w ((pub.take 4).map (·.idx)) ∧
    P.get U.key = some (some (rlpBytes (beBytes (PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 2))))) ∧
    P.storeAll [(U.key, PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 3))] = some P' ∧
    rootOf P' = wordBytes w (((pub.drop 4).take 4).map (·.idx))

/-- `UpdateConcl` with the opened path named: the path the witness spells above the leaf of the
value before, its stub digests read from the words at `sb`. -/
def UpdateConclAt (U : Update) (w : Nat → BitVec 64) (sb : Nat) (pub : List WWord) : Prop :=
  ∃ P P' : Node, P = build w sb 0 U.levels (leafNode U.leaf (PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 2))) ∧
    Wf true P ∧ P.isStub = false ∧
    rootOf P = wordBytes w ((pub.take 4).map (·.idx)) ∧
    P.get U.key = some (some (rlpBytes (beBytes (PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 2))))) ∧
    P.storeAll [(U.key, PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub 3))] = some P' ∧
    rootOf P' = wordBytes w (((pub.drop 4).take 4).map (·.idx))

/-- Without levels the path is its leaf, wherever its stubs would be read. -/
theorem UpdateConclAt.levels_nil {U : Update} {w : Nat → BitVec 64} (a b : Nat) (pub : List WWord)
    (hn : U.levels = []) : UpdateConclAt U w a pub ↔ UpdateConclAt U w b pub := by
  unfold UpdateConclAt
  rw [hn]; rfl

theorem leaf_digest (w : Nat → BitVec 64) (U : Update) (L : Nat) (hL : lenOk U.leaf L = true)
    (vb : List WWord) (hvb : vb.length = 4) (x : Jaune.U256) (hx : wordBytes w (vb.map (·.idx)) = x.toBytes)
    (hv : ValOk x.toBytes L) :
    SlabSound w (keccakLayW (segsLen (leafSegs U.leaf L (vb.map (·.idx))))
      (segLay 0 (leafSegs U.leaf L (vb.map (·.idx))))) (fun out => Digest w out (leafNode U.leaf x.toNat) ∧
        (leafNode U.leaf x.toNat).enc.length = leafLen U.leaf L) := by
  simp only [lenOk, Bool.and_eq_true, decide_eq_true_eq] at hL
  obtain ⟨⟨h1, h2⟩, h3⟩ := hL
  have hvl : (vb.map (·.idx)).length = 4 := by simp [hvb]
  have hok := leafSegs_ok w U.leaf L _ hvl h1 h2 h3 (hx ▸ hv.zero)
  have he := leafSegs_eval w U.leaf L _ hvl x hx h1 h2 h3 hv
  refine (keccakLayW_digest w _ hok _ he).weaken fun out hout => ⟨hout, ?_⟩
  rw [← he, eval_length w _ 0 hok, leafLen_eq]

theorem chainW_noPub (sb : Nat) : ∀ (ls : List Level) (d : Nat) (bot : WVec 4), Sym.NoPub (chainW sb d ls bot)
  | [], _, _ => Sym.NoPub.pure _
  | l :: ls, d, bot => Sym.NoPub.bind (chainW_noPub sb ls (d + 1) bot) fun _ =>
      Sym.NoPub.of (keccakLayW_pubIoRev _ _)

theorem valCheckW_noPub (L : Nat) (vw : List WWord) : Sym.NoPub (valCheckW L vw) := by
  unfold valCheckW
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (isNonZeroMaskW_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  split
  · exact Sym.NoPub.of fun _ => rfl
  · exact Sym.NoPub.pure _

theorem updateBody_noPub (U : Update) (pub : WVec 16) (st : WVec (64 * U.levels.length)) :
    Sym.NoPub (updateBody U pub st) := by
  unfold updateBody
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (valCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (valCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (chainW_noPub _ _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (chainW_noPub _ _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  exact Sym.NoPub.of fun _ => rfl

theorem chainW_noMul (sb : Nat) : ∀ (ls : List Level) (d : Nat) (bot : WVec 4), Sym.NoMul (chainW sb d ls bot)
  | [], _, _ => Sym.NoMul.pure _
  | l :: ls, d, bot => Sym.NoMul.bind (chainW_noMul sb ls (d + 1) bot) fun _ => fun _ => rfl

theorem valCheckW_noMul (L : Nat) (vw : List WWord) : Sym.NoMul (valCheckW L vw) := by
  unfold valCheckW
  refine Sym.NoMul.bind (fun _ => rfl) fun _ => ?_
  refine Sym.NoMul.bind (fun _ => rfl) fun _ => ?_
  refine Sym.NoMul.bind (fun _ => rfl) fun _ => ?_
  refine Sym.NoMul.bind (fun _ => rfl) fun _ => ?_
  refine Sym.NoMul.bind (fun _ => rfl) fun _ => ?_
  split
  · exact fun _ => rfl
  · exact Sym.NoMul.pure _

theorem updateBody_noMul (U : Update) (pub : WVec 16) (st : WVec (64 * U.levels.length)) :
    Sym.NoMul (updateBody U pub st) := by
  unfold updateBody
  refine Sym.NoMul.bind (Sym.wordMsgW_noMul _) fun _ => ?_
  refine Sym.NoMul.bind (Sym.wordMsgW_noMul _) fun _ => ?_
  refine Sym.NoMul.bind (valCheckW_noMul _ _) fun _ => ?_
  refine Sym.NoMul.bind (valCheckW_noMul _ _) fun _ => ?_
  refine Sym.NoMul.bind (fun _ => rfl) fun _ => ?_
  refine Sym.NoMul.bind (fun _ => rfl) fun _ => ?_
  refine Sym.NoMul.bind (chainW_noMul _ _ _ _) fun _ => ?_
  refine Sym.NoMul.bind (chainW_noMul _ _ _ _) fun _ => ?_
  refine Sym.NoMul.bind (fun _ => rfl) fun _ => ?_
  exact fun _ => rfl

/-- The storage update circuit has AND rows only. -/
theorem updateCircuit_mulRows (U : Update) : (updateCircuit U).mulRows = [] :=
  Sym.NoMul.build (Sym.NoMul.bind (fun _ => rfl) fun _ => Sym.NoMul.bind (fun _ => rfl) fun _ =>
    Sym.NoMul.bind (updateBody_noMul U _ _) fun _ => Sym.NoMul.pure _)

theorem updateBody_soundAt (w : Nat → BitVec 64) (U : Update) (hU : U.ok = true) (pub : WVec 16)
    (st : WVec (64 * U.levels.length)) :
    SlabSound w (updateBody U pub st) (fun _ => UpdateConclAt U w (st.words.headD default).idx pub.words) := by
  simp only [Update.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hU
  obtain ⟨⟨⟨⟨⟨⟨hlv, hleaf⟩, hll⟩, hL⟩, hL'⟩, hc⟩, hc'⟩ := hU
  have hpl : pub.words.length = 16 := pub.len_eq
  have hch : ∀ i, i < 4 → (Sym.chunk pub.words i).length = 4 :=
    fun i hi => Sym.chunk_length _ _ (by omega)
  have hlenOk : ∀ L, lenOk U.leaf L = true → 1 ≤ L ∧ L ≤ 32 := by
    intro L h; simp only [lenOk, Bool.and_eq_true, decide_eq_true_eq] at h; omega
  unfold updateBody
  apply (wordMsg_bytes w _ (hch 2 (by decide))).step; intro ob ⟨hob, hobx⟩
  apply (wordMsg_bytes w _ (hch 3 (by decide))).step; intro nb ⟨hnb, hnbx⟩
  generalize hx : u256Of ((Sym.chunk pub.words 2).map (·.eval w)) = x at hobx
  generalize hx' : u256Of ((Sym.chunk pub.words 3).map (·.eval w)) = x' at hnbx
  apply (valCheckW_sound w _ (hlenOk _ hL).1 (hlenOk _ hL).2 ob hob).step; intro _ hvo
  apply (valCheckW_sound w _ (hlenOk _ hL').1 (hlenOk _ hL').2 nb hnb).step; intro _ hvn
  rw [hobx] at hvo; rw [hnbx] at hvn
  apply (leaf_digest w U _ hL ob hob x hobx hvo).step; intro lp ⟨hlp, hlpl⟩
  apply (leaf_digest w U _ hL' nb hnb x' hnbx hvn).step; intro lq ⟨hlq, hlql⟩
  apply (chainW_sound w _ U.levels 0 lp _ rfl hlp (hlpl ▸ hc)).step; intro rp ⟨hrp, _⟩
  apply (chainW_sound w _ U.levels 0 lq _ rfl hlq (hlql ▸ hc')).step; intro rq ⟨hrq, _⟩
  apply (emitRows_sound w _).step; intro _ hr1
  refine (emitRows_sound w _).weaken fun _ hr2 => ?_
  have e1 := eqRows_vals w _ _ (by simp [rp.len_eq, hpl]) hr1
  have e2 := eqRows_vals w _ _ (by simp [rq.len_eq, hpl]) hr2
  have hxv : PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub.words 2) = x.toNat := by
    rw [← hx]; exact (holds_u256Of w _ (hch 2 (by decide))).2
  have hxv' : PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub.words 3) = x'.toNat := by
    rw [← hx']; exact (holds_u256Of w _ (hch 3 (by decide))).2
  have hnib : Nibs U.leaf := fun a ha => hleaf a ha
  have hwf := wf_leafNode U.leaf x.toNat hnib hll (Jaune.U256.toNat_lt x)
  have hne : x'.toNat ≠ 0 := by
    intro h0
    have := beBytes_toBytes x' U.len' (hlenOk _ hL').1 (hlenOk _ hL').2 hvn.zero hvn.lead
    rw [h0] at this
    have hl := congrArg List.length this
    simp [beBytes, Jaune.U256.length_toBytes] at hl
    have := (hlenOk _ hL').1; omega
  have hlv' : ∀ l ∈ U.levels, l.ok = true := hlv
  generalize (st.words.headD default).idx = sb at hrp hrq ⊢
  refine ⟨build w sb 0 U.levels (leafNode U.leaf x.toNat), build w sb 0 U.levels (leafNode U.leaf x'.toNat),
    by rw [hxv], wf_build w sb _ hwf U.levels 0 hlv', build_not_stub w sb 0 U.levels _ rfl, ?_, ?_, ?_, ?_⟩
  · unfold Digest at hrp; unfold rootOf
    rw [← hrp, wordBytes_vals, wordBytes_idx, WVec.vals, e1]
  · rw [hxv, Update.key, get_build w _ _ _ U.levels 0 hlv']
    simp [leafNode, get_leaf]
  · rw [hxv', Update.key]
    simp only [Node.storeAll, Node.store, ite_eq_right hne]
    rw [put_build w _ U.leaf _ (leafNode U.leaf x.toNat) (leafNode U.leaf x'.toNat)
      (by simp [leafNode, Node.put]) U.levels 0 hlv']
    rfl
  · unfold Digest at hrq; unfold rootOf
    rw [← hrq, wordBytes_vals, wordBytes_idx, WVec.vals, e2]

theorem updateBody_sound (w : Nat → BitVec 64) (U : Update) (hU : U.ok = true) (pub : WVec 16)
    (st : WVec (64 * U.levels.length)) :
    SlabSound w (updateBody U pub st) (fun _ => UpdateConcl U w pub.words) :=
  (updateBody_soundAt w U hU pub st).weaken fun _ ⟨P, P', _, h⟩ => ⟨P, P', h⟩

/-- The first word of a private vector is the next word of the state it is allocated on. -/
theorem allocPrivVec_head {n : Nat} (hn : n ≠ 0) (s : SlabSt) :
    (((allocPrivVec n).run s).1.words.headD default).idx = s.nextWord := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

/-- **The stubs sit 16 words after the public words.** On every state, the update circuit's
path is the one its witness spells with stub digests from the words that follow the 16 public
ones. -/
theorem updateM_path (w : Nat → BitVec 64) (U : Update) (hU : U.ok = true) :
    SlabSound w (updateM U) (fun pub => UpdateConclAt U w ((pub.words.headD default).idx + 16) pub.words) := by
  refine ⟨fun s hrows => ?_⟩
  simp only [updateM, SlabM.run_bind, SlabM.run_pure] at hrows ⊢
  have h := (updateBody_soundAt w U hU _ _).hold _ hrows
  by_cases hn : U.levels = []
  · exact (UpdateConclAt.levels_nil _ _ _ hn).mp h
  · rw [allocPrivVec_head (by intro h0; exact hn (List.eq_nil_of_length_eq_zero (by omega)))] at h
    exact h

theorem updateM_sound (w : Nat → BitVec 64) (U : Update) (hU : U.ok = true) :
    SlabSoundPub w (updateM U) (fun pub => pub.vals w) (fun pub => UpdateConcl U w pub.words) := by
  unfold updateM
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w 16) ?_ (fun _ _ => ?_) ?_
  · intro pub s
    exact (Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun st =>
      Sym.NoPub.bind (updateBody_noPub U pub st) fun _ => Sym.NoPub.pure _) s
  · simp only [SlabM.run_bind, SlabM.run_pure]
  · intro pub _
    exact (allocPrivVec_sound w _).step fun st _ => (updateBody_sound w U hU pub st).step fun _ h =>
      SlabSound.pure w pub (P := fun r : WVec 16 => UpdateConcl U w r.words) h

/-- The 32 bytes of a digest published as words `4 i ..< 4 i + 4`. -/
def pubBytes (vs : List (BitVec 64)) (i : Nat) : Raw := ((vs.drop (4 * i)).take 4).flatMap le8

/-- The opened path the update circuit's witness `w` spells above the leaf holding `v`: its stub
digests are the words from 16 on, after the public words. -/
def updPath (U : Update) (w : Nat → BitVec 64) (v : Nat) : Node :=
  build w 16 0 U.levels (leafNode U.leaf v)

/-- The update circuit with its path named (`UpdateConclAt`), and its public words. -/
theorem updateM_soundAt (w : Nat → BitVec 64) (U : Update) (hU : U.ok = true) :
    SlabSoundPub w (updateM U) (fun pub => pub.vals w)
      (fun pub => UpdateConclAt U w ((pub.words.headD default).idx + 16) pub.words) :=
  ⟨(updateM_sound w U hU).pub_map, updateM_path w U hU⟩

/-- **An accepted update circuit gives an opened path and its update.** If a witness `w` satisfies
`updateCircuit U` with public words `pubIo`, the path it spells (`updPath`) is an opened Merkle-Patricia path `P`
(well formed, stubs holding 32-byte digests) whose root is the published pre-state root
(`pubBytes pubIo 0`), which holds the published value before (`pubNat pubIo 2`, in its minimal
big-endian bytes) at the key `U.key`, and on which writing the published value after
(`pubNat pubIo 3`) at that key succeeds and gives the published post-state root
(`pubBytes pubIo 1`). Who discharges `U.ok`: `decide` on the concrete update shape. -/
theorem update_proved (U : Update) (hU : U.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (updateCircuit U).Sat pubIo w) :
    ∃ P P' : Node, P = updPath U w (Sym.pubNat pubIo 2) ∧ Wf true P ∧ P.isStub = false ∧
      rootOf P = pubBytes pubIo 0 ∧
      P.get U.key = some (some (rlpBytes (beBytes (Sym.pubNat pubIo 2)))) ∧
      P.storeAll [(U.key, Sym.pubNat pubIo 3)] = some P' ∧ rootOf P' = pubBytes pubIo 1 := by
  obtain ⟨hpub, P, P', hP, hwf, hst, hr, hg, hs, hr'⟩ := SlabM.run_sound (updateM_soundAt w U hU) hsat
  have h0 : (((updateM U).run SlabSt.empty).1.words.headD default).idx = 0 := by
    simp only [updateM, SlabM.run_bind, SlabM.run_pure]; rfl
  rw [h0] at hP
  generalize ((updateM U).run SlabSt.empty).1 = pub at hpub hP hwf hst hr hg hs hr'
  have hch : ∀ i, PanZk.Zkvm.Word256.linsVal w (Sym.chunk pub.words i) = Sym.pubNat pubIo i := by
    intro i; rw [Sym.linsVal_chunk, hpub]; rfl
  have hb : ∀ i, wordBytes w (((pub.words.drop (4 * i)).take 4).map (·.idx)) = pubBytes pubIo i := by
    intro i; rw [wordBytes_idx, pubBytes, hpub, WVec.vals, List.map_take, List.map_drop]
  rw [hch] at hg hs hP
  refine ⟨P, P', hP, hwf, hst, ?_, hg, hs, ?_⟩
  · rw [hr, ← hb 0]; simp
  · rw [hr', ← hb 1]

#assert_std_axioms update_proved

theorem refines_get {P T : Node} (h : Refines P T) :
    ∀ k r, P.get k = some r → T.get k = some r := by
  induction h with
  | stub => intro k r hk; simp [Node.get] at hk
  | empty => intro k r hk; exact hk
  | leaf => intro k r hk; exact hk
  | @ext p c c' _ ih =>
    intro k r hk
    rw [get_ext] at hk ⊢
    split at hk
    · next hp => rw [ite_eq_left hp]; exact ih _ _ hk
    · next hp => rw [ite_eq_right hp]; exact hk
  | @branch cs cs' _ _ ih =>
    intro k r hk
    cases k with
    | nil => simpa using hk
    | cons j k => rw [get_branch_cons] at hk ⊢; exact ih j _ _ hk

/-- **A write on an opened path with the trie's root moves the trie's root.** An opened path `P`
(well formed, its root opened) with the root of a storage trie `T` in Ethereum's shape, holding
`v` at `key`, on which writing `v'` gives `P'`: either Keccak-256 has a collision, or `T` holds
`v` at `key` and `rootOf P'` is the root of every trie in that shape holding `T`'s contents with
`v'` written there. The circuit's part is `P` and `P'` (`UpdateConcl`); `T` is the chain's. The
collision is between two of the nodes that `P` and `T` hash. -/
theorem write_root {P P' T : Node} (hwf : Wf true P) (hst : P.isStub = false)
    (hT : CanonRoot 64 T) (hv : Vals T) (hroot : rootOf P = rootOf T)
    {key : List Nat} (hk : key.length = 64) (hkn : Nibs key) {v v' : Nat}
    (hg : P.get key = some (some (rlpBytes (beBytes v))))
    (hs : P.storeAll [(key, v')] = some P') :
    Clash (P.nodes ++ T.nodes) ∨ (T.get key = some (some (rlpBytes (beBytes v))) ∧
      ∀ V, CanonRoot 64 V → (∀ k, k.length = 64 → V.get k = readAfter [(key, v')] T.get k) →
        rootOf V = rootOf P') := by
  rcases refines_of_root hwf (canonRoot_wf hT (by decide) hv) hst hroot with href | hc
  · refine .inr ⟨refines_get href _ _ hg, fun V hV hVg => ?_⟩
    exact ((storage_root_after hT href hst (by simpa using ⟨hk, hkn⟩) hs).2 V hV hVg).symm
  · exact .inl hc

#assert_std_axioms write_root

/-- **An accepted update circuit moves the storage root.** Let `T` be an account's storage
trie in the shape Ethereum hashes, with values shorter than `2 ^ 32` bytes, whose root is the
published pre-state root, and let `U.key` be a key of 64 nibbles. The witness opens a path `P`
under the published root before; either two of the nodes that `P` and `T` hash have one
Keccak-256 digest, or `T` holds the published value before at `U.key`, and the
published post-state root is the root of every trie in that shape holding `T`'s contents with
the published value after written at `U.key`: the storage root Ethereum assigns after the write.
The path is the one the witness spells (`updPath`), so the collision is among nodes of the
witness's path and of `T`.
Who discharges the hypotheses: `CanonRoot 64 T`, `Vals T` and `rootOf T = pubBytes pubIo 0` are
facts about the chain's state that the verifier checks the pre-state root against; `U.ok` and
the key's shape are `decide` on the concrete update. -/
theorem update_root (U : Update) (hU : U.ok = true) (hk : U.key.length = 64) (hkn : Nibs U.key)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (updateCircuit U).Sat pubIo w)
    (T : Node) (hT : CanonRoot 64 T) (hv : Vals T) (hroot : rootOf T = pubBytes pubIo 0) :
    ∃ P : Node, P = updPath U w (Sym.pubNat pubIo 2) ∧ Wf true P ∧ rootOf P = pubBytes pubIo 0 ∧
      (Clash (P.nodes ++ T.nodes) ∨
      (T.get U.key = some (some (rlpBytes (beBytes (Sym.pubNat pubIo 2)))) ∧
      ∀ V, CanonRoot 64 V → (∀ k, k.length = 64 → V.get k = readAfter [(U.key, Sym.pubNat pubIo 3)] T.get k) →
        rootOf V = pubBytes pubIo 1)) := by
  obtain ⟨P, P', hP, hwf, hst, hr, hg, hs, hr'⟩ := update_proved U hU hsat
  refine ⟨P, hP, hwf, hr, ?_⟩
  rw [← hr']
  exact write_root hwf hst hT hv (hr.trans hroot.symm) hk hkn hg hs

#assert_std_axioms update_root


/-! ## Account leaves: a contract account whose storage root changes

An account is the RLP list of its nonce, balance, storage root and code hash, stored as the
leaf's value. For a contract account that a call leaves with the same nonce, balance and code
(WETH9 during a `transfer`), only the storage root changes: the leaf is constant bytes around
the 32 storage-root bytes, which the circuit takes from public words. -/

/-- The fields an account update keeps: nonce, balance, code hash. -/
structure AcctConst where
  nonce : Nat
  balance : Nat
  code : Raw
  deriving Repr, DecidableEq

/-- The account's RLP list with storage root `s`. -/
def acctRLP (A : AcctConst) (s : Raw) : Raw :=
  rlpList [rlpBytes (beBytes A.nonce), rlpBytes (beBytes A.balance), rlpBytes s, rlpBytes A.code]

def acctPre (A : AcctConst) : Raw := rlpBytes (beBytes A.nonce) ++ rlpBytes (beBytes A.balance)

def acctBody (A : AcctConst) : Nat := (acctPre A).length + 33 + (rlpBytes A.code).length

/-- The account leaf: hex-prefix path, the account's string header and list header, nonce and
balance, `0xa0` and the storage root from `sw`, the code hash. -/
def acctSegs (p : List Nat) (A : AcctConst) (sw : List Nat) : List Seg :=
  listSegs ([.c (rlpBytes (hp p true)),
    .c (rlpHeader 128 ((rlpHeader 192 (acctBody A)).length + acctBody A)),
    .c (rlpHeader 192 (acctBody A)), .c (acctPre A)] ++ hashRef sw ++ [.c (rlpBytes A.code)])

def acctNode (p : List Nat) (A : AcctConst) (s : Raw) : Node := .leaf p (acctRLP A s)

theorem rlpBytes_ge2 {b : Raw} (h : 2 ≤ b.length) : rlpBytes b = rlpHeader 128 b.length ++ b := by
  unfold rlpBytes; rw [ite_eq_right (fun h' => by omega)]

theorem acctSegs_ok (w : Nat → BitVec 64) (p : List Nat) (A : AcctConst) (sw : List Nat) (hsw : sw.length = 4) :
    segsOk w 0 (acctSegs p A sw) := by
  refine listSegs_ok w _ _ ?_
  rw [segsOk_append, segsOk_append]
  exact ⟨⟨⟨trivial, trivial, trivial, trivial, trivial⟩, hashRef_ok w _ hsw _⟩, ⟨trivial, trivial⟩⟩

theorem acctSegs_eval (w : Nat → BitVec 64) (p : List Nat) (A : AcctConst) (sw : List Nat) (hsw : sw.length = 4) :
    (acctSegs p A sw).flatMap (Seg.eval w) = (acctNode p A (wordBytes w sw)).enc := by
  have h32 : (wordBytes w sw).length = 32 := by rw [wordBytes_length, hsw]
  have hs : rlpBytes (wordBytes w sw) = [0xa0] ++ wordBytes w sw := by
    simp [rlpBytes, h32, rlpHeader]
  have hbody : [rlpBytes (beBytes A.nonce), rlpBytes (beBytes A.balance), rlpBytes (wordBytes w sw),
      rlpBytes A.code].flatten.length = acctBody A := by
    simp [acctBody, acctPre, hs, h32]; omega
  have hacct : (acctRLP A (wordBytes w sw)).length = (rlpHeader 192 (acctBody A)).length + acctBody A := by
    simp only [acctRLP, rlpList, List.length_append, hbody]
  simp only [acctNode, Node.enc]
  refine listSegs_eval w _ _ (acctSegs_ok w p A sw hsw).2 _ ?_
  rw [rlpBytes_ge2 (b := acctRLP A (wordBytes w sw)) (by rw [hacct]; unfold acctBody; omega), hacct]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil,
    hashRef_eval w _ hsw, List.flatten_cons, List.flatten_nil, acctRLP, rlpList, ← hbody, acctPre, hs]
  simp

theorem acctRLP_small (A : AcctConst) (s : Raw) (hn : A.nonce < 2 ^ 256) (hb : A.balance < 2 ^ 256)
    (hc : A.code.length = 32) (hs : s.length = 32) : (acctRLP A s).length < 2 ^ 32 := by
  have hn' := beBytes_length_le 32 A.nonce (by simpa using hn)
  have hb' := beBytes_length_le 32 A.balance (by simpa using hb)
  have h1 := rlpBytes_length_le (beBytes A.nonce) (by omega)
  have h2 := rlpBytes_length_le (beBytes A.balance) (by omega)
  have h3 := rlpBytes_length_le A.code (by omega)
  have h5 := rlpBytes_length_le s (by omega)
  have h6 := rlpHeader_length_le 192 [rlpBytes (beBytes A.nonce), rlpBytes (beBytes A.balance),
    rlpBytes s, rlpBytes A.code].flatten.length (by simp; omega)
  simp only [acctRLP, rlpList, List.length_append, List.flatten_cons, List.flatten_nil,
    List.append_nil] at h6 ⊢
  omega

/-- An update of a contract account's storage root: the opened levels of the state trie, the
leaf's path, the fields kept. -/
structure AcctUpdate where
  levels : List Level
  leaf : List Nat
  acct : AcctConst
  deriving Repr

def AcctUpdate.key (U : AcctUpdate) : List Nat := keyOf U.levels ++ U.leaf

def acctLen (p : List Nat) (A : AcctConst) : Nat := segsLen (acctSegs p A [])

def AcctUpdate.ok (U : AcctUpdate) : Bool :=
  U.levels.all Level.ok && U.leaf.all (· < 16) && decide (U.leaf.length < 2 ^ 32) &&
    decide (U.acct.nonce < 2 ^ 256) && decide (U.acct.balance < 2 ^ 256) && U.acct.code.length == 32 &&
    chainOk (acctLen U.leaf U.acct) U.levels

/-- Public words: the state root before (0-3) and after (4-7), the account's storage root
before (8-11) and after (12-15), each 32 bytes as four little-endian words. `st` holds the stub
digests, 64 words per level. -/
def acctBodyW (U : AcctUpdate) (pub : WVec 16) (st : WVec (64 * U.levels.length)) : SlabM Unit := do
  let sb := (st.words.headD default).idx
  let sp := ((pub.words.drop 8).take 4).map (·.idx)
  let sq := ((pub.words.drop 12).take 4).map (·.idx)
  let lp ← keccakLayW (segsLen (acctSegs U.leaf U.acct sp)) (segLay 0 (acctSegs U.leaf U.acct sp))
  let lq ← keccakLayW (segsLen (acctSegs U.leaf U.acct sq)) (segLay 0 (acctSegs U.leaf U.acct sq))
  let rp ← chainW sb 0 U.levels lp
  let rq ← chainW sb 0 U.levels lq
  emitRows (List.zipWith SlabAndRow.eqLin (rp.words.map (·.lin)) ((pub.words.take 4).map (·.lin)))
  emitRows (List.zipWith SlabAndRow.eqLin (rq.words.map (·.lin)) (((pub.words.drop 4).take 4).map (·.lin)))

def acctM (U : AcctUpdate) : SlabM (WVec 16) := do
  let pub ← allocPubVec 16
  let st ← allocPrivVec (64 * U.levels.length)
  acctBodyW U pub st
  return pub

def acctCircuit (U : AcctUpdate) : SlabCircuit := SlabM.build (acctM U)

def AcctConcl (U : AcctUpdate) (w : Nat → BitVec 64) (pub : List WWord) : Prop :=
  ∃ P P' : Node, Wf true P ∧ P.isStub = false ∧ P'.isStub = false ∧
    rootOf P = wordBytes w ((pub.take 4).map (·.idx)) ∧
    P.get U.key = some (some (acctRLP U.acct (wordBytes w (((pub.drop 8).take 4).map (·.idx))))) ∧
    P.put U.key (acctRLP U.acct (wordBytes w (((pub.drop 12).take 4).map (·.idx)))) = some P' ∧
    rootOf P' = wordBytes w (((pub.drop 4).take 4).map (·.idx))

/-- `AcctConcl` with the opened path named: the path the witness spells above the account leaf
before, its stub digests read from the words at `sb`. -/
def AcctConclAt (U : AcctUpdate) (w : Nat → BitVec 64) (sb : Nat) (pub : List WWord) : Prop :=
  ∃ P P' : Node,
    P = build w sb 0 U.levels (acctNode U.leaf U.acct (wordBytes w (((pub.drop 8).take 4).map (·.idx)))) ∧
    Wf true P ∧ P.isStub = false ∧ P'.isStub = false ∧
    rootOf P = wordBytes w ((pub.take 4).map (·.idx)) ∧
    P.get U.key = some (some (acctRLP U.acct (wordBytes w (((pub.drop 8).take 4).map (·.idx))))) ∧
    P.put U.key (acctRLP U.acct (wordBytes w (((pub.drop 12).take 4).map (·.idx)))) = some P' ∧
    rootOf P' = wordBytes w (((pub.drop 4).take 4).map (·.idx))

theorem AcctConclAt.levels_nil {U : AcctUpdate} {w : Nat → BitVec 64} (a b : Nat) (pub : List WWord)
    (hn : U.levels = []) : AcctConclAt U w a pub ↔ AcctConclAt U w b pub := by
  unfold AcctConclAt
  rw [hn]; rfl

theorem acctNode_inner (p : List Nat) (A : AcctConst) (s : Raw) : (acctNode p A s).inner = true := rfl

theorem acct_put (p : List Nat) (A : AcctConst) (s s' : Raw) :
    (acctNode p A s).put p (acctRLP A s') = some (acctNode p A s') := by
  simp only [acctNode, Node.put, ite_true]

theorem acct_get (p : List Nat) (A : AcctConst) (s : Raw) :
    (acctNode p A s).get p = some (some (acctRLP A s)) := by
  simp only [acctNode, get_leaf, ite_true]

theorem acctLen_eq (p : List Nat) (A : AcctConst) (sw : List Nat) : segsLen (acctSegs p A sw) = acctLen p A := by
  simp [acctLen, acctSegs, listSegs, segsLen, segsLen_append, hashRef, Seg.len]

theorem acct_digest (w : Nat → BitVec 64) (U : AcctUpdate) (sw : List Nat) (hsw : sw.length = 4) :
    SlabSound w (keccakLayW (segsLen (acctSegs U.leaf U.acct sw)) (segLay 0 (acctSegs U.leaf U.acct sw)))
      (fun out => Digest w out (acctNode U.leaf U.acct (wordBytes w sw)) ∧
        (acctNode U.leaf U.acct (wordBytes w sw)).enc.length = acctLen U.leaf U.acct) := by
  have hok := acctSegs_ok w U.leaf U.acct sw hsw
  have he := acctSegs_eval w U.leaf U.acct sw hsw
  refine (keccakLayW_digest w _ hok _ he).weaken fun out hout => ⟨hout, ?_⟩
  rw [← he, eval_length w _ 0 hok, acctLen_eq]

theorem acctBodyW_noPub (U : AcctUpdate) (pub : WVec 16) (st : WVec (64 * U.levels.length)) :
    Sym.NoPub (acctBodyW U pub st) := by
  unfold acctBodyW
  refine Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (chainW_noPub _ _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (chainW_noPub _ _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  exact Sym.NoPub.of fun _ => rfl

theorem acctBodyW_soundAt (w : Nat → BitVec 64) (U : AcctUpdate) (hU : U.ok = true) (pub : WVec 16)
    (st : WVec (64 * U.levels.length)) :
    SlabSound w (acctBodyW U pub st) (fun _ => AcctConclAt U w (st.words.headD default).idx pub.words) := by
  simp only [AcctUpdate.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hU
  obtain ⟨⟨⟨⟨⟨⟨hlv, hleaf⟩, hll⟩, hn⟩, hb⟩, hcode⟩, hc⟩ := hU
  have hpl : pub.words.length = 16 := pub.len_eq
  have h4 : ∀ i, i ≤ 12 → (((pub.words.drop i).take 4).map (·.idx)).length = 4 := by
    intro i hi; simp; omega
  unfold acctBodyW
  apply (acct_digest w U _ (h4 8 (by decide))).step; intro lp ⟨hlp, hlpl⟩
  apply (acct_digest w U _ (h4 12 (by decide))).step; intro lq ⟨hlq, hlql⟩
  apply (chainW_sound w _ U.levels 0 lp _ rfl hlp (hlpl ▸ hc)).step; intro rp ⟨hrp, _⟩
  apply (chainW_sound w _ U.levels 0 lq _ rfl hlq (hlql ▸ hc)).step; intro rq ⟨hrq, _⟩
  apply (emitRows_sound w _).step; intro _ hr1
  refine (emitRows_sound w _).weaken fun _ hr2 => ?_
  have e1 := eqRows_vals w _ _ (by simp [rp.len_eq, hpl]) hr1
  have e2 := eqRows_vals w _ _ (by simp [rq.len_eq, hpl]) hr2
  have hlv' : ∀ l ∈ U.levels, l.ok = true := hlv
  generalize (st.words.headD default).idx = sb at hrp hrq ⊢
  have hwf : Wf true (acctNode U.leaf U.acct (wordBytes w (((pub.words.drop 8).take 4).map (·.idx)))) := by
    exact .leaf (fun a ha => hleaf a ha) hll
      (acctRLP_small _ _ hn hb hcode (by rw [wordBytes_length, h4 8 (by decide)]))
  have hW : Wf true (build w sb 0 U.levels
      (acctNode U.leaf U.acct (wordBytes w (((pub.words.drop 8).take 4).map (·.idx))))) :=
    wf_build w sb _ hwf U.levels 0 hlv'
  refine ⟨_, build w sb 0 U.levels (acctNode U.leaf U.acct (wordBytes w (((pub.words.drop 12).take 4).map (·.idx)))),
    rfl, hW, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact build_not_stub w sb 0 U.levels _ (acctNode_inner _ _ _)
  · exact build_not_stub w sb 0 U.levels _ (acctNode_inner _ _ _)
  · unfold Digest at hrp; unfold rootOf
    rw [← hrp, wordBytes_vals, wordBytes_idx, WVec.vals, e1]
  · rw [AcctUpdate.key, get_build w sb _ _ U.levels 0 hlv']
    exact acct_get U.leaf U.acct _
  · rw [AcctUpdate.key]
    exact put_build w sb U.leaf _ _ _ (acct_put U.leaf U.acct _ _) U.levels 0 hlv'
  · unfold Digest at hrq; unfold rootOf
    rw [← hrq, wordBytes_vals, wordBytes_idx, WVec.vals, e2]
theorem acctBodyW_sound (w : Nat → BitVec 64) (U : AcctUpdate) (hU : U.ok = true) (pub : WVec 16)
    (st : WVec (64 * U.levels.length)) :
    SlabSound w (acctBodyW U pub st) (fun _ => AcctConcl U w pub.words) :=
  (acctBodyW_soundAt w U hU pub st).weaken fun _ ⟨P, P', _, h⟩ => ⟨P, P', h⟩

/-- The account circuit's path, with stub digests from the words that follow the 16 public ones. -/
theorem acctM_path (w : Nat → BitVec 64) (U : AcctUpdate) (hU : U.ok = true) :
    SlabSound w (acctM U) (fun pub => AcctConclAt U w ((pub.words.headD default).idx + 16) pub.words) := by
  refine ⟨fun s hrows => ?_⟩
  simp only [acctM, SlabM.run_bind, SlabM.run_pure] at hrows ⊢
  have h := (acctBodyW_soundAt w U hU _ _).hold _ hrows
  by_cases hn : U.levels = []
  · exact (AcctConclAt.levels_nil _ _ _ hn).mp h
  · rw [allocPrivVec_head (by intro h0; exact hn (List.eq_nil_of_length_eq_zero (by omega)))] at h
    exact h

theorem acctM_sound (w : Nat → BitVec 64) (U : AcctUpdate) (hU : U.ok = true) :
    SlabSoundPub w (acctM U) (fun pub => pub.vals w) (fun pub => AcctConcl U w pub.words) := by
  unfold acctM
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w 16) ?_ (fun _ _ => ?_) ?_
  · intro pub s
    exact (Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun st =>
      Sym.NoPub.bind (acctBodyW_noPub U pub st) fun _ => Sym.NoPub.pure _) s
  · simp only [SlabM.run_bind, SlabM.run_pure]
  · intro pub _
    exact (allocPrivVec_sound w _).step fun st _ => (acctBodyW_sound w U hU pub st).step fun _ h =>
      SlabSound.pure w pub (P := fun r : WVec 16 => AcctConcl U w r.words) h

/-- A write on an opened path is the write on the whole trie, in Ethereum's shape: the root after
it is the root of every canonical trie holding the updated contents. -/
theorem put_root_after {n : Nat} {P T : Node} (hT : CanonRoot n T) (h : Refines P T) {k : List Nat} {v : Raw}
    (hk : k.length = n) (hkn : Nibs k) {P' : Node} (hs : P.put k v = some P') (hP' : P'.isStub = false) :
    ∀ V, CanonRoot n V → (∀ k', k'.length = n → V.get k' = if k' = k then some (some v) else T.get k') →
      rootOf P' = rootOf V := by
  intro V hV hVg
  obtain ⟨T', hT', hr⟩ := refines_put h k v P' hs
  obtain ⟨T'', hT'', _, hget⟩ := put_get (canonRoot_shaped hT) k v hk hkn
  rw [hT'] at hT''; cases hT''
  have hc : CanonRoot n T' := by
    rcases hT with rfl | hc
    · simp [Node.put] at hT'; subst hT'; exact .inr (.leaf hk hkn)
    · exact .inr (put_canon hc k v T' hk hkn hT')
  have := canonRoot_unique hc hV (fun k' hk' => (hget k' hk').trans (hVg k' hk').symm)
  subst this
  unfold rootOf; rw [(refines_enc hr).2 hP']

/-- **Replacing an account on an opened path with the state root moves the state root.** As
`write_root`, for a leaf value replaced by another (`put`): either Keccak-256 has a collision, or
`T` holds `a` at `key` and `rootOf P'` is the root of every trie in Ethereum's shape holding
`T`'s contents with `a'` at `key`. The circuit's part is `P` and `P'` (`AcctConcl`); the
collision is between two of the nodes that `P` and `T` hash. -/
theorem put_root {P P' T : Node} (hwf : Wf true P) (hst : P.isStub = false) (hst' : P'.isStub = false)
    (hT : CanonRoot 64 T) (hv : Vals T) (hroot : rootOf P = rootOf T)
    {key : List Nat} (hk : key.length = 64) (hkn : Nibs key) {a a' : Raw}
    (hg : P.get key = some (some a)) (hs : P.put key a' = some P') :
    Clash (P.nodes ++ T.nodes) ∨ (T.get key = some (some a) ∧
      ∀ V, CanonRoot 64 V → (∀ k, k.length = 64 → V.get k = if k = key then some (some a') else T.get k) →
        rootOf V = rootOf P') := by
  rcases refines_of_root hwf (canonRoot_wf hT (by decide) hv) hst hroot with href | hc
  · exact .inr ⟨refines_get href _ _ hg, fun V hV hVg => (put_root_after hT href hk hkn hs hst' V hV hVg).symm⟩
  · exact .inl hc

#assert_std_axioms put_root

/-- The opened path the account circuit's witness `w` spells above the account leaf with storage
root `s`: its stub digests are the words from 16 on. -/
def acctPath (U : AcctUpdate) (w : Nat → BitVec 64) (s : Raw) : Node :=
  build w 16 0 U.levels (acctNode U.leaf U.acct s)

theorem acctM_soundAt (w : Nat → BitVec 64) (U : AcctUpdate) (hU : U.ok = true) :
    SlabSoundPub w (acctM U) (fun pub => pub.vals w)
      (fun pub => AcctConclAt U w ((pub.words.headD default).idx + 16) pub.words) :=
  ⟨(acctM_sound w U hU).pub_map, acctM_path w U hU⟩

/-- **An accepted account update moves the state root.** For every state trie `T` in Ethereum's
shape (keys of 64 nibbles, values shorter than `2 ^ 32` bytes) whose root is the published
state root before: the witness opens a path `P` under that root (the one it spells, `acctPath`), and either two of the nodes that
`P` and `T` hash have one Keccak-256 digest, or `T` holds at
`U.key` the account with the kept nonce, balance and code hash and the published storage root
before, and the published state root after is the root of every trie in that shape holding
`T`'s contents with that account's storage root replaced by the published one after.
Who discharges the hypotheses: `CanonRoot 64 T`, `Vals T` and `rootOf T` are facts about the
chain's state; `U.ok` and the key's shape are `decide` on the concrete update. -/
theorem acct_root (U : AcctUpdate) (hU : U.ok = true) (hk : U.key.length = 64) (hkn : Nibs U.key)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (acctCircuit U).Sat pubIo w)
    (T : Node) (hT : CanonRoot 64 T) (hv : Vals T) (hroot : rootOf T = pubBytes pubIo 0) :
    ∃ P : Node, P = acctPath U w (pubBytes pubIo 2) ∧ Wf true P ∧ rootOf P = pubBytes pubIo 0 ∧
      (Clash (P.nodes ++ T.nodes) ∨
      (T.get U.key = some (some (acctRLP U.acct (pubBytes pubIo 2))) ∧
      ∀ V, CanonRoot 64 V → (∀ k, k.length = 64 → V.get k =
          if k = U.key then some (some (acctRLP U.acct (pubBytes pubIo 3))) else T.get k) →
        rootOf V = pubBytes pubIo 1)) := by
  obtain ⟨hpub, P, P', hP, hwf, hst, hst', hr, hg, hs, hr'⟩ := SlabM.run_sound (acctM_soundAt w U hU) hsat
  have h0 : (((acctM U).run SlabSt.empty).1.words.headD default).idx = 0 := by
    simp only [acctM, SlabM.run_bind, SlabM.run_pure]; rfl
  rw [h0] at hP
  generalize ((acctM U).run SlabSt.empty).1 = pub at hpub hP hwf hst hst' hr hg hs hr'
  have hb : ∀ i, wordBytes w (((pub.words.drop (4 * i)).take 4).map (·.idx)) = pubBytes pubIo i := by
    intro i; rw [wordBytes_idx, pubBytes, hpub, WVec.vals, List.map_take, List.map_drop]
  have hb2 := hb 2; have hb3 := hb 3
  simp only [show 4 * 2 = 8 by rfl, show 4 * 3 = 12 by rfl] at hb2 hb3
  rw [hb2] at hg hP; rw [hb3] at hs
  have hr0 : rootOf P = pubBytes pubIo 0 := by rw [hr, ← hb 0]; simp
  have hr1 : rootOf P' = pubBytes pubIo 1 := by rw [hr', ← hb 1]
  refine ⟨P, hP, hwf, hr0, ?_⟩
  rw [← hr1]
  exact put_root hwf hst hst' hT hv (hr0.trans hroot.symm) hk hkn hg hs

#assert_std_axioms acct_root

end Dreggference.Evm.TrieCircuit

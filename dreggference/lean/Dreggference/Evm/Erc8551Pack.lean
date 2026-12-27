-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551GateSound
import Dreggference.Evm.Erc8551GateSettle
import Dreggference.Evm.LowerBase
import Dreggference.Evm.LowerKeccak
import PanZk.Keccak.Keccak256Slab

/-!
# Statements of a proof as words a contract hashes

`KeccakSlabFront` hashes a proof's public words as a block: their number, then each word's index and value, all
little-endian (`blockBytes`, `rootOf`). No boundary of that block is a word boundary. `pack` lays pieces, each a number of
bytes and an expression, into 32-byte words, cutting a piece where a word ends; `pack_bytes` says that the words hold the
pieces' bytes in a row. `blockHash entries` is the block's hash for a list of indices with expressions, and `blockHash_ev`
its value.
-/

namespace Dreggference.Evm.Erc8551.Verifier
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate Dreggference.Evm.P3OrdinaryRun
open Dsig.Compiler.SlabKeccak (le8 byteOf)
open PanZk.Keccak.Keccak256Slab (bswap64 bswap64_le8)
open Dreggference.Evm.P3WideTimes (word)
set_option autoImplicit false

/-! ## The encoding -/

def idx (i : Nat) : Bytes := [UInt8.ofNat (i % 256), UInt8.ofNat (i / 256)]

/-- One block of public words: their number, and each index with its word, all little-endian. -/
def blockBytes (pub : List (Nat × BitVec 64)) : Bytes := idx pub.length ++ pub.flatMap fun e => idx e.1 ++ le8 e.2

/-- `keccak (01 00 ‖ keccak block)`: the statement root of one block. -/
def rootOf (block : Bytes) : Nat := keccakNat ([1, 0] ++ word (keccakNat block))

/-! ## Bytes and numbers -/

theorem keccak_lt (b : Bytes) : keccakNat b < 2 ^ 256 := U256.toNat_lt _

theorem word_toNat {b : Bytes} (h : b.length = 32) : word (Bytes.toNat b) = b := by
  have e := Sym.toBytes_toU256 b h
  have n : Nat.toU256 (Bytes.toNat b) = Bytes.toU256 b := by
    apply U256.toNat_inj
    rw [Sym.toNat_lit_small (by have := Bytes.toNat_lt b; rw [h] at this; simpa using this), ← Sym.toNat_toBytes (Bytes.toU256 b), e]
  show (Nat.toU256 (Bytes.toNat b)).toBytes = b
  rw [n, e]

theorem le8_length (v : BitVec 64) : (le8 v).length = 8 := rfl

theorem toNat_le8 (v : BitVec 64) : Bytes.toNat (le8 v) = v.toNat % 2 ^ 8 * 2 ^ 56 + v.toNat / 2 ^ 8 % 2 ^ 8 * 2 ^ 48 +
    v.toNat / 2 ^ 16 % 2 ^ 8 * 2 ^ 40 + v.toNat / 2 ^ 24 % 2 ^ 8 * 2 ^ 32 + v.toNat / 2 ^ 32 % 2 ^ 8 * 2 ^ 24 +
    v.toNat / 2 ^ 40 % 2 ^ 8 * 2 ^ 16 + v.toNat / 2 ^ 48 % 2 ^ 8 * 2 ^ 8 + v.toNat / 2 ^ 56 % 2 ^ 8 := by
  simp only [le8, byteOf, Bytes.toNat, Bytes.toNat.go, UInt8.toNat_ofNat']
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul, Nat.reducePow]
  omega

theorem toNat_be8 (n : Nat) : Bytes.toNat (le8 (bswap64 (BitVec.ofNat 64 n))) = n % 2 ^ 64 := by
  rw [bswap64_le8]
  simp only [le8, byteOf, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Bytes.toNat, Bytes.toNat.go,
    UInt8.toNat_ofNat', BitVec.toNat_ofNat]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul, Nat.reducePow]
  omega

/-- A word index as the two bytes the statement has. -/
def le16 (i : Nat) : Nat := i % 256 * 256 + i / 256

theorem toNat_idx {i : Nat} (h : i < 2 ^ 16) : Bytes.toNat (idx i) = le16 i := by
  simp only [idx, Bytes.toNat, Bytes.toNat.go, UInt8.toNat_ofNat', le16]
  omega

/-- The two words whose first 34 bytes are `01 00 ‖ keccak b`. -/
theorem root_words (b : Bytes) : keccakNat ((abi [0x0100 * 2 ^ 240 + keccakNat b / 2 ^ 16, keccakNat b * 2 ^ 240 % 2 ^ 256]).take 34) = rootOf b := by
  have k := keccak_lt b
  let p0 : Bytes := [1, 0] ++ (word (keccakNat b)).take 30
  let p1 : Bytes := (word (keccakNat b)).drop 30 ++ List.replicate 30 0
  have wl : (word (keccakNat b)).length = 32 := rfl
  have wn : Bytes.toNat (word (keccakNat b)) = keccakNat b := by
    show Bytes.toNat (Nat.toU256 (keccakNat b)).toBytes = _
    rw [Sym.toNat_toBytes, Sym.toNat_lit_small k]
  have hd : ((word (keccakNat b)).drop 30).length = 2 := by rw [List.length_drop, wl]
  have ht : ((word (keccakNat b)).take 30).length = 30 := by rw [List.length_take, wl]; rfl
  have cut := wn
  rw [← List.take_append_drop 30 (word (keccakNat b)), toNat_append, hd] at cut
  have m1 := Bytes.toNat_lt ((word (keccakNat b)).drop 30)
  rw [hd] at m1
  have e0 : 0x0100 * 2 ^ 240 + keccakNat b / 2 ^ 16 = Bytes.toNat p0 := by
    simp only [p0]; rw [toNat_append, ht, show Bytes.toNat [1, 0] = 256 by decide, show 0x0100 * 2 ^ 240 = 256 * 256 ^ 30 by decide]
    generalize Bytes.toNat ((word (keccakNat b)).take 30) = x at cut ⊢
    generalize Bytes.toNat ((word (keccakNat b)).drop 30) = y at cut m1 ⊢
    congr 1; omega
  have e1 : keccakNat b * 2 ^ 240 % 2 ^ 256 = Bytes.toNat p1 := by
    simp only [p1]; rw [toNat_append, List.length_replicate, show Bytes.toNat (List.replicate 30 0) = 0 by decide]; omega
  rw [e0, e1]
  simp only [abi, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [word_toNat (b := p0) (by simp [p0, ht]), word_toNat (b := p1) (by simp [p1, hd])]
  unfold rootOf; congr 1

/-! ## Packing -/

/-- The words of the pieces `(bytes, value)`, after a word of which `used` bytes are taken by `acc`. -/
def packFrom (acc : Exp) (used : Nat) : List (Nat × Exp) → List Exp
  | [] => [acc]
  | (n, e) :: ps =>
    if used + n < 32 then packFrom (acc + shl e (8 * (32 - used - n))) (used + n) ps
    else (acc + shr e (8 * (used + n - 32))) :: packFrom (shl e (8 * (64 - used - n))) (used + n - 32) ps

def pack (ps : List (Nat × Exp)) : List Exp := packFrom (.lit 0) 0 ps

section
variable {ctx : CallContext} {σ : St}

/-- The pieces have the values of these bytes. -/
def Spells (ctx : CallContext) (σ : St) : List (Nat × Exp) → List Bytes → Prop
  | [], [] => True
  | (n, e) :: ps, b :: bs => (b.length = n ∧ n ≤ 32 ∧ e.ev ctx σ = Bytes.toNat b) ∧ Spells ctx σ ps bs
  | _, _ => False

theorem Spells.append : ∀ {ps qs : List (Nat × Exp)} {bs cs : List Bytes}, Spells ctx σ ps bs → Spells ctx σ qs cs → Spells ctx σ (ps ++ qs) (bs ++ cs)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, h.2.append h'⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim

theorem zeros (n : Nat) : Bytes.toNat (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', toNat_append, ih]; rfl

theorem toNat_pad (b : Bytes) (n : Nat) : Bytes.toNat (b ++ List.replicate n 0) = Bytes.toNat b * 256 ^ n := by
  rw [toNat_append, zeros, List.length_replicate, Nat.add_zero]

theorem pow8 (n : Nat) : 2 ^ (8 * n) = 256 ^ n := by rw [Nat.pow_mul]

theorem packFrom_bytes : ∀ (ps : List (Nat × Exp)) (bs : List Bytes) (acc : Exp) (b : Bytes), b.length < 32 →
    acc.ev ctx σ = Bytes.toNat (b ++ List.replicate (32 - b.length) 0) → Spells ctx σ ps bs →
    ∃ z, abi ((Args.ofList (packFrom acc b.length ps)).ev ctx σ) = b ++ bs.flatten ++ List.replicate z 0
  | [], [], acc, b, hb, ha, _ => by
    refine ⟨32 - b.length, ?_⟩
    simp only [packFrom, Args.ofList, Args.ev, abi, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatten_nil]
    rw [ha, word_toNat (by simp; omega)]
  | [], _ :: _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, h => h.elim
  | (n, e) :: ps, c :: bs, acc, b, hb, ha, ⟨⟨hn, h32, he⟩, hs⟩ => by
    subst hn
    have hc := Bytes.toNat_lt c
    have hB := Bytes.toNat_lt b
    have two : (2 : Nat) ^ 256 = 256 ^ 32 := by decide
    rw [toNat_pad] at ha
    unfold packFrom
    by_cases h : b.length + c.length < 32
    · rw [ite_eq_left h]
      have v : (acc + shl e (8 * (32 - b.length - c.length))).ev ctx σ = Bytes.toNat ((b ++ c) ++ List.replicate (32 - (b ++ c).length) 0) := by
        have r : 32 - b.length = c.length + (32 - b.length - c.length) := by omega
        have small : Bytes.toNat c * 256 ^ (32 - b.length - c.length) < 256 ^ (32 - b.length) := by
          conv => rhs; rw [r, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by decide))
        have fits : Bytes.toNat b * 256 ^ (32 - b.length) + 256 ^ (32 - b.length) ≤ 256 ^ 32 := by
          rw [← Nat.succ_mul, show (32 : Nat) = b.length + (32 - b.length) by omega, Nat.pow_add, show b.length + (32 - b.length) - b.length = 32 - b.length by omega]
          exact Nat.mul_le_mul_right _ hB
        rw [ev_add, ev_shl _ _ (by omega), he, ha, pow8, toNat_pad, toNat_append, List.length_append, show 32 - (b.length + c.length) = 32 - b.length - c.length by omega,
          Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, ← r, two]
        rw [Nat.mod_eq_of_lt (a := Bytes.toNat c * _) (by omega), Nat.mod_eq_of_lt (by omega)]
      have ih := packFrom_bytes ps bs _ (b ++ c) (by simpa using h) v hs
      rw [List.length_append] at ih
      obtain ⟨z, hz⟩ := ih
      exact ⟨z, by rw [hz]; simp⟩
    · rw [ite_eq_right h]
      -- the piece is cut after `32 - b.length` bytes
      let k := 32 - b.length
      have hk : (c.take k).length = k := by rw [List.length_take]; omega
      have hr : (c.drop k).length = b.length + c.length - 32 := by rw [List.length_drop]; omega
      have cut : Bytes.toNat c = Bytes.toNat (c.take k) * 256 ^ (b.length + c.length - 32) + Bytes.toNat (c.drop k) := by
        conv => lhs; rw [← List.take_append_drop k c, toNat_append, hr]
      have lo := Bytes.toNat_lt (c.drop k)
      rw [hr] at lo
      have hi := Bytes.toNat_lt (c.take k)
      rw [hk] at hi
      have pos : 0 < 256 ^ (b.length + c.length - 32) := Nat.pow_pos (by decide)
      have v1 : (acc + shr e (8 * (b.length + c.length - 32))).ev ctx σ = Bytes.toNat (b ++ c.take k) := by
        have q : Bytes.toNat c / 256 ^ (b.length + c.length - 32) = Bytes.toNat (c.take k) := by
          rw [cut, Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt lo, Nat.add_zero]
        have fits := Bytes.toNat_lt (b ++ c.take k)
        rw [toNat_append, List.length_append, hk, show b.length + k = 32 by omega] at fits
        rw [ev_add, ev_shr _ _ (by omega), he, ha, pow8, q, toNat_append, hk, two, Nat.mod_eq_of_lt fits]
      have v2 : (shl e (8 * (64 - b.length - c.length))).ev ctx σ = Bytes.toNat (c.drop k ++ List.replicate (32 - (c.drop k).length) 0) := by
        have r : 64 - b.length - c.length = 32 - (b.length + c.length - 32) := by omega
        have full : 256 ^ (b.length + c.length - 32) * 256 ^ (32 - (b.length + c.length - 32)) = 256 ^ 32 := by
          rw [← Nat.pow_add]; congr 1; omega
        have small : Bytes.toNat (c.drop k) * 256 ^ (32 - (b.length + c.length - 32)) < 256 ^ 32 := by
          rw [← full]; exact Nat.mul_lt_mul_of_pos_right lo (Nat.pow_pos (by decide))
        rw [ev_shl _ _ (by omega), he, pow8, toNat_pad, hr, cut, r, Nat.add_mul, Nat.mul_assoc, full, two, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt small]
      obtain ⟨z, hz⟩ := packFrom_bytes ps bs _ (c.drop k) (by omega) v2 hs
      rw [hr] at hz
      refine ⟨z, ?_⟩
      simp only [Args.ofList, Args.ev, abi, List.flatMap_cons] at hz ⊢
      rw [hz, v1, word_toNat (by rw [List.length_append, hk]; omega), List.flatten_cons]
      conv => rhs; rw [← List.take_append_drop k c]
      simp only [List.append_assoc]

/-- **The packed words hold the pieces' bytes.** -/
theorem pack_bytes {ps : List (Nat × Exp)} {bs : List Bytes} (h : Spells ctx σ ps bs) :
    (abi ((Args.ofList (pack ps)).ev ctx σ)).take bs.flatten.length = bs.flatten := by
  obtain ⟨z, hz⟩ := packFrom_bytes ps bs (.lit 0) [] (by decide) (by rw [ev_lit]; decide) h
  show (abi ((Args.ofList (packFrom (.lit 0) 0 ps)).ev ctx σ)).take _ = _
  rw [show packFrom (.lit 0) 0 ps = packFrom (.lit 0) ([] : Bytes).length ps from rfl, hz, List.nil_append, List.take_left' rfl]

/-! ## A block of public words -/

def entryPieces (e : Nat × Exp) : List (Nat × Exp) := [(2, .lit (le16 e.1)), (8, e.2)]

/-- The hash of the block of these indices with these values (each the number that the word's eight bytes, lowest first,
are as a big-endian one). -/
def blockHash (es : List (Nat × Exp)) : Exp :=
  .hash (2 + 10 * es.length) (.ofList (pack ((2, .lit (le16 es.length)) :: es.flatMap entryPieces)))

/-- The entries are these public words. -/
def Holds (ctx : CallContext) (σ : St) : List (Nat × Exp) → List (Nat × BitVec 64) → Prop
  | [], [] => True
  | (i, e) :: es, (j, v) :: vs => (i = j ∧ i < 2 ^ 16 ∧ e.ev ctx σ = Bytes.toNat (le8 v)) ∧ Holds ctx σ es vs
  | _, _ => False

theorem Holds.append : ∀ {es fs : List (Nat × Exp)} {vs ws : List (Nat × BitVec 64)}, Holds ctx σ es vs → Holds ctx σ fs ws → Holds ctx σ (es ++ fs) (vs ++ ws)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, h.2.append h'⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim

theorem Holds.flatMap {α : Type} {f : α → List (Nat × Exp)} {g : α → List (Nat × BitVec 64)} : ∀ {l : List α}, (∀ a ∈ l, Holds ctx σ (f a) (g a)) →
    Holds ctx σ (l.flatMap f) (l.flatMap g)
  | [], _ => trivial
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a List.mem_cons_self).append (Holds.flatMap fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem Holds.length : ∀ {es : List (Nat × Exp)} {vs : List (Nat × BitVec 64)}, Holds ctx σ es vs → es.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [List.length_cons, List.length_cons, h.2.length]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem ev_idx {i : Nat} (h : i < 2 ^ 16) : (Exp.lit (le16 i)).ev ctx σ = Bytes.toNat (idx i) := by
  rw [toNat_idx h, ev_lit, Nat.mod_eq_of_lt (by unfold le16; omega)]

theorem Holds.spells : ∀ {es : List (Nat × Exp)} {vs : List (Nat × BitVec 64)}, Holds ctx σ es vs →
    Spells ctx σ (es.flatMap entryPieces) (vs.flatMap fun v => [idx v.1, le8 v.2])
  | [], [], _ => trivial
  | (i, e) :: es, (j, v) :: vs, ⟨⟨h1, h2, h3⟩, h⟩ => by
    subst h1
    exact ⟨⟨rfl, by decide, ev_idx h2⟩, ⟨rfl, by decide, h3⟩, h.spells⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem flat_entries (vs : List (Nat × BitVec 64)) : (vs.flatMap fun v => [idx v.1, le8 v.2]).flatten = vs.flatMap fun e => idx e.1 ++ le8 e.2 := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.flatten_cons, ih, List.append_assoc]

theorem blockBytes_length (vs : List (Nat × BitVec 64)) : (blockBytes vs).length = 2 + 10 * vs.length := by
  have : ∀ l : List (Nat × BitVec 64), (l.flatMap fun e => idx e.1 ++ le8 e.2).length = 10 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons v l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_append, List.length_cons, le8_length]; simp only [idx, List.length_cons, List.length_nil]; omega
  rw [blockBytes, List.length_append, this]; rfl

/-- **`blockHash` is the hash of the block.** -/
theorem blockHash_ev {es : List (Nat × Exp)} {vs : List (Nat × BitVec 64)} (h : Holds ctx σ es vs) (hl : vs.length < 2 ^ 16) :
    (blockHash es).ev ctx σ = keccakNat (blockBytes vs) := by
  have s : Spells ctx σ ((2, .lit (le16 es.length)) :: es.flatMap entryPieces) (idx vs.length :: vs.flatMap fun v => [idx v.1, le8 v.2]) :=
    ⟨⟨rfl, by decide, by rw [h.length]; exact ev_idx hl⟩, h.spells⟩
  have b := pack_bytes s
  rw [List.flatten_cons, flat_entries, show idx vs.length ++ (vs.flatMap fun e => idx e.1 ++ le8 e.2) = blockBytes vs from rfl, blockBytes_length, ← h.length] at b
  rw [blockHash, ev_hash, b]

/-- The statement root for one block of public words with the given hash. -/
def rootE (inner : Exp) : Exp := .hash 34 (.ofList [.lit (0x0100 * 2 ^ 240) + shr inner 16, shl inner 240])

theorem rootE_ev {e : Exp} {b : Bytes} (h : e.ev ctx σ = keccakNat b) : (rootE e).ev ctx σ = rootOf b := by
  have k := keccak_lt b
  show keccakNat ((abi [(Exp.lit (0x0100 * 2 ^ 240) + shr e 16).ev ctx σ, (shl e 240).ev ctx σ]).take 34) = _
  rw [ev_add, ev_lit, ev_shr _ _ (by omega), ev_shl _ _ (by omega), h,
    show (0x0100 * 2 ^ 240 % 2 ^ 256 + keccakNat b / 2 ^ 16) % 2 ^ 256 = 0x0100 * 2 ^ 240 + keccakNat b / 2 ^ 16 by omega]
  exact root_words b

/-! ## Values of words -/

/-- Bits `[lo, lo + 8 n)` of `x`, the lowest byte first, in eight bytes. -/
def swapE (x : Exp) (lo n : Nat) : Exp :=
  ((List.range n).map fun t => shl (field x (lo + 8 * t) 8) (8 * (7 - t))).foldl (· + ·) (.lit 0)

def limbE (x : Exp) (k : Nat) : Exp := field x (64 * k) 64

theorem limbE_ev {e : Exp} {x k : Nat} (h : e.ev ctx σ = x) (hk : k < 4) :
    (limbE e k).ev ctx σ = Bytes.toNat (le8 (bswap64 (BitVec.ofNat 64 (x / 2 ^ (64 * k))))) := by
  rw [limbE, ev_field _ _ (by omega) (by omega), h, toNat_be8]

theorem swap_term {e : Exp} {x lo t : Nat} (h : e.ev ctx σ = x) (hl : lo < 200) (ht : t < 8) :
    (shl (field e (lo + 8 * t) 8) (8 * (7 - t))).ev ctx σ = x / 2 ^ lo / 2 ^ (8 * t) % 2 ^ 8 * 2 ^ (8 * (7 - t)) := by
  rw [ev_shl _ _ (by omega), ev_field _ _ (by omega) (by omega), h, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mod_eq_of_lt]
  have h1 : x / 2 ^ (lo + 8 * t) % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  calc _ < 2 ^ 8 * 2 ^ (8 * (7 - t)) := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
    _ = 2 ^ (8 + 8 * (7 - t)) := (Nat.pow_add ..).symm
    _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)

/-- An amount in units of `2^40` wei. -/
theorem swap7_ev {e : Exp} {x : Nat} (h : e.ev ctx σ = x) (hx : x < 2 ^ 96) :
    (swapE e 40 7).ev ctx σ = Bytes.toNat (le8 (BitVec.ofNat 64 (x / 2 ^ 40))) := by
  rw [toNat_le8]
  have f := fun t (ht : t < 8) => swap_term (ctx := ctx) (σ := σ) (lo := 40) (t := t) h (by decide) ht
  simp only [swapE, show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  simp only [ev_add, ev_lit, f 0 (by decide), f 1 (by decide), f 2 (by decide), f 3 (by decide), f 4 (by decide), f 5 (by decide), f 6 (by decide),
    BitVec.toNat_ofNat]
  have hy : x / 2 ^ 40 < 2 ^ 56 := by omega
  generalize x / 2 ^ 40 = y at hy ⊢
  rw [Nat.mod_eq_of_lt (show y < 2 ^ 64 by omega), show y / 2 ^ 56 = 0 from Nat.div_eq_of_lt hy]
  have lt : ∀ k, y / 2 ^ k % 2 ^ 8 < 2 ^ 8 := fun k => Nat.mod_lt _ (by decide)
  have l0 := lt 0; have l1 := lt 8; have l2 := lt 16; have l3 := lt 24; have l4 := lt 32; have l5 := lt 40; have l6 := lt 48
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul, Nat.reduceSub, Nat.zero_mod] at l0 ⊢
  generalize y % 2 ^ 8 = b0 at *
  generalize y / 2 ^ 8 % 2 ^ 8 = b1 at *
  generalize y / 2 ^ 16 % 2 ^ 8 = b2 at *
  generalize y / 2 ^ 24 % 2 ^ 8 = b3 at *
  generalize y / 2 ^ 32 % 2 ^ 8 = b4 at *
  generalize y / 2 ^ 40 % 2 ^ 8 = b5 at *
  generalize y / 2 ^ 48 % 2 ^ 8 = b6 at *
  omega

/-- A number below `2^32`. -/
theorem swap4_ev {e : Exp} {x : Nat} (h : e.ev ctx σ = x) (hx : x < 2 ^ 32) : (swapE e 0 4).ev ctx σ = Bytes.toNat (le8 (BitVec.ofNat 64 x)) := by
  rw [toNat_le8]
  have f := fun t (ht : t < 8) => swap_term (ctx := ctx) (σ := σ) (lo := 0) (t := t) h (by decide) ht
  simp only [swapE, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  simp only [ev_add, ev_lit, f 0 (by decide), f 1 (by decide), f 2 (by decide), f 3 (by decide), BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)]
  have lt : ∀ k, x / 2 ^ k % 2 ^ 8 < 2 ^ 8 := fun k => Nat.mod_lt _ (by decide)
  have l0 := lt 0; have l1 := lt 8; have l2 := lt 16; have l3 := lt 24
  have z4 : x / 2 ^ 32 = 0 := Nat.div_eq_of_lt hx
  have z5 : x / 2 ^ 40 = 0 := Nat.div_eq_of_lt (by omega)
  have z6 : x / 2 ^ 48 = 0 := Nat.div_eq_of_lt (by omega)
  have z7 : x / 2 ^ 56 = 0 := Nat.div_eq_of_lt (by omega)
  rw [z4, z5, z6, z7]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul, Nat.reduceSub, Nat.zero_mod] at l0 ⊢
  generalize x % 2 ^ 8 = b0 at *
  generalize x / 2 ^ 8 % 2 ^ 8 = b1 at *
  generalize x / 2 ^ 16 % 2 ^ 8 = b2 at *
  generalize x / 2 ^ 24 % 2 ^ 8 = b3 at *
  omega

private theorem swap8_fold (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (l0 : b0 < 2 ^ 8) (l1 : b1 < 2 ^ 8) (l2 : b2 < 2 ^ 8) (l3 : b3 < 2 ^ 8)
    (l4 : b4 < 2 ^ 8) (l5 : b5 < 2 ^ 8) (l6 : b6 < 2 ^ 8) (l7 : b7 < 2 ^ 8) :
    ((((((((0 + b0 * 2 ^ 56) % 2 ^ 256 + b1 * 2 ^ 48) % 2 ^ 256 + b2 * 2 ^ 40) % 2 ^ 256 +
      b3 * 2 ^ 32) % 2 ^ 256 + b4 * 2 ^ 24) % 2 ^ 256 + b5 * 2 ^ 16) % 2 ^ 256 +
      b6 * 2 ^ 8) % 2 ^ 256 + b7 * 1) % 2 ^ 256 =
      b0 * 2 ^ 56 + b1 * 2 ^ 48 + b2 * 2 ^ 40 + b3 * 2 ^ 32 +
      b4 * 2 ^ 24 + b5 * 2 ^ 16 + b6 * 2 ^ 8 + b7 := by
  simp only [Nat.reducePow] at *
  omega

/-- A number below `2^64`. -/
theorem swap8_ev {e : Exp} {x : Nat} (h : e.ev ctx σ = x) (hx : x < 2 ^ 64) :
    (swapE e 0 8).ev ctx σ = Bytes.toNat (le8 (BitVec.ofNat 64 x)) := by
  rw [toNat_le8]
  have f := fun t (ht : t < 8) => swap_term (ctx := ctx) (σ := σ) (lo := 0) (t := t) h (by decide) ht
  simp only [swapE, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  simp only [ev_add, ev_lit, f 0 (by decide), f 1 (by decide), f 2 (by decide), f 3 (by decide),
    f 4 (by decide), f 5 (by decide), f 6 (by decide), f 7 (by decide), BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx]
  have lt : ∀ k, x / 2 ^ k % 2 ^ 8 < 2 ^ 8 := fun k => Nat.mod_lt _ (by decide)
  have l0 := lt 0; have l1 := lt 8; have l2 := lt 16; have l3 := lt 24
  have l4 := lt 32; have l5 := lt 40; have l6 := lt 48; have l7 := lt 56
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul, Nat.reduceSub, Nat.zero_mod] at l0 ⊢
  exact swap8_fold _ _ _ _ _ _ _ _ l0 l1 l2 l3 l4 l5 l6 l7

theorem flag_ev {e : Exp} {n : Nat} (h : e.ev ctx σ = n) (hn : n < 2) :
    (e * .lit (2 ^ 64 - 1)).ev ctx σ = Bytes.toNat (le8 (if n = 0 then 0#64 else BitVec.allOnes 64)) := by
  show e.ev ctx σ * ((2 ^ 64 - 1) % 2 ^ 256) % 2 ^ 256 = _
  rw [h]
  rcases (by omega : n = 0 ∨ n = 1) with r | r <;> subst r <;> decide

theorem byte_ev {e : Exp} {n : Nat} (h : e.ev ctx σ = n) (hn : n < 256) : (shl e 56).ev ctx σ = Bytes.toNat (le8 (BitVec.ofNat 64 n)) := by
  rw [toNat_le8, ev_shl _ _ (by omega), h, BitVec.toNat_ofNat]; omega

end

#assert_std_axioms pack_bytes blockHash_ev rootE_ev swap7_ev swap4_ev

end Dreggference.Evm.Erc8551.Verifier

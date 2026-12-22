-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Erc8551Verifier
import Dreggference.Evm.LowerBase
import Dreggference.Evm.LowerKeccak
import PanZk.Zkvm.WithdrawalScreen

/-!
# The statement of a screened claim

`Erc8551Verifier.checkScreen` hashes four words and asks the pinned proof verifier for a proof on that root. Here
is what the root is of: `screen_root` says that it is the statement root of the screen circuit's public words for
the claim's digest, the opened withdrawal and the opened verdict (`publicWords`), in the encoding that
`KeccakSlabFront` hashes (`blockBytes`, `rootOf`).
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

/-! ## The opened claim -/

structure Opening where
  recipient : Nat
  amount : Nat
  balance : Nat
  isNew : Nat
  verdict : Nat
  context : Nat

structure Opening.Ok (o : Opening) : Prop where
  recipient : o.recipient < 2 ^ 160
  amount : o.amount < 2 ^ 96
  balance : o.balance < 2 ^ 96
  isNew : o.isNew < 2
  verdict : o.verdict < 256

/-- The claim it opens, of a model and a policy. -/
def Opening.claim (o : Opening) (model policy : Nat) : Claim :=
  ⟨model, keccakNat (abi [o.recipient, o.amount, o.balance, o.isNew]), keccakNat [UInt8.ofNat o.verdict], policy, o.context⟩

/-- The withdrawal as the circuit reads it. -/
def Opening.withdrawal (o : Opening) : PanZk.Zkvm.WithdrawalScreen.Withdrawal where
  r0 := bswap64 (BitVec.ofNat 64 (o.recipient / 2 ^ 128))
  r1 := bswap64 (BitVec.ofNat 64 (o.recipient / 2 ^ 64))
  r2 := bswap64 (BitVec.ofNat 64 o.recipient)
  amount := BitVec.ofNat 64 (o.amount / 2 ^ 40)
  balance := BitVec.ofNat 64 (o.balance / 2 ^ 40)
  isNew := if o.isNew = 0 then 0#64 else BitVec.allOnes 64

/-- A digest as the four words of its bytes. -/
def digestWords (d : Nat) : List (BitVec 64) :=
  [bswap64 (BitVec.ofNat 64 (d / 2 ^ 192)), bswap64 (BitVec.ofNat 64 (d / 2 ^ 128)), bswap64 (BitVec.ofNat 64 (d / 2 ^ 64)),
    bswap64 (BitVec.ofNat 64 d)]

/-- The screen's public words. -/
def publicWords (d : Nat) (o : Opening) : List (BitVec 64) := digestWords d ++ o.withdrawal.words ++ [BitVec.ofNat 64 o.verdict]

/-- With their indices: the first ten, and the verdict's. -/
def publicPairs (last d : Nat) (o : Opening) : List (Nat × BitVec 64) := ((List.range 10) ++ [last]).zip (publicWords d o)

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

theorem toNat_idx {i : Nat} (h : i < 2 ^ 16) : Bytes.toNat (idx i) = le16 i := by
  simp only [idx, Bytes.toNat, Bytes.toNat.go, UInt8.toNat_ofNat', le16]
  omega

/-! ## The four words -/

section
variable {ctx : CallContext} {σ : St}

/-- The value of `swapE`: the number whose bytes are those of the units, lowest first. -/
theorem swapE_ev {e : Exp} {x : Nat} (h : e.ev ctx σ = x) (hx : x < 2 ^ 96) :
    (swapE e).ev ctx σ = Bytes.toNat (le8 (BitVec.ofNat 64 (x / 2 ^ 40))) := by
  rw [toNat_le8]
  have f : ∀ t, t < 7 → (shl (field e (40 + 8 * t) 8) (8 * (7 - t))).ev ctx σ = x / 2 ^ 40 / 2 ^ (8 * t) % 2 ^ 8 * 2 ^ (8 * (7 - t)) := by
    intro t ht
    rw [ev_shl _ _ (by omega), ev_field _ _ (by omega) (by omega), h, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mod_eq_of_lt]
    have h1 : x / 2 ^ (40 + 8 * t) % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
    calc _ < 2 ^ 8 * 2 ^ (8 * (7 - t)) := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      _ = 2 ^ (8 + 8 * (7 - t)) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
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

theorem limbE_ev {e : Exp} {x k : Nat} (h : e.ev ctx σ = x) (hk : k < 4) : (limbE e k).ev ctx σ = x / 2 ^ (64 * k) % 2 ^ 64 := by
  rw [limbE, ev_field _ _ (by omega) (by omega), h]

theorem toNat_app (a b : Bytes) (n : Nat) (h : b.length = n) : Bytes.toNat (a ++ b) = Bytes.toNat a * 256 ^ n + Bytes.toNat b := by
  rw [toNat_append, h]

/-- The flag's eight bytes, as two and six. -/
theorem flag_bytes (n : Nat) : le8 (if n = 0 then 0#64 else BitVec.allOnes 64) =
    List.replicate 2 (if n = 0 then 0 else 255) ++ List.replicate 6 (if n = 0 then 0 else 255) := by
  split <;> decide

theorem ev_mul_lit (a : Exp) (n : Nat) : (a * .lit n).ev ctx σ = a.ev ctx σ * (n % 2 ^ 256) % 2 ^ 256 := rfl

/-- **The hashed words are the public words' block.** -/
theorem screenWords_bytes {last : Nat} (hl : last < 2 ^ 16) {d : Nat} {o : Opening} (ok : o.Ok) {ed er ea eb en ev' : Exp}
    (hd : ed.ev ctx σ = d) (hd' : d < 2 ^ 256) (hr : er.ev ctx σ = o.recipient) (ha : ea.ev ctx σ = o.amount) (hb : eb.ev ctx σ = o.balance)
    (hn : en.ev ctx σ = o.isNew) (hv : ev'.ev ctx σ = o.verdict) :
    (abi ((Args.ofList (screenWords last ed er ea eb en ev')).ev ctx σ)).take 112 = blockBytes (publicPairs last d o) := by
  have b0 := @toNat_be8
  let f : UInt8 := if o.isNew = 0 then 0 else 255
  let p0 : Bytes := idx 11 ++ (idx 0 ++ (le8 (bswap64 (BitVec.ofNat 64 (d / 2 ^ 192))) ++ (idx 1 ++ (le8 (bswap64 (BitVec.ofNat 64 (d / 2 ^ 128))) ++
    (idx 2 ++ le8 (bswap64 (BitVec.ofNat 64 (d / 2 ^ 64))))))))
  let p1 : Bytes := idx 3 ++ (le8 (bswap64 (BitVec.ofNat 64 d)) ++ (idx 4 ++ (le8 (bswap64 (BitVec.ofNat 64 (o.recipient / 2 ^ 128))) ++ (idx 5 ++
    (le8 (bswap64 (BitVec.ofNat 64 (o.recipient / 2 ^ 64))) ++ idx 6)))))
  let p2 : Bytes := le8 (bswap64 (BitVec.ofNat 64 o.recipient)) ++ (idx 7 ++ (le8 (BitVec.ofNat 64 (o.amount / 2 ^ 40)) ++ (idx 8 ++
    (le8 (BitVec.ofNat 64 (o.balance / 2 ^ 40)) ++ (idx 9 ++ List.replicate 2 f)))))
  let p3 : Bytes := List.replicate 6 f ++ (idx last ++ (le8 (BitVec.ofNat 64 o.verdict) ++ List.replicate 16 0))
  obtain ⟨o1, o2, o3, o4, o5⟩ := ok
  have hf2 : Bytes.toNat (List.replicate 2 f) = o.isNew * (2 ^ 16 - 1) := by
    show Bytes.toNat (List.replicate 2 (if o.isNew = 0 then 0 else 255)) = _
    rcases (by omega : o.isNew = 0 ∨ o.isNew = 1) with h | h <;> rw [h] <;> decide
  have hf6 : Bytes.toNat (List.replicate 6 f) = o.isNew * (2 ^ 48 - 1) := by
    show Bytes.toNat (List.replicate 6 (if o.isNew = 0 then 0 else 255)) = _
    rcases (by omega : o.isNew = 0 ∨ o.isNew = 1) with h | h <;> rw [h] <;> decide
  have hz : Bytes.toNat (List.replicate 16 0) = 0 := by decide
  have hvb : Bytes.toNat (le8 (BitVec.ofNat 64 o.verdict)) = o.verdict * 2 ^ 56 := by
    rw [toNat_le8, BitVec.toNat_ofNat]; omega
  have l2 : ∀ i, (idx i).length = 2 := fun _ => rfl
  have i := @toNat_idx
  have s1 := swapE_ev (ctx := ctx) (σ := σ) ha o2
  have s2 := swapE_ev (ctx := ctx) (σ := σ) hb o3
  have m1 := Bytes.toNat_lt (le8 (BitVec.ofNat 64 (o.amount / 2 ^ 40)))
  have m2 := Bytes.toNat_lt (le8 (BitVec.ofNat 64 (o.balance / 2 ^ 40)))
  rw [le8_length] at m1 m2
  have hl' : le16 last < 2 ^ 16 := by rw [← i hl]; have := Bytes.toNat_lt (idx last); rw [l2] at this; simpa using this
  have e : (Args.ofList (screenWords last ed er ea eb en ev')).ev ctx σ = [Bytes.toNat p0, Bytes.toNat p1, Bytes.toNat p2, Bytes.toNat p3] := by
    simp only [screenWords, Args.ofList, Args.ev, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [p0]
      simp only [toNat_append, List.length_append, l2, le8_length, b0, i (show 11 < 2 ^ 16 by decide), i (show 0 < 2 ^ 16 by decide),
        i (show 1 < 2 ^ 16 by decide), i (show 2 < 2 ^ 16 by decide), ev_add, ev_lit]
      rw [ev_shl _ _ (by omega), ev_shl _ _ (by omega), limbE_ev hd (by omega), limbE_ev hd (by omega), limbE_ev hd (by omega)]
      have a1 : d / 2 ^ (64 * 3) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
      have a2 : d / 2 ^ (64 * 2) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
      have a3 : d / 2 ^ (64 * 1) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
      simp only [le16, Nat.reduceMul] at a1 a2 a3 ⊢
      generalize d / 2 ^ 192 % 2 ^ 64 = x1 at *
      generalize d / 2 ^ 128 % 2 ^ 64 = x2 at *
      generalize d / 2 ^ 64 % 2 ^ 64 = x3 at *
      omega
    · simp only [p1]
      simp only [toNat_append, List.length_append, l2, le8_length, b0, i (show 3 < 2 ^ 16 by decide), i (show 4 < 2 ^ 16 by decide),
        i (show 5 < 2 ^ 16 by decide), i (show 6 < 2 ^ 16 by decide), ev_add, ev_lit]
      rw [ev_shl _ _ (by omega), ev_shl _ _ (by omega), ev_shl _ _ (by omega), limbE_ev hd (by omega), limbE_ev hr (by omega), limbE_ev hr (by omega)]
      have a1 : d / 2 ^ (64 * 0) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
      have a2 : o.recipient / 2 ^ (64 * 2) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
      have a3 : o.recipient / 2 ^ (64 * 1) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
      simp only [le16, Nat.reduceMul, Nat.pow_zero, Nat.div_one] at a1 a2 a3 ⊢
      generalize d % 2 ^ 64 = x1 at *
      generalize o.recipient / 2 ^ 128 % 2 ^ 64 = x2 at *
      generalize o.recipient / 2 ^ 64 % 2 ^ 64 = x3 at *
      omega
    · simp only [p2]
      simp only [toNat_append, List.length_append, List.length_replicate, l2, le8_length, b0, hf2, i (show 7 < 2 ^ 16 by decide), i (show 8 < 2 ^ 16 by decide),
        i (show 9 < 2 ^ 16 by decide), ev_add, ev_lit, ev_mul_lit]
      rw [ev_shl _ _ (by omega), ev_shl _ _ (by omega), ev_shl _ _ (by omega), limbE_ev hr (by omega), s1, s2, hn]
      have a1 : o.recipient / 2 ^ (64 * 0) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
      simp only [le16, Nat.reduceMul, Nat.pow_zero, Nat.div_one] at a1 ⊢
      generalize o.recipient % 2 ^ 64 = x1 at *
      generalize Bytes.toNat (le8 (BitVec.ofNat 64 (o.amount / 2 ^ 40))) = x2 at *
      generalize Bytes.toNat (le8 (BitVec.ofNat 64 (o.balance / 2 ^ 40))) = x3 at *
      omega
    · simp only [p3]
      simp only [toNat_append, List.length_append, List.length_replicate, l2, le8_length, hf6, hz, hvb, i hl, ev_add, ev_lit]
      rw [ev_shl _ _ (by omega), ev_shl _ _ (by omega), ev_mul_lit, hn, hv]
      generalize le16 last = x1 at *
      omega
  rw [e]
  simp only [abi, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [word_toNat (b := p0) rfl, word_toNat (b := p1) rfl, word_toNat (b := p2) rfl, word_toNat (b := p3) rfl]
  have fb := flag_bytes o.isNew
  simp only [blockBytes, publicPairs, publicWords, digestWords, Opening.withdrawal, PanZk.Zkvm.WithdrawalScreen.Withdrawal.words,
    show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
    List.flatMap_cons, List.flatMap_nil, List.length_cons, List.length_nil, fb]
  simp only [p0, p1, p2, p3, List.append_assoc, List.append_nil]
  rfl

theorem rootE_ev {e : Exp} {b : Bytes} (h : e.ev ctx σ = keccakNat b) : (rootE e).ev ctx σ = rootOf b := by
  have k := keccak_lt b
  show keccakNat ((abi [(Exp.lit (0x0100 * 2 ^ 240) + shr e 16).ev ctx σ, (shl e 240).ev ctx σ]).take 34) = _
  rw [ev_add, ev_lit, ev_shr _ _ (by omega), ev_shl _ _ (by omega), h]
  let p0 : Bytes := [1, 0] ++ (word (keccakNat b)).take 30
  let p1 : Bytes := (word (keccakNat b)).drop 30 ++ List.replicate 30 0
  have wl : (word (keccakNat b)).length = 32 := rfl
  have wn : Bytes.toNat (word (keccakNat b)) = keccakNat b := by
    show Bytes.toNat (Nat.toU256 (keccakNat b)).toBytes = _
    rw [Sym.toNat_toBytes, Sym.toNat_lit_small k]
  have hd : ((word (keccakNat b)).drop 30).length = 2 := by simp [wl]
  have ht : ((word (keccakNat b)).take 30).length = 30 := by simp [wl]
  have cut := wn
  rw [← List.take_append_drop 30 (word (keccakNat b)), toNat_append, hd] at cut
  have m1 := Bytes.toNat_lt ((word (keccakNat b)).drop 30)
  rw [hd] at m1
  have e0 : (0x0100 * 2 ^ 240 % 2 ^ 256 + keccakNat b / 2 ^ 16) % 2 ^ 256 = Bytes.toNat p0 := by
    simp only [p0]; rw [toNat_append, ht, show Bytes.toNat [1, 0] = 256 by decide]; omega
  have e1 : keccakNat b * 2 ^ 240 % 2 ^ 256 = Bytes.toNat p1 := by
    simp only [p1]; rw [toNat_append, List.length_replicate, show Bytes.toNat (List.replicate 30 0) = 0 by decide]; omega
  rw [e0, e1]
  simp only [abi, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [word_toNat (b := p0) (by simp [p0, ht]), word_toNat (b := p1) (by simp [p1, hd])]
  have t : p0 ++ p1 = ([1, 0] ++ word (keccakNat b)) ++ List.replicate 30 0 := by
    simp only [p0, p1]
    rw [List.append_assoc, ← List.append_assoc (List.take 30 _), List.take_append_drop, ← List.append_assoc]
  rw [t, List.take_left' (by simp [wl])]; rfl

end

/-! ## The circuit's key -/

open PanZk.Zkvm.WithdrawalScreen (Model screenCircuit policy)

/-- A key's payload: the circuit's `WPRG` bytes behind their length, and no lookup table. -/
def vkPayload (wprg : ByteArray) : Bytes :=
  (List.range 4).map (fun i => UInt8.ofNat (wprg.size / 256 ^ i)) ++ wprg.data.toList ++ [0, 0, 0, 0]

/-- The verdict is the last word. -/
def screenVerdict (m : Model) : Nat := (screenCircuit m).numWords - 1

def screenWprg (m : Model) : ByteArray := PanZk.Pool.PoolSpend.encodeSlabCircuitWprg (screenCircuit m) 10 (screenVerdict m) 1

def screenVk (m : Model) : Nat := keccakNat (vkPayload (screenWprg m))

theorem policy_words : (screenCircuit policy).pubIoWords = List.range 10 ++ [screenVerdict policy] ∧ screenVerdict policy = 59 := by decide

/-- The commitment to the weights: `keccak` of every number of the model as a signed 32-byte word, each list behind its length. -/
def modelCommitment (m : Model) : Nat :=
  let int (z : Int) : List Nat := [(z % 2 ^ 256).toNat]
  let list {α : Type} (f : α → List Nat) (l : List α) : List Nat := l.length :: l.flatMap f
  keccakNat (abi (list (list fun s => [s.val]) m.drain ++ list (fun t => [t]) m.sizes ++ list (fun s => [s.val]) m.hashMul ++
    list (fun b => [b.val]) m.hashBits ++ list (fun u => list int u.1 ++ int u.2) m.hidden ++ list (list fun d => [d.1.toNat, d.2.val]) m.out ++ int m.bias))

/-- What the words mean, which the numbers do not say. -/
def policyText : String := "dregg withdrawal screen v1: a withdrawal of `amount` from a free balance `balance`, both in units of 2^40 wei; \
output 1 releases it, output 2 holds it for review"

def policyCommitment : Nat := keccakNat (asciiBytes policyText)

#assert_std_axioms screenWords_bytes rootE_ev policy_words

end Dreggference.Evm.Erc8551.Verifier

-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.LowerWord
import Dreggference.Evm.KeccakBridge

/-!
# Pieces every word circuit of the EVM lane shares

Public words read four at a time (`chunk`, `pubNat`), equality of limb lists (`assertLins`),
builders that publish no word or emit no multiplication row (`NoPub`, `NoMul`), and the
big-endian message words of a 256-bit word (`wordMsgW`: its limbs byte swapped, the order in
which Keccak-256 and the trie circuits read a word's bytes).

The expression lowering (`LowerExpr`, `LowerPath`) and the trie and transaction circuits
(`TrieCircuit`, `TxWords`, `TxPlainCircuit`) build on this module and not on each other.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256 PanZk.Keccak.Keccak256Slab Dsig.Compiler.SlabKeccak
set_option autoImplicit false

/-! ## Public chunks -/

/-- The limbs of public chunk `i` (words `4 i ..< 4 i + 4`). -/
def chunk (pub : List WWord) (i : Nat) : List SlabLin := ((pub.drop (4 * i)).take 4).map (·.lin)

theorem chunk_length (pub : List WWord) (i : Nat) (h : 4 * i + 4 ≤ pub.length) :
    (chunk pub i).length = 4 := by
  simp [chunk]; omega

/-- Little-endian limbs as a natural. -/
def natLE : List (BitVec 64) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * natLE xs

/-- Public 256-bit word `i`. -/
def pubNat (vs : List (BitVec 64)) (i : Nat) : Nat := natLE ((vs.drop (4 * i)).take 4)

theorem linsVal_eq_natLE (w : Nat → BitVec 64) : ∀ ls : List SlabLin,
    linsVal w ls = natLE (ls.map (·.eval w))
  | [] => rfl
  | l :: ls => by simp only [linsVal, List.map_cons, natLE, linsVal_eq_natLE w ls]

theorem linsVal_chunk (w : Nat → BitVec 64) (pub : List WWord) (i : Nat) :
    linsVal w (chunk pub i) = pubNat (pub.map (·.val w)) i := by
  rw [linsVal_eq_natLE]
  unfold chunk pubNat
  simp only [List.map_map, List.map_take, List.map_drop]
  congr 3
  apply List.map_congr_left
  intro x _
  exact WWord.eval_lin x w

theorem natLE_lt : ∀ xs : List (BitVec 64), natLE xs < 2 ^ (64 * xs.length)
  | [] => by simp [natLE]
  | x :: xs => by
    have ih := natLE_lt xs
    have hx : x.toNat < 18446744073709551616 := x.isLt
    show x.toNat + 2 ^ 64 * natLE xs < 2 ^ (64 * (xs.length + 1))
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    generalize 2 ^ (64 * xs.length) = A at ih ⊢
    rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl]
    omega

/-- A public 256-bit word is below `2 ^ 256`. -/
theorem pubNat_lt (vs : List (BitVec 64)) (i : Nat) : pubNat vs i < 2 ^ 256 := by
  unfold pubNat
  have h := natLE_lt ((vs.drop (4 * i)).take 4)
  have hl : 64 * ((vs.drop (4 * i)).take 4).length ≤ 256 := by simp; omega
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hl)

/-! ## Equal limbs -/

def assertLins (xs ys : List SlabLin) : SlabM Unit := emitRows (List.zipWith SlabAndRow.eqLin xs ys)

@[simp] theorem assertLins_pubIoRev (xs ys : List SlabLin) (s : SlabSt) :
    ((assertLins xs ys).run s).2.pubIoRev = s.pubIoRev := rfl

theorem assertLins_sound (w : Nat → BitVec 64) (xs ys : List SlabLin) (hl : xs.length = ys.length) :
    SlabSound w (assertLins xs ys) (fun _ => linsVal w xs = linsVal w ys) := by
  refine (emitRows_sound w _).weaken fun _ h => ?_
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at h
      have hxy := (eqLin_sat_iff w _ _).1 h.1
      show (x.eval w).toNat + 2 ^ 64 * linsVal w xs = (y.eval w).toNat + 2 ^ 64 * linsVal w ys
      rw [hxy, ih ys (by simpa using hl) h.2]

/-! ## Builders that publish no word or emit no multiplication row -/

/-- A builder that publishes no word. -/
def NoPub {α : Type} (m : SlabM α) : Prop := ∀ s, (m.run s).2.pubIoRev = s.pubIoRev

theorem NoPub.pure {α : Type} (a : α) : NoPub (Pure.pure a : SlabM α) := fun _ => rfl

theorem NoPub.bind {α β : Type} {m : SlabM α} {k : α → SlabM β} (hm : NoPub m)
    (hk : ∀ a, NoPub (k a)) : NoPub (m >>= k) := by
  intro s
  simp only [SlabM.run_bind]
  rw [hk, hm]

theorem NoPub.of {α : Type} {m : SlabM α} (h : ∀ s, (m.run s).2.pubIoRev = s.pubIoRev) : NoPub m := h

theorem materializeW_noPub (ls : List SlabLin) : NoPub (materializeW ls) :=
  materializeW_pubIoRev ls

theorem selectW_noPub (f : SlabLin) (as bs : List SlabLin) : NoPub (selectW f as bs) := by
  unfold selectW
  refine NoPub.bind (materializeW_noPub _) fun fw => ?_
  refine NoPub.bind (NoPub.of (isNonZeroMaskW_pubIoRev _)) fun m => ?_
  refine NoPub.bind (NoPub.of (andW_pubIoRev _ _)) fun d => ?_
  exact NoPub.pure _

/-- A builder that emits no multiplication row. -/
def NoMul {α : Type} (m : SlabM α) : Prop := ∀ s, (m.run s).2.mulRowsRev = s.mulRowsRev

theorem NoMul.pure {α : Type} (a : α) : NoMul (Pure.pure a : SlabM α) := fun _ => rfl

theorem NoMul.bind {α β : Type} {m : SlabM α} {k : α → SlabM β} (hm : NoMul m)
    (hk : ∀ a, NoMul (k a)) : NoMul (m >>= k) := by
  intro s
  simp only [SlabM.run_bind]
  rw [hk, hm]

theorem NoMul.build {α : Type} {m : SlabM α} (h : NoMul m) : (SlabM.build m).mulRows = [] := by
  show (m.run SlabSt.empty).2.mulRowsRev.reverse = []
  rw [h]; rfl

theorem materializeW_noMul : ∀ ls : List SlabLin, NoMul (materializeW ls)
  | [] => NoMul.pure _
  | a :: as => by
    unfold materializeW
    exact NoMul.bind (fun _ => rfl) fun _ => NoMul.bind (fun _ => rfl) fun _ =>
      NoMul.bind (materializeW_noMul as) fun _ => NoMul.pure _

/-! ## Bytes of limbs -/

theorem toBytes_le8 (u : UInt64) : u.toBytes = (le8 u.toBitVec).reverse := by
  have m32 : ∀ x i, (x % 4294967296).testBit i = (decide (i < 32) && x.testBit i) :=
    fun x i => Nat.testBit_mod_two_pow x 32 i
  have m16 : ∀ x i, (x % 65536).testBit i = (decide (i < 16) && x.testBit i) :=
    fun x i => Nat.testBit_mod_two_pow x 16 i
  have m8 : ∀ x i, (x % 256).testBit i = (decide (i < 8) && x.testBit i) :=
    fun x i => Nat.testBit_mod_two_pow x 8 i
  have dv : ∀ (x k i : Nat), (x / 2 ^ k).testBit i = x.testBit (k + i) := by
    intro x k i; rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  have dvl : ∀ (x i k c : Nat), c = 2 ^ k → (x / c).testBit i = x.testBit (k + i) := by
    intro x i k c hc; subst hc; exact dv x k i
  simp only [UInt64.toBytes, UInt32.toBytes, UInt16.toBytes, le8, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply KeccakBridge.u8_ext <;> intro b hb <;>
    simp (disch := omega) [m32, m16, m8, byteOf, Nat.testBit_shiftRight, hb,
      UInt8.toNat_ofNat, decide_eq_true]
  all_goals first
    | rfl
    | (rw [dvl _ _ 56 _ rfl]; first | done | (congr 1; omega))
    | (rw [dvl _ _ 48 _ rfl]; first | done | (congr 1; omega))
    | (rw [dvl _ _ 40 _ rfl]; first | done | (congr 1; omega))
    | (rw [dvl _ _ 32 _ rfl]; first | done | (congr 1; omega))
    | (rw [dvl _ _ 24 _ rfl]; first | done | (congr 1; omega))
    | (rw [dvl _ _ 16 _ rfl]; first | done | (congr 1; omega))
    | (rw [dvl _ _ 8 _ rfl]; first | done | (congr 1; omega))
    | (congr 1; omega)

theorem le8_inj {x y : BitVec 64} (h : le8 x = le8 y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb : byteOf x (i / 8) = byteOf y (i / 8) := by
    have := congrArg (fun l => byteAt l (i / 8)) h
    rwa [byteAt_le8 _ _ (by omega), byteAt_le8 _ _ (by omega)] at this
  have := congrArg (fun b : UInt8 => b.toNat.testBit (i % 8)) hb
  rwa [byteOf_bit _ _ _ (by omega), byteOf_bit _ _ _ (by omega),
    show 8 * (i / 8) + i % 8 = i by omega] at this

theorem bswap64_bswap64 (x : BitVec 64) : bswap64 (bswap64 x) = x :=
  le8_inj (by rw [bswap64_le8, bswap64_le8, List.reverse_reverse])

theorem le8_bswap (u : UInt64) : le8 (bswap64 u.toBitVec) = u.toBytes := by
  rw [bswap64_le8, toBytes_le8]

/-- The message words of a word with limbs `ls`: its big-endian bytes, 8 at a time. -/
theorem msg_bytes (x : U256) :
    [bswap64 x.1.1.toBitVec, bswap64 x.1.2.toBitVec, bswap64 x.2.1.toBitVec,
      bswap64 x.2.2.toBitVec].flatMap le8 = x.toBytes := by
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, le8_bswap]
  simp only [U256.toBytes, U128.toBytes, List.append_assoc]

/-- The big-endian message words of one word's limbs. -/
def wordMsgW (ls : List SlabLin) : SlabM (List WWord) := do
  let xs ← materializeW ls
  let a ← bswap64W (xs.getD 3 default)
  let b ← bswap64W (xs.getD 2 default)
  let c ← bswap64W (xs.getD 1 default)
  let d ← bswap64W (xs.getD 0 default)
  return [a, b, c, d]

theorem wordMsgW_sound (w : Nat → BitVec 64) (ls : List SlabLin) (x : U256) (h : Holds w ls x) :
    SlabSound w (wordMsgW ls) (fun m => (m.map (·.val w)).flatMap le8 = x.toBytes) := by
  unfold wordMsgW
  apply (materializeW_sound w ls).step; intro xs hxs
  rw [h.limbs] at hxs
  have hl : xs.length = 4 := by have := congrArg List.length hxs; simpa [u256Limbs] using this
  obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
    match xs, hl with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  simp only [List.map_cons, List.map_nil, u256Limbs, List.cons.injEq, and_true] at hxs
  obtain ⟨h0, h1, h2, h3⟩ := hxs
  apply (bswap64W_sound w _).step; intro a ha
  apply (bswap64W_sound w _).step; intro b hb
  apply (bswap64W_sound w _).step; intro c hc
  apply (bswap64W_sound w _).step; intro d hd
  apply SlabSound.pure
  simp only [List.getD_cons_succ, List.getD_cons_zero] at ha hb hc hd
  rw [← msg_bytes]
  simp only [List.map_cons, List.map_nil, ha, hb, hc, hd, h0, h1, h2, h3]

theorem wordMsgW_noMul (ls : List SlabLin) : NoMul (wordMsgW ls) := by
  unfold wordMsgW
  refine NoMul.bind (materializeW_noMul _) fun _ => ?_
  refine NoMul.bind (fun _ => rfl) fun _ => ?_
  refine NoMul.bind (fun _ => rfl) fun _ => ?_
  refine NoMul.bind (fun _ => rfl) fun _ => ?_
  refine NoMul.bind (fun _ => rfl) fun _ => ?_
  exact NoMul.pure _

theorem wordMsgW_noPub (ls : List SlabLin) : NoPub (wordMsgW ls) := by
  unfold wordMsgW
  refine NoPub.bind (materializeW_noPub _) fun _ => ?_
  refine NoPub.bind (NoPub.of (bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (bswap64W_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (bswap64W_pubIoRev _)) fun _ => ?_
  exact NoPub.pure _

end Dreggference.Evm.Sym

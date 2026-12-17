-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TrieOpen
import Dreggference.Evm.TxWords

/-!
# The leaves of a block's state circuit, from their words

The pieces `BlockState` puts under the opened tries, each one a gadget over witness words whose
soundness theorem says what node its digest words hash:

* `slotLeafW p L v`: a storage leaf at the path `p` holding the word `v` (four limbs), whose
  minimal big-endian bytes number `L` (`1 ≤ L ≤ 32`, checked on the word: `valCheckW`). The word
  is not zero.
* `acctLeafW p cn cb n b s c`: an account leaf at the path `p` holding `acctVal` of the nonce `n`
  and balance `b` (limbs; the shapes of their RLP strings `cn`, `cb` are checked on the words:
  `fieldCheckW`), the storage root and code hash held by `s` and `c` (four words of 32 bytes).
* `addrKeyCW a key`: the address held by the limbs `a` is below `2 ^ 160`, and Keccak-256 of its
  20 bytes, computed in the circuit, is the 32 bytes the constant words `key` hold.
* `slotKeyCW x key`: Keccak-256 of the 32 big-endian bytes of the slot word `x`, computed in the
  circuit, is the 32 bytes `key` holds.
* `acctEmptyW`, `acctNotEmptyW`: an account's nonce, balance and code hash words are those of an
  empty account, or are not (by the one field the prover names).

A path is constant: the circuit is emitted for one block, whose touched keys it knows.
-/

namespace Dreggference.Evm.BlockLeaf
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieCircuit
open Dreggference.Evm.TrieKey Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds
open Dreggference.Evm.TrieOpen Dreggference.Evm.TxWords
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak
open PanZk.Zkvm.Word256 (linsVal)
set_option autoImplicit false

/-! ## Words -/

/-- Four words from position `o` of `ins` (defaults past the end). -/
def in4 (ins : List WWord) (o : Nat) : List WWord := (vec4 (ins.drop o)).words

theorem in4_length (ins : List WWord) (o : Nat) : (in4 ins o).length = 4 := rfl

def linsOf (ws : List WWord) : List SlabLin := ws.map (·.lin)

/-- The number four limbs hold. -/
def valOf (w : Nat → BitVec 64) (ws : List WWord) : Nat := linsVal w (linsOf ws)

/-- The bytes four words hold, eight little-endian bytes each. -/
def bytesOf (w : Nat → BitVec 64) (ws : List WWord) : Raw := wordBytes w (ws.map (·.idx))

/-- The key nibbles of constant key words. -/
def keyNibsOf (key : List (BitVec 64)) : List Nat := keyNibs (key.flatMap le8)

/-- A leaf's path as a constant RLP string. -/
def pathSegs (p : List Nat) : List Seg := [.c (rlpBytes (hp p true))]

def zeros4 : List SlabLin := [.zero, .zero, .zero, .zero]

theorem linsVal_zeros4 (w : Nat → BitVec 64) : linsVal w zeros4 = 0 := by
  simp [zeros4, Sym.linsVal_eq_natLE, Sym.natLE, eval_zero]

theorem valOf_lt (w : Nat → BitVec 64) (ws : List WWord) (h : ws.length = 4) : valOf w ws < 2 ^ 256 := by
  have := PanZk.Zkvm.Word256.linsVal_lt w (linsOf ws); simpa [valOf, linsOf, h] using this

theorem bytesOf_length (w : Nat → BitVec 64) (ws : List WWord) (h : ws.length = 4) : (bytesOf w ws).length = 32 := by
  simp [bytesOf, wordBytes_length, h]

theorem pathSegs_ok (w : Nat → BitVec 64) (p : List Nat) (pos : Nat) : segsOk w pos (pathSegs p) := ⟨trivial, trivial⟩

theorem pathSegs_eval (w : Nat → BitVec 64) (p : List Nat) :
    (pathSegs p).flatMap (Seg.eval w) = rlpBytes (hp p true) := by
  simp [pathSegs, Seg.eval]

theorem flatMap_le8_inj : ∀ {xs ys : List (BitVec 64)}, xs.length = ys.length →
    xs.flatMap le8 = ys.flatMap le8 → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h rfl
    rw [Sym.le8_inj h1, flatMap_le8_inj (by simpa using hl) h2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- Rows saying the words `xs` hold the constants `cs`. -/
def eqConstRows (xs : List WWord) (cs : List (BitVec 64)) : List SlabAndRow :=
  List.zipWith SlabAndRow.eqLin (linsOf xs) (cs.map SlabLin.const)

theorem eqConstRows_vals (w : Nat → BitVec 64) (xs : List WWord) (cs : List (BitVec 64))
    (hl : xs.length = cs.length) (h : ∀ r ∈ eqConstRows xs cs, r.Sat w) : xs.map (·.val w) = cs := by
  have := eqRowsLin_vals w (linsOf xs) (cs.map SlabLin.const) (by simp [linsOf, hl]) h
  simpa [linsOf, List.map_map, Function.comp_def, eval_const] using this

/-! ## A storage leaf -/

/-- A storage leaf at path `p` holding the nonzero word `v` of `L` minimal bytes. -/
def slotLeafW (p : List Nat) (L : Nat) (v : List WWord) : SlabM (WVec 4) := do
  let vm ← Sym.wordMsgW (linsOf v)
  valCheckW L vm
  keccakLayW (segsLen (leafSegsG (pathSegs p) L (vm.map (·.idx))))
    (segLay 0 (leafSegsG (pathSegs p) L (vm.map (·.idx))))

/-- The shape facts of a storage leaf, decided on the constants. -/
def slotLeafOk (p : List Nat) (L : Nat) : Bool :=
  decide (1 ≤ L) && decide (L ≤ 32) && decide (32 - L ≤ leafValPosK (segsLen (pathSegs p)) L) &&
    decide (32 ≤ leafLenK (segsLen (pathSegs p)) L)

theorem slotLeafW_noPub (p : List Nat) (L : Nat) (v : List WWord) : Sym.NoPub (slotLeafW p L v) :=
  Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ =>
    Sym.NoPub.bind (valCheckW_noPub _ _) fun _ => Sym.NoPub.of (keccakLayW_pubIoRev _ _)

theorem slotLeafW_sound (w : Nat → BitVec 64) (p : List Nat) (L : Nat) (v : List WWord) (hv : v.length = 4)
    (hok : slotLeafOk p L = true) :
    SlabSound w (slotLeafW p L v) (fun d =>
      valOf w v ≠ 0 ∧ Hashed w d (.leaf p (rlpBytes (beBytes (valOf w v))))) := by
  simp only [slotLeafOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hL1, hL⟩, hpos⟩, h32⟩ := hok
  unfold slotLeafW
  apply (wordMsg_bytes w _ (by simp [linsOf, hv])).step; intro vm ⟨hvm, hvmx⟩
  apply (valCheckW_sound w L hL1 hL vm hvm).step; intro _ hvo
  rw [hvmx] at hvo
  have hvl : (vm.map (·.idx)).length = 4 := by simp [hvm]
  have he := leafSegsG_eval w (pathSegs p) (pathSegs_ok w p) p (pathSegs_eval w p) L _ hvl _ hvmx hL1 hL hpos hvo
  have hok := leafSegsG_ok w (pathSegs p) (pathSegs_ok w p) L _ hvl hL hpos (hvmx ▸ hvo.zero)
  refine (keccakLayW_digest w _ hok _ he).weaken fun d hd => ?_
  have hx : valOf w v = (u256Of ((linsOf v).map (·.eval w))).toNat :=
    (holds_u256Of w (linsOf v) (by simp [linsOf, hv])).2
  have hne : (u256Of ((linsOf v).map (·.eval w))).toNat ≠ 0 := by
    intro h0
    have := beBytes_toBytes _ L hL1 hL hvo.zero hvo.lead
    rw [h0] at this
    have hl := congrArg List.length this
    simp [beBytes, Jaune.U256.length_toBytes] at hl
    omega
  refine ⟨hx ▸ hne, ?_, rfl, ?_⟩
  · rw [hx]; exact hd
  · rw [hx]
    show 32 ≤ (leafNode p _).enc.length
    rw [← he, eval_length w _ 0 hok]
    simpa only [leafSegsG, listSegs, segsLen, Seg.len, leafSegsG_body_len, leafLenK] using h32

#assert_std_axioms slotLeafW_sound

/-! ## An account leaf -/

/-- An account leaf at path `p` holding `acctVal` of the nonce and balance limbs `n`, `b` (their
RLP strings of shapes `cn`, `cb`) and the storage root and code hash words `s`, `c`. -/
def acctLeafW (p : List Nat) (cn cb : Cls) (n b : List WWord) (s c : List Nat) : SlabM (WVec 4) := do
  let nm ← Sym.wordMsgW (linsOf n)
  let bm ← Sym.wordMsgW (linsOf b)
  fieldCheckW nm cn
  fieldCheckW bm cb
  keccakLayW (segsLen (acctLeafSegs (pathSegs p) cn cb (nm.map (·.idx)) (bm.map (·.idx)) s c))
    (segLay 0 (acctLeafSegs (pathSegs p) cn cb (nm.map (·.idx)) (bm.map (·.idx)) s c))

def acctLeafOk (p : List Nat) (cn cb : Cls) : Bool :=
  cn.ok && cb.ok && decide (31 ≤ acctPos (segsLen (pathSegs p)) cn cb) &&
    decide (32 ≤ acctLeafLen (segsLen (pathSegs p)) cn cb)

theorem acctLeafW_noPub (p : List Nat) (cn cb : Cls) (n b : List WWord) (s c : List Nat) :
    Sym.NoPub (acctLeafW p cn cb n b s c) :=
  Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ =>
  Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ =>
  Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ =>
  Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ => Sym.NoPub.of (keccakLayW_pubIoRev _ _)

theorem acctLeafW_sound (w : Nat → BitVec 64) (p : List Nat) (cn cb : Cls) (n b : List WWord) (s c : List Nat)
    (hn : n.length = 4) (hb : b.length = 4) (hs : s.length = 4) (hc : c.length = 4) (hok : acctLeafOk p cn cb = true) :
    SlabSound w (acctLeafW p cn cb n b s c) (fun d =>
      Hashed w d (.leaf p (acctVal (valOf w n) (valOf w b) (wordBytes w s) (wordBytes w c)))) := by
  simp only [acctLeafOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hcn, hcb⟩, hpos⟩, h32⟩ := hok
  unfold acctLeafW
  apply (wordMsg_bytes w _ (by simp [linsOf, hn])).step; intro nm ⟨hnm, hnmx⟩
  apply (wordMsg_bytes w _ (by simp [linsOf, hb])).step; intro bm ⟨hbm, hbmx⟩
  apply (fieldCheckW_sound w nm hnm _ hcn).step; intro _ hN
  apply (fieldCheckW_sound w bm hbm _ hcb).step; intro _ hB
  rw [hnmx] at hN; rw [hbmx] at hB
  have hl4 : ∀ m : List WWord, m.length = 4 → (m.map (·.idx)).length = 4 := fun m h => by simp [h]
  obtain ⟨hok, he⟩ := acctLeafSegs_eval w (pathSegs p) (pathSegs_ok w p) p (pathSegs_eval w p) cn cb hcn hcb
    _ _ s c (hl4 _ hnm) (hl4 _ hbm) hs hc _ _ hnmx hbmx hN hB hpos
  refine (keccakLayW_digest w _ hok _ he).weaken fun d hd => ?_
  have hxn : valOf w n = (u256Of ((linsOf n).map (·.eval w))).toNat :=
    (holds_u256Of w (linsOf n) (by simp [linsOf, hn])).2
  have hxb : valOf w b = (u256Of ((linsOf b).map (·.eval w))).toNat :=
    (holds_u256Of w (linsOf b) (by simp [linsOf, hb])).2
  rw [hxn, hxb]
  refine ⟨hd, rfl, ?_⟩
  rw [← he, eval_length w _ 0 hok, acctLeafSegs_len]
  exact h32

#assert_std_axioms acctLeafW_sound

/-! ## Keys -/

/-- The limbs of `2 ^ 160 - 1`. -/
def addrMax : List SlabLin :=
  [.const (BitVec.allOnes 64), .const (BitVec.allOnes 64), .const (BitVec.ofNat 64 (2 ^ 32 - 1)), .zero]

theorem linsVal_addrMax (w : Nat → BitVec 64) : linsVal w addrMax = 2 ^ 160 - 1 := by
  simp [addrMax, Sym.linsVal_eq_natLE, Sym.natLE, eval_const, eval_zero]

/-- The address the limbs `a` hold. -/
def addrOf (w : Nat → BitVec 64) (a : List WWord) : Address := (valOf w a).toAddress

/-- The address held by `a` is below `2 ^ 160` and Keccak-256 of its 20 bytes is the 32 bytes of
`key`. -/
def addrKeyCW (a : List WWord) (key : List (BitVec 64)) : SlabM Unit := do
  leW (linsOf a) addrMax
  let kw ← addrKeyW (linsOf a)
  emitRows (eqConstRows kw.words key)

theorem addrKeyCW_noPub (a : List WWord) (key : List (BitVec 64)) : Sym.NoPub (addrKeyCW a key) :=
  Sym.NoPub.bind (leW_noPub _ _) fun _ =>
    Sym.NoPub.bind (addrKeyW_noPub _) fun _ => Sym.NoPub.of fun _ => rfl

theorem addrKeyCW_sound (w : Nat → BitVec 64) (a : List WWord) (key : List (BitVec 64)) (ha : a.length = 4)
    (hk : key.length = 4) :
    SlabSound w (addrKeyCW a key) (fun _ =>
      valOf w a < 2 ^ 160 ∧ (addrOf w a).toNat = valOf w a ∧ addrKey (addrOf w a) = keyNibsOf key) := by
  unfold addrKeyCW
  apply (leW_sound w _ _ (by simp [linsOf, ha, addrMax])).step; intro _ hle
  rw [linsVal_addrMax] at hle
  apply (addrKeyW_sound w _ (by simp [linsOf, ha])).step; intro kw hkw
  refine (emitRows_sound w _).weaken fun _ hr => ?_
  have hv := eqConstRows_vals w kw.words key (by rw [kw.len_eq, hk]) hr
  have hlt : valOf w a < 2 ^ 160 := by
    have : (2 : Nat) ^ 160 - 1 < 2 ^ 160 := by decide
    unfold valOf; omega
  have hto : (addrOf w a).toNat = valOf w a := by
    rw [addrOf, Nat.toNat_toAddress, Nat.lowBits_eq_of_lt hlt]
  refine ⟨hlt, hto, ?_⟩
  have hx : (u256Of ((linsOf a).map (·.eval w))).toNat = (addrOf w a).toNat := by
    rw [hto]; exact ((holds_u256Of w (linsOf a) (by simp [linsOf, ha])).2).symm
  rw [addrKey, ← addr_word_bytes _ _ hx, ← hkw, keyNibsOf, wordBytes_vals]
  congr 2

/-- Keccak-256 of the slot word's 32 big-endian bytes is the 32 bytes of `key`. -/
def slotKeyCW (x : List WWord) (key : List (BitVec 64)) : SlabM Unit := do
  let m ← Sym.wordMsgW (linsOf x)
  let kw ← keccakLayW (segsLen [.r (m.map (·.idx)) 0 32]) (segLay 0 [.r (m.map (·.idx)) 0 32])
  emitRows (eqConstRows kw.words key)

theorem slotKeyCW_noPub (x : List WWord) (key : List (BitVec 64)) : Sym.NoPub (slotKeyCW x key) :=
  Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ =>
    Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => Sym.NoPub.of fun _ => rfl

/-- The slot word the limbs `x` hold. -/
def slotOf (w : Nat → BitVec 64) (x : List WWord) : U256 := u256Of ((linsOf x).map (·.eval w))

theorem slotKeyCW_sound (w : Nat → BitVec 64) (x : List WWord) (key : List (BitVec 64)) (hx : x.length = 4)
    (hk : key.length = 4) :
    SlabSound w (slotKeyCW x key) (fun _ => slotKey (slotOf w x).toNat = keyNibsOf key) := by
  unfold slotKeyCW
  apply (wordMsg_bytes w _ (by simp [linsOf, hx])).step; intro m ⟨hm, hmx⟩
  have hml : (m.map (·.idx)).length = 4 := by simp [hm]
  have hok : segsOk w 0 [.r (m.map (·.idx)) 0 32] := by
    refine ⟨⟨Nat.le_refl _, by rw [hml], fun j hj => ?_⟩, trivial⟩
    rcases hj with hj | hj
    · omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wordBytes_length, hml]; omega)]; rfl
  apply (keccakLayW_bytes w _ hok).step; intro kw hkw
  refine (emitRows_sound w _).weaken fun _ hr => ?_
  have hv := eqConstRows_vals w kw.words key (by rw [kw.len_eq, hk]) hr
  have h32 : (wordBytes w (m.map (·.idx))).length = 32 := by rw [wordBytes_length, hml]
  simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.drop_zero, List.append_nil, hmx] at hkw
  rw [List.take_of_length_le (by simp [Jaune.U256.length_toBytes])] at hkw
  rw [slotOf, slotKey_eq, ← hkw, keyNibsOf, wordBytes_vals]
  congr 2

#assert_std_axioms addrKeyCW_sound slotKeyCW_sound

/-! ## Empty accounts -/

/-- The nonce and balance are zero and the code hash is `ec`'s. -/
def acctEmptyW (n b c : List WWord) (ec : WVec 4) : SlabM Unit := do
  eqW (linsOf n) zeros4
  eqW (linsOf b) zeros4
  emitRows (List.zipWith SlabAndRow.eqLin (linsOf c) (linsOf ec.words))

theorem acctEmptyW_noPub (n b c : List WWord) (ec : WVec 4) : Sym.NoPub (acctEmptyW n b c ec) :=
  Sym.NoPub.bind (eqW_noPub _ _) fun _ => Sym.NoPub.bind (eqW_noPub _ _) fun _ => Sym.NoPub.of fun _ => rfl

theorem acctEmptyW_sound (w : Nat → BitVec 64) (n b c : List WWord) (ec : WVec 4) (hn : n.length = 4)
    (hb : b.length = 4) (hc : c.length = 4) :
    SlabSound w (acctEmptyW n b c ec) (fun _ =>
      valOf w n = 0 ∧ valOf w b = 0 ∧ bytesOf w c = wordBytes w ec.indices) := by
  unfold acctEmptyW
  apply (eqW_sound w _ _ (by simp [linsOf, hn, zeros4])).step; intro _ h1
  apply (eqW_sound w _ _ (by simp [linsOf, hb, zeros4])).step; intro _ h2
  refine (emitRows_sound w _).weaken fun _ h3 => ?_
  rw [linsVal_zeros4] at h1 h2
  refine ⟨h1, h2, ?_⟩
  have := eqRows_vals w c ec.words (by rw [hc, ec.len_eq]) h3
  rw [bytesOf, WVec.indices, wordBytes_idx, wordBytes_idx, this]

/-- The account is not empty: by its nonce (`why = 0`), its balance (`1`) or its code hash
(otherwise). -/
def acctNotEmptyW (why : Nat) (n b c : List WWord) (ec : WVec 4) : SlabM Unit :=
  match why with
  | 0 => neW (linsOf n) zeros4
  | 1 => neW (linsOf b) zeros4
  | _ => neW (linsOf c) (linsOf ec.words)

theorem acctNotEmptyW_noPub (why : Nat) (n b c : List WWord) (ec : WVec 4) :
    Sym.NoPub (acctNotEmptyW why n b c ec) := by
  unfold acctNotEmptyW; split <;> exact neW_noPub _ _

theorem acctNotEmptyW_sound (w : Nat → BitVec 64) (why : Nat) (n b c : List WWord) (ec : WVec 4)
    (hn : n.length = 4) (hb : b.length = 4) (hc : c.length = 4) :
    SlabSound w (acctNotEmptyW why n b c ec) (fun _ =>
      valOf w n ≠ 0 ∨ valOf w b ≠ 0 ∨ bytesOf w c ≠ wordBytes w ec.indices) := by
  unfold acctNotEmptyW
  split
  · refine (neW_sound w _ _ (by simp [linsOf, hn, zeros4])).weaken fun _ h => .inl ?_
    rwa [linsVal_zeros4] at h
  · refine (neW_sound w _ _ (by simp [linsOf, hb, zeros4])).weaken fun _ h => .inr (.inl ?_)
    rwa [linsVal_zeros4] at h
  · refine (neW_sound w _ _ (by simp [linsOf, hc, ec.len_eq])).weaken fun _ h => .inr (.inr fun he => h ?_)
    have hv : c.map (·.val w) = ec.words.map (·.val w) := by
      rw [bytesOf, WVec.indices, wordBytes_idx, wordBytes_idx] at he
      exact flatMap_le8_inj (by simp [hc, ec.len_eq]) he
    simp only [linsOf, Sym.linsVal_eq_natLE, List.map_map, Function.comp_def, WWord.eval_lin]
    exact congrArg Sym.natLE hv

#assert_std_axioms acctEmptyW_sound acctNotEmptyW_sound

end Dreggference.Evm.BlockLeaf

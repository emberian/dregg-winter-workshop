-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TrieKey

/-!
# Account leaves in full, at a key held in witness words

An account is stored in the state trie as the RLP list of its nonce, balance, storage root and
code hash (`acctVal`), at the nibbles of Keccak-256 of its 20-byte address. `acctBodyK` is the
circuit piece for one account changed in place: the opened path at the key the words `kw`
hold (`TrieKey.chain2K`: branches with a fixed pattern of present children), the leaf before
with nonce `n`, balance `b`, storage root `s` and code hash `c`, the leaf after with `n'`,
`b'`, `s'`, `c'`, all of them words of the circuit.

A nonce or balance is the RLP string of its minimal big-endian bytes, whose shape depends on
the value: `0x80` for zero, the byte itself for `1 ..< 128`, and `0x80 + L` before the `L`
bytes otherwise. `Cls` names the shape (`zero`, `small`, `long L`); it is shape data of the
circuit, like the depth and the pattern of children, and `fieldCheckW` checks that the word's
32 big-endian bytes have it (`ClsOk`). `fieldSegs_eval`: under that check the segments spell
`rlpBytes (beBytes v)`.

`acctBodyK_sound`: an accepted piece gives an opened path `P` (well formed, its root opened; the
one the witness spells over the piece's stub words, `acctPathK`)
whose root is the root words before, which holds `acctVal n b s c` at the key, and on which
putting `acctVal n' b' s' c'` at the key gives a path `P'` whose root is the root words after.
`TrieCircuit.put_root` turns that into a statement about every state trie with the root before.

`addrKeyW`: the trie key of an address held in four limbs, Keccak-256 of the low 20 of its 32
big-endian bytes, computed in the circuit.
-/

namespace Dreggference.Evm.TrieAcct
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieCircuit
open Dreggference.Evm.TrieKey
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak
set_option autoImplicit false

/-! ## The shape of a number's RLP string -/

/-- The shape of `rlpBytes (beBytes v)`: zero, one byte below 128, or `L` bytes after a header. -/
inductive Cls where
  | zero
  | small
  | long (L : Nat)
  deriving Repr, DecidableEq, Inhabited

def Cls.ok : Cls → Bool
  | .long L => decide (1 ≤ L) && decide (L ≤ 32)
  | _ => true

/-- The length of the RLP string. -/
def Cls.len : Cls → Nat
  | .zero => 1
  | .small => 1
  | .long L => L + 1

/-- The shape of a value below `2 ^ 256`. -/
def Cls.of (v : Nat) : Cls :=
  if v = 0 then .zero else if v < 128 then .small else .long (beBytes v).length

/-- What the circuit checks of the 32 big-endian bytes for each shape. -/
def ClsOk (bs : Raw) : Cls → Prop
  | .zero => ∀ i, i < 32 → bs.getD i 0 = 0
  | .small => (∀ i, i < 31 → bs.getD i 0 = 0) ∧ bs.getD 31 0 ≠ 0 ∧ (bs.getD 31 0).toNat < 128
  | .long L => ValOk bs L

/-- The segments of the RLP string, its bytes taken from the 32 big-endian bytes in `vw`. -/
def fieldSegs (vw : List Nat) : Cls → List Seg
  | .zero => [.c [0x80]]
  | .small => [.r vw 31 1]
  | .long L => [.c [UInt8.ofNat (0x80 + L)], .r vw (32 - L) L]

theorem fieldSegs_len (vw : List Nat) (c : Cls) : segsLen (fieldSegs vw c) = c.len := by
  cases c <;> simp [fieldSegs, segsLen, Seg.len, Cls.len] <;> omega

theorem getD_past (w : Nat → BitVec 64) (vw : List Nat) (hvw : vw.length = 4) (j : Nat) (hj : 32 ≤ j) :
    (wordBytes w vw).getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wordBytes_length, hvw]; omega)]; rfl

theorem fieldSegs_ok (w : Nat → BitVec 64) (vw : List Nat) (hvw : vw.length = 4) (c : Cls)
    (hc : c.ok = true) (h : ClsOk (wordBytes w vw) c) (pos : Nat) (hpos : 31 ≤ pos) :
    segsOk w pos (fieldSegs vw c) := by
  cases c with
  | zero => exact ⟨trivial, trivial⟩
  | small =>
    refine ⟨⟨hpos, by omega, fun j hj => ?_⟩, trivial⟩
    rcases hj with hj | hj
    · exact h.1 j hj
    · exact getD_past w vw hvw j (by omega)
  | long L =>
    simp only [Cls.ok, Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨trivial, ⟨by simp [Seg.len]; omega, by omega, fun j hj => ?_⟩, trivial⟩
    rcases hj with hj | hj
    · exact h.zero j hj
    · exact getD_past w vw hvw j (by omega)

theorem toBytes_zero (x : Jaune.U256) (h : ∀ i, i < 32 → x.toBytes.getD i 0 = 0) : x.toNat = 0 := by
  have hz : x.toBytes = List.replicate 32 0 := by
    apply List.ext_getElem (by simp [Jaune.U256.length_toBytes])
    intro i h1 h2
    have := h i (by simpa [Jaune.U256.length_toBytes] using h1)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at this
    rw [List.getElem_replicate]; simpa using this
  rw [← big_toBytes, hz]
  have := big_zeros_append 32 []
  simp [Osaka.big] at this ⊢

theorem headD_drop (bs : Raw) (k : Nat) : (bs.drop k).headD 0 = bs.getD k 0 := by
  rw [List.headD_eq_head?_getD, List.head?_drop, ← List.getD_eq_getElem?_getD]

/-- **A number's RLP string from its checked bytes.** -/
theorem fieldSegs_eval (w : Nat → BitVec 64) (vw : List Nat) (x : Jaune.U256)
    (hx : wordBytes w vw = x.toBytes) (c : Cls) (hc : c.ok = true) (h : ClsOk x.toBytes c) :
    (fieldSegs vw c).flatMap (Seg.eval w) = rlpBytes (beBytes x.toNat) := by
  have hl : x.toBytes.length = 32 := Jaune.U256.length_toBytes x
  cases c with
  | zero =>
    rw [toBytes_zero x h]
    simp [fieldSegs, Seg.eval, beBytes, rlpBytes, rlpHeader]
  | small =>
    obtain ⟨hz, hnz, hlt⟩ := h
    rw [beBytes_toBytes x 1 (by decide) (by decide) hz hnz]
    have hd : x.toBytes.drop 31 = [x.toBytes.getD 31 0] := by
      apply List.ext_getElem (by simp [hl])
      intro i h1 _
      have : i = 0 := by simp [hl] at h1; omega
      subst this
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 31 < x.toBytes.length by omega)]
    simp only [fieldSegs, List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil, hx, hd]
    have hr : rlpBytes [x.toBytes.getD 31 0] = [x.toBytes.getD 31 0] := by
      unfold rlpBytes; rw [if_pos ⟨rfl, by simpa using hlt⟩]
    rw [hr]; rfl
  | long L =>
    simp only [Cls.ok, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [beBytes_toBytes x L hc.1 hc.2 h.zero h.lead]
    have hlen : (x.toBytes.drop (32 - L)).length = L := by simp [hl]; omega
    rw [rlpBytes_long (by omega) (fun h1 => by
      rw [headD_drop]; have := h.big (by omega); rwa [show 32 - L = 31 by omega]), hlen]
    simp only [fieldSegs, List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil, hx]
    rw [List.take_of_length_le (by omega)]
    simp only [List.singleton_append]

#assert_std_axioms fieldSegs_eval

/-! ## Checking a shape in the circuit -/

/-- Zero before byte `32 - L`, a nonzero byte there. -/
def leadCheckW (L : Nat) (vw : List WWord) : SlabM Unit := do
  emitRows (zeroRows L vw)
  let k := (32 - L) / 8
  let r := (32 - L) % 8
  let t ← allocPrivWord
  emitRows [SlabAndRow.eqLin t.lin ((vw.getD k default).shift (shlOp (56 - 8 * r)))]
  let m ← isNonZeroMaskW t
  emitRows [SlabAndRow.eqLin m.lin (SlabLin.const (BitVec.allOnes 64))]

theorem leadCheckW_noPub (L : Nat) (vw : List WWord) : Sym.NoPub (leadCheckW L vw) := by
  unfold leadCheckW
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (isNonZeroMaskW_pubIoRev _)) fun _ => ?_
  exact Sym.NoPub.of fun _ => rfl

theorem leadCheckW_sound (w : Nat → BitVec 64) (L : Nat) (hL1 : 1 ≤ L) (hL : L ≤ 32) (vw : List WWord)
    (hvw : vw.length = 4) :
    SlabSound w (leadCheckW L vw) (fun _ =>
      (∀ i, i < 32 - L → (wordBytes w (vw.map (·.idx))).getD i 0 = 0) ∧
        (wordBytes w (vw.map (·.idx))).getD (32 - L) 0 ≠ 0) := by
  unfold leadCheckW
  apply (emitRows_sound w _).step; intro _ hz
  have hzero := zeroRows_bytes w L vw hvw hz
  apply (allocPrivWord_sound w).step; intro t _
  apply (emitRows_sound w _).step; intro _ ht
  apply (isNonZeroMaskW_sound w t).step; intro m hm
  refine (emitRows_sound w _).weaken fun _ hmo => ⟨hzero, ?_⟩
  have hk : (32 - L) / 8 < 4 := by omega
  have hgd : (vw.map (·.idx)).getD ((32 - L) / 8) 0 = (vw.getD ((32 - L) / 8) default).idx := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, show (32 - L) / 8 < vw.length by omega]
  rw [wordBytes_getD w _ _ (by simp [hvw]; omega), hgd]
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
    show (8 * ((32 - L) / 8) + j) % 8 = j by omega, hgd] at this
  exact this

theorem byteOf_lt_of_and (x : BitVec 64) (h : (x &&& (1#64 <<< 63)) ^^^ 0#64 = 0#64) :
    (byteOf x 7).toNat < 128 := by
  have hbit : x.getLsbD 63 = false := by
    have := congrArg (fun y : BitVec 64 => y.getLsbD 63) h
    simpa using this
  have h7 := byteOf_bit x 7 7 (by decide)
  rw [show 8 * 7 + 7 = 63 by rfl, hbit] at h7
  have hlt := UInt8.toNat_lt (byteOf x 7)
  show _ < 2 ^ 7
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases h7' : i = 7
  · subst h7'; exact h7
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The checks of a shape on the 32 big-endian bytes held by `vw`: `ClsOk`. -/
def fieldCheckW (vw : List WWord) : Cls → SlabM Unit
  | .zero => emitRows (zeroRows 0 vw)
  | .small => do
    leadCheckW 1 vw
    emitRows [⟨(vw.getD 3 default).lin, SlabLin.const (1#64 <<< 63), SlabLin.zero⟩]
  | .long L => valCheckW L vw

theorem fieldCheckW_noPub (vw : List WWord) (c : Cls) : Sym.NoPub (fieldCheckW vw c) := by
  cases c with
  | zero => exact Sym.NoPub.of fun _ => rfl
  | small => exact Sym.NoPub.bind (leadCheckW_noPub _ _) fun _ => Sym.NoPub.of fun _ => rfl
  | long L => exact valCheckW_noPub _ _

theorem fieldCheckW_sound (w : Nat → BitVec 64) (vw : List WWord) (hvw : vw.length = 4) (c : Cls)
    (hc : c.ok = true) :
    SlabSound w (fieldCheckW vw c) (fun _ => ClsOk (wordBytes w (vw.map (·.idx))) c) := by
  cases c with
  | zero =>
    refine (emitRows_sound w _).weaken fun _ h => ?_
    intro i hi
    exact zeroRows_bytes w 0 vw hvw h i (by omega)
  | small =>
    unfold fieldCheckW
    apply (leadCheckW_sound w 1 (by decide) (by decide) vw hvw).step; intro _ ⟨hz, hl⟩
    refine (emitRows_sound w _).weaken fun _ hb => ⟨hz, hl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hb
    have hb' : (w (vw.getD 3 default).idx &&& (1#64 <<< 63)) ^^^ 0#64 = 0#64 := by
      simpa [SlabAndRow.Sat, WWord.eval_lin, eval_const, eval_zero, WWord.val] using hb
    have hgd : (vw.map (·.idx)).getD 3 0 = (vw.getD 3 default).idx := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, show 3 < vw.length by omega]
    rw [wordBytes_getD w _ _ (by simp [hvw]), hgd]
    exact byteOf_lt_of_and _ hb'
  | long L =>
    simp only [Cls.ok, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact valCheckW_sound w L hc.1 hc.2 vw hvw

/-! ## The account's RLP -/

/-- An account as the state trie stores it: the RLP list of its nonce, balance, storage root
and code hash. -/
def acctVal (n b : Nat) (s c : Raw) : Raw :=
  rlpList [rlpBytes (beBytes n), rlpBytes (beBytes b), rlpBytes s, rlpBytes c]

theorem acctRLP_eq (A : AcctConst) (s : Raw) : acctRLP A s = acctVal A.nonce A.balance s A.code := rfl

theorem acctVal_small (n b : Nat) (s c : Raw) (hn : n < 2 ^ 256) (hb : b < 2 ^ 256)
    (hs : s.length = 32) (hc : c.length = 32) : (acctVal n b s c).length < 2 ^ 32 :=
  acctRLP_small ⟨n, b, c⟩ s hn hb hc hs

/-- The body length of an account's RLP list for the shapes of its nonce and balance. -/
def acctBodyLen (cn cb : Cls) : Nat := cn.len + cb.len + 66

/-- The string header and the list header of the account. -/
def acctHdrs (cn cb : Cls) : List UInt8 :=
  rlpHeader 128 ((rlpHeader 192 (acctBodyLen cn cb)).length + acctBodyLen cn cb) ++
    rlpHeader 192 (acctBodyLen cn cb)

/-- The account's items: nonce and balance from their words, `0xa0` and the storage root, `0xa0`
and the code hash. -/
def acctItems (cn cb : Cls) (nw bw sw cw : List Nat) : List Seg :=
  fieldSegs nw cn ++ fieldSegs bw cb ++ hashRef sw ++ hashRef cw

/-- The account leaf: the path's RLP string `ps`, the headers, the items. -/
def acctLeafSegs (ps : List Seg) (cn cb : Cls) (nw bw sw cw : List Nat) : List Seg :=
  listSegs (ps ++ [.c (acctHdrs cn cb)] ++ acctItems cn cb nw bw sw cw)

/-- Where the nonce's bytes start in a leaf whose path string has `pl` bytes. -/
def acctPos (pl : Nat) (cn cb : Cls) : Nat :=
  (rlpHeader 192 (pl + (acctHdrs cn cb).length + acctBodyLen cn cb)).length + pl + (acctHdrs cn cb).length

/-- The leaf's encoding length. -/
def acctLeafLen (pl : Nat) (cn cb : Cls) : Nat :=
  (rlpHeader 192 (pl + (acctHdrs cn cb).length + acctBodyLen cn cb)).length +
    (pl + (acctHdrs cn cb).length + acctBodyLen cn cb)

theorem acctItems_len (cn cb : Cls) (nw bw sw cw : List Nat) :
    segsLen (acctItems cn cb nw bw sw cw) = acctBodyLen cn cb := by
  simp only [acctItems, segsLen_append, fieldSegs_len, acctBodyLen, hashRef, segsLen, Seg.len]
  simp

theorem acctBody_len (ps : List Seg) (cn cb : Cls) (nw bw sw cw : List Nat) :
    segsLen (ps ++ [.c (acctHdrs cn cb)] ++ acctItems cn cb nw bw sw cw) =
      segsLen ps + (acctHdrs cn cb).length + acctBodyLen cn cb := by
  simp only [segsLen_append, acctItems_len, segsLen, Seg.len]; omega

theorem acctLeafSegs_len (ps : List Seg) (cn cb : Cls) (nw bw sw cw : List Nat) :
    segsLen (acctLeafSegs ps cn cb nw bw sw cw) = acctLeafLen (segsLen ps) cn cb := by
  simp only [acctLeafSegs, listSegs, segsLen, Seg.len, acctBody_len, acctLeafLen]

theorem acctItems_ok (w : Nat → BitVec 64) (cn cb : Cls) (hn : cn.ok = true) (hb : cb.ok = true)
    (nw bw sw cw : List Nat) (hnw : nw.length = 4) (hbw : bw.length = 4) (hsw : sw.length = 4)
    (hcw : cw.length = 4) (hN : ClsOk (wordBytes w nw) cn) (hB : ClsOk (wordBytes w bw) cb)
    (pos : Nat) (hpos : 31 ≤ pos) : segsOk w pos (acctItems cn cb nw bw sw cw) := by
  unfold acctItems
  rw [segsOk_append, segsOk_append, segsOk_append]
  refine ⟨⟨⟨fieldSegs_ok w nw hnw cn hn hN pos hpos, fieldSegs_ok w bw hbw cb hb hB _ (by omega)⟩,
    hashRef_ok w _ hsw _⟩, hashRef_ok w _ hcw _⟩

theorem rlpHeader_len_pos (base len : Nat) : 1 ≤ (rlpHeader base len).length := by
  unfold rlpHeader; split <;> simp

/-- **The account leaf from its segments.** -/
theorem acctLeafSegs_eval (w : Nat → BitVec 64) (ps : List Seg) (hps : ∀ pos, segsOk w pos ps)
    (p : List Nat) (hpe : ps.flatMap (Seg.eval w) = rlpBytes (hp p true)) (cn cb : Cls)
    (hn : cn.ok = true) (hb : cb.ok = true) (nw bw sw cw : List Nat) (hnw : nw.length = 4)
    (hbw : bw.length = 4) (hsw : sw.length = 4) (hcw : cw.length = 4) (x y : Jaune.U256)
    (hx : wordBytes w nw = x.toBytes) (hy : wordBytes w bw = y.toBytes)
    (hN : ClsOk x.toBytes cn) (hB : ClsOk y.toBytes cb) (hpos : 31 ≤ acctPos (segsLen ps) cn cb) :
    segsOk w 0 (acctLeafSegs ps cn cb nw bw sw cw) ∧
      (acctLeafSegs ps cn cb nw bw sw cw).flatMap (Seg.eval w) =
        (Node.leaf p (acctVal x.toNat y.toNat (wordBytes w sw) (wordBytes w cw))).enc := by
  have hitok := acctItems_ok w cn cb hn hb nw bw sw cw hnw hbw hsw hcw (hx ▸ hN) (hy ▸ hB)
  have hbody : segsOk w (0 + (rlpHeader 192 (segsLen (ps ++ [.c (acctHdrs cn cb)] ++
      acctItems cn cb nw bw sw cw))).length) (ps ++ [.c (acctHdrs cn cb)] ++ acctItems cn cb nw bw sw cw) := by
    rw [segsOk_append, segsOk_append]
    refine ⟨⟨hps _, trivial, trivial⟩, hitok _ ?_⟩
    rw [acctBody_len, segsLen_append]
    simp only [segsLen, Seg.len]
    unfold acctPos at hpos
    omega
  refine ⟨listSegs_ok w _ _ hbody, ?_⟩
  have hs32 : (wordBytes w sw).length = 32 := by rw [wordBytes_length, hsw]
  have hc32 : (wordBytes w cw).length = 32 := by rw [wordBytes_length, hcw]
  have hni : (fieldSegs nw cn).flatMap (Seg.eval w) = rlpBytes (beBytes x.toNat) :=
    fieldSegs_eval w nw x hx cn hn hN
  have hbi : (fieldSegs bw cb).flatMap (Seg.eval w) = rlpBytes (beBytes y.toNat) :=
    fieldSegs_eval w bw y hy cb hb hB
  have hnl : (rlpBytes (beBytes x.toNat)).length = cn.len := by
    rw [← hni, eval_length w _ 31 (fieldSegs_ok w nw hnw cn hn (hx ▸ hN) 31 (Nat.le_refl _)), fieldSegs_len]
  have hbl : (rlpBytes (beBytes y.toNat)).length = cb.len := by
    rw [← hbi, eval_length w _ 31 (fieldSegs_ok w bw hbw cb hb (hy ▸ hB) 31 (Nat.le_refl _)), fieldSegs_len]
  have hit : (acctItems cn cb nw bw sw cw).flatMap (Seg.eval w) =
      [rlpBytes (beBytes x.toNat), rlpBytes (beBytes y.toNat), rlpBytes (wordBytes w sw),
        rlpBytes (wordBytes w cw)].flatten := by
    simp only [acctItems, List.flatMap_append, hni, hbi, hashRef_eval w _ hsw, hashRef_eval w _ hcw]
    simp
  have hblen : [rlpBytes (beBytes x.toNat), rlpBytes (beBytes y.toNat), rlpBytes (wordBytes w sw),
      rlpBytes (wordBytes w cw)].flatten.length = acctBodyLen cn cb := by
    simp [hnl, hbl, rlpBytes_32 hs32, rlpBytes_32 hc32, acctBodyLen]; omega
  have hvlen : (acctVal x.toNat y.toNat (wordBytes w sw) (wordBytes w cw)).length =
      (rlpHeader 192 (acctBodyLen cn cb)).length + acctBodyLen cn cb := by
    simp only [acctVal, rlpList, List.length_append, hblen]
  simp only [Node.enc]
  refine listSegs_eval w _ _ hbody _ ?_
  rw [List.flatMap_append, List.flatMap_append, hpe, hit,
    rlpBytes_ge2 (b := acctVal x.toNat y.toNat (wordBytes w sw) (wordBytes w cw))
      (by rw [hvlen]; unfold acctBodyLen; have := rlpHeader_len_pos 192 (acctBodyLen cn cb); omega), hvlen]
  simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil, List.flatten_cons,
    List.flatten_nil, acctHdrs, acctVal, rlpList, hblen, List.append_assoc]
  have hb2 : (rlpBytes (beBytes x.toNat) ++ (rlpBytes (beBytes y.toNat) ++ (rlpBytes (wordBytes w sw) ++
      rlpBytes (wordBytes w cw)))).length = acctBodyLen cn cb := by simpa using hblen
  rw [hb2]

#assert_std_axioms acctLeafSegs_eval

/-! ## The account piece -/

/-- One account changed in place, below `shape.length` branches with the given patterns of
present children, at whatever key the key words hold: the shapes of the nonce and balance
before (`n`, `b`) and after (`n'`, `b'`). -/
structure AcctK where
  shape : List (List Bool)
  n : Cls
  b : Cls
  n' : Cls
  b' : Cls
  deriving Repr, DecidableEq

def AcctK.ok (A : AcctK) : Bool :=
  A.shape.all (·.length == 16) && decide (A.shape.length ≤ 61) &&
    A.n.ok && A.b.ok && A.n'.ok && A.b'.ok &&
    decide (31 ≤ acctPos (pathLen A.shape.length) A.n A.b) &&
    decide (31 ≤ acctPos (pathLen A.shape.length) A.n' A.b') &&
    chainOkK (acctLeafLen (pathLen A.shape.length) A.n A.b) A.shape &&
    chainOkK (acctLeafLen (pathLen A.shape.length) A.n' A.b') A.shape

/-- The words a piece reads: the state root before and after (four words each, the root's 32
bytes), the nonce and balance before and after (four limbs each), the storage root and code
hash before and after (four words each, their 32 bytes). -/
structure AcctIO where
  root : List WWord
  root' : List WWord
  n : List SlabLin
  b : List SlabLin
  n' : List SlabLin
  b' : List SlabLin
  s : List Nat
  c : List Nat
  s' : List Nat
  c' : List Nat

def AcctIO.ok (io : AcctIO) : Prop :=
  io.root.length = 4 ∧ io.root'.length = 4 ∧ io.n.length = 4 ∧ io.b.length = 4 ∧
    io.n'.length = 4 ∧ io.b'.length = 4 ∧ io.s.length = 4 ∧ io.c.length = 4 ∧
    io.s'.length = 4 ∧ io.c'.length = 4

/-- The piece. `st` holds the sixteen child digests of every level before the change. -/
def acctBodyK (A : AcctK) (io : AcctIO) (kw : WVec 4) (st : WVec (64 * A.shape.length)) : SlabM Unit := do
  let st' ← allocPrivVec (64 * A.shape.length)
  let sb := (st.words.headD default).idx
  let sb' := (st'.words.headD default).idx
  let nm ← Sym.wordMsgW io.n
  let bm ← Sym.wordMsgW io.b
  let nm' ← Sym.wordMsgW io.n'
  let bm' ← Sym.wordMsgW io.b'
  fieldCheckW nm A.n
  fieldCheckW bm A.b
  fieldCheckW nm' A.n'
  fieldCheckW bm' A.b'
  let ps ← leafPathW kw A.shape.length
  let lp ← keccakLayW (segsLen (acctLeafSegs ps A.n A.b (nm.map (·.idx)) (bm.map (·.idx)) io.s io.c))
    (segLay 0 (acctLeafSegs ps A.n A.b (nm.map (·.idx)) (bm.map (·.idx)) io.s io.c))
  let lq ← keccakLayW (segsLen (acctLeafSegs ps A.n' A.b' (nm'.map (·.idx)) (bm'.map (·.idx)) io.s' io.c'))
    (segLay 0 (acctLeafSegs ps A.n' A.b' (nm'.map (·.idx)) (bm'.map (·.idx)) io.s' io.c'))
  let r ← chain2K kw sb sb' 0 A.shape lp lq
  emitRows (List.zipWith SlabAndRow.eqLin (r.1.words.map (·.lin)) (io.root.map (·.lin)))
  emitRows (List.zipWith SlabAndRow.eqLin (r.2.words.map (·.lin)) (io.root'.map (·.lin)))

theorem acctBodyK_noPub (A : AcctK) (io : AcctIO) (kw : WVec 4) (st : WVec (64 * A.shape.length)) :
    Sym.NoPub (acctBodyK A io kw st) := by
  unfold acctBodyK
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leafPathW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (chain2K_noPub _ _ _ _ _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  exact Sym.NoPub.of fun _ => rfl

/-- The opened path of an account piece below the branches `shape`, at the key with bytes `key`,
holding `v`: its stub digests are the words from `sb` on. -/
def acctPathK (shape : List (List Bool)) (w : Nat → BitVec 64) (sb : Nat) (key v : Raw) : Node :=
  build w sb 0 (levelsK key 0 shape) (.leaf ((keyNibs key).drop shape.length) v)

/-- What an accepted account piece says: the paths before and after are the ones the witness
spells over the stub words at `sb` (`acctPathK`), and their roots, reads and write. -/
def AcctConclK (w : Nat → BitVec 64) (shape : List (List Bool)) (io : AcctIO) (kw : WVec 4) (sb : Nat) : Prop :=
  ∃ P P' : Node,
    P = acctPathK shape w sb (wordBytes w kw.indices)
      (acctVal (PanZk.Zkvm.Word256.linsVal w io.n) (PanZk.Zkvm.Word256.linsVal w io.b)
        (wordBytes w io.s) (wordBytes w io.c)) ∧
    P' = acctPathK shape w sb (wordBytes w kw.indices)
      (acctVal (PanZk.Zkvm.Word256.linsVal w io.n') (PanZk.Zkvm.Word256.linsVal w io.b')
        (wordBytes w io.s') (wordBytes w io.c')) ∧
    Wf true P ∧ P.isStub = false ∧ P'.isStub = false ∧
    rootOf P = wordBytes w (io.root.map (·.idx)) ∧ rootOf P' = wordBytes w (io.root'.map (·.idx)) ∧
    P.get (keyNibs (wordBytes w kw.indices)) =
      some (some (acctVal (PanZk.Zkvm.Word256.linsVal w io.n) (PanZk.Zkvm.Word256.linsVal w io.b)
        (wordBytes w io.s) (wordBytes w io.c))) ∧
    P.put (keyNibs (wordBytes w kw.indices))
      (acctVal (PanZk.Zkvm.Word256.linsVal w io.n') (PanZk.Zkvm.Word256.linsVal w io.b')
        (wordBytes w io.s') (wordBytes w io.c')) = some P'

theorem eqRows_lin (w : Nat → BitVec 64) (xs : List WWord) (ys : List WWord) (hl : xs.length = ys.length)
    (h : ∀ r ∈ List.zipWith SlabAndRow.eqLin (xs.map (·.lin)) (ys.map (·.lin)), r.Sat w) :
    wordBytes w (xs.map (·.idx)) = wordBytes w (ys.map (·.idx)) := by
  rw [wordBytes_idx, wordBytes_idx, eqRows_vals w xs ys hl h]

theorem acctBodyK_sound (w : Nat → BitVec 64) (A : AcctK) (hA : A.ok = true) (io : AcctIO) (hio : io.ok)
    (kw : WVec 4) (st : WVec (64 * A.shape.length)) :
    SlabSound w (acctBodyK A io kw st) (fun _ => AcctConclK w A.shape io kw (st.words.headD default).idx) := by
  simp only [AcctK.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsh, hD⟩, hcn⟩, hcb⟩, hcn'⟩, hcb'⟩, hpos⟩, hpos'⟩, hc⟩, hc'⟩ := hA
  obtain ⟨hr, hr', hn, hb, hn', hb', hs, hcc, hs', hcc'⟩ := hio
  unfold acctBodyK
  apply (allocPrivVec_sound w _).step; intro st' _
  apply (wordMsg_bytes w _ hn).step; intro nm ⟨hnm, hnmx⟩
  apply (wordMsg_bytes w _ hb).step; intro bm ⟨hbm, hbmx⟩
  apply (wordMsg_bytes w _ hn').step; intro nm' ⟨hnm', hnmx'⟩
  apply (wordMsg_bytes w _ hb').step; intro bm' ⟨hbm', hbmx'⟩
  apply (fieldCheckW_sound w nm hnm _ hcn).step; intro _ hN
  apply (fieldCheckW_sound w bm hbm _ hcb).step; intro _ hB
  apply (fieldCheckW_sound w nm' hnm' _ hcn').step; intro _ hN'
  apply (fieldCheckW_sound w bm' hbm' _ hcb').step; intro _ hB'
  rw [hnmx] at hN; rw [hbmx] at hB; rw [hnmx'] at hN'; rw [hbmx'] at hB'
  apply (leafPathW_sound w kw A.shape.length hD).step; intro ps ⟨hpe, hpok, hpsl⟩
  have hl4 : ∀ m : List WWord, m.length = 4 → (m.map (·.idx)).length = 4 := fun m h => by simp [h]
  obtain ⟨hokA, heA⟩ := acctLeafSegs_eval w ps hpok _ hpe A.n A.b hcn hcb _ _ io.s io.c (hl4 _ hnm)
    (hl4 _ hbm) hs hcc _ _ hnmx hbmx hN hB (hpsl ▸ hpos)
  obtain ⟨hokB, heB⟩ := acctLeafSegs_eval w ps hpok _ hpe A.n' A.b' hcn' hcb' _ _ io.s' io.c' (hl4 _ hnm')
    (hl4 _ hbm') hs' hcc' _ _ hnmx' hbmx' hN' hB' (hpsl ▸ hpos')
  have hlenA := (eval_length w _ 0 hokA).trans (acctLeafSegs_len _ _ _ _ _ _ _)
  have hlenB := (eval_length w _ 0 hokB).trans (acctLeafSegs_len _ _ _ _ _ _ _)
  rw [heA, hpsl] at hlenA
  rw [heB, hpsl] at hlenB
  apply (keccakLayW_digest w _ hokA _ heA).step; intro lp hlp
  apply (keccakLayW_digest w _ hokB _ heB).step; intro lq hlq
  apply (chain2K_sound w kw _ _ A.shape 0 lp lq _ _ (fun ks hks => hsh ks hks) (by omega) rfl rfl hlp hlq
    (hlenA ▸ hc) (hlenB ▸ hc')).step
  intro r ⟨hrp, hrq, _, _⟩
  apply (emitRows_sound w _).step; intro _ hr1
  refine (emitRows_sound w _).weaken fun _ hr2 => ?_
  have e1 := eqRows_lin w _ _ (by simp [r.1.len_eq, hr]) hr1
  have e2 := eqRows_lin w _ _ (by simp [r.2.len_eq, hr']) hr2
  have hKB : (wordBytes w kw.indices).length = 32 := by simp [wordBytes_length, WVec.indices, kw.len_eq]
  have hxn := (holds_u256Of w io.n hn).2
  have hxb := (holds_u256Of w io.b hb).2
  have hxn' := (holds_u256Of w io.n' hn').2
  have hxb' := (holds_u256Of w io.b' hb').2
  have hnib : Nibs ((keyNibs (wordBytes w kw.indices)).drop A.shape.length) :=
    fun a ha => keyNibs_nibs _ a (List.mem_of_mem_drop ha)
  have hll : ((keyNibs (wordBytes w kw.indices)).drop A.shape.length).length < 2 ^ 32 := by
    rw [List.length_drop, keyNibs_length, hKB]; omega
  have hwf : Wf true (Node.leaf ((keyNibs (wordBytes w kw.indices)).drop A.shape.length)
      (acctVal (u256Of (io.n.map (·.eval w))).toNat (u256Of (io.b.map (·.eval w))).toNat
        (wordBytes w io.s) (wordBytes w io.c))) :=
    .leaf hnib hll (acctVal_small _ _ _ _ (Jaune.U256.toNat_lt _) (Jaune.U256.toNat_lt _)
      (by rw [wordBytes_length, hs]) (by rw [wordBytes_length, hcc]))
  have hlv := levelsK_ok (wordBytes w kw.indices) 0 A.shape (fun ks hks => hsh ks hks)
  have hkey := key_split (wordBytes w kw.indices) hKB A.shape (by omega)
  unfold AcctConclK acctPathK
  generalize (st.words.headD default).idx = sb at hrp hrq ⊢
  generalize (keyNibs (wordBytes w kw.indices)).drop A.shape.length = p at hrp hrq hwf hkey ⊢
  refine ⟨build w sb 0 (levelsK (wordBytes w kw.indices) 0 A.shape) (.leaf p (acctVal
      (u256Of (io.n.map (·.eval w))).toNat (u256Of (io.b.map (·.eval w))).toNat (wordBytes w io.s) (wordBytes w io.c))),
    build w sb 0 (levelsK (wordBytes w kw.indices) 0 A.shape) (.leaf p (acctVal
      (u256Of (io.n'.map (·.eval w))).toNat (u256Of (io.b'.map (·.eval w))).toNat (wordBytes w io.s') (wordBytes w io.c'))),
    by rw [hxn, hxb], by rw [hxn', hxb'], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wf_build w sb _ hwf _ 0 hlv
  · exact build_not_stub w sb 0 _ _ rfl
  · exact build_not_stub w sb 0 _ _ rfl
  · unfold Digest at hrp; unfold rootOf
    rw [← hrp, ← e1]; rfl
  · unfold Digest at hrq; unfold rootOf
    rw [← hrq, ← e2]; rfl
  · rw [hxn, hxb, ← hkey, get_build w _ _ _ _ 0 hlv]
    simp [get_leaf]
  · rw [hxn', hxb', ← hkey]
    exact put_build w _ p _ _ _ (by simp [Node.put]) _ 0 hlv

#assert_std_axioms acctBodyK_sound

/-! ## The trie key of an address -/

/-- Four words as a vector (the first four, defaults past the end). -/
def vec4 (l : List WWord) : WVec 4 :=
  ⟨[l.getD 0 default, l.getD 1 default, l.getD 2 default, l.getD 3 default], rfl⟩

theorem vec4_indices (l : List WWord) (h : l.length = 4) : (vec4 l).indices = l.map (·.idx) := by
  match l, h with
  | [a, b, c, d], _ => rfl

/-- The state-trie key words of the address held in the limbs `a`: Keccak-256 of the low 20 of
its 32 big-endian bytes. -/
def addrKeyW (a : List SlabLin) : SlabM (WVec 4) := do
  let m ← Sym.wordMsgW a
  let ps ← keyRunW (vec4 m) 12
  keccakLayW (segsLen ps) (segLay 0 ps)

theorem addrKeyW_noPub (a : List SlabLin) : Sym.NoPub (addrKeyW a) :=
  Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ =>
    Sym.NoPub.bind (keyRunW_noPub _ _) fun _ => Sym.NoPub.of (keccakLayW_pubIoRev _ _)

theorem addrKeyW_sound (w : Nat → BitVec 64) (a : List SlabLin) (ha : a.length = 4) :
    SlabSound w (addrKeyW a) (fun kw =>
      wordBytes w kw.indices = kec ((u256Of (a.map (·.eval w))).toBytes.drop 12)) := by
  unfold addrKeyW
  apply (wordMsg_bytes w _ ha).step; intro m ⟨hm, hmx⟩
  apply (keyRunW_sound w (vec4 m) 12 (by decide)).step; intro ps ⟨he, hok, _⟩
  refine (keccakLayW_bytes w _ (hok 0)).weaken fun kw h => ?_
  rw [h, he, vec4_indices m hm, hmx]

#assert_std_axioms addrKeyW_sound

/-! ## A new leaf under a branch, and the key's absence

A key a trie does not hold, whose path ends at a branch with no child at the key's next nibble:
the opened path before has that child empty (`build` over the bottom node `.empty`), so it reads
the key as absent (`get_build`), and writing there puts a leaf in the empty child
(`put_build`: `Node.put .empty k v = .leaf k v`), which is Ethereum's trie after the insert
(`StateTrie.put_canon`). `insLevelW` hashes that bottom branch before (the child empty) and
after (the child the new leaf's digest), and checks the key's nibble there is the shape's. -/

theorem kidSeg_empty_eval (w : Nat → BitVec 64) (sb d i : Nat) (ks : List Bool) (hks : ks.getD i false = false)
    (j : Nat) :
    (if ks.getD j false then hashRef (stubWs sb d j) else [Seg.c [0x80]]).flatMap (Seg.eval w) =
      childRef (kidNode w sb d i ks .empty j) (kidNode w sb d i ks .empty j).enc := by
  unfold kidNode
  by_cases hj : j = i
  · subst hj; rw [hks, if_pos rfl]; simp [Seg.eval, childRef]
  · rw [if_neg hj]
    split
    · rw [hashRef_eval w _ (stubWs_length _ _ _)]; rfl
    · simp [Seg.eval, childRef]

theorem levelSegsK_ok (w : Nat → BitVec 64) (sb d : Nat) (ks : List Bool) : segsOk w 0 (levelSegsK sb d ks) := by
  refine listSegs_ok w _ _ ?_
  rw [segsOk_append]
  refine ⟨flatMap_range_ok w _ (fun j pos => ?_) 16 _, ⟨trivial, trivial⟩⟩
  split
  · exact hashRef_ok w _ (stubWs_length _ _ _) pos
  · exact ⟨trivial, trivial⟩

/-- The bottom branch before an insert: every child from the stub words, the one at the key's
nibble empty. -/
theorem levelSegsK_empty_eval (w : Nat → BitVec 64) (sb d i : Nat) (ks : List Bool)
    (hks : ks.getD i false = false) :
    (levelSegsK sb d ks).flatMap (Seg.eval w) = (build w sb d [.branch i ks] .empty).enc := by
  simp only [levelSegsK, build, Node.enc]
  refine listSegs_eval w _ 0 ?_ _ ?_
  · rw [segsOk_append]
    refine ⟨flatMap_range_ok w _ (fun j pos => ?_) 16 _, ⟨trivial, trivial⟩⟩
    split
    · exact hashRef_ok w _ (stubWs_length _ _ _) pos
    · exact ⟨trivial, trivial⟩
  · rw [List.flatMap_append, encKids_map, List.flatten_append, flatMap_range_assoc, List.map_map,
      flatten_map]
    simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil, List.flatten_cons,
      List.flatten_nil]
    congr 1
    exact flatMap_range_congr _ _ 16 fun j _ => kidSeg_empty_eval w sb d i ks hks j

/-- The insert's bottom branch at level `d`: the key's nibble there is `i`; the branch with child
`i` empty, and with child `i` the new leaf whose digest is `lq`. -/
def insLevelW (kw : WVec 4) (sb d i : Nat) (ks : List Bool) (lq : WVec 4) : SlabM (WVec 4 × WVec 4) := do
  let x ← nibW kw d
  emitRow (SlabAndRow.eqLin x.lin (SlabLin.const (BitVec.ofNat 64 i)))
  let hp ← keccakLayW (segsLen (levelSegsK sb d ks)) (segLay 0 (levelSegsK sb d ks))
  let hq ← keccakLayW (segsLen (levelSegs sb d lq.indices (.branch i ks)))
    (segLay 0 (levelSegs sb d lq.indices (.branch i ks)))
  return (hp, hq)

theorem insLevelW_noPub (kw : WVec 4) (sb d i : Nat) (ks : List Bool) (lq : WVec 4) :
    Sym.NoPub (insLevelW kw sb d i ks lq) :=
  Sym.NoPub.bind (nibW_noPub _ _) fun _ =>
  Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ =>
  Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ =>
  Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => Sym.NoPub.pure _

theorem insLevelW_sound (w : Nat → BitVec 64) (kw : WVec 4) (sb d i : Nat) (ks : List Bool) (lq : WVec 4)
    (hd : d < 64) (hi : i < 16) (hks : ks.getD i false = false) (n' : Node) (hn' : n'.inner = true)
    (h32 : 32 ≤ n'.enc.length) (hlq : Digest w lq n') :
    SlabSound w (insLevelW kw sb d i ks lq) (fun r => nibOf (wordBytes w kw.indices) d = i ∧
      Digest w r.1 (build w sb d [.branch i ks] .empty) ∧ Digest w r.2 (build w sb d [.branch i ks] n') ∧
      (build w sb d [.branch i ks] .empty).enc.length = levelLenK ks ∧
      (build w sb d [.branch i ks] n').enc.length = levelLen (.branch i ks)) := by
  unfold insLevelW
  apply (nibW_sound w kw d hd).step; intro x hx
  apply (emitRow_sound w _).step; intro _ hr
  have hnib : nibOf (wordBytes w kw.indices) d = i := by
    rw [eqLin_sat_iff, WWord.eval_lin, eval_const, hx] at hr
    exact (ofNat_eq_iff16 (nibOf_lt _ _) hi).mp hr
  have he := levelSegsK_empty_eval w sb d i ks hks
  have hok := levelSegsK_ok w sb d ks
  have he' := levelSegs_eval w sb d lq.indices (WVec.indices_length lq) n' hn' h32 hlq (.branch i ks)
  have hok' := levelSegs_ok w sb d lq.indices (WVec.indices_length lq) (.branch i ks)
  apply (keccakLayW_digest w _ hok _ he).step; intro hp hhp
  apply (keccakLayW_digest w _ hok' _ he').step; intro hq hhq
  apply SlabSound.pure
  refine ⟨hnib, hhp, hhq, ?_, ?_⟩
  · rw [← he, eval_length w _ 0 hok, levelSegsK_len]
  · rw [← he', eval_length w _ 0 hok', levelSegs_len]

#assert_std_axioms insLevelW_sound

/-- A new account inserted under a branch: the branches above it (`upper`), the insert branch's
children before (`ks`, the child at the key's nibble `i` absent), the shapes of the new nonce and
balance. -/
structure AcctInsK where
  upper : List (List Bool)
  ks : List Bool
  i : Nat
  n' : Cls
  b' : Cls
  deriving Repr, DecidableEq

def AcctInsK.ok (A : AcctInsK) : Bool :=
  A.upper.all (·.length == 16) && A.ks.length == 16 && decide (A.i < 16) && !A.ks.getD A.i false &&
    decide (A.upper.length + 1 ≤ 61) && A.n'.ok && A.b'.ok &&
    decide (31 ≤ acctPos (pathLen (A.upper.length + 1)) A.n' A.b') &&
    decide (32 ≤ acctLeafLen (pathLen (A.upper.length + 1)) A.n' A.b') &&
    chainOkK (levelLenK A.ks) A.upper && chainOkK (levelLen (.branch A.i A.ks)) A.upper

/-- The insert piece: the root before and after, the new leaf's nonce and balance limbs and its
storage root and code hash words. `st` holds the sixteen child digests of every level, the insert
branch's included. -/
def acctInsK (A : AcctInsK) (root root' : List WWord) (n' b' : List SlabLin) (s' c' : List Nat) (kw : WVec 4)
    (st : WVec (64 * (A.upper.length + 1))) : SlabM Unit := do
  let st' ← allocPrivVec (64 * A.upper.length)
  let sb := (st.words.headD default).idx
  let sb' := (st'.words.headD default).idx
  let nm' ← Sym.wordMsgW n'
  let bm' ← Sym.wordMsgW b'
  fieldCheckW nm' A.n'
  fieldCheckW bm' A.b'
  let ps ← leafPathW kw (A.upper.length + 1)
  let lq ← keccakLayW (segsLen (acctLeafSegs ps A.n' A.b' (nm'.map (·.idx)) (bm'.map (·.idx)) s' c'))
    (segLay 0 (acctLeafSegs ps A.n' A.b' (nm'.map (·.idx)) (bm'.map (·.idx)) s' c'))
  let b ← insLevelW kw sb A.upper.length A.i A.ks lq
  let r ← chain2K kw sb sb' 0 A.upper b.1 b.2
  emitRows (List.zipWith SlabAndRow.eqLin (r.1.words.map (·.lin)) (root.map (·.lin)))
  emitRows (List.zipWith SlabAndRow.eqLin (r.2.words.map (·.lin)) (root'.map (·.lin)))

theorem acctInsK_noPub (A : AcctInsK) (root root' : List WWord) (n' b' : List SlabLin) (s' c' : List Nat)
    (kw : WVec 4) (st : WVec (64 * (A.upper.length + 1))) : Sym.NoPub (acctInsK A root root' n' b' s' c' kw st) := by
  unfold acctInsK
  refine Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (leafPathW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (insLevelW_noPub _ _ _ _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (chain2K_noPub _ _ _ _ _ _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  exact Sym.NoPub.of fun _ => rfl

/-- The opened path of an insert piece at the key with bytes `key`, the stub digests the words from
`sb` on: the branches `upper`, then the insert branch with `bot` at the key's nibble there. -/
def insPathK (A : AcctInsK) (w : Nat → BitVec 64) (sb : Nat) (key : Raw) (bot : Node) : Node :=
  build w sb 0 (levelsK key 0 A.upper) (build w sb A.upper.length [.branch A.i A.ks] bot)

/-- What an accepted insert piece says: the key is absent from the opened path the witness spells
over the stub words at `sb` (`insPathK` with the child empty), whose root is the root before, and
putting the new leaf there gives the path with that leaf as the child, whose root is the root after. -/
def InsConcl (w : Nat → BitVec 64) (A : AcctInsK) (root root' : List WWord) (n' b' : List SlabLin)
    (s' c' : List Nat) (kw : WVec 4) (sb : Nat) : Prop :=
  ∃ P P' : Node, P = insPathK A w sb (wordBytes w kw.indices) .empty ∧
    P' = insPathK A w sb (wordBytes w kw.indices)
      (.leaf ((keyNibs (wordBytes w kw.indices)).drop (A.upper.length + 1))
        (acctVal (PanZk.Zkvm.Word256.linsVal w n') (PanZk.Zkvm.Word256.linsVal w b') (wordBytes w s')
          (wordBytes w c'))) ∧
    Wf true P ∧ P.isStub = false ∧ P'.isStub = false ∧
    rootOf P = wordBytes w (root.map (·.idx)) ∧ rootOf P' = wordBytes w (root'.map (·.idx)) ∧
    P.get (keyNibs (wordBytes w kw.indices)) = some none ∧
    P.put (keyNibs (wordBytes w kw.indices))
      (acctVal (PanZk.Zkvm.Word256.linsVal w n') (PanZk.Zkvm.Word256.linsVal w b') (wordBytes w s')
        (wordBytes w c')) = some P'

theorem acctInsK_sound (w : Nat → BitVec 64) (A : AcctInsK) (hA : A.ok = true) (root root' : List WWord)
    (n' b' : List SlabLin) (s' c' : List Nat) (hr : root.length = 4) (hr' : root'.length = 4)
    (hn' : n'.length = 4) (hb' : b'.length = 4) (hs' : s'.length = 4) (hc' : c'.length = 4) (kw : WVec 4)
    (st : WVec (64 * (A.upper.length + 1))) :
    SlabSound w (acctInsK A root root' n' b' s' c' kw st)
      (fun _ => InsConcl w A root root' n' b' s' c' kw (st.words.headD default).idx) := by
  simp only [AcctInsK.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true'] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsh, hks16⟩, hi⟩, hksi⟩, hD⟩, hcn⟩, hcb⟩, hpos⟩, h32⟩, hcA⟩, hcB⟩ := hA
  unfold acctInsK
  apply (allocPrivVec_sound w _).step; intro st' _
  apply (wordMsg_bytes w _ hn').step; intro nm' ⟨hnm', hnmx'⟩
  apply (wordMsg_bytes w _ hb').step; intro bm' ⟨hbm', hbmx'⟩
  apply (fieldCheckW_sound w nm' hnm' _ hcn).step; intro _ hN'
  apply (fieldCheckW_sound w bm' hbm' _ hcb).step; intro _ hB'
  rw [hnmx'] at hN'; rw [hbmx'] at hB'
  apply (leafPathW_sound w kw (A.upper.length + 1) hD).step; intro ps ⟨hpe, hpok, hpsl⟩
  have hl4 : ∀ m : List WWord, m.length = 4 → (m.map (·.idx)).length = 4 := fun m h => by simp [h]
  obtain ⟨hokB, heB⟩ := acctLeafSegs_eval w ps hpok _ hpe A.n' A.b' hcn hcb _ _ s' c' (hl4 _ hnm')
    (hl4 _ hbm') hs' hc' _ _ hnmx' hbmx' hN' hB' (hpsl ▸ hpos)
  have hlenB := (eval_length w _ 0 hokB).trans (acctLeafSegs_len _ _ _ _ _ _ _)
  rw [heB, hpsl] at hlenB
  apply (keccakLayW_digest w _ hokB _ heB).step; intro lq hlq
  apply (insLevelW_sound w kw _ A.upper.length A.i A.ks lq (by omega) hi hksi _ rfl (by rw [hlenB]; exact h32)
    hlq).step
  intro b ⟨hnib, hbp, hbq, hlp, hlq'⟩
  apply (chain2K_sound w kw _ _ A.upper 0 b.1 b.2 _ _ (fun ks hks => hsh ks hks) (by omega) rfl rfl hbp hbq
    (hlp ▸ hcA) (hlq' ▸ hcB)).step
  intro r ⟨hrp, hrq, _, _⟩
  apply (emitRows_sound w _).step; intro _ hr1
  refine (emitRows_sound w _).weaken fun _ hr2 => ?_
  have e1 := eqRows_lin w _ _ (by simp [r.1.len_eq, hr]) hr1
  have e2 := eqRows_lin w _ _ (by simp [r.2.len_eq, hr']) hr2
  have hKB : (wordBytes w kw.indices).length = 32 := by simp [wordBytes_length, WVec.indices, kw.len_eq]
  have hxn' := (holds_u256Of w n' hn').2
  have hxb' := (holds_u256Of w b' hb').2
  have hlv := levelsK_ok (wordBytes w kw.indices) 0 A.upper (fun ks hks => hsh ks hks)
  have hkey := key_split (wordBytes w kw.indices) hKB A.upper (by omega)
  have hdrop : (keyNibs (wordBytes w kw.indices)).drop A.upper.length =
      A.i :: (keyNibs (wordBytes w kw.indices)).drop (A.upper.length + 1) := by
    have hlt : A.upper.length < (keyNibs (wordBytes w kw.indices)).length := by
      rw [keyNibs_length, hKB]; omega
    have hg : (keyNibs (wordBytes w kw.indices))[A.upper.length]'hlt = A.i := by
      simp only [keyNibs, List.getElem_map, List.getElem_range]; exact hnib
    rw [List.drop_eq_getElem_cons hlt, hg]
  have hlev : ∀ l ∈ [Level.branch A.i A.ks], l.ok = true := by
    intro l hl; simp at hl; subst hl; simp [Level.ok, hi, hks16]
  unfold InsConcl insPathK
  generalize (st.words.headD default).idx = sb at hrp hrq ⊢
  generalize (keyNibs (wordBytes w kw.indices)).drop (A.upper.length + 1) = p at hdrop hrq ⊢
  rw [hdrop] at hkey
  refine ⟨build w sb 0 (levelsK (wordBytes w kw.indices) 0 A.upper) (build w sb A.upper.length [.branch A.i A.ks] .empty),
    build w sb 0 (levelsK (wordBytes w kw.indices) 0 A.upper) (build w sb A.upper.length [.branch A.i A.ks]
      (.leaf p (acctVal (u256Of (n'.map (·.eval w))).toNat (u256Of (b'.map (·.eval w))).toNat (wordBytes w s') (wordBytes w c')))),
    rfl, by rw [hxn', hxb'], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wf_build w sb _ (wf_build w sb _ (.empty true) _ _ hlev) _ 0 hlv
  · exact build_not_stub w sb 0 _ _ rfl
  · exact build_not_stub w sb 0 _ _ rfl
  · unfold Digest at hrp; unfold rootOf
    rw [← hrp, ← e1]; rfl
  · unfold Digest at hrq; unfold rootOf
    rw [← hrq, ← e2]; rfl
  · rw [← hkey, get_build w _ _ _ _ 0 hlv]
    exact get_build w sb p .empty [.branch A.i A.ks] _ hlev
  · rw [hxn', hxb', ← hkey]
    refine put_build w _ _ _ _ _ ?_ _ 0 hlv
    exact put_build w sb p _ .empty _ (by simp [Node.put]) [.branch A.i A.ks] _ hlev

#assert_std_axioms acctInsK_sound

/-! ## Shapes at mainnet depth

An externally owned account under eight full branches of the state trie (mainnet holds some
300 million accounts) whose nonce is one byte below 128 and whose balance is nine bytes, both
before and after; and one with nonce zero becoming one, balance zero becoming eight bytes. -/

#guard (⟨List.replicate 8 (List.replicate 16 true), .small, .long 9, .small, .long 9⟩ : AcctK).ok
#guard (⟨List.replicate 8 (List.replicate 16 true), .zero, .zero, .small, .long 8⟩ : AcctK).ok
#guard (⟨List.replicate 9 (List.replicate 16 true), .long 3, .long 32, .long 3, .long 32⟩ : AcctK).ok
-- A new account under eight branches, the eighth with eleven children and none at nibble 5.
#guard (⟨List.replicate 7 (List.replicate 16 true), (List.range 16).map (fun j => j != 5 && j < 12), 5,
  .zero, .long 8⟩ : AcctInsK).ok
#guard Cls.of 0 = .zero ∧ Cls.of 127 = .small ∧ Cls.of 128 = .long 1 ∧ Cls.of (2 ^ 256 - 1) = .long 32

end Dreggference.Evm.TrieAcct

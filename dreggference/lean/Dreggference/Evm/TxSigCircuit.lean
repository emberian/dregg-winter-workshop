-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxSig
import Dreggference.Evm.TxPlainCircuit

/-!
# The signing hash and the sender as a circuit

`sigCircuit len` is the signature circuit of every transaction whose signing payload has `len`
bytes. Its public words are the sender (word 0), the sidecar's linked integers `Q_x, Q_y, e, r, s`
and the parity (words 1 to 6) and, from limb `payBase` on, the payload's bytes. It checks:

* the published digest `e` is Keccak-256 of the published payload (the byte-layout Keccak gadget
  `TrieKey.keccakLayW_bytes` over the public limbs, with the bytes of the last limb past the
  payload's end checked to be zero);
* the address of the published key: Keccak-256 of its 64 big-endian bytes, whose low 20 bytes
  are the published sender's;
* low `s` (word 5 at most `n / 2`).

The payload is opaque to the circuit: `TxSig.sigPayload` gives it for every kind of transaction
(legacy before and after EIP-155, EIP-2930, 1559, 4844, 7702, with any call data and access
list), and `TxSig.signingHash_payload` says Jaune's `Transaction.signingHash` is its Keccak-256.
So one circuit family, indexed by the payload's length alone, covers them all; `Decoded` states
that the published words are a transaction's, and `TxSig.Parity` how its `v` gives the parity.
The payload's length is the circuit's shape because the sponge's block count and padding position
are rows; the bytes themselves are public data of the block.

`recoverSender_signed`: an accepted `sigCircuit` whose words are a transaction's and Dsig's
`ecrecover` of its published integers give `recoverSender chainId tx = .ok snd`, under
`TxSig.RecoverAgrees`. `plain_root_signed` is `TxPlainCircuit.plain_root` with its signature
hypothesis replaced by those.

`signingHash_1559` (with `rlp_item_bytes`, `rlp_list`, `sig_u64`) states the payload of an
EIP-1559 call without data in `StateTrie`'s RLP encoders, the form a byte-layout circuit of the
transaction's decoding reads.
-/

namespace Dreggference.Evm.TxSigCircuit
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieCircuit
open Dreggference.Evm.TrieKey Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds Dreggference.Evm.TxWords
open Dreggference.Evm.TxPlainCircuit Dreggference.Evm.TxSig
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256 Dsig.Compiler.SlabKeccak
set_option autoImplicit false

/-! ## Bytes -/

theorem toBytes_go (acc : Bytes) (n : Nat) : Nat.toBytes.go acc n = beBytes n ++ acc := by
  induction n using Nat.strong_induction_on generalizing acc with
  | _ n ih =>
    cases n with
    | zero => simp [Nat.toBytes.go, beBytes]
    | succ m =>
      rw [Nat.toBytes.go, ih _ (by omega)]
      conv => rhs; rw [beBytes]
      simp [Nat.toUInt8]

theorem toBytes_eq (n : Nat) : Nat.toBytes n = beBytes n := by
  unfold Nat.toBytes; rw [toBytes_go]; simp

theorem big_append1 (xs : Raw) (x : UInt8) : Osaka.big (xs ++ [x]) = 256 * Osaka.big xs + x.toNat := by
  simp [Osaka.big, List.foldl_append]

theorem big_foldl (s : Nat) : ∀ bs : Raw,
    bs.foldl (fun a b => 256 * a + b.toNat) s = s * 256 ^ bs.length + Osaka.big bs
  | [] => by simp [Osaka.big]
  | b :: bs => by
    simp only [List.foldl_cons, List.length_cons]
    rw [big_foldl _ bs]
    have h := big_foldl (256 * 0 + b.toNat) bs
    simp only [Osaka.big, List.foldl_cons] at h ⊢
    rw [h, Nat.pow_succ]
    simp only [Nat.mul_zero, Nat.zero_add]
    rw [Nat.add_mul, Nat.mul_comm 256 s, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ _)]
    omega

theorem big_append (a b : Raw) : Osaka.big (a ++ b) = Osaka.big a * 256 ^ b.length + Osaka.big b := by
  unfold Osaka.big; rw [List.foldl_append, big_foldl]; rfl

theorem beBytes_big (b : UInt8) (hb : b ≠ 0) : ∀ (n : Nat) (bs : Raw), bs.length = n →
    beBytes (Osaka.big (b :: bs)) = b :: bs := by
  intro n
  induction n with
  | zero =>
    intro bs hl
    rw [List.length_eq_zero_iff] at hl; subst hl
    have hx : b.toNat ≠ 0 := fun h0 => hb (UInt8.toNat_inj.1 h0)
    have hb256 := b.toNat_lt
    simp only [Osaka.big, List.foldl_cons, List.foldl_nil]
    rw [beBytes, dif_neg (by omega)]
    rw [show (256 * 0 + b.toNat) / 256 = 0 by omega, show (256 * 0 + b.toNat) % 256 = b.toNat by omega]
    simp [beBytes]
  | succ n ih =>
    intro bs hl
    have hne : bs ≠ [] := by intro h; subst h; simp at hl
    rw [← List.dropLast_concat_getLast hne, ← List.cons_append, big_append]
    have hp : 0 < Osaka.big (b :: bs.dropLast) := by
      rw [show b :: bs.dropLast = [b] ++ bs.dropLast from rfl, big_append]
      have : 0 < b.toNat := Nat.pos_of_ne_zero fun h0 => hb (UInt8.toNat_inj.1 h0)
      simp [Osaka.big]
      exact Nat.lt_of_lt_of_le (Nat.mul_pos this (Nat.pow_pos (by decide : 0 < 256))) (Nat.le_add_right _ _)
    have hx := (bs.getLast hne).toNat_lt
    simp only [List.length_singleton, Nat.pow_one]
    have hl1 : Osaka.big [bs.getLast hne] = (bs.getLast hne).toNat := by simp [Osaka.big]
    rw [beBytes, dif_neg (by omega)]
    have e1 : (Osaka.big (b :: bs.dropLast) * 256 + Osaka.big [bs.getLast hne]) / 256 = Osaka.big (b :: bs.dropLast) := by
      omega
    have e2 : (Osaka.big (b :: bs.dropLast) * 256 + Osaka.big [bs.getLast hne]) % 256 = (bs.getLast hne).toNat := by
      omega
    rw [e1, e2, ih _ (by simp [hl])]
    simp

/-- The significant bytes of a big-endian string are the minimal bytes of its value. -/
theorem sig_eq : ∀ bs : Raw, Bytes.sig bs = beBytes (Osaka.big bs)
  | [] => by simp [Bytes.sig, Osaka.big, beBytes]
  | b :: bs => by
    by_cases hb : b = 0
    · subst hb
      have : Osaka.big ((0 : UInt8) :: bs) = Osaka.big bs := by
        rw [show (0 : UInt8) :: bs = [0] ++ bs from rfl, big_append]; simp [Osaka.big]
      rw [this, ← sig_eq bs]
      simp [Bytes.sig]
    · rw [beBytes_big b hb _ bs rfl]
      simp [Bytes.sig, hb]

theorem big16 (z : UInt16) : Osaka.big z.toBytes = z.toNat := by
  have := z.toNat_lt
  simp [UInt16.toBytes, Osaka.big, UInt16.toNat_shiftRight]
  omega

theorem big32 (y : UInt32) : Osaka.big y.toBytes = y.toNat := by
  have := y.toNat_lt
  rw [UInt32.toBytes, big_append, big16, big16, UInt16.length_toBytes]
  simp [UInt32.toNat_shiftRight]
  omega

theorem big64 (x : UInt64) : Osaka.big x.toBytes = x.toNat := by
  have := x.toNat_lt
  rw [UInt64.toBytes, big_append, big32, big32, UInt32.length_toBytes]
  simp [UInt64.toNat_shiftRight]
  omega

theorem u8_add (a n : Nat) : (UInt8.ofNat a) + n.toUInt8 = UInt8.ofNat (a + n) := by
  apply UInt8.toNat_inj.1
  simp [UInt8.toNat_add, Nat.toUInt8]

theorem toBytesPack_pos (n : Nat) (h : 0 < n) : Nat.toBytesPack n = beBytes n := by
  cases n with
  | zero => omega
  | succ m => rw [Nat.toBytesPack, toBytes_eq]

theorem rlp_item_bytes (bs : Raw) : Rlp.Item.toBytes (.bytes bs) = rlpBytes bs := by
  rw [Rlp.Item.toBytes_bytes_eq_bytesToBytesStructural]
  match bs with
  | [b] =>
    simp only [Rlp.Item.bytesToBytesStructural, rlpBytes, List.length_singleton, List.headD_cons, true_and]
    by_cases hb : b.toNat < 128
    · rw [if_pos (by rw [UInt8.lt_iff_toNat_lt]; simpa using hb), if_pos hb]
    · rw [if_neg (by rw [UInt8.lt_iff_toNat_lt]; simpa using hb), if_neg hb]
      simp [rlpHeader]
  | [] => simp [Rlp.Item.bytesToBytesStructural, rlpBytes, rlpHeader]
  | b :: c :: bs =>
    have hne : ¬ ((b :: c :: bs).length = 1 ∧ ((b :: c :: bs).headD 0).toNat < 128) := by simp
    rw [rlpBytes, if_neg hne]
    simp only [Rlp.Item.bytesToBytesStructural]
    unfold rlpHeader
    by_cases h : (b :: c :: bs).length < 56
    · rw [if_pos h, if_pos h]
      simp only [List.singleton_append, List.cons.injEq, and_true]
      exact u8_add 128 _
    · rw [if_neg h, if_neg h, ← Nat.toBytesPack_eq_toBytesPackStructural, toBytesPack_pos _ (by simp)]
      simp only [List.cons_append, List.cons.injEq, and_true]
      exact u8_add 183 _

theorem toBytesJoin_eq : ∀ rs : List Rlp.Item, Rlp.Items.toBytesJoin rs = (rs.map Rlp.Item.toBytes).flatten
  | [] => by rw [Rlp.Items.toBytesJoin]; rfl
  | r :: rs => by rw [Rlp.Items.toBytesJoin, toBytesJoin_eq rs]; rfl

theorem rlp_items (rs : List Rlp.Item) : Rlp.Items.toBytes rs = rlpList (rs.map Rlp.Item.toBytes) := by
  simp only [Rlp.Items.toBytes, rlpList, toBytesJoin_eq]
  unfold rlpHeader
  by_cases h : ((rs.map Rlp.Item.toBytes).flatten).length < 56
  · simp only [h, ite_true, List.singleton_append, List.cons.injEq, and_true]
    exact u8_add 192 _
  · have hp : Nat.toBytesPack ((rs.map Rlp.Item.toBytes).flatten).length =
        beBytes ((rs.map Rlp.Item.toBytes).flatten).length := toBytesPack_pos _ (by omega)
    simp only [h, ite_false, hp, List.cons_append, List.cons.injEq, and_true]
    exact u8_add 247 _

theorem rlp_list (rs : List Rlp.Item) : Rlp.Item.toBytes (.list rs) = rlpList (rs.map Rlp.Item.toBytes) := by
  rw [Rlp.Item.toBytes, rlp_items]

theorem sig_u64 (x : UInt64) : Bytes.sig x.toBytes = beBytes x.toNat := by rw [sig_eq, big64]

theorem ofBytes32 (a b c d : UInt8) : UInt32.ofBytes a b c d = Bytes.toUInt32 [a, b, c, d] := by
  rw [UInt32.ofBytes_eq_halves]; rfl

/-- An address's 20 bytes decode to it. -/
theorem toAddress_toBytes (a : Address) : Bytes.toAddress? a.toBytes = some a := by
  obtain ⟨x, y, z⟩ := a
  have hx := toUInt32_toBytes x
  have hy := UInt64.toUInt64_toBytes y
  have hz := UInt64.toUInt64_toBytes z
  simp only [UInt64.toBytes, UInt32.toBytes, UInt16.toBytes, List.cons_append, List.nil_append] at hx hy hz
  simp only [Address.toBytes, U128.toBytes, UInt64.toBytes, UInt32.toBytes, UInt16.toBytes, List.cons_append,
    List.nil_append, Bytes.toAddress?, ofBytes32, UInt64.ofBytes_eq_toUInt64, hx, hy, hz]

/-! ## The signing payload -/

/-- The EIP-1559 signing payload of a call with no call data and no access list, from its chain
id, nonce, priority fee, fee cap, gas limit, the target's 20 bytes and the value. -/
def payload1559 (cid nonce prio maxFee gas : Nat) (to : Raw) (value : Nat) : Raw :=
  0x02 :: rlpList [rlpBytes (beBytes cid), rlpBytes (beBytes nonce), rlpBytes (beBytes prio),
    rlpBytes (beBytes maxFee), rlpBytes (beBytes gas), rlpBytes to, rlpBytes (beBytes value), rlpBytes [],
    rlpList []]

/-- **Jaune's signing hash of such a transaction.** -/
theorem signingHash_1559 {tx : Jaune.Transaction} {cid : UInt64} {prio maxFee : Nat} {t : Address}
    (htype : tx.type = .eip1559 cid prio maxFee (some t) []) (hdata : tx.data = []) :
    tx.signingHash =
      some (Bytes.keccak (payload1559 cid.toNat tx.nonce.toNat prio maxFee tx.gasLimit t.toBytes tx.value)) := by
  unfold Transaction.signingHash
  rw [htype]
  simp only [rlp_list, List.map_cons, List.map_nil, rlp_item_bytes, sig_u64, toBytes_eq, hdata,
    AccessList.toRlpItem, Functor.map, Option.map, Option.getD, payload1559]
  rfl

#assert_std_axioms signingHash_1559

/-! ## The circuit -/

/-- `x` as four constant limbs. -/
def bigLins (x : Nat) : List SlabLin :=
  [.const (BitVec.ofNat 64 x), .const (BitVec.ofNat 64 (x / 2 ^ 64)), .const (BitVec.ofNat 64 (x / 2 ^ 128)),
    .const (BitVec.ofNat 64 (x / 2 ^ 192))]

theorem linsVal_bigLins (w : Nat → BitVec 64) (x : Nat) (hx : x < 2 ^ 256) : linsVal w (bigLins x) = x := by
  simp only [bigLins, linsVal, eval_const, BitVec.toNat_ofNat]
  omega

/-- The mask of bytes 4-7 of a 64-bit word. -/
def hiMask : BitVec 64 := BitVec.allOnes 64 <<< 32

/-- The mask of bytes `k` to 7 of a 64-bit word. -/
def tailMask (k : Nat) : BitVec 64 := BitVec.allOnes 64 <<< (8 * k)

/-- The 64-bit limbs holding `len` payload bytes. -/
def payLimbs (len : Nat) : Nat := (len + 7) / 8

/-- The first public limb of the payload: after the seven 256-bit words. -/
def payBase : Nat := 28

/-- **The published payload**: the first `len` little-endian bytes of the public limbs from
`payBase` on. -/
def sigBytes (pubIo : List (BitVec 64)) (len : Nat) : Raw := ((pubIo.drop payBase).flatMap le8).take len

/-- The row that zeroes the bytes of the last payload limb past the payload's end; none when the
payload fills its limbs. -/
def tailRows (len : Nat) (pay : List WWord) : List SlabAndRow :=
  if len % 8 = 0 then []
  else [⟨(pay.getD (len / 8) default).lin, SlabLin.const (tailMask (len % 8)), SlabLin.zero⟩]

/-- Public words (four limbs each, least significant first): 0 the sender, then the sidecar's
linked integers in its order: 1 and 2 the key's coordinates `Q_x`, `Q_y`, 3 the signing hash `e`,
4 `r`, 5 `s`, 6 the parity (`TxSigLink.sigVals`); from limb `payBase` on, the signing payload's
`len` bytes, eight to a limb, least significant first. `r` and the parity take no row: the
receiver computes the parity link's MACs from words 1 to 6. -/
def sigBody (len : Nat) (pub : WVec (payBase + payLimbs len)) : SlabM Unit := do
  emitRows (tailRows len (pub.words.drop payBase))
  let d ← keccakLayW (segsLen [.r ((pub.words.drop payBase).map (·.idx)) 0 len])
    (segLay 0 [.r ((pub.words.drop payBase).map (·.idx)) 0 len])
  let mE ← Sym.wordMsgW (Sym.chunk pub.words 3)
  emitRows (List.zipWith SlabAndRow.eqLin (mE.map (·.lin)) (d.words.map (·.lin)))
  let mX ← Sym.wordMsgW (Sym.chunk pub.words 1)
  let mY ← Sym.wordMsgW (Sym.chunk pub.words 2)
  let a ← keccakLayW 64 (segLay 0 [.r (mX.map (·.idx)) 0 32, .r (mY.map (·.idx)) 0 32])
  let mS ← Sym.wordMsgW (Sym.chunk pub.words 0)
  emitRows [SlabAndRow.eqLin (mS.getD 3 default).lin (a.words.getD 3 default).lin,
    SlabAndRow.eqLin (mS.getD 2 default).lin (a.words.getD 2 default).lin,
    ⟨(mS.getD 1 default).lin.xor (a.words.getD 1 default).lin, SlabLin.const hiMask, SlabLin.zero⟩]
  leW (Sym.chunk pub.words 5) (bigLins (secp256k1.curveOrder / 2))

def sigM (len : Nat) : SlabM (WVec (payBase + payLimbs len)) := do
  let pub ← allocPubVec (payBase + payLimbs len)
  sigBody len pub
  return pub

/-- **The signature circuit of a signing payload of `len` bytes**: one circuit for every kind of
transaction whose payload has that length. -/
def sigCircuit (len : Nat) : SlabCircuit := SlabM.build (sigM len)

theorem sigBody_noPub (len : Nat) (pub : WVec (payBase + payLimbs len)) : Sym.NoPub (sigBody len pub) := by
  unfold sigBody
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of (keccakLayW_pubIoRev _ _)) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => ?_
  exact leW_noPub _ _

/-! ## What an accepted circuit says -/

/-- **What an accepted `sigCircuit len` says**: the published digest is Keccak-256 of the
published payload, the published sender is the low 20 bytes of Keccak-256 of the published key,
and `s` is low. -/
structure SigOk (len : Nat) (pubIo : List (BitVec 64)) : Prop where
  e : Bytes.keccak (sigBytes pubIo len) = Nat.toU256 (Sym.pubNat pubIo 3)
  key : (Bytes.keccak ((Nat.toU256 (Sym.pubNat pubIo 1)).toBytes ++ (Nat.toU256 (Sym.pubNat pubIo 2)).toBytes)).toBytes.drop 12 =
    (Nat.toU256 (Sym.pubNat pubIo 0)).toBytes.drop 12
  lowS : Sym.pubNat pubIo 5 ≤ secp256k1.curveOrder / 2

theorem byte_eq_of_hi (x y : BitVec 64) (h : (x ^^^ y) &&& hiMask = 0#64) (j : Nat) (hj4 : 4 ≤ j) (hj : j < 8) :
    byteOf x j = byteOf y j := by
  apply KeccakBridge.u8_ext
  intro u hu
  rw [byteOf_bit _ _ _ hu, byteOf_bit _ _ _ hu]
  have := congrArg (fun z : BitVec 64 => z.getLsbD (8 * j + u)) h
  have hm : hiMask.getLsbD (8 * j + u) = true := by
    simp only [hiMask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
    simp; omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, hm, Bool.and_true, BitVec.getLsbD_zero] at this
  revert this
  cases x.getLsbD (8 * j + u) <;> cases y.getLsbD (8 * j + u) <;> simp

/-- A word whose bytes from `k` on are masked to zero has byte `j` zero for `k ≤ j < 8`. -/
theorem byte_zero_of_tail (x : BitVec 64) (k : Nat) (h : x &&& tailMask k = 0#64) (j : Nat) (hk : k ≤ j)
    (hj : j < 8) : byteOf x j = 0 := by
  apply KeccakBridge.u8_ext
  intro u hu
  rw [byteOf_bit _ _ _ hu]
  have := congrArg (fun z : BitVec 64 => z.getLsbD (8 * j + u)) h
  have hm : (tailMask k).getLsbD (8 * j + u) = true := by
    simp only [tailMask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
    simp; omega
  simp only [BitVec.getLsbD_and, hm, Bool.and_true, BitVec.getLsbD_zero] at this
  rw [this]
  simp

/-- **The payload's run is well placed**: with `tailRows` satisfied, the limbs hold zero past the
payload's `len` bytes. -/
theorem pay_ok (w : Nat → BitVec 64) (len : Nat) (pay : List WWord) (hl : pay.length = payLimbs len)
    (h : ∀ r ∈ tailRows len pay, r.Sat w) : Seg.Ok w 0 (.r (pay.map (·.idx)) 0 len) := by
  unfold payLimbs at hl
  refine ⟨Nat.le_refl _, by rw [List.length_map, hl]; omega, fun j hj => ?_⟩
  rcases hj with hj | hj
  · omega
  · by_cases hj8 : j < 8 * (pay.map (·.idx)).length
    · rw [wordBytes_getD w _ j hj8]
      rw [List.length_map, hl] at hj8
      have h8 : len % 8 ≠ 0 := by omega
      have hq : j / 8 = len / 8 := by omega
      have hlt : len / 8 < pay.length := by omega
      unfold tailRows at h
      rw [if_neg h8] at h
      have hr := h _ (List.mem_singleton.2 rfl)
      simp only [SlabAndRow.Sat, WWord.eval_lin, eval_const, eval_zero, BitVec.xor_zero] at hr
      have hidx : w ((pay.map (·.idx)).getD (j / 8) 0) = (pay.getD (len / 8) default).val w := by
        rw [hq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hlt]
        rfl
      rw [hidx]
      exact byte_zero_of_tail _ _ hr _ (by omega) (Nat.mod_lt _ (by decide))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wordBytes_length]; omega)]; rfl

theorem drop12_of_rows (w : Nat → BitVec 64) (s a : List WWord) (hs : s.length = 4) (ha : a.length = 4)
    (h : ∀ r ∈ [SlabAndRow.eqLin (s.getD 3 default).lin (a.getD 3 default).lin,
      SlabAndRow.eqLin (s.getD 2 default).lin (a.getD 2 default).lin,
      (⟨(s.getD 1 default).lin.xor (a.getD 1 default).lin, SlabLin.const hiMask, SlabLin.zero⟩ : SlabAndRow)], r.Sat w) :
    (wordBytes w (s.map (·.idx))).drop 12 = (wordBytes w (a.map (·.idx))).drop 12 := by
  match s, a, hs, ha with
  | [s0, s1, s2, s3], [a0, a1, a2, a3], _, _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    obtain ⟨h3, h2, h1⟩ := h
    rw [eqLin_sat_iff, WWord.eval_lin, WWord.eval_lin] at h3 h2
    simp only [List.getD_cons_succ, List.getD_cons_zero, SlabAndRow.Sat, eval_xor, WWord.eval_lin, eval_const,
      eval_zero, BitVec.xor_zero] at h1
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h3 h2
    rw [wordBytes_idx, wordBytes_idx]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [h3, h2]
    simp only [le8, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
    rw [byte_eq_of_hi _ _ h1 4 (by decide) (by decide), byte_eq_of_hi _ _ h1 5 (by decide) (by decide),
      byte_eq_of_hi _ _ h1 6 (by decide) (by decide), byte_eq_of_hi _ _ h1 7 (by decide) (by decide)]

theorem run32_ok (w : Nat → BitVec 64) (ws : List Nat) (hl : ws.length = 4) (pos : Nat) :
    Seg.Ok w pos (.r ws 0 32) := by
  have := run_ok_tail w ws pos; rwa [hl] at this

theorem run32_eval (w : Nat → BitVec 64) (ws : List Nat) (hl : ws.length = 4) :
    Seg.eval w (.r ws 0 32) = wordBytes w ws := by
  simp only [Seg.eval, List.drop_zero]
  rw [List.take_of_length_le (by rw [wordBytes_length, hl])]

theorem sigBody_sound (w : Nat → BitVec 64) (len : Nat) (pub : WVec (payBase + payLimbs len)) :
    SlabSound w (sigBody len pub) (fun _ => SigOk len (pub.words.map (·.val w))) := by
  have hPl : pub.words.length = payBase + payLimbs len := pub.len_eq
  have hc : ∀ i, i < 7 → (Sym.chunk pub.words i).length = 4 := fun i hi =>
    Sym.chunk_length _ _ (by rw [hPl]; unfold payBase; omega)
  have hv : ∀ i, linsVal w (Sym.chunk pub.words i) = Sym.pubNat (pub.words.map (·.val w)) i :=
    Sym.linsVal_chunk w _
  have hu : ∀ i, i < 7 → u256Of ((Sym.chunk pub.words i).map (·.eval w)) =
      Nat.toU256 (Sym.pubNat (pub.words.map (·.val w)) i) := by
    intro i hi; rw [← hv, ← toU256_toNat (u256Of _), ← (holds_u256Of w _ (hc i hi)).2]
  unfold sigBody
  apply (emitRows_sound w _).step; intro _ hmask
  have hok : segsOk w 0 [.r ((pub.words.drop payBase).map (·.idx)) 0 len] :=
    ⟨pay_ok w len _ (by rw [List.length_drop, hPl]; omega) hmask, trivial⟩
  apply (keccakLayW_bytes w _ hok).step; intro d hd
  apply (wordMsg_bytes w _ (hc 3 (by decide))).step; intro mE ⟨hmE, hbE⟩
  apply (emitRows_sound w _).step; intro _ hEq
  apply (wordMsg_bytes w _ (hc 1 (by decide))).step; intro mX ⟨hmX, hbX⟩
  apply (wordMsg_bytes w _ (hc 2 (by decide))).step; intro mY ⟨hmY, hbY⟩
  have hok2 : segsOk w 0 [.r (mX.map (·.idx)) 0 32, .r (mY.map (·.idx)) 0 32] :=
    ⟨run32_ok w _ (by rw [List.length_map, hmX]) _, run32_ok w _ (by rw [List.length_map, hmY]) _, trivial⟩
  apply (keccakLayW_bytes w _ hok2).step; intro a ha
  apply (wordMsg_bytes w _ (hc 0 (by decide))).step; intro mS ⟨hmS, hbS⟩
  apply (emitRows_sound w _).step; intro _ hSr
  refine (leW_sound w _ _ (by rw [hc 5 (by decide)]; rfl)).weaken fun _ hlow => ⟨?_, ?_, ?_⟩
  · -- the signing hash
    have hpay : [Seg.r ((pub.words.drop payBase).map (·.idx)) 0 len].flatMap (Seg.eval w) =
        sigBytes (pub.words.map (·.val w)) len := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Seg.eval, List.drop_zero, sigBytes]
      rw [wordBytes_idx, List.map_drop]
    have hE : wordBytes w (mE.map (·.idx)) = wordBytes w d.indices := by
      rw [wordBytes_idx, WVec.indices, wordBytes_idx, eqRows_vals w mE d.words (by simp [hmE, d.len_eq]) hEq]
    rw [hbE, hd, hpay, hu 3 (by decide)] at hE
    unfold kec at hE
    rw [← U256.toU256_toBytes (Bytes.keccak _), ← hE, U256.toU256_toBytes]
  · -- the sender
    have hk : wordBytes w a.indices =
        kec ((Nat.toU256 (Sym.pubNat (pub.words.map (·.val w)) 1)).toBytes ++
          (Nat.toU256 (Sym.pubNat (pub.words.map (·.val w)) 2)).toBytes) := by
      rw [ha]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        run32_eval w (mX.map (·.idx)) (by rw [List.length_map, hmX]),
        run32_eval w (mY.map (·.idx)) (by rw [List.length_map, hmY]), hbX, hbY,
        hu 1 (by decide), hu 2 (by decide)]
    have hd12 := drop12_of_rows w mS a.words hmS a.len_eq hSr
    rw [hbS, hu 0 (by decide)] at hd12
    rw [hd12, ← WVec.indices, hk]
    rfl
  · rw [hv, linsVal_bigLins w _ (by decide)] at hlow
    exact hlow

theorem sigM_sound (w : Nat → BitVec 64) (len : Nat) :
    SlabSoundPub w (sigM len) (fun pub => pub.vals w) (fun pub => SigOk len (pub.words.map (·.val w))) := by
  unfold sigM
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w _) ?_ (fun _ _ => ?_) ?_
  · intro pub s
    exact (Sym.NoPub.bind (sigBody_noPub len pub) fun _ => Sym.NoPub.pure _) s
  · simp only [SlabM.run_bind, SlabM.run_pure]
  · intro pub _
    exact (sigBody_sound w len pub).step fun _ h =>
      SlabSound.pure w pub (P := fun r : WVec (payBase + payLimbs len) => SigOk len (r.words.map (·.val w))) h

/-- **What an accepted signature circuit says, on its public words**, for every payload length. -/
theorem sig_proved (len : Nat) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (sigCircuit len).Sat pubIo w) : SigOk len pubIo := by
  obtain ⟨hpub, h⟩ := SlabM.run_sound (sigM_sound w len) hsat
  rw [hpub]; exact h

#assert_std_axioms sig_proved

/-! ## From the circuit to `recoverSender` -/

/-- **The published key's address is the published sender.** -/
theorem sig_key {len : Nat} {pubIo : List (BitVec 64)} (h : SigOk len pubIo) {snd : Address}
    (hs : Sym.pubNat pubIo 0 = snd.toNat) :
    keyAddress (Sym.pubNat pubIo 1, Sym.pubNat pubIo 2) = some snd := by
  unfold keyAddress
  rw [h.key, addr_word_bytes snd _ (by rw [U256.toNat_toU256_of_lt (Sym.pubNat_lt _ _), hs]), toAddress_toBytes]

/-- **The signature circuit's public words are a transaction's**: the published payload is its
signing payload (`TxSig.sigPayload`: every kind of transaction has one, `signingHash_payload`), the
published `r` and `s` are its signature's, its `v` gives the published parity by its kind
(`TxSig.Parity`: typed, EIP-155, or before EIP-155), and the published sender is `snd`.
Discharged by the block statement's decoding of the transaction: `sigPayload tx` is the RLP list
of the transaction's fields without its signature, a re-headed part of its bytes in the block
body. -/
structure Decoded (len : Nat) (io : List (BitVec 64)) (chainId : UInt64) (tx : Jaune.Transaction)
    (snd : Address) : Prop where
  payload : sigBytes io len = sigPayload tx
  sender : Sym.pubNat io 0 = snd.toNat
  r : Sym.pubNat io 4 = tx.r.toU256.toNat
  s : Sym.pubNat io 5 = tx.s.toU256.toNat
  parity : Parity chainId tx (Sym.pubNat io 6)

/-- **The published digest is the transaction's signing hash.** -/
theorem sig_hash {len : Nat} {pubIo : List (BitVec 64)} (h : SigOk len pubIo) {chainId : UInt64}
    {tx : Jaune.Transaction} {snd : Address} (hd : Decoded len pubIo chainId tx snd) :
    tx.signingHash = some (Nat.toU256 (Sym.pubNat pubIo 3)) := by
  rw [signingHash_payload, ← hd.payload, h.e]

#assert_std_axioms sig_hash sig_key

/-- **The sender of a transaction, from its signature circuit and Dsig's recovery.** If
`sigCircuit len` is satisfied with public words `io` that are `tx`'s (`Decoded`), the published
parity is a bit, and Dsig's `ecrecover` of the published digest, `r`, `s` and parity gives the
published key, then `recoverSender` gives the published sender, the key's address.

Who discharges the hypotheses: `hA` the curve agreement (`DsigReal.Secp256k1Recover.recoverAgrees`);
`hsat` the binary proof's verification; `hd` the decoding of the transaction; `hy` the receiver's
check of word 6; `hrec` the sidecar's statement: one copy's (`TxSig.recoverSender_sidecar`'s
`secp256k1Sidecar_ecrecover`) or a linked batch's (`TxSigLink.senders_linked`). -/
theorem recoverSender_signed (hA : RecoverAgrees) (len : Nat)
    {io : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (sigCircuit len).Sat io w)
    {chainId : UInt64} {tx : Jaune.Transaction} {snd : Address} (hd : Decoded len io chainId tx snd)
    (hy : Sym.pubNat io 6 < 2)
    (hrec : Dsig.Curves.Secp256k1.ecrecover (Sym.pubNat io 3) (Sym.pubNat io 4) (Sym.pubNat io 5)
      (Sym.pubNat io 6) = some (Sym.pubNat io 1, Sym.pubNat io 2)) :
    recoverSender chainId tx = .ok snd := by
  have ok := sig_proved len hsat
  rw [hd.r, hd.s] at hrec
  obtain ⟨hr1, hrn, hs1, hsn, _⟩ := ecrecover_ranges hrec
  exact recoverSender_parity hA (sig_hash ok hd) (by omega) (by rw [order_eq]; exact hrn) (by omega)
    (hd.s ▸ ok.lowS) hy hd.parity (by rw [U256.toNat_toU256_of_lt (Sym.pubNat_lt _ _)]; exact hrec)
    (sig_key ok hd.sender)

#assert_std_axioms recoverSender_signed

/-- **A signed plain transfer between two state roots, as Jaune runs it.** `TxPlainCircuit.plain_root`
with its signature hypothesis `hrec` replaced by the signature circuit and Dsig's recovery of its
published words: for every block on a fork without state gas, every `State` held by a trie with the
published root before and every EIP-1559 transfer with no call data whose fields are the published
words of the transfer circuit and whose signing payload, signature and sender are the signature
circuit's: the transfer's witness spells openings `z`, and two of the byte strings in
`plainSeen` have one Keccak-256 digest, or `Transaction.run` succeeds with the published gas and
every trie holding the state after it has the published root after.

Who discharges the hypotheses: as `plain_root` (the shape, the proof's verification, the block's
running gas, the decoding of the transaction and header, the state at the root before) and as
`recoverSender_signed`. -/
theorem plain_root_signed (P : PlainShape) (hP : P.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (plainTxCircuit P).Sat pubIo w)
    (hA : RecoverAgrees) (len : Nat) {sigIo : List (BitVec 64)} {w' : Nat → BitVec 64}
    (hsig : (sigCircuit len).Sat sigIo w')
    {block : BlockContext} {state : State} {bout : BlockOutput} {tx : Jaune.Transaction} {index : Nat}
    {snd t : Address} {prio maxFee : Nat}
    (hd : Decoded len sigIo block.chainId tx snd) (hy : Sym.pubNat sigIo 6 < 2)
    (hrec : Dsig.Curves.Secp256k1.ecrecover (Sym.pubNat sigIo 3) (Sym.pubNat sigIo 4) (Sym.pubNat sigIo 5)
      (Sym.pubNat sigIo 6) = some (Sym.pubNat sigIo 1, Sym.pubNat sigIo 2))
    (hfork : block.fork ≠ .amsterdam)
    (htype : tx.type = .eip1559 block.chainId prio maxFee (some t) [])
    (hdata : tx.data = [])
    (hblock : tx.gasLimit ≤ block.gasLimit - bout.blockGasUsed)
    (hs : Sym.pubNat pubIo 2 = snd.toNat) (ht : Sym.pubNat pubIo 3 = t.toNat)
    (hcb : Sym.pubNat pubIo 4 = block.coinbase.toNat) (hval : Sym.pubNat pubIo 5 = tx.value)
    (hF : Sym.pubNat pubIo 6 = maxFee) (hPr : Sym.pubNat pubIo 7 = prio)
    (hB : Sym.pubNat pubIo 8 = block.baseFeePerGas) (hN : Sym.pubNat pubIo 9 = tx.nonce.toNat)
    (hGl : Sym.pubNat pubIo 10 = tx.gasLimit)
    (T : Node) (hT : Holds T state) (hroot : rootOf T = pubBytes pubIo 0) :
    ∃ z, z = plainWit P w pubIo ∧ PlainOk pubIo P.rcp.isNew z ∧
      (Clash (plainSeen z T state snd t block.coinbase) ∨
    ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement.gasUsed = Sym.pubNat pubIo 11 ∧
      r.receipt = makeReceipt tx none (bout.cumulativeGasUsed + Sym.pubNat pubIo 11) [] ∧
      out'.blockGasUsed = bout.blockGasUsed + Sym.pubNat pubIo 11 ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + Sym.pubNat pubIo 11 ∧
      ∃ U, Holds U r.state ∧ rootOf U = pubBytes pubIo 1) :=
  plain_root P hP hsat hfork htype hdata (recoverSender_signed hA len hsig hd hy hrec)
    hblock hs ht hcb hval hF hPr hB hN hGl T hT hroot

#assert_std_axioms plain_root_signed

/-! ## Transaction 24 of block 26651203

Its signing hash is Keccak-256 of `payload1559` of its fields, which is `TxSig.sigPayload` of it
(`TxSig.sigChecks` checks the recovery on it). -/

#guard match Bytes.toExceptTransaction tx24raw with
  | .ok tx =>
    match tx.type with
    | .eip1559 cid prio maxFee (some t) [] =>
      tx.data.isEmpty &&
        sigPayload tx == payload1559 cid.toNat tx.nonce.toNat prio maxFee tx.gasLimit t.toBytes tx.value
    | _ => false
  | .error _ => false

end Dreggference.Evm.TxSigCircuit

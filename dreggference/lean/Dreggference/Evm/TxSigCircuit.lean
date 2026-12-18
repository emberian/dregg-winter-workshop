-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxSig
import Dreggference.Evm.TxPlainCircuit

/-!
# The signing hash and the sender as circuits

`sigCircuit S` computes, over the words of an EIP-1559 call with no call data and no access list
(sender, target, value, fee cap, priority fee, nonce, gas limit; the chain id is shape data):

* the signing payload `0x02 ‖ rlp([chainId, nonce, priority, feeCap, gasLimit, to, value, "", []])`,
  each number as the RLP string of its minimal big-endian bytes (the byte count of each is shape
  data, `TrieAcct.Cls`, checked on the word's bytes), laid out as byte segments and hashed with
  the byte-layout Keccak gadget (`TrieKey.keccakLayW_bytes`); the digest is published as four
  limbs (word 9), the `e` the `sidecar` prover's statement links to;
* the address of the published key `(Q_x, Q_y)` (words 7, 8): Keccak-256 of its 64 big-endian
  bytes, whose low 20 bytes are the published sender's (word 0);
* low `s` (word 10 at most `n / 2`);
* `r` and the parity `v` as words 11 and 12, with no row: with the key, the digest and `s` they
  are the integers the parity link ties to the sidecar's copy (`TxSigLink`).

`signingHash_1559`: Jaune's `Transaction.signingHash` of such a transaction is Keccak-256 of
`payload1559` of its fields (through `rlp_item_bytes`, `rlp_list`: Jaune's RLP encoder is
`StateTrie.rlpBytes`/`rlpList`; `sig_u64`: a `UInt64`'s significant bytes are its minimal
big-endian bytes).

`recoverSender_signed`: an accepted `sigCircuit` and an accepted sidecar circuit whose linked
words are its digest and key and whose public bits are the transaction's `r`, `s` and parity
give `recoverSender chainId tx = .ok snd`, under the sidecar's group-law step and
`TxSig.RecoverAgrees`. `plain_root_signed` is `TxPlainCircuit.plain_root` with its signature
hypothesis replaced by those two accepted circuits.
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

theorem u8_add (a n : Nat) (ha : a < 256) : (UInt8.ofNat a) + n.toUInt8 = UInt8.ofNat (a + n) := by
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
      exact u8_add 128 _ (by decide)
    · rw [if_neg h, if_neg h, ← Nat.toBytesPack_eq_toBytesPackStructural, toBytesPack_pos _ (by simp)]
      simp only [List.cons_append, List.cons.injEq, and_true]
      exact u8_add 183 _ (by decide)

theorem toBytesJoin_eq : ∀ rs : List Rlp.Item, Rlp.Items.toBytesJoin rs = (rs.map Rlp.Item.toBytes).flatten
  | [] => by rw [Rlp.Items.toBytesJoin]; rfl
  | r :: rs => by rw [Rlp.Items.toBytesJoin, toBytesJoin_eq rs]; rfl

theorem rlp_items (rs : List Rlp.Item) : Rlp.Items.toBytes rs = rlpList (rs.map Rlp.Item.toBytes) := by
  simp only [Rlp.Items.toBytes, rlpList, toBytesJoin_eq]
  unfold rlpHeader
  by_cases h : ((rs.map Rlp.Item.toBytes).flatten).length < 56
  · simp only [h, ite_true, List.singleton_append, List.cons.injEq, and_true]
    exact u8_add 192 _ (by decide)
  · have hp : Nat.toBytesPack ((rs.map Rlp.Item.toBytes).flatten).length =
        beBytes ((rs.map Rlp.Item.toBytes).flatten).length := toBytesPack_pos _ (by omega)
    simp only [h, ite_false, hp, List.cons_append, List.cons.injEq, and_true]
    exact u8_add 247 _ (by decide)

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

/-- The RLP string of a number from its word's 32 big-endian bytes `m`, for the shape `c`:
position-independent segments (`TrieKey.keyRunW` shifts the first partial word). -/
def fieldRunW (m : WVec 4) : Cls → SlabM (List Seg)
  | .zero => pure [.c [0x80]]
  | .small => keyRunW m 31
  | .long L => do
    let ps ← keyRunW m (32 - L)
    pure (.c [UInt8.ofNat (0x80 + L)] :: ps)

theorem fieldRunW_noPub (m : WVec 4) (c : Cls) : Sym.NoPub (fieldRunW m c) := by
  cases c with
  | zero => exact Sym.NoPub.pure _
  | small => exact keyRunW_noPub _ _
  | long L => exact Sym.NoPub.bind (keyRunW_noPub _ _) fun _ => Sym.NoPub.pure _

theorem fieldRunW_sound (w : Nat → BitVec 64) (m : WVec 4) (x : U256) (hm : wordBytes w m.indices = x.toBytes)
    (c : Cls) (hc : c.ok = true) (hcls : ClsOk x.toBytes c) :
    SlabSound w (fieldRunW m c) (fun ps => ps.flatMap (Seg.eval w) = rlpBytes (beBytes x.toNat) ∧
      (∀ pos, segsOk w pos ps) ∧ segsLen ps = c.len) := by
  have hl : (wordBytes w m.indices).length = 32 := by rw [wordBytes_length]; simp [WVec.indices, m.len_eq]
  have hf := fieldSegs_eval w m.indices x hm c hc hcls
  cases c with
  | zero =>
    refine SlabSound.pure w _ ⟨?_, fun _ => ⟨trivial, trivial⟩, rfl⟩
    rw [← hf]; rfl
  | small =>
    refine (keyRunW_sound w m 31 (by decide)).weaken fun ps ⟨he, hok, hlen⟩ => ⟨?_, hok, by rw [hlen]; rfl⟩
    rw [he, ← hf]
    simp only [fieldSegs, List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil]
    rw [List.take_of_length_le (by simp [hl])]
  | long L =>
    simp only [Cls.ok, Bool.and_eq_true, decide_eq_true_eq] at hc
    unfold fieldRunW
    refine (keyRunW_sound w m (32 - L) (by omega)).step fun ps ⟨he, hok, hlen⟩ =>
      SlabSound.pure w _ ⟨?_, fun pos => ⟨trivial, hok _⟩, ?_⟩
    · rw [List.flatMap_cons, he, ← hf]
      simp only [fieldSegs, List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil]
      rw [List.take_of_length_le (by simp [hl]; omega)]
    · simp only [segsLen, Seg.len, hlen, Cls.len, List.length_singleton]; omega

/-- Shape data: the chain id and the byte shapes of the nonce, priority fee, fee cap, gas limit
and value. -/
structure SigShape where
  cid : Nat
  nonce : Cls
  prio : Cls
  maxFee : Cls
  gas : Cls
  value : Cls
  deriving Repr

def SigShape.ok (S : SigShape) : Bool :=
  S.nonce.ok && S.prio.ok && S.maxFee.ok && S.gas.ok && S.value.ok && decide (S.cid < 2 ^ 64)

/-- The payload list's body length. -/
def SigShape.bodyLen (S : SigShape) : Nat :=
  (rlpBytes (beBytes S.cid)).length + S.nonce.len + S.prio.len + S.maxFee.len + S.gas.len + 21 + S.value.len + 2

/-- The payload's segments. -/
def payloadSegs (S : SigShape) (fN fP fF fG tR fV : List Seg) : List Seg :=
  [.c [0x02], .c (rlpHeader 192 S.bodyLen), .c (rlpBytes (beBytes S.cid))] ++ fN ++ fP ++ fF ++ fG ++
    [.c [0x94]] ++ tR ++ fV ++ [.c [0x80, 0xc0]]

/-- `x` as four constant limbs. -/
def bigLins (x : Nat) : List SlabLin :=
  [.const (BitVec.ofNat 64 x), .const (BitVec.ofNat 64 (x / 2 ^ 64)), .const (BitVec.ofNat 64 (x / 2 ^ 128)),
    .const (BitVec.ofNat 64 (x / 2 ^ 192))]

theorem linsVal_bigLins (w : Nat → BitVec 64) (x : Nat) (hx : x < 2 ^ 256) : linsVal w (bigLins x) = x := by
  simp only [bigLins, linsVal, eval_const, BitVec.toNat_ofNat]
  omega

/-- The mask of bytes 4-7 of a 64-bit word. -/
def hiMask : BitVec 64 := BitVec.allOnes 64 <<< 32

/-- Public words (four limbs each, least significant first): 0 sender, 1 target, 2 value, 3 fee
cap, 4 priority fee, 5 nonce, 6 gas limit, 7 and 8 the key's coordinates, 9 the signing hash, 10
`s`, 11 `r`, 12 the parity `v`. Words 7, 8, 9, 11, 10, 12 are the sidecar's linked integers
`Q_x, Q_y, e, r, s, v` (`TxSigLink.sigVals`): the receiver computes the parity link's MACs from them,
so the circuit spends no row on `r` and `v`. -/
def sigBody (S : SigShape) (pub : WVec 52) : SlabM Unit := do
  let mN ← Sym.wordMsgW (Sym.chunk pub.words 5)
  fieldCheckW mN S.nonce
  let mP ← Sym.wordMsgW (Sym.chunk pub.words 4)
  fieldCheckW mP S.prio
  let mF ← Sym.wordMsgW (Sym.chunk pub.words 3)
  fieldCheckW mF S.maxFee
  let mG ← Sym.wordMsgW (Sym.chunk pub.words 6)
  fieldCheckW mG S.gas
  let mV ← Sym.wordMsgW (Sym.chunk pub.words 2)
  fieldCheckW mV S.value
  let mT ← Sym.wordMsgW (Sym.chunk pub.words 1)
  let fN ← fieldRunW (vec4 mN) S.nonce
  let fP ← fieldRunW (vec4 mP) S.prio
  let fF ← fieldRunW (vec4 mF) S.maxFee
  let fG ← fieldRunW (vec4 mG) S.gas
  let fV ← fieldRunW (vec4 mV) S.value
  let tR ← keyRunW (vec4 mT) 12
  let d ← keccakLayW (segsLen (payloadSegs S fN fP fF fG tR fV)) (segLay 0 (payloadSegs S fN fP fF fG tR fV))
  let mE ← Sym.wordMsgW (Sym.chunk pub.words 9)
  emitRows (List.zipWith SlabAndRow.eqLin (mE.map (·.lin)) (d.words.map (·.lin)))
  let mX ← Sym.wordMsgW (Sym.chunk pub.words 7)
  let mY ← Sym.wordMsgW (Sym.chunk pub.words 8)
  let a ← keccakLayW 64 (segLay 0 [.r (mX.map (·.idx)) 0 32, .r (mY.map (·.idx)) 0 32])
  let mS ← Sym.wordMsgW (Sym.chunk pub.words 0)
  emitRows [SlabAndRow.eqLin (mS.getD 3 default).lin (a.words.getD 3 default).lin,
    SlabAndRow.eqLin (mS.getD 2 default).lin (a.words.getD 2 default).lin,
    ⟨(mS.getD 1 default).lin.xor (a.words.getD 1 default).lin, SlabLin.const hiMask, SlabLin.zero⟩]
  leW (Sym.chunk pub.words 10) (bigLins (secp256k1.curveOrder / 2))

def sigM (S : SigShape) : SlabM (WVec 52) := do
  let pub ← allocPubVec 52
  sigBody S pub
  return pub

/-- The signing-hash and sender circuit of the shape `S`. -/
def sigCircuit (S : SigShape) : SlabCircuit := SlabM.build (sigM S)

theorem sigBody_noPub (S : SigShape) (pub : WVec 52) : Sym.NoPub (sigBody S pub) := by
  unfold sigBody
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => ?_
  refine Sym.NoPub.bind (fieldRunW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (fieldRunW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (fieldRunW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (fieldRunW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (fieldRunW_noPub _ _) fun _ => ?_
  refine Sym.NoPub.bind (keyRunW_noPub _ _) fun _ => ?_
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

/-- **What an accepted `sigCircuit S` says**: the published digest is Keccak-256 of the signing
payload of the published words, the published sender is the low 20 bytes of Keccak-256 of the
published key, and `s` is low. -/
structure SigOk (S : SigShape) (pubIo : List (BitVec 64)) : Prop where
  e : Bytes.keccak (payload1559 S.cid (Sym.pubNat pubIo 5) (Sym.pubNat pubIo 4) (Sym.pubNat pubIo 3)
    (Sym.pubNat pubIo 6) ((Nat.toU256 (Sym.pubNat pubIo 1)).toBytes.drop 12) (Sym.pubNat pubIo 2)) =
      Nat.toU256 (Sym.pubNat pubIo 9)
  key : (Bytes.keccak ((Nat.toU256 (Sym.pubNat pubIo 7)).toBytes ++ (Nat.toU256 (Sym.pubNat pubIo 8)).toBytes)).toBytes.drop 12 =
    (Nat.toU256 (Sym.pubNat pubIo 0)).toBytes.drop 12
  lowS : Sym.pubNat pubIo 10 ≤ secp256k1.curveOrder / 2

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

theorem sigBody_sound (w : Nat → BitVec 64) (S : SigShape) (hS : S.ok = true) (pub : WVec 52) :
    SlabSound w (sigBody S pub) (fun _ => SigOk S (pub.words.map (·.val w))) := by
  simp only [SigShape.ok, Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨hN, hP⟩, hF⟩, hG⟩, hV⟩, hcid⟩ := hS
  have hPl : pub.words.length = 52 := pub.len_eq
  have hc : ∀ i, i < 13 → (Sym.chunk pub.words i).length = 4 := fun i hi => Sym.chunk_length _ _ (by omega)
  have hv : ∀ i, linsVal w (Sym.chunk pub.words i) = Sym.pubNat (pub.words.map (·.val w)) i :=
    Sym.linsVal_chunk w _
  have hu : ∀ i, i < 13 → u256Of ((Sym.chunk pub.words i).map (·.eval w)) =
      Nat.toU256 (Sym.pubNat (pub.words.map (·.val w)) i) := by
    intro i hi; rw [← hv, ← toU256_toNat (u256Of _), ← (holds_u256Of w _ (hc i hi)).2]
  unfold sigBody
  apply (wordMsg_bytes w _ (hc 5 (by decide))).step; intro mN ⟨hmN, hbN⟩
  apply (fieldCheckW_sound w mN hmN _ hN).step; intro _ hkN
  apply (wordMsg_bytes w _ (hc 4 (by decide))).step; intro mP ⟨hmP, hbP⟩
  apply (fieldCheckW_sound w mP hmP _ hP).step; intro _ hkP
  apply (wordMsg_bytes w _ (hc 3 (by decide))).step; intro mF ⟨hmF, hbF⟩
  apply (fieldCheckW_sound w mF hmF _ hF).step; intro _ hkF
  apply (wordMsg_bytes w _ (hc 6 (by decide))).step; intro mG ⟨hmG, hbG⟩
  apply (fieldCheckW_sound w mG hmG _ hG).step; intro _ hkG
  apply (wordMsg_bytes w _ (hc 2 (by decide))).step; intro mV ⟨hmV, hbV⟩
  apply (fieldCheckW_sound w mV hmV _ hV).step; intro _ hkV
  apply (wordMsg_bytes w _ (hc 1 (by decide))).step; intro mT ⟨hmT, hbT⟩
  rw [hu 5 (by decide)] at hbN
  rw [hu 4 (by decide)] at hbP
  rw [hu 3 (by decide)] at hbF
  rw [hu 6 (by decide)] at hbG
  rw [hu 2 (by decide)] at hbV
  rw [hu 1 (by decide)] at hbT
  rw [hbN] at hkN; rw [hbP] at hkP; rw [hbF] at hkF; rw [hbG] at hkG; rw [hbV] at hkV
  apply (fieldRunW_sound w (vec4 mN) _ (by rw [vec4_indices _ hmN]; exact hbN) S.nonce hN hkN).step
  intro fN ⟨heN, hoN, hlN⟩
  apply (fieldRunW_sound w (vec4 mP) _ (by rw [vec4_indices _ hmP]; exact hbP) S.prio hP hkP).step
  intro fP ⟨heP, hoP, hlP⟩
  apply (fieldRunW_sound w (vec4 mF) _ (by rw [vec4_indices _ hmF]; exact hbF) S.maxFee hF hkF).step
  intro fF ⟨heF, hoF, hlF⟩
  apply (fieldRunW_sound w (vec4 mG) _ (by rw [vec4_indices _ hmG]; exact hbG) S.gas hG hkG).step
  intro fG ⟨heG, hoG, hlG⟩
  apply (fieldRunW_sound w (vec4 mV) _ (by rw [vec4_indices _ hmV]; exact hbV) S.value hV hkV).step
  intro fV ⟨heV, hoV, hlV⟩
  apply (keyRunW_sound w (vec4 mT) 12 (by decide)).step; intro tR ⟨heT, hoT, hlT⟩
  rw [vec4_indices _ hmT, hbT] at heT
  have hok : segsOk w 0 (payloadSegs S fN fP fF fG tR fV) := by
    simp only [payloadSegs, segsOk_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨trivial, trivial, trivial, trivial⟩, hoN _⟩, hoP _⟩, hoF _⟩, hoG _⟩, ⟨trivial, trivial⟩⟩,
      hoT _⟩, hoV _⟩, ⟨trivial, trivial⟩⟩
  apply (keccakLayW_bytes w _ hok).step; intro d hd
  apply (wordMsg_bytes w _ (hc 9 (by decide))).step; intro mE ⟨hmE, hbE⟩
  apply (emitRows_sound w _).step; intro _ hEq
  apply (wordMsg_bytes w _ (hc 7 (by decide))).step; intro mX ⟨hmX, hbX⟩
  apply (wordMsg_bytes w _ (hc 8 (by decide))).step; intro mY ⟨hmY, hbY⟩
  have hok2 : segsOk w 0 [.r (mX.map (·.idx)) 0 32, .r (mY.map (·.idx)) 0 32] :=
    ⟨run32_ok w _ (by rw [List.length_map, hmX]) _, run32_ok w _ (by rw [List.length_map, hmY]) _, trivial⟩
  apply (keccakLayW_bytes w _ hok2).step; intro a ha
  apply (wordMsg_bytes w _ (hc 0 (by decide))).step; intro mS ⟨hmS, hbS⟩
  apply (emitRows_sound w _).step; intro _ hSr
  refine (leW_sound w _ _ (by rw [hc 10 (by decide)]; rfl)).weaken fun _ hlow => ⟨?_, ?_, ?_⟩
  · -- the signing hash
    have hlen : ∀ (gs : List Seg) (c : Cls), (∀ pos, segsOk w pos gs) → segsLen gs = c.len →
        (gs.flatMap (Seg.eval w)).length = c.len := fun gs c ho hl => by rw [eval_length w gs 0 (ho 0), hl]
    have hT20 : ((Nat.toU256 (Sym.pubNat (pub.words.map (·.val w)) 1)).toBytes.drop 12).length = 20 := by
      simp [U256.length_toBytes]
    have hpay : (payloadSegs S fN fP fF fG tR fV).flatMap (Seg.eval w) =
        payload1559 S.cid (Sym.pubNat (pub.words.map (·.val w)) 5) (Sym.pubNat (pub.words.map (·.val w)) 4)
          (Sym.pubNat (pub.words.map (·.val w)) 3) (Sym.pubNat (pub.words.map (·.val w)) 6)
          ((Nat.toU256 (Sym.pubNat (pub.words.map (·.val w)) 1)).toBytes.drop 12) (Sym.pubNat (pub.words.map (·.val w)) 2) := by
      have lN := hlen fN _ hoN hlN
      have lP := hlen fP _ hoP hlP
      have lF := hlen fF _ hoF hlF
      have lG := hlen fG _ hoG hlG
      have lV := hlen fV _ hoV hlV
      rw [heN, U256.toNat_toU256_of_lt (Sym.pubNat_lt _ _)] at lN
      rw [heP, U256.toNat_toU256_of_lt (Sym.pubNat_lt _ _)] at lP
      rw [heF, U256.toNat_toU256_of_lt (Sym.pubNat_lt _ _)] at lF
      rw [heG, U256.toNat_toU256_of_lt (Sym.pubNat_lt _ _)] at lG
      rw [heV, U256.toNat_toU256_of_lt (Sym.pubNat_lt _ _)] at lV
      simp only [payloadSegs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil,
        heN, heP, heF, heG, heV, heT, U256.toNat_toU256_of_lt (Sym.pubNat_lt _ _), payload1559, rlpList,
        List.map_cons, List.flatten_cons, List.flatten_nil]
      have h20 : rlpBytes ((Nat.toU256 (Sym.pubNat (pub.words.map (·.val w)) 1)).toBytes.drop 12) =
          [0x94] ++ (Nat.toU256 (Sym.pubNat (pub.words.map (·.val w)) 1)).toBytes.drop 12 := by
        rw [rlpBytes_ge2 (by rw [hT20]; decide), hT20]; rfl
      have h0 : rlpBytes [] = [0x80] := by simp [rlpBytes, rlpHeader]
      have hl0 : rlpHeader 192 ([] : List Raw).flatten.length = [0xc0] := by simp [rlpHeader]
      rw [h20, h0]
      simp only [List.flatten_nil, hl0, List.append_nil, List.cons_append, List.nil_append, List.append_assoc,
        List.cons.injEq, true_and]
      have hr0 : rlpHeader 192 ([] : List UInt8).length = [0xc0] := by simp [rlpHeader]
      rw [hr0]
      congr 2
      simp only [List.length_append, List.length_cons, List.length_nil, lN, lP, lF, lG, lV, hT20, SigShape.bodyLen]
      omega
    have hE : wordBytes w (mE.map (·.idx)) = wordBytes w d.indices := by
      rw [wordBytes_idx, WVec.indices, wordBytes_idx, eqRows_vals w mE d.words (by simp [hmE, d.len_eq]) hEq]
    rw [hbE, hd, hpay, hu 9 (by decide)] at hE
    unfold kec at hE
    rw [← U256.toU256_toBytes (Bytes.keccak _), ← hE, U256.toU256_toBytes]
  · -- the sender
    have hk : wordBytes w a.indices =
        kec ((Nat.toU256 (Sym.pubNat (pub.words.map (·.val w)) 7)).toBytes ++
          (Nat.toU256 (Sym.pubNat (pub.words.map (·.val w)) 8)).toBytes) := by
      rw [ha]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        run32_eval w (mX.map (·.idx)) (by rw [List.length_map, hmX]),
        run32_eval w (mY.map (·.idx)) (by rw [List.length_map, hmY]), hbX, hbY,
        hu 7 (by decide), hu 8 (by decide)]
    have hd12 := drop12_of_rows w mS a.words hmS a.len_eq hSr
    rw [hbS, hu 0 (by decide)] at hd12
    rw [hd12, ← WVec.indices, hk]
    rfl
  · rw [hv, linsVal_bigLins w _ (by decide)] at hlow
    exact hlow

theorem sigM_sound (w : Nat → BitVec 64) (S : SigShape) (hS : S.ok = true) :
    SlabSoundPub w (sigM S) (fun pub => pub.vals w) (fun pub => SigOk S (pub.words.map (·.val w))) := by
  unfold sigM
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w 52) ?_ (fun _ _ => ?_) ?_
  · intro pub s
    exact (Sym.NoPub.bind (sigBody_noPub S pub) fun _ => Sym.NoPub.pure _) s
  · simp only [SlabM.run_bind, SlabM.run_pure]
  · intro pub _
    exact (sigBody_sound w S hS pub).step fun _ h =>
      SlabSound.pure w pub (P := fun r : WVec 52 => SigOk S (r.words.map (·.val w))) h

/-- **What an accepted signature circuit says, on its public words.** -/
theorem sig_proved (S : SigShape) (hS : S.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (sigCircuit S).Sat pubIo w) : SigOk S pubIo := by
  obtain ⟨hpub, h⟩ := SlabM.run_sound (sigM_sound w S hS) hsat
  rw [hpub]; exact h

#assert_std_axioms sig_proved

/-! ## From the circuit to `recoverSender` -/

/-- **The published digest is the transaction's signing hash.** -/
theorem sig_hash {S : SigShape} {pubIo : List (BitVec 64)} (h : SigOk S pubIo)
    {tx : Jaune.Transaction} {cid : UInt64} {prio maxFee : Nat} {t : Address}
    (htype : tx.type = .eip1559 cid prio maxFee (some t) []) (hcid : cid.toNat = S.cid) (hdata : tx.data = [])
    (ht : Sym.pubNat pubIo 1 = t.toNat) (hval : Sym.pubNat pubIo 2 = tx.value)
    (hF : Sym.pubNat pubIo 3 = maxFee) (hP : Sym.pubNat pubIo 4 = prio)
    (hN : Sym.pubNat pubIo 5 = tx.nonce.toNat) (hG : Sym.pubNat pubIo 6 = tx.gasLimit) :
    tx.signingHash = some (Nat.toU256 (Sym.pubNat pubIo 9)) := by
  rw [signingHash_1559 htype hdata, ← h.e, hcid, hN, hP, hF, hG, hval,
    addr_word_bytes t _ (by rw [U256.toNat_toU256_of_lt (Sym.pubNat_lt _ _), ht])]

/-- **The published key's address is the published sender.** -/
theorem sig_key {S : SigShape} {pubIo : List (BitVec 64)} (h : SigOk S pubIo) {snd : Address}
    (hs : Sym.pubNat pubIo 0 = snd.toNat) :
    keyAddress (Sym.pubNat pubIo 7, Sym.pubNat pubIo 8) = some snd := by
  unfold keyAddress
  rw [h.key, addr_word_bytes snd _ (by rw [U256.toNat_toU256_of_lt (Sym.pubNat_lt _ _), hs]), toAddress_toBytes]

#assert_std_axioms sig_hash sig_key

open Dsig.Sidecar.Secp256k1 Dsig.Sidecar.Weierstrass Dsig.Sidecar in
/-- **The sender of a transaction, from the signature circuit and the sidecar circuit.** If
`sigCircuit S` is satisfied with public words `pubIo` and the sidecar's per-signature secp256k1
circuit holds on `input`, whose linked words are the key and digest words 7, 8 and 9 and whose
public bits are the transaction's `r`, `s` and parity, then for every EIP-1559 transaction with no
call data and no access list whose fields are the published words: `recoverSender` gives the
published sender.

Who discharges the hypotheses: `hG` the sidecar lane's group-law step; `hA` the curve agreement
(`TxSig.RecoverAgrees`); `hsat` and `hc` the two proofs' verification; `he`, `hqx`, `hqy` the link
between the two proofs' words; `hr`, `hss`, `hv`, `hsw` and the word equations the block
statement's decoding of the transaction. -/
theorem recoverSender_signed (hG : Dsig.Curves.Secp256k1.GroupLaw) (hA : RecoverAgrees)
    (S : SigShape) (hS : S.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (sigCircuit S).Sat pubIo w)
    {input : Nat → Dsig.Curves.Secp256k1.K} (hc : circuit.Holds input)
    (he : bitsVal input eSlots = Sym.pubNat pubIo 9) (hqx : bitsVal input qxSlots = Sym.pubNat pubIo 7)
    (hqy : bitsVal input qySlots = Sym.pubNat pubIo 8)
    {chainId : UInt64} {tx : Jaune.Transaction} {cid : UInt64} {prio maxFee : Nat} {t snd : Address}
    (htype : tx.type = .eip1559 cid prio maxFee (some t) []) (hcid : cid.toNat = S.cid) (hdata : tx.data = [])
    (hs : Sym.pubNat pubIo 0 = snd.toNat) (ht : Sym.pubNat pubIo 1 = t.toNat) (hval : Sym.pubNat pubIo 2 = tx.value)
    (hF : Sym.pubNat pubIo 3 = maxFee) (hP : Sym.pubNat pubIo 4 = prio)
    (hN : Sym.pubNat pubIo 5 = tx.nonce.toNat) (hgl : Sym.pubNat pubIo 6 = tx.gasLimit)
    (hr : bitsVal input rSlots = tx.r.toU256.toNat) (hss : bitsVal input sSlots = tx.s.toU256.toNat)
    (hv : (input vSlot).val = tx.v) (hsw : Sym.pubNat pubIo 10 = tx.s.toU256.toNat) :
    recoverSender chainId tx = .ok snd := by
  have ok := sig_proved S hS hsat
  refine recoverSender_sidecar hG hA hc (fun gp to h => by rw [htype] at h; cases h)
    (sig_hash ok htype hcid hdata ht hval hF hP hN hgl)
    (by rw [he, U256.toNat_toU256_of_lt (Sym.pubNat_lt _ _)]) hr hss hv (by rw [← hsw]; exact ok.lowS) ?_
  rw [hqx, hqy]; exact sig_key ok hs

#assert_std_axioms recoverSender_signed

open Dsig.Sidecar.Secp256k1 Dsig.Sidecar.Weierstrass Dsig.Sidecar in
/-- **A signed plain transfer between two state roots, as Jaune runs it.** `TxPlainCircuit.plain_root`
with its signature hypothesis `hrec` replaced by the signature circuit and the sidecar circuit:
for every block on a fork without state gas, every `State` held by a trie with the published root
before and every EIP-1559 transfer with no call data whose fields are the published words of
both circuits and whose `r`, `s` and parity are the sidecar's public bits: Keccak-256 has a
collision, or `Transaction.run` succeeds with the published gas and every trie holding the state
after it has the published root after.

Who discharges the hypotheses: as `plain_root` (the shape, the proof's verification, the block's
running gas, the decoding of the transaction and header, the state at the root before) and as
`recoverSender_signed` (the group-law step, the curve agreement, the two other proofs' verification
and the links between their words). -/
theorem plain_root_signed (P : PlainShape) (hP : P.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (plainTxCircuit P).Sat pubIo w)
    (hG : Dsig.Curves.Secp256k1.GroupLaw) (hA : RecoverAgrees)
    (S : SigShape) (hS : S.ok = true) {sigIo : List (BitVec 64)} {w' : Nat → BitVec 64}
    (hsig : (sigCircuit S).Sat sigIo w')
    {input : Nat → Dsig.Curves.Secp256k1.K} (hc : circuit.Holds input)
    (he : bitsVal input eSlots = Sym.pubNat sigIo 9) (hqx : bitsVal input qxSlots = Sym.pubNat sigIo 7)
    (hqy : bitsVal input qySlots = Sym.pubNat sigIo 8)
    {block : BlockContext} {state : State} {bout : BlockOutput} {tx : Jaune.Transaction} {index : Nat}
    {snd t : Address} {prio maxFee : Nat}
    (hfork : block.fork ≠ .amsterdam)
    (htype : tx.type = .eip1559 block.chainId prio maxFee (some t) [])
    (hcid : block.chainId.toNat = S.cid) (hdata : tx.data = [])
    (hblock : tx.gasLimit ≤ block.gasLimit - bout.blockGasUsed)
    (hs : Sym.pubNat pubIo 2 = snd.toNat) (ht : Sym.pubNat pubIo 3 = t.toNat)
    (hcb : Sym.pubNat pubIo 4 = block.coinbase.toNat) (hval : Sym.pubNat pubIo 5 = tx.value)
    (hF : Sym.pubNat pubIo 6 = maxFee) (hPr : Sym.pubNat pubIo 7 = prio)
    (hB : Sym.pubNat pubIo 8 = block.baseFeePerGas) (hN : Sym.pubNat pubIo 9 = tx.nonce.toNat)
    (hGl : Sym.pubNat pubIo 10 = tx.gasLimit)
    (hs' : Sym.pubNat sigIo 0 = snd.toNat) (ht' : Sym.pubNat sigIo 1 = t.toNat)
    (hval' : Sym.pubNat sigIo 2 = tx.value) (hF' : Sym.pubNat sigIo 3 = maxFee) (hP' : Sym.pubNat sigIo 4 = prio)
    (hN' : Sym.pubNat sigIo 5 = tx.nonce.toNat) (hGl' : Sym.pubNat sigIo 6 = tx.gasLimit)
    (hr : bitsVal input rSlots = tx.r.toU256.toNat) (hss : bitsVal input sSlots = tx.s.toU256.toNat)
    (hv : (input vSlot).val = tx.v) (hsw : Sym.pubNat sigIo 10 = tx.s.toU256.toNat)
    (T : Node) (hT : Holds T state) (hroot : rootOf T = pubBytes pubIo 0) :
    Collision ∨ ∃ r out', Transaction.run block state bout tx index = .ok (r, out') ∧
      r.gasSettlement.gasUsed = Sym.pubNat pubIo 11 ∧
      r.receipt = makeReceipt tx none (bout.cumulativeGasUsed + Sym.pubNat pubIo 11) [] ∧
      out'.blockGasUsed = bout.blockGasUsed + Sym.pubNat pubIo 11 ∧
      out'.cumulativeGasUsed = bout.cumulativeGasUsed + Sym.pubNat pubIo 11 ∧
      ∃ U, Holds U r.state ∧ rootOf U = pubBytes pubIo 1 :=
  plain_root P hP hsat hfork htype hdata
    (recoverSender_signed hG hA S hS hsig hc he hqx hqy htype hcid hdata hs' ht' hval' hF' hP' hN' hGl' hr hss hv hsw)
    hblock hs ht hcb hval hF hPr hB hN hGl T hT hroot

#assert_std_axioms plain_root_signed

/-! ## Transaction 24 of block 26651203

Its signing hash is Keccak-256 of `payload1559` of its fields, and the signature shape of its
fields is one the circuit takes (`TxSig.sigChecks` checks the recovery on it). -/

/-- The signature shape of a transaction's fields. -/
def shapeOf (cid nonce prio maxFee gas value : Nat) : SigShape :=
  ⟨cid, Cls.of nonce, Cls.of prio, Cls.of maxFee, Cls.of gas, Cls.of value⟩

#guard match Bytes.toExceptTransaction tx24raw with
  | .ok tx =>
    match tx.type with
    | .eip1559 cid prio maxFee (some t) [] =>
      tx.data.isEmpty &&
        tx.signingHash == some (Bytes.keccak (payload1559 cid.toNat tx.nonce.toNat prio maxFee tx.gasLimit t.toBytes tx.value)) &&
        (shapeOf cid.toNat tx.nonce.toNat prio maxFee tx.gasLimit tx.value).ok
    | _ => false
  | .error _ => false

end Dreggference.Evm.TxSigCircuit

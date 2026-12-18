-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TxSigCircuit
import Dsig.Sidecar.ParityLinkSound

/-!
# A block's senders from one linked sidecar batch

The `sidecar` prover proves `n` secp256k1 recoveries in one batch (`Dsig.Sidecar.Secp256k1`,
`stack n circuit`) and ties every copy's public bits to the binary side by the parity link
(`Dsig.Sidecar.ParityLink`, `ParityLinkSound`): copy `i`'s linked string is `Q_x ‖ Q_y ‖ e ‖ r ‖ s`
(256 bits each, least significant first) and the parity `v`, at link positions `2^11 i + 1 + t`.
On the binary side these are the public words of transaction `i`'s signature circuit
(`TxSigCircuit.sigCircuit`): words 7, 8, 9, 11, 10 and 12 (`sigVals`).

## Who computes the MAC

The linked integers are public data of the block (keys, signing hashes, signatures), and the MAC
is a public function of them under the link challenge. So the receiver computes it: from the
signature circuits' public words, `sigMac` (the bits `linkBit (sigVals ∘ io) n` laid out as
`GF(2^128)` blocks, `macL` of repetition `r`'s challenge), and checks that word 12 is a bit. The
circuit spends no row on the link; the sidecar verifier compares the parities of its revealed
sums with these MACs (`parity_link::check_sums`). The Rust receiver computes the same string with
`dsig_sidecar::parity_link::{challenges, macs}` and `ParityShape::blocks` over
`dsig_sidecar::secp256k1::public_bits` of the words.

## What is proved

* `sender_of_recovery`: one accepted signature circuit whose words are a transaction's fields,
  and Dsig's `ecrecover` of its linked integers giving its key: `recoverSender` gives the
  published sender, the key's address.
* `senders_linked`: an accepted linked batch of `n` copies `Linked` to the `n` circuits' words:
  for every `i < n`, `ecrecover` and `ecdsaVerify` of transaction `i`'s words hold (the sidecar's
  `linked_ecrecover`), the key's address is the published sender, and `recoverSender` gives it.
* `senders_of_opening`: the same from what the sidecar verifier checks (the opening, the revealed
  sums against `sigMac`), unless a challenge lies in one of the counted sets of
  `ParityLinkSound.secp256k1_link_sound_gf128`.

`DsigReal.EvmSigners` states all three without `hG` and `hA`.
-/

namespace Dreggference.Evm.TxSigLink
open Jaune
open Dreggference.Evm.TxSig Dreggference.Evm.TxSigCircuit
open Dsig.Sidecar Dsig.Sidecar.Secp256k1
set_option autoImplicit false

/-- **The integers a signature circuit's public words give the parity link**: `Q_x, Q_y, e, r, s,
v` are words 7, 8, 9, 11, 10 and 12. -/
def sigVals (io : List (BitVec 64)) : LinkVals where
  qx := Sym.pubNat io 7
  qy := Sym.pubNat io 8
  e := Sym.pubNat io 9
  r := Sym.pubNat io 11
  s := Sym.pubNat io 10
  v := Sym.pubNat io 12

/-- **The signature circuit's words are the transaction's fields**: an EIP-1559 call with no call
data and no access list, its target, value, fee cap, priority fee, nonce, gas limit, signature
and parity, and the sender. Discharged by the block statement's decoding of the transaction. -/
structure Decoded (S : SigShape) (io : List (BitVec 64)) (tx : Jaune.Transaction) (snd : Address) : Prop where
  type : ∃ (cid : UInt64) (prio maxFee : Nat) (t : Address), tx.type = .eip1559 cid prio maxFee (some t) [] ∧
    cid.toNat = S.cid ∧ Sym.pubNat io 1 = t.toNat ∧ Sym.pubNat io 3 = maxFee ∧ Sym.pubNat io 4 = prio
  data : tx.data = []
  sender : Sym.pubNat io 0 = snd.toNat
  value : Sym.pubNat io 2 = tx.value
  nonce : Sym.pubNat io 5 = tx.nonce.toNat
  gas : Sym.pubNat io 6 = tx.gasLimit
  r : Sym.pubNat io 11 = tx.r.toU256.toNat
  s : Sym.pubNat io 10 = tx.s.toU256.toNat
  v : Sym.pubNat io 12 = tx.v

/-- **One signature circuit and its recovery.** If `sigCircuit S` is satisfied with public words
`io` that are `tx`'s fields and Dsig's `ecrecover` of the words' linked integers gives the
published key, `recoverSender` gives the published sender, the key's address.

Who discharges the hypotheses: `hA` the curve agreement (`DsigReal.Secp256k1Recover.recoverAgrees`);
`hsat` the binary proof's verification; `hd` the decoding of the transaction; `hrec` the sidecar's
batch through the parity link (`senders_linked`). -/
theorem sender_of_recovery (hA : RecoverAgrees) (S : SigShape) (hS : S.ok = true)
    {io : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (sigCircuit S).Sat io w)
    {chainId : UInt64} {tx : Jaune.Transaction} {snd : Address} (hd : Decoded S io tx snd)
    (hrec : Dsig.Curves.Secp256k1.ecrecover (sigVals io).e (sigVals io).r (sigVals io).s (sigVals io).v =
      some ((sigVals io).qx, (sigVals io).qy)) :
    recoverSender chainId tx = .ok snd ∧ keyAddress ((sigVals io).qx, (sigVals io).qy) = some snd := by
  have ok := sig_proved S hS hsat
  obtain ⟨cid, prio, maxFee, t, htype, hcid, ht, hF, hP⟩ := hd.type
  have hh := sig_hash ok htype hcid hd.data ht hd.value hF hP hd.nonce hd.gas
  have hk : keyAddress ((sigVals io).qx, (sigVals io).qy) = some snd := sig_key ok hd.sender
  simp only [sigVals] at hrec
  rw [hd.r, hd.s, hd.v] at hrec
  obtain ⟨hr1, hrn, hs1, hsn, hv2⟩ := ecrecover_ranges hrec
  have hsig : Dsig.Curves.Secp256k1.ecrecover (Nat.toU256 (Sym.pubNat io 9)).toNat tx.r.toU256.toNat
      tx.s.toU256.toNat tx.v = some (Sym.pubNat io 7, Sym.pubNat io 8) := by
    rw [U256.toNat_toU256_of_lt (Sym.pubNat_lt _ _)]; exact hrec
  exact ⟨recoverSender_typed hA (fun gp to h => by rw [htype] at h; cases h) hh (by omega)
    (by rw [order_eq]; exact hrn) (by omega) (hd.s ▸ ok.lowS) hv2 hsig hk, hk⟩

#assert_std_axioms sender_of_recovery

/-- **A block's senders from one linked sidecar batch.** If the sidecar's batch of `n` copies holds
with every copy's slot `0` one, the copies are `Linked` to the public words of `n` accepted
signature circuits, each circuit's parity word is a bit, and each circuit's words are transaction
`i`'s fields, then for every `i < n`: Dsig's `ecrecover` and `ecdsaVerify` of the words' integers
hold, the key's address is the published sender, and `recoverSender` gives it.

Who discharges the hypotheses: `hG` the group-law step (`DsigReal.Secp256k1Group.groupLaw`); `hA`
the curve agreement (`DsigReal.Secp256k1Recover.recoverAgrees`); `h` and `hones` the sidecar
proof's verification (`secp256k1Sidecar_batch_sound`); `hL` the parity link, from the sidecar
verifier's checks against the MACs the receiver computes (`senders_of_opening`); `hsat` the binary
proofs' verification; `hv` the receiver's check of word 12; `hd` the decoding of the block's
transactions. -/
theorem senders_linked (hG : Dsig.Curves.Secp256k1.GroupLaw) (hA : RecoverAgrees) (n : Nat) (hn : 0 < n)
    {input : Nat → Dsig.Curves.Secp256k1.K} (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1)
    {S : Nat → SigShape} (hS : ∀ i, i < n → (S i).ok = true)
    {io : Nat → List (BitVec 64)} {w : Nat → Nat → BitVec 64}
    (hsat : ∀ i, i < n → (sigCircuit (S i)).Sat (io i) (w i))
    (hv : ∀ i, i < n → Sym.pubNat (io i) 12 < 2)
    (hL : Linked n input (fun i => sigVals (io i)))
    {chainId : UInt64} {txs : Nat → Jaune.Transaction} {snd : Nat → Address}
    (hd : ∀ i, i < n → Decoded (S i) (io i) (txs i) (snd i)) :
    ∀ i, i < n →
      Dsig.Curves.Secp256k1.ecrecover (sigVals (io i)).e (sigVals (io i)).r (sigVals (io i)).s (sigVals (io i)).v =
          some ((sigVals (io i)).qx, (sigVals (io i)).qy) ∧
        Dsig.Curves.Secp256k1.ecdsaVerify ((sigVals (io i)).qx, (sigVals (io i)).qy) (sigVals (io i)).e
          (sigVals (io i)).r (sigVals (io i)).s = true ∧
        keyAddress ((sigVals (io i)).qx, (sigVals (io i)).qy) = some (snd i) ∧
        recoverSender chainId (txs i) = .ok (snd i) := by
  intro i hi
  have hb : ∀ j, j < n → (sigVals (io j)).qx < 2 ^ 256 ∧ (sigVals (io j)).qy < 2 ^ 256 ∧
      (sigVals (io j)).e < 2 ^ 256 ∧ (sigVals (io j)).r < 2 ^ 256 ∧ (sigVals (io j)).s < 2 ^ 256 ∧
      (sigVals (io j)).v < 2 := fun j hj =>
    ⟨Sym.pubNat_lt _ _, Sym.pubNat_lt _ _, Sym.pubNat_lt _ _, Sym.pubNat_lt _ _, Sym.pubNat_lt _ _, hv j hj⟩
  obtain ⟨hrec, hver⟩ := linked_ecrecover hG n hn h hones hL hb i hi
  obtain ⟨hsnd, hk⟩ := sender_of_recovery (chainId := chainId) hA (S i) (hS i hi) (hsat i hi) (hd i hi) hrec
  exact ⟨hrec, hver, hk, hsnd⟩

#assert_std_axioms senders_linked

section opening

open Dsig.Sidecar.ParityLink (bound prodN macL)
open Dsig.Sidecar.ParityLinkSound
open Dsig.Sidecar.Succinct (lsum)
open Dsig.BinField (GF2_128)

attribute [local instance] secpField

/-- **The MAC the receiver computes** for repetition `r`: `macL` of the repetition's challenge over
the `GF(2^128)` blocks of the linked string of the `n` signature circuits' public words. -/
def sigMac (n : Nat) (io : Nat → List (BitVec 64)) (A : List (List GF2_128)) (r : Nat) : GF2_128 :=
  macL (A.getD r []) (gf128BitRep.blocks (linkBit (fun i => sigVals (io i)) n)) 0

/-- **A block's senders from what the sidecar verifier checks.** The sidecar's linked batch of `n`
copies (`n ≤ 2^lc`, `lc ≤ 13`) holds with every copy's slot `0` one, `V_D` holds the copies' slots,
the revealed sums `S` are within `bound (lc + 4)` and their parities are the bits of the MACs the
receiver computes from the `n` signature circuits' words (`sigMac`), and the opening proves the
batched claim. Then every transaction's sender is as in `senders_linked`, or the MAC challenge `A`,
the claim's `γ` or the batching `γ'` lies in the counted sets of
`ParityLinkSound.secp256k1_link_sound_gf128` (at most `((k+1) 2^(128 k))^R` of `2^(128 (k+1) R)`,
`|K|^(128 R - 1)` of `|K|^(128 R)`, one of `|K|`), each fixed before its challenge is drawn.

Who discharges the hypotheses: `hG`, `hA` as in `senders_linked`; the shape, `h`, `hones`, `hV`,
`hS'`, `hopen` as in `secp256k1_link_sound_gf128` (the sidecar verifier's checks); `hμ` the
sidecar verifier's comparison of the sums' parities with the receiver's `sigMac`; `hsat`, `hv`,
`hd` as in `senders_linked`. -/
theorem senders_of_opening (hG : Dsig.Curves.Secp256k1.GroupLaw) (hA : RecoverAgrees)
    (univK : List Dsig.Curves.Secp256k1.K) (hndK : univK.Nodup)
    (lc L n Rn : Nat) (hlc : lc ≤ 13) (hfit : inSize * n < 2 ^ L) (hn0 : 0 < n) (hn : n ≤ 2 ^ lc)
    (A : List (List GF2_128)) (hAc : A ∈ prodN (prodN GF2_128.elems (lc + 4 + 1)) Rn)
    (γ : List Dsig.Curves.Secp256k1.K) (hγ : γ ∈ prodN univK (128 * Rn))
    (γ' : Dsig.Curves.Secp256k1.K) (hγ' : γ' ∈ univK)
    {input : Nat → Dsig.Curves.Secp256k1.K} (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1)
    (V : Nat → Dsig.Curves.Secp256k1.K) (hV : SecpPlaced lc L n V input)
    {S : Nat → SigShape} (hS : ∀ i, i < n → (S i).ok = true)
    {io : Nat → List (BitVec 64)} {w : Nat → Nat → BitVec 64}
    (hsat : ∀ i, i < n → (sigCircuit (S i)).Sat (io i) (w i))
    (hv : ∀ i, i < n → Sym.pubNat (io i) 12 < 2)
    (Sums : Nat → Nat → Nat) (hS' : ∀ r c, r < Rn → c < 128 → Sums r c ≤ bound (lc + 4))
    (hμ : ∀ r c, r < Rn → c < 128 → Sums r c % 2 = (gf128Bit (sigMac n io A r) c).toNat)
    (wG : Nat → Dsig.Curves.Secp256k1.K) (cG : Dsig.Curves.Secp256k1.K)
    (hopen : lsum (List.range (2 ^ L)) (fun i =>
        (wG i + γ' * linkWeights gf128BitRep A γ inSize 11 lc L n 1 1282 Rn i) * V i) =
      cG + γ' * linkValue γ Sums Rn)
    {chainId : UInt64} {txs : Nat → Jaune.Transaction} {snd : Nat → Address}
    (hd : ∀ i, i < n → Decoded (S i) (io i) (txs i) (snd i)) :
    (∀ i, i < n →
      Dsig.Curves.Secp256k1.ecrecover (sigVals (io i)).e (sigVals (io i)).r (sigVals (io i)).s (sigVals (io i)).v =
          some ((sigVals (io i)).qx, (sigVals (io i)).qy) ∧
        Dsig.Curves.Secp256k1.ecdsaVerify ((sigVals (io i)).qx, (sigVals (io i)).qy) (sigVals (io i)).e
          (sigVals (io i)).r (sigVals (io i)).s = true ∧
        keyAddress ((sigVals (io i)).qx, (sigVals (io i)).qy) = some (snd i) ∧
        recoverSender chainId (txs i) = .ok (snd i)) ∨
      (A ∈ macAgree GF2_128.elems (lc + 4) Rn (gf128BitRep.blocks (slotBit n input))
          (gf128BitRep.blocks (linkBit (fun i => sigVals (io i)) n)) ∧
        (macAgree GF2_128.elems (lc + 4) Rn (gf128BitRep.blocks (slotBit n input))
          (gf128BitRep.blocks (linkBit (fun i => sigVals (io i)) n))).length ≤
            ((lc + 4 + 1) * 2 ^ (128 * (lc + 4))) ^ Rn) ∨
      (γ ∈ linAgree univK (128 * Rn) (primeSumM gf128BitRep A (slotBit n input))
          (fun m => Sums (m / 128) (m % 128)) ∧
        (linAgree univK (128 * Rn) (primeSumM gf128BitRep A (slotBit n input))
          (fun m => Sums (m / 128) (m % 128))).length ≤ univK.length ^ (128 * Rn - 1)) ∨
      (γ' ∈ univK.filter (fun g => decide (
          (lsum (List.range (2 ^ L)) (fun i => wG i * V i) - cG) +
            g * (lsum (List.range (2 ^ L)) (fun i => linkWeights gf128BitRep A γ inSize 11 lc L n 1 1282 Rn i * V i) -
              linkValue γ Sums Rn) = 0)) ∧
        (univK.filter fun g => decide (
          (lsum (List.range (2 ^ L)) (fun i => wG i * V i) - cG) +
            g * (lsum (List.range (2 ^ L)) (fun i => linkWeights gf128BitRep A γ inSize 11 lc L n 1 1282 Rn i * V i) -
              linkValue γ Sums Rn) = 0)).length ≤ 1) := by
  rcases secp256k1_link_sound_gf128 univK hndK lc L n Rn hlc hfit hn0 hn A hAc γ hγ γ' hγ' h hones V hV
      (fun i => sigVals (io i)) Sums hS' hμ wG cG hopen with hL | hrest
  · exact .inl (senders_linked hG hA n hn0 h hones hS hsat hv hL hd)
  · exact .inr hrest

#assert_std_axioms senders_of_opening

end opening

end Dreggference.Evm.TxSigLink

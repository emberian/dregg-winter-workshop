import DsigReal.Secp256k1Recover
import DsigReal.Secp256k1Group
import Dreggference.Evm.TxSigLink

/-!
# `DsigReal.EvmSigners` — a transaction's sender from the sidecar, with no curve hypothesis

Dreggference (Mathlib-free) takes two facts about secp256k1 as hypotheses: the group-law step
`Dsig.Curves.Secp256k1.GroupLaw` (`hG`) and `Dreggference.Evm.TxSig.RecoverAgrees` (`hA`), the
equation between Jaune's and Dsig's key recovery. Both are proved here with Mathlib's group law:
`Secp256k1Group.groupLaw` and `recoverAgrees'` (`Secp256k1Recover.recoverAgrees` as the
proposition). This module states Dreggference's signature theorems without them:

* `recoverSender_sidecar'`: one accepted per-signature sidecar circuit whose public bits are a
  typed transaction's digest, `r`, `s` and parity gives `recoverSender = .ok` of its key's address.
* `senders_linked'`: a linked sidecar batch of `n` copies and `n` accepted signature circuits whose
  words are `n` transactions' (of any kind: the circuit's shape is the signing payload's length):
  every transaction's sender is its published sender.
* `senders_of_opening'`: the same from the sidecar verifier's checks against the MACs the receiver
  computes from the signature circuits' words, or a challenge in the parity link's counted sets.

What remains in each is the proofs' verification, the decoding of the transactions and the
receiver's computations on published words, as their docstrings in `Dreggference.Evm.TxSig` and
`TxSigLink` say.
-/

namespace DsigReal.EvmSigners

open Jaune
open Dreggference.Evm Dreggference.Evm.TxSig Dreggference.Evm.TxSigCircuit Dreggference.Evm.TxSigLink
open Dsig.Sidecar Dsig.Sidecar.Secp256k1

set_option autoImplicit false

/-- **`RecoverAgrees` holds**: `Secp256k1Recover.recoverAgrees` is the proposition with
`keyAddress` unfolded. -/
theorem recoverAgrees' : RecoverAgrees := fun h r s v Q hr0 hrn hs0 hsn hQ =>
  Secp256k1Recover.recoverAgrees h r s v Q hr0 hrn hs0 hsn hQ

/-- **The sender from an accepted sidecar circuit**, `TxSig.recoverSender_sidecar` with the group
law and the curve agreement proved. Who discharges the hypotheses: `hc` the sidecar proof's
verification; `he`, `hr`, `hs`, `hv` the links of its public bits to the transaction's signing
hash, signature and parity; `hslow` a comparison on the transaction's words; `haddr` the sender
circuit. -/
theorem recoverSender_sidecar' {input : Nat → Dsig.Curves.Secp256k1.K} (hc : circuit.Holds input)
    {chainId : UInt64} {tx : Jaune.Transaction} {h : U256} {snd : Address}
    (htype : ∀ gp t, tx.type ≠ .legacy gp t)
    (hh : tx.signingHash = some h)
    (he : bitsVal input Weierstrass.eSlots = h.toNat) (hr : bitsVal input rSlots = tx.r.toU256.toNat)
    (hs : bitsVal input sSlots = tx.s.toU256.toNat) (hv : (input vSlot).val = tx.v)
    (hslow : tx.s.toU256.toNat ≤ secp256k1.curveOrder / 2)
    (haddr : keyAddress (bitsVal input Weierstrass.qxSlots, bitsVal input Weierstrass.qySlots) = some snd) :
    recoverSender chainId tx = .ok snd :=
  recoverSender_sidecar Secp256k1Group.groupLaw recoverAgrees' hc htype hh he hr hs hv hslow haddr

/-- **A block's senders from one linked sidecar batch**, `TxSigLink.senders_linked` with the group
law and the curve agreement proved. Who discharges the hypotheses: `h`, `hones` the sidecar proof's
verification; `hL` the parity link (`senders_of_opening'`); `hsat` the binary proofs'
verification; `hv` the receiver's check that word 6 is a bit; `hd` the decoding of the block's
transactions (any kind: `TxSigCircuit.Decoded`). -/
theorem senders_linked' (n : Nat) (hn : 0 < n)
    {input : Nat → Dsig.Curves.Secp256k1.K} (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1)
    {len : Nat → Nat} {io : Nat → List (BitVec 64)} {w : Nat → Nat → BitVec 64}
    (hsat : ∀ i, i < n → (sigCircuit (len i)).Sat (io i) (w i))
    (hv : ∀ i, i < n → Sym.pubNat (io i) 6 < 2)
    (hL : Linked n input (fun i => sigVals (io i)))
    {chainId : UInt64} {txs : Nat → Jaune.Transaction} {snd : Nat → Address}
    (hd : ∀ i, i < n → Decoded (len i) (io i) chainId (txs i) (snd i)) :
    ∀ i, i < n →
      Dsig.Curves.Secp256k1.ecrecover (sigVals (io i)).e (sigVals (io i)).r (sigVals (io i)).s (sigVals (io i)).v =
          some ((sigVals (io i)).qx, (sigVals (io i)).qy) ∧
        Dsig.Curves.Secp256k1.ecdsaVerify ((sigVals (io i)).qx, (sigVals (io i)).qy) (sigVals (io i)).e
          (sigVals (io i)).r (sigVals (io i)).s = true ∧
        keyAddress ((sigVals (io i)).qx, (sigVals (io i)).qy) = some (snd i) ∧
        recoverSender chainId (txs i) = .ok (snd i) :=
  senders_linked Secp256k1Group.groupLaw recoverAgrees' n hn h hones hsat hv hL hd

section opening

open Dsig.Sidecar.ParityLink (bound prodN)
open Dsig.Sidecar.ParityLinkSound
open Dsig.Sidecar.Succinct (lsum)
open Dsig.BinField (GF2_128)

attribute [local instance] secpField

/-- **A block's senders from what the sidecar verifier checks**, `TxSigLink.senders_of_opening`
with the group law and the curve agreement proved: every transaction's sender is its published
sender, or the parity link's MAC challenge `A`, the claim's `γ` or the batching `γ'` lies in a set
counted before it is drawn. Who discharges the hypotheses: the sidecar verifier (the shape, `h`,
`hones`, `hV`, `hS'`, `hopen`, and `hμ` against the receiver's `sigMac`); the binary proofs' verifier
(`hsat`); the receiver (`hv`, `sigMac`); the decoding of the block's transactions (`hd`). -/
theorem senders_of_opening' (univK : List Dsig.Curves.Secp256k1.K) (hndK : univK.Nodup)
    (lc L n Rn : Nat) (hlc : lc ≤ 13) (hfit : inSize * n < 2 ^ L) (hn0 : 0 < n) (hn : n ≤ 2 ^ lc)
    (A : List (List GF2_128)) (hAc : A ∈ prodN (prodN GF2_128.elems (lc + 4 + 1)) Rn)
    (γ : List Dsig.Curves.Secp256k1.K) (hγ : γ ∈ prodN univK (128 * Rn))
    (γ' : Dsig.Curves.Secp256k1.K) (hγ' : γ' ∈ univK)
    {input : Nat → Dsig.Curves.Secp256k1.K} (h : (stack n circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < n → input (stackIdx (circuit.lgStride 0) i 0) = 1)
    (V : Nat → Dsig.Curves.Secp256k1.K) (hV : SecpPlaced lc L n V input)
    {len : Nat → Nat} {io : Nat → List (BitVec 64)} {w : Nat → Nat → BitVec 64}
    (hsat : ∀ i, i < n → (sigCircuit (len i)).Sat (io i) (w i))
    (hv : ∀ i, i < n → Sym.pubNat (io i) 6 < 2)
    (Sums : Nat → Nat → Nat) (hS' : ∀ r c, r < Rn → c < 128 → Sums r c ≤ bound (lc + 4))
    (hμ : ∀ r c, r < Rn → c < 128 → Sums r c % 2 = (gf128Bit (sigMac n io A r) c).toNat)
    (wG : Nat → Dsig.Curves.Secp256k1.K) (cG : Dsig.Curves.Secp256k1.K)
    (hopen : lsum (List.range (2 ^ L)) (fun i =>
        (wG i + γ' * linkWeights gf128BitRep A γ inSize 11 lc L n 1 1282 Rn i) * V i) =
      cG + γ' * linkValue γ Sums Rn)
    {chainId : UInt64} {txs : Nat → Jaune.Transaction} {snd : Nat → Address}
    (hd : ∀ i, i < n → Decoded (len i) (io i) chainId (txs i) (snd i)) :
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
              linkValue γ Sums Rn) = 0)).length ≤ 1) :=
  senders_of_opening Secp256k1Group.groupLaw recoverAgrees' univK hndK lc L n Rn hlc hfit hn0 hn A hAc γ hγ γ' hγ'
    h hones V hV hsat hv Sums hS' hμ wG cG hopen hd

end opening

end DsigReal.EvmSigners

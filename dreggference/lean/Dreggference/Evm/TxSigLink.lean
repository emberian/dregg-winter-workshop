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
(`TxSigCircuit.sigCircuit`), words 1 to 6 in that order (`sigVals`). The circuit is the same for
every kind of transaction (its shape is the signing payload's length), so one batch covers a
whole block's senders.

## Who computes the MAC

The linked integers are public data of the block (keys, signing hashes, signatures), and the MAC
is a public function of them under the link challenge. So the receiver computes it: from the
signature circuits' public words, `sigMac` (the bits `linkBit (sigVals ∘ io) n` laid out as
`GF(2^128)` blocks, `macL` of repetition `r`'s challenge), and checks that word 6 is a bit. The
circuit spends no row on the link; the sidecar verifier compares the parities of its revealed
sums with these MACs (`parity_link::check_sums`). The Rust receiver computes the same string with
`dsig_sidecar::parity_link::{challenges, macs}` and `ParityShape::blocks` over
`dsig_sidecar::secp256k1::public_bits` of the words.

## What is proved

* `senders_linked`: an accepted linked batch of `n` copies `Linked` to the `n` circuits' words:
  for every `i < n`, `ecrecover` and `ecdsaVerify` of transaction `i`'s words hold (the sidecar's
  `linked_ecrecover`), the key's address is the published sender, and `recoverSender` gives it.
* `senders_of_opening`: the same from what the sidecar verifier checks (the opening, the revealed
  sums against `sigMac`), unless a challenge lies in one of the counted sets of
  `ParityLinkSound.secp256k1_link_sound_gf128`.

`DsigReal.EvmSigners` states both without `hG` and `hA`. `evm-sig-emit` (`TxSigEmit`) evaluates
every hypothesis that is a statement about data on recorded mainnet blocks.
-/

namespace Dreggference.Evm.TxSigLink
open Jaune
open Dreggference.Evm.TxSig Dreggference.Evm.TxSigCircuit
open Dsig.Sidecar Dsig.Sidecar.Secp256k1
set_option autoImplicit false

/-- **The integers a signature circuit's public words give the parity link**: `Q_x, Q_y, e, r, s`
and the parity are words 1 to 6. -/
def sigVals (io : List (BitVec 64)) : LinkVals where
  qx := Sym.pubNat io 1
  qy := Sym.pubNat io 2
  e := Sym.pubNat io 3
  r := Sym.pubNat io 4
  s := Sym.pubNat io 5
  v := Sym.pubNat io 6

/-- **A block's senders from one linked sidecar batch.** If the sidecar's batch of `n` copies holds
with every copy's slot `0` one, the copies are `Linked` to the public words of `n` accepted
signature circuits, each circuit's parity word is a bit, and each circuit's words are transaction
`i`'s (`TxSigCircuit.Decoded`: any kind of transaction), then for every `i < n`: Dsig's `ecrecover` and `ecdsaVerify` of the words' integers
hold, the key's address is the published sender, and `recoverSender` gives it.

Who discharges the hypotheses: `hG` the group-law step (`DsigReal.Secp256k1Group.groupLaw`); `hA`
the curve agreement (`DsigReal.Secp256k1Recover.recoverAgrees`); `h` and `hones` the sidecar
proof's verification (`secp256k1Sidecar_batch_sound`); `hL` the parity link, from the sidecar
verifier's checks against the MACs the receiver computes (`senders_of_opening`); `hsat` the binary
proofs' verification; `hv` the receiver's check of word 6; `hd` the decoding of the block's
transactions. -/
theorem senders_linked (hG : Dsig.Curves.Secp256k1.GroupLaw) (hA : RecoverAgrees) (n : Nat) (hn : 0 < n)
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
        recoverSender chainId (txs i) = .ok (snd i) := by
  intro i hi
  have hb : ∀ j, j < n → (sigVals (io j)).qx < 2 ^ 256 ∧ (sigVals (io j)).qy < 2 ^ 256 ∧
      (sigVals (io j)).e < 2 ^ 256 ∧ (sigVals (io j)).r < 2 ^ 256 ∧ (sigVals (io j)).s < 2 ^ 256 ∧
      (sigVals (io j)).v < 2 := fun j hj =>
    ⟨Sym.pubNat_lt _ _, Sym.pubNat_lt _ _, Sym.pubNat_lt _ _, Sym.pubNat_lt _ _, Sym.pubNat_lt _ _, hv j hj⟩
  obtain ⟨hrec, hver⟩ := linked_ecrecover hG n hn h hones hL hb i hi
  exact ⟨hrec, hver, sig_key (sig_proved _ (hsat i hi)) (hd i hi).sender,
    recoverSender_signed hA _ (hsat i hi) (hd i hi) (hv i hi) hrec⟩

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
              linkValue γ Sums Rn) = 0)).length ≤ 1) := by
  rcases secp256k1_link_sound_gf128 univK hndK lc L n Rn hlc hfit hn0 hn A hAc γ hγ γ' hγ' h hones V hV
      (fun i => sigVals (io i)) Sums hS' hμ wG cG hopen with hL | hrest
  · exact .inl (senders_linked hG hA n hn0 h hones hsat hv hL hd)
  · exact .inr hrest

#assert_std_axioms senders_of_opening

end opening

end Dreggference.Evm.TxSigLink

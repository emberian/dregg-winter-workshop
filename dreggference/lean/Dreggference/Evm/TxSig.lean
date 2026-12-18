-- SPDX-License-Identifier: AGPL-3.0-or-later
import Jaune
import Dsig.Sidecar.Secp256k1
import Dreggference.Evm.RecoverAgrees
import Dsig.Tactics.StdAxioms

/-!
# A transaction's sender, from the native-field prover's secp256k1 statement

Admission asks `recoverSender chainId tx = .ok s` (Jaune/Execution.lean): `r` in `[1, n)`, `s`
in `[1, n / 2]` (low `s`), the parity `v` (below 2 for typed transactions, `35 + 2 chainId + y`
for EIP-155 ones), the signing hash of the transaction's type, and `secp256k1.recover`, which
recovers the key `Q` by a Jacobian joint multiplication and returns the low 20 bytes of
Keccak-256 of `Q`'s 64 coordinate bytes (`keyAddress`).

The `sidecar` prover's statement (`Dsig.Sidecar.Secp256k1.secp256k1Sidecar_ecrecover`) is
`Dsig.Curves.Secp256k1.ecrecover e r s v = some Q`, with that module's affine Shamir ladder. The
two recovery functions are different programs for one group operation; `RecoverAgrees`
(`Dreggference.Evm.RecoverAgrees`) is the one equation between them: for in-range `r` and `s`,
when Dsig's `ecrecover` gives `Q`, Jaune's `recover` gives `keyAddress Q`. It is a statement about
the two curve implementations only (no transaction, no circuit), proved in the Mathlib project
`dsig-v2/lean-real` (`DsigReal.Secp256k1Recover.recoverAgrees`); this project takes it as the
hypothesis `hA`, and `DsigReal.EvmSigners` states each theorem here without it. The `#guard` below
checks it on transaction 24 of mainnet block 26651203.

* `recoverSender_typed`: for a typed transaction (EIP-2930, 1559, 4844, 7702), from the
  signing hash, `r`, `s`, `v` in range, low `s`, Dsig's `ecrecover` giving `Q` and `keyAddress Q`
  giving `snd`: `recoverSender chainId tx = .ok snd`.
* `recoverSender_eip155`: the same for an EIP-155 legacy transaction whose `v` is
  `35 + 2 chainId + y`.
* `recoverSender_pre155`, `recoverSender_parity`: the same for a legacy transaction with `v = 27 + y`,
  and for every kind at once through `Parity`.
* `sigPayload`, `signingHash_payload`: the bytes whose Keccak-256 is `tx.signingHash`, for every
  kind of transaction.
* `recoverSender_sidecar`: from an accepted sidecar circuit (`circuit.Holds input`) whose
  linked words are the transaction's signing hash and whose public bits are its `r`, `s` and
  parity, and low `s`: `recoverSender chainId tx = .ok snd` for `snd = keyAddress Q`. The range
  checks of `r` and `s` and the parity's range come from the sidecar's statement itself.
-/

namespace Dreggference.Evm.TxSig
open Jaune
set_option autoImplicit false

theorem order_eq : secp256k1.curveOrder = Dsig.Curves.Secp256k1.n := rfl

theorem toBool_toNat (v : Nat) (hv : v < 2) : (Nat.toBool v).toNat = v := by
  rcases v with _ | _ | v
  · rfl
  · rfl
  · omega

theorem u256_ne_zero {x : U256} (h : 0 < x.toNat) : ¬ x = 0 := fun e => by
  rw [e] at h; exact absurd h (by decide)

theorem order_toNat : secp256k1.curveOrder.toU256.toNat = secp256k1.curveOrder :=
  U256.toNat_toU256_of_lt (by decide)

theorem half_toNat : (secp256k1.curveOrder.toU256 / 2).toNat = secp256k1.curveOrder / 2 := by
  decide

/-- The range checks `recoverSender` makes before recovering. -/
theorem ranges_ok {r s : U256} (hr0 : 0 < r.toNat) (hrn : r.toNat < secp256k1.curveOrder)
    (hs0 : 0 < s.toNat) (hslow : s.toNat ≤ secp256k1.curveOrder / 2) :
    ¬ (r = 0 ∨ secp256k1.curveOrder.toU256 ≤ r) ∧ ¬ (s = 0 ∨ secp256k1.curveOrder.toU256 / 2 < s) := by
  refine ⟨fun h => h.elim (u256_ne_zero hr0) fun h => ?_, fun h => h.elim (u256_ne_zero hs0) fun h => ?_⟩
  · rw [U256.le_iff_toNat_le_toNat, order_toNat] at h; omega
  · rw [U256.lt_iff_toNat_lt_toNat, half_toNat] at h; omega

/-- **The sender of a typed transaction, from Dsig's recovery.** -/
theorem recoverSender_typed (hA : RecoverAgrees) {chainId : UInt64} {tx : Jaune.Transaction} {h : U256}
    {Q : Nat × Nat} {snd : Address}
    (htype : ∀ gp to, tx.type ≠ .legacy gp to)
    (hh : tx.signingHash = some h)
    (hr0 : 0 < tx.r.toU256.toNat) (hrn : tx.r.toU256.toNat < secp256k1.curveOrder)
    (hs0 : 0 < tx.s.toU256.toNat) (hslow : tx.s.toU256.toNat ≤ secp256k1.curveOrder / 2)
    (hv : tx.v < 2)
    (hsig : Dsig.Curves.Secp256k1.ecrecover h.toNat tx.r.toU256.toNat tx.s.toU256.toNat tx.v = some Q)
    (haddr : keyAddress Q = some snd) :
    recoverSender chainId tx = .ok snd := by
  obtain ⟨hr, hs⟩ := ranges_ok hr0 hrn hs0 hslow
  have hrec : secp256k1.recover h (Nat.toBool tx.v) tx.r.toU256 tx.s.toU256 = some snd := by
    have hhalf : secp256k1.curveOrder / 2 < secp256k1.curveOrder := by decide
    rw [hA h _ _ (Nat.toBool tx.v) Q hr0 hrn hs0 (by omega) (by rw [toBool_toNat _ hv]; exact hsig), haddr]
  unfold recoverSender
  simp only [bind, Except.bind, hr, hs, ite_false, hh, Option.toExcept, pure, Except.pure]
  cases ht : tx.type with
  | legacy gp to => exact absurd ht (htype gp to)
  | _ =>
    simp only [Except.assert, hv, ite_true, hrec, Option.toExcept]

/-- **The sender of an EIP-155 legacy transaction, from Dsig's recovery**, for `v = 35 + 2
chainId + y`. -/
theorem recoverSender_eip155 (hA : RecoverAgrees) {chainId : UInt64} {tx : Jaune.Transaction} {h : U256}
    {Q : Nat × Nat} {snd : Address} {gp : Nat} {to : Option Address} {y : Nat}
    (htype : tx.type = .legacy gp to)
    (hh : tx.signingHash = some h)
    (hr0 : 0 < tx.r.toU256.toNat) (hrn : tx.r.toU256.toNat < secp256k1.curveOrder)
    (hs0 : 0 < tx.s.toU256.toNat) (hslow : tx.s.toU256.toNat ≤ secp256k1.curveOrder / 2)
    (hy : y < 2) (hv : tx.v = 35 + 2 * chainId.toNat + y)
    (hsig : Dsig.Curves.Secp256k1.ecrecover h.toNat tx.r.toU256.toNat tx.s.toU256.toNat y = some Q)
    (haddr : keyAddress Q = some snd) :
    recoverSender chainId tx = .ok snd := by
  obtain ⟨hr, hs⟩ := ranges_ok hr0 hrn hs0 hslow
  have hrec : secp256k1.recover h (Nat.toBool y) tx.r.toU256 tx.s.toU256 = some snd := by
    have hhalf : secp256k1.curveOrder / 2 < secp256k1.curveOrder := by decide
    rw [hA h _ _ (Nat.toBool y) Q hr0 hrn hs0 (by omega) (by rw [toBool_toNat _ hy]; exact hsig), haddr]
  unfold recoverSender
  simp only [bind, Except.bind, hr, hs, ite_false, hh, Option.toExcept, pure, Except.pure, htype]
  have h27 : ¬ (tx.v = 27 ∨ tx.v = 28) := by omega
  rw [if_neg h27]
  have hv' : tx.v = 35 + chainId.toNat * 2 ∨ tx.v = 36 + chainId.toNat * 2 := by omega
  simp only [Except.assert, hv', ite_true]
  rw [show tx.v - 35 - chainId.toNat * 2 = y by omega, hrec]

/-- **The sender of a legacy transaction signed before EIP-155**, for `v = 27 + y`. -/
theorem recoverSender_pre155 (hA : RecoverAgrees) {chainId : UInt64} {tx : Jaune.Transaction} {h : U256}
    {Q : Nat × Nat} {snd : Address} {gp : Nat} {to : Option Address} {y : Nat}
    (htype : tx.type = .legacy gp to)
    (hh : tx.signingHash = some h)
    (hr0 : 0 < tx.r.toU256.toNat) (hrn : tx.r.toU256.toNat < secp256k1.curveOrder)
    (hs0 : 0 < tx.s.toU256.toNat) (hslow : tx.s.toU256.toNat ≤ secp256k1.curveOrder / 2)
    (hy : y < 2) (hv : tx.v = 27 + y)
    (hsig : Dsig.Curves.Secp256k1.ecrecover h.toNat tx.r.toU256.toNat tx.s.toU256.toNat y = some Q)
    (haddr : keyAddress Q = some snd) :
    recoverSender chainId tx = .ok snd := by
  obtain ⟨hr, hs⟩ := ranges_ok hr0 hrn hs0 hslow
  have hrec : secp256k1.recover h (Nat.toBool y) tx.r.toU256 tx.s.toU256 = some snd := by
    have hhalf : secp256k1.curveOrder / 2 < secp256k1.curveOrder := by decide
    rw [hA h _ _ (Nat.toBool y) Q hr0 hrn hs0 (by omega) (by rw [toBool_toNat _ hy]; exact hsig), haddr]
  unfold recoverSender
  simp only [bind, Except.bind, hr, hs, ite_false, hh, Option.toExcept, pure, Except.pure, htype]
  have h27 : tx.v = 27 ∨ tx.v = 28 := by omega
  rw [if_pos h27, show tx.v - 27 = y by omega, hrec]

/-- **How a transaction's `v` gives the recovery parity `y`**, by its kind: a typed transaction's
`v` is the parity; an EIP-155 legacy transaction's is `35 + 2 chainId + y`; a legacy transaction
signed before EIP-155 has `27 + y`. -/
inductive Parity (chainId : UInt64) (tx : Jaune.Transaction) (y : Nat) : Prop
  | typed (htype : ∀ gp to, tx.type ≠ .legacy gp to) (hv : tx.v = y)
  | eip155 {gp : Nat} {to : Option Address} (htype : tx.type = .legacy gp to)
      (hv : tx.v = 35 + 2 * chainId.toNat + y)
  | pre155 {gp : Nat} {to : Option Address} (htype : tx.type = .legacy gp to) (hv : tx.v = 27 + y)

/-- **The sender of a transaction of any kind, from Dsig's recovery**: the signing hash, `r` and
`s` in range with `s` low, the parity `y` a bit that the transaction's `v` gives by its kind
(`Parity`), Dsig's `ecrecover` at `y` giving `Q`, and `Q`'s address `snd`. -/
theorem recoverSender_parity (hA : RecoverAgrees) {chainId : UInt64} {tx : Jaune.Transaction} {h : U256}
    {Q : Nat × Nat} {snd : Address} {y : Nat}
    (hh : tx.signingHash = some h)
    (hr0 : 0 < tx.r.toU256.toNat) (hrn : tx.r.toU256.toNat < secp256k1.curveOrder)
    (hs0 : 0 < tx.s.toU256.toNat) (hslow : tx.s.toU256.toNat ≤ secp256k1.curveOrder / 2)
    (hy : y < 2) (hp : Parity chainId tx y)
    (hsig : Dsig.Curves.Secp256k1.ecrecover h.toNat tx.r.toU256.toNat tx.s.toU256.toNat y = some Q)
    (haddr : keyAddress Q = some snd) :
    recoverSender chainId tx = .ok snd := by
  cases hp with
  | typed htype hv => subst hv; exact recoverSender_typed hA htype hh hr0 hrn hs0 hslow hy hsig haddr
  | eip155 htype hv => exact recoverSender_eip155 hA htype hh hr0 hrn hs0 hslow hy hv hsig haddr
  | pre155 htype hv => exact recoverSender_pre155 hA htype hh hr0 hrn hs0 hslow hy hv hsig haddr

#assert_std_axioms recoverSender_typed recoverSender_eip155 recoverSender_pre155 recoverSender_parity

/-! ## The signing payload

`sigPayload tx` is the byte string whose Keccak-256 is `tx.signingHash`, for every kind of
transaction (`signingHash_payload`): the bytes a signature circuit hashes. -/

/-- The bytes Jaune's `Transaction.signingHash` hashes: the RLP list of the transaction's fields
without its signature (after the type byte for a typed transaction; with `chainId, "", ""` for an
EIP-155 legacy transaction, whose chain id is `(v - 35) / 2`). -/
def sigPayload (tx : Jaune.Transaction) : Bytes :=
  match tx.type with
  | .legacy gasPrice receiver =>
    if tx.v = 27 || tx.v = 28 then
      Rlp.Item.toBytes <| .list [.bytes tx.nonce.toBytes.sig, .bytes gasPrice.toBytes, .bytes tx.gasLimit.toBytes,
        .bytes ((receiver <&> Address.toBytes).getD []), .bytes tx.value.toBytes, .bytes tx.data]
    else
      Rlp.Item.toBytes <| .list [.bytes tx.nonce.toBytes.sig, .bytes gasPrice.toBytes, .bytes tx.gasLimit.toBytes,
        .bytes ((receiver <&> Address.toBytes).getD []), .bytes tx.value.toBytes, .bytes tx.data,
        .bytes ((tx.v - 35) / 2).toBytes, .bytes [], .bytes []]
  | .eip2930 chainId gasPrice receiver accessList =>
    .cons (0x01 : UInt8) <| Rlp.Item.toBytes <| .list [.bytes chainId.toBytes.sig, .bytes tx.nonce.toBytes.sig,
      .bytes gasPrice.toBytes, .bytes tx.gasLimit.toBytes, .bytes ((receiver <&> Address.toBytes).getD []),
      .bytes tx.value.toBytes, .bytes tx.data, accessList.toRlpItem]
  | .eip1559 chainId maxPriorityFee maxFee receiver accessList =>
    .cons (0x02 : UInt8) <| Rlp.Item.toBytes <| .list [.bytes chainId.toBytes.sig, .bytes tx.nonce.toBytes.sig,
      .bytes maxPriorityFee.toBytes, .bytes maxFee.toBytes, .bytes tx.gasLimit.toBytes,
      .bytes ((receiver <&> Address.toBytes).getD []), .bytes tx.value.toBytes, .bytes tx.data, accessList.toRlpItem]
  | .eip4844 chainId maxPriorityFee maxFee receiver accessList maxBlobFee blobHashes =>
    .cons (0x03 : UInt8) <| Rlp.Item.toBytes <| .list [.bytes chainId.toBytes.sig, .bytes tx.nonce.toBytes.sig,
      .bytes maxPriorityFee.toBytes, .bytes maxFee.toBytes, .bytes tx.gasLimit.toBytes, .bytes receiver.toBytes,
      .bytes tx.value.toBytes, .bytes tx.data, accessList.toRlpItem, .bytes maxBlobFee.toBytes,
      .list <| blobHashes.map <| .bytes ∘ U256.toBytes]
  | .eip7702 chainId maxPriorityFee maxFee receiver accessList auths =>
    .cons (0x04 : UInt8) <| Rlp.Item.toBytes <| .list [.bytes chainId.toBytes.sig, .bytes tx.nonce.toBytes.sig,
      .bytes maxPriorityFee.toBytes, .bytes maxFee.toBytes, .bytes tx.gasLimit.toBytes, .bytes receiver.toBytes,
      .bytes tx.value.toBytes, .bytes tx.data, accessList.toRlpItem, .list <| auths.map Authorization.toRlpItem]

/-- **Jaune's signing hash is Keccak-256 of `sigPayload`**, for every transaction. -/
theorem signingHash_payload (tx : Jaune.Transaction) :
    tx.signingHash = some (Bytes.keccak (sigPayload tx)) := by
  unfold Transaction.signingHash sigPayload
  cases tx.type with
  | legacy gp to => dsimp only; split <;> rfl
  | _ => rfl

#assert_std_axioms signingHash_payload


/-! ## From the sidecar's statement -/

open Dsig.Sidecar.Secp256k1 Dsig.Sidecar.Weierstrass in
/-- The range checks `Dsig.Curves.Secp256k1.ecrecover` makes: it gives a key only for `r` and `s`
in `[1, n)` and a parity below 2. -/
theorem ecrecover_ranges {e r s v : Nat} {Q : Nat × Nat}
    (h : Dsig.Curves.Secp256k1.ecrecover e r s v = some Q) :
    1 ≤ r ∧ r < Dsig.Curves.Secp256k1.n ∧ 1 ≤ s ∧ s < Dsig.Curves.Secp256k1.n ∧ v < 2 := by
  unfold Dsig.Curves.Secp256k1.ecrecover at h
  split at h
  · rename_i hc; exact hc
  · cases h

open Dsig.Sidecar.Secp256k1 Dsig.Sidecar.Weierstrass Dsig.Sidecar in
/-- **The sender from an accepted sidecar circuit.** If the per-signature secp256k1 circuit holds
on `input`, its linked digest words are the transaction's signing hash, its public `r`, `s` and
parity are the transaction's (for a typed transaction, `v` itself), `s` is low, and the address of
its key is `snd`, then `recoverSender chainId tx = .ok snd`.

Who discharges the hypotheses: `hG` is the sidecar lane's group-law step
(`Secp256k1.GroupLaw`, proved as `DsigReal.Secp256k1Group.groupLaw` in the Mathlib project
`dsig-v2/lean-real`, which this project does not import); `hA` the curve agreement (`RecoverAgrees`,
proved as `DsigReal.Secp256k1Recover.recoverAgrees`; `DsigReal.EvmSigners.recoverSender_sidecar'`
is this theorem without `hG` and `hA`); `hc` the sidecar proof's
verification; `he` the signing-hash circuit (Keccak-256 of the transaction's signing payload,
linked to the sidecar's digest words); `hr`, `hs`, `hv` the transaction's signature words,
published as the sidecar's public bits; `hslow` a comparison of `s` with `n / 2` on the
transaction's words; `haddr` the sender circuit (Keccak-256 of the linked key words, its low 20
bytes the sender word). -/
theorem recoverSender_sidecar (hG : Dsig.Curves.Secp256k1.GroupLaw) (hA : RecoverAgrees)
    {input : Nat → Dsig.Curves.Secp256k1.K} (hc : circuit.Holds input)
    {chainId : UInt64} {tx : Jaune.Transaction} {h : U256} {snd : Address}
    (htype : ∀ gp to, tx.type ≠ .legacy gp to)
    (hh : tx.signingHash = some h)
    (he : bitsVal input eSlots = h.toNat) (hr : bitsVal input rSlots = tx.r.toU256.toNat)
    (hs : bitsVal input sSlots = tx.s.toU256.toNat) (hv : (input vSlot).val = tx.v)
    (hslow : tx.s.toU256.toNat ≤ secp256k1.curveOrder / 2)
    (haddr : keyAddress (bitsVal input qxSlots, bitsVal input qySlots) = some snd) :
    recoverSender chainId tx = .ok snd := by
  have hrec := (secp256k1Sidecar_ecrecover hG hc).1
  rw [he, hr, hs, hv] at hrec
  obtain ⟨hr1, hrn, hs1, hsn, hv2⟩ := ecrecover_ranges hrec
  exact recoverSender_typed hA htype hh (by omega) (by rw [order_eq]; exact hrn) (by omega) hslow hv2 hrec haddr

#assert_std_axioms ecrecover_ranges recoverSender_sidecar

/-! ## Instances

Transaction 24 of mainnet block 26651203 (a plain EIP-1559 transfer, as `eth_getRawTransaction`
gives it) and the anvil transaction of `TxEnvelope`: Dsig's `ecrecover` on each signing hash
gives a key, Jaune's `recover` gives that key's address, the ranges and low `s` hold, and
`recoverSender` gives the address. -/

def hexBytes (s : String) : Bytes := (Hex.toBytes s).getD []

def tx24raw : Bytes :=
  hexBytes "02f874018302d7fb849502f90084b5920ce982520894f5edc0c3d663e3e8248ed2c43bcb38700164704087010f88d56cd07580c001a09a45c197e43db8bfcd18afd484e775b86e5357500b0f9729dd6c3ede74663ef2a01c8a0d6d2165efedf2b0934260f9eaaf29a79f2f0b840eb19ae26ca821c24e59"

/-- The checks of this module on one decoded transaction. -/
def sigChecks (chainId : UInt64) (tx : Jaune.Transaction) : Bool :=
  match tx.signingHash with
  | none => false
  | some h =>
    match Dsig.Curves.Secp256k1.ecrecover h.toNat tx.r.toU256.toNat tx.s.toU256.toNat tx.v with
    | none => false
    | some Q =>
      secp256k1.recover h (Nat.toBool tx.v) tx.r.toU256 tx.s.toU256 == keyAddress Q &&
        decide (tx.s.toU256.toNat ≤ secp256k1.curveOrder / 2) && decide (tx.v < 2) &&
        (match recoverSender chainId tx, keyAddress Q with
         | .ok a, some b => a == b
         | _, _ => false)

#guard match Bytes.toExceptTransaction tx24raw with
  | .ok tx => sigChecks 1 tx
  | .error _ => false

end Dreggference.Evm.TxSig

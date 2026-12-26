-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.RecoverCore
import Dreggference.Evm.TxSig

/-! # The transaction sender from a recovered public key -/
namespace Dreggference.Evm.TxSig
open Jaune
set_option autoImplicit false

/-- Applies to typed, EIP-155 and pre-EIP-155 transactions. Successful
recovery supplies both signature ranges and the bound on the parity.
The low-s check is a separate transaction rule. -/
theorem sender_of_recovered_key {chainId : UInt64} {tx : Jaune.Transaction} {h : U256}
    {Q : Nat × Nat} {snd : Address} {y : Nat}
    (hh : tx.signingHash = some h) (hp : Parity chainId tx y)
    (hslow : tx.s.toU256.toNat ≤ secp256k1.curveOrder / 2)
    (hsig : Dsig.Curves.Secp256k1.ecrecover h.toNat tx.r.toU256.toNat tx.s.toU256.toNat y = some Q)
    (haddr : keyAddress Q = some snd) :
    recoverSender chainId tx = .ok snd := by
  obtain ⟨hr, hrn, hs, _, hy⟩ := ecrecover_ranges hsig
  exact recoverSender_parity recoverAgrees hh hr hrn hs hslow hy hp hsig haddr

#assert_std_axioms sender_of_recovered_key
end Dreggference.Evm.TxSig

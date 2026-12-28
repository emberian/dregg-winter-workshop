-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Curves.Extraction
import Dsig.Sidecar.Ed25519Witness
import PanZk.Bushel.GuardedWallet
import PanZk.Zkvm.SolanaSquaredBook.L1Claims
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaKept

/-!
# The Ed25519 debit of a two-note Shield

The signature is over the fifty bytes of the widened *leg*, including its
unchanged commitment, old nonce and the instance. The public key itself is
the payer address. Its Signer verifier key is a different digest.

The byte receiver needs no auxiliary coordinates. It checks the decoded
points against the same strict predicate as the two-block binary circuit.
The circuit receiver takes a private trace, never a supplied hash or an
acceptance bit. Both implement the signature call of the existing receiver.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5ShieldPayer

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.Book
open Dsig.Curves

set_option autoImplicit false

section Ed25519

open Dsig.Curves.Fp25519 Dsig.Curves.Verify
open Dsig.Sidecar.Ed25519.Witness (decodeX)

local instance (e x y : Nat) : Decidable (DecodesTo e x y) := by
  unfold DecodesTo OnCurve
  infer_instance

/-- Decide the body of Core on the two computed roots. In particular,
decoding alone cannot establish either small-order test. -/
private def equation (a r k s x u : Nat) : Bool :=
  let y := a % 2 ^ 255
  let v := r % 2 ^ 255
  let q := Core.ladderOf (Fin.ofNat p x) (Fin.ofNat p y) s k
  decide (DecodesTo a x y ∧ DecodesTo r u v ∧ s < ellNat ∧
    q.X - Fin.ofNat p u * q.Z = 0 ∧ q.Y - Fin.ofNat p v * q.Z = 0 ∧
    (Strict.times8 (Strict.aff (Fin.ofNat p x) (Fin.ofNat p y))).X ≠ 0 ∧
    (Strict.times8 (Strict.aff (Fin.ofNat p u) (Fin.ofNat p v))).X ≠ 0)

private def coreCheck (a r k s : Nat) : Bool :=
  match decodeX a, decodeX r with
  | some x, some u => equation a r k s x u
  | _, _ => false

private theorem core_sound {a r k s : Nat} (ok : coreCheck a r k s = true) :
    Core.Core a r k s := by
  cases ha : decodeX a with
  | none => simp [coreCheck, ha] at ok
  | some x =>
    cases hr : decodeX r with
    | none => simp [coreCheck, ha, hr] at ok
    | some u =>
      simp only [coreCheck, ha, hr, equation, decide_eq_true_eq] at ok
      exact ⟨x, a % 2 ^ 255, u, r % 2 ^ 255, ok⟩

/-- The optional trace is the witness of ed25519Circuit at the block
count determined by R, A and the message. -/
inductive Evidence where
  | bytes
  | trace (w : Nat → Word)

def verify (msg key sig : List UInt8) : Evidence → Bool
  | .bytes =>
    decide (key.length = 32 ∧ sig.length = 64) &&
    coreCheck (Spec.leNat key) (Spec.leNat (sig.take 32)) (Spec.challenge msg key sig)
      (Spec.leNat (sig.drop 32))
  | .trace w => Ed25519.checkTrace msg key sig w

theorem verify_strict {msg key sig : List UInt8} {e : Evidence}
    (ok : verify msg key sig e = true) : Spec.VerifyStrict msg key sig := by
  cases e with
  | trace w => exact Ed25519.strict_of_checked_trace ok
  | bytes =>
    obtain ⟨len, eq⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨(of_decide_eq_true len).1, (of_decide_eq_true len).2, core_sound eq⟩

#guard verify [] Spec.test1Key Spec.test1Sig .bytes
#guard !verify [0] Spec.test1Key Spec.test1Sig .bytes
#guard !verify [] Spec.test1Key (Spec.test1Sig.take 63) .bytes

end Ed25519

/-- Compare these fields with the caller's actual accounts, current batch
and payment. The two account nonces are independent. -/
structure Funding where
  payer : Dg
  notes : Dg
  inst : Dg
  tx : Dg
  payerNonce : Word
  notesNonce : Word
  slot : Word
  asset : Word
  cash : Word
  tokens : Word
  notesVk : Dg
  payerCom : Dg
  before : Dg
  after : Dg
  deriving DecidableEq

def read (m : Heap) : Funding :=
  ⟨recAt m 10, recAt m 2, recAt m 4, recAt m 0, (m 7).1, (m 6).1, (m 6).2, (m 7).2,
    (m 808).1, (m 816).1, recAt m 8, recAt m 14, recAt m 34, recAt m 16⟩

def signature (m : Heap) : List UInt8 := Keep.blocksBytes [recAt m 30, recAt m 32]

def signerVk (pk : Dg) : Dg :=
  Keep.dgOfBytes (PanZk.Bushel.GuardedWallet.digest50 "solana-squared.vk.signer/v1" [Keep.dgBytes pk])

def Funding.debit (f : Funding) : List Dg :=
  legOf f.tx f.payer f.payerCom (0#64 - f.cash) f.asset (0#64 - f.tokens)
    f.payerCom (signerVk f.payer) f.inst f.payerNonce f.slot

def Funding.credit (f : Funding) : List Dg :=
  legOf f.tx f.notes f.after f.cash f.asset f.tokens f.before f.notesVk f.inst f.notesNonce f.slot

def Funding.claims (f : Funding) (H : Comp) : List Dg :=
  [chain H f.debit, chain H f.credit]

def Funding.message (f : Funding) (H : Comp) : List UInt8 :=
  Keep.leBytes 50 (wide (chain H f.debit)).toNat

theorem lengths (f : Funding) (H : Comp) (m : Heap) :
    (f.message H).length = 50 ∧ (Keep.dgBytes f.payer).length = 32 ∧ (signature m).length = 64 :=
  ⟨Keep.leBytes_length .., Keep.dgBytes_length _, Keep.blocksBytes_length _⟩

/-- Reject aliased accounts, a native token id, zero or out-of-range notes,
and a nonce which could not advance. Port balances are checked by the step. -/
def Funding.valid (f : Funding) : Bool :=
  decide (f.payer ≠ f.notes ∧ f.asset ≠ 0#64 ∧
    0 < f.cash.toNat ∧ f.cash.toNat < lim ∧ 0 < f.tokens.toNat ∧ f.tokens.toNat < lim ∧
    f.payerNonce + 1#64 ≠ 0#64 ∧ f.notesNonce + 1#64 ≠ 0#64)

theorem amounts {f : Funding} (ok : f.valid = true) :
    f.asset ≠ 0#64 ∧ 0 < f.cash.toNat ∧ 0 < f.tokens.toNat ∧
    (0#64 - f.cash).toInt = -(f.cash.toNat : Int) ∧ f.cash.toInt = (f.cash.toNat : Int) ∧
    (0#64 - f.tokens).toInt = -(f.tokens.toNat : Int) ∧ f.tokens.toInt = (f.tokens.toNat : Int) ∧
    (f.payerNonce + 1#64).toNat = f.payerNonce.toNat + 1 ∧
    (f.notesNonce + 1#64).toNat = f.notesNonce.toNat + 1 := by
  obtain ⟨_, a, p, c, q, t, pn, nn⟩ := of_decide_eq_true ok
  exact ⟨a, p, q, (neg_word c).2, toInt_of_lt c, (neg_word t).2, toInt_of_lt t,
    succ_word pn, succ_word nn⟩

/-- Private realization of the native signature primitive. Only a canonical
32-byte key can be made. No proof, treasury, or program call can sign here. -/
def signer (sig : List UInt8) (e : Evidence) : Native Unit where
  signs pk msg := verify (Keep.leBytes 50 msg.toNat) (Keep.dgBytes (nar pk)) sig e
  vk k := signerVk (nar k.owner)
  made
    | .signer pk => decide (wide (nar pk) = pk)
    | _ => false
  runs _ _ := none
  satisfied _ _ _ _ := false
  admitted _ _ := false
  cell _ := Dg.zero
  consentTo _ := 0#400
  carries _ := none
  ordered _ := none
  stuck _ _ _ _ _ _ := false
  proves _ _ := false

def Funding.call (f : Funding) : Call Unit :=
  .leg f.tx f.payer f.payerCom (0#64 - f.cash) f.asset (0#64 - f.tokens)
    f.payerNonce f.slot f.payerCom (wide f.payer)

def Funding.paid (f : Funding) : Discharge (Seen Unit) :=
  .leg f.tx f.payer f.payerCom (0#64 - f.cash) f.asset (0#64 - f.tokens)
    f.payerCom (signerVk f.payer) f.payerNonce f.slot (.signer (wide f.payer))

def check (H : Comp) (m : Heap) (f : Funding) (claims : List Dg) (e : Evidence) : Bool :=
  decide (read m = f ∧ recAt m 12 = signerVk f.payer ∧ claims = f.claims H) &&
    (f.valid && verify (f.message H) (Keep.dgBytes f.payer) (signature m) e)

structure Authorized (H : Comp) (m : Heap) (f : Funding) (claims : List Dg) (e : Evidence) : Prop where
  same : read m = f
  vk : recAt m 12 = signerVk f.payer
  pair : claims = f.claims H
  valid : f.valid = true
  strict : Spec.VerifyStrict (f.message H) (Keep.dgBytes f.payer) (signature m)
  found : f.call.finds H (signer (signature m) e) f.inst = some f.paid

variable {H : Comp} {m : Heap} {f : Funding} {claims : List Dg} {e : Evidence}

theorem authorized (ok : check H m f claims e = true) : Authorized H m f claims e := by
  obtain ⟨pins, rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨same, vk, pair⟩ := of_decide_eq_true pins
  obtain ⟨valid, sig⟩ := Bool.and_eq_true_iff.mp rest
  refine ⟨same, vk, pair, valid, verify_strict sig, ?_⟩
  simp only [Funding.call, Call.finds, signer, KeyOf.owner, nar_wide, decide_eq_true_eq, eq_self_iff_true, true_and]
  exact ite_eq_left sig

theorem Authorized.held {Q : Asked} (h : Authorized H m f claims e)
    (asked : ChainIn H Q Dg.zero f.debit) :
    Held H Q (l1Backend H Q (signer (signature m) e) f.inst) f.inst (chain H f.debit) := by
  exact ⟨_, .leg f.tx f.payer f.payerCom (0#64 - f.cash) f.asset (0#64 - f.tokens)
    f.payerCom (signerVk f.payer) f.payerNonce f.slot (.signer (wide f.payer))
    (Call.finds_ok (Q := Q) h.found), asked, rfl⟩

/-- On the actual port of a solvent payer, the two delta words take
the full two amounts and cannot turn either subtraction into a wrap. -/
theorem debit_balances {p q : Dg} (ok : f.valid = true)
    (cash : p.b.toNat < lim) (tokens : p.d.toNat < lim)
    (step : PortAdd p (0#64 - f.cash) f.asset (0#64 - f.tokens) q) :
    q.b.toNat + f.cash.toNat = p.b.toNat ∧ q.c = f.asset ∧
    q.d.toNat + f.tokens.toNat = p.d.toNat := by
  obtain ⟨_, a, _, c, _, t, _, _⟩ := of_decide_eq_true ok
  obtain ⟨sc, bc, lc, rest⟩ := step
  obtain ⟨_, _, st, _, asset, bt, lt⟩ := rest.resolve_left fun h => a h.1
  have cb := amount_add cash sc (bc ▸ lc)
  have tb := amount_add tokens st (bt ▸ lt)
  rw [← bc, (neg_word c).2] at cb
  rw [← bt, (neg_word t).2] at tb
  exact ⟨by omega, asset, by omega⟩

/-- Compute the payer port. Both inputs and both results must be in
the ledger's strict range. A wrapped subtraction cannot pass this test. -/
def debitPort (p : Dg) (cash asset tokens : Word) : Option Dg :=
  let c := p.b + (0#64 - cash)
  let t := p.d + (0#64 - tokens)
  if p.a = 2 ∧ p.c = asset ∧ p.b.toNat < lim ∧ p.d.toNat < lim ∧
      c.toNat < lim ∧ t.toNat < lim then
    some ⟨2, c, asset, t⟩
  else none

theorem debitPort_sound {p q : Dg} (valid : f.valid = true)
    (ok : debitPort p f.cash f.asset f.tokens = some q) :
    p.b.toNat < lim ∧ p.d.toNat < lim ∧
    PortAdd p (0#64 - f.cash) f.asset (0#64 - f.tokens) q := by
  obtain ⟨_, asset, _, c, _, t, _, _⟩ := of_decide_eq_true valid
  simp only [debitPort] at ok
  split at ok
  · rename_i cond
    obtain ⟨_, a, pc, pt, qc, qt⟩ := cond
    obtain rfl := Option.some.inj ok
    exact ⟨pc, pt, (neg_word c).1, rfl, qc, .inr
      ⟨asset, .inr a, (neg_word t).1, rfl, rfl, rfl, qt⟩⟩
  · cases ok

def Funding.debitLeg (f : Funding) : Leg (Seen Unit) :=
  ⟨wide f.payer, wide f.payerCom, deltasOf (0#64 - f.cash) f.asset (0#64 - f.tokens),
    .signer (wide f.payer), 0⟩

/-- On the actual signer account, the kernel's leg succeeds and updates
only this key, retaining the commitment and advancing the nonce once. -/
theorem Authorized.execute (Q : Asked) {l : Ledger} {v : VkAccount} {q : Dg}
    (h : Authorized H m f claims e) (account : get (wide f.payer) l = some (.vk v))
    (good : GoodVk v) (vk : v.vk = wide (signerVk f.payer))
    (old : v.commitment = wide f.payerCom) (nonce : v.nonce = f.payerNonce.toNat)
    (ok : debitPort (portW v.port) f.cash f.asset f.tokens = some q) :
    let g := f.debitLeg
    leg (l1Backend H Q (signer (signature m) e) f.inst) (wide f.tx) f.slot.toNat l g =
      some (put (wide f.payer) (.vk (v.after g)) l) ∧
    GoodVk (v.after g) ∧ (v.after g).vk = v.vk ∧ (v.after g).floor = v.floor ∧
    (v.after g).commitment = v.commitment ∧ (v.after g).nonce = f.payerNonce.toNat + 1 ∧
    portW (v.after g).port = q := by
  obtain ⟨gp, eq⟩ := port_adjust good.port (debitPort_sound h.valid ok).2.2
  obtain ⟨_, _, _, _, _, _, room, _⟩ := of_decide_eq_true h.valid
  have nlt : v.nonce + 0 + 1 < 2^64 := by
    rw [nonce, Nat.add_zero, ← succ_word room]
    exact BitVec.isLt _
  have auth : (l1Backend H Q (signer (signature m) e) f.inst).leg v.vk
      (v.states (wide f.tx) f.slot.toNat f.debitLeg) f.debitLeg.proof = true := by
    rw [vk]
    simp only [VkAccount.states, Funding.debitLeg, Nat.add_zero, nonce, old]
    exact Call.finds_ok (Q := Q) h.found
  refine ⟨?_, ⟨good.vk, good.floor, narrow_wide _, nlt, gp⟩, rfl, rfl, old.symm, ?_, eq⟩
  · have atKey : get f.debitLeg.key l = some (.vk v) := account
    have solventAfter : solvent (v.after f.debitLeg).port = true := solvent_of_good gp
    have skip : inKey v.nonce f.debitLeg.skip = true := inKey_zero _
    simp only [leg, atKey, auth, solventAfter, skip, Bool.and_self, ↓reduceIte]
    <;> rfl
  · simp only [VkAccount.after, Funding.debitLeg, Nat.add_zero, nonce]

#guard debitPort ⟨2,5,7,11⟩ 5 7 11 == some ⟨2,0,7,0⟩
#guard (debitPort ⟨2,4,7,11⟩ 5 7 11).isNone
#guard (debitPort ⟨2,5,7,10⟩ 5 7 11).isNone
#guard (debitPort ⟨2,5,9,11⟩ 5 7 11).isNone
#guard (debitPort ⟨2,0x4000000000000000,7,11⟩ 5 7 11).isNone

theorem wrong_recipient (wrong : recAt m 2 ≠ f.notes) : check H m f claims e = false :=
  Bool.eq_false_iff.mpr fun ok => wrong (congrArg Funding.notes (authorized ok).same)

theorem wrong_pair (wrong : claims ≠ f.claims H) : check H m f claims e = false :=
  Bool.eq_false_iff.mpr fun ok => wrong (authorized ok).pair

#assert_std_axioms verify_strict lengths amounts authorized Authorized.held debit_balances
  debitPort_sound Authorized.execute wrong_recipient wrong_pair

end PanZk.Zkvm.SolanaSquared.Pool5ShieldPayer

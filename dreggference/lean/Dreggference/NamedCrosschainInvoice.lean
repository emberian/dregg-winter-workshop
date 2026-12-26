-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.ShieldedIntentOnboarding
import Dreggference.Tactics
import Dsig.Tooth

/-!
# A named request for a deposit to a note box

The payer pins a directory key and billing principal independently. The signature covers
the whole request including a fresh payment nullifier. The issuer can sign other bills
for the same name. Signature soundness below is local to the presented bill.

The escrow closes on the vault's record. After a fill, anyone with the opening and
the signed discovery record can land the note once the box receives the deposit.
The gate's bank interpretation and the hash exceptions are those of the escrow proof.
-/

namespace Dreggference.NamedCrosschainInvoice

open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate
open Dreggference.Evm.ShieldedIntentOnboarding
open Dreggference.Evm.OrderEscrow (at_ orderId maker amount payee)
open Dreggference.Evm.WhirOrderGate (Deployed)
open PanZk.Zkvm.SolanaSquared (Book.Dg Book.Comp Book.Asked Book.Native Book.Then Book.Opened
  Book.Invoice Book.Desk' Book.Names Book.ChainIn Book.Broken Book.program)
open PanZk.Pool.NoteLedger (Note Asked leavesOf)
open PanZk.Pool.Pool5Spend (note5Tag)

set_option autoImplicit false
attribute [local irreducible] Jaune.Bytes.keccak

abbrev Digest50 := Vector UInt8 50
abbrev Bytes32 := Vector UInt8 32
abbrev Bytes20 := Vector UInt8 20

structure NamedInvoice where
  nameKey : Digest50
  principalPin : Bytes32
  minRecordSeq : Nat
  addressDigest : Bytes32
  srcChainId : Nat
  token : Bytes20
  amount : Nat -- wei
  noteCm : Bytes32
  memoDigest : Bytes32
  expiry : Nat
  nullifier : Bytes32
  notes : Book.Dg
  lamports : Nat
  fee : Nat
  vaultScope : Book.Dg
  back : Book.Dg
  gate : Bytes20
  escrow : Bytes20
  payer : Bytes20

/-- A local verification judgement for the billing signature on all fields.
The payer supplies the name, pin, minimum sequence and payment identifier. -/
structure Reviewed (verify : Bytes32 → NamedInvoice → Bytes → Prop)
    (key : Digest50) (pin : Bytes32) (floor : Nat) (id : Bytes32) (x : NamedInvoice) : Prop where
  name : x.nameKey = key
  signer : x.principalPin = pin
  current : floor ≤ x.minRecordSeq
  payment : x.nullifier = id
  signature : ∃ sig, verify x.principalPin x sig
  required : x.memoDigest ≠ Vector.replicate 32 0

/-- The authenticated checkpoint supplies the directory payment endpoint.
The billing signer is pinned separately, even for a global handle. -/
structure DirectoryEntry where
  recordSeq : Nat
  /-- The bytes returned by the checkpoint lookup. The 16-byte index is followed
  by four 384-byte polynomials and the 32-byte Pool5 owner root. -/
  paymentAddress : Vector UInt8 1584
  addressDigest : Bytes32
  owner : Bytes32
  leaseEra : Nat

structure DirectoryReview (verify : Bytes32 → NamedInvoice → Bytes → Prop)
    (checkpoint : Digest50 → Option DirectoryEntry) (key : Digest50)
    (pin owner : Bytes32) (floor era : Nat) (id : Bytes32)
    (x : NamedInvoice) (entry : DirectoryEntry) : Prop where
  reviewed : Reviewed verify key pin floor id x
  found : checkpoint key = some entry
  owns : entry.owner = owner
  live : era < entry.leaseEra
  fresh : x.minRecordSeq ≤ entry.recordSeq
  recipient : entry.addressDigest = x.addressDigest

section
variable {verify : Bytes32 → NamedInvoice → Bytes → Prop} {checkpoint : Digest50 → Option DirectoryEntry}
  {key : Digest50} {pin owner id : Bytes32} {floor era : Nat} {x : NamedInvoice} {entry : DirectoryEntry}

theorem directory_payment_current
    (ok : DirectoryReview verify checkpoint key pin owner floor era id x entry) :
    checkpoint x.nameKey = some entry ∧ floor ≤ entry.recordSeq ∧ x.addressDigest = entry.addressDigest :=
  ⟨ok.reviewed.name.symm ▸ ok.found, Nat.le_trans ok.reviewed.current ok.fresh, ok.recipient.symm⟩

/-- Once the payer advances the floor at rotation, even an authentic older
bill cannot authorize a payment using the pre-rotation directory entry. -/
theorem pre_rotation_record_refused (old : entry.recordSeq < floor) :
    ¬ DirectoryReview verify checkpoint key pin owner floor era id x entry :=
  fun ok => Nat.not_le_of_gt old (directory_payment_current ok).2.1
end

/-- The two endpoint tests in `compile_with_directory`, with the note opening
checked against the signed commitment. The address on the directory record
identifies the note owner. The escrow deposits to the box. -/
def checksEndpoint (e : DirectoryEntry) (x : NamedInvoice) (n : Note) : Bool :=
  decide (keccakNat e.paymentAddress.toList = Bytes.toNat x.addressDigest.toList ∧
    n.owner.flatMap le = e.paymentAddress.toList.drop 1552 ∧ cmBytes n = x.noteCm.toList)

private theorem owner_words_inj {a b : List (BitVec 64)}
    (eq : a.flatMap le = b.flatMap le) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons x xs =>
      simp only [List.flatMap_cons, List.flatMap_nil] at eq
      have bad := congrArg List.length eq
      simp only [List.length_nil, List.length_append, le_length] at bad
      omega
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil] at eq
      have bad := congrArg List.length eq
      simp only [List.length_nil, List.length_append, le_length] at bad
      omega
    | cons y ys =>
      simp only [List.flatMap_cons] at eq
      obtain ⟨head, tail⟩ := List.append_inj eq ((le_length x).trans (le_length y).symm)
      rw [le_inj head, ih tail]

/-- The endpoint checked for this bill fixes the owner of every opening of
the signed commitment, up to two distinct note blocks with the same digest. -/
theorem endpoint_owner {e : DirectoryEntry} {x : NamedInvoice} {n : Note}
    (shaped : n.Shaped) (ok : checksEndpoint e x n = true) :
    keccakNat e.paymentAddress.toList = Bytes.toNat x.addressDigest.toList ∧
    ∀ m : Note, m.Shaped → cmBytes m = x.noteCm.toList →
      m.owner.flatMap le = e.paymentAddress.toList.drop 1552 ∨
        (m.block ≠ n.block ∧ m.cm = n.cm) := by
  unfold checksEndpoint at ok
  obtain ⟨digest, owner, cm⟩ := of_decide_eq_true ok
  refine ⟨digest, fun m valid opened => ?_⟩
  by_cases same : m.block = n.block
  · rw [Note.block_inj valid shaped same]
    exact .inl owner
  · exact .inr ⟨same, owner_words_inj (opened.trans cm.symm)⟩

#tooth wrong_address_owner_refused :
    ∀ (e : DirectoryEntry) (x : NamedInvoice) (n : Note),
      n.owner.flatMap le ≠ e.paymentAddress.toList.drop 1552 → checksEndpoint e x n = false := by
  intro e x n wrong
  simp [checksEndpoint, wrong]

#assert_std_axioms owner_words_inj endpoint_owner wrong_address_owner_refused

/-- The same discovery record that the ledger stores. -/
abbrev Record := DiscoveryRecord

/-- The initial state committed by the box address, including the memo. -/
structure BoxState where
  notes : Book.Dg
  note : Bytes32
  lamports : Nat
  fee : Nat
  memo : Bytes32

def NamedInvoice.state (x : NamedInvoice) : BoxState :=
  ⟨x.notes, x.noteCm, x.lamports, x.fee, x.memoDigest⟩

def NamedInvoice.box (x : NamedInvoice) (home : BoxState → Book.Dg) : ShieldedIntentOnboarding.Box :=
  ⟨home x.state, x.noteCm.toList, x.lamports, x.fee, x.memoDigest⟩

def Matches (b : BoxState) (r : Record) : Prop :=
  r.cm = b.note ∧ r.sealed = none ∧ keccakNat r.preimage = Bytes.toNat b.memo.toList

/-- The record gate after decoding and checking the note opening. A zero memo
keeps the legacy optional record convention. Swap metadata changes the opener. -/
def LandNote (b : BoxState) (cm : Bytes32) (r : Option Record) : Prop :=
  cm = b.note ∧ ((b.memo = Vector.replicate 32 0 ∧ ∀ a, r = some a → a.cm = b.note) ∨
    ∃ a, r = some a ∧ Matches b a)

/-- The weakened gate checks a record only when supplied. -/
def Unbound (b : BoxState) (cm : Bytes32) (r : Option Record) : Prop :=
  cm = b.note ∧ ∀ a, r = some a → Matches b a

#tooth tooth_unbound_landnote_record_strips_recipient_discovery :
    ∀ b : BoxState, b.memo ≠ Vector.replicate 32 0 →
      Unbound b b.note none ∧ ¬ LandNote b b.note none := by
  intro b bound
  exact ⟨⟨rfl, fun _ e => by cases e⟩, fun h => h.2.elim
    (fun z => bound z.1) (fun ⟨_, e, _⟩ => by cases e)⟩

theorem same_record {b : BoxState} {r s : Record} (hr : Matches b r) (hs : Matches b s) :
    r = s ∨ Clash [r.preimage] [s.preimage] := by
  refine (same_or List.mem_cons_self List.mem_cons_self (hr.2.2.trans hs.2.2.symm)).imp_left ?_
  intro h
  unfold DiscoveryRecord.preimage at h
  obtain ⟨-, h⟩ := List.append_inj h rfl
  obtain ⟨-, h⟩ := List.append_inj h rfl
  obtain ⟨k, m⟩ := List.append_inj h (by simp)
  have kc := Dreggference.Tactics.vector_eq_of_toList_eq k
  have mc := Dreggference.Tactics.vector_eq_of_toList_eq m
  have cm := hr.1.trans hs.1.symm
  have se := hr.2.1.trans hs.2.1.symm
  cases r; cases s
  simp only at kc mc cm se
  rw [kc, mc, cm, se]

theorem Matches.land {b : BoxState} {r : Record} (ok : Matches b r) : LandNote b b.note (some r) :=
  ⟨rfl, .inr ⟨r, rfl, ok⟩⟩

/-- A named landing checks the record with the same fields that the box reads. -/
theorem landNote_accepts {x : NamedInvoice} {home : BoxState → Book.Dg} {sent : Option Record}
    (land : LandNote x.state x.noteCm sent) : (x.box home).accepts sent := by
  rcases land.2 with ⟨zero, check⟩ | ⟨r, hr, cm, regular, digest⟩
  · exact .inl ⟨zero, fun a h => congrArg Vector.toList (check a h)⟩
  · exact .inr ⟨r, hr, congrArg Vector.toList cm, regular, digest⟩

/-- Every successful landing from a named box publishes the matching
frame at the index of the new note. This includes unsolicited relays. -/
theorem landing_publishes_record
    {Q : Asked} {d : Nat} {scope : List PanZk.Pool.NoteLedger.Word} {x : NamedInvoice}
    {home : BoxState → Book.Dg} {S T : Boxed} {incoming : Nat} {wanted : Record} (required : x.memoDigest ≠ Vector.replicate 32 0)
    (original : Matches x.state wanted) (step : Lands Q d scope (x.box home) incoming 1 S T) :
    (∃ r, T.published = S.published ++ [(S.notes.made.length, r)] ∧
      Matches x.state r ∧ LandNote x.state x.noteCm (some r)) ∧
    ∀ r, T.published[S.published.length]? = some (S.notes.made.length, r) →
      r = wanted ∨ Clash [r.preimage] [wanted.preimage] := by
  cases step with
  | land _ _ _ _ _ _ _ _ _ _ sent publication =>
    rcases publication with z | ⟨r, rfl, cm, ordinary, digest⟩
    · exact absurd z.1 required
    have matchesRecord : Matches x.state r :=
      ⟨Dreggference.Tactics.vector_eq_of_toList_eq cm, ordinary, digest⟩
    refine ⟨⟨r, rfl, matchesRecord, matchesRecord.land⟩, fun sent read => ?_⟩
    have stored : (S.published ++ [(S.notes.made.length, r)])[S.published.length]? =
        some (S.notes.made.length, sent) := read
    rw [List.getElem?_concat_length] at stored
    obtain rfl := (Prod.mk.inj (Option.some.inj stored)).2
    exact same_record matchesRecord original

/-- A replacement presented for this payment must itself have been issued for the
pinned principal and payment id. Even an unsigned relayer spending the funded address
must publish the exact regular record, up to a box address or memo hash collision. -/
theorem reviewed_landing_agrees
    {verify : Bytes32 → NamedInvoice → Bytes → Prop} {issued : Bytes32 → NamedInvoice → Prop}
    {key : Digest50} {pin id : Bytes32} {floor : Nat} {shown : NamedInvoice}
    (review : Reviewed verify key pin floor id shown)
    (authentic : ∀ sig, verify pin shown sig → issued pin shown)
    {home : BoxState → Book.Dg} {b : BoxState} (funded : home b = home shown.state)
    {cm : Bytes32} {wanted : Record} {sent : Option Record}
    (original : Matches shown.state wanted) (land : LandNote b cm sent) :
    issued pin shown ∧ shown.nameKey = key ∧ shown.principalPin = pin ∧ shown.nullifier = id ∧
      ((b = shown.state ∧ cm = shown.noteCm ∧ sent = some wanted) ∨
      (b ≠ shown.state ∧ home b = home shown.state) ∨
      ∃ r, sent = some r ∧ Clash [r.preimage] [wanted.preimage]) := by
  obtain ⟨sig, ok⟩ := review.signature
  rw [review.signer] at ok
  refine ⟨authentic sig ok, review.name, review.signer, review.payment, ?_⟩
  by_cases e : b = shown.state
  · subst b
    rcases land.2 with z | ⟨r, hr, valid⟩
    · exact absurd z.1 review.required
    rcases same_record valid original with rfl | clash
    · exact .inl ⟨rfl, land.1, hr⟩
    · exact .inr (.inr ⟨r, hr, clash⟩)
  · exact .inr (.inl ⟨e, funded⟩)

/-- The payment address is the 32-byte home widened to the vault's 50 bytes. -/
def NamedInvoice.deposit (x : NamedInvoice) (home : BoxState → Book.Dg) : Book.Invoice :=
  ⟨x.vaultScope, BitVec.ofNat 64 (x.lamports + x.fee), home x.state, x.back⟩

def NamedInvoice.planInput (x : NamedInvoice) (home : BoxState → Book.Dg) : Bytes :=
  planBytes x.noteCm.toList x.memoDigest.toList
    (raw (home x.state) ++ List.replicate 18 0) x.nullifier.toList

/-- Compilation checked at the escrow calldata offsets. The gate, domain,
destination vault and refund address are fixed before funding. -/
structure Compiled (H : Book.Comp) (pe : OrderEscrow.Params) (ctx : CallContext)
    (home : BoxState → Book.Dg) (x : NamedInvoice) : Prop where
  chain : ctx.block.chainId.toNat = x.srcChainId
  contract : ctx.recipient.toU256.toNat = Bytes.toNat x.escrow.toList
  gate : pe.gate = Bytes.toNat x.gate.toList
  origin : at_ ctx 18 = pe.origin
  target : at_ ctx 50 = pe.target
  native : x.token = Vector.replicate 20 0 ∧ at_ ctx 114 = 0 ∧ at_ ctx 162 = 0
  wei : amount ctx = x.amount
  from_ : maker ctx = Bytes.toNat x.payer.toList
  expiry : OrderEscrow.expiry ctx = x.expiry
  nullifier : nullifierOf ctx = x.nullifier.toList
  note : x.noteCm.toList = noteOf ctx
  nonce : nonceOf ctx = keccakNat (x.planInput home)
  fits : x.lamports + x.fee < 2 ^ 64
  invoice : Book.Names H (asks (cdRange ctx 18 376)) (x.deposit home)

/-- The nonce binds the escrow-facing plan, including the two note fields.
This comparison needs no injectivity assumption on box addresses. -/
theorem compiled_order_binds_plan {H : Book.Comp} {pe : OrderEscrow.Params}
    {ctx ctx' : CallContext} {home : BoxState → Book.Dg} {x y : NamedInvoice}
    (a : Compiled H pe ctx home x) (b : Compiled H pe ctx' home y)
    (same : orderId ctx = orderId ctx') :
    (x.noteCm = y.noteCm ∧ x.memoDigest = y.memoDigest ∧ home x.state = home y.state ∧
      x.nullifier = y.nullifier) ∨ Clash [cdRange ctx 4 390] [cdRange ctx' 4 390] ∨
      Clash [x.planInput home] [y.planInput home] := by
  rcases one_note_an_order same with ⟨_, _, nonce⟩ | clash
  · have h := one_plan_an_order (ctx := ctx)
      (note := x.noteCm.toList) (note' := y.noteCm.toList)
      (memo := x.memoDigest.toList) (memo' := y.memoDigest.toList)
      (account := raw (home x.state) ++ List.replicate 18 0)
      (account' := raw (home y.state) ++ List.replicate 18 0)
      (nf := x.nullifier.toList) (nf' := y.nullifier.toList)
      (by simp) (by simp) (by simp [raw_length]) a.nonce (nonce.trans b.nonce)
    rcases h with ⟨cm, memo, address, nf⟩ | clash
    · have eq := raw_inj (List.append_inj address (by rw [raw_length, raw_length])).1
      exact .inl ⟨Dreggference.Tactics.vector_eq_of_toList_eq cm,
        Dreggference.Tactics.vector_eq_of_toList_eq memo, eq, Dreggference.Tactics.vector_eq_of_toList_eq nf⟩
    · exact .inr (.inr clash)
  · exact .inr (.inl clash)

/-- Even two genuinely signed invoices cannot give the same escrow order
different landing instructions without a clash in the terms, nonce or box address. -/
theorem compiled_order_binds_box {H : Book.Comp} {pe : OrderEscrow.Params}
    {ctx ctx' : CallContext} {home : BoxState → Book.Dg} {x y : NamedInvoice}
    (a : Compiled H pe ctx home x) (b : Compiled H pe ctx' home y)
    (same : orderId ctx = orderId ctx') :
    (x.state = y.state ∧ x.notes = y.notes ∧ x.noteCm = y.noteCm ∧ x.memoDigest = y.memoDigest ∧
      x.lamports = y.lamports ∧ x.fee = y.fee ∧ home x.state = home y.state ∧ x.nullifier = y.nullifier) ∨
    (x.state ≠ y.state ∧ home x.state = home y.state) ∨
    Clash [cdRange ctx 4 390] [cdRange ctx' 4 390] ∨ Clash [x.planInput home] [y.planInput home] := by
  rcases compiled_order_binds_plan a b same with ⟨cm, memo, eq, nf⟩ | clash
  · by_cases state : x.state = y.state
    · exact .inl ⟨state, congrArg BoxState.notes state, cm, memo, congrArg BoxState.lamports state,
        congrArg BoxState.fee state, eq, nf⟩
    · exact .inr (.inl ⟨state, eq⟩)
  · exact .inr (.inr clash)

#assert_std_axioms compiled_order_binds_plan

/-- Fields the payer supplies to the cross-chain invoice compiler. The
directory authenticates the address digest. The recipient supplies the
note commitment and memo, which together determine the landing plan. -/
structure InvoiceRequest where
  nameKey : Digest50
  principalPin : Bytes32
  minRecordSeq : Nat
  srcChainId : Nat
  token : Bytes20
  amount : Nat
  expiry : Nat
  nullifier : Bytes32
  notes : Book.Dg
  lamports : Nat
  fee : Nat
  vaultScope : Book.Dg
  back : Book.Dg
  gate : Bytes20
  escrow : Bytes20
  payer : Bytes20

def NamedInvoice.request (x : NamedInvoice) : InvoiceRequest :=
  ⟨x.nameKey, x.principalPin, x.minRecordSeq, x.srcChainId, x.token, x.amount, x.expiry, x.nullifier,
    x.notes, x.lamports, x.fee, x.vaultScope, x.back, x.gate, x.escrow, x.payer⟩

def InvoiceRequest.complete (x : InvoiceRequest) (addressDigest note memo : Bytes32) : NamedInvoice :=
  ⟨x.nameKey, x.principalPin, x.minRecordSeq, addressDigest, x.srcChainId, x.token, x.amount,
    note, memo, x.expiry, x.nullifier, x.notes, x.lamports, x.fee, x.vaultScope, x.back, x.gate,
    x.escrow, x.payer⟩

/-- Changing just the address digest preserves both the payer's request and
the compiled escrow order. A review at the original checkpoint rejects it. -/
#tooth endpoint_replacement_refused_at_checkpoint :
    ∀ {verify : Bytes32 → NamedInvoice → Bytes → Prop} {checkpoint : Digest50 → Option DirectoryEntry}
      {key : Digest50} {pin owner id : Bytes32} {floor era : Nat} {x : NamedInvoice} {entry : DirectoryEntry}
      {H : Book.Comp} {pe : OrderEscrow.Params} {ctx : CallContext} {home : BoxState → Book.Dg},
      DirectoryReview verify checkpoint key pin owner floor era id x entry → Compiled H pe ctx home x →
      ∀ digest : Bytes32, digest ≠ x.addressDigest →
        let y := { x with addressDigest := digest }
        y.request = x.request ∧ Compiled H pe ctx home y ∧
          ∀ other, ¬ DirectoryReview verify checkpoint key pin owner floor era id y other := by
  intro verify checkpoint key pin owner id floor era x entry H pe ctx home ok plan digest ne y
  refine ⟨rfl, ⟨plan.chain, plan.contract, plan.gate, plan.origin, plan.target, plan.native, plan.wei,
    plan.from_, plan.expiry, plan.nullifier, plan.note, plan.nonce, plan.fits, plan.invoice⟩, ?_⟩
  intro other changed
  have same := Option.some.inj (changed.found.symm.trans ok.found)
  exact ne (changed.recipient.symm.trans ((congrArg DirectoryEntry.addressDigest same).trans ok.recipient))

#assert_std_axioms endpoint_replacement_refused_at_checkpoint

/-- For one approved request, directory checkpoint and funded escrow order,
the presented invoice fields agree unless the terms or plan hashes clash.
The owner conclusion exposes a conflicting note opening. The landing
conclusion also exposes a box address alias or a record hash clash.
The issuer may have signed multiple invoices. -/
theorem named_invoice_prevents_recipient_and_memo_substitution
    {verify : Bytes32 → NamedInvoice → Bytes → Prop} {issued : Bytes32 → NamedInvoice → Prop}
    {checkpoint : Digest50 → Option DirectoryEntry} {key : Digest50}
    {pin owner id : Bytes32} {floor era : Nat} {expected : InvoiceRequest}
    {bill shown : NamedInvoice} {original entry : DirectoryEntry}
    (a : DirectoryReview verify checkpoint key pin owner floor era id bill original)
    (b : DirectoryReview verify checkpoint key pin owner floor era id shown entry)
    {issuedNote : Note} (wellFormed : issuedNote.Shaped) (endpoint : checksEndpoint original bill issuedNote = true)
    (approved : bill.request = expected) (checked : shown.request = expected)
    (authentic : ∀ sig, verify pin shown sig → issued pin shown)
    {H : Book.Comp} {pe : OrderEscrow.Params} {ctx ctx' : CallContext} {home : BoxState → Book.Dg}
    (plan : Compiled H pe ctx home bill) (presented : Compiled H pe ctx' home shown)
    (same : orderId ctx = orderId ctx')
    {box : BoxState} (funded : home box = home bill.state)
    {cm : Bytes32} {wanted : Record} {sent : Option Record}
    (wantedRecord : Matches bill.state wanted) (land : LandNote box cm sent) :
    Clash [cdRange ctx 4 390] [cdRange ctx' 4 390] ∨ Clash [bill.planInput home] [shown.planInput home] ∨
    (shown = bill ∧
      keccakNat original.paymentAddress.toList = Bytes.toNat shown.addressDigest.toList ∧
      (∀ m : Note, m.Shaped → cmBytes m = shown.noteCm.toList →
        m.owner.flatMap le = original.paymentAddress.toList.drop 1552 ∨
          (m.block ≠ issuedNote.block ∧ m.cm = issuedNote.cm)) ∧
      issued pin shown ∧ shown.nameKey = key ∧ shown.principalPin = pin ∧ shown.nullifier = id ∧
      ((box = bill.state ∧ cm = bill.noteCm ∧ sent = some wanted) ∨
      (box ≠ bill.state ∧ home box = home bill.state) ∨
      ∃ r, sent = some r ∧ Clash [r.preimage] [wanted.preimage])) := by
  rcases compiled_order_binds_plan plan presented same with ⟨note, memo, _⟩ | clash | clash
  · have found := Option.some.inj (b.found.symm.trans a.found)
    have address : shown.addressDigest = bill.addressDigest :=
      b.recipient.symm.trans ((congrArg DirectoryEntry.addressDigest found).trans a.recipient)
    have eq : shown = bill := by
      change shown.request.complete shown.addressDigest shown.noteCm shown.memoDigest =
        bill.request.complete bill.addressDigest bill.noteCm bill.memoDigest
      rw [checked, approved, address, note, memo]
    subst shown
    obtain ⟨digest, owners⟩ := endpoint_owner wellFormed endpoint
    exact .inr (.inr ⟨rfl, digest, owners, reviewed_landing_agrees b.reviewed authentic funded wantedRecord land⟩)
  · exact .inl clash
  · exact .inr (.inl clash)

/-- The escrow closes before paying. Tracking the recipient's calls proves
final closure and excludes replay. The solver gets the signed amount
only for a deposit to the signed box. In every good ledger with that balance
the authenticated record lets the note land unspent. A refund to the maker
excludes a fill in every continuation of the same vault. -/
theorem named_crosschain_fill_atomic_or_refund
    {pg : WhirOrderGate.Params} {pe : OrderEscrow.Params} {ctx c : CallContext}
    {w₀ w w' : World} {log : List CallContext} {v a : Book.Desk'}
    {bank : Nat → Nat → Option Entry} {said : Book.Dg → Bytes} {H : Book.Comp} {q : Book.Asked}
    {M : Type} {N : Book.Native M} {vault here : Book.Dg} {home : BoxState → Book.Dg}
    {verify : Bytes32 → NamedInvoice → Bytes → Prop} {key : Digest50} {pin id : Bytes32}
    {floor : Nat} {x : NamedInvoice} {r : Record}
    (review : Reviewed verify key pin floor id x) (plan : Compiled H pe ctx home x)
    (record : Matches x.state r)
    (o : OrderEscrow.Outcome pe ctx w w') (was : slot ctx w (orderId ctx) = 1)
    (dep : Deployed pg ctx w pe.gate) (hG : c.recipient = (Nat.toU256 pe.gate).toAddress)
    (new : ∀ k, slot c w₀ k = 0) (hist : Calls pg c w₀ log w)
    (means : Means pg pe v.records bank log) (tm : Terms said v.records)
    (op : Book.Opened a) (desk : Book.Then H q N vault here (fun k => asks (said k)) (Book.program H) a v)
    (hashed : Book.ChainIn H q Book.Dg.zero (x.deposit home).blocks)
    {Q : Asked} {d : Nat} {scope : List PanZk.Pool.NoteLedger.Word} {n : Note}
    (shaped : n.Shaped) (asked : Q note5Tag n.block) (native : n.asset = List.replicate 4 0#64)
    (named : cmBytes n = x.noteCm.toList) (worth : n.amount.toNat = x.lamports) :
    Broke pe bank said log ctx ∨ Book.Broken H q ∨
    ∃ (w1 : World) (k : Book.Dg), slot ctx w1 (orderId ctx) = 2 ∧ (Callbacks pe ctx w w' → PaidOnce pe ctx w w') ∧ Bytes.toNat (raw k) = orderId ctx ∧
      ((∃ p t j, Ran ctx false w1 w' (payee ctx) x.amount [] [] ∧
          payee ctx = Bytes.toNat ((raw p).take 20) ∧ (k, .filled p t j) ∈ v.records ∧
          (j, x.deposit home) ∈ v.made ∧ v.v.deposits[j]? = some (x.back, x.lamports + x.fee) ∧
          LandNote x.state x.noteCm (some r) ∧ ¬ LandNote x.state x.noteCm none ∧
          (x.deposit home).to = (x.box home).address ∧
          (∀ z, Book.Then H q N vault here (fun k => asks (said k)) (Book.program H) v z →
            j < z.v.inbox → ∀ S : Boxed, PanZk.Pool.NoteLedger.Good Q d scope S.notes → S.notes.made.length < 4 ^ d →
            (x.vaultScope, j) ∉ S.credited →
            Credits z (x.deposit home) j (x.box home) S (S.credit (x.deposit home) j) ∧
            ∃ L, Lands Q d scope (x.box home) 0 1 (S.credit (x.deposit home) j)
                { S.credit (x.deposit home) j with has := S.has, notes := L, published := S.publish (some r) } ∧
              Landed Q d scope (x.box home) (x.lamports + x.fee) 1 S
                { S.credit (x.deposit home) j with has := S.has, notes := L, published := S.publish (some r) } ∧
              L.made[S.notes.made.length]? = some n ∧ cmBytes n = x.noteCm.toList ∧
              S.notes.made.length ∉ L.used ∧ Retained d L ∧
              PanZk.Pool.Pool5Spend.QuadMemberAt d (PanZk.Pool.Pool5Spend.pool5Root d (leavesOf L.made)) n.cm S.notes.made.length)) ∨
        ∃ t, Ran ctx false w1 w' (Bytes.toNat x.payer.toList) x.amount [] [] ∧ (k, .expired t) ∈ v.records ∧
          ∀ v', Book.Then H q N vault here (fun k => asks (said k)) (Book.program H) v v' →
            ∀ p t' j, (k, .filled p t' j) ∉ v'.records) := by
  have takes : (x.deposit home).amount.toNat = x.lamports + x.fee := by
    simp only [NamedInvoice.deposit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt plan.fits]
  have land : LandNote x.state x.noteCm (some r) := record.land
  have h := keyless_box_onboarding (b := x.box home) (d := d) (scope := scope)
    o was dep hG new hist means tm op desk plan.invoice hashed plan.note rfl takes shaped asked native named worth
    (sent := some r) (landNote_accepts land)
  rw [takes, plan.wei, plan.from_, ← plan.note] at h
  refine h.imp_right (Or.imp_right ?_)
  rintro ⟨w1, k, closed, once, order, ⟨p, t, j, paid, py, mem, made, dp, lands⟩ | back⟩
  · exact ⟨w1, k, closed, once, order, .inl ⟨p, t, j, paid, py, mem, made, dp,
      land,
      (tooth_unbound_landnote_record_strips_recipient_discovery x.state review.required).2, lands⟩⟩
  · exact ⟨w1, k, closed, once, order, .inr back⟩

#assert_std_axioms Matches.land reviewed_landing_agrees landNote_accepts directory_payment_current pre_rotation_record_refused landing_publishes_record
#assert_std_axioms tooth_unbound_landnote_record_strips_recipient_discovery same_record compiled_order_binds_box
  named_invoice_prevents_recipient_and_memo_substitution named_crosschain_fill_atomic_or_refund

end Dreggference.NamedCrosschainInvoice

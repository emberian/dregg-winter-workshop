import PanZk.Bushel.CapGraph
import PanZk.Bushel.ResultCharge
import Dsig.Emit.TurboShake
import Dsig.CallTree.Authorization

/-!
One agent hop filled by a three-hop dsig-calltree receipt. The pending
form fixes every public action field, all three pins and the XMSS key.
The signed policy request commits to the entire pending form digest.
The derived 16-byte call ID serves as a routing check only.
A valid receipt may be observed without debiting. Only an authorized
refund can accompany a debit, at the exact verified amount.

The composition assumes the caller has authenticated the pending form
and current boundary (including cumulative spend). It models one host
decision, without proving journal selection, replay protection, the Rust
codec, underlying proof systems, or any external money movement.
-/
namespace PanZk.Bushel.AgentContinuation.CallTree

open Dsig
set_option autoImplicit false

abbrev Bytes := List UInt8
abbrev CallId := Dsig.CallTree.Authorization.CallId
abbrev PublicAction := Dsig.CallTree.Authorization.PublicAction

structure TrustedPins where
  json : Vector UInt8 32
  policy : Vector UInt8 32
  manifest : Vector UInt8 32

structure XmssPublicKey where
  seed : Vector UInt8 16
  root : Vector UInt8 16
  tree : BitVec 64

structure Spec where
  pins : TrustedPins
  signer : XmssPublicKey
  action : PublicAction

private def frame (bs : Bytes) : Bytes :=
  (List.range 8).map (fun i => ((bs.length >>> (8 * i)) % 256).toUInt8) ++ bs

/-- The one-part case of dsig-field's digest50_framed. -/
private def digest (label : String) (payload : Bytes) : Digest50 :=
  Digest50.ofLeBytes
    (Emit.turboShake256List (frame label.toUTF8.data.toList ++ frame payload) 0x1f 50)

def callId (context : Digest50) : CallId :=
  let d := digest "bushel.agent.tool.calltree.id.v1" context.toLeBytes
  Vector.ofFn fun i => d.byte i.val

def output (receipt : Bytes) : Digest50 :=
  digest "bushel.agent.tool.out.calltree.v1" receipt

/- Paired with the native form_id_agrees_with_lean test. -/
#guard callId (0#400) =
  #v[146, 158, 183, 74, 99, 226, 243, 241, 203, 114, 50, 66, 10, 3, 5, 38]

/-- The native verifier validates a receipt under exact expected inputs.
The parser for the full 50-byte form commitment reads the signed hop-2
policy request from the receipt alone. It takes no expected form as
input and returns none for an absent or malformed field. The fill
checker abstracts both the membrane proof and the form-specific hole
predicate with required accept word one. -/
structure Checks (K P : Type) where
  formDigest : Form Digest50 Spec K → Digest50
  receiptId : Bytes → Option CallId
  signedPolicyForm : Bytes → Option Digest50
  verifyReceipt : TrustedPins → XmssPublicKey → PublicAction → Bytes → Bool
  write : Digest50 → Nat × Nat → Digest50 → Digest50
  fillVerifies : K → FillStmt Digest50 K → P → Bool

variable {K P : Type} (c : Checks K P) (caps : CapSys) (spent : Nat)

private def principal (a : Nat) : PrincipalId := BitVec.ofNat 64 a
private def target (t : Nat × Nat) : Target := ⟨BitVec.ofNat 64 t.1, ObjectName.index (BitVec.ofNat 64 t.2)⟩

/-- Reject out-of-range indices before projecting the Nat model onto
the native identifiers. A positive debit bounded by the remaining
slice is equivalent to the host's cumulative spending check. -/
private def invoke (owner slot : Nat) (t : Nat × Nat) (op : Nat) : Option Grant :=
  if (principal owner).toNat = owner ∧ (target t).bushelId.toNat = t.1 ∧
      (target t).instanceId.toNat = t.2 then
    (caps.invokeViaSlot (principal owner) slot (target t) op).map fun g =>
      ⟨g.cap.toNat - spent, g.expiryEra.toNat, g.caveats.length⟩
  else none

def verifyTool (spec : Spec) (ctx : Digest50) (r : Bytes) : Bool :=
  decide (c.signedPolicyForm r = some ctx) &&
    (decide (c.receiptId r = some (callId ctx)) &&
     c.verifyReceipt spec.pins spec.signer spec.action r)

def world : World Digest50 Spec Bytes K P where
  formDigest := c.formDigest
  toolVerifies := verifyTool c
  output := output
  write := c.write
  fillVerifies := c.fillVerifies
  invoke := invoke caps spent

/-- The receipt determines the public action before the form's price
can apply. Webhooks and zero amounts have no payable alternative. -/
def tariff (spec : Spec) (_ : Digest50) : Option Nat :=
  if spec.action.kind = .refund ∧ 0 < spec.action.amount.toNat then
    some spec.action.amount.toNat
  else none

variable [DecidableEq K] (f : Form Digest50 Spec K) (r : Bytes)
  (act : Option (FillStmt Digest50 K × P)) (now : Nat) {o : Outcome Digest50}

private def finish (w : World Digest50 Spec Bytes K P) : Option (Outcome Digest50) :=
  match act with
  | none => resume w f r none now
  | some a => pricedResume w f tariff r a now

def accept : Option (Outcome Digest50) :=
  finish f r act now (world c caps spent)

theorem resumed (ok : accept c caps spent f r act now = some o) :
    resume (world c caps spent) f r act now = some o := by
  cases act with
  | none => exact ok
  | some a => exact ((pricedResume_iff _ _ _).mp ok).1

theorem receipt_checked (ok : accept c caps spent f r act now = some o) :
    c.signedPolicyForm r = some (c.formDigest f) ∧
    c.receiptId r = some (callId (c.formDigest f)) ∧
    c.verifyReceipt f.spec.pins f.spec.signer f.spec.action r = true ∧
    o.cMembrane = f.cMembrane ∧ o.heap = c.write f.heap f.cell (output r) := by
  have inner := resumed c caps spent f r act now ok
  have tool := resume_tool_verified _ _ inner
  simp only [world, verifyTool, Bool.and_eq_true, decide_eq_true_eq] at tool
  exact ⟨tool.1, tool.2.1, tool.2.2, resume_boundary_determined _ _ inner⟩

/-- The same receipt cannot resume two distinct form digests, even
across changes of host state, time, or paid versus observational use.
This uses only deterministic parsing of the full policy field. No
collision assumption on the short routing ID or signature is needed. -/
theorem unique_form_digest (ok : accept c caps spent f r act now = some o)
    {caps₂ : CapSys} {spent₂ now₂ : Nat} {f₂ : Form Digest50 Spec K}
    {act₂ : Option (FillStmt Digest50 K × P)} {o₂ : Outcome Digest50}
    (ok₂ : accept c caps₂ spent₂ f₂ r act₂ now₂ = some o₂) :
    c.formDigest f = c.formDigest f₂ := by
  have first := (receipt_checked c caps spent f r act now ok).1
  have second := (receipt_checked c caps₂ spent₂ f₂ r act₂ now₂ ok₂).1
  exact Option.some.inj (first.symm.trans second)

theorem different_form_refused (ok : accept c caps spent f r act now = some o)
    (caps₂ : CapSys) (spent₂ now₂ : Nat) (f₂ : Form Digest50 Spec K)
    (act₂ : Option (FillStmt Digest50 K × P)) (different : c.formDigest f ≠ c.formDigest f₂) :
    accept c caps₂ spent₂ f₂ r act₂ now₂ = none := by
  cases second : accept c caps₂ spent₂ f₂ r act₂ now₂ with
  | none => rfl
  | some _ => exact (different (unique_form_digest c caps spent f r act now ok second)).elim

open Dsig.CallTree.Authorization

variable (Authenticated : TrustedPins → XmssPublicKey → Digest50 → Bytes → Decoded → Prop)

/-- The verifier boundary. The caller supplies a decoding relation for
the *same* receipt bytes under the three pinned hashes and signer. We
assume this decoding authenticates the XMSS header, its commitment to
the policy request carrying the full form digest, and canonical clear
fields, and that successful native verification supplies the premises
of Authorized (including the private descriptor witness). Neither a
signature nor the byte-class table alone proves extraction of values.

It is said of one receipt, the one a theorem holds. Of every receipt the
native verifier would accept it would be false: the receipt carries a
succinct proof of the private layer, and accepted proofs of statements
with no witness exist whether or not anyone finds one.

The 16-byte call ID does not imply equality of the full form digests. -/
def VerifierSound (receipt : Bytes) : Prop :=
  ∀ pins signer action context id,
    c.signedPolicyForm receipt = some context →
    c.receiptId receipt = some id → c.verifyReceipt pins signer action receipt = true →
    ∃ d, Authenticated pins signer context receipt d ∧ Authorized action id d

/-- A result cell receives the digest of the very receipt that entails
the policy automaton, JSON run, segment openings and outbound template,
assuming `VerifierSound` at that receipt. No Lean instance of that
hypothesis exists. -/
theorem authorized_write (sound : VerifierSound c Authenticated r)
    (ok : accept c caps spent f r act now = some o) :
    (∃ d, Authenticated f.spec.pins f.spec.signer (c.formDigest f) r d ∧
      Consequence f.spec.action (callId (c.formDigest f)) d) ∧
    o.cMembrane = f.cMembrane ∧ o.heap = c.write f.heap f.cell (output r) := by
  obtain ⟨context, id, verified, post⟩ := receipt_checked c caps spent f r act now ok
  obtain ⟨d, signed, policy⟩ := sound _ _ _ _ _ context id verified
  exact ⟨⟨d, signed, authorized_sound policy⟩, post⟩

theorem observation (ok : accept c caps spent f r none now = some o) :
    o.debit = 0 ∧ o.asset = none :=
  resume_no_action_moves_nothing _ _ (resumed c caps spent f r none now ok)

variable (a : FillStmt Digest50 K × P)

theorem exact_refund (ok : accept c caps spent f r (some a) now = some o) :
    f.spec.action.kind = .refund ∧ 0 < o.debit ∧ o.debit = f.spec.action.amount.toNat := by
  have price := ((pricedResume_iff (world c caps spent) f tariff).mp ok).2
  unfold tariff at price
  split at price
  · rename_i cond
    exact ⟨cond.1, Option.some.inj price ▸ cond.2, (Option.some.inj price).symm⟩
  · cases price

/-- The price guard both refuses every different debit and keeps every
otherwise valid refund at its exact positive public amount. -/
theorem paid_iff :
    accept c caps spent f r (some a) now = some o ↔
      resume (world c caps spent) f r (some a) now = some o ∧
      f.spec.action.kind = .refund ∧ 0 < o.debit ∧ o.debit = f.spec.action.amount.toNat := by
  constructor
  · exact fun ok => ⟨resumed c caps spent f r (some a) now ok, exact_refund c caps spent f r now a ok⟩
  · rintro ⟨ok, kind, positive, debit⟩
    apply (pricedResume_iff (world c caps spent) f tariff).mpr
    refine ⟨ok, ?_⟩
    rw [debit] at positive ⊢
    simp [tariff, kind, positive]

theorem webhook_observation_only
    (webhook : f.spec.action.kind = .webhook)
    (ok : accept c caps spent f r act now = some o) :
    act = none ∧ o.debit = 0 ∧ o.asset = none := by
  cases act with
  | none => exact ⟨rfl, observation c caps spent f r now ok⟩
  | some a =>
    have refund := (exact_refund c caps spent f r now a ok).1
    rw [webhook] at refund
    cases refund

theorem confined (ok : accept c caps spent f r (some a) now = some o) :
    ∃ (b : Bounds) (g : AuthGrant) (t : Target) (vk : K),
      f.bounds = some b ∧ f.membrane = some vk ∧ a.1.vk = vk ∧
      a.1.cMembrane = f.cMembrane ∧ c.fillVerifies vk a.1 a.2 = true ∧
      a.1.accept = 1 ∧ a.1.debit = o.debit ∧
      g.holder.toNat = f.owner ∧ (t.bushelId.toNat, t.instanceId.toNat) = b.target ∧
      caps.invokeViaSlot g.holder b.slot t b.op = some g ∧
      g.scope.covers t = true ∧ g.permits b.op = true ∧ g.caveats = [] ∧
      now ≤ g.expiryEra.toNat ∧ spent + o.debit ≤ g.cap.toNat ∧
      o.debit ≤ b.maxSpend ∧ o.asset = some b.asset := by
  have positive := (exact_refund c caps spent f r now a ok).2.1
  obtain ⟨vk, b, grant, hv, hb, key, mem, valid, yes, via, debit, lim, room, live, bare, asset⟩ :=
    resume_action_confined _ _ (resumed c caps spent f r (some a) now ok)
  change invoke caps spent f.owner b.slot b.target b.op = some grant at via
  unfold invoke at via
  split at via
  · rename_i ids
    obtain ⟨g, active, rfl⟩ := Option.map_eq_some_iff.mp via
    obtain ⟨_, _, _, holder, permits, covers⟩ := CapSys.invokeViaSlot_eq_some _ _ _ _ _ _ active
    refine ⟨b, g, target b.target, vk, hb, hv, key, mem, valid, yes, debit.symm,
      by rw [holder]; exact ids.1, Prod.ext ids.2.1 ids.2.2, by rw [holder]; exact active,
      covers, permits, List.length_eq_zero_iff.mp bare, live, ?_, lim, asset⟩
    change o.debit ≤ g.cap.toNat - spent at room
    omega
  · cases via

/-- A charge accepted at this hop is exactly the DSIG policy amount,
also bounded by the live capability's remaining slice (see confined).
The decoded recipient and charge identifier are the ones preauthorized.
Conditional on `VerifierSound` at the receipt, which nothing in Lean
instantiates. -/
theorem paid_amount (sound : VerifierSound c Authenticated r)
    (ok : accept c caps spent f r (some a) now = some o) :
    ∃ d, Authenticated f.spec.pins f.spec.signer (c.formDigest f) r d ∧
      Consequence f.spec.action (callId (c.formDigest f)) d ∧
      f.spec.action.kind = .refund ∧ f.spec.action.recipient = d.fields.customer ∧
      f.spec.action.charge = d.fields.charge ∧
      o.debit = min d.fields.amount.toNat d.cap ∧ 0 < o.debit ∧ o.debit < 2 ^ 24 := by
  obtain ⟨⟨d, signed, policy⟩, _⟩ :=
    authorized_write c caps spent f r (some a) now Authenticated sound ok
  obtain ⟨refund, positive, amount⟩ := exact_refund c caps spent f r now a ok
  have price := amount.trans policy.exactAmount
  refine ⟨d, signed, policy, refund, policy.recipient, policy.charge, price, positive, ?_⟩
  rw [price]
  exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) policy.capBound

/-! ## Reuse of immutable evidence

The certificate is indexed by the exact owner-authenticated form and
the exact bytes. A routing ID or map key alone cannot satisfy these
indices. Proofs are erased.
The host must protect this invariant or verify the receipt again. No
result of checking the owner, era, membrane or capability is parked.
-/

structure Parked (checks : Checks K P) (form : Form Digest50 Spec K) (bytes : Bytes) where
  result : Digest50
  verified : verifyTool checks form.spec (checks.formDigest form) bytes = true
  hashed : result = output bytes

def park : Option (Parked c f r) :=
  if ok : verifyTool c f.spec (c.formDigest f) r = true then
    some ⟨output r, ok, rfl⟩
  else none

omit [DecidableEq K] in
/-- Parking captures just the static tool check. Liveness belongs to resume. -/
theorem park_iff :
    (∃ cert, park c f r = some cert) ↔ verifyTool c f.spec (c.formDigest f) r = true := by
  unfold park
  split <;> simp_all

/-- Equality of deterministic receipt checks across a restart. All
other state, including the membrane verifier and the cell writer, may
change. A verifier upgrade needs fresh certification unless these fixed
checks are known to agree. -/
structure SameVerifier (old current : Checks K P) : Prop where
  form : old.formDigest = current.formDigest
  context : old.signedPolicyForm = current.signedPolicyForm
  route : old.receiptId = current.receiptId
  proof : old.verifyReceipt = current.verifyReceipt

/-- The current host checks the pending object, current owner and
authorization for this exact action at this era. This predicate may
change independently of whether the evidence has been parked. -/
abbrev Consent (K P : Type) :=
  Form Digest50 Spec K → Bytes → Option (FillStmt Digest50 K × P) → Nat → Bool

variable (consent : Consent K P) {old : Checks K P}

def fresh : Option (Outcome Digest50) :=
  if consent f r act now then accept c caps spent f r act now else none

/-- The substitutions are local to a single typed use of this certificate.
The live world supplies every other function to the original resume rule. -/
def reuse (cert : Parked old f r) (_same : SameVerifier old c) : Option (Outcome Digest50) :=
  if consent f r act now then
    finish f r act now { world c caps spent with
      toolVerifies := fun _ _ _ => true
      output := fun _ => cert.result }
  else none

/-- Both outcomes and refusals agree, for *any* new action (including
none), current consent policy, era, meter and capability table. -/
theorem reuse_eq_fresh (cert : Parked old f r) (same : SameVerifier old c) :
    reuse c caps spent f r act now consent cert same = fresh c caps spent f r act now consent := by
  have valid := cert.verified
  unfold verifyTool at valid
  rw [same.form, same.context, same.route, same.proof] at valid
  change verifyTool c f.spec (c.formDigest f) r = true at valid
  cases act <;>
    simp only [reuse, fresh, accept, finish, pricedResume, resume, actionDebit, world, valid,
      cert.hashed] <;> rfl

/-- A successful observation actually produces a usable certificate.
No agreement between the old and new dynamic authorization is required. -/
theorem reuse_after_observation
    {initialCaps : CapSys} {initialSpent initialTime : Nat} {initialConsent : Consent K P}
    (observed : fresh old initialCaps initialSpent f r none initialTime initialConsent = some o)
    (same : SameVerifier old c) :
    ∃ cert, park old f r = some cert ∧
      reuse c caps spent f r act now consent cert same = fresh c caps spent f r act now consent := by
  unfold fresh at observed
  split at observed
  · have verified := resume_tool_verified _ _ (resumed _ _ _ _ _ _ _ observed)
    obtain ⟨cert, saved⟩ := (park_iff old f r).mpr verified
    exact ⟨cert, saved, reuse_eq_fresh c caps spent f r act now consent cert same⟩
  · cases observed

/-- The certificate by itself grants no authority to act. -/
theorem reuse_requires_current_authority (cert : Parked old f r) (same : SameVerifier old c)
    (ok : reuse c caps spent f r act now consent cert same = some o) :
    consent f r act now = true ∧ accept c caps spent f r act now = some o := by
  rw [reuse_eq_fresh] at ok
  unfold fresh at ok
  split at ok
  · exact ⟨by assumption, ok⟩
  · cases ok

#assert_std_axioms resumed receipt_checked unique_form_digest different_form_refused
  authorized_write observation exact_refund paid_iff webhook_observation_only confined paid_amount
  park_iff reuse_eq_fresh reuse_after_observation reuse_requires_current_authority

/-! ## From the buyer's portable DRGFIAC1 notice to an observation

The browser authenticates the whole file against a separately obtained
digest before asking the DSIG verifier. We start after canonical decoding
of that file. The issuer comes from the receipt, so none of the following
establishes its provenance or attests a ledger transition. -/

namespace Notice

structure Header where
  context : Digest50
  charge : Vector UInt8 32
  recipient : Vector UInt8 32
  amount : BitVec 64

private def digit (n : Nat) : UInt8 :=
  if n < 10 then (48 + n).toUInt8 else (87 + n).toUInt8

def hex (xs : Bytes) : Bytes :=
  xs.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)]

private theorem digit_inj {a b : Nat} (ha : a < 16) (hb : b < 16)
    (h : digit a = digit b) : a = b := by
  unfold digit at h
  split at h <;> split at h <;>
    have h := congrArg UInt8.toNat h <;> simp at h <;> omega

private theorem hex_inj {xs ys : Bytes} (h : hex xs = hex ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [hex]
  | cons x xs ih =>
    cases ys with
    | nil => simp [hex] at h
    | cons y ys =>
      simp only [hex, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      have lx := x.toNat_lt
      have ly := y.toNat_lt
      have hi := digit_inj (by omega) (by omega) h.1
      have lo := digit_inj (by omega) (by omega) h.2.1
      have b : x = y := UInt8.toNat_inj.mp (by omega)
      rw [b, ih h.2.2]

def Header.action (h : Header) : PublicAction :=
  ⟨.webhook, h.amount, hex h.recipient.toList, hex h.charge.toList⟩

/-- Fixed descriptor pins with the manifest pin computed from the
header's amount and the singleton webhook kind. Both parsers operate
on the original receipt, independently of the proposed header. -/
structure Reader where
  pins : Nat → TrustedPins
  issuer : Bytes → Option XmssPublicKey
  clear : Bytes → Option Fields

variable (reader : Reader) (h : Header) (pk : XmssPublicKey)

def spec : Spec := ⟨reader.pins h.amount.toNat, pk, h.action⟩

/-- The raw amount check in notice::verify is separate from general
call-tree authorization, which permits clipping to a lower policy cap. -/
structure Checked : Prop where
  positive : 0 < h.amount.toNat
  bounded : h.amount.toNat < 2^24
  key : reader.issuer r = some pk
  verified : verifyTool c (spec reader h pk) h.context r = true
  raw : (reader.clear r).map Fields.amount = some h.amount

/-- Link the manifest pin and raw JSON parser to the authenticated DSIG
decoding. No assumption about the action fields or debit is required. -/
def Decodes : Prop :=
  ∀ n signer context bytes d,
    Authenticated (reader.pins n) signer context bytes d →
    reader.clear bytes = some d.fields ∧ d.cap = n ∧ d.kinds = .webhookOnly

omit [DecidableEq K] in
theorem exact_report (sound : VerifierSound c Authenticated r)
    (decode : Decodes Authenticated reader) (ok : Checked c r reader h pk) :
    ∃ d, Authenticated (reader.pins h.amount.toNat) pk h.context r d ∧
      Consequence h.action (callId h.context) d ∧
      reader.clear r = some d.fields ∧ d.kinds = .webhookOnly ∧
      0 < h.amount.toNat ∧ h.amount.toNat < 2^24 ∧
      d.fields.amount = h.amount ∧ d.fields.amount.toNat = d.cap ∧
      hex h.charge.toList = d.fields.charge ∧
      hex h.recipient.toList = d.fields.customer := by
  have hv := ok.verified
  simp only [verifyTool, spec, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨d, auth, allowed⟩ := sound _ _ _ _ _ hv.1 hv.2.1 hv.2.2
  obtain ⟨fields, cap, kind⟩ := decode _ _ _ _ _ auth
  have raw := ok.raw
  rw [fields, Option.map_some] at raw
  have eq := Option.some.inj raw
  have result := authorized_sound allowed
  exact ⟨d, auth, result, fields, kind, ok.positive, ok.bounded, eq,
    by rw [eq, cap], result.charge, result.recipient⟩

omit [DecidableEq K] in
/-- A receipt has just one accepted decoded header and issuer. No
collision assumption on the short call ID or the file digest is used. -/
theorem unique_header (sound : VerifierSound c Authenticated r)
    (decode : Decodes Authenticated reader) (ok : Checked c r reader h pk)
    {h' : Header} {pk' : XmssPublicKey} (ok' : Checked c r reader h' pk') :
    h = h' ∧ pk = pk' := by
  have left := ok.verified
  have right := ok'.verified
  simp only [verifyTool, Bool.and_eq_true, decide_eq_true_eq] at left right
  have context := Option.some.inj (left.1.symm.trans right.1)
  obtain ⟨d, _, _, a, _, _, _, amt, _, ch, rc⟩ :=
    exact_report c r Authenticated reader h pk sound decode ok
  obtain ⟨e, _, _, b, _, _, _, amt', _, ch', rc'⟩ :=
    exact_report c r Authenticated reader h' pk' sound decode ok'
  have eq := Option.some.inj (a.symm.trans b)
  rw [eq] at amt ch rc
  have charge := Vector.toList_inj.mp (hex_inj (ch.trans ch'.symm))
  have recipient := Vector.toList_inj.mp (hex_inj (rc.trans rc'.symm))
  have amount := amt.symm.trans amt'
  exact ⟨by cases h; cases h'; congr, Option.some.inj (ok.key.symm.trans ok'.key)⟩

/-- A matching live form can always consume the notice under the resume
rule. Its only possible effect is the single result-cell write. The host
must still authenticate the caller and select the current pending state. -/
theorem resume_iff (ok : Checked c r reader h pk)
    (matchesSpec : f.spec = spec reader h pk) (context : c.formDigest f = h.context) :
    accept c caps spent f r act now = some o ↔
      live f now = true ∧ act = none ∧
      o = ⟨f.cMembrane, c.write f.heap f.cell (output r), 0, none⟩ := by
  have hv : verifyTool c f.spec (c.formDigest f) r = true := by
    rw [matchesSpec, context]; exact ok.verified
  have kind : f.spec.action.kind = .webhook := by rw [matchesSpec]; rfl
  constructor
  · intro done
    obtain ⟨rfl, _, _⟩ := webhook_observation_only c caps spent f r act now kind done
    have step := resumed c caps spent f r none now done
    simp only [resume, world, hv, and_true] at step
    split at step
    · exact ⟨by assumption, rfl, (Option.some.inj step).symm⟩
    · cases step
  · rintro ⟨liveNow, rfl, rfl⟩
    simp only [accept, finish, resume, world, hv, liveNow, and_self, ite_true]

#assert_std_axioms exact_report unique_header resume_iff

end Notice

end PanZk.Bushel.AgentContinuation.CallTree

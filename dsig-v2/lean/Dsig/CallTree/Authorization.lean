import Dsig.CallTree.CallTree

/-!
The DSIG side of a parked call-tree action. The JSON proof is the only
private hop. Policy acceptance is public automaton replay. The same
descriptor theorem is used in both directions below.

Signature checks, descriptor pins, canonical decoding, and extracting the
three clear top-level fields are outside this theorem. In particular the
public JSON table contains byte *classes*, not the clear field values.
-/

namespace Dsig.CallTree.Authorization

open Dsig.Piop Dsig.Ir Dsig.Emit Dsig.Automata
set_option autoImplicit false

inductive ActionKind where
  | refund
  | webhook
deriving DecidableEq

/-- The four possible nonempty, duplicate-free lists returned by read_manifest. -/
inductive Kinds where
  | refundOnly
  | webhookOnly
  | refundFirst
  | webhookFirst

def Kinds.values : Kinds → List ActionKind
  | .refundOnly => [.refund]
  | .webhookOnly => [.webhook]
  | .refundFirst => [.refund, .webhook]
  | .webhookFirst => [.webhook, .refund]

def kindValue : ActionKind → Dcbor.Cbor
  | .refund => .text kRefund
  | .webhook => .text kWebhook

def manifest (ks : Kinds) (cap : Nat) : Dcbor.Cbor :=
  .map [(.text kV, .uint 1), (.text kCap, .uint cap),
        (.text kKinds, .array (ks.values.map kindValue)), (.text kSameCustomer, .uint 1)]

private theorem cap_congr (ks : Kinds) (n m : Nat)
    (e : zkPolicyLeafClass (.uint n) = zkPolicyLeafClass (.uint m)) :
    acceptsCbor zkPolicyAut (manifest ks n) = acceptsCbor zkPolicyAut (manifest ks m) := by
  have h : evalCbor zkPolicyAut (.uint n) = evalCbor zkPolicyAut (.uint m) := by
    rw [evalCbor, evalCbor]
    exact congrArg zkPolicyAut.leafDelta e
  unfold acceptsCbor manifest
  rw [evalCbor, evalCbor]
  simp only [evalCborMap, h]

theorem accepts_iff (ks : Kinds) (n : Nat) :
    acceptsCbor zkPolicyAut (manifest ks n) = true ↔ n < zkPolicyCapBound := by
  by_cases h1 : n = 1
  · subst n; cases ks <;> decide
  by_cases hc : n < zkPolicyCapBound
  · rw [cap_congr ks n 0 (by simp [zkPolicyLeafClass, h1, hc, show 0 < zkPolicyCapBound by decide])]
    exact iff_of_true (by cases ks <;> decide) hc
  · rw [cap_congr ks n zkPolicyCapBound (by simp [zkPolicyLeafClass, h1, hc, show zkPolicyCapBound ≠ 1 by decide])]
    exact iff_of_false (by cases ks <;> decide) hc

theorem policy_iff (ks : Kinds) (n : Nat) :
    (∃ w, Sat callTreePolicyDescriptor (cborTreePub zkPolicyAut 5 (manifest ks n)) w) ↔
    n < zkPolicyCapBound := by
  refine (callTreePolicy_sat_iff _ ?_).trans (accepts_iff ks n)
  cases ks <;> exact Nat.le_of_ble_eq_true rfl

/-- Exactly the public choices affecting the JSON automaton. Commitments
and their openings may differ across calls. -/
structure SameShape (p q : TableAssignment) : Prop where
  red : ∀ i < 256, p "tok" "red" i = q "tok" "red" i
  cls : ∀ i < 256, p "tok" "red" i = Fp61.ofNat 0 →
    p "tok" "pub_ch" i = q "tok" "pub_ch" i

/-- The parser sees state and stack depth at clear rows only. -/
def clearTrace (p w : TableAssignment) (i : Fin 256) : Option (Nat × Nat) :=
  if p "tok" "red" i = Fp61.ofNat 0 then
    some ((w "tok" "st" i).val, (w "tok" "depth" i).val)
  else none

/-- Different openings, different salts and even different commitments
cannot move the clear parse when the public classes and mask agree. -/
theorem clear_trace_unique {p q x y : TableAssignment}
    (hx : Sat callTreeJsonDescriptor p x) (hy : Sat callTreeJsonDescriptor q y)
    (same : SameShape p q) : clearTrace p x = clearTrace q y := by
  obtain ⟨_, δx, sx, dx, stepX, _⟩ := callTreeJson_sound p x hx
  obtain ⟨_, _, sy, dy, stepY, _⟩ := callTreeJson_sound q y hy
  have eq : ∀ i < 256, x "tok" "depth" i = y "tok" "depth" i ∧
      (p "tok" "red" i = Fp61.ofNat 0 → x "tok" "st" i = y "tok" "st" i) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨dx.trans dy.symm, fun _ => sx.trans sy.symm⟩
    | succ i ih =>
      intro hi
      have lt : i < 256 := by omega
      obtain ⟨depth, state⟩ := ih lt
      obtain ⟨stx, depx⟩ := stepX i hi
      obtain ⟨sty, depy⟩ := stepY i hi
      rw [stx, sty, depx, depy, depth]
      by_cases clear : p "tok" "red" i = Fp61.ofNat 0
      · obtain ⟨t, ht, _, ts, tc, tn, tp, tr, uniq⟩ :=
          callTreeJson_clear_deterministic p x hx i lt clear
        obtain ⟨u, hu, ur, us, uc, un, up, uret, _⟩ :=
          callTreeJson_clear_deterministic q y hy i lt ((same.red i lt).symm.trans clear)
        have ht' := zk_spec_small t ht
        have hu' := zk_spec_small u hu
        have e : u = t := uniq u hu ur
          (fp61_ofNat_inj_lt (by unfold p61; omega) (by unfold p61; omega)
            (us.symm.trans ((state clear).symm.trans ts)))
          (fp61_ofNat_inj_lt (by unfold p61; omega) (by unfold p61; omega)
            (uc.symm.trans ((same.cls i lt clear).symm.trans tc)))
        subst u
        rw [tp, tr, tn, up, uret, un]
        exact ⟨rfl, fun _ => rfl⟩
      · obtain ⟨t, ht, _, _, red, _⟩ := δx i lt
        have small := zk_spec_small t ht
        have one : t.red = 1 := by
          apply Classical.byContradiction
          intro h
          exact clear (red.trans (congrArg Fp61.ofNat (show t.red = 0 by omega)))
        rw [one] at red
        have red' := (same.red i lt).symm.trans red
        obtain ⟨_, _, xp, xr⟩ := callTreeJson_redacted_interior p x hx i lt red
        obtain ⟨_, _, yp, yr⟩ := callTreeJson_redacted_interior q y hy i lt red'
        rw [xp, xr, yp, yr]
        refine ⟨rfl, fun h => ?_⟩
        rw [← stx, ← sty, callTreeJson_redaction_exit p x hx i hi red h,
          callTreeJson_redaction_exit q y hy i hi red' ((same.red _ hi).symm.trans h)]
  funext i
  unfold clearTrace
  rw [← same.red i i.isLt]
  split
  · next h => rw [(eq i i.isLt).1, (eq i i.isLt).2 h]
  · rfl

abbrev CallId := Vector UInt8 16

structure PublicAction where
  kind : ActionKind
  amount : BitVec 64
  recipient : List UInt8
  charge : List UInt8
deriving DecidableEq

structure Fields where
  charge : List UInt8
  amount : BitVec 64
  customer : List UInt8
  status : List UInt8
deriving DecidableEq

private def utf8 (s : String) : List UInt8 := s.toUTF8.data.toList

private def hexDigit (v : Nat) : UInt8 :=
  if v < 10 then (48 + v).toUInt8 else (87 + v).toUInt8

private def hexId (id : CallId) : List UInt8 :=
  id.toList.flatMap fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

/-- The signed public third hop, including the one literal placeholder.
The credential itself is never an input to this function. -/
def template (a : PublicAction) (id : CallId) : List UInt8 :=
  let line := match a.kind with
    | .refund => "POST /v1/refunds HTTP/1.1"
    | .webhook => "POST /v1/webhooks HTTP/1.1"
  let body := utf8 "{\"charge\":\"" ++ a.charge ++ utf8 "\",\"amount\":" ++
    utf8 (toString a.amount.toNat) ++ utf8 ",\"customer\":\"" ++ a.recipient ++ utf8 "\"}"
  utf8 (line ++ "\r\nHost: refunds.payments.local\r\nX-Call-Id: ") ++ hexId id ++
    utf8 ("\r\nAuthorization: Bearer {{cap}}\r\nContent-Type: application/json\r\nContent-Length: " ++
      toString body.length ++ "\r\n\r\n") ++ body

def validId (bs : List UInt8) : Prop :=
  0 < bs.length ∧ bs.length ≤ 64 ∧ ∀ b ∈ bs,
    (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨
    (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨ b.toNat = 95

def synth (kind : ActionKind) (f : Fields) (cap : Nat) : PublicAction :=
  ⟨kind, BitVec.ofNat 64 (min f.amount.toNat cap), f.customer, f.charge⟩

/-- Output of signed-transcript decoding and deterministic top-level extraction.
The public view, including the clear byte values, is supplied by the signer.
The private proof only authenticates the redactions against those commitments. -/
structure Decoded where
  callId : CallId
  fields : Fields
  cap : Nat
  kinds : Kinds
  template : List UInt8
  pub : TableAssignment
  spans : List (SegSpanSpec × List Nat)

/-- Verifier contract after signature and pin verification. Here `Sat` is a
premise on the private proof layer, not a conclusion about proof bytes.
The public policy has no witness premise. Canonical extraction enforces
the fixed version, exact keys and same-customer flag via `manifest`. -/
structure Authorized (a : PublicAction) (id : CallId) (d : Decoded) : Prop where
  call : d.callId = id
  proof : ∃ w, Sat callTreeJsonDescriptor d.pub w
  layout : ∀ s ∈ d.spans, ValidSegLayout "tok" "red" 256 d.pub s.1 s.2
  policy : acceptsCbor zkPolicyAut (manifest d.kinds d.cap) = true
  openDispute : d.fields.status = utf8 "needs_response"
  kind : a.kind ∈ d.kinds.values
  customerId : validId d.fields.customer
  chargeId : validId d.fields.charge
  action : a = synth a.kind d.fields d.cap
  request : d.template = template (synth a.kind d.fields d.cap) d.callId

/-- Each registered private span consists of bytes which hash under the salt
in the permutation trace to the span's exact public commitment. -/
def Bound (w : TableAssignment) (s : SegSpanSpec × List Nat) : Prop :=
  let bytes := (List.range s.1.len).map fun i => (w "tok" "byte" (s.1.start + i)).val
  (∀ i < s.1.len, (w "tok" "byte" (s.1.start + i)).val < 256) ∧
    zkSegmentCommit bytes (extractKblkSalt w s.1.blk0) = s.2

structure Consequence (a : PublicAction) (id : CallId) (d : Decoded) : Prop where
  call : d.callId = id
  kind : a.kind ∈ d.kinds.values
  exactAmount : a.amount.toNat = min d.fields.amount.toNat d.cap
  capBound : d.cap < 2 ^ 24
  recipient : a.recipient = d.fields.customer
  charge : a.charge = d.fields.charge
  outbound : d.template = template a id
  policy : ∃ w, Sat callTreePolicyDescriptor
    (cborTreePub zkPolicyAut 5 (manifest d.kinds d.cap)) w
  json : ∃ w, DetVpaRunSpec callTreeJsonVpaSpec 8 d.pub w ∧ ∀ s ∈ d.spans, Bound w s

theorem authorized_sound {a : PublicAction} {id : CallId} {d : Decoded}
    (h : Authorized a id d) : Consequence a id d := by
  have cap := (accepts_iff d.kinds d.cap).mp h.policy
  have amt := congrArg (fun x => x.amount.toNat) h.action
  have small : min d.fields.amount.toNat d.cap < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) d.fields.amount.isLt
  refine ⟨h.call, h.kind, ?_, cap, congrArg PublicAction.recipient h.action,
    congrArg PublicAction.charge h.action, ?_, (policy_iff _ _).mpr cap, ?_⟩
  · simpa only [synth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using amt
  · rw [h.request, ← h.action, h.call]
  · obtain ⟨w, hw⟩ := h.proof
    refine ⟨w, callTreeJson_sound d.pub w hw, fun s hs => ?_⟩
    obtain ⟨bytes, committed⟩ := callTreeJson_commit_sound d.pub w hw (h.layout s hs)
    exact ⟨fun i hi => (bytes i hi).1, committed⟩

/-- Signed clear bytes, with exactly one missing byte per hidden row.
Unused rows are padding (public class 0), not zero-valued JSON bytes. -/
abbrev View := List (Option UInt8)

def viewColumns (v : View) (p : TableAssignment) : Prop :=
  v.length ≤ 256 ∧ ∀ i < 256,
    p "tok" "red" i = Fp61.ofNat (if v[i]? = some none then 1 else 0) ∧
    p "tok" "pub_ch" i = Fp61.ofNat (match v[i]? with
      | some (some b) => callTreeByteClass b.toNat
      | _ => 0)

/-- Two accepted actions for the same signed clear bytes, parsed by the
same deterministic extractor, have the same customer, charge, amount and
outbound bytes at a fixed cap, kind and call ID. No equality of hidden
span bytes, salts, commitment columns or witnesses is required. This is
a statement about the declassified request, not transcript hiding. -/
theorem public_action_unique {a b : PublicAction} {id : CallId} {d e : Decoded}
    (hd : Authorized a id d) (he : Authorized b id e)
    (sameKind : a.kind = b.kind) (sameCap : d.cap = e.cap)
    (v : View) (vd : viewColumns v d.pub) (ve : viewColumns v e.pub)
    (extract : View → (Fin 256 → Option (Nat × Nat)) → Option Fields)
    (pd : ∃ x, Sat callTreeJsonDescriptor d.pub x ∧
      extract v (clearTrace d.pub x) = some d.fields)
    (pe : ∃ y, Sat callTreeJsonDescriptor e.pub y ∧
      extract v (clearTrace e.pub y) = some e.fields) :
    a = b ∧ d.template = e.template := by
  obtain ⟨x, hx, px⟩ := pd
  obtain ⟨y, hy, py⟩ := pe
  have shape : SameShape d.pub e.pub := ⟨
    fun i hi => (vd.2 i hi).1.trans (ve.2 i hi).1.symm,
    fun i hi _ => (vd.2 i hi).2.trans (ve.2 i hi).2.symm⟩
  rw [clear_trace_unique hx hy shape, py] at px
  have sameFields := Option.some.inj px
  have eq : a = b := hd.action.trans (by rw [sameKind, ← sameFields, sameCap, ← he.action])
  exact ⟨eq, by rw [(authorized_sound hd).outbound, (authorized_sound he).outbound, eq]⟩

/-- Once a Bushel meter requires an exact amount, the authenticated order
and policy jointly bound every positive debit. -/
theorem paid_bounds {a : PublicAction} {id : CallId} {d : Decoded} {debit : Nat}
    (h : Authorized a id d) (charge : debit = a.amount.toNat) :
    debit ≤ d.fields.amount.toNat ∧ debit ≤ d.cap ∧ debit < 2 ^ 24 := by
  have c := authorized_sound h
  rw [charge, c.exactAmount]
  exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) c.capBound⟩

/- Same public bytes as synth::tests::templates_are_pinned_byte_for_byte. -/
#guard template ⟨.refund, 4200, utf8 "cus_9xQ", utf8 "ch_3Qx"⟩
  ⟨(utf8 "call-0000-000001").toArray, by decide⟩ =
    utf8 ("POST /v1/refunds HTTP/1.1\r\nHost: refunds.payments.local\r\n" ++
      "X-Call-Id: 63616c6c2d303030302d303030303031\r\nAuthorization: Bearer {{cap}}\r\n" ++
      "Content-Type: application/json\r\nContent-Length: 54\r\n\r\n" ++
      "{\"charge\":\"ch_3Qx\",\"amount\":4200,\"customer\":\"cus_9xQ\"}")

#assert_std_axioms
  accepts_iff policy_iff clear_trace_unique authorized_sound public_action_unique paid_bounds


/-- Check both public token columns of a decoded assignment, including the
padding rows. A hidden byte has the same public class as padding but a different flag. -/
def checkView (v : View) (p : TableAssignment) : Bool :=
  decide (v.length ≤ 256) && (List.range 256).all fun i =>
    let (flag, cls) := match v[i]? with
      | some none => (1, 0)
      | some (some b) => (0, callTreeByteClass b.toNat)
      | none => (0, 0)
    decide (p "tok" "red" i = Fp61.ofNat flag) && decide (p "tok" "pub_ch" i = Fp61.ofNat cls)

theorem view_of_check {v : View} {p : TableAssignment} (h : checkView v p = true) : viewColumns v p := by
  simp only [checkView, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have hv := h.2 i hi
  cases e : v[i]? with
  | none => simpa [e] using hv
  | some x => cases x <;> simpa [e] using hv

theorem checked_action_unique {a b : PublicAction} {id : CallId} {d e : Decoded}
    (hd : Authorized a id d) (he : Authorized b id e)
    (sameKind : a.kind = b.kind) (sameCap : d.cap = e.cap)
    (v : View) (vd : checkView v d.pub = true) (ve : checkView v e.pub = true)
    (extract : View → (Fin 256 → Option (Nat × Nat)) → Option Fields)
    (pd : ∃ x, Sat callTreeJsonDescriptor d.pub x ∧
      extract v (clearTrace d.pub x) = some d.fields)
    (pe : ∃ y, Sat callTreeJsonDescriptor e.pub y ∧
      extract v (clearTrace e.pub y) = some e.fields) :
    a = b ∧ d.template = e.template :=
  public_action_unique hd he sameKind sameCap v (view_of_check vd) (view_of_check ve) extract pd pe

end Dsig.CallTree.Authorization

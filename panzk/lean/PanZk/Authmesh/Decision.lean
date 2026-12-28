-- SPDX-License-Identifier: AGPL-3.0-or-later
/-!
# The scalar decisions of Authmesh

The word-level checks a verifier of an Authmesh grant makes on scalars: names, scopes, operation
masks, expiry eras, budget slices, capability slots, and the mounts and routes of a directory of names.
`identity/crates/dregg-authmesh/build.rs` compiles this file by itself and links the exports; the
Rust has no copy of any of them. Decisions about lists, such as whether a discharge is fresh or
replayed, are not here: `PanZk.Bushel.Authmesh` states them and
`identity/crates/dregg-authmesh/src/ctx.rs` makes them. `PanZk.Authmesh.DecisionSound` proves that each export is the
decision `PanZk.Bushel.Authmesh` states, for every input.

An object is a bushel word and a 50-byte name. A name travels as 7 words, little-endian: bytes
`8k .. 8k + 8` in word `k`, the last word holding bytes 48 and 49 and zero above them. A grant's
scope travels as a tag, a bushel word and a name: tag `0` is every object, tag `1` the instances
of bushel `b`, tag `2` the object named `i` of bushel `b`. Any other tag is no scope: it covers
nothing and narrows nothing.

What is not here is iteration. A grant's caveats, a call's discharges and the hops of a chain
are lists; the caller applies these decisions to their elements with `all`, `any` and set
membership, and `DecisionSound` states each list-level decision of the kernel as exactly that
combination.

This file imports nothing, so that the build needs only the toolchain.
-/
namespace PanZk.Authmesh.Decision
set_option autoImplicit false
-- A constant that is kept between calls needs Lean's runtime, which is not linked.
set_option compiler.extract_closed false

/-- Whether the names `a` and `b`, each as its 7 words, are one name. -/
def nameEq64 (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : UInt64) : Bool :=
  a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4 && a5 == b5 && a6 == b6

/-- Whether the scope `(tag, b, i)` contains the object `(tb, t)`. -/
@[export dww_authmesh_covers]
def covers64 (tag b i0 i1 i2 i3 i4 i5 i6 tb t0 t1 t2 t3 t4 t5 t6 : UInt64) : Bool :=
  tag == 0 || (tag == 1 && tb == b) ||
    (tag == 2 && tb == b && nameEq64 t0 t1 t2 t3 t4 t5 t6 i0 i1 i2 i3 i4 i5 i6)

/-- Whether the child scope `(ctag, cb, c)` contains no object the parent scope `(ptag, pb, p)`
does not. -/
@[export dww_authmesh_narrows]
def narrows64 (ctag cb c0 c1 c2 c3 c4 c5 c6 ptag pb p0 p1 p2 p3 p4 p5 p6 : UInt64) : Bool :=
  (ptag == 0 && (ctag == 0 || ctag == 1 || ctag == 2)) ||
  (ptag == 1 && (ctag == 1 || ctag == 2) && cb == pb) ||
  (ptag == 2 && ctag == 2 && cb == pb && nameEq64 c0 c1 c2 c3 c4 c5 c6 p0 p1 p2 p3 p4 p5 p6)

/-- Whether operation `bit` is in the mask. No word has a bit 64. -/
@[export dww_authmesh_permits]
def permits64 (mask bit : UInt64) : Bool :=
  decide (bit < 64) && (1 &&& (mask >>> bit)) != 0

/-- Whether something good until `expiry` is still good at `era`. -/
@[export dww_authmesh_live]
def live64 (era expiry : UInt64) : Bool := decide (era ≤ expiry)

/-- Whether the slice `[offset, offset + cap)` ends within a word. -/
@[export dww_authmesh_slice_fits]
def sliceFits64 (offset cap : UInt64) : Bool := decide (cap ≤ 18446744073709551615 - offset)

/-- Everything of `Attenuates child parent` that is about words: same root, a scope no wider, a
sub-mask, both slices within a word and the child's inside the parent's, no later expiry. The
remaining clause, that the child keeps every caveat of the parent, is a list inclusion. -/
@[export dww_authmesh_attenuates]
def attenuates64 (croot ctag cb c0 c1 c2 c3 c4 c5 c6 cmask coff ccap cexp
    proot ptag pb p0 p1 p2 p3 p4 p5 p6 pmask poff pcap pexp : UInt64) : Bool :=
  croot == proot && narrows64 ctag cb c0 c1 c2 c3 c4 c5 c6 ptag pb p0 p1 p2 p3 p4 p5 p6 &&
  (cmask &&& pmask) == cmask &&
  sliceFits64 coff ccap && sliceFits64 poff pcap &&
  decide (poff ≤ coff) && decide (coff + ccap ≤ poff + pcap) && decide (cexp ≤ pexp)

/-- Whether a discharge `(dver, dcav, dsubj)` scoped to `(dtag, db, d)` answers the caveat
`(cver, ccav)` for `holder` on the object `(tb, t)`. `bind` says how the token is bound to a
call: `0` not at all, `1` to the call being decided, anything else to another call. -/
@[export dww_authmesh_discharges]
def discharges64 (dver dcav dsubj dtag db d0 d1 d2 d3 d4 d5 d6 cver ccav holder
    tb t0 t1 t2 t3 t4 t5 t6 : UInt64) (bind : UInt8) : Bool :=
  dver == cver && dcav == ccav && dsubj == holder &&
  covers64 dtag db d0 d1 d2 d3 d4 d5 d6 tb t0 t1 t2 t3 t4 t5 t6 &&
  (bind == 0 || bind == 1)

/-- The principal operation `bit` is done for. `applies` says the caller's grant covers the
object and has every caveat discharged; `amp` that the caller presented a rule
`(ruleRoot, sealer, unsealer, yields)` with a companion grant `(compRoot, compMask)`, and
`compApplies` that the companion grant covers the object with every caveat discharged. The
answer is `root` when the grant confers the operation, directly or by the rule, and `caller`
otherwise. -/
@[export dww_authmesh_acts_for]
def actsFor64 (caller root mask bit : UInt64) (applies amp : Bool)
    (ruleRoot sealer unsealer yields compRoot compMask : UInt64) (compApplies : Bool) : UInt64 :=
  if (applies && permits64 mask bit) ||
      (amp && yields == bit && ruleRoot == root && compRoot == root && permits64 mask sealer &&
        permits64 compMask unsealer && applies && compApplies) then root
  else caller

/-- `actsFor64` for a context on the object `(ctb, c)` asked about the object `(tb, t)`: a
context on another object confers nothing on this one, and the answer is `caller`. -/
@[export dww_authmesh_acts_for_self]
def actsForSelf64 (ctb c0 c1 c2 c3 c4 c5 c6 tb t0 t1 t2 t3 t4 t5 t6 caller root mask bit : UInt64)
    (applies amp : Bool) (ruleRoot sealer unsealer yields compRoot compMask : UInt64)
    (compApplies : Bool) : UInt64 :=
  if ctb == tb && nameEq64 c0 c1 c2 c3 c4 c5 c6 t0 t1 t2 t3 t4 t5 t6 then
    actsFor64 caller root mask bit applies amp ruleRoot sealer unsealer yields compRoot compMask
      compApplies
  else caller

/-- The frame of a policy gate: the context is on the requested object `(tb, t)`, the gate's
scope `(gtag, gb, g)` contains it, and the context was verified no later than `maxEra`. -/
@[export dww_authmesh_gate_frame]
def gateFrame64 (gtag gb g0 g1 g2 g3 g4 g5 g6 tb t0 t1 t2 t3 t4 t5 t6
    ctb c0 c1 c2 c3 c4 c5 c6 era maxEra : UInt64) : Bool :=
  ctb == tb && nameEq64 c0 c1 c2 c3 c4 c5 c6 t0 t1 t2 t3 t4 t5 t6 &&
  covers64 gtag gb g0 g1 g2 g3 g4 g5 g6 tb t0 t1 t2 t3 t4 t5 t6 && decide (era ≤ maxEra)

/-- Whether a policy gate whose required-operations mask is `mask` requires an operation, which
is what a consumer asks before it pins the gate. -/
@[export dww_authmesh_gate_requires_ops]
def gateRequiresOps64 (mask : UInt64) : Bool := mask != 0

/-- The meter of a grant after a debit, or `0` when the debit is refused. A grant with slice
length `cap` of which `spent` units are used admits a debit of `amount` units when the amount is
positive and the used prefix stays inside the slice. An admitted debit returns at least `1`. -/
@[export dww_authmesh_debit]
def debit64 (cap spent amount : UInt64) : UInt64 :=
  if 0 < amount ∧ spent ≤ cap ∧ amount ≤ cap - spent then spent + amount else 0

/-- Whether a charge of `amount` units, possibly none, fits a grant with slice length `cap` of
which `spent` units are used. -/
@[export dww_authmesh_charge_fits]
def chargeFits64 (cap spent amount : UInt64) : Bool :=
  decide (spent ≤ cap) && decide (amount ≤ cap - spent)

/-- Whether a grant admits a charge of `amount` units on the object `(tb, t)` for operation
`bit` at `era`: it is good until `expiry` and still good at `era`, its scope `(tag, b, i)`
contains the object, its mask has the bit, and the charge fits its slice length `cap` of which
`spent` units are used. This is the whole word decision of a spend under one grant, so that a
verifier with no allocator (an on-chain program) asks it in one call. -/
@[export dww_authmesh_spend_admits]
def spendAdmits64 (era expiry tag b i0 i1 i2 i3 i4 i5 i6 tb t0 t1 t2 t3 t4 t5 t6
    mask bit cap spent amount : UInt64) : Bool :=
  live64 era expiry && covers64 tag b i0 i1 i2 i3 i4 i5 i6 tb t0 t1 t2 t3 t4 t5 t6 &&
  permits64 mask bit && chargeFits64 cap spent amount

/-- Which clause of `spendAdmits64` a charge fails first, so that a refusal names it: `0` admits;
otherwise `1` the grant expired before `era`, `2` its scope does not contain the object, `3` its
mask lacks the bit, `4` the charge does not fit what is left of the slice. -/
@[export dww_authmesh_spend_clause]
def spendClause64 (era expiry tag b i0 i1 i2 i3 i4 i5 i6 tb t0 t1 t2 t3 t4 t5 t6
    mask bit cap spent amount : UInt64) : UInt8 :=
  if !live64 era expiry then 1
  else if !covers64 tag b i0 i1 i2 i3 i4 i5 i6 tb t0 t1 t2 t3 t4 t5 t6 then 2
  else if !permits64 mask bit then 3
  else if !chargeFits64 cap spent amount then 4
  else 0

/-- A delegation turn of a capability table (`CapSys.delegateSlot`), on the words its guard
reads: `attenuates` is whether the child attenuates the capability in the actor's `capSlot`,
`capHolder` that capability's holder, `childHolder` the child's holder, `viaRoot` the root of the
capability in the actor's `viaSlot` (the recipient), `dstSlot` the recipient's slot and
`dstEmpty` whether it is empty; `slots` is how many slots a node has. `0` admits the turn;
otherwise the first clause that fails: `1` not an attenuation, `2` the actor does not hold the
capability, `3` the child is for another holder than the recipient, `4` the slot is out of
range, `5` the slot is taken. -/
@[export dww_authmesh_delegate_slot]
def delegateSlot64 (attenuates : Bool) (capHolder actor childHolder viaRoot dstSlot slots : UInt64)
    (dstEmpty : Bool) : UInt8 :=
  if !attenuates then 1
  else if capHolder != actor then 2
  else if childHolder != viaRoot then 3
  else if !decide (dstSlot < slots) then 4
  else if !dstEmpty then 5
  else 0

/-- An invocation through a slot of a capability table (`CapSys.invokeViaSlot`): the grant in the
slot has holder `holder`, mask `mask` and scope `(tag, b, i)`; `actor` invokes operation `bit` on
the object `(tb, t)`. `0` admits; otherwise `1` the grant is not the actor's, `2` the mask lacks
the bit, `3` the scope does not contain the object. -/
@[export dww_authmesh_invoke_slot]
def invokeSlot64 (holder actor mask bit tag b i0 i1 i2 i3 i4 i5 i6
    tb t0 t1 t2 t3 t4 t5 t6 : UInt64) : UInt8 :=
  if holder != actor then 1
  else if !permits64 mask bit then 2
  else if !covers64 tag b i0 i1 i2 i3 i4 i5 i6 tb t0 t1 t2 t3 t4 t5 t6 then 3
  else 0

/-! ## The mounts and routes of a directory of names

A path such as `@org/team/alice/pay` is walked with an authority, a word. A record's slot is of one
of six kinds: `0` a payment address, `1` a custody charter, `2` an address on another chain, `3` an
agent's port, `4` a guardian's schedule, `5` a mount of a child. Bit `63 - kind` of the authority is
the right to use a slot of that kind, and bits `0` to `57` are the operations of an agent's port. -/

/-- The bit of an authority that is the right to use a slot of kind `kind`. -/
def routeRight (kind : UInt64) : UInt64 := 63 - kind

/-- The authority under a mount. The mount has the mask `mask` and names the principal `c`; the
record that was read for it is owned by `o`; it was reached with the authority `auth`. `0`, which
allows nothing, when `auth` has no right to go through a mount or the record is another
principal's. -/
@[export dww_authmesh_mount]
def mount64 (auth mask c0 c1 c2 c3 o0 o1 o2 o3 : UInt64) : UInt64 :=
  if permits64 auth (routeRight 5) && c0 == o0 && c1 == o1 && c2 == o2 && c3 == o3 then auth &&& mask
  else 0

/-- What the authority `auth` allows at a slot of kind `kind`: at an agent's port, whose own mask is
`ops`, the operations that both have; at any other slot, that slot's own right. `0`: nothing. -/
@[export dww_authmesh_route]
def route64 (auth kind ops : UInt64) : UInt64 :=
  if decide (kind < 6) && permits64 auth (routeRight kind) then
    if kind == 3 then auth &&& ops &&& 288230376151711743 else (1 : UInt64) <<< routeRight kind
  else 0

/-! ## The meter -/

/-- A charge fits exactly when the used prefix with it added stays inside the slice. -/
theorem chargeFits64_iff (cap spent amount : UInt64) :
    chargeFits64 cap spent amount = true ↔ spent.toNat + amount.toNat ≤ cap.toNat := by
  unfold chargeFits64
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hle, hfit⟩
    have fit := UInt64.le_iff_toNat_le.mp hfit
    have le := UInt64.le_iff_toNat_le.mp hle
    rw [UInt64.toNat_sub_of_le _ _ hle] at fit
    omega
  · intro h
    have hle : spent ≤ cap := UInt64.le_iff_toNat_le.mpr (by omega)
    refine ⟨hle, UInt64.le_iff_toNat_le.mpr ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ hle]
    omega

/-- A debit is admitted exactly when it is positive and fits, and the meter then advances by it. -/
theorem debit64_ne_zero_iff (cap spent amount : UInt64) :
    debit64 cap spent amount ≠ 0 ↔ 0 < amount.toNat ∧ spent.toNat + amount.toNat ≤ cap.toNat := by
  unfold debit64
  split
  · rename_i h
    obtain ⟨hpos, hle, hfit⟩ := h
    have pos := UInt64.lt_iff_toNat_lt.mp hpos
    have le := UInt64.le_iff_toNat_le.mp hle
    have fit := UInt64.le_iff_toNat_le.mp hfit
    rw [UInt64.toNat_sub_of_le _ _ hle] at fit
    have hc := cap.toNat_lt
    simp only [UInt64.toNat_zero] at pos
    refine ⟨fun _ => ⟨pos, by omega⟩, fun _ hz => ?_⟩
    have := congrArg UInt64.toNat hz
    rw [UInt64.toNat_add, UInt64.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · rename_i h
    refine ⟨fun hne => absurd rfl hne, fun ⟨pos, fit⟩ => absurd ?_ h⟩
    have hle : spent ≤ cap := UInt64.le_iff_toNat_le.mpr (by omega)
    refine ⟨UInt64.lt_iff_toNat_lt.mpr (by simpa using pos), hle, UInt64.le_iff_toNat_le.mpr ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ hle]
    omega

/-- An admitted debit advances the meter by exactly its amount. -/
theorem debit64_toNat {cap spent amount : UInt64} (h : debit64 cap spent amount ≠ 0) :
    (debit64 cap spent amount).toNat = spent.toNat + amount.toNat := by
  have hc := cap.toNat_lt
  obtain ⟨_, fit⟩ := (debit64_ne_zero_iff cap spent amount).mp h
  unfold debit64 at h ⊢
  split
  · rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  · rename_i hn
    simp [hn] at h

/-- The meter after a run of debits, each admitted, starting from `spent`; `none` as soon as one
is refused. -/
def meter (cap : UInt64) : UInt64 → List UInt64 → Option UInt64
  | spent, [] => some spent
  | spent, a :: rest =>
    if debit64 cap spent a ≠ 0 then meter cap (debit64 cap spent a) rest else none

/-- **A metered grant is never overspent.** However many debits a grant's meter admits, the
amounts sum to the meter's advance, and the meter stays within the slice length. -/
theorem meter_sum {cap : UInt64} : ∀ {spent final : UInt64} {amounts : List UInt64},
    meter cap spent amounts = some final → spent.toNat ≤ cap.toNat →
    spent.toNat + (amounts.map UInt64.toNat).sum = final.toNat ∧ final.toNat ≤ cap.toNat
  | spent, final, [], h, hs => by
    cases h
    exact ⟨by simp, hs⟩
  | spent, final, a :: rest, h, _ => by
    unfold meter at h
    split at h
    · rename_i hok
      have hn := debit64_toNat hok
      have hfit := ((debit64_ne_zero_iff cap spent a).mp hok).2
      obtain ⟨hsum, hle⟩ := meter_sum h (by omega)
      refine ⟨?_, hle⟩
      simp only [List.map_cons, List.sum_cons]
      omega
    · cases h

end PanZk.Authmesh.Decision

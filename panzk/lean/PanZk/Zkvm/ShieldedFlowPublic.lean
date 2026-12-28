-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedFlowPublicShare
import Dsig.Verifier.FlatCStmt
import PanZk.Zkvm.SolanaSquaredPool5FlowClearEpoch

/-!
# Public inputs to the D12 waiting-order receiver

The caller supplies the installed receivers, epoch, market, ladder and
absolute sequence. The packet supplies only public proof data. Flow
admission uses the flat Chain receiver on a specialized SLBC4 including
the integer sums. The registered D12 spend child verifies a different
statement. There is no word-only recursive admission child here.

The host boundary is explicit. An accepted admission without a satisfying
trace is a failure of that exact proof at its pinned statement. Correct
dealing is a mathematical obligation on the installed roots, never a
request for secret material from a seat or a trader.
-/

namespace PanZk.Zkvm.ShieldedFlowPublic

open PanZk.Pool
open PanZk.Pool.FlowCurve
open PanZk.Pool.FlowKeeperSettle (Market Order)
open PanZk.Pool.FlowOrderAdmission (Ladder)
open PanZk.Pool.SwapClear (Word Each)
open PanZk.Zkvm.ShieldedPublicLiquidity (SpendPub SpendOpen)
open PanZk.Zkvm.ShieldedFlowShares
open PanZk.Zkvm.ShieldedFlowAggregate (Epoch WireOrder sumU digestU bounded key_bound
  moments moments_checked crowdAllows exact_of_resolved)
open PanZk.Zkvm.ShieldedFlowCompact (Submission Witness Passed Resolved Exceptional fromWire resolve)
open PanZk.Zkvm.ShieldedFlowFrozenExit (Waits)
open PanZk.Zkvm.ShieldedFlowDeferred (table)
open PanZk.Zkvm.ShieldedFlowOpening (orders)
open PanZk.Zkvm.SolanaSquared.Pool5FlowClear
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open PanZk.Keccak.TurboShake50Slab (turbo50)
open Dsig.Compiler.SlabKeccak (le8)

set_option autoImplicit false

structure Admission where
  wire : WireOrder
  /-- SlabCircuitProof bytes following the chain and fee commitments. -/
  proof : List UInt8

/-- The exact arguments of the synchronous, full-wire, 320-bit Chain
receiver. There is no field for selecting a different destination or
downgrading to the flat word-only plan. -/
structure Call where
  profile : Fin 4
  slbc : ByteArray
  publicWords : Words
  context : Words
  proof : List UInt8

/-- Construct the descriptor including the specialized 320-bit sum
coefficients. The wire order supplies both families of rows. -/
def Admission.call (p : Admission) (profile : Fin 4) (m : Market) (l : Ladder) (k : Epoch) : Call :=
  let y := p.wire.submission m l k
  let lo := y.low.fold (ciphertextRows q0 psi0 inv256Q0 Prod.fst k.matrix k.publicKey y.u y.w)
  let hi := y.high.fold (ciphertextRows q1 psi1 inv256Q1 Prod.snd k.matrix k.publicKey y.u y.w)
  let (ports, base) := Dsig.Compiler.SlabDsl.SlabM.buildWith
    (FlowOrderAdmission.Compact.pinned (FlowOrderAdmission.Compact.settings m l))
  let sums := FlowOrderAdmission.Compact.rows ports lo hi
  ⟨profile, Dsig.Compiler.SlabSum.encodeSlbc4 base sums,
    y.cm ++ y.fee ++ y.dg, p.wire.statement m l k, p.proof⟩

/-- The caller fixes the implementation and profile. The host entry
`verify_flow_admission_compiled` invokes `verify_slab_circuit_by` with
`Receivers::Lean` and Chain on the public call. The second operation
verifies the seat signature under the pinned public key. -/
structure Receiver where
  profile : Fin 4
  admit : Call → Bool
  signature : Words → Words → List UInt8 → Bool

def Admission.accept (v : Receiver) (m : Market) (l : Ladder) (k : Epoch) (p : Admission) :=
  p.wire.shaped m l k && (!p.proof.isEmpty && v.admit (p.call v.profile m l k))

def Answer.message (a : Answer) :=
  let coeffs := (List.finRange 256).flatMap fun i =>
    [BitVec.ofNat 64 (a.value i).1, BitVec.ofNat 64 (a.value i).2]
  (turbo50 ("ssq/flow-curve/batch-share-sig/v1".toUTF8.data.toList ++ a.venue.flatMap le8 ++
    le8 (BitVec.ofNat 64 a.seq) ++ (le8 (BitVec.ofNat 64 a.id)).take 2 ++ coeffs.flatMap le8)).take 4

structure Batch where
  admissions : List Admission
  matrixBlocks : Nat
  /-- Ordered base seats followed by extra replies. Each weight is a
  single CRT lift of the two public Lagrange coefficients. -/
  basis : List Seat
  extra : List Nat
  replies : Nat → Answer
  signatures : Nat → List UInt8
  /-- Public weights at each additional seat, in basis order. -/
  weightsAt : Nat → List Nat

def Batch.ids (b : Batch) := b.basis.map Seat.id ++ b.extra

def Batch.submitted (m : Market) (l : Ladder) (k : Epoch) (b : Batch) :=
  b.admissions.map fun p => p.wire.submission m l k

def Batch.mask (b : Batch) := interpolate b.basis fun i => (b.replies i).value

private def atSeat (q n : Nat) (ss : List Seat) :=
  decide (∀ i ∈ List.range ss.length,
    ((pairs ss).map fun p => (p.2 * FlowSilentHandover.npowMod p.1 i q) % q).sum % q =
      FlowSilentHandover.npowMod (n+1) i q)

def Batch.extraOk (b : Batch) (n : Nat) :=
  let ws := b.weightsAt n
  let ss := (b.basis.zip ws).map fun p => (⟨p.1.id, p.2⟩ : Seat)
  let expected := interpolate ss fun i => (b.replies i).value
  decide (ws.length = b.basis.length ∧ atSeat q0 n ss = true ∧ atSeat q1 n ss = true ∧
    ∀ i ∈ List.finRange 256, expected i = (b.replies n).value i)

def Batch.shareOk (b : Batch) (v : Receiver) (k : Epoch) (seq : Nat)
    (u : CrtVecFlow) (dg : List UInt8) (n : Nat) :=
  let a := b.replies n
  decide (n = a.id ∧ (b.signatures n).length = 64) &&
    (v.signature (k.pubkeys.getD n []) a.message (b.signatures n) && a.check k seq u dg)

def header (m : Market) (l : Ladder) (k : Epoch) (installed : Dg)
    (number seq : Nat) (scope : Words) (b : Batch) :=
  current k installed number seq &&
    decide (k.scope = scope ∧ scope.length = 4 ∧ k.venue = m.venue ∧ k.expanded b.matrixBlocks = true ∧
      m.venue.length = 4 ∧ m.money.length = 4 ∧ m.goods.length = 4 ∧ m.money ≠ m.goods ∧
      0 < l.base.toNat ∧ 0 < l.size.toNat ∧ l.base.toNat + 127 * l.step.toNat < 2^64 ∧
      0 < l.most.toNat ∧ l.most.toNat ≤ 2^30)

def Batch.ordersOk (b : Batch) (v : Receiver) (m : Market) (l : Ladder)
    (k : Epoch) (xs : List SpendPub) (ds : List Words) :=
  decide (2 ≤ b.admissions.length ∧ b.admissions.length ≤ 48 ∧
    xs.map orderWords = b.admissions.map (fun p => orderWords p.wire.spend) ∧
    ds = b.admissions.map (fun p => p.wire.digest m.venue) ∧
    crowdAllows (b.admissions.map fun p => p.wire.crowd) = true) &&
    b.admissions.all (Admission.accept v m l k)

def Batch.openingOk (b : Batch) (v : Receiver) (m : Market) (l : Ladder) (k : Epoch) (seq : Nat) :=
  let ys := b.submitted m l k
  decide (b.basis.length = k.threshold ∧ b.ids.length ≤ k.roots.length ∧ b.ids.Nodup ∧
    moments q0 (k.threshold - 1) (pairs b.basis) = true ∧
    moments q1 (k.threshold - 1) (pairs b.basis) = true) &&
    (b.ids.all (b.shareOk v k seq (sumU ys) (digestU m ys)) && b.extra.all b.extraOk)

/-- The inputs at the parent guard. No independently supplied aggregate,
plaintext order, witness, dealer polynomial, secret or mask. -/
def check (v : Receiver) (m : Market) (l : Ladder) (k : Epoch) (installed : Dg)
    (number seq : Nat) (scope : Words) (xs : List SpendPub) (ds : List Words) (b : Batch) :=
  header m l k installed number seq scope b &&
    (b.ordersOk v m l k xs ds && b.openingOk v m l k seq)

/-! ## Mathematical interpretation of the installed key -/

structure Deal where
  secret : FlowCoeffs
  error : FlowCoeffs
  slot : Slot
  books : Nat → Book

def Deal.ideal (d : Deal) (m : Market) (ys : List Submission) :=
  d.slot.reply d.secret (sumU ys) (digestU m ys)

def Deal.matches (d : Deal) (m : Market) (l : Ladder) (k : Epoch) (seq : Nat) (b : Batch) :=
  let ys := b.submitted m l k
  decide (d.slot.degree = k.threshold - 1 ∧ bounded d.secret = true ∧ bounded d.error = true ∧
    (∀ i ∈ List.finRange 256, (d.slot.noise i).natAbs ≤ 2048 * 2^64) ∧
    (∀ j ∈ List.finRange flowRank, ∀ i ∈ List.finRange 256,
      k.publicKey j i = epochPubKey k.matrix d.secret d.error j i)) &&
    b.ids.all fun i => (d.books i).consistent (b.replies i) k seq
      (d.slot.secret d.secret i) (d.slot.pad i) (d.ideal m ys i)

variable {v : Receiver} {m : Market} {l : Ladder} {k : Epoch} {installed : Dg}
  {number seq : Nat} {scope : Words} {xs : List SpendPub} {ds : List Words} {b : Batch}

/-- A failure of knowledge is charged to the accepted FlowAdmissionProof,
with the same six draws, binary rows and both systems of integer sums. -/
def AdmissionMiss (v : Receiver) (m : Market) (l : Ladder) (k : Epoch) (b : Batch) : Prop :=
  ∃ p ∈ b.admissions, p.accept v m l k = true ∧
    ¬ ∃ w, (p.wire.entry w).check m l k = true

def ExceptionAt (m : Market) (l : Ladder) (k : Epoch) (seq : Nat) (b : Batch) (d : Deal) : Prop :=
  let ys := b.submitted m l k
  (∃ x ∈ ys, Exceptional m l k.matrix d.secret d.error (alphabet q0) (alphabet q1) x) ∨
  ∃ r ∈ b.basis, let a := b.replies r.id
                 let book := d.books r.id
                 Fork k seq a book ∨ (a.trace book).miss (d.ideal m ys r.id)

/-- The second branch exposes a missing deal/transform justification.
Where such data exist, the final branch must locate a failure for every
consistent interpretation, precluding a free choice of a bad opening. -/
def Failure (v : Receiver) (m : Market) (l : Ladder) (k : Epoch) (seq : Nat) (b : Batch) : Prop :=
  AdmissionMiss v m l k b ∨ (¬ ∃ d : Deal, d.matches m l k seq b = true) ∨
    ((∃ d : Deal, d.matches m l k seq b = true) ∧
     ∀ d : Deal, d.matches m l k seq b = true → ExceptionAt m l k seq b d)

/-- Recover all the public pins from the same successful check. -/
theorem pins (ok : check v m l k installed number seq scope xs ds b = true) :
    installed = epochRef k ∧ installed ≠ Dg.zero ∧ k.number = number ∧
    k.first ≤ seq ∧ seq < k.first + k.slots ∧ k.scope = scope ∧ k.venue = m.venue ∧
    scope.length = 4 ∧ m.Shaped ∧ l.most.toNat ≤ 2^30 ∧
    xs = b.admissions.map (fun p => p.wire.spend) ∧
    ds = b.admissions.map (fun p => p.wire.digest m.venue) ∧
    (∀ p ∈ b.admissions, p.accept v m l k = true) ∧
    ∀ i ∈ b.ids, (b.replies i).check k seq (sumU (b.submitted m l k))
      (digestU m (b.submitted m l k)) = true := by
  obtain ⟨h, rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨cur, params⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨n, a, bnd, _, _, nz, ref⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp cur).2
  obtain ⟨acc, len, venue, _, hv, hm, hg, ne, _, _, _, _, cap⟩ := of_decide_eq_true params
  obtain ⟨ordersOk, openingOk⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨ord, checks⟩ := Bool.and_eq_true_iff.mp ordersOk
  obtain ⟨_, _, names, digests, _⟩ := of_decide_eq_true ord
  have names' : xs = b.admissions.map (fun p => p.wire.spend) := by
    apply orderWords_injective
    rw [List.map_map]
    exact names
  refine ⟨ref, nz, n, a, bnd, acc, venue, len, ⟨hv, hm, hg, ne⟩, cap, names', digests,
    List.all_eq_true.mp checks, ?_⟩
  intro i hi
  have allOk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp openingOk).2).1
  have share := List.all_eq_true.mp allOk i hi
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp share).2).2

/-- Any available interpretation of the installed dealer must justify
the actual aggregate, or have a specific failure. Never choose a deal to
make a collision true. -/
theorem aggregate_at (ok : check v m l k installed number seq scope xs ds b = true)
    {d : Deal} (dealt : d.matches m l k seq b = true) :
    let ys := b.submitted m l k
    AdmissionMiss v m l k b ∨ ExceptionAt m l k seq b d ∨
    ∃ rs, Resolved m l k.matrix d.secret d.error ys rs ∧
      fromWire ys b.mask = sumSchedules ((orders rs).map Order.schedule) := by
  classical
  intro ys
  obtain ⟨_, _, _, _, _, _, _, _, market, most, _, _, admitted, shares⟩ := pins ok
  obtain ⟨params, books⟩ := Bool.and_eq_true_iff.mp dealt
  obtain ⟨degree, hs, hp, hf, pub⟩ := of_decide_eq_true params
  have pk : k.publicKey = epochPubKey k.matrix d.secret d.error :=
    funext fun j => funext fun i => pub j (List.mem_finRange j) i (List.mem_finRange i)
  by_cases extracted : ∀ p ∈ b.admissions, ∃ w, (p.wire.entry w).check m l k = true
  case neg =>
    obtain ⟨p, bad⟩ := Classical.not_forall.mp extracted
    have mem : p ∈ b.admissions := Classical.byContradiction fun h => bad fun m => absurd m h
    exact .inl ⟨p, mem, admitted p mem, fun w => bad fun _ => w⟩
  have passed : ∀ x ∈ ys, Passed m l k.matrix d.secret d.error (alphabet q0) (alphabet q1) x := by
    intro x hx
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp hx
    obtain ⟨w, yes⟩ := extracted p mem
    exact ShieldedFlowAggregate.Entry.passed (x := p.wire.entry w) rfl pk yes
  rcases resolve market most (alphabet_nodup _) (alphabet_nodup _)
      (alphabet_length _) (alphabet_length _) ys passed with ⟨rs, r⟩ | bad
  case inr => exact .inr (.inl (.inl bad))
  have active : ∀ r ∈ b.basis, r.id ∈ b.ids := fun r hr =>
    List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  let trace := fun i => (b.replies i).trace (d.books i)
  by_cases regular : ∀ r ∈ b.basis, (trace r.id).check (d.ideal m ys r.id) = true
  case neg =>
    obtain ⟨i, bad⟩ := Classical.not_forall.mp regular
    have mem : i ∈ b.basis := Classical.byContradiction fun h => bad fun a => absurd a h
    have h := active i mem
    have fork := (Answer.recover (shares i.id h) (List.all_eq_true.mp books i.id h)).resolve_left
      (fun e => bad fun _ => e)
    exact .inr (.inl (.inr ⟨i, mem, .inl fork⟩))
  obtain ⟨ord, opened⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨_, n, _⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ord).1
  obtain ⟨_, _, _, lo, hi⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp opened).1
  rw [← degree] at lo hi
  rcases opening d.slot d.secret (sumU ys) (digestU m ys) (moments_checked lo)
      (moments_checked hi) trace regular with opened | ⟨i, hi, bad⟩
  · have pad : IntNormLe (2048 * 2^64) d.slot.noise := fun i => hf i (List.mem_finRange i)
    have cap : ys.length ≤ 48 := by simpa only [ys, Batch.submitted, List.length_map] using n
    exact .inr (.inr ⟨rs, r, exact_of_resolved r (key_bound hs) (key_bound hp) most cap
      (flood_bound pad (digestU m ys)) opened⟩)
  · exact .inr (.inl (.inr ⟨i, hi, .inr bad⟩))

theorem aggregate (ok : check v m l k installed number seq scope xs ds b = true) :
    let ys := b.submitted m l k
    Failure v m l k seq b ∨
    ∃ s pk rs, Resolved m l k.matrix s pk ys rs ∧
      fromWire ys b.mask = sumSchedules ((orders rs).map Order.schedule) := by
  classical
  intro ys
  by_cases miss : AdmissionMiss v m l k b
  · exact .inl (.inl miss)
  by_cases good : ∃ d : Deal, d.matches m l k seq b = true
  case neg => exact .inl (.inr (.inl good))
  by_cases bad : ∀ d : Deal, d.matches m l k seq b = true → ExceptionAt m l k seq b d
  · exact .inl (.inr (.inr ⟨good, bad⟩))
  obtain ⟨d, hd⟩ := Classical.not_forall.mp bad
  have valid : d.matches m l k seq b = true :=
    Classical.byContradiction fun h => hd fun a => absurd a h
  exact .inr ⟨d.secret, d.error, ((aggregate_at ok valid).resolve_left miss).resolve_left
    (fun h => hd fun _ => h)⟩

/-- Same public orders and waiting records through the charged transition. -/
theorem clear_public {d slot idx : Nat} {old : List Waits} {reserve : Nat × Nat}
    {paid : Option Nat} {r : Result}
    (ok : check v m l k installed number seq scope xs ds b = true)
    (hd : 2*d < 64) (spends : Each (Spent d scope m.venue slot) xs ds)
    (run : settle l (fromWire (b.submitted m l k) b.mask) xs (table m old) reserve idx paid = some r) :
    Failure v m l k seq b ∨ ∃ s pk,
      Clearance m l k.matrix s pk (b.submitted m l k) b.mask xs d scope slot old reserve r := by
  obtain ⟨_, _, _, _, _, _, _, len, market, _, same, _⟩ := pins ok
  rcases aggregate ok with failure | ⟨s, pk, rs, found⟩
  · exact .inl failure
  obtain ⟨os, ops, live⟩ := spend_openings hd len spends
  have intent : xs.map SpendPub.intent = (b.submitted m l k).map Submission.cm := by
    rw [same, Batch.submitted, List.map_map, List.map_map]; rfl
  have fee : xs.map SpendPub.keep₁ = (b.submitted m l k).map Submission.fee := by
    rw [same, Batch.submitted, List.map_map, List.map_map]; rfl
  refine .inr ⟨s, pk, ⟨rs, found⟩, ⟨os, ops⟩, live, ?_, ?_⟩
  · intro rows zs resolved aligned
    obtain ⟨escrow, fees⟩ := output_names aligned
    rw [escrow, fees, intent, fee, ← resolved.submitted, List.map_map, List.map_map]
    exact ⟨rfl, rfl⟩
  · intro rows zs resolved eq aligned _ _ _ good hashed step
    exact settle_backed market resolved eq intent fee aligned good (change_hashes aligned hashed) step run

/-- A missing admission, a rejected share or a mismatch with the
predecessor's public statement blocks replay before any clearance. -/
theorem refused (bad :
    installed = Dg.zero ∨ installed ≠ epochRef k ∨ number ≠ k.number ∨
    seq < k.first ∨ k.first + k.slots ≤ seq ∨ scope ≠ k.scope ∨ m.venue ≠ k.venue ∨
    ds ≠ b.admissions.map (fun p => p.wire.digest m.venue) ∨
    (∃ p ∈ b.admissions, v.admit (p.call v.profile m l k) = false) ∨
    ∃ i ∈ b.ids, (b.replies i).check k seq (sumU (b.submitted m l k))
      (digestU m (b.submitted m l k)) = false) :
    check v m l k installed number seq scope xs ds b = false := by
  cases ok : check v m l k installed number seq scope xs ds b with
  | false => rfl
  | true =>
    obtain ⟨ref, nz, n, lo, hi, acc, venue, _, _, _, _, dig, adm, shares⟩ := pins ok
    exfalso
    rcases bad with e | e | e | e | e | e | e | e | ⟨p, h, e⟩ | ⟨i, h, e⟩
    · exact nz e
    · exact e ref
    · exact e n.symm
    · exact Nat.not_lt_of_ge lo e
    · exact Nat.not_lt_of_ge e hi
    · exact e acc.symm
    · exact e venue.symm
    · exact e dig
    · have yes := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (adm p h)).2).2
      exact Bool.noConfusion (e.symm.trans yes)
    · exact Bool.noConfusion (e.symm.trans (shares i h))

/-- An authorized receiver that checks no admissions cannot pass an
empty selection or a nonempty selection. -/
theorem unavailable (h : ∀ c, v.admit c = false) :
    check v m l k installed number seq scope xs ds b = false := by
  cases ok : check v m l k installed number seq scope xs ds b with
  | false => rfl
  | true =>
    have ordersOk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
    have n := (of_decide_eq_true (Bool.and_eq_true_iff.mp ordersOk).1).1
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil b.admissions (show b.admissions ≠ [] by
      intro e; rw [e, List.length_nil] at n; omega)
    have no : check v m l k installed number seq scope xs ds b = false := by
      apply refused
      right; right; right; right; right; right; right; right
      exact .inl ⟨p, hp, h _⟩
    exact ok.symm.trans no

section Flat

open Dsig.Verifier Dsig.Verifier.FlatCHidModel Dsig.Verifier.FlatCStmt
open Dsig.Verifier.SlabStatement (stmtWords bytesWords)
open Dsig.BinField (BinExt320)

/-- Public uniform-plan parameters from the flat verifier. -/
structure Layout where
  plan : List UInt64
  rows : UInt64
  pad : UInt64
  masks : UInt64
  shapes : List UInt64
  layout : List UInt64
  root : List UInt64

def Call.gateDigest (c : Call) := Dsig.Emit.turboShake256List c.slbc.data.toList 0x22 50
def Call.pub (c : Call) := c.publicWords.map fun x => x.toNat.toUInt64
def Call.ctx (c : Call) := c.context.flatMap le8

private def tag := "dsig-slab/slab-circuit/transcript/v1".toUTF8.data.toList
private def mode := "dsig-spine/zk/pcs/uniform/v1".toUTF8.data.toList

def Call.binding (c : Call) (p : Layout) :=
  hidingBinding tag mode p.plan p.rows p.pad p.masks p.shapes p.layout c.gateDigest
    c.pub c.ctx c.profile.val.toUInt64 p.root

/-- Check the binding in the flat words without reading a bank. -/
def bound (w : UInt64 → UInt64) (p : Layout) (c : Call) :=
  let ws := c.binding p
  decide (w 0 = 2) && (decide ((w 1).toNat = ws.length) &&
    (List.range ws.length).all fun i => decide (w (3 + UInt64.ofNat i) = ws.getD i 0))

/-- An actual order of the accepted batch at the compiled hiding
receiver. For every interpretation of the bank, the transcript contains
the complete statement, including its context, at the plan offset.
This is the binding step. Knowledge of the common trace remains the
separate, located `AdmissionMiss` alternative. -/
theorem admission_log (ok : check v m l k installed number seq scope xs ds b = true)
    {p : Admission} (hp : p ∈ b.admissions) (layout : Layout)
    (E : HFlatEnv BinExt320) (bank : Nat → BinExt320)
    (hw : FlatC.wordsOk (HTk E bank) = true)
    (hb : bound E.w layout (p.call v.profile m l k) = true) :
    let c := p.call v.profile m l k
    v.admit c = true ∧
    ∃ pre post : List (FlatFS.TOp BinExt320),
      (FlatC.verify (T := HTk E bank) HFlatSt.init).log =
        pre ++ (stmtWords (bytesWords c.gateDigest) c.pub c.ctx).map FlatFS.TOp.absorb ++ post ∧
      pre.length = hidingOffset tag mode layout.plan layout.shapes layout.layout := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, admitted, _⟩ := pins ok
  obtain ⟨ending, bind⟩ := Bool.and_eq_true_iff.mp hb
  let c := p.call v.profile m l k
  have verified : checkBinding (E.clear bank) (c.binding layout) = true := bind
  exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (admitted p hp)).2).2,
    verify_hid_absorbs E bank hw (of_decide_eq_true ending) _ _
      (hiding_binding_stmtAt (E.clear bank) tag mode layout.plan layout.rows layout.pad layout.masks
        layout.shapes layout.layout c.gateDigest c.pub c.ctx c.profile.val.toUInt64 layout.root
        (binding_of_check verified))⟩

end Flat

#assert_std_axioms refused unavailable admission_log pins aggregate_at aggregate clear_public

end PanZk.Zkvm.ShieldedFlowPublic

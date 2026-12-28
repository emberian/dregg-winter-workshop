-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedFlowChecks
import PanZk.Zkvm.ShieldedFlowShares
import Dsig.Emit.TurboShake

/-!
# The ordered aggregate for a charged private clearing

One selection produces the escrow and fee commitments, crowd-bound order
digests, decompressed submissions, admission draws and the U used for the
opening. The admission chain digest is a different field. The seat proofs
cover the venue and U. A spend verifier must check `orderBinding` on the
corresponding digest in this list. Summing U cannot establish that order.

This is a trace theorem for an authenticated, dealt base epoch in its
covered window. It does not authenticate the epoch, derive the deal from
a live ceremony, extract proofs from bytes or prove a random-oracle bound.
-/

namespace PanZk.Zkvm.ShieldedFlowAggregate

open PanZk.Pool
open PanZk.Pool.FlowCurve
open PanZk.Pool.FlowKeeperSettle (Market Order)
open PanZk.Pool.FlowOrderAdmission (Ladder)
open PanZk.Pool.FlowOrderAdmission.Compact (Draw settings checkAdmission)
open PanZk.Pool.FlowSilentHandover (LagrangeMomentsAtZero)
open PanZk.Pool.MultiVenueSuperposition (crtVecSumBatch keyMask)
open PanZk.Pool.SwapClear (Word)
open PanZk.Zkvm.ShieldedPublicLiquidity (SpendPub)
open PanZk.Zkvm.ShieldedFlowOpening (orders)
open PanZk.Zkvm.ShieldedFlowCompact
open PanZk.Zkvm.ShieldedFlowShares
open PanZk.Keccak.TurboShake50Slab (turbo50)
open Dsig.Compiler.SlabKeccak (le8)
open Dsig.Spine.PrimeField (PField)

set_option autoImplicit false

private def frame (b : List UInt8) := le8 (BitVec.ofNat 64 b.length) ++ b

/-- `shielded_note::hash32` takes the low 32 bytes of the length-framed digest. -/
def hash32 (label : String) (parts : List (List UInt8)) : Words :=
  (turbo50 (frame label.toUTF8.data.toList ++ parts.flatMap frame)).take 4

theorem hash32_length (label : String) (parts : List (List UInt8)) :
    (hash32 label parts).length = 4 := by simp [hash32]

def orderBinding (scope venue : List Word) (untilSlot : Nat) (digest : List Word) : List Word :=
  hash32 "solana-squared.flow-order/v2"
    [scope.flatMap le8, venue.flatMap le8, le8 (BitVec.ofNat 64 untilSlot), digest.flatMap le8]

theorem orderBinding_length (scope venue : List Word) (untilSlot : Nat) (digest : List Word) :
    (orderBinding scope venue untilSlot digest).length = 4 := hash32_length _ _

inductive Crowd where
  | strict | tradeNow | publicMaker
  deriving DecidableEq

def Crowd.label : Crowd → String
  | .strict => "solana-squared.flow-ciphertext/v1"
  | .tradeNow => "solana-squared.flow-ciphertext/v1/trade-now"
  | .publicMaker => "solana-squared.flow-ciphertext/v1/public-maker"

def crowdAllows (cs : List Crowd) : Bool :=
  decide (2 ≤ cs.length ∧ (Crowd.strict ∈ cs →
    3 ≤ (cs.filter fun c => decide (c ≠ .publicMaker)).length))

/-- The standing maker is excluded from the strict crowd count. -/
theorem crowd_controls :
    crowdAllows [.publicMaker, .strict, .tradeNow] = false ∧
    crowdAllows [.strict, .strict, .tradeNow] = true ∧
    crowdAllows [.publicMaker, .tradeNow] = true ∧ crowdAllows [.tradeNow] = false := by decide

/-- Each entry is a parsed FLOWORD1 envelope and its corresponding spend.
`blocks` is the available XOF prefix per admission draw. An incomplete
prefix fails the length checks. -/
structure WireOrder where
  spend : SpendPub
  crowd : Crowd
  u : Array UInt8
  w : Array UInt8
  chain : Words
  blocks : Nat

/-- Only the extracted-trace checker has this extra field. -/
structure Entry where
  spend : SpendPub
  crowd : Crowd
  u : Array UInt8
  w : Array UInt8
  chain : Words
  blocks : Nat
  witness : Nat → Word

def Entry.wireOrder (x : Entry) : WireOrder :=
  ⟨x.spend, x.crowd, x.u, x.w, x.chain, x.blocks⟩

def WireOrder.entry (x : WireOrder) (w : Nat → Word) : Entry :=
  ⟨x.spend, x.crowd, x.u, x.w, x.chain, x.blocks, w⟩

def WireOrder.wire (venue : Words) (x : WireOrder) :=
  "FLOWORD1".toUTF8.data.toList ++ (x.spend.intent ++ venue).flatMap le8 ++ x.u.toList ++ x.w.toList

def WireOrder.digest (venue : Words) (x : WireOrder) := hash32 x.crowd.label [x.wire venue]

private def readLE (bs : Array UInt8) (start n : Nat) : Nat :=
  (List.range n).foldr (fun i v => (bs[start+i]?.getD 0).toNat + 256 * v) 0

private def unpack (x shift : Nat) : Nat × Nat :=
  (x * 2^shift % q0, x * 2^shift % q1)

/-- Four 106-bit coefficients in 53 bytes, little-endian. Each slice
touches at most 14 bytes. The second component uses 13 bytes per slot. -/
def WireOrder.U (x : WireOrder) : CrtVecFlow := fun j i =>
  let bit := (256 * j.val + i.val) * 106
  unpack (readLE x.u (bit / 8) 14 / 2^(bit % 8) % 2^106) 16

def WireOrder.W (x : WireOrder) : CrtPoly := fun i => unpack (readLE x.w (13 * i.val) 13) 18

private theorem unpack_lt (x n : Nat) :
    (unpack x n).1 < q0 ∧ (unpack x n).2 < q1 :=
  ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

/-- The public matrix is the expansion of the installed seed, supplied
by the caller. The seat roots belong to this same epoch. -/
structure Epoch where
  scope : Words
  venue : Words
  seed : Words
  matrix : Fin flowRank → CrtVecFlow
  publicKey : CrtVecFlow
  number : Nat
  first : Nat
  slots : Nat
  threshold : Nat
  weights : List Nat
  pubkeys : List Words
  roots : List Words

/-- The seed expands row by row. For each pair of indices, take 256
low residues before starting the high limb, with no block reset. -/
private def expandAt (k : Epoch) (blocks : Nat) (i j : Fin flowRank) : List Nat :=
  let msg := "ssq/flow-curve/A-ntt/v1".toUTF8.data.toList ++ k.seed.flatMap le8 ++
    [i.val.toUInt8, j.val.toUInt8]
  let stream := (Dsig.Emit.turboShake256List msg 0x1f (136 * blocks)).toArray
  let step := fun (xs : List Nat) (n : Nat) =>
    let v := readLE stream (8*n) 8 % 2^61
    if v < (if xs.length < 256 then q0 else q1) then v :: xs else xs
  (((List.range (17 * blocks)).foldl step []).reverse).take 512

def Epoch.expanded (k : Epoch) (blocks : Nat) :=
  decide (∀ i ∈ List.finRange flowRank, ∀ j ∈ List.finRange flowRank,
    expandAt k blocks i j =
      ((List.finRange 256).map fun c => (k.matrix i j c).1) ++
      ((List.finRange 256).map fun c => (k.matrix i j c).2))

def Epoch.digest (k : Epoch) : Words :=
  let words := (List.finRange flowRank).flatMap fun j =>
    (List.finRange 256).flatMap fun i =>
      [BitVec.ofNat 64 (k.publicKey j i).1, BitVec.ofNat 64 (k.publicKey j i).2]
  (turbo50 ("ssq/flow-admit-key/v1".toUTF8.data.toList ++ (k.seed ++ words).flatMap le8)).take 4

/-- Admission always uses the bare ciphertext hash. Consent is in the
separate digest presented to the spend verifier. -/
def WireOrder.statement (m : Market) (l : Ladder) (k : Epoch) (x : WireOrder) : Words :=
  let bare := hash32 Crowd.strict.label [x.wire m.venue]
  let inner := hash32 "solana-squared.flow-admit/v1"
    [m.venue.flatMap le8, x.spend.intent.flatMap le8, x.chain.flatMap le8, bare.flatMap le8]
  hash32 "ssq/flow-admit/v2"
    [inner.flatMap le8, x.spend.keep₁.flatMap le8, k.digest.flatMap le8, (settings m l).flatMap le8]

/-- `sample_poly_mod` discards the remainder of the 136-byte block
when a polynomial fills. Partial final polynomials are never used. -/
def sample (q : Nat) (statement : Words) (eqIdx blocks : Nat) : List (PField q) :=
  let input := "ssq/flow-admit-eq/v2".toUTF8.data.toList ++ statement.flatMap le8 ++ [eqIdx.toUInt8]
  let stream := (Dsig.Emit.turboShake256List input 0x1f (136 * blocks)).toArray
  let step := fun (acc : List (PField q) × List (PField q)) (b : Nat) =>
    let more := (List.range 17).filterMap fun i =>
      let n := readLE stream (136 * b + 8 * i) 8 % 2^61
      if h : n < q then some (⟨n,h⟩ : PField q) else none
    let p := acc.2 ++ more
    if 256 ≤ p.length then (acc.1 ++ p.take 256, []) else (acc.1, p)
  (((List.range blocks).foldl step ([], [])).1).take 6656

def draw (q : Nat) (statement : Words) (start blocks : Nat) : Draw q :=
  ⟨sample q statement start blocks, sample q statement (start + 1) blocks,
    sample q statement (start + 2) blocks⟩

def WireOrder.submission (m : Market) (l : Ladder) (k : Epoch) (x : WireOrder) : Submission :=
  let st := x.statement m l k
  ⟨x.spend.intent, x.spend.keep₁, x.chain, x.U, x.W,
   draw q0 st 0 x.blocks, draw q1 st 3 x.blocks⟩

def Entry.wire (venue : Words) (x : Entry) := x.wireOrder.wire venue
def Entry.digest (venue : Words) (x : Entry) := x.wireOrder.digest venue
def Entry.U (x : Entry) := x.wireOrder.U
def Entry.W (x : Entry) := x.wireOrder.W
def Entry.statement (m : Market) (l : Ladder) (k : Epoch) (x : Entry) := x.wireOrder.statement m l k
def Entry.submission (m : Market) (l : Ladder) (k : Epoch) (x : Entry) :=
  x.wireOrder.submission m l k

variable {m : Market} {l : Ladder} {a : Fin flowRank → CrtVecFlow} {s pk : FlowCoeffs}
  {scope : Words} {seq : Nat} {xs : List SpendPub} {digests : List Words}
  {ys : List Submission}

def WireOrder.shaped (m : Market) (l : Ladder) (k : Epoch) (x : WireOrder) :=
  let y := x.submission m l k
  decide (x.u.size = 84800 ∧ x.w.size = 3328 ∧ x.spend.untilSlot < 2^64 ∧
    y.cm ≠ List.replicate 4 0#64 ∧ y.cm.length = 4 ∧ y.fee.length = 4 ∧ y.dg.length = 4 ∧
    (∀ v ∈ [y.low.a,y.low.b,y.low.c], v.length = 6656) ∧
    (∀ v ∈ [y.high.a,y.high.b,y.high.c], v.length = 6656))

def Entry.check (m : Market) (l : Ladder) (k : Epoch) (x : Entry) :=
  let y := x.submission m l k
  x.wireOrder.shaped m l k &&
  checkAdmission m l y.cm y.fee y.dg
    (y.low.fold (ciphertextRows q0 psi0 inv256Q0 Prod.fst k.matrix k.publicKey y.u y.w))
    (y.high.fold (ciphertextRows q1 psi1 inv256Q1 Prod.snd k.matrix k.publicKey y.u y.w)) x.witness

theorem Entry.passed {k : Epoch} {x : Entry} (ka : k.matrix = a) (kb : k.publicKey = epochPubKey a s pk)
    (ok : x.check m l k = true) :
    Passed m l a s pk (alphabet q0) (alphabet q1) (x.submission m l k) := by
  unfold Entry.check at ok
  dsimp only at ok
  obtain ⟨shape, rows⟩ := Bool.and_eq_true_iff.mp ok
  unfold WireOrder.shaped at shape
  obtain ⟨_, _, _, _, cm, fee, _, lo, hi⟩ := of_decide_eq_true shape
  rw [ka, kb] at rows
  exact passed_of_checks cm fee (fun _ _ => unpack_lt _ _) (fun _ => unpack_lt _ _)
    (fun v h => ⟨lo v h, fun z _ => mem_alphabet z⟩)
    (fun v h => ⟨hi v h, fun z _ => mem_alphabet z⟩) rows

/-! ## Authenticating the share trace

These paths are for the base venue exponent 1. Each leaf contains the
same 26 secret rows for both rounds, then the two blinding rows. The
polynomials in the extracted tape are private proof data. Neither the
opening request nor the settlement publishes the deal.
-/

private def raw (domain : String) (bs : List UInt8) : Words :=
  (turbo50 (domain.toUTF8.data.toList ++ bs)).take 4

private def bytes (h : Words) := h.flatMap le8

def ascend : Words → Nat → List Words → Words
  | h, _, [] => h
  | h, j, b :: bs =>
    let pair := if j % 2 = 0 then h ++ b else b ++ h
    ascend (raw "ssq/flow-share/node/v1" (bytes pair)) (j / 2) bs

structure Query where
  place : Fin 2048
  salt : List UInt8
  way : List Words

structure Proof where
  slotRoot : Words
  path : List Words
  tape : Reply
  queries : List Query
  blocks : Nat

private def le (n : Nat) := le8 (BitVec.ofNat 64 n)

def shareStatement (slotRoot : Words) (value : CrtPoly) (key : Words) (seat seq : Nat) (dg : List UInt8) :=
  let numbers := (List.finRange 256).flatMap fun i =>
    le (value i).1 ++ le (value i).2
  raw "ssq/flow-share/statement/v1"
    (bytes key ++ bytes slotRoot ++ (le seat).take 2 ++ le seq ++ dg ++ numbers)

def interleaved (lo hi : List Nat) : List Nat := (lo.zip hi).flatMap fun z => [z.1, z.2]

private def shownBytes {q : Nat} (t : Tape q) (j : Fin 2) :=
  (t.round j).shown.coeffs.flatMap fun x => le x.val

def samplePlaces (shown : List UInt8) (st : Words) : List Nat :=
  let msg := "ssq/flow-share/places/v1".toUTF8.data.toList ++ bytes st ++ shown
  let stream := (Dsig.Emit.turboShake256List msg 0x1f (72 * 8)).toArray
  (List.range 72).map fun i => readLE stream (8*i) 8 % 2048

/-- The share verifier draws a pair per coordinate. A rejected word is
replaced before moving to the other prime. -/
def sampleWeights (blocks : Nat) (st : Words) : List Nat :=
  let msg := "ssq/flow-share/combination/v1".toUTF8.data.toList ++ bytes st
  let stream := (Dsig.Emit.turboShake256List msg 0x1f (136 * blocks)).toArray
  let step := fun (xs : List Nat) (i : Nat) =>
    let v := readLE stream (i*8) 8 % 2^61
    if v < (if xs.length % 2 = 0 then q0 else q1) then v :: xs else xs
  (((List.range (17 * blocks)).foldl step []).reverse).take 1024

def Proof.statement (p : Proof) := shareStatement p.slotRoot p.tape.value
def Proof.weights (p : Proof) := sampleWeights p.blocks
def Proof.samples (p : Proof) :=
  samplePlaces ((List.finRange 2).flatMap fun j => shownBytes p.tape.lo j ++ shownBytes p.tape.hi j)

def rowValues {q : Nat} [Dsig.Spine.PrimeField.PrimeModulus q]
    (t : Tape q) (j : Fin 2048) : List Nat :=
  let x := t.places.getD j.val (PField.ofNat 0)
  ((t.round 0).rows.map fun r => (r.1.eval x).val) ++
    (List.finRange 2).map fun k => ((t.round k).blind.eval x).val

def Query.auth (root : Words) (vals : List Nat) (z : Query) :=
  let leaf := raw "ssq/fsl" (z.salt ++ vals.flatMap le)
  decide (z.salt.length = 16 ∧ z.way.length = 11 ∧ (∀ w ∈ z.way, w.length = 4) ∧
    ascend leaf z.place.val z.way = root)

def Query.check (p : Proof) (z : Query) :=
  z.auth p.slotRoot (interleaved (rowValues p.tape.lo z.place) (rowValues p.tape.hi z.place))

/-- The roots, places and coordinates behind the seat's authenticated
openings, including the unturned pad. -/
def grid {q : Nat} [Dsig.Spine.PrimeField.PrimeModulus q]
    (t : Tape q) (gen : Nat) (zs : List Query) (part : Nat × Nat → Nat)
    (key : CrtVecFlow) (pad : CrtPoly) :=
  let root := powMod gen ((q-1)/256) q
  let place := powMod gen ((q-1)/2048) q
  let rows := (t.round 0).rows.map Prod.fst
  let values := ((List.finRange flowRank).map key ++ [pad]).map fun col =>
    (List.finRange 256).map fun i => part (col i)
  decide (2 ≤ gen ∧ gen < q ∧ powMod gen ((q-1)/2) q = q - 1 ∧
    (∀ j ∈ List.range gen, 2 ≤ j → powMod j ((q-1)/2) q ≠ q - 1) ∧
    t.roots = ((List.range 256).map fun j => PField.ofNat (powMod root j q)) ∧
    t.places = ((List.range 2048).map fun j => PField.ofNat (gen * powMod place j q)) ∧
    t.opened = (zs.map fun z => t.places.getD z.place.val (PField.ofNat 0)) ∧
    (t.round 1).rows.map Prod.fst = rows ∧
    (rows.map fun r => t.roots.map fun x => (r.eval x).val) = values)

def Proof.auth (p : Proof) (k : Epoch) (seq seat : Nat) (dg : List UInt8)
    (key : CrtVecFlow) (pad : CrtPoly) (gens : Nat × Nat) :=
  let root := k.roots.getD seat []
  let st := p.statement root seat seq dg
  let ws := (List.finRange 2).flatMap fun j => interleaved
    ((p.tape.lo.round j).weights.map PField.val) ((p.tape.hi.round j).weights.map PField.val)
  decide (seat < k.roots.length ∧ p.slotRoot.length = 4 ∧
    p.path.length = (k.slots - 1).log2 + (if k.slots ≤ 1 then 0 else 1) ∧
    (∀ w ∈ p.path, w.length = 4) ∧ ascend p.slotRoot (seq - k.first) p.path = root ∧
    ws = p.weights st ∧ p.queries.map (fun z => z.place.val) = p.samples st ∧
    (∀ z ∈ p.queries, z.check p = true) ∧
    grid p.tape.lo gens.1 p.queries Prod.fst key pad = true ∧
    grid p.tape.hi gens.2 p.queries Prod.snd key pad = true)

structure Evidence where
  epoch : Epoch
  seq : Nat
  items : List Entry
  indices : List Nat
  slot : Slot
  seats : List Seat
  proofs : Nat → Proof
  generators : Nat × Nat
  matrixBlocks : Nat

def Evidence.selected (e : Evidence) := e.indices.filterMap fun i => e.items[i]?
def Evidence.submitted (e : Evidence) (m : Market) (l : Ladder) :=
  e.selected.map (Entry.submission m l e.epoch)
def Evidence.mask (e : Evidence) := interpolate e.seats fun i => (e.proofs i).tape.value

def sumU (ys : List Submission) := crtVecSumBatch (ys.map Submission.u)
def digestU (m : Market) (ys : List Submission) := batchDigest m.venue (sumU ys)

def Evidence.ideal (e : Evidence) (m : Market) (s : FlowCoeffs) (ys : List Submission) :=
  e.slot.reply s (sumU ys) (digestU m ys)

/-- Finite moment check for the exact reconstruction basis. -/
def moments (q d : Nat) (ps : List (Nat × Nat)) : Bool :=
  decide ((ps.map Prod.snd).sum % q = 1 % q ∧
    ∀ i ∈ List.range d, (ps.map fun p =>
      (p.2 * FlowSilentHandover.npowMod p.1 (i+1) q) % q).sum % q = 0)

theorem moments_checked {q d : Nat} {ps : List (Nat × Nat)} (h : moments q d ps = true) :
    LagrangeMomentsAtZero q d ps := by
  obtain ⟨one, zero⟩ := of_decide_eq_true h
  refine ⟨one, ?_⟩
  intro i lo hi
  cases i with
  | zero => omega
  | succ i => exact zero i (List.mem_range.mpr (by omega))

def bounded (x : FlowCoeffs) :=
  (List.finRange flowRank).all fun j =>
    (List.finRange 256).all fun i => decide ((x j i).natAbs ≤ 2^40)

theorem key_bound {x : FlowCoeffs} (h : bounded x = true) : KeyBound (2^40) x := by
  intro j i
  unfold bounded at h
  have v := List.all_eq_true.mp h j (List.mem_finRange j)
  exact of_decide_eq_true (List.all_eq_true.mp v i (List.mem_finRange i))

variable {e : Evidence} {mask : CrtPoly}

def Epoch.shaped (k : Epoch) :=
  decide (k.scope.length = 4 ∧ k.seed.length = 4 ∧ k.number < 2^64 ∧
    k.slots ≤ 2^20 ∧ k.first + k.slots < 2^64 ∧
    k.roots.length ≤ 2048 ∧ k.pubkeys.length = k.roots.length ∧
    k.weights.length = k.roots.length ∧ k.pubkeys.Nodup ∧
    (∀ w ∈ k.weights, 0 < w ∧ w < 2^64) ∧
    (∀ v ∈ k.pubkeys, v.length = 4 ∧ v ≠ List.replicate 4 0#64) ∧
    ∀ v ∈ k.roots, v.length = 4)

/-- The installed public epoch is an input. All the predicates below are
checks of that epoch, the selected wire list and the proof witnesses.
The mask is an interpolation of actual replies, never a claimed decryption. -/
structure Checked (m : Market) (l : Ladder) (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (scope : Words) (seq : Nat) (xs : List SpendPub) (digests : List Words)
    (ys : List Submission) (mask : CrtPoly) (e : Evidence) : Prop where
  market : m.Shaped
  most : l.most.toNat ≤ 2^30
  price : 0 < l.most.toNat ∧ 0 < l.base.toNat ∧ 0 < l.size.toNat ∧
    l.base.toNat + 127 * l.step.toNat < 2^64
  expanded : e.epoch.expanded e.matrixBlocks = true
  account : e.epoch.scope = scope
  venue : e.epoch.venue = m.venue
  sequence : e.seq = seq
  window : e.epoch.first ≤ seq ∧ seq < e.epoch.first + e.epoch.slots
  shape : e.epoch.shaped = true
  matrix : e.epoch.matrix = a
  publicKey : e.epoch.publicKey = epochPubKey a s pk
  indices : e.indices.Pairwise (· < ·) ∧ ∀ i ∈ e.indices, i < e.items.length
  spends : xs = e.selected.map Entry.spend
  ordered : digests = e.selected.map (Entry.digest m.venue)
  submitted : ys = e.submitted m l
  count : 2 ≤ ys.length ∧ ys.length ≤ 48
  consent : crowdAllows (e.selected.map Entry.crowd) = true
  admitted : ∀ x ∈ e.selected, x.check m l e.epoch = true
  secret : KeyBound (2^40) s
  noise : KeyBound (2^40) pk
  pad : IntNormLe (2048 * 2^64) e.slot.noise
  basis : e.seats.length = e.epoch.threshold ∧ e.epoch.threshold = e.slot.degree + 1 ∧
    (e.seats.map Seat.id).Nodup
  lo : LagrangeMomentsAtZero q0 e.slot.degree (pairs e.seats)
  hi : LagrangeMomentsAtZero q1 e.slot.degree (pairs e.seats)
  paths : ∀ r ∈ e.seats, (e.proofs r.id).auth e.epoch seq r.id (digestU m ys)
    (e.slot.secret s r.id) (e.slot.pad r.id) e.generators = true
  opened : ∀ r ∈ e.seats, (e.proofs r.id).tape.check (e.ideal m s ys r.id) = true
  combined : mask = e.mask

theorem Checked.intent (h : Checked m l a s pk scope seq xs digests ys mask e) :
    xs.map SpendPub.intent = ys.map Submission.cm := by
  rw [h.spends, h.submitted, Evidence.submitted, List.map_map, List.map_map]
  rfl

theorem Checked.fee (h : Checked m l a s pk scope seq xs digests ys mask e) :
    xs.map SpendPub.keep₁ = ys.map Submission.fee := by
  rw [h.spends, h.submitted, Evidence.submitted, List.map_map, List.map_map]
  rfl

theorem Checked.digest (h : Checked m l a s pk scope seq xs digests ys mask e) :
    ∀ d ∈ digests, d.length = 4 := by
  rw [h.ordered]
  intro d hd
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
  exact hash32_length _ _

def checkEpoch (m : Market) (s pk : FlowCoeffs) (scope : Words) (seq : Nat) (e : Evidence) :=
  let k := e.epoch
  decide (k.scope = scope ∧ k.venue = m.venue ∧ e.seq = seq ∧
    (k.first ≤ seq ∧ seq < k.first + k.slots) ∧ k.shaped = true ∧
    k.expanded e.matrixBlocks = true ∧
    ∀ j ∈ List.finRange flowRank, ∀ i ∈ List.finRange 256,
      k.publicKey j i = epochPubKey k.matrix s pk j i)

def checkOrders (m : Market) (l : Ladder) (e : Evidence) :=
  decide ((m.venue.length = 4 ∧ m.money.length = 4 ∧ m.goods.length = 4 ∧ m.money ≠ m.goods) ∧
    l.most.toNat ≤ 2^30 ∧
    (0 < l.most.toNat ∧ 0 < l.base.toNat ∧ 0 < l.size.toNat ∧ l.base.toNat + 127 * l.step.toNat < 2^64) ∧
    (e.indices.Pairwise (· < ·) ∧ ∀ i ∈ e.indices, i < e.items.length) ∧
    (e.submitted m l).length ≤ 48 ∧ crowdAllows (e.selected.map Entry.crowd) = true) &&
    e.selected.all (Entry.check m l e.epoch)

def checkOpening (m : Market) (s pk : FlowCoeffs) (seq : Nat) (ys : List Submission) (e : Evidence) :=
  decide (bounded s = true ∧ bounded pk = true ∧
    (∀ i ∈ List.finRange 256, (e.slot.noise i).natAbs ≤ 2048 * 2^64) ∧
    (e.seats.length = e.epoch.threshold ∧ e.epoch.threshold = e.slot.degree + 1 ∧
      (e.seats.map Seat.id).Nodup) ∧
    moments q0 e.slot.degree (pairs e.seats) = true ∧
    moments q1 e.slot.degree (pairs e.seats) = true) &&
    ((e.seats.all fun r => (e.proofs r.id).auth e.epoch seq r.id (digestU m ys)
      (e.slot.secret s r.id) (e.slot.pad r.id) e.generators) &&
     (e.seats.all fun r => (e.proofs r.id).tape.check (e.ideal m s ys r.id)))

/-- All three checkers share one epoch and selection. -/
def check (m : Market) (l : Ladder) (s pk : FlowCoeffs) (scope : Words) (seq : Nat) (e : Evidence) :=
  checkEpoch m s pk scope seq e && (checkOrders m l e &&
    checkOpening m s pk seq (e.submitted m l) e)

/-- Construct all four public lists and the mask from one checked batch. -/
theorem checked_of_check (ok : check m l s pk scope seq e = true) :
    Checked m l e.epoch.matrix s pk scope seq (e.selected.map Entry.spend)
      (e.selected.map (Entry.digest m.venue)) (e.submitted m l) e.mask e := by
  obtain ⟨epoch, rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ordersOk, openOk⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨acc, venue, seqEq, window, shape, expanded, pub⟩ := of_decide_eq_true epoch
  obtain ⟨terms, adm⟩ := Bool.and_eq_true_iff.mp ordersOk
  obtain ⟨⟨v, b, g, ne⟩, most, price, idx, cap, consent⟩ := of_decide_eq_true terms
  obtain ⟨limits, checks⟩ := Bool.and_eq_true_iff.mp openOk
  obtain ⟨hs, hp, hf, seats, lo, hi⟩ := of_decide_eq_true limits
  obtain ⟨paths, shares⟩ := Bool.and_eq_true_iff.mp checks
  have minCount := (of_decide_eq_true consent).1
  rw [List.length_map] at minCount
  refine ⟨⟨v, b, g, ne⟩, most, price, expanded, acc, venue, seqEq, window, shape, rfl, ?_, idx,
    rfl, rfl, rfl, ⟨?_, cap⟩, consent, List.all_eq_true.mp adm, key_bound hs, key_bound hp, ?_, seats,
    moments_checked lo, moments_checked hi, List.all_eq_true.mp paths, List.all_eq_true.mp shares, rfl⟩
  · exact funext fun j => funext fun i => pub j (List.mem_finRange j) i (List.mem_finRange i)
  · simpa only [Evidence.submitted, List.length_map] using minCount
  · exact fun i => hf i (List.mem_finRange i)

/-- The precise alternatives refer to the checked submission or to a
base seat and its actual opening trace for this venue and U. -/
def Failure (m : Market) (l : Ladder) (a : Fin flowRank → CrtVecFlow) (s pk : FlowCoeffs)
    (ys : List Submission) (e : Evidence) : Prop :=
  (∃ x ∈ ys, Exceptional m l a s pk (alphabet q0) (alphabet q1) x) ∨
  ∃ r ∈ e.seats, (e.proofs r.id).tape.miss (e.ideal m s ys r.id)

/-- Use both projections of the resolved list. The very same ordered
entries supply U, W and the admitted schedules. -/
theorem exact_of_resolved {rs : List Witness} (r : Resolved m l a s pk ys rs)
    (hs : KeyBound (2^40) s) (hp : KeyBound (2^40) pk) (most : l.most.toNat ≤ 2^30)
    (cap : ys.length ≤ 48) {f : Fin 256 → Int} (hf : IntNormLe (2048 * 2^64) f)
    (sh : mask = crtAdd (keyMask (flowHat s) (sumU ys)) (encodeIntPoly f)) :
    fromWire ys mask = sumSchedules ((orders rs).map Order.schedule) := by
  let os := rs.map fun p => (p.1.ord, p.1.bs)
  let cs := os.map (admissionEntry a s pk)
  have hu : sumU ys = crtVecSumBatch (cs.map (·.u)) := by
    unfold sumU
    rw [← r.submitted, List.map_map]
    simp only [cs, os, List.map_map]
    exact congrArg crtVecSumBatch (List.map_congr_left fun p h =>
      (r.same p h).1.symm.trans (r.linked p h).1)
  have hw : ys.map Submission.w = cs.map (·.w) := by
    rw [← r.submitted, List.map_map]
    simp only [cs, os, List.map_map]
    exact List.map_congr_left fun p h => (r.same p h).2.symm.trans (r.linked p h).2
  rw [← r.submitted, List.length_map] at cap
  have exactSum : OpensExactly (flowHat s) cs f := by
    refine computed_batch_exact (B := 48) (market := m) a hs hp (Nat.le_refl _) most os
      (by simpa only [os, List.length_map] using cap) (Nat.le_refl _) ?_ f hf
    intro o ho
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp ho
    exact ⟨_, _, _, _, r.admitted p mem⟩
  rw [fromWire, hw, sh, hu, exactSum.2]
  simp only [cs, os, orders, List.map_map, Function.comp_def, admissionEntry_wide]

theorem aggregate (h : Checked m l a s pk scope seq xs digests ys mask e) :
    (∃ rs, Resolved m l a s pk ys rs ∧
      fromWire ys mask = sumSchedules ((orders rs).map Order.schedule)) ∨
    Failure m l a s pk ys e := by
  have passed : ∀ x ∈ ys, Passed m l a s pk (alphabet q0) (alphabet q1) x := by
    rw [h.submitted]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact Entry.passed h.matrix h.publicKey (h.admitted y hy)
  rcases resolve h.market h.most (alphabet_nodup q0) (alphabet_nodup q1)
      (alphabet_length q0) (alphabet_length q1) ys passed with ⟨rs, r⟩ | bad
  · rcases opening e.slot s (sumU ys) (digestU m ys) h.lo h.hi
        (fun i => (e.proofs i).tape) h.opened with eq | bad
    · exact .inl ⟨rs, r, exact_of_resolved r h.secret h.noise h.most h.count.2
        (flood_bound h.pad (digestU m ys)) (h.combined.trans eq)⟩
    · exact .inr (.inr bad)
  · exact .inr (.inl bad)

/-- With one evidence record there cannot be a second list, choice of
digests, account, sequence or mask. Includes reordering unequal entries. -/
theorem Checked.unique (h : Checked m l a s pk scope seq xs digests ys mask e)
    {scope' : Words} {seq' : Nat} {xs' : List SpendPub} {ds' : List Words}
    {ys' : List Submission} {mask' : CrtPoly}
    (k : Checked m l a s pk scope' seq' xs' ds' ys' mask' e) :
    scope = scope' ∧ seq = seq' ∧ xs = xs' ∧ digests = ds' ∧ ys = ys' ∧ mask = mask' :=
  ⟨h.account.symm.trans k.account, h.sequence.symm.trans k.sequence, h.spends.trans k.spends.symm,
    h.ordered.trans k.ordered.symm, h.submitted.trans k.submitted.symm, h.combined.trans k.combined.symm⟩

/-- An unavailable slot cannot be cleared even if all signatures verify. -/
theorem uncovered (outside : seq < e.epoch.first ∨ e.epoch.first + e.epoch.slots ≤ seq) :
    check m l s pk scope seq e = false := by
  cases ok : check m l s pk scope seq e with
  | false => rfl
  | true =>
    have := (checked_of_check ok).window
    omega

/-- The two primes interpolate on the same nonempty basis. Incrementing
one weight breaks the moment test. -/
theorem three_seat_controls :
    let ss : List Seat := [⟨0, 3⟩, ⟨1, modulusQ - 3⟩, ⟨2, 1⟩]
    let changed : List Seat := [⟨0, 4⟩, ⟨1, modulusQ - 3⟩, ⟨2, 1⟩]
    moments q0 2 (pairs ss) = true ∧ moments q1 2 (pairs ss) = true ∧
    moments q0 2 (pairs changed) = false ∧ moments q1 2 (pairs changed) = false := by
  decide +kernel

/-- End-to-end statement from the checked private traces, using the
computed public objects directly. -/
theorem aggregate_of_check (ok : check m l s pk scope seq e = true) :
    let batch := e.submitted m l
    (∃ rs, Resolved m l e.epoch.matrix s pk batch rs ∧
      fromWire batch e.mask = sumSchedules ((orders rs).map Order.schedule)) ∨
    Failure m l e.epoch.matrix s pk batch e :=
  aggregate (checked_of_check ok)

#assert_std_axioms Checked.unique uncovered three_seat_controls aggregate_of_check
#assert_std_axioms crowd_controls orderBinding_length Entry.passed checked_of_check exact_of_resolved aggregate

end PanZk.Zkvm.ShieldedFlowAggregate

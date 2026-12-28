-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaJointInner
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaRecords
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanJointReceiver
import PanZk.Zkvm.SolanaSquaredPool5FlowClearTransition
import SolanaLift.Vault.CustodyHeaderHistory
import SolanaLift.Vault.Clean
import SolanaLift.Ran.Plain

/-!
# Reconstruct the joint opening from a custody cut

The receiver needs a trusted view of the predecessor vault and the cut at
that vault and raw settlement index. The latter includes both schedules
and the installed policy. The vault alone lacks the logical header cursor,
both chains, the step instance and the Flow reference.

Given those reads, derive the interval, trail and link from the actual
packets of a particular opening of the child. The records comparison uses
the same puts as the book. Compare the result to all 36 public words.
A missing Flow read fails even under a policy with no Flow authority.

External obligations remain. Authenticate the account and cut, including
the installed window descriptor and deal (or independent installation).
Supply the physical child opening, published bodies, ZODA openings, tips,
approval data and complete list of Flow parents of each packet. Their
transaction predecessors, installed descriptors, slots and same-transaction
payments still need authentication. This module neither derives those facts from a V3 receipt nor
alters the live vault.
-/

namespace SolanaLift.Vault.Settle.CustodyHeader.Inner

open PanZk.Zkvm PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book hiding Row
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint
open PanZk.Zkvm.MlDsaBook (arrBytes spongeC)
open PanZk.WitnessedCall.Quorum (padWith)
open SolanaLift.Ran (keccak)

set_option autoImplicit false

/-- Trusted checkpoint at a particular (vault, batch_seq). The two
schedules may change epochs at different absolute sequence numbers. -/
structure Window where
  headers : CommitteeHandover.Shares
  custody : CommitteeHandover.Shares
  first : Word
  trail : Dg
  link : Dg
  step : Dg
  epoch : Word
  committee : Dg
  encryption : Dg
  sealLog : Word
  mode : Word
  flow : Dg

/-- Only clearing legs, with the exact 21 outputs of each D12 parent.
`none` means the information is unavailable. -/
abbrev Legs := Packet → Option (List (List Word))
abbrev Keys := Dg → Option ShieldedFlowAggregate.Epoch

def leg (x : Opening) (outs : List Word) : Bool :=
  decide (outs.length = 21 ∧ outs.getD 0 0#64 = Pool5FlowClear.clearTag ∧
    dgAt outs 13 = x.installed ∧ dgAt outs 17 = x.flow)

theorem parent_leg {x : Opening} {f : Pool5FlowClear.Frame} (inst : f.inst = x.installed)
    (tx : Dg) (nonce : Word) (m : PanZk.Pool.FlowClearMove.Out) :
    leg x (Pool5FlowClear.output f tx x.flow nonce m) = true := by
  unfold leg
  exact decide_eq_true ⟨rfl, rfl, inst, rfl⟩

def present (keys : Keys) (read : Legs) (x : Opening) (b : Packet) : Bool :=
  match read b with
  | none => false
  | some [] => true
  | some (o :: os) =>
    match keys x.flow with
    | none => false
    | some k => decide (x.mode ≠ 0#64) &&
      Pool5FlowClear.current k x.flow x.epoch.toNat b.row.seq && (o :: os).all (leg x)

/-- A nonempty list is covered at this header's absolute index. The
reference is recomputed using the epoch's public key and share roots. -/
theorem covered {keys : Keys} {read : Legs} {x : Opening} {b : Packet}
    (ok : present keys read x b = true) :
    read b = some [] ∨
      ∃ os k, read b = some os ∧ os ≠ [] ∧ keys x.flow = some k ∧
        x.mode ≠ 0#64 ∧ k.number = x.epoch.toNat ∧ k.first ≤ b.row.seq ∧
        b.row.seq < k.first + k.slots ∧ x.flow ≠ Dg.zero ∧ x.flow = Pool5FlowClear.epochRef k ∧
        ∀ o ∈ os, o.length = 21 ∧ o.getD 0 0#64 = Pool5FlowClear.clearTag ∧
          dgAt o 13 = x.installed ∧ dgAt o 17 = x.flow := by
  unfold present at ok
  split at ok
  · contradiction
  · exact .inl (by assumption)
  · rename_i o os h
    split at ok
    · contradiction
    · rename_i k hk
      obtain ⟨left, all⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨mode, now⟩ := Bool.and_eq_true_iff.mp left
      obtain ⟨epoch, lo, hi, _, _, nz, ref⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp now).2
      exact .inr ⟨_, k, h, List.cons_ne_nil _ _, hk, of_decide_eq_true mode, epoch, lo, hi,
        nz, ref, fun a ha => of_decide_eq_true (List.all_eq_true.mp all a ha)⟩

/-- Evidence for one clearing call. Authenticate root and inbox at the
transaction's immediate predecessor within the packet. The installed
receiver, prior terms and position in the packet come from that read. -/
structure Parent where
  installed : Pool5FlowClear.Installed
  root : Dg
  inbox : Word
  prior : Pool5FlowClear.Prior
  trace : SemVmLinks.Trace
  batch : Pool5FlowClear.BatchInput

abbrev Parents := Packet → Option (List Parent)

/-- Fill the parent's window from this reconstruction. In particular
the parent cannot choose either the step instance or the Flow reference. -/
def Parent.before (p : Parent) (x : Opening) : Pool5FlowClear.Prior :=
  {p.prior with joint := x}

def project (x : Opening) (b : Packet) : List Parent → Option (List (List Word))
  | [] => some []
  | p :: ps => do
    if p.prior.seq.toNat ≠ b.row.seq then none else
      let e ← Pool5FlowClear.executeParent p.installed p.root p.inbox (p.before x) p.trace p.batch
      let rest ← project x b ps
      return e.outputs (p.before x) (SemVmLinks.heapOf p.trace.arena) :: rest

def observations (read : Parents) (x : Opening) : Legs :=
  fun b => (read b).bind (project x b)

/-- Match the exact ordered list, including its empty case. Each
successful row retains both the account openings and the parent run. -/
def CheckedLegs (x : Opening) (b : Packet) (ps : List Parent) (os : List (List Word)) : Prop :=
  os.length = ps.length ∧
  ∀ i (hi : i < ps.length),
    let p := ps[i]
    p.prior.seq.toNat = b.row.seq ∧
    ∃ (checked : Pool5FlowClear.checkTrace p.trace = true) (e : Pool5FlowClear.Effect),
      dgAt (SemVmRegionsEmit.entrySettledRoots.map p.trace.entry) 0 = e.digest ∧
      Pool5FlowClear.Received p.installed p.root p.inbox (p.before x) (Pool5FlowClear.ofTrace p.trace checked) p.batch e ∧
      Pool5FlowClear.current p.batch.epoch x.flow x.epoch.toNat b.row.seq = true ∧
      os[i]? = some (e.outputs (p.before x) (SemVmLinks.heapOf p.trace.arena)) ∧
      leg x (e.outputs (p.before x) (SemVmLinks.heapOf p.trace.arena)) = true

theorem projected {x : Opening} {b : Packet} {ps : List Parent} {os : List (List Word)}
    (ok : project x b ps = some os) : CheckedLegs x b ps os := by
  induction ps generalizing os with
  | nil =>
    cases ok
    exact ⟨rfl, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | cons p ps ih =>
    rw [project] at ok
    split at ok
    · contradiction
    · rename_i ne
      have seq : p.prior.seq.toNat = b.row.seq := Classical.byContradiction ne
      obtain ⟨e, run, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rest, tail, ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      obtain ⟨checked, _, committed, h⟩ := Pool5FlowClear.executeParent_sound run
      obtain ⟨inst, _, _, _, current, _⟩ := h.window
      obtain ⟨length, all⟩ := ih tail
      refine ⟨by simp [length], ?_⟩
      intro i hi
      cases i with
      | zero =>
        refine ⟨seq, checked, e, committed, h, ?_, rfl, parent_leg (x := x)
          (f := (Pool5FlowClear.ofTrace p.trace checked).frame) inst _ _ _⟩
        rw [← seq]
        exact current
      | succ i => exact all i (Nat.lt_of_succ_lt_succ hi)

def u64 (v : List UInt8) (p : Nat) := w64 (Keep.bytesNat ((v.drop p).take 8))
def block (v : List UInt8) (p : Nat) := Keep.dgOfBytes ((v.drop p).take 32)

/-- The packed fee has seven bytes, the last byte is the log. The
raw V3 inbox chain and the header deposit link remain separate. -/
def priorOK (v : List UInt8) (w : Window) (s : Settled) : Bool :=
  let n := u64 v Clean.v3ConsumedSeq
  let tip := u64 v Clean.v3InboxSeq
  decide (v.length = Clean.vaultV3Len ∧ v.take 8 = "SSQVAULT".toUTF8.data.toList ∧
    v[Clean.v3Frozen]? = some 0 ∧ Keep.bytesNat ((v.drop Clean.v3ForcedFee).take 7) ≤ 2^32 ∧
    w.epoch = u64 v Clean.v3Epoch ∧ w.committee = block v Clean.v3CommitteeRoot ∧
    w.encryption = block v Clean.v3EpochEncKey ∧
    w.sealLog = w64 (v.getD Clean.v3SealWindowLog2 0).toNat ∧
    s.pre = block v Clean.v3StateRoot ∧ (u64 v Clean.v3LastL1RefSlot).toNat ≤ s.ref.toNat ∧
    (s.committee ≠ Dg.zero → s.committee = w.committee) ∧
    n.toNat ≤ s.consumedTo.toNat ∧ s.consumedTo.toNat ≤ tip.toNat ∧
    (s.consumedTo = n → s.inbox = Dg.zero) ∧
    (s.consumedTo ≠ n → s.consumedTo = tip → s.inbox = block v Clean.v3InboxChain))

/-- Assemble all 43 suffix words. The body is the decoded net write
stream, with no digest argument. The packet comparison below checks the
natural-number additions before the converted endpoint can be used. -/
def assemble (v : List UInt8) (w : Window) (bs : List Packet) (z : Keep.Payload) : Opening :=
  let i := u64 v Clean.v3ConsumedSeq
  ⟨u64 v Clean.v3BatchSeq, w.first, w64 (w.first.toNat + bs.length), i,
    w.trail, trailOver keccak w.trail (bs.map (digest keccak)),
    w.link, linkChain keccak w.link i.toNat (deposits bs), w.step, u64 v Clean.v3Epoch,
    block v Clean.v3CommitteeRoot, block v Clean.v3EpochEncKey,
    w64 (v.getD Clean.v3SealWindowLog2 0).toNat, w.mode, w.flow,
    Keep.kept z.done z.registry z.counts z.sums z.entries⟩

/-- The lookup is keyed by the public vault and the raw counter read from
its prior account. Neither comes from an opening proposed by the prover. -/
def rebuild (prior : Dg → Option (List UInt8)) (installed : Dg → Word → Option Window)
    (keys : Keys) (read : Parents) (s : Settled) (child : Dg) (ps : List Part)
    (bs : List Packet) (z : Keep.Payload) : Option Opening := do
  let v ← prior s.vault
  let w ← installed s.vault (u64 v Clean.v3BatchSeq)
  let x := assemble v w bs z
  if priorOK v w s && checkPackets keccak ⟨w.headers, w.custody, x⟩ s child ps bs &&
      bs.all (present keys (observations read x) x) then some x else none

variable {prior : Dg → Option (List UInt8)} {installed : Dg → Word → Option Window}
  {keys : Keys} {read : Parents} {s : Settled} {child : Dg} {ps : List Part} {bs : List Packet}
  {z : Keep.Payload} {x : Opening}

theorem rebuilt (ok : rebuild prior installed keys read s child ps bs z = some x) :
    ∃ v w, prior s.vault = some v ∧ installed s.vault (u64 v Clean.v3BatchSeq) = some w ∧
      priorOK v w s = true ∧ x = assemble v w bs z ∧
      checkPackets keccak ⟨w.headers, w.custody, x⟩ s child ps bs = true ∧
      ∀ b ∈ bs, present keys (observations read x) x b = true := by
  unfold rebuild at ok
  obtain ⟨v, pv, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨w, pw, ok⟩ := Option.bind_eq_some_iff.mp ok
  try dsimp only at ok
  split at ok
  · rename_i good
    cases ok
    simp only [Bool.and_eq_true, List.all_eq_true] at good
    exact ⟨v, w, pv, pw, good.1.1, rfl, good.1.2, good.2⟩
  · contradiction

theorem checked_parents (ok : rebuild prior installed keys read s child ps bs z = some x)
    {b : Packet} (hb : b ∈ bs) :
    ∃ inputs os, read b = some inputs ∧ observations read x b = some os ∧ CheckedLegs x b inputs os := by
  obtain ⟨_, _, _, _, _, _, _, all⟩ := rebuilt ok
  have good := all b hb
  cases eq : observations read x b with
  | none => simp [present, eq] at good
  | some os =>
    obtain ⟨inputs, found, run⟩ := Option.bind_eq_some_iff.mp eq
    exact ⟨inputs, os, found, rfl, projected run⟩

/-- This is the premise consumed by the static caller's acceptance
theorem. The reader is the projection of the very same physical packets
used for the two chains and the per-header Flow checks. -/
theorem reception {ws : List Word} (ok : rebuild prior installed keys read s child ps bs z = some x)
    (accepted : Caller.checkFrame s x ws = true) :
    Caller.checkRange s x ws child ps (fun j => (bs.map Packet.row)[j - x.first.toNat]?) = true := by
  obtain ⟨v, w, _, _, valid, rfl, packets, _⟩ := rebuilt ok
  simp only [checkPackets, Bool.and_eq_true] at packets
  obtain ⟨⟨⟨cut, _⟩, range⟩, _⟩ := packets
  simp only [placed, decide_eq_true_eq] at cut
  obtain ⟨lower, _, _, _, coupled⟩ := cut
  simp only [priorOK, decide_eq_true_eq] at valid
  obtain ⟨_, _, _, _, _, committee, _, _, _, _, selected, _⟩ := valid
  refine Caller.checkRange_iff.mpr ⟨Caller.checkFrame_iff.mp accepted, range, lower, ?_, ?_⟩
  · intro mode
    obtain ⟨pos, nonzero⟩ := coupled mode
    exact ⟨fun eq => (Nat.ne_of_gt pos) (congrArg BitVec.toNat eq), nonzero⟩
  · exact fun nz => (selected nz).trans committee

/-- Independent receiver computation. Decode the actual record bytes
before rebuilding the statement's suffix. The caller supplies neither
the digest of the records nor the digest of the joint opening. -/
def produce (prior : Dg → Option (List UInt8)) (installed : Dg → Word → Option Window)
    (keys : Keys) (read : Parents) (s : Settled) (child : Dg) (ps : List Part)
    (bs : List Packet) (staged : List UInt8) : Option (List Word) := do
  let z ← Keep.decodeKept staged
  let x ← rebuild prior installed keys read s child ps bs z
  return Caller.frame s x

theorem produced {staged : List UInt8} {ws : List Word}
    (ok : produce prior installed keys read s child ps bs staged = some ws) :
    ∃ body x, Keep.decodeKept staged = some body ∧
      rebuild prior installed keys read s child ps bs body = some x ∧
      ws.length = 36 ∧ ws.take 32 = s.words ∧
      ws.drop 32 = (Keep.keccakDg (jointBytes s x)).words ∧
      Caller.checkRange s x ws child ps (fun j => (bs.map Packet.row)[j - x.first.toNat]?) = true ∧
      ∀ b ∈ bs, present keys (observations read x) x b = true := by
  unfold produce at ok
  obtain ⟨body, decoded, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨x, built, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  have frame := Caller.checkFrame_iff.mpr (rfl : Caller.frame s x = _)
  obtain ⟨a, b⟩ := Caller.split_frame frame
  obtain ⟨_, _, _, _, _, _, _, covered⟩ := rebuilt built
  exact ⟨body, x, decoded, built, Caller.frame_length s x, a, b, reception built frame, covered⟩

#tooth wrong_placement : ∀ {prior installed keys read} {s : Settled} {child ps bs z} {x : Opening} {v},
    prior s.vault = some v → x.raw ≠ u64 v Clean.v3BatchSeq →
    rebuild prior installed keys read s child ps bs z ≠ some x := by
  intro prior installed keys read s child ps bs z x v hv wrong ok
  obtain ⟨_, _, h, _, _, rfl, _⟩ := rebuilt ok
  cases Option.some.inj (hv.symm.trans h)
  exact wrong rfl

#tooth missing_presence : ∀ {prior installed keys read s child ps bs z x b},
    b ∈ bs → read b = none → rebuild prior installed keys read s child ps bs z ≠ some x := by
  intro prior installed keys read s child ps bs z x b hb missing ok
  obtain ⟨_, _, _, _, _, _, _, all⟩ := rebuilt ok
  have good := all b hb
  simp [present, observations, missing] at good

#tooth wrong_trail : ∀ {prior installed keys read s child ps bs z} {x : Opening},
    x.trailOut ≠ trailOver keccak x.trailIn (bs.map (digest keccak)) →
    rebuild prior installed keys read s child ps bs z ≠ some x := by
  intro prior installed keys read s child ps bs z x wrong ok
  obtain ⟨_, _, _, _, _, rfl, _⟩ := rebuilt ok
  exact wrong rfl

#tooth no_authority : ∀ {keys read} {x : Opening} {b o os}, x.mode = 0#64 →
    read b = some (o :: os) → present keys read x b = false := by
  intro keys read x b o os absent has
  apply Bool.eq_false_iff.mpr
  intro ok
  rcases covered ok with empty | ⟨_, _, _, _, _, nonzero, _⟩
  · simp [has] at empty
  · exact nonzero absent

variable {H : Comp} {Q : Asked} {mem : Heap} {P : Permutation} {C : SRec → Prop}
    {fixed pre vault : Dg} {ret : Word} {r : SpanRun H Q P C mem fixed pre vault ret}

/-- Use the same statement, child, physical parts and opened prior ledger
as the checked span. The accepted checkpoint pins the raw placement even
when both histories have identical roots, inbox and exit count. -/
theorem history_of_rebuild {cfg : Config} {E : Type} [Nonempty E]
    {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop} {start : L2State}
    (bc : BookCfg H Q cfg) (ks : Book.Kept H Q start) (root : rootOf H start = pre)
    (queue : ∀ j (hj : j < r.rs.length), cfg.deposits[start.inbox + j]? = some (spanDepositOf H r.rs[j]))
    (along : Closing.ClosedAlong H Q (Closing.ShownBy H Q ev Says (Closing.Runs H Q ev Says) r.inst)
      r.inst pre r.s.post (spanChildOuts mem r.base r.key) ps)
    (ok : rebuild prior installed keys read r.s r.inst ps bs z = some x) :
    Broken H Q ∨
      x.installed = r.inst ∧ x.consumed.toNat = start.inbox ∧
      x.past.toNat = x.first.toNat + bs.length ∧
      bs.map Packet.row = rows vault x.first.toNat pre start.inbox ps ∧
      x.trailOut = trailOver keccak x.trailIn (bs.map (digest keccak)) ∧
      x.linkOut = linkChain keccak x.linkIn start.inbox r.ds ∧
      r.s.inbox = (if r.rs = [] then Dg.zero else linked keccakF24 r.prev r.rs) ∧
      ∃ (as : List (List (Action E))) (t : L2State),
        Passes H cfg (Closing.insideBackend H Q ev Says r.inst) start ps as t ∧
        as.length = bs.length ∧ applyAll cfg (Closing.insideBackend H Q ev Says r.inst) start as.flatten = some t ∧
        Book.Kept H Q t ∧ rootOf H t = r.s.post ∧ r.s.consumedTo.toNat = t.inbox ∧
        as.flatten.flatMap exitsOf = r.es.map (fun e => e.pays H) := by
  obtain ⟨_, _, _, _, _, _, packets, _⟩ := rebuilt ok
  rcases SpanHistory.history (ev := ev) (Says := Says) bc r (Closing.Runs.fold ⟨ps, along⟩) ks root queue with broken | h
  · exact .inl broken
  exact .inr (of_history h along packets)

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemDsl
open PanZk.Zkvm.ProofFission.Book (Below)

/-- Both calls use the same heap. The record loop and first sponge
produce the payload and its digest. The second sponge consumes the
statement returned by the checked child and the opening wires. The
receiver reconstructs its own opening using the authenticated reads.
The only ambiguity after comparison is a clash on two named byte lists. -/
theorem from_runs {book : SemBook} {K : BookContracts book} (at23 : K 23 = spongeC)
    {p n blocks out hashRet : Word} {a b d₀ r₀ c₀ m₀ : Dg}
    (even : p.toNat % 2 = 0) (first : Keep.Header H Q r.s.pre a d₀ r₀ c₀ m₀)
    (last : Keep.Header H Q r.s.post b (recAt mem p) (recAt mem (p + 2#64))
      (recAt mem (p + 4#64)) (recAt mem (p + 6#64)))
    (updates : Keep.Updated H Q mem p n a b) (hash : spongeC mem p blocks (Keep.carry out) hashRet)
    (size : (128 + 193 * n.toNat) / 136 + 1 = blocks.toNat)
    (padding : arrBytes mem p (136 * blocks.toNat) = padWith 1 136 (arrBytes mem p (128 + 193 * n.toNat)))
    (bound : x.kept = pairAt mem (out + w64 (11 * (blocks.toNat - 1))))
    {sp : SpongeRel} {V : Nat → Word} {g : W .mask} {i : Nat} {es : ESt}
    {q dest : W .u64} {statement fields : List (W .u64)}
    (hq : q.id < i) (hd : dest.id < i) (hs : Below statement i) (hx : Below fields i)
    (sv : MlDsaBook.vs V statement = r.s.words) (xv : MlDsaBook.vs V fields = x.words) :
    SemBWP mem sp (ContractCallOk K mem) V g true i es (jointM q dest statement fields)
      (fun j i' _ => i ≤ i' ∧ j.Lt i' ∧ shape x = true ∧
        r.s.words ++ (j.v V).words = Caller.frame r.s x ∧
        ∃ body : Keep.Payload, Keep.decodeKept (arrBytes mem p (128 + 193 * n.toNat)) = some body ∧
          body.entries.length = n.toNat ∧
          Records H Q r.s x body.entries body.done body.registry body.counts body.sums ∧
          ∀ prior installed keys read ps bs,
            produce prior installed keys read r.s r.inst ps bs (arrBytes mem p (128 + 193 * n.toNat)) =
              some (r.s.words ++ (j.v V).words) →
            (∃ y, rebuild prior installed keys read r.s r.inst ps bs body = some y) ∧
            ∀ y, rebuild prior installed keys read r.s r.inst ps bs body = some y →
              (Keep.Clash (jointBytes r.s x) (jointBytes r.s y) ∨
              (x = y ∧ x.installed = r.inst ∧ x.past.toNat = x.first.toNat + bs.length ∧
                x.trailOut = trailOver keccak x.trailIn (bs.map (digest keccak)) ∧
                ∀ packet ∈ bs, present keys (observations read x) x packet = true))) := by
  obtain ⟨body, readBack, len⟩ := decoded even updates
  rw [← pairAt_bytes] at bound
  have records := records_of_runs (s := r.s) (x := x) even first last updates hash size padding bound readBack
  refine (jointM_checked at23 hq hd hs hx sv xv).weaken ?_
  intro j _ _ _ ⟨le, valid, good, _, _, eq⟩
  have frame : r.s.words ++ (j.v V).words = Caller.frame r.s x := by rw [eq]; rfl
  refine ⟨le, valid, good, frame, body, readBack, len, records, ?_⟩
  intro prior installed keys read ps bs accepted
  obtain ⟨other, y, dec, checked, _, _, _, range, _⟩ := produced accepted
  have sameBody : other = body := Option.some.inj (dec.symm.trans readBack)
  subst other
  refine ⟨⟨y, checked⟩, ?_⟩
  intro y' built
  cases Option.some.inj (checked.symm.trans built)
  have same := frame.symm.trans (Caller.checkRange_iff.mp range).1
  rcases (Caller.compared (Caller.checkFrame_iff.mpr same)).2 with ⟨_, rfl⟩ | clash
  · obtain ⟨_, _, _, _, _, _, packets, flow⟩ := rebuilt checked
    obtain ⟨_, key, width, _, _, _, trail, _⟩ := joined packets
    exact .inr ⟨rfl, key, width, trail, flow⟩
  · exact .inl clash

#assert_std_axioms parent_leg covered projected rebuilt checked_parents reception produced
  wrong_placement missing_presence wrong_trail no_authority history_of_rebuild from_runs

end SolanaLift.Vault.Settle.CustodyHeader.Inner

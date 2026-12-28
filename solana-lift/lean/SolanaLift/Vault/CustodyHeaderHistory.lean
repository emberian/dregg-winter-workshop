-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3JointOpening
import SolanaLift.Vault.SettledHistory
import SolanaLift.Vault.CheckLinks

/-!
# A custody cut checked against actual header bytes

Reuse the full header's queue links, exit leaves and history trail. A packet
contains a serialized header and a projection with decoded crossings. The
comparison is against one specific opening of the child, never against a
width inferred from a vault. ZODA publication, validity of the tip, the
predecessor, policy and the opening still need independent verification.
This is a reference check. No change to either vault's instructions.
-/

namespace SolanaLift.Vault.Settle.CustodyHeader

open PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared.Book hiding Row
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint

set_option autoImplicit false

abbrev Hash := List UInt8 → Nat → UInt64

structure Packet where
  raw : List UInt8
  row : Row

def digest (K : Hash) (b : Packet) : Dg := K4 K (tagB "SSQHEAD3" ++ b.raw)

def exitOf (e : PanZk.Zkvm.SolanaSquared.Book.Crossing) : Exit :=
  ⟨e.to, UInt64.ofBitVec e.n, UInt64.ofBitVec e.kind, e.data⟩

def lamports (r : Row) : Nat :=
  (r.exits.map (·.lamports)).sum

/-- The V3 step root is widened to the 50 bytes expected in both header fields. -/
def widened (d : Dg) := dgB d ++ List.replicate 18 (0 : UInt8)

private def front (headers : CommitteeHandover.Shares) (r : Row) :=
  dgB r.vault ++ leB 8 (.ofNat (headers.epochOf r.seq)) ++ leB 8 (.ofNat r.seq) ++
    widened r.pre ++ widened r.post

private def middle (K : Hash) (r : Row) (link : Dg) :=
  let exits := treeRoot (nodeH K) 8 (leaves K r.vault (.ofNat r.seq) (r.exits.map exitOf))
  leB 8 (.ofNat r.inbox) ++ dgB link ++ dgB exits ++ leB 8 (.ofNat (lamports r))

def encode (K : Hash) (headers : CommitteeHandover.Shares) (trail link : Dg) (r : Row)
    (zoda tip : List UInt8) : List UInt8 :=
  front headers r ++ (zoda ++ (middle K r link ++ (tip ++ dgB trail)))

/-- The offsets in Settle include a leading instruction byte. A Header
itself starts at byte zero. Read the opaque fields from this exact packet. -/
def expected (K : Hash) (headers : CommitteeHandover.Shares) (trail link : Dg) (b : Packet) : List UInt8 :=
  encode K headers trail link b.row ((b.raw.drop (hZoda - 1)).take 144) ((b.raw.drop (hTip - 1)).take 38)

theorem encode_ok (K : Hash) (headers : CommitteeHandover.Shares) (t l : Dg) (r : Row)
    (z tip : List UInt8) (hz : z.length = 144) (ht : tip.length = 38) :
    let raw := encode K headers t l r z tip
    raw.length = headerLen ∧ raw = expected K headers t l ⟨raw, r⟩ := by
  intro raw
  have hf : (front headers r).length = hZoda - 1 := by
    simp [front, dgB_length, leB_length, widened, hZoda]
  have hm : (middle K r l).length = 80 := by
    simp [middle, dgB_length, leB_length]
  have zo : (raw.drop (hZoda - 1)).take 144 = z := by
    unfold raw encode
    rw [← hf, List.drop_left, ← hz, List.take_left]
  have ti : (raw.drop (hTip - 1)).take 38 = tip := by
    have n : ((front headers r ++ z) ++ middle K r l).length = hTip - 1 := by
      simp [hf, hz, hm, hZoda, hTip]
    unfold raw encode
    rw [← List.append_assoc, ← List.append_assoc, ← n, List.drop_left, ← ht, List.take_left]
  exact ⟨by simp [raw, encode, hf, hz, ht, hm, dgB_length, hZoda, headerLen],
    by simp only [expected, zo, ti]; rfl⟩

structure Context where
  headers : CommitteeHandover.Shares
  custody : CommitteeHandover.Shares
  opening : Opening

/-- Necessary placement checks from the Rust joint fixture. Each prior
settlement consumed at least one header and crossed no custody boundary.
The full predecessor, policy and voting snapshot are still external. -/
def placed (c : Context) : Bool :=
  let x := c.opening
  decide (x.raw.toNat ≤ x.first.toNat ∧ x.first.toNat ≤ c.custody.start x.raw.toNat ∧
    c.custody.epochOf x.first.toNat = x.epoch.toNat ∧
    (x.raw = 0#64 → x.first = 0#64 ∧ x.trailIn = Dg.zero ∧ x.linkIn = Dg.zero) ∧
    (x.mode = 1#64 → 0 < x.sealLog.toNat ∧ x.encryption ≠ Dg.zero))

def valid (K : Hash) (c : Context) (i : Nat) (trail link : Dg) (b : Packet) : Bool :=
  let r := b.row
  let epoch := c.headers.epochOf r.seq
  decide (b.raw.length = headerLen ∧ r.seq < 2^64 ∧ epoch < 2^64 ∧
    epoch = c.headers.epochOf c.opening.first.toNat ∧
    scheduled c.headers c.custody c.opening r.seq epoch = true ∧
    r.inbox = i + r.deposits.length ∧ r.inbox < 2^64 ∧
    r.exits.length ≤ 256 ∧ lamports r < 2^64 ∧
    b.raw = expected K c.headers trail (linkChain K link i r.deposits) b)

/-- Consume just the supplied packets. Chain indices are absolute. -/
def run (K : Hash) (c : Context) : Nat → Dg → Dg → List Packet → Option (Dg × Dg)
  | _, t, l, [] => some (t, l)
  | i, t, l, b :: bs =>
    if valid K c i t l b then
      run K c (i + b.row.deposits.length) (trailOf K t (digest K b))
        (linkChain K l i b.row.deposits) bs
    else none

def deposits (bs : List Packet) := bs.flatMap (fun b => b.row.deposits)

variable {K : Hash} {c : Context} {i : Nat} {t l t' l' : Dg} {bs : List Packet}

theorem endpoints (h : run K c i t l bs = some (t', l')) :
    t' = trailOver K t (bs.map (digest K)) ∧ l' = linkChain K l i (deposits bs) := by
  induction bs generalizing i t l with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    rw [run] at h
    split at h
    · obtain ⟨ht, hl⟩ := ih h
      refine ⟨ht, ?_⟩
      rw [show deposits (b :: bs) = b.row.deposits ++ deposits bs from rfl, linkChain_append]
      exact hl
    · contradiction

/-- A fold may split only where both chains and the inbox agree. -/
theorem split_run (K : Hash) (c : Context) (i : Nat) (t l : Dg) (as bs : List Packet) :
    run K c i t l (as ++ bs) =
      (run K c i t l as).bind fun e => run K c (i + (deposits as).length) e.1 e.2 bs := by
  induction as generalizing i t l with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append, run, run]
    split
    · rw [ih, show deposits (a :: as) = a.row.deposits ++ deposits as from rfl,
        List.length_append, Nat.add_assoc]
    · rfl

/-- A check on the whole span entails the exact 442-byte comparison
at every position with the chains from precisely the preceding packets. -/
theorem at_leaf {before after : List Packet} {b : Packet}
    (h : run K c i t l (before ++ b :: after) = some (t', l')) :
    let n := i + (deposits before).length
    let tr := trailOver K t (before.map (digest K))
    let prev := linkChain K l i (deposits before)
    b.raw.length = headerLen ∧
    c.headers.epochOf b.row.seq = c.headers.epochOf c.opening.first.toNat ∧
    scheduled c.headers c.custody c.opening b.row.seq (c.headers.epochOf b.row.seq) = true ∧
    b.row.inbox = n + b.row.deposits.length ∧ b.row.inbox < 2^64 ∧
    b.raw = expected K c.headers tr (linkChain K prev n b.row.deposits) b := by
  rw [split_run] at h
  obtain ⟨⟨u,v⟩, front, tail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := endpoints front
  simp only [run] at tail
  split at tail
  · rename_i ok
    simp only [valid, decide_eq_true_eq] at ok
    obtain ⟨size, _, _, epoch, sched, add, bound, _, _, bytes⟩ := ok
    exact ⟨size, epoch, sched, add, bound, bytes⟩
  · contradiction

def checkPackets (K : Hash) (c : Context) (s : Settled) (child : Dg) (ps : List Part)
    (bs : List Packet) : Bool :=
  let x := c.opening
  let rs := bs.map Packet.row
  placed c && decide (bs.length = ps.length) &&
    rangeOK s x child ps (fun j => rs[j - x.first.toNat]?) &&
    decide (run K c x.consumed.toNat x.trailIn x.linkIn bs = some (x.trailOut, x.linkOut))

private theorem flat (vault : Dg) (n : Nat) (pre : Dg) (i : Nat) (ps : List Part) :
    (rows vault n pre i ps).flatMap Row.deposits = (total ps).deposits := by
  induction ps generalizing n pre i with
  | nil => rfl
  | cons p ps ih => simp only [rows, List.flatMap_cons, ih, total, Left.add]

/-- The same accepted range controls the number of packets and every
intermediate root, while the raw bytes determine the trail. The link
is over precisely the deposits of the opening, in order. -/
theorem joined {s : Settled} {child : Dg} {ps : List Part}
    (ok : checkPackets K c s child ps bs = true) :
    let x := c.opening
    x.raw.toNat + 1 < 2^64 ∧ x.installed = child ∧
    x.past.toNat = x.first.toNat + bs.length ∧ s.post = lastRoot s.pre ps ∧
    s.consumedTo.toNat = x.consumed.toNat + (total ps).deposits.length ∧
    bs.map Packet.row = rows s.vault x.first.toNat s.pre x.consumed.toNat ps ∧
    x.trailOut = trailOver K x.trailIn (bs.map (digest K)) ∧
    x.linkOut = linkChain K x.linkIn x.consumed.toNat (total ps).deposits ∧
    run K c x.consumed.toNat x.trailIn x.linkIn bs = some (x.trailOut, x.linkOut) := by
  simp only [checkPackets, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_, len⟩, range⟩, walk⟩ := ok
  obtain ⟨raw, key, width, post, inbox, point⟩ := exact_cut range
  intro x
  have all : bs.map Packet.row = rows s.vault x.first.toNat s.pre x.consumed.toNat ps := by
    apply List.ext_getElem
    · rw [List.length_map, rows_length, len]
    · intro j hj hk
      have h := point j (by rw [rows_length] at hk; exact hk)
      rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk] at h
      exact Option.some.inj h
  have ds : deposits bs = (total ps).deposits := by
    rw [← flat s.vault x.first.toNat s.pre x.consumed.toNat ps, ← all, List.flatMap_map]
    rfl
  obtain ⟨tr, lk⟩ := endpoints walk
  rw [ds] at lk
  rw [len]
  exact ⟨raw, key, width, post, inbox, all, tr, lk, walk⟩

#tooth wrong_place : ∀ (K : Hash) (c : Context) (s : Settled) (child : Dg)
    (ps : List Part) (bs : List Packet), placed c = false →
    checkPackets K c s child ps bs = false := by
  intro K c s child ps bs bad
  simp [checkPackets, bad]

#tooth missing_packet : ∀ (K : Hash) (c : Context) (s : Settled) (child : Dg)
    (ps : List Part) (bs : List Packet), bs.length ≠ ps.length →
    checkPackets K c s child ps bs = false := by
  intro K c s child ps bs ne
  simp [checkPackets, ne]

#tooth wrong_trail : ∀ (K : Hash) (c : Context) (s : Settled) (child : Dg)
    (ps : List Part) (bs : List Packet),
    c.opening.trailOut ≠ trailOver K c.opening.trailIn (bs.map (digest K)) →
    checkPackets K c s child ps bs = false := by
  intro K c s child ps bs ne
  exact Bool.eq_false_iff.mpr fun ok => ne (joined ok).2.2.2.2.2.2.1

/-- Construct a complete packet and both terminal chains from the supplied
crossing and bytes. This exercises the history comparison in isolation.
An accepted child, its queue, data and predecessor still have to be proved. -/
#tooth single_deposit : ∀ (K : Hash) (s : Settled) (step t l : Dg)
    (d : PanZk.Zkvm.SolanaSquared.Book.Crossing) (z tip : List UInt8),
    z.length = 144 → tip.length = 38 →
    let headers : CommitteeHandover.Shares := ⟨32, 32, by decide, by decide⟩
    let custody : CommitteeHandover.Shares := ⟨5, 8, by decide, by decide⟩
    let r : Row := ⟨s.vault, 6, s.pre, s.post, 1, [d], []⟩
    let last := linkDg K l 0 d
    let b : Packet := ⟨encode K headers t last r z tip, r⟩
    let x : Opening := ⟨2, 6, 7, 0, t, trailOf K t (digest K b), l, last, step, 1,
      s.committee, Dg.zero, 0, 0, Dg.zero, Dg.zero⟩
    checkPackets K ⟨headers, custody, x⟩ { s with consumedTo := 1 } step
      [⟨s.post, { deposits := [d], acts := 1 }⟩] [b] = true := by
  intro K s step t l d z tip hz ht headers custody r last b x
  obtain ⟨size, bytes⟩ := encode_ok K headers t last r z tip hz ht
  have he : custody.epochOf 6 = 1 :=
    custody.epochOf_iff.mpr ⟨(by decide : 5 ≤ 6), (by decide : 6 < 13)⟩
  have good : valid K ⟨headers, custody, x⟩ 0 t l b = true := by
    simp only [valid, decide_eq_true_eq]
    refine ⟨size, ?_, ?_, rfl, ?_, rfl, ?_, ?_, ?_, bytes⟩
    · exact (by decide : 6 < 2^64)
    · exact (by decide : 0 < 2^64)
    · simp only [scheduled, decide_eq_true_eq]
      exact ⟨Nat.le_refl 6, (by decide : 6 < 7), True.intro, he⟩
    · exact (by decide : 1 < 2^64)
    · exact (by decide : 0 ≤ 256)
    · exact (by decide : 0 < 2^64)
  have sh : shape x = true := by
    simp only [shape, decide_eq_true_eq]
    exact ⟨(by decide : 2 + 1 < 2^64), (by decide : 6 < 7),
      (by decide : 0 ≤ 8), (by decide : 0 ≤ 2), ⟨fun _ => rfl, fun _ => rfl⟩⟩
  have place : placed ⟨headers, custody, x⟩ = true := by
    simp only [placed, decide_eq_true_eq]
    exact ⟨(by decide : 2 ≤ 6), (by decide : 6 ≤ 13), he,
      fun h => False.elim ((by decide : 2#64 ≠ 0#64) h),
      fun h => False.elim ((by decide : 0#64 ≠ 1#64) h)⟩
  simp only [checkPackets, rangeOK, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨place, rfl⟩, sh, check_iff.mpr ⟨Nat.succ_pos _, rfl, rfl, fun j _ => ?_⟩⟩, ?_⟩
  · rw [Nat.add_sub_cancel_left]
    rfl
  · change run K ⟨headers, custody, x⟩ 0 t l [b] = _
    rw [run, ite_eq_left good]
    rfl

#tooth wrong_link : ∀ (K : Hash) (c : Context) (s : Settled) (child : Dg)
    (ps : List Part) (bs : List Packet),
    c.opening.linkOut ≠ linkChain K c.opening.linkIn c.opening.consumed.toNat (total ps).deposits →
    checkPackets K c s child ps bs = false := by
  intro K c s child ps bs ne
  exact Bool.eq_false_iff.mpr fun ok => ne (joined ok).2.2.2.2.2.2.2.1

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared

/-- Apply the comparison to the child of SpanHistory.from_book. The initial
inbox is forced by the terminal word and the same ordered deposits. Compare
the header chain separately from the V3 link over raw records. -/
theorem of_history {H : Comp} {Q : Asked} {P : Permutation} {C : SRec → Prop} {mem : Heap}
    {fixed pre vault : Dg} {ret : Word} {cfg : Config} {E : Type} {ev : Dg → Backend E}
    {Says : Dg → (Nat → Word) → Prop} {r : SpanRun H Q P C mem fixed pre vault ret}
    {s : L2State} {ps : List Part} (h : Explains cfg ev Says r s)
    (along : Closing.ClosedAlong H Q (Closing.ShownBy H Q ev Says (Closing.Runs H Q ev Says) r.inst)
      r.inst pre r.s.post (spanChildOuts mem r.base r.key) ps)
    (ok : checkPackets K c r.s r.inst ps bs = true) :
    let x := c.opening
    let be := Closing.insideBackend H Q ev Says r.inst
    x.installed = r.inst ∧ x.consumed.toNat = s.inbox ∧
    x.past.toNat = x.first.toNat + bs.length ∧
    bs.map Packet.row = rows vault x.first.toNat pre s.inbox ps ∧
    x.trailOut = trailOver K x.trailIn (bs.map (digest K)) ∧
    x.linkOut = linkChain K x.linkIn s.inbox r.ds ∧
    r.s.inbox = (if r.rs = [] then Dg.zero else linked keccakF24 r.prev r.rs) ∧
    ∃ (as : List (List (Action E))) (t : L2State),
      Passes H cfg be s ps as t ∧ as.length = bs.length ∧ applyAll cfg be s as.flatten = some t ∧
      PanZk.Zkvm.SolanaSquared.Book.Kept H Q t ∧ rootOf H t = r.s.post ∧ r.s.consumedTo.toNat = t.inbox ∧
      as.flatten.flatMap exitsOf = r.es.map (fun x => x.pays H) := by
  obtain ⟨_, _, ds, _, as, t, pass, len, run, kept, post, inbox, word, _, paid, _⟩ := h.2 ps along
  obtain ⟨_, key, width, _, endAt, body, trail, link, _⟩ := joined ok
  rw [ds, ← r.taken.length, word, inbox] at endAt
  have start := Nat.add_right_cancel endAt
  rw [r.svault, r.spre, ← start] at body
  rw [ds, ← start] at link
  have count := congrArg List.length body
  rw [List.length_map, rows_length] at count
  exact ⟨key, start.symm, width, body, trail, link, r.sinbox, as, t, pass, len.trans count.symm,
    run, kept, post, word, paid⟩

#assert_std_axioms encode_ok endpoints split_run at_leaf joined of_history single_deposit
  wrong_place missing_packet wrong_trail wrong_link

end SolanaLift.Vault.Settle.CustodyHeader

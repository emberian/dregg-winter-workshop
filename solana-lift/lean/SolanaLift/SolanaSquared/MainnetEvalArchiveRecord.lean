-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquared.MainnetEvalArchiveHistory

/-!
# The record that a partial settlement reads

Follow just one record, the one supplied as account 5. Check its identity
against an enqueue of this vault. Its position in the journal follows
from the sequence numbers written by enqueue and tested by settlement.
-/

namespace SolanaLift.SolanaSquared.Whole.Archive
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Clean Clean.Inbox AccountScan Clean.Watch
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open Dsig.LastProof.Ext

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 300000

/-- Positions excluded by key for a record of variable length. For a
creation, these are the system payer and potential targets (including
the reserve of a token deposit). For a close or refund, just the record
being closed. Claims have no exclusions at all. -/
def roles : Nat → List Nat
  | 1 => [0, 1]
  | 2 => [0, 2, 6]
  | 3 => [0, 3]
  | 5 | 6 => [1]
  | 7 => [0, 3]
  | _ => []

private def recordWatch (c op : Nat) : Asked where
  c := c
  self := none
  no := roles op
  ours := true
  known := [(aData, word "SSQINBOX")]
  fixed := [(aOwner, some 32), (aLen, none)]
  amt := none_

private def scanned (op : Nat) (body : Stm) :=
  (accountCounts op).all fun c => ends (recordWatch c op) Clean.statements body noLess

private theorem init_ok : scanned opInitVault initVault = true := by decide +kernel
private theorem enqueue_ok : scanned opEnqueue enqueue = true := by decide +kernel
private theorem settle_ok : scanned opSettle settle = true := by decide +kernel
private theorem claim_ok : scanned opClaimExit claimExit = true := by decide +kernel
private theorem close_ok : scanned opCloseConsumedInbox closeConsumedInbox = true := by decide +kernel
private theorem reclaim_ok : scanned opReclaimUnconsumedInbox reclaimUnconsumedInbox = true := by decide +kernel
private theorem escape_ok : scanned opEscapeFrozen escapeFrozen = true := by decide +kernel

/-- The record can be present, aliased or paid lamports. The scan covers
its *whole* data, including the variable payload beyond the linked fields. -/
theorem record_step {S : Runtime} {g₀ g m : GuestMem} {c op D l i : Nat} {A L : Nat → Nat}
    (T : Calls S) (B : Began g₀ g c A L D l) (run : Dispatched S g m op) (hi : i < c)
    (own : ∀ j, j < 4 → ∃ x, wd g (A i + (aOwner + 8*j)) = some x ∧ wd g (D + l + 8*j) = some x)
    (tag : wd g (A i + aData) = some (word "SSQINBOX"))
    (apart : ∀ j ∈ roles op, j < c → A j ≠ A i) :
    (Acc.mk g (A i)).Like ⟨m, A i⟩ ∧ balance ⟨g, A i⟩ ≤ balance ⟨m, A i⟩ := by
  let Γ := ctx S g c A L D l i ((wd g (D + 1)).getD 0)
  have hc := run.counts B
  have eval : ∃ body n, scanned op body = true ∧ body.eval S Clean.statements (n+1) 1 g = .ok m := by
    cases run with
    | initVault r => exact ⟨_, _, init_ok, r⟩
    | enqueue r => exact ⟨_, _, enqueue_ok, r⟩
    | settle r => exact ⟨_, _, settle_ok, r⟩
    | claimExit r => exact ⟨_, _, claim_ok, r⟩
    | closeConsumedInbox r => exact ⟨_, _, close_ok, r⟩
    | reclaimUnconsumedInbox r => exact ⟨_, _, reclaim_ok, r⟩
    | escapeFrozen r => exact ⟨_, _, escape_ok, r⟩
  obtain ⟨body, n, ok, e⟩ := eval
  have h := List.all_eq_true.mp ok c hc
  have F : Fits (recordWatch c op) Γ := by
    refine ⟨B.flat, B.walked, rfl, hi, (fun _ h => by cases h), fun _ => apart, ?_,
      (fun h => by cases h), ?_, (fun _ h => by cases h), ix_amt, (Bool.and_eq_true_iff.mp h).1⟩
    · intro _ j hj
      obtain ⟨_, a, b⟩ := own j hj
      exact a.trans b.symm
    · intro x hx
      cases List.mem_singleton.mp hx
      exact tag
  obtain ⟨s, less, inv⟩ := ends_ok (Γ := Γ) T (fun h => by cases h) h (fun _ => F) e
  have len : (Acc.mk g (A i)).len = L i := by
    change ((wd g (A i + aLen)).getD 0).toNat = _
    rw [B.walked.walk.len i hi, Option.getD_some, lit_toNat (Nat.lt_of_le_of_lt
      (B.walked.walk.most i hi) (by decide))]
  have top := B.walked.walk.top i hi
  have high := B.walked.high
  unfold span at top
  have data : ∀ x : UInt64, A i + aData ≤ x.toNat → x.toNat < A i + aData + L i →
      (memOf m).byte x = (memOf g).byte x := by
    intro x lo up
    apply inv.core.fixed trivial (aLen, none) (by simp [recordWatch])
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [AccountScan.place, Γ, ctx, span]
    have := aData_eq
    have := aLen_eq
    omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj
    exact has_ok F inv.core trivial (a := aOwner) (n := 32) (o := aOwner + 8*j)
      (by rfl) (by omega) (by omega) (by rw [aOwner_eq, least_eq]; omega)
  · exact has_ok F inv.core trivial (a := aLen) (n := 8) (o := aLen)
      (by rfl) (by decide) (by decide) (by decide)
  · intro o ho
    rw [len] at ho
    apply load_same B.flat inv.core.flat inv.core.rd (a := .ofNat (A i + (aData + o))) (w := .b8)
    intro x lo up
    rw [lit_toNat (by omega)] at lo up
    simp only [size] at up
    exact data x (by omega) (by omega)
  · intro o ho
    rw [len] at ho
    change (memOf m).byte (.ofNat (A i + (aData + o))) = _
    apply data <;> rw [lit_toNat (by omega)] <;> omega
  · have le := (inv.track trivial).lam
    obtain same | up := (of_decide_eq_true less : s.res = .same ∧ (s.lam = .same ∨ s.lam = .up)).2
    · rw [same] at le
      exact Nat.le_of_eq (Eq.symm le)
    · rw [up] at le
      exact le

/-- The observations needed at creation are of the account header, first
word and funding only. No digest, sequence or record contents are supplied. -/
structure LiveRecord (I : Dg) (x : Acc) : Prop where
  own : x.own I
  size : 200 ≤ x.len
  tag : x.w 0 = some (word "SSQINBOX")
  paid : 0 < balance x

/-- Which input keys to check between the enqueue and settlement. The
index 6 exclusion only applies on the eight-account token branch. -/
def Available (k : Dg) (r : Past_) : Prop :=
  ∀ j ∈ roles (opcode r), j < AccountScan.num (page r) countAt → key r j ≠ k

section
variable {ι M : Type} {d : Deployment Ext ι M} {r post : Past_} {k v receipt : Dg}
  {front mid back : List Past_} {g m : GuestMem} {A : Nat → Nat} {D l : Nat}

/-- The actual later world contains the record, even across unlogged
bank actions, other handlers, and changes of memory layout. -/
theorem record_at (a : CleanAssumes d)
    (slice : d.setup.runs = front ++ r :: (mid ++ post :: back))
    (made : LiveRecord d.setup.program (post.after k))
    (free : ∀ t ∈ mid, Available k t) :
    (post.after k).Like (r.before k) := by
  let P := fun (_ : List Past_) (W : World) => (post.after k).Like (W k) ∧ 0 < balance (W k)
  suffices P mid r.before from this.1
  refine between a.life.life slice P ⟨Acc.Like.refl _, made.paid⟩ ?_ ?_
  · intro rs X Y h bank
    obtain ⟨lk, paid⟩ := h
    obtain ⟨same, le⟩ := bank k (lk.own_.mpr made.own)
      (by rw [lk.len_]; have := made.size; omega) (funded paid)
    exact ⟨lk.trans_ same, Nat.lt_of_lt_of_le paid (balance_le le)⟩
  · intro t ht rs h
    obtain ⟨lk, paid⟩ := h
    have mem : t ∈ d.setup.runs := by rw [slice]; simp [ht]
    obtain ⟨u, z, c, B, L, J, len, op, walk, b, tag, _, _, turn, run, _⟩ :=
      (solana_squared_clean_history a).steps t mem
    by_cases occurs : ∃ i, i < c ∧ keyOf_ u B i = k
    · obtain ⟨i, hi, ki⟩ := occurs
      have was := turn.given_ i hi
      have after := turn.after i hi
      rw [ki] at was after
      have old := lk.trans_ was.1
      have read := read_page (flat_of_run a.life.life mem) walk b tag run
      have own := owner_words b turn hi (old.own_.mpr made.own)
      have name := (old.data 0 (by have := made.size; omega)).trans made.tag
      have sep : ∀ j ∈ roles op, j < c → B j ≠ B i := by
        intro j hj hc eq
        have check := free t ht
        unfold Available at check
        rw [read.1, page_count (flat_of_run a.life.life mem) walk b] at check
        apply check j hj hc
        rw [read.2 j hc, ← ki]
        unfold keyOf_
        rw [eq]
      obtain ⟨same, le⟩ := record_step (a.calls mem) b run hi own name sep
      change (post.after k).Like (t.after k) ∧ 0 < balance (t.after k)
      rw [after]
      have p : 0 < balance ⟨u, B i⟩ := by unfold balance; rw [was.2]; exact paid
      exact ⟨old.trans_ same, Nat.lt_of_lt_of_le p le⟩
    · change (post.after k).Like (t.after k) ∧ 0 < balance (t.after k)
      rw [turn.rest k (fun i hi e => occurs ⟨i, hi, e.symm⟩)]
      exact ⟨lk, paid⟩

/-- Identify the selected record by its key alone among this vault's
enqueues. Observe it at creation and exclude the specified account roles
only in the strictly later runs. -/
def Selected (I v k : Dg) (mid : List Past_) : Prop :=
  ∃ later post earlier, mid = later ++ post :: earlier ∧ Posted v post ∧ key post 2 = k ∧
    LiveRecord I (created post) ∧ ∀ t ∈ later, Available k t

/-- Neither an empty consumption nor taking the whole inbox requires an
archived account or any observations of account 5. -/
def Selection (I v : Dg) (mid : List Past_) (start : Nat) (g : GuestMem) (A : Nat → Nat) : Prop :=
  ∀ t : UInt64, wd g (A 2 + (aData + 376)) = some t →
    start < t.toNat → wd g (A 1 + (aData + v3InboxSeq)) ≠ some t →
    Selected I v (keyOf_ g A 5) mid

private theorem post_mem {later earlier : List Past_} (h : Posted v post) :
    created post ∈ posts v (later ++ post :: earlier) := by
  classical
  induction later with
  | nil => simp [posts, h]
  | cons r rs ih =>
    rw [List.cons_append, posts]
    split
    · exact List.mem_append_left _ ih
    · exact ih

private theorem index_of_seq {start : Nat} {xs : List Acc} {x : Acc} {t : UInt64}
    (numbered : Numbered start xs) (room : start + (records xs).length < 2 ^ 64)
    (mem : x ∈ xs) (lt : start < t.toNat) (seq : x.w inSeq = some (t - 1)) :
    xs[t.toNat - start - 1]? = some x := by
  obtain ⟨i, hi, hx⟩ := List.getElem_of_mem mem
  have atI := (List.getElem?_eq_getElem hi).trans (congrArg some hx)
  have eq := congrArg UInt64.toNat (Option.some.inj ((numbered i x atI).symm.trans seq))
  rw [records, List.length_map] at room
  have one : (1 : UInt64).toNat = 1 := rfl
  have ge : 1 ≤ t := UInt64.le_iff_toNat_le.mpr (by omega)
  rw [lit_toNat (by omega), UInt64.toNat_sub_of_le _ _ ge, one] at eq
  rw [show t.toNat - start - 1 = i by omega]
  exact atI

private theorem selected_at {y : Acc} (a : CleanAssumes d)
    (slice : d.setup.runs = front ++ r :: (mid ++ back))
    (input : (r.before k).Like y) (which : Selected d.setup.program v k mid) :
    ∃ x ∈ posts v mid, 200 ≤ x.len ∧ x.Like y := by
  obtain ⟨later, p, earlier, rfl, posted, rfl, made, free⟩ := which
  have cut : d.setup.runs = front ++ r :: (later ++ p :: (earlier ++ back)) := by
    rw [slice, List.append_assoc, List.cons_append]
  have past : (created p).Like (r.before (key p 2)) :=
    record_at (front := front) (r := r) (mid := later) (post := p) (back := earlier ++ back)
      (k := key p 2) a cut made free
  exact ⟨created p, post_mem (later := later) (earlier := earlier) posted, made.size, past.trans_ input⟩

private theorem boundary_of_records {xs : List Acc} {pos start : Nat}
    (numbered : Numbered start xs) (room : start + (records xs).length < 2 ^ 64) (lo : start ≤ pos)
    (which : ∀ t : UInt64, wd g (A 2 + (aData + 376)) = some t →
      pos < t.toNat → wd g (A 1 + (aData + v3InboxSeq)) ≠ some t →
      ∃ x ∈ xs, 200 ≤ x.len ∧ x.Like ⟨g, A 5⟩) :
    BoundaryRecord pos (fun j => saved xs (pos - start + j)) g A := by
  intro t read lt ne seq
  obtain ⟨x, mem, size, kept⟩ := which t read lt ne
  have old : x.w inSeq = some (t - 1) :=
    (kept.data inSeq (Nat.le_trans (by decide : inSeq + 8 ≤ 200) size)).symm.trans seq
  have atI := index_of_seq numbered room mem (Nat.lt_of_le_of_lt lo lt) old
  change digest g (A 5) inChain = saved xs (pos - start + (t.toNat - pos - 1))
  rw [show pos - start + (t.toNat - pos - 1) = t.toNat - start - 1 by omega, saved, atI,
    Option.map_some, Option.getD_some, link]
  exact archived_boundary (start := pos) (g := g) (A := A)
    (fun _ => x) (fun _ _ _ _ => ⟨size, kept⟩) t read lt ne seq

theorem boundary_at {start : Nat} {before : Dg}
    (a : CleanAssumes d) (slice : d.setup.runs = front ++ r :: (mid ++ back))
    (s : SettleOnce d.setup.day d.setup.keccak d.setup.asked d.setup.program d.setup.vaults r v receipt g m A D l)
    (journal : Journal d.setup.program v start before mid ⟨g, A 1⟩)
    {pos : Nat} (lo : start ≤ pos) (which : Selection d.setup.program v mid pos g A) :
    BoundaryRecord pos (fun j => saved (posts v mid) (pos - start + j)) g A := by
  exact boundary_of_records journal.numbered journal.ch.room lo
    fun t ht lt ne => selected_at (k := keyOf_ g A 5) a slice (s.turn.given_ 5 (by decide)).1 (which t ht lt ne)

end
#assert_std_axioms record_step record_at boundary_at
end SolanaLift.SolanaSquared.Whole.Archive

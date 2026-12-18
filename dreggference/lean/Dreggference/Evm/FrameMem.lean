-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.MemCheck
import Dsig.Tactics.StdAxioms

/-!
# A frame's memory as a read/write table over its accesses

A frame run as basic-block segments publishes every memory access as a record of one read/write
table (`Dsig.Piop.MemCheck`), keyed by an aligned word address (a multiple of 32) through an
injective `key` (a block's table keys `(frame, address)`), at times in program order:

* a **read** (address, word): an access that writes back what it read;
* a **write** (address, word read, final word): the word read is the table's own witness, the
  final word the segment's.

The accesses come in **steps** (`Step`), each its reads then its writes, at the next two times
(`frameOps`, `accs`): a segment's reads of one memory are a step each (two reads at one time of one
key would be no table, so reads whose addresses may be equal take separate times), and each of its
writes is a step (its aligned words are distinct). A step carries the frame's memory before it
(`E`) and after it (`C`). A span lane or a view from another frame is more steps, in time order.

**The table's initial entries for a frame.** Memory is zero at frame entry. A key the initial
memory lacks can never be accessed (`Valid` chains every accessed key from its initial entry), so
the initial memory lists a zero entry for every word the frame accesses (the table-supplied zero
cells of `SlabMemory.zeroEntry`); a word the frame never accesses has no entry (`hinit`).

**The theorem** (`frame_reads`): if the steps' obligations hold from the zero memory (`Obl`: each
step's memory before it is the memory the steps before it leave, and its writes are right, aligned
with its memory after it, which elsewhere is its memory before it, whenever its own and every
earlier step's reads are right), a valid table makes every step's aligned reads right. The
induction runs over steps in time order (`obl_run`), so a write is trusted only once the reads
before it are known right, which is the order of a segment circuit's own guarantee
(`Seg.segKey_staged`).

`chain_of_valid` is the table fact underneath, for any keys and values: per key, `Valid` over
accesses in operation order is one chain through the operations (each record of the key reads the
current word, its write becomes current), the frame's other keys and other frames' accesses aside.
-/

namespace Dreggference.Evm.FrameMem

open Dsig.Piop.MemCheck (Access Valid VChain accOf lookup)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {K V : Type} [DecidableEq K] [DecidableEq V]

/-- One record of an operation: key, the word read, the word written (`none`: read only). -/
abbrev Rec (K V : Type) := K × V × Option V

/-- A record as the table's access at time `t`: a read writes back what it read. -/
def toAccess (t : Nat) (r : Rec K V) : Access K V := ⟨r.1, t, 0, r.2.1, r.2.2.getD r.2.1⟩

/-- The table's accesses: the operation after `t` operations is at time `t + 1`. -/
def accs : Nat → List (List (Rec K V)) → List (Access K V)
  | _, [] => []
  | t, op :: ops => op.map (toAccess (t + 1)) ++ accs (t + 1) ops

/-- The word an operation leaves at `k` over the current word `c`: its record's write, if any. -/
def step (k : K) (c : Option V) (op : List (Rec K V)) : Option V :=
  (((op.filter (·.1 = k)).head?).bind (·.2.2)).or c

/-- The current word at `k` after operations, from `c`. -/
def cur (k : K) : Option V → List (List (Rec K V)) → Option V
  | c, [] => c
  | c, op :: ops => cur k (step k c op) ops

/-- **One key's chain through the operations**: from the current word `c`, every record of `k`
reads the current word, and its write becomes current. -/
def Chain (k : K) : Option V → List (List (Rec K V)) → Prop
  | _, [] => True
  | c, op :: ops => (∀ r ∈ op, r.1 = k → c = some r.2.1) ∧ Chain k (step k c op) ops

theorem chain_append (k : K) : ∀ (c : Option V) (a b : List (List (Rec K V))),
    Chain k c (a ++ b) ↔ Chain k c a ∧ Chain k (cur k c a) b
  | c, [], b => by simp [Chain, cur]
  | c, op :: a, b => by
    simp only [List.cons_append, Chain, cur]
    rw [chain_append k (step k c op) a b, and_assoc]

theorem cur_append (k : K) : ∀ (c : Option V) (a b : List (List (Rec K V))),
    cur k c (a ++ b) = cur k (cur k c a) b
  | _, [], _ => rfl
  | c, op :: a, b => cur_append k (step k c op) a b

theorem accOf_accs_cons (t : Nat) (op : List (Rec K V)) (ops : List (List (Rec K V))) (k : K) :
    accOf (accs t (op :: ops)) k = (op.filter (·.1 = k)).map (toAccess (t + 1)) ++ accOf (accs (t + 1) ops) k := by
  simp only [accOf, accs, List.filter_append, List.filter_map]
  rfl

theorem time_gt : ∀ (t : Nat) (ops : List (List (Rec K V))) (a : Access K V), a ∈ accs t ops → t < a.time
  | _, [], _, h => by cases h
  | t, op :: ops, a, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨r, _, rfl⟩ := List.mem_map.1 h
      simp [toAccess]
    · have := time_gt (t + 1) ops a h
      omega

/-- The table's accesses of one key come in time order (several of one operation share a time). -/
theorem accOf_le (k : K) : ∀ (t : Nat) (ops : List (List (Rec K V))),
    (accOf (accs t ops) k).Pairwise fun a b => a.time ≤ b.time
  | _, [] => List.Pairwise.nil
  | t, op :: ops => by
    rw [accOf_accs_cons]
    refine List.pairwise_append.2 ⟨?_, accOf_le k (t + 1) ops, ?_⟩
    · refine List.pairwise_map.2 (List.Pairwise.imp (R := fun _ _ => True) ?_ ?_)
      · intro a b _; simp [toAccess]
      · exact List.pairwise_of_forall (fun _ _ => trivial)
    · intro a ha b hb
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 ha
      have := time_gt (t + 1) ops b (List.mem_filter.1 hb).1
      simp only [toAccess]
      omega

theorem vchain_sorted : ∀ {c : Option V} {t0 : Nat} {L : List (Access K V)} {f : Option V},
    VChain c t0 L f → L.Pairwise fun a b => a.time < b.time
  | _, _, [], _, _ => List.Pairwise.nil
  | _, _, _ :: _, _, h =>
    List.pairwise_cons.2 ⟨fun b hb => Dsig.Piop.MemCheck.vchain_gt h.2.2 b hb, vchain_sorted h.2.2⟩

theorem chain_of_vchain (k : K) : ∀ (t : Nat) (ops : List (List (Rec K V))) (c : Option V) (t0 : Nat)
    (f : Option V), VChain c t0 (accOf (accs t ops) k) f → Chain k c ops
  | _, [], _, _, _, _ => trivial
  | t, op :: ops, c, t0, f, h => by
    rw [accOf_accs_cons] at h
    generalize hl : op.filter (·.1 = k) = l at h
    match l, h with
    | [], h =>
      have hs : step k c op = c := by simp [step, hl]
      refine ⟨fun r hr hk => ?_, by rw [hs]; exact chain_of_vchain k (t + 1) ops c t0 f (by simpa using h)⟩
      have : r ∈ op.filter (·.1 = k) := List.mem_filter.2 ⟨hr, by simpa using hk⟩
      rw [hl] at this; cases this
    | [r], h =>
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, VChain, toAccess] at h
      obtain ⟨hc, _, h3⟩ := h
      have hs : step k c op = some (r.2.2.getD r.2.1) := by
        simp only [step, hl, List.head?_cons, Option.bind_some, hc]
        cases r.2.2 <;> rfl
      refine ⟨fun r' hr' hk => ?_, by rw [hs]; exact chain_of_vchain k (t + 1) ops _ _ f h3⟩
      have : r' ∈ op.filter (·.1 = k) := List.mem_filter.2 ⟨hr', by simpa using hk⟩
      rw [hl, List.mem_singleton] at this
      subst this; exact hc
    | r1 :: r2 :: l, h =>
      simp only [List.map_cons, List.cons_append, VChain, toAccess] at h
      omega

/-- **The table is one chain per key through the operations.** Accesses of other keys beside the
operations' (`other`: other frames, or other keys) do not matter. -/
theorem chain_of_valid {init : List (K × V)} {fin : List (K × V)} {t0 : Nat}
    {ops : List (List (Rec K V))} {other : List (Access K V)} {k : K}
    (hv : Valid init (accs t0 ops ++ other) fin) (hother : ∀ a ∈ other, a.key ≠ k) :
    Chain k (lookup init k) ops := by
  obtain ⟨L, hL, hch⟩ := hv k
  have hacc : accOf (accs t0 ops ++ other) k = accOf (accs t0 ops) k := by
    simp only [accOf, List.filter_append]
    rw [List.filter_eq_nil_iff.2 fun a ha h => hother a ha (by simpa using h), List.append_nil]
  rw [hacc] at hL
  have hsL := vchain_sorted hch
  have hnd : ((accOf (accs t0 ops) k).map (·.time)).Nodup := by
    have h1 : (L.map (·.time)).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact hsL.imp fun h => Nat.ne_of_lt h
    exact (hL.map _).nodup_iff.1 h1
  have hs : (accOf (accs t0 ops) k).Pairwise fun a b => a.time < b.time := by
    have h2 : (accOf (accs t0 ops) k).Pairwise fun a b => a.time ≠ b.time := by
      rw [List.Nodup, List.pairwise_map] at hnd; exact hnd
    exact ((accOf_le k t0 ops).and h2).imp fun ⟨h1, h2⟩ => Nat.lt_of_le_of_ne h1 h2
  have hLeq : L = accOf (accs t0 ops) k :=
    List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl _)) hsL hs hL
  rw [hLeq] at hch
  exact chain_of_vchain k t0 ops _ 0 _ hch

/-! ## A frame's steps -/

/-- One step of a frame's accesses: its reads (address, word), then its writes (address, the word
the table reads before the write, the final word); and the frame's memory before it (`E`) and after
it (`C`), word by aligned address. -/
structure Step (V : Type) where
  reads : List (Nat × V)
  writes : List (Nat × V × V)
  E : Nat → V
  C : Nat → V

/-- A step's two operations: its reads, then its writes, keyed by `key`. -/
def stepOps (key : Nat → K) (s : Step V) : List (List (Rec K V)) :=
  [s.reads.map fun r => (key r.1, r.2, none), s.writes.map fun r => (key r.1, r.2.1, some r.2.2)]

/-- **A frame's operations**: each step's reads, then its writes, in time order. -/
def frameOps (key : Nat → K) (steps : List (Step V)) : List (List (Rec K V)) :=
  steps.flatMap (stepOps key)

/-- A step's aligned reads are its memory's words. -/
def ReadsOk (s : Step V) : Prop := ∀ A v, (A, v) ∈ s.reads → A % 32 = 0 → s.E A = v

/-- A step's writes are at aligned addresses with its memory after it, which elsewhere is its
memory before it. -/
def WritesOk (s : Step V) : Prop :=
  (∀ A r v, (A, r, v) ∈ s.writes → A % 32 = 0 ∧ s.C A = v) ∧
  (∀ A, A % 32 = 0 → (∀ r v, (A, r, v) ∉ s.writes) → s.C A = s.E A)

/-- **The obligations of steps** from the memory `M`, given `pre`: each step's memory before it is the
memory the steps before it leave, and its writes are right when `pre`, the earlier steps' reads and
its own are right. -/
def Obl (pre : Prop) (M : Nat → V) : List (Step V) → Prop
  | [] => True
  | s :: l => (∀ A, A % 32 = 0 → s.E A = M A) ∧ (pre → ReadsOk s → WritesOk s) ∧ Obl (pre ∧ ReadsOk s) s.C l

/-- The memory after steps from `M`. -/
def lastC (M : Nat → V) : List (Step V) → Nat → V
  | [] => M
  | s :: l => lastC s.C l

theorem Obl.mono {pre pre' : Prop} (hp : pre' → pre) : ∀ {M : Nat → V} {l : List (Step V)},
    Obl pre M l → Obl pre' M l
  | _, [], _ => trivial
  | _, _ :: _, ⟨h1, h2, h3⟩ =>
    ⟨h1, fun h => h2 (hp h), Obl.mono (fun h => ⟨hp h.1, h.2⟩) h3⟩

theorem Obl.congr {pre : Prop} {M M' : Nat → V} (hM : ∀ A, A % 32 = 0 → M' A = M A) :
    ∀ {l : List (Step V)}, Obl pre M l → Obl pre M' l
  | [], _ => trivial
  | _ :: _, ⟨h1, h2, h3⟩ => ⟨fun A hA => (h1 A hA).trans (hM A hA).symm, h2, h3⟩

theorem Obl.append {pre : Prop} : ∀ {M : Nat → V} {l1 l2 : List (Step V)}, Obl pre M l1 →
    Obl (pre ∧ ∀ s ∈ l1, ReadsOk s) (lastC M l1) l2 → Obl pre M (l1 ++ l2)
  | _, [], _, _, h2 => h2.mono fun h => ⟨h, fun _ h' => by cases h'⟩
  | _, s :: l1, _, ⟨h1, h2, h3⟩, h4 => by
    refine ⟨h1, h2, Obl.append (pre := pre ∧ ReadsOk s) h3 (h4.mono fun ⟨⟨hp, hr⟩, hl⟩ => ⟨hp, fun t ht => ?_⟩)⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hr
    · exact hl t ht

theorem lastC_append (M : Nat → V) : ∀ (l1 l2 : List (Step V)), lastC M (l1 ++ l2) = lastC (lastC M l1) l2
  | [], _ => rfl
  | s :: l1, l2 => lastC_append s.C l1 l2

theorem filter_reads (key : Nat → K) (A : Nat) (rs : List (Nat × V)) :
    ((rs.map fun r => (key r.1, r.2, (none : Option V))).filter (·.1 = key A)).head?.bind (·.2.2) = none := by
  cases h : ((rs.map fun r => (key r.1, r.2, (none : Option V))).filter (·.1 = key A)).head? with
  | none => rfl
  | some x =>
    have hm := List.mem_of_mem_head? h
    obtain ⟨hm1, -⟩ := List.mem_filter.1 hm
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hm1
    rfl

/-- **The steps run through the table.** From current words `c` (per aligned address, absent or the
memory `M`'s word), steps whose obligations hold, with each key one chain through their operations:
every step's aligned reads are its memory's words. -/
theorem obl_run (key : Nat → K) (hkey : Function.Injective key) :
    ∀ (l : List (Step V)) (pre : Prop) (M : Nat → V) (c : Nat → Option V), pre →
      (∀ A, Chain (key A) (c A) (frameOps key l)) →
      (∀ A, A % 32 = 0 → c A = none ∨ c A = some (M A)) → Obl pre M l → ∀ s ∈ l, ReadsOk s
  | [], _, _, _, _, _, _, _, _, h => by cases h
  | s :: l, pre, M, c, hp, hch, hinv, ⟨hE, hW, hO⟩, t, ht => by
    have hch' : ∀ A, Chain (key A) (c A) (stepOps key s) ∧
        Chain (key A) (cur (key A) (c A) (stepOps key s)) (frameOps key l) := fun A => by
      have := hch A
      rwa [show frameOps key (s :: l) = stepOps key s ++ frameOps key l from rfl, chain_append] at this
    have hrd : ReadsOk s := by
      intro A v hAv hA
      have h1 := (hch' A).1.1 (key A, v, none) (List.mem_map.2 ⟨(A, v), hAv, rfl⟩) rfl
      rcases hinv A hA with h2 | h2
      · rw [h2] at h1; cases h1
      · rw [h2] at h1; rw [hE A hA]; exact Option.some.inj h1
    have hw := hW hp hrd
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hrd
    refine obl_run key hkey l (pre ∧ ReadsOk s) s.C (fun A => cur (key A) (c A) (stepOps key s))
      ⟨hp, hrd⟩ (fun A => (hch' A).2) (fun A hA => ?_) hO t ht
    have hc : cur (key A) (c A) (stepOps key s) = step (key A) (step (key A) (c A)
        (s.reads.map fun r => (key r.1, r.2, none))) (s.writes.map fun r => (key r.1, r.2.1, some r.2.2)) := rfl
    have hr : step (key A) (c A) (s.reads.map fun r => (key r.1, r.2, none)) = c A := by
      unfold step; rw [filter_reads key A]; rfl
    rw [hr] at hc
    rw [hc]
    cases hf : ((s.writes.map fun r => (key r.1, r.2.1, some r.2.2)).filter (·.1 = key A)).head? with
    | none =>
      have hno : ∀ r v, (A, r, v) ∉ s.writes := by
        intro r v hm
        have : (key A, r, some v) ∈ (s.writes.map fun r => (key r.1, r.2.1, some r.2.2)).filter (·.1 = key A) :=
          List.mem_filter.2 ⟨List.mem_map.2 ⟨(A, r, v), hm, rfl⟩, by simp⟩
        rw [List.head?_eq_none_iff] at hf
        rw [hf] at this; cases this
      unfold step; rw [hf]
      simp only [Option.bind_none, Option.none_or]
      rw [hw.2 A hA hno, hE A hA]
      exact hinv A hA
    | some x =>
      have hm := List.mem_of_mem_head? hf
      obtain ⟨hm1, hm2⟩ := List.mem_filter.1 hm
      obtain ⟨⟨A', r, v⟩, hmem, rfl⟩ := List.mem_map.1 hm1
      have hA' : A' = A := hkey (by simpa using hm2)
      subst hA'
      right
      unfold step; rw [hf]
      simp only [Option.bind_some, Option.some_or]
      rw [(hw.1 A' r v hmem).2]

/-- **The words of a frame's memory from its table.** For a frame's accesses as steps (keyed into the
table by the injective `key`): if the table is valid over the steps' operations at times from `t0`,
other accesses using other keys (`hv`, `hother`), the frame's keys have zero initial entries or none
(`hinit`), and the steps' obligations hold from the zero memory (`hobl`: each step's memory before
it is the memory the steps before it leave, and its writes are right when its own and the earlier
steps' reads are), then every aligned read of every step is its memory's word.

Who discharges the hypotheses: `hv` the table's proof (`SlabMemory.MemLayout.holds_of_sat`),
`hother` the frame index in its keys, `hinit` the table's zero cells; `hobl` the frame's segment
instances (`Seg.chain_mems`: each instance's circuit for its writes, the chain's links for the memory
handed from instance to instance). -/
theorem frame_reads (key : Nat → K) (hkey : Function.Injective key) (z : V)
    (steps : List (Step V)) {init fin : List (K × V)} {t0 : Nat} {other : List (Access K V)}
    (hv : Valid init (accs t0 (frameOps key steps) ++ other) fin)
    (hother : ∀ a ∈ other, ∀ A, a.key ≠ key A)
    (hinit : ∀ A, lookup init (key A) = none ∨ lookup init (key A) = some z)
    (hobl : Obl True (fun _ => z) steps) :
    ∀ s ∈ steps, ReadsOk s :=
  obl_run key hkey steps True (fun _ => z) (fun A => lookup init (key A)) trivial
    (fun A => chain_of_valid hv fun a ha => hother a ha A) (fun A _ => hinit A) hobl

#assert_std_axioms chain_of_valid obl_run frame_reads

end Dreggference.Evm.FrameMem

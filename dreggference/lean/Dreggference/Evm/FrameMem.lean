-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.MemCheck
import Dsig.Tactics.StdAxioms

/-!
# A frame's memory as a read/write table over its segments' records

A frame run as basic-block segments hands its memory from segment to segment. Each segment
publishes two kinds of memory records, keyed by an aligned word address (a multiple of 32):

* its **entry reads**: the words of its entry memory it reads, (address, word);
* its **cut writes**: the words it wrote, each with its final value at the cut, (address, word).

The receiver puts them in one read/write table (`Dsig.Piop.MemCheck`, accesses at times in program
order): segment `i`'s reads are operation `2 i`, its writes operation `2 i + 1` (`frameOps`). A read
is an access that writes back what it read; a write reads the word it replaces (a word of the
table's own witness) and writes the final word.

**The table's initial entries for a frame.** Memory is zero at frame entry. A key the initial
memory lacks can never be accessed (`Valid` chains every accessed key from its initial entry), so
the initial memory lists a zero entry for every word the frame accesses (the table-supplied zero
cells of `SlabMemory.zeroEntry`); a word the frame never accesses has no entry. `frame_reads` asks
exactly this: each of the frame's keys has no initial entry, or the entry zero (`hinit`).

**The theorem** (`frame_reads`): with the snapshots of the segments' entry memories `E i` (word by
aligned address) and their memories at the cut `C i`, if the frame's first snapshot is zero, each
hand-off passes the cut memory on (`E (i + 1) = C i`), and each segment whose aligned entry reads are
right publishes its cut writes right (aligned, the cut memory's word) and leaves every word it does
not publish as it found it, then a valid table makes every segment's aligned entry reads right.
The induction runs over segments: a segment's writes are only trusted once its reads are known
right, which is the order of the segment circuits' own guarantee.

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

/-! ## A frame's segments -/

/-- Segment records as values: the entry reads (address, word) and the cut writes (address, the
word the table reads before the write, the final word). -/
abbrev SegRecs (V : Type) := List (Nat × V) × List (Nat × V × V)

/-- A segment's two operations: its entry reads, then its cut writes, keyed by `key`. -/
def segOps (key : Nat → K) (s : SegRecs V) : List (List (Rec K V)) :=
  [s.1.map fun r => (key r.1, r.2, none), s.2.map fun r => (key r.1, r.2.1, some r.2.2)]

/-- **A frame's operations**: each segment's reads, then its writes, in program order. -/
def frameOps (key : Nat → K) (segs : List (SegRecs V)) : List (List (Rec K V)) :=
  segs.flatMap (segOps key)

theorem frameOps_take_drop (key : Nat → K) (segs : List (SegRecs V)) (i : Nat) :
    frameOps key segs = frameOps key (segs.take i) ++ frameOps key (segs.drop i) := by
  unfold frameOps
  rw [← List.flatMap_append, List.take_append_drop]

theorem frameOps_take_succ (key : Nat → K) (segs : List (SegRecs V)) (i : Nat) (hi : i < segs.length) :
    frameOps key (segs.take (i + 1)) = frameOps key (segs.take i) ++ segOps key segs[i] := by
  unfold frameOps
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.flatMap_append,
    List.flatMap_singleton]

theorem frameOps_drop (key : Nat → K) (segs : List (SegRecs V)) (i : Nat) (hi : i < segs.length) :
    frameOps key (segs.drop i) = segOps key segs[i] ++ frameOps key (segs.drop (i + 1)) := by
  unfold frameOps
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons]

theorem filter_reads (key : Nat → K) (A : Nat) (rs : List (Nat × V)) :
    ((rs.map fun r => (key r.1, r.2, (none : Option V))).filter (·.1 = key A)).head?.bind (·.2.2) = none := by
  cases h : ((rs.map fun r => (key r.1, r.2, (none : Option V))).filter (·.1 = key A)).head? with
  | none => rfl
  | some x =>
    have hm := List.mem_of_mem_head? h
    obtain ⟨hm1, -⟩ := List.mem_filter.1 hm
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hm1
    rfl

/-- **The words of a frame's memory from its table.** For a frame of segments with records `segs`
(keyed into the table by the injective `key`) whose entry snapshots are `E i` and cut memories
`C i` (words by aligned address): if
* the table is valid over the frame's operations at times from `t0`, other accesses using other
  keys (`hv`, `hother`), and the frame's keys have zero initial entries or none (`hinit`);
* the first snapshot is zero at every aligned word (`hE0`);
* each hand-off gives the next snapshot the cut memory (`hand`);
* each segment whose aligned entry reads are its snapshot's words publishes its cut writes at
  aligned addresses with the cut memory's words, and its cut memory is its snapshot at every
  aligned word it publishes no write of (`hseg`);
then every aligned entry read of every segment is its snapshot's word.

Who discharges the hypotheses: `hv` the table's proof (`SlabMemory.MemLayout.holds_of_sat`),
`hother` the frame index in its keys, `hinit` the table's zero cells; `hE0` the frame's entry
(empty memory); `hand` the chain's links (`SegChain.Link.mem`); `hseg` each segment's circuit
(its write records and the template's memory, `Seg.segKey_mem`). -/
theorem frame_reads (key : Nat → K) (hkey : Function.Injective key) (z : V)
    (segs : List (SegRecs V)) (E C : Nat → Nat → V)
    {init fin : List (K × V)} {t0 : Nat} {other : List (Access K V)}
    (hv : Valid init (accs t0 (frameOps key segs) ++ other) fin)
    (hother : ∀ a ∈ other, ∀ A, a.key ≠ key A)
    (hinit : ∀ A, lookup init (key A) = none ∨ lookup init (key A) = some z)
    (hE0 : ∀ A, A % 32 = 0 → E 0 A = z)
    (hand : ∀ i, i + 1 < segs.length → ∀ A, A % 32 = 0 → E (i + 1) A = C i A)
    (hseg : ∀ i (hi : i < segs.length), (∀ A v, (A, v) ∈ segs[i].1 → A % 32 = 0 → E i A = v) →
      (∀ A r v, (A, r, v) ∈ segs[i].2 → A % 32 = 0 ∧ C i A = v) ∧
      (∀ A, A % 32 = 0 → (∀ r v, (A, r, v) ∉ segs[i].2) → C i A = E i A)) :
    ∀ i (hi : i < segs.length), ∀ A v, (A, v) ∈ segs[i].1 → A % 32 = 0 → E i A = v := by
  have hch : ∀ A, Chain (key A) (lookup init (key A)) (frameOps key segs) :=
    fun A => chain_of_valid hv fun a ha => hother a ha A
  -- The current word of each aligned key before segment `i` is absent or its snapshot's word.
  let c : Nat → Nat → Option V := fun i A => cur (key A) (lookup init (key A)) (frameOps key (segs.take i))
  have hreads : ∀ i (hi : i < segs.length), (∀ A, A % 32 = 0 → c i A = none ∨ c i A = some (E i A)) →
      ∀ A v, (A, v) ∈ segs[i].1 → A % 32 = 0 → E i A = v := by
    intro i hi hinv A v hAv hA
    have h := hch A
    rw [frameOps_take_drop key segs i, chain_append, frameOps_drop key segs i hi, chain_append] at h
    have h1 := h.2.1.1 (key A, v, none) (List.mem_map.2 ⟨(A, v), hAv, rfl⟩) rfl
    rcases hinv A hA with h2 | h2
    · simp only [c] at h2; rw [h2] at h1; cases h1
    · simp only [c] at h2; rw [h2] at h1; simpa using (Option.some.inj h1)
  have hinv : ∀ i, i < segs.length → ∀ A, A % 32 = 0 → c i A = none ∨ c i A = some (E i A) := by
    intro i
    induction i with
    | zero =>
      intro _ A hA
      simp only [c, List.take_zero, frameOps, List.flatMap_nil, cur]
      rcases hinit A with h | h
      · exact .inl h
      · exact .inr (by rw [h, hE0 A hA])
    | succ i ih =>
      intro hi A hA
      have hi' : i < segs.length := by omega
      have hrd := hreads i hi' (ih hi')
      obtain ⟨hw, hcov⟩ := hseg i hi' hrd
      have hc : c (i + 1) A = step (key A) (step (key A) (c i A) (segs[i].1.map fun r => (key r.1, r.2, none)))
          (segs[i].2.map fun r => (key r.1, r.2.1, some r.2.2)) := by
        simp only [c]
        rw [frameOps_take_succ key segs i hi', cur_append]
        rfl
      have hr : step (key A) (c i A) (segs[i].1.map fun r => (key r.1, r.2, none)) = c i A := by
        unfold step; rw [filter_reads key A]; rfl
      rw [hr] at hc
      have hE := hand i hi A hA
      cases hf : ((segs[i].2.map fun r => (key r.1, r.2.1, some r.2.2)).filter (·.1 = key A)).head? with
      | none =>
        have hcA : c (i + 1) A = c i A := by rw [hc]; unfold step; rw [hf]; rfl
        have hno : ∀ r v, (A, r, v) ∉ segs[i].2 := by
          intro r v hm
          have : (key A, r, some v) ∈ (segs[i].2.map fun r => (key r.1, r.2.1, some r.2.2)).filter (·.1 = key A) :=
            List.mem_filter.2 ⟨List.mem_map.2 ⟨(A, r, v), hm, rfl⟩, by simp⟩
          rw [List.head?_eq_none_iff] at hf
          rw [hf] at this; cases this
        rw [hcA, hE, hcov A hA hno]
        exact ih hi' A hA
      | some x =>
        have hm := List.mem_of_mem_head? hf
        obtain ⟨hm1, hm2⟩ := List.mem_filter.1 hm
        obtain ⟨⟨A', r, v⟩, hmem, rfl⟩ := List.mem_map.1 hm1
        have hA' : A' = A := hkey (by simpa using hm2)
        subst hA'
        right
        rw [hc]; unfold step; rw [hf]
        simp only [Option.bind_some, Option.some_or]
        rw [hE, (hw A' r v hmem).2]
  exact fun i hi => hreads i hi (hinv i hi)

#assert_std_axioms chain_of_valid frame_reads

end Dreggference.Evm.FrameMem

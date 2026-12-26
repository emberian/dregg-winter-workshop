-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Wire
import Dsig.Compiler.SlabCircuitCodec
import Dsig.Tooth

/-!
# Scheduling registered blocks

An ISA path is a list of fetched text rows. At each cut, use the hot
superblock whenever its body and a selected arm fit the remaining path.
The fallback is legal only if there is no such match. The lane budget
below checks PC alignment, control flow, row validity and IO progress on
the generator's own frames. In particular no premise asks for a successful
run of the generator or an accepted visit list.
-/
namespace RvLift.Cfg
open RvLift.Isa Dsig.Compiler.SlabCircuit
set_option autoImplicit false

def Indexed (book : CfgBook) (rs : List TextRow) : Prop :=
  ∀ r ∈ rs, book.fetch[r.pc]? = some r

def Superblock.path (b : Superblock) (taken : Bool) : List TextRow :=
  match b.fork with
  | none => b.body
  | some d => b.body ++ (if taken then d.right else d.left)

def BlocksIndexed (book : CfgBook) : Prop :=
  ∀ (i : Nat) (b : Superblock), book.blocks[i]? = some b → ∀ take,
    b.path take ≠ [] ∧ Indexed book (b.path take)

def HotFit (book : CfgBook) (r : TextRow) (rs : List TextRow) : Prop :=
  ∃ b take tail, book.blocks[regionAt book r.pc]? = some b ∧
    b.path take ≠ [] ∧ r :: rs = b.path take ++ tail

/-- A whole superblock is mandatory when a hot path matches. A branch
visits exactly the arm named by the descriptor. -/
inductive Scheduled (book : CfgBook) : List TextRow → List Visit → Prop
  | done : Scheduled book [] []
  | fast {r : TextRow} {rs tail : List TextRow} {b : Superblock} {take : Bool} {vs : List Visit}
      (get : book.blocks[regionAt book r.pc]? = some b)
      (ne : b.path take ≠ []) (eq : r :: rs = b.path take ++ tail)
      (rest : Scheduled book tail vs) :
      Scheduled book (r :: rs) (.fast (regionAt book r.pc) take :: vs)
  | one {r : TextRow} {rs : List TextRow} {vs : List Visit}
      (get : book.fetch[r.pc]? = some r) (cold : ¬ HotFit book r rs)
      (rest : Scheduled book rs vs) : Scheduled book (r :: rs) (.one r.pc :: vs)

theorem Scheduled.expand_eq {book : CfgBook} {rows : List TextRow} {vs : List Visit}
    (h : Scheduled book rows vs) : expand book vs = some rows := by
  induction h with
  | done => rfl
  | one get _ _ ih => simp [expand_cons, Visit.rows, get, ih]
  | @fast r rs tail b take vs get _ eq _ ih =>
    have hr : (Visit.fast (regionAt book r.pc) take).rows book = some (b.path take) := by
      cases h : b.fork <;> simp [Visit.rows, get, Superblock.path, h]
    rw [expand_cons, hr, ih, eq]
    rfl

/-- Even an indexed path with joins or indirect jumps admits a schedule
that never uses the fallback at a matching hot entry. -/
theorem schedule_exists (book : CfgBook) (rows : List TextRow) (h : Indexed book rows) :
    ∃ vs, Scheduled book rows vs := by
  cases rows with
  | nil => exact ⟨[], .done⟩
  | cons r rs =>
    by_cases hot : HotFit book r rs
    · obtain ⟨b, take, tail, get, ne, eq⟩ := hot
      have lt : tail.length < (r :: rs).length := by
        rw [eq, List.length_append]
        have := List.length_pos_iff.mpr ne
        omega
      obtain ⟨vs, hv⟩ := schedule_exists book tail
        (fun x hx => h x (by rw [eq]; exact List.mem_append.mpr (.inr hx)))
      exact ⟨_, .fast get ne eq hv⟩
    · obtain ⟨vs, hv⟩ := schedule_exists book rs (fun x hx => h x (List.mem_cons_of_mem _ hx))
      exact ⟨_, .one (h r List.mem_cons_self) hot hv⟩
termination_by rows.length

/-- Replacing a fast visit by a fallback loses the schedule invariant,
even if the individual instruction could be replayed. -/
#tooth hot_fallback_refused :
    ∀ (book : CfgBook) (r : TextRow) (rs : List TextRow) (pc : Word) (vs : List Visit),
      HotFit book r rs → ¬ Scheduled book (r :: rs) (.one pc :: vs) := by
  intro book r rs pc vs hot hs
  cases hs with
  | one _ cold _ => exact cold hot

/-- **At a matching hot entry the first visit of a schedule is that superblock**, on an arm the path takes. With
`cfgBook_complete` this is said of the visits `runBook` emits. -/
theorem Scheduled.fast_of_hot {book : CfgBook} {r : TextRow} {rs : List TextRow} {vs : List Visit}
    (h : Scheduled book (r :: rs) vs) (hot : HotFit book r rs) :
    ∃ b take tail vs', book.blocks[regionAt book r.pc]? = some b ∧ r :: rs = b.path take ++ tail ∧
      vs = .fast (regionAt book r.pc) take :: vs' ∧ Scheduled book tail vs' := by
  cases h with
  | fast get _ eq rest => exact ⟨_, _, _, _, get, eq, rfl, rest⟩
  | one _ cold _ => exact absurd hot cold

/-- A taken conditional skips the single instruction in the left arm.
Both the fallback and reversing the branch change the schedule contract. -/
#tooth taken_skips_left :
    let head : TextRow := ⟨0, .branch .beq 0 0 8, 4⟩
    let left : TextRow := ⟨4, .itype .addi 1 0 1, 4⟩
    let block : Superblock := ⟨0, [head], some ⟨[left], [], 8⟩⟩
    let book : CfgBook := ⟨⟨true, 0, []⟩, [head,left], textIndex [head,left], #[block],
      (∅ : Std.HashMap Word Nat).insert 0 0, #[]⟩
    Scheduled book [head] [.fast 0 true] ∧
      ¬ Scheduled book [head] [.one 0] ∧
      ¬ Scheduled book [head] [.fast 0 false] := by
  intro head left block book
  have hi : regionAt book head.pc = 0 := by simp [regionAt, book, head]
  have get : book.blocks[regionAt book head.pc]? = some block := by rw [hi]; rfl
  have path : block.path true = [head] := rfl
  have ne : block.path true ≠ [] := by rw [path]; simp
  have eq : [head] = block.path true ++ [] := by rw [path]; rfl
  refine ⟨?_, hot_fallback_refused book head [] 0 [] ⟨block, true, [], get, ne, eq⟩, ?_⟩
  · rw [← hi]
    exact .fast get ne eq .done
  · intro h
    have impossible : some [head,left] = some [head] := h.expand_eq
    exact absurd (congrArg List.length (Option.some.inj impossible)) (by decide)

private theorem indexed_pc_inj {book : CfgBook} {xs ys : List TextRow}
    (hx : Indexed book xs) (hy : Indexed book ys) (h : xs.map TextRow.pc = ys.map TextRow.pc) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using h.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      have h1 := hx x List.mem_cons_self
      rw [h.1] at h1
      rw [List.cons.injEq]
      exact ⟨Option.some.inj (h1.symm.trans (hy y List.mem_cons_self)),
        ih (fun r hr => hx r (List.mem_cons_of_mem _ hr))
          (fun r hr => hy r (List.mem_cons_of_mem _ hr)) h.2⟩

/-- Architectural instructions completed by one hardware lane. -/
def consumption (book : CfgBook) (r : TextRow) (q : Frame) : List TextRow :=
  if hi : regionAt book r.pc < book.blocks.size then
    book.blocks[regionAt book r.pc].path q.taken
  else if q.atW 76 == 0 then [r] else []

/-- Per-lane obligations for the actual generator on a given ISA path.
The PC check only compares addresses. A partial IO call consumes fuel
without retiring an instruction. The final lane signals exit with the
specified output, and every other lane continues. -/
def LaneBudget (book : CfgBook) (output : List UInt8) : Nat → Frame → List TextRow → Prop
  | 0, _, _ => False
  | _+1, _, [] => False
  | n+1, f, r :: rs =>
    f.atW 1 = r.pc ∧
    ∃ g, book.nets[regionAt book r.pc]? = some g ∧
      let q := g.execute {f with text := r.words, taken := false}
      let part := consumption book r q
      let tail := (r :: rs).drop part.length
      q.bad = false ∧ g.valid q.words = true ∧
      part.map TextRow.pc = ((r :: rs).take part.length).map TextRow.pc ∧
      if tail = [] then q.atW 80 = 1 ∧ q.atW 79 = 0 ∧ q.output.data.toList = output
      else q.atW 80 ≠ 1 ∧ LaneBudget book output n q.advance tail

/-- Check the lane resources without constructing visits or serializing
any witness. The net index, branch and address trace are recomputed. -/
def checkLaneBudget (book : CfgBook) (output : List UInt8) : Nat → Frame → List TextRow → Bool
  | 0, _, _ => false
  | _+1, _, [] => false
  | n+1, f, r :: rs =>
    match book.nets[regionAt book r.pc]? with
    | none => false
    | some g =>
      let q := g.execute {f with text := r.words, taken := false}
      let part := consumption book r q
      let tail := (r :: rs).drop part.length
      f.atW 1 == r.pc && !q.bad && g.valid q.words &&
        part.map TextRow.pc == ((r :: rs).take part.length).map TextRow.pc &&
      (if tail = [] then q.atW 80 == 1 && q.atW 79 == 0 && q.output.data.toList == output
       else q.atW 80 != 1 && checkLaneBudget book output n q.advance tail)

theorem laneBudget_of_check {book : CfgBook} {out : List UInt8} {fuel : Nat} {f : Frame}
    {rows : List TextRow} (h : checkLaneBudget book out fuel f rows = true) :
    LaneBudget book out fuel f rows := by
  induction fuel generalizing f rows with
  | zero => cases h
  | succ n ih =>
    cases rows with
    | nil => cases h
    | cons r rs =>
      rw [checkLaneBudget] at h
      cases hg : book.nets[regionAt book r.pc]? with
      | none => simp [hg] at h
      | some g =>
        simp only [hg, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨hpc,hbad⟩,hvalid⟩,hpcTrace⟩,ht⟩ := h
        refine ⟨hpc, g, hg, hbad, hvalid, hpcTrace, ?_⟩
        split at ht
        · rename_i he
          rw [ite_eq_left he]
          simp only [Bool.and_eq_true, beq_iff_eq] at ht
          exact ⟨ht.1.1, ht.1.2, ht.2⟩
        · rename_i he
          rw [ite_eq_right he]
          simp only [Bool.and_eq_true, bne_iff_ne] at ht
          exact ⟨ht.1, ih ht.2⟩

private theorem prepend_lane {book : CfgBook} {r : TextRow} {rs : List TextRow}
    (hb : BlocksIndexed book) (hi : Indexed book (r :: rs)) (q : Frame)
    (hpc : (consumption book r q).map TextRow.pc =
      ((r :: rs).take (consumption book r q).length).map TextRow.pc)
    (old vs : List Visit) (hs : Scheduled book ((r :: rs).drop (consumption book r q).length) vs) :
    ∃ vs', Scheduled book (r :: rs) vs' ∧
      (recordVisit book (regionAt book r.pc) r.pc q old).reverse ++ vs = old.reverse ++ vs' := by
  unfold consumption at hs hpc
  unfold recordVisit
  by_cases hh : regionAt book r.pc < book.blocks.size
  · simp only [dite_eq_left hh, ite_eq_left hh] at hs hpc ⊢
    have get := Array.getElem?_eq_getElem hh
    obtain ⟨ne, idx⟩ := hb _ _ get q.taken
    have eq := indexed_pc_inj idx (fun x hx => hi x (List.mem_of_mem_take hx)) hpc
    refine ⟨_, .fast get ne ?_ hs, by simp⟩
    exact (List.take_append_drop _ _).symm.trans (congrArg (· ++ _) eq.symm)
  · simp only [dite_eq_right hh, ite_eq_right hh] at hs hpc ⊢
    by_cases done : (q.atW 76 == 0) = true
    · simp only [ite_eq_left done, List.length_singleton, List.drop_succ_cons, List.drop_zero] at hs ⊢
      refine ⟨_, .one (hi _ List.mem_cons_self) ?_ hs, by simp⟩
      rintro ⟨b, _, _, get, _⟩
      simp [Array.getElem?_eq_none (Nat.le_of_not_gt hh)] at get
    · simp only [ite_eq_right done, List.length_nil, List.drop_zero] at hs ⊢
      exact ⟨_, hs, rfl⟩

set_option maxHeartbeats 800000 in
theorem LaneBudget.generate {book : CfgBook} {out : List UInt8} {fuel : Nat}
    {f : Frame} {rows : List TextRow} (h : LaneBudget book out fuel f rows)
    (hb : BlocksIndexed book) (hi : Indexed book rows) (j : Nat) (lanes : LaneBytes) (old : List Visit) :
    ∃ t vs, runLanes book fuel j f lanes old = .ok t ∧ t.output.data.toList = out ∧
      t.visits = old.reverse ++ vs ∧ Scheduled book rows vs := by
  induction fuel generalizing f rows j lanes old with
  | zero => exact False.elim h
  | succ n ih =>
    cases rows with
    | nil => exact False.elim h
    | cons r rs =>
      obtain ⟨hpc, g, hg, hq⟩ := h
      let i := regionAt book r.pc
      let q := g.execute {f with text := r.words, taken := false}
      let part := consumption book r q
      let tail := (r :: rs).drop part.length
      let saved := recordVisit book i r.pc q old
      let written := putLane lanes i q
      obtain ⟨hbad, hv, hm, hnext⟩ := hq
      rw [runLanes]
      simp only [hpc, hi r List.mem_cons_self, hg, hbad, hv, Bool.false_eq_true, ↓reduceIte]
      change (if tail = [] then q.atW 80 = 1 ∧ q.atW 79 = 0 ∧ q.output.data.toList = out
        else q.atW 80 ≠ 1 ∧ LaneBudget book out n q.advance tail) at hnext
      by_cases he : tail = []
      · rw [ite_eq_left he] at hnext
        obtain ⟨halt, exitCode, output⟩ := hnext
        obtain ⟨vs', hs, eq⟩ := prepend_lane hb hi q hm old [] (by change Scheduled book tail []; rw [he]; exact .done)
        refine ⟨⟨j+1,written,q.trace,q.output,saved.reverse⟩, vs', ?_, output, ?_, hs⟩
        · dsimp only [q] at halt exitCode
          rw [halt, exitCode]
          rfl
        · simpa only [List.append_nil] using eq
      · rw [ite_eq_right he] at hnext
        have cont := hnext
        obtain ⟨t, vs, hrun, output, visits, rest⟩ := ih cont.2
          (fun x hx => hi x (List.mem_of_mem_drop hx)) (j+1) written saved
        obtain ⟨vs', hs, eq⟩ := prepend_lane hb hi q hm old vs rest
        refine ⟨t, vs', ?_, output, visits.trans eq, hs⟩
        have hcont : (q.atW 80 == 1) = false := by rw [beq_eq_false_iff_ne]; exact cont.1
        dsimp only [q] at hcont
        rw [hcont]
        exact hrun

theorem LaneBudget.runBook_scheduled {book : CfgBook} {out : List UInt8} {fuel : Nat}
    {input : ByteArray} {rows : List TextRow}
    (h : LaneBudget book out fuel (firstFrame book input) rows)
    (hb : BlocksIndexed book) (hi : Indexed book rows) :
    ∃ t, runBook book input fuel = .ok t ∧ t.output.data.toList = out ∧
      Scheduled book rows t.visits := by
  obtain ⟨t, vs, hr, ho, hv, hs⟩ := h.generate hb hi 0 (Array.replicate book.nets.size (0,.empty)) []
  exact ⟨t, hr, ho, by simpa only [hv, List.reverse_nil, List.nil_append] using hs⟩

#assert_std_axioms Scheduled.expand_eq schedule_exists hot_fallback_refused Scheduled.fast_of_hot taken_skips_left
  laneBudget_of_check LaneBudget.generate LaneBudget.runBook_scheduled


/-! ## Key recovery from the witness header -/

theorem runLanes_width {book : CfgBook} {fuel j : Nat} {f : Frame} {lanes : LaneBytes}
    {vs : List Visit} {t : Trace} (h : runLanes book fuel j f lanes vs = .ok t) :
    t.lanes.size = lanes.size := by
  induction fuel generalizing j f lanes vs with
  | zero => cases h
  | succ n ih =>
    rw [runLanes] at h
    dsimp only at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · split at h
            · split at h
              · contradiction
              · cases h
                simp [putLane]
            · exact (ih h).trans (by simp [putLane])
          · contradiction

open Dsig.Compiler.SlabCircuit.Slbc

private theorem append_bytes (a b : ByteArray) : toL (a ++ b) = toL a ++ toL b :=
  ByteArray.toList_data_append

private theorem writeLanes_header (r : Registration) (t : Trace) (n i : Nat)
    (h : i + n ≤ r.book.nets.size) (b : ByteArray) :
    ∃ suffix, toL (writeLanes r t n i b) = toL b ++ suffix := by
  induction n generalizing i b with
  | zero => exact ⟨[], (List.append_nil _).symm⟩
  | succ n ih =>
    have hi : i < r.book.nets.size := by omega
    rw [writeLanes, Array.getElem?_eq_getElem hi]
    dsimp only
    obtain ⟨rest, eq⟩ := ih (i+1) (by omega)
      (pushU32LE (pushU32LE (pushU32LE b i) r.book.nets[i].size) t.lanes[i]!.1 ++ t.lanes[i]!.2)
    rw [eq, append_bytes, toL_pushU32, toL_pushU32, toL_pushU32]
    simp only [List.append_assoc]
    exact ⟨_, rfl⟩

private theorem memory_header (b : ByteArray) (a : Array Arx.PW) :
    ∃ rest, toL (a.foldl (fun b o => pushU64LE (pushU64LE (pushU64LE b o.key) o.rd) o.wr) b) =
      toL b ++ rest := by
  rw [← Array.foldl_toList]
  refine ⟨_, toL_foldl (fun o : Arx.PW => u64Bytes o.key ++ u64Bytes o.rd ++ u64Bytes o.wr)
    (fun b o => ?_) _ b⟩
  simp only [toL_pushU64, List.append_assoc]

theorem witnessBytes_header {r : Registration} {input : ByteArray} {t : Trace}
    (h : runBook r.book input = .ok t) :
    ∃ rest, toL (witnessBytes r input t) =
      toL "RVCFGW01".toUTF8 ++ toL r.vk ++ rest := by
  have hw : 0 + t.lanes.size ≤ r.book.nets.size := by
    have := runLanes_width h
    rw [Nat.zero_add, this, Array.size_replicate]
    exact Nat.le_refl _
  unfold witnessBytes
  dsimp only
  let b := count64 (count64 (count64 (count64 (count64
    ("RVCFGW01".toUTF8 ++ r.vk) t.steps) t.memory.size) input.size ++ input)
      t.output.size ++ t.output) t.memory.size
  obtain ⟨suffix, mem⟩ := memory_header b t.memory
  obtain ⟨rest, tail⟩ := writeLanes_header r t t.lanes.size 0 hw
    (pushU32LE (t.memory.foldl
      (fun b o => pushU64LE (pushU64LE (pushU64LE b o.key) o.rd) o.wr) b) t.lanes.size)
  rw [tail, toL_pushU32, mem]
  simp only [b, count64, append_bytes, toL_pushU64, List.append_assoc]
  exact ⟨_, rfl⟩

/-- Parse the verification key of an RVCFGW01 proof, independently of
the input, lane capacities, visit sequence and registration. -/
def witnessKey? (wit : ByteArray) : Option (List UInt8) :=
  let bytes := toL wit
  if bytes.take 8 = toL "RVCFGW01".toUTF8 ∧ 40 ≤ bytes.length then
    some ((bytes.drop 8).take 32)
  else none

theorem register_vk_size {file : ByteArray} {r : Registration} (h : register file = .ok r) :
    r.vk.size = 32 := by
  unfold register at h
  simp only [bind, Except.bind] at h
  split at h
  · contradiction
  · split at h
    · split at h
      · split at h
        · rename_i ok
          cases h
          exact beq_iff_eq.mp ok
        · contradiction
      · contradiction
    · contradiction

theorem witnessKey?_run {file input : ByteArray} {r : Registration} {t : Trace}
    (hreg : register file = .ok r) (h : runBook r.book input = .ok t) :
    witnessKey? (witnessBytes r input t) = some (toL r.vk) := by
  obtain ⟨suffix, eq⟩ := witnessBytes_header h
  have hm : (toL "RVCFGW01".toUTF8).length = 8 := by decide
  have hv : (toL r.vk).length = 32 := by
    simpa only [toL, Array.length_toList, ByteArray.size_data] using register_vk_size hreg
  unfold witnessKey?
  simp only [eq, List.append_assoc, List.take_left' hm, List.drop_left' hm,
    List.take_left' hv, List.length_append, hm, hv]
  simp
  omega

/-- No padding with zeroes can recover a key from a truncated header. -/
#tooth witnessKey?_truncated :
    ∀ w : ByteArray, w.size < 40 → witnessKey? w = none := by
  intro w h
  have lt : (toL w).length < 40 := by simpa [toL] using h
  exact ite_eq_right fun h => Nat.not_le_of_lt lt h.2

#assert_std_axioms witnessKey?_truncated runLanes_width witnessBytes_header register_vk_size witnessKey?_run

end RvLift.Cfg

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaLayout
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaOrder
import PanZk.Zkvm.DirectoryWebAttestedChild.Bytes

/-!
# A span's net puts, one activation per changed account

Region 22 takes the current record pointer and positive remaining count.
Its eleven carried words are the current accounts root, previous place,
base of the packed flags, index and pointer to private pairs (old record,
tree path). The index starts at zero and cannot wrap. Each call checks
the next record and returns the root after the entire suffix.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.Keep

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.DirectoryWebChild (byteAtM byteAtM_bwp byteW)
open PanZk.Zkvm.MlDsaBook (arrBytes w64_add)

set_option autoImplicit false

def runProg : SemM (W .u64) := do
  let p : W .u64 := ⟨0⟩
  let n : W .u64 := ⟨1⟩
  let root := dwAt 2
  let previous := dwAt 6
  let flags : W .u64 := ⟨10⟩
  let i : W .u64 := ⟨11⟩
  let privatePair : W .u64 := ⟨12⟩
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW 22#64
  requireLtW zero n
  let flag ← byteAtM flags i
  let (old, sib) ← consReadW privatePair.toConsPtr
  let (after, place) ← putEntry p old sib flag root
  let first ← eqW i zero
  let rises ← earlierM previous place
  let valid ← first ||w rises
  requireW valid
  let j ← i +w one
  requireLtW i j
  let q ← addKW p 12#64
  let pairs ← addKW privatePair 1#64
  let left ← n -w one
  let more ← neZeroW left
  let out ← allocD after
  let next ← withGuard more (callNextW self q left (after.wires ++ place.wires ++ [flags, j, pairs]))
  muxW more next out.fromHashPtr

def runSrc := SemM.regionC 22 "ssq_span_kept" 1 11 runProg

def flagSlice (mem : Heap) (flags i : Word) (n : Nat) : List UInt8 :=
  (List.range n).map fun j => byteW mem flags (i + w64 j)

def Run (H : Comp) (Q : Asked) (mem : Heap) (p flags i : Word) (n : Nat) (root previous post : Dg) : Prop :=
  ∃ entries : List Entry, entries.length = n ∧ RowsAt mem p entries ∧
    flagSlice mem flags i n = entries.map (fun e => flagByte e.new) ∧
    Rising ((if i = 0#64 then [] else [placeRank previous]) ++ entries.map (Entry.rank H)) ∧
    FlagPuts H Q root entries post

def runC (H : Comp) (Q : Asked) : RegionContract := fun mem p n cs ret =>
  Run H Q mem p (cs.getD 8 0#64) (cs.getD 9 0#64) n.toNat (dgAt cs 0) (dgAt cs 4) (recAt mem ret)

variable {H : Comp} {Q : Asked} {mem : Heap} {p flags i : Word} {n : Nat} {root previous post : Dg}

private theorem slice_cons :
    flagSlice mem flags i (n+1) = byteW mem flags i :: flagSlice mem flags (i + 1#64) n := by
  simp only [flagSlice, List.range_succ_eq_map, List.map_cons, List.map_map,
    show w64 0 = 0#64 from rfl, BitVec.add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  change byteW mem flags (i + w64 (j + 1)) = byteW mem flags (i + 1#64 + w64 j)
  rw [w64_add, show w64 1 = 1#64 from rfl, BitVec.add_comm (w64 j), BitVec.add_assoc]

private theorem prepend {flag : Word} {place after : Dg}
    (step : Step H Q root after place flag (vkRecordAt mem p))
    (bit : flag.toNat = (byteW mem flags i).toNat)
    (order : i = 0#64 ∨ placeRank previous < placeRank place)
    (next : i + 1#64 ≠ 0#64)
    (rest : Run H Q mem (p + 12#64) flags (i + 1#64) n after place post) :
    Run H Q mem p flags i (n + 1) root previous post := by
  obtain ⟨es, size, rows, bytes, sorted, puts⟩ := rest
  let e : Entry := ⟨flag.getLsbD 0, vkRecordAt mem p⟩
  have eq : flagByte e.new = byteW mem flags i := by
    have lt := step.1
    have cases : flag = 0#64 ∨ flag = 1#64 := by
      rcases (show flag.toNat = 0 ∨ flag.toNat = 1 by omega) with h | h
      · exact .inl (BitVec.eq_of_toNat_eq h)
      · exact .inr (BitVec.eq_of_toNat_eq h)
    apply UInt8.toNat_inj.mp
    rw [← bit]
    change (flagByte (flag.getLsbD 0)).toNat = flag.toNat
    rcases cases with rfl | rfl <;> decide
  have rankNow : e.rank H = placeRank place := by
    rw [step.2.1]
    exact rank_eq H (recAt mem p)
  refine ⟨e :: es, by simp [size], ⟨rfl, rows⟩, ?_, ?_, ?_⟩
  · rw [slice_cons, bytes, List.map_cons, eq]
  · rw [ite_eq_right next] at sorted
    rw [List.map_cons, rankNow]
    by_cases first : i = 0#64
    · rw [ite_eq_left first]; exact sorted
    · rw [ite_eq_right first]; exact ⟨order.resolve_left first, sorted⟩
  · cases step.2.2 with
    | cons k old head six hashed was flag moved put tail =>
      cases tail
      exact .cons k old head six hashed was flag moved put puts

private theorem empty_run (H : Comp) (Q : Asked) (mem : Heap) (p flags i : Word) (r prev : Dg) :
    Run H Q mem p flags i 0 r prev r := by
  refine ⟨[], rfl, trivial, rfl, ?_, .nil r⟩
  split <;> trivial

/-- Recover the exact step from a single checked tree change, including
the placement of its key and the canonical flag word. -/
theorem FlagPuts.single_step {e : Entry} (puts : FlagPuts H Q root [e] post) :
    Step H Q root post (H Dg.zero (e.record.headD Dg.zero)) (w64 (flagByte e.new).toNat) e.record := by
  have bit : (w64 (flagByte e.new).toNat).toNat < 2 ∧
      (w64 (flagByte e.new).toNat).getLsbD 0 = e.new := by
    cases e.new <;> decide
  refine ⟨bit.1, rfl, ?_⟩
  rw [bit.2]
  exact puts

/-- A single-record run reads one full record and one exact byte. The
reverse direction starts the loop from the checked tree change and
uses the resulting root for the terminal carry. -/
theorem Run.single_iff :
    Run H Q mem p flags 0#64 1 root previous post ↔
      ∃ bit, byteW mem flags 0#64 = flagByte bit ∧
        FlagPuts H Q root [⟨bit, vkRecordAt mem p⟩] post := by
  constructor
  · rintro ⟨es, size, rows, bytes, _, puts⟩
    obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp size
    have hd : e.record = vkRecordAt mem p := rows.1
    refine ⟨e.new, (List.cons.inj (show [byteW mem flags 0#64] = [flagByte e.new] from bytes)).1, ?_⟩
    rw [← hd]
    exact puts
  · rintro ⟨bit, byte, puts⟩
    refine prepend puts.single_step ?_ (.inl rfl) (by decide) (empty_run ..)
    rw [byte]
    cases bit <;> rfl

/-- Even a byte with a legal low bit cannot stand for a different flag. -/
#tooth rejects_nonbit : ∀ (H : Comp) (Q : Asked) (mem : Heap) (p flags : Word) (root previous post : Dg),
    2 ≤ (byteW mem flags 0#64).toNat → ¬ Run H Q mem p flags 0#64 1 root previous post := by
  intro H Q mem p flags root previous post high run
  obtain ⟨bit, byte, _⟩ := Run.single_iff.mp run
  rw [byte] at high
  cases bit <;> contradiction

set_option maxHeartbeats 1500000 in
theorem run_region {book : SemBook} {sp : SpongeRel} {K : BookContracts book}
    (hs : IsComp H Q sp) (ids : PlaceContracts H Q placeIds K) (selfC : K 22 = runC H Q) :
    RegionSatisfiesContract book sp K runSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs _ V st e0 e1 hvc
  have hr : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hv : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hf : V 10 = cs.getD 8 0#64 := hvc 8 (by decide)
  have hi : V 11 = cs.getD 9 0#64 := hvc 9 (by decide)
  rw [selfC]
  unfold runC
  rw [← hr, ← hv, ← hf, ← hi, ← e0, ← e1]
  unfold runProg
  dsimp only
  bstep zero z
  bstep one o
  bstep self rid
  bstep positive pos
  bfrag byteAtM_bwp (by wlt) (by wlt) with flag value
  bstep pair read
  refine SemBWP.step (putEntry_bwp hs ids (by wlt) (by wlt) (by wlt) (by wlt) (by dlt)) ?_
  intro ⟨after, place⟩ _ _ _ ⟨_, ⟨ha, hp⟩, put⟩
  dsimp only at ha hp put ⊢
  bstep first start
  bfrag earlierM_bwp (by dlt) (by dlt) with rises order
  bstep valid ok
  bstep larger check
  bstep j offset
  bstep noWrap wrap
  bstep q pointer
  bstep pairs pairPtr
  bstep left size
  bstep more cont
  bfrag allocD_bwp (by dlt) with out allocated
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain ⟨_, _, _, _⟩ := ha
    obtain ⟨_, _, _, _⟩ := hp
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> omega
  intro next _ _ _ ⟨_, _, call, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro result _ _ _ ⟨_, _, _, mux⟩
  rw [ok, BitVec.getLsbD_or, start, z, maskOf_getLsbD_zero, Bool.or_eq_true, decide_eq_true_eq, order] at check
  rw [offset, o] at wrap
  have inc : V 11 + 1#64 ≠ 0#64 := by intro eq; rw [eq] at wrap; simp at wrap
  have nz : V 1 ≠ 0#64 := by intro eq; rw [eq, z] at pos; simp at pos
  obtain ⟨k, len, dec⟩ := step_down nz
  rw [o] at size offset
  have sub : (V left.id).toNat = k := by rw [size, dec]
  rw [len, mux, cont, maskOf_getLsbD_zero]
  apply prepend put value check inc
  by_cases last : V left.id = 0#64
  · rw [last] at sub
    have eq : k = 0 := sub.symm
    rw [eq, ite_eq_right (by simp [last])]
    change Run _ _ _ _ _ _ _ _ _ (recAt mem (V out.id))
    rw [allocated]
    exact empty_run ..
  · have on : (true && (V more.id).getLsbD 0) = true := by rw [cont, maskOf_getLsbD_zero]; simp [last]
    have tail := call on rfl
    dsimp only at tail
    rw [rid, show (22#64).toNat = 22 from rfl, selfC] at tail
    change Run H Q mem (V q.id) (V 10) (V j.id) (V left.id).toNat (after.v V) (place.v V) (recAt mem (V next.id)) at tail
    rw [pointer, offset, sub] at tail
    rw [ite_eq_left (by simp [last])]
    exact tail

/-- Starting at index zero fixes the entire wire slice, with no extra
list of records supplied by a caller. -/
theorem Run.stream {base : Word} (even : base.toNat % 2 = 0) (fits : n < 2^64)
    (run : Run H Q mem (base + 8#64) (base + 8#64 + w64 (12 * n)) 0#64 n root previous post) :
    ∃ es : List Entry, es.length = n ∧ Rising (es.map (Entry.rank H)) ∧ FlagPuts H Q root es post ∧
      arrBytes mem base (128 + 193 * n) =
        keptBytes (recAt mem base) (recAt mem (base + 2#64)) (recAt mem (base + 4#64)) (recAt mem (base + 6#64)) es := by
  obtain ⟨es, rfl, rows, flags, order, puts⟩ := run
  refine ⟨es, rfl, order, puts, stream_bytes even rows ?_⟩
  rw [← flags]
  apply List.map_congr_left
  intro j hj
  simp only [byteW, BitVec.zero_add, w64_toNat (Nat.lt_trans (List.mem_range.mp hj) fits)]

#assert_std_axioms FlagPuts.single_step Run.single_iff rejects_nonbit
#assert_std_axioms run_region Run.stream

end PanZk.Zkvm.SolanaSquared.Book.Keep

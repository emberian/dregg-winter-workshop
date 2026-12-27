-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfHostSound.Entry
import Dsig.Tooth

/-!
# `PanZk.Zkvm.SbpfHostSound`: what a proof of the host's book says

`Asks H tape O`: the call records `tape` are asks, each answered by the chain over its blocks (`Ask.record`), and after them the one that publishes `O`.

* `hostBook_run_sound`: an execution of `hostBook` from its entry that does not trap returns the root over a program's digest, an entry state's, the root of a run and `O`,
  where the run's root is of a tape with `Asks H tape O` and an exit code of zero (`Hosted`).
* `hosted_run_proves`: with an execution of `sparseCallBook` that returned that run's root, the word machine ran the program, from a memory constructed from the checked rows, to a clean exit, and
  every invocation of it was answered so. Otherwise two blocks that were hashed collide.
* `hostBook_trace_sound`, `hostBook_ok`: the same of a trace whose checks pass, and what the hiding proof of the book needs of it.
-/

namespace PanZk.Zkvm.SbpfHost

open PanZk.Zkvm.SemVmLinks
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfWordSem
open PanZk.Zkvm.SbpfChiplets (badBit requireZerosW domSbpfCalls)
open PanZk.Zkvm.SbpfChipletSound
open PanZk.Zkvm.SbpfSparse
open PanZk.Zkvm.SbpfSparseSound
open Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false
set_option maxRecDepth 4000

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {H : Dig → Dig → Dig}

theorem ask_lane (hb : IsRegion b askSrc) {at_ stop ret : Word} (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rAsk) at_ stop [] ret) :
    AskLane b mem sponge K at_ stop :=
  h.lane1 (Q := fun _ => AskLane b mem sponge K at_ stop) hb fun _ _ _ h0 h1 _ => ask_wp h0 h1

theorem block_lane (hH : IsHash H sponge) (hb : IsRegion b blockSrc) {at_ left to stop ret : Word} {s : Dig}
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rBlock) at_ left (words s ++ [to, stop]) ret) : BlockLane b mem sponge K H at_ left s to stop :=
  h.lane1 (Q := fun _ => BlockLane b mem sponge K H at_ left s to stop) hb fun _ _ _ h0 h1 hc =>
    block_wp hH h0 h1 (hc 0 (by decide)) (hc 1 (by decide)) (hc 2 (by decide)) (hc 3 (by decide)) (hc 4 (by decide)) (hc 5 (by decide))

theorem out_lane (hb : IsRegion b outSrc) {at_ to stop ret : Word} {s : Dig}
    (h : RunsTo b mem sponge (K + 1) (BitVec.ofNat 64 rOut) at_ to (words s ++ [stop]) ret) : OutLane b mem sponge K at_ to s stop :=
  h.lane1 (Q := fun _ => OutLane b mem sponge K at_ to s stop) hb fun _ _ _ h0 h1 hc =>
    out_wp h0 h1 (hc 0 (by decide)) (hc 1 (by decide)) (hc 2 (by decide)) (hc 3 (by decide)) (hc 4 (by decide))

/-! ## The walk -/

/-- The blocks of an ask, chained, and the lane that has their chain. -/
theorem blocks_walk (hH : IsHash H sponge) (hb : IsRegion b blockSrc) : ∀ {K : Nat} {at_ left to stop r : Word} {s : Dig}, 0 < left.toNat →
    RunsTo b mem sponge K (BitVec.ofNat 64 rBlock) at_ left (words s ++ [to, stop]) r →
    ∃ (l : List Dig) (K' : Nat) (r' : Word), l.length = left.toNat ∧ l.length + K' ≤ K ∧ heapCells mem at_ (2 * l.length) = l.flatMap pair ∧
      RunsTo b mem sponge K' (BitVec.ofNat 64 rOut) (at_ + BitVec.ofNat 64 (2 * l.length)) to (words (chainD H s l) ++ [stop]) r' ∧
      ∀ x ∈ chainBlocksD H s l, Queried H sponge x
  | 0, _, _, _, _, _, _, _, h => by obtain ⟨_, _, _, h, _⟩ := h; exact absurd h (Nat.not_lt_zero _)
  | K + 1, at_, left, to, stop, r, s, h0, h => by
    have lane := block_lane hH hb h
    unfold BlockLane at lane
    obtain ⟨hq, lane⟩ := lane
    have two : heapCells mem at_ 2 = pair (blockAt mem at_) := by
      rw [heapCells_succ, heapCells_succ]; rfl
    by_cases h1 : 1 < left.toNat
    · rw [ite_eq_left h1] at lane
      obtain ⟨r1, lane⟩ := lane
      have e : (left - 1#64).toNat = left.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact Nat.le_of_lt h1)]; rfl
      obtain ⟨l, K', r', g1, g2, g3, g4, g5⟩ := blocks_walk hH hb (by rw [e]; omega) lane
      refine ⟨blockAt mem at_ :: l, K', r', by rw [List.length_cons, g1, e]; omega, by rw [List.length_cons]; omega, ?_, ?_, fun x hx => ?_⟩
      · rw [List.length_cons, show 2 * (l.length + 1) = 2 + 2 * l.length by omega, heapCells_append, two, List.flatMap_cons]
        exact congrArg _ g3
      · rw [List.length_cons, show 2 * (l.length + 1) = 2 + 2 * l.length by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
        exact g4
      · simp only [chainBlocksD, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hq
        · exact g5 x hx
    · rw [ite_eq_right h1] at lane
      obtain ⟨r1, lane⟩ := lane
      refine ⟨[blockAt mem at_], K, r1, by rw [List.length_singleton]; omega, by rw [List.length_singleton]; omega,
        by rw [List.length_singleton, two]; rfl, lane, fun x hx => ?_⟩
      simp only [chainBlocksD, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact hq

theorem ask_cells {at_ stop : Word} {l : List Dig} {K' : Nat} (lane : AskLane b mem sponge K at_ stop) (len : l.length = (mem (at_ + 2#64)).2.toNat)
    (over : heapCells mem (at_ + 8#64) (2 * l.length) = l.flatMap pair)
    (out : OutLane b mem sponge K' (at_ + 8#64 + BitVec.ofNat 64 (2 * l.length)) (mem (at_ + 3#64)).1 (chainD H (blockAt mem (at_ + 5#64)) l) stop) :
    heapCells mem at_ (8 + (2 * l.length + 4)) =
      Ask.cells H ⟨(mem at_).2, (mem (at_ + 1#64)).1, (mem (at_ + 1#64)).2, (mem (at_ + 2#64)).1, (mem (at_ + 3#64)).1, blockAt mem (at_ + 5#64), l⟩ := by
  have hn : BitVec.ofNat 64 l.length = (mem (at_ + 2#64)).2 := by rw [len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have eight : heapCells mem at_ 8 = [(askNumber, (mem at_).2), ((mem (at_ + 1#64)).1, (mem (at_ + 1#64)).2), ((mem (at_ + 2#64)).1, BitVec.ofNat 64 l.length),
      ((mem (at_ + 3#64)).1, 0#64), ((mem (at_ + 1#64)).2, readTag)] ++ pair (blockAt mem (at_ + 5#64)) ++
      [((mem (at_ + 2#64)).1, BitVec.ofNat 64 l.length <<< 5 + readBit)] := by
    rw [hn, ← lane.number, ← lane.kind, ← lane.state, ← lane.blocks]
    have z : ∀ a, heapCells mem a 0 = [] := fun _ => rfl
    simp only [heapCells_succ, z, pair, blockAt, BitVec.add_assoc, BitVec.reduceAdd]
    rfl
  have four : heapCells mem (at_ + 8#64 + BitVec.ofNat 64 (2 * l.length)) 4 =
      [((mem (at_ + 3#64)).1, writeTag)] ++ pair (chainD H (blockAt mem (at_ + 5#64)) l) ++ [(0#64, 0#64)] := by
    have p0 := out.place
    have p1 := out.first
    have p2 := out.second
    have p3 := out.ends
    generalize at_ + 8#64 + BitVec.ofNat 64 (2 * l.length) = a at *
    simp only [heapCells_succ, BitVec.add_assoc, BitVec.reduceAdd]
    rw [p0, p1, p2, p3]; rfl
  rw [heapCells_append, heapCells_append, show at_ + BitVec.ofNat 64 8 = at_ + 8#64 from rfl, eight, over, four]
  simp only [Ask.cells, List.append_assoc]

/-- **The asks from `at_` to `stop`.** -/
theorem asks_walk (hH : IsHash H sponge) (hA : IsRegion b askSrc) (hB : IsRegion b blockSrc) (hO : IsRegion b outSrc) (K : Nat) :
    ∀ {at_ stop r : Word}, RunsTo b mem sponge K (BitVec.ofNat 64 rAsk) at_ stop [] r →
      ∃ (asks : List Ask) (n : Nat), heapCells mem at_ n = asks.flatMap (Ask.cells H) ∧ at_ + BitVec.ofNat 64 n = stop ∧ n ≤ 8 * K ∧
        (∀ a ∈ asks, a.over.length ≤ K) ∧ ∀ a ∈ asks, ∀ x ∈ chainBlocksD H a.from_ a.over, Queried H sponge x := by
  induction K using Nat.strongRecOn with
  | ind K ih =>
    intro at_ stop r h
    cases K with
    | zero => obtain ⟨_, _, _, h, _⟩ := h; exact absurd h (Nat.not_lt_zero _)
    | succ K =>
      have lane := ask_lane hA h
      obtain ⟨r1, go⟩ := lane.next
      have hpos : 0 < (mem (at_ + 2#64)).2.toNat := Nat.pos_of_ne_zero fun h => lane.some (BitVec.eq_of_toNat_eq h)
      obtain ⟨l, K1, r2, g1, g2, g3, g4, g5⟩ := blocks_walk (s := blockAt mem (at_ + 5#64)) hH hB hpos (by
        simpa only [blockAt, words, BitVec.add_assoc, BitVec.reduceAdd, List.cons_append, List.nil_append] using go)
      cases K1 with
      | zero => obtain ⟨_, _, _, h, _⟩ := g4; exact absurd h (Nat.not_lt_zero _)
      | succ K1 =>
        have out := out_lane hO g4
        have cells := ask_cells (H := H) lane g1 g3 out
        have at4 : at_ + 8#64 + BitVec.ofNat 64 (2 * l.length) + 4#64 = at_ + BitVec.ofNat 64 (8 + (2 * l.length + 4)) := by
          rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
        have next := out.next
        rw [at4] at next
        by_cases he : at_ + BitVec.ofNat 64 (8 + (2 * l.length + 4)) = stop
        · refine ⟨[_], _, by rw [cells, List.flatMap_cons, List.flatMap_nil, List.append_nil], he, by omega, ?_, ?_⟩
          · intro a ha; rw [List.mem_singleton.1 ha]; show l.length ≤ _; omega
          · intro a ha; rw [List.mem_singleton.1 ha]; exact g5
        · obtain ⟨r3, more⟩ := next he
          obtain ⟨asks, n, k1, k2, k3, k4, k5⟩ := ih K1 (by omega) more
          refine ⟨_ :: asks, 8 + (2 * l.length + 4) + n, by rw [heapCells_append, cells, k1, List.flatMap_cons], ?_, by omega, ?_, ?_⟩
          · rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact k2
          · intro a ha
            rcases List.mem_cons.1 ha with rfl | ha
            · show l.length ≤ _; omega
            · have := k4 a ha; omega
          · intro a ha
            rcases List.mem_cons.1 ha with rfl | ha
            · exact g5
            · exact k5 a ha

/-! ## The records -/

/-- The bytes of a word, the lowest first. -/
def unspell (w : Word) : ByteList :=
  [w.setWidth 8, (w >>> 8).setWidth 8, (w >>> 16).setWidth 8, (w >>> 24).setWidth 8, (w >>> 32).setWidth 8, (w >>> 40).setWidth 8, (w >>> 48).setWidth 8,
    (w >>> 56).setWidth 8]

theorem spell_unspell (w : Word) : spell (unspell w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [spell, unspell, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]

def digBytes (d : Dig) : ByteList := unspell d.1 ++ unspell d.2.1 ++ unspell d.2.2.1 ++ unspell d.2.2.2

theorem packCells_dig (d : Dig) (rest : ByteList) (n : Nat) : packCells (n + 2) (digBytes d ++ rest) = pair d ++ packCells n rest := by
  have : packCells (n + 2) (digBytes d ++ rest) =
      (spell (unspell d.1), spell (unspell d.2.1)) :: (spell (unspell d.2.2.1), spell (unspell d.2.2.2)) :: packCells n rest := rfl
  rw [this]
  simp only [spell_unspell]; rfl

theorem packCells_digs : ∀ l : List Dig, packCells (2 * l.length) (l.flatMap digBytes) = l.flatMap pair
  | [] => rfl
  | d :: l => by
    rw [List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 2 by omega, List.flatMap_cons, List.flatMap_cons, packCells_dig, packCells_digs l]

theorem digs_length : ∀ l : List Dig, (l.flatMap digBytes).length = 32 * l.length
  | [] => rfl
  | d :: l => by
    rw [List.flatMap_cons, List.length_append, digs_length l, List.length_cons, show (digBytes d).length = 32 from rfl]; omega

/-- The ask as the word machine has it, answered by `H`: it read the state and the blocks, and the chain over them was written. -/
def Ask.record (H : Dig → Dig → Dig) (a : Ask) : CallRecord where
  hash := 0xa22b9c85#32
  args := [a.state, a.blocks, BitVec.ofNat 64 a.over.length, a.out, 0#64]
  spent := a.spent
  units := a.units
  reads := [(a.state, digBytes a.from_), (a.blocks, a.over.flatMap digBytes)]
  writes := [(a.out, digBytes (chainD H a.from_ a.over))]
  r0 := 0#64

def Last.record (l : Last) (O : Dig) : CallRecord where
  hash := 0xa22b9c85#32
  args := [l.state, l.a1, l.a2, l.a3, 1#64]
  spent := l.spent
  units := l.units
  reads := [(l.state, digBytes O)]
  writes := []
  r0 := 0#64

theorem chunk_dig (r : Role) (va : Word) (d : Dig) : chunkCells (r, (va, digBytes d)) = (va, BitVec.ofNat 64 (32 + r.code * 2 ^ 62)) :: pair d := by
  have := packCells_dig d [] 0
  rw [List.append_nil] at this
  show (va, BitVec.ofNat 64 ((digBytes d).length + r.code * 2 ^ 62)) :: packCells (((digBytes d).length + 15) / 16) (digBytes d) = _
  rw [show (digBytes d).length = 32 from rfl, show (32 + 15) / 16 = 0 + 2 from rfl, this]
  simp [packCells]

theorem chunk_digs (va : Word) (l : List Dig) :
    chunkCells (.read, (va, l.flatMap digBytes)) = (va, BitVec.ofNat 64 l.length <<< 5 + readBit) :: l.flatMap pair := by
  show (va, BitVec.ofNat 64 ((l.flatMap digBytes).length + 1 * 2 ^ 62)) :: packCells (((l.flatMap digBytes).length + 15) / 16) (l.flatMap digBytes) = _
  rw [digs_length, show (32 * l.length + 15) / 16 = 2 * l.length by omega, packCells_digs, BitVec.ofNat_add]
  have : BitVec.ofNat 64 (32 * l.length) = BitVec.ofNat 64 l.length <<< 5 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_comm]
  rw [this]; rfl

theorem Ask.record_cells (H : Dig → Dig → Dig) (a : Ask) : (a.record H).cells = a.cells H := by
  unfold CallRecord.cells Ask.cells CallRecord.chunks Ask.record
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, chunk_dig, chunk_digs, List.append_assoc,
    List.append_nil, List.getD_cons_zero, List.getD_cons_succ]
  rfl

theorem Last.record_cells (l : Last) (O : Dig) : (l.record O).cells = l.cells O := by
  unfold CallRecord.cells Last.cells CallRecord.chunks Last.record
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, chunk_dig, List.append_nil,
    List.getD_cons_zero, List.getD_cons_succ]
  rfl

/-- **The host's answers.** The tape is asks, each answered by the chain over its blocks, and then the invocation that publishes `O`. -/
def Asks (H : Dig → Dig → Dig) (tape : List CallRecord) (O : Dig) : Prop :=
  ∃ (asks : List Ask) (l : Last), tape = asks.map (Ask.record H) ++ [l.record O] ∧ ∀ a ∈ asks, a.over.length < 2 ^ 31

/-- The fuel bound on the ask walk bounds each chain in the tape it
reconstructs, including when the final invocation is the only record. -/
theorem asks_of_walk (H : Dig → Dig → Dig) (asks : List Ask) (l : Last) (O : Dig)
    {k : Nat} (fuel : k < 2 ^ 31) (walk : ∀ a ∈ asks, a.over.length ≤ k) :
    Asks H (asks.map (Ask.record H) ++ [l.record O]) O :=
  ⟨asks, l, rfl, fun a ha => Nat.lt_of_le_of_lt (walk a ha) fuel⟩

theorem Asks.small {tape : List CallRecord} {O : Dig} (h : Asks H tape O) : ∀ r ∈ tape, r.Small := by
  obtain ⟨asks, l, rfl, short⟩ := h
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
    refine ⟨rfl, fun c hc => ?_⟩
    have := short a ha
    simp only [Ask.record, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact (by decide : 32 < 2 ^ 62)
    · show (a.over.flatMap digBytes).length < _; rw [digs_length]; omega
    · exact (by decide : 32 < 2 ^ 62)
  · rw [List.mem_singleton.1 hr]
    refine ⟨rfl, fun c hc => ?_⟩
    simp only [Last.record, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact (by decide : 32 < 2 ^ 62)

/-! ## The book -/

theorem hostBook_costs : ∀ src ∈ hostBook.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by kernel_decide

theorem hostBook_plain : Plain hostBook := fun src hs =>
  ⟨(hostBook_costs src hs).1, (hostBook_costs src hs).2, List.all_eq_true.1 hostBook_noLook src hs⟩

theorem hostBook_linksWF : LinksWF hostBook := by kernel_decide

theorem host_region {s : SemSrc} (h : s ∈ hostBook.srcs) : IsRegion hostBook s := isRegion_of_mem (by decide +kernel) h

/-- The digest of a tape (`tapeDigest`). -/
def tapeD (H : Dig → Dig → Dig) (tape : List CallRecord) : Dig :=
  let d := cellChain H (domCalls, 0#64, 0#64, 0#64) (tapeCells tape)
  H d (callsBlock d (BitVec.ofNat 64 (tapeCells tape).length)).2

def tapeBlocks (H : Dig → Dig → Dig) (tape : List CallRecord) : List (Dig × Dig) :=
  callsBlock (cellChain H (domCalls, 0#64, 0#64, 0#64) (tapeCells tape)) (BitVec.ofNat 64 (tapeCells tape).length) ::
    cellBlocks H (domCalls, 0#64, 0#64, 0#64) (tapeCells tape)

/-- What a trace of the host's book has of a run with the root `run`, of the program and the entry state with these digests: its touched words' digest, its units, their number, its salt and its
call records, which are asks and publish `O`. All of it was hashed there, and so was each block of the chains that answered the asks. -/
structure Hosted (H : Dig → Dig → Dig) (sponge : SpongeRel) (prog regs run O : Dig) (dict : Dig) (cu count : Word) (salt : Dig) (tape : List CallRecord) : Prop where
  asks : Asks H tape O
  cells : (tapeCells tape).length < 2 ^ 31
  root : run = H (sparseRootOf H prog regs dict (tapeD H tape) 0#64 cu count) salt
  hashed : ∀ x ∈ runBlocks H prog regs dict (tapeD H tape) cu count salt ++ tapeBlocks H tape, Queried H sponge x
  /-- And each ask was answered by a chain whose blocks were hashed there. -/
  answered : ∃ (asks : List Ask) (l : Last), tape = asks.map (Ask.record H) ++ [l.record O] ∧ ∀ a ∈ asks, ∀ x ∈ chainBlocksD H a.from_ a.over, Queried H sponge x

set_option maxHeartbeats 8000000 in
/-- **An execution of the host's book.** What it returns names a program, an entry state, a run's root and a digest: the run is of that program from that state, ended well, was answered
by `H`, and published the digest. Or two blocks that were hashed collide. -/
theorem hosted_of_run (hH : IsHash H sponge) {a0 a1 fi ret fo : Word} (hfuel : fi.toNat < 2 ^ 31)
    (h : BookSem hostBook mem sponge ⟨0#64, a0, a1, fi, ret, fo, 0#64, []⟩) {prog regs run O : Dig} (hroot : rec4 mem ret = hostRoot H prog regs run O)
    (hno : ¬ Clash H sponge (hostBlocks H prog regs run O)) :
    ∃ dict cu count salt tape, Hosted H sponge prog regs run O dict cu count salt tape := by
  have reg : ∀ {s : SemSrc} (i : Nat), hostBook.srcs[i]? = some s → IsRegion hostBook s := fun _ h => host_region (List.mem_of_getElem? h)
  obtain ⟨K, hK⟩ : ∃ K, K + 1 = 2 ^ 31 := ⟨2 ^ 31 - 1, by decide⟩
  have hrun : RunsTo hostBook mem sponge (K + 1) (BitVec.ofNat 64 0) a0 a1 [] ret := ⟨hostBook_plain, fi, fo, by omega, h⟩
  have lane : ∃ last, EntryLane hostBook mem sponge K H last ret := by
    have hid : entrySrc.regionId = 0 := by
      unfold entrySrc; rw [(semRegionC_no_slots 0 "host_entry" 1 0 entryProg).1]
    have hrun : RunsTo hostBook mem sponge (K + 1) (BitVec.ofNat 64 entrySrc.regionId) a0 a1 [] ret := by rw [hid]; exact hrun
    obtain ⟨_, fi', rs, _, e1, e3, hq⟩ := hrun.inv (reg 0 rfl)
    have key := (SemM.evalSrcC_wp 0 "host_entry" 1 0 entryProg a0 a1 fi' [] rfl rs
      (fun ret log => (∀ q ∈ log, EnvLogOk mem sponge (Enters hostBook mem sponge K) q) → ∃ last, EntryLane hostBook mem sponge K H last ret)
      (fun V es _ _ _ _ => ⟨fun hl hg hgv hAg hSt hL => (entry_wp hH).hold hl hg hgv hAg hSt hL⟩) e3).2
    replace e1 : _ = ret := e1
    rw [← e1]
    exact key fun q h => (hq q h).1
  obtain ⟨last, lane⟩ := lane
  obtain ⟨t, rt, hr, hq, qn, qr⟩ := lane.root
  rw [hr] at hroot
  -- The verifier's blocks are the trace's.
  simp only [hostBlocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hq
  obtain ⟨q1, q2, q3⟩ := hq
  obtain ⟨u1, u2⟩ := eq_of_no_clash hno q3 (by simp [hostBlocks]) hroot
  obtain ⟨u3, u4⟩ := eq_of_no_clash hno q2 (by simp [hostBlocks]) u1
  obtain ⟨u5, u6⟩ := eq_of_no_clash hno q1 (by simp [hostBlocks]) u3
  -- The asks.
  obtain ⟨_, walk⟩ := lane.asks
  obtain ⟨asks, n, w1, w2, w3, w4, w5⟩ := asks_walk (H := H) hH (reg 2 rfl) (reg 3 rfl) (reg 4 rfl) K walk
  have some := lane.some
  have cells := lane.cells
  have hn : n + 9 = (mem 7#64).2.toNat := by
    have e := lane.at_.symm.trans w2.symm
    have e := congrArg (fun x : Word => x - (mem 7#64).1 + 9#64) e
    have l1 : (mem 7#64).1 + (mem 7#64).2 - 9#64 - (mem 7#64).1 + 9#64 = (mem 7#64).2 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := (mem 7#64).1.isLt; have := (mem 7#64).2.isLt; omega
    have l2 : (mem 7#64).1 + BitVec.ofNat 64 n - (mem 7#64).1 + 9#64 = BitVec.ofNat 64 (n + 9) := by
      rw [BitVec.add_comm (mem 7#64).1, BitVec.add_sub_cancel, BitVec.ofNat_add]
    rw [l1, l2] at e
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let l : Last := ⟨(mem last).2, (mem (last + 1#64)).1, (mem (last + 1#64)).2, (mem (last + 2#64)).1, (mem (last + 2#64)).2, (mem (last + 3#64)).1⟩
  have tail : heapCells mem last 9 = l.cells O ++ [(0#64, 0#64)] := by
    have hO : blockAt mem (last + 5#64) = O := lane.out.trans u2
    have e6 : last + 5#64 + 1#64 = last + 6#64 := by rw [BitVec.add_assoc]; rfl
    have eO : pair O = [mem (last + 5#64), mem (last + 6#64)] := by rw [← hO, ← e6]; rfl
    show _ = [(askNumber, (mem last).2), ((mem (last + 1#64)).1, (mem (last + 1#64)).2), ((mem (last + 2#64)).1, (mem (last + 2#64)).2),
      ((mem (last + 3#64)).1, 1#64), ((mem (last + 1#64)).2, readTag)] ++ pair O ++ [(0#64, 0#64)] ++ [(0#64, 0#64)]
    have c0 : mem last = (askNumber, (mem last).2) := Prod.ext lane.number rfl
    have c3 : mem (last + 3#64) = ((mem (last + 3#64)).1, 1#64) := Prod.ext rfl lane.kind
    rw [eO, ← c0, ← c3, ← lane.state]
    simp only [heapCells_succ, BitVec.add_assoc, BitVec.reduceAdd]
    rw [lane.ends, lane.zeros]; rfl
  let tape := asks.map (Ask.record H) ++ [l.record O]
  have all : heapCells mem (mem 7#64).1 (mem 7#64).2.toNat = tapeCells tape := by
    rw [← hn, heapCells_append, w1, w2, tail]
    show _ = (asks.map (Ask.record H) ++ [l.record O]).flatMap CallRecord.cells ++ [(0#64, 0#64)]
    rw [List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil, l.record_cells O]
    simp only [Ask.record_cells, List.append_assoc]
  have len : (tapeCells tape).length = (mem 7#64).2.toNat := by rw [← all, heapCells_length]
  obtain ⟨c1, c2⟩ := tapeHash_chain (d := (domCalls, 0#64, 0#64, 0#64)) hH (reg 1 rfl) (by omega) (by omega) rt
  rw [all] at c1 c2
  have hn64 : (mem 7#64).2 = BitVec.ofNat 64 (tapeCells tape).length := by rw [len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [c1, hn64] at qn u4 qr
  rw [u5, u6] at u4 qr
  refine ⟨blockAt mem 4#64, (mem 6#64).1, (mem 6#64).2, blockAt mem 8#64, tape, asks_of_walk H asks l O (by omega : K < 2 ^ 31) w4, by omega, u4.symm, fun x hx => ?_, ⟨asks, l, rfl, w5⟩⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact qr x hx
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact qn
    · exact c2 x hx

theorem hostBook_run_sound (hH : IsHash H sponge) {a0 a1 fi ret fo : Word} (hfuel : fi.toNat < 2 ^ 31)
    (h : BookSem hostBook mem sponge ⟨0#64, a0, a1, fi, ret, fo, 0#64, []⟩) {prog regs run O : Dig} (hroot : rec4 mem ret = hostRoot H prog regs run O) :
    (∃ dict cu count salt tape, Hosted H sponge prog regs run O dict cu count salt tape) ∨ Clash H sponge (hostBlocks H prog regs run O) := by
  by_cases hno : Clash H sponge (hostBlocks H prog regs run O)
  · exact .inr hno
  exact .inl (hosted_of_run hH hfuel h hroot hno)

/-! ## The run that was answered -/

/-- A run of the sparse book whose root is over a digest of touched words has a list of them with that digest. -/
theorem sparse_rows (hH : IsHash H sponge) {a0 a1 fi ret fo : Word} (hfuel : fi.toNat < 2 ^ 31)
    (h : BookSem sparseCallBook mem sponge ⟨0#64, a0, a1, fi, ret, fo, 0#64, []⟩) {prog regs dict calls salt : Dig} {exit cu count : Word}
    (hroot : rec4 mem ret = H (sparseRootOf H prog regs dict calls exit cu count) salt) :
    (∃ rows : List Touched, rows.length < 2 ^ 31 ∧ BitVec.ofNat 64 rows.length = count ∧ dict = rowChain H 0 zeroD rows ∧
      (∀ x ∈ rowBlocks H 0 zeroD rows, Queried H sponge x) ∧
      rows.Pairwise (fun s t => s.addr.toNat < t.addr.toNat) ∧
      ∀ t ∈ rows, alignW t.addr = t.addr) ∨
      Clash H sponge ((sparseRootOf H prog regs dict calls exit cu count, salt) :: sparseRootBlocks H prog regs dict calls exit cu count) := by
  by_cases hno : Clash H sponge ((sparseRootOf H prog regs dict calls exit cu count, salt) :: sparseRootBlocks H prog regs dict calls exit cu count)
  · exact .inr hno
  refine .inl ?_
  have reg : ∀ {s : SemSrc} (i : Nat), sparseCallBook.srcs[i]? = some s → IsRegion sparseCallBook s := fun _ h =>
    sparse_region (List.mem_of_getElem? h)
  obtain ⟨K, hK⟩ : ∃ K, K + 1 = 2 ^ 31 := ⟨2 ^ 31 - 1, by decide⟩
  have hrun : RunsTo sparseCallBook mem sponge (K + 1) 0#64 a0 a1 [] ret := ⟨sparseCallBook_plain, fi, fo, by omega, h⟩
  obtain ⟨hok, hent⟩ := sparse_entry_of_run hH (reg 0 rfl) hrun
  obtain ⟨_, _, _, _, _, _, _, _, _, _, out, t, top, _, _, rW, hr, hqs, hqr, _, _⟩ := hent
  rw [hr] at hroot
  have hroot := (eq_of_no_clash hno hqs List.mem_cons_self hroot).1
  obtain ⟨_, _, b3, _, _, _, b7⟩ := sparseRootOf_inj hno hqr (fun x hx => List.mem_cons_of_mem _ hx) hroot
  have small : (mem 9#64).1.toNat < 2 ^ 31 := hok.small _ (by simp)
  by_cases hd : (mem 9#64).1 = 0#64
  · refine ⟨[], by decide, ?_, ?_, (fun _ h => nomatch h), .nil, (fun _ h => nomatch h)⟩
    · rw [← b7, hd]; rfl
    · rw [← b3, hd]; simp [rowChain]
  · have lens := hok.lens
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lens
    obtain ⟨l1, l2, l3⟩ := lens
    let cfg : Cfg := { ver := .v3, numSlots := 0#64, textVaddr := 0#64, gaps := (mem 19#64).1.getLsbD 0, roVaddr := 0#64, roLen := 0#64,
                       stackLen := (mem 19#64).2, heapLen := (mem 20#64).1, inputLen := (mem 20#64).2, budget := 0#64 }
    have hg : cfg.gaps = true → cfg.stackLen.toNat < 2 ^ 31 ∧ cfg.stackLen.toNat % 4096 = 0 := fun h => stack_mask (hok.gapped h) l1
    have hpos : 0 < (mem 9#64).1.toNat := Nat.pos_of_ne_zero fun h => hd (BitVec.eq_of_toNat_eq h)
    obtain ⟨rows, g1, g2, g4, sorted, checked⟩ := touched_rows (cfg := cfg) (prev := 0#64) hH ⟨l1, fun h => (hg h).1, l2, l3⟩ (fun h => (hg h).2) rfl rfl rfl (reg 6 rfl) hpos (rW hd)
    refine ⟨rows, by omega, ?_, ?_, g4, sorted, ?_⟩
    · rw [← b7, g1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [← b3, ite_eq_left hd, g2]
    · intro t ht
      obtain ⟨i, hi⟩ := List.getElem?_of_mem ht
      obtain ⟨key, he, _⟩ := checked i t hi
      rw [← he, alignW_aligned]

/-- The statement of a run of the program and the entry state of `st`, that ended well. -/
def ranFrom (st : Stmt) (rows : List Touched) (tape : List CallRecord) (cu : Word) : Stmt :=
  { st with dict := rows, tape := tape, exitCode := 0#64, cuUsed := cu }

/-- **Two blocks that somebody hashed collide**: `y` in the trace with the sponge `sponge`, and `x` there, in the trace with the sponge `other`, or among the blocks `known`. -/
def Crash (H : Dig → Dig → Dig) (sponge other : SpongeRel) (known : List (Dig × Dig)) : Prop :=
  ∃ x y, y ≠ x ∧ H y.1 y.2 = H x.1 x.2 ∧ Queried H sponge y ∧ (Queried H sponge x ∨ Queried H other x ∨ x ∈ known)

theorem Crash.of {H : Dig → Dig → Dig} {sponge other : SpongeRel} {known bs : List (Dig × Dig)} (h : Clash H sponge bs)
    (hb : ∀ x ∈ bs, Queried H sponge x ∨ Queried H other x ∨ x ∈ known) : Crash H sponge other known :=
  let ⟨x, hx, y, qy, ne, e⟩ := h
  ⟨x, y, ne, e, qy, hb x hx⟩

/-- What whoever knows a program and its entry state hashes for their digests. -/
def startBlocks (H : Dig → Dig → Dig) (st : Stmt) : List (Dig × Dig) :=
  progBlocks st H ++ regsBlocks H st.regs st.stackLen st.heapLen st.inputLen st.height

/-- Fill the aligned words of the dictionary, leaving every other byte zero. -/
def beforeMemory : List Touched → Bytes
  | [] => fun _ => 0#8
  | t :: ts => fun a => if alignW a = t.addr then (t.before >>> (8 * (a - t.addr).toNat)).setWidth 8
      else beforeMemory ts a

/-- Every touched word, including a final partial input word, has its stated value. -/
theorem beforeMemory_hasWord (len : Word) {rows : List Touched}
    (sorted : rows.Pairwise (fun s t => s.addr.toNat < t.addr.toNat))
    (aligned : ∀ t ∈ rows, alignW t.addr = t.addr) :
    ∀ t ∈ rows, HasWord len (beforeMemory rows) t.addr t.before := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lt, tail⟩ := List.pairwise_cons.mp sorted
    intro t ht k hk
    have hk8 : k < 8 := by unfold wordLen at hk; split at hk <;> omega
    have hal := aligned t ht
    have he : alignW (t.addr + BitVec.ofNat 64 k) = t.addr := by
      simpa only [hal] using alignW_add_small t.addr hk8
    simp only [beforeMemory, he]
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [ite_eq_left rfl, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    · have ne : t.addr ≠ x.addr := by
        intro e
        have h := lt t ht
        rw [e] at h
        exact Nat.lt_irrefl _ h
      rw [ite_eq_right ne]
      exact ih tail (fun y hy => aligned y (List.mem_cons_of_mem _ hy)) t ht k hk

/-- A concrete compatible input, a machine execution from that input and its clean exit. -/
def CleanRun (st : Stmt) : Prop :=
  ∃ (sc : SysCfg) (ro m : Bytes) (s : SbpfWordSem.St),
    sc.stackHeight = st.height ∧ sc.inputHostBase % 4 = 0 ∧ st.RoIs ro ∧
    (∀ t ∈ st.dict, HasWord st.inputLen m t.addr t.before) ∧ st.Starts m s ∧
    ∃ (fuel : Nat) (s' : SbpfWordSem.St),
      runRec (st.cfg st.cuUsed) st.codeWord ro isRecorded (servedSys (st.cfg st.cuUsed) sc ro)
        fuel s st.tape = some s' ∧ s'.regs 0 = 0#64 ∧ s'.cu = st.cuUsed ∧
      (∀ t ∈ st.dict, HasWord st.inputLen s'.mem t.addr t.after) ∧
      ∀ a, (∀ t ∈ st.dict, t.addr ≠ alignW a) → s'.mem a = m a

theorem cleanRun_of_proves {st : Stmt} (ok : st.Proves) (exit : st.exitCode = 0#64)
    (sorted : st.dict.Pairwise (fun s t => s.addr.toNat < t.addr.toNat))
    (aligned : ∀ t ∈ st.dict, alignW t.addr = t.addr) : CleanRun st := by
  -- Served syscalls use the stack height and alignment. Hash and curve calls go through the tape.
  let sc : SysCfg := ⟨true, 0, true, st.height, [], id, fun _ => false⟩
  let ro : Bytes := fun a => st.ro.getD (a - st.roVaddr).toNat 0#8
  let m := beforeMemory st.dict
  let s : SbpfWordSem.St :=
    { regs := fun i => if i = 0 then 0#64 else st.regs i, pc := st.entry, cu := 0#64, frames := [], mem := m }
  have hr : st.RoIs ro := by
    intro k hk
    have bound := ok.1.ro
    unfold ro
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  have hm := beforeMemory_hasWord st.inputLen sorted aligned
  have hs : st.Starts m s := ⟨rfl, fun i hi _ => ite_eq_right (by omega), rfl, rfl, rfl, rfl⟩
  refine ⟨sc, ro, m, s, rfl, rfl, hr, hm, hs, ?_⟩
  have h := ok.2 st.cuUsed sc ro m s (Nat.le_refl _) rfl rfl hr hm hs
  rwa [exit] at h

/-- Two conflicting initial values at one mapped byte cannot describe a clean run. -/
#tooth tooth_conflicting_initial_byte : ∀ {st : Stmt} {x y : Touched}, x ∈ st.dict → y ∈ st.dict →
    x.addr = y.addr → 0 < wordLen st.inputLen x.addr →
    x.before.setWidth 8 ≠ y.before.setWidth 8 → ¬ CleanRun st := by
  rintro st x y hx hy he hk ne ⟨_, mro, m, _, _, _, _, hm, _⟩
  have h1 := hm x hx 0 hk
  have h2 := hm y hy 0 (by rwa [← he])
  rw [← he] at h2
  exact ne (by simpa using h1.symm.trans h2)

/-- **A run whose host was checked.** One proof is of a run with the root `run`, and the host's of the same root. Then the word machine ran the program from the entry state of `st`, over some memory,
to a clean exit, and its invocations were answered by `H` but for the last, which published `O`; or two blocks that were hashed collide. -/
theorem hosted_run_proves {other : SpongeRel} (hH : IsHash H sponge) {a0 a1 fi ret fo : Word} (hfuel : fi.toNat < 2 ^ 31)
    (h : BookSem sparseCallBook mem sponge ⟨0#64, a0, a1, fi, ret, fo, 0#64, []⟩) (st : Stmt) (code : 0 < st.code.length ∧ st.code.length < 2 ^ 64) (ro : st.ro.length < 2 ^ 64)
    {run O dict salt : Dig} {cu count : Word} {tape : List CallRecord} (hroot : rec4 mem ret = run)
    (hosted : Hosted H other (sparseProgDigest st H) (st.regsD H) run O dict cu count salt tape) :
    (∃ rows, Asks H tape O ∧ (ranFrom st rows tape cu).Proves ∧ CleanRun (ranFrom st rows tape cu)) ∨ Crash H sponge other (startBlocks H st) := by
  rcases sparse_rows hH hfuel h (hroot.trans hosted.root) with ⟨rows, short, len, chain, hashed, sorted, aligned⟩ | bad
  · have e : run = sparseRoot (ranFrom st rows tape cu) H salt := by
      rw [hosted.root, chain, ← len]; rfl
    have cells := hosted.cells
    have sized : (ranFrom st rows tape cu).Sized :=
      ⟨code.1, code.2, ro, Nat.lt_trans short (by decide), Nat.lt_trans cells (by decide), hosted.asks.small⟩
    rcases sparseCallBook_run_sound hH (ranFrom st rows tape cu) sized hfuel h (hroot.trans e) with ok | bad
    · exact .inl ⟨rows, hosted.asks, ok, cleanRun_of_proves ok rfl sorted aligned⟩
    · refine .inr (.of bad fun x hx => ?_)
      have hosts : ∀ x ∈ runBlocks H (sparseProgDigest st H) (st.regsD H) dict (tapeD H tape) cu count salt ++ tapeBlocks H tape, Queried H other x := hosted.hashed
      rw [chain, ← len] at hosts
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .inr (.inl (hosts _ (List.mem_append_left _ List.mem_cons_self)))
      rcases List.mem_append.1 hx with hx | hx
      · exact .inr (.inl (hosts _ (List.mem_append_left _ (List.mem_cons_of_mem _ hx))))
      rcases List.mem_append.1 hx with hx | hx
      · exact .inr (.inr (List.mem_append_left _ hx))
      rcases List.mem_append.1 hx with hx | hx
      · exact .inr (.inr (List.mem_append_right _ hx))
      rcases List.mem_append.1 hx with hx | hx
      · exact .inl (hashed x hx)
      · exact .inr (.inl (hosts _ (List.mem_append_right _ hx)))
  · exact .inr (.of bad fun x hx => .inr (.inl (hosted.hashed x (List.mem_append_left _ hx))))

/-- Join successful executions by their common run root. Both heaps
and both sponge relations may differ. Keep the host's collision
alternative separate from the sparse run's failure. -/
theorem checked_host_run {other : SpongeRel} {hostMem : Heap}
    (hH : IsHash H sponge) (otherH : IsHash H other)
    {a0 a1 fi ret fo b0 b1 gi result go : Word} (hfuel : fi.toNat < 2 ^ 31) (gfuel : gi.toNat < 2 ^ 31)
    (h : BookSem sparseCallBook mem sponge ⟨0#64, a0, a1, fi, ret, fo, 0#64, []⟩)
    (host : BookSem hostBook hostMem other ⟨0#64, b0, b1, gi, result, go, 0#64, []⟩)
    (st : Stmt) (code : 0 < st.code.length ∧ st.code.length < 2 ^ 64) (ro : st.ro.length < 2 ^ 64)
    {run O : Dig} (root : rec4 mem ret = run)
    (bind : rec4 hostMem result = hostRoot H (sparseProgDigest st H) (st.regsD H) run O) :
    (∃ tape cu rows, Asks H tape O ∧ (ranFrom st rows tape cu).Proves ∧ CleanRun (ranFrom st rows tape cu)) ∨
      Clash H other (hostBlocks H (sparseProgDigest st H) (st.regsD H) run O) ∨ Crash H sponge other (startBlocks H st) := by
  rcases hostBook_run_sound otherH gfuel host bind with ⟨_, cu, _, _, tape, checked⟩ | clash
  · exact (hosted_run_proves hH hfuel h st code ro root checked).imp (fun ok => ⟨tape, cu, ok⟩) Or.inr
  · exact .inr (.inl clash)

section
variable {R : Type}

/-- **An accepted trace of the host's book.** The hypotheses are those of `trace_runs`, which a verifier's checks establish. -/
theorem hostBook_trace_sound [LawfulIntegralDomain R] [DecidableEq R] (S : List R) (hS : S.Nodup) (T : Trace)
    (hSat : ∀ l ∈ tableLanes T.tabs, l.1 ∈ hostBook.srcs ∧ (SemReg.compile l.1).circuit.Sat l.2 ∧ (SemReg.compile l.1).FieldSat l.2)
    (rounds : Nat) (dom : UInt8)
    (hTab : ∀ j, j < 2 ^ T.spongeLg → ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ spongeRec T j = spongeRecOf rounds v)
    (hComp : ∀ t ∈ T.tabs, ∀ p ∈ (SemReg.compile t.1).alignedPorts, ¬ isPerm p → ∀ i, i < t.2.length →
      ∃ v, (keccakSponge64Circuit rounds dom).Sat v ∧ compRec T t.1 p i = spongeRecOf rounds v)
    (hPerm : ∀ t ∈ T.tabs, ∀ p ∈ (SemReg.compile t.1).alignedPorts, isPerm p → ∀ w ∈ t.2, PermReal rounds (p.vals.map w))
    (hPlain : T.stateAbi = none) (hMode : T.rootMode = .arenaHashPtr) (hEntry : (entryCircuit T.rootMode T.obl).Sat T.entry)
    (hCopy : T.RootCopy entryRecord) (hEn : T.entry entryWEn = BitVec.allOnes 64) (hRegion : T.entry entryWRegion = 0#64)
    (hStatus : T.entry entryWStatus = 0#64) (hFuel : (T.entry entryWFuelIn).toNat < 2 ^ 31) {prog regs run O : Dig}
    (hRoot : (T.entry (entryWSettledRoot 0), T.entry (entryWSettledRoot 1), T.entry (entryWSettledRoot 2),
      T.entry (entryWSettledRoot 3)) = hostRoot (spongeH rounds dom) prog regs run O) :
    (∃ dict cu count salt tape, Hosted (spongeH rounds dom) T.spongeRel prog regs run O dict cu count salt tape) ∨
      Clash (spongeH rounds dom) T.spongeRel (hostBlocks (spongeH rounds dom) prog regs run O) ∨ ∃ c ∈ T.checks (R := R) hostBook, c.Small S := by
  rcases trace_runs hostBook hostBook_linksWF hostBook_costs S hS T hSat rounds dom hTab hComp hPerm hPlain hMode hEntry
    hCopy hEn hRegion hStatus with ⟨hrec, hroot, hH⟩ | hsmall
  · exact (hostBook_run_sound hH hFuel hrec (hroot.trans hRoot)).imp id .inl
  · exact .inr (.inr hsmall)

end

open PanZk.Zkvm.HiddenLayoutWf (BookLayoutsValid)
open PanZk.Zkvm.HiddenPlacement PanZk.Zkvm.HiddenBookSound

/-- What the hiding proof of a book asks of it (`book_hidden_trace_sound`). -/
theorem hostBook_ok : BookOk hostBook := bookOk_of_ops _ (by kernel_decide)

theorem hostBook_layouts : BookLayoutsValid hostBook := layouts_of_ok hostBook_ok

/-! ## Teeth -/

/-- **An answer that is not the chain is refused**: the lane that ends an ask holds the cells written to the state that its blocks were chained into. -/
#tooth tooth_forged_answer : ∀ {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {at_ to stop : Word} {s : Dig},
    mem (at_ + 1#64) ≠ (s.1, s.2.1) → ¬ OutLane b mem sponge K at_ to s stop := fun h lane => h lane.first

/-- **An invocation that asks for something else is refused**: another number, or a fifth argument, is no ask. -/
#tooth tooth_other_invocation : ∀ {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {at_ stop : Word},
    (mem at_).1 ≠ askNumber ∨ (mem (at_ + 3#64)).2 ≠ 0#64 → ¬ AskLane b mem sponge K at_ stop := fun h lane =>
  h.elim (fun h => h lane.number) (fun h => h lane.kind)

#assert_std_axioms checked_host_run

end PanZk.Zkvm.SbpfHost

#assert_std_axioms
  PanZk.Zkvm.SbpfHost.asks_walk
  PanZk.Zkvm.SbpfHost.hostBook_run_sound
  PanZk.Zkvm.SbpfHost.beforeMemory_hasWord
  PanZk.Zkvm.SbpfHost.cleanRun_of_proves
  PanZk.Zkvm.SbpfHost.tooth_conflicting_initial_byte
  PanZk.Zkvm.SbpfHost.hosted_run_proves
  PanZk.Zkvm.SbpfHost.hostBook_trace_sound
  PanZk.Zkvm.SbpfHost.hostBook_layouts
  PanZk.Zkvm.SbpfHost.tooth_forged_answer
  PanZk.Zkvm.SbpfHost.tooth_other_invocation

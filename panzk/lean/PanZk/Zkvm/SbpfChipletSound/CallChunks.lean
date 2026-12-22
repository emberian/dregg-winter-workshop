-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChipletSound.CallMem
import PanZk.Zkvm.SbpfChipletSound.CallChunk
import PanZk.Zkvm.SbpfChipletSound.Sys

/-!
# `PanZk.Zkvm.SbpfChipletSound.CallChunks`: the chunks of a record, one after another

`chunks_loop`: a run that does not trap, from the first chunk of a record on, held every chunk that was read
against memory and wrote the others (`runChunks`), and goes on at `sbpf_rec_end`.
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfSyscalls
open PanZk.Zkvm.SbpfCallRegions
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SbpfChiplets (tick)
open PanZk.Zkvm.SbpfWordSem

set_option autoImplicit false

/-! ## Chunks -/

/-- One chunk of a record on the memory `m`: held, or written. -/
def runChunk (cfg : Cfg) (ro m : Bytes) (c : Role × Chunk) : Option Bytes :=
  match c.1 with
  | .read => if holds cfg m ro c.2 then some m else none
  | .write => writeSlice cfg m c.2.1 c.2.2

def runChunks (cfg : Cfg) (ro : Bytes) : Bytes → List (Role × Chunk) → Option Bytes
  | m, [] => some m
  | m, c :: cs => (runChunk cfg ro m c).bind fun m' => runChunks cfg ro m' cs

/-- What was read first and written after is what `recordSys` asks. -/
theorem runChunks_split {cfg : Cfg} {ro m m' : Bytes} (ws : List Chunk) : ∀ (rs : List Chunk),
    runChunks cfg ro m (rs.map (Role.read, ·) ++ ws.map (Role.write, ·)) = some m' →
    rs.all (holds cfg m ro) = true ∧ writeAll cfg m ws = some m'
  | [], h => by
    refine ⟨rfl, ?_⟩
    simp only [List.map_nil, List.nil_append] at h
    induction ws generalizing m with
    | nil => exact h
    | cons w ws ih =>
      simp only [List.map_cons, runChunks, runChunk] at h
      unfold writeAll
      cases hw : writeSlice cfg m w.1 w.2 with
      | none => rw [hw] at h; cases h
      | some m1 => rw [hw] at h; exact ih h
  | r :: rs, h => by
    simp only [List.map_cons, List.cons_append, runChunks, runChunk] at h
    by_cases hr : holds cfg m ro r = true
    · rw [ite_eq_left hr] at h
      obtain ⟨h1, h2⟩ := runChunks_split ws rs h
      exact ⟨by rw [List.all_cons, hr, h1]; rfl, h2⟩
    · rw [ite_eq_right hr] at h; cases h

/-- A chunk's second word: not zero, with the role in its top bit and the length in the low 62. -/
theorem tag_facts (r : Role) {n : Nat} (hn : n < 2 ^ 62) :
    let t := BitVec.ofNat 64 (n + r.code * 2 ^ 62)
    t ≠ 0#64 ∧ t.getLsbD 63 = decide (r = .write) ∧ t &&& 0x3FFFFFFFFFFFFFFF#64 = BitVec.ofNat 64 n := by
  have ht : (BitVec.ofNat 64 (n + r.code * 2 ^ 62)).toNat = n + r.code * 2 ^ 62 := by
    have := r.code_lt
    rw [BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have e := congrArg BitVec.toNat h
    rw [ht] at e
    have := r.code_lt
    simp only [BitVec.toNat_ofNat] at e
    omega
  · rw [← BitVec.testBit_toNat, ht, Nat.testBit_eq_decide_div_mod_eq]
    apply decide_eq_decide.2
    cases r
    · exact ⟨fun h => by simp only [Role.code] at h; omega, fun h => by cases h⟩
    · exact ⟨fun _ => rfl, fun _ => by simp only [Role.code]; omega⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, ht, show (0x3FFFFFFFFFFFFFFF#64 : Word).toNat = 2 ^ 62 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_ofNat]
    omega

abbrev recChunkSrc : SemSrc := SemM.regionC rRecChunk "sbpf_rec_chunk" 1 sysCarry recChunkProg

variable {b : SemBook} {mem : Heap} {sponge : SpongeRel} {K : Nat} {cfg : Cfg} {m₀ : Bytes} {ro : Bytes} {recBase fin : Word}

theorem readBytes_congr {m m' : Bytes} {a a' : Word} {n : Nat}
    (h : ∀ k < n, m (a + BitVec.ofNat 64 k) = m' (a' + BitVec.ofNat 64 k)) : readBytes m a n = readBytes m' a' n := by
  simp only [readBytes]
  exact List.map_congr_left fun k hk => h k (List.mem_range.1 hk)

/-- **One chunk.** -/
theorem chunk_step (hbc : IsRegion b recChunkSrc) (hbb : IsRegion b recBytesSrc) (hf : Fits cfg) (hfin : IsEnd cfg fin)
    {save units at_ op cp ret : Word} {m : Bytes} (hro : RoAt mem cfg ro cp) {c : Role × Chunk} (hs : c.2.2.length < 2 ^ 62)
    (hc : CellsAt mem at_ (chunkCells c))
    (h : RunsTo b mem sponge K (BitVec.ofNat 64 rRecChunk) save units
      [at_, 0#64, 0#64, 0#64, 0#64, op, cp, 0#64, recBase, fin] ret)
    (hr : RamAt mem cfg m₀ recBase op m) :
    ∃ m' op' : _, runChunk cfg ro m c = some m' ∧ RamAt mem cfg m₀ recBase op' m' ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 rRecChunk) save units
        [at_ + BitVec.ofNat 64 (chunkCells c).length, 0#64, 0#64, 0#64, 0#64, op', cp, 0#64, recBase, fin] ret := by
  obtain ⟨role, va, bs⟩ := c
  dsimp only at hs
  obtain ⟨hhead, hbody⟩ := hc.cons
  obtain ⟨t0, t63, tlen⟩ := tag_facts role hs
  have hl := (chunk_lane hbc h).1
  rw [hhead] at hl
  dsimp only at hl tlen t63
  obtain ⟨_, hlen, hplace, hrun⟩ := hl t0
  rw [tlen] at hlen hplace hrun
  rw [t63] at hplace hrun
  have hn0 : bs.length ≠ 0 := fun h0 => hlen (by rw [h0])
  have hl1 : (BitVec.ofNat 64 bs.length - 1#64).toNat = bs.length - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat]; omega
  have m0 : (bitN (isRam va) 0 ^^^ bitN (decide (role = Role.write)) 1).getLsbD 0 = isRam va := by
    cases isRam va <;> cases (decide (role = Role.write)) <;> decide
  have m1 : (bitN (isRam va) 0 ^^^ bitN (decide (role = Role.write)) 1).getLsbD 1 = decide (role = Role.write) := by
    cases isRam va <;> cases (decide (role = Role.write)) <;> decide
  obtain ⟨m', op', hd, hr', hrun'⟩ := bytes_loop hbb hf hfin (by
    rw [m0, m1]
    intro hw
    cases hram : isRam va
    · have := (hplace hram).1; rw [hw] at this; exact absurd this (by decide)
    · rfl) _ (Nat.le_refl _) hrun hr
  rw [m0, m1, hl1, show bs.length - 1 + 1 = bs.length by omega] at hd
  have hrd := pack_read (n := (bs.length + 15) / 16) hbody (by show bs.length ≤ _; omega) hs
  have hnext : at_ + 1#64 + ((0#64 + (BitVec.ofNat 64 bs.length - 1#64)) >>> 4 + 1#64) =
      at_ + BitVec.ofNat 64 (chunkCells (role, va, bs)).length := by
    rw [BitVec.zero_add, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [chunkCells, List.length_cons, packCells_length]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ushiftRight, hl1, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [hnext] at hrun'
  refine ⟨m', op', ?_, hr', hrun'⟩
  unfold ChunkDone at hd
  unfold placeAt at hd
  cases hram : isRam va
  · rw [hram] at hd
    obtain ⟨hw, hpl⟩ := hplace hram
    simp only [Bool.false_eq_true, ↓reduceIte] at hd
    obtain ⟨e, hd⟩ := hd
    subst e
    have hrole : role = .read := by
      cases role
      · rfl
      · exact absurd hw (by decide)
    subst hrole
    have hs := (place_ro hro (n := bs.length) (by rw [hl1]; omega) hram hpl m').1
    rw [hro.vaddr] at hd
    rw [readBytes_congr hd, hrd] at hs
    simp only [runChunk, holds, hs, beq_self_eq_true, ↓reduceIte]
  · rw [hram] at hd
    simp only [↓reduceIte] at hd
    obtain ⟨hmap, hd⟩ := hd
    have hcw := canWrite_of hf hmap
    cases role
    · simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte] at hd
      obtain ⟨e, hd⟩ := hd
      subst e
      simp only [runChunk, holds, readSlice_ram hcw]
      rw [readBytes_congr hd, hrd]
      simp only [beq_self_eq_true, ↓reduceIte]
    · simp only [decide_true, ↓reduceIte] at hd
      simp only [runChunk]
      rw [writeSlice_ram rfl hcw, hd, ← writeBytes_readBytes, hrd]

/-- **The chunks of a record**, to its last cell. -/
theorem chunks_loop (hbc : IsRegion b recChunkSrc) (hbb : IsRegion b recBytesSrc) (hf : Fits cfg) (hfin : IsEnd cfg fin)
    {save units cp r0 ret : Word} (hro : RoAt mem cfg ro cp) :
    ∀ (cs : List (Role × Chunk)) {at_ op : Word} {m : Bytes}, (∀ c ∈ cs, c.2.2.length < 2 ^ 62) →
    CellsAt mem at_ (cs.flatMap chunkCells ++ [(r0, 0#64)]) →
    RunsTo b mem sponge K (BitVec.ofNat 64 rRecChunk) save units
      [at_, 0#64, 0#64, 0#64, 0#64, op, cp, 0#64, recBase, fin] ret →
    RamAt mem cfg m₀ recBase op m →
    ∃ m' op' : _, runChunks cfg ro m cs = some m' ∧ RamAt mem cfg m₀ recBase op' m' ∧
      RunsTo b mem sponge K (BitVec.ofNat 64 rRecEnd) save units
        [at_ + BitVec.ofNat 64 ((cs.flatMap chunkCells).length + 1), 0#64, 0#64, 0#64, 0#64, op', cp, r0, 0#64, 0#64] ret
  | [], at_, op, m, _, hc, h, hr => by
    have hhead := hc.cons.1
    have hl := (chunk_lane hbc h).2
    rw [hhead] at hl
    exact ⟨m, op, rfl, hr, hl rfl⟩
  | c :: cs, at_, op, m, hs, hc, h, hr => by
    rw [List.flatMap_cons, List.append_assoc] at hc
    obtain ⟨h1, h2⟩ := hc.append
    obtain ⟨m1, op1, e1, hr1, hrun1⟩ := chunk_step hbc hbb hf hfin hro (hs c List.mem_cons_self) h1 h hr
    obtain ⟨m2, op2, e2, hr2, hrun2⟩ := chunks_loop hbc hbb hf hfin hro cs (fun d hd => hs d (List.mem_cons_of_mem _ hd)) h2 hrun1 hr1
    refine ⟨m2, op2, by rw [runChunks, e1]; exact e2, hr2, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hrun2
    rw [List.flatMap_cons, List.length_append, Nat.add_assoc]
    exact hrun2

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.runChunks_split
  PanZk.Zkvm.SbpfChipletSound.chunks_loop

import PanZk.Solana.FoldJoin
import Dsig.Compiler.SlabBlock
import PanZk.Zkvm.CycleBlocks

/-!
# `PanZk.Solana.FoldJoinBlocks` — the Join program with its 68 SHA-256 compressions as one block

`FoldJoin.joinRows` writes the rows of `Sha256Slab.compressRows` 68 times, at the words
`shaBase + 936 i`. Each copy already reads its inputs and writes its outputs at words of its own
region (`Sha256ArxChain.instRows` links them to the caller's words by equality rows), so the
copies are instances of one template once their regions are slots of one power-of-two stride.

`joinBlocked` moves region `i` to the 1024-word slot at `slotBase + 1024 i` (`Circuit.rename`
by `place`) and replaces the 68 copies by one `UniformRowBlock` of count 68 (`formBlock`), which
checks that every instance row of the block is a row of the circuit.

* `joinBlocked_sound`: a satisfying witness of the result, read through `place`, satisfies the
  Join program (`joinBlocked_rows`: every row of `joinRows`, which is what the theorems of
  `FoldJoinRows` take).
* `joinBlocked_complete`: a satisfying witness of the Join program, read through `unplace`,
  satisfies the result. So the blocked program accepts exactly the public words the Join program
  accepts (`joinBlocked_accepts`).

The block is a word region over the lanes of the slots (`Dsig.Compiler.SlabCall.ofUniform` at
`k = 10`), the form a registered program carries.
-/

namespace PanZk.Solana.FoldJoin

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open PanZk.Solana.Fold (Word dec JAct)

set_option autoImplicit false

/-- The Join program's rows as a slab circuit. Its public words are the program's ports in
order: the left state, the right state, the joined state. -/
def joinSlab : Circuit :=
  ⟨{ numWords := joinWords, pubIoWords := List.range (3 * PanZk.Solana.Fold.stateWords), andRows := joinRows }, []⟩

/-- The first slot: the first multiple of 1024 from `shaBase`. -/
def slotBase : Nat := (shaBase + 1023) / 1024 * 1024

/-- Where a word goes: word `j` of compression region `i` to word `j` of slot `i`. -/
def place (j : Nat) : Nat :=
  if shaBase ≤ j then slotBase + (j - shaBase) / 936 * 1024 + (j - shaBase) % 936 else j

def blockedWords : Nat := slotBase + 1024 * 68

/-- The compression at slot 0 as the template of 68 instances at stride 1024. -/
def shaBlock : UniformRowBlock :=
  templateOf (PanZk.Passkey.Sha256Slab.compressRows slotBase) slotBase 936 1024 68

/-- The Join program with its compressions as one block, if the block's instances are its rows. -/
def joinBlocked : Option Circuit := formBlock shaBlock (joinSlab.rename place blockedWords)

/-- Where a word of the blocked layout came from: word `j` of slot `i` from word `j` of
compression region `i`. -/
def unplace (k : Nat) : Nat :=
  if slotBase ≤ k then shaBase + (k - slotBase) / 1024 * 936 + (k - slotBase) % 1024 else k

theorem shaBase_le_slotBase : shaBase ≤ slotBase := by
  unfold slotBase
  omega

theorem unplace_place (j : Nat) : unplace (place j) = j := by
  have hb := shaBase_le_slotBase
  unfold unplace place
  by_cases hj : shaBase ≤ j
  · simp only [hj, ↓reduceIte]
    split <;> omega
  · simp only [hj, ↓reduceIte]
    split <;> omega

/-- **The blocked program enforces the Join program.** A satisfying witness of the blocked
circuit, read through `place`, satisfies the Join program on the same public words. Who
discharges `h`: the emitter, which writes the circuit `joinBlocked` returns. -/
theorem joinBlocked_sound {c : Circuit} (h : joinBlocked = some c) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c.Sat pubIo w) : joinSlab.Sat pubIo fun i => w (place i) :=
  rename_sound place blockedWords joinSlab rfl pubIo w ((formBlock_sat shaBlock _ c h pubIo w).1 hs)

/-- Every row of `joinRows` holds on a satisfying witness of the blocked circuit read through
`place`. -/
theorem joinBlocked_rows {c : Circuit} (h : joinBlocked = some c) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : c.Sat pubIo w) : ∀ r ∈ joinRows, r.Sat fun i => w (place i) :=
  fun r hr => (joinBlocked_sound h pubIo w hs).1.2.2.1 r (List.mem_append_right _ hr)

/-- **The blocked program has a witness whenever the Join program does.** A satisfying witness
of the Join program, read through `unplace`, satisfies the blocked circuit on the same public
words: the slot words that are no word of a compression region are free. -/
theorem joinBlocked_complete {c : Circuit} (h : joinBlocked = some c) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (hs : joinSlab.Sat pubIo w) : c.Sat pubIo fun k => w (unplace k) :=
  (formBlock_sat shaBlock _ c h pubIo _).2
    (rename_complete place blockedWords joinSlab rfl pubIo w _
      (fun i _ => congrArg w (unplace_place i)) hs)

/-- The blocked program and the Join program accept the same public words. -/
theorem joinBlocked_accepts {c : Circuit} (h : joinBlocked = some c) (pubIo : List (BitVec 64)) :
    (∃ w, c.Sat pubIo w) ↔ ∃ w, joinSlab.Sat pubIo w :=
  ⟨fun ⟨w, hs⟩ => ⟨_, joinBlocked_sound h pubIo w hs⟩,
    fun ⟨w, hs⟩ => ⟨_, joinBlocked_complete h pubIo w hs⟩⟩

/-! ## The registered blocked program performs `Fold.JAct` -/

theorem ports_lt_shaBase : 3 * PanZk.Solana.Fold.stateWords ≤ shaBase :=
  Nat.le_trans (Nat.le_add_right (3 * PanZk.Solana.Fold.stateWords) 3995)
    (Nat.le_add_right _ PanZk.Solana.BankSlab.bankWords)

theorem place_of_lt {i : Nat} (h : i < shaBase) : place i = i := by
  simp [place, Nat.not_le.2 h]

/-- The blocked circuit's facts its registration needs: no multiply rows, lookups or calls, and
its public words are the Join program's ports in order. -/
theorem joinBlocked_shape {c : Circuit} (h : joinBlocked = some c) :
    c.base.mulRows = [] ∧ c.base.shoutReads = [] ∧ c.calls = [] ∧
      (∀ b ∈ c.base.blocks, b.templateShoutReads = []) ∧
      c.base.pubIoWords = List.range (3 * PanZk.Solana.Fold.stateWords) := by
  unfold joinBlocked formBlock at h
  split at h
  · cases h
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro b hb
      simp only [Circuit.rename, List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      rfl
    · simp only [Circuit.rename, joinSlab]
      exact (List.map_congr_left fun i hi =>
        place_of_lt (Nat.lt_of_lt_of_le (List.mem_range.1 hi) ports_lt_shaBase)).trans (List.map_id _)
  · cases h

/-- Public words `0, …, 3 n - 1` read as a Join's ports: two states in, none published, one
state out. -/
theorem slbcPorts_range (n : Nat) :
    PanZk.Zkvm.CycleWork.slbcPorts { (default : SlabCircuit) with pubIoWords := List.range (3 * n) } (2 * n) n =
      ⟨List.range (2 * n), (List.range n).map (· + 2 * n), [], []⟩ := by
  simp only [PanZk.Zkvm.CycleWork.slbcPorts, List.length_range, List.take_range]
  congr 1
  · rw [Nat.min_eq_left (by omega)]
  · apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.getElem_drop, List.getElem_range, List.getElem_map]
    omega
  · rw [show 3 * n - 2 * n - n = 0 by omega, List.take_zero]

theorem range_ports :
    PanZk.Zkvm.CycleWork.slbcPorts { (default : SlabCircuit) with
      pubIoWords := List.range (3 * PanZk.Solana.Fold.stateWords) } (2 * PanZk.Solana.Fold.stateWords)
        PanZk.Solana.Fold.stateWords = joinPorts :=
  slbcPorts_range _

/-- **The blocked Join program, registered, performs `Fold.JAct`.** If a Join key registers the
blocked circuit as `Program::join_from_lean_slbc` reads it (its flat rows, one program block per
uniform block, ports `slbcPorts` from its public words), every application of the registered
relation (`CycleWork.join_sound_blocks` gives one) to a left state `l` of `stateWords` words and a
right state `r`, ending at `t`, concatenates two runs, closes a bank or chains two chains, as
`joinCircuit_jact` states for the program written out. Who discharges `h` and `hPs`: the emitter
and the loader, which register the blocks of the circuit `joinBlocked` returns. -/
theorem joinBlocked_jact {c : Circuit} (h : joinBlocked = some c) (Ps : List PanZk.Zkvm.CycleWork.PBlock)
    (hPs : ∀ b ∈ c.base.blocks, ∃ P ∈ Ps, ∃ k s0, PanZk.Zkvm.CycleWork.pblockOf k s0 b = some P)
    (hf : List Word → List Word) {l r x t : List Word}
    (hrel : PanZk.Zkvm.CycleLanes.Hashed.Relation hf
      (PanZk.Zkvm.CycleWork.withBlocks (PanZk.Zkvm.CycleWork.flatOf c.base) Ps)
      (PanZk.Zkvm.CycleWork.slbcPorts c.base (2 * PanZk.Solana.Fold.stateWords) PanZk.Solana.Fold.stateWords)
      [] (l ++ r) x t)
    (hl : l.length = PanZk.Solana.Fold.stateWords) :
    JAct (dec l) (dec r) (dec t) := by
  obtain ⟨hmul, hrd, hcalls, hblk, hpub⟩ := joinBlocked_shape h
  have hports : PanZk.Zkvm.CycleWork.slbcPorts c.base (2 * PanZk.Solana.Fold.stateWords)
      PanZk.Solana.Fold.stateWords = joinPorts := by
    rw [← range_ports]; simp only [PanZk.Zkvm.CycleWork.slbcPorts, hpub]
  rw [hports] at hrel
  obtain ⟨w, ⟨hsat, _, _⟩, hin, hpubw, hout⟩ := hrel
  have hrows := PanZk.Zkvm.CycleWork.slab_program_rows c.base Ps hPs w hsat
  have hc : c.Sat (c.base.pubIoWords.map w) w := by
    refine ⟨⟨by simp, fun k hk hkw => by simp, hrows, by simp [hmul], fun rd hrd' => ?_⟩, by simp [hcalls]⟩
    simp only [SlabCircuit.allShoutReads, List.mem_append, List.mem_flatMap, hrd] at hrd'
    rcases hrd' with ⟨b, hb, hr⟩ | hr
    · rw [Dsig.Compiler.SlabCall.unrollReads_nil b (hblk b hb)] at hr; cases hr
    · cases hr
  have hj := joinBlocked_rows h _ w hc
  have hfix : ∀ i, i < 3 * PanZk.Solana.Fold.stateWords → w (place i) = w i := fun i hi =>
    congrArg w (place_of_lt (Nat.lt_of_lt_of_le hi ports_lt_shaBase))
  refine joinCircuit_jact (x := x) ⟨fun i => w (place i), ⟨fun q hq => ?_, by simp [joinCircuit]⟩, by simp [joinPorts],
    ?_, ?_, ?_⟩ hl
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hq
    exact (PanZk.Zkvm.WordCompile.slabRowToWord_sat_iff r0 _).2 (hj r0 hr0)
  · rw [← hin]
    exact List.map_congr_left fun i hi => hfix i (by simp [joinPorts] at hi; omega)
  · simpa [joinPorts] using hpubw
  · rw [← hout]
    exact List.map_congr_left fun i hi => hfix i (by simp [joinPorts] at hi; omega)

end PanZk.Solana.FoldJoin

#assert_std_axioms PanZk.Solana.FoldJoin.joinBlocked_sound PanZk.Solana.FoldJoin.joinBlocked_complete
  PanZk.Solana.FoldJoin.joinBlocked_jact

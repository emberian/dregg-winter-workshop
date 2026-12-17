import PanZk.Keccak.KeccakChunkBank

/-!
# The banked form of a flat circuit

A flat circuit (`WPRG` v1) spends 300 chi rows and 325 words on every one-block
`Keccak-p[1600, 12]` call. The Solana `SLIR` verifier pays for each of those rows. The banked form
of the same circuit keeps every other row and replaces the chi rows of all calls with one
`KeccakChunkBank` (`stdChunks` templates over power-of-two sub-banks, slot stride `336`), which
the verifier evaluates as uniform row blocks.

`bankCircuit L counts F` is built from the flat circuit `F` alone:

* the trace is renamed by `L.pos`: word `m < 325` of call `k` (at flat word `callBase L.gaps k`)
  moves to word `m` of bank slot `k`, and every other word moves down past the calls before it;
* the flat rows that are a chi row of a call (`L.isCallChi`) are dropped and every other row,
  the absorb rows included, is kept with its words renamed;
* the bank blocks sit after the body, at `L.bodyWords`.

`bankCircuit_sat` says that a trace `w` satisfying the banked circuit for a statement makes
`fun i => w (L.pos i)` satisfy the flat circuit for the same statement, for every flat circuit
without blocks or reads, every gap list and every split of at least as many slots as calls. So the
banked circuit proves exactly what its flat circuit proves: each flat soundness theorem applies to
the renamed trace. Nothing here depends on which rows the layout finds; `layoutOf` only decides how
many chi rows are dropped, which the emitters print.

A gap list cannot describe overlapping calls: call `k + 1` starts `gaps[k + 1]` words after call
`k` ends (`callBase`), which is what makes `locate (callBase gs k + m) = some (k, m)`
(`locate_callBase`) a theorem for every list. -/

namespace PanZk.Keccak.BankedForm

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabKeccak
open PanZk.Keccak.KeccakChunkBank
  (BankSlotOk bankBlocks bankBlocks_sat stdChunks stdChunks_cover stdChunks_capWords bankCapWords
   permRow pow2SplitAux pow2SplitAux_sum)

set_option autoImplicit false

/-! ## 1. Call layout -/

/-- The call holding word `i` and the word's offset in it, for calls laid out by the gap list
`gs`: call `0` starts at word `gs[0]`, call `k + 1` starts `gs[k + 1]` words after call `k`'s
325 words. -/
def locate : List Nat → Nat → Option (Nat × Nat)
  | [], _ => none
  | g :: gs, i =>
    if i < g then none
    else if i < g + 325 then some (0, i - g)
    else (locate gs (i - g - 325)).map fun p => (p.1 + 1, p.2)

/-- First word of call `k` under the gap list `gs`. -/
def callBase : List Nat → Nat → Nat
  | [], _ => 0
  | g :: _, 0 => g
  | g :: gs, k + 1 => g + 325 + callBase gs k

theorem locate_callBase : ∀ (gs : List Nat) (k m : Nat), k < gs.length → m < 325 →
    locate gs (callBase gs k + m) = some (k, m)
  | [], _, _, h, _ => absurd h (by simp)
  | g :: gs, 0, m, _, hm => by
    show locate (g :: gs) (g + m) = some (0, m)
    have h1 : ¬ g + m < g := by omega
    have h2 : g + m < g + 325 := by omega
    simp only [locate, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
  | g :: gs, k + 1, m, hk, hm => by
    have ih := locate_callBase gs k m (by simp at hk; omega) hm
    show locate (g :: gs) (g + 325 + callBase gs k + m) = some (k + 1, m)
    have h1 : ¬ g + 325 + callBase gs k + m < g := by omega
    have h2 : ¬ g + 325 + callBase gs k + m < g + 325 := by omega
    have e : g + 325 + callBase gs k + m - g - 325 = callBase gs k + m := by omega
    simp only [locate, h1, h2, ↓reduceIte, e, ih, Option.map_some]

theorem locate_some : ∀ (gs : List Nat) (i k j : Nat), locate gs i = some (k, j) →
    k < gs.length ∧ j < 325
  | [], _, _, _, h => by simp [locate] at h
  | g :: gs, i, k, j, h => by
    simp only [locate] at h
    by_cases h1 : i < g
    · simp only [h1, ↓reduceIte] at h; exact absurd h (by simp)
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : i < g + 325
      · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp; omega
      · simp only [h2, ↓reduceIte] at h
        match hl : locate gs (i - g - 325), h with
        | some (k', j'), h =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have := locate_some gs _ k' j' hl
          simp; omega

/-- Where a word outside every call moves: down by `325` for each call before it. -/
def squeeze : List Nat → Nat → Nat
  | [], i => i
  | g :: gs, i => if i < g + 325 then i else g + squeeze gs (i - g - 325)

/-- A banked layout: the calls of the flat trace (as gaps), the bank's slot stride and the first
bank word (the number of flat words outside calls). -/
structure BankLayout where
  gaps : List Nat
  stride : Nat
  bodyWords : Nat
  deriving Repr

/-- The banked word of flat word `i`. -/
def BankLayout.pos (L : BankLayout) (i : Nat) : Nat :=
  match locate L.gaps i with
  | some (k, j) => L.bodyWords + k * L.stride + j
  | none => squeeze L.gaps i

theorem BankLayout.pos_call (L : BankLayout) (k m : Nat) (hk : k < L.gaps.length) (hm : m < 325) :
    L.pos (callBase L.gaps k + m) = L.bodyWords + k * L.stride + m := by
  unfold BankLayout.pos
  rw [locate_callBase L.gaps k m hk hm]

/-- Row `r` is chi row `n` of a call: its output word (the first term of `c`) lies in call `k` at
offset `25 + n`, and the row is `permRow` of that call's base. -/
def BankLayout.isCallChi (L : BankLayout) (r : SlabAndRow) : Bool :=
  match r.c.terms.head? with
  | none => false
  | some t =>
    match locate L.gaps t.1 with
    | none => false
    | some (k, j) => decide (j - 25 < 300) && decide (r = permRow (callBase L.gaps k) (j - 25))

theorem BankLayout.isCallChi_spec (L : BankLayout) (r : SlabAndRow) (h : L.isCallChi r = true) :
    ∃ k, k < L.gaps.length ∧ ∃ n, n < 300 ∧ r = permRow (callBase L.gaps k) n := by
  unfold BankLayout.isCallChi at h
  split at h
  · exact absurd h (by simp)
  · rename_i t _
    split at h
    · exact absurd h (by simp)
    · rename_i k j hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨k, (locate_some L.gaps t.1 k j hl).1, j - 25, h.1, h.2⟩

/-! ## 2. Renaming words -/

def renameLin (π : Nat → Nat) (lin : SlabLin) : SlabLin :=
  ⟨lin.constWord, lin.terms.map fun t => (π t.1, t.2)⟩

theorem renameLin_eval (π : Nat → Nat) (lin : SlabLin) (w : Nat → BitVec 64) :
    (renameLin π lin).eval w = lin.eval (fun i => w (π i)) := by
  unfold renameLin SlabLin.eval
  simp only [List.foldl_map]

def renameAnd (π : Nat → Nat) (r : SlabAndRow) : SlabAndRow :=
  ⟨renameLin π r.a, renameLin π r.b, renameLin π r.c⟩

theorem renameAnd_sat (π : Nat → Nat) (r : SlabAndRow) (w : Nat → BitVec 64) :
    (renameAnd π r).Sat w ↔ r.Sat (fun i => w (π i)) := by
  simp only [renameAnd, SlabAndRow.Sat, renameLin_eval]

def renameMul (π : Nat → Nat) (r : SlabMul64Row) : SlabMul64Row :=
  ⟨renameLin π r.lhs, renameLin π r.rhs, renameLin π r.lo, renameLin π r.hi⟩

theorem renameMul_sat (π : Nat → Nat) (r : SlabMul64Row) (w : Nat → BitVec 64) :
    (renameMul π r).Sat w ↔ r.Sat (fun i => w (π i)) := by
  simp only [renameMul, SlabMul64Row.Sat, renameLin_eval]

/-! ## 3. The banked circuit -/

/-- The banked form of the flat circuit `F` under layout `L`, with sub-banks `counts`. -/
def bankCircuit (L : BankLayout) (counts : List Nat) (F : SlabCircuit) : SlabCircuit where
  numWords := L.bodyWords + counts.sum * L.stride
  pubIoWords := F.pubIoWords.map L.pos
  andRows := (F.andRows.filter fun r => !L.isCallChi r).map (renameAnd L.pos)
  mulRows := F.mulRows.map (renameMul L.pos)
  blocks := bankBlocks L.bodyWords L.stride stdChunks counts

/-- A filled bank slot `k` gives every chi row of flat call `k` under the renamed trace. -/
theorem permRow_sat_of_slot (L : BankLayout) (k : Nat) (hk : k < L.gaps.length) (n : Nat)
    (hn : n < 300) (w : Nat → BitVec 64)
    (hslot : BankSlotOk w bankCapWords (L.bodyWords + k * L.stride)) :
    (permRow (callBase L.gaps k) n).Sat (fun i => w (L.pos i)) := by
  have hround := (turboShake12OneBlock_sat_iff (L.bodyWords + k * L.stride) w).1 hslot.1
    (n / 25) (by omega) (n % 25) (Nat.mod_lt _ (by decide))
  unfold permRow
  rw [chiRow_sat_iff]
  have e1 : callBase L.gaps k + 25 * (n / 25) + 25 + n % 25 =
      callBase L.gaps k + (25 * (n / 25 + 1) + n % 25) := by omega
  rw [e1, L.pos_call k _ hk (by omega)]
  have e2 : L.bodyWords + k * L.stride + (25 * (n / 25 + 1) + n % 25) =
      L.bodyWords + k * L.stride + 25 * (n / 25 + 1) + n % 25 := by omega
  rw [e2, hround]
  apply keccakRoundBV_congr
  intro j hj
  have e3 : callBase L.gaps k + 25 * (n / 25) + j = callBase L.gaps k + (25 * (n / 25) + j) := by
    omega
  rw [e3, L.pos_call k _ hk (by omega)]
  congr 1
  omega

/-- **The banked circuit proves what its flat circuit proves.** For any flat circuit `F` without
blocks or reads, any layout `L` and any sub-bank split `counts` with at least as many slots as
calls: a trace `w` satisfying `bankCircuit L counts F` for `pubIo` gives the trace
`fun i => w (L.pos i)` satisfying `F` for the same `pubIo`. The verifier discharges `h` by
accepting a proof under the banked key; `hblocks` and `hreads` are facts about `F` that each
banked circuit below proves by `rfl`; `hcounts` holds for `bankedOf`'s split by
`pow2SplitAux_sum`. -/
theorem bankCircuit_sat (L : BankLayout) (counts : List Nat) (F : SlabCircuit)
    (hblocks : F.blocks = []) (hreads : F.shoutReads = [])
    (hcounts : L.gaps.length ≤ counts.sum)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (h : (bankCircuit L counts F).Sat pubIo w) :
    F.Sat pubIo (fun i => w (L.pos i)) := by
  rw [sat_iff_blocks] at h ⊢
  obtain ⟨hio, hblk, hand, hmul, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hio]
    simp [bankCircuit, List.map_map, Function.comp_def]
  · rw [hblocks]; simp
  · intro r hr
    by_cases hc : L.isCallChi r = true
    · obtain ⟨k, hk, n, hn, rfl⟩ := L.isCallChi_spec r hc
      have hslot := bankBlocks_sat L.stride stdChunks stdChunks_cover w counts L.bodyWords hblk
        k (by omega)
      rw [stdChunks_capWords] at hslot
      exact permRow_sat_of_slot L k hk n hn w hslot
    · have hmem : renameAnd L.pos r ∈ (bankCircuit L counts F).andRows :=
        List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, by simpa using hc⟩, rfl⟩
      exact (renameAnd_sat L.pos r w).1 (hand _ hmem)
  · intro r hr
    exact (renameMul_sat L.pos r w).1 (hmul _ (List.mem_map.2 ⟨r, hr, rfl⟩))
  · rw [hreads]; simp

/-! ## 4. The layout of a flat circuit -/

/-- Base words of `F`'s one-block calls, in row order: each `b` whose first chi row `permRow b 0`
is a row of `F`. -/
def callBases (F : SlabCircuit) : List Nat :=
  F.andRows.filterMap fun r =>
    match r.c.terms.head? with
    | some t => if 25 ≤ t.1 ∧ r = permRow (t.1 - 25) 0 then some (t.1 - 25) else none
    | none => none

/-- Gap list of ascending call bases, starting after word `e`; a base inside the previous call is
skipped. -/
def gapsOf : Nat → List Nat → List Nat
  | _, [] => []
  | e, b :: bs => if e ≤ b then (b - e) :: gapsOf (b + 325) bs else gapsOf e bs

/-- The banked layout of `F` at slot stride `stride`. -/
def layoutOf (F : SlabCircuit) (stride : Nat) : BankLayout :=
  let gs := gapsOf 0 (callBases F)
  { gaps := gs, stride, bodyWords := F.numWords - 325 * gs.length }

/-- Sub-banks of `n` slots: the binary digits of `n`, so no slot is padding. -/
def bankCounts (n : Nat) : List Nat := pow2SplitAux n n

theorem bankCounts_sum (n : Nat) : (bankCounts n).sum = n :=
  pow2SplitAux_sum n n Nat.lt_two_pow_self

/-- Slot stride of the emitted banked circuits: `336 = 16 * 21`, odd part `21 ≤ 94` as the `SLIR`
lowering requires. -/
def bankStride : Nat := 336

/-- The banked form of `F` as the emitters write it. -/
def bankedOf (F : SlabCircuit) : SlabCircuit :=
  bankCircuit (layoutOf F bankStride) (bankCounts (layoutOf F bankStride).gaps.length) F

/-- `bankCircuit_sat` for `bankedOf F`. -/
theorem bankedOf_sat (F : SlabCircuit) (hblocks : F.blocks = []) (hreads : F.shoutReads = [])
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (h : (bankedOf F).Sat pubIo w) :
    F.Sat pubIo (fun i => w ((layoutOf F bankStride).pos i)) :=
  bankCircuit_sat _ _ F hblocks hreads (Nat.le_of_eq (bankCounts_sum _).symm) pubIo w h

/-! ## 5. Bank map bytes

The prover builds the flat trace and moves it into the banked one. `bankMapBytes L n` tells it
how: `"BMAP"`, version `1`, the flat word count `n`, `L.bodyWords`, `L.stride`, the call count and
each call's first flat word (`u32` LE each). Flat word `i` of call `k` at offset `m` goes to
`bodyWords + k * stride + m`; any other flat word goes down by `325` per call before it
(`BankLayout.pos`). -/

def bankMapBytes (L : BankLayout) (flatWords : Nat) : ByteArray :=
  let buf := ByteArray.mk #[0x42, 0x4D, 0x41, 0x50]
  let buf := pushU32LE buf 1
  let buf := pushU32LE buf flatWords
  let buf := pushU32LE buf L.bodyWords
  let buf := pushU32LE buf L.stride
  let buf := pushU32LE buf L.gaps.length
  (List.range L.gaps.length).foldl (fun b k => pushU32LE b (callBase L.gaps k)) buf

/-- Write the banked form of `F` as `SLBC` v2 to `slbcPath` and its bank map to `mapPath`, and
print how many chi rows it dropped. Refuses a circuit with blocks or reads, and a banked form that
kept any chi row (`300` per call dropped). -/
def emitBanked (name : String) (F : SlabCircuit) (slbcPath mapPath : String) : IO Unit := do
  unless F.blocks.isEmpty && F.shoutReads.isEmpty do
    throw (IO.userError s!"{name}: the banked form needs a flat circuit without blocks or reads")
  let L := layoutOf F bankStride
  let B := bankedOf F
  let calls := L.gaps.length
  let dropped := F.andRows.length - B.andRows.length
  unless dropped = 300 * calls do
    throw (IO.userError s!"{name}: {calls} calls but {dropped} chi rows dropped")
  let bytes := encodeSlabCircuitSlbc B
  IO.FS.writeBinFile slbcPath bytes
  IO.FS.writeBinFile mapPath (bankMapBytes L F.numWords)
  IO.println s!"{name} banked slbc v2: calls={calls} flatWords={F.numWords} words={B.numWords} flatRows={F.andRows.length} rows={B.andRows.length} blocks={B.blocks.length} bytes={bytes.size}"

end PanZk.Keccak.BankedForm

#assert_std_axioms
  PanZk.Keccak.BankedForm.locate_callBase
  PanZk.Keccak.BankedForm.locate_some
  PanZk.Keccak.BankedForm.BankLayout.isCallChi_spec
  PanZk.Keccak.BankedForm.renameAnd_sat
  PanZk.Keccak.BankedForm.renameMul_sat
  PanZk.Keccak.BankedForm.permRow_sat_of_slot
  PanZk.Keccak.BankedForm.bankCircuit_sat
  PanZk.Keccak.BankedForm.bankCounts_sum
  PanZk.Keccak.BankedForm.bankedOf_sat

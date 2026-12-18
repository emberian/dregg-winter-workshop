import PanZk.Zkvm.CycleWork
import Dsig.Sheetpan.BlocksSound
import Dsig.Compiler.SlabGadgets
import Dsig.Compiler.SlabProgramBlocks

/-! # A cycle program with uniform blocks registers the same relation

A cycle program may hold uniform blocks: `count` instances of one row
template, instance `i` on the `2 ^ k` words of slot `slot + i` of its
application's lane. `work.rs` registers the program's other rows, its ports
and its digest through `Dsig.Sheetpan.Work.template`, as for a program
without blocks, and the blocks through `Dsig.Sheetpan.Blocks.template` over
the same work segment (`Program::new`, `Program::from_lean_slbc`).

`step_sound_blocks`, `comb_sound_blocks` and `join_sound_blocks`: a table
satisfying both templates satisfies the conclusion of `CycleWork.step_sound`,
`CycleWork.comb_sound` and `CycleWork.join_sound` for the circuit `withBlocks c bs`: the rows of `c` and
every row of every instance of every block. So a registered program with
blocks is, to `CycleLanes` and `CycleSound`, the ordinary `WordCircuit` with
its instances written out, and nothing downstream distinguishes the two.

`pblockOf k s0 b` is the block of a slab circuit (`UniformRowBlock`, what
`SLBC` carries and `Program::from_lean_slbc` reads) over slots of `2 ^ k`
words from slot `s0`. `pblockOf_sat`: its instance rows hold exactly when the
slab circuit's block does. `pblockOf_block`: the block the key registers for
it is `Dsig.Compiler.SlabCall.ofUniform k s0 b`, the one whose parameter
words `work.rs`'s test pins. `slab_program_rows`: the program read from a
slab circuit with blocks enforces every row the slab circuit constrains.
-/
namespace PanZk.Zkvm.CycleWork

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Work Dsig.Sheetpan.WorkSound
open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleLanes PanZk.Zkvm.CycleCounter
open PanZk.Zkvm.WordCompile (WordCircuit WordLin WordAndRow ShiftOp slabShiftToWord slabShiftToWord_eval
  slabRowToWord slabRowToWord_sat_iff)
open Dsig.Compiler.SlabCircuit (SlabShiftOp SlabLin SlabAndRow SlabCircuit UniformRowBlock BlockRef ShoutTableDecl)

set_option autoImplicit false

/-! ## Blocks of a program -/

/-- `count` instances of `rows`: instance `i` reads the `2 ^ k` words of slot
    `slot + i` of its application's lane, a term `(j, op)` its word `j`. -/
structure PBlock where
  slot : Nat
  k : Nat
  count : Nat
  rows : List WordAndRow

/-- The block as `work.rs` registers it. -/
def PBlock.block (b : PBlock) : Blocks.Block := ⟨b.slot, b.k, b.count, b.rows.map row⟩

/-- The rows of every instance, on the words of one application. -/
def PBlock.unroll (b : PBlock) : List WordAndRow :=
  (List.range b.count).flatMap fun i => b.rows.map (WordAndRow.rename fun j => (b.slot + i) * 2 ^ b.k + j)

/-- `Program::block_params`: the blocks under the layout of the work segment. -/
def blocksReg (bs : List PBlock) (y : Layout) : Blocks.Reg := ⟨y.copies, y.wordVars, y.laneVars, bs.map PBlock.block⟩

/-- The circuit a program with blocks stands for: the rows of `c` and every
    instance row of every block. -/
def withBlocks (c : WordCircuit) (bs : List PBlock) : WordCircuit := withRows c (bs.flatMap PBlock.unroll)

/-- **Every instance row of every block holds on every lane** of a table the
    blocks template accepts. Who discharges `hk`: `Program::new`, which
    refuses a block wider than an application; `hB`: `StructuredWordCo`,
    for the word regions of `Blocks.template` at `blocksReg bs y`. -/
theorem blocks_lanes (bs : List PBlock) (y : Layout) (seg : Nat → Seg) (hk : ∀ b ∈ bs, b.k ≤ y.wordVars)
    (hB : (Blocks.template.piece (blocksReg bs y).params).WordsHold ops seg) :
    ∀ l < y.copies, ∀ q ∈ bs.flatMap PBlock.unroll, q.Sat fun i => word (lane y.wordVars (seg 0) l i) := by
  intro l hl q hq
  obtain ⟨b, hb, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨i, hi, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
  have hk' : ∀ B ∈ (blocksReg bs y).blocks, B.k ≤ (blocksReg bs y).wordVars := by
    intro B hB'
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hB'
    exact hk b0 hb0
  have h := BlocksSound.rows_hold (blocksReg bs y) hk' ops seg hB b.block (List.mem_map.2 ⟨b, hb, rfl⟩) l hl i
    (List.mem_range.1 hi) (row x) (List.mem_map.2 ⟨x, hx, rfl⟩)
  have h2 := rowSat_row _ x h
  rw [WordAndRow.sat_rename]
  have e : ((fun i => word (lane y.wordVars (seg 0) l i)) ∘ fun j => (b.slot + i) * 2 ^ b.k + j) =
      fun j => word (seg 0 (l * 2 ^ (blocksReg bs y).wordVars + (b.block.slot + i) * 2 ^ b.block.k + j)) := by
    funext j
    simp only [Function.comp_apply, lane, blocksReg, PBlock.block, Nat.add_assoc]
  rw [e]
  exact h2

/-! ## The keys -/

/-- **A Step key of a program with blocks.** For every circuit `c`, ports,
    hash ports and blocks `bs`, and every table that satisfies `Work.template`
    at `reg c p hs false y` and `Blocks.template` at `blocksReg bs y`:
    `Lanes.Step` holds for `withBlocks c bs` between the frame in the child's
    pins and the frame in the statement, as `CycleWork.step_sound` states it
    for a program without blocks. Hypotheses: those of `step_sound`, with the
    same dischargers; `hkb` and `hB` as in `blocks_lanes`. -/
theorem step_sound_blocks (perm : List UInt64 → List UInt64) (c : WordCircuit) (p : Ports)
    (hs : List HashPort) (bs : List PBlock) (y : Layout) (seg : Nat → Seg) (x : Nat → UInt64)
    (hmul : c.mulRows = []) (hk : 0 < y.copies) (hs0 : 0 < p.stateOut.length)
    (hlen : p.stateIn.length = p.stateOut.length)
    (hports : ∀ q ∈ hs, q.output.length ≤ 17) (hkb : ∀ b ∈ bs, b.k ≤ y.wordVars)
    (hW : (template.piece (reg c p hs false y).params).WordsHold ops seg)
    (hL : (template.piece (reg c p hs false y).params).Linked seg)
    (hP : (template.piece (reg c p hs false y).params).Permuted perm seg)
    (hX : (template.piece (reg c p hs false y).params).Published seg x)
    (hB : (Blocks.template.piece (blocksReg bs y).params).WordsHold ops seg) :
    Lanes.Step (portHash perm) ⟨withBlocks c bs, p, hs, y.copies⟩ (stepDigest perm)
      (pinFrame (seg 2) y.pinWord y.pos p.stateOut.length p.pub.length y.pad)
      (statementFrame x y.pos p.stateOut.length p.pub.length y.pad) ∧
    ∀ j < y.pad, x (y.pos + p.stateOut.length + p.pub.length + j) = 0 :=
  step_sound_with perm c p hs y seg x _ (blocks_lanes bs y seg hkb hB) hmul hk hs0 hlen hports hW hL hP hX

/-- **A Join key of a program with blocks.** As `CycleWork.join_sound`, for
    `withBlocks c bs`: the registered relation holds from the two children's
    pinned states to the statement, and the statement's digest is the Join
    digest. Hypotheses: those of `join_sound`, with the same dischargers;
    `hkb` and `hB` as in `blocks_lanes`. -/
theorem join_sound_blocks (perm : List UInt64 → List UInt64) (c : WordCircuit) (p : Ports)
    (hs : List HashPort) (bs : List PBlock) (y : Layout) (seg : Nat → Seg) (x : Nat → UInt64)
    (hmul : c.mulRows = []) (hk1 : y.copies = 1) (hs0 : 0 < p.stateOut.length)
    (hlen : p.stateIn.length = 2 * p.stateOut.length)
    (hports : ∀ q ∈ hs, q.output.length ≤ 17) (hkb : ∀ b ∈ bs, b.k ≤ y.wordVars)
    (hW : (template.piece (reg c p hs true y).params).WordsHold ops seg)
    (hL : (template.piece (reg c p hs true y).params).Linked seg)
    (hP : (template.piece (reg c p hs true y).params).Permuted perm seg)
    (hX : (template.piece (reg c p hs true y).params).Published seg x)
    (hB : (Blocks.template.piece (blocksReg bs y).params).WordsHold ops seg) :
    let s := p.stateOut.length
    let own := p.pub.length
    let gL := pinFrame (seg 2) y.pinWord y.pos s own y.pad
    let gR := pinFrame (seg 3) y.pinWord y.pos s own y.pad
    let f := statementFrame x y.pos s own y.pad
    Hashed.Relation (portHash perm) (withBlocks c bs) p hs (gL.state ++ gR.state) f.pub f.state ∧
    joinDigest perm gL.digest gR.digest f.pub f.state = f.digest ∧
    ∀ j < y.pad, x (y.pos + s + own + j) = 0 :=
  join_sound_with perm c p hs y seg x _ (blocks_lanes bs y seg hkb hB 0 (by omega)) hmul hk1 hs0 hlen hports
    hW hL hP hX

/-- **A Join key of a program with blocks, over `k + 1` children.** As
    `CycleWork.comb_sound`, for `withBlocks c bs`: the children's pinned
    frames are joined into the statement's frame by the left comb of the
    registered relation and the Join digest. Hypotheses: those of
    `comb_sound`, with the same dischargers; `hkb` and `hB` as in
    `blocks_lanes`. -/
theorem comb_sound_blocks (perm : List UInt64 → List UInt64) (c : WordCircuit) (p : Ports)
    (hs : List HashPort) (bs : List PBlock) (y : Layout) (seg : Nat → Seg) (x : Nat → UInt64)
    (hmul : c.mulRows = []) (hk : 0 < y.copies) (hs0 : 0 < p.stateOut.length)
    (hlen : p.stateIn.length = 2 * p.stateOut.length)
    (hports : ∀ q ∈ hs, q.output.length ≤ 17) (hkb : ∀ b ∈ bs, b.k ≤ y.wordVars)
    (hW : (template.piece (reg c p hs true y).params).WordsHold ops seg)
    (hL : (template.piece (reg c p hs true y).params).Linked seg)
    (hP : (template.piece (reg c p hs true y).params).Permuted perm seg)
    (hX : (template.piece (reg c p hs true y).params).Published seg x)
    (hB : (Blocks.template.piece (blocksReg bs y).params).WordsHold ops seg) :
    Comb (fun l r x t => Hashed.Relation (portHash perm) (withBlocks c bs) p hs (l ++ r) x t)
      (joinDigest perm)
      ((List.range (y.copies + 1)).map fun ch =>
        pinFrame (seg (2 + ch)) y.pinWord y.pos p.stateOut.length p.pub.length y.pad)
      (statementFrame x y.pos p.stateOut.length p.pub.length y.pad) ∧
    ∀ j < y.pad, x (y.pos + p.stateOut.length + p.pub.length + j) = 0 :=
  comb_sound_with perm c p hs y seg x _ (blocks_lanes bs y seg hkb hB) hmul hk hs0 hlen hports hW hL hP hX

/-! ## The blocks of a slab circuit -/

/-- A template term as a term over the instance's slot of `2 ^ k` words. -/
def slotTermW (k s0 : Nat) (refs : List BlockRef) (t : Nat × SlabShiftOp) : Option (Nat × ShiftOp) :=
  (refs[t.1]?.bind (Dsig.Compiler.SlabCall.slotWord k s0)).map fun j => (j, slabShiftToWord t.2)

def slotTermsW (k s0 : Nat) (refs : List BlockRef) : List (Nat × SlabShiftOp) → Option (List (Nat × ShiftOp))
  | [] => some []
  | t :: ts =>
    match slotTermW k s0 refs t, slotTermsW k s0 refs ts with
    | some u, some rest => some (u :: rest)
    | _, _ => none

def slotLinW (k s0 : Nat) (refs : List BlockRef) (l : SlabLin) : Option WordLin :=
  (slotTermsW k s0 refs l.terms).map fun ts => ⟨l.constWord, ts⟩

def slotRowW (k s0 : Nat) (refs : List BlockRef) (r : SlabAndRow) : Option WordAndRow :=
  match slotLinW k s0 refs r.a, slotLinW k s0 refs r.b, slotLinW k s0 refs r.c with
  | some a, some b, some c => some ⟨a, b, c⟩
  | _, _, _ => none

def slotRowsW (k s0 : Nat) (refs : List BlockRef) : List SlabAndRow → Option (List WordAndRow)
  | [] => some []
  | r :: rs =>
    match slotRowW k s0 refs r, slotRowsW k s0 refs rs with
    | some q, some qs => some (q :: qs)
    | _, _ => none

/-- A uniform block of a slab circuit over slots of `2 ^ k` words from slot
    `s0`, as a block of a cycle program. A block with lookup reads, an index
    code or a word that is not a word of the instance's slot has none. -/
def pblockOf (k s0 : Nat) (b : UniformRowBlock) : Option PBlock :=
  if b.templateShoutReads.isEmpty then
    (slotRowsW k s0 b.refs b.templateAndRows).map fun rows => ⟨s0, k, b.count, rows⟩
  else none

theorem slotTermW_eval (b : UniformRowBlock) (k s0 i : Nat) (w : Nat → BitVec 64) {t : Nat × SlabShiftOp}
    {u : Nat × ShiftOp} (h : slotTermW k s0 b.refs t = some u) :
    u.2.eval (w ((s0 + i) * 2 ^ k + u.1)) = t.2.eval (b.view i w t.1) := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨ref, href, hw⟩ := Option.bind_eq_some_iff.1 hj
  cases ref with
  | index => cases hw
  | affine off stride =>
    simp only [Dsig.Compiler.SlabCall.slotWord] at hw
    split at hw
    · rename_i hc
      cases hw
      obtain ⟨rfl, hle⟩ := hc
      simp only [UniformRowBlock.view, href, BlockRef.value, slabShiftToWord_eval]
      congr 2
      rw [Nat.add_mul]
      omega
    · cases hw

theorem slotTermsW_eval (b : UniformRowBlock) (k s0 i : Nat) (w : Nat → BitVec 64) :
    ∀ (ts : List (Nat × SlabShiftOp)) (us : List (Nat × ShiftOp)) (acc : BitVec 64),
      slotTermsW k s0 b.refs ts = some us →
      us.foldl (fun a u => a ^^^ u.2.eval (w ((s0 + i) * 2 ^ k + u.1))) acc =
        ts.foldl (fun a t => a ^^^ t.2.eval (b.view i w t.1)) acc
  | [], us, acc, h => by cases h; rfl
  | t :: ts, us, acc, h => by
    unfold slotTermsW at h
    split at h
    · rename_i u rest hu hrest
      cases h
      simp only [List.foldl_cons]
      rw [slotTermW_eval b k s0 i w hu]
      exact slotTermsW_eval b k s0 i w ts rest _ hrest
    · cases h

theorem slotLinW_eval (b : UniformRowBlock) (k s0 i : Nat) (w : Nat → BitVec 64) {l : SlabLin} {m : WordLin}
    (h : slotLinW k s0 b.refs l = some m) :
    m.eval (w ∘ fun j => (s0 + i) * 2 ^ k + j) = l.eval (b.view i w) := by
  obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [WordLin.eval, SlabLin.eval, Function.comp_apply]
  exact slotTermsW_eval b k s0 i w l.terms ts _ hts

theorem slotRowW_sat (b : UniformRowBlock) (k s0 i : Nat) (w : Nat → BitVec 64) {r : SlabAndRow} {q : WordAndRow}
    (h : slotRowW k s0 b.refs r = some q) :
    (q.rename fun j => (s0 + i) * 2 ^ k + j).Sat w ↔ r.Sat (b.view i w) := by
  unfold slotRowW at h
  split at h
  · rename_i A B C hA hB hC
    cases h
    rw [WordAndRow.sat_rename]
    simp only [WordAndRow.Sat, SlabAndRow.Sat, slotLinW_eval b k s0 i w hA, slotLinW_eval b k s0 i w hB,
      slotLinW_eval b k s0 i w hC]
  · cases h

theorem slotRowsW_mem (k s0 : Nat) (refs : List BlockRef) :
    ∀ (rs : List SlabAndRow) (qs : List WordAndRow), slotRowsW k s0 refs rs = some qs →
      (∀ r ∈ rs, ∃ q ∈ qs, slotRowW k s0 refs r = some q) ∧
      ∀ q ∈ qs, ∃ r ∈ rs, slotRowW k s0 refs r = some q
  | [], qs, h => by cases h; simp
  | r :: rs, qs, h => by
    unfold slotRowsW at h
    split at h
    · rename_i q qs' hq hqs
      cases h
      obtain ⟨ih1, ih2⟩ := slotRowsW_mem k s0 refs rs qs' hqs
      refine ⟨fun r' hr' => ?_, fun q' hq' => ?_⟩
      · rcases List.mem_cons.1 hr' with rfl | hr'
        · exact ⟨q, List.mem_cons_self .., hq⟩
        · obtain ⟨z, hz, hz'⟩ := ih1 r' hr'
          exact ⟨z, List.mem_cons_of_mem _ hz, hz'⟩
      · rcases List.mem_cons.1 hq' with rfl | hq'
        · exact ⟨r, List.mem_cons_self .., hq⟩
        · obtain ⟨z, hz, hz'⟩ := ih2 q' hq'
          exact ⟨z, List.mem_cons_of_mem _ hz, hz'⟩
    · cases h

/-- **A program block's instance rows hold exactly when the slab circuit's
    block does.** Who discharges `h`: the loader, which registers the block
    `pblockOf` returns. -/
theorem pblockOf_sat {k s0 : Nat} {b : UniformRowBlock} {P : PBlock} (h : pblockOf k s0 b = some P)
    (tables : List ShoutTableDecl) (w : Nat → BitVec 64) :
    (∀ q ∈ P.unroll, q.Sat w) ↔ b.Sat tables w := by
  unfold pblockOf at h
  split at h
  · rename_i hrd
    obtain ⟨rows, hrows, rfl⟩ := Option.map_eq_some_iff.1 h
    have hrd' : b.templateShoutReads = [] := List.isEmpty_iff.1 hrd
    obtain ⟨m1, m2⟩ := slotRowsW_mem k s0 b.refs _ rows hrows
    constructor
    · intro hq i hi
      refine ⟨fun r hr => ?_, by simp [hrd']⟩
      obtain ⟨q, hqm, hrq⟩ := m1 r hr
      exact (slotRowW_sat b k s0 i w hrq).1
        (hq _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨q, hqm, rfl⟩⟩))
    · intro hb q hq
      obtain ⟨i, hi, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
      obtain ⟨r, hr, hrq⟩ := m2 q0 hq0
      exact (slotRowW_sat b k s0 i w hrq).2 ((hb i (List.mem_range.1 hi)).1 r hr)
  · cases h

/-! ## The registered block is `ofUniform`'s -/

theorem pack_slab (op : SlabShiftOp) :
    (slabShiftToWord op).pack.toNat = Dsig.Compiler.SlabCall.packOp op := by
  have key : ∀ (t s : BitVec 32), t.toNat < 256 → s.toNat < 256 →
      (t ||| (s <<< 8)).toNat = t.toNat + s.toNat * 256 := by
    intro t s ht hs
    have hsh : (s <<< 8).toNat = s.toNat <<< 8 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_or, hsh, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) (by omega),
      Nat.shiftLeft_eq]
    omega
  have key' : ∀ (t : UInt32) (s : UInt8), t.toNat < 256 →
      (t ||| (s.toUInt32 <<< 8)).toNat = t.toNat + s.toNat * 256 := by
    intro t s ht
    have := key t.toBitVec s.toUInt32.toBitVec ht (by simpa using s.toNat_lt)
    simpa using this
  cases op with
  | id => rfl
  | sll s => simpa [slabShiftToWord, ShiftOp.pack, Dsig.Compiler.SlabCall.packOp, SlabShiftOp.pack, Nat.mul_comm] using key' 1 s (by decide)
  | srl s => simpa [slabShiftToWord, ShiftOp.pack, Dsig.Compiler.SlabCall.packOp, SlabShiftOp.pack, Nat.mul_comm] using key' 2 s (by decide)
  | sar s => simpa [slabShiftToWord, ShiftOp.pack, Dsig.Compiler.SlabCall.packOp, SlabShiftOp.pack, Nat.mul_comm] using key' 3 s (by decide)
  | rotr32 s => simpa [slabShiftToWord, ShiftOp.pack, Dsig.Compiler.SlabCall.packOp, SlabShiftOp.pack, Nat.mul_comm] using key' 4 s (by decide)
  | rotr64 s => simpa [slabShiftToWord, ShiftOp.pack, Dsig.Compiler.SlabCall.packOp, SlabShiftOp.pack, Nat.mul_comm] using key' 5 s (by decide)
  | sll32 s => simpa [slabShiftToWord, ShiftOp.pack, Dsig.Compiler.SlabCall.packOp, SlabShiftOp.pack, Nat.mul_comm] using key' 6 s (by decide)
  | srl32 s => simpa [slabShiftToWord, ShiftOp.pack, Dsig.Compiler.SlabCall.packOp, SlabShiftOp.pack, Nat.mul_comm] using key' 7 s (by decide)
  | rsm r a m =>
    simp only [slabShiftToWord, ShiftOp.pack, Dsig.Compiler.SlabCall.packOp]
    have := SlabShiftOp.pack_rsm_lt r a m
    simp only [UInt32.toNat_ofNat']; omega

theorem slotTermsW_form (k s0 : Nat) (refs : List BlockRef) : ∀ ts : List (Nat × SlabShiftOp),
    (slotTermsW k s0 refs ts).map (List.map fun t => (t.1, t.2.pack.toNat)) =
      Dsig.Compiler.SlabCall.slotTerms k s0 refs ts
  | [] => rfl
  | t :: ts => by
    have ih := slotTermsW_form k s0 refs ts
    unfold slotTermsW Dsig.Compiler.SlabCall.slotTerms
    rw [← ih]
    simp only [slotTermW]
    cases refs[t.1]?.bind (Dsig.Compiler.SlabCall.slotWord k s0) <;> cases slotTermsW k s0 refs ts <;>
      simp [pack_slab]

theorem slotLinW_form (k s0 : Nat) (refs : List BlockRef) (l : SlabLin) :
    (slotLinW k s0 refs l).map form = Dsig.Compiler.SlabCall.slotForm k s0 refs l := by
  unfold slotLinW Dsig.Compiler.SlabCall.slotForm
  rw [← slotTermsW_form]
  cases slotTermsW k s0 refs l.terms <;> simp [form]

theorem slotRowW_row (k s0 : Nat) (refs : List BlockRef) (r : SlabAndRow) :
    (slotRowW k s0 refs r).map row = Dsig.Compiler.SlabCall.slotRow k s0 refs r := by
  unfold slotRowW Dsig.Compiler.SlabCall.slotRow
  rw [← slotLinW_form, ← slotLinW_form, ← slotLinW_form]
  cases slotLinW k s0 refs r.a <;> cases slotLinW k s0 refs r.b <;> cases slotLinW k s0 refs r.c <;>
    simp [row]

theorem slotRowsW_rows (k s0 : Nat) (refs : List BlockRef) : ∀ rs : List SlabAndRow,
    (slotRowsW k s0 refs rs).map (List.map row) = Dsig.Compiler.SlabCall.slotRows k s0 refs rs
  | [] => rfl
  | r :: rs => by
    have ih := slotRowsW_rows k s0 refs rs
    unfold slotRowsW Dsig.Compiler.SlabCall.slotRows
    rw [← ih, ← slotRowW_row]
    cases slotRowW k s0 refs r <;> cases slotRowsW k s0 refs rs <;> simp

/-- **The block a key registers for a slab circuit's block is
    `SlabCall.ofUniform`'s**: the one whose parameter words the `#guard` of
    `Dsig.Compiler.SlabProgramBlocks` computes and `work.rs`'s test
    `program_blocks` compares with `Program::block_params`. -/
theorem pblockOf_block (k s0 : Nat) (b : UniformRowBlock) :
    (pblockOf k s0 b).map PBlock.block = Dsig.Compiler.SlabCall.ofUniform k s0 b := by
  unfold pblockOf Dsig.Compiler.SlabCall.ofUniform
  split
  · rw [← slotRowsW_rows]
    cases slotRowsW k s0 b.refs b.templateAndRows <;> simp [PBlock.block]
  · rfl

/-! ## The program read from a slab circuit -/

/-- The flat rows of a slab circuit as a word circuit (`Program::from_lean_slbc`
    takes the ports from the public words, so the header's port fields are
    unused). -/
def flatOf (c : SlabCircuit) : WordCircuit :=
  { numWords := c.numWords, inputWords := 0, outputOffset := 0, outputWords := 0,
    andRows := c.andRows.map slabRowToWord, mulRows := [] }

/-- `Program::from_lean_slbc` (`sin = sout`) and `Program::join_from_lean_slbc`
    (`sin = 2 sout`): the public words of the circuit are the state-in words,
    the published words, then the state-out words. -/
def slbcPorts (c : SlabCircuit) (sin sout : Nat) : Ports :=
  ⟨c.pubIoWords.take sin, c.pubIoWords.drop (c.pubIoWords.length - sout),
    (c.pubIoWords.drop sin).take (c.pubIoWords.length - sin - sout), []⟩

/-- **The program read from a slab circuit with blocks enforces every row
    the slab circuit constrains.** `Ps` holds a program block for each
    uniform block of `c`. Who discharges `hPs`: the loader, which registers
    one block per uniform block of the circuit it read. -/
theorem slab_program_rows (c : SlabCircuit) (Ps : List PBlock)
    (hPs : ∀ b ∈ c.blocks, ∃ P ∈ Ps, ∃ k s0, pblockOf k s0 b = some P) (w : Nat → BitVec 64)
    (hw : (withBlocks (flatOf c) Ps).Sat w) : ∀ r ∈ c.allAndRows, r.Sat w := by
  intro r hr
  simp only [SlabCircuit.allAndRows, List.mem_append, List.mem_flatMap] at hr
  rcases hr with ⟨b, hb, hr⟩ | hr
  · obtain ⟨P, hP, k, s0, hPb⟩ := hPs b hb
    have hsat : b.Sat [] w := (pblockOf_sat hPb [] w).1 fun q hq =>
      hw.1 q (List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨P, hP, hq⟩)))
    exact ((Dsig.Compiler.SlabGadgets.UniformRowBlock.sat_iff_unrolled b w []).1 hsat).1 r hr
  · exact (slabRowToWord_sat_iff r w).1
      (hw.1 _ (List.mem_append.2 (.inl (List.mem_map.2 ⟨r, hr, rfl⟩))))

end PanZk.Zkvm.CycleWork

#assert_std_axioms PanZk.Zkvm.CycleWork.blocks_lanes PanZk.Zkvm.CycleWork.step_sound_blocks
  PanZk.Zkvm.CycleWork.join_sound_blocks PanZk.Zkvm.CycleWork.comb_sound_blocks
  PanZk.Zkvm.CycleWork.pblockOf_sat
  PanZk.Zkvm.CycleWork.pblockOf_block PanZk.Zkvm.CycleWork.slab_program_rows

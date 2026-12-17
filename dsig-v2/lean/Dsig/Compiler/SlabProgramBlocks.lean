import Dsig.Compiler.SlabPiece
import Dsig.Sheetpan.BlocksSound

/-!
# `Dsig.Compiler.SlabProgramBlocks`: the uniform blocks of a slab circuit as blocks of a cycle program

A `UniformRowBlock` of a slab circuit whose every word code is `.affine off (2 ^ k)` with
`s0 * 2 ^ k ≤ off` reads, in instance `r`, word `off - s0 * 2 ^ k` of slot `s0 + r` of `2 ^ k`
words. `ofUniform k s0 b` is that block as a `Dsig.Sheetpan.Blocks.Block`: the template rows with
each code replaced by its word in the slot and each shift by its `ShiftOp::pack` code. A block
with lookup reads, an index code or a word shared by every instance (stride `0`) has no such
form: a shared word is not the same word of every application's lane.

`ofUniform_sat`: on a table satisfying `Blocks.template` at a registration holding the block,
every application's lane satisfies the slab circuit's block. So the blocks a registered cycle
program carries are the uniform blocks of the slab circuit it was emitted from, in every
application. `dsig-sheetpan/src/transition/prefix/work.rs` accepts exactly the blocks of this
form whose slot words lie inside the slot and whose slots lie inside one application.
-/

namespace Dsig.Compiler.SlabCall

open Dsig.Compiler.SlabCircuit Dsig.Sheetpan

set_option autoImplicit false

/-- The word of slot `s0` a block word names, if it is a word of the instance's slot of
    `2 ^ k` words. -/
def slotWord (k s0 : Nat) : BlockRef → Option Nat
  | .affine off stride => if stride = 2 ^ k ∧ s0 * 2 ^ k ≤ off then some (off - s0 * 2 ^ k) else none
  | .index => none

def slotTerms (k s0 : Nat) (refs : List BlockRef) : List (Nat × SlabShiftOp) → Option (List (Nat × Nat))
  | [] => some []
  | t :: ts =>
    match refs[t.1]?.bind (slotWord k s0), slotTerms k s0 refs ts with
    | some j, some rest => some ((j, packOp t.2) :: rest)
    | _, _ => none

def slotForm (k s0 : Nat) (refs : List BlockRef) (l : SlabLin) : Option Work.Form :=
  (slotTerms k s0 refs l.terms).map fun ts => ⟨l.constWord.toNat, ts⟩

def slotRow (k s0 : Nat) (refs : List BlockRef) (row : SlabAndRow) : Option Work.Row :=
  match slotForm k s0 refs row.a, slotForm k s0 refs row.b, slotForm k s0 refs row.c with
  | some a, some b, some c => some ⟨a, b, c⟩
  | _, _, _ => none

def slotRows (k s0 : Nat) (refs : List BlockRef) : List SlabAndRow → Option (List Work.Row)
  | [] => some []
  | row :: rows =>
    match slotRow k s0 refs row, slotRows k s0 refs rows with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- A uniform block over slots of `2 ^ k` words from slot `s0`, as a block of a cycle program. -/
def ofUniform (k s0 : Nat) (b : UniformRowBlock) : Option Blocks.Block :=
  if b.templateShoutReads.isEmpty then
    (slotRows k s0 b.refs b.templateAndRows).map fun rows => ⟨s0, k, b.count, rows⟩
  else none

theorem slotWord_refTerm {k s0 j : Nat} {ref : BlockRef} (h : slotWord k s0 ref = some j)
    (op : SlabShiftOp) : refTerm k s0 op ref = some { word := j, op := packOp op } := by
  cases ref with
  | index => cases h
  | affine off stride =>
    simp only [slotWord] at h
    split at h
    · rename_i hc
      cases h
      simp [refTerm, hc]
    · cases h

theorem slotTerms_eval (b : UniformRowBlock) (k s0 r : Nat) (w : Seg) :
    ∀ (ts : List (Nat × SlabShiftOp)) (js : List (Nat × Nat)) (acc : UInt64),
      slotTerms k s0 b.refs ts = some js →
      (js.foldl (fun acc t => acc ^^^ slabOps t.2 (w ((s0 + r) * 2 ^ k + t.1))) acc).toBitVec =
        ts.foldl (fun acc t => acc ^^^ t.2.eval (b.view r (bits w) t.1)) acc.toBitVec
  | [], js, acc, h => by
    cases h
    rfl
  | t :: ts, js, acc, h => by
    unfold slotTerms at h
    split at h
    · rename_i j rest hj hrest
      cases h
      obtain ⟨ref, href, hw⟩ := Option.bind_eq_some_iff.1 hj
      have e := refTerm_eval (slotWord_refTerm hw t.2) b.idxBase r w
      simp only [LaneRef.resolve] at e
      simp only [List.foldl_cons]
      rw [slotTerms_eval b k s0 r w ts rest _ hrest, UInt64.toBitVec_xor, e]
      simp only [UniformRowBlock.view, href]
    · cases h

theorem slotForm_eval (b : UniformRowBlock) (k s0 r : Nat) (w : Seg) {l : SlabLin} {f : Work.Form}
    (h : slotForm k s0 b.refs l = some f) :
    (WorkSound.formEval slabOps (fun j => w ((s0 + r) * 2 ^ k + j)) f).toBitVec =
      l.eval (b.view r (bits w)) := by
  obtain ⟨ts, hts, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold WorkSound.formEval SlabLin.eval
  rw [slotTerms_eval b k s0 r w l.terms ts _ hts]
  simp

theorem slotRow_sat (b : UniformRowBlock) (k s0 r : Nat) (w : Seg) {row : SlabAndRow} {x : Work.Row}
    (h : slotRow k s0 b.refs row = some x) :
    WorkSound.RowSat slabOps (fun j => w ((s0 + r) * 2 ^ k + j)) x ↔ row.Sat (b.view r (bits w)) := by
  unfold slotRow at h
  split at h
  · rename_i A B C hA hB hC
    cases h
    unfold WorkSound.RowSat SlabAndRow.Sat
    rw [← UInt64.toBitVec_inj]
    simp [slotForm_eval b k s0 r w hA, slotForm_eval b k s0 r w hB, slotForm_eval b k s0 r w hC]
  · cases h

theorem slotRows_mem (k s0 : Nat) (refs : List BlockRef) :
    ∀ (rows : List SlabAndRow) (xs : List Work.Row), slotRows k s0 refs rows = some xs →
      ∀ row ∈ rows, ∃ x ∈ xs, slotRow k s0 refs row = some x
  | [], _, _, row, hrow => by simp at hrow
  | row :: rows, xs, h, y, hy => by
    unfold slotRows at h
    split at h
    · rename_i x xs' hx hxs
      cases h
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨x, List.mem_cons_self .., hx⟩
      · obtain ⟨z, hz, hz'⟩ := slotRows_mem k s0 refs rows xs' hxs y hy
        exact ⟨z, List.mem_cons_of_mem _ hz, hz'⟩
    · cases h

/-- **A registered program's blocks are the slab circuit's uniform blocks.** If `B` is the form
of the uniform block `b` over slots of `2 ^ k` words from slot `s0`, and a registration `r`
holds `B`, then on every table satisfying the word rows of `Blocks.template` at `r.params`, the
lane of every application `c < copies` satisfies `b`. Who discharges each hypothesis: `hB` and
`hmem`, the registration, which writes the block it accepted (`work.rs` accepts the blocks of
`ofUniform`'s form); `hk`, the same registration, which refuses a slot wider than an
application; `hW`, the key, whose word regions are the template's at `r.params`. -/
theorem ofUniform_sat {k s0 : Nat} {b : UniformRowBlock} {B : Blocks.Block}
    (hB : ofUniform k s0 b = some B) (r : Blocks.Reg) (hmem : B ∈ r.blocks)
    (hk : ∀ b ∈ r.blocks, b.k ≤ r.wordVars) (tables : List ShoutTableDecl) (seg : Nat → Seg)
    (hW : (Blocks.template.piece r.params).WordsHold slabOps seg) :
    ∀ c, c < r.copies → b.Sat tables (bits fun j => seg 0 (c * 2 ^ r.wordVars + j)) := by
  unfold ofUniform at hB
  split at hB
  · rename_i hrd
    obtain ⟨rows, hrows, rfl⟩ := Option.map_eq_some_iff.1 hB
    have hrd' : b.templateShoutReads = [] := List.isEmpty_iff.1 hrd
    intro c hc i hi
    refine ⟨fun row hrow => ?_, by simp [hrd']⟩
    obtain ⟨x, hx, hrx⟩ := slotRows_mem k s0 b.refs _ rows hrows row hrow
    have h := BlocksSound.rows_hold r hk slabOps seg hW _ hmem c hc i hi x hx
    have e : (fun j => seg 0 (c * 2 ^ r.wordVars + (s0 + i) * 2 ^ k + j)) =
        fun j => (fun j => seg 0 (c * 2 ^ r.wordVars + j)) ((s0 + i) * 2 ^ k + j) := by
      funext j; simp only [Nat.add_assoc]
    rw [e] at h
    exact (slotRow_sat b k s0 i _ hrx).1 h
  · cases hB

/-- Two template rows over slots of four words from slot 4, three instances: the block of
`work.rs`'s test `program_blocks`, whose `block_params` are these words for two applications of
64 words. -/
private def testBlock : UniformRowBlock :=
  { count := 3, idxBase := 0, refs := [.affine 16 4, .affine 17 4, .affine 18 4, .affine 19 4],
    templateAndRows := [⟨SlabLin.word 0, SlabLin.word 1, SlabLin.word 2⟩,
      ⟨SlabLin.zero, SlabLin.zero, ⟨85#64, [(0, .id), (1, .rotr64 8), (3, .id)]⟩⟩] }

#guard (ofUniform 2 4 testBlock).map (fun B => Blocks.Reg.params ⟨2, 6, 1, [B]⟩) = some
  [2, 6, 1, 1, 34, 5, 39, 1, 40, 1, 41, 1, 42, 1, 43, 1, 44, 1, 45, 3, 48, 0, 48, 0, 48, 0, 48, 0, 48, 3,
    51, 3, 54, 3, 4, 2, 3, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 3, 0, 2053, 0, 0, 0, 85]

#guard (ofUniform 2 4 { testBlock with refs := [.affine 16 4, .affine 17 0] }).isNone
#guard (ofUniform 2 5 testBlock).isNone

end Dsig.Compiler.SlabCall

#assert_std_axioms Dsig.Compiler.SlabCall.ofUniform_sat

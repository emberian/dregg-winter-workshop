/-
# `Dsig.Piop.BatchedOpening` — one committed table for many, and what its claims say

The HVZK prover commits several tables (each table's stacked committed columns, and the Libra
masks) as **one** polynomial `B`: the tables are blocks of `B`, packed largest first. A claim
`T_t~(z) = v` on table `t` is sent to the batched opening as the claim `B~(z ++ bits) = v`, where
`bits` is the Boolean index of `t`'s block. This file proves that the two claims are the same
statement about the same cells:

1. `mle_block`: for any table `B` and any Boolean suffix `bs`,
   `mle B (zs ++ bs.map bitVal) = mle (block B zs.length (bitIndex bs)) zs`. The same lemma covers
   a column inside a table's stack (the column bits), the zero padding of a stack to its WHIR size
   (zero bits), and a table inside the batch (the block bits).
2. `packFrom_aligned`: widths packed largest first from an aligned start land at offsets that
   are multiples of their own size, so a block is addressed by Boolean coordinates alone.
3. `batch_claim_sound`: if the extracted batch table satisfies every batched claim, then each
   table cut from it at its offset satisfies its original claim. This is the link between WHIR
   binding (one extracted polynomial per commitment, a hypothesis taken from the WHIR paper) and
   the per-column claims every descriptor soundness argument starts from.
4. `batch_claim_complete` / `block_pack`: the honest packing of tables `T_t` has exactly `T_t` as
   its blocks, so batching loses no claim and two tables never share a cell.

Tables are `Nat → R` read on `[0, 2^n)`, as in `Dsig.Piop.TwistMultilinear`.
-/
import Dsig.Piop.TwistMleAlgebra

namespace Dsig.Piop.Batch

set_option autoImplicit false

open Dsig.Piop.Twist CommRingOps LawfulCommRing

variable {R : Type} [LawfulCommRing R]

/-! ## 1. Boolean suffixes select blocks -/

theorem two_pow_succ_mul (n j : Nat) : 2 ^ (n + 1) * j = 2 * (2 ^ n * j) := by
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]

/-- Folding a table at index `j` is folding the table shifted to block `j`. -/
theorem foldAll_shift : ∀ (zs : List R) (v : Nat → R) (j : Nat),
    foldAll v zs j = foldAll (fun i => v (2 ^ zs.length * j + i)) zs 0
  | [], v, j => by simp [foldAll]
  | r :: rs, v, j => by
    simp only [foldAll, List.length_cons]
    rw [foldAll_shift rs (foldLow v r) j]
    congr 1
    funext i
    unfold foldLow
    rw [two_pow_succ_mul]
    have h0 : 2 * (2 ^ rs.length * j + i) = 2 * (2 ^ rs.length * j) + 2 * i := Nat.mul_add _ _ _
    rw [h0]
    simp only [Nat.add_assoc]

/-- Cells `[2^w j, 2^w (j + 1))` of `B`, as a table. -/
def block (B : Nat → R) (w j : Nat) : Nat → R := fun i => B (2 ^ w * j + i)

/-- **A claim on `B` at a point with a Boolean suffix is the claim on the block that suffix
names.** -/
theorem mle_block (B : Nat → R) (zs : List R) (bs : List Bool) :
    mle B (zs ++ bs.map bitVal) = mle (block B zs.length (bitIndex bs)) zs := by
  unfold mle
  rw [foldAll_append zs, foldAll_bits, Nat.mul_zero, Nat.add_zero, foldAll_shift]
  rfl

/-! ## 2. Bit strings of block indices -/

/-- The `n`-bit little-endian expansion of `j`. -/
def toBits : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, j => (j % 2 == 1) :: toBits n (j / 2)

theorem toBits_length : ∀ (n j : Nat), (toBits n j).length = n
  | 0, _ => rfl
  | n + 1, j => by simp [toBits, toBits_length n]

theorem bitIndex_toBits : ∀ (n j : Nat), j < 2 ^ n → bitIndex (toBits n j) = j
  | 0, j, h => by simp at h; simp [toBits, bitIndex, h]
  | n + 1, j, h => by
    have hj : j / 2 < 2 ^ n := by
      rw [Nat.pow_succ] at h
      omega
    simp only [toBits, bitIndex, bitIndex_toBits n (j / 2) hj]
    cases hm : j % 2 == 1 <;> simp at hm <;> simp <;> omega

/-! ## 3. Packing widths largest first -/

/-- Offsets of blocks of `2^w` cells for `w` in `ws`, packed contiguously from `o`. -/
def packFrom : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, o => o :: packFrom ws (o + 2 ^ w)

theorem packFrom_length : ∀ (ws : List Nat) (o : Nat), (packFrom ws o).length = ws.length
  | [], _ => rfl
  | _ :: ws, o => by simp [packFrom, packFrom_length ws]

theorem pow_dvd_pow_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ∣ 2 ^ b :=
  Nat.pow_dvd_pow 2 h

/-- **Largest first, every block is aligned to its own size.** If the widths do not increase and
the start is a multiple of the first block's size, the `k`-th offset is a multiple of
`2^(ws[k])`. -/
theorem packFrom_aligned : ∀ (ws : List Nat) (o : Nat),
    ws.Pairwise (· ≥ ·) → (∀ w ∈ ws.head?, 2 ^ w ∣ o) →
    ∀ k (hk : k < ws.length), 2 ^ ws[k] ∣ (packFrom ws o)[k]'(by rw [packFrom_length]; exact hk)
  | [], _, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | w :: ws, o, hdesc, ho, k, hk => by
    have how : 2 ^ w ∣ o := ho w rfl
    match k with
    | 0 => simpa [packFrom] using how
    | k + 1 =>
      simp only [packFrom, List.getElem_cons_succ]
      rw [List.pairwise_cons] at hdesc
      apply packFrom_aligned ws (o + 2 ^ w) hdesc.2
      intro w' hw'
      have hle : w' ≤ w := by
        have hmem : w' ∈ ws := List.mem_of_mem_head? hw'
        exact hdesc.1 w' hmem
      exact Nat.dvd_add (Nat.dvd_trans (pow_dvd_pow_of_le hle) how) (pow_dvd_pow_of_le hle)

/-- The `k`-th block starts where the previous ones end. -/
theorem packFrom_getElem : ∀ (ws : List Nat) (o k : Nat) (hk : k < ws.length),
    (packFrom ws o)[k]'(by rw [packFrom_length]; exact hk)
      = o + ((ws.take k).map (fun w => 2 ^ w)).sum
  | [], _, k, hk => absurd hk (Nat.not_lt_zero _)
  | w :: ws, o, 0, _ => by simp [packFrom]
  | w :: ws, o, k + 1, hk => by
    simp only [packFrom, List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
    rw [packFrom_getElem ws (o + 2 ^ w) k (by simp at hk; omega)]
    omega

/-! ## 4. The batched claims -/

/-- The block layout of a batch: block `t` holds `2^(width t)` cells from `offset t`, inside a
table of `2^vars` cells. `aligned` is what `packFrom_aligned` provides; `fits` keeps every block
inside the committed table. Soundness needs nothing more: overlapping blocks would still satisfy
`mle_batchPoint`. That blocks share no cell is the separate hypothesis `Disjoint` of the
completeness statements, without which the honest packing cannot hold independent tables
(`falsifier_overlapping_blocks`). -/
structure Layout where
  vars : Nat
  width : Nat → Nat
  offset : Nat → Nat
  aligned : ∀ t, 2 ^ width t ∣ offset t
  fits : ∀ t, width t ≤ vars ∧ offset t + 2 ^ width t ≤ 2 ^ vars

/-- The batched point of a claim at `zs` on block `t`: `zs`, then the `vars - width t` bits of
the block index. -/
def batchPoint (L : Layout) (t : Nat) (zs : List R) : List R :=
  zs ++ (toBits (L.vars - L.width t) (L.offset t / 2 ^ L.width t)).map bitVal

/-- The table cut from the batch at block `t`. -/
def cut (L : Layout) (B : Nat → R) (t : Nat) : Nat → R := fun i => B (L.offset t + i)

theorem block_index_lt (L : Layout) (t : Nat) : L.offset t / 2 ^ L.width t < 2 ^ (L.vars - L.width t) := by
  obtain ⟨hw, hfit⟩ := L.fits t
  have hpos : 0 < 2 ^ L.width t := Nat.two_pow_pos _
  have hsplit : 2 ^ L.vars = 2 ^ L.width t * 2 ^ (L.vars - L.width t) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hw]
  rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm, ← hsplit]
  omega

/-- **The batched claim on `B` and the original claim on the block are the same statement.** -/
theorem mle_batchPoint (L : Layout) (B : Nat → R) (t : Nat) (zs : List R) (hz : zs.length = L.width t) :
    mle B (batchPoint L t zs) = mle (cut L B t) zs := by
  unfold batchPoint
  rw [mle_block, bitIndex_toBits _ _ (block_index_lt L t), hz]
  have hmul : 2 ^ L.width t * (L.offset t / 2 ^ L.width t) = L.offset t := Nat.mul_div_cancel' (L.aligned t)
  unfold block cut
  simp only [hmul]

/-- A claim `T_t~(point) = value`. -/
structure Claim (R : Type) where
  table : Nat
  point : List R
  value : R

/-- **Soundness of the batched opening.** Let `B` be the table the batched commitment binds (WHIR
soundness extracts it). If `B` satisfies every batched claim, then the table cut from `B` at
each claim's block satisfies the original claim. -/
theorem batch_claim_sound (L : Layout) (B : Nat → R) (claims : List (Claim R))
    (hshape : ∀ c ∈ claims, c.point.length = L.width c.table)
    (hacc : ∀ c ∈ claims, mle B (batchPoint L c.table c.point) = c.value) :
    ∀ c ∈ claims, mle (cut L B c.table) c.point = c.value := by
  intro c hc
  rw [← mle_batchPoint L B c.table c.point (hshape c hc)]
  exact hacc c hc

/-! ## 5. The honest packing -/

/-- Blocks `t < n` are pairwise disjoint. -/
def Disjoint (L : Layout) (n : Nat) : Prop :=
  ∀ s t, s < n → t < n → s ≠ t → L.offset s + 2 ^ L.width s ≤ L.offset t ∨ L.offset t + 2 ^ L.width t ≤ L.offset s

/-- The batch the honest prover commits: cell `i` is cell `i - offset t` of the table whose block
contains `i`, and zero outside every block. -/
def pack (L : Layout) (n : Nat) (T : Nat → Nat → R) (i : Nat) : R :=
  match (List.range n).find? (fun t => decide (L.offset t ≤ i ∧ i < L.offset t + 2 ^ L.width t)) with
  | some t => T t (i - L.offset t)
  | none => zero

/-- **Cutting the honest batch gives back each table.** With disjoint blocks every cell of block
`t` is found in block `t` and in no other. -/
theorem block_pack (L : Layout) (n : Nat) (T : Nat → Nat → R) (hdis : Disjoint L n)
    (t : Nat) (ht : t < n) (i : Nat) (hi : i < 2 ^ L.width t) :
    cut L (pack L n T) t i = T t i := by
  unfold cut pack
  have hin : decide (L.offset t ≤ L.offset t + i ∧ L.offset t + i < L.offset t + 2 ^ L.width t) = true := by
    simp; omega
  have hmem : t ∈ List.range n := List.mem_range.mpr ht
  cases hf : (List.range n).find? (fun s => decide (L.offset s ≤ L.offset t + i ∧ L.offset t + i < L.offset s + 2 ^ L.width s)) with
  | none =>
    exact absurd hin (by simpa using List.find?_eq_none.mp hf t hmem)
  | some s =>
    have hs := List.find?_some hf
    have hsmem : s ∈ List.range n := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at hs
    have hst : s = t := by
      refine Decidable.byContradiction fun hne => ?_
      rcases hdis s t (List.mem_range.mp hsmem) ht hne with h | h <;> omega
    subst hst
    simp

/-- **Completeness of the batched opening.** Every original claim that holds on the tables holds
as a batched claim on their honest packing. -/
theorem batch_claim_complete (L : Layout) (n : Nat) (T : Nat → Nat → R) (hdis : Disjoint L n)
    (c : Claim R) (ht : c.table < n) (hshape : c.point.length = L.width c.table)
    (hval : mle (T c.table) c.point = c.value) :
    mle (pack L n T) (batchPoint L c.table c.point) = c.value := by
  rw [mle_batchPoint L _ c.table c.point hshape, ← hval]
  -- `mle` reads only the first `2^(point length)` cells.
  exact mle_congr c.point (fun i hi => block_pack L n T hdis c.table ht i (hshape ▸ hi))

/-! ## 6. Falsifiers -/

/-- **Alignment is needed.** A block of 2 cells placed at offset 1 (not a multiple of 2) of the
table `B i = i`: its Boolean block index is `1 / 2 = 0`, so the batched point names cells `[0, 2)`
while the block holds cells `[1, 3)`, and at `z = 0` the two claims differ (`0` against `1`). A
layout without `aligned` would make `batch_claim_sound` false. -/
theorem falsifier_unaligned_block :
    mle (fun i : Nat => (i : Int)) ([(0 : Int)] ++ (toBits 1 (1 / 2 ^ 1)).map bitVal)
      ≠ mle (fun i : Nat => ((1 + i : Nat) : Int)) [(0 : Int)] := by
  decide

/-- **Disjointness is needed.** Two 2-cell blocks both at offset 0: the honest packing of
`T 0 = 5`, `T 1 = 7` gives table 1 back as `5`, so a true claim on table 1 is lost. -/
theorem falsifier_overlapping_blocks :
    let L : Layout := ⟨1, fun _ => 1, fun _ => 0, fun _ => Nat.dvd_zero _, fun _ => ⟨Nat.le_refl _, by decide⟩⟩
    cut L (pack L 2 (fun t _ => if t = 0 then (5 : Int) else 7)) 1 0 ≠ 7 := by
  decide

/-- The packing the Rust prover computes for widths `[12, 10, 10, 4]` (`dsig_piop::zk` tests pin
the same offsets). -/
example : packFrom [12, 10, 10, 4] 0 = [0, 4096, 5120, 6144] := rfl

end Dsig.Piop.Batch

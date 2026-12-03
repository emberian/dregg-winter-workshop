import Hfhss.LpnMask

/-!
# LPN profiles and sparse generators of `L^T`

`crates/dark-pouw/src/lpn_mask.rs`, `LpnProfile` and `LpnGenerator`.

1. `denseOf` / `scatter`: a generator stored as sparse columns (`EcMatrix`: column `j` is a list of `(row, value)`)
   has the dense form `denseOf cols`, and the sparse hint computation `G W` (scatter `value * W[j][c]` into row
   `row`) equals the matrix product `denseOf cols * W` entry by entry (`scatter_matMul`).
2. `lpn_output_congr_sparse`: the exactness of `lpn_output_congr` holds for any generator: if the hint is the sparse
   scatter product modulo `p`, `Y - C0 - C1 - C2 = X W` modulo `p`. Nothing about the generator's distribution
   enters; its distance is a security question, not an exactness one.
3. Profile arithmetic: hint words `n1 * N`, hint bytes `4 * n1 * N`, additive over a shape list, linear in `n1`
   (`trunk_hint_bytes_pinned` for the 64-layer trunk, `sum N = 3899392`), and the custodian work numerators
   `n1 + t` at the Rust-derived `t` for `K = 5120`. The `t` values and dual floors themselves are computed by
   `LpnParams::for_profile` and checked in the Rust test `reproduces_scout_table`; they are not re-proved here.
-/

namespace Hfhss.DarkPouw.LpnProfiles

open Hfhss.DarkPouw Hfhss.DarkPouw.LpnMask

/-! ## 1. Sparse columns and their dense form -/

/-- The sum of the entries of a sparse column that land on row `i`. -/
def entrySum {n1 : Nat} (i : Fin n1) : List (Fin n1 × Int) → Int
  | [] => 0
  | (r, v) :: l => (if r = i then v else 0) + entrySum i l

/-- The scatter-add of `w * value` into row `i` over one sparse column. -/
def scatter {n1 : Nat} (i : Fin n1) (w : Int) : List (Fin n1 × Int) → Int
  | [] => 0
  | (r, v) :: l => (if r = i then v * w else 0) + scatter i w l

/-- The dense `n1 x K` matrix of sparse columns. -/
def denseOf {n1 K : Nat} (cols : Fin K → List (Fin n1 × Int)) : Mat Int n1 K :=
  fun i j => entrySum i (cols j)

theorem entrySum_mul {n1 : Nat} (i : Fin n1) (w : Int) :
    ∀ l : List (Fin n1 × Int), entrySum i l * w = scatter i w l
  | [] => by simp [entrySum, scatter]
  | (r, v) :: l => by
    simp only [entrySum, scatter]
    rw [Int.add_mul, entrySum_mul i w l]
    by_cases h : r = i <;> simp [h]

/-- The sparse `G W` (scatter-add over the columns) is the matrix product with the dense form, entry by entry. -/
theorem scatter_matMul {n1 K N : Nat} (cols : Fin K → List (Fin n1 × Int)) (W : Mat Int K N)
    (i : Fin n1) (c : Fin N) :
    (denseOf cols * W) i c = ringSum K (fun j => scatter i (W j c) (cols j)) := by
  show ringSum K (fun t => denseOf cols i t * W t c) = _
  exact ringSum_congr (fun j => entrySum_mul i (W j c) (cols j))

/-- **`lpn_output_congr_sparse`**: `lpn_output_congr` for a generator given as sparse columns, with the hint the
    sparse scatter product modulo `p`. -/
theorem lpn_output_congr_sparse {T K N n1 : Nat} (p : Int) (X : Mat Int T K) (W : Mat Int K N)
    (cols : Fin K → List (Fin n1 × Int)) (LtW : Mat Int n1 N)
    (X0 X1 X2 : Mat Int T K) (H0 H1 H2 : Mat Int T n1) (S0 S1 S2 : Mat Int T K)
    (Xp : Mat Int T K) (Y C0 C1 C2 : Mat Int T N)
    (hY : MEq p Y (Xp * W))
    (hXp : MEq p Xp ((X0 + (H0 * denseOf cols + S0)) + (X1 + (H1 * denseOf cols + S1)) + (X2 + (H2 * denseOf cols + S2))))
    (hLtW : ∀ i c, p ∣ LtW i c - ringSum K (fun j => scatter i (W j c) (cols j)))
    (hC0 : MEq p C0 (H0 * LtW + S0 * W)) (hC1 : MEq p C1 (H1 * LtW + S1 * W)) (hC2 : MEq p C2 (H2 * LtW + S2 * W))
    (hX : MEq p (X0 + X1 + X2) X) :
    ∀ i j, p ∣ (Y i j - C0 i j - C1 i j - C2 i j) - (X * W) i j := by
  have hLtW' : MEq p LtW (denseOf cols * W) := by
    intro i c
    rw [scatter_matMul]
    exact hLtW i c
  exact lpn_output_congr p X W (denseOf cols) LtW X0 X1 X2 H0 H1 H2 S0 S1 S2 Xp Y C0 C1 C2 hY hXp hLtW' hC0 hC1 hC2 hX

/-! ## 2. Profile arithmetic -/

/-- Words of the public hint `L^T W` for a weight with `N` output columns. -/
def hintWords (n1 N : Nat) : Nat := n1 * N

/-- Bytes of the hint (4-byte words), `LpnParams::hint_bytes`. -/
def hintBytes (n1 N : Nat) : Nat := 4 * hintWords n1 N

/-- Hint bytes over a list of `(K, N)` shapes, `trunk_hint_bytes`. -/
def trunkHintBytes (n1 : Nat) (shapes : List (Nat × Nat)) : Nat := (shapes.map (fun s => hintBytes n1 s.2)).sum

/-- Custodian work numerator per output row: `n1 + t` (the cost is this over `K`). -/
def custodianWork (n1 t : Nat) : Nat := n1 + t

theorem trunkHintBytes_eq (n1 : Nat) : ∀ shapes : List (Nat × Nat),
    trunkHintBytes n1 shapes = 4 * n1 * (shapes.map Prod.snd).sum
  | [] => by simp [trunkHintBytes]
  | s :: l => by
    have ih := trunkHintBytes_eq n1 l
    unfold trunkHintBytes at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [hintBytes, hintWords]
    rw [Nat.mul_add, ← Nat.mul_assoc]

theorem hintBytes_double (n1 N : Nat) : hintBytes (2 * n1) N = 2 * hintBytes n1 N := by
  simp only [hintBytes, hintWords]
  rw [Nat.mul_assoc 2 n1 N, Nat.mul_left_comm 4 2 (n1 * N)]

/-- `sum N` over the 400 trunk matrices of the 64-layer Bonsai-27B (48 Gated-DeltaNet layers of
    `10240 + 6144 + 5120 + 2 * 17408 + 5120`, 16 attention layers of `12288 + 2 * 1024 + 5120 + 2 * 17408 + 5120`). -/
theorem trunk_sum_n : 48 * (10240 + 6144 + 5120 + 2 * 17408 + 5120) + 16 * (12288 + 2 * 1024 + 5120 + 2 * 17408 + 5120)
    = 3899392 := by decide

/-- The trunk hint in bytes: `7985954816` at `n1 = 512` (`7.44 GiB`), `3992977408` at `n1 = 256` (`3.72 GiB`),
    `15971909632` at `n1 = 1024`. -/
theorem trunk_hint_bytes_pinned :
    4 * 512 * 3899392 = 7985954816 ∧ 4 * 256 * 3899392 = 3992977408 ∧ 4 * 1024 * 3899392 = 15971909632 := by decide

/-- Custodian work numerators at `K = 5120` for `(n1, t) = (1024, 437), (512, 903), (256, 1716)`. -/
theorem custodian_work_k5120 :
    custodianWork 1024 437 = 1461 ∧ custodianWork 512 903 = 1415 ∧ custodianWork 256 1716 = 1972 := by decide

end Hfhss.DarkPouw.LpnProfiles

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Solana.ArxFill

/-! # Addresses of the BLAKE3 compressions below the root

A partial right subtree occupies the slot after the last full subtree
on its level. The level and slot recover both the starting chunk and
the length, including at a truncated right edge. -/

namespace PanZk.Solana.ArxFill
open PanZk.Solana.LatticeSlab PanZk.Solana.TermComplete
open PanZk.Solana.Blake3 hiding blockWords
open PanZk.Solana.Blake3Arx (inst)

set_option autoImplicit false

inductive Job where
  | block (c j : Nat)
  | node (a n : Nat)

def Job.valid (len : Nat) : Job → Prop
  | .block c j => c < chunkCount len ∧ j + 1 < blocksIn len c
  | .node a n => TreeNode (chunkCount len) a n ∧ n < chunkCount len

def Job.addr (len b : Nat) : Job → Nat
  | .block c j => (flatPlace len b).blk c + 16 * j
  | .node a n => (flatPlace len b).cvAt a n

theorem off_next (C m : Nat) (hm : 1 ≤ m) :
    levelOff C (m + 1) = levelOff C m + slotCount C m := by
  cases m with
  | zero => omega
  | succ k => simp [levelOff, List.range'_concat, Nat.add_comm]

theorem off_le {m k : Nat} (C : Nat) (hm : 1 ≤ m) (h : m < k) :
    levelOff C m + slotCount C m ≤ levelOff C k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hmk : m = k
    · subst k; rw [off_next C m hm]; exact Nat.le_refl _
    · have := ih (by omega)
      rw [off_next C k (by omega)]
      omega

theorem spine_slot {a n C : Nat} (h : (a, n) ∈ rightSpine 0 C) (lt : n < C)
    (na : aligned a n ≠ true) :
    2 ^ levels n ∣ a ∧ n < 2 ^ levels n ∧ a + n = C ∧
    a / 2 ^ levels n = C / 2 ^ levels n ∧ spineAt C (levels n) = true := by
  obtain ⟨two, sum, div⟩ := rightSpine_mem C 0 a n h
  rw [Nat.zero_add] at sum
  have lv : levels n = (n - 1).log2 + 1 := ite_eq_right (by omega)
  have pw : 2 ^ levels n = 2 * splitAt n := by rw [lv, Nat.pow_succ']; rfl
  have d := div (Nat.dvd_zero _)
  rw [← pw] at d
  have upper : n < 2 ^ levels n := by
    have := Nat.lt_log2_self (n := n - 1)
    have ne : n ≠ 2 ^ levels n := fun e => na ((aligned_iff _ _).2 ⟨_, e, d⟩)
    rw [lv] at ne ⊢
    omega
  have le := Nat.le_of_dvd (show 0 < a by omega) d
  refine ⟨d, upper, sum, ?_, ?_⟩
  · obtain ⟨q, eq⟩ := d
    rw [← sum, eq, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt upper,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.add_zero]
  · have l := splitAt_lt two
    have u : n < 2 * splitAt n := by omega
    have pos := splitAt_pos n
    have q1 : n / splitAt n = 1 :=
      Nat.div_eq_of_lt_le (by rw [Nat.one_mul]; omega) (by omega)
    have nz : n % splitAt n ≠ 0 := by
      have e := Nat.mod_add_div n (splitAt n)
      rw [q1, Nat.mul_one] at e
      omega
    have pred : 2 ^ (levels n - 1) = splitAt n := by rw [lv, Nat.add_sub_cancel]; rfl
    simp only [spineAt, pred, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, by omega⟩
    · obtain ⟨q, eq⟩ := d
      rw [← sum, eq, pw, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_add_div pos, q1]
      omega
    · obtain ⟨q, eq⟩ := d
      rw [← sum, eq, pw, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_add_mod]
      exact nz

theorem node_slot {C a n : Nat} (h : TreeNode C a n) (lt : n < C) (two : 2 ≤ n) :
    1 ≤ levels n ∧ levels n ≤ levels C ∧ 2 ^ levels n ∣ a ∧
    a / 2 ^ levels n < slotCount C (levels n) ∧ n = min (C - a) (2 ^ levels n) := by
  obtain ⟨-, le, kind⟩ := h
  have lv : levels n = (n - 1).log2 + 1 := ite_eq_right (by omega)
  have big : levels C = (C - 1).log2 + 1 := ite_eq_right (by omega)
  have mono : (n - 1).log2 ≤ (C - 1).log2 :=
    (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
  refine ⟨by omega, by omega, ?_⟩
  by_cases al : aligned a n = true
  · obtain ⟨m, e, d⟩ := (aligned_iff _ _).1 al
    have hm : 1 ≤ m := by apply Classical.byContradiction; intro z; rw [show m = 0 by omega] at e; simp at e; omega
    have eq : 2 ^ levels n = n := by
      rw [lv, e, log2_pred_pow hm, Nat.sub_add_cancel hm]
    rw [← e] at d
    rw [eq]
    refine ⟨d, ?_, by omega⟩
    rw [slotCount, eq, ite_eq_right (by omega)]
    obtain ⟨q, rfl⟩ := d
    rw [Nat.mul_div_cancel_left _ (show 0 < n by omega)]
    have qlt : q + 1 ≤ C / n :=
      (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; exact le)
    omega
  · have sp : (a, n) ∈ rightSpine 0 C := by rcases kind with e | e | e <;> first | exact e | contradiction | omega
    obtain ⟨d, u, sum, eq, atS⟩ := spine_slot sp lt al
    have le' := Nat.le_of_dvd (show 0 < a by omega) d
    refine ⟨d, ?_, by omega⟩
    rw [eq, slotCount, ite_eq_right (by omega), ite_eq_left atS]
    omega

theorem block_limits {len c : Nat} (hc : c < chunkCount len) :
    1 ≤ blocksIn len c ∧ blocksIn len c ≤ 16 := by
  unfold blocksIn blockCount chunkLen
  unfold chunkCount at hc
  omega

theorem block_fits {len c j : Nat} (hc : c < chunkCount len) (hj : j < blocksIn len c)
    (h1 : chunkCount len ≤ 1 → j + 1 < blocksIn len c) :
    256 * c + 16 * j + 16 ≤ blockWords len := by
  rw [blockWords, compWords]
  split
  · unfold chunkCount at *
    unfold blocksIn blockCount chunkLen at h1
    unfold blockCount
    omega
  · have := block_limits hc
    by_cases e : c = chunkCount len - 1
    · rw [← e]; omega
    · omega

/-- Coordinates determine the unique job writing a 16-word slot. -/
def decodeBlock (len c j : Nat) : Job :=
  if j + 1 < blocksIn len c then .block c j else .node c 1

theorem job_coord {len : Nat} (b : Nat) {x : Job} (h : x.valid len) :
    (∃ c j, j < 16 ∧ x = decodeBlock len c j ∧
      x.addr len b = chunkBase len b + 256 * c + 16 * j ∧
      256 * c + 16 * j + 16 ≤ blockWords len) ∨
    (∃ m i, 1 ≤ m ∧ m ≤ levels (chunkCount len) ∧ i < slotCount (chunkCount len) m ∧
      x = .node (2 ^ m * i) (min (chunkCount len - 2 ^ m * i) (2 ^ m)) ∧
      x.addr len b = levelBase len b + 16 * (levelOff (chunkCount len) m + i)) := by
  cases x with
  | block c j =>
    obtain ⟨hc, hj⟩ := h
    have := block_limits hc
    exact .inl ⟨c, j, by omega, (ite_eq_left hj).symm, rfl, block_fits hc (by omega) fun _ => hj⟩
  | node a n =>
    obtain ⟨hn, lt⟩ := h
    by_cases one : n ≤ 1
    · have := hn.1
      have := hn.2.1
      have ha : a < chunkCount len := by omega
      have := block_limits ha
      have en : n = 1 := by omega
      subst n
      refine .inl ⟨a, blocksIn len a - 1, by omega, ?_, rfl,
        block_fits ha (by omega) fun _ => by omega⟩
      rw [decodeBlock, ite_eq_right (by omega)]
    · obtain ⟨hm, up, d, hi, size⟩ := node_slot hn lt (by omega)
      refine .inr ⟨levels n, a / 2 ^ levels n, hm, up, hi, ?_, ?_⟩
      · rw [Nat.mul_div_cancel' d]
        exact congrArg (Job.node a) size
      · simp only [Job.addr, flatPlace, ite_eq_right one, compWords]

theorem job_bounds {len : Nat} (b : Nat) {x : Job} (h : x.valid len) :
    levelBase len b ≤ x.addr len b ∧ x.addr len b + 16 ≤ accBase len b := by
  rw [accBase, chunkBase, compWords]
  rcases job_coord b h with ⟨_, _, _, _, e, up⟩ | ⟨m, i, hm, hl, hi, _, e⟩
  · rw [e, chunkBase, compWords]; omega
  · have := off_le (k := levels (chunkCount len) + 1) (chunkCount len) hm (Nat.lt_succ_of_le hl)
    omega

theorem job_unique {len b : Nat} {x y : Job} (hx : x.valid len) (hy : y.valid len)
    (left : x.addr len b < y.addr len b + 16) (right : y.addr len b < x.addr len b + 16) :
    x = y := by
  have edge : chunkBase len b =
      levelBase len b + 16 * levelOff (chunkCount len) (levels (chunkCount len) + 1) := rfl
  rcases job_coord b hx with ⟨c,j,hj,ex,ax,-⟩ | ⟨m,i,hm,ml,hi,ex,ax⟩ <;>
    rcases job_coord b hy with ⟨d,k,hk,ey,ay,-⟩ | ⟨n,q,hn,nl,hq,ey,ay⟩
  · rw [ex, ey, show c = d by omega, show j = k by omega]
  · have := off_le (k := levels (chunkCount len) + 1) (chunkCount len) hn (Nat.lt_succ_of_le nl)
    omega
  · have := off_le (k := levels (chunkCount len) + 1) (chunkCount len) hm (Nat.lt_succ_of_le ml)
    omega
  · have same : m = n := by
      rcases Nat.lt_trichotomy m n with lt | eq | gt
      · have := off_le (chunkCount len) hm lt; omega
      · exact eq
      · have := off_le (chunkCount len) hn gt; omega
    subst n
    rw [ex, ey, show i = q by omega]

#assert_std_axioms job_unique job_bounds

end PanZk.Solana.ArxFill

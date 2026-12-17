import PanZk.Zkvm.TransparentOpeningW

/-! # The opening's final codeword: `finalCodeword` layer by layer

`BinPcsVerify.finalCodeword` encodes the final polynomial on the coset domain of `2^dF` points,
`dF = V + C` (`V = finalVars + 1` variables, `2^C` cosets), by `V` butterfly layers (`fcLayer`). Two
regions compute it: `fcaSrc` runs the first `A` layers lane by lane, one lane per coset and low
coefficient block, into the advice table `i1`, and `fcbSrc` runs the last `B = V - A` layers from
`i1` into the codeword table at the cell `pFC`.

Here the layers are functions of the index (`layerF`, `fcS`): after `k` layers the value of
coefficient-order position `c` of coset `β` sits at index `fcIdx C k β c`, whose bits are, from the
top, `c`'s bits above `k`, `β`, and `c`'s low `k` bits reversed. A layer pairs positions `c` and
`c + 2^k` and its twiddle index is `β` above the reversed low bits (`fcS_step`), which is how both
regions address their butterflies. -/

namespace PanZk.Zkvm.TransparentOpeningFc

open Dsig.BinField (BinExt320 GF2_64)
open Dsig.Piop (CommRingOps LawfulCommRing)
open Dsig.Spine.BinPcsVerify (E Subspaces twiddle fcLayer finalCodeword bitRev mulG)

set_option autoImplicit false

/-! ## The layers as functions of the index -/

/-- `fcLayer` on a function of the index. -/
def layerF (tws : Subspaces) (step half : Nat) (f : Nat → E) (i : Nat) : E :=
  let base := i / (2 * half) * (2 * half)
  let p := i % (2 * half)
  let j := p / 2
  let o := f (base + half + j)
  let lo := CommRingOps.add (f (base + j)) (mulG o (twiddle tws step j))
  if p % 2 = 0 then lo else CommRingOps.add lo o

theorem fcLayer_size (tws : Subspaces) (step half : Nat) (cur : Array E) :
    (fcLayer tws step half cur).size = cur.size := by
  simp [fcLayer]

theorem fcLayer_getD (tws : Subspaces) (step half : Nat) (cur : Array E) (i : Nat) (hi : i < cur.size) :
    (fcLayer tws step half cur).getD i CommRingOps.zero = layerF tws step half (fun k => cur.getD k CommRingOps.zero) i := by
  simp [fcLayer, layerF, Array.getD, hi]

/-- A layer whose blocks divide `n` reads only below `n`. -/
theorem layerF_congr (tws : Subspaces) (step half n : Nat) (f g : Nat → E) (hh : 2 * half ∣ n)
    (h : ∀ k < n, f k = g k) (i : Nat) (hi : i < n) : layerF tws step half f i = layerF tws step half g i := by
  obtain ⟨m, rfl⟩ := hh
  have h0 : 0 < 2 * half := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at hi; omega
  have hq : i / (2 * half) < m := (Nat.div_lt_iff_lt_mul h0).mpr (by rw [Nat.mul_comm]; exact hi)
  have hb : i / (2 * half) * (2 * half) + 2 * half ≤ 2 * half * m := by
    rw [← Nat.succ_mul, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hq
  have hp : i % (2 * half) / 2 < half := by
    have := Nat.mod_lt i h0; omega
  unfold layerF
  dsimp only
  rw [h _ (by omega), h _ (by omega)]

/-- The codeword after `k` of the `V` layers, `2^C` cosets: layer `k` is `finalCodeword`'s step
`tf + V - 1 - k`, of half `2^(C + k)`. -/
def fcS (tws : Subspaces) (tf V C : Nat) (f0 : Nat → E) : Nat → Nat → E
  | 0 => f0
  | k + 1 => layerF tws (tf + (V - 1 - k)) (2 ^ (C + k)) (fcS tws tf V C f0 k)

theorem fcS_congr (tws : Subspaces) (tf V C : Nat) (f g : Nat → E) (h : ∀ k < 2 ^ (V + C), f k = g k) :
    ∀ n, n ≤ V → ∀ i < 2 ^ (V + C), fcS tws tf V C f n i = fcS tws tf V C g n i
  | 0, _ => h
  | n + 1, hn => fun i hi => layerF_congr tws _ _ (2 ^ (V + C)) _ _ ⟨2 ^ (V - 1 - n), by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega⟩ (fcS_congr tws tf V C f g h n (by omega)) i hi

theorem foldl_layers (tws : Subspaces) (tf V C : Nat) (cur0 : Array E) (hsz : cur0.size = 2 ^ (V + C)) :
    ∀ n, n ≤ V → (((List.range n).map fun k => V - 1 - k).foldl
        (fun cur s => fcLayer tws (tf + s) (2 ^ (V + C - s - 1)) cur) cur0).size = 2 ^ (V + C) ∧
      ∀ i < 2 ^ (V + C), (((List.range n).map fun k => V - 1 - k).foldl
        (fun cur s => fcLayer tws (tf + s) (2 ^ (V + C - s - 1)) cur) cur0).getD i CommRingOps.zero =
        fcS tws tf V C (fun k => cur0.getD k CommRingOps.zero) n i
  | 0, _ => ⟨hsz, fun _ _ => rfl⟩
  | n + 1, hn => by
    obtain ⟨hs, hv⟩ := foldl_layers tws tf V C cur0 hsz n (by omega)
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    have hh : V + C - (V - 1 - n) - 1 = C + n := by omega
    rw [hh]
    refine ⟨by rw [fcLayer_size, hs], fun i hi => ?_⟩
    rw [fcLayer_getD _ _ _ _ _ (by rw [hs]; exact hi)]
    show _ = layerF tws (tf + (V - 1 - n)) (2 ^ (C + n)) (fcS tws tf V C _ n) i
    refine layerF_congr tws _ _ (2 ^ (V + C)) _ _ ⟨2 ^ (V - 1 - n), ?_⟩ hv i hi
    rw [← Nat.pow_succ', ← Nat.pow_add]
    congr 1
    omega

/-- **`finalCodeword` as functions of the index**: with `V = finalVars + 1` variables and
`dF = finalVars + logInvRate = V + C`, its value at `i < 2^dF` is `fcS … V i` on the bit-reversed
coefficients. -/
theorem finalCodeword_fcS (r : Dsig.ConcreteSecurity.BinPcsPlan.Row) (tws : Subspaces) (fc : List E) (C : Nat)
    (hC : r.finalVars + r.logInvRate = r.finalVars + 1 + C) (i : Nat)
    (hi : i < 2 ^ (r.finalVars + r.logInvRate)) :
    (finalCodeword r tws fc).getD i CommRingOps.zero =
      fcS tws (Dsig.Spine.BinPcsVerify.totalFolds r) (r.finalVars + 1) C
        (fun k => fc.toArray.getD (bitRev (k / 2 ^ C) (r.finalVars + 1)) CommRingOps.zero) (r.finalVars + 1) i := by
  unfold finalCodeword
  dsimp only
  rw [hC] at hi ⊢
  rw [show r.finalVars + 1 + C - (r.finalVars + 1) = C by omega,
    show (List.range (r.finalVars + 1)).reverse = (List.range (r.finalVars + 1)).map fun k => r.finalVars + 1 - 1 - k by
      apply List.ext_getElem (by simp)
      intro k h1 h2
      simp only [List.getElem_reverse, List.getElem_range, List.getElem_map, List.length_range]]
  have hsz : ((List.range (2 ^ (r.finalVars + 1 + C))).toArray.map fun i =>
      fc.toArray.getD (bitRev (i / 2 ^ C) (r.finalVars + 1)) CommRingOps.zero).size = 2 ^ (r.finalVars + 1 + C) := by
    simp
  rw [(foldl_layers tws _ _ C _ hsz _ (Nat.le_refl _)).2 i hi]
  exact fcS_congr tws _ _ C _ _ (fun k hk => by simp [hk]) _ (Nat.le_refl _) i hi

#assert_std_axioms fcLayer_size fcLayer_getD layerF_congr fcS_congr foldl_layers finalCodeword_fcS

/-! ## Where a layer finds its pair -/

/-- The low `k` bits of `c` reversed. -/
def rev : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, c => 2 * rev k c + c / 2 ^ k % 2

theorem rev_lt (c : Nat) : ∀ k, rev k c < 2 ^ k
  | 0 => by simp [rev]
  | k + 1 => by
    have := rev_lt c k
    have : c / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [rev, Nat.pow_succ]; omega

/-- Adding `2^k` leaves the low `n ≤ k` bits. -/
theorem rev_add_pow (c k : Nat) : ∀ n, n ≤ k → rev n (c + 2 ^ k) = rev n c
  | 0, _ => rfl
  | n + 1, hn => by
    rw [rev, rev, rev_add_pow c k n (by omega)]
    have e : c + 2 ^ k = c + 2 ^ (k - n) * 2 ^ n := by rw [← Nat.pow_add]; congr 2; omega
    rw [e, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have : 2 ^ (k - n) % 2 = 0 := by
      rw [show k - n = (k - n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_mod_left]
    omega

/-- Position `c` of coset `β` after `k` layers: `c`'s bits above `k`, then `β` (`C` bits), then
`c`'s low `k` bits reversed. -/
def fcIdx (C k β c : Nat) : Nat := (c / 2 ^ k * 2 ^ C + β) * 2 ^ k + rev k c

/-- **A layer's butterfly**: layer `k` pairs positions `c` and `c + 2^k` (bit `k` of `c` clear) of
coset `β`, with the twiddle at `β` above `c`'s low `k` bits reversed. -/
theorem fcS_step (tws : Subspaces) (tf V C : Nat) (f0 : Nat → E) (k β c : Nat) (hβ : β < 2 ^ C)
    (hc : c / 2 ^ k % 2 = 0) :
    fcS tws tf V C f0 (k + 1) (fcIdx C (k + 1) β c) =
      CommRingOps.add (fcS tws tf V C f0 k (fcIdx C k β c))
        (mulG (fcS tws tf V C f0 k (fcIdx C k β (c + 2 ^ k))) (twiddle tws (tf + (V - 1 - k)) (β * 2 ^ k + rev k c))) ∧
    fcS tws tf V C f0 (k + 1) (fcIdx C (k + 1) β (c + 2 ^ k)) =
      CommRingOps.add (CommRingOps.add (fcS tws tf V C f0 k (fcIdx C k β c))
        (mulG (fcS tws tf V C f0 k (fcIdx C k β (c + 2 ^ k))) (twiddle tws (tf + (V - 1 - k)) (β * 2 ^ k + rev k c))))
        (fcS tws tf V C f0 k (fcIdx C k β (c + 2 ^ k))) := by
  show layerF tws (tf + (V - 1 - k)) (2 ^ (C + k)) (fcS tws tf V C f0 k) _ = _ ∧
    layerF tws (tf + (V - 1 - k)) (2 ^ (C + k)) (fcS tws tf V C f0 k) _ = _
  have hu : 0 < 2 ^ k := Nat.two_pow_pos _
  have hr := rev_lt c k
  have hr' : rev k (c + 2 ^ k) = rev k c := rev_add_pow c k k (Nat.le_refl _)
  have hh : 2 ^ (C + k) = 2 ^ C * 2 ^ k := Nat.pow_add _ _ _
  have hdiv : ∀ y, y / 2 ^ (k + 1) = y / 2 ^ k / 2 := fun y => by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have hx : c / 2 ^ k = 2 * (c / 2 ^ (k + 1)) := by rw [hdiv]; omega
  have hx' : (c + 2 ^ k) / 2 ^ k = 2 * (c / 2 ^ (k + 1)) + 1 := by rw [Nat.add_div_right _ hu, hdiv]; omega
  have hx2 : (c + 2 ^ k) / 2 ^ (k + 1) = c / 2 ^ (k + 1) := by rw [hdiv, hdiv, Nat.add_div_right _ hu]; omega
  have hb' : (c + 2 ^ k) / 2 ^ k % 2 = 1 := by rw [hx']; omega
  have hβu : β * 2 ^ k + rev k c < 2 ^ (C + k) := by
    have : (β + 1) * 2 ^ k ≤ 2 ^ C * 2 ^ k := Nat.mul_le_mul_right _ hβ
    rw [Nat.add_mul, Nat.one_mul] at this; rw [hh]; omega
  have i0 : fcIdx C (k + 1) β c = 2 * 2 ^ (C + k) * (c / 2 ^ (k + 1)) + 2 * (β * 2 ^ k + rev k c) := by
    unfold fcIdx; rw [rev, hc, hh, Nat.pow_succ 2 k]; grind
  have i1 : fcIdx C (k + 1) β (c + 2 ^ k) =
      2 * 2 ^ (C + k) * (c / 2 ^ (k + 1)) + (2 * (β * 2 ^ k + rev k c) + 1) := by
    unfold fcIdx; rw [rev, hb', hr', hx2, hh, Nat.pow_succ 2 k]; grind
  have l0 : fcIdx C k β c = 2 * 2 ^ (C + k) * (c / 2 ^ (k + 1)) + (β * 2 ^ k + rev k c) := by
    unfold fcIdx; rw [hx, hh]; grind
  have l1 : fcIdx C k β (c + 2 ^ k) = 2 * 2 ^ (C + k) * (c / 2 ^ (k + 1)) + 2 ^ (C + k) + (β * 2 ^ k + rev k c) := by
    unfold fcIdx; rw [hx', hr', hh]; grind
  have hd : ∀ y, y < 2 * 2 ^ (C + k) → (2 * 2 ^ (C + k) * (c / 2 ^ (k + 1)) + y) / (2 * 2 ^ (C + k)) =
      c / 2 ^ (k + 1) ∧ (2 * 2 ^ (C + k) * (c / 2 ^ (k + 1)) + y) % (2 * 2 ^ (C + k)) = y := fun y hy =>
    ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, Nat.add_zero],
     by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]⟩
  unfold layerF
  dsimp only
  rw [i0, i1, (hd _ (by omega)).1, (hd _ (by omega)).2, (hd _ (by omega)).1, (hd _ (by omega)).2, l0, l1,
    show 2 * (β * 2 ^ k + rev k c) / 2 = β * 2 ^ k + rev k c by omega,
    show (2 * (β * 2 ^ k + rev k c) + 1) / 2 = β * 2 ^ k + rev k c by omega,
    show 2 * (β * 2 ^ k + rev k c) % 2 = 0 by omega, show (2 * (β * 2 ^ k + rev k c) + 1) % 2 = 1 by omega,
    Nat.mul_comm (c / 2 ^ (k + 1)) (2 * 2 ^ (C + k))]
  exact ⟨rfl, rfl⟩

#assert_std_axioms rev_lt rev_add_pow fcS_step

/-! ## Bit reversal -/

theorem testBit_rev : ∀ k c i, (rev k c).testBit i = (decide (i < k) && c.testBit (k - 1 - i))
  | 0, c, i => by simp [rev]
  | k + 1, c, i => by
    have hb : c / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [rev]
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_eq_decide_div_mod_eq]
      simp only [show 0 < k + 1 by omega, decide_true, Bool.true_and, Nat.add_sub_cancel, Nat.sub_zero]
      congr 1
      apply propext
      omega
    | succ i =>
      rw [Nat.testBit_succ, show (2 * rev k c + c / 2 ^ k % 2) / 2 = rev k c by omega, testBit_rev k c i]
      simp only [show k + 1 - 1 - (i + 1) = k - 1 - i by omega]
      congr 1

theorem testBit_bitRevGo (x bits j : Nat) : ∀ (l : List Nat) (a : Nat),
    (l.foldl (fun acc i => if x.testBit i then acc ||| 2 ^ (bits - 1 - i) else acc) a).testBit j =
      (a.testBit j || l.any fun i => x.testBit i && decide (bits - 1 - i = j))
  | [], a => by simp
  | i :: l, a => by
    rw [List.foldl_cons, testBit_bitRevGo x bits j l, List.any_cons]
    split
    · rename_i h
      rw [Nat.testBit_or, Nat.testBit_two_pow, h]
      cases a.testBit j <;> simp
    · rename_i h
      simp [h]

/-- The model's `bitRev` is `rev`. -/
theorem bitRev_eq_rev (x bits : Nat) : bitRev x bits = rev bits x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_rev, bitRev, testBit_bitRevGo]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hx, rfl⟩
    exact ⟨by omega, by rwa [show bits - 1 - (bits - 1 - i) = i by omega]⟩
  · rintro ⟨hj, hx⟩
    exact ⟨bits - 1 - j, by omega, hx, by omega⟩

/-- `rev` of `c` on `A + n` bits: `c`'s low `A` bits reversed above its next `n` reversed. -/
theorem rev_add (c A : Nat) : ∀ n, rev (A + n) c = rev A c * 2 ^ n + rev n (c / 2 ^ A)
  | 0 => by simp [rev]
  | n + 1 => by
    rw [← Nat.add_assoc, rev, rev_add c A n, rev, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.pow_succ]
    grind

theorem rev_mod (c : Nat) : ∀ k, rev k (c % 2 ^ k) = rev k c := by
  intro k
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_rev, testBit_rev, Nat.testBit_mod_two_pow]
  cases h : decide (i < k) <;> simp_all <;> omega

theorem rev_rev (k x : Nat) (hx : x < 2 ^ k) : rev k (rev k x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_rev, testBit_rev]
  by_cases hi : i < k
  · simp [hi, show k - 1 - (k - 1 - i) = i by omega, show k - 1 - i < k by omega]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- The program's reversed index of the low `n` bits, placed below bit `L`. -/
theorem jcFold_eq (l L : Nat) : ∀ n, n ≤ L →
    (List.range n).foldl (fun acc k => if (l >>> k) % 2 = 1 then acc + 2 ^ (L - 1 - k) else acc) 0 =
      rev n l * 2 ^ (L - n)
  | 0, _ => by simp [rev]
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append, jcFold_eq l L n (by omega), List.foldl_cons, List.foldl_nil, rev,
      Nat.shiftRight_eq_div_pow]
    have e : 2 ^ (L - n) = 2 * 2 ^ (L - (n + 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hb : l / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [e, show L - 1 - n = L - (n + 1) by omega]
    split <;> grind

#assert_std_axioms testBit_rev testBit_bitRevGo bitRev_eq_rev rev_add rev_mod rev_rev jcFold_eq

end PanZk.Zkvm.TransparentOpeningFc

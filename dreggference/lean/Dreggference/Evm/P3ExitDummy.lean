-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3ExitKernel

/-!
# The extra kernel is the dummy rounds' share of the ExitP program

The ExitP round evaluator `P3ExitRegular` covers the rectangular blocks of
Keccak round gates; the round gates of ports 22 and 23 (the two blocks of the
dummy note, in lanes 25 to 29 of other ports' cells) are left to the extra
kernel. This file names their share of `P3ExitProgram.system` and proves the
kernel computes it.

* `dummyGate k` (`k < 1200`) is the gate of lane `k / 24 % 25` of round
  `k % 24` of port `22 + k / 600`; `dummyBit` marks their gate bits.
  `dummyConst` and `dummyMatrix` are `exitRoundConst` and `exitRoundMatrix`
  restricted to those gate bits.
* `kernelNaive_dummy`: under `regular` (evaluated by `kernelTight` on every
  build) and `P3ExitProgram.Layout`, the two forms of `kernelNaive` at the
  kernel inputs `kernelRegs u v g` are `dummyConst` and `dummyMatrix`.
* `kernel_dummy`: the kernel's two result registers hold them.

The proof factors each dummy gate's equality weight through its `place`
(lane weight, port bit, the `y` table, round weight), reads each side's
constant and terms through `decode` (`litOf`, `readOf`, `rotation`), and sums
the rounds into the four round registers 117 to 120.
-/
namespace Dreggference.Evm.P3ExitTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit
open Dreggference.Evm.P3Linear
open Dreggference.Evm.P3OrdinaryTape Dreggference.Evm.P3ExitGraph
open Dreggference.Evm.P3S03Program (constBit linBit opBit termBit)
open Dreggference.Evm.P3ExitProgram (Layout system rowAt rowAt_fits rowAt_mem)

/-! ## The dummy round gates -/

/-- Gate `k` of the 1,200 round gates of ports 22 and 23: port
`22 + k / 600`, lane `k / 24 % 25`, round `k % 24`. -/
def dummyGate (k : Nat) : Nat := lane (22 + k / 600) (k % 24) (k / 24 % 25)

def dummyGates : List Nat := (List.range 1200).map dummyGate

/-- Gate bit `i` belongs to a dummy round gate. -/
def dummyBit (i : Nat) : Prop := i / 64 ∈ dummyGates

instance (i : Nat) : Decidable (dummyBit i) := inferInstanceAs (Decidable (i / 64 ∈ dummyGates))

theorem roundsOf_dummy (p' : Nat) (h : p' < 2) : roundsOf (22 + p') = 24 := by
  unfold roundsOf short
  rw [if_neg (by simp <;> omega)]

theorem rcAt_dummy (p' r : Nat) (h : p' < 2) : rcAt (22 + p') r = rcAt 22 r := by
  have e : short (22 + p') = false := by unfold short; simp <;> omega
  unfold rcAt
  rw [e]
  rfl

theorem dummyGate_split (p' j r : Nat) (hp : p' < 2) (hj : j < 25) (hr : r < 24) :
    dummyGate (r + 24 * (j + 25 * p')) = lane (22 + p') r j := by
  unfold dummyGate
  have e1 : (r + 24 * (j + 25 * p')) / 600 = p' := by omega
  have e2 : (r + 24 * (j + 25 * p')) % 24 = r := by omega
  have e3 : (r + 24 * (j + 25 * p')) / 24 % 25 = j := by omega
  rw [e1, e2, e3]

theorem lane_dummy (q r j : Nat) : lane (22 + q) r j = sparse q r j := by
  unfold lane
  rw [if_neg (show ¬ (22 + q < 22) by omega), Nat.add_sub_cancel_left]

theorem sparse_eq (q r j : Nat) (hr : r < 24) :
    sparse q r j = 32 * (128 * (1 + j / 5 / 2) + 4 * r + 2 * (j / 5 % 2) + q) + 25 + j % 5 := by
  unfold sparse
  rw [if_neg (show ¬ r = 24 by omega)]

/-- The fields of a dummy lane's index. -/
theorem sparse_field (a r b q c : Nat) (hb : b < 2) (hq : q < 2) (hc : c < 5) (hr : r < 32) :
    (32 * (128 * a + 4 * r + 2 * b + q) + 25 + c) % 32 = 25 + c ∧
      (32 * (128 * a + 4 * r + 2 * b + q) + 25 + c) / 32 % 2 = q ∧
      (32 * (128 * a + 4 * r + 2 * b + q) + 25 + c) / 64 % 2 = b ∧
      (32 * (128 * a + 4 * r + 2 * b + q) + 25 + c) / 128 % 32 = r ∧
      (32 * (128 * a + 4 * r + 2 * b + q) + 25 + c) / 4096 = a :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem dummyGate_inj {k k' : Nat} (hk : k < 1200) (hk' : k' < 1200) (h : dummyGate k = dummyGate k') :
    k = k' := by
  unfold dummyGate at h
  rw [lane_dummy, lane_dummy, sparse_eq _ _ _ (Nat.mod_lt _ (by decide)),
    sparse_eq _ _ _ (Nat.mod_lt _ (by decide))] at h
  generalize hA : 1 + k / 24 % 25 / 5 / 2 = A at h
  generalize hA' : 1 + k' / 24 % 25 / 5 / 2 = A' at h
  generalize hB : k / 24 % 25 / 5 % 2 = B at h
  generalize hB' : k' / 24 % 25 / 5 % 2 = B' at h
  generalize hC : k / 24 % 25 % 5 = C at h
  generalize hC' : k' / 24 % 25 % 5 = C' at h
  generalize hQ : k / 600 = Q at h
  generalize hQ' : k' / 600 = Q' at h
  generalize hR : k % 24 = Rr at h
  generalize hR' : k' % 24 = Rr' at h
  obtain ⟨f1, f2, f3, f4, f5⟩ := sparse_field A Rr B Q C (by omega) (by omega) (by omega) (by omega)
  obtain ⟨g1, g2, g3, g4, g5⟩ := sparse_field A' Rr' B' Q' C' (by omega) (by omega) (by omega) (by omega)
  rw [h] at f1 f2 f3 f4 f5
  rw [f1] at g1
  rw [f2] at g2
  rw [f3] at g3
  rw [f4] at g4
  rw [f5] at g5
  clear h f1 f2 f3 f4 f5
  omega

theorem nodup_map_of_inj {α : Type} (f : α → Nat) :
    ∀ l : List α, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hi => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj f l h.2 fun x hx y hy => hi x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact h.1 (hi a List.mem_cons_self b (List.mem_cons_of_mem _ hb) e.symm ▸ hb)

theorem dummyGates_nodup : dummyGates.Nodup :=
  nodup_map_of_inj dummyGate _ List.nodup_range fun x hx y hy e =>
    dummyGate_inj (List.mem_range.1 hx) (List.mem_range.1 hy) e

theorem dummyGate_lt {k : Nat} (hk : k < 1200) : dummyGate k < 16384 := by
  have := lane_lt (p := 22 + k / 600) (r := k % 24) (j := k / 24 % 25) (by omega)
    (by rw [roundsOf_dummy _ (by omega)]; omega) (by omega)
  exact Nat.lt_trans this (by decide)

/-- The dummy round gates are round gates of the graph. -/
theorem rowAt_dummy (lay : Layout) (k : Nat → BitVec 64) (p' r j : Nat) (hp : p' < 2) (hr : r < 24)
    (hj : j < 25) : rowAt k (lane (22 + p') r j) = roundRow (22 + p') r j := by
  have hx : (22 + p', r) ∈ roundList := by
    unfold roundList
    refine List.mem_flatMap.2 ⟨22 + p', ?_, List.mem_map.2 ⟨r, ?_, rfl⟩⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_range, List.not_mem_nil]
      omega
    · rw [roundsOf_dummy _ hp]; exact List.mem_range.2 hr
  have hg : (lane (22 + p') r j, roundRow (22 + p') r j) ∈ gates k :=
    List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hx, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)
  exact (rowAt_mem lay hg).1

variable {R : Type} [LawfulIntegralDomain R]

/-- `exitRoundConst` restricted to the dummy round gates. -/
def dummyConst (pub : List (BitVec 64)) (u : List R) (g : R) : R :=
  mle (fun i => if dummyBit i then exitC pub g i else zero) u

/-- `exitRoundWeight` restricted to the dummy round gates. -/
def dummyWeight (pub : List (BitVec 64)) (u : List R) (g : R) (j : Nat) : R :=
  mle (fun i => if dummyBit i then exitL pub g i j else zero) u

/-- `exitRoundMatrix` restricted to the dummy round gates. -/
def dummyMatrix (pub : List (BitVec 64)) (u : List R) (g : R) (w : List R) : R :=
  mle (dummyWeight pub u g) w

/-! ## Sums -/

theorem sumTo_single (f : Nat → R) {a N : Nat} (ha : a < N) :
    sumTo (fun h => if h = a then f h else zero) N = f a := by
  rw [← sumTo_mul_unit f a N ha]
  apply sumTo_congr
  intro h _
  by_cases e : h = a
  · subst e
    rw [if_pos rfl, show unit h h = (one : R) from if_pos rfl, LawfulCommRing.mul_one]
  · rw [if_neg e, show unit h a = (zero : R) from if_neg (Ne.symm e), mul_zero]

theorem sumTo_mem (f : Nat → R) (N : Nat) :
    ∀ L : List Nat, L.Nodup → (∀ n ∈ L, n < N) →
      sumTo (fun h => if h ∈ L then f h else zero) N = total (L.map f)
  | [], _, _ => sumTo_eq_zero _ fun _ _ => rfl
  | a :: L, hn, hl => by
    rw [List.nodup_cons] at hn
    have e : (fun h => if h ∈ a :: L then f h else zero) =
        fun h => add (if h = a then f h else zero) (if h ∈ L then f h else zero) := by
      funext h
      by_cases h1 : h = a
      · subst h1
        rw [if_pos List.mem_cons_self, if_pos rfl, if_neg hn.1, add_zero]
      · rw [if_neg h1, zero_add]
        by_cases h2 : h ∈ L
        · rw [if_pos (List.mem_cons_of_mem _ h2), if_pos h2]
        · rw [if_neg (fun m => (List.mem_cons.1 m).elim h1 h2), if_neg h2]
    rw [e, sumTo_add, sumTo_single f (hl a List.mem_cons_self),
      sumTo_mem f N L hn.2 fun n h => hl n (List.mem_cons_of_mem _ h)]
    rfl

/-- **The extension over the gate bits of a table carried by a list of
gates.** -/
theorem mle_onGates (two : ∀ x : R, add x x = zero) (L : List Nat) (hL : L.Nodup) (F : Nat → Nat → R)
    (U T : List R) (hU : U.length = 6) (hl : ∀ n ∈ L, n < 2 ^ T.length) :
    mle (fun i => if i / 64 ∈ L then F (i / 64) (i % 64) else zero) (U ++ T) =
      total (L.map fun n => mul (tab T n) (mle (F n) U)) := by
  rw [mle_append]
  have h1 : (fun hi => mle (fun lo => if (lo + 2 ^ U.length * hi) / 64 ∈ L then
      F ((lo + 2 ^ U.length * hi) / 64) ((lo + 2 ^ U.length * hi) % 64) else zero) U) =
      fun hi => if hi ∈ L then mle (F hi) U else zero := by
    funext hi
    by_cases h : hi ∈ L
    · rw [if_pos h]
      apply mle_congr
      intro lo hlo
      rw [hU] at hlo ⊢
      rw [show (lo + 2 ^ 6 * hi) / 64 = hi by omega, show (lo + 2 ^ 6 * hi) % 64 = lo by omega, if_pos h]
    · rw [if_neg h, mle_congr U (w := fun _ => zero) (fun lo hlo => by
        rw [hU] at hlo ⊢
        rw [show (lo + 2 ^ 6 * hi) / 64 = hi by omega, if_neg h]), mle_const]
  rw [h1, ← sum_eq_mul_eq_mle]
  rw [sumTo_congr _ (g := fun h => if h ∈ L then mul (tab T h) (mle (F h) U) else zero) fun h _ => by
    by_cases hm : h ∈ L
    · rw [if_pos hm, if_pos hm, tab_eq two]
    · rw [if_neg hm, if_neg hm, mul_zero]]
  exact sumTo_mem _ _ L hL hl

/-- Sums over the rounds commute with sums over a list. -/
theorem sumTo_total {α : Type} (l : List α) (F : α → Nat → R) (n : Nat) :
    sumTo (fun r => total (l.map fun a => F a r)) n = total (l.map fun a => sumTo (F a) n) := by
  induction l with
  | nil => exact sumTo_eq_zero _ fun _ _ => rfl
  | cons a l ih =>
    show sumTo (fun r => add (F a r) (total (l.map fun a => F a r))) n = add _ _
    rw [sumTo_add, ih]
    rfl

/-- A rotation of the indices does not change a sum. -/
theorem sumTo_rot (G : Nat → R) (m s : Nat) :
    sumTo (fun i => G ((i + s) % (m + s))) (m + s) = sumTo G (m + s) := by
  have hR : sumTo G (m + s) = add (sumTo G s) (sumTo (fun l => G (s + l)) m) := by
    rw [show m + s = s + m from Nat.add_comm m s]
    exact sumTo_add_len G s m
  rw [hR, sumTo_add_len, add_comm (sumTo G s)]
  congr 1
  · apply sumTo_congr
    intro i hi
    show G ((i + s) % (m + s)) = G (s + i)
    rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  · apply sumTo_congr
    intro i hi
    show G ((m + i + s) % (m + s)) = G i
    rw [show m + i + s = i + (m + s) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-! ## Values of the kernel's inputs -/

section Values
variable (u v : List R)

def laneW (pt : List R) (x : Nat) : R := tab ((pt.drop 6).take 5) (25 + x)
def portW (pt : List R) (b : Bool) : R := if b then pt.getD 11 zero else add one (pt.getD 11 zero)
def yW (pt : List R) (y : Nat) : R := tab [pt.getD 12 zero, pt.getD 18 zero, pt.getD 19 zero] (y + 2)
def roundW (pt : List R) (r : Nat) : R := tab ((pt.drop 13).take 5) r
def rotV (s : Nat) : R := total ((List.range 64).map fun i => mul (tab (u.take 6) ((i + s) % 64)) (tab (v.take 6) i))

def gateV (q : Place) : R := mul (mul (laneW u q.x) (portW u (decide (q.port = 1)))) (yW u q.y)

def gPowV (g : R) (side : Nat) : R := if side = 0 then one else if side = 1 then g else mul g g

def bitsOnR (c : BitVec 64) : R := bitsOn c (u.take 6)

/-- What a decoded side constant contributes, summed over the rounds. -/
def byRoundV : Lit → R
  | .zero => zero
  | .ones => total ((List.range 24).map (roundW u))
  | .rc => total ((List.range 24).map fun r => mul (roundW u r) (bitsOn (rcAt 22 r) (u.take 6)))

/-- What a decoded side constant is at round `r` of port `p`. -/
def litVal (p r : Nat) : Lit → R
  | .zero => zero
  | .ones => one
  | .rc => bitsOn (rcAt p r) (u.take 6)

/-- A decoded read at round `r`. -/
def wordR (t : Read) (r : Nat) : R :=
  mul (mul (mul (mul (laneW v t.x) (portW v (decide (t.port = 1)))) (yW v t.y))
    (roundW v (if t.later then next r else r))) (rotV u v t.rot)

/-- A decoded read summed over the rounds, as the kernel reads it. -/
def wordK (t : Read) : R :=
  mul (mul (mul (mul (laneW v t.x) (portW v (decide (t.port = 1)))) (yW v t.y))
    (if t.later then total ((List.range 24).map fun r => mul (roundW u r) (roundW v (next r)))
      else total ((List.range 24).map fun r => mul (roundW u r) (roundW v r)))) (rotV u v t.rot)

end Values

/-! ## Places, literals and reads -/

theorem place_spec {n : Nat} {q : Place} (h : place n = some q) :
    n % 32 = 25 + q.x ∧ q.x < 5 ∧ q.port = n / 32 % 2 ∧ n / 64 % 2 + 2 * (n / 4096) = q.y + 2 ∧
      q.round = n / 128 % 32 := by
  unfold place at h
  split at h
  next hc =>
    cases h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow] at hc ⊢ <;> omega
  next => cases h

/-- **The equality weight of a dummy-lane index** at a 20-coordinate point
is its lane weight, port bit, `y` weight and round weight. -/
theorem tab_place (pt : List R) (hpt : pt.length = 20) {n : Nat} {q : Place} (h : place n = some q) :
    tab (pt.drop 6) n = mul (mul (mul (laneW pt q.x) (portW pt (decide (q.port = 1)))) (yW pt q.y))
      (roundW pt q.round) := by
  obtain ⟨h1, -, h3, h4, h5⟩ := place_spec h
  match pt, hpt with
  | [_, _, _, _, _, _, l0, l1, l2, l3, l4, p, y0, r0, r1, r2, r3, r4, c0, c1], _ =>
    show tab ([l0, l1, l2, l3, l4] ++ ([p] ++ ([y0] ++ ([r0, r1, r2, r3, r4] ++ [c0, c1])))) n =
      mul (mul (mul (tab [l0, l1, l2, l3, l4] (25 + q.x)) (if decide (q.port = 1) then p else add one p))
        (tab ([y0] ++ [c0, c1]) (q.y + 2))) (tab [r0, r1, r2, r3, r4] q.round)
    simp only [tab_append, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reducePow]
    rw [show n % 32 = 25 + q.x by omega, show n / 32 % 2 = q.port by omega,
      show n / 32 / 2 % 2 = (q.y + 2) % 2 by omega, show n / 32 / 2 / 2 % 32 = q.round by omega,
      show n / 32 / 2 / 2 / 32 = (q.y + 2) / 2 by omega]
    have hp : tab [p] q.port = if decide (q.port = 1) then p else add one p := by
      rw [tab_cons, tab_nil, LawfulCommRing.mul_one]
      by_cases e : q.port = 1
      · rw [if_pos (show q.port % 2 = 1 by omega), decide_eq_true e]; rfl
      · rw [if_neg (show ¬ q.port % 2 = 1 by omega), decide_eq_false e]; rfl
    rw [hp]
    ac_rfl

theorem bitsOn_zero (U : List R) : bitsOn 0#64 U = zero := by
  rw [bitsOn, total_range]
  exact sumTo_eq_zero _ fun b _ => by rw [BitVec.getLsbD_zero]; exact LawfulCommRing.zero_mul _

theorem bitsOn_ones (two : ∀ x : R, add x x = zero) (U : List R) (hU : U.length = 6) :
    bitsOn (BitVec.allOnes 64) U = one := by
  rw [bitsOn, List.map_congr_left (g := tab U) fun b hb => by
    rw [BitVec.getLsbD_allOnes, decide_eq_true (List.mem_range.1 hb)]
    exact LawfulCommRing.one_mul _]
  have h := sum_tab two U
  rw [hU] at h
  exact h

theorem mle_constBit6 (two : ∀ x : R, add x x = zero) (U : List R) (hU : U.length = 6) (l : SlabLin) :
    mle (constBit l) U = bitsOn l.constWord U := by
  rw [← sum_eq_mul_eq_mle, hU, bitsOn, total_range]
  apply sumTo_congr
  intro b _
  rw [tab_eq two, mul_comm]
  rfl

theorem litOf_val (two : ∀ x : R, add x x = zero) (u : List R) (hu : u.length = 20) {p r : Nat}
    {c : BitVec 64} {l : Lit} (h : litOf p r c = some l) : bitsOn c (u.take 6) = litVal u p r l := by
  have h6 : (u.take 6).length = 6 := by simp [hu]
  unfold litOf at h
  split at h
  · cases h; rename_i e; rw [e]; exact bitsOn_zero _
  · split at h
    · cases h; rename_i e; rw [e]; exact bitsOn_ones two _ h6
    · split at h
      · cases h; rename_i e; rw [e]; rfl
      · cases h

theorem rotation_spec {op : SlabShiftOp} {s : Nat} (h : rotation op = some s) :
    s < 64 ∧ opMap op = (List.range 64).map fun b => (b, (b + 64 - s) % 64) := by
  dsimp only [rotation] at h
  split at h
  next hc =>
    cases h
    exact ⟨Nat.mod_lt _ (by decide), hc⟩
  next => cases h

/-- A rotated term's weights, summed over the gate bits. -/
theorem mle_termW_rot (two : ∀ x : R, add x x = zero) (u v S : List R) (hu : u.length = 20)
    (hv : v.length = 20) (x : Nat × SlabShiftOp) {s : Nat} (h : rotation x.2 = some s) :
    mle (fun b => termW (v.take 6) S x b) (u.take 6) = mul (rotV u v s) (tab S x.1) := by
  obtain ⟨hs, hm⟩ := rotation_spec h
  have h6 : (u.take 6).length = 6 := by simp [hu]
  rw [← sum_eq_mul_eq_mle, h6]
  have e1 : sumTo (fun b => mul (eqTab (u.take 6) b) (termW (v.take 6) S x b)) (2 ^ 6) =
      total ((opMap x.2).map fun p => mul (mul (tab (u.take 6) p.1) (tab (v.take 6) p.2)) (tab S x.1)) := by
    rw [total_opMap x.2 (fun b s' => mul (mul (tab (u.take 6) b) (tab (v.take 6) s')) (tab S x.1))]
    apply sumTo_congr
    intro b _
    unfold termW
    cases opBit x.2 b with
    | none => exact mul_zero _
    | some s' =>
      show mul (eqTab _ b) (mul (tab _ s') (tab _ x.1)) = mul (mul (tab _ b) (tab _ s')) (tab _ x.1)
      rw [tab_eq two (u.take 6) b, mul_assoc]
  rw [e1, hm, List.map_map]
  simp only [Function.comp_def]
  rw [total_map_mul_right]
  congr 1
  simp only [rotV, total_range]
  have := sumTo_rot (fun b => mul (tab (u.take 6) b) (tab (v.take 6) ((b + 64 - s) % 64))) (64 - s) s
  rw [show 64 - s + s = 64 by omega] at this
  rw [← this]
  apply sumTo_congr
  intro i hi
  show mul _ (tab _ (((i + s) % 64 + 64 - s) % 64)) = _
  rw [show ((i + s) % 64 + 64 - s) % 64 = i by omega]

/-! ## One dummy row -/

theorem decode_spec {p r j : Nat} {g0 : Place} {ss : List (Lit × List Read)}
    (h : decode p r j = some (g0, ss)) :
    ∃ gp, place (lane p r j) = some gp ∧ gp.round = r ∧ g0 = { gp with round := 0 } ∧
      (sides (roundRow p r j)).mapM (fun l => do pure (← litOf p r l.constWord, ← l.terms.mapM (readOf r))) =
        some ss := by
  unfold decode at h
  rcases hp : place (lane p r j) with _ | gp
  · simp [hp] at h
  · by_cases hr : gp.round = r
    · simp [hp, hr] at h
      obtain ⟨ss', hm, he⟩ := Option.bind_eq_some_iff.1 h
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨gp, rfl, hr, rfl, hm⟩
    · simp [hp, hr] at h

theorem mapM_three {α β : Type} (f : α → Option β) (a b c : α) (ss : List β)
    (h : [a, b, c].mapM f = some ss) :
    ∃ s0 s1 s2, ss = [s0, s1, s2] ∧ f a = some s0 ∧ f b = some s1 ∧ f c = some s2 := by
  rcases h0 : f a with _ | s0 <;> rcases h1 : f b with _ | s1 <;> rcases h2 : f c with _ | s2 <;>
    simp [List.mapM_cons, h0, h1, h2] at h
  exact ⟨s0, s1, s2, h.symm, rfl, rfl, rfl⟩

theorem side_spec {p r : Nat} {l : SlabLin} {s : Lit × List Read}
    (h : (do pure (← litOf p r l.constWord, ← l.terms.mapM (readOf r)) : Option (Lit × List Read)) = some s) :
    litOf p r l.constWord = some s.1 ∧ l.terms.mapM (readOf r) = some s.2 := by
  rcases ha : litOf p r l.constWord with _ | a <;> rcases hb : l.terms.mapM (readOf r) with _ | b <;>
    simp [ha, hb] at h
  subst h
  exact ⟨rfl, rfl⟩

theorem total_three (f : (Lit × List Read) × Nat → R) (s0 s1 s2 : Lit × List Read) :
    total ([s0, s1, s2].zipIdx.map f) = add (f (s0, 0)) (add (f (s1, 1)) (f (s2, 2))) := by
  show add _ (add _ (add _ zero)) = _
  rw [add_zero]

theorem horner3 (g a b c : R) :
    add a (mul g (add b (mul g c))) = add (mul (gPowV g 0) a) (add (mul (gPowV g 1) b) (mul (gPowV g 2) c)) := by
  show _ = add (mul one a) (add (mul g b) (mul (mul g g) c))
  rw [LawfulCommRing.one_mul, left_distrib, mul_assoc]

/-- **A dummy row's constant** at round `r`, read through its decoding. -/
theorem row_const_dummy (two : ∀ x : R, add x x = zero) (u : List R) (hu : u.length = 20) (g : R)
    {p r j : Nat} {g0 : Place} {ss : List (Lit × List Read)} (h : decode p r j = some (g0, ss)) :
    mle (KC g (roundRow p r j)) (u.take 6) =
      total (ss.zipIdx.map fun s => mul (gPowV g s.2) (litVal u p r s.1.1)) := by
  have h6 : (u.take 6).length = 6 := by simp [hu]
  obtain ⟨-, -, -, -, hm⟩ := decode_spec h
  obtain ⟨s0, s1, s2, rfl, h0, h1, h2⟩ := mapM_three _ _ _ _ _ hm
  unfold KC
  rw [mle_horner, mle_constBit6 two _ h6, mle_constBit6 two _ h6, mle_constBit6 two _ h6,
    litOf_val two u hu (side_spec h0).1, litOf_val two u hu (side_spec h1).1,
    litOf_val two u hu (side_spec h2).1, total_three, horner3]

/-- The terms of a side, read through `readOf`. -/
theorem terms_read (two : ∀ x : R, add x x = zero) (u v : List R) (hu : u.length = 20) (hv : v.length = 20)
    (r : Nat) : ∀ (ts : List (Nat × SlabShiftOp)) (rs : List Read), ts.mapM (readOf r) = some rs →
      total (ts.map fun x => mle (fun b => termW (v.take 6) (v.drop 6) x b) (u.take 6)) =
        total (rs.map fun t => wordR u v t r)
  | [], rs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    rfl
  | x :: ts, rs, h => by
    rcases ht : readOf r x with _ | t <;> rcases hrest : ts.mapM (readOf r) with _ | rest <;>
      simp [List.mapM_cons, ht, hrest] at h
    subst h
    rw [List.map_cons, List.map_cons, total_cons, total_cons, terms_read two u v hu hv r ts rest hrest]
    congr 1
    unfold readOf at ht
    rcases hq : place x.1 with _ | q <;> rcases hs : rotation x.2 with _ | s <;> simp [hq, hs] at ht
    rw [mle_termW_rot two u v _ hu hv x hs, tab_place v hv hq]
    cases t with
    | mk tx tp ty tl tr =>
    by_cases e : q.round = r
    · simp [e] at ht
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ht
      unfold wordR
      simp only [Bool.false_eq_true, ite_false]
      rw [← e]
      ac_rfl
    · by_cases e' : q.round = next r
      · have e2 : (q.round = r) = False := by simp [e]
        have e3 : (q.round = next r) = True := by simp [e']
        simp only [e2, e3, ite_false, ite_true, Option.some.injEq, Read.mk.injEq] at ht
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ht
        unfold wordR
        simp only [ite_true]
        rw [← e']
        ac_rfl
      · simp [e, e'] at ht

/-- **A dummy row's weights** at round `r`, read through its decoding. -/
theorem row_matrix_dummy (two : ∀ x : R, add x x = zero) (u v : List R) (hu : u.length = 20)
    (hv : v.length = 20) (g : R) {p r j : Nat} {g0 : Place} {ss : List (Lit × List Read)}
    (h : decode p r j = some (g0, ss)) :
    mle (Kw g (v.take 6) (v.drop 6) (roundRow p r j)) (u.take 6) =
      total (ss.zipIdx.map fun s => mul (gPowV g s.2) (total (s.1.2.map fun t => wordR u v t r))) := by
  obtain ⟨-, -, -, -, hm⟩ := decode_spec h
  obtain ⟨s0, s1, s2, rfl, h0, h1, h2⟩ := mapM_three _ _ _ _ _ hm
  unfold Kw
  rw [mle_horner, mle_total, mle_total, mle_total,
    terms_read two u v hu hv r _ _ (side_spec h0).2, terms_read two u v hu hv r _ _ (side_spec h1).2,
    terms_read two u v hu hv r _ _ (side_spec h2).2, total_three, horner3]

/-- A dummy gate's equality weight, read through its decoding. -/
theorem gate_dummy (u : List R) (hu : u.length = 20) {p r j : Nat} {g0 : Place}
    {ss : List (Lit × List Read)} (h : decode p r j = some (g0, ss)) :
    tab (u.drop 6) (lane p r j) = mul (gateV u g0) (roundW u r) := by
  obtain ⟨gp, hp, hr, rfl, -⟩ := decode_spec h
  rw [tab_place u hu hp, hr]
  rfl

end Dreggference.Evm.P3ExitTape

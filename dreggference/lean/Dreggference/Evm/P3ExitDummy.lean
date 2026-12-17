-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3ExitKernel
import Dreggference.Evm.P3RoundClosed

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
* `kernelNaive_dummy`: in every integral domain of characteristic two, the
  two forms of
  `kernelNaive` at the kernel inputs `kernelRegs u v g` are `dummyConst` and
  `dummyMatrix`.
* `kernel_dummy`: the kernel's two result registers hold them
  (`kernel_at_point`).
* `round_const_split`, `round_matrix_split`: the round gates' parts are the
  dummy rounds' parts plus `regularConst` and `regularMatrix`, the round
  gates off the dummy rounds, which `P3ExitRegular`'s round evaluator covers.
  `exit_close_kernel` puts the verifier's two closing values together: the
  regular rounds' part, the extra kernel's register, the ordinary tape's
  register, and for the weights the masks' part.

The proof factors each dummy gate's equality weight through its `place`
(lane weight, port bit, the `y` table, round weight), reads each side's
constant and terms through `decode` (`litOf`, `readOf`, `rotation`), and sums
the rounds into the four round registers 117 to 120 (`round_sum`,
`lit_rounds`, `word_rounds`). `regular_spec`, from the structure of the
dummy ports' rows (`decode_dummy`): every round of a dummy lane decodes to
what round 0 does, so the sum over the
1,200 gates (`dummy_sum`) regroups lane by lane into the kernel's parts
(`naiveParts_sum`). The kernel's forms are read through `kernelNaive_eq`
without evaluating the graph.

What is not proved here: that `P3ExitRegular`'s round evaluator computes
`regularConst` and `regularMatrix`, and that the EVM places `kernelRegs` in
the kernel's input registers.
-/
namespace Dreggference.Evm.P3ExitTape
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.SlabCircuit
open Dreggference.Evm.P3Linear
open Dreggference.Evm.P3OrdinaryTape Dreggference.Evm.P3ExitGraph
open Dreggference.Evm.P3S03Program (constBit linBit opBit termBit)
open Dreggference.Evm.NativePaymentSound
open Dreggference.Evm.P3ExitProgram (system rowAt rowAt_fits rowAt_mem RowFits roundRow_fits lane_lt lane_inj)
open Dsig.Compiler.SlabKeccak (bLin thetaLin colLin rotOp u8_toNat_ofNat)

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

theorem dummyGate_inj {k k' : Nat} (hk : k < 1200) (hk' : k' < 1200) (h : dummyGate k = dummyGate k') :
    k = k' := by
  have hr : ∀ k, k < 1200 → k % 24 < roundsOf (22 + k / 600) := fun k hk => by
    rw [roundsOf_dummy _ (by omega)]; omega
  obtain ⟨e1, e2, e3⟩ := lane_inj (by omega) (hr k hk) (by omega) (by omega) (hr k' hk') (by omega) h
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
theorem rowAt_dummy (k : Nat → BitVec 64) (p' r j : Nat) (hp : p' < 2) (hr : r < 24)
    (hj : j < 25) : rowAt k (lane (22 + p') r j) = roundRow (22 + p') r j := by
  have hx : (22 + p', r) ∈ roundList := by
    unfold roundList
    refine List.mem_flatMap.2 ⟨22 + p', ?_, List.mem_map.2 ⟨r, ?_, rfl⟩⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_range, List.not_mem_nil]
      omega
    · rw [roundsOf_dummy _ hp]; exact List.mem_range.2 hr
  have hg : (lane (22 + p') r j, roundRow (22 + p') r j) ∈ gates k :=
    List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hx, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)
  exact (rowAt_mem hg).1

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

/-! ## Every round of a dummy lane decodes like round 0

Lane `k` of round `r < 24` of dummy port `22 + q` is word
`32 (128 (1 + k / 10) + 4 r + 2 (k / 5 % 2) + q) + 25 + k % 5`, so its `place`
is `(k % 5, q, k / 5, r)` (`place_lane`); the next round's lanes sit in round
`next r` (`place_next`). Every term of a chi row reads a rotated lane of its
own state (`bLin_rot`, `rotation_rotOp`) or, for the third side, the same
lane of the next state, and the row's constants are all-ones, zero and the
round constant, which is neither (`rc_ok`). So `decode` gives the same
`decodeAt` in every round (`decode_dummy`), and it is defined
(`decodeAt_some`). -/

theorem filterMap_some {α β : Type} (F : α → Option β) (G : α → β) :
    ∀ l : List α, (∀ x ∈ l, F x = some (G x)) → l.filterMap F = l.map G
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons_some (h x List.mem_cons_self), List.map_cons,
      filterMap_some F G l fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- A left rotation by `k` moves bit `b` to `b - k`. -/
theorem rotation_rotOp (k : Nat) : rotation (rotOp k) = some (k % 64) := by
  have hb : ∀ b, b < 64 → P3S03Program.opBit (rotOp k) b = some ((b + 64 - k % 64) % 64) := by
    intro b hb
    unfold rotOp
    by_cases h : k % 64 = 0
    · rw [ite_eq_left h, h]
      show some b = some ((b + 64 - 0) % 64)
      congr 1
      omega
    · rw [ite_eq_right h]
      show some ((b + (UInt8.ofNat (64 - k % 64)).toNat % 64 % 64) % 64) = _
      rw [u8_toNat_ofNat _ (by omega)]
      congr 1
      omega
  have hm : opMap (rotOp k) = (List.range 64).map fun b => (b, (b + 64 - k % 64) % 64) := by
    unfold opMap
    exact filterMap_some _ _ _ fun b hm => by rw [hb b (List.mem_range.1 hm)]; rfl
  dsimp only [rotation]
  rw [hm, List.range_succ_eq_map]
  simp only [List.map_cons, List.headD_cons]
  rw [show (64 - (0 + 64 - k % 64) % 64) % 64 = k % 64 by omega]
  exact ite_eq_left rfl

/-- Every term of `bLin 0 i` is a rotated word. -/
theorem bLin_rot (i : Nat) : ∀ t ∈ (bLin 0 i).terms, ∃ k, t.2 = rotOp k := by
  intro t ht
  simp only [bLin, thetaLin, SlabLin.xor, SlabLin.shift, colLin, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with h | (h | h | h | h | h) | (h | h | h | h | h) <;> subst h <;> exact ⟨_, rfl⟩

/-- Lane `k` of round `r` of dummy port `22 + q`. -/
theorem place_dummy {q r k : Nat} (hq : q < 2) (hr : r < 32) (hk : k < 25) :
    place (32 * (128 * (1 + k / 5 / 2) + 4 * r + 2 * (k / 5 % 2) + q) + 25 + k % 5) =
      some ⟨k % 5, q, k / 5, r⟩ := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := P3ExitProgram.sparse_field (1 + k / 5 / 2) r (k / 5 % 2) q (k % 5)
    (Nat.mod_lt _ (by decide)) hq (Nat.mod_lt _ (by decide)) hr
  unfold place
  simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow]
  rw [ite_eq_left (by omega)]
  all_goals (congr 2 <;> omega)

theorem place_lane {q r k : Nat} (hq : q < 2) (hr : r < 24) (hk : k < 25) :
    place (lane (22 + q) r k) = some ⟨k % 5, q, k / 5, r⟩ := by
  unfold lane
  rw [ite_eq_right (by omega), show 22 + q - 22 = q by omega, P3ExitProgram.sparse_eq _ _ _ hr]
  exact place_dummy hq (by omega) hk

theorem place_next {q r k : Nat} (hq : q < 2) (hr : r < 24) (hk : k < 25) :
    place (lane (22 + q) (r + 1) k) = some ⟨k % 5, q, k / 5, next r⟩ := by
  unfold lane next
  rw [ite_eq_right (by omega), show 22 + q - 22 = q by omega]
  by_cases e : r + 1 = 24
  · rw [ite_eq_left e]
    unfold sparse
    rw [ite_eq_left e]
    exact place_dummy hq (by omega) hk
  · rw [ite_eq_right e, P3ExitProgram.sparse_eq _ _ _ (by omega)]
    exact place_dummy hq (by omega) hk

/-- What a term of round `r`'s own state reads, whatever the round. -/
def readAt (q : Nat) (t : Nat × SlabShiftOp) : Option Read :=
  (rotation t.2).map fun s => ⟨t.1 % 5, q, t.1 / 5, false, s⟩

theorem mapM_readOf {q r : Nat} (hq : q < 2) (hr : r < 24) :
    ∀ ts : List (Nat × SlabShiftOp), (∀ t ∈ ts, t.1 < 25) →
      (ts.map fun t => (lane (22 + q) r t.1, t.2)).mapM (readOf r) = ts.mapM (readAt q)
  | [], _ => rfl
  | t :: ts, h => by
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, mapM_readOf hq hr ts fun x hx => h x (by simp [hx])]
    have e : readOf r (lane (22 + q) r t.1, t.2) = readAt q t := by
      unfold readOf readAt
      rw [place_lane hq hr (h t (by simp))]
      cases rotation t.2 <;> simp
    rw [e]

theorem rc_ok : ∀ r, r < 24 → PanZk.Keccak.Keccak256Slab.rcF r ≠ 0#64 ∧
    PanZk.Keccak.Keccak256Slab.rcF r ≠ BitVec.allOnes 64 := by
  decide

theorem litOf_ones (p r : Nat) : litOf p r (0#64 ^^^ BitVec.allOnes 64) = some .ones := by
  unfold litOf
  rw [BitVec.zero_xor, ite_eq_right (by decide), ite_eq_left rfl]

theorem litOf_zero (p r : Nat) : litOf p r 0#64 = some .zero := by
  unfold litOf
  rw [ite_eq_left rfl]

theorem litOf_c {q r j : Nat} (_hq : q < 2) (hr : r < 24) :
    litOf (22 + q) r (0#64 ^^^ 0#64 ^^^ (if j = 0 then rcAt (22 + q) r else 0#64)) =
      some (if j = 0 then .rc else .zero) := by
  rw [BitVec.zero_xor, BitVec.zero_xor]
  by_cases e : j = 0
  · rw [ite_eq_left e, ite_eq_left e]
    have hs : rcAt (22 + q) r = PanZk.Keccak.Keccak256Slab.rcF r := by
      unfold rcAt short
      rw [show (18 ≤ 22 + q && 22 + q < 22) = false by simp]
      simp
    unfold litOf
    rw [hs, ite_eq_right (rc_ok r hr).1, ite_eq_right (rc_ok r hr).2, ite_eq_left rfl]
  · rw [ite_eq_right e, ite_eq_right e]
    exact litOf_zero _ _

/-- What lane `j` of a dummy port decodes to, in every round. -/
def decodeAt (q j : Nat) : Option (Place × List (Lit × List Read)) := do
  let a ← (krA j).mapM (readAt q)
  let b ← (krB j).mapM (readAt q)
  let c ← (krC j).mapM (readAt q)
  pure (⟨j % 5, q, j / 5, 0⟩, [(.ones, a), (.zero, b),
    (if j = 0 then .rc else .zero, ⟨j % 5, q, j / 5, true, 0⟩ :: c)])

theorem decode_dummy {q r j : Nat} (hq : q < 2) (hr : r < 24) (hj : j < 25) :
    decode (22 + q) r j = decodeAt q j := by
  have hA := mapM_readOf hq hr (krA j) (bLin_lt _)
  have hB := mapM_readOf hq hr (krB j) (bLin_lt _)
  have hC := mapM_readOf hq hr (krC j) (bLin_lt _)
  have hN : readOf r (lane (22 + q) (r + 1) j, SlabShiftOp.id) = some ⟨j % 5, q, j / 5, true, 0⟩ := by
    have hid : rotation SlabShiftOp.id = some 0 := rotation_rotOp 0
    have hne : ¬ next r = r := by unfold next; split <;> omega
    unfold readOf
    rw [place_next hq hr hj]
    simp [hid, hne]
  unfold decode decodeAt
  rw [place_lane hq hr hj]
  simp only [Option.bind_eq_bind, Option.bind_some, ne_eq, not_true_eq_false, if_false,
    roundRow, sides, bAt, SlabLin.not, SlabLin.xor, SlabLin.word, SlabLin.const]
  simp only [krA, krB, krC] at hA hB hC
  simp only [List.mapM_cons, List.mapM_nil, hA, hB, hC, hN, litOf_ones, litOf_zero,
    litOf_c hq hr, List.cons_append, List.nil_append, List.append_nil, krA, krB, krC]
  cases List.mapM (readAt q) (bLin 0 ((j + 1) % 5 + 5 * (j / 5))).terms <;>
    cases List.mapM (readAt q) (bLin 0 ((j + 2) % 5 + 5 * (j / 5))).terms <;>
    cases List.mapM (readAt q) (bLin 0 j).terms <;> rfl

theorem readAt_some (q : Nat) (ts : List (Nat × SlabShiftOp)) (h : ∀ t ∈ ts, ∃ k, t.2 = rotOp k) :
    (ts.mapM (readAt q)).isSome := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨k, hk⟩ := h t List.mem_cons_self
    have e : readAt q t = some ⟨t.1 % 5, q, t.1 / 5, false, k % 64⟩ := by
      unfold readAt
      rw [hk, rotation_rotOp]
      rfl
    obtain ⟨xs, hx⟩ := Option.isSome_iff_exists.1 (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.mapM_cons, e, hx]
    rfl

theorem decodeAt_some (q j : Nat) : (decodeAt q j).isSome := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (readAt_some q (krA j) (bLin_rot _))
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (readAt_some q (krB j) (bLin_rot _))
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (readAt_some q (krC j) (bLin_rot _))
  unfold decodeAt
  rw [ha, hb, hc]
  rfl

/-- **Every round of a dummy lane decodes to the same place and sides.** -/
theorem regular_spec {p' j : Nat} (hp : p' < 2) (hj : j < 25) :
    ∃ x, ∀ r, r < 24 → decode (22 + p') r j = some x := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (decodeAt_some p' j)
  exact ⟨x, fun r hr => by rw [decode_dummy hp hr hj, hx]⟩

/-! ## Bounds of decoded places and reads -/

theorem readOf_ok {r : Nat} {x : Nat × SlabShiftOp} {t : Read} (h : readOf r x = some t)
    (hx : x.1 < 16384) : t.x < 5 ∧ t.y + 2 < 8 ∧ t.rot < 64 := by
  unfold readOf at h
  rcases hq : place x.1 with _ | q <;> rcases hs : rotation x.2 with _ | s <;> simp [hq, hs] at h
  obtain ⟨-, h2, -, h4, -⟩ := place_spec hq
  have h5 := (rotation_spec hs).1
  have hy : q.y + 2 < 8 := by omega
  cases t with
  | mk tx tp ty tl tr =>
  show tx < 5 ∧ ty + 2 < 8 ∧ tr < 64
  by_cases e : q.round = r
  · simp [e] at h
    obtain ⟨rfl, -, rfl, -, rfl⟩ := h
    exact ⟨h2, hy, h5⟩
  · by_cases e' : q.round = next r
    · have e2 : (q.round = r) = False := by simp [e]
      have e3 : (q.round = next r) = True := by simp [e']
      simp only [e2, e3, ite_false, ite_true, Option.some.injEq, Read.mk.injEq] at h
      obtain ⟨rfl, -, rfl, -, rfl⟩ := h
      exact ⟨h2, hy, h5⟩
    · simp [e, e'] at h

theorem reads_ok {r : Nat} : ∀ (ts : List (Nat × SlabShiftOp)) (rs : List Read),
    ts.mapM (readOf r) = some rs → (∀ x ∈ ts, x.1 < 16384) →
      ∀ t ∈ rs, t.x < 5 ∧ t.y + 2 < 8 ∧ t.rot < 64
  | [], rs, h, _ => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    intro t ht
    cases ht
  | x :: ts, rs, h, hb => by
    rcases ht : readOf r x with _ | t <;> rcases hrest : ts.mapM (readOf r) with _ | rest <;>
      simp [List.mapM_cons, ht, hrest] at h
    subst h
    intro t' ht'
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact readOf_ok ht (hb x List.mem_cons_self)
    · exact reads_ok ts rest hrest (fun y hy => hb y (List.mem_cons_of_mem _ hy)) t' ht'

/-- A decoded lane's place and reads are inside the kernel's tables. -/
theorem decode_ok {p r j : Nat} {g0 : Place} {ss : List (Lit × List Read)}
    (h : decode p r j = some (g0, ss)) (hl : lane p r j < 16384) (hf : RowFits (roundRow p r j)) :
    (g0.x < 5 ∧ g0.y + 2 < 8) ∧ ∀ s ∈ ss, ∀ t ∈ s.2, t.x < 5 ∧ t.y + 2 < 8 ∧ t.rot < 64 := by
  obtain ⟨gp, hp, -, rfl, hm⟩ := decode_spec h
  obtain ⟨-, h2, -, h4, -⟩ := place_spec hp
  refine ⟨⟨h2, by show gp.y + 2 < 8; omega⟩, ?_⟩
  obtain ⟨s0, s1, s2, rfl, h0, h1, h2⟩ := mapM_three _ _ _ _ _ hm
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact reads_ok _ _ (side_spec h0).2 hf.1
  · exact reads_ok _ _ (side_spec h1).2 hf.2.1
  · exact reads_ok _ _ (side_spec h2).2 hf.2.2

/-! ## The kernel's forms, by name -/

def gateF (g : Place) : Form := .mul (.mul (ux g.x) (lit (inp 13) (g.port = 1))) (uy g.y)

def wordF (t : Read) : Form :=
  .mul (.mul (.mul (.mul (vx t.x) (lit (inp 33) (t.port = 1))) (vy t.y))
    (inp (if t.later then nextAt else sameAt))) (rot t.rot)

def byRoundF : Lit → Form
  | .zero => .zero
  | .ones => inp activeAt
  | .rc => inp iotaAt

def constF (x : Place × List (Lit × List Read)) : Form :=
  .mul (gateF x.1) (Form.sum (x.2.zipIdx.map fun s => .mul (gPow s.2) (byRoundF s.1.1)))

def matF (x : Place × List (Lit × List Read)) : Form :=
  .mul (gateF x.1) (Form.sum (x.2.zipIdx.map fun s => .mul (gPow s.2) (Form.sum (s.1.2.map wordF))))

def naiveParts : List (Place × List (Lit × List Read)) :=
  dummyPorts.flatMap fun p => (List.range 25).filterMap fun j => decode p 0 j

theorem kernelNaive_eq :
    kernelNaive = (Form.sum (naiveParts.map constF), Form.sum (naiveParts.map matF)) := rfl

theorem naive_offset : kernelNaive.1 = Form.sum (naiveParts.map constF) := by rw [kernelNaive_eq]

theorem naive_linear : kernelNaive.2 = Form.sum (naiveParts.map matF) := by rw [kernelNaive_eq]

/-! ## The kernel's inputs at a transcript point -/

section Inputs
variable (u v : List R) (g : R)

theorem inp_val {n : Nat} (h : n < 121) :
    (inp n).eval (kernelVal (kernelRegs u v g)) = kernelRegs u v g n := by
  show (if (0 : Nat) = 0 then (if n < kernelInputs then kernelRegs u v g n else zero) else zero) = _
  rw [ite_eq_left rfl, ite_eq_left (show n < kernelInputs from h)]

theorem ux_val {x : Nat} (h : x < 5) : (ux x).eval (kernelVal (kernelRegs u v g)) = laneW u x := by
  rw [ux, uxAt, inp_val u v g (show 43 + x < 121 by omega)]
  unfold kernelRegs
  rw [ite_eq_right (show ¬ 43 + x = 0 by omega), ite_eq_right (show ¬ 43 + x = 1 by omega),
    ite_eq_right (show ¬ 43 + x < 22 by omega), ite_eq_right (show ¬ 43 + x < 42 by omega),
    ite_eq_right (show ¬ 43 + x = 42 by omega), ite_eq_left (show 43 + x < 48 by omega), Nat.add_sub_cancel_left]
  rfl

theorem vx_val {x : Nat} (h : x < 5) : (vx x).eval (kernelVal (kernelRegs u v g)) = laneW v x := by
  rw [vx, vxAt, inp_val u v g (show 48 + x < 121 by omega)]
  unfold kernelRegs
  rw [ite_eq_right (show ¬ 48 + x = 0 by omega), ite_eq_right (show ¬ 48 + x = 1 by omega),
    ite_eq_right (show ¬ 48 + x < 22 by omega), ite_eq_right (show ¬ 48 + x < 42 by omega),
    ite_eq_right (show ¬ 48 + x = 42 by omega), ite_eq_right (show ¬ 48 + x < 48 by omega),
    ite_eq_left (show 48 + x < 53 by omega), Nat.add_sub_cancel_left]
  rfl

theorem rot_val (s : Nat) : (rot s).eval (kernelVal (kernelRegs u v g)) = rotV u v (s % 64) := by
  have hs : s % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [rot, rotAt, inp_val u v g (show 53 + s % 64 < 121 by omega)]
  unfold kernelRegs
  rw [ite_eq_right (show ¬ 53 + s % 64 = 0 by omega), ite_eq_right (show ¬ 53 + s % 64 = 1 by omega),
    ite_eq_right (show ¬ 53 + s % 64 < 22 by omega), ite_eq_right (show ¬ 53 + s % 64 < 42 by omega),
    ite_eq_right (show ¬ 53 + s % 64 = 42 by omega), ite_eq_right (show ¬ 53 + s % 64 < 48 by omega),
    ite_eq_right (show ¬ 53 + s % 64 < 53 by omega), ite_eq_left (show 53 + s % 64 < 117 by omega),
    Nat.add_sub_cancel_left]
  rfl

theorem uy_val {y : Nat} (h : y + 2 < 8) : (uy y).eval (kernelVal (kernelRegs u v g)) = yW u y := by
  show (if y + 2 < 2 ^ 3 then tab ([14, 20, 21].map (kernelRegs u v g)) (y + 2) else zero) = _
  rw [ite_eq_left h]
  rfl

theorem vy_val {y : Nat} (h : y + 2 < 8) : (vy y).eval (kernelVal (kernelRegs u v g)) = yW v y := by
  show (if y + 2 < 2 ^ 3 then tab ([34, 40, 41].map (kernelRegs u v g)) (y + 2) else zero) = _
  rw [ite_eq_left h]
  rfl

theorem lit13_val (b : Bool) :
    (lit (inp 13) b).eval (kernelVal (kernelRegs u v g)) = portW u b := by
  cases b <;> rfl

theorem lit33_val (b : Bool) :
    (lit (inp 33) b).eval (kernelVal (kernelRegs u v g)) = portW v b := by
  cases b <;> rfl

theorem gPow_val (side : Nat) : (gPow side).eval (kernelVal (kernelRegs u v g)) = gPowV g side := by
  unfold gPow gPowV
  by_cases h0 : side = 0
  · rw [ite_eq_left h0, ite_eq_left h0]; rfl
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : side = 1
    · rw [ite_eq_left h1, ite_eq_left h1]; rfl
    · rw [ite_eq_right h1, ite_eq_right h1]; rfl

theorem byRound_val (l : Lit) : (byRoundF l).eval (kernelVal (kernelRegs u v g)) = byRoundV u l := by
  cases l <;> rfl

theorem gateF_val {q : Place} (hx : q.x < 5) (hy : q.y + 2 < 8) :
    (gateF q).eval (kernelVal (kernelRegs u v g)) = gateV u q := by
  show mul (mul ((ux q.x).eval _) ((lit (inp 13) (decide (q.port = 1))).eval _)) ((uy q.y).eval _) = _
  rw [ux_val u v g hx, lit13_val, uy_val u v g hy]
  rfl

theorem wordF_val {t : Read} (h : t.x < 5 ∧ t.y + 2 < 8 ∧ t.rot < 64) :
    (wordF t).eval (kernelVal (kernelRegs u v g)) = wordK u v t := by
  show mul (mul (mul (mul ((vx t.x).eval _) ((lit (inp 33) (decide (t.port = 1))).eval _))
    ((vy t.y).eval _)) ((inp (if t.later then nextAt else sameAt)).eval _)) ((rot t.rot).eval _) = _
  rw [vx_val u v g h.1, lit33_val, vy_val u v g h.2.1, rot_val, Nat.mod_eq_of_lt h.2.2]
  unfold wordK
  cases t.later
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), inp_val u v g (by decide)]; rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl, inp_val u v g (by decide)]; rfl

end Inputs

/-! ## Sums over the rounds -/

section Sums
/-- `Σ_r (G·W_r)·Σ_a P_a L_a r = G · Σ_a P_a Σ_r W_r L_a r`. -/
theorem round_sum {α : Type} (G : R) (W : Nat → R) (l : List α) (P : α → R) (L : α → Nat → R) (n : Nat) :
    sumTo (fun r => mul (mul G (W r)) (total (l.map fun a => mul (P a) (L a r)))) n =
      mul G (total (l.map fun a => mul (P a) (sumTo (fun r => mul (W r) (L a r)) n))) := by
  have e : ∀ r, r < n → mul (mul G (W r)) (total (l.map fun a => mul (P a) (L a r))) =
      total (l.map fun a => mul G (mul (P a) (mul (W r) (L a r)))) := by
    intro r _
    rw [total_map_mul_left, mul_assoc, ← total_map_mul_left (W r)]
    congr 1
    apply total_map_congr
    intro a _
    ac_rfl
  rw [sumTo_congr n e, sumTo_total, ← total_map_mul_left]
  apply total_map_congr
  intro a _
  rw [sumTo_mul_left, sumTo_mul_left]

variable (u v : List R)

theorem lit_rounds (p' : Nat) (hp : p' < 2) (l : Lit) :
    sumTo (fun r => mul (roundW u r) (litVal u (22 + p') r l)) 24 = byRoundV u l := by
  cases l with
  | zero => exact sumTo_eq_zero _ fun r _ => mul_zero _
  | ones =>
    show _ = total ((List.range 24).map (roundW u))
    rw [total_range]
    exact sumTo_congr _ fun r _ => LawfulCommRing.mul_one _
  | rc =>
    show _ = total ((List.range 24).map fun r => mul (roundW u r) (bitsOn (rcAt 22 r) (u.take 6)))
    rw [total_range]
    refine sumTo_congr _ fun r _ => ?_
    show mul _ (bitsOn (rcAt (22 + p') r) _) = _
    rw [rcAt_dummy p' r hp]

theorem word_rounds (t : Read) :
    sumTo (fun r => mul (roundW u r) (wordR u v t r)) 24 = wordK u v t := by
  unfold wordR wordK
  generalize mul (mul (laneW v t.x) (portW v (decide (t.port = 1)))) (yW v t.y) = A
  generalize rotV u v t.rot = Rt
  rw [sumTo_congr 24 (g := fun r => mul (mul A Rt) (mul (roundW u r)
      (roundW v (if t.later then next r else r)))) (fun r _ => by ac_rfl), sumTo_mul_left]
  generalize t.later = b
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [total_range] <;> ac_rfl

end Sums

/-! ## The two sides as sums over ports, lanes and rounds -/

section Assembly
/-- **A table carried by the dummy gate bits**, summed port by port, lane by
lane and round by round. -/
theorem dummy_sum (two : ∀ x : R, add x x = zero) (u : List R) (hu : u.length = 20) (F : Nat → Nat → R) :
    mle (fun i => if dummyBit i then F (i / 64) (i % 64) else zero) u =
      sumTo (fun p' => sumTo (fun j => sumTo (fun r => mul (tab (u.drop 6) (lane (22 + p') r j))
        (mle (F (lane (22 + p') r j)) (u.take 6))) 24) 25) 2 := by
  show mle (fun i => if i / 64 ∈ dummyGates then F (i / 64) (i % 64) else zero) u = _
  conv => lhs; rw [← List.take_append_drop 6 u]
  rw [mle_onGates two dummyGates dummyGates_nodup F (u.take 6) (u.drop 6) (by simp [hu]) fun n hn => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
    rw [List.length_drop, hu]
    exact dummyGate_lt (List.mem_range.1 hk)]
  unfold dummyGates
  rw [List.map_map, total_range, show (1200 : Nat) = 24 * (25 * 2) from rfl, sumTo_mul_split,
    sumTo_mul_split]
  refine sumTo_congr _ fun p' hp => sumTo_congr _ fun j hj => sumTo_congr _ fun r hr => ?_
  show mul (tab _ (dummyGate (r + 24 * (j + 25 * p')))) (mle (F (dummyGate (r + 24 * (j + 25 * p')))) _) = _
  rw [dummyGate_split p' j r hp hj hr]

theorem dummyPorts_eq : dummyPorts = (List.range 2).map (22 + ·) := rfl

/-- The kernel's parts, port by port and lane by lane. -/
theorem naiveParts_sum (F : Place × List (Lit × List Read) → R) :
    total (naiveParts.map F) =
      sumTo (fun p' => sumTo (fun j => total ((decode (22 + p') 0 j).toList.map F)) 25) 2 := by
  unfold naiveParts
  rw [total_flatMap, dummyPorts_eq, List.map_map, total_range]
  refine sumTo_congr _ fun p' _ => ?_
  show total (((List.range 25).filterMap fun j => decode (22 + p') 0 j).map F) = _
  rw [filterMap_total, total_flatMap, total_range]

theorem dummy_lane_ok {p' j : Nat} (hp : p' < 2) (hj : j < 25) :
    lane (22 + p') 0 j < 16384 ∧ RowFits (roundRow (22 + p') 0 j) :=
  ⟨Nat.lt_trans (lane_lt (by omega) (by rw [roundsOf_dummy p' hp]; decide) hj) (by decide),
    roundRow_fits (by omega) (by rw [roundsOf_dummy p' hp]; decide) hj⟩

/-- **The dummy rounds' constant**, lane by lane, summed over the rounds. -/
theorem dummyConst_lanes (two : ∀ x : R, add x x = zero)
    (pub : List (BitVec 64)) (u : List R) (g : R) (hu : u.length = 20) :
    dummyConst pub u g = sumTo (fun p' => sumTo (fun j => total ((decode (22 + p') 0 j).toList.map
      fun x => mul (gateV u x.1) (total (x.2.zipIdx.map fun s =>
        mul (gPowV g s.2) (byRoundV u s.1.1))))) 25) 2 := by
  refine (dummy_sum two u hu fun n b => KC g (rowAt (projections pub) n) b).trans ?_
  refine sumTo_congr _ fun p' hp => sumTo_congr _ fun j hj => ?_
  obtain ⟨⟨g0, ss⟩, hx⟩ := regular_spec hp hj
  rw [hx 0 (by decide)]
  show _ = add _ zero
  rw [add_zero]
  have e : ∀ r, r < 24 → mul (tab (u.drop 6) (lane (22 + p') r j))
      (mle (KC g (rowAt (projections pub) (lane (22 + p') r j))) (u.take 6)) =
        mul (mul (gateV u g0) (roundW u r))
          (total (ss.zipIdx.map fun s => mul (gPowV g s.2) (litVal u (22 + p') r s.1.1))) := by
    intro r hr
    rw [rowAt_dummy _ p' r j hp hr hj, gate_dummy u hu (hx r hr), row_const_dummy two u hu g (hx r hr)]
  rw [sumTo_congr 24 e, round_sum]
  refine congrArg (mul _) (total_map_congr fun s _ => ?_)
  rw [lit_rounds u p' hp]

/-- **The dummy rounds' matrix**, lane by lane, summed over the rounds. -/
theorem dummyMatrix_lanes (two : ∀ x : R, add x x = zero)
    (pub : List (BitVec 64)) (u v : List R) (g : R) (hu : u.length = 20) (hv : v.length = 20) :
    dummyMatrix pub u g v = sumTo (fun p' => sumTo (fun j => total ((decode (22 + p') 0 j).toList.map
      fun x => mul (gateV u x.1) (total (x.2.zipIdx.map fun s =>
        mul (gPowV g s.2) (total (s.1.2.map (wordK u v))))))) 25) 2 := by
  have hV : (v.take 6).length = 6 := by simp [hv]
  have hS : (v.drop 6).length = 14 := by simp [hv]
  have step : ∀ i, mle (fun j => if dummyBit i then exitL pub g i j else zero) v =
      if dummyBit i then Kw g (v.take 6) (v.drop 6) (rowAt (projections pub) (i / 64)) (i % 64)
      else zero := by
    intro i
    by_cases h : dummyBit i
    · simp only [ite_eq_left h]
      have fits := rowAt_fits (projections pub) (i / 64)
      have hb : i % 64 < 64 := Nat.mod_lt _ (by decide)
      conv => lhs; rw [← List.take_append_drop 6 v]
      unfold exitL
      rw [mle_horner, mle_linBit two _ _ hV (fun x hx => by rw [hS]; exact fits.1 x hx) hb,
        mle_linBit two _ _ hV (fun x hx => by rw [hS]; exact fits.2.1 x hx) hb,
        mle_linBit two _ _ hV (fun x hx => by rw [hS]; exact fits.2.2 x hx) hb]
      rfl
    · simp only [ite_eq_right h]
      exact mle_const zero _
  have e1 : dummyMatrix pub u g v =
      mle (fun j => mle (fun i => if dummyBit i then exitL pub g i j else zero) u) v := rfl
  rw [e1, ← mle_swap (fun i j => if dummyBit i then exitL pub g i j else zero) u v,
    show (fun i => mle (fun j => if dummyBit i then exitL pub g i j else zero) v) = _ from funext step]
  refine (dummy_sum two u hu fun n b => Kw g (v.take 6) (v.drop 6) (rowAt (projections pub) n) b).trans ?_
  refine sumTo_congr _ fun p' hp => sumTo_congr _ fun j hj => ?_
  obtain ⟨⟨g0, ss⟩, hx⟩ := regular_spec hp hj
  rw [hx 0 (by decide)]
  show _ = add _ zero
  rw [add_zero]
  have e : ∀ r, r < 24 → mul (tab (u.drop 6) (lane (22 + p') r j))
      (mle (Kw g (v.take 6) (v.drop 6) (rowAt (projections pub) (lane (22 + p') r j))) (u.take 6)) =
        mul (mul (gateV u g0) (roundW u r))
          (total (ss.zipIdx.map fun s => mul (gPowV g s.2) (total (s.1.2.map fun t => wordR u v t r)))) := by
    intro r hr
    rw [rowAt_dummy _ p' r j hp hr hj, gate_dummy u hu (hx r hr),
      row_matrix_dummy two u v hu hv g (hx r hr)]
  rw [sumTo_congr 24 e, round_sum]
  refine congrArg (mul _) (total_map_congr fun s _ => congrArg (mul _) ?_)
  rw [sumTo_congr 24 (g := fun r => total (s.1.2.map fun t => mul (roundW u r) (wordR u v t r)))
    fun r _ => (total_map_mul_left _ _ _).symm, sumTo_total]
  exact total_map_congr fun t _ => word_rounds u v t

end Assembly

/-! ## The kernel's forms are the dummy rounds' share -/

section Main
/-- **The two forms of `kernelNaive` are the dummy round gates' constant and
matrix.** In every integral domain of characteristic two, at the kernel
inputs `kernelRegs u v g` of a gate point `u` (20 coordinates), a table point
`v` (20) and `gamma`, the first form of `kernelNaive` is `dummyConst` and the
second `dummyMatrix`: the round gates of ports 22 and 23 in
`P3ExitProgram.system basis pub`'s constant and in the extension of its
weights. -/
theorem kernelNaive_dummy (two : ∀ x : R, add x x = zero)
    (pub : List (BitVec 64)) (u v : List R) (g : R) (hu : u.length = 20) (hv : v.length = 20) :
    kernelNaive.1.eval (kernelVal (kernelRegs u v g)) = dummyConst pub u g ∧
      kernelNaive.2.eval (kernelVal (kernelRegs u v g)) = dummyMatrix pub u g v := by
  refine ⟨?_, ?_⟩
  · rw [naive_offset, eval_sum, List.map_map, naiveParts_sum, dummyConst_lanes two pub u g hu]
    refine sumTo_congr _ fun p' hp => sumTo_congr _ fun j hj => ?_
    obtain ⟨⟨g0, ss⟩, hx⟩ := regular_spec hp hj
    obtain ⟨hl, hf⟩ := dummy_lane_ok hp hj
    obtain ⟨⟨gx, gy⟩, -⟩ := decode_ok (hx 0 (by decide)) hl hf
    rw [hx 0 (by decide)]
    show add ((constF (g0, ss)).eval _) zero = add _ zero
    refine congrArg (add · zero) ?_
    show mul ((gateF g0).eval _) ((Form.sum _).eval _) = _
    rw [gateF_val u v g gx gy, eval_sum, List.map_map]
    refine congrArg (mul _) (total_map_congr fun s _ => ?_)
    show mul ((gPow s.2).eval _) ((byRoundF s.1.1).eval _) = _
    rw [gPow_val, byRound_val]
  · rw [naive_linear, eval_sum, List.map_map, naiveParts_sum, dummyMatrix_lanes two pub u v g hu hv]
    refine sumTo_congr _ fun p' hp => sumTo_congr _ fun j hj => ?_
    obtain ⟨⟨g0, ss⟩, hx⟩ := regular_spec hp hj
    obtain ⟨hl, hf⟩ := dummy_lane_ok hp hj
    obtain ⟨⟨gx, gy⟩, hr⟩ := decode_ok (hx 0 (by decide)) hl hf
    rw [hx 0 (by decide)]
    show add ((matF (g0, ss)).eval _) zero = add _ zero
    refine congrArg (add · zero) ?_
    show mul ((gateF g0).eval _) ((Form.sum _).eval _) = _
    rw [gateF_val u v g gx gy, eval_sum, List.map_map]
    refine congrArg (mul _) (total_map_congr fun s hs => ?_)
    show mul ((gPow s.2).eval _) ((Form.sum (s.1.2.map wordF)).eval _) = _
    rw [gPow_val, eval_sum, List.map_map]
    refine congrArg (mul _) (total_map_congr fun t ht => ?_)
    exact wordF_val u v g (hr s.1 (List.fst_mem_of_mem_zipIdx hs) t ht)

/-- **The extra kernel's two result registers hold the dummy round gates'
constant and matrix.** In every integral domain of characteristic two, when
`P3ExitRegular.extra` runs `kernel` on the inputs `kernelRegs u v g`, register
`kernel.offset` holds `dummyConst pub u g` and register `kernel.linearAt`
holds `dummyMatrix pub u g v`. That the EVM places `kernelRegs` in the input
registers is the EVM interpreter's statement. -/
theorem kernel_dummy (two : ∀ x : R, add x x = zero)
    (pub : List (BitVec 64)) (u v : List R) (g : R) (hu : u.length = 20) (hv : v.length = 20) :
    den kernelInputs kernelOps (kernelRegs u v g) kernel.offset = dummyConst pub u g ∧
      den kernelInputs kernelOps (kernelRegs u v g) kernel.linearAt = dummyMatrix pub u g v := by
  obtain ⟨h1, h2⟩ := kernel_at_point two u v g
  obtain ⟨e1, e2⟩ := kernelNaive_dummy two pub u v g hu hv
  exact ⟨h1.trans e1, h2.trans e2⟩

end Main

/-! ## What the kernel leaves to the round evaluator -/

section Split
/-- The dummy round gates are round gates. -/
theorem dummyBit_round {i : Nat} (h : dummyBit i) : ¬ exitBit i := by
  obtain ⟨k, hk, e⟩ := List.mem_map.1 (show i / 64 ∈ dummyGates from h)
  have hk := List.mem_range.1 hk
  have hl : dummyGate k < ordinaryAt :=
    lane_lt (p := 22 + k / 600) (r := k % 24) (j := k / 24 % 25) (by omega)
      (by rw [roundsOf_dummy _ (by omega)]; omega) (by omega)
  unfold exitBit
  rw [e] at hl
  omega

/-- `exitRoundConst` off the dummy round gates: what `P3ExitRegular`'s round
evaluator covers. -/
def regularConst (pub : List (BitVec 64)) (u : List R) (g : R) : R :=
  mle (fun i => if ¬ exitBit i ∧ ¬ dummyBit i then exitC pub g i else zero) u

/-- `exitRoundWeight` off the dummy round gates. -/
def regularWeight (pub : List (BitVec 64)) (u : List R) (g : R) (j : Nat) : R :=
  mle (fun i => if ¬ exitBit i ∧ ¬ dummyBit i then exitL pub g i j else zero) u

/-- `exitRoundMatrix` off the dummy round gates. -/
def regularMatrix (pub : List (BitVec 64)) (u : List R) (g : R) (w : List R) : R :=
  mle (regularWeight pub u g) w

theorem round_dummy_split (f : Nat → R) (u : List R) :
    mle (fun i => if ¬ exitBit i then f i else zero) u =
      add (mle (fun i => if ¬ exitBit i ∧ ¬ dummyBit i then f i else zero) u)
        (mle (fun i => if dummyBit i then f i else zero) u) := by
  rw [← mle_add]
  congr 1
  funext i
  by_cases hd : dummyBit i
  · have he := dummyBit_round hd
    simp only [he, hd, not_false_eq_true, not_true_eq_false, and_false, ite_true, ite_false, zero_add]
  · by_cases he : exitBit i <;>
      simp only [he, hd, not_false_eq_true, not_true_eq_false, and_true, ite_true, ite_false,
        add_zero]

/-- **The round gates' constant is the regular rounds' plus the dummy
rounds'.** -/
theorem round_const_split (pub : List (BitVec 64)) (u : List R) (g : R) :
    exitRoundConst pub u g = add (regularConst pub u g) (dummyConst pub u g) :=
  round_dummy_split _ u

/-- **The round gates' matrix is the regular rounds' plus the dummy
rounds'.** -/
theorem round_matrix_split (pub : List (BitVec 64)) (u : List R) (g : R) (w : List R) :
    exitRoundMatrix pub u g w = add (regularMatrix pub u g w) (dummyMatrix pub u g w) := by
  unfold exitRoundMatrix regularMatrix dummyMatrix
  rw [← mle_add]
  congr 1
  funext j
  exact round_dummy_split _ u

/-- **The two values the verifier's last check uses, with both ExitP tapes'
registers in them.** For the ExitP program of a statement, in every integral
domain of characteristic two, the constant is the regular rounds' constant
plus the extra kernel's register `offset` plus the ordinary tape's constant
register; the extension of the weights at the logical point (share
coordinate lowest, then the 20 table coordinates) is the regular rounds'
matrix plus the kernel's register `linearAt` plus the ordinary tape's matrix
register plus the masks' matrix. The regular rounds' parts are what
`P3ExitRegular`'s round evaluator computes. -/
theorem exit_close_kernel (two : ∀ x : R, add x x = zero)
    (basis : Nat → R) (u v : List R) (g e s : R) (pub : List (BitVec 64)) (hu : u.length = 20)
    (hv : v.length = 20) :
    (system basis pub).program.constant u g e =
        add (add (regularConst pub u g) (den kernelInputs kernelOps (kernelRegs u v g) kernel.offset))
          (den exitp.inputCount (program exitp).ops (exitInputs u v g pub) (program exitp).constant) ∧
      mle (dup ((system basis pub).program.weight u g e)).tab (s :: v) =
        add (add (add (regularMatrix pub u g v)
            (den kernelInputs kernelOps (kernelRegs u v g) kernel.linearAt))
          (den exitp.inputCount (program exitp).ops (exitInputs u v g pub) (program exitp).matrix))
          (exitMaskMatrix basis u g e v) := by
  obtain ⟨hc, hm⟩ := exit_close_values two basis u v g e s pub hu hv
  obtain ⟨kc, km⟩ := kernel_dummy two pub u v g hu hv
  rw [hc, hm, kc, km, round_const_split, round_matrix_split]
  exact ⟨rfl, rfl⟩

end Split

end Dreggference.Evm.P3ExitTape

open Dreggference.Evm.P3ExitTape in
#assert_std_axioms dummyGates_nodup rowAt_dummy mle_termW_rot row_const_dummy row_matrix_dummy
  gate_dummy rotation_rotOp decode_dummy regular_spec decode_ok kernelNaive_eq gateF_val wordF_val round_sum dummy_sum
  dummyConst_lanes dummyMatrix_lanes kernelNaive_dummy kernel_dummy round_const_split round_matrix_split
  exit_close_kernel

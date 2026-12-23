-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.Lane

/-!
# Numbers of several words in a region

A number is a list of wires, its lowest word first (`val`). `mulL`, `addL` and `subL` are the schoolbook operations with a word
carried from place to place, each proved once, by induction on the list, to be the operation on `Nat`: nothing is lost at the top,
because the last carry is a word of the result (`mulL`) or is returned (`addL`, `subL`).
-/

namespace PanZk.Zkvm.ProofFission.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- `2 ^ 64`. -/
def B : Nat := 18446744073709551616

/-- The number the words `l` write, lowest first. -/
def valN : List Word → Nat
  | [] => 0
  | x :: l => x.toNat + 18446744073709551616 * valN l

def val (V : Nat → Word) (l : List (W .u64)) : Nat := valN (l.map fun w => V w.id)

/-- The wires are defined before `n`. -/
def Below (l : List (W .u64)) (n : Nat) : Prop := ∀ w ∈ l, w.id < n

/-- `a * x + c`: a word more than `x` has. -/
def mulL (zero one a : W .u64) : List (W .u64) → W .u64 → SemM (List (W .u64))
  | [], c => pure [c]
  | x :: xs, c => do
    let p ← mulW a x
    let s ← p.1 +w c
    let k ← s <w c
    let kw ← muxW k one zero
    let c' ← p.2 +w kw
    let r ← mulL zero one a xs c'
    pure (s :: r)

/-- `x + y + c`, and the carry out. -/
def addL (zero one : W .u64) : List (W .u64) → List (W .u64) → W .u64 → SemM (List (W .u64) × W .u64)
  | x :: xs, y :: ys, c => do
    let s ← x +w y
    let k₁ ← s <w x
    let t ← s +w c
    let k₂ ← t <w c
    let k ← k₁ ||w k₂
    let c' ← muxW k one zero
    let r ← addL zero one xs ys c'
    pure (t :: r.1, r.2)
  | _, _, c => pure ([], c)

/-- `x - y - c`, and the borrow out. -/
def subL (zero one : W .u64) : List (W .u64) → List (W .u64) → W .u64 → SemM (List (W .u64) × W .u64)
  | x :: xs, y :: ys, c => do
    let s ← x -w y
    let k₁ ← x <w y
    let t ← s -w c
    let k₂ ← s <w c
    let k ← k₁ ||w k₂
    let c' ← muxW k one zero
    let r ← subL zero one xs ys c'
    pure (t :: r.1, r.2)
  | _, _, c => pure ([], c)

/-- `x` or `y`, word by word. -/
def muxL (c : W .mask) : List (W .u64) → List (W .u64) → SemM (List (W .u64))
  | x :: xs, y :: ys => do
    let z ← muxW c x y
    let r ← muxL c xs ys
    pure (z :: r)
  | _, _ => pure []

/-- `1` when `x < y`. -/
def ltL (zero one : W .u64) (x y : List (W .u64)) : SemM (W .mask) := do
  let r ← subL zero one x y zero
  neZeroW r.2

theorem Below.mono {l : List (W .u64)} {n m : Nat} (h : Below l n) (le : n ≤ m) : Below l m := fun w hw => Nat.lt_of_lt_of_le (h w hw) le
theorem Below.nil {n : Nat} : Below [] n := fun _ h => absurd h List.not_mem_nil
theorem Below.cons {x : W .u64} {l : List (W .u64)} {n : Nat} (hx : x.id < n) (hl : Below l n) : Below (x :: l) n :=
  List.forall_mem_cons.2 ⟨hx, hl⟩
theorem Below.head {x : W .u64} {l : List (W .u64)} {n : Nat} (h : Below (x :: l) n) : x.id < n := h x List.mem_cons_self
theorem Below.tail {x : W .u64} {l : List (W .u64)} {n : Nat} (h : Below (x :: l) n) : Below l n := fun w hw => h w (List.mem_cons_of_mem _ hw)

theorem valN_lt : ∀ l : List Word, valN l < 18446744073709551616 ^ l.length
  | [] => by simp [valN]
  | x :: l => by
    have ih := valN_lt l
    have := x.isLt
    rw [valN, List.length_cons, Nat.pow_succ]
    generalize 18446744073709551616 ^ l.length = p at *
    omega

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask}

theorem maskOf_or_val (x y : Bool) : maskOf x ||| maskOf y = maskOf (x || y) := by revert x y; decide
theorem maskOf_and_val' (x y : Bool) : maskOf x &&& maskOf y = maskOf (x && y) := by revert x y; decide

/-- `1` or `0`. -/
def bit (b : Bool) : Word := if b then 1#64 else 0#64
theorem bit_toNat (b : Bool) : (bit b).toNat = if b then 1 else 0 := by cases b <;> rfl

private theorem ofN (m : Nat) : (BitVec.ofNat 64 m).toNat = m % 18446744073709551616 := BitVec.toNat_ofNat m 64

/-- One place of a product. -/
theorem mul_place {a x c s c' : Word} (hs : s = low a x + c) (hc : c' = high a x + bit (decide (s.toNat < c.toNat))) :
    s.toNat + 18446744073709551616 * c'.toNat = a.toNat * x.toNat + c.toNat := by
  have top : a.toNat * x.toNat ≤ 18446744073709551615 * 18446744073709551615 :=
    Nat.mul_le_mul (by have := a.isLt; omega) (by have := x.isLt; omega)
  have := c.isLt
  have hs' := congrArg BitVec.toNat hs
  have hc' := congrArg BitVec.toNat hc
  unfold low high at *
  rw [BitVec.toNat_add, ofN] at hs' hc'
  rw [bit_toNat] at hc'
  generalize a.toNat * x.toNat = p at *
  simp only [decide_eq_true_eq] at hc'
  split at hc' <;> omega

theorem add_place {x y c s t : Word} (hs : s = x + y) (ht : t = s + c) (hc : c.toNat ≤ 1) :
    t.toNat + 18446744073709551616 * (bit (decide (s.toNat < x.toNat) || decide (t.toNat < c.toNat))).toNat = x.toNat + y.toNat + c.toNat := by
  have := x.isLt; have := y.isLt
  have hs := congrArg BitVec.toNat hs
  have ht := congrArg BitVec.toNat ht
  rw [BitVec.toNat_add] at hs ht
  rw [bit_toNat]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split <;> omega

theorem sub_place {x y c s t : Word} (hs : s = x - y) (ht : t = s - c) (hc : c.toNat ≤ 1) :
    x.toNat + 18446744073709551616 * (bit (decide (x.toNat < y.toNat) || decide (s.toNat < c.toNat))).toNat = y.toNat + c.toNat + t.toNat := by
  have := x.isLt; have := y.isLt
  have hs := congrArg BitVec.toNat hs
  have ht := congrArg BitVec.toNat ht
  rw [BitVec.toNat_sub] at hs ht
  rw [bit_toNat]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split <;> omega

theorem mulL_bwp {zero one a : W .u64} (z : V zero.id = 0#64) (o : V one.id = 1#64) : ∀ (xs : List (W .u64)) {c : W .u64} {n : Nat} {es : ESt},
    zero.id < n → one.id < n → a.id < n → Below xs n → c.id < n →
    SemBWP mem sponge CallOk V g true n es (mulL zero one a xs c) (fun r n' _ => n ≤ n' ∧ Below r n' ∧ r.length = xs.length + 1 ∧
      val V r = (V a.id).toNat * val V xs + (V c.id).toNat)
  | [], c, n, es, _, _, _, _, hc => .pure fun _ _ _ => ⟨Nat.le_refl _, .cons hc .nil, rfl, by simp [val, valN]⟩
  | x :: xs, c, n, es, hz, ho, ha, hx, hc => by
    have hx₁ := hx.head
    have hx₂ := hx.tail
    unfold mulL
    refine (SemBWP.of_semWP (wp_mulW ha hx₁)).step ?_
    intro p _ _ _ ⟨_, ⟨_, _⟩, p₁, p₂⟩
    bstep s e1
    bone (wp_ltW (by wlt) (by wlt)) with k e2
    bstep kw e3
    bstep c' e4
    refine (mulL_bwp z o xs (by omega) (by omega) (by omega) (hx₂.mono (by omega)) (by omega)).step ?_
    intro r _ _ _ ⟨_, hr, len, hv⟩
    refine .pure fun _ _ _ => ⟨by omega, .cons (by omega) hr, by simp [len], ?_⟩
    rw [p₁] at e1
    rw [e2, maskOf_getLsbD_zero, o, z] at e3
    rw [p₂, e3] at e4
    have := mul_place e1 e4
    simp only [val, List.map_cons, valN] at hv ⊢
    rw [hv, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (V a.id).toNat]
    omega

theorem addL_bwp {zero one : W .u64} (z : V zero.id = 0#64) (o : V one.id = 1#64) : ∀ (xs ys : List (W .u64)) {c : W .u64} {n : Nat} {es : ESt},
    zero.id < n → one.id < n → Below xs n → Below ys n → c.id < n → (V c.id).toNat ≤ 1 → xs.length = ys.length →
    SemBWP mem sponge CallOk V g true n es (addL zero one xs ys c) (fun r n' _ => n ≤ n' ∧ (Below r.1 n' ∧ r.2.id < n') ∧
      r.1.length = xs.length ∧ (V r.2.id).toNat ≤ 1 ∧
      val V r.1 + 18446744073709551616 ^ xs.length * (V r.2.id).toNat = val V xs + val V ys + (V c.id).toNat)
  | [], [], c, n, es, _, _, _, _, hc, h1, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, ⟨.nil, hc⟩, rfl, h1, by simp [val, valN]⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, h => by simp at h
  | x :: xs, y :: ys, c, n, es, hz, ho, hx, hy, hc, h1, len => by
    have hx₁ := hx.head
    have hx₂ := hx.tail
    have hy₁ := hy.head
    have hy₂ := hy.tail
    unfold addL
    bstep s e1
    bone (wp_ltW (by wlt) (by wlt)) with k₁ e2
    bstep t e3
    bone (wp_ltW (by wlt) (by wlt)) with k₂ e4
    bstep k e5
    bstep c' e6
    rw [e5, e4, e2, maskOf_or_val, maskOf_getLsbD_zero, o, z] at e6
    have e6 : V c'.id = bit _ := e6
    refine (addL_bwp z o xs ys (by omega) (by omega) (hx₂.mono (by omega)) (hy₂.mono (by omega)) (by omega)
      (by rw [e6, bit_toNat]; split <;> omega) (by simpa using len)).step ?_
    intro r _ _ _ ⟨_, ⟨hr, hb⟩, len', hb', hv⟩
    refine .pure fun _ _ _ => ⟨by omega, ⟨.cons (by omega) hr, hb⟩, by simp [len'], hb', ?_⟩
    have := add_place e1 e3 h1
    rw [← e6] at this
    simp only [val, List.map_cons, valN, List.length_cons, Nat.pow_succ] at hv ⊢
    rw [Nat.mul_comm _ 18446744073709551616, Nat.mul_assoc]
    omega

theorem subL_bwp {zero one : W .u64} (z : V zero.id = 0#64) (o : V one.id = 1#64) : ∀ (xs ys : List (W .u64)) {c : W .u64} {n : Nat} {es : ESt},
    zero.id < n → one.id < n → Below xs n → Below ys n → c.id < n → (V c.id).toNat ≤ 1 → xs.length = ys.length →
    SemBWP mem sponge CallOk V g true n es (subL zero one xs ys c) (fun r n' _ => n ≤ n' ∧ (Below r.1 n' ∧ r.2.id < n') ∧
      r.1.length = xs.length ∧ (V r.2.id).toNat ≤ 1 ∧
      val V xs + 18446744073709551616 ^ xs.length * (V r.2.id).toNat = val V ys + (V c.id).toNat + val V r.1)
  | [], [], c, n, es, _, _, _, _, hc, h1, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, ⟨.nil, hc⟩, rfl, h1, by simp [val, valN]⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, h => by simp at h
  | x :: xs, y :: ys, c, n, es, hz, ho, hx, hy, hc, h1, len => by
    have hx₁ := hx.head
    have hx₂ := hx.tail
    have hy₁ := hy.head
    have hy₂ := hy.tail
    unfold subL
    bstep s e1
    bone (wp_ltW (by wlt) (by wlt)) with k₁ e2
    bstep t e3
    bone (wp_ltW (by wlt) (by wlt)) with k₂ e4
    bstep k e5
    bstep c' e6
    rw [e5, e4, e2, maskOf_or_val, maskOf_getLsbD_zero, o, z] at e6
    have e6 : V c'.id = bit _ := e6
    refine (subL_bwp z o xs ys (by omega) (by omega) (hx₂.mono (by omega)) (hy₂.mono (by omega)) (by omega)
      (by rw [e6, bit_toNat]; split <;> omega) (by simpa using len)).step ?_
    intro r _ _ _ ⟨_, ⟨hr, hb⟩, len', hb', hv⟩
    refine .pure fun _ _ _ => ⟨by omega, ⟨.cons (by omega) hr, hb⟩, by simp [len'], hb', ?_⟩
    have := sub_place e1 e3 h1
    rw [← e6] at this
    simp only [val, List.map_cons, valN, List.length_cons, Nat.pow_succ] at hv ⊢
    rw [Nat.mul_comm _ 18446744073709551616, Nat.mul_assoc]
    omega

theorem muxL_bwp {c : W .mask} : ∀ (xs ys : List (W .u64)) {n : Nat} {es : ESt}, c.id < n → Below xs n → Below ys n → xs.length = ys.length →
    SemBWP mem sponge CallOk V g true n es (muxL c xs ys) (fun r n' _ => n ≤ n' ∧ Below r n' ∧ r.length = xs.length ∧
      r.map (fun w => V w.id) = if (V c.id).getLsbD 0 then xs.map (fun w => V w.id) else ys.map (fun w => V w.id))
  | [], [], n, es, _, _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, .nil, rfl, by simp⟩
  | [], _ :: _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | x :: xs, y :: ys, n, es, hc, hx, hy, len => by
    have hx₁ := hx.head
    have hy₁ := hy.head
    have hx₂ := hx.tail
    have hy₂ := hy.tail
    unfold muxL
    bstep w e1
    refine (muxL_bwp xs ys (by omega) (hx₂.mono (by omega)) (hy₂.mono (by omega)) (by simpa using len)).step ?_
    intro r _ _ _ ⟨_, hr, len', hv⟩
    refine .pure fun _ _ _ => ⟨by omega, .cons (by omega) hr, by simp [len'], ?_⟩
    rw [List.map_cons, hv, e1]
    split <;> rfl

theorem muxL_val {c : W .mask} {r xs ys : List (W .u64)} {b : Bool} (hb : (V c.id).getLsbD 0 = b)
    (h : r.map (fun w => V w.id) = if (V c.id).getLsbD 0 then xs.map (fun w => V w.id) else ys.map (fun w => V w.id)) :
    val V r = if b then val V xs else val V ys := by
  subst hb
  simp only [val, h]; split <;> rfl

theorem val_lt (l : List (W .u64)) : val V l < 18446744073709551616 ^ l.length := by
  have := valN_lt (l.map fun w => V w.id)
  rwa [List.length_map] at this

theorem ltL_bwp {zero one : W .u64} (z : V zero.id = 0#64) (o : V one.id = 1#64) {xs ys : List (W .u64)} {n : Nat} {es : ESt}
    (hz : zero.id < n) (ho : one.id < n) (hx : Below xs n) (hy : Below ys n) (len : xs.length = ys.length) :
    SemBWP mem sponge CallOk V g true n es (ltL zero one xs ys) (fun r n' _ => n ≤ n' ∧ r.id < n' ∧
      V r.id = maskOf (decide (val V xs < val V ys))) := by
  unfold ltL
  refine (subL_bwp z o xs ys hz ho hx hy hz (by rw [z]; decide) len).step ?_
  intro r _ _ _ ⟨_, ⟨_, _⟩, len', hb, hv⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by wlt))).weaken ?_
  intro m _ _ _ ⟨_, _, _, h⟩
  refine ⟨by omega, by omega, ?_⟩
  rw [h]
  congr 1
  have lx := val_lt (V := V) xs
  have ly := val_lt (V := V) ys
  have lr := val_lt (V := V) r.1
  rw [len'] at lr
  rw [← len] at ly
  rw [z] at hv
  have e0 : (V r.2.id = 0#64) ↔ (V r.2.id).toNat = 0 := by rw [← BitVec.toNat_inj]; rfl
  have zz : (0#64 : Word).toNat = 0 := rfl
  rw [zz] at hv
  simp only [ne_eq, e0]
  generalize 18446744073709551616 ^ xs.length = p at *
  rcases (show (V r.2.id).toNat = 0 ∨ (V r.2.id).toNat = 1 by omega) with q | q <;> rw [q] at hv ⊢ <;> simp <;> omega

/-- Words that are zero at the top can be left out. -/
theorem valN_take : ∀ {k : Nat} {l : List Word}, valN l < 18446744073709551616 ^ k → valN (l.take k) = valN l
  | _, [], _ => by simp
  | 0, x :: l, h => by
    simp only [Nat.pow_zero, valN] at h
    simp only [List.take_zero, valN]; omega
  | k + 1, x :: l, h => by
    rw [Nat.pow_succ] at h
    simp only [valN] at h
    have := x.isLt
    simp only [List.take_succ_cons, valN]
    rw [valN_take (k := k) (l := l) (by omega)]

theorem val_take {k : Nat} {l : List (W .u64)} (h : val V l < 18446744073709551616 ^ k) : val V (l.take k) = val V l := by
  unfold val at *; rw [List.map_take]; exact valN_take h
end

#assert_std_axioms mulL_bwp addL_bwp subL_bwp muxL_bwp ltL_bwp val_take

end PanZk.Zkvm.ProofFission.Book

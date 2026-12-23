-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfChiplets
import PanZk.Zkvm.SbpfWordSem

/-!
# `PanZk.Zkvm.SbpfChipletSound.Common`: what the pieces every family shares compute

Rules for the verification-condition generator of `SemDsl`, one per shared piece of
`SbpfChiplets`: a flag (`wp_flagW`), an operand (`wp_pickW`), a register write (`wp_patchW`) and
the step to the next slot (`wp_goW`, `wp_retireW`).
-/

namespace PanZk.Zkvm.SbpfChipletSound

open PanZk.Zkvm.SbpfChiplets
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SbpfZkExec

set_option autoImplicit false

theorem wp_sarW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a : W .u64} {s : UInt8} (ha : a.id < n) :
    SemWP V g gVal n es (sarW a s) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = (ShiftOp.sar s).eval (V a.id)) := ⟨by
  intro hlen _ _ hAg _
  change Agree V (es.push ((ShiftOp.sar s).eval (es.v a.id))) at hAg
  have hlen' : (es.push ((ShiftOp.sar s).eval (es.v a.id))).vals.length = n + 1 := by
    simp [ESt.push, ESt.pushAll, hlen]
  have hv : V n = (ShiftOp.sar s).eval (es.v a.id) := by
    rw [hAg n (by omega)]; simp [ESt.push, ESt.pushAll, ESt.v, ← hlen]
  have ha' : V a.id = es.v a.id := by
    rw [hAg a.id (by omega)]
    simp [ESt.push, ESt.pushAll, ESt.v, List.getElem?_append_left (hlen ▸ ha)]
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, by rw [ha']; exact hv⟩⟩

theorem maskOf_bit (b : Bool) (i : Nat) (hi : i < 64) : (maskOf b).getLsbD i = b := by
  cases b
  · simp [maskOf]
  · show (BitVec.allOnes 64).getLsbD i = true
    rw [BitVec.getLsbD_allOnes]; simpa using hi

theorem wp_flagW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {d : W .u64} {k : Nat} (hk : k < 64) (hd : d.id < n) :
    SemWP V g gVal n es (flagW d k) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = maskOf ((V d.id).getLsbD k)) := by
  unfold flagW
  refine (wp_shlW hd).step ?_
  intro t n1 e1 _ ⟨h1, h2, h3, h4⟩
  refine (wp_sarW h2).step ?_
  intro m n2 e2 _ ⟨g1, g2, g3, g4⟩
  refine SemWP.pure fun _ _ _ => ⟨by omega, g2, g3.trans h3, ?_⟩
  rw [g4, h4]
  have hs : (UInt8.ofNat (63 - k)).toNat = 63 - k := by simp; omega
  rw [hs]
  show (V d.id <<< (63 - k)).sshiftRight 63 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [maskOf_bit _ _ hi, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_shiftLeft]
  have h1 : ¬ 64 ≤ i := by omega
  by_cases h0 : i = 0
  · subst h0
    simp [show ¬ (63 < 63 - k) by omega, show 63 - (63 - k) = k by omega]
  · simp [h1, show ¬ (63 + i < 64) by omega, show ¬ (63 < 63 - k) by omega, show 63 - (63 - k) = k by omega]

theorem wp_idxBits {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {d : W .u64} {at_ : Nat} (ha : at_ + 4 ≤ 64) (hd : d.id < n) :
    SemWP V g gVal n es (idxBits d at_) (fun bits n' es' =>
      n < n' ∧ bits.length = 4 ∧ (∀ i, (bits.getD i ⟨0⟩).id < n') ∧ es'.log = es.log ∧
      ∀ i < 4, V (bits.getD i ⟨0⟩).id = maskOf ((V d.id).getLsbD (at_ + i))) := by
  unfold idxBits
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.mapM_cons, List.mapM_nil, sem_bind_assoc, sem_pure_bind]
  refine (wp_flagW (by omega) hd).step ?_
  intro w0 n0 e0 _ ⟨a0, b0, c0, v0⟩
  refine (wp_flagW (by omega) (by omega)).step ?_
  intro w1 n1 e1 _ ⟨a1, b1, c1, v1⟩
  refine (wp_flagW (by omega) (by omega)).step ?_
  intro w2 n2 e2 _ ⟨a2, b2, c2, v2⟩
  refine (wp_flagW (by omega) (by omega)).step ?_
  intro w3 n3 e3 _ ⟨a3, b3, c3, v3⟩
  refine SemWP.pure fun _ _ _ => ⟨by omega, rfl, ?_, by rw [c3, c2, c1, c0], ?_⟩
  · intro i
    match i with
    | 0 | 1 | 2 | 3 => simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
    | _ + 4 => simp only [List.getD_cons_succ, List.getD_nil]; omega
  · intro i hi
    match i, hi with
    | 0, _ => exact v0
    | 1, _ => exact v1
    | 2, _ => exact v2
    | 3, _ => exact v3

/-- Entry `b3 b2 b1 b0` of a table of twelve, as `pickW` selects it. -/
def pickVal (v : Nat → BitVec 64) (b : Nat → Bool) : BitVec 64 :=
  let l1 := fun i => if b 0 then v (2 * i + 1) else v (2 * i)
  let l2 := fun i => if b 1 then l1 (2 * i + 1) else l1 (2 * i)
  if b 3 then l2 2 else if b 2 then l2 1 else l2 0

theorem pickVal_eq (v : Nat → BitVec 64) {k : Nat} (hk : k ≤ 11) : pickVal v (fun i => k.testBit i) = v k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

/-- The operand table of a state: `r0..r10`, then `imm`. -/
def operand (V : Nat → BitVec 64) (st : SbpfChiplets.St) (i : Nat) : BitVec 64 :=
  V ((st.regs ++ [st.imm]).getD i st.imm).id

theorem wp_pickW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {st : SbpfChiplets.St} {bits : List (W .mask)}
    (hr : ∀ i, ((st.regs ++ [st.imm]).getD i st.imm).id < n) (hb : ∀ i, (bits.getD i ⟨0⟩).id < n) :
    SemWP V g gVal n es (pickW st bits) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧
      V w.id = pickVal (operand V st) (fun i => (V (bits.getD i ⟨0⟩).id).getLsbD 0)) := by
  unfold pickW
  simp only [show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl, show List.range 3 = [0, 1, 2] from rfl,
    List.mapM_cons, List.mapM_nil, sem_bind_assoc, sem_pure_bind]
  refine (wp_muxW (hb 0) (hr 1) (hr 0)).step ?_
  intro a0 n0 e0 _ ⟨p0, q0, l0, v0⟩
  have hr' := fun i => Nat.lt_trans (hr i) p0; have hb' := fun i => Nat.lt_trans (hb i) p0
  refine (wp_muxW (hb' 0) (hr' 3) (hr' 2)).step ?_
  intro a1 n1 e1 _ ⟨p1, q1, l1, v1⟩
  have hr' := fun i => Nat.lt_trans (hr' i) p1; have hb' := fun i => Nat.lt_trans (hb' i) p1
  refine (wp_muxW (hb' 0) (hr' 5) (hr' 4)).step ?_
  intro a2 n2 e2 _ ⟨p2, q2, l2, v2⟩
  have hr' := fun i => Nat.lt_trans (hr' i) p2; have hb' := fun i => Nat.lt_trans (hb' i) p2
  refine (wp_muxW (hb' 0) (hr' 7) (hr' 6)).step ?_
  intro a3 n3 e3 _ ⟨p3, q3, l3, v3⟩
  have hr' := fun i => Nat.lt_trans (hr' i) p3; have hb' := fun i => Nat.lt_trans (hb' i) p3
  refine (wp_muxW (hb' 0) (hr' 9) (hr' 8)).step ?_
  intro a4 n4 e4 _ ⟨p4, q4, l4, v4⟩
  have hr' := fun i => Nat.lt_trans (hr' i) p4; have hb' := fun i => Nat.lt_trans (hb' i) p4
  refine (wp_muxW (hb' 0) (hr' 11) (hr' 10)).step ?_
  intro a5 n5 e5 _ ⟨p5, q5, l5, v5⟩
  have hb' := fun i => Nat.lt_trans (hb' i) p5
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd]
  refine (wp_muxW (hb' 1) (by omega) (by omega)).step ?_
  intro b0 n6 e6 _ ⟨p6, q6, l6, v6⟩
  have hb' := fun i => Nat.lt_trans (hb' i) p6
  refine (wp_muxW (hb' 1) (by omega) (by omega)).step ?_
  intro b1 n7 e7 _ ⟨p7, q7, l7, v7⟩
  have hb' := fun i => Nat.lt_trans (hb' i) p7
  refine (wp_muxW (hb' 1) (by omega) (by omega)).step ?_
  intro b2 n8 e8 _ ⟨p8, q8, l8, v8⟩
  have hb' := fun i => Nat.lt_trans (hb' i) p8
  refine (wp_muxW (hb' 2) (by omega) (by omega)).step ?_
  intro c0 n9 e9 _ ⟨p9, q9, l9, v9⟩
  have hb' := fun i => Nat.lt_trans (hb' i) p9
  refine (wp_muxW (hb' 3) (by omega) (by omega)).weaken ?_
  intro w n10 e10 _ ⟨p10, q10, l10, v10⟩
  refine ⟨by omega, q10, by rw [l10, l9, l8, l7, l6, l5, l4, l3, l2, l1, l0], ?_⟩
  rw [v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0]
  rfl

theorem mask_and (b : Bool) (x : BitVec 64) : maskOf b &&& x = if b then x else 0#64 := by
  cases b
  · exact BitVec.zero_and
  · exact BitVec.allOnes_and

/-- `patchW`'s register `i`, from the old registers, the difference and the four index bits. -/
def patchVal (r : Nat → BitVec 64) (x : BitVec 64) (b : Nat → Bool) (i : Nat) : BitVec 64 :=
  let hi := fun (m : Bool) (y : BitVec 64) => if m then y else 0#64
  let lo := fun (m : Bool) (y : BitVec 64) => y ^^^ hi m y
  let q0 := lo (b 3) x; let q8 := hi (b 3) x
  let q4 := hi (b 2) q0; let q0 := lo (b 2) q0
  let q2 := hi (b 1) q0; let q0 := lo (b 1) q0
  let q6 := hi (b 1) q4; let q4 := lo (b 1) q4
  let q10 := hi (b 1) q8; let q8 := lo (b 1) q8
  let odd := fun q i => if b 0 then r (i + 1) ^^^ q else r (i + 1)
  let even := fun q i => (r i ^^^ q) ^^^ (odd q i ^^^ r (i + 1))
  match i with
  | 0 => even q0 0 | 1 => odd q0 0 | 2 => even q2 2 | 3 => odd q2 2 | 4 => even q4 4 | 5 => odd q4 4
  | 6 => even q6 6 | 7 => odd q6 6 | 8 => even q8 8 | 9 => odd q8 8 | _ => r 10 ^^^ q10

theorem patchVal_eq (r : Nat → BitVec 64) (x : BitVec 64) {k i : Nat} (hk : k ≤ 10) (hi : i ≤ 10) :
    patchVal r x (fun j => k.testBit j) i = if i = k then r i ^^^ x else r i := by
  have hx : ∀ y : BitVec 64, y ^^^ y = 0#64 := fun _ => BitVec.xor_self
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  have hc : ∀ a y : BitVec 64, (a ^^^ y) ^^^ a = y := fun a y => by
    rw [BitVec.xor_comm a y, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have hd : ∀ a y : BitVec 64, (a ^^^ y) ^^^ y = a := fun a y => by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rcases hk' with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    rcases hi' with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp [patchVal, Nat.testBit, hc, hd]

/-- XORing the difference into the operand's own register writes the new value there. -/
theorem patch_write (r : Nat → BitVec 64) (v : BitVec 64) {k i : Nat} :
    (if i = k then r i ^^^ (v ^^^ r k) else r i) = if i = k then v else r i := by
  split
  · rename_i h; subst h
    rw [BitVec.xor_comm v, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · rfl

private theorem wp_split {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {m : W .mask} {x : W .u64} {b : Bool} (hm : m.id < n) (hx : x.id < n) (hv : V m.id = maskOf b) :
    SemWP V g gVal n es (do let hi ← andW ⟨m.id⟩ x; let lo ← xorW x hi; return (lo, hi)) (fun p n' es' =>
      n < n' ∧ p.1.id < n' ∧ p.2.id < n' ∧ es'.log = es.log ∧
      V p.1.id = V x.id ^^^ (if b then V x.id else 0#64) ∧ V p.2.id = if b then V x.id else 0#64) := by
  refine (wp_andW (a := (⟨m.id⟩ : W .u64)) (b := x) hm hx).step ?_
  intro h n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_xorW (by omega) b1).step ?_
  intro l n2 e2 _ ⟨a2, b2, l2, v2⟩
  have hh : V h.id = if b then V x.id else 0#64 := by rw [v1, hv, mask_and]
  exact SemWP.pure fun _ _ _ => ⟨by omega, b2, by dsimp only; omega, l2.trans l1, by rw [v2, hh], hh⟩

private theorem wp_pair {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {β : Type}
    {m : W .mask} {r0 r1 q : W .u64} {b : Bool} {k : W .u64 → W .u64 → SemM β} {Goal : β → Nat → ESt → Prop}
    (hm : m.id < n) (h0 : r0.id < n) (h1 : r1.id < n) (hq : q.id < n) (hv : V m.id = maskOf b)
    (hk : ∀ (odd even : W .u64) (n' : Nat) (es' : ESt), n < n' → odd.id < n' → even.id < n' → es'.log = es.log →
      V odd.id = (if b then V r1.id ^^^ V q.id else V r1.id) →
      V even.id = (V r0.id ^^^ V q.id) ^^^ ((if b then V r1.id ^^^ V q.id else V r1.id) ^^^ V r1.id) →
      SemWP V g gVal n' es' (k odd even) Goal) :
    SemWP V g gVal n es (do
      let a ← xorW r1 q
      let odd ← muxW m a r1
      let moved ← xorW odd r1
      let c ← xorW r0 q
      let even ← xorW c moved
      k odd even) Goal := by
  refine (wp_xorW h1 hq).step ?_
  intro a n1 e1 _ ⟨a1, b1, l1, v1⟩
  refine (wp_muxW (by omega) b1 (by omega)).step ?_
  intro o n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_xorW b2 (by omega)).step ?_
  intro mv n3 e3 _ ⟨a3, b3, l3, v3⟩
  refine (wp_xorW (by omega) (by omega)).step ?_
  intro c n4 e4 _ ⟨a4, b4, l4, v4⟩
  refine (wp_xorW b4 (by omega)).step ?_
  intro ev n5 e5 _ ⟨a5, b5, l5, v5⟩
  have ho : V o.id = if b then V r1.id ^^^ V q.id else V r1.id := by
    rw [v2, hv, maskOf_getLsbD_zero, v1]
  exact hk o ev n5 e5 (by omega) (by omega) b5 (by rw [l5, l4, l3, l2, l1]) ho (by rw [v5, v4, v3, ho])

/-- The register file after a write. -/
theorem wp_patchW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {regs : List (W .u64)} {bits : List (W .mask)} {delta : W .u64} {b : Nat → Bool}
    (hr : ∀ i, (regs.getD i delta).id < n) (hb : ∀ i, (bits.getD i ⟨0⟩).id < n) (hd : delta.id < n)
    (hv : ∀ i < 4, V (bits.getD i ⟨0⟩).id = maskOf (b i)) :
    SemWP V g gVal n es (patchW regs bits delta) (fun out n' es' =>
      n < n' ∧ out.length = 11 ∧ (∀ w ∈ out, w.id < n') ∧ es'.log = es.log ∧
      out.map (fun w => V w.id) =
        (List.range 11).map (patchVal (fun i => V (regs.getD i delta).id) (V delta.id) b)) := by
  unfold patchW
  dsimp only
  refine (wp_split (hb 3) hd (hv 3 (by decide))).step ?_
  intro ⟨q0, q8⟩ n1 e1 _ ⟨a1, x1, y1, l1, v1, w1⟩
  have hb1 := fun i => Nat.lt_trans (hb i) a1
  dsimp only at x1 y1 v1 w1 ⊢
  refine (wp_split (hb1 2) x1 (hv 2 (by decide))).step ?_
  intro ⟨q0', q4⟩ n2 e2 _ ⟨a2, x2, y2, l2, v2, w2⟩
  have hb2 := fun i => Nat.lt_trans (hb1 i) a2
  dsimp only at x2 y2 v2 w2 ⊢
  refine (wp_split (hb2 1) x2 (hv 1 (by decide))).step ?_
  intro ⟨p0, p2⟩ n3 e3 _ ⟨a3, x3, y3, l3, v3, w3⟩
  have hb3 := fun i => Nat.lt_trans (hb2 i) a3
  dsimp only at x3 y3 v3 w3 ⊢
  refine (wp_split (hb3 1) (Nat.lt_trans y2 a3) (hv 1 (by decide))).step ?_
  intro ⟨p4, p6⟩ n4 e4 _ ⟨a4, x4, y4, l4, v4, w4⟩
  have hb4 := fun i => Nat.lt_trans (hb3 i) a4
  dsimp only at x4 y4 v4 w4 ⊢
  refine (wp_split (hb4 1) (by omega) (hv 1 (by decide))).step ?_
  intro ⟨p8, p10⟩ n5 e5 _ ⟨a5, x5, y5, l5, v5, w5⟩
  have hb5 := fun i => Nat.lt_trans (hb4 i) a5
  have hr5 : ∀ i, (regs.getD i delta).id < n5 := fun i => Nat.lt_trans (hr i) (by omega)
  dsimp only at x5 y5 v5 w5 ⊢
  simp only [List.forIn_cons, List.forIn_nil, sem_bind_assoc, sem_pure_bind]
  refine wp_pair (hb5 0) (hr5 0) (hr5 1) (by omega) (hv 0 (by decide)) ?_
  intro o0 v0' n6 e6 a6 xo0 xe0 l6 vo0 ve0
  refine wp_pair (Nat.lt_trans (hb5 0) (by omega)) (Nat.lt_trans (hr5 2) (by omega)) (Nat.lt_trans (hr5 3) (by omega))
    (by omega) (hv 0 (by decide)) ?_
  intro o2 v2' n7 e7 a7 xo2 xe2 l7 vo2 ve2
  refine wp_pair (Nat.lt_trans (hb5 0) (by omega)) (Nat.lt_trans (hr5 4) (by omega)) (Nat.lt_trans (hr5 5) (by omega))
    (by omega) (hv 0 (by decide)) ?_
  intro o4 v4' n8 e8 a8 xo4 xe4 l8 vo4 ve4
  refine wp_pair (Nat.lt_trans (hb5 0) (by omega)) (Nat.lt_trans (hr5 6) (by omega)) (Nat.lt_trans (hr5 7) (by omega))
    (by omega) (hv 0 (by decide)) ?_
  intro o6 v6' n9 e9 a9 xo6 xe6 l9 vo6 ve6
  refine wp_pair (Nat.lt_trans (hb5 0) (by omega)) (Nat.lt_trans (hr5 8) (by omega)) (Nat.lt_trans (hr5 9) (by omega))
    (by omega) (hv 0 (by decide)) ?_
  intro o8 v8' n10 e10 a10 xo8 xe8 l10 vo8 ve8
  refine (wp_xorW (Nat.lt_trans (hr5 10) (by omega)) (by omega)).step ?_
  intro ten n11 e11 _ ⟨a11, x11, l11, v11⟩
  refine SemWP.pure fun _ _ _ => ⟨by omega, rfl, ?_, by rw [l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1], ?_⟩
  · intro w hw
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> omega
  · simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      show List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] from rfl, ve0, vo0, ve2, vo2, ve4, vo4, ve6, vo6,
      ve8, vo8, v11, v5, w5, v4, w4, v3, w3, v2, w2, v1, w1]
    rfl

/-- **The step to the next slot.** A lane whose guard holds reads the decoded cell `next` and calls
the region it names on it, with the state's words and the cell's two. -/
theorem wp_goW {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {next step frame opPtr cfg : W .u64} {regs : List (W .u64)}
    (hx : next.id < n) (hs : step.id < n) (hf : frame.id < n) (ho : opPtr.id < n) (hc : cfg.id < n)
    (hr : ∀ w ∈ regs, w.id < n) :
    SemWP V g true n es (goW next step regs frame opPtr cfg) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧
      ∃ (cell r : Reply) (fuel : BitVec 64),
        es'.log = es.log ++ [(.read (V next.id), cell),
          (.call ((cell.getD 0 0#64 >>> 1) &&& 31#64) (V next.id) (V step.id) fuel
            (regs.map (fun w => V w.id) ++
              [V frame.id, V opPtr.id, V cfg.id, cell.getD 0 0#64, cell.getD 1 0#64]), r)] ∧
        V w.id = r.getD 0 0#64) := by
  unfold goW
  refine (wp_consReadW hx).step ?_
  intro ⟨d, imm⟩ n1 e1 _ ⟨a1, b1, c1, h1, _⟩
  obtain ⟨l1, v1, w1⟩ := h1 rfl
  dsimp only at b1 c1 v1 w1 ⊢
  refine (wp_extractFieldW b1 (by decide)).step ?_
  intro k n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_callW b2 (by omega) (by omega) ?_).weaken ?_
  · intro w hw
    rcases List.mem_append.1 hw with h | h
    · exact Nat.lt_trans (hr w h) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h <;> subst h <;> omega
  · intro w n3 e3 _ ⟨a3, b3, h3, _⟩
    obtain ⟨r, l3, v3, _, _⟩ := h3 rfl
    refine ⟨by omega, b3, es.reply, r, e2.fuel, ?_, v3⟩
    rw [l3, l2, l1, v2, v1]
    simp only [extractField64, List.append_assoc, List.map_append, List.map_cons, List.map_nil, v1, w1,
      List.cons_append, List.nil_append]
    rfl

/-! ## Where the slots' cells are -/

/-- Which cells of a decoded table stand for which slots: `At c p` says that cell `c` is slot `p`'s, or names no region.
`dec` is the word the run's configuration holds for the table. -/
structure Loc where
  dec : BitVec 64
  At : BitVec 64 → BitVec 64 → Prop

/-- A table with every slot's cell in order. -/
def Loc.whole (dec : BitVec 64) : Loc := ⟨dec, fun c p => c = dec + p⟩

/-! ## The contract of a family -/

/-- What a lane's inputs are, as values: `cell` and `units` its two arguments, the rest its
carried words. -/
structure In where
  cell : BitVec 64
  units : BitVec 64
  regs : Nat → BitVec 64
  frame : BitVec 64
  opPtr : BitVec 64
  cfg : BitVec 64
  d : BitVec 64
  imm : BitVec 64

def In.carry (x : In) : List (BitVec 64) :=
  (List.range 11).map x.regs ++ [x.frame, x.opPtr, x.cfg, x.d, x.imm]

/-- Operand index `at_` of `d`. -/
def In.idx (x : In) (at_ : Nat) : Nat := (x.d >>> at_ &&& 15#64).toNat

/-- The operand an index names: a register, or `imm`. -/
def In.opd (x : In) (at_ : Nat) : BitVec 64 := if x.idx at_ = 11 then x.imm else x.regs (x.idx at_)

/-- The log ends with the step to `next`: the decoded cell there is read, and the region it names
runs on it after `units` units with registers `regs` and the rest of the state unchanged. The
lane returns what that call returns. -/
def StepsTo (x : In) (next units : BitVec 64) (regs : Nat → BitVec 64) (opPtr frame : BitVec 64)
    (ret : BitVec 64) (log : List (Query × Reply)) : Prop :=
  ∃ (pre : List (Query × Reply)) (cell r : Reply) (fuel : BitVec 64),
    log = pre ++ [(.read next, cell),
      (.call ((cell.getD 0 0#64 >>> 1) &&& 31#64) next units fuel
        ((List.range 11).map regs ++ [frame, opPtr, x.cfg, cell.getD 0 0#64, cell.getD 1 0#64]), r)] ∧
    ret = r.getD 0 0#64

/-- **The contract of an instruction that writes a register.** Whenever a lane of `src` on `x`
ends without a trap, it steps to the slot in the high half of `d`, one `tick` later, with register
`x.idx dstAt` set to a `v` that `Res` allows. -/
def Writes (src : SemSrc) (dstAt : Nat) (Res : In → BitVec 64 → Prop) : Prop :=
  ∀ (x : In) (fuel : BitVec 64) (rs : List Reply), x.idx 6 ≤ 11 → x.idx 10 ≤ 11 → x.idx dstAt ≤ 10 →
    (evalSrc src x.cell x.units fuel x.carry rs).status = 0#64 →
    ∃ v, Res x v ∧
      StepsTo x (x.d >>> 32) (x.units + tick) (fun i => if i = x.idx dstAt then v else x.regs i) x.opPtr x.frame
        (evalSrc src x.cell x.units fuel x.carry rs).ret (evalSrc src x.cell x.units fuel x.carry rs).log

/-- The state a family starts from, as value ids. -/
def st₀ : SbpfChiplets.St :=
  { cell := ⟨0⟩, step := ⟨1⟩, regs := (List.range 11).map fun i => ⟨2 + i⟩, frame := ⟨13⟩, opPtr := ⟨14⟩,
    cfg := ⟨15⟩, d := ⟨16⟩, imm := ⟨17⟩ }

theorem stateW_eq : stateW = pure st₀ := rfl

/-- The ids of `st₀` hold the lane's inputs. -/
structure Holds (V : Nat → BitVec 64) (x : In) : Prop where
  cell : V 0 = x.cell
  units : V 1 = x.units
  regs : ∀ i < 11, V (2 + i) = x.regs i
  frame : V 13 = x.frame
  opPtr : V 14 = x.opPtr
  cfg : V 15 = x.cfg
  d : V 16 = x.d
  imm : V 17 = x.imm

theorem holds_of_carry {V : Nat → BitVec 64} {x : In} (h0 : V 0 = x.cell) (h1 : V 1 = x.units)
    (hc : ∀ i < ncarry, V (2 + i) = x.carry.getD i 0#64) : Holds V x where
  cell := h0
  units := h1
  regs := fun i hi => by
    rw [hc i (by unfold ncarry; omega)]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
  frame := hc 11 (by decide)
  opPtr := hc 12 (by decide)
  cfg := hc 13 (by decide)
  d := hc 14 (by decide)
  imm := hc 15 (by decide)

theorem st₀_bound {n : Nat} (hn : 18 ≤ n) (i : Nat) : ((st₀.regs ++ [st₀.imm]).getD i st₀.imm).id < n := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => exact Nat.lt_of_lt_of_le (by decide) hn
  | _ + 12 => exact Nat.lt_of_lt_of_le (show 17 < 18 by decide) hn

theorem testBit_idx (x : In) (at_ i : Nat) (hi : i < 4) : x.d.getLsbD (at_ + i) = (x.idx at_).testBit i := by
  have h15 : (15#64).getLsbD i = true := by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  unfold In.idx
  rw [BitVec.testBit_toNat, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, h15, Bool.and_true]

/-- **An operand.** The four index bits at `at_` pick `x.opd at_`. -/
theorem wp_operand {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {x : In}
    {bits : List (W .mask)} {at_ : Nat} (h : Holds V x) (hn : 18 ≤ n) (hk : x.idx at_ ≤ 11)
    (hb : ∀ i, (bits.getD i ⟨0⟩).id < n)
    (hv : ∀ i < 4, V (bits.getD i ⟨0⟩).id = maskOf (x.d.getLsbD (at_ + i))) :
    SemWP V g gVal n es (pickW st₀ bits) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = x.opd at_) := by
  refine (wp_pickW (st₀_bound hn) hb).weaken ?_
  intro w n' es' _ ⟨a, b, l, v⟩
  refine ⟨a, b, l, ?_⟩
  have hbit : ∀ i < 4, (V (bits.getD i ⟨0⟩).id).getLsbD 0 = (x.idx at_).testBit i := fun i hi => by
    rw [hv i hi, maskOf_getLsbD_zero, testBit_idx x at_ i hi]
  have hp : pickVal (operand V st₀) (fun i => (V (bits.getD i ⟨0⟩).id).getLsbD 0) =
      pickVal (operand V st₀) (fun i => (x.idx at_).testBit i) := by
    simp only [pickVal, hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide), hbit 3 (by decide)]
  rw [v, hp, pickVal_eq _ hk]
  unfold In.opd operand
  generalize x.idx at_ = k at *
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases this with e | e | e | e | e | e | e | e | e | e | e | e <;> subst e
  all_goals first
    | exact h.imm
    | exact h.regs _ (by decide)

/-- **The end of an instruction that writes a register**: `delta` is the new value XOR the old. -/
theorem wp_retireW {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} {x : In}
    {next delta : W .u64} {bits : List (W .mask)} {at_ : Nat} {v : BitVec 64}
    (h : Holds V x) (hn : 18 ≤ n) (hk : x.idx at_ ≤ 10) (hx : next.id < n) (hd : delta.id < n)
    (hb : ∀ i, (bits.getD i ⟨0⟩).id < n)
    (hv : ∀ i < 4, V (bits.getD i ⟨0⟩).id = maskOf (x.d.getLsbD (at_ + i)))
    (hdelta : V delta.id = v ^^^ x.regs (x.idx at_)) :
    SemWP V g true n es (retireW st₀ next bits delta) (fun w _ es' =>
      StepsTo x (V next.id) (x.units + tick) (fun i => if i = x.idx at_ then v else x.regs i) x.opPtr x.frame
        (V w.id) es'.log) := by
  unfold retireW
  refine (wp_patchW (b := fun i => (x.idx at_).testBit i) ?_ hb hd ?_).step ?_
  · intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      exact Nat.lt_of_lt_of_le (Nat.le_refl _) (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hn)
    | _ + 11 => exact hd
  · intro i hi; rw [hv i hi, testBit_idx x at_ i hi]
  intro regs n1 e1 _ ⟨a1, len, b1, l1, v1⟩
  refine (wp_addKW (a := st₀.step) (Nat.lt_of_lt_of_le (show 1 < 18 by decide) (by omega))).step ?_
  intro u n2 e2 _ ⟨a2, b2, l2, v2⟩
  refine (wp_goW (by omega) b2 (Nat.lt_of_lt_of_le (show 13 < 18 by decide) (by omega))
    (Nat.lt_of_lt_of_le (show 14 < 18 by decide) (by omega)) (Nat.lt_of_lt_of_le (show 15 < 18 by decide) (by omega))
    (fun w hw => Nat.lt_trans (b1 w hw) a2)).weaken ?_
  intro w n3 e3 _ ⟨_, _, cell, r, fuel, l3, v3⟩
  refine ⟨es.log, cell, r, fuel, ?_, v3⟩
  have hregs : regs.map (fun w => V w.id) =
      (List.range 11).map (fun i => if i = x.idx at_ then v else x.regs i) := by
    rw [v1]
    apply List.map_congr_left
    intro i hi
    have hi' : i < 11 := List.mem_range.1 hi
    have hr : ∀ j < 11, V (st₀.regs.getD j delta).id = x.regs j := fun j hj => by
      rw [← h.regs j hj]
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
    rw [patchVal_eq _ _ hk (by omega), hdelta]
    simp only [hr i hi']
    exact patch_write x.regs v
  have hu : V st₀.step.id = x.units := h.units
  have hf : V (⟨13⟩ : W .u64).id = x.frame := h.frame
  have ho : V (⟨14⟩ : W .u64).id = x.opPtr := h.opPtr
  have hc : V (⟨15⟩ : W .u64).id = x.cfg := h.cfg
  rw [l3, l2, l1, hregs, v2, hu]
  dsimp only [st₀]
  rw [hf, ho, hc]

/-- A family's contract from its verification condition. -/
theorem writes_of_wp {r : Nat} {name : String} {p : SemM (W .u64)} {dstAt : Nat} {Res : In → BitVec 64 → Prop}
    (hp : ∀ (V : Nat → BitVec 64) (es : ESt) (x : In), Holds V x → x.idx 6 ≤ 11 → x.idx 10 ≤ 11 → x.idx dstAt ≤ 10 →
      SemWP V ⟨18⟩ true 19 es p (fun w _ es' => ∃ v, Res x v ∧
        StepsTo x (x.d >>> 32) (x.units + tick) (fun i => if i = x.idx dstAt then v else x.regs i) x.opPtr x.frame
          (V w.id) es'.log)) :
    Writes (src r name p) dstAt Res := by
  intro x fuel rs h6 h10 hd hok
  exact (SemM.evalSrcC_wp r name 1 ncarry p x.cell x.units fuel x.carry rfl rs
    (fun ret log => ∃ v, Res x v ∧
      StepsTo x (x.d >>> 32) (x.units + tick) (fun i => if i = x.idx dstAt then v else x.regs i) x.opPtr x.frame ret log)
    (fun V es h0 h1 hc _ => hp V es x (holds_of_carry h0 h1 hc) h6 h10 hd) hok).2

end PanZk.Zkvm.SbpfChipletSound

#assert_std_axioms
  PanZk.Zkvm.SbpfChipletSound.wp_flagW
  PanZk.Zkvm.SbpfChipletSound.wp_idxBits
  PanZk.Zkvm.SbpfChipletSound.pickVal_eq
  PanZk.Zkvm.SbpfChipletSound.wp_pickW
  PanZk.Zkvm.SbpfChipletSound.patchVal_eq
  PanZk.Zkvm.SbpfChipletSound.wp_patchW
  PanZk.Zkvm.SbpfChipletSound.wp_goW
  PanZk.Zkvm.SbpfChipletSound.wp_operand
  PanZk.Zkvm.SbpfChipletSound.wp_retireW
  PanZk.Zkvm.SbpfChipletSound.writes_of_wp

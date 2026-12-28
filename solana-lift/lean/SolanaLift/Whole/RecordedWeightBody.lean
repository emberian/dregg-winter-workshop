-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import SolanaLift.Whole.RecordedWeightHashFinal
import SolanaLift.Whole.RecordedWeightProdAlg

/-!
# Evaluation of the post-opening weight body (`Wired.lean:529-640`)

Walks the emitted `Gen` program from `pairsG` through `hashWeightsG` and the
seven `mulAddTo weight ...` updates, proving that:
1. It emits `[(.seed, 1)] ++ zipWith coordinate X.all c.zeta ++ groups c.gamma [1,7,3,4*nch,1,1] ((closedH ...).drop 1) c.gamma`.
2. It preserves `xb` (`[B, B + 48 * p.n)`) and every value outside
   `[spare.1, spare.1 + 24 * spare.2) ∪ [B, closeN + 24 * hashWeightRooms p)`.
3. It leaves `b'.next = closeN p`.
-/

namespace SolanaLift.LastProof.OpeningRun.Weight

open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist RowsSpec
open SolanaLift.SolanaSquared.Whole (primitiveSteps afterSteps)
open SolanaLift.LastProof.Front (rowN hashN readN wireN)
open SolanaLift.LastProof.Sections (pubAt)
open SolanaLift.LastProof.Weigh
open CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-- Exact `Gen` program of `mainG` between `openingG` and `closingG` (`Wired.lean:529-640`). -/
def weightBodyG (p : Plan) (o : Opened) : Gen Unit := do
  let n := p.n
  let k := p.k
  let nch := p.nch
  let c := k + 5
  let one := cellsN
  let naught := cellsN + 24
  let zeta := cellsN + 48
  let z := cellsN + 120 + 24 * n
  let xi := rowN p
  let powers := rowsPowers p (rowN p)
  let power (i : Nat) : Nat := powers + 24 * i
  let b64 := powers + 1536
  let b128 := powers + 1560
  let b256 := powers + 1584
  let r := rowsR p (rowN p)
  let zh := hashN p
  let kappa := hashN p + 24 * n
  let a := readN p + 24
  let r' := wireN p + 24
  let gamma := pubAt p
  let x := o.x
  let xb ← pairsG one x n
  let xr := x + 24 * 11
  let co (i : Nat) : Nat := xb + 48 * i
  let g ← room 13
  copyTo g one
  for i in [1:13] do mulTo (g + 24 * i) (g + 24 * (i - 1)) gamma
  let gam (i : Nat) : Nat := g + 24 * i
  let weight ← eqPowersExt one zeta xb n
  mulAddTo weight gamma (← eqOf one z x n)
  let blocks ← eqTableNew x 5
  let block (b : Nat) : Nat := blocks + 24 * b
  let along ← room 1
  copyTo along one
  let t ← room 1
  for j in [0:6] do
    mulTo t (x + 24 * (5 + j)) (power (2 ^ j))
    addTo t t (co (5 + j))
    mulTo along along t
  let value ← comb3New b128 b256 (block 0) (block 1) (block 2)
  let quotient ← comb3New b128 b256 (block 3) (block 4) (block 5)
  let five ← constant 5
  let fourth ← fMulNew (power 32) (← constant 250)
  let carries ← room 1
  copyTo carries naught
  let digit ← room 1
  for id in [2, 1, 0] do
    if id < 2 then mulTo carries carries b128
    let part ← room 1
    copyTo part naught
    for j in [2, 1, 0] do
      if j < 2 then mulTo part part five
      copyTo digit (block (6 + 6 * id + 2 * j))
      mulAddTo digit b64 (block (7 + 6 * id + 2 * j))
      addTo part part digit
    addTo part part part
    if id ≥ 1 then mulAddTo part fourth (block (23 + id))
    addTo carries carries part
  let ofRow ← fMulNew (gam 2) value
  mulAddTo ofRow (gam 3) quotient
  mulAddTo ofRow (gam 4) carries
  mulAddTo ofRow (gam 5) (block 27)
  mulTo ofRow ofRow along
  let flags ← fMulNew (gam 6) (co 5)
  mulAddTo flags (gam 7) (x + 24 * 5)
  mulTo flags flags (co 6)
  let third ← fMulNew (gam 8) (co 5)
  mulAddTo flags third (x + 24 * 6)
  for i in [7:11] do mulTo flags flags (co i)
  mulAddTo ofRow flags (block 31)
  let atRow ← eqOf one r xr k
  mulAddTo weight ofRow atRow
  let low ← eqTableNew a 5
  let ofWords ← room 1
  copyTo ofWords naught
  for i in [0:3] do
    put (.dot t low (block i) (32 - i))
    mulAddTo ofWords (gam (9 + i)) t
  mulTo ofWords ofWords along
  mulAddTo weight ofWords (← eqOf one (a + 24 * 5) xr k)
  let sixteen ← eqTableNew (x + 24 * 7) 4
  let pairs ← room nch
  let gc ← room 1
  copyTo gc one
  for i in [0:nch] do
    let at_ := pairs + 24 * i
    let e ← eqOf one (a + 48 * i) (x + 24 * 5) (if 2 * i + 1 < c then 2 else 1)
    if 2 * i + 1 ≥ c then mulTo e e (co 6)
    mulTo at_ e gc
    mulTo gc gc gamma
  let hot ← room 1
  copyTo hot naught
  for slot in [3, 2, 1, 0] do
    if slot < 3 then mulTo hot hot gc
    for b in [0:3] do
      let cs := (List.range nch).filter fun i => (12 * slot + i) / 16 = b
      if !cs.isEmpty then
        copyTo t naught
        for i in cs do mulAddTo t (pairs + 24 * i) (sixteen + 24 * ((12 * slot + i) % 16))
        mulAddTo hot t (block (28 + b))
  mulTo hot hot (gam 12)
  mulAddTo weight hot (← eqOf one r' xr k)
  let ofPublic ← fMulNew value along
  mulTo ofPublic ofPublic (← eqOf one xi xr 4)
  mulTo ofPublic ofPublic (xr + 24 * 4)
  for i in [16:n] do mulTo ofPublic ofPublic (co i)
  let after ← fMulNew gc gc
  let twice ← room 1
  copyTo twice after
  mulTo after after twice
  mulTo after after (gam 12)
  mulAddTo weight ofPublic after
  let off ← fMulNew after gamma
  for i in [5:8] do mulTo off off (x + 24 * i)
  for i in [8:11] do mulTo off off (co i)
  mulTo off off (block 31)
  mulAddTo weight off atRow
  inFunction <| withRoomsAt o.spare.1 o.spare.2 do
    let reads ← hashWeightsG p one naught gamma x xb blocks zh kappa
    mulTo after after gamma
    mulTo after after gamma
    mulAddTo weight reads after

section BodyHelpers
variable (E : Env) (I : Bytes) (w : Nat)

/-- Memory outside `[a, a + 24) ∪ [b, b + 24)` is untouched in both `elts` and `wds`. -/
def Keep2 (a b : Nat) (s s' : VSt) : Prop :=
  (∀ z, (z + 24 ≤ a ∨ a + 24 ≤ z) → (z + 24 ≤ b ∨ b + 24 ≤ z) → s'.elts z = s.elts z) ∧
  (∀ z, (z + 8 ≤ a ∨ a + 24 ≤ z) → (z + 8 ≤ b ∨ b + 24 ≤ z) → s'.wds z = s.wds z)

theorem Keep2.refl (a b : Nat) (s : VSt) : Keep2 a b s s :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Preserving the field elements alone would miss a changed point outside both rooms. -/
#tooth tooth_third_word : ∀ s : VSt,
    ¬ Keep2 0 24 {s with wds := fun _ => none} {s with wds := fun _ => some 1} := by
  intro s h
  cases h.2 48 (by decide) (by decide)

private theorem wpG_ite_do {α : Type} (c : Prop) [Decidable c]
    (a : Gen Unit) (k : Unit → Gen α) (Q : α → Build → Prop) (b : Build) :
    wpG ((if c then a else pure ()) >>= k) Q b →
    wpG (have jp := k; if c then a >>= jp else jp ()) Q b := by
  intro h; by_cases hc : c <;> simp only [hc, ↓reduceIte] at h ⊢
  · exact h
  · simpa [wpG_bind, wpG_pure] using h

private theorem wpG_eqOf_ite {α : Type} (g : Gen Nat) (c : Prop) [Decidable c]
    (a : Nat → Gen Unit) (k : Nat → Gen α) (Q : α → Build → Prop) (b : Build) :
    wpG ((do let e ← g; (if c then a e else pure ()); pure e) >>= k) Q b →
    wpG (do let e ← g; have jp := fun _ : Unit => k e; if c then a e >>= jp else jp ()) Q b := by
  intro h; by_cases hc : c <;> simp only [hc, ↓reduceIte, wpG_bind, wpG_pure] at h ⊢ <;> exact h

/-- `pairsG one x n` computes `(1 - x_i, 2 x_i - 1)` at `b.next + 48 * i`. -/
theorem step_pairsG (oneA xA n : Nat) {b : Build} {s : VSt} {xs : List Ext}
    (hw : 24 ≤ b.next ∧ (w + 24 ≤ b.next ∨ b.next + 48 * n ≤ w))
    (h1 : s.elts oneA = some one ∧ (oneA + 24 ≤ b.next ∨ b.next + 48 * n ≤ oneA))
    (hlen : xs.length = n)
    (hx : ∀ i, ∀ h : i < n, s.elts (xA + 24 * i) = some (xs[i]'(by omega)) ∧
      (xA + 24 * i + 24 ≤ b.next ∨ b.next + 48 * n ≤ xA + 24 * i)) :
    wpG (pairsG oneA xA n) (fun xb b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ xb = b.next ∧
        b'.next = b.next + 48 * n ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        (∀ i, ∀ h : i < n,
          s'.elts (xb + 48 * i) = some (CommRingOps.sub one (xs[i]'(by omega))) ∧
          s'.elts (xb + 48 * i + 24) = some (CommRingOps.sub (xs[i]'(by omega)) (CommRingOps.sub one (xs[i]'(by omega))))) ∧
        KeptOut b.next (b.next + 48 * n) s s' ∧
        inputs E I w (primitiveSteps tail) s = []) b := by
  let N := b.next
  unfold pairsG
  rw [wpG_bind, wpG_room, wpG_bind]
  dsimp only
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = N + 48 * n ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      (∀ j, j < i → ∀ h : j < n,
        sx.elts (N + 48 * j) = some (CommRingOps.sub one (xs[j]'(by omega))) ∧
        sx.elts (N + 48 * j + 24) = some (CommRingOps.sub (xs[j]'(by omega)) (CommRingOps.sub one (xs[j]'(by omega))))) ∧
      KeptOut N (N + 48 * n) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_range 0 n () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hjx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hjx, hkx, hix⟩ => by
      rw [wpG_pure]
      exact ⟨tx, hsx, rfl, hnx, hmx, fun j hj => hjx j (by omega) hj, hkx, hix⟩)
    _ ⟨[], (List.append_nil _).symm, by dsimp only [N]; omega, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, keptOut_refl _ _ _, rfl⟩
  simp only [Nat.zero_add]
  have hi' : i < n := by omega
  let sx := afterSteps E I s (primitiveSteps tx)
  have h1x : sx.elts oneA = some one := (hkx.1 _ h1.2).trans h1.1
  have hxx : sx.elts (xA + 24 * i) = some (xs[i]'(by omega)) := (hkx.1 _ (hx i hi').2).trans (hx i hi').1
  rw [wpG_bind]
  refine wpG_mono (subTo (N + 48 * i) oneA (xA + 24 * i))
    (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
    (step_subTo E I w (N + 48 * i) oneA (xA + 24 * i) (by omega) h1x hxx)
  let s1 := afterSteps E I sx (primitiveSteps t1)
  rw [wpG_bind]
  refine wpG_mono (subTo (N + 48 * i + 24) (xA + 24 * i) (N + 48 * i))
    (fun _ b2 ⟨t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1
    (step_subTo E I w (N + 48 * i + 24) (xA + 24 * i) (N + 48 * i) (by omega)
      ((hk1.1 _ (by have := (hx i hi').2; omega)).trans hxx) hv1)
  rw [wpG_pure]
  refine ⟨tx ++ (t1 ++ t2), by simp only [hs2, hs1, hsx, List.append_assoc],
    by rw [hn2, hn1, hnx], by rw [hm2, hm1, hmx], ?_, ?_, ?_⟩
  · intro j hj hjn
    have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2))) = afterSteps E I s1 (primitiveSteps t2) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]
    by_cases hji : j < i
    · exact ⟨(hk2.1 _ (by omega)).trans ((hk1.1 _ (by omega)).trans (hjx j hji hjn).1),
             (hk2.1 _ (by omega)).trans ((hk1.1 _ (by omega)).trans (hjx j hji hjn).2)⟩
    · have : j = i := by omega
      subst this
      exact ⟨(hk2.1 _ (by omega)).trans hv1, hv2⟩
  · have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2))) = afterSteps E I s1 (primitiveSteps t2) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]
    exact keptOut_trans hkx (keptOut_trans (keptOut_mono (by omega) (by omega) hk1) (keptOut_mono (by omega) (by omega) hk2))
  · simp only [primitiveSteps_append, inputs_append']
    rw [hix, hi1, hi2]; rfl

/-- `eqPowersExt` writing directly to the weight accumulator `w = b.next`, emitting `seed` and `n` `factor` terms. -/
theorem step_eqPowersExt_weight (oneA zA xb count : Nat) {b : Build} {s : VSt} {z : Ext} {xs : List Ext}
    (hbw : b.next = w) (hw24 : 24 ≤ w)
    (hone : s.elts oneA = some one) (hz : s.elts zA = some z)
    (_h1sep : oneA + 24 ≤ w ∨ w + 96 ≤ oneA)
    (hzsep : zA + 24 ≤ w ∨ w + 96 ≤ zA)
    (hlen : xs.length = count)
    (hxb : ∀ i, ∀ hi : i < count,
      s.elts (xb + 48 * i) = some (CommRingOps.sub one (xs[i]'(by omega))) ∧
      s.elts (xb + 48 * i + 24) = some (CommRingOps.sub (xs[i]'(by omega)) (CommRingOps.sub one (xs[i]'(by omega)))))
    (hxbsep : ∀ i, i < count → xb + 48 * i + 48 ≤ w ∨ w + 96 ≤ xb + 48 * i) :
    wpG (eqPowersExt oneA zA xb count) (fun d b' =>
      ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ d = w ∧
        b'.next = w + 96 ∧ b'.marks = b.marks ∧
        let s' := afterSteps E I s (primitiveSteps tail)
        KeptOut w (w + 96) s s' ∧
        inputs E I w (primitiveSteps tail) s =
          (.seed, one) :: List.zipWith (fun a y => (.factor, eqBit a y)) xs (Opening.powPt z count)) b := by
  unfold eqPowersExt
  rw [wpG_bind, wpG_room, wpG_bind, hbw]
  -- copyTo w oneA emits (.seed, one)
  unfold copyTo
  rw [wpG_put]
  let s0 := Step.val1 E I (.copy w oneA) s
  have hk0 : KeptOut w (w + 24) s s0 := keptOut_put_need s _ w _
  have hi0 : inputs E I w [.copy w oneA] s = [(.seed, one)] := by
    have hneg : ClosingFrame.flat 0 w (.copy w oneA) ≠ true := by
      intro h; simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h; omega
    simp only [inputs, ite_eq_right hneg, read, ↓reduceIte, observe, VSt.val_of _ hone]
  rw [wpG_bind, wpG_room, wpG_bind, wpG_room, wpG_bind, wpG_room, wpG_bind]
  dsimp only
  -- copyTo (w + 24) zA
  refine wpG_mono (Step.val1 E I (.copy (w + 24) zA) s0 |> fun _ => copyTo (w + 24) zA)
    (fun _ b2 ⟨t0b, hs0b, hn0b, hm0b, hz0, hk0b, hi0b⟩ => ?_) _
    (step_copyTo E I w (w + 24) zA (by omega) ((hk0.1 _ (by omega)).trans hz))
  rw [wpG_bind]
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = w + 96 ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      sx.elts (w + 24) = some (ringPow z (2 ^ i)) ∧
      KeptOut w (w + 96) s sx ∧
      inputs E I w (primitiveSteps tail) s =
        (.seed, one) :: List.zipWith (fun a y => (.factor, eqBit a y)) (xs.take i) (Opening.powPt z i)
  have hpowPt_snoc : ∀ m, Opening.powPt z (m + 1) = Opening.powPt z m ++ [ringPow z (2 ^ m)] := by
    intro m
    have hgen : ∀ k (y : Ext), Opening.powPt y (k + 1) = Opening.powPt y k ++ [ringPow y (2 ^ k)] := by
      intro k
      induction k with
      | zero => intro y; simp [Opening.powPt, ringPow, mul_one]
      | succ k ihk =>
        intro y
        unfold Opening.powPt
        rw [ihk (CommRingOps.mul y y), List.cons_append]
        apply congrArg (List.cons y)
        apply congrArg (Opening.powPt (CommRingOps.mul y y) k ++ ·)
        apply congrArg (fun x => [x])
        rw [Nat.pow_succ, show 2 ^ k * 2 = 2 * 2 ^ k by omega, ringPow_mul']
        simp [ringPow, mul_one]
    exact hgen m z
  have hpowPt_len : ∀ m, (Opening.powPt z m).length = m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm => rw [hpowPt_snoc, List.length_append, ihm]; rfl
  have hinit : Inv 0 () b2 := by
    refine ⟨[.copy w oneA] ++ t0b, by rw [hs0b, Array.toList_push, List.append_assoc],
      by dsimp only at hn0b; rw [hn0b], hm0b, ?_, ?_, ?_⟩
    · rw [primitiveSteps_append, afterSteps_append]; change (afterSteps E I s0 (primitiveSteps t0b)).elts (w + 24) = _
      rw [hz0]; simp [ringPow, mul_one]
    · rw [primitiveSteps_append, afterSteps_append]
      exact keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk0) (keptOut_mono (by omega) (by omega) hk0b)
    · rw [primitiveSteps_append, inputs_append']; change inputs E I w [.copy w oneA] s ++ inputs E I w (primitiveSteps t0b) s0 = _
      rw [hi0, hi0b]; rfl
  refine wpG_forIn_range 0 count () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hzx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, _, hkx, hix⟩ => by
      rw [wpG_pure]
      have hi' : count - 0 = count := Nat.sub_zero count
      rw [hi', ← hlen, List.take_length, hlen] at hix
      exact ⟨tx, hsx, rfl, hnx, hmx, hkx, hix⟩)
    b2 hinit
  have hi' : i < count := by omega
  simp only [Nat.zero_add]
  let sx := afterSteps E I s (primitiveSteps tx)
  have hp_i : sx.elts (xb + 48 * i) = some (CommRingOps.sub one (xs[i]'(by omega))) :=
    (hkx.1 _ (by have := hxbsep i hi'; omega)).trans (hxb i hi').1
  have hq_i : sx.elts (xb + 48 * i + 24) = some (CommRingOps.sub (xs[i]'(by omega)) (CommRingOps.sub one (xs[i]'(by omega)))) :=
    (hkx.1 _ (by have := hxbsep i hi'; omega)).trans (hxb i hi').2
  rw [wpG_bind]
  refine wpG_mono (mulTo (w + 48) (w + 24) (xb + 48 * i + 24))
    (fun _ b3 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
    (step_mulTo E I w (w + 48) (w + 24) (xb + 48 * i + 24) (by omega) hzx hq_i)
  let s1 := afterSteps E I sx (primitiveSteps t1)
  rw [wpG_bind]
  refine wpG_mono (addTo (w + 48) (w + 48) (xb + 48 * i))
    (fun _ b4 ⟨t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b3
    (step_addTo E I w (w + 48) (w + 48) (xb + 48 * i) (by omega) hv1
      ((hk1.1 _ (by have := hxbsep i hi'; omega)).trans hp_i))
  let s2 := afterSteps E I s1 (primitiveSteps t2)
  have hk12 : KeptOut (w + 48) (w + 72) sx s2 := keptOut_trans hk1 hk2
  -- mulTo w w (w + 48) emits (.factor, eqBit xs[i] (ringPow z (2^i)))
  rw [wpG_bind]
  have hne_w : w ≠ w + 48 := by omega
  unfold mulTo; rw [ite_eq_right hne_w, wpG_put]
  let s3 := Step.val1 E I (.op .mul w w (w + 48)) s2
  have hk3 : KeptOut w (w + 24) s2 s3 := keptOut_put_need s2 _ w _
  have hv2_eq : s2.elts (w + 48) = some (eqBit (xs[i]'(by omega)) (ringPow z (2 ^ i))) := by
    rw [hv2]; apply congrArg some; unfold eqBit; field_alg
  have hi3 : inputs E I w [.op .mul w w (w + 48)] s2 = [(.factor, eqBit (xs[i]'(by omega)) (ringPow z (2 ^ i)))] := by
    have hneg : ClosingFrame.flat 0 w (.op .mul w w (w + 48)) ≠ true := by
      intro h; simp only [ClosingFrame.flat, ClosingFrame.away, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h; omega
    simp only [inputs, ite_eq_right hneg, read, and_self, ↓reduceIte, observe, VSt.val_of _ hv2_eq]
  rw [wpG_bind]
  refine wpG_mono (copyTo (w + 72) (w + 24))
    (fun _ b5 ⟨t4, hs4, hn4, hm4, hv4, hk4, hi4⟩ => ?_) _
    (step_copyTo E I w (w + 72) (w + 24) (by omega) ((hk3.1 _ (by omega)).trans ((hk12.1 _ (by omega)).trans hzx)))
  let s4 := afterSteps E I s3 (primitiveSteps t4)
  rw [wpG_bind]
  refine wpG_mono (mulTo (w + 24) (w + 24) (w + 72))
    (fun _ b6 ⟨t5, hs5, hn5, hm5, hv5, hk5, hi5⟩ => ?_) b5
    (step_mulTo E I w (w + 24) (w + 24) (w + 72) (by omega)
      ((hk4.1 _ (by omega)).trans ((hk3.1 _ (by omega)).trans ((hk12.1 _ (by omega)).trans hzx))) hv4)
  rw [wpG_pure]
  refine ⟨tx ++ (t1 ++ t2 ++ [.op .mul w w (w + 48)] ++ t4 ++ t5), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hs5, hs4, Array.toList_push, hs2, hs1, hsx, List.append_assoc]
  · rw [hn5, hn4, hn2, hn1, hnx]
  · rw [hm5, hm4, hm2, hm1, hmx]
  · have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ [.op .mul w w (w + 48)] ++ t4 ++ t5))) =
        afterSteps E I s4 (primitiveSteps t5) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev, hv5]
    apply congrArg some
    rw [Nat.pow_succ, show 2 ^ i * 2 = 2 ^ i + 2 ^ i by omega, ringPow_add']
  · have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ [.op .mul w w (w + 48)] ++ t4 ++ t5))) =
        afterSteps E I s4 (primitiveSteps t5) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]
    exact keptOut_trans hkx (keptOut_trans (keptOut_mono (by omega) (by omega) hk12)
      (keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hk3)
        (keptOut_trans (keptOut_mono (by omega) (Nat.le_refl _) hk4) (keptOut_mono (by omega) (by omega) hk5))))
  · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
    change inputs E I w (primitiveSteps tx) s ++
      (inputs E I w (primitiveSteps t1) sx ++ inputs E I w (primitiveSteps t2) s1 ++
        inputs E I w [.op .mul w w (w + 48)] s2 ++ inputs E I w (primitiveSteps t4) s3 ++
        inputs E I w (primitiveSteps t5) s4) = _
    rw [hix, hi1, hi2, hi3, hi4, hi5]
    simp only [List.nil_append, List.append_nil, List.cons_append]
    apply congrArg (List.cons _)
    have htake : xs.take (i + 1) = xs.take i ++ [xs[i]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
    rw [htake, hpowPt_snoc, List.zipWith_append (by simp [List.length_take_of_le (by omega : i ≤ xs.length), hpowPt_len])]
    rfl

/-- `along` loop (`Wired.lean:546-549`): computes `Weigh.along β X.p`. -/
theorem step_along (alongA tA xA powersA xbA : Nat) {b : Build} {s : VSt} {β : Ext} {xp : List Ext}
    (hxp : xp.length = 6) (h1 : s.elts alongA = some one)
    (hwa : 24 ≤ alongA ∧ (w + 24 ≤ alongA ∨ alongA + 48 ≤ w)) (ht : tA = alongA + 24)
    (hx : ∀ j, ∀ h : j < 6, s.elts (xA + 24 * (5 + j)) = some (xp[j]'(by omega)) ∧
      (xA + 24 * (5 + j) + 24 ≤ alongA ∨ alongA + 48 ≤ xA + 24 * (5 + j)))
    (hpw : ∀ j, j < 6 → s.elts (powersA + 24 * 2 ^ j) = some (ringPow β (2 ^ j)) ∧
      (powersA + 24 * 2 ^ j + 24 ≤ alongA ∨ alongA + 48 ≤ powersA + 24 * 2 ^ j))
    (hco : ∀ j, ∀ h : j < 6, s.elts (xbA + 48 * (5 + j)) = some (CommRingOps.sub one (xp[j]'(by omega))) ∧
      (xbA + 48 * (5 + j) + 24 ≤ alongA ∨ alongA + 48 ≤ xbA + 48 * (5 + j))) :
    wpG (for j in [0:6] do
          mulTo tA (xA + 24 * (5 + j)) (powersA + 24 * 2 ^ j)
          addTo tA tA (xbA + 48 * (5 + j))
          mulTo alongA alongA tA)
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          s'.elts alongA = some (Weigh.along β xp) ∧
          KeptOut alongA (alongA + 48) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  subst ht
  let fv (j : Nat) := add (CommRingOps.mul (xp.getD j zero) (ringPow β (2 ^ j))) (CommRingOps.sub one (xp.getD j zero))
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = b.next ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      sx.elts alongA = some (Dsig.LastProof.prodTo fv i) ∧
      KeptOut alongA (alongA + 48) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_range 0 6 () _ Inv _ (fun j hj _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => by
      have hmap : (List.range 6).map (fun j => xp.getD j zero) = xp := by
        apply List.ext_getElem (by simp [hxp])
        intro j h1 _
        simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem (by simp at h1; omega)]; rfl
      have hal : Weigh.along β xp = Dsig.LastProof.prodTo fv 6 := by
        rw [← hmap, Weigh.along_prod]
      rw [show 6 - 0 = 6 from rfl, ← hal] at hdx
      exact ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩)
    b ⟨[], (List.append_nil _).symm, rfl, rfl, h1, keptOut_refl _ _ _, rfl⟩
  simp only [Nat.zero_add]
  have hj6 : j < 6 := by omega
  let sx := afterSteps E I s (primitiveSteps tx)
  have hget : xp.getD j zero = xp[j]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hxj : sx.elts (xA + 24 * (5 + j)) = some (xp[j]'(by omega)) := (hkx.1 _ (hx j hj6).2).trans (hx j hj6).1
  have hpj : sx.elts (powersA + 24 * 2 ^ j) = some (ringPow β (2 ^ j)) := (hkx.1 _ (hpw j hj6).2).trans (hpw j hj6).1
  have hcj : sx.elts (xbA + 48 * (5 + j)) = some (CommRingOps.sub one (xp[j]'(by omega))) := (hkx.1 _ (hco j hj6).2).trans (hco j hj6).1
  rw [wpG_bind]
  refine wpG_mono (mulTo (alongA + 24) (xA + 24 * (5 + j)) (powersA + 24 * 2 ^ j))
    (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
    (step_mulTo E I w (alongA + 24) (xA + 24 * (5 + j)) (powersA + 24 * 2 ^ j) (by omega) hxj hpj)
  let s1 := afterSteps E I sx (primitiveSteps t1)
  rw [wpG_bind]
  refine wpG_mono (addTo (alongA + 24) (alongA + 24) (xbA + 48 * (5 + j)))
    (fun _ b2 ⟨t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1
    (step_addTo E I w (alongA + 24) (alongA + 24) (xbA + 48 * (5 + j)) (by omega) hv1
      ((hk1.1 _ (by have := (hco j hj6).2; omega)).trans hcj))
  let s2 := afterSteps E I s1 (primitiveSteps t2)
  rw [wpG_bind]
  refine wpG_mono (mulTo alongA alongA (alongA + 24))
    (fun _ b3 ⟨t3, hs3, hn3, hm3, hv3, hk3, hi3⟩ => ?_) b2
    (step_mulTo E I w alongA alongA (alongA + 24) (by omega)
      ((hk2.1 _ (by omega)).trans ((hk1.1 _ (by omega)).trans hdx)) hv2)
  rw [wpG_pure]
  refine ⟨tx ++ (t1 ++ t2 ++ t3), by simp only [hs3, hs2, hs1, hsx, List.append_assoc],
    by rw [hn3, hn2, hn1, hnx], by rw [hm3, hm2, hm1, hmx], ?_, ?_, ?_⟩
  · have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3))) = afterSteps E I s2 (primitiveSteps t3) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev, hv3]; simp only [Dsig.LastProof.prodTo, fv, hget]
  · have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3))) = afterSteps E I s2 (primitiveSteps t3) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]
    exact keptOut_trans hkx (keptOut_trans (keptOut_mono (by omega) (Nat.le_refl _) hk1)
      (keptOut_trans (keptOut_mono (by omega) (Nat.le_refl _) hk2) (keptOut_mono (Nat.le_refl _) (by omega) hk3)))
  · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
    rw [hix, hi1, hi2, hi3]; rfl

/-- `carries` nested loop (`Wired.lean:558-569`): allocates 3 `part` rooms and sets `carriesA = Weigh.carriesW β xw`. -/
theorem step_carries (carriesA digitA naughtA b64A b128A fiveA fourthA blocksA : Nat)
    {b : Build} {s : VSt} {β : Ext} {xw : List Ext}
    (hw : 24 ≤ carriesA ∧ w + 24 ≤ carriesA)
    (hlay : digitA = carriesA + 24 ∧ b.next = carriesA + 48)
    (hcar0 : s.elts carriesA = some zero)
    (h0 : s.elts naughtA = some zero ∧ naughtA + 24 ≤ carriesA)
    (hb64 : s.elts b64A = some (ringPow β 64) ∧ b64A + 24 ≤ carriesA)
    (hb128 : s.elts b128A = some (ringPow β 128) ∧ b128A + 24 ≤ carriesA)
    (h5 : s.elts fiveA = some (natToRing 5) ∧ fiveA + 24 ≤ carriesA)
    (h4 : s.elts fourthA = some (CommRingOps.mul (ringPow β 32) (natToRing 250)) ∧ fourthA + 24 ≤ carriesA)
    (hblk : ∀ j, j < 32 → s.elts (blocksA + 24 * j) = some (eqTab xw j) ∧ blocksA + 24 * j + 24 ≤ carriesA) :
    wpG (for id in [2, 1, 0] do
          if id < 2 then mulTo carriesA carriesA b128A
          let part ← room 1
          copyTo part naughtA
          for j in [2, 1, 0] do
            if j < 2 then mulTo part part fiveA
            copyTo digitA (blocksA + 24 * (6 + 6 * id + 2 * j))
            mulAddTo digitA b64A (blocksA + 24 * (7 + 6 * id + 2 * j))
            addTo part part digitA
          addTo part part part
          if id ≥ 1 then mulAddTo part fourthA (blocksA + 24 * (23 + id))
          addTo carriesA carriesA part)
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = carriesA + 120 ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          s'.elts carriesA = some (Weigh.carriesW β xw) ∧
          KeptOut carriesA (carriesA + 120) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  have oneId : ∀ (id : Nat) (hid : id < 3) (bx : Build) (sx : VSt) (acc : Ext),
      carriesA + 48 ≤ bx.next → bx.next ≤ carriesA + 96 →
      sx.elts carriesA = some acc → KeptOut carriesA (carriesA + 120) s sx →
      wpG (do
            if id < 2 then mulTo carriesA carriesA b128A
            let part ← room 1
            copyTo part naughtA
            for j in [2, 1, 0] do
              if j < 2 then mulTo part part fiveA
              copyTo digitA (blocksA + 24 * (6 + 6 * id + 2 * j))
              mulAddTo digitA b64A (blocksA + 24 * (7 + 6 * id + 2 * j))
              addTo part part digitA
            addTo part part part
            if id ≥ 1 then mulAddTo part fourthA (blocksA + 24 * (23 + id))
            addTo carriesA carriesA part
            pure (ForInStep.yield PUnit.unit))
        (fun r b' =>
          r = ForInStep.yield PUnit.unit ∧
          ∃ tail, b'.steps.toList = bx.steps.toList ++ tail ∧ b'.next = bx.next + 24 ∧ b'.marks = bx.marks ∧
            let s' := afterSteps E I sx (primitiveSteps tail)
            s'.elts carriesA = some (add (if id < 2 then CommRingOps.mul acc (ringPow β 128) else acc)
              (Weigh.carryOf β (eqTab xw) id)) ∧
            KeptOut carriesA (carriesA + 120) s s' ∧
            inputs E I w (primitiveSteps tail) sx = []) bx := by
    intro id hid bx sx acc hlo hhi hacc hksx
    let partA := bx.next
    -- Step 1: if id < 2 then mulTo carriesA carriesA b128A
    have hstep0 : wpG (if id < 2 then mulTo carriesA carriesA b128A else pure ())
        (fun _ b0 => ∃ t0, b0.steps.toList = bx.steps.toList ++ t0 ∧ b0.next = bx.next ∧ b0.marks = bx.marks ∧
          let s0 := afterSteps E I sx (primitiveSteps t0)
          s0.elts carriesA = some (if id < 2 then CommRingOps.mul acc (ringPow β 128) else acc) ∧
          KeptOut carriesA (carriesA + 120) s s0 ∧ inputs E I w (primitiveSteps t0) sx = []) bx := by
      by_cases hlt : id < 2
      · rw [ite_eq_left hlt]
        refine wpG_mono _ (fun _ b0 ⟨t0, hs0, hn0, hm0, hv0, hk0, hi0⟩ =>
          ⟨t0, hs0, hn0, hm0, by rw [ite_eq_left hlt]; exact hv0,
            keptOut_trans hksx (keptOut_mono (Nat.le_refl _) (by omega) hk0), hi0⟩) bx
          (step_mulTo E I w carriesA carriesA b128A (by omega) hacc ((hksx.1 _ (by omega)).trans hb128.1))
      · rw [ite_eq_right hlt, wpG_pure]
        exact ⟨[], (List.append_nil _).symm, rfl, rfl, by rw [ite_eq_right hlt]; exact hacc, hksx, rfl⟩
    apply wpG_ite_do
    rw [wpG_bind]
    refine wpG_mono _ (fun _ b0 ⟨t0, hs0, hn0, hm0, hcar0', hk0, hi0⟩ => ?_) bx hstep0
    let s0 := afterSteps E I sx (primitiveSteps t0)
    rw [wpG_bind, wpG_room, wpG_bind]
    dsimp only; rw [hn0]
    refine wpG_mono (copyTo partA naughtA) (fun _ b1 ⟨t1, hs1, hn1, hm1, hp0, hk1, hi1⟩ => ?_) _
      (step_copyTo E I w partA naughtA (by unfold partA; omega) ((hk0.1 _ (by omega)).trans h0.1))
    let s1 := afterSteps E I s0 (primitiveSteps t1)
    have hk01 : KeptOut carriesA (carriesA + 120) s s1 :=
      keptOut_trans hk0 (keptOut_mono (by unfold partA; omega) (by unfold partA; omega) hk1)
    -- Helper for one digit j ∈ {2, 1, 0}
    have oneJ : ∀ (j : Nat) (hj : j < 3) (by_ : Build) (sy : VSt) (pv : Ext),
        sy.elts partA = some pv → KeptOut carriesA (carriesA + 120) s sy →
        wpG (do
              if j < 2 then mulTo partA partA fiveA
              copyTo digitA (blocksA + 24 * (6 + 6 * id + 2 * j))
              mulAddTo digitA b64A (blocksA + 24 * (7 + 6 * id + 2 * j))
              addTo partA partA digitA
              pure (ForInStep.yield PUnit.unit))
          (fun r b' =>
            r = ForInStep.yield PUnit.unit ∧
            ∃ t, b'.steps.toList = by_.steps.toList ++ t ∧ b'.next = by_.next ∧ b'.marks = by_.marks ∧
              let s' := afterSteps E I sy (primitiveSteps t)
              s'.elts partA = some (add (if j < 2 then CommRingOps.mul pv (natToRing 5) else pv)
                (add (eqTab xw (6 + 6 * id + 2 * j)) (CommRingOps.mul (ringPow β 64) (eqTab xw (7 + 6 * id + 2 * j))))) ∧
              KeptOut digitA (carriesA + 120) sy s' ∧
              inputs E I w (primitiveSteps t) sy = []) by_ := by
      intro j hj by_ sy pv hpv hksy
      have hj0 : wpG (if j < 2 then mulTo partA partA fiveA else pure ())
          (fun _ ba => ∃ ta, ba.steps.toList = by_.steps.toList ++ ta ∧ ba.next = by_.next ∧ ba.marks = by_.marks ∧
            let sa := afterSteps E I sy (primitiveSteps ta)
            sa.elts partA = some (if j < 2 then CommRingOps.mul pv (natToRing 5) else pv) ∧
            KeptOut digitA (carriesA + 120) sy sa ∧ inputs E I w (primitiveSteps ta) sy = []) by_ := by
        by_cases hlt : j < 2
        · rw [ite_eq_left hlt]
          refine wpG_mono _ (fun _ ba ⟨ta, hsa, hna, hma, hva, hka, hia⟩ =>
            ⟨ta, hsa, hna, hma, by rw [ite_eq_left hlt]; exact hva,
              keptOut_mono (by unfold partA; omega) (by unfold partA; omega) hka, hia⟩) by_
            (step_mulTo E I w partA partA fiveA (by unfold partA; omega) hpv ((hksy.1 _ (by omega)).trans h5.1))
        · rw [ite_eq_right hlt, wpG_pure]
          exact ⟨[], (List.append_nil _).symm, rfl, rfl, by rw [ite_eq_right hlt]; exact hpv, keptOut_refl _ _ _, rfl⟩
      apply wpG_ite_do
      rw [wpG_bind]
      refine wpG_mono _ (fun _ ba ⟨ta, hsa, hna, hma, hva, hka, hia⟩ => ?_) by_ hj0
      let sa := afterSteps E I sy (primitiveSteps ta)
      have hksa : KeptOut carriesA (carriesA + 120) s sa :=
        keptOut_trans hksy (keptOut_mono (by omega) (Nat.le_refl _) hka)
      rw [wpG_bind]
      refine wpG_mono (copyTo digitA (blocksA + 24 * (6 + 6 * id + 2 * j)))
        (fun _ bb ⟨tb, hsb, hnb, hmb, hvb, hkb, hib⟩ => ?_) ba
        (step_copyTo E I w digitA (blocksA + 24 * (6 + 6 * id + 2 * j)) (by omega)
          ((hksa.1 _ (by have := (hblk (6 + 6 * id + 2 * j) (by omega)).2; omega)).trans (hblk _ (by omega)).1))
      let sb := afterSteps E I sa (primitiveSteps tb)
      have hksb : KeptOut carriesA (carriesA + 120) s sb :=
        keptOut_trans hksa (keptOut_mono (by omega) (by omega) hkb)
      rw [wpG_bind]
      refine wpG_mono (mulAddTo digitA b64A (blocksA + 24 * (7 + 6 * id + 2 * j)))
        (fun _ bc ⟨tc, hsc, hnc, hmc, hvc, hkc, hic⟩ => ?_) bb
        (step_mulAddTo E I w digitA b64A (blocksA + 24 * (7 + 6 * id + 2 * j)) (by omega) hvb
          ((hksb.1 _ (by omega)).trans hb64.1)
          ((hksb.1 _ (by have := (hblk (7 + 6 * id + 2 * j) (by omega)).2; omega)).trans (hblk _ (by omega)).1))
      let sc := afterSteps E I sb (primitiveSteps tc)
      rw [wpG_bind]
      refine wpG_mono (addTo partA partA digitA)
        (fun _ bd ⟨td, hsd, hnd, hmd, hvd, hkd, hid⟩ => ?_) bc
        (step_addTo E I w partA partA digitA (by unfold partA; omega)
          ((hkc.1 _ (by unfold partA; omega)).trans ((hkb.1 _ (by unfold partA; omega)).trans hva)) hvc)
      rw [wpG_pure]
      refine ⟨rfl, ta ++ (tb ++ tc ++ td), by simp only [hsd, hsc, hsb, hsa, List.append_assoc],
        by rw [hnd, hnc, hnb, hna], by rw [hmd, hmc, hmb, hma], ?_, ?_, ?_⟩
      · have hev : afterSteps E I sy (primitiveSteps (ta ++ (tb ++ tc ++ td))) = afterSteps E I sc (primitiveSteps td) := by
          simp only [primitiveSteps_append, afterSteps_append]; rfl
        rw [hev]; exact hvd
      · have hev : afterSteps E I sy (primitiveSteps (ta ++ (tb ++ tc ++ td))) = afterSteps E I sc (primitiveSteps td) := by
          simp only [primitiveSteps_append, afterSteps_append]; rfl
        rw [hev]
        exact keptOut_trans hka (keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hkb)
          (keptOut_trans (keptOut_mono (Nat.le_refl _) (by omega) hkc)
            (keptOut_mono (by unfold partA; omega) (by unfold partA; omega) hkd)))
      · simp only [primitiveSteps_append, inputs_append', afterSteps_append]; rw [hia, hib, hic, hid]; rfl
    -- Unroll for j in [2, 1, 0]
    rw [wpG_bind]
    simp only [List.forIn_cons, List.forIn_nil]
    rw [wpG_bind]
    refine wpG_mono _ (fun r2 b2 ⟨hr2, t2, hs2, hn2, hm2, hp2, hk2, hi2⟩ => ?_) b1 (oneJ 2 (by decide) b1 s1 zero hp0 hk01)
    subst hr2; dsimp only
    let s2 := afterSteps E I s1 (primitiveSteps t2)
    have hk02 : KeptOut carriesA (carriesA + 120) s s2 := keptOut_trans hk01 (keptOut_mono (by omega) (Nat.le_refl _) hk2)
    rw [wpG_bind]
    refine wpG_mono _ (fun r3 b3 ⟨hr3, t3, hs3, hn3, hm3, hp3, hk3, hi3⟩ => ?_) b2 (oneJ 1 (by decide) b2 s2 _ hp2 hk02)
    subst hr3; dsimp only
    let s3 := afterSteps E I s2 (primitiveSteps t3)
    have hk03 : KeptOut carriesA (carriesA + 120) s s3 := keptOut_trans hk02 (keptOut_mono (by omega) (Nat.le_refl _) hk3)
    rw [wpG_bind]
    refine wpG_mono _ (fun r4 b4 ⟨hr4, t4, hs4, hn4, hm4, hp4, hk4, hi4⟩ => ?_) b3 (oneJ 0 (by decide) b3 s3 _ hp3 hk03)
    subst hr4; dsimp only
    rw [wpG_pure]
    let s4 := afterSteps E I s3 (primitiveSteps t4)
    have hk04 : KeptOut carriesA (carriesA + 120) s s4 := keptOut_trans hk03 (keptOut_mono (by omega) (Nat.le_refl _) hk4)
    -- addTo part part part
    rw [wpG_bind]
    refine wpG_mono (addTo partA partA partA) (fun _ b5 ⟨t5, hs5, hn5, hm5, hp5, hk5, hi5⟩ => ?_) b4
      (step_addTo E I w partA partA partA (by unfold partA; omega) hp4 hp4)
    let s5 := afterSteps E I s4 (primitiveSteps t5)
    have hk05 : KeptOut carriesA (carriesA + 120) s s5 :=
      keptOut_trans hk04 (keptOut_mono (by unfold partA; omega) (by unfold partA; omega) hk5)
    -- if id ≥ 1 then mulAddTo part fourth (block (23 + id))
    have hstep_f : wpG (if 1 ≤ id then mulAddTo partA fourthA (blocksA + 24 * (23 + id)) else pure ())
        (fun _ b6 => ∃ t6, b6.steps.toList = b5.steps.toList ++ t6 ∧ b6.next = b5.next ∧ b6.marks = b5.marks ∧
          let s6 := afterSteps E I s5 (primitiveSteps t6)
          s6.elts partA = some (Weigh.carryOf β (eqTab xw) id) ∧
          KeptOut digitA (carriesA + 120) s5 s6 ∧ inputs E I w (primitiveSteps t6) s5 = []) b5 := by
      have hce := carryPart_eq β (eqTab xw) id
      dsimp only at hce
      by_cases hge : 1 ≤ id
      · rw [ite_eq_left hge] at hce ⊢
        refine wpG_mono _ (fun _ b6 ⟨t6, hs6, hn6, hm6, hv6, hk6, hi6⟩ =>
          ⟨t6, hs6, hn6, hm6, by rw [hv6]; exact congrArg some hce,
            keptOut_mono (by unfold partA; omega) (by unfold partA; omega) hk6, hi6⟩) b5
          (step_mulAddTo E I w partA fourthA (blocksA + 24 * (23 + id)) (by unfold partA; omega) hp5
            ((hk05.1 _ (by omega)).trans h4.1)
            ((hk05.1 _ (by have := (hblk (23 + id) (by omega)).2; omega)).trans (hblk _ (by omega)).1))
      · rw [ite_eq_right hge] at hce ⊢
        rw [wpG_pure]
        exact ⟨[], (List.append_nil _).symm, rfl, rfl, by change s5.elts partA = _; rw [hp5]; exact congrArg some hce, keptOut_refl _ _ _, rfl⟩
    apply wpG_ite_do
    rw [wpG_bind]
    refine wpG_mono _ (fun _ b6 ⟨t6, hs6, hn6, hm6, hp6, hk6, hi6⟩ => ?_) b5 hstep_f
    let s6 := afterSteps E I s5 (primitiveSteps t6)
    have hcar_s6 : s6.elts carriesA = some (if id < 2 then CommRingOps.mul acc (ringPow β 128) else acc) :=
      (hk6.1 _ (by omega)).trans ((hk5.1 _ (by unfold partA; omega)).trans
        ((hk4.1 _ (by omega)).trans ((hk3.1 _ (by omega)).trans ((hk2.1 _ (by omega)).trans
          ((hk1.1 _ (by unfold partA; omega)).trans hcar0')))))
    rw [wpG_bind]
    refine wpG_mono (addTo carriesA carriesA partA) (fun _ b7 ⟨t7, hs7, hn7, hm7, hcar7, hk7, hi7⟩ => ?_) b6
      (step_addTo E I w carriesA carriesA partA (by omega) hcar_s6 hp6)
    rw [wpG_pure]
    refine ⟨rfl, t0 ++ (t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7),
      by simp only [hs7, hs6, hs5, hs4, hs3, hs2, hs1, hs0, List.append_assoc],
      by rw [hn7, hn6, hn5, hn4, hn3, hn2, hn1],
      by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0], ?_, ?_, ?_⟩
    · have hev : afterSteps E I sx (primitiveSteps (t0 ++ (t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7))) =
          afterSteps E I s6 (primitiveSteps t7) := by
        simp only [primitiveSteps_append, afterSteps_append]; rfl
      rw [hev]; exact hcar7
    · have hev : afterSteps E I sx (primitiveSteps (t0 ++ (t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6 ++ t7))) =
          afterSteps E I s6 (primitiveSteps t7) := by
        simp only [primitiveSteps_append, afterSteps_append]; rfl
      rw [hev]
      exact keptOut_trans (keptOut_trans hk05 (keptOut_mono (by omega) (Nat.le_refl _) hk6))
        (keptOut_mono (Nat.le_refl _) (by omega) hk7)
    · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
      rw [hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7]; rfl
  -- Unroll for id in [2, 1, 0]
  rw [wpG_bind]
  simp only [List.forIn_cons, List.forIn_nil]
  rw [wpG_bind]
  refine wpG_mono _ (fun r1 b1 ⟨hr1, t1, hs1, hn1, hm1, hc1, hk1, hi1⟩ => ?_) b
    (oneId 2 (by decide) b s zero (by omega) (by omega) hcar0 (keptOut_refl _ _ _))
  subst hr1; dsimp only
  let s1 := afterSteps E I s (primitiveSteps t1)
  rw [wpG_bind]
  refine wpG_mono _ (fun r2 b2 ⟨hr2, t2, hs2, hn2, hm2, hc2, hk2, hi2⟩ => ?_) b1
    (oneId 1 (by decide) b1 s1 _ (by rw [hn1]; omega) (by rw [hn1]; omega) hc1 hk1)
  subst hr2; dsimp only
  let s2 := afterSteps E I s1 (primitiveSteps t2)
  rw [wpG_bind]
  refine wpG_mono _ (fun r3 b3 ⟨hr3, t3, hs3, hn3, hm3, hc3, hk3, hi3⟩ => ?_) b2
    (oneId 0 (by decide) b2 s2 _ (by rw [hn2, hn1]; omega) (by rw [hn2, hn1]; omega) hc2 hk2)
  subst hr3; dsimp only
  rw [wpG_pure, wpG_pure]
  refine ⟨t1 ++ t2 ++ t3, by simp only [hs3, hs2, hs1, List.append_assoc],
    by rw [hn3, hn2, hn1]; omega, by rw [hm3, hm2, hm1], ?_, ?_, ?_⟩
  · have hev : afterSteps E I s (primitiveSteps (t1 ++ t2 ++ t3)) = afterSteps E I s2 (primitiveSteps t3) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev, hc3]
    apply congrArg some
    exact carries_horner_eq β xw
  · have hev : afterSteps E I s (primitiveSteps (t1 ++ t2 ++ t3)) = afterSteps E I s2 (primitiveSteps t3) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]; exact hk3
  · simp only [primitiveSteps_append, inputs_append', afterSteps_append]; rw [hi1, hi2, hi3]; rfl

/-- `pairs` loop (`Wired.lean:599-604`): fills `pairs + 24*i = pairOf s (X.p.take 2) i * γ^i` and leaves `gc = γ^nch`. -/
theorem step_pairsLoop (oneA aA xA xbA gammaA pairsA gcA c nch : Nat)
    {b : Build} {s : VSt} {γ : Ext} {X : Weigh.Pt Ext} {sv : List Ext}
    (hxp : X.p.length = 6) (hsv : sv.length = c) (hnch_fit : ∀ i, i < nch → 2 * i < c)
    (hw : 24 ≤ pairsA ∧ w + 24 ≤ pairsA)
    (hlay : gcA = pairsA + 24 * nch ∧ b.next = gcA + 24)
    (hgc0 : s.elts gcA = some one)
    (h1 : s.elts oneA = some one ∧ oneA + 24 ≤ pairsA)
    (hgam : s.elts gammaA = some γ ∧ gammaA + 24 ≤ pairsA)
    (ha : ∀ i, ∀ h : i < c, s.elts (aA + 24 * i) = some (sv[i]'(by omega)) ∧ aA + 24 * i + 24 ≤ pairsA)
    (hxp_s : ∀ i, ∀ h : i < 2, s.elts (xA + 24 * 5 + 24 * i) = some (X.p[i]'(by omega)) ∧ xA + 24 * 5 + 24 * i + 24 ≤ pairsA)
    (hco6 : s.elts (xbA + 48 * 6) = some (CommRingOps.sub one (X.p[1]'(by omega))) ∧ xbA + 48 * 6 + 24 ≤ pairsA) :
    wpG (for i in [0:nch] do
          let at_ := pairsA + 24 * i
          let e ← eqOf oneA (aA + 48 * i) (xA + 24 * 5) (if 2 * i + 1 < c then 2 else 1)
          if 2 * i + 1 ≥ c then mulTo e e (xbA + 48 * 6)
          mulTo at_ e gcA
          mulTo gcA gcA gammaA)
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next + 72 * nch ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          (∀ i, i < nch → s'.elts (pairsA + 24 * i) = some (CommRingOps.mul (Weigh.pairOf sv (X.p.take 2) i) (ringPow γ i))) ∧
          s'.elts gcA = some (ringPow γ nch) ∧
          KeptOut pairsA (b.next + 72 * nch) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = b.next + 72 * i ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      (∀ j, j < i → sx.elts (pairsA + 24 * j) = some (CommRingOps.mul (Weigh.pairOf sv (X.p.take 2) j) (ringPow γ j))) ∧
      sx.elts gcA = some (ringPow γ i) ∧
      KeptOut pairsA (b.next + 72 * nch) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_range 0 nch () _ Inv _ (fun i hi _ bx ⟨tx, hsx, hnx, hmx, hpx, hgx, hkx, hix⟩ => ?_)
    (fun _ bx ⟨tx, hsx, hnx, hmx, hpx, hgx, hkx, hix⟩ => by
      rw [show nch - 0 = nch from Nat.sub_zero nch] at hnx hpx hgx
      exact ⟨tx, hsx, hnx, hmx, hpx, hgx, hkx, hix⟩)
    b ⟨[], (List.append_nil _).symm, by omega, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, hgc0, keptOut_refl _ _ _, rfl⟩
  simp only [Nat.zero_add]
  have hi' : i < nch := by omega
  have h2i : 2 * i < c := hnch_fit i hi'
  let sx := afterSteps E I s (primitiveSteps tx)
  have h1x : sx.elts oneA = some one := (hkx.1 _ (by omega)).trans h1.1
  have hgamx : sx.elts gammaA = some γ := (hkx.1 _ (by omega)).trans hgam.1
  -- Evaluate eqOf + optional mulTo e e (co 6)
  have he_step : wpG (do
        let e ← eqOf oneA (aA + 48 * i) (xA + 24 * 5) (if 2 * i + 1 < c then 2 else 1)
        (if 2 * i + 1 ≥ c then mulTo e e (xbA + 48 * 6) else pure ())
        pure e)
      (fun e b1 => ∃ t1, b1.steps.toList = bx.steps.toList ++ t1 ∧ e = bx.next ∧
        b1.next = bx.next + 72 ∧ b1.marks = bx.marks ∧
        let s1 := afterSteps E I sx (primitiveSteps t1)
        s1.elts e = some (Weigh.pairOf sv (X.p.take 2) i) ∧
        KeptOut bx.next (bx.next + 72) sx s1 ∧
        inputs E I w (primitiveSteps t1) sx = []) bx := by
    have hpc := pairOf_from_code sv X.p hxp i (by omega)
    by_cases hlt : 2 * i + 1 < c
    · rw [ite_eq_left hlt, wpG_bind]
      rw [dite_eq_left (by omega : 2 * i + 1 < sv.length)] at hpc
      refine wpG_mono (eqOf oneA (aA + 48 * i) (xA + 24 * 5) 2)
        (fun e b1 ⟨t1, hs1, he1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
        (step_eqOf E I w oneA (aA + 48 * i) (xA + 24 * 5) 2 (as := [sv[2 * i]'(by omega), sv[2 * i + 1]'(by omega)])
          (cs := X.p.take 2) (by omega) h1x (by omega) rfl (by rw [List.length_take, hxp]; decide)
          (fun j hj => by
            rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
            · rw [show aA + 48 * i + 24 * 0 = aA + 24 * (2 * i) by omega]
              exact (hkx.1 _ (by have := (ha (2 * i) h2i).2; omega)).trans (ha (2 * i) h2i).1
            · rw [show aA + 48 * i + 24 * 1 = aA + 24 * (2 * i + 1) by omega]
              exact (hkx.1 _ (by have := (ha (2 * i + 1) hlt).2; omega)).trans (ha (2 * i + 1) hlt).1)
          (fun j hj => by rw [List.getElem_take]; exact (hkx.1 _ (by have := (hxp_s j hj).2; omega)).trans (hxp_s j hj).1)
          (fun j hj => by have := (ha (2 * i + j) (by omega)).2; omega)
          (fun j hj => by have := (hxp_s j hj).2; omega))
      rw [ite_eq_right (by omega : ¬ 2 * i + 1 ≥ c), wpG_bind, wpG_pure, wpG_pure]
      exact ⟨t1, hs1, he1, hn1, hm1, by rw [hv1, hpc], hk1, hi1⟩
    · rw [ite_eq_right hlt, wpG_bind]
      rw [dite_eq_right (by omega : ¬ 2 * i + 1 < sv.length)] at hpc
      refine wpG_mono (eqOf oneA (aA + 48 * i) (xA + 24 * 5) 1)
        (fun e b1 ⟨t1, hs1, he1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
        (step_eqOf E I w oneA (aA + 48 * i) (xA + 24 * 5) 1 (as := [sv[2 * i]'(by omega)])
          (cs := [X.p[0]'(by omega)]) (by omega) h1x (by omega) rfl rfl
          (fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0
            rw [show aA + 48 * i + 24 * 0 = aA + 24 * (2 * i) by omega]
            exact (hkx.1 _ (by have := (ha (2 * i) h2i).2; omega)).trans (ha (2 * i) h2i).1)
          (fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0
            exact (hkx.1 _ (by have := (hxp_s 0 (by decide)).2; omega)).trans (hxp_s 0 (by decide)).1)
          (fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0
            have := (ha (2 * i) h2i).2; omega)
          (fun j hj => by
            have hj0 : j = 0 := by omega
            subst hj0
            have := (hxp_s 0 (by decide)).2; omega))
      subst he1
      let s1 := afterSteps E I sx (primitiveSteps t1)
      rw [ite_eq_left (by omega : 2 * i + 1 ≥ c), wpG_bind]
      refine wpG_mono (mulTo bx.next bx.next (xbA + 48 * 6))
        (fun _ b2 ⟨t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1
        (step_mulTo E I w bx.next bx.next (xbA + 48 * 6) (by omega) hv1
          ((hk1.1 _ (by omega)).trans ((hkx.1 _ (by omega)).trans hco6.1)))
      rw [wpG_pure]
      refine ⟨t1 ++ t2, by rw [hs2, hs1, List.append_assoc], rfl, hn2.trans hn1, hm2.trans hm1, ?_, ?_, ?_⟩
      · rw [primitiveSteps_append, afterSteps_append, hv2, hpc]
      · rw [primitiveSteps_append, afterSteps_append]; exact keptOut_trans hk1 (keptOut_mono (Nat.le_refl _) (by omega) hk2)
      · rw [primitiveSteps_append, inputs_append', hi1, hi2]; rfl
  apply wpG_eqOf_ite
  rw [wpG_bind]
  refine wpG_mono _ (fun e b1 ⟨t1, hs1, he1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx he_step
  subst he1
  let s1 := afterSteps E I sx (primitiveSteps t1)
  rw [wpG_bind]
  refine wpG_mono (mulTo (pairsA + 24 * i) bx.next gcA)
    (fun _ b2 ⟨t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1
    (step_mulTo E I w (pairsA + 24 * i) bx.next gcA (by omega) hv1 ((hk1.1 _ (by omega)).trans hgx))
  let s2 := afterSteps E I s1 (primitiveSteps t2)
  rw [wpG_bind]
  refine wpG_mono (mulTo gcA gcA gammaA)
    (fun _ b3 ⟨t3, hs3, hn3, hm3, hv3, hk3, hi3⟩ => ?_) b2
    (step_mulTo E I w gcA gcA gammaA (by omega)
      ((hk2.1 _ (by omega)).trans ((hk1.1 _ (by omega)).trans hgx))
      ((hk2.1 _ (by omega)).trans ((hk1.1 _ (by omega)).trans hgamx)))
  rw [wpG_pure]
  refine ⟨tx ++ (t1 ++ t2 ++ t3), by simp only [hs3, hs2, hs1, hsx, List.append_assoc],
    by rw [hn3, hn2, hn1, hnx]; omega, by rw [hm3, hm2, hm1, hmx], ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3))) = afterSteps E I s2 (primitiveSteps t3) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]
    by_cases hji : j < i
    · exact (hk3.1 _ (by omega)).trans ((hk2.1 _ (by omega)).trans ((hk1.1 _ (by omega)).trans (hpx j hji)))
    · have : j = i := by omega
      subst this; exact (hk3.1 _ (by omega)).trans hv2
  · have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3))) = afterSteps E I s2 (primitiveSteps t3) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev, hv3]
    apply congrArg some
    show CommRingOps.mul (ringPow γ i) γ = CommRingOps.mul γ (ringPow γ i)
    exact mul_comm _ _
  · have hev : afterSteps E I s (primitiveSteps (tx ++ (t1 ++ t2 ++ t3))) = afterSteps E I s2 (primitiveSteps t3) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]
    exact keptOut_trans hkx (keptOut_trans (keptOut_mono (by omega) (by omega) hk1)
      (keptOut_trans (keptOut_mono (by omega) (by omega) hk2) (keptOut_mono (by omega) (by omega) hk3)))
  · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
    rw [hix, hi1, hi2, hi3]; rfl

/-- `hot` loop (`Wired.lean:607-614`): Horner over `slot ∈ [3,2,1,0]` and `b ∈ [0..2]`. -/
theorem step_hotLoop (hotA tA gcA naughtA pairsA sixteenA blocksA nch : Nat)
    {b : Build} {s : VSt} {γ : Ext} {X : Weigh.Pt Ext} {sv : List Ext}
    (hnch12 : nch ≤ 12)
    (hwt : 24 ≤ tA ∧ w + 24 ≤ tA) (hwh : 24 ≤ hotA ∧ w + 24 ≤ hotA)
    (hth : tA + 24 ≤ hotA)
    (hhot0 : s.elts hotA = some zero)
    (h0 : s.elts naughtA = some zero ∧ naughtA + 24 ≤ tA)
    (hgc : s.elts gcA = some (ringPow γ nch) ∧ (gcA + 24 ≤ tA ∨ (tA + 24 ≤ gcA ∧ gcA + 24 ≤ hotA)))
    (hpairs : ∀ i, i < nch →
      s.elts (pairsA + 24 * i) = some (CommRingOps.mul (Weigh.pairOf sv (X.p.take 2) i) (ringPow γ i)) ∧
      tA + 24 ≤ pairsA + 24 * i ∧ pairsA + 24 * i + 24 ≤ hotA)
    (h16 : ∀ j, j < 16 → s.elts (sixteenA + 24 * j) = some (eqTab (X.p.drop 2) j) ∧
      tA + 24 ≤ sixteenA + 24 * j ∧ sixteenA + 24 * j + 24 ≤ hotA)
    (hblk : ∀ j, j < 3 → s.elts (blocksA + 24 * (28 + j)) = some (eqTab X.w (28 + j)) ∧
      blocksA + 24 * (28 + j) + 24 ≤ tA) :
    wpG (for slot in [3, 2, 1, 0] do
          if slot < 3 then mulTo hotA hotA gcA
          for b in [0:3] do
            let cs := (List.range nch).filter fun i => (12 * slot + i) / 16 = b
            if !cs.isEmpty then
              copyTo tA naughtA
              for i in cs do mulAddTo tA (pairsA + 24 * i) (sixteenA + 24 * ((12 * slot + i) % 16))
              mulAddTo hotA tA (blocksA + 24 * (28 + b)))
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          let slotVal (slot : Nat) := Dsig.LastProof.combine γ ((List.range nch).map fun i =>
            CommRingOps.mul (CommRingOps.mul (Weigh.pairOf sv (X.p.take 2) i)
              (eqTab (X.p.drop 2) ((12 * slot + i) % 16))) (eqTab X.w (28 + (12 * slot + i) / 16)))
          let gc := ringPow γ nch
          s'.elts hotA = some (add (CommRingOps.mul (add (CommRingOps.mul (add (CommRingOps.mul
            (add zero (slotVal 3)) gc) (slotVal 2)) gc) (slotVal 1)) gc) (slotVal 0)) ∧
          Keep2 tA hotA s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  let KeepHT := Keep2 tA hotA
  have kht_refl : ∀ s1, KeepHT s1 s1 := Keep2.refl tA hotA
  have kht_trans : ∀ {s1 s2 s3}, KeepHT s1 s2 → KeepHT s2 s3 → KeepHT s1 s3 := fun h1 h2 =>
    ⟨fun z a b => (h2.1 z a b).trans (h1.1 z a b), fun z a b => (h2.2 z a b).trans (h1.2 z a b)⟩
  have kht_t : ∀ {s1 s2}, KeptOut tA (tA + 24) s1 s2 → KeepHT s1 s2 := fun h =>
    ⟨fun z a _ => h.1 z a, fun z a _ => h.2 z a⟩
  have kht_h : ∀ {s1 s2}, KeptOut hotA (hotA + 24) s1 s2 → KeepHT s1 s2 := fun h =>
    ⟨fun z _ b => h.1 z b, fun z _ b => h.2 z b⟩
  have oneSlot : ∀ (slot : Nat) (hslot : slot < 4) (bx : Build) (sx : VSt) (acc : Ext),
      sx.elts hotA = some acc → KeepHT s sx →
      wpG (do
            if slot < 3 then mulTo hotA hotA gcA
            for b in [0:3] do
              let cs := (List.range nch).filter fun i => (12 * slot + i) / 16 = b
              if !cs.isEmpty then
                copyTo tA naughtA
                for i in cs do mulAddTo tA (pairsA + 24 * i) (sixteenA + 24 * ((12 * slot + i) % 16))
                mulAddTo hotA tA (blocksA + 24 * (28 + b))
            pure (ForInStep.yield PUnit.unit))
        (fun r b' =>
          r = ForInStep.yield PUnit.unit ∧
          ∃ tail, b'.steps.toList = bx.steps.toList ++ tail ∧ b'.next = bx.next ∧ b'.marks = bx.marks ∧
            let s' := afterSteps E I sx (primitiveSteps tail)
            let sv_slot := Dsig.LastProof.combine γ ((List.range nch).map fun i =>
              CommRingOps.mul (CommRingOps.mul (Weigh.pairOf sv (X.p.take 2) i)
                (eqTab (X.p.drop 2) ((12 * slot + i) % 16))) (eqTab X.w (28 + (12 * slot + i) / 16)))
            s'.elts hotA = some (add (if slot < 3 then CommRingOps.mul acc (ringPow γ nch) else acc) sv_slot) ∧
            KeepHT s s' ∧
            inputs E I w (primitiveSteps tail) sx = []) bx := by
    intro slot hslot bx sx acc hacc hksx
    have hstep0 : wpG (if slot < 3 then mulTo hotA hotA gcA else pure ())
        (fun _ b0 => ∃ t0, b0.steps.toList = bx.steps.toList ++ t0 ∧ b0.next = bx.next ∧ b0.marks = bx.marks ∧
          let s0 := afterSteps E I sx (primitiveSteps t0)
          s0.elts hotA = some (if slot < 3 then CommRingOps.mul acc (ringPow γ nch) else acc) ∧
          KeepHT s s0 ∧ inputs E I w (primitiveSteps t0) sx = []) bx := by
      by_cases hlt : slot < 3
      · rw [ite_eq_left hlt]
        refine wpG_mono _ (fun _ b0 ⟨t0, hs0, hn0, hm0, hv0, hk0, hi0⟩ =>
          ⟨t0, hs0, hn0, hm0, by rw [ite_eq_left hlt]; exact hv0, kht_trans hksx (kht_h hk0), hi0⟩) bx
          (step_mulTo E I w hotA hotA gcA ⟨hwh.1, .inl hwh.2⟩ hacc ((hksx.1 _ (by omega) (by omega)).trans hgc.1))
      · rw [ite_eq_right hlt, wpG_pure]
        exact ⟨[], (List.append_nil _).symm, rfl, rfl, by rw [ite_eq_right hlt]; exact hacc, hksx, rfl⟩
    apply wpG_ite_do
    rw [wpG_bind]
    refine wpG_mono _ (fun _ b0 ⟨t0, hs0, hn0, hm0, hacc0, hk0, hi0⟩ => ?_) bx hstep0
    let s0 := afterSteps E I sx (primitiveSteps t0)
    let acc0 := if slot < 3 then CommRingOps.mul acc (ringPow γ nch) else acc
    let bSum (bk : Nat) := ((List.range nch).filter fun i => (12 * slot + i) / 16 = bk).foldl
      (fun a i => add a (CommRingOps.mul (CommRingOps.mul (Weigh.pairOf sv (X.p.take 2) i) (ringPow γ i))
        (eqTab (X.p.drop 2) ((12 * slot + i) % 16)))) zero
    have oneB : ∀ (bk : Nat) (hbk : bk < 3) (by_ : Build) (sy : VSt) (cur : Ext),
        sy.elts hotA = some cur → KeepHT s sy →
        wpG (let cs := (List.range nch).filter fun i => (12 * slot + i) / 16 = bk
             if !cs.isEmpty then do
               copyTo tA naughtA
               for i in cs do mulAddTo tA (pairsA + 24 * i) (sixteenA + 24 * ((12 * slot + i) % 16))
               mulAddTo hotA tA (blocksA + 24 * (28 + bk))
               pure (ForInStep.yield PUnit.unit)
             else pure (ForInStep.yield PUnit.unit))
          (fun r b' =>
            r = ForInStep.yield PUnit.unit ∧
            ∃ t, b'.steps.toList = by_.steps.toList ++ t ∧ b'.next = by_.next ∧ b'.marks = by_.marks ∧
              let s' := afterSteps E I sy (primitiveSteps t)
              s'.elts hotA = some (add cur (CommRingOps.mul (bSum bk) (eqTab X.w (28 + bk)))) ∧
              KeepHT s s' ∧ inputs E I w (primitiveSteps t) sy = []) by_ := by
      intro bk hbk by_ sy cur hcur hksy
      dsimp only
      let cs := (List.range nch).filter fun i => (12 * slot + i) / 16 = bk
      cases hempty : cs.isEmpty with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [wpG_pure]
        have hcs_nil : cs = [] := List.isEmpty_iff.mp hempty
        refine ⟨rfl, [], (List.append_nil _).symm, rfl, rfl, ?_, hksy, rfl⟩
        change sy.elts hotA = _
        rw [hcur]; apply congrArg some
        have : bSum bk = zero := by unfold bSum; change cs.foldl _ zero = zero; rw [hcs_nil]; rfl
        rw [this, zero_mul, add_zero]
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        rw [wpG_bind]
        refine wpG_mono (copyTo tA naughtA) (fun _ ba ⟨ta, hsa, hna, hma, hta, hka, hia⟩ => ?_) by_
          (step_copyTo E I w tA naughtA ⟨hwt.1, .inl hwt.2⟩ ((hksy.1 _ (by omega) (by omega)).trans h0.1))
        let sa := afterSteps E I sy (primitiveSteps ta)
        have hksa := kht_trans hksy (kht_t hka)
        rw [wpG_bind]
        refine wpG_mono _ (fun _ bb ⟨tb, hsb, hnb, hmb, htb, hkb, hib⟩ => ?_) ba
          (step_mulAddList E I w tA (fun i => pairsA + 24 * i) (fun i => sixteenA + 24 * ((12 * slot + i) % 16)) cs
            (va := fun i => CommRingOps.mul (Weigh.pairOf sv (X.p.take 2) i) (ringPow γ i))
            (vb := fun i => eqTab (X.p.drop 2) ((12 * slot + i) % 16)) ⟨hwt.1, .inl hwt.2⟩ hta
            (fun i hi => by
              have hi' : i < nch := List.mem_range.mp (List.mem_filter.mp hi).1
              exact ⟨(hksa.1 _ (by have := (hpairs i hi').2; omega) (by have := (hpairs i hi').2; omega)).trans (hpairs i hi').1,
                by have := (hpairs i hi').2; omega⟩)
            (fun i _ => by
              have hm : (12 * slot + i) % 16 < 16 := Nat.mod_lt _ (by decide)
              exact ⟨(hksa.1 _ (by have := (h16 _ hm).2; omega) (by have := (h16 _ hm).2; omega)).trans (h16 _ hm).1,
                by have := (h16 _ hm).2; omega⟩))
        let sb := afterSteps E I sa (primitiveSteps tb)
        have hksb := kht_trans hksa (kht_t hkb)
        rw [wpG_bind]
        refine wpG_mono (mulAddTo hotA tA (blocksA + 24 * (28 + bk)))
          (fun _ bc ⟨tc, hsc, hnc, hmc, htc, hkc, hic⟩ => ?_) bb
          (step_mulAddTo E I w hotA tA (blocksA + 24 * (28 + bk)) ⟨hwh.1, .inl hwh.2⟩
            ((hkb.1 _ (by omega)).trans ((hka.1 _ (by omega)).trans hcur)) htb
            ((hksb.1 _ (by have := (hblk bk hbk).2; omega) (by have := (hblk bk hbk).2; omega)).trans (hblk bk hbk).1))
        rw [wpG_pure]
        refine ⟨rfl, ta ++ (tb ++ tc), by simp only [hsc, hsb, hsa, List.append_assoc],
          by rw [hnc, hnb, hna], by rw [hmc, hmb, hma], ?_, ?_, ?_⟩
        · have hev : afterSteps E I sy (primitiveSteps (ta ++ (tb ++ tc))) = afterSteps E I sb (primitiveSteps tc) := by
            simp only [primitiveSteps_append, afterSteps_append]; rfl
          rw [hev]; exact htc
        · have hev : afterSteps E I sy (primitiveSteps (ta ++ (tb ++ tc))) = afterSteps E I sb (primitiveSteps tc) := by
            simp only [primitiveSteps_append, afterSteps_append]; rfl
          rw [hev]; exact kht_trans hksb (kht_h hkc)
        · simp only [primitiveSteps_append, inputs_append', afterSteps_append]; rw [hia, hib, hic]; rfl
    -- Unroll for b in [0:3]
    rw [wpG_bind, Std.Legacy.Range.forIn_eq_forIn_range']
    change wpG (forIn [0, 1, 2] PUnit.unit _) _ b0
    simp only [List.forIn_cons, List.forIn_nil]
    rw [wpG_bind]
    refine wpG_mono _ (fun r1 b1 ⟨hr1, t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) b0 (oneB 0 (by decide) b0 s0 acc0 hacc0 hk0)
    subst hr1; dsimp only
    let s1 := afterSteps E I s0 (primitiveSteps t1)
    rw [wpG_bind]
    refine wpG_mono _ (fun r2 b2 ⟨hr2, t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1 (oneB 1 (by decide) b1 s1 _ hv1 hk1)
    subst hr2; dsimp only
    let s2 := afterSteps E I s1 (primitiveSteps t2)
    rw [wpG_bind]
    refine wpG_mono _ (fun r3 b3 ⟨hr3, t3, hs3, hn3, hm3, hv3, hk3, hi3⟩ => ?_) b2 (oneB 2 (by decide) b2 s2 _ hv2 hk2)
    subst hr3; dsimp only
    rw [wpG_pure, wpG_pure]
    refine ⟨rfl, t0 ++ (t1 ++ t2 ++ t3), by simp only [hs3, hs2, hs1, hs0, List.append_assoc],
      by rw [hn3, hn2, hn1, hn0], by rw [hm3, hm2, hm1, hm0], ?_, ?_, ?_⟩
    · have hev : afterSteps E I sx (primitiveSteps (t0 ++ (t1 ++ t2 ++ t3))) = afterSteps E I s2 (primitiveSteps t3) := by
        simp only [primitiveSteps_append, afterSteps_append]; rfl
      rw [hev, hv3]
      apply congrArg some
      rw [← hot_slot_eq γ X sv nch slot hnch12 hslot]
      dsimp only [bSum]
      field_alg
    · have hev : afterSteps E I sx (primitiveSteps (t0 ++ (t1 ++ t2 ++ t3))) = afterSteps E I s2 (primitiveSteps t3) := by
        simp only [primitiveSteps_append, afterSteps_append]; rfl
      rw [hev]; exact hk3
    · simp only [primitiveSteps_append, inputs_append', afterSteps_append]; rw [hi0, hi1, hi2, hi3]; rfl
  -- Unroll for slot in [3, 2, 1, 0]
  rw [wpG_bind]
  simp only [List.forIn_cons, List.forIn_nil]
  rw [wpG_bind]
  refine wpG_mono _ (fun r1 b1 ⟨hr1, t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) b (oneSlot 3 (by decide) b s zero hhot0 (kht_refl s))
  subst hr1; dsimp only
  let s1 := afterSteps E I s (primitiveSteps t1)
  rw [wpG_bind]
  refine wpG_mono _ (fun r2 b2 ⟨hr2, t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1 (oneSlot 2 (by decide) b1 s1 _ hv1 hk1)
  subst hr2; dsimp only
  let s2 := afterSteps E I s1 (primitiveSteps t2)
  rw [wpG_bind]
  refine wpG_mono _ (fun r3 b3 ⟨hr3, t3, hs3, hn3, hm3, hv3, hk3, hi3⟩ => ?_) b2 (oneSlot 1 (by decide) b2 s2 _ hv2 hk2)
  subst hr3; dsimp only
  let s3 := afterSteps E I s2 (primitiveSteps t3)
  rw [wpG_bind]
  refine wpG_mono _ (fun r4 b4 ⟨hr4, t4, hs4, hn4, hm4, hv4, hk4, hi4⟩ => ?_) b3 (oneSlot 0 (by decide) b3 s3 _ hv3 hk3)
  subst hr4; dsimp only
  rw [wpG_pure, wpG_pure]
  refine ⟨t1 ++ t2 ++ t3 ++ t4, by simp only [hs4, hs3, hs2, hs1, List.append_assoc],
    by rw [hn4, hn3, hn2, hn1], by rw [hm4, hm3, hm2, hm1], ?_, ?_, ?_⟩
  · have hev : afterSteps E I s (primitiveSteps (t1 ++ t2 ++ t3 ++ t4)) = afterSteps E I s3 (primitiveSteps t4) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]; exact hv4
  · have hev : afterSteps E I s (primitiveSteps (t1 ++ t2 ++ t3 ++ t4)) = afterSteps E I s3 (primitiveSteps t4) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]; exact hk4
  · simp only [primitiveSteps_append, inputs_append', afterSteps_append]; rw [hi1, hi2, hi3, hi4]; rfl

end BodyHelpers

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.Keep2.refl
  SolanaLift.LastProof.OpeningRun.Weight.tooth_third_word
  SolanaLift.LastProof.OpeningRun.Weight.step_pairsG
  SolanaLift.LastProof.OpeningRun.Weight.step_eqPowersExt_weight
  SolanaLift.LastProof.OpeningRun.Weight.step_along
  SolanaLift.LastProof.OpeningRun.Weight.step_carries
  SolanaLift.LastProof.OpeningRun.Weight.step_pairsLoop
  SolanaLift.LastProof.OpeningRun.Weight.step_hotLoop

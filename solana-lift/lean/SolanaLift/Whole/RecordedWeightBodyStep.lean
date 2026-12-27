-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.RecordedWeightBody
import SolanaLift.Whole.RecordedWeightState

/-!
# Full `wpG` evaluation of `weightBodyG` (`Wired.lean:529-640`)

Chains all seven products (cells, rows, reads, wires, public rows, raw selector,
hashing + optional columns) from `FrontValues` and the opening point `X`, proving
that `weightBodyG` emits the exact seed, coordinates, and 7 grouped products of
`Weight.expected` while preserving `xb`, `FrontValues`, and `BatchState`.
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

/-- The canonical `Weigh.Split p.k (Front.coins p name I)` slicing `s`, `zh`, and `kappa`. -/
def splitOf (p : Plan) (name : List UInt64) (I : Bytes) : Weigh.Split p.k (Front.coins p name I) :=
  let c := Front.coins p name I
  have hs : c.s.length = p.k + 5 := by simp [c, Front.coins, coinsS]
  have hzh : c.zh.length = 11 + p.k := by simp [c, Front.coins, coinsZh, Plan.n]
  have hkap : c.kappa.length = 14 := by simp [c, Front.coins, coinsKappa]
  { sl := c.s.take 5
    sh := c.s.drop 5
    zc := c.zh.take p.k
    zw := (c.zh.drop p.k).take 5
    zp := (c.zh.drop p.k).drop 5
    ki := c.kappa.take 6
    ku := (c.kappa.drop 6).take 6
    ke := (c.kappa.drop 6).drop 6
    s := (List.take_append_drop 5 c.s).symm
    hsl := by rw [List.length_take, hs]; omega
    zh := by rw [List.take_append_drop, List.take_append_drop]
    hzc := by rw [List.length_take, hzh]; omega
    hzw := by rw [List.length_take, List.length_drop, hzh]; omega
    hzp := by rw [List.length_drop, List.length_drop, hzh]; omega
    kappa := by rw [List.take_append_drop, List.take_append_drop]
    hki := by rw [List.length_take, hkap]; omega
    hku := by rw [List.length_take, List.length_drop, hkap]; omega
    hke := by rw [List.length_drop, List.length_drop, hkap] }

/-- Address where `closingG` begins after `weightBodyG`. -/
def closeN (p : Plan) (B : Nat) : Nat :=
  B + 48 * p.n + 24 * 13 + 24 * (121 + 4 * p.nch)

/-- Memory outside `[spLo, spHi) ∪ [bLo, bHi)` is untouched in both `elts` and `wds`. -/
def KeptBody (spLo spHi bLo bHi : Nat) (s s' : VSt) : Prop :=
  (∀ z, (z + 24 ≤ spLo ∨ spHi ≤ z) → (z + 24 ≤ bLo ∨ bHi ≤ z) → s'.elts z = s.elts z) ∧
  (∀ z, (z + 8 ≤ spLo ∨ spHi ≤ z) → (z + 8 ≤ bLo ∨ bHi ≤ z) → s'.wds z = s.wds z)

theorem keptBody_trans {a b c d : Nat} {s1 s2 s3 : VSt}
    (h1 : KeptBody a b c d s1 s2) (h2 : KeptBody a b c d s2 s3) : KeptBody a b c d s1 s3 :=
  ⟨fun z x y => (h2.1 z x y).trans (h1.1 z x y), fun z x y => (h2.2 z x y).trans (h1.2 z x y)⟩

theorem keptBody_of_b {a b c d lo hi : Nat} {s1 s2 : VSt}
    (hlo : c ≤ lo) (hhi : hi ≤ d) (h : KeptOut lo hi s1 s2) : KeptBody a b c d s1 s2 :=
  ⟨fun z _ hy => h.1 z (by omega), fun z _ hy => h.2 z (by omega)⟩

theorem keptBody_of_sp {a b c d lo hi : Nat} {s1 s2 : VSt}
    (hlo : a ≤ lo) (hhi : hi ≤ b) (h : KeptOut lo hi s1 s2) : KeptBody a b c d s1 s2 :=
  ⟨fun z hx _ => h.1 z (by omega), fun z hx _ => h.2 z (by omega)⟩

/-- Helper for `for i in [lo : hi] do mulTo dst dst (src i)` with `lo ≤ hi`. -/
theorem step_mulRange (E : Env) (I : Bytes) (w dst lo hi : Nat) (src : Nat → Nat)
    {b : Build} {s : VSt} {v0 : Ext} {fv : Nat → Ext} (hle : lo ≤ hi)
    (hw : 24 ≤ dst ∧ (w + 24 ≤ dst ∨ dst + 24 ≤ w))
    (hd : s.elts dst = some v0)
    (hsrc : ∀ j, lo ≤ j → j < hi → s.elts (src j) = some (fv (j - lo)) ∧ (src j + 24 ≤ dst ∨ dst + 24 ≤ src j)) :
    wpG (for i in [lo : hi] do mulTo dst dst (src i))
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          s'.elts dst = some (CommRingOps.mul v0 (Dsig.LastProof.prodTo fv (hi - lo))) ∧
          KeptOut dst (dst + 24) s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  let Inv : Nat → Unit → Build → Prop := fun i _ bx =>
    ∃ tail, bx.steps.toList = b.steps.toList ++ tail ∧ bx.next = b.next ∧ bx.marks = b.marks ∧
      let sx := afterSteps E I s (primitiveSteps tail)
      sx.elts dst = some (CommRingOps.mul v0 (Dsig.LastProof.prodTo fv i)) ∧
      KeptOut dst (dst + 24) s sx ∧
      inputs E I w (primitiveSteps tail) s = []
  refine wpG_forIn_range lo hi () _ Inv _ (fun i hlt _ bx ⟨tx, hsx, hnx, hmx, hdx, hkx, hix⟩ => ?_)
    (fun _ bx h => h)
    b ⟨[], (List.append_nil _).symm, rfl, rfl, by change s.elts dst = _; rw [hd]; simp [Dsig.LastProof.prodTo, mul_one], keptOut_refl _ _ _, rfl⟩
  let sx := afterSteps E I s (primitiveSteps tx)
  have hj := hsrc (lo + i) (by omega) (by omega)
  have hval : sx.elts (src (lo + i)) = some (fv i) := by
    have := (hkx.1 _ hj.2).trans hj.1
    rwa [show lo + i - lo = i by omega] at this
  rw [wpG_bind]
  refine wpG_mono (mulTo dst dst (src (lo + i))) (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
    (step_mulTo E I w dst dst (src (lo + i)) hw hdx hval)
  rw [wpG_pure]
  refine ⟨tx ++ t1, by rw [hs1, hsx, List.append_assoc], hn1.trans hnx, hm1.trans hmx, ?_, ?_, ?_⟩
  · rw [primitiveSteps_append, afterSteps_append, hv1]
    apply congrArg some
    show CommRingOps.mul (CommRingOps.mul v0 (Dsig.LastProof.prodTo fv i)) (fv i) =
      CommRingOps.mul v0 (CommRingOps.mul (Dsig.LastProof.prodTo fv i) (fv i))
    exact mul_assoc _ _ _
  · rw [primitiveSteps_append, afterSteps_append]; exact keptOut_trans hkx hk1
  · rw [primitiveSteps_append, inputs_append', hix, hi1]; rfl

/-- Helper for `for i in [0:3] do put (.dot t low (blocks + 24*i) (32 - i)); mulAddTo ofWords (g + 24*(9+i)) t`.
Returns the exact 2-slot frame `Keep2 tA ofWordsA`, preserving all values between `tA` and `ofWordsA`. -/
theorem step_ofWordsLoop (E : Env) (I : Bytes) (w ofWordsA tA lowA blocksA gA : Nat)
    {b : Build} {s : VSt} {γ : Ext} {sl xw : List Ext}
    (hw1 : 24 ≤ tA ∧ w + 24 ≤ tA) (hw2 : 24 ≤ ofWordsA ∧ w + 24 ≤ ofWordsA)
    (htw : tA + 24 ≤ ofWordsA)
    (h0 : s.elts ofWordsA = some zero)
    (hlow : ∀ j, j < 32 → s.elts (lowA + 24 * j) = some (eqTab sl j) ∧
      tA + 24 ≤ lowA + 24 * j ∧ lowA + 24 * j + 24 ≤ ofWordsA)
    (hblk : ∀ j, j < 32 → s.elts (blocksA + 24 * j) = some (eqTab xw j) ∧ blocksA + 24 * j + 24 ≤ tA)
    (hgam : ∀ i, i < 3 → s.elts (gA + 24 * (9 + i)) = some (ringPow γ (9 + i)) ∧ gA + 24 * (9 + i) + 24 ≤ tA) :
    wpG (for i in [0:3] do
          put (.dot tA lowA (blocksA + 24 * i) (32 - i))
          mulAddTo ofWordsA (gA + 24 * (9 + i)) tA)
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = b.next ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          s'.elts ofWordsA = some (add (add (add zero
            (CommRingOps.mul (ringPow γ 9) (Weigh.wordsFrom sl xw 0)))
            (CommRingOps.mul (ringPow γ 10) (Weigh.wordsFrom sl xw 1)))
            (CommRingOps.mul (ringPow γ 11) (Weigh.wordsFrom sl xw 2))) ∧
          Keep2 tA ofWordsA s s' ∧
          inputs E I w (primitiveSteps tail) s = []) b := by
  have oneI : ∀ (i : Nat) (hi : i < 3) (bx : Build) (sx : VSt) (acc : Ext),
      sx.elts ofWordsA = some acc → Keep2 tA ofWordsA s sx →
      wpG (do put (.dot tA lowA (blocksA + 24 * i) (32 - i)); mulAddTo ofWordsA (gA + 24 * (9 + i)) tA; pure (ForInStep.yield PUnit.unit))
        (fun r b' =>
          r = ForInStep.yield PUnit.unit ∧
          ∃ t, b'.steps.toList = bx.steps.toList ++ t ∧ b'.next = bx.next ∧ b'.marks = bx.marks ∧
            let s' := afterSteps E I sx (primitiveSteps t)
            s'.elts ofWordsA = some (add acc (CommRingOps.mul (ringPow γ (9 + i)) (Weigh.wordsFrom sl xw i))) ∧
            Keep2 tA ofWordsA s s' ∧ inputs E I w (primitiveSteps t) sx = []) bx := by
    intro i hi bx sx acc hacc hksx
    rw [wpG_bind]
    refine wpG_mono (put (.dot tA lowA (blocksA + 24 * i) (32 - i)))
      (fun _ b1 ⟨t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) bx
      (step_dot E I w tA lowA (blocksA + 24 * i) (32 - i) (av := eqTab sl) (cv := fun j => eqTab xw (i + j)) (by omega)
        (fun j hj => (hksx.1 _ (by have := (hlow j (by omega)).2; omega) (by have := (hlow j (by omega)).2; omega)).trans (hlow j (by omega)).1)
        (fun j hj => by
          rw [show blocksA + 24 * i + 24 * j = blocksA + 24 * (i + j) by omega]
          exact (hksx.1 _ (by have := (hblk (i + j) (by omega)).2; omega) (by have := (hblk (i + j) (by omega)).2; omega)).trans (hblk _ (by omega)).1))
    let s1 := afterSteps E I sx (primitiveSteps t1)
    rw [wpG_bind]
    refine wpG_mono (mulAddTo ofWordsA (gA + 24 * (9 + i)) tA)
      (fun _ b2 ⟨t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1
      (step_mulAddTo E I w ofWordsA (gA + 24 * (9 + i)) tA (by omega)
        ((hk1.1 _ (by omega)).trans hacc)
        ((hk1.1 _ (by have := (hgam i hi).2; omega)).trans
          ((hksx.1 _ (by have := (hgam i hi).2; omega) (by have := (hgam i hi).2; omega)).trans (hgam i hi).1))
        hv1)
    rw [wpG_pure]
    refine ⟨rfl, t1 ++ t2, by rw [hs2, hs1, List.append_assoc], hn2.trans hn1, hm2.trans hm1, ?_, ?_, ?_⟩
    · rw [primitiveSteps_append, afterSteps_append]; exact hv2
    · rw [primitiveSteps_append, afterSteps_append]
      exact ⟨fun z a b => (hk2.1 z b).trans ((hk1.1 z a).trans (hksx.1 z a b)),
             fun z a b => (hk2.2 z b).trans ((hk1.2 z a).trans (hksx.2 z a b))⟩
    · rw [primitiveSteps_append, inputs_append', hi1, hi2]; rfl
  rw [wpG_bind, Std.Legacy.Range.forIn_eq_forIn_range']
  change wpG (forIn [0, 1, 2] PUnit.unit _) _ b
  simp only [List.forIn_cons, List.forIn_nil]
  rw [wpG_bind]
  refine wpG_mono _ (fun r1 b1 ⟨hr1, t1, hs1, hn1, hm1, hv1, hk1, hi1⟩ => ?_) b
    (oneI 0 (by decide) b s zero h0 ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
  subst hr1; dsimp only
  let s1 := afterSteps E I s (primitiveSteps t1)
  rw [wpG_bind]
  refine wpG_mono _ (fun r2 b2 ⟨hr2, t2, hs2, hn2, hm2, hv2, hk2, hi2⟩ => ?_) b1 (oneI 1 (by decide) b1 s1 _ hv1 hk1)
  subst hr2; dsimp only
  let s2 := afterSteps E I s1 (primitiveSteps t2)
  rw [wpG_bind]
  refine wpG_mono _ (fun r3 b3 ⟨hr3, t3, hs3, hn3, hm3, hv3, hk3, hi3⟩ => ?_) b2 (oneI 2 (by decide) b2 s2 _ hv2 hk2)
  subst hr3; dsimp only
  rw [wpG_pure, wpG_pure]
  refine ⟨t1 ++ t2 ++ t3, by simp only [hs3, hs2, hs1, List.append_assoc],
    by rw [hn3, hn2, hn1], by rw [hm3, hm2, hm1], ?_, ?_, ?_⟩
  · have hev : afterSteps E I s (primitiveSteps (t1 ++ t2 ++ t3)) = afterSteps E I s2 (primitiveSteps t3) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]; exact hv3
  · have hev : afterSteps E I s (primitiveSteps (t1 ++ t2 ++ t3)) = afterSteps E I s2 (primitiveSteps t3) := by
      simp only [primitiveSteps_append, afterSteps_append]; rfl
    rw [hev]; exact hk3
  · simp only [primitiveSteps_append, inputs_append', afterSteps_append]; rw [hi1, hi2, hi3]; rfl

/-- A `Gen` program whose `.next` increment is the constant `d`, independent of the initial `Build`. -/
private def HasDelta {α : Type} (g : Gen α) (d : Nat) : Prop :=
  ∀ b : Build, (g.run b).2.next = b.next + d

private theorem hd_pure {α : Type} {a : α} : HasDelta (pure a : Gen α) 0 :=
  fun _ => (Nat.add_zero _).symm

private theorem hd_put {st : Step} : HasDelta (put st) 0 :=
  fun _ => (Nat.add_zero _).symm

private theorem hd_room {n : Nat} : HasDelta (room n) (24 * n) :=
  fun _ => rfl

private theorem hd_bind {α β : Type} {g : Gen α} {f : α → Gen β} {d1 d2 : Nat}
    (hg : HasDelta g d1) (hf : ∀ x, HasDelta (f x) d2) : HasDelta (g >>= f) (d1 + d2) := fun b => by
  change ((f (g.run b).1).run (g.run b).2).2.next = b.next + (d1 + d2)
  rw [hf, hg, Nat.add_assoc]

private theorem hd_ite {α : Type} {c : Prop} [Decidable c] {t e : Gen α} {d : Nat}
    (ht : HasDelta t d) (he : HasDelta e d) : HasDelta (if c then t else e) d := fun b => by
  by_cases h : c
  · rw [ite_eq_left h]; exact ht b
  · rw [ite_eq_right h]; exact he b

private theorem hd_eq {α : Type} {g : Gen α} {d1 d2 : Nat} (h : HasDelta g d1) (heq : d1 = d2) : HasDelta g d2 :=
  heq ▸ h

private theorem hd_forIn_list0 {α : Type} {l : List α} {u : Unit} {f : α → Unit → Gen (ForInStep Unit)}
    (hf : ∀ x u, HasDelta (f x u) 0) : HasDelta (forIn l u f) 0 := by
  induction l generalizing u with
  | nil => exact hd_pure
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine hd_eq (hd_bind (d2 := 0) (hf x u) fun r => ?_) rfl
    cases r with
    | done u' => exact hd_pure
    | yield u' => exact ih

private theorem hd_forIn_range0 {r : Std.Legacy.Range} {f : Nat → Unit → Gen (ForInStep Unit)}
    (hf : ∀ i u, HasDelta (f i u) 0) : HasDelta (forIn r PUnit.unit f) 0 := fun b => by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact hd_forIn_list0 hf b

private theorem wpG_withRoomsAt_of {α : Type} (g : Gen α) (at_ count : Nat) (Q : α → Build → Prop) (b : Build)
    (h1 : (g.run { b with next := at_ }).2.next ≤ at_ + 24 * count →
      wpG g (fun a b' => Q a { b' with next := b.next, top := max b.top b'.top }) { b with next := at_ })
    (h2 : wpG g (fun a b' => Q a { b' with next := b.next }) b) :
    wpG (withRoomsAt at_ count g) Q b := by
  rw [wpG_withRoomsAt]
  unfold wpG at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  split
  · rename_i hle; exact h1 hle
  · change wpG (withRooms g) Q b
    rw [wpG_withRooms]
    exact h2

private theorem hd_copy {d a : Nat} : HasDelta (copyTo d a) 0 := hd_put
private theorem hd_mul {d a c : Nat} : HasDelta (mulTo d a c) 0 := hd_ite hd_put hd_put
private theorem hd_add {d a c : Nat} : HasDelta (addTo d a c) 0 := hd_put
private theorem hd_sub {d a c : Nat} : HasDelta (subTo d a c) 0 := hd_put
private theorem hd_mulAdd {d a c : Nat} : HasDelta (mulAddTo d a c) 0 := hd_put
private theorem hd_shiftTo {p : Plan} {o n0 f t amt cnt : Nat} : HasDelta (shiftTo p o n0 f t amt cnt) 0 :=
  hd_eq (hd_bind hd_copy fun _ => hd_bind hd_copy fun _ => hd_put) rfl
private theorem hd_fMulNew {a c : Nat} : HasDelta (fMulNew a c) 24 :=
  hd_eq (hd_bind hd_room fun _ => hd_bind hd_mul fun _ => hd_pure) rfl
private theorem hd_fSubNew {a c : Nat} : HasDelta (fSubNew a c) 24 :=
  hd_eq (hd_bind hd_room fun _ => hd_bind hd_sub fun _ => hd_pure) rfl
private theorem hd_eqTableNew {x n : Nat} : HasDelta (eqTableNew x n) (24 * 2 ^ n) :=
  hd_eq (hd_bind hd_room fun _ => hd_bind hd_put fun _ => hd_pure) (by omega)
private theorem hd_dotNew {a c n : Nat} : HasDelta (dotNew a c n) 24 :=
  hd_eq (hd_bind hd_room fun _ => hd_bind hd_put fun _ => hd_pure) rfl
private theorem hd_eqOf {o a c n : Nat} : HasDelta (eqOf o a c n) 72 := by
  unfold eqOf
  refine hd_eq (hd_bind hd_room fun _ => hd_bind hd_copy fun _ =>
    hd_bind hd_room fun _ => hd_bind hd_room fun _ =>
    hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_mul fun _ =>
      hd_bind hd_add fun _ => hd_bind hd_sub fun _ => hd_bind hd_sub fun _ =>
      hd_bind hd_add fun _ => hd_bind hd_mul fun _ => hd_pure) rfl) fun _ => hd_pure) rfl
private theorem hd_shiftTableG {o n0 cnt : Nat} {a : Nat → Option Nat} {c : Nat → Nat} :
    HasDelta (shiftTableG o n0 cnt a c) (24 * (3 * cnt) + 24) := by
  unfold shiftTableG
  refine hd_eq (hd_bind hd_room fun _ => hd_bind hd_room fun _ =>
    hd_bind (hd_forIn_range0 fun i _ => ?_) fun _ => hd_pure) (by omega)
  cases a i
  · exact hd_eq (hd_bind hd_sub fun _ => hd_bind hd_copy fun _ => hd_bind hd_copy fun _ => hd_pure) rfl
  · exact hd_eq (hd_bind hd_mul fun _ => hd_bind hd_sub fun _ => hd_bind hd_sub fun _ =>
      hd_bind hd_sub fun _ => hd_bind hd_sub fun _ => hd_bind hd_add fun _ => hd_pure) rfl

set_option maxHeartbeats 800000 in
private theorem nextShift_hashWeightsG (p : Plan) (one naught gamma x xb blocks zh kappa : Nat) :
    ∃ d, HasDelta (hashWeightsG p one naught gamma x xb blocks zh kappa) d := by
  unfold hashWeightsG
  refine ⟨_, hd_bind hd_room fun _ => hd_bind hd_copy fun _ =>
    hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_mul fun _ => hd_pure) rfl) fun _ =>
    hd_bind hd_room fun _ => hd_bind hd_room fun _ =>
    hd_bind hd_shiftTableG fun _ =>
    hd_bind hd_room fun _ => hd_bind hd_copy fun _ =>
    hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_mul fun _ => hd_pure) rfl) fun _ =>
    hd_bind hd_room fun _ => hd_bind hd_shiftTo fun _ =>
    hd_bind hd_room fun _ => hd_bind hd_shiftTo fun _ =>
    hd_bind hd_room fun _ => hd_bind hd_copy fun _ =>
    hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_mul fun _ => hd_pure) rfl) fun _ =>
    hd_bind hd_fSubNew fun _ =>
    hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_sub fun _ => hd_bind hd_mul fun _ => hd_pure) rfl) fun _ =>
    hd_bind hd_sub fun _ =>
    hd_bind hd_fMulNew fun _ => hd_bind hd_mulAdd fun _ => hd_bind hd_mulAdd fun _ =>
    hd_bind hd_eqOf fun _ => hd_bind hd_eqOf fun _ =>
    hd_bind hd_eqTableNew fun _ =>
    hd_bind hd_room fun _ =>
    hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_copy fun _ =>
      hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_add fun _ => hd_pure) rfl) fun _ => hd_pure) rfl) fun _ =>
    hd_bind hd_room fun _ =>
    hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_copy fun _ =>
      hd_ite (hd_eq (hd_bind hd_add fun _ => hd_pure) rfl) hd_pure) rfl) fun _ =>
    hd_bind hd_room fun _ =>
    hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_put fun _ => hd_pure) rfl) fun _ =>
    hd_bind hd_room fun _ => hd_bind hd_room fun _ =>
    hd_bind hd_copy fun _ => hd_bind hd_copy fun _ =>
    hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_mulAdd fun _ => hd_bind hd_mulAdd fun _ => hd_pure) rfl) fun _ =>
    hd_bind hd_shiftTableG fun _ =>
    hd_bind hd_room fun _ => hd_bind hd_room fun _ =>
    hd_bind (hd_forIn_list0 fun ⟨_, _⟩ _ =>
      hd_ite (hd_eq (hd_bind hd_mul fun _ => hd_pure) rfl)
        (hd_eq (hd_bind hd_shiftTo fun _ => hd_bind hd_add fun _ =>
          hd_ite (hd_eq (hd_bind hd_copy fun _ => hd_bind hd_mul fun _ => hd_pure) rfl)
            (hd_eq (hd_bind hd_mul fun _ => hd_pure) rfl)) rfl)) fun _ =>
    hd_bind hd_room fun _ =>
    hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_copy fun _ =>
      hd_bind hd_mulAdd fun _ => hd_bind hd_mulAdd fun _ => hd_pure) rfl) fun _ =>
    hd_bind hd_dotNew fun _ =>
    hd_bind hd_room fun _ =>
    hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_put fun _ => hd_pure) rfl) fun _ =>
    hd_bind hd_eqTableNew fun _ => hd_bind hd_eqTableNew fun _ =>
    hd_bind hd_room fun _ => hd_bind hd_copy fun _ =>
    hd_bind (hd_forIn_list0 fun _ _ => hd_eq (hd_bind hd_mulAdd fun _ => hd_pure) rfl) fun _ =>
    hd_bind hd_mul fun _ => hd_bind hd_copy fun _ =>
    hd_bind (hd_forIn_list0 fun _ _ => hd_eq (hd_bind hd_mulAdd fun _ => hd_pure) rfl) fun _ =>
    hd_bind hd_mulAdd fun _ =>
    hd_bind hd_shiftTableG fun _ => hd_bind hd_shiftTo fun _ =>
    hd_bind hd_mulAdd fun _ => hd_bind hd_eqOf fun _ =>
    hd_bind hd_mul fun _ => hd_bind hd_mulAdd fun _ =>
    hd_bind hd_fMulNew fun _ => hd_bind hd_mulAdd fun _ =>
    hd_bind hd_mulAdd fun _ => hd_bind hd_mulAdd fun _ =>
    hd_bind hd_mulAdd fun _ => hd_bind hd_mul fun _ =>
    hd_bind hd_mul fun _ => hd_bind hd_mulAdd fun _ =>
    hd_bind hd_mulAdd fun _ =>
    hd_bind hd_fMulNew fun _ => hd_bind hd_add fun _ =>
    hd_bind hd_mulAdd fun _ =>
    hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_mulAdd fun _ => hd_pure) rfl) fun _ =>
    hd_bind hd_mulAdd fun _ => hd_bind hd_mul fun _ =>
    hd_bind hd_mulAdd fun _ =>
    hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_mulAdd fun _ => hd_pure) rfl) fun _ =>
    hd_bind hd_fMulNew fun _ => hd_bind hd_mul fun _ =>
    hd_bind hd_mulAdd fun _ =>
    hd_bind hd_fMulNew fun _ => hd_bind hd_mulAdd fun _ =>
    hd_bind hd_mulAdd fun _ =>
    show HasDelta _ (match p.cols with
      | none => 0
      | some _ => 24 * 2 ^ 2 + (24 * 1 + (0 + (0 + ((72 + (24 + (72 + (0 + (0 + 0))))) + (0 + ((72 + (24 + (72 + (0 + (0 + 0))))) + (0 + 0)))))))) from by
      cases p.cols with
      | none => exact hd_pure
      | some ab =>
        dsimp only
        exact hd_bind hd_eqTableNew fun _ =>
          hd_bind hd_room fun _ => hd_bind hd_copy fun _ =>
          hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_mulAdd fun _ => hd_pure) rfl) fun _ =>
          hd_bind (hd_bind hd_eqOf fun _ => hd_bind hd_fMulNew fun _ =>
            hd_bind hd_eqOf fun _ => hd_bind hd_mul fun _ =>
            hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_mul fun _ => hd_pure) rfl) fun _ => hd_pure) fun _ =>
          hd_bind hd_mulAdd fun _ =>
          hd_bind (hd_bind hd_eqOf fun _ => hd_bind hd_fMulNew fun _ =>
            hd_bind hd_eqOf fun _ => hd_bind hd_mul fun _ =>
            hd_bind (hd_forIn_range0 fun _ _ => hd_eq (hd_bind hd_mul fun _ => hd_pure) rfl) fun _ => hd_pure) fun _ =>
          hd_bind hd_mulAdd fun _ => hd_pure⟩

section
attribute [local irreducible] hashWeightsG

set_option maxHeartbeats 800000 in
/-- Helper for the final `inFunction <| withRoomsAt o.spare.1 o.spare.2 do ...` block (Product 7). -/
theorem step_product7 (E : Env) (I : Bytes) (p : Plan) (o : Opened) (name : List UInt64)
    (B w blkA afterA : Nat) {b : Build} {s : VSt} {X : Weigh.Pt Ext}
    (hk5 : 5 ≤ p.k) (hk6 : p.cols.isSome = true → 6 ≤ p.k)
    (hwX : X.w.length = 5) (hpX : X.p.length = 6) (hrX : X.r.length = p.k)
    (hord : 24 ≤ o.spare.1 ∧ o.x + 24 * p.n ≤ o.spare.1 ∧ o.spare.1 + 24 * o.spare.2 ≤ B ∧
      B + 48 * p.n + 24 * 13 = w ∧ blkA = w + 168 ∧ afterA = w + 24 * (118 + 4 * p.nch) ∧
      b.next = closeN p B ∧ pubAt p + 24 ≤ o.x)
    (hfv : FrontValues p name I s)
    (hx : ∀ i, ∀ h : i < p.n, s.elts (o.x + 24 * i) = some (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega)))
    (hxb : ∀ i, ∀ h : i < p.n,
      s.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))) ∧
      s.elts (B + 48 * i + 24) = some (CommRingOps.sub (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))
        (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega)))))
    (hblk : ∀ j, j < 32 → s.elts (blkA + 24 * j) = some (eqTab X.w j))
    (hafter : s.elts afterA = some (ringPow (Front.coins p name I).gamma (12 + 4 * p.nch)))
    (hnoPart : let g : Gen Unit := withRoomsAt o.spare.1 o.spare.2 do
        let reads ← hashWeightsG p cellsN (cellsN + 24) (pubAt p) o.x B blkA (hashN p) (hashN p + 24 * p.n)
        mulTo afterA afterA (pubAt p)
        mulTo afterA afterA (pubAt p)
        mulAddTo w reads afterA
      ((g.run { b with steps := #[] }).2.steps.toList).all (fun st => !st.isPart) = true) :
    let c := Front.coins p name I
    let S := splitOf p name I
    wpG (inFunction <| withRoomsAt o.spare.1 o.spare.2 do
          let reads ← hashWeightsG p cellsN (cellsN + 24) (pubAt p) o.x B blkA (hashN p) (hashN p + 24 * p.n)
          mulTo afterA afterA (pubAt p)
          mulTo afterA afterA (pubAt p)
          mulAddTo w reads afterA)
      (fun _ b' =>
        ∃ tail, b'.steps.toList = b.steps.toList ++ tail ∧ b'.next = closeN p B ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          (∀ i, ∀ h : i < p.n,
            s'.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))) ∧
            s'.elts (B + 48 * i + 24) = some (CommRingOps.sub (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))
              (CommRingOps.sub one (X.all[i]'(by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX] at h ⊢; omega))))) ∧
          KeptBody o.spare.1 (o.spare.1 + 24 * o.spare.2) B (closeN p B + 24 * hashWeightRooms p) s s' ∧
          inputs E I w (primitiveSteps tail) s =
            [(.product, CommRingOps.mul (ringPow c.gamma (14 + 4 * p.nch))
              (hashExpected p c.gamma X S.zc S.zw S.zp S.ki S.ku S.ke))]) b := by
  let c := Front.coins p name I
  let S := splitOf p name I
  have hn_eq : p.n = 11 + p.k := rfl
  have hXall_len : X.all.length = p.n := by simp [Weigh.Pt.all, Plan.n, hwX, hpX, hrX]; omega
  have hC : cellsN = heap + 128 := rfl
  have hR : rowN p = cellsN + 24 * (2 * (11 + p.k) + 14) := rfl
  have hH : hashN p = rowN p + 24 * (2 * p.k + 89) := rfl
  have hD : readN p = hashN p + 24 * (11 + p.k + 14) := rfl
  have hW : wireN p = readN p + 24 * (p.k + 9) := rfl
  have hU : pubAt p = wireN p + 24 * (p.k + 9) := rfl
  have hcn : closeN p B = w + 24 * (121 + 4 * p.nch) := by unfold closeN; omega
  have hXw_at : ∀ i (h : i < 5), X.all[i]'(by omega) = X.w[i]'(by omega) := fun i h => by
    simp only [Weigh.Pt.all, List.getElem_append_left (by omega : i < X.w.length)]
  have hXp_at : ∀ i (h : i < 6), X.all[5 + i]'(by omega) = X.p[i]'(by omega) := fun i h => by
    simp only [Weigh.Pt.all]
    rw [List.getElem_append_right (by omega : X.w.length ≤ 5 + i),
        List.getElem_append_left (by simp [hwX, hpX]; omega)]
    have heq : 5 + i - X.w.length = i := by omega
    simp only [heq]
  have hXr_at : ∀ i (h : i < p.k), X.all[11 + i]'(by omega) = X.r[i]'(by omega) := fun i h => by
    simp only [Weigh.Pt.all]
    rw [List.getElem_append_right (by omega : X.w.length ≤ 11 + i),
        List.getElem_append_right (by simp [hwX, hpX]; omega)]
    have heq : 11 + i - X.w.length - X.p.length = i := by omega
    simp only [heq]
  -- Helper: run the inner body starting at ANY safe `start` (either `o.spare.1` when it fits, or `closeN p B`)
  have runBody : ∀ (bx : Build),
      (bx.next = o.spare.1 ∧ bx.next + 24 * hashWeightRooms p ≤ o.spare.1 + 24 * o.spare.2 ∨
       bx.next = closeN p B) →
      wpG (do
            let reads ← hashWeightsG p cellsN (cellsN + 24) (pubAt p) o.x B blkA (hashN p) (hashN p + 24 * p.n)
            mulTo afterA afterA (pubAt p)
            mulTo afterA afterA (pubAt p)
            mulAddTo w reads afterA)
        (fun _ b' =>
          ∃ tail, b'.steps.toList = bx.steps.toList ++ tail ∧
            b'.next = bx.next + 24 * hashWeightRooms p ∧ b'.marks = bx.marks ∧
            let s' := afterSteps E I s (primitiveSteps tail)
            (∀ i, ∀ h : i < p.n,
              s'.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by omega))) ∧
              s'.elts (B + 48 * i + 24) = some (CommRingOps.sub (X.all[i]'(by omega)) (CommRingOps.sub one (X.all[i]'(by omega))))) ∧
            KeptBody o.spare.1 (o.spare.1 + 24 * o.spare.2) B (closeN p B + 24 * hashWeightRooms p) s s' ∧
            inputs E I w (primitiveSteps tail) s =
              [(.product, CommRingOps.mul (ringPow c.gamma (14 + 4 * p.nch))
                (hashExpected p c.gamma X S.zc S.zw S.zp S.ki S.ku S.ke))]) bx := by
    intro bx hloc
    have hdisj : 24 ≤ bx.next ∧ (w + 24 ≤ bx.next ∨ bx.next + 24 * hashWeightRooms p ≤ w) := by
      rcases hloc with ⟨h1, h2⟩ | h1 <;> omega
    have hlo_pre : ∀ z, z + 24 ≤ o.x + 24 * p.n → z + 24 ≤ bx.next ∨ bx.next + 24 * hashWeightRooms p ≤ z := by
      intro z hz; rcases hloc with ⟨h1, h2⟩ | h1 <;> omega
    have hlo_xb : ∀ i, i < p.n → B + 48 * i + 48 ≤ bx.next ∨ bx.next + 24 * hashWeightRooms p ≤ B + 48 * i := by
      intro i hi; rcases hloc with ⟨h1, h2⟩ | h1 <;> omega
    have hlo_blk : ∀ j, j < 32 → blkA + 24 * j + 24 ≤ bx.next ∨ bx.next + 24 * hashWeightRooms p ≤ blkA + 24 * j := by
      intro j hj; rcases hloc with ⟨h1, h2⟩ | h1 <;> omega
    have hlo_aft : afterA + 24 ≤ bx.next ∨ bx.next + 24 * hashWeightRooms p ≤ afterA := by
      rcases hloc with ⟨h1, h2⟩ | h1 <;> omega
    have hin : HashInputs p cellsN (cellsN + 24) (pubAt p) o.x B blkA (hashN p) (hashN p + 24 * p.n)
        bx.next (bx.next + 24 * hashWeightRooms p) c.gamma X S.zc S.zw S.zp S.ki S.ku S.ke s :=
      { hk := hk5, hw := hwX, hp := hpX, hr := hrX,
        hzc := S.hzc, hzw := S.hzw, hzp := S.hzp, hki := S.hki, hku := S.hku, hke := S.hke,
        h1 := ⟨hfv.one, hlo_pre _ (by omega)⟩,
        h0 := ⟨hfv.naught, hlo_pre _ (by omega)⟩,
        hg := ⟨hfv.gamma, hlo_pre _ (by omega)⟩,
        hxw := fun i hi => ⟨by rw [← hXw_at i hi]; exact hx i (by omega), hlo_pre _ (by omega)⟩,
        hxp := fun i hi => ⟨by rw [show o.x + 24 * 5 + 24 * i = o.x + 24 * (5 + i) by omega, ← hXp_at i hi]; exact hx (5 + i) (by omega), hlo_pre _ (by omega)⟩,
        hxr := fun i hi => ⟨by rw [show o.x + 24 * 11 + 24 * i = o.x + 24 * (11 + i) by omega, ← hXr_at i hi]; exact hx (11 + i) (by omega), hlo_pre _ (by omega)⟩,
        hco := fun i hi => ⟨by rw [← hXr_at i hi]; exact (hxb (11 + i) (by omega)).1, by have := hlo_xb (11 + i) (by omega); omega⟩,
        hblk := fun j hj => ⟨hblk j hj, hlo_blk j hj⟩,
        hzhc := fun i hi => ⟨by have := hfv.zh i (by omega); simpa [S, splitOf, c, Front.coins, coinsZh] using this, hlo_pre _ (by omega)⟩,
        hzhw := fun i hi => ⟨by
          rw [show hashN p + 24 * p.k + 24 * i = hashN p + 24 * (p.k + i) by omega]
          have := hfv.zh (p.k + i) (by omega)
          simpa [S, splitOf, c, Front.coins, coinsZh] using this, hlo_pre _ (by omega)⟩,
        hzhp := fun i hi => ⟨by
          rw [show hashN p + 24 * (p.k + 5) + 24 * i = hashN p + 24 * (p.k + 5 + i) by omega]
          have := hfv.zh (p.k + 5 + i) (by omega)
          simpa [S, splitOf, c, Front.coins, coinsZh] using this, hlo_pre _ (by omega)⟩,
        hkap := fun hcol =>
          ⟨fun i hi => ⟨by have := hfv.kappa hcol i (by omega); simpa [S, splitOf, c, Front.coins, coinsKappa] using this, hlo_pre _ (by omega)⟩,
           fun i hi => ⟨by
             rw [show hashN p + 24 * p.n + 24 * 6 + 24 * i = hashN p + 24 * p.n + 24 * (6 + i) by omega]
             have := hfv.kappa hcol (6 + i) (by omega)
             simpa [S, splitOf, c, Front.coins, coinsKappa] using this, hlo_pre _ (by omega)⟩,
           fun i hi => ⟨by
             rw [show hashN p + 24 * p.n + 24 * 12 + 24 * i = hashN p + 24 * p.n + 24 * (12 + i) by omega]
             have := hfv.kappa hcol (12 + i) (by omega)
             simpa [S, splitOf, c, Front.coins, coinsKappa] using this, hlo_pre _ (by omega)⟩⟩ }
    rw [wpG_bind]
    refine wpG_mono _ (fun reads b1 ⟨t1, hs1, hreads_eq, hn1, hm1, hreads, hk1, hi1⟩ => ?_) bx
      (step_hashWeightsG E I w p cellsN (cellsN + 24) (pubAt p) o.x B blkA (hashN p) (hashN p + 24 * p.n) hk6 hdisj hin)
    let s1 := afterSteps E I s (primitiveSteps t1)
    have hgam1 : s1.elts (pubAt p) = some c.gamma := (hk1.1 _ (hlo_pre _ (by omega))).trans hfv.gamma
    have haft1 : s1.elts afterA = some (ringPow c.gamma (12 + 4 * p.nch)) := (hk1.1 _ hlo_aft).trans hafter
    rw [wpG_bind]
    refine wpG_mono (mulTo afterA afterA (pubAt p)) (fun _ b2 ⟨t2, hs2, hn2, hm2, haft2, hk2, hi2⟩ => ?_) b1
      (step_mulTo E I w afterA afterA (pubAt p) (by omega) haft1 hgam1)
    let s2 := afterSteps E I s1 (primitiveSteps t2)
    rw [wpG_bind]
    refine wpG_mono (mulTo afterA afterA (pubAt p)) (fun _ b3 ⟨t3, hs3, hn3, hm3, haft3, hk3, hi3⟩ => ?_) b2
      (step_mulTo E I w afterA afterA (pubAt p) (by omega) haft2 ((hk2.1 _ (by omega)).trans hgam1))
    let s3 := afterSteps E I s2 (primitiveSteps t3)
    have hreads_away : reads + 24 ≤ afterA ∨ afterA + 24 ≤ reads := by
      rw [hreads_eq]; rcases hloc with ⟨h1, h2⟩ | h1 <;> (unfold hashWeightRooms at *; split at * <;> omega)
    have hreads3 : s3.elts reads = some (hashExpected p c.gamma X S.zc S.zw S.zp S.ki S.ku S.ke) :=
      (hk3.1 _ hreads_away).trans ((hk2.1 _ hreads_away).trans hreads)
    refine wpG_mono (mulAddTo w reads afterA) (fun _ b4 ⟨t4, hs4, hn4, hm4, hk4, hi4⟩ => ?_) b3
      (step_mulAddTo_weight E I w reads afterA hreads3 haft3)
    have hpow14 : CommRingOps.mul (CommRingOps.mul (ringPow c.gamma (12 + 4 * p.nch)) c.gamma) c.gamma =
        ringPow c.gamma (14 + 4 * p.nch) := by
      have h1 := ringPow_add' c.gamma 2 (12 + 4 * p.nch)
      rw [show 14 + 4 * p.nch = 2 + (12 + 4 * p.nch) by omega, h1]
      change _ = CommRingOps.mul (CommRingOps.mul c.gamma (CommRingOps.mul c.gamma one)) _
      rw [mul_one]; field_alg
    have hkb1 : KeptBody o.spare.1 (o.spare.1 + 24 * o.spare.2) B (closeN p B + 24 * hashWeightRooms p) s s1 := by
      rcases hloc with ⟨h1, h2⟩ | h1
      · exact keptBody_of_sp (by omega) (by omega) hk1
      · exact keptBody_of_b (by omega) (by omega) hk1
    have hkb_all : KeptBody o.spare.1 (o.spare.1 + 24 * o.spare.2) B (closeN p B + 24 * hashWeightRooms p) s
        (afterSteps E I s3 (primitiveSteps t4)) :=
      keptBody_trans hkb1 (keptBody_trans (keptBody_of_b (by omega) (by omega) hk2)
        (keptBody_trans (keptBody_of_b (by omega) (by omega) hk3) (keptBody_of_b (by omega) (by omega) hk4)))
    refine ⟨t1 ++ (t2 ++ t3 ++ t4), by simp only [hs4, hs3, hs2, hs1, List.append_assoc],
      by rw [hn4, hn3, hn2, hn1], by rw [hm4, hm3, hm2, hm1], ?_, ?_, ?_⟩
    · intro i hi
      have hev : afterSteps E I s (primitiveSteps (t1 ++ (t2 ++ t3 ++ t4))) = afterSteps E I s3 (primitiveSteps t4) := by
        simp only [primitiveSteps_append, afterSteps_append]; rfl
      rw [hev]
      have hxb_keep : ∀ z, B ≤ z → z + 24 ≤ B + 48 * p.n → (afterSteps E I s3 (primitiveSteps t4)).elts z = s.elts z :=
        fun z hz1 hz2 =>
          (hk4.1 z (by omega)).trans ((hk3.1 z (by omega)).trans ((hk2.1 z (by omega)).trans
            (hk1.1 z (by rcases hloc with ⟨h1, h2⟩ | h1 <;> omega))))
      exact ⟨(hxb_keep _ (by omega) (by omega)).trans (hxb i hi).1,
             (hxb_keep _ (by omega) (by omega)).trans (hxb i hi).2⟩
    · have hev : afterSteps E I s (primitiveSteps (t1 ++ (t2 ++ t3 ++ t4))) = afterSteps E I s3 (primitiveSteps t4) := by
        simp only [primitiveSteps_append, afterSteps_append]; rfl
      rw [hev]; exact hkb_all
    · simp only [primitiveSteps_append, inputs_append', afterSteps_append]
      rw [hi1, hi2, hi3, hi4]
      simp only [List.nil_append]
      apply congrArg (fun x => [(Kind.product, x)])
      rw [hpow14, mul_comm]
  -- Now wrap runBody with withRoomsAt and inFunction!
  obtain ⟨d_hw, hd_hw⟩ := nextShift_hashWeightsG p cellsN (cellsN + 24) (pubAt p) o.x B blkA (hashN p) (hashN p + 24 * p.n)
  have hd_body : HasDelta (do
        let reads ← hashWeightsG p cellsN (cellsN + 24) (pubAt p) o.x B blkA (hashN p) (hashN p + 24 * p.n)
        mulTo afterA afterA (pubAt p)
        mulTo afterA afterA (pubAt p)
        mulAddTo w reads afterA) (d_hw + (0 + (0 + 0))) :=
    hd_bind hd_hw fun _ => hd_bind hd_mul fun _ => hd_bind hd_mul fun _ => hd_mulAdd
  let d_body := d_hw + (0 + (0 + 0))
  have h2 := runBody { b with steps := #[] } (.inr hord.2.2.2.2.2.2.1)
  unfold wpG at h2
  obtain ⟨t2, hs2, hn2, hm2, hxb2, hkb2, hi2⟩ := h2
  have hd_eq : d_body = 24 * hashWeightRooms p := by
    have h0 := hd_body { b with steps := #[] }
    dsimp only at h0 hn2
    rw [hord.2.2.2.2.2.2.1] at h0 hn2
    omega
  rw [wpG_inFunction]
  have hwa : wpG (withRoomsAt o.spare.1 o.spare.2 do
        let reads ← hashWeightsG p cellsN (cellsN + 24) (pubAt p) o.x B blkA (hashN p) (hashN p + 24 * p.n)
        mulTo afterA afterA (pubAt p)
        mulTo afterA afterA (pubAt p)
        mulAddTo w reads afterA)
      (fun _ b' =>
        ∃ tail, b'.steps.toList = tail ∧ b'.next = closeN p B ∧ b'.marks = b.marks ∧
          let s' := afterSteps E I s (primitiveSteps tail)
          (∀ i, ∀ h : i < p.n,
            s'.elts (B + 48 * i) = some (CommRingOps.sub one (X.all[i]'(by omega))) ∧
            s'.elts (B + 48 * i + 24) = some (CommRingOps.sub (X.all[i]'(by omega)) (CommRingOps.sub one (X.all[i]'(by omega))))) ∧
          KeptBody o.spare.1 (o.spare.1 + 24 * o.spare.2) B (closeN p B + 24 * hashWeightRooms p) s s' ∧
          inputs E I w (primitiveSteps tail) s =
            [(.product, CommRingOps.mul (ringPow c.gamma (14 + 4 * p.nch))
              (hashExpected p c.gamma X S.zc S.zw S.zp S.ki S.ku S.ke))]) { b with steps := #[] } := by
    refine wpG_withRoomsAt_of _ o.spare.1 o.spare.2 _ { b with steps := #[] } ?_ ?_
    · intro hfit
      have hfit' : o.spare.1 + 24 * hashWeightRooms p ≤ o.spare.1 + 24 * o.spare.2 := by
        have hsp := hd_body { { b with steps := #[] } with next := o.spare.1 }
        rw [hsp] at hfit
        dsimp only at hfit
        dsimp only [d_body] at hd_eq
        omega
      refine wpG_mono _ (fun _ b' ⟨tail, hs, _, hm, hxb', hkb', hi'⟩ =>
        ⟨tail, hs, hord.2.2.2.2.2.2.1, hm, hxb', hkb', hi'⟩) _
        (runBody { { b with steps := #[] } with next := o.spare.1 } (.inl ⟨rfl, hfit'⟩))
    · refine wpG_mono _ (fun _ b' ⟨tail, hs, _, hm, hxb', hkb', hi'⟩ =>
        ⟨tail, hs, hord.2.2.2.2.2.2.1, hm, hxb', hkb', hi'⟩) _
        (runBody { b with steps := #[] } (.inr hord.2.2.2.2.2.2.1))
  unfold wpG at hwa ⊢
  obtain ⟨tail, hs, hn', hm', hxb', hkb', hi'⟩ := hwa
  have hprim : primitiveSteps tail = tail := by
    rw [← hs]
    have aux : ∀ l : List Step, l.all (fun st => !st.isPart) = true → primitiveSteps l = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons st l ihl =>
        simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hl
        unfold primitiveSteps; rw [List.flatMap_cons]
        cases st with
        | part _ _ => simp [Step.isPart] at hl
        | _ => exact congrArg (_ :: ·) (ihl hl.2)
    exact aux _ hnoPart
  refine ⟨[.part _ _], Array.toList_push, hn', hm', ?_, ?_, ?_⟩
  all_goals
    have hstep : primitiveSteps [.part (((withRoomsAt o.spare.1 o.spare.2 do
          let reads ← hashWeightsG p cellsN (cellsN + 24) (pubAt p) o.x B blkA (hashN p) (hashN p + 24 * p.n)
          mulTo afterA afterA (pubAt p)
          mulTo afterA afterA (pubAt p)
          mulAddTo w reads afterA).run { b with steps := #[] }).2.partsAt +
        ((withRoomsAt o.spare.1 o.spare.2 do
          let reads ← hashWeightsG p cellsN (cellsN + 24) (pubAt p) o.x B blkA (hashN p) (hashN p + 24 * p.n)
          mulTo afterA afterA (pubAt p)
          mulTo afterA afterA (pubAt p)
          mulAddTo w reads afterA).run { b with steps := #[] }).2.parts.size)
        ((withRoomsAt o.spare.1 o.spare.2 do
          let reads ← hashWeightsG p cellsN (cellsN + 24) (pubAt p) o.x B blkA (hashN p) (hashN p + 24 * p.n)
          mulTo afterA afterA (pubAt p)
          mulTo afterA afterA (pubAt p)
          mulAddTo w reads afterA).run { b with steps := #[] }).2.steps.toList] = primitiveSteps tail := by
      rw [hprim]
      unfold primitiveSteps
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, hs]
    rw [hstep]
  · exact hxb'
  · exact hkb'
  · exact hi'

end

end SolanaLift.LastProof.OpeningRun.Weight

#assert_std_axioms SolanaLift.LastProof.OpeningRun.Weight.step_mulRange
  SolanaLift.LastProof.OpeningRun.Weight.step_ofWordsLoop
  SolanaLift.LastProof.OpeningRun.Weight.step_product7

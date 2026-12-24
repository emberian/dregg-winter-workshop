-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.FlatCCount
import Dsig.Verifier.IntMulCReceiveSound

/-! # The multiplier's count in the flat sequence's terms

`Dsig.Verifier.FlatCCount` for a run of the multiplier: `IntMulRun` says what the caller's layout is
(the record's kind, the segment's claim and the mask's with the words that Rust's `IntMulCo::flat_run`
writes, and the run's own challenges). The sequence reads a claim's point off the run's challenges,
where the receiver's theorem reads it off the result list; `final_points` says that the two are the
same: the chain ends in the bit rounds, the segment's gather and the mask's, and hands on their
challenges. With it `intMul_accTrue` says that the sequence's verdict of such a run and its two claims
are the receiver's, and `intMul_counted` is `IntMulCReceiveSound.receive_count`'s bound for it. -/

namespace Dsig.Verifier.FlatCSound

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound
open Dsig.Verifier.FlatCModel
open Dsig.Verifier.FlatFS (Sh)
open Dsig.Verifier.IntMulCDyn (decode)
open Dsig.Verifier.IntMulCReceiveSound (recvAccepts readFinal readFinal_eq)
open Dsig.Spine.IntMulExponent (HasOrder errorNumerator)
open Dsig.Compiler.SlabSum (order)

set_option autoImplicit false

/-! ## The chain hands on its last challenges -/

section points

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem comp_run_some {A B C : Type} {ρ₁ : Red R A B} {ρ₂ : Red R B C} {P : Strat R} {a : A} {rs : List R} {c : C}
    (h : (ρ₁.comp ρ₂).run P a rs = some c) :
    ∃ b, ρ₁.run P a (rs.take ρ₁.N) = some b ∧ ρ₂.run (fun p => P (rs.take ρ₁.N ++ p)) b (rs.drop ρ₁.N) = some c := by
  unfold Red.comp at h
  dsimp only at h
  cases hb : ρ₁.run P a (rs.take ρ₁.N) with
  | none => rw [hb] at h; cases h
  | some b => rw [hb] at h; exact ⟨b, rfl, h⟩

/-- What the bit batching and the two gathers hand on of their challenges: after `η`, the six bit
rounds', the segment's word rounds' and the mask's. -/
theorem bitRed_points {X : Type} (G H : Words) (A Bm : Runs X R) (B : Batch X R) (ok : X → Bool) (P : Strat R) (x : X)
    (rs : List R) (hl : rs.length = 1 + 6 + G.m + H.m) (o) (h : (bitRed G H A Bm B ok).run P x rs = some o) :
    o.1.1.1.2 = (rs.drop 1).take 6 ∧ o.1.2.1 = (rs.drop 7).take G.m ∧ o.2.1 = rs.drop (7 + G.m) := by
  unfold bitRed at h
  obtain ⟨o1, h1, h⟩ := comp_run_some h
  obtain ⟨o2, h2, hstep⟩ := comp_run_some h1
  obtain ⟨o3, h3, hseg⟩ := comp_run_some h2
  obtain ⟨o4, h4, hsplit⟩ := comp_run_some h3
  obtain ⟨o5, -, hsc⟩ := comp_run_some h4
  obtain ⟨o7, h7, hm⟩ := comp_run_some h
  obtain ⟨o8, h8, hs⟩ := comp_run_some hseg
  clear h h1 h2 h3 h4 hseg
  simp only [Red.step, scRedC, powRed, Red.comp, segFinal, maskFinal, splitStep, Option.some.injEq] at hstep hsplit hsc h7 h8 hs hm
  split at hm
  case isFalse => cases hm
  split at hs
  case isFalse => cases hs
  simp only [Option.some.injEq] at hs hm
  subst hsc hsplit h8 hs hstep h7 hm
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    simp only [Nat.add_zero, List.take_take, List.drop_take]
    congr 1; omega
  · dsimp only
    simp only [Nat.add_zero, List.take_take, List.drop_take]
    try (congr 1; omega)
  · dsimp only
    simp only [Nat.add_zero]
    refine (List.take_of_length_le (by rw [List.length_drop]; omega)).trans ?_
    congr 1

/-- **The points that the chain hands on are its last challenges**: the segment's the bit rounds' six
and the segment gather's `m`, the mask's those six and the mask gather's `mm`, the last drawn. -/
theorem final_points (Pl : Plan) (seg : Nat → BitVec 64) (gen : R) (basis : Nat → R) (mbit : Nat → Bool) (P : Strat R)
    (rs : List R) (hl : rs.length = (Pl.chain seg gen basis mbit).N) (b : Final R)
    (h : (Pl.chain seg gen basis mbit).run P () rs = some b) :
    7 + Pl.m + Pl.mm ≤ rs.length ∧
      b.2.2.1 = (rs.drop (rs.length - (Pl.mm + Pl.m + 6))).take (6 + Pl.m) ∧
      b.2.2.2 = (rs.drop (rs.length - (Pl.mm + Pl.m + 6))).take 6 ++ (rs.drop (rs.length - Pl.mm)).take Pl.mm := by
  unfold Plan.chain at h hl
  obtain ⟨o, h, hf⟩ := comp_run_some h
  obtain ⟨y, -, h⟩ := comp_run_some h
  have hNB : (Pl.bitPhase seg gen basis mbit).N = 1 + 6 + Pl.m + Pl.mm := by
    show 1 + 0 + 6 + 0 + (Pl.m + 0) + 0 + (Pl.mm + 0) = _
    omega
  revert h hl
  generalize hA : Red.comp (Red.comp (Red.comp (Red.comp (rootRed (Pl.tree0 seg gen) Pl.G) _) _) _) _ = A
  intro hl h
  have hl' : rs.length = A.N + (1 + 6 + Pl.m + Pl.mm) := by
    rw [hl]; show A.N + (Pl.bitPhase seg gen basis mbit).N + 0 = _; rw [hNB, Nat.add_zero]
  have hN : (A.comp (Pl.bitPhase seg gen basis mbit)).N = rs.length := by
    rw [hl']; show A.N + _ = _; rw [hNB]
  rw [hN, List.take_length] at h
  obtain ⟨e1, e2, e3⟩ := bitRed_points (Pl.words seg) (Pl.maskWords mbit) _ _ _ _ _ y (rs.drop A.N)
    (by rw [List.length_drop, hl']; show _ = 1 + 6 + Pl.m + Pl.mm; omega) o h
  rw [show (Pl.words seg).m = Pl.m from rfl] at e2 e3
  simp only [Red.step, Plan.finalCheck] at hf
  split at hf
  case isFalse => cases hf
  obtain rfl := Option.some.inj hf
  refine ⟨by omega, ?_, ?_⟩
  · show o.1.1.1.2 ++ o.1.2.1 = _
    rw [e1, e2, List.take_add, List.drop_drop, List.drop_drop, List.drop_drop]
    congr 3 <;> omega
  · show o.1.1.1.2 ++ o.2.1 = _
    rw [e1, e3, List.drop_drop, List.drop_drop, List.take_of_length_le (by rw [List.length_drop]; omega : (rs.drop _).length ≤ Pl.mm)]
    congr 3 <;> omega

end points

/-! ## The run -/

theorem rangeOf_eq {F : Type} [LawfulField F] (ch : List F) (b n : UInt64) (hb : b.toNat ≤ ch.length)
    (hn : n.toNat ≤ b.toNat) : rangeOf ch b n = (ch.drop (ch.length - b.toNat)).take n.toNat := by
  refine List.ext_getElem (by simp [rangeOf]; omega) fun i h1 h2 => ?_
  have hi : i < n.toNat := by simpa [rangeOf] using h1
  simp only [rangeOf, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

variable {F : Type} [LawfulField F] [DecidableEq F]

omit [DecidableEq F] in
/-- A run of the multiplier as its receiver's model run. -/
theorem runOf_intMul (E : FlatEnv F) (k a b : UInt64) :
    let r := IntMulC.receive (H := IntMulCSound.Model (E.im k.toNat)) (⟨[], 0, true⟩ : IntMulCSound.St F)
    (runOf E k 1 a b).ok = r.ok ∧ (runOf E k 1 a b).s = r.s ∧ (runOf E k 1 a b).ch = drawnOf (E.im k.toNat).ch r.d := by
  intro r
  have W := FlatFS.intMul_st (E.im k.toNat) E.lim (⟨⟨[], 0, true⟩, []⟩ : Sh (IntMulCSound.St F) F)
  have h0 : ¬ (1 : UInt64) = 0 := by decide
  simp only [runOf, h0, ↓reduceIte]
  exact ⟨congrArg IntMulCSound.St.ok W, congrArg IntMulCSound.St.s W,
    congrArg (fun t => drawnOf (E.im k.toNat).ch (IntMulCSound.St.d t)) W⟩

/-- The receiver's environment `e` with the strategy `P` after the earlier challenges and `x`. -/
def stratIm (e : IntMulCSound.Env F) (P : List F → List F → Nat → List F) (p x : List F) : IntMulCSound.Env F :=
  { e with P := P p, ch := x }

/-- **A run of the multiplier, as the caller lays it out.** `o` is run `j`'s record; the segment's
table is at selector `sel` of `m` bits, the mask's at `sel'` of `m'`. -/
structure IntMulRun (G : Game F) (a n j : Nat) (e : IntMulCSound.Env F) (P : List F → List F → Nat → List F)
    (sel m sel' m' : Nat) : Prop where
  /-- The record is of kind `1`. -/
  kind : (G.E []).w ((G.E []).w (3 + (G.E []).w 1 + UInt64.ofNat j)) = 1
  /-- Two claims, their seven words those of `IntMulCo::flat_run`. -/
  claims : ∀ o, o = (G.E []).w (3 + (G.E []).w 1 + UInt64.ofNat j) → ∀ q, q = o + 7 + (G.E []).w (o + 6) + 1 →
    (G.E []).w (o + 7 + (G.E []).w (o + 6)) = 2 ∧
      (((G.E []).w q).toNat = 13 + (decode e.w).m + (decode e.w).mm ∧
        ((G.E []).w (q + 1)).toNat = (decode e.w).mm + (decode e.w).m + 6 ∧
        ((G.E []).w (q + 2)).toNat = 6 + (decode e.w).m ∧ (G.E []).w (q + 4) = 0 ∧
        ((G.E []).w (q + 5)).toNat = sel ∧ ((G.E []).w (q + 6)).toNat = m) ∧
      (((G.E []).w (q + 7)).toNat = 12 + (decode e.w).m + (decode e.w).mm ∧
        ((G.E []).w (q + 7 + 1)).toNat = (decode e.w).mm + (decode e.w).m + 6 ∧
        ((G.E []).w (q + 7 + 2)).toNat = 6 ∧ ((G.E []).w (q + 7 + 3)).toNat = (decode e.w).mm ∧
        ((G.E []).w (q + 7 + 4)).toNat = (decode e.w).mm ∧
        ((G.E []).w (q + 7 + 5)).toNat = sel' ∧ ((G.E []).w (q + 7 + 6)).toNat = m')
  sel_lt : sel < 2 ^ m
  sel_lt' : sel' < 2 ^ m'
  /-- The run's own challenges are as many as the receiver draws. -/
  own : ∀ seg mbit, n = ((decode e.w).chain seg e.g e.basis mbit).N
  /-- The run is given its own challenges, and a strategy that depends on the earlier ones. -/
  env : ∀ p x y, p.length = a → x.length = n →
    (G.E (p ++ x ++ y)).im (UInt64.ofNat j).toNat = stratIm e P p x

/-- **The sequence's verdict of a run of the multiplier is its receiver's**: the run accepts with its
two collected claims true of `T` exactly when the receiver's model run accepts with true evaluation
claims of the committed words `seg` and mask bits `mbit` (`recvAccepts`), which are `T`'s two segments
(`hseg`, `hmask`). `hP` is the receiver's own check of the statement. -/
theorem intMul_accTrue (G : Game F) (T : Nat → F) {a n j : Nat} {e : IntMulCSound.Env F}
    {P : List F → List F → Nat → List F} {sel m sel' m' : Nat} (hP : IntMulC.planOk (IntMulCSound.Model e) = true)
    (hj : j < G.nRuns) (h : IntMulRun G a n j e P sel m sel' m') (seg : Nat → BitVec 64) (mbit : Nat → Bool)
    (hseg : ∀ x, x < 2 ^ (6 + (decode e.w).m) → segOf T (6 + (decode e.w).m) sel x = ((decode e.w).words seg).segTab x)
    (hmask : ∀ x, x < 2 ^ (6 + (decode e.w).mm) →
      segOf T (6 + (decode e.w).mm) sel' x = ((decode e.w).maskWords mbit).segTab x)
    (p x y : List F) (hp : p.length = a) (hx : x.length = n) :
    runAccTrue G T (p ++ x ++ y) j = recvAccepts (stratIm e P p x) seg mbit := by
  have hwG := G.hw (p ++ x ++ y)
  have hr := run_at (G.E (p ++ x ++ y)) j (by rw [hwG]; exact hj)
  unfold runAccTrue
  rw [hr, hwG]
  simp only
  generalize ho : (G.E []).w (3 + (G.E []).w 1 + UInt64.ofNat j) = o
  have hk : (G.E []).w o = 1 := ho ▸ h.kind
  obtain ⟨c, ⟨c0, c1, c2, c4, c5, c6⟩, d0, d1, d2, d3, d4, d5, d6⟩ := h.claims o ho.symm _ rfl
  obtain ⟨r1, r2, r3⟩ := runOf_intMul (G.E (p ++ x ++ y)) (UInt64.ofNat j) ((G.E []).w (o + 1)) ((G.E []).w (o + 2))
  rw [h.env p x y hp hx] at r1 r2 r3
  simp only [runRes, hwG, hk, c]
  rw [r1, r2, r3]
  have hch : (stratIm e P p x).ch.length = ((decode (stratIm e P p x).w).chain seg e.g e.basis mbit).N :=
    hx.trans (h.own seg mbit)
  obtain ⟨hok, hb⟩ := IntMulCReceiveRun.receive_chain (env := stratIm e P p x) hP seg mbit hch
  unfold recvAccepts
  cases hrun : ((decode (stratIm e P p x).w).chain seg (stratIm e P p x).g (stratIm e P p x).basis mbit).run
      (stratIm e P p x).P () (stratIm e P p x).ch with
  | none =>
    have hf : (IntMulC.receive (H := IntMulCSound.Model (stratIm e P p x)) (⟨[], 0, true⟩ : IntMulCSound.St F)).ok = false := by
      cases hq : (IntMulC.receive (H := IntMulCSound.Model (stratIm e P p x)) (⟨[], 0, true⟩ : IntMulCSound.St F)).ok
      · rfl
      · have := hok.1 hq; rw [hrun] at this; cases this
    rw [hf, Bool.false_and, Bool.false_and]
  | some b =>
    obtain ⟨hd, hX, hY, pre, hs⟩ := hb b hrun
    obtain ⟨hlen, pX, pY⟩ := final_points (decode e.w) seg e.g e.basis mbit (P p) x (hx.trans (h.own seg mbit)) b hrun
    show ((IntMulC.receive (H := IntMulCSound.Model (stratIm e P p x)) (⟨[], 0, true⟩ : IntMulCSound.St F)).ok && _) =
      ((IntMulC.receive (H := IntMulCSound.Model (stratIm e P p x)) (⟨[], 0, true⟩ : IntMulCSound.St F)).ok && _)
    congr 1
    rw [hs, readFinal_eq _ _ _ _ _ _ _ hX hY, hd, show (stratIm e P p x).ch = x from rfl, drawnOf_full x _ rfl]
    have hX' : b.2.2.1.length = 6 + (decode e.w).m := hX
    have hY' : b.2.2.2.length = 6 + (decode e.w).mm := hY
    have hidx : idx 0 (2 : UInt64) = [0, 1] := by decide +kernel
    rw [hidx]
    have hL : (pre ++ [b.1, b.2.1] ++ b.2.2.1 ++ b.2.2.2).length = pre.length + 14 + (decode e.w).m + (decode e.w).mm := by
      simp only [List.length_append, List.length_cons, List.length_nil, hX', hY']; omega
    have v1 : (pre ++ [b.1, b.2.1] ++ b.2.2.1 ++ b.2.2.2).getD
        ((pre ++ [b.1, b.2.1] ++ b.2.2.1 ++ b.2.2.2).length - 1 - (13 + (decode e.w).m + (decode e.w).mm)) zero = b.1 := by
      rw [hL, show pre.length + 14 + (decode e.w).m + (decode e.w).mm - 1 - (13 + (decode e.w).m + (decode e.w).mm)
        = pre.length by omega]
      simp [List.getD_eq_getElem?_getD]
    have v2 : (pre ++ [b.1, b.2.1] ++ b.2.2.1 ++ b.2.2.2).getD
        ((pre ++ [b.1, b.2.1] ++ b.2.2.1 ++ b.2.2.2).length - 1 - (12 + (decode e.w).m + (decode e.w).mm)) zero = b.2.1 := by
      rw [hL, show pre.length + 14 + (decode e.w).m + (decode e.w).mm - 1 - (12 + (decode e.w).m + (decode e.w).mm)
        = pre.length + 1 by omega]
      simp [List.getD_eq_getElem?_getD]
    have p1 : pointOf x ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 1)) ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 2))
        ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 3)) ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 4))
        ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 5)) ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 6)) =
        b.2.2.1 ++ (List.range m).map fun u => if sel.testBit u then one else zero := by
      unfold pointOf
      rw [rangeOf_eq _ _ _ (by rw [c1]; omega) (by rw [c1, c2]; omega), c1, c2, c4, c5, c6, pX]
      simp [rangeOf]
    have p2 : pointOf x ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 7 + 1))
        ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 7 + 2))
        ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 7 + 3)) ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 7 + 4))
        ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 7 + 5)) ((G.E []).w (o + 7 + (G.E []).w (o + 6) + 1 + 7 + 6)) =
        b.2.2.2 ++ (List.range m').map fun u => if sel'.testBit u then one else zero := by
      unfold pointOf
      rw [rangeOf_eq _ _ _ (by rw [d1]; omega) (by rw [d1, d2]; omega),
        rangeOf_eq _ _ _ (by rw [d3]; omega) (by rw [d3, d4]; omega), d1, d2, d3, d4, d5, d6, pY]
    have s1 : Twist.mle (segOf T b.2.2.1.length sel) b.2.2.1 = Twist.mle ((decode e.w).words seg).segTab b.2.2.1 := by
      rw [hX']; exact mle_congr _ fun x hx => hseg x (hX' ▸ hx)
    have s2 : Twist.mle (segOf T b.2.2.2.length sel') b.2.2.2 = Twist.mle ((decode e.w).maskWords mbit).segTab b.2.2.2 := by
      rw [hY']; exact mle_congr _ fun x hx => hmask x (hY' ▸ hx)
    simp only [List.map_cons, List.map_nil, holdsAll, List.all_cons, List.all_nil, Bool.and_true, claimAt, claimOf, hwG,
      UInt64.mul_zero, UInt64.mul_one, UInt64.add_zero]
    rw [c0, d0, v1, v2, p1, p2, mle_segOf T _ sel m h.sel_lt, mle_segOf T _ sel' m' h.sel_lt', s1, s2]
    unfold Plan.finalOut
    congr 1 <;> exact decide_eq_decide.2 ⟨Eq.symm, Eq.symm⟩

/-- **A run of the multiplier is counted**, for every table whose segment `sel` holds words of which
some row's product is false, whatever the mask's segment holds, with the receiver's bound
(`IntMulCReceiveSound.receive_count`, whose hypotheses on the field and the generator these are). -/
theorem intMul_counted (h2 : Char2 F) {bits : Nat} (hbits : 0 < bits) (G : Game F) (T : Nat → F) {a n j : Nat}
    {e : IntMulCSound.Env F} (hord : HasOrder e.g (order bits)) {P : List F → List F → Nat → List F}
    {sel m sel' m' : Nat} (hP : IntMulC.planOk (IntMulCSound.Model e) = true)
    (hj : j < G.nRuns) (h : IntMulRun G a n j e P sel m sel' m') (seg : Nat → BitVec 64) (mbit : Nat → Bool)
    (hseg : ∀ x, x < 2 ^ (6 + (decode e.w).m) → segOf T (6 + (decode e.w).m) sel x = ((decode e.w).words seg).segTab x)
    (hmask : ∀ x, x < 2 ^ (6 + (decode e.w).mm) →
      segOf T (6 + (decode e.w).mm) sel' x = ((decode e.w).maskWords mbit).segTab x)
    (S : List F) (hS : S.Nodup)
    (hbad : ∃ g, g < (decode e.w).G ∧ ∃ x, x < ((decode e.w).grp g).count ∧
      ¬ (((decode e.w).grp g).row x).Sat bits seg) :
    RunCounted G T S j a n (errorNumerator (decode e.w).n (decode e.w).m (decode e.w).mm (decode e.w).kb
      (decode e.w).G (decode e.w).K (decode e.w).D0 (decode e.w).D1) := by
  have key := fun p x y hp hx => intMul_accTrue G T hP hj h seg mbit hseg hmask p x y hp hx
  refine ⟨fun p x y hp hx => ?_, fun p hp => ?_⟩
  · have h0 := key p x [] hp hx
    rw [List.append_nil] at h0
    rw [key p x y hp hx, h0]
  · have hpl := tuples_length S _ p hp
    have hf : ((tuples S n).filter fun x => runAccTrue G T (p ++ x) j) =
        (tuples S n).filter fun x => recvAccepts (stratIm e P p x) seg mbit := by
      apply List.filter_congr
      intro x hx
      have h0 := key p x [] hpl (tuples_length S _ x hx)
      rwa [List.append_nil] at h0
    have hc := IntMulCReceiveSound.receive_count (stratIm e P p []) h2 hbits hord hP seg mbit hbad S hS
    have hown : ((decode (stratIm e P p []).w).chain seg (stratIm e P p []).g (stratIm e P p []).basis mbit).N = n :=
      (h.own seg mbit).symm
    rw [hown] at hc
    have hn : 0 < n := by
      have := (decode e.w).chain_N seg e.g e.basis mbit
      rw [← h.own seg mbit] at this; omega
    rw [hf]
    refine Nat.le_trans (Nat.mul_le_mul_right _ hc) (Nat.le_of_eq ?_)
    rw [Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    rfl

#assert_std_axioms bitRed_points final_points runOf_intMul intMul_accTrue intMul_counted

end Dsig.Verifier.FlatCSound

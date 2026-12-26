-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.WorkedForms
import Dsig.Verifier.HidEnd
import Dsig.Tooth

/-! # The claim batch's clauses are met by an evaluation

As `Dsig.Verifier.WorkedWiring` for the wiring: some operations meet every clause of
`ClaimBatchCEnd.OpsSound` and `HidEnd.ClaimBatchSound`, at an evaluation that did not fail. In the
hiding mode the claims' values are carried, the rounds padded, the reduced value in the clear, and
no two carried values are multiplied. -/

namespace Dsig.Verifier.WorkedClaimBatch

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.BinField (GF2)
open Dsig.Compiler.UniformRowBlockSound (eqVec)
open Dsig.Verifier.FlatCHid Dsig.Verifier.HidArena Dsig.Verifier.WorkedForms
open Dsig.Verifier.ClaimBatchCEnd (PH PT Pair PairT Inv)

set_option autoImplicit false

/-- The point: the claims' points, then the challenges. -/
def ptP (D : Data) : List GF2 := D.pts ++ D.ch

/-- `eq` of the point's coordinates `b .. b + n` at `i`. -/
def eqP (D : Data) (b n i : UInt64) : GF2 := eqVec (WiringCSound.vec (ptP D) b n) i.toNat

/-- The operations of the evaluation `D`. -/
@[reducible] def ops (D : Data) : ClaimBatchC.RecvOps UInt64 UInt64 where
  mul := mulW D.prods
  add := addW
  zero := pubW zero
  one := pubW one
  coord i := pubW ((ptP D).getD i.toNat zero)
  eq b n i := pubW (eqP D b n i)
  word := D.w
  push t _ := t + 1
  get _ i := D.scr.getD i.toNat 0
  len t := t
  isZero := isZ
  recv t _ k := t + k
  draw t := t + 1
  assertZero t _ := t
  absorb t _ _ := t
  absorbWord t _ _ := t

/-- The statement's environment; its messages are `D.Ph`. -/
def env (D : Data) : ClaimBatchCDyn.Env GF2 :=
  ⟨D.w, fun _ => false, fun _ h => absurd h (by simp), D.pts, fun _ _ => [], D.ch⟩

section ref

variable (D : Data) (b : Nat → GF2)

/-- A handle of the checked run. -/
abbrev RH : Type := Chk (PH (D.arena.atCb b)) PH.g

/-- A token of the checked run. -/
abbrev RT : Type := Chk (PT (D.arena.atCb b)) PT.g

/-- The checked run's handles and tokens, indexed by what its products and checks read: that the arena
holds at the bank. -/
def RHb (_ : D.arena.Holds b) : Type := RH D b
def RTb (_ : D.arena.Holds b) : Type := RT D b

variable {D b}

theorem val_eq (x : RH D b) (h : x.ok = true) : (carry x.p.a).eval b = x.p.v := x.p.agree (x.g h)

variable (hb : D.arena.Holds b)

/-- The zero test: computed on a public handle whose calls passed. -/
noncomputable def rIsZero (x : RH D b) : Bool :=
  if x.ok && !car x.p.a then !bb (cst x.p.a) else (cbClear (env D) D.Ph b).isZ x.p.v

theorem rIsZero_eq (x : RH D b) : (cbClear (env D) D.Ph b).isZ x.p.v = rIsZero x := by
  unfold rIsZero
  by_cases h : (x.ok && !car x.p.a) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [← val_eq x h.1]; exact zeroB_pub b _ h.2
  · rw [ite_eq_right h]

include hb in
theorem mulEq (x y : UInt64) (h : mulOk D.prods x y = true) :
    (carry (mulW D.prods x y)).eval b = mul ((carry x).eval b) ((carry y).eval b) := eval_mulW b _ hb.prods x y h

theorem mulOk_pub (x : UInt64) (v : GF2) : mulOk D.prods x (pubW v) = true := by
  unfold mulOk; rw [car_pubW]; simp

/-- **The checked run's operations.** -/
noncomputable instance ref : ClaimBatchC.RecvOps (RHb D b hb) (RTb D b hb) where
  mul x y := ⟨ClaimBatchC.Ops.mul (H := Pair (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)) x.p y.p,
    x.ok && y.ok && mulOk D.prods x.p.a y.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨x.g h.1.1, y.g h.1.2, mulEq hb _ _ h.2⟩⟩
  add x y := ⟨ClaimBatchC.Ops.add (H := Pair (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)) x.p y.p, x.ok && y.ok, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨x.g h.1, y.g h.2, eval_addW b _ _⟩⟩
  zero := ⟨ClaimBatchC.Ops.zero (H := Pair (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)), true, fun _ => by
    show (carry (ClaimBatchC.Ops.zero (H := UInt64) (self := (ops D).toOps))).eval b = (zero : GF2)
    exact eval_pubW' b _⟩
  one := ⟨ClaimBatchC.Ops.one (H := Pair (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)), true, fun _ => by
    show (carry (ClaimBatchC.Ops.one (H := UInt64) (self := (ops D).toOps))).eval b = (one : GF2)
    exact eval_pubW' b _⟩
  coord i := ⟨ClaimBatchC.Ops.coord (H := Pair (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)) i, true, fun _ => eval_pubW' b _⟩
  eq c n i := ⟨ClaimBatchC.Ops.eq (H := Pair (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)) c n i, true, fun _ => eval_pubW' b _⟩
  word := D.w
  push t x := ⟨ClaimBatchC.Ops.push (H := Pair (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)) t.p x.p,
    t.ok && x.ok && small t.p.t && entryOk D t.p.t.toNat x.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1.1, x.g h.1.1.2, small_succ h.1.2, of_decide_eq_true h.2⟩⟩
  get t i := ⟨ClaimBatchC.Ops.get (H := Pair (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)) t.p i,
    t.ok && decide (i.toNat < t.p.t.toNat), fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1, of_decide_eq_true h.2, rfl⟩⟩
  len t := if t.ok then t.p.t else UInt64.ofNat t.p.σ.s.length
  isZero := rIsZero
  recv t tag k := ⟨ClaimBatchC.RecvOps.recv (H := Pair (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)) t.p tag k,
    t.ok && small t.p.t && small k && recvOk D (D.Ph (D.ch.take t.p.σ.d) tag.toNat) t.p.t k, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1.1, small_add h.1.1.2 h.1.2, recv_of_ok h.2 b⟩⟩
  draw t := ⟨ClaimBatchC.RecvOps.draw (H := Pair (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)) t.p,
    t.ok && small t.p.t && entryOk D t.p.t.toNat (pubW (D.ch.getD t.p.σ.d zero)), fun h => by
      simp only [Bool.and_eq_true] at h
      refine ⟨t.g h.1.1, small_succ h.1.2, ?_⟩
      show (carry (D.scr.getD _ 0)).eval b = _
      rw [of_decide_eq_true h.2]; exact eval_pubW' b _⟩
  assertZero t x := ⟨ClaimBatchC.RecvOps.assertZero (H := Pair (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)) t.p x.p,
    t.ok && x.ok && zeroOk D x.p.a, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1.1, x.g h.1.2, rfl, zero_of_ok h.2 hb⟩⟩
  absorb t tag x := ⟨ClaimBatchC.RecvOps.absorb (H := Pair (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)) t.p tag x.p,
    t.ok && x.ok, fun h => by
      simp only [Bool.and_eq_true] at h
      exact ⟨t.g h.1, x.g h.2, rfl⟩⟩
  absorbWord t tag w := ⟨ClaimBatchC.RecvOps.absorbWord (H := Pair (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)) t.p tag w,
    t.ok, fun h => ⟨t.g h, rfl⟩⟩

/-- **The checked run is the paired run beside its checks.** -/
theorem refHom : ClaimBatchCRecv.RHom (H₁ := RHb D b hb) (T₁ := RTb D b hb)
    (H₂ := Pair (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)) (T₂ := PairT (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b))
    (fun x => Chk.p x) (fun t => Chk.p t) where
  mul _ _ := rfl
  add _ _ := rfl
  zero := rfl
  one := rfl
  coord _ := rfl
  eq _ _ _ := rfl
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len t := by
    show UInt64.ofNat t.p.σ.s.length = if t.ok then t.p.t else UInt64.ofNat t.p.σ.s.length
    by_cases h : t.ok = true
    · rw [ite_eq_left h, ← (t.p.inv (t.g h)).1, UInt64.ofNat_toNat]
    · rw [ite_eq_right h]
  isZero x := rIsZero_eq x
  recv _ _ _ := rfl
  draw _ := rfl
  assertZero _ _ := rfl
  absorb _ _ _ := rfl
  absorbWord _ _ _ := rfl

/-- The claims' carried values, named by the first entries of the scratch list. -/
def vals (cl : List UInt64) : List (BH GF2) := cl.map carry

/-- The first token: after the claims' values, which the driver pushed. -/
def rstart (cl : List UInt64) : RTb D b hb :=
  ⟨ClaimBatchCEnd.start (D.arena.atCb b) (UInt64.ofNat cl.length) ((vals cl).map (BH.eval b)),
    decide (cl.length < 2 ^ 62) && decide (D.scr.take cl.length = cl), fun h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨?_, rfl, fun j hj => ?_⟩
      · simp only [vals, List.length_map]
        exact UInt64.toNat_ofNat_of_lt' (by have := h.1; simp [UInt64.size]; omega)
      · simp only [vals, List.length_map] at hj
        have hg : D.scr[j]? = cl[j]? := by
          have := congrArg (fun l => l[j]?) h.2
          simpa [List.getElem?_take, hj] using this
        show (carry (D.scr.getD j 0)).eval b = _
        rw [List.getD_eq_getElem?_getD, hg, List.getD_eq_getElem?_getD]
        simp [vals, List.getElem?_eq_getElem hj]⟩

/-- The checked run of the receiver on the claims `cl`, not deferred. -/
noncomputable def rrun (cl : List UInt64) : RTb D b hb :=
  ClaimBatchC.receive (H := RHb D b hb) (T := RTb D b hb) (rstart hb cl) (UInt64.ofNat cl.length) false

/-! ### Publicity of every tested value

In this finite example every constant and coordinate is public and the two arithmetic
operations preserve publicity. Thus the conditions on tested operands hold even for
selectors skipped before the final output. The claims and prover messages need no such
condition. -/

section publicWeights

open Dsig.Verifier.ClaimBatchC
open Dsig.Verifier.ClaimBatchCEnd

variable {H T : Type} [Ops H T] {P : H → Prop}

structure PublicOps {H T : Type} [Ops H T] (P : H → Prop) : Prop where
  zero : P ClaimBatchC.zero
  one : P ClaimBatchC.one
  coord : ∀ i, P (Ops.coord i)
  add : ∀ {a b}, P a → P b → P (Ops.add a b)
  mul : ∀ {a b}, P a → P b → P (Ops.mul a b)

namespace PublicOps

variable (h : PublicOps P)
include h

theorem product (a b k j : UInt64) (x : H) (hx : P x) : P (pairProd a b k j x) := by
  rw [pairProd]
  split
  · exact product a b k (j + 1) _ (h.mul hx (h.add (h.add h.one (h.coord _)) (h.coord _)))
  · exact hx
termination_by (k - j).toNat
decreasing_by exact sub_succ_lt ‹j < k›

theorem running (b n k j : UInt64) (x : H) (hx : P x) :
    Tests.eqLoop P b n k j x ∧ P (eqGo b n k j x) := by
  rw [Tests.eqLoop, eqGo]
  by_cases hj : j < n
  · simp only [hj, ↓reduceDIte]
    by_cases hz : Ops.isZero x = true
    · simp [hz, hx]
    · have hu : P (ClaimBatchC.eqBit (Ops.coord (b + j)) (ClaimBatchC.bit k j)) := by
        unfold ClaimBatchC.eqBit; split
        · exact h.coord _
        · exact h.add h.one (h.coord _)
      have hr := running b n k (j + 1) _ (h.mul hx hu)
      rw [ite_eq_right hz]
      exact ⟨⟨hx, fun _ => hr.1⟩, hr.2⟩
  · simp [hj, hx]
termination_by (n - j).toNat
decreasing_by exact sub_succ_lt hj

theorem select (b n k : UInt64) :
    Tests.selector P b n k ∧ P (eqAtC b n k) := by
  unfold Tests.selector eqAtC
  split
  · rename_i e
    exact ⟨fun hn => absurd e hn, h.zero⟩
  · have hr := h.running b n k 0 _ h.one
    exact ⟨fun _ => hr.1, hr.2⟩

theorem prefixLoop (zb live j : UInt64) (p e : H) (hp : P p) (he : P e) : P (prefixGo zb live j p e) := by
  rw [prefixGo]
  split
  · split
    · exact prefixLoop zb live (j - 1) _ _ (h.add hp (h.mul (h.add h.one (h.coord _)) he)) (h.mul (h.coord _) he)
    · exact prefixLoop zb live (j - 1) _ _ hp (h.mul (h.add h.one (h.coord _)) he)
  · exact hp
termination_by j.toNat
decreasing_by all_goals exact pred_lt ‹0 < j›

theorem prefixValue (zb v live : UInt64) : P (prefixAt zb v live) := by
  unfold prefixAt
  split
  · exact h.prefixLoop _ _ _ _ _ h.zero h.one
  · exact h.prefixLoop _ _ _ _ _ h.one h.zero

theorem axes (zb nc sel kEnd k zpos rpos : UInt64) (x : H) (hx : P x) :
    Tests.axes P zb nc sel kEnd k zpos rpos x := by
  rw [Tests.axes]
  split
  · dsimp only
    split
    · refine ⟨(h.select _ _ _).1, ?_⟩
      have hp := h.product (zb + zpos) rpos (rd H (oA H + 4 * k + 2)) 0 _
        (h.mul hx (h.select (zb + zpos + rd H (oA H + 4 * k + 2))
          (rd H (oA H + 4 * k) - rd H (oA H + 4 * k + 2)) (rd H (oA H + 4 * k + 3))).2)
      exact ⟨hp, fun _ => axes _ _ _ _ (k + 1) _ _ _ hp⟩
    · exact axes _ _ _ _ (k + 1) _ _ _ (h.mul hx (h.add h.one (h.prefixValue _ _ _)))
  · trivial
termination_by (kEnd - k).toNat
decreasing_by all_goals exact sub_succ_lt ‹k < kEnd›

theorem piece (zb rb nc q : UInt64) : Tests.piece P zb rb nc q :=
  h.axes _ _ _ _ _ _ _ _ h.one

theorem pieces (zb rb nc qEnd q : UInt64) : Tests.pieces P zb rb nc qEnd q := by
  rw [Tests.pieces]
  split
  · exact ⟨h.piece _ _ _ _, pieces _ _ _ _ (q + 1)⟩
  · trivial
termination_by (qEnd - q).toNat
decreasing_by exact sub_succ_lt ‹q < qEnd›

theorem segments (zb rb n nc nS s : UInt64) : Tests.segments P zb rb n nc nS s := by
  rw [Tests.segments]
  split
  · exact ⟨(h.select _ _ _).1, (h.select _ _ _).2, fun _ => h.pieces _ _ _ _ _, segments _ _ _ _ _ (s + 1)⟩
  · trivial
termination_by (nS - s).toNat
decreasing_by exact sub_succ_lt ‹s < nS›

theorem claim (zb rb : UInt64) : Tests.claim P zb rb :=
  fun _ => h.segments _ _ _ _ _ _

theorem loop (zb rb n K i : UInt64) : Tests.loop P zb rb n K i := by
  rw [Tests.loop]
  split
  · exact ⟨h.claim _ _, loop _ _ _ _ (i + 1)⟩
  · trivial
termination_by (K - i).toNat
decreasing_by exact sub_succ_lt ‹i < K›

/-- Public operations suffice for all weight tests in every receiver
run. The loop proof covers selectors and the tests inside tiled pieces. -/
theorem receiver (K : UInt64) (defer : Bool) : Tests.receiver P K defer :=
  fun _ _ => h.loop _ _ _ _ _

end PublicOps
end publicWeights

include hb in
/-- At these operations each expression made from constants and coordinates meets all
its call clauses and names a public value. -/
theorem publicOps :
    PublicOps (ClaimBatchCEnd.Testable (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)) where
  zero := by
    refine ⟨?_, ?_⟩
    · show (carry (ClaimBatchC.Ops.zero (H := UInt64) (self := (ops D).toOps))).eval b = (zero : GF2)
      exact eval_pubW' b _
    · show car (ClaimBatchC.Ops.zero (H := UInt64) (self := (ops D).toOps)) = false
      exact car_pubW _
  one := by
    refine ⟨?_, ?_⟩
    · show (carry (ClaimBatchC.Ops.one (H := UInt64) (self := (ops D).toOps))).eval b = (one : GF2)
      exact eval_pubW' b _
    · show car (ClaimBatchC.Ops.one (H := UInt64) (self := (ops D).toOps)) = false
      exact car_pubW _
  coord i := ⟨eval_pubW' b _, car_pubW _⟩
  add {a c} ha hc := by
    refine ⟨⟨ha.1, hc.1, eval_addW b a.a c.a⟩, ?_⟩
    change car (addW a.a c.a) = false
    rw [addW, show car a.a = false from ha.2, show car c.a = false from hc.2]
    exact car_pubW _
  mul {a c} ha hc := by
    have h1 : car a.a = false := ha.2
    have h2 : car c.a = false := hc.2
    refine ⟨⟨ha.1, hc.1, mulEq hb _ _ (by simp [mulOk, h1])⟩, ?_⟩
    change car (mulW D.prods a.a c.a) = false
    simp only [mulW, h1, Bool.false_eq_true, ↓reduceIte]
    split
    · exact h2
    · rfl

include hb in
/-- The actual initial handle tested by a nonempty selector product already meets both
the call and the publicity conditions. -/
theorem first_test :
    ClaimBatchCEnd.Testable (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b) ClaimBatchC.one :=
  (publicOps hb).one

/-- **A checked run that ends in `ok = true`, at the scratch list's length, meets `OpsSound`.** -/
theorem sound (cl : List UInt64)
    (h : ((rrun hb cl).ok && decide (D.scr.length = (rrun hb cl).p.t.toNat)) = true) :
    ClaimBatchCEnd.OpsSound (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b) (UInt64.ofNat cl.length)
      ((vals cl).map (BH.eval b)) (UInt64.ofNat cl.length) false := by
  rw [Bool.and_eq_true] at h
  have e : (rrun hb cl).p = ClaimBatchCEnd.run (ops D) (cbClear (env D) D.Ph b) (D.arena.atCb b)
      (UInt64.ofNat cl.length) ((vals cl).map (BH.eval b)) (UInt64.ofNat cl.length) false :=
    ClaimBatchCRecv.receive_hom (refHom hb) (rstart hb cl) _ false
  refine ⟨fun _ => rfl, fun _ => rfl, fun x hx => ?_, fun _ => ?_, fun _ => ?_, fun _ => (publicOps hb).receiver _ _⟩
  · have hx' : car x = false := hx
    refine Eq.trans ?_ (zeroB_pub b x hx').symm
    show isZ x = _
    unfold isZ; rw [hx']; rfl
  · rw [← e]; exact (rrun hb cl).g h.1
  · rw [← e]; exact of_decide_eq_true h.2

end ref

/-! ## A statement on which the checked run ends in `ok = true` -/

/-- The recording run's handles. -/
def RecH (_ : Data) : Type := UInt64

/-- The operations of `ops D`, with the scratch list in the token. -/
instance recOps (D : Data) : ClaimBatchC.RecvOps (RecH D) Rec where
  mul := mulW D.prods
  add := addW
  zero := pubW zero
  one := pubW one
  coord i := pubW ((ptP D).getD i.toNat zero)
  eq b n i := pubW (eqP D b n i)
  word := D.w
  push t h := { t with s := t.s ++ [@id UInt64 h] }
  get t i := t.s.getD i.toNat 0
  len t := UInt64.ofNat t.s.length
  isZero := isZ
  recv t tag k := { t with s := t.s ++ msgW (D.Ph (D.ch.take t.d) tag.toNat) k }
  draw t := { t with s := t.s ++ [pubW (D.ch.getD t.d zero)], d := t.d + 1 }
  assertZero t h := if isZ h then t else { t with qs := t.qs ++ [@id UInt64 h] }
  absorb t _ _ := t
  absorbWord t _ _ := t

/-- The view: tiled, six variables on each side, one segment and its one piece, no axis. -/
def words : List UInt64 := [1, 6, 6, 1, 1, 0, 0, 6, 0, 1, 0, 0, 0]

/-- The two claims' values: carried, by slots `13` and `14` (what earlier receivers handed on). -/
def claims : List UInt64 := [wireW (one, some 13), wireW (zero, some 14)]

/-- The evaluation: two claims at the points `pts`, a challenge, six rounds of two values each padded by its
own slot, and the reduced value in the clear. -/
def base : Data where
  w := wordsOf words
  ch := [one, one, one, zero, zero, one, zero]
  pts := [zero, one, one, zero, zero, one, one, one, zero, zero, one, zero]
  Ph := fun c tag =>
    if tag = 2 then [(g2 (c.length % 2 == 0), some (2 * c.length - 2)), (one, some (2 * c.length - 1))]
    else [(one, none)]
  scr := []
  prods := []
  qs := []

/-- The scratch list the driver leaves before the receiver runs. -/
def recStart : Rec := ⟨claims, 0, []⟩

/-- The same with what its recording leaves. -/
def worked : Data := base.with (ClaimBatchC.receive (H := RecH base) recStart 2 false)

set_option maxRecDepth 100000 in
/-- **Some operations meet the claim batch's clauses in the hiding mode**, at every bank at which the
arena holds, by an evaluation that did not fail. -/
theorem worked_hiding : HidEnd.ClaimBatchSound (ops worked) (env worked) worked.Ph worked.arena 2 (vals claims) 2 :=
  fun _ hb => sound hb claims (by kernel_rfl)

/-- A bank at which its arena holds. -/
def bank : Nat → GF2 := bankOf [0]

theorem worked_holds : worked.arena.Holds bank := holds_of (by kernel_rfl)

/-- The same claims' values in the clear. -/
def claimsClear : List UInt64 := [pubW one, pubW zero]

/-- The transparent evaluation: the same statement and challenges, every value in the clear. -/
def workedClear : Data :=
  (base.clear bank).with (ClaimBatchC.receive (H := RecH (base.clear bank)) ⟨claimsClear, 0, []⟩ 2 false)

/-- Replay the checked receiver on the supplied record at this bank. -/
noncomputable def checkClear (D : Data) (hb : D.arena.Holds bank) : RTb D bank hb :=
  rrun hb claimsClear

set_option maxRecDepth 100000 in
theorem workedClear_holds : workedClear.arena.Holds bank := holds_of (by kernel_rfl)

set_option maxRecDepth 100000 in
/-- The checked receiver validates every call and consumes exactly the recorded scratch
length. These are the two checks used to establish the operations' contract. -/
theorem worked_transparent :
    let t := checkClear workedClear workedClear_holds
    workedClear.qs = [] ∧ t.ok = true ∧ workedClear.scr.length = t.p.t.toNat ∧
    ClaimBatchCEnd.OpsSound (ops workedClear) (cbClear (env workedClear) workedClear.Ph bank)
      (workedClear.arena.atCb bank) 2 ((vals claimsClear).map (BH.eval bank)) 2 false := by
  intro t
  have h : (t.ok && decide (workedClear.scr.length = t.p.t.toNat)) = true := by kernel_rfl
  have hs := sound workedClear_holds claimsClear h
  rw [Bool.and_eq_true] at h
  exact ⟨by kernel_rfl, h.1, of_decide_eq_true h.2, hs⟩

set_option maxRecDepth 100000 in
/-- Erasing scratch preserves the arena flag and empty query list but fails replay. -/
#tooth tooth_empty_scratch :
    (checkClear { workedClear with scr := [] } (holds_of (by kernel_rfl))).ok = false := by
  kernel_rfl


set_option maxRecDepth 100000 in
/-- The transparent worked example reaches the selector test of the first segment. With
the same values, scratch list and receiver, deleting only the arena's public marks breaks
the contract. -/
#tooth erased_publicity :
    let A := { workedClear.arena.atCb bank with pub := fun _ => False }
    ¬ ClaimBatchCEnd.OpsSound (ops workedClear) (cbClear (env workedClear) workedClear.Ph bank)
      A 2 ((vals claimsClear).map (BH.eval bank)) 2 false := by
  intro A hs
  have h := hs.tests rfl (by kernel_rfl) rfl
  unfold ClaimBatchCEnd.Tests.batch at h
  rw [ClaimBatchCEnd.Tests.loop, dite_eq_left (show (0 : UInt64) < 2 by decide)] at h
  have hc := h.1 (by kernel_rfl)
  rw [ClaimBatchCEnd.Tests.segments, dite_eq_left (by change (0 : UInt64) < 1; decide)] at hc
  exact hc.2.1.2

#assert_std_axioms erased_publicity PublicOps.loop PublicOps.receiver publicOps first_test refHom sound worked_hiding worked_holds workedClear_holds worked_transparent tooth_empty_scratch

end Dsig.Verifier.WorkedClaimBatch

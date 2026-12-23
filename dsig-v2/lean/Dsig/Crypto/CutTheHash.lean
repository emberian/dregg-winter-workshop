/- SPDX-License-Identifier: AGPL-3.0-or-later -/
import Dsig.Tactics.StdAxioms
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Crypto.BeltWal
import Dsig.Crypto.JortsKeccak

/-!
# `Dsig.Crypto.CutTheHash`: a threshold signature whose aborts say nothing about the key

A quorum signs with a hash-based key by computing only the secret layer (the chain starts) under
shares; chain tails and tree levels are public and computed in the clear. The secret layer is
opened in two phases. In the first, the parties see masked openings and a blinded commitment to
the output share; a party may read all of it before it contributes, and may then abort. In the
second, after the barrier of `Dsig.Crypto.BeltWal` has passed, the output share is opened.

* `viewBij`: for every key, message, signing randomness and strategy of a party that answers
  after seeing the others' openings, the first-phase view is a bijection of the honest masks. So
  the number of masks giving a view does not depend on the key (`view_fiber_one`).
* `abort_exact`: for any abort rule on the first-phase view and any barrier on the party's
  contribution, the count of runs that release a given signature, times the number of signing
  randomnesses, is the count of randomnesses whose signature it is, times the count of surviving
  runs. The surviving outputs are distributed exactly as the lone signer's
  (`conditional_distance_zero`), with distance `0`, not a negligible one.
* `tooth_early_open`: opening the output share before the abort decision breaks this: a rule that
  reads one output bit removes a signature from the surviving runs.
* `Ceremony`: the instance whose barrier is `BeltWal.barrier` on a frozen vector of tags. A
  released signature is the authorized one, and its leaf is spent in every later run
  (`Ceremony.release_durable`); with `JortsKeccak.verify` after the opening, a wire that fails
  the receiver's check is withheld and its leaf stays spent (`Ceremony.rejected_wire_is_spent`),
  and another message accepted on a released leaf comes with a hash pair or a chain preimage
  (`Ceremony.second_message_on_released_leaf`).

The commitment is modelled as perfectly hiding (a bijection of its blinding for each committed
pair) and binding, and the MAC as exact, through the three hypotheses of `Spec`; `Ceremony` meets
them for the affine tag over any commutative ring with an invertible `α`, by comparing the tags
with a frozen vector. The holder of `identity/crates/dregg-belt` keeps no such vector (from a tag
and `α` it could compute the share); there a wrong value passes under one `α` at most
(`BeltWal.wrong_value_fixes_alpha`), a bound and not the equality of `Ceremony.accepted_values`.
-/

namespace Dsig.Crypto.CutTheHash

open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare
open Dsig.Piop
open Dsig.Piop.CommRingOps
open Dsig.Crypto.BeltWal

set_option autoImplicit false

/-! ## Bijections and enumerations -/

/-- A bijection given with its inverse. -/
structure Bij (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

def Bij.symm {α β : Type} (e : Bij α β) : Bij β α := ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

def Bij.trans {α β γ : Type} (e₁ : Bij α β) (e₂ : Bij β γ) : Bij α γ where
  toFun a := e₂.toFun (e₁.toFun a)
  invFun c := e₁.invFun (e₂.invFun c)
  left_inv a := by rw [e₂.left_inv, e₁.left_inv]
  right_inv c := by rw [e₁.right_inv, e₂.right_inv]

/-- `x - y` modulo `Q`. -/
def subMod (Q : Nat) (hQ : 0 < Q) (x y : Fin Q) : Fin Q := ⟨(x.val + Q - y.val) % Q, Nat.mod_lt _ hQ⟩

theorem subMod_involutive (Q : Nat) (hQ : 0 < Q) (x a : Fin Q) :
    subMod Q hQ x (subMod Q hQ x a) = a := by
  apply Fin.ext
  simp only [subMod]
  have hx := x.isLt
  have ha := a.isLt
  by_cases hle : a.val ≤ x.val
  · have h1 : (x.val + Q - a.val) % Q = x.val - a.val := by
      rw [show x.val + Q - a.val = (x.val - a.val) + 1 * Q by omega, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show x.val + Q - (x.val - a.val) = a.val + 1 * Q by omega, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt ha
  · have h1 : (x.val + Q - a.val) % Q = x.val + Q - a.val := Nat.mod_eq_of_lt (by omega)
    rw [h1, show x.val + Q - (x.val + Q - a.val) = a.val by omega]
    exact Nat.mod_eq_of_lt ha

/-- Masking a `w`-bit value by XOR. -/
def xorBij (w : Nat) (x : BitVec w) : Bij (BitVec w) (BitVec w) where
  toFun a := x ^^^ a
  invFun d := x ^^^ d
  left_inv _ := by rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  right_inv _ := by rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

def enumBitVec (w : Nat) : Bij (Fin (2 ^ w)) (BitVec w) where
  toFun i := BitVec.ofNat w i.val
  invFun bv := ⟨bv.toNat, bv.isLt⟩
  left_inv i := by
    apply Fin.ext
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt i.isLt
  right_inv bv := BitVec.eq_of_toNat_eq (by simp)

def enumProd {A B : Type} {n m : Nat} (hm : 0 < m) (ea : Bij (Fin n) A) (eb : Bij (Fin m) B) :
    Bij (Fin (n * m)) (A × B) where
  toFun k :=
    (ea.toFun ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩,
      eb.toFun ⟨k.val % m, Nat.mod_lt k.val hm⟩)
  invFun p :=
    ⟨(ea.invFun p.1).val * m + (eb.invFun p.2).val, by
      have hb := (eb.invFun p.2).isLt
      have ha := Nat.mul_le_mul_right m (ea.invFun p.1).isLt
      rw [Nat.succ_mul] at ha
      omega⟩
  left_inv k := by
    simp only [ea.left_inv, eb.left_inv]
    apply Fin.ext
    have h := Nat.div_add_mod k.val m
    rw [Nat.mul_comm] at h
    exact h
  right_inv p := by
    rcases p with ⟨a, b⟩
    have hb := (eb.invFun b).isLt
    have hDiv : ((ea.invFun a).val * m + (eb.invFun b).val) / m = (ea.invFun a).val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hb, Nat.zero_add]
    have hMod : ((ea.invFun a).val * m + (eb.invFun b).val) % m = (eb.invFun b).val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have hFst : (⟨((ea.invFun a).val * m + (eb.invFun b).val) / m,
        (Nat.div_lt_iff_lt_mul hm).mpr (by
          have ha := Nat.mul_le_mul_right m (ea.invFun a).isLt
          rw [Nat.succ_mul] at ha
          omega)⟩ : Fin n) = ea.invFun a := Fin.ext hDiv
    have hSnd : (⟨((ea.invFun a).val * m + (eb.invFun b).val) % m, Nat.mod_lt _ hm⟩ : Fin m) =
        eb.invFun b := Fin.ext hMod
    exact Prod.ext (by change ea.toFun _ = a; rw [hFst]; exact ea.right_inv a)
      (by change eb.toFun _ = b; rw [hSnd]; exact eb.right_inv b)

theorem qsum_indicator : ∀ (n : Nat) (k : Fin n) (v : Nat),
    qsum n (fun i => if i = k then v else 0) = v
  | 0, k, _ => nomatch k
  | n + 1, k, v => by
    rw [qsum_succ]
    by_cases hk : k = Fin.last n
    · subst hk
      have h0 : qsum n (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) =
          qsum n (fun _ => 0) := qsum_congr fun i => by
        have hne : i.castSucc ≠ Fin.last n := fun e => by
          have h := congrArg Fin.val e
          have hi := i.isLt
          simp at h
          omega
        simp [hne]
      rw [h0]
      simp
    · have hlt : k.val < n := by
        have h1 := k.isLt
        have h2 : k.val ≠ n := fun e => hk (Fin.ext e)
        omega
      have h1 : qsum n (fun i : Fin n => if i.castSucc = k then v else 0) =
          qsum n (fun i => if i = ⟨k.val, hlt⟩ then v else 0) := qsum_congr fun i => by
        by_cases e : i = ⟨k.val, hlt⟩
        · subst e
          simp
        · have hne : i.castSucc ≠ k := fun e' => e (Fin.ext (by
            have h := congrArg Fin.val e'
            simpa using h))
          simp [e, hne]
      have hne : Fin.last n ≠ k := fun e => hk e.symm
      rw [h1, qsum_indicator n ⟨k.val, hlt⟩ v]
      simp [hne]

/-! ## The two phases -/

/-- The honest parties' first-phase randomness: a mask of a ring wire, a mask of an XOR wire and
the blinding of the commitment. -/
structure Masks (Q w : Nat) where
  ring : Fin Q
  xor : BitVec w
  blind : BitVec w
  deriving DecidableEq, Repr

/-- All a party sees before the opening: the two masked wires and the commitment. -/
structure View (Q w : Nat) where
  ring : Fin Q
  xor : BitVec w
  tag : BitVec w
  deriving DecidableEq, Repr

/-- A party that contributes after seeing the others' openings of the same round. -/
structure Rushing (CorruptIn : Type) (Q w : Nat) where
  afterRing : Fin Q → CorruptIn
  afterAll : Fin Q → BitVec w → CorruptIn

def Rushing.const {CorruptIn : Type} {Q w : Nat} (c : CorruptIn) : Rushing CorruptIn Q w :=
  ⟨fun _ => c, fun _ _ => c⟩

/-- The party's whole contribution, a function of its view. -/
def contribution {CorruptIn : Type} {Q w : Nat} (adv : Rushing CorruptIn Q w) (v : View Q w) :
    CorruptIn := adv.afterAll v.ring v.xor

/-- A two-phase signing. `barrier` is the decision to open, a function of the party's
contribution; a passing contribution's output share is the committed one (`binding`), the
committed one is the authenticated one (`mac`), and that one with the party's share is the
signature (`correct`). `commit c t` is the commitment to `(c, t)` as a bijection of its blinding. -/
structure Spec (SK Msg Rand CorruptIn : Type) (Q w : Nat) where
  ringWire : SK → Msg → Rand → Fin Q
  xorWire : SK → Msg → Rand → CorruptIn → BitVec w
  honestShare : SK → Msg → Rand → CorruptIn → BitVec w
  corruptShare : SK → Msg → Rand → CorruptIn → BitVec w
  macShare : SK → Msg → Rand → CorruptIn → BitVec w
  commit : BitVec w → BitVec w → Bij (BitVec w) (BitVec w)
  signature : SK → Msg → Rand → BitVec w
  barrier : CorruptIn → Bool
  committed : SK → Msg → Rand → CorruptIn → BitVec w
  authenticated : SK → Msg → Rand → CorruptIn → BitVec w
  binding : ∀ sk msg r c, barrier c = true → honestShare sk msg r c = committed sk msg r c
  mac : ∀ sk msg r c, barrier c = true → committed sk msg r c = authenticated sk msg r c
  correct : ∀ sk msg r c, authenticated sk msg r c ^^^ corruptShare sk msg r c = signature sk msg r

section Phases

variable {SK Msg Rand CorruptIn : Type} {Q w : Nat}

theorem Spec.reconstruct (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg) (r : Rand)
    (c : CorruptIn) (ok : spec.barrier c = true) :
    spec.honestShare sk msg r c ^^^ spec.corruptShare sk msg r c = spec.signature sk msg r := by
  rw [spec.binding sk msg r c ok, spec.mac sk msg r c ok, spec.correct]

/-- The first-phase view, in the order the protocol produces it. -/
def view (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg) (r : Rand)
    (adv : Rushing CorruptIn Q w) (hQ : 0 < Q) (m : Masks Q w) : View Q w :=
  let dRing := subMod Q hQ (spec.ringWire sk msg r) m.ring
  let dXor := spec.xorWire sk msg r (adv.afterRing dRing) ^^^ m.xor
  let c := adv.afterAll dRing dXor
  ⟨dRing, dXor, (spec.commit (spec.committed sk msg r c) (spec.macShare sk msg r c)).toFun m.blind⟩

/-- **The view is a bijection of the masks**, for every key, message, randomness and strategy. -/
def viewBij (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg) (r : Rand)
    (adv : Rushing CorruptIn Q w) (hQ : 0 < Q) : Bij (Masks Q w) (View Q w) where
  toFun m := view spec sk msg r adv hQ m
  invFun v :=
    let c := contribution adv v
    ⟨subMod Q hQ (spec.ringWire sk msg r) v.ring,
      spec.xorWire sk msg r (adv.afterRing v.ring) ^^^ v.xor,
      (spec.commit (spec.committed sk msg r c) (spec.macShare sk msg r c)).invFun v.tag⟩
  left_inv m := by
    cases m
    simp only [view, contribution, subMod_involutive, ← BitVec.xor_assoc, BitVec.xor_self,
      BitVec.zero_xor, Bij.left_inv]
  right_inv v := by
    cases v
    simp only [view, contribution, subMod_involutive, ← BitVec.xor_assoc, BitVec.xor_self,
      BitVec.zero_xor, Bij.right_inv]

/-- The change of masks under which a run of `(sk₁, msg₁, r₁)` shows the view of `(sk₀, msg₀, r₀)`. -/
def coupling (spec : Spec SK Msg Rand CorruptIn Q w) (sk₀ : SK) (msg₀ : Msg) (r₀ : Rand)
    (sk₁ : SK) (msg₁ : Msg) (r₁ : Rand) (adv : Rushing CorruptIn Q w) (hQ : 0 < Q) :
    Bij (Masks Q w) (Masks Q w) :=
  (viewBij spec sk₀ msg₀ r₀ adv hQ).trans (viewBij spec sk₁ msg₁ r₁ adv hQ).symm

theorem coupling_view (spec : Spec SK Msg Rand CorruptIn Q w) (sk₀ : SK) (msg₀ : Msg) (r₀ : Rand)
    (sk₁ : SK) (msg₁ : Msg) (r₁ : Rand) (adv : Rushing CorruptIn Q w) (hQ : 0 < Q) (m : Masks Q w) :
    view spec sk₁ msg₁ r₁ adv hQ ((coupling spec sk₀ msg₀ r₀ sk₁ msg₁ r₁ adv hQ).toFun m) =
      view spec sk₀ msg₀ r₀ adv hQ m :=
  (viewBij spec sk₁ msg₁ r₁ adv hQ).right_inv _

/-- No opening: the party's rule on its view says abort, or the barrier refuses its contribution. -/
def aborts (spec : Spec SK Msg Rand CorruptIn Q w) (adv : Rushing CorruptIn Q w)
    (abortRule : View Q w → Bool) (v : View Q w) : Bool :=
  abortRule v || !spec.barrier (contribution adv v)

/-- A run: nothing, or the two output shares put together. -/
def exec (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg) (r : Rand)
    (adv : Rushing CorruptIn Q w) (hQ : 0 < Q) (m : Masks Q w) (abortRule : View Q w → Bool) :
    Option (BitVec w) :=
  let v := view spec sk msg r adv hQ m
  if aborts spec adv abortRule v then none
  else
    some (spec.honestShare sk msg r (contribution adv v) ^^^
      spec.corruptShare sk msg r (contribution adv v))

/-- A run that opens releases the signature of its randomness. -/
theorem exec_eq (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg) (r : Rand)
    (adv : Rushing CorruptIn Q w) (hQ : 0 < Q) (m : Masks Q w) (abortRule : View Q w → Bool) :
    exec spec sk msg r adv hQ m abortRule =
      if aborts spec adv abortRule (view spec sk msg r adv hQ m) then none
      else some (spec.signature sk msg r) := by
  unfold exec
  dsimp only
  split
  · rfl
  · rename_i h
    simp only [aborts, Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true,
      Bool.not_eq_false] at h
    rw [spec.reconstruct sk msg r _ h.2]

/-! ## Counting runs -/

abbrev maskCard (Q w : Nat) : Nat := Q * 2 ^ w * 2 ^ w

def enumMasks (Q w : Nat) : Bij (Fin (maskCard Q w)) (Masks Q w) :=
  let e := enumProd (Nat.two_pow_pos w)
    (enumProd (Nat.two_pow_pos w) ⟨id, id, fun _ => rfl, fun _ => rfl⟩ (enumBitVec w)) (enumBitVec w)
  { toFun := fun k => ⟨(e.toFun k).1.1, (e.toFun k).1.2, (e.toFun k).2⟩
    invFun := fun m => e.invFun ((m.ring, m.xor), m.blind)
    left_inv := fun k => e.left_inv k
    right_inv := fun m => by
      cases m
      simp only [e.right_inv] }

def enumViews (Q w : Nat) : Bij (Fin (maskCard Q w)) (View Q w) where
  toFun k := ⟨((enumMasks Q w).toFun k).ring, ((enumMasks Q w).toFun k).xor,
    ((enumMasks Q w).toFun k).blind⟩
  invFun v := (enumMasks Q w).invFun ⟨v.ring, v.xor, v.tag⟩
  left_inv k := (enumMasks Q w).left_inv k
  right_inv v := by
    cases v
    simp only [(enumMasks Q w).right_inv]

/-- Summing over the masks of a run is summing over the views: the key is not in the sum. -/
theorem view_sum (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg) (r : Rand)
    (adv : Rushing CorruptIn Q w) (hQ : 0 < Q) (weight : View Q w → Nat) :
    qsum (maskCard Q w) (fun i => weight (view spec sk msg r adv hQ ((enumMasks Q w).toFun i))) =
      qsum (maskCard Q w) (fun i => weight ((enumViews Q w).toFun i)) := by
  let π : Fin (maskCard Q w) → Fin (maskCard Q w) := fun i =>
    (enumViews Q w).invFun ((viewBij spec sk msg r adv hQ).toFun ((enumMasks Q w).toFun i))
  have hπ : Function.Injective π := fun i j h => by
    have h1 := congrArg (enumViews Q w).toFun h
    simp only [π, (enumViews Q w).right_inv] at h1
    have h2 := congrArg (viewBij spec sk msg r adv hQ).invFun h1
    simp only [(viewBij spec sk msg r adv hQ).left_inv] at h2
    have h3 := congrArg (enumMasks Q w).invFun h2
    simpa only [(enumMasks Q w).left_inv] using h3
  have hp := qsum_perm (maskCard Q w) (fun i => weight ((enumViews Q w).toFun i)) π hπ
  rw [← hp]
  exact qsum_congr fun i => by
    simp only [π, (enumViews Q w).right_inv]
    rfl

/-- **Exactly one mask gives each view**, whatever the key, message and randomness. -/
theorem view_fiber_one (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg) (r : Rand)
    (adv : Rushing CorruptIn Q w) (hQ : 0 < Q) (target : View Q w) :
    qsum (maskCard Q w) (fun i =>
      if view spec sk msg r adv hQ ((enumMasks Q w).toFun i) = target then 1 else 0) = 1 := by
  rw [view_sum spec sk msg r adv hQ (fun v => if v = target then 1 else 0)]
  have h : qsum (maskCard Q w) (fun i => if (enumViews Q w).toFun i = target then 1 else 0) =
      qsum (maskCard Q w) (fun i => if i = (enumViews Q w).invFun target then 1 else 0) :=
    qsum_congr fun i => by
      by_cases e : i = (enumViews Q w).invFun target
      · subst e
        simp [(enumViews Q w).right_inv]
      · have hne : (enumViews Q w).toFun i ≠ target := fun hv => e (by
          have h := congrArg (enumViews Q w).invFun hv
          simpa only [(enumViews Q w).left_inv] using h)
        simp [e, hne]
  rw [h, qsum_indicator]

/-- Views on which a rule does not abort. The key is not in the count. -/
def viewSurvivors (rule : View Q w → Bool) : Nat :=
  qsum (maskCard Q w) fun i => if rule ((enumViews Q w).toFun i) then 0 else 1

/-- Signing randomnesses, of `cardR`, whose signature is `target`. -/
def idealCount (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg) (cardR : Nat)
    (decode : Fin cardR → Rand) (target : BitVec w) : Nat :=
  qsum cardR fun i => if spec.signature sk msg (decode i) = target then 1 else 0

/-- Runs, over randomness and masks, that release `target`. -/
def releasedCount (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg) (cardR : Nat)
    (decode : Fin cardR → Rand) (adv : Rushing CorruptIn Q w) (hQ : 0 < Q)
    (abortRule : View Q w → Bool) (target : BitVec w) : Nat :=
  qsum cardR fun i => qsum (maskCard Q w) fun j =>
    if exec spec sk msg (decode i) adv hQ ((enumMasks Q w).toFun j) abortRule = some target then 1
    else 0

/-- Runs that release anything. -/
def survivingRuns (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg) (cardR : Nat)
    (decode : Fin cardR → Rand) (adv : Rushing CorruptIn Q w) (hQ : 0 < Q)
    (abortRule : View Q w → Bool) : Nat :=
  qsum cardR fun i => qsum (maskCard Q w) fun j =>
    if (exec spec sk msg (decode i) adv hQ ((enumMasks Q w).toFun j) abortRule).isSome then 1 else 0

/-- Numerator of the total variation between the released signatures and the lone signer's,
with both denominators multiplied through. -/
def distanceNum (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg) (cardR : Nat)
    (decode : Fin cardR → Rand) (adv : Rushing CorruptIn Q w) (hQ : 0 < Q)
    (abortRule : View Q w → Bool) : Nat :=
  qsum (2 ^ w) fun s =>
    natAbsDiff
      (releasedCount spec sk msg cardR decode adv hQ abortRule ((enumBitVec w).toFun s) * cardR)
      (idealCount spec sk msg cardR decode ((enumBitVec w).toFun s) *
        survivingRuns spec sk msg cardR decode adv hQ abortRule)

/-- The surviving runs are every randomness times the surviving views. -/
theorem survivingRuns_eq (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg)
    (cardR : Nat) (decode : Fin cardR → Rand) (adv : Rushing CorruptIn Q w) (hQ : 0 < Q)
    (abortRule : View Q w → Bool) :
    survivingRuns spec sk msg cardR decode adv hQ abortRule =
      cardR * viewSurvivors (aborts spec adv abortRule) := by
  have inner : ∀ i : Fin cardR,
      qsum (maskCard Q w) (fun j =>
        if (exec spec sk msg (decode i) adv hQ ((enumMasks Q w).toFun j) abortRule).isSome then 1
        else 0) = viewSurvivors (aborts spec adv abortRule) := by
    intro i
    rw [viewSurvivors, ← view_sum spec sk msg (decode i) adv hQ
      (fun v => if aborts spec adv abortRule v then 0 else 1)]
    exact qsum_congr fun j => by
      rw [exec_eq]
      cases aborts spec adv abortRule (view spec sk msg (decode i) adv hQ ((enumMasks Q w).toFun j)) <;>
        rfl
  unfold survivingRuns
  rw [qsum_congr inner, qsum_const]

/-- The runs releasing `target` are the randomnesses that sign it times the surviving views. -/
theorem releasedCount_eq (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg)
    (cardR : Nat) (decode : Fin cardR → Rand) (adv : Rushing CorruptIn Q w) (hQ : 0 < Q)
    (abortRule : View Q w → Bool) (target : BitVec w) :
    releasedCount spec sk msg cardR decode adv hQ abortRule target =
      idealCount spec sk msg cardR decode target * viewSurvivors (aborts spec adv abortRule) := by
  have inner : ∀ i : Fin cardR,
      qsum (maskCard Q w) (fun j =>
        if exec spec sk msg (decode i) adv hQ ((enumMasks Q w).toFun j) abortRule = some target
        then 1 else 0) =
      (if spec.signature sk msg (decode i) = target then 1 else 0) *
        viewSurvivors (aborts spec adv abortRule) := by
    intro i
    by_cases hm : spec.signature sk msg (decode i) = target
    · simp only [hm, ↓reduceIte, Nat.one_mul]
      rw [viewSurvivors, ← view_sum spec sk msg (decode i) adv hQ
        (fun v => if aborts spec adv abortRule v then 0 else 1)]
      exact qsum_congr fun j => by
        rw [exec_eq, hm]
        cases aborts spec adv abortRule (view spec sk msg (decode i) adv hQ ((enumMasks Q w).toFun j)) <;>
          simp
    · simp only [hm, ↓reduceIte, Nat.zero_mul]
      have z : qsum (maskCard Q w) (fun j =>
          if exec spec sk msg (decode i) adv hQ ((enumMasks Q w).toFun j) abortRule = some target
          then 1 else 0) = qsum (maskCard Q w) (fun _ => 0) := qsum_congr fun j => by
        rw [exec_eq]
        cases aborts spec adv abortRule (view spec sk msg (decode i) adv hQ ((enumMasks Q w).toFun j)) <;>
          simp [hm]
      rw [z]
      simp
  unfold releasedCount idealCount
  rw [qsum_congr inner, qsum_mul_right]

/-- **Aborts carry nothing.** For every abort rule on the first-phase view and every strategy:
two runs under different keys, messages and randomness show one view under coupled masks; and
for each signature, (runs releasing it) × (randomnesses) = (randomnesses signing it) ×
(surviving runs), so the distance numerator is `0`. -/
theorem abort_exact (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg) (cardR : Nat)
    (decode : Fin cardR → Rand) (adv : Rushing CorruptIn Q w) (hQ : 0 < Q)
    (abortRule : View Q w → Bool) :
    (∀ (sk' : SK) (msg' : Msg) (r r' : Rand) (m : Masks Q w),
      abortRule (view spec sk' msg' r' adv hQ ((coupling spec sk msg r sk' msg' r' adv hQ).toFun m)) =
        abortRule (view spec sk msg r adv hQ m)) ∧
    (∀ target : BitVec w,
      releasedCount spec sk msg cardR decode adv hQ abortRule target * cardR =
        idealCount spec sk msg cardR decode target *
          survivingRuns spec sk msg cardR decode adv hQ abortRule) ∧
    distanceNum spec sk msg cardR decode adv hQ abortRule = 0 := by
  have cross : ∀ target : BitVec w,
      releasedCount spec sk msg cardR decode adv hQ abortRule target * cardR =
        idealCount spec sk msg cardR decode target *
          survivingRuns spec sk msg cardR decode adv hQ abortRule := by
    intro target
    rw [releasedCount_eq, survivingRuns_eq, Nat.mul_assoc,
      Nat.mul_comm (viewSurvivors (aborts spec adv abortRule)) cardR]
  refine ⟨fun sk' msg' r r' m => congrArg abortRule (coupling_view spec sk msg r sk' msg' r' adv hQ m),
    cross, ?_⟩
  unfold distanceNum
  rw [qsum_congr (g := fun _ => 0) fun s => by rw [cross, natAbsDiff_self]]
  simp

/-- The total variation between the released signatures and the lone signer's, as a numerator and
a denominator; undefined when no run survives. -/
def conditionalDistance (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg) (cardR : Nat)
    (decode : Fin cardR → Rand) (adv : Rushing CorruptIn Q w) (hQ : 0 < Q)
    (abortRule : View Q w → Bool) : Option (Nat × Nat) :=
  if 0 < survivingRuns spec sk msg cardR decode adv hQ abortRule then
    some (distanceNum spec sk msg cardR decode adv hQ abortRule,
      2 * cardR * survivingRuns spec sk msg cardR decode adv hQ abortRule)
  else none

/-- **Distance zero whenever a run survives.** -/
theorem conditional_distance_zero (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg)
    (cardR : Nat) (decode : Fin cardR → Rand) (adv : Rushing CorruptIn Q w) (hQ : 0 < Q)
    (abortRule : View Q w → Bool)
    (alive : 0 < survivingRuns spec sk msg cardR decode adv hQ abortRule) :
    ∃ den, 0 < den ∧
      conditionalDistance spec sk msg cardR decode adv hQ abortRule = some (0, den) := by
  have hc : 0 < cardR := Nat.pos_of_ne_zero fun hz => by
    rw [survivingRuns_eq, hz, Nat.zero_mul] at alive
    exact Nat.lt_irrefl _ alive
  refine ⟨_, Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hc) alive, ?_⟩
  simp only [conditionalDistance, alive, ↓reduceIte,
    (abort_exact spec sk msg cardR decode adv hQ abortRule).2.2]

theorem all_abort_undefined (spec : Spec SK Msg Rand CorruptIn Q w) (sk : SK) (msg : Msg)
    (cardR : Nat) (decode : Fin cardR → Rand) (adv : Rushing CorruptIn Q w) (hQ : 0 < Q) :
    conditionalDistance spec sk msg cardR decode adv hQ (fun _ => true) = none := by
  have z : survivingRuns spec sk msg cardR decode adv hQ (fun _ => true) = 0 := by
    rw [survivingRuns_eq]
    simp [viewSurvivors, aborts]
  simp [conditionalDistance, z]

end Phases

/-- A party that answers after seeing the openings, and aborts on a bit of the commitment: half
the sixteen runs survive, and each of the two signatures is released four times. -/
theorem selective_abort_witness :
    let spec : Spec (Fin 2) Unit (Fin 2) (BitVec 1) 2 1 :=
      { ringWire := fun sk _ _ => sk
        xorWire := fun _ _ r c => c ^^^ BitVec.ofNat 1 r.val
        honestShare := fun _ _ r c => BitVec.ofNat 1 r.val ^^^ c
        corruptShare := fun _ _ _ c => c
        macShare := fun sk _ _ c => BitVec.ofNat 1 sk.val ^^^ c
        commit := fun y tag => xorBij 1 (y ^^^ tag)
        signature := fun _ _ r => BitVec.ofNat 1 r.val
        barrier := fun _ => true
        committed := fun _ _ r c => BitVec.ofNat 1 r.val ^^^ c
        authenticated := fun _ _ r c => BitVec.ofNat 1 r.val ^^^ c
        binding := fun _ _ _ _ _ => rfl
        mac := fun _ _ _ _ _ => rfl
        correct := fun _ _ _ _ => by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] }
    let adv : Rushing (BitVec 1) 2 1 :=
      ⟨fun d => BitVec.ofNat 1 d.val, fun d b => BitVec.ofNat 1 d.val ^^^ b⟩
    let rule : View 2 1 → Bool := fun v => v.tag.getLsbD 0
    survivingRuns spec 0 () 2 id adv (by decide) rule = 8 ∧
      releasedCount spec 0 () 2 id adv (by decide) rule 0 = 4 ∧
      releasedCount spec 0 () 2 id adv (by decide) rule 1 = 4 ∧
      distanceNum spec 0 () 2 id adv (by decide) rule = 0 := by
  intro spec adv rule
  have eight : survivingRuns spec 0 () 2 id adv (by decide) rule = 8 := by
    rw [survivingRuns_eq]
    decide
  have h := abort_exact spec 0 () 2 id adv (by decide) rule
  refine ⟨eight, ?_, ?_, h.2.2⟩
  · have hc := h.2.1 0
    rw [eight] at hc
    have i0 : idealCount spec 0 () 2 id 0 = 1 := by decide
    rw [i0] at hc
    omega
  · have hc := h.2.1 1
    rw [eight] at hc
    have i1 : idealCount spec 0 () 2 id 1 = 1 := by decide
    rw [i1] at hc
    omega

/-- **Opening before the decision leaks.** If the honest output share is shown before the abort
decision, a rule that aborts on one bit of the output removes signature `1` from the surviving
runs while the lone signer produces it half the time. -/
theorem tooth_early_open :
    let sig : Fin 2 → BitVec 2 := fun r => BitVec.ofNat 2 r.val
    let key : BitVec 2 := 2
    let early : Fin 2 → Option (BitVec 2) := fun r =>
      if ((sig r ^^^ key) ^^^ key).getLsbD 0 then none else some ((sig r ^^^ key) ^^^ key)
    let surviving := qsum 2 fun r => if (early r).isSome then 1 else 0
    let released := qsum 2 fun r => if early r = some 1 then 1 else 0
    let ideal := qsum 2 fun r => if sig r = 1 then 1 else 0
    0 < surviving ∧ 0 < natAbsDiff (released * 2) (ideal * surviving) := by
  decide

/-! ## The barrier of the belt -/

/-- One signing of one leaf and digest by masked shares with frozen tags: the tags the
authorized circuit gave each party are fixed beforehand, and a contribution passes when its tags
are those and `BeltWal.barrier` holds. -/
structure Ceremony (R : Type) (Q w : Nat) where
  quorum : Quorum
  keys : MacKeys R
  alphaInv : R
  leaf : Nat
  digest : Digest
  trustedTags : List (Nat × R)
  pack : R → BitVec w
  ringWire : Fin Q
  xorWire : BitVec w
  companion : BitVec w

namespace Ceremony

variable {R : Type} [LawfulCommRing R] {Q w : Nat} (p : Ceremony R Q w)

local instance : Std.Associative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_assoc⟩
local instance : Std.Commutative (CommRingOps.add (R := R)) := ⟨LawfulCommRing.add_comm⟩

def maskOf (sh : MacShare R) : R := p.keys.mask sh.party p.leaf p.digest

def unmask (sh : MacShare R) : R := sub sh.masked (p.maskOf sh)

/-- The sum of the shares, computed on the masked values before any mask is removed. -/
def aggregate (xs : List (MacShare R)) : R :=
  sub ((xs.map MacShare.masked).foldr add zero) ((xs.map p.maskOf).foldr add zero)

theorem aggregate_eq_unmasked (xs : List (MacShare R)) :
    p.aggregate xs = (xs.map p.unmask).foldr add zero := by
  induction xs with
  | nil => exact LawfulCommRing.sub_self zero
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih]
    simp only [aggregate, unmask, List.map_cons, List.foldr_cons, LawfulCommRing.sub_eq_add_neg,
      LawfulCommRing.neg_add]
    ac_rfl

/-- The share a tag stands for: `α⁻¹ (τ - β)`. -/
def decodeTag (t : Nat × R) : R := mul p.alphaInv (sub t.2 (p.keys.beta t.1 p.leaf p.digest))

def tags (xs : List (MacShare R)) : List (Nat × R) := xs.map fun sh => (sh.party, sh.tag)

/-- The authorized output: the packed sum of the shares the frozen tags stand for. -/
def reconstructed : BitVec w := p.pack ((p.trustedTags.map p.decodeTag).foldr add zero)

variable [DecidableEq R]

theorem unmask_eq_decode (unit : mul p.alphaInv p.keys.alpha = one) (sh : MacShare R)
    (ok : verifyShare p.keys p.leaf p.digest sh = true) :
    p.unmask sh = p.decodeTag (sh.party, sh.tag) := by
  have ht := LawfulCommRing.eq_of_sub_eq_zero (verifyShare_residual p.keys p.leaf p.digest sh ok)
  have h2 : sub sh.tag (p.keys.beta sh.party p.leaf p.digest) =
      mul p.keys.alpha (sub sh.masked (p.keys.mask sh.party p.leaf p.digest)) := by
    rw [ht, LawfulCommRing.mul_sub]
    simp only [LawfulCommRing.sub_eq_add_neg]
    have e : add (add (mul p.keys.alpha sh.masked)
          (add (p.keys.beta sh.party p.leaf p.digest)
            (neg (mul p.keys.alpha (p.keys.mask sh.party p.leaf p.digest)))))
          (neg (p.keys.beta sh.party p.leaf p.digest)) =
        add (add (mul p.keys.alpha sh.masked)
            (neg (mul p.keys.alpha (p.keys.mask sh.party p.leaf p.digest))))
          (add (p.keys.beta sh.party p.leaf p.digest) (neg (p.keys.beta sh.party p.leaf p.digest))) := by
      ac_rfl
    rw [e, LawfulCommRing.add_right_neg, LawfulCommRing.add_zero]
  simp only [decodeTag, unmask, maskOf]
  rw [h2, ← LawfulCommRing.mul_assoc, unit, LawfulCommRing.one_mul]

/-- With the frozen tags and every share verified, the unmasked shares are the authorized ones. -/
theorem accepted_values (unit : mul p.alphaInv p.keys.alpha = one) (xs : List (MacShare R))
    (freeze : tags xs = p.trustedTags)
    (ok : xs.all (verifyShare p.keys p.leaf p.digest) = true) :
    xs.map p.unmask = p.trustedTags.map p.decodeTag := by
  rw [← freeze, tags, List.map_map]
  exact List.map_congr_left fun sh hm =>
    p.unmask_eq_decode unit sh (List.all_eq_true.mp ok sh hm)

/-- The two-phase signing whose barrier is the belt's. The key is the two wires; the randomness
is the complementary output share. -/
def spec (unit : mul p.alphaInv p.keys.alpha = one) (s : Latch) :
    Spec (Fin Q × BitVec w) Unit (BitVec w) (List (MacShare R)) Q w where
  ringWire key _ _ := key.1
  xorWire key _ _ _ := key.2
  honestShare _ _ _ xs := p.pack ((xs.map p.unmask).foldr add zero)
  corruptShare _ _ r _ := r
  macShare _ _ _ xs := p.pack ((xs.map MacShare.tag).foldr add zero)
  commit y tag := xorBij w (y ^^^ tag)
  signature _ _ r := p.reconstructed ^^^ r
  barrier xs := decide (tags xs = p.trustedTags) &&
    BeltWal.barrier p.quorum p.keys s p.leaf p.digest xs
  committed _ _ _ xs := p.pack (p.aggregate xs)
  authenticated _ _ _ _ := p.reconstructed
  binding _ _ _ xs _ := by rw [p.aggregate_eq_unmasked xs]
  mac _ _ _ xs ok := by
    have h := Bool.and_eq_true_iff.mp ok
    have hb := h.2
    unfold BeltWal.barrier at hb
    rw [p.aggregate_eq_unmasked xs,
      p.accepted_values unit xs (of_decide_eq_true h.1) (Bool.and_eq_true_iff.mp hb).2]
    rfl
  correct _ _ _ _ := rfl

/-- The stateful signing: the party's view, its contribution, the frozen-tag check, the belt's
permit, and the release of what the permit opened. -/
def run (unit : mul p.alphaInv p.keys.alpha = one) (s : Latch)
    (adv : Rushing (List (MacShare R)) Q w) (hQ : 0 < Q) (m : Masks Q w)
    (abortRule : View Q w → Bool) : Option (BitVec w) × Latch :=
  let v := view (p.spec unit s) (p.ringWire, p.xorWire) () p.companion adv hQ m
  let xs := contribution adv v
  if abortRule v || !decide (tags xs = p.trustedTags) then (none, s)
  else
    match openPermit p.quorum p.keys s p.leaf p.digest xs with
    | (.aborted, s') => (none, s')
    | (.opened _ vals, s') => (some (p.pack (vals.foldr add zero) ^^^ p.companion), s')

private theorem run_core (s : Latch) (a : Bool) (xs : List (MacShare R)) :
    (if a || !decide (tags xs = p.trustedTags) then ((none : Option (BitVec w)), s)
      else
        match openPermit p.quorum p.keys s p.leaf p.digest xs with
        | (.aborted, s') => (none, s')
        | (.opened _ vals, s') => (some (p.pack (vals.foldr add zero) ^^^ p.companion), s')) =
      ((if a || !(decide (tags xs = p.trustedTags) &&
            BeltWal.barrier p.quorum p.keys s p.leaf p.digest xs) then none
        else some (p.pack ((xs.map p.unmask).foldr add zero) ^^^ p.companion)),
        if (if a || !(decide (tags xs = p.trustedTags) &&
            BeltWal.barrier p.quorum p.keys s p.leaf p.digest xs) then (none : Option (BitVec w))
          else some (p.pack ((xs.map p.unmask).foldr add zero) ^^^ p.companion)).isSome
        then s.burn p.digest else s) := by
  unfold openPermit
  cases a <;> cases decide (tags xs = p.trustedTags) <;>
    cases BeltWal.barrier p.quorum p.keys s p.leaf p.digest xs <;> rfl

/-- `run` releases what the two-phase signing releases, and burns the leaf exactly when it does. -/
theorem run_eq (unit : mul p.alphaInv p.keys.alpha = one) (s : Latch)
    (adv : Rushing (List (MacShare R)) Q w) (hQ : 0 < Q) (m : Masks Q w)
    (abortRule : View Q w → Bool) :
    p.run unit s adv hQ m abortRule =
      (exec (p.spec unit s) (p.ringWire, p.xorWire) () p.companion adv hQ m abortRule,
        if (exec (p.spec unit s) (p.ringWire, p.xorWire) () p.companion adv hQ m abortRule).isSome
        then s.burn p.digest else s) :=
  p.run_core s _ _

/-- **A released signature is the authorized one, and its leaf is spent for good**: in every
later run, under any quorum and keys and across any crashes, only later leaves are released. -/
theorem release_durable (unit : mul p.alphaInv p.keys.alpha = one) (s s' : Latch)
    (adv : Rushing (List (MacShare R)) Q w) (hQ : 0 < Q) (m : Masks Q w)
    (abortRule : View Q w → Bool) (sig : BitVec w)
    (ok : p.run unit s adv hQ m abortRule = (some sig, s')) :
    sig = p.reconstructed ^^^ p.companion ∧ s'.wal.anchor = p.leaf + 1 ∧
      ∀ (q : Quorum) (keys : MacKeys R) (es : List (Event R)), ∀ i ∈ (BeltWal.run q keys s' es).1,
        p.leaf < i := by
  rw [p.run_eq unit s adv hQ m abortRule, exec_eq] at ok
  split at ok
  · cases (Prod.mk.inj ok).1
  · rename_i pass
    simp only [aborts, Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true,
      Bool.not_eq_false] at pass
    have gate : BeltWal.barrier p.quorum p.keys s p.leaf p.digest
        (contribution adv (view (p.spec unit s) (p.ringWire, p.xorWire) () p.companion adv hQ m)) =
        true := (Bool.and_eq_true_iff.mp pass.2).2
    simp only [BeltWal.barrier, Bool.and_eq_true, beq_iff_eq] at gate
    obtain ⟨hsig, hs⟩ := Prod.mk.inj ok
    simp only [Option.isSome_some, ↓reduceIte] at hs
    subst hs
    have anchor : (s.burn p.digest).wal.anchor = p.leaf + 1 := by
      rw [Latch.burn_anchor, gate.1.1.2]
    refine ⟨(Option.some.inj hsig).symm, anchor, fun q keys es i mem => ?_⟩
    have floor := (no_leaf_twice_across_crashes q keys es (s.burn p.digest)).2 i mem
    omega

end Ceremony

/-! ## The released bits as a signature wire -/

open Dsig.Crypto.JortsKeccak in
/-- `k` little-endian bytes of a number. -/
def leBytes : Nat → Nat → JortsKeccak.Bytes
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: leBytes k (n / 256)

@[simp] theorem leBytes_length : ∀ (k n : Nat), (leBytes k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [leBytes, leBytes_length k]

theorem leNat_leBytes : ∀ (k n : Nat), n < 256 ^ k → JortsKeccak.leNat (leBytes k n) = n
  | 0, n, h => by
    simp only [Nat.pow_zero] at h
    simp only [leBytes, JortsKeccak.leNat]
    omega
  | k + 1, n, h => by
    rw [Nat.pow_succ] at h
    have ih := leNat_leBytes k (n / 256) ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)
    simp only [leBytes, JortsKeccak.leNat, ih, UInt8.toNat_ofNat']
    omega

namespace Ceremony

open Dsig.Crypto.JortsKeccak (Profile verify wireLeaf)

/-- The released bits as the bytes of a signature, every byte kept. -/
def wire (profile : Profile) (sig : BitVec (8 * profile.wireBytes)) : JortsKeccak.Bytes :=
  leBytes profile.wireBytes sig.toNat

theorem wire_exact (profile : Profile) (sig : BitVec (8 * profile.wireBytes)) :
    (wire profile sig).length = profile.wireBytes ∧ JortsKeccak.leNat (wire profile sig) = sig.toNat := by
  refine ⟨leBytes_length _ _, leNat_leBytes _ _ ?_⟩
  have h := sig.isLt
  rwa [Nat.pow_mul] at h

variable {R : Type} [LawfulCommRing R] [DecidableEq R] {Q : Nat} (profile : Profile)
  (p : Ceremony R Q (8 * profile.wireBytes))

/-- Sign, then check the opened wire as a receiver would, for the ceremony's leaf and digest. A
wire that fails is withheld; the latch is the one the opening left. -/
def runJorts (H : JortsKeccak.Bytes → JortsKeccak.Bytes) (unit : mul p.alphaInv p.keys.alpha = one)
    (s : Latch) (seed root : JortsKeccak.Bytes)
    (adv : Rushing (List (MacShare R)) Q (8 * profile.wireBytes)) (hQ : 0 < Q)
    (m : Masks Q (8 * profile.wireBytes)) (abortRule : View Q (8 * profile.wireBytes) → Bool) :
    Option JortsKeccak.Bytes × Latch :=
  (((p.run unit s adv hQ m abortRule).1.map (wire profile)).filter fun sig =>
      wireLeaf profile sig == p.leaf && verify profile H seed root p.digest sig,
    (p.run unit s adv hQ m abortRule).2)

/-- **What a released wire is**: the authorized bits, accepted by the receiver's check for the
ceremony's digest, on the ceremony's leaf, which is a leaf of the tree and is spent for good. -/
theorem runJorts_verified (H : JortsKeccak.Bytes → JortsKeccak.Bytes)
    (unit : mul p.alphaInv p.keys.alpha = one) (s s' : Latch) (seed root sig : JortsKeccak.Bytes)
    (adv : Rushing (List (MacShare R)) Q (8 * profile.wireBytes)) (hQ : 0 < Q)
    (m : Masks Q (8 * profile.wireBytes)) (abortRule : View Q (8 * profile.wireBytes) → Bool)
    (ok : p.runJorts profile H unit s seed root adv hQ m abortRule = (some sig, s')) :
    sig = wire profile (p.reconstructed ^^^ p.companion) ∧
      verify profile H seed root p.digest sig = true ∧ wireLeaf profile sig = p.leaf ∧
      p.leaf < 2 ^ profile.height ∧ s'.wal.anchor = p.leaf + 1 ∧
      ∀ (q : Quorum) (keys : MacKeys R) (es : List (Event R)), ∀ i ∈ (BeltWal.run q keys s' es).1,
        p.leaf < i := by
  unfold runJorts at ok
  obtain ⟨filter, rfl⟩ := Prod.mk.inj ok
  obtain ⟨bytes, check⟩ := Option.filter_eq_some_iff.mp filter
  obtain ⟨leaf, verified⟩ := Bool.and_eq_true_iff.mp check
  have leafEq := eq_of_beq leaf
  cases hrun : (p.run unit s adv hQ m abortRule).1 with
  | none =>
    rw [hrun] at bytes
    cases bytes
  | some bits =>
    rw [hrun] at bytes
    obtain ⟨recon, anchor, future⟩ := p.release_durable unit s
      (p.run unit s adv hQ m abortRule).2 adv hQ m abortRule bits (Prod.ext hrun rfl)
    refine ⟨(Option.some.inj bytes).symm.trans (congrArg (wire profile) recon), verified, leafEq,
      ?_, anchor, future⟩
    rw [← leafEq]
    exact ((JortsKeccak.verify_iff profile H seed root p.digest sig).mp verified).leaf

/-- **Another message accepted on a released leaf.** The quorum releases one signature a leaf
(`runJorts_verified`), so a second accepted message on that leaf is somebody else's: with the
released wire it gives two message bindings with one hash, two different strings of the two
verifications with one `nBytes` hash, or a chain on which the other signature's node walks
forward to the released one (`JortsKeccak.two_signatures_one_leaf`). -/
theorem second_message_on_released_leaf (H : JortsKeccak.Bytes → JortsKeccak.Bytes)
    (hH : ∀ x, (H x).length = 32) (unit : mul p.alphaInv p.keys.alpha = one) (s s' : Latch)
    (seed root sig : JortsKeccak.Bytes)
    (adv : Rushing (List (MacShare R)) Q (8 * profile.wireBytes)) (hQ : 0 < Q)
    (m : Masks Q (8 * profile.wireBytes)) (abortRule : View Q (8 * profile.wireBytes) → Bool)
    (ok : p.runJorts profile H unit s seed root adv hQ m abortRule = (some sig, s'))
    (msg' sig' : JortsKeccak.Bytes) (ok' : verify profile H seed root msg' sig' = true)
    (leaf' : wireLeaf profile sig' = p.leaf) (ne : p.digest ≠ msg') :
    JortsKeccak.Collide H
        (JortsKeccak.bindInput profile seed root (JortsKeccak.wireSalt profile sig) p.digest p.leaf)
        (JortsKeccak.bindInput profile seed root (JortsKeccak.wireSalt profile sig') msg' p.leaf) ∨
      (∃ x ∈ JortsKeccak.queries profile H seed root p.digest sig p.leaf,
        ∃ y ∈ JortsKeccak.queries profile H seed root msg' sig' p.leaf,
          JortsKeccak.Collide (fun b => (H b).take profile.nBytes) x y) ∨
      ∃ c, c < profile.chains ∧
        JortsKeccak.digit profile (JortsKeccak.codeBytes profile H seed root msg' sig' p.leaf) c <
          JortsKeccak.digit profile (JortsKeccak.codeBytes profile H seed root p.digest sig p.leaf) c ∧
        JortsKeccak.advance (JortsKeccak.chainStep profile H seed p.leaf c)
            (JortsKeccak.digit profile (JortsKeccak.codeBytes profile H seed root msg' sig' p.leaf) c)
            (JortsKeccak.digit profile (JortsKeccak.codeBytes profile H seed root p.digest sig p.leaf) c -
              JortsKeccak.digit profile (JortsKeccak.codeBytes profile H seed root msg' sig' p.leaf) c)
            (JortsKeccak.wireNode profile sig' c) = JortsKeccak.wireNode profile sig c := by
  obtain ⟨_, verified, leafEq, _⟩ := p.runJorts_verified profile H unit s s' seed root sig adv hQ m
    abortRule ok
  have h := JortsKeccak.two_signatures_one_leaf profile H hH seed root p.digest msg' sig sig'
    verified ok' (leaf'.trans leafEq.symm) ne
  rw [leafEq] at h
  exact h

/-- **A wire that fails the receiver's check is withheld, and its leaf stays spent**, also after
a restart in any crash mode. -/
theorem rejected_wire_is_spent (H : JortsKeccak.Bytes → JortsKeccak.Bytes)
    (unit : mul p.alphaInv p.keys.alpha = one) (s s' : Latch) (seed root : JortsKeccak.Bytes)
    (bits : BitVec (8 * profile.wireBytes))
    (adv : Rushing (List (MacShare R)) Q (8 * profile.wireBytes)) (hQ : 0 < Q)
    (m : Masks Q (8 * profile.wireBytes)) (abortRule : View Q (8 * profile.wireBytes) → Bool)
    (opened : p.run unit s adv hQ m abortRule = (some bits, s'))
    (reject : verify profile H seed root p.digest (wire profile bits) = false) :
    p.runJorts profile H unit s seed root adv hQ m abortRule = (none, s') ∧
      ∀ (mode : Crash) (q : Quorum) (keys : MacKeys R) (es : List (Event R)),
        ∀ i ∈ (BeltWal.run q keys (s'.crash mode) es).1, p.leaf < i := by
  constructor
  · simp only [runJorts, opened, Option.map_some, Option.filter, reject, Bool.and_false]
    rfl
  · intro mode q keys es i mem
    have floor := (no_leaf_twice_across_crashes q keys es (s'.crash mode)).2 i mem
    rw [Latch.crash_anchor, (p.release_durable unit s s' adv hQ m abortRule bits opened).2.1] at floor
    exact floor

end Ceremony

/-- Two parties of three over the integers with `α = -1`: the frozen tags open and release; a
changed masked value, and a changed masked value with a changed tag, release nothing and leave
the latch as it was. -/
theorem ceremony_witness :
    let k : MacKeys Int := ⟨-1, fun _ _ _ => 10, fun _ _ _ => 5, fun _ _ _ => (1, 1)⟩
    let p : Ceremony Int 2 8 :=
      ⟨⟨2, 3⟩, k, -1, 0, [], [(0, 3), (2, 0)], fun v => BitVec.ofNat 8 v.toNat, 1, 9, 3⟩
    let latch := Latch.init 0 0 []
    let execute := fun xs => p.run (by decide) latch (.const xs) (by decide) ⟨1, 0, 1⟩ (fun _ => false)
    execute [⟨0, 12, 3⟩, ⟨2, 15, 0⟩] = (some 18, latch.burn []) ∧
      execute [⟨0, 13, 3⟩, ⟨2, 15, 0⟩] = (none, latch) ∧
      execute [⟨0, 13, 2⟩, ⟨2, 15, 0⟩] = (none, latch) := by
  decide

#assert_std_axioms
  subMod_involutive
  qsum_indicator
  view_sum
  view_fiber_one
  coupling_view
  exec_eq
  survivingRuns_eq
  releasedCount_eq
  abort_exact
  conditional_distance_zero
  all_abort_undefined
  selective_abort_witness
  tooth_early_open
  Ceremony.aggregate_eq_unmasked
  Ceremony.accepted_values
  Ceremony.run_eq
  Ceremony.release_durable
  Ceremony.wire_exact
  Ceremony.runJorts_verified
  Ceremony.second_message_on_released_leaf
  Ceremony.rejected_wire_is_spent
  ceremony_witness

end Dsig.Crypto.CutTheHash

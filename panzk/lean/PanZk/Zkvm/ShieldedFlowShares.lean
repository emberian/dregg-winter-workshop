-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowOrderNoise
import PanZk.Zkvm.FlowShareCheck
import Dsig.Piop.PiopSoundGkr
import PanZk.Keccak.TurboShake50Slab

/-!
# Interpolating a proof-checked Flow opening

The base seats are the first threshold replies used by
`reconstruct_excess_demand`. The two residues of a Lagrange weight are
represented by one natural number (their CRT lift). The moment checks are
on those very seats. Both the transformed secret and the pad of this slot
are Shamir sharings. Turning the pad by the venue and U digest commutes
with reconstruction. No signature is used as evidence for a number.
-/

namespace PanZk.Zkvm.ShieldedFlowShares

open PanZk.Pool.FlowCurve
open PanZk.Pool.FlowSilentHandover (LagrangeMomentsAtZero lagrange_reconstruct_shamir)
open PanZk.Pool.MultiVenueSuperposition (keyMask keyMask_canonical crtVecAdd)
open PanZk.Keccak.TurboShake50Slab (turbo50)
open Dsig.Compiler.SlabKeccak (le8)
open Dsig.Spine.PrimeField (PrimeModulus PField)
open Dsig.Piop (UniPoly)
open PanZk.Zkvm.FlowShareCheck

set_option autoImplicit false

abbrev Words := List (BitVec 64)

def batchDigest (venue : Words) (u : CrtVecFlow) : List UInt8 :=
  let words := (List.finRange flowRank).flatMap fun j =>
    (List.finRange 256).flatMap fun i =>
      [BitVec.ofNat 64 (u j i).1, BitVec.ofNat 64 (u j i).2]
  let msg := "ssq/flow-curve/batch-u/v1".toUTF8.data.toList ++ (venue ++ words).flatMap le8
  ((turbo50 msg).take 4).flatMap le8

def index (dg : List UInt8) (i : Fin 256) : Fin 256 :=
  ⟨(i.val + (dg.getD 0 0).toNat) % 256, Nat.mod_lt _ (by decide)⟩

def minus (dg : List UInt8) (i : Fin 256) : Bool :=
  (dg.getD (i.val / 8) 0).toNat.testBit (i.val % 8)

def turn (dg : List UInt8) (x : CrtPoly) : CrtPoly := fun i =>
  let j := index dg i
  if minus dg i then crtSub crtZero x j else x j

def flood (dg : List UInt8) (x : Fin 256 → Int) (i : Fin 256) : Int :=
  if minus dg i then -x (index dg i) else x (index dg i)

theorem flood_bound {e : Fin 256 → Int} {B : Nat} (he : IntNormLe B e) (dg : List UInt8) :
    IntNormLe B (flood dg e) := by
  intro i
  unfold flood
  split <;> simpa only [Int.natAbs_neg] using he (index dg i)

private theorem turn_encoded (dg : List UInt8) (x : Fin 256 → Int) :
    turn dg (encodeIntPoly x) = encodeIntPoly (flood dg x) := by
  funext i
  simp only [turn, flood, encodeIntPoly, crtSub, crtZero]
  split
  · apply Prod.ext <;> simp only [q0, q1] <;> omega
  · rfl

private def scale (n : Nat) (x : CrtPoly) : CrtPoly :=
  fun i => (n * (x i).1 % q0, n * (x i).2 % q1)

private theorem scale_add (n : Nat) (x y : CrtPoly) :
    scale n (crtAdd x y) = crtAdd (scale n x) (scale n y) := by
  funext i
  simp only [scale, crtAdd, Nat.mul_mod_mod, Nat.mul_add, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem scale_succ (n : Nat) (x : CrtPoly) :
    scale (n+1) x = crtAdd (scale n x) x := by
  funext i
  simp only [scale, crtAdd, Nat.succ_mul, Nat.mod_add_mod]

private theorem mask_add (x y u : CrtVecFlow) :
    keyMask (crtVecAdd x y) u = crtAdd (keyMask x u) (keyMask y u) := by
  unfold keyMask crtVecAdd
  rw [crtDot_add_left, crtIntt256_add]

private theorem mask_zero (u : CrtVecFlow) :
    keyMask (fun _ => crtZero) u = crtZero := by
  let z : CrtVecFlow := fun _ => crtZero
  have eq : keyMask z u = crtAdd (keyMask z u) (keyMask z u) := mask_add z z u
  funext i
  have e := congrFun eq i
  change keyMask z u i = (0, 0)
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [crtAdd, q0, q1] at a b
  apply Prod.ext <;> simp only <;> omega

private theorem scale_mask (x u : CrtVecFlow) (n : Nat) :
    scale n (keyMask x u) = keyMask (fun k => scale n (x k)) u := by
  induction n with
  | zero =>
    have z (p : CrtPoly) : scale 0 p = crtZero := by funext i; simp [scale, crtZero]
    simp only [z, mask_zero]
  | succ n ih =>
    simp only [scale_succ, ih]
    exact (mask_add _ x u).symm

private theorem turn_add (dg : List UInt8) (x y : CrtPoly) :
    turn dg (crtAdd x y) = crtAdd (turn dg x) (turn dg y) := by
  funext i
  simp only [turn, crtAdd, crtSub, crtZero]
  split
  · apply Prod.ext <;> simp only [q0, q1] <;> omega
  · rfl

private theorem turn_zero (dg : List UInt8) : turn dg crtZero = crtZero := by
  funext i
  simp [turn, crtZero, crtSub]

private theorem scale_turn (dg : List UInt8) (x : CrtPoly) (n : Nat) :
    scale n (turn dg x) = turn dg (scale n x) := by
  induction n with
  | zero =>
    have z (p : CrtPoly) : scale 0 p = crtZero := by funext i; simp [scale, crtZero]
    rw [z, z, turn_zero]
  | succ n ih => rw [scale_succ, scale_succ, turn_add, ih]

/-- Coefficients other than the constant, for both limbs of each coordinate. -/
abbrev Coins (d : Nat) := Fin 256 → (Fin d → Fin q0) × (Fin d → Fin q1)

def share {d : Nat} (x : CrtPoly) (coins : Coins d) (seat : Nat) : CrtPoly := fun i =>
  (shamirShareMod q0 d (x i).1 (coins i).1 (seat+1),
   shamirShareMod q1 d (x i).2 (coins i).2 (seat+1))

structure Slot where
  degree : Nat
  keyCoins : Fin flowRank → Coins degree
  noise : Fin 256 → Int
  padCoins : Coins degree

def Slot.secret (t : Slot) (s : FlowCoeffs) (seat : Nat) : CrtVecFlow :=
  fun k => share (flowHat s k) (t.keyCoins k) seat

def Slot.pad (t : Slot) : Nat → CrtPoly := share (encodeIntPoly t.noise) t.padCoins

def Slot.reply (t : Slot) (s : FlowCoeffs) (u : CrtVecFlow) (dg : List UInt8) (seat : Nat) :=
  crtAdd (keyMask (t.secret s seat) u) (turn dg (t.pad seat))

structure Seat where
  id : Nat
  weight : Nat

def pairs (ss : List Seat) := ss.map fun r => (r.id + 1, r.weight)

def interpolate (ss : List Seat) (f : Nat → CrtPoly) :=
  crtSumBatch (ss.map fun r => scale r.weight (f r.id))

private theorem at_coord (ss : List Seat) (f : Nat → CrtPoly) (i : Fin 256) :
    interpolate ss f i =
      ((ss.map fun r => r.weight * (f r.id i).1 % q0).sum % q0,
       (ss.map fun r => r.weight * (f r.id i).2 % q1).sum % q1) := by
  induction ss with
  | nil => rfl
  | cons r ss ih =>
    simp only [interpolate, List.map_cons, crtSumBatch, crtAdd, scale, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Nat.add_mod_mod]

private theorem reconstruct {ss : List Seat} {d : Nat} (lo : LagrangeMomentsAtZero q0 d (pairs ss))
    (hi : LagrangeMomentsAtZero q1 d (pairs ss)) {x : CrtPoly} (hx : x.Canonical) (c : Coins d) :
    interpolate ss (share x c) = x := by
  funext i
  have a := lagrange_reconstruct_shamir (by decide : 1 < q0) d (x i).1 (c i).1 _ lo
  have b := lagrange_reconstruct_shamir (by decide : 1 < q1) d (x i).2 (c i).2 _ hi
  rw [Nat.mod_eq_of_lt (hx i).1] at a
  rw [Nat.mod_eq_of_lt (hx i).2] at b
  simp only [pairs, List.map_map, Function.comp_def] at a b
  rw [at_coord]
  exact Prod.ext a b

private theorem interchange (a b c d : CrtPoly) :
    crtAdd (crtAdd a b) (crtAdd c d) = crtAdd (crtAdd a c) (crtAdd b d) := by
  funext i
  simp only [crtAdd, Nat.mod_add_mod, Nat.add_mod_mod]
  simp only [Nat.add_left_comm, Nat.add_comm]

private theorem linear (t : Slot) (s : FlowCoeffs) (u : CrtVecFlow) (dg : List UInt8)
    (ss : List Seat) :
    interpolate ss (t.reply s u dg) =
      crtAdd (keyMask (fun k => interpolate ss (fun seat => t.secret s seat k)) u)
        (turn dg (interpolate ss t.pad)) := by
  induction ss with
  | nil =>
    change crtZero = crtAdd (keyMask (fun _ => crtZero) u) (turn dg crtZero)
    rw [mask_zero, turn_zero]
    rfl
  | cons r ss ih =>
    have step (f : Nat → CrtPoly) :
        interpolate (r :: ss) f = crtAdd (scale r.weight (f r.id)) (interpolate ss f) := rfl
    rw [step, ih]
    unfold Slot.reply
    rw [scale_add, scale_mask, scale_turn, interchange, ← mask_add, ← turn_add]
    rfl

/-- The two interpolations are consequences of the sharing polynomials and
moment checks. The combiner interpolates the replies themselves. -/
theorem honest_opening (t : Slot) (s : FlowCoeffs) (u : CrtVecFlow) (dg : List UInt8)
    {ss : List Seat} (lo : LagrangeMomentsAtZero q0 t.degree (pairs ss))
    (hi : LagrangeMomentsAtZero q1 t.degree (pairs ss)) :
    interpolate ss (t.reply s u dg) =
      crtAdd (keyMask (flowHat s) u) (encodeIntPoly (flood dg t.noise)) := by
  have key : (fun k => interpolate ss (fun seat => t.secret s seat k)) = flowHat s :=
    funext fun k => reconstruct lo hi (crtNtt256_canonical _) (t.keyCoins k)
  have canon : (encodeIntPoly t.noise).Canonical := by
    intro i
    simp only [encodeIntPoly, q0, q1]
    omega
  rw [linear, key, Slot.pad, reconstruct lo hi canon, turn_encoded]


/-! ## Proof traces

As with admission, start after extraction. A trace contains the dealt
polynomials behind the authenticated openings, the public lines, and the
actual challenge vectors and places. The checks below include the linear
identity for those lines against the *computed* reply, independently of the
claimed number. The dealer's degree, commitment authentication and the
translation from the byte verifier (including its draws) are separate
obligations. In particular the verifier alone does not see these polynomials.
-/

open Dsig.Piop (CommRingOps LawfulCommRing LawfulIntegralDomain)
open Dsig.Piop.CommRingOps (zero add mul sub)
open Dsig.Piop.Twist (linComb tuples)
open Dsig.Piop.Twist.Shared (affine_zero_count)

def alphabet (q : Nat) : List (PField q) :=
  (List.finRange q).map fun i => ⟨i.val, i.isLt⟩

theorem alphabet_length (q : Nat) : (alphabet q).length = q := by simp [alphabet]

theorem alphabet_nodup (q : Nat) : (alphabet q).Nodup := by
  rw [alphabet, List.Nodup, List.pairwise_map]
  exact (List.nodup_finRange q).imp fun h e => h (Fin.ext (congrArg PField.val e))

theorem mem_alphabet {q : Nat} (x : PField q) : x ∈ alphabet q :=
  List.mem_map.mpr ⟨⟨x.val, x.isLt⟩, List.mem_finRange _, rfl⟩

section Prime

variable {q : Nat} [PrimeModulus q]

abbrev Limb (q : Nat) := Fin 256 → PField q

def mix (x : Limb q) (weights : List (PField q)) :=
  linComb zero ((List.finRange 256).map x) weights

private theorem mix_sub (x y : Limb q) (weights : List (PField q)) :
    mix (fun i => sub (x i) (y i)) weights = sub (mix x weights) (mix y weights) := by
  have aux (is : List (Fin 256)) (ws : List (PField q)) (a b : PField q) :
      linComb (sub a b) (is.map fun i => sub (x i) (y i)) ws =
        sub (linComb a (is.map x) ws) (linComb b (is.map y) ws) := by
    induction is generalizing ws a b with
    | nil => rfl
    | cons i is ih =>
      cases ws with
      | nil => rfl
      | cons w ws =>
        simp only [List.map_cons, linComb, LawfulCommRing.mul_sub, LawfulCommRing.add_sub_sub_comm]
        exact ih _ _ _
  simpa only [LawfulCommRing.sub_self, mix] using aux (List.finRange 256) weights zero zero

structure Round (q : Nat) where
  weights : List (PField q)
  blind : UniPoly (PField q)
  rows : List (UniPoly (PField q) × UniPoly (PField q))
  shown : UniPoly (PField q)

structure Tape (q : Nat) where
  roots : List (PField q)
  places : List (PField q)
  opened : List (PField q)
  round : Fin 2 → Round q

def Round.poly (r : Round q) := rowsPoly r.blind r.rows

/-- The dealt rows and the line calculation are checked against the ideal
partial decryption. The shown polynomial is checked against the reply on
the wire and at the sampled openings. -/
def Round.check (r : Round q) (roots opened : List (PField q)) (actual ideal : Limb q) :=
  decide (r.weights.length = 256 ∧ r.rows.length = 26 ∧
    r.shown.coeffs.length = 584 ∧ r.poly.coeffs.length ≤ 584 ∧
    total r.blind.eval roots = zero ∧
    total (products r.rows) roots = mix ideal r.weights ∧
    total r.shown.eval roots = mix actual r.weights ∧
    ∀ x ∈ opened, r.shown.eval x = rowsAt r.blind r.rows x)

def Tape.check (p : Tape q) (actual ideal : Limb q) :=
  decide (p.roots.length = 256 ∧ p.roots.Nodup ∧ p.places.length = 2048 ∧
    p.places.Nodup ∧ p.opened.length = 72 ∧ (∀ x ∈ p.opened, x ∈ p.places) ∧
    ∀ j ∈ List.finRange 2, (p.round j).check p.roots p.opened actual ideal = true)

def missedWeights (actual ideal : Limb q) :=
  (tuples (alphabet q) 256).filter fun ws => decide (mix (fun i => sub (actual i) (ideal i)) ws = zero)

def agreeing (p : Tape q) (r : Round q) :=
  p.places.filter fun x => decide (r.shown.eval x = r.poly.eval x)

/-- Either both actual weight vectors hide a nonzero difference, or a
particular false sum passed all 72 queries in a set of at most 583 places.
This is a count of possible draws, with no assumption about their law. -/
def Miss (p : Tape q) (actual ideal : Limb q) : Prop :=
  (∃ i, actual i ≠ ideal i) ∧
  (((∀ j, (p.round j).weights ∈ missedWeights actual ideal) ∧
    (missedWeights actual ideal).length * q ≤ q ^ 256) ∨
   ∃ j, let r := p.round j
        total r.shown.eval p.roots ≠ total r.poly.eval p.roots ∧
        (∀ x ∈ p.opened, x ∈ agreeing p r) ∧ (agreeing p r).length ≤ 583)

theorem checked_limb {p : Tape q} {actual ideal : Limb q}
    (ok : p.check actual ideal = true) : actual = ideal ∨ Miss p actual ideal := by
  classical
  by_cases same : ∀ i, actual i = ideal i
  · exact .inl (funext same)
  obtain ⟨i, ne⟩ := Classical.not_forall.mp same
  refine .inr ⟨⟨i, ne⟩, ?_⟩
  obtain ⟨_, _, _, nd, _, mem, rounds⟩ := of_decide_eq_true ok
  by_cases pass : ∀ j, mix actual (p.round j).weights = mix ideal (p.round j).weights
  · left
    constructor
    · intro j
      have len := (of_decide_eq_true (rounds j (List.mem_finRange j))).1
      refine List.mem_filter.mpr ⟨?_, decide_eq_true ?_⟩
      · exact (Dsig.Piop.Verifier.mem_tuples_iff _ _ _).mpr ⟨len, fun v _ => mem_alphabet v⟩
      · rw [mix_sub, pass, LawfulCommRing.sub_self]
    · have few := affine_zero_count (alphabet q) (alphabet_nodup q)
        ((List.finRange 256).map fun j => sub (actual j) (ideal j)) zero
        ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, fun h => ne (LawfulCommRing.eq_of_sub_eq_zero h)⟩
      simpa only [missedWeights, mix, List.length_map, List.length_finRange, alphabet_length] using! few
  · obtain ⟨j, diff⟩ := Classical.not_forall.mp pass
    obtain ⟨_, _, hs, hr, hb, line, claim, queries⟩ :=
      of_decide_eq_true (rounds j (List.mem_finRange j))
    let r := p.round j
    obtain ⟨ev, right⟩ := the_rows_polynomial_passes r.blind r.rows p.roots hb
    have wrong : total r.shown.eval p.roots ≠ total r.poly.eval p.roots :=
      fun e => diff (claim.symm.trans (e.trans (right.trans line)))
    refine .inr ⟨j, wrong, ?_, a_wrong_sum_is_found 583 r.shown r.poly p.roots p.places nd
      (Nat.le_of_eq hs) hr wrong⟩
    intro x hx
    exact List.mem_filter.mpr ⟨mem x hx, decide_eq_true ((queries x hx).trans (ev x).symm)⟩

end Prime

def low (x : CrtPoly) : Limb q0 := fun i => PField.ofNat (x i).1
def high (x : CrtPoly) : Limb q1 := fun i => PField.ofNat (x i).2

structure Reply where
  value : CrtPoly
  lo : Tape q0
  hi : Tape q1

def Reply.check (r : Reply) (ideal : CrtPoly) :=
  (List.finRange 256).all (fun i => decide ((r.value i).1 < q0 ∧ (r.value i).2 < q1)) &&
    (r.lo.check (low r.value) (low ideal) && r.hi.check (high r.value) (high ideal))

def Reply.miss (r : Reply) (ideal : CrtPoly) : Prop :=
  Miss r.lo (low r.value) (low ideal) ∨ Miss r.hi (high r.value) (high ideal)

private theorem checked_reply {r : Reply} {x y : CrtPoly} (ok : r.check (crtAdd x y) = true) :
    r.value = crtAdd x y ∨ r.miss (crtAdd x y) := by
  obtain ⟨canon, both⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp both
  rcases checked_limb a with lo | bad
  · rcases checked_limb b with hi | bad
    · left
      funext i
      obtain ⟨ca, cb⟩ := of_decide_eq_true (List.all_eq_true.mp canon i (List.mem_finRange i))
      apply Prod.ext
      · simpa only [low, PField.ofNat_val, crtAdd, Nat.mod_mod, Nat.mod_eq_of_lt ca]
          using congrArg PField.val (congrFun lo i)
      · simpa only [high, PField.ofNat_val, crtAdd, Nat.mod_mod, Nat.mod_eq_of_lt cb]
          using congrArg PField.val (congrFun hi i)
    · exact .inr (.inr bad)
  · exact .inr (.inl bad)

/-- No honesty premise about the received shares. The conclusion uses
exactly the checked replies in the interpolation, or names a failing seat. -/
theorem opening (t : Slot) (s : FlowCoeffs) (u : CrtVecFlow) (dg : List UInt8)
    {ss : List Seat} (lo : LagrangeMomentsAtZero q0 t.degree (pairs ss))
    (hi : LagrangeMomentsAtZero q1 t.degree (pairs ss)) (rs : Nat → Reply)
    (ok : ∀ r ∈ ss, (rs r.id).check (t.reply s u dg r.id) = true) :
    interpolate ss (fun i => (rs i).value) =
      crtAdd (keyMask (flowHat s) u) (encodeIntPoly (flood dg t.noise)) ∨
    ∃ r ∈ ss, (rs r.id).miss (t.reply s u dg r.id) := by
  classical
  by_cases h : ∀ r ∈ ss, (rs r.id).value = t.reply s u dg r.id
  · left
    rw [← honest_opening t s u dg lo hi]
    unfold interpolate
    exact congrArg crtSumBatch (List.map_congr_left fun r mem => congrArg (scale r.weight) (h r mem))
  · obtain ⟨r, bad⟩ := Classical.not_forall.mp h
    have mem : r ∈ ss := Classical.byContradiction fun hn => bad fun m => absurd m hn
    exact .inr ⟨r, mem, (checked_reply (ok r mem)).resolve_left fun e => bad fun _ => e⟩

#assert_std_axioms honest_opening flood_bound checked_limb opening

end PanZk.Zkvm.ShieldedFlowShares

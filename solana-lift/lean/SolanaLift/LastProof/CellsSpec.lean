-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.GenLogic
import SolanaLift.LastProof.Whole
import Dsig.LastProof.Hashed
import Dsig.Piop.TwistClosedForms
import Dsig.Tactics.FieldAlg

/-!
# `SolanaLift.LastProof.CellsSpec` — the first section of the check: the transcript to `β`, and the cells' check

`startG` then `cellsG` (`SolanaLift.LastProof.Verifier`) make the steps `startL` and `cellsL` (`startG_makes`, `cellsG_makes`). Over the
values (`cells_vals`), from any values that are `ok`: every step finds known what it reads, and what the check found (`same v claim`) is
`AcceptsH`'s field `cells`, of the round polynomials the proof sends (`sentCells`), the challenges `τ` (`coinsTau`) and the rounds'
challenges (`coinsZ`), at the value `t` (`tCells`):

  `scRun (sentCells p I) (fun _ => 6) [] zero (coinsZ p name I) = some (mul (mle (eqTab (coinsTau p name I)) (coinsZ p name I)) (z5 (tCells p I)))`.

Its pieces are general and serve the later sections: `scRun_sent` (a sum-check whose round polynomials are those of `roundVal_eval`
accepts and ends on the last claim), `rounds_val` (what `roundsG` does over the values, for any degree), `eqOf_val` and `eqAcc_eqPoints`
(`eqOf` is `mle (eqTab a) b`), `draws_val`. `cells_section` is the whole: from the build `verifier` starts with and `initV`.

**Where things are afterwards** (`N = heap + 128`): `1` at `N`, `0` at `N + 24`, `ζ` at `N + 48`, `β` at `N + 72`, the claim at `N + 96`,
`τ` from `N + 120`, the rounds' challenges from `N + 120 + 24 n`; the table's value at `ζ` and the cells' values are known where the
proof has them; the transcript is `digCells`, the pool `proofAt + p.bytes`.
-/

namespace SolanaLift.LastProof
open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## A sum-check whose rounds the program checks -/

/-- The polynomial of a round that sends `c0, c2, …, cd`, from the claim `c`: `c1` is what makes `P(0) + P(1)` the claim. -/
def roundPoly (c : Ext) (cs : Nat → Ext) (d : Nat) : UniPoly Ext :=
  ⟨cs 0 :: (List.range (d - 1)).foldl (fun acc i => CommRingOps.sub acc (cs (i + 1)))
    (CommRingOps.sub (CommRingOps.sub c (cs 0)) (cs 0)) :: (List.range (d - 1)).map fun i => cs (i + 1)⟩

/-- The claim after the challenges `rs`, from the claim `c` before round `i`; round `i` sends `cs i`. -/
def claimFrom (cs : Nat → Nat → Ext) (d : Nat) : Nat → Ext → List Ext → Ext
  | _, c, [] => c
  | i, c, r :: rs => claimFrom cs d (i + 1) (roundVal c (cs i) r d) rs

theorem claimFrom_snoc (cs : Nat → Nat → Ext) (d : Nat) :
    ∀ (l : List Ext) (i : Nat) (c r : Ext), claimFrom cs d i c (l ++ [r]) = roundVal (claimFrom cs d i c l) (cs (i + l.length)) r d
  | [], _, _, _ => rfl
  | x :: l, i, c, r => by
    show claimFrom cs d (i + 1) (roundVal c (cs i) x d) (l ++ [r]) = _
    rw [claimFrom_snoc cs d l (i + 1)]
    have e : i + 1 + l.length = i + (x :: l).length := by simp only [List.length_cons]; omega
    rw [e]
    rfl

/-- **What the prover sends** in a sum-check of degree `d` from the claim `c0`: after the challenges `pref`, the polynomial of round
`pref.length` from the claim they reached. -/
def sentPoly (cs : Nat → Nat → Ext) (d : Nat) (c0 : Ext) (pref : List Ext) : UniPoly Ext :=
  roundPoly (claimFrom cs d 0 c0 pref) (cs pref.length) d

/-- The sum-check of what the program reads accepts, and ends on the claim the program ends on. -/
theorem scRun_sent (cs : Nat → Nat → Ext) (d : Nat) (c0 : Ext) (hd : 2 ≤ d) :
    ∀ (rs pref : List Ext), scRun (sentPoly cs d c0) (fun _ => d) pref (claimFrom cs d 0 c0 pref) rs =
      some (claimFrom cs d 0 c0 (pref ++ rs))
  | [], pref => by simp [scRun]
  | r :: rs, pref => by
    obtain ⟨e1, e2, e3⟩ := roundVal_eval (claimFrom cs d 0 c0 pref) (cs pref.length) r d hd
    have hc : (sentPoly cs d c0 pref).coeffs.length ≤ d + 1 ∧
        CommRingOps.add ((sentPoly cs d c0 pref).eval CommRingOps.zero) ((sentPoly cs d c0 pref).eval CommRingOps.one) = claimFrom cs d 0 c0 pref :=
      ⟨Nat.le_of_eq e3, e2⟩
    have e : (sentPoly cs d c0 pref).eval r = claimFrom cs d 0 c0 (pref ++ [r]) := by
      rw [claimFrom_snoc, Nat.zero_add]
      exact e1.symm
    simp only [scRun]
    rw [if_pos hc, e, scRun_sent cs d c0 hd rs (pref ++ [r])]
    simp

/-- The claims round by round, the challenges `zs`. -/
def claimsN (cs : Nat → Nat → Ext) (zs : Nat → Ext) (d : Nat) (c0 : Ext) : Nat → Ext
  | 0 => c0
  | i + 1 => roundVal (claimsN cs zs d c0 i) (cs i) (zs i) d

theorem claimsN_eq (cs : Nat → Nat → Ext) (zs : Nat → Ext) (d : Nat) (c0 : Ext) :
    ∀ R, claimsN cs zs d c0 R = claimFrom cs d 0 c0 ((List.range R).map zs)
  | 0 => rfl
  | R + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, claimFrom_snoc, ← claimsN_eq cs zs d c0 R]
    simp only [List.length_map, List.length_range, Nat.zero_add]
    rfl

theorem foldl_congr_mem {α β : Type} (f g : α → β → α) :
    ∀ (l : List β) (a : α), (∀ b ∈ l, ∀ x, f x b = g x b) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, h => by
    simp only [List.foldl_cons]
    rw [h b (List.mem_cons_self ..) a]
    exact foldl_congr_mem f g l _ fun c hc x => h c (List.mem_cons_of_mem _ hc) x

/-- A round reads `d` elements. -/
theorem roundVal_congr {c z : Ext} {cs cs' : Nat → Ext} {d : Nat} (hd : 2 ≤ d) (h : ∀ j, j < d → cs j = cs' j) :
    roundVal c cs z d = roundVal c cs' z d := by
  have e1 : (List.range (d - 1)).foldl (fun acc i => CommRingOps.sub acc (cs (i + 1)))
        (CommRingOps.sub (CommRingOps.sub c (cs 0)) (cs 0)) =
      (List.range (d - 1)).foldl (fun acc i => CommRingOps.sub acc (cs' (i + 1)))
        (CommRingOps.sub (CommRingOps.sub c (cs' 0)) (cs' 0)) := by
    rw [h 0 (by omega)]
    exact foldl_congr_mem _ _ _ _ fun i hi x => by rw [h (i + 1) (by simp at hi; omega)]
  have e2 : (List.range (d - 2)).reverse.foldl (fun acc i => CommRingOps.mul (CommRingOps.add acc (cs (i + 1))) z)
        (CommRingOps.mul (cs (d - 1)) z) =
      (List.range (d - 2)).reverse.foldl (fun acc i => CommRingOps.mul (CommRingOps.add acc (cs' (i + 1))) z)
        (CommRingOps.mul (cs' (d - 1)) z) := by
    rw [h (d - 1) (by omega)]
    exact foldl_congr_mem _ _ _ _ fun i hi x => by
      rw [h (i + 1) (by simp only [List.mem_reverse, List.mem_range] at hi; omega)]
  simp only [roundVal]
  rw [e1, e2, h 0 (by omega)]

/-! ## `eqOf`'s product is the `eq` table's multilinear extension -/

/-- What `eqOf` leaves after `c` coordinates, from `o` (the element `1`). -/
def eqAcc (o : Ext) (av bv : Nat → Ext) : Nat → Ext
  | 0 => o
  | i + 1 => CommRingOps.mul (eqAcc o av bv i) (CommRingOps.add (CommRingOps.add (CommRingOps.mul (av i) (bv i)) (CommRingOps.mul (av i) (bv i))) (CommRingOps.sub (CommRingOps.sub o (av i)) (bv i)))

theorem eqPoints_snoc : ∀ (as bs : List Ext) (a b : Ext), as.length = bs.length →
    eqPoints (as ++ [a]) (bs ++ [b]) = CommRingOps.mul (eqPoints as bs) (eqBit a b)
  | [], [], a, b, _ => by
    show CommRingOps.mul (eqBit a b) CommRingOps.one = CommRingOps.mul CommRingOps.one (eqBit a b)
    rw [mul_one, one_mul]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: as, y :: bs, a, b, h => by
    show CommRingOps.mul (eqBit x y) (eqPoints (as ++ [a]) (bs ++ [b])) = CommRingOps.mul (CommRingOps.mul (eqBit x y) (eqPoints as bs)) (eqBit a b)
    rw [eqPoints_snoc as bs a b (by simpa using h), mul_assoc]

theorem eqBit_eq (a b : Ext) : eqBit a b = CommRingOps.add (CommRingOps.add (CommRingOps.mul a b) (CommRingOps.mul a b)) (CommRingOps.sub (CommRingOps.sub CommRingOps.one a) b) := by
  unfold eqBit
  field_alg

theorem eqAcc_eqPoints (av bv : Nat → Ext) :
    ∀ c, eqAcc CommRingOps.one av bv c = eqPoints ((List.range c).map av) ((List.range c).map bv)
  | 0 => rfl
  | c + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      eqPoints_snoc _ _ _ _ (by simp), ← eqAcc_eqPoints av bv c, eqBit_eq]
    rfl

theorem natToRing_one : (natToRing 1 : Ext) = CommRingOps.one := add_zero _

/-! ## The steps over the values -/

/-- `σ'` is `σ` with the element `v` at `d`, after a need `P`. -/
structure PutLike (σ σ' : VSt) (P : Prop) (d : Nat) (v : Ext) : Prop where
  at_ : σ'.elts d = some v
  far : ∀ x, x + 24 ≤ d ∨ d + 24 ≤ x → σ'.elts x = σ.elts x
  ok : σ'.ok ↔ σ.ok ∧ P
  facts : σ'.facts = σ.facts
  dig : σ'.dig = σ.dig
  pool : σ'.pool = σ.pool

theorem putLike (σ : VSt) (P : Prop) (d : Nat) (v : Ext) : PutLike σ ((σ.need P).put d v) P d v :=
  ⟨VSt.put_self _ _ _, fun _ h => VSt.put_far _ _ h, Iff.rfl, rfl, rfl, rfl⟩

section StepVals
variable (E : Env) (I : Bytes)

theorem op_put (o : FOp) (d a b : Nat) (σ : VSt) : PutLike σ (Step.val1 E I (.op o d a b) σ)
    (Room d 24 ∧ σ.has a ∧ σ.has b ∧ (o = .mulAdd → σ.has d) ∧ (a = d ∨ SepN a d) ∧ ((o = .add ∨ o = .sub) ∧ b = d ∨ SepN b d))
    d (o.val (σ.val d) (σ.val a) (σ.val b)) := putLike _ _ _ _

theorem number_put (d v : Nat) (σ : VSt) :
    PutLike σ (Step.val1 E I (.number d v) σ) (Room d 24 ∧ v < prime) d (natToRing v) := putLike _ _ _ _

theorem copy_put (d a : Nat) (σ : VSt) :
    PutLike σ (Step.val1 E I (.copy d a) σ) (Room d 24 ∧ σ.has a ∧ (a = d ∨ SepN a d)) d (σ.val a) := putLike _ _ _ _

theorem challenge_put (d : Nat) (σ : VSt) :
    PutLike σ (Step.val1 E I (.challenge d) σ) (Room d 24) d (coinOf σ.dig) := putLike _ _ _ _

theorem round_put (f deg claim cs z : Nat) (σ : VSt) : PutLike σ (Step.val1 E I (.round f deg claim cs z) σ)
    (2 ≤ deg ∧ 24 * deg < 2 ^ 31 ∧ Room claim 24 ∧ σ.has claim ∧ σ.has z ∧ z ≠ claim ∧ SepN z claim ∧
      ∀ j, j < deg → σ.has (cs + 24 * j) ∧ SepN (cs + 24 * j) claim ∧ (cs + 24 * j = z ∨ SepN (cs + 24 * j) z))
    claim (roundVal (σ.val claim) (fun j => σ.val (cs + 24 * j)) (σ.val z) deg) := putLike _ _ _ _

end StepVals

/-! ## The transcript's draws -/

def drawsL (tau n : Nat) : List Step := (List.range n).flatMap fun j => [.next, .challenge (tau + 24 * j)]

theorem shaN_succ' : ∀ (n : Nat) (d : List UInt8), shaN (n + 1) d = sha (shaN n d)
  | 0, _ => rfl
  | n + 1, d => shaN_succ' n (sha d)

theorem draws_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (tau : Nat) :
    ∀ (n : Nat) (σ σ' : VSt), runS sv (drawsL tau n) σ = σ' → Room tau (24 * n) →
      σ'.dig = shaN n σ.dig ∧ σ'.pool = σ.pool ∧ σ'.facts = σ.facts ∧ (σ.ok → σ'.ok) ∧
      (∀ j, j < n → σ'.elts (tau + 24 * j) = some (coinOf (shaN (j + 1) σ.dig))) ∧
      (∀ x, x + 24 ≤ tau ∨ tau + 24 * n ≤ x → σ'.elts x = σ.elts x)
  | 0, σ, σ', hσ, _ => by
    subst hσ
    exact ⟨rfl, rfl, rfl, id, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | n + 1, σ, σ', hσ, hR => by
    obtain ⟨d1, p1, f1, o1, e1, x1⟩ := draws_val hsv tau n σ _ rfl (by unfold Room at *; omega)
    have hL : drawsL tau (n + 1) = drawsL tau n ++ [.next, .challenge (tau + 24 * n)] := by
      simp [drawsL, List.range_succ, List.flatMap_append]
    rw [hL, runS_append] at hσ
    repeat rw [runS_flat hsv _ _ _ rfl] at hσ
    simp only [runS_nil] at hσ
    generalize runS sv (drawsL tau n) σ = σn at hσ d1 p1 f1 o1 e1 x1
    generalize ha : Step.val1 E I .next σn = σa at hσ
    have ea : σa.elts = σn.elts := by rw [← ha]; rfl
    have da : σa.dig = sha σn.dig := by rw [← ha]; rfl
    have oa : σa.ok = σn.ok := by rw [← ha]; rfl
    have fa : σa.facts = σn.facts := by rw [← ha]; rfl
    have pa : σa.pool = σn.pool := by rw [← ha]; rfl
    obtain ⟨eb, xb, ob, fb, db, pb⟩ := challenge_put E I (tau + 24 * n) σa
    rw [hσ] at eb xb ob fb db pb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [db, da, d1, shaN_succ']
    · rw [pb, pa, p1]
    · rw [fb, fa, f1]
    · intro h
      exact ob.mpr ⟨by rw [oa]; exact o1 h, by unfold Room at *; omega⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [xb _ (by omega), ea]
        exact e1 j hj
      · rw [eb, da, d1, shaN_succ']
    · intro x hx
      rw [xb _ (by omega), ea]
      exact x1 x (by omega)

/-! ## The rounds of a sum-check, over the values -/

/-- The transcript after `i` rounds that each take in `24 d` bytes from `A` on. -/
def rDig (I : Bytes) (A d : Nat) (dig : List UInt8) : Nat → List UInt8
  | 0 => dig
  | i + 1 => sha (rDig I A d dig i ++ SolanaLift.Asm.bytesAt I (adr (A + 24 * d * i)) (24 * d))

/-- **`roundsG` over the values**: each round takes in its polynomial and draws its challenge, and the claim at `C` becomes the round's value
there; the polynomials `cs` are known where the proof has them, the challenges go to `Z`, the claim stays at `C`. -/
theorem rounds_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (f A d C Z : Nat)
    (cs : Nat → Nat → Ext) (hd : 2 ≤ d) (hd' : 24 * d < 2 ^ 31) (hA : input ≤ A) (hC : Room C 24) :
    ∀ (R : Nat) (σ σ' : VSt) (c0 : Ext), runS sv (roundsL f A R d C Z) σ = σ' → A + 24 * d * R ≤ 2 ^ 64 → Room Z (24 * R) →
      (C + 24 ≤ Z ∨ Z + 24 * R ≤ C) → (∀ i, i < R → ∀ j, j < d → σ.elts (A + 24 * d * i + 24 * j) = some (cs i j)) →
      σ.elts C = some c0 →
      σ'.dig = rDig I A d σ.dig R ∧ σ'.pool = σ.pool ∧ σ'.facts = σ.facts ∧ (σ.ok → σ'.ok) ∧
      (∀ i, i < R → σ'.elts (Z + 24 * i) = some (coinOf (rDig I A d σ.dig (i + 1)))) ∧
      σ'.elts C = some (claimsN cs (fun i => coinOf (rDig I A d σ.dig (i + 1))) d c0 R) ∧
      (∀ x, (x + 24 ≤ C ∨ C + 24 ≤ x) → (x + 24 ≤ Z ∨ Z + 24 * R ≤ x) → σ'.elts x = σ.elts x)
  | 0, σ, σ', c0, hσ, _, _, _, _, hc => by
    subst hσ
    exact ⟨rfl, rfl, rfl, id, fun i hi => absurd hi (Nat.not_lt_zero _), hc, fun _ _ _ => rfl⟩
  | R + 1, σ, σ', c0, hσ, hA', hZ, hCZ, hcs, hc => by
    have hA'' : A + 24 * d * R + 24 * d ≤ 2 ^ 64 := by rw [Nat.mul_succ] at hA'; omega
    obtain ⟨d1, p1, f1, o1, z1, c1, x1⟩ := rounds_val hsv f A d C Z cs hd hd' hA hC R σ _ c0 rfl (by omega)
      (by unfold Room at *; omega) (by omega) (fun i hi j hj => hcs i (by omega) j hj) hc
    have hL : roundsL f A (R + 1) d C Z = roundsL f A R d C Z ++
        [.take (A + 24 * d * R) (24 * d), .challenge (Z + 24 * R), .round f d C (A + 24 * d * R) (Z + 24 * R)] := by
      simp [roundsL, List.range_succ, List.flatMap_append]
    rw [hL, runS_append] at hσ
    repeat rw [runS_flat hsv _ _ _ rfl] at hσ
    simp only [runS_nil] at hσ
    generalize runS sv (roundsL f A R d C Z) σ = σn at hσ d1 p1 f1 o1 z1 c1 x1
    generalize ha : Step.val1 E I (.take (A + 24 * d * R) (24 * d)) σn = σa at hσ
    have ea : σa.elts = σn.elts := by rw [← ha]; rfl
    have da : σa.dig = sha (σn.dig ++ SolanaLift.Asm.bytesAt I (adr (A + 24 * d * R)) (24 * d)) := by rw [← ha]; rfl
    have oa : σa.ok ↔ σn.ok ∧ (input ≤ A + 24 * d * R ∧ A + 24 * d * R + 24 * d ≤ 2 ^ 64 ∧ 24 * d < 2 ^ 32) := by
      rw [← ha]; exact Iff.rfl
    have fa : σa.facts = σn.facts := by rw [← ha]; rfl
    have pa : σa.pool = σn.pool := by rw [← ha]; rfl
    obtain ⟨eb, xb, ob, fb, db, pb⟩ := challenge_put E I (Z + 24 * R) σa
    generalize Step.val1 E I (.challenge (Z + 24 * R)) σa = σb at hσ eb xb ob fb db pb
    obtain ⟨ec, xc, oc, fc, dc, pc⟩ := round_put E I f d C (A + 24 * d * R) (Z + 24 * R) σb
    rw [hσ] at ec xc oc fc dc pc
    have hzb : σb.elts (Z + 24 * R) = some (coinOf (rDig I A d σ.dig (R + 1))) := by rw [eb, da, d1]; rfl
    have hCb : σb.elts C = some (claimsN cs (fun i => coinOf (rDig I A d σ.dig (i + 1))) d c0 R) := by
      rw [xb C (by omega), ea]; exact c1
    have hkb : ∀ j, j < d → σb.elts (A + 24 * d * R + 24 * j) = some (cs R j) := fun j hj => by
      rw [xb _ (by unfold Room at *; omega), ea, x1 _ (by unfold Room at *; omega) (by unfold Room at *; omega)]
      exact hcs R (by omega) j hj
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dc, db, da, d1]; rfl
    · rw [pc, pb, pa, p1]
    · rw [fc, fb, fa, f1]
    · intro h
      refine oc.mpr ⟨ob.mpr ⟨oa.mpr ⟨o1 h, by omega, hA'', by omega⟩, by unfold Room at *; omega⟩, hd, hd', hC, VSt.has_of _ hCb,
        VSt.has_of _ hzb, by omega, by unfold SepN; omega, fun j hj => ⟨VSt.has_of _ (hkb j hj), ?_, Or.inr ?_⟩⟩
      · unfold SepN; unfold Room at *; omega
      · unfold SepN; unfold Room at *; omega
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [xc _ (by omega), xb _ (by omega), ea]; exact z1 i hi
      · rw [xc _ (by omega)]; exact hzb
    · rw [ec, VSt.val_of _ hCb, VSt.val_of _ hzb]
      exact congrArg some (roundVal_congr hd fun j hj => VSt.val_of _ (hkb j hj))
    · intro x h1 h2
      rw [xc _ h1, xb _ (by omega), ea]
      exact x1 x h1 (by omega)

/-! ## `eqOf` over the values -/

set_option maxHeartbeats 1600000 in
/-- **`eqOf` over the values**: the product of the `c` factors `eq(a_i, b_i)` at `D`, with only `D .. D + 72` written. -/
theorem eqOf_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (O a b D : Nat) (o : Ext)
    (av bv : Nat → Ext) (hD : Room D 72) (hO : O + 24 ≤ D ∨ D + 72 ≤ O) :
    ∀ (c : Nat) (σ σ' : VSt), runS sv (eqOfL O a b c D) σ = σ' → σ.elts O = some o →
      (∀ i, i < c → σ.elts (a + 24 * i) = some (av i) ∧ σ.elts (b + 24 * i) = some (bv i) ∧
        (a + 24 * i + 24 ≤ D ∨ D + 72 ≤ a + 24 * i) ∧ (b + 24 * i + 24 ≤ D ∨ D + 72 ≤ b + 24 * i)) →
      σ'.elts D = some (eqAcc o av bv c) ∧ (∀ x, x + 24 ≤ D ∨ D + 72 ≤ x → σ'.elts x = σ.elts x) ∧
      (σ.ok → σ'.ok) ∧ σ'.facts = σ.facts ∧ σ'.dig = σ.dig ∧ σ'.pool = σ.pool
  | 0, σ, σ', hσ, ho, _ => by
    simp only [eqOfL, List.range_zero, List.flatMap_nil] at hσ
    repeat rw [runS_flat hsv _ _ _ rfl] at hσ
    simp only [runS_nil] at hσ
    obtain ⟨e, x, ok, fa, dg, pl⟩ := copy_put E I D O σ
    rw [hσ] at e x ok fa dg pl
    refine ⟨by rw [e, VSt.val_of _ ho]; rfl, fun y hy => x y (by omega), fun h => ok.mpr ⟨h, by unfold Room at *; omega,
      VSt.has_of _ ho, Or.inr (by unfold SepN; unfold Room at *; omega)⟩, fa, dg, pl⟩
  | c + 1, σ, σ', hσ, ho, hab => by
    obtain ⟨e0, x0, o0, f0, d0, p0⟩ := eqOf_val hsv O a b D o av bv hD hO c σ _ rfl ho (fun i hi => hab i (by omega))
    obtain ⟨ha, hb, sa, sb⟩ := hab c (by omega)
    -- the arithmetic, while the context is small
    have r0 : Room D 24 := by unfold Room at *; omega
    have r1 : Room (D + 24) 24 := by unfold Room at *; omega
    have r2 : Room (D + 48) 24 := by unfold Room at *; omega
    have fO24 : O + 24 ≤ D + 24 ∨ D + 24 + 24 ≤ O := by omega
    have fO48 : O + 24 ≤ D + 48 ∨ D + 48 + 24 ≤ O := by omega
    have fa24 : a + 24 * c + 24 ≤ D + 24 ∨ D + 24 + 24 ≤ a + 24 * c := by omega
    have fa48 : a + 24 * c + 24 ≤ D + 48 ∨ D + 48 + 24 ≤ a + 24 * c := by omega
    have fb24 : b + 24 * c + 24 ≤ D + 24 ∨ D + 24 + 24 ≤ b + 24 * c := by omega
    have fb48 : b + 24 * c + 24 ≤ D + 48 ∨ D + 48 + 24 ≤ b + 24 * c := by omega
    have ft48 : D + 24 + 24 ≤ D + 48 ∨ D + 48 + 24 ≤ D + 24 := by omega
    have fw24 : D + 48 + 24 ≤ D + 24 ∨ D + 24 + 24 ≤ D + 48 := by omega
    have fd24 : D + 24 ≤ D + 24 ∨ D + 24 + 24 ≤ D := by omega
    have fd48 : D + 24 ≤ D + 48 ∨ D + 48 + 24 ≤ D := by omega
    have ftd : D + 24 + 24 ≤ D ∨ D + 24 ≤ D + 24 := by omega
    have fy : ∀ y, y + 24 ≤ D ∨ D + 72 ≤ y → (y + 24 ≤ D ∨ D + 24 ≤ y) ∧ (y + 24 ≤ D + 24 ∨ D + 24 + 24 ≤ y) ∧
        (y + 24 ≤ D + 48 ∨ D + 48 + 24 ≤ y) := fun y hy => by omega
    have hL : eqOfL O a b (c + 1) D = eqOfL O a b c D ++
        [.op .mul (D + 24) (a + 24 * c) (b + 24 * c), .op .add (D + 24) (D + 24) (D + 24), .op .sub (D + 48) O (a + 24 * c),
          .op .sub (D + 48) (D + 48) (b + 24 * c), .op .add (D + 24) (D + 24) (D + 48), .op .mul D D (D + 24)] := by
      simp only [eqOfL, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.cons_append]
    rw [hL, runS_append] at hσ
    repeat rw [runS_flat hsv _ _ _ rfl] at hσ
    simp only [runS_nil] at hσ
    generalize runS sv (eqOfL O a b c D) σ = σ0 at hσ e0 x0 o0 f0 d0 p0
    have a0 : σ0.elts (a + 24 * c) = some (av c) := by rw [x0 _ sa]; exact ha
    have b0 : σ0.elts (b + 24 * c) = some (bv c) := by rw [x0 _ sb]; exact hb
    have oo : σ0.elts O = some o := by rw [x0 _ hO]; exact ho
    -- t := a b
    obtain ⟨e1, x1, o1, f1, d1, p1⟩ := op_put E I .mul (D + 24) (a + 24 * c) (b + 24 * c) σ0
    generalize Step.val1 E I (.op .mul (D + 24) (a + 24 * c) (b + 24 * c)) σ0 = σ1 at hσ e1 x1 o1 f1 d1 p1
    simp only [FOp.val, VSt.val_of _ a0, VSt.val_of _ b0] at e1
    -- t := t + t
    obtain ⟨e2, x2, o2, f2, d2, p2⟩ := op_put E I .add (D + 24) (D + 24) (D + 24) σ1
    generalize Step.val1 E I (.op .add (D + 24) (D + 24) (D + 24)) σ1 = σ2 at hσ e2 x2 o2 f2 d2 p2
    simp only [FOp.val, VSt.val_of _ e1] at e2
    -- u := 1 - a
    have oo2 : σ2.elts O = some o := by rw [x2 _ fO24, x1 _ fO24]; exact oo
    have a2 : σ2.elts (a + 24 * c) = some (av c) := by rw [x2 _ fa24, x1 _ fa24]; exact a0
    obtain ⟨e3, x3, o3, f3, d3, p3⟩ := op_put E I .sub (D + 48) O (a + 24 * c) σ2
    generalize Step.val1 E I (.op .sub (D + 48) O (a + 24 * c)) σ2 = σ3 at hσ e3 x3 o3 f3 d3 p3
    simp only [FOp.val, VSt.val_of _ oo2, VSt.val_of _ a2] at e3
    -- u := u - b
    have b3 : σ3.elts (b + 24 * c) = some (bv c) := by rw [x3 _ fb48, x2 _ fb24, x1 _ fb24]; exact b0
    obtain ⟨e4, x4, o4, f4, d4, p4⟩ := op_put E I .sub (D + 48) (D + 48) (b + 24 * c) σ3
    generalize Step.val1 E I (.op .sub (D + 48) (D + 48) (b + 24 * c)) σ3 = σ4 at hσ e4 x4 o4 f4 d4 p4
    simp only [FOp.val, VSt.val_of _ e3, VSt.val_of _ b3] at e4
    -- t := t + u
    have t4 : σ4.elts (D + 24) = some (CommRingOps.add (CommRingOps.mul (av c) (bv c)) (CommRingOps.mul (av c) (bv c))) := by
      rw [x4 _ ft48, x3 _ ft48]; exact e2
    obtain ⟨e5, x5, o5, f5, d5, p5⟩ := op_put E I .add (D + 24) (D + 24) (D + 48) σ4
    generalize Step.val1 E I (.op .add (D + 24) (D + 24) (D + 48)) σ4 = σ5 at hσ e5 x5 o5 f5 d5 p5
    simp only [FOp.val, VSt.val_of _ t4, VSt.val_of _ e4] at e5
    -- d := d t
    have dd5 : σ5.elts D = some (eqAcc o av bv c) := by
      rw [x5 _ fd24, x4 _ fd48, x3 _ fd48, x2 _ fd24, x1 _ fd24]; exact e0
    obtain ⟨e6, x6, o6, f6, d6, p6⟩ := op_put E I .mul D D (D + 24) σ5
    rw [hσ] at e6 x6 o6 f6 d6 p6
    simp only [FOp.val, VSt.val_of _ dd5, VSt.val_of _ e5] at e6
    refine ⟨e6, fun y hy => ?_, fun h => ?_, ?_, ?_, ?_⟩
    · obtain ⟨g0, g24, g48⟩ := fy y hy
      rw [x6 _ g0, x5 _ g24, x4 _ g48, x3 _ g48, x2 _ g24, x1 _ g24]
      exact x0 y hy
    · have s1 := o1.mpr ⟨o0 h, r1, VSt.has_of _ a0, VSt.has_of _ b0, (by intro e; cases e), Or.inr fa24, Or.inr fb24⟩
      have s2 := o2.mpr ⟨s1, r1, VSt.has_of _ e1, VSt.has_of _ e1, (by intro e; cases e), Or.inl rfl, Or.inl ⟨Or.inl rfl, rfl⟩⟩
      have s3 := o3.mpr ⟨s2, r2, VSt.has_of _ oo2, VSt.has_of _ a2, (by intro e; cases e), Or.inr fO48, Or.inr fa48⟩
      have s4 := o4.mpr ⟨s3, r2, VSt.has_of _ e3, VSt.has_of _ b3, (by intro e; cases e), Or.inl rfl, Or.inr fb48⟩
      have s5 := o5.mpr ⟨s4, r1, VSt.has_of _ t4, VSt.has_of _ e4, (by intro e; cases e), Or.inl rfl, Or.inr fw24⟩
      exact o6.mpr ⟨s5, r0, VSt.has_of _ dd5, VSt.has_of _ e5, (by intro e; cases e), Or.inl rfl, Or.inr ftd⟩
    · rw [f6, f5, f4, f3, f2, f1, f0]
    · rw [d6, d5, d4, d3, d2, d1, d0]
    · rw [p6, p5, p4, p3, p2, p1, p0]

/-! ## `t (t - 1) (t - 2) (t - 3) (t - 4)` -/

/-- The steps of `for j in [1:k+1] do subTo u t1 (← constant j); mulTo v v u`, the constants from `c0` on. -/
def z5L (u v t1 c0 k : Nat) : List Step :=
  (List.range k).flatMap fun j => [.number (c0 + 24 * j) (1 + j), .op .sub u t1 (c0 + 24 * j), .op .mul v v u]

/-- `v0 (t - 1) (t - 2) … (t - k)`. -/
def prodT (v0 t : Ext) : Nat → Ext
  | 0 => v0
  | j + 1 => CommRingOps.mul (prodT v0 t j) (CommRingOps.sub t (natToRing (1 + j)))

set_option maxHeartbeats 1600000 in
theorem z5_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (u v t1 c0 : Nat) (t v0 : Ext)
    (hv : Room v 24) (hu : Room u 24) (huv : v + 24 ≤ u) (huc : u + 24 ≤ c0) (ht1 : input ≤ t1) :
    ∀ (k : Nat) (σ σ' : VSt), runS sv (z5L u v t1 c0 k) σ = σ' → k ≤ 4 → Room c0 (24 * k) → σ.elts t1 = some t →
      σ.elts v = some v0 →
      σ'.elts v = some (prodT v0 t k) ∧ (∀ x, x + 24 ≤ v ∨ c0 + 24 * k ≤ x → σ'.elts x = σ.elts x) ∧
      (σ.ok → σ'.ok) ∧ σ'.facts = σ.facts ∧ σ'.dig = σ.dig ∧ σ'.pool = σ.pool
  | 0, σ, σ', hσ, _, _, _, hv0 => by
    subst hσ
    exact ⟨hv0, fun _ _ => rfl, id, rfl, rfl, rfl⟩
  | k + 1, σ, σ', hσ, hk, hc, ht, hv0 => by
    obtain ⟨e0, x0, o0, f0, d0, p0⟩ := z5_val hsv u v t1 c0 t v0 hv hu huv huc ht1 k σ _ rfl (by omega)
      (by unfold Room at *; omega) ht hv0
    have hL : z5L u v t1 c0 (k + 1) = z5L u v t1 c0 k ++
        [.number (c0 + 24 * k) (1 + k), .op .sub u t1 (c0 + 24 * k), .op .mul v v u] := by
      simp [z5L, List.range_succ, List.flatMap_append]
    rw [hL, runS_append] at hσ
    repeat rw [runS_flat hsv _ _ _ rfl] at hσ
    simp only [runS_nil] at hσ
    generalize runS sv (z5L u v t1 c0 k) σ = σ0 at hσ e0 x0 o0 f0 d0 p0
    have hR : Room (c0 + 24 * k) 24 := by unfold Room at *; omega
    have t0 : σ0.elts t1 = some t := by rw [x0 _ (by unfold Room at *; omega)]; exact ht
    obtain ⟨e1, x1, o1, f1, d1, p1⟩ := number_put E I (c0 + 24 * k) (1 + k) σ0
    generalize Step.val1 E I (.number (c0 + 24 * k) (1 + k)) σ0 = σ1 at hσ e1 x1 o1 f1 d1 p1
    have tt1 : σ1.elts t1 = some t := by rw [x1 _ (by unfold Room at *; omega)]; exact t0
    obtain ⟨e2, x2, o2, f2, d2, p2⟩ := op_put E I .sub u t1 (c0 + 24 * k) σ1
    generalize Step.val1 E I (.op .sub u t1 (c0 + 24 * k)) σ1 = σ2 at hσ e2 x2 o2 f2 d2 p2
    simp only [FOp.val, VSt.val_of _ tt1, VSt.val_of _ e1] at e2
    have vv2 : σ2.elts v = some (prodT v0 t k) := by rw [x2 _ (by omega), x1 _ (by omega)]; exact e0
    obtain ⟨e3, x3, o3, f3, d3, p3⟩ := op_put E I .mul v v u σ2
    rw [hσ] at e3 x3 o3 f3 d3 p3
    simp only [FOp.val, VSt.val_of _ vv2, VSt.val_of _ e2] at e3
    refine ⟨e3, fun y hy => ?_, fun h => ?_, by rw [f3, f2, f1, f0], by rw [d3, d2, d1, d0], by rw [p3, p2, p1, p0]⟩
    · rw [x3 _ (by omega), x2 _ (by omega), x1 _ (by unfold Room at *; omega)]
      exact x0 y (by omega)
    · have s1 := o1.mpr ⟨o0 h, hR, by unfold prime; omega⟩
      have s2 := o2.mpr ⟨s1, hu, VSt.has_of _ tt1, VSt.has_of _ e1, (by intro e; cases e), Or.inr (by unfold SepN; unfold Room at *; omega),
        Or.inr (by unfold SepN; unfold Room at *; omega)⟩
      exact o3.mpr ⟨s2, hv, VSt.has_of _ vv2, VSt.has_of _ e2, (by intro e; cases e), Or.inl rfl, Or.inr (by unfold SepN; unfold Room at *; omega)⟩

theorem z5_prodT (t e : Ext) : CommRingOps.mul (prodT t t 4) e = CommRingOps.mul e (Dsig.LastProof.z5 t) := by
  simp only [prodT, Dsig.LastProof.z5, natToRing, Nat.reduceAdd]
  field_alg

/-! ## The pieces' steps -/

/-- The proof's place in the input. -/
def proofAt : Nat := statementAt + statementBytes
/-- The bytes of the first commitment. -/
def capBytes (p : Plan) : Nat := 32 <<< (p.rounds[0]!).cap

def startL (p : Plan) (name : List UInt64) (len pr N : Nat) : List Step :=
  [.number N 1, .number (N + 24) 0, .setPool (pr + p.bytes), .name name, .take statementAt len, .take pr (capBytes p),
    .challenge (N + 48), .canon (pr + capBytes p) 1, .take (pr + capBytes p) 24, .challenge (N + 72)]

theorem startG_makes (m : Bool) (p : Plan) (name : List UInt64) (len pr N : Nat) :
    Makes m (startG p name len pr) N ⟨N, N + 24, N + 48, pr + capBytes p, N + 72⟩ (startL p name len pr N) 4 := by
  unfold startG
  refine makes_congr (
    makes_bind (N + 24) (makes_constant m N 1) (by omega) <|
    makes_bind (N + 48) (makes_constant m (N + 24) 0) (by omega) <|
    makes_bind0 (makes_put m _ _) <| makes_bind0 (makes_put m _ _) <| makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (N + 72) (makes_room m (N + 48) 1) (by omega) <|
    makes_bind0 (makes_put m _ _) <| makes_bind0 (makes_put m _ _) <| makes_bind0 (makes_put m _ _) <|
    makes_bind (N + 96) (makes_room m (N + 72) 1) (by omega) <|
    makes_bind0 (makes_put m _ _) (makes_pure m _ _)) rfl rfl

def cellsL (p : Plan) (s : Begun) (pr claim N : Nat) : List Step :=
  drawsL N p.n ++ [.copy claim s.naught, .canon (pr + p.cellsAt) (6 * p.n + 1)] ++
    roundsL fRound6 (pr + p.cellsAt) p.n 6 claim (N + 24 * p.n) ++
    [.take (pr + p.cellsAt + 144 * p.n) 24, .copy (N + 48 * p.n) (pr + p.cellsAt + 144 * p.n)] ++
    z5L (N + 48 * p.n + 24) (N + 48 * p.n) (pr + p.cellsAt + 144 * p.n) (N + 48 * p.n + 48) 4 ++
    eqOfL s.one N (N + 24 * p.n) p.n (N + 48 * p.n + 144) ++
    [.op .mul (N + 48 * p.n) (N + 48 * p.n) (N + 48 * p.n + 144), .same (N + 48 * p.n) claim]

theorem cellsG_makes (m : Bool) (p : Plan) (s : Begun) (pr claim N : Nat) :
    Makes m (cellsG p s pr claim) N (N + 24 * p.n, pr + p.cellsAt + 144 * p.n) (cellsL p s pr claim N) (2 * p.n + 9) := by
  unfold cellsG
  refine makes_congr (
    makes_bind (N + 24 * p.n) (makes_room m N p.n) rfl <|
    makes_bind0 (makes_forIn_range0 m 0 p.n _ (N + 24 * p.n) (fun j => [.next, .challenge (N + 24 * (0 + j))])
      (fun j _ => makes_bind0 (makes_drawTo m _ _) (makes_pure m _ _))) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (N + 48 * p.n) (makes_room m (N + 24 * p.n) p.n) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_roundsG m _ _ _ _ _ _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (N + 48 * p.n + 24) (makes_room m _ 1) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (N + 48 * p.n + 48) (makes_room m _ 1) (by omega) <|
    makes_bind (N + 48 * p.n + 144) (makes_forIn_range m 1 5 _ (N + 48 * p.n + 48) 1 (fun j =>
      [.number (N + 48 * p.n + 48 + 24 * 1 * j) (1 + j),
        .op .sub (N + 48 * p.n + 24) (pr + p.cellsAt + 144 * p.n) (N + 48 * p.n + 48 + 24 * 1 * j),
        .op .mul (N + 48 * p.n) (N + 48 * p.n) (N + 48 * p.n + 24)]) (fun j _ =>
        makes_congr (makes_bind (N + 48 * p.n + 48 + 24 * 1 * j + 24) (makes_constant m _ (1 + j)) (by omega) <|
          makes_bind0 (makes_put m _ _) <| makes_bind0 (makes_mulTo m _ _ _ _ (by omega)) (makes_pure m _ _)) rfl rfl))
      (by omega) <|
    makes_bind (N + 48 * p.n + 216) (makes_eqOf m _ _ _ _ _ (fun i hi => by omega)) (by omega) <|
    makes_bind0 (makes_mulTo m _ _ _ _ (by omega)) <|
    makes_bind0 (makes_put m _ _) (makes_pure m _ _)) ?_ ?_
  · simp only [cellsL, drawsL, z5L, List.append_assoc, List.nil_append, List.cons_append, List.singleton_append, Nat.sub_zero,
      Nat.zero_add, Nat.mul_one, List.append_nil]
  · omega

/-! ## The transcript and what the proof sends -/

/-- The transcript where `ζ` is drawn: the name, the statement, the commitment. -/
def digZeta (p : Plan) (name : List UInt64) (I : Bytes) : List UInt8 :=
  sha (sha (wordsBytes name ++ SolanaLift.Asm.bytesAt I (adr statementAt) statementBytes) ++ SolanaLift.Asm.bytesAt I (adr proofAt) (capBytes p))
/-- Where `β` is drawn: after the table's value at `ζ`. -/
def digBeta (p : Plan) (name : List UInt64) (I : Bytes) : List UInt8 :=
  sha (digZeta p name I ++ SolanaLift.Asm.bytesAt I (adr (proofAt + capBytes p)) 24)
/-- Where the cells' rounds start: `β`'s digest stepped once for each of the `n` challenges `τ`. -/
def digTau (p : Plan) (name : List UInt64) (I : Bytes) : List UInt8 := shaN p.n (digBeta p name I)
/-- Where the cells' rounds are in the input. -/
def cellsAddr (p : Plan) : Nat := proofAt + p.cellsAt
def digRounds (p : Plan) (name : List UInt64) (I : Bytes) (i : Nat) : List UInt8 := rDig I (cellsAddr p) 6 (digTau p name I) i
/-- The transcript after the section: after the rounds, the value `t`. -/
def digCells (p : Plan) (name : List UInt64) (I : Bytes) : List UInt8 :=
  sha (digRounds p name I p.n ++ SolanaLift.Asm.bytesAt I (adr (cellsAddr p + 144 * p.n)) 24)

/-- The challenge `ζ`, `β`, the point `τ`, and the cells' rounds' challenges `z`. -/
def zetaC (p : Plan) (name : List UInt64) (I : Bytes) : Ext := coinOf (digZeta p name I)
def betaC (p : Plan) (name : List UInt64) (I : Bytes) : Ext := coinOf (digBeta p name I)
def tauC (p : Plan) (name : List UInt64) (I : Bytes) (i : Nat) : Ext := coinOf (shaN (i + 1) (digBeta p name I))
def zC (p : Plan) (name : List UInt64) (I : Bytes) (i : Nat) : Ext := coinOf (digRounds p name I (i + 1))
def coinsTau (p : Plan) (name : List UInt64) (I : Bytes) : List Ext := (List.range p.n).map (tauC p name I)
def coinsZ (p : Plan) (name : List UInt64) (I : Bytes) : List Ext := (List.range p.n).map (zC p name I)

/-- Coefficient `j` of round `i` that the proof sends: `c0, c2, …, c6`. -/
def cellsCoef (p : Plan) (I : Bytes) (i j : Nat) : Ext := elt I (cellsAddr p + 24 * 6 * i + 24 * j)
/-- The cells' round polynomials (`SentH.cells`). -/
def sentCells (p : Plan) (I : Bytes) : List Ext → UniPoly Ext := sentPoly (cellsCoef p I) 6 CommRingOps.zero
/-- The value `t` (`SentH.t`), and the claim the cells' rounds end on. -/
def tCells (p : Plan) (I : Bytes) : Ext := elt I (cellsAddr p + 144 * p.n)
def claimCells (p : Plan) (name : List UInt64) (I : Bytes) : Ext := claimsN (cellsCoef p I) (zC p name I) 6 CommRingOps.zero p.n

/-! ## The section over the values -/

/-- What the values are after the section. -/
structure CellsVals (p : Plan) (name : List UInt64) (I : Bytes) (N : Nat) (σ0 σ : VSt) : Prop where
  ok : σ0.ok → σ.ok
  cells : σ.facts → σ0.facts ∧ scRun (sentCells p I) (fun _ => 6) [] CommRingOps.zero (coinsZ p name I) =
    some (CommRingOps.mul (mle (eqTab (coinsTau p name I)) (coinsZ p name I)) (Dsig.LastProof.z5 (tCells p I)))
  dig : σ.dig = digCells p name I
  pool : σ.pool = proofAt + p.bytes
  one : σ.elts N = some (natToRing 1)
  naught : σ.elts (N + 24) = some (natToRing 0)
  zeta : σ.elts (N + 48) = some (zetaC p name I)
  beta : σ.elts (N + 72) = some (betaC p name I)
  claim : σ.elts (N + 96) = some (claimCells p name I)
  tau : ∀ i, i < p.n → σ.elts (N + 120 + 24 * i) = some (tauC p name I i)
  z : ∀ i, i < p.n → σ.elts (N + 120 + 24 * p.n + 24 * i) = some (zC p name I i)
  ood : σ.elts (proofAt + capBytes p) = some (elt I (proofAt + capBytes p))
  sent : ∀ j, j < 6 * p.n + 1 → σ.elts (cellsAddr p + 24 * j) = some (elt I (cellsAddr p + 24 * j))

/-- The rooms the section uses: `1`, `0`, `ζ`, `β`, the claim, `τ`, `z`, and nine for the cells' check. -/
def cellsRooms (p : Plan) : Nat := 2 * p.n + 14

set_option maxHeartbeats 1600000 in
theorem cells_vals {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (p : Plan) (name : List UInt64)
    (N : Nat) (σ0 σ : VSt) (hname : name.length = 4) (hcap : capBytes p < 2 ^ 32)
    (hfit : proofAt + p.cellsAt + 144 * p.n + 24 + p.bytes < 2 ^ 64) (hN : heap + 128 ≤ N)
    (hroom : N + 24 * cellsRooms p ≤ input)
    (hσ : runS sv (startL p name statementBytes proofAt N ++
      cellsL p ⟨N, N + 24, N + 48, proofAt + capBytes p, N + 72⟩ proofAt (N + 96) (N + 120)) σ0 = σ) :
    CellsVals p name I N σ0 σ := by
  have hca : p.cellsAt = capBytes p + 24 := rfl
  have hst : statementAt = input + 160 := rfl
  have hpr : proofAt = input + 160 + 312 := rfl
  have hsb : statementBytes = 312 := rfl
  have hhi : input = heap + 4294967296 := rfl
  have hh : heap = 12884901888 := rfl
  unfold cellsRooms at hroom
  rw [runS_append] at hσ
  -- the start
  generalize hS : runS sv (startL p name statementBytes proofAt N) σ0 = σS at hσ
  simp only [startL] at hS
  repeat rw [runS_flat hsv _ _ _ rfl] at hS
  simp only [runS_nil] at hS
  obtain ⟨a1, x1, o1, f1, d1, p1⟩ := number_put E I N 1 σ0
  generalize Step.val1 E I (.number N 1) σ0 = σ1 at hS a1 x1 o1 f1 d1 p1
  obtain ⟨a2, x2, o2, f2, d2, p2⟩ := number_put E I (N + 24) 0 σ1
  generalize Step.val1 E I (.number (N + 24) 0) σ1 = σ2 at hS a2 x2 o2 f2 d2 p2
  generalize h3 : Step.val1 E I (.setPool (proofAt + p.bytes)) σ2 = σ3 at hS
  have e3 : σ3.elts = σ2.elts := by rw [← h3]; rfl
  have p3 : σ3.pool = proofAt + p.bytes := by rw [← h3]; rfl
  have d3 : σ3.dig = σ2.dig := by rw [← h3]; rfl
  have o3 : σ3.ok ↔ σ2.ok ∧ proofAt + p.bytes < 2 ^ 64 := by rw [← h3]; exact Iff.rfl
  have f3 : σ3.facts = σ2.facts := by rw [← h3]; rfl
  generalize h4 : Step.val1 E I (.name name) σ3 = σ4 at hS
  have e4 : σ4.elts = σ3.elts := by rw [← h4]; rfl
  have p4 : σ4.pool = σ3.pool := by rw [← h4]; rfl
  have d4 : σ4.dig = wordsBytes name := by rw [← h4]; rfl
  have o4 : σ4.ok ↔ σ3.ok ∧ name.length = 4 := by rw [← h4]; exact Iff.rfl
  have f4 : σ4.facts = σ3.facts := by rw [← h4]; rfl
  generalize h5 : Step.val1 E I (.take statementAt statementBytes) σ4 = σ5 at hS
  have e5 : σ5.elts = σ4.elts := by rw [← h5]; rfl
  have p5 : σ5.pool = σ4.pool := by rw [← h5]; rfl
  have d5 : σ5.dig = sha (σ4.dig ++ SolanaLift.Asm.bytesAt I (adr statementAt) statementBytes) := by rw [← h5]; rfl
  have o5 : σ5.ok ↔ σ4.ok ∧ (input ≤ statementAt ∧ statementAt + statementBytes ≤ 2 ^ 64 ∧ statementBytes < 2 ^ 32) := by
    rw [← h5]; exact Iff.rfl
  have f5 : σ5.facts = σ4.facts := by rw [← h5]; rfl
  generalize h6 : Step.val1 E I (.take proofAt (capBytes p)) σ5 = σ6 at hS
  have e6 : σ6.elts = σ5.elts := by rw [← h6]; rfl
  have p6 : σ6.pool = σ5.pool := by rw [← h6]; rfl
  have d6 : σ6.dig = sha (σ5.dig ++ SolanaLift.Asm.bytesAt I (adr proofAt) (capBytes p)) := by rw [← h6]; rfl
  have o6 : σ6.ok ↔ σ5.ok ∧ (input ≤ proofAt ∧ proofAt + capBytes p ≤ 2 ^ 64 ∧ capBytes p < 2 ^ 32) := by
    rw [← h6]; exact Iff.rfl
  have f6 : σ6.facts = σ5.facts := by rw [← h6]; rfl
  obtain ⟨a7, x7, o7, f7, d7, p7⟩ := challenge_put E I (N + 48) σ6
  generalize Step.val1 E I (.challenge (N + 48)) σ6 = σ7 at hS a7 x7 o7 f7 d7 p7
  generalize h8 : Step.val1 E I (.canon (proofAt + capBytes p) 1) σ7 = σ8 at hS
  have e8 : σ8.elts = (σ7.known I (proofAt + capBytes p) 1).elts := by rw [← h8]; rfl
  have p8 : σ8.pool = σ7.pool := by rw [← h8]; rfl
  have d8 : σ8.dig = σ7.dig := by rw [← h8]; rfl
  have o8 : σ8.ok ↔ σ7.ok ∧ (input ≤ proofAt + capBytes p ∧ 1 ≤ 1 ∧ 1 < 2 ^ 32 ∧ proofAt + capBytes p + 24 * 1 ≤ 2 ^ 64) := by
    rw [← h8]; exact Iff.rfl
  have f8 : σ8.facts = σ7.facts := by rw [← h8]; rfl
  generalize h9 : Step.val1 E I (.take (proofAt + capBytes p) 24) σ8 = σ9 at hS
  have e9 : σ9.elts = σ8.elts := by rw [← h9]; rfl
  have p9 : σ9.pool = σ8.pool := by rw [← h9]; rfl
  have d9 : σ9.dig = sha (σ8.dig ++ SolanaLift.Asm.bytesAt I (adr (proofAt + capBytes p)) 24) := by rw [← h9]; rfl
  have o9 : σ9.ok ↔ σ8.ok ∧ (input ≤ proofAt + capBytes p ∧ proofAt + capBytes p + 24 ≤ 2 ^ 64 ∧ 24 < 2 ^ 32) := by
    rw [← h9]; exact Iff.rfl
  have f9 : σ9.facts = σ8.facts := by rw [← h9]; rfl
  obtain ⟨aS, xS, oS, fS, dS, pS⟩ := challenge_put E I (N + 72) σ9
  rw [hS] at aS xS oS fS dS pS
  -- what the start leaves
  have hd9 : σ9.dig = digBeta p name I := by rw [d9, d8, d7, d6, d5, d4]; rfl
  have hdS : σS.dig = digBeta p name I := by rw [dS, hd9]
  have oneS : σS.elts N = some (natToRing 1) := by
    rw [xS _ (by omega), e9, e8, VSt.known_out _ _ _ _ _ (by omega), x7 _ (by omega), e6, e5, e4, e3, x2 _ (by omega)]
    exact a1
  have naughtS : σS.elts (N + 24) = some (natToRing 0) := by
    rw [xS _ (by omega), e9, e8, VSt.known_out _ _ _ _ _ (by omega), x7 _ (by omega), e6, e5, e4, e3]
    exact a2
  have zetaS : σS.elts (N + 48) = some (zetaC p name I) := by
    rw [xS _ (by omega), e9, e8, VSt.known_out _ _ _ _ _ (by omega), a7, d6, d5, d4]; rfl
  have betaS : σS.elts (N + 72) = some (betaC p name I) := by rw [aS, hd9]; rfl
  have oodS : σS.elts (proofAt + capBytes p) = some (elt I (proofAt + capBytes p)) := by
    rw [xS _ (by omega), e9, e8, VSt.known_in _ _ _ _ _ (by omega) (by omega) (by omega)]
  have frameS : ∀ x, (x + 24 ≤ N ∨ N + 96 ≤ x) → (x < proofAt + capBytes p ∨ proofAt + capBytes p + 24 ≤ x) →
      σS.elts x = σ0.elts x := fun x h1 h2 => by
    rw [xS _ (by omega), e9, e8, VSt.known_out _ _ _ _ _ (by omega), x7 _ (by omega), e6, e5, e4, e3, x2 _ (by omega),
      x1 _ (by omega)]
  have poolS : σS.pool = proofAt + p.bytes := by rw [pS, p9, p8, p7, p6, p5, p4, p3]
  have factsS : σS.facts = σ0.facts := by rw [fS, f9, f8, f7, f6, f5, f4, f3, f2, f1]
  have okS : σ0.ok → σS.ok := fun h => by
    have s1 := o1.mpr ⟨h, by unfold Room; omega, by unfold prime; omega⟩
    have s2 := o2.mpr ⟨s1, by unfold Room; omega, by unfold prime; omega⟩
    have s3 := o3.mpr ⟨s2, by omega⟩
    have s4 := o4.mpr ⟨s3, hname⟩
    have s5 := o5.mpr ⟨s4, by omega, by omega, by omega⟩
    have s6 := o6.mpr ⟨s5, by omega, by omega, hcap⟩
    have s7 := o7.mpr ⟨s6, by unfold Room; omega⟩
    have s8 := o8.mpr ⟨s7, by omega, Nat.le_refl 1, by omega, by omega⟩
    have s9 := o9.mpr ⟨s8, by omega, by omega, by omega⟩
    exact oS.mpr ⟨s9, by unfold Room; omega⟩
  clear hS a1 x1 o1 f1 d1 p1 a2 x2 o2 f2 d2 p2 h3 e3 p3 d3 o3 f3 h4 e4 p4 d4 o4 f4 h5 e5 p5 d5 o5 f5 h6 e6 p6 d6 o6 f6
    a7 x7 o7 f7 d7 p7 h8 e8 p8 d8 o8 f8 h9 e9 p9 d9 o9 f9 aS xS oS fS dS pS hd9
  -- the draws of `τ`
  simp only [cellsL, runS_append] at hσ
  have hT : Room (N + 120) (24 * p.n) := by unfold Room; omega
  obtain ⟨dT, pT, fT, oT, eT, xT⟩ := draws_val hsv (N + 120) p.n σS _ rfl hT
  generalize runS sv (drawsL (N + 120) p.n) σS = σT at hσ dT pT fT oT eT xT
  -- the claim from `0`, the cells' values known
  repeat rw [runS_flat hsv _ _ _ rfl] at hσ
  simp only [runS_nil] at hσ
  obtain ⟨aC, xC, oC, fC, dC, pC⟩ := copy_put E I (N + 96) (N + 24) σT
  generalize Step.val1 E I (.copy (N + 96) (N + 24)) σT = σC at hσ aC xC oC fC dC pC
  have naughtT : σT.elts (N + 24) = some (natToRing 0) := by rw [xT _ (by omega)]; exact naughtS
  rw [VSt.val_of _ naughtT] at aC
  generalize hK : Step.val1 E I (.canon (proofAt + p.cellsAt) (6 * p.n + 1)) σC = σK at hσ
  have eK : σK.elts = (σC.known I (proofAt + p.cellsAt) (6 * p.n + 1)).elts := by rw [← hK]; rfl
  have pK : σK.pool = σC.pool := by rw [← hK]; rfl
  have dK : σK.dig = σC.dig := by rw [← hK]; rfl
  have oK : σK.ok ↔ σC.ok ∧ (input ≤ proofAt + p.cellsAt ∧ 1 ≤ 6 * p.n + 1 ∧ 6 * p.n + 1 < 2 ^ 32 ∧
      proofAt + p.cellsAt + 24 * (6 * p.n + 1) ≤ 2 ^ 64) := by rw [← hK]; exact Iff.rfl
  have fK : σK.facts = σC.facts := by rw [← hK]; rfl
  have sentK : ∀ j, j < 6 * p.n + 1 → σK.elts (cellsAddr p + 24 * j) = some (elt I (cellsAddr p + 24 * j)) := fun j hj => by
    rw [eK, VSt.known_in _ _ _ _ _ (by unfold cellsAddr; omega) (by unfold cellsAddr; omega) (by unfold cellsAddr; omega)]
  have claimK : σK.elts (N + 96) = some (natToRing 0) := by
    rw [eK, VSt.known_out _ _ _ _ _ (by omega)]; exact aC
  -- the rounds
  have hcsK : ∀ i, i < p.n → ∀ j, j < 6 → σK.elts (proofAt + p.cellsAt + 24 * 6 * i + 24 * j) = some (cellsCoef p I i j) :=
    fun i hi j hj => by
      have := sentK (6 * i + j) (by omega)
      rw [show cellsAddr p + 24 * (6 * i + j) = proofAt + p.cellsAt + 24 * 6 * i + 24 * j by unfold cellsAddr; omega] at this
      exact this
  obtain ⟨dR, pR, fR, oR, zR, cR, xR⟩ := rounds_val hsv fRound6 (proofAt + p.cellsAt) 6 (N + 96) (N + 120 + 24 * p.n)
    (cellsCoef p I) (by omega) (by omega) (by omega) (by unfold Room; omega) p.n σK _ (natToRing 0) rfl (by omega)
    (by unfold Room; omega) (by omega) hcsK claimK
  generalize runS sv (roundsL fRound6 (proofAt + p.cellsAt) p.n 6 (N + 96) (N + 120 + 24 * p.n)) σK = σR
    at hσ dR pR fR oR zR cR xR
  have dKR : rDig I (proofAt + p.cellsAt) 6 σK.dig = digRounds p name I := by
    funext i
    rw [dK, dC, dT, hdS]
    rfl
  rw [dKR] at dR zR cR
  -- `t` and `v := t`
  generalize hA : Step.val1 E I (.take (proofAt + p.cellsAt + 144 * p.n) 24) σR = σA at hσ
  have eA : σA.elts = σR.elts := by rw [← hA]; rfl
  have pA : σA.pool = σR.pool := by rw [← hA]; rfl
  have dA : σA.dig = sha (σR.dig ++ SolanaLift.Asm.bytesAt I (adr (proofAt + p.cellsAt + 144 * p.n)) 24) := by rw [← hA]; rfl
  have oA : σA.ok ↔ σR.ok ∧ (input ≤ proofAt + p.cellsAt + 144 * p.n ∧ proofAt + p.cellsAt + 144 * p.n + 24 ≤ 2 ^ 64 ∧
      24 < 2 ^ 32) := by rw [← hA]; exact Iff.rfl
  have fA : σA.facts = σR.facts := by rw [← hA]; rfl
  have tA : σA.elts (proofAt + p.cellsAt + 144 * p.n) = some (tCells p I) := by
    rw [eA, xR _ (by omega) (by omega)]
    have := sentK (6 * p.n) (by omega)
    rw [show cellsAddr p + 24 * (6 * p.n) = proofAt + p.cellsAt + 144 * p.n by unfold cellsAddr; omega] at this
    exact this
  obtain ⟨aV, xV, oV, fV, dV, pV⟩ := copy_put E I (N + 120 + 48 * p.n) (proofAt + p.cellsAt + 144 * p.n) σA
  generalize Step.val1 E I (.copy (N + 120 + 48 * p.n) (proofAt + p.cellsAt + 144 * p.n)) σA = σV at hσ aV xV oV fV dV pV
  rw [VSt.val_of _ tA] at aV
  have tV : σV.elts (proofAt + p.cellsAt + 144 * p.n) = some (tCells p I) := by rw [xV _ (by omega)]; exact tA
  -- `t (t - 1) … (t - 4)`
  obtain ⟨eZ, xZ, oZ, fZ, dZ, pZ⟩ := z5_val hsv (N + 120 + 48 * p.n + 24) (N + 120 + 48 * p.n)
    (proofAt + p.cellsAt + 144 * p.n) (N + 120 + 48 * p.n + 48) (tCells p I) (tCells p I) (by unfold Room; omega)
    (by unfold Room; omega) (by omega) (by omega) (by omega) 4 σV _ rfl (by omega) (by unfold Room; omega) tV aV
  generalize runS sv (z5L (N + 120 + 48 * p.n + 24) (N + 120 + 48 * p.n) (proofAt + p.cellsAt + 144 * p.n)
    (N + 120 + 48 * p.n + 48) 4) σV = σZ at hσ eZ xZ oZ fZ dZ pZ
  -- `eq(τ, z)`
  have back : ∀ x, x + 24 ≤ N + 120 + 48 * p.n → σZ.elts x = σV.elts x := fun x hx => xZ x (Or.inl hx)
  have oneZ : σZ.elts N = some (natToRing 1) := by
    rw [back _ (by omega), xV _ (by omega), eA, xR _ (by omega) (by omega), eK, VSt.known_out _ _ _ _ _ (by omega),
      xC _ (by omega), xT _ (by omega)]
    exact oneS
  have tauZ : ∀ i, i < p.n → σZ.elts (N + 120 + 24 * i) = some (tauC p name I i) := fun i hi => by
    rw [back _ (by omega), xV _ (by omega), eA, xR _ (by omega) (by omega), eK, VSt.known_out _ _ _ _ _ (by omega),
      xC _ (by omega), eT i hi, hdS]
    rfl
  have zZ : ∀ i, i < p.n → σZ.elts (N + 120 + 24 * p.n + 24 * i) = some (zC p name I i) := fun i hi => by
    rw [back _ (by omega), xV _ (by omega), eA, zR i hi]
    rfl
  obtain ⟨eE, xE, oE, fE, dE, pE⟩ := eqOf_val hsv N (N + 120) (N + 120 + 24 * p.n) (N + 120 + 48 * p.n + 144) (natToRing 1)
    (tauC p name I) (zC p name I) (by unfold Room; omega) (by omega) p.n σZ _ rfl oneZ
    (fun i hi => ⟨tauZ i hi, zZ i hi, by omega, by omega⟩)
  generalize runS sv (eqOfL N (N + 120) (N + 120 + 24 * p.n) p.n (N + 120 + 48 * p.n + 144)) σZ = σE at hσ eE xE oE fE dE pE
  -- `v := v eq`, and the check
  have vE : σE.elts (N + 120 + 48 * p.n) = some (prodT (tCells p I) (tCells p I) 4) := by rw [xE _ (by omega)]; exact eZ
  obtain ⟨aM, xM, oM, fM, dM, pM⟩ := op_put E I .mul (N + 120 + 48 * p.n) (N + 120 + 48 * p.n) (N + 120 + 48 * p.n + 144) σE
  generalize Step.val1 E I (.op .mul (N + 120 + 48 * p.n) (N + 120 + 48 * p.n) (N + 120 + 48 * p.n + 144)) σE = σM
    at hσ aM xM oM fM dM pM
  simp only [FOp.val, VSt.val_of _ vE, VSt.val_of _ eE] at aM
  have claimM : σM.elts (N + 96) = some (claimCells p name I) := by
    rw [xM _ (by omega), xE _ (by omega), xZ _ (by omega), xV _ (by omega), eA]
    exact cR
  have hsame : σ = (σM.need (σM.has (N + 120 + 48 * p.n) ∧ σM.has (N + 96))).fact
      (σM.val (N + 120 + 48 * p.n) = σM.val (N + 96)) := hσ.symm
  subst hsame
  -- the frame back to the start, for what later sections read
  have toS : ∀ x, (x + 24 ≤ N + 96 ∨ N + 120 + 48 * p.n + 216 ≤ x) → (x + 24 ≤ N + 120 ∨ N + 120 + 48 * p.n + 216 ≤ x) →
      (x < proofAt + p.cellsAt ∨ proofAt + p.cellsAt + 24 * (6 * p.n + 1) ≤ x) → σM.elts x = σS.elts x := fun x h1 h2 h3 => by
    rw [xM _ (by omega), xE _ (by omega), xZ _ (by omega), xV _ (by omega), eA, xR _ (by omega) (by omega), eK,
      VSt.known_out _ _ _ _ _ h3, xC _ (by omega), xT _ (by omega)]
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- every step found known what it reads
    have sT := oT (okS h)
    have sC := oC.mpr ⟨sT, by unfold Room; omega, VSt.has_of _ naughtT, Or.inr (by unfold SepN; unfold Room at *; omega)⟩
    have sK := oK.mpr ⟨sC, by omega, by omega, by omega, by omega⟩
    have sR := oR sK
    have sA := oA.mpr ⟨sR, by omega, by omega, by omega⟩
    have sV := oV.mpr ⟨sA, by unfold Room; omega, VSt.has_of _ tA, Or.inr (by unfold SepN; unfold Room at *; omega)⟩
    have sZ := oZ sV
    have sE := oE sZ
    have sM := oM.mpr ⟨sE, by unfold Room; omega, VSt.has_of _ vE, VSt.has_of _ eE, (by intro e; cases e), Or.inl rfl,
      Or.inr (by unfold SepN; unfold Room at *; omega)⟩
    exact ⟨sM, VSt.has_of _ aM, VSt.has_of _ claimM⟩
  · -- what the check found
    obtain ⟨h0, h1⟩ := h
    refine ⟨?_, ?_⟩
    · have h0' : σM.facts := h0
      rw [fM, fE, fZ, fV, fA, fR, fK, fC, fT, factsS] at h0'; exact h0'
    · rw [VSt.val_of _ aM, VSt.val_of _ claimM] at h1
      have e1 : scRun (sentCells p I) (fun _ => 6) [] CommRingOps.zero (coinsZ p name I) = some (claimCells p name I) := by
        have := scRun_sent (cellsCoef p I) 6 CommRingOps.zero (by omega) (coinsZ p name I) []
        rw [List.nil_append] at this
        unfold sentCells claimCells
        rw [claimsN_eq]
        exact this
      rw [e1, ← h1, z5_prodT, natToRing_one, eqAcc_eqPoints, mle_eqTab _ _ (by simp [coinsTau, coinsZ])]
      rfl
  · show σM.dig = _
    rw [dM, dE, dZ, dV, dA, dR]
    rfl
  · show σM.pool = _
    rw [pM, pE, pZ, pV, pA, pR, pK, pC, pT, poolS]
  · show σM.elts N = _
    rw [toS _ (by omega) (by omega) (by omega)]; exact oneS
  · show σM.elts (N + 24) = _
    rw [toS _ (by omega) (by omega) (by omega)]; exact naughtS
  · show σM.elts (N + 48) = _
    rw [toS _ (by omega) (by omega) (by omega)]; exact zetaS
  · show σM.elts (N + 72) = _
    rw [toS _ (by omega) (by omega) (by omega)]; exact betaS
  · exact claimM
  · intro i hi
    show σM.elts _ = _
    rw [xM _ (by omega), xE _ (by omega)]; exact tauZ i hi
  · intro i hi
    show σM.elts _ = _
    rw [xM _ (by omega), xE _ (by omega)]; exact zZ i hi
  · show σM.elts _ = _
    rw [toS _ (by omega) (by omega) (by omega)]; exact oodS
  · intro j hj
    show σM.elts _ = _
    rw [xM _ (by unfold cellsAddr; omega), xE _ (by unfold cellsAddr; omega), xZ _ (by unfold cellsAddr; omega),
      xV _ (by unfold cellsAddr; omega), eA, xR _ (by unfold cellsAddr; omega) (by unfold cellsAddr; omega)]
    exact sentK j hj

/-! ## The section from the start of the program -/

/-- The section as `mainG` begins: the transcript to `β`, the claim's room, a mark, the cells' check. -/
def cellsPart (p : Plan) (name : List UInt64) : Gen (Begun × Nat × (Nat × Nat)) := do
  let s ← startG p name statementBytes proofAt
  let claim ← room 1
  mark
  let zt ← cellsG p s proofAt claim
  return (s, claim, zt)

/-- Where the section starts its rooms: the build `verifier` starts with. -/
def cellsN : Nat := heap + 128

def cellsSteps (p : Plan) (name : List UInt64) : List Step :=
  startL p name statementBytes proofAt cellsN ++
    cellsL p ⟨cellsN, cellsN + 24, cellsN + 48, proofAt + capBytes p, cellsN + 72⟩ proofAt (cellsN + 96) (cellsN + 120)

theorem cellsPart_makes (p : Plan) (name : List UInt64) :
    Makes false (cellsPart p name) cellsN
      (⟨cellsN, cellsN + 24, cellsN + 48, proofAt + capBytes p, cellsN + 72⟩, cellsN + 96,
        (cellsN + 120 + 24 * p.n, proofAt + p.cellsAt + 144 * p.n)) (cellsSteps p name) (cellsRooms p) := by
  unfold cellsPart
  refine makes_congr (
    makes_bind (cellsN + 96) (startG_makes false p name statementBytes proofAt cellsN) (by omega) <|
    makes_bind (cellsN + 120) (makes_room false _ 1) (by omega) <|
    makes_bind0 (makes_mark false _) <|
    makes_bind (cellsN + 120 + 24 * (2 * p.n + 9)) (cellsG_makes false p _ proofAt (cellsN + 96) (cellsN + 120)) rfl <|
    makes_pure false _ _) ?_ ?_
  · simp only [cellsSteps, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
  · unfold cellsRooms; omega

/-- **The first section of the check, from the start of the program.** From the build `verifier` starts with and the values before the
first step (`initV`), `cellsPart` (the start of `mainG`) returns the rooms of `1`, `0`, `ζ`, `β`, the claim, `z` and where `t` is, makes
`cellsSteps` and `cellsRooms p` rooms, every step finds known what it reads, and what the check found is `AcceptsH`'s `cells`. -/
theorem cells_section (E : Env) (p : Plan) (name : List UInt64) (I : Bytes) (hname : name.length = 4)
    (hcap : capBytes p < 2 ^ 32) (hfit : proofAt + p.cellsAt + 144 * p.n + 24 + p.bytes < 2 ^ 64)
    (hroom : cellsN + 24 * cellsRooms p ≤ input) :
    (cellsPart p name).run { marks := false, partsAt := fParts p } =
        ((⟨cellsN, cellsN + 24, cellsN + 48, proofAt + capBytes p, cellsN + 72⟩, cellsN + 96,
          (cellsN + 120 + 24 * p.n, proofAt + p.cellsAt + 144 * p.n)),
          ((cellsPart p name).run { marks := false, partsAt := fParts p }).2) ∧
      Grown { marks := false, partsAt := fParts p } ((cellsPart p name).run { marks := false, partsAt := fParts p }).2
        (cellsSteps p name) (cellsRooms p) ∧
      CellsVals p name I cellsN (initV I)
        (runV E I ((cellsPart p name).run { marks := false, partsAt := fParts p }).2.steps.toList (initV I)) := by
  obtain ⟨e, g⟩ := cellsPart_makes p name { marks := false, partsAt := fParts p } rfl rfl (Nat.le_refl _)
  refine ⟨Prod.ext e rfl, g, ?_⟩
  rw [g.steps]
  exact cells_vals (flat_val E I) p name cellsN (initV I) _ hname hcap hfit (Nat.le_refl _) hroom rfl

#assert_std_axioms SolanaLift.LastProof.scRun_sent SolanaLift.LastProof.rounds_val SolanaLift.LastProof.eqOf_val
  SolanaLift.LastProof.eqAcc_eqPoints SolanaLift.LastProof.cells_vals SolanaLift.LastProof.cells_section
  SolanaLift.LastProof.startG_makes SolanaLift.LastProof.cellsG_makes

end SolanaLift.LastProof

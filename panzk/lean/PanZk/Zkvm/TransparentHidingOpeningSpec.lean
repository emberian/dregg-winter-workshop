-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentHidingWireSpec
import PanZk.Zkvm.TransparentHidingOpening
import PanZk.Zkvm.TransparentHeaderSpec
import PanZk.Zkvm.TransparentOpeningWhole
import PanZk.Zkvm.TransparentOpeningBitsMeaning
import PanZk.Zkvm.TransparentOpeningWeightTrue
import PanZk.Zkvm.TransparentOpeningVerifier
import PanZk.Zkvm.LastProofOpened
import PanZk.Zkvm.LastProofVerifier
import PanZk.Zkvm.TransparentOpeningPhaseTrue

/-! # What the hiding slab receiver's opening and public-input steps check

`TransparentHidingWireSpec.checksRun_spec` covers the masked word, wiring, batch, and bank-fold
steps up to the opening. This module covers the rest of `TransparentHiding.program`:

* `publicBits_spec` & `publicBits_words`: the supplied public-word bits are Boolean and decompose
  the stream-0 public words bit-for-bit; `checkPadding_spec` & `checkPadding_lt` bound any partial
  trailing context word so its unused high bytes vanish.
* `halves_spec`, `halvesAt_spec`, `bankWeight_spec`, `bankWeight_eq_mle`, `wordTrue_bankTerms`:
  the mask-bank weight step computes the multilinear extension of the sparse word claim over the
  reserved mask-bank code indices, and whenever a committed word table satisfies that word claim
  (`wordTrue wTable (bankTerms192 indices qv) = qc`), the folded bank query vanishes at the table's
  committed pads (`hid_zero_of_wordTrue`).
* `grindHigh_spec` & `grind_pow_zero`: `grindHigh` restricts the grinding word's high packed bits
  (`placeBits ≤ k < grind`) to zero, so together with `allBitsSteps` the grinding word satisfies
  `(S 1 grindWord).toNat % 2 ^ sh.grind = 0`.
* `hidingOpening_spec` & `verifyAt_of_hidingOpened`: the hiding `opening` accepts exactly
  `HidingOpened`, which makes `Dsig.Spine.binPcsVerifyAt` over `GF(2^192)` with BOTH the
  ring-switched evaluation claim AND the folded mask-bank `WordClaimOn` reduce to the query phase.
* `program_spec` & `program_accepts_iff`: the complete `TransparentHiding.program` accepts exactly
  when the header, public bits, context padding, checks run, and hiding opening all hold. -/

namespace PanZk.Zkvm.TransparentHidingOpeningSpec

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec PanZk.Zkvm.TransparentVmSumcheck
open PanZk.Zkvm.TransparentClosingSpec PanZk.Zkvm.TransparentClosingTiling PanZk.Zkvm.TransparentTables
open PanZk.Zkvm.TransparentHiding PanZk.Zkvm.TransparentHidingSpec
open PanZk.Zkvm.TransparentHeaderSpec
open PanZk.Zkvm.TransparentOpeningRounds PanZk.Zkvm.TransparentOpeningClaim
open PanZk.Zkvm.TransparentOpeningWeight hiding prodL
open PanZk.Zkvm.TransparentOpeningFoldSteps (valsAt readL_spec)
open PanZk.Zkvm.TransparentOpeningWhole PanZk.Zkvm.TransparentOpeningBits PanZk.Zkvm.TransparentOpeningBitsMeaning
open PanZk.Zkvm.TransparentOpeningWeightTrue PanZk.Zkvm.TransparentOpeningVerifier
open PanZk.Zkvm.TransparentOpeningQueries (QueriesOk queriesSteps_spec)
open PanZk.Zkvm.TransparentOpeningPlan (Shape)
open PanZk.Zkvm.LastProofSteps (openingRest)
open PanZk.Zkvm.LastProofVerifier (wTrue formOf coins_fst)
open Dsig.BinField Dsig.Piop Dsig.Spine Dsig.Category
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)

set_option autoImplicit false

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance : Mul bin192.E := ChallengeField.instMulE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

/-! ## 1. Mask-bank terms, `halves`, and `bankWeight` -/

section Bank

variable {F : ChallengeField} {S : Streams}

theorem facs_shift (x : Nat) : ∀ (r : List F.E) (j : Nat), facs x r (j + 1) = facs (x / 2) r j
  | [], _ => rfl
  | r0 :: rs, j => by
    unfold facs
    rw [Nat.testBit_div_two, facs_shift x rs (j + 1)]

private theorem mod_pow_succ_mod2 (x h : Nat) : (x % 2 ^ (h + 1)) % 2 = x % 2 :=
  Nat.mod_mod_of_dvd x ⟨2 ^ h, by rw [Nat.pow_succ, Nat.mul_comm]⟩

private theorem mod_pow_succ_div2 (x h : Nat) : (x % 2 ^ (h + 1)) / 2 = (x / 2) % 2 ^ h := by
  have h1 : x % (2 * 2 ^ h) / 2 = x / 2 % 2 ^ h := by
    rw [Nat.mod_mul_right_div_self]
  rwa [Nat.pow_succ, Nat.mul_comm]

theorem facs_split : ∀ (h : Nat) (x : Nat) (r : List F.E), h ≤ r.length →
    prodL (facs (x % 2 ^ h) (r.take h) 0) * prodL (facs (x / 2 ^ h) (r.drop h) 0) = prodL (facs x r 0)
  | 0, x, r, _ => by
    simp only [Nat.pow_zero, Nat.mod_one, Nat.div_one, List.take_zero, List.drop_zero, facs, prodL]
    show (1 : F.E) * prodL (facs x r 0) = prodL (facs x r 0)
    grind
  | h + 1, x, [], hh => absurd hh (by simp)
  | h + 1, x, r0 :: rs, hh => by
    have hh' : h ≤ rs.length := by simp at hh; omega
    simp only [List.take_succ_cons, List.drop_succ_cons, facs]
    have h0 : (x % 2 ^ (h + 1)).testBit 0 = x.testBit 0 := by
      rw [Nat.testBit_zero, Nat.testBit_zero, mod_pow_succ_mod2]
    have h1 := mod_pow_succ_div2 x h
    have h2 : x / 2 ^ (h + 1) = (x / 2) / 2 ^ h := by
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    rw [facs_shift, facs_shift, h0, h1, h2]
    have ih := facs_split h (x / 2) rs hh'
    change ((if x.testBit 0 = true then r0 else 1 + r0) * prodL (facs (x / 2 % 2 ^ h) (rs.take h) 0)) *
        prodL (facs (x / 2 / 2 ^ h) (rs.drop h) 0) =
      (if x.testBit 0 = true then r0 else 1 + r0) * prodL (facs (x / 2) rs 0)
    rw [← ih]
    grind

theorem halves_spec {s : St F} (hs : Inv S s) {rs : List V} {r : List F.E} (hr : HoldsL S s rs r) :
    Spec S s (TransparentWiring.halves rs) True fun t s' =>
      t.h = r.length / 2 ∧ HoldsL S s' t.lo (eqTabL (r.take t.h)) ∧
      HoldsL S s' t.hi (eqTabL (r.drop t.h)) ∧ Same s s' := by
  unfold TransparentWiring.halves
  have hlen : rs.length = r.length := All₂.length hr
  refine Spec.bindT (linksTable_spec hs (HoldsL.take hr (rs.length / 2))) ?_
  rintro lo s1 hE1 ⟨hlo, c1, e1⟩
  refine Spec.bindT (linksTable_spec hE1.inv (HoldsL.mono hE1 (HoldsL.drop hr (rs.length / 2)))) ?_
  rintro hi s2 hE2 ⟨hhi, c2, e2⟩
  refine Spec.pure hE2.inv _ ⟨congrArg (· / 2) hlen, ?_, ?_, c2.trans c1, e2.trans e1⟩
  · show HoldsL S s2 lo (eqTabL (r.take (rs.length / 2)))
    exact HoldsL.mono hE2 hlo
  · show HoldsL S s2 hi (eqTabL (r.drop (rs.length / 2)))
    exact hhi

theorem halvesAt_spec {s : St F} (hs : Inv S s) {t : TransparentWiring.Halves} {r : List F.E}
    (hh : t.h = r.length / 2) (hlo : HoldsL S s t.lo (eqTabL (r.take t.h)))
    (hhi : HoldsL S s t.hi (eqTabL (r.drop t.h))) {pos : Nat} (hpos : pos < 2 ^ r.length) :
    Spec S s (t.at pos) True (Val S s (prodL (facs pos r 0))) := by
  unfold TransparentWiring.Halves.at
  have hle : t.h ≤ r.length := by omega
  have hlt1 : pos % 2 ^ t.h < 2 ^ (r.take t.h).length := by
    rw [List.length_take, Nat.min_eq_left hle]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlt2 : pos / 2 ^ t.h < 2 ^ (r.drop t.h).length := by
    rw [List.length_drop]
    have hp : 2 ^ t.h * 2 ^ (r.length - t.h) = 2 ^ r.length := by rw [← Nat.pow_add, Nat.add_sub_cancel' hle]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by rw [Nat.mul_comm, hp]; exact hpos)
  obtain ⟨hl1, hv1⟩ := eqTabL_getD (r.take t.h)
  obtain ⟨hl2, hv2⟩ := eqTabL_getD (r.drop t.h)
  have ht1 : pos % 2 ^ t.h < t.lo.length := by rw [All₂.length hlo, hl1]; exact hlt1
  have ht2 : pos / 2 ^ t.h < t.hi.length := by rw [All₂.length hhi, hl2]; exact hlt2
  have ha := All₂.getD hlo 0 0 (pos % 2 ^ t.h) ht1
  have hb := All₂.getD hhi 0 0 (pos / 2 ^ t.h) ht2
  rw [hv1 _ hlt1] at ha
  rw [hv2 _ hlt2] at hb
  refine (mul_spec hs ha hb).conseq Iff.rfl fun v s' _ hq => ?_
  rw [facs_split t.h pos r hle] at hq
  exact hq

/-- Pure value of one mask slot's contribution at point `r`: `Σ_{i < 3} Y^i · eq(r, indices[3·slot + i])`. -/
def slotWeight192 (indices : Array Nat) (r : List bin192.E) (slot : Nat) : bin192.E :=
  comb (F := bin192) 0
    ((List.range 3).map fun i => prodL (facs (indices.getD (3 * slot + i) 0) r 0))
    ((List.range 3).map fun i => bin192.limb i 1)

/-- Pure value of `TransparentHiding.bankWeight` on evaluated terms `qv : List (Nat × bin192.E)`. -/
def bankWeightVal (indices : Array Nat) (qv : List (Nat × bin192.E)) (r : List bin192.E) : bin192.E :=
  sumE (qv.map fun (slot, coeff) => coeff * slotWeight192 indices r slot)

/-- The expanded `(code_word_index, coeff)` list of a folded mask-bank query for `WordClaimOn bin192.E`. -/
def bankTerms192 (indices : Array Nat) (qv : List (Nat × bin192.E)) : List (Nat × bin192.E) :=
  qv.flatMap fun (slot, coeff) =>
    (List.range 3).map fun i => (indices.getD (3 * slot + i) 0, coeff * bin192.limb i 1)

/-- The committed `GF(2^192)` pads stored in a word table `wTable : Nat → GF2_64` at `indices`. -/
def padsOfTable (indices : Array Nat) (wTable : Nat → GF2_64) : Pads bin192 := fun slot =>
  K192.mk3 (wTable (indices.getD (3 * slot) 0))
    (wTable (indices.getD (3 * slot + 1) 0))
    (wTable (indices.getD (3 * slot + 2) 0))

/-- Evaluation of a sparse term list `qv` on pads `m`. -/
def evalTermsVal (m : Pads bin192) (c : bin192.E) (qv : List (Nat × bin192.E)) : bin192.E :=
  qv.foldl (fun acc t => acc + t.2 * m t.1) c

/-- The evaluated `(c, terms)` pair of a register-backed `H` in state `s`. -/
def hVal (S : Streams) (s : St bin192) (q : H) : bin192.E × List (Nat × bin192.E) :=
  ((den S s).x q.c, q.terms.map fun t => (t.1, (den S s).x t.2))

theorem evalTermsVal_eq_evalT (S : Streams) (s : St bin192) (m : Pads bin192) (c : bin192.E) :
    ∀ ts : List (Nat × V), evalTermsVal m c (ts.map fun t => (t.1, (den S s).x t.2)) = evalT (den S s).x m c ts
  | [] => rfl
  | _ :: ts => evalTermsVal_eq_evalT S s m _ ts

theorem evalTermsVal_start (m : Pads bin192) : ∀ (qv : List (Nat × bin192.E)) (c : bin192.E),
    evalTermsVal m c qv = c + evalTermsVal m 0 qv
  | [], c => by show c = c + 0; grind
  | t :: qv, c => by
    show evalTermsVal m (c + t.2 * m t.1) qv = c + evalTermsVal m (0 + t.2 * m t.1) qv
    rw [evalTermsVal_start m qv, evalTermsVal_start m qv (0 + _)]; grind

theorem hVal_eq (S : Streams) (s : St bin192) {q : H} {f : Pads bin192 → bin192.E} (hq : Hid S s q f) :
    ∀ m, (hVal S s q).1 + evalTermsVal m 0 (hVal S s q).2 = f m := fun m => by
  rw [← evalTermsVal_start, hVal, evalTermsVal_eq_evalT, hq.val m]

theorem hVal_mono {s s' : St bin192} {c : Prop} (hE : Ext S s s' c) {q : H} {f : Pads bin192 → bin192.E}
    (hq : Hid S s q f) : hVal S s' q = hVal S s q := by
  unfold hVal
  refine Prod.ext (hE.frame _ hq.c) ?_
  exact List.map_congr_left fun t ht => Prod.ext rfl (hE.frame _ (hq.terms t ht))

private theorem limb192_ofLimb0 (a b c : GF2_64) :
    (bin192.limb 0 1 : bin192.E) * ofLimb0 a + (bin192.limb 1 1 : bin192.E) * ofLimb0 b +
      (bin192.limb 2 1 : bin192.E) * ofLimb0 c = K192.mk3 a b c := by
  have h := decomp192 (K192.mk3 a b c)
  have h0 : (bin192.limb 0 1 : bin192.E) = zp192 0 := rfl
  have h1 : (bin192.limb 1 1 : bin192.E) = zp192 1 := rfl
  have h2 : (bin192.limb 2 1 : bin192.E) = zp192 2 := rfl
  rw [h0, h1, h2]
  conv => rhs; rw [h]
  show zp192 0 * ofLimb0 a + zp192 1 * ofLimb0 b + zp192 2 * ofLimb0 c =
    (((0 : bin192.E) + ofLimb0 a * zp192 0) + ofLimb0 b * zp192 1) + ofLimb0 c * zp192 2
  grind

private theorem wordTrue_foldl (wTable : Nat → GF2_64) :
    ∀ (ts : List (Nat × bin192.E)) (acc : bin192.E),
      ts.foldl (fun a t => CommRingOps.add a (CommRingOps.mul t.2 (ofLimb0 (wTable t.1)))) acc =
        acc + wordTrue wTable ts
  | [], acc => by show acc = acc + 0; grind
  | t :: ts, acc => by
    unfold wordTrue
    simp only [List.foldl_cons]
    rw [wordTrue_foldl wTable ts, wordTrue_foldl wTable ts (CommRingOps.add _ _)]
    show acc + t.2 * ofLimb0 (wTable t.1) + wordTrue wTable ts =
      acc + (0 + t.2 * ofLimb0 (wTable t.1) + wordTrue wTable ts)
    grind

/-- **The word claim of `bankTerms192` evaluated on a committed table `wTable` is the bank's pad sum
at `padsOfTable indices wTable`.** -/
theorem wordTrue_bankTerms (indices : Array Nat) (wTable : Nat → GF2_64) :
    ∀ (qv : List (Nat × bin192.E)),
      wordTrue wTable (bankTerms192 indices qv) = evalTermsVal (padsOfTable indices wTable) 0 qv
  | [] => rfl
  | (slot, coeff) :: qv => by
    have hstep : bankTerms192 indices ((slot, coeff) :: qv) =
        [(indices.getD (3 * slot) 0, coeff * bin192.limb 0 1),
         (indices.getD (3 * slot + 1) 0, coeff * bin192.limb 1 1),
         (indices.getD (3 * slot + 2) 0, coeff * bin192.limb 2 1)] ++ bankTerms192 indices qv := rfl
    rw [hstep]
    unfold wordTrue
    rw [List.foldl_append, wordTrue_foldl, wordTrue_bankTerms indices wTable qv]
    simp only [List.foldl_cons, List.foldl_nil]
    have hmul : (((0 : bin192.E) + coeff * bin192.limb 0 1 * ofLimb0 (wTable (indices.getD (3 * slot) 0))) +
        coeff * bin192.limb 1 1 * ofLimb0 (wTable (indices.getD (3 * slot + 1) 0))) +
        coeff * bin192.limb 2 1 * ofLimb0 (wTable (indices.getD (3 * slot + 2) 0)) =
        coeff * padsOfTable indices wTable slot := by
      unfold padsOfTable
      rw [← limb192_ofLimb0]
      grind
    show ((((0 : bin192.E) + coeff * bin192.limb 0 1 * ofLimb0 (wTable (indices.getD (3 * slot) 0))) +
        coeff * bin192.limb 1 1 * ofLimb0 (wTable (indices.getD (3 * slot + 1) 0))) +
        coeff * bin192.limb 2 1 * ofLimb0 (wTable (indices.getD (3 * slot + 2) 0))) +
        evalTermsVal (padsOfTable indices wTable) 0 qv =
      evalTermsVal (padsOfTable indices wTable) (0 + coeff * padsOfTable indices wTable slot) qv
    rw [hmul, evalTermsVal_start (padsOfTable indices wTable) qv (0 + coeff * padsOfTable indices wTable slot)]
    grind

/-- **If a committed word table satisfies the folded bank's word claim (`wordTrue = qc`), then the
folded bank query vanishes at the table's committed pads.** -/
theorem hid_zero_of_wordTrue {S : Streams} {s : St bin192} {q : H} {f : Pads bin192 → bin192.E}
    (hq : Hid S s q f) (indices : Array Nat) (wTable : Nat → GF2_64)
    (hw : wordTrue wTable (bankTerms192 indices (hVal S s q).2) = (hVal S s q).1) :
    f (padsOfTable indices wTable) = 0 := by
  rw [← hVal_eq S s hq (padsOfTable indices wTable), ← wordTrue_bankTerms indices wTable, hw]
  exact bin192.add_self _

private theorem sub192 (a b : bin192.E) : CommRingOps.sub a b = a + b :=
  Dsig.Spine.BinPcsVerifyEval.sub_char2 bin192.add_self a b

private theorem mle_zero_fn : ∀ (r : List bin192.E), mle r (fun _ => (0 : bin192.E)) = 0
  | [] => rfl
  | r0 :: rs => by
    simp only [mle, mle_zero_fn rs, sub192]
    show (0 : bin192.E) + r0 * (0 + 0) = 0
    grind

private theorem mle_add_fn : ∀ (r : List bin192.E) (f g : List Bool → bin192.E),
    mle r (fun bs => f bs + g bs) = mle r f + mle r g
  | [], _, _ => rfl
  | r0 :: rs, f, g => by
    simp only [mle, mle_add_fn rs, sub192]
    show (mle rs (fun bs => f (false :: bs)) + mle rs (fun bs => g (false :: bs))) +
        r0 * ((mle rs (fun bs => f (true :: bs)) + mle rs (fun bs => g (true :: bs))) +
              (mle rs (fun bs => f (false :: bs)) + mle rs (fun bs => g (false :: bs)))) =
      (mle rs (fun bs => f (false :: bs)) + r0 * (mle rs (fun bs => f (true :: bs)) + mle rs (fun bs => f (false :: bs)))) +
      (mle rs (fun bs => g (false :: bs)) + r0 * (mle rs (fun bs => g (true :: bs)) + mle rs (fun bs => g (false :: bs))))
    grind

private theorem mle_point : ∀ (r : List bin192.E) (idx : Nat) (c : bin192.E), idx < 2 ^ r.length →
    mle r (fun bs => if bitsNat bs = idx then c else 0) = c * prodL (facs idx r 0)
  | [], idx, c, h => by
    have h0 : idx = 0 := by simpa using h
    subst h0
    show (if bitsNat [] = 0 then c else 0) = c * 1
    simp only [bitsNat, ↓reduceIte]; grind
  | r0 :: rs, idx, c, h => by
    have hlt : idx / 2 < 2 ^ rs.length := by simp [Nat.pow_succ] at h; omega
    simp only [mle, sub192, facs, facs_shift]
    cases hb : idx.testBit 0
    · have hev : idx % 2 = 0 := by
        rw [Nat.testBit_zero, decide_eq_false_iff_not] at hb; omega
      have hf : ∀ bs, (bitsNat (false :: bs) = idx) ↔ (bitsNat bs = idx / 2) := fun bs => by
        change (0 + 2 * bitsNat bs = idx) ↔ (bitsNat bs = idx / 2); omega
      have ht : ∀ bs, ¬ (bitsNat (true :: bs) = idx) := fun bs h1 => by
        change 1 + 2 * bitsNat bs = idx at h1; omega
      have ef : (fun bs => if bitsNat (false :: bs) = idx then c else (0 : bin192.E)) =
          (fun bs => if bitsNat bs = idx / 2 then c else 0) := funext fun bs => by simp [hf bs]
      have et : (fun bs => if bitsNat (true :: bs) = idx then c else (0 : bin192.E)) =
          (fun _ => 0) := funext fun bs => by simp [ht bs]
      rw [ef, et, mle_point rs (idx / 2) c hlt, mle_zero_fn rs]
      show (c * prodL (facs (idx / 2) rs 0)) + r0 * (0 + c * prodL (facs (idx / 2) rs 0)) =
        c * ((1 + r0) * prodL (facs (idx / 2) rs 0))
      grind
    · have hodd : idx % 2 = 1 := by
        rw [Nat.testBit_zero, decide_eq_true_eq] at hb; exact hb
      have hf : ∀ bs, ¬ (bitsNat (false :: bs) = idx) := fun bs h1 => by
        change 0 + 2 * bitsNat bs = idx at h1; omega
      have ht : ∀ bs, (bitsNat (true :: bs) = idx) ↔ (bitsNat bs = idx / 2) := fun bs => by
        change (1 + 2 * bitsNat bs = idx) ↔ (bitsNat bs = idx / 2); omega
      have ef : (fun bs => if bitsNat (false :: bs) = idx then c else (0 : bin192.E)) =
          (fun _ => 0) := funext fun bs => by simp [hf bs]
      have et : (fun bs => if bitsNat (true :: bs) = idx then c else (0 : bin192.E)) =
          (fun bs => if bitsNat bs = idx / 2 then c else 0) := funext fun bs => by simp [ht bs]
      rw [ef, et, mle_zero_fn rs, mle_point rs (idx / 2) c hlt]
      show (0 : bin192.E) + r0 * (c * prodL (facs (idx / 2) rs 0) + 0) =
        c * (r0 * prodL (facs (idx / 2) rs 0))
      grind

/-- The sparse coefficient at code word `y` in `ts : List (Nat × bin192.E)`. -/
def sparseAt (ts : List (Nat × bin192.E)) (y : Nat) : bin192.E :=
  ts.foldl (fun acc t => if t.1 = y then acc + t.2 else acc) 0

private theorem sparseAt_foldl (y : Nat) : ∀ (ts : List (Nat × bin192.E)) (acc : bin192.E),
    ts.foldl (fun a t => if t.1 = y then a + t.2 else a) acc = acc + sparseAt ts y
  | [], acc => by show acc = acc + 0; grind
  | t :: ts, acc => by
    show ts.foldl (fun a t => if t.1 = y then a + t.2 else a) (if t.1 = y then acc + t.2 else acc) =
      acc + ts.foldl (fun a t => if t.1 = y then a + t.2 else a) (if t.1 = y then 0 + t.2 else 0)
    by_cases h : t.1 = y
    · simp only [h, ↓reduceIte]
      rw [sparseAt_foldl y ts, sparseAt_foldl y ts (0 + t.2)]
      grind
    · simp only [h, ↓reduceIte]
      rw [sparseAt_foldl y ts]
      rfl

private theorem sparseAt_cons (t : Nat × bin192.E) (ts : List (Nat × bin192.E)) (y : Nat) :
    sparseAt (t :: ts) y = (if t.1 = y then t.2 else 0) + sparseAt ts y := by
  show ts.foldl (fun a t => if t.1 = y then a + t.2 else a) (if t.1 = y then 0 + t.2 else 0) = _
  by_cases h : t.1 = y
  · simp only [h, ↓reduceIte]; rw [sparseAt_foldl]; grind
  · simp only [h, ↓reduceIte]; show sparseAt ts y = 0 + sparseAt ts y; grind

private theorem sparseAt_append (ts us : List (Nat × bin192.E)) (y : Nat) :
    sparseAt (ts ++ us) y = sparseAt ts y + sparseAt us y := by
  induction ts with
  | nil => show sparseAt us y = 0 + sparseAt us y; grind
  | cons t ts ih => rw [List.cons_append, sparseAt_cons, sparseAt_cons, ih]; grind

private theorem mle_sparseAt (r : List bin192.E) : ∀ (ts : List (Nat × bin192.E)),
    (∀ t ∈ ts, t.1 < 2 ^ r.length) →
    mle r (fun bs => sparseAt ts (bitsNat bs)) = ts.foldl (fun acc t => acc + t.2 * prodL (facs t.1 r 0)) 0
  | [], _ => mle_zero_fn r
  | t :: ts, ht => by
    have h1 : (fun bs => sparseAt (t :: ts) (bitsNat bs)) =
        (fun bs => (if bitsNat bs = t.1 then t.2 else 0) + sparseAt ts (bitsNat bs)) :=
      funext fun bs => by rw [sparseAt_cons]; simp [eq_comm]
    rw [h1, mle_add_fn, mle_point r t.1 t.2 (ht t List.mem_cons_self),
      mle_sparseAt r ts (fun u hu => ht u (List.mem_cons_of_mem _ hu))]
    simp only [List.foldl_cons]
    have hfold : ∀ (us : List (Nat × bin192.E)) (acc : bin192.E),
        us.foldl (fun a u => a + u.2 * prodL (facs u.1 r 0)) acc =
          acc + us.foldl (fun a u => a + u.2 * prodL (facs u.1 r 0)) 0 := by
      intro us
      induction us with
      | nil => intro acc; show acc = acc + 0; grind
      | cons u us ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih, ih (0 + _)]
        grind
    rw [hfold ts (0 + t.2 * prodL (facs t.1 r 0))]
    grind

private theorem slotWeight192_expand (indices : Array Nat) (r : List bin192.E) (slot : Nat) :
    slotWeight192 indices r slot =
      ((0 : bin192.E) + bin192.limb 0 1 * prodL (facs (indices.getD (3 * slot) 0) r 0)) +
        bin192.limb 1 1 * prodL (facs (indices.getD (3 * slot + 1) 0) r 0) +
        bin192.limb 2 1 * prodL (facs (indices.getD (3 * slot + 2) 0) r 0) := rfl

/-- **The mask-bank weight `bankWeightVal` equals the multilinear extension of `bankTerms192` at `r`.** -/
theorem bankWeight_eq_mle (indices : Array Nat) (qv : List (Nat × bin192.E)) (r : List bin192.E)
    (hb : ∀ slot coeff, (slot, coeff) ∈ qv → ∀ i < 3, indices.getD (3 * slot + i) 0 < 2 ^ r.length) :
    bankWeightVal indices qv r = mle r (fun bs => sparseAt (bankTerms192 indices qv) (bitsNat bs)) := by
  induction qv with
  | nil =>
    show (0 : bin192.E) = mle r (fun _ => 0)
    exact (mle_zero_fn r).symm
  | cons p qv ih =>
    obtain ⟨slot, coeff⟩ := p
    have h0 := hb slot coeff List.mem_cons_self 0 (by decide)
    have h1 := hb slot coeff List.mem_cons_self 1 (by decide)
    have h2 := hb slot coeff List.mem_cons_self 2 (by decide)
    have hrest : ∀ s c, (s, c) ∈ qv → ∀ i < 3, indices.getD (3 * s + i) 0 < 2 ^ r.length :=
      fun s c hsc => hb s c (List.mem_cons_of_mem _ hsc)
    have hstep : bankTerms192 indices ((slot, coeff) :: qv) =
        [(indices.getD (3 * slot) 0, coeff * bin192.limb 0 1),
         (indices.getD (3 * slot + 1) 0, coeff * bin192.limb 1 1),
         (indices.getD (3 * slot + 2) 0, coeff * bin192.limb 2 1)] ++ bankTerms192 indices qv := rfl
    rw [hstep]
    have hfn : (fun bs => sparseAt _ (bitsNat bs)) =
        (fun bs => sparseAt [(indices.getD (3 * slot) 0, coeff * bin192.limb 0 1),
          (indices.getD (3 * slot + 1) 0, coeff * bin192.limb 1 1),
          (indices.getD (3 * slot + 2) 0, coeff * bin192.limb 2 1)] (bitsNat bs) +
          sparseAt (bankTerms192 indices qv) (bitsNat bs)) :=
      funext fun bs => sparseAt_append _ _ (bitsNat bs)
    rw [hfn, mle_add_fn, ← ih hrest, mle_sparseAt r _ (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> assumption)]
    unfold bankWeightVal
    rw [List.map_cons, sumE]
    dsimp only
    rw [List.foldr_cons, slotWeight192_expand]
    simp only [List.foldl_cons, List.foldl_nil]
    show coeff * (((0 : bin192.E) + bin192.limb 0 1 * prodL (facs (indices.getD (3 * slot) 0) r 0)) +
        bin192.limb 1 1 * prodL (facs (indices.getD (3 * slot + 1) 0) r 0) +
        bin192.limb 2 1 * prodL (facs (indices.getD (3 * slot + 2) 0) r 0)) + sumE _ =
      ((((0 : bin192.E) + coeff * bin192.limb 0 1 * prodL (facs (indices.getD (3 * slot) 0) r 0)) +
        coeff * bin192.limb 1 1 * prodL (facs (indices.getD (3 * slot + 1) 0) r 0)) +
        coeff * bin192.limb 2 1 * prodL (facs (indices.getD (3 * slot + 2) 0) r 0)) + sumE _
    grind

private theorem bankTerms_step (indices : Array Nat) {t : TransparentWiring.Halves} {r : List bin192.E}
    (hh : t.h = r.length / 2) {s : St bin192} (hs : Inv S s)
    (hlo : HoldsL S s t.lo (eqTabL (r.take t.h)))
    (hhi : HoldsL S s t.hi (eqTabL (r.drop t.h)))
    {slot : Nat} {coeff : V} {cv : bin192.E} (hcoeff : Holds S s coeff cv)
    (hb : ∀ i < 3, indices.getD (3 * slot + i) 0 < 2 ^ r.length) :
    Spec S s (do
      let ws ← (List.range 3).mapM fun i => do
        let x ← t.at (indices.getD (3 * slot + i) 0)
        return (x, bin192.limb i 1)
      mul coeff (← lin 0 ws)) True (Val S s (cv * slotWeight192 indices r slot)) := by
  have hws : Spec S s ((List.range 3).mapM fun i => do
      let x ← t.at (indices.getD (3 * slot + i) 0)
      return (x, bin192.limb i 1)) True
      (fun ws s' => ∃ x0 x1 x2, ws = [(x0, bin192.limb 0 1), (x1, bin192.limb 1 1), (x2, bin192.limb 2 1)] ∧
        HoldsL S s' [x0, x1, x2]
          [prodL (facs (indices.getD (3 * slot) 0) r 0),
           prodL (facs (indices.getD (3 * slot + 1) 0) r 0),
           prodL (facs (indices.getD (3 * slot + 2) 0) r 0)] ∧ Same s s') := by
    have hr3 : List.range 3 = [0, 1, 2] := rfl
    rw [hr3, List.mapM_cons, List.mapM_cons, List.mapM_cons, List.mapM_nil]
    refine Spec.bindT (Q₁ := fun p s1 => p.2 = bin192.limb 0 1 ∧
        Holds S s1 p.1 (prodL (facs (indices.getD (3 * slot) 0) r 0)) ∧ Same s s1) ?_ ?_
    · refine Spec.bindT (halvesAt_spec hs hh hlo hhi (hb 0 (by decide))) ?_
      rintro x0 s1 hE1 ⟨hx0, c1, e1⟩
      exact Spec.pure hE1.inv _ ⟨rfl, hx0, c1, e1⟩
    rintro ⟨x0, _⟩ s1 hE1 ⟨rfl, hx0, c1, e1⟩
    refine Spec.bindT (Q₁ := fun ws s' => ∃ x1 x2, ws = [(x1, bin192.limb 1 1), (x2, bin192.limb 2 1)] ∧
        HoldsL S s' [x1, x2]
          [prodL (facs (indices.getD (3 * slot + 1) 0) r 0),
           prodL (facs (indices.getD (3 * slot + 2) 0) r 0)] ∧ Same s1 s') ?_ ?_
    · refine Spec.bindT (Q₁ := fun p s2 => p.2 = bin192.limb 1 1 ∧
          Holds S s2 p.1 (prodL (facs (indices.getD (3 * slot + 1) 0) r 0)) ∧ Same s1 s2) ?_ ?_
      · refine Spec.bindT (halvesAt_spec hE1.inv hh (HoldsL.mono hE1 hlo) (HoldsL.mono hE1 hhi) (hb 1 (by decide))) ?_
        rintro x1 s2 hE2 ⟨hx1, c2, e2⟩
        exact Spec.pure hE2.inv _ ⟨rfl, hx1, c2, e2⟩
      rintro ⟨x1, _⟩ s2 hE2 ⟨rfl, hx1, c2, e2⟩
      refine Spec.bindT (Q₁ := fun ws s' => ∃ x2, ws = [(x2, bin192.limb 2 1)] ∧
          Holds S s' x2 (prodL (facs (indices.getD (3 * slot + 2) 0) r 0)) ∧ Same s2 s') ?_ ?_
      · refine Spec.bindT (Q₁ := fun p s3 => p.2 = bin192.limb 2 1 ∧
            Holds S s3 p.1 (prodL (facs (indices.getD (3 * slot + 2) 0) r 0)) ∧ Same s2 s3) ?_ ?_
        · refine Spec.bindT (halvesAt_spec hE2.inv hh (HoldsL.mono hE2 (HoldsL.mono hE1 hlo))
            (HoldsL.mono hE2 (HoldsL.mono hE1 hhi)) (hb 2 (by decide))) ?_
          rintro x2 s3 hE3 ⟨hx2, c3, e3⟩
          exact Spec.pure hE3.inv _ ⟨rfl, hx2, c3, e3⟩
        rintro ⟨x2, _⟩ s3 hE3 ⟨rfl, hx2, c3, e3⟩
        refine Spec.bindT (Q₁ := fun ws s4 => ws = [] ∧ Same s3 s4)
          (Spec.pure hE3.inv ([] : List (V × bin192.E)) ⟨rfl, rfl, rfl⟩) ?_
        rintro _ s4 hE4 ⟨rfl, c4, e4⟩
        exact Spec.pure hE4.inv _ ⟨x2, rfl, hx2.mono hE4, c4.trans c3, e4.trans e3⟩
      rintro _ s3 hE3 ⟨x2, rfl, hx2, c3, e3⟩
      exact Spec.pure hE3.inv _ ⟨x1, x2, rfl, .cons (hx1.mono hE3) (.cons hx2 .nil), c3.trans c2, e3.trans e2⟩
    rintro _ s2 hE2 ⟨x1, x2, rfl, h12, c2, e2⟩
    exact Spec.pure hE2.inv _ ⟨x0, x1, x2, rfl, .cons (hx0.mono hE2) h12, c2.trans c1, e2.trans e1⟩
  refine Spec.bindT hws ?_
  rintro _ s1 hE1 ⟨x0, x1, x2, rfl, hps, c1, e1⟩
  have hlin : Spec S s1 (lin 0 [(x0, bin192.limb 0 1), (x1, bin192.limb 1 1), (x2, bin192.limb 2 1)]) True
      (Val S s1 (slotWeight192 indices r slot)) :=
    lin_zip_spec hE1.inv [x0, x1, x2]
      [prodL (facs (indices.getD (3 * slot) 0) r 0),
       prodL (facs (indices.getD (3 * slot + 1) 0) r 0),
       prodL (facs (indices.getD (3 * slot + 2) 0) r 0)]
      [bin192.limb 0 1, bin192.limb 1 1, bin192.limb 2 1] 0 hps
  refine Spec.bindT hlin ?_
  rintro w s2 hE2 ⟨hw, c2, e2⟩
  refine (mul_spec hE2.inv ((hcoeff.mono hE1).mono hE2) hw).conseq Iff.rfl fun v s3 _ hq =>
    ⟨hq.1, by rw [hq.2.1, c2, c1], by rw [hq.2.2, e2, e1]⟩

private theorem bankTerms_loop (indices : Array Nat) {t : TransparentWiring.Halves} {r : List bin192.E}
    (hh : t.h = r.length / 2) :
    ∀ (ts : List (Nat × V)) (qv : List (Nat × bin192.E)) (s : St bin192),
      Inv S s →
      HoldsL S s t.lo (eqTabL (r.take t.h)) →
      HoldsL S s t.hi (eqTabL (r.drop t.h)) →
      All₂ (fun (a : Nat × V) (b : Nat × bin192.E) => a.1 = b.1 ∧ Holds S s a.2 b.2) ts qv →
      (∀ p ∈ qv, ∀ i < 3, indices.getD (3 * p.1 + i) 0 < 2 ^ r.length) →
      Spec S s (ts.mapM fun (slot, coeff) => do
        let ws ← (List.range 3).mapM fun i => do
          let x ← t.at (indices.getD (3 * slot + i) 0)
          return (x, bin192.limb i 1)
        mul coeff (← lin 0 ws)) True
        (fun vs s' => HoldsL S s' vs (qv.map fun (slot, coeff) => coeff * slotWeight192 indices r slot) ∧ Same s s')
  | [], _, s, hs, _, _, hq, _ => by
    cases hq
    rw [List.mapM_nil]
    exact Spec.pure hs [] ⟨.nil, rfl, rfl⟩
  | (slot, coeff) :: ts, _, s, hs, hlo, hhi, hq, hb => by
    cases hq with | cons h1 hrest =>
    rename_i p1 qv'
    obtain ⟨eslot, hcoeff⟩ := h1
    dsimp only at eslot hcoeff
    subst eslot
    rw [List.mapM_cons]
    refine Spec.bindT (bankTerms_step indices hh hs hlo hhi hcoeff (hb p1 List.mem_cons_self)) ?_
    rintro v s1 hE1 ⟨hv, c1, e1⟩
    refine Spec.bindT (bankTerms_loop indices hh ts qv' s1 hE1.inv (HoldsL.mono hE1 hlo) (HoldsL.mono hE1 hhi)
      (hrest.imp fun _ _ h => ⟨h.1, h.2.mono hE1⟩) (fun p hp => hb p (List.mem_cons_of_mem _ hp))) ?_
    rintro vs s2 hE2 ⟨hvs, c2, e2⟩
    exact Spec.pure hE2.inv (v :: vs) ⟨.cons (hv.mono hE2) hvs, c2.trans c1, e2.trans e1⟩

/-- **`TransparentHiding.bankWeight` computes `bankWeightVal`.** -/
theorem bankWeight_spec (indices : Array Nat) {s : St bin192} (hs : Inv S s) {q : H} {f : Pads bin192 → bin192.E}
    (hq : Hid S s q f) {rs : List V} {r : List bin192.E} (hr : HoldsL S s rs r)
    (hb : ∀ p ∈ q.terms, ∀ i < 3, indices.getD (3 * p.1 + i) 0 < 2 ^ r.length) :
    Spec S s (bankWeight indices q rs) True (Val S s (bankWeightVal indices (hVal S s q).2 r)) := by
  unfold bankWeight
  refine Spec.bindT (halves_spec hs hr) ?_
  rintro t s1 hE1 ⟨hh, hlo, hhi, c1, e1⟩
  have hall : All₂ (fun (a : Nat × V) (b : Nat × bin192.E) => a.1 = b.1 ∧ Holds S s1 a.2 b.2)
      q.terms (hVal S s q).2 := by
    unfold hVal; dsimp only
    have h := hq.terms
    have hE := hE1
    generalize q.terms = ts at h ⊢
    induction ts with
    | nil => exact .nil
    | cons p ts ih =>
      refine .cons ⟨rfl, ?_⟩ (ih fun u hu => h u (List.mem_cons_of_mem _ hu))
      have hp : Holds S s p.2 ((den S s).x p.2) := ⟨h p List.mem_cons_self, rfl⟩
      exact hp.mono hE
  have hb' : ∀ p ∈ (hVal S s q).2, ∀ i < 3, indices.getD (3 * p.1 + i) 0 < 2 ^ r.length := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
    exact hb u hu
  refine Spec.bindT (bankTerms_loop indices hh q.terms (hVal S s q).2 s1 hE1.inv hlo hhi hall hb') ?_
  rintro vs s2 hE2 ⟨hvs, c2, e2⟩
  refine (TransparentOpeningWeight.sum_spec hE2.inv hvs).conseq Iff.rfl fun v s3 _ hq' => ?_
  exact ⟨hq'.1, by rw [hq'.2.1, c2, c1], by rw [hq'.2.2, e2, e1]⟩

end Bank

/-! ## 2. Public-word bit decompositions and context padding -/

section PublicBits

variable {S : Streams}

/-- The values read from stream 2 by `wordBits index width`. -/
def wordBitsVals (S : Streams) (index width : Nat) : List bin192.E :=
  (List.range width).map fun i => extAt S 2 (4 * (index + i))

/-- Every value read by `wordBits index width` is Boolean (`b = b * b`). -/
def WordBitsOk (S : Streams) (index width : Nat) : Prop :=
  ∀ i < width, (extAt S 2 (4 * (index + i)) : bin192.E) = extAt S 2 (4 * (index + i)) * extAt S 2 (4 * (index + i))

theorem wordBits_spec (index width : Nat) {s : St bin192} (hs : Inv S s) :
    Spec S s (wordBits (F := bin192) index width) (WordBitsOk S index width)
      (fun bs s' => HoldsL S s' bs (wordBitsVals S index width) ∧ Same s s') := by
  unfold wordBits wordBitsVals
  refine (Spec.mapM _ (List.range width)
    (fun i b s' => Holds S s' b (extAt S 2 (4 * (index + i))))
    (fun _ s' => Same s s')
    (fun i => (extAt S 2 (4 * (index + i)) : bin192.E) = extAt S 2 (4 * (index + i)) * extAt S 2 (4 * (index + i)))
    (fun _ _ _ _ _ hE hb => hb.mono hE) ?_ s hs ⟨rfl, rfl⟩).conseq ?_ ?_
  · rintro i hi s1 h1 ⟨c1, e1⟩
    have hi' : (List.range width)[i] = i := List.getElem_range hi
    rw [hi']
    refine Spec.bindT (value_spec h1 (op := .input 2 (4 * (index + i))) rfl) ?_
    rintro b s2 hE2 ⟨hb, c2, e2⟩
    refine Spec.bindT (mul_spec hE2.inv hb hb) ?_
    rintro q s3 hE3 ⟨hq, c3, e3⟩
    refine (Spec.bind (assertEq_spec hE3.inv (hb.mono hE3) hq) fun _ s4 hE4 ⟨c4, e4⟩ =>
      Spec.pure hE4.inv b ⟨(hb.mono hE3).mono hE4, by rw [c4, c3, c2, c1], by rw [e4, e3, e2, e1]⟩).conseq
      (by simp) fun _ _ _ h => h
  · constructor
    · intro h i hi; exact h i (by simpa using hi)
    · intro h i hi; exact h i (by simpa using hi)
  · rintro bs s' _ ⟨hl, hP, hI⟩
    rw [List.length_range] at hl
    exact ⟨hl ▸ All₂.of_index bs _ hP, hI⟩

/-- The linear equation `checkPacked off parts fixed` enforces on stream 0 word `off`. -/
def PackedOk (S : Streams) (off : Nat) (parts : List (List bin192.E)) (fixed : bin192.E) : Prop :=
  (parts.zipIdx.flatMap fun (bits, l) => bits.zipIdx.map fun (b, i) => (b, bin192.limb l (2 ^ i))).foldl
    (fun acc t => acc + t.2 * t.1) (fixed + 1 * extAt S 0 off) = 0

private theorem lin_checkPacked_foldl (val : V → bin192.E) :
    ∀ (ts : List (V × bin192.E)) (vs : List (bin192.E × bin192.E)) (c : bin192.E),
      All₂ (fun (a : V × bin192.E) (b : bin192.E × bin192.E) => val a.1 = b.1 ∧ a.2 = b.2) ts vs →
      ts.foldl (fun acc t => acc + t.2 * val t.1) c = vs.foldl (fun acc t => acc + t.2 * t.1) c
  | [], _, _, h => by cases h; rfl
  | _ :: ts, _, c, h => by
    cases h with | cons h1 hrest =>
    simp only [List.foldl_cons, h1.1, h1.2]
    exact lin_checkPacked_foldl val ts _ _ hrest

theorem checkPacked_spec (off : Nat) {parts : List (List V)} {partVals : List (List bin192.E)} (fixed : bin192.E)
    {s : St bin192} (hs : Inv S s) (hp : All₂ (HoldsL S s) parts partVals) :
    Spec S s (checkPacked (F := bin192) off parts fixed) (PackedOk S off partVals fixed) (fun _ s' => Same s s') := by
  unfold checkPacked
  refine Spec.bindT (value_spec hs (op := .input 0 off) rfl) ?_
  rintro x s1 hE1 ⟨hx, c1, e1⟩
  let ts := parts.zipIdx.flatMap fun (bits, l) => bits.zipIdx.map fun (b, i) => (b, bin192.limb l (2 ^ i))
  let vs := partVals.zipIdx.flatMap fun (bits, l) => bits.zipIdx.map fun (b, i) => (b, bin192.limb l (2 ^ i))
  have hall : All₂ (fun (a : V × bin192.E) (b : bin192.E × bin192.E) => (den S s1).x a.1 = b.1 ∧ a.2 = b.2) ts vs ∧
      ∀ t ∈ ts, Holds S s1 t.1 ((den S s1).x t.1) := by
    have hp1 : All₂ (HoldsL S s1) parts partVals := hp.imp fun _ _ h => HoldsL.mono hE1 h
    suffices ∀ (k : Nat) (ps : List (List V)) (qs : List (List bin192.E)), All₂ (HoldsL S s1) ps qs →
        All₂ (fun (a : V × bin192.E) (b : bin192.E × bin192.E) => (den S s1).x a.1 = b.1 ∧ a.2 = b.2)
          ((ps.zipIdx k).flatMap fun (bits, l) => bits.zipIdx.map fun (b, i) => (b, bin192.limb l (2 ^ i)))
          ((qs.zipIdx k).flatMap fun (bits, l) => bits.zipIdx.map fun (b, i) => (b, bin192.limb l (2 ^ i))) ∧
        ∀ t ∈ ((ps.zipIdx k).flatMap fun (bits, l) => bits.zipIdx.map fun (b, i) => (b, bin192.limb l (2 ^ i))),
          Holds S s1 t.1 ((den S s1).x t.1) from this 0 parts partVals hp1
    intro k ps qs hpq
    induction hpq generalizing k with
    | nil => exact ⟨.nil, fun _ h => nomatch h⟩
    | cons h1 hrest ih =>
      rename_i bs bvs ps' qs'
      have hinner : ∀ (j : Nat) (xs : List V) (ys : List bin192.E), HoldsL S s1 xs ys →
          All₂ (fun (a : V × bin192.E) (b : bin192.E × bin192.E) => (den S s1).x a.1 = b.1 ∧ a.2 = b.2)
            ((xs.zipIdx j).map fun (b, i) => (b, bin192.limb k (2 ^ i)))
            ((ys.zipIdx j).map fun (b, i) => (b, bin192.limb k (2 ^ i))) ∧
          ∀ t ∈ ((xs.zipIdx j).map fun (b, i) => (b, bin192.limb k (2 ^ i))), Holds S s1 t.1 ((den S s1).x t.1) := by
        intro j xs ys hxy
        induction hxy generalizing j with
        | nil => exact ⟨.nil, fun _ h => nomatch h⟩
        | cons hx hxy' ihx =>
          obtain ⟨ha, hb⟩ := ihx (j + 1)
          refine ⟨.cons ⟨hx.2, rfl⟩ ha, fun t ht => ?_⟩
          rcases List.mem_cons.1 ht with rfl | ht
          · exact ⟨hx.1, rfl⟩
          · exact hb t ht
      obtain ⟨ha1, hb1⟩ := hinner 0 bs bvs h1
      obtain ⟨ha2, hb2⟩ := ih (k + 1)
      simp only [List.zipIdx_cons, List.flatMap_cons]
      refine ⟨All₂.append ha1 ha2, fun t ht => ?_⟩
      rcases List.mem_append.1 ht with ht | ht
      · exact hb1 t ht
      · exact hb2 t ht
  refine Spec.bindT (lin_spec hE1.inv fixed ((x, 1) :: ts) (den S s1).x (fun t ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨hx.1, rfl⟩
    · exact hall.2 t ht)) ?_
  rintro v s2 hE2 ⟨hv, c2, e2⟩
  refine (assertZero_spec hE2.inv hv).conseq ?_ fun _ _ _ hq => ⟨by rw [hq.1, c2, c1], by rw [hq.2, e2, e1]⟩
  simp only [List.foldl_cons, hx.2]
  rw [lin_checkPacked_foldl (den S s1).x ts vs _ hall.1]
  rfl

/-- One packed group check inside `publicBits`. -/
def publicPackOk (S : Streams) (start n : Nat) (header : List Nat) (k : Nat) : Prop :=
  let p := min (3 * k) (n - 3)
  let pad := 3 - min 3 n
  let off := start + p - pad
  let fixed := (List.range pad).foldl (fun v i => v + bin192.limb i (header.getD (off + i) 0)) 0
  PackedOk S off (List.replicate pad [] ++ (((List.range n).map fun j => wordBitsVals S (64 * j) 64).drop p).take 3) fixed

/-- What `publicBits start n header` checks on stream 0 and stream 2. -/
def PublicBitsOk (S : Streams) (start n : Nat) (header : List Nat) : Prop :=
  (∀ j < n, WordBitsOk S (64 * j) 64) ∧ ∀ k < (n + 2) / 3, publicPackOk S start n header k

private theorem publicBits_pack_step (start n : Nat) (header : List Nat) (bits : List (List V))
    (k : Nat) {s : St bin192} (hs : Inv S s)
    (hb : All₂ (HoldsL S s) bits ((List.range n).map fun j => wordBitsVals S (64 * j) 64)) :
    let p := min (3 * k) (n - 3)
    let pad := 3 - min 3 n
    let off := start + p - pad
    let fixed := (List.range pad).foldl (fun v i => v + bin192.limb i (header.getD (off + i) 0)) 0
    Spec S s (checkPacked (F := bin192) off (List.replicate pad [] ++ (bits.drop p).take 3) fixed)
      (publicPackOk S start n header k) (fun _ s' => Same s s') := by
  have hpad : All₂ (HoldsL S s) (List.replicate (3 - min 3 n) ([] : List V))
      (List.replicate (3 - min 3 n) ([] : List bin192.E)) := by
    induction (3 - min 3 n) with
    | zero => exact .nil
    | succ m ih => exact .cons .nil ih
  have hslice := All₂.takeN 3 (All₂.dropN (min (3 * k) (n - 3)) hb)
  exact checkPacked_spec _ _ hs (All₂.append hpad hslice)

private theorem publicBits_pack_loop (start n : Nat) (header : List Nat) (bits : List (List V))
    {s : St bin192} (hs : Inv S s)
    (hb : All₂ (HoldsL S s) bits ((List.range n).map fun j => wordBitsVals S (64 * j) 64)) :
    Spec S s (for k in List.range ((n + 2) / 3) do
      let p := min (3 * k) (n - 3)
      let pad := 3 - min 3 n
      let off := start + p - pad
      let fixed := (List.range pad).foldl (fun v i => v + bin192.limb i (header.getD (off + i) 0)) 0
      checkPacked (F := bin192) off (List.replicate pad [] ++ (bits.drop p).take 3) fixed)
      (∀ k < (n + 2) / 3, publicPackOk S start n header k)
      (fun _ s' => All₂ (HoldsL S s') bits ((List.range n).map fun j => wordBitsVals S (64 * j) 64) ∧ Same s s') := by
  let body : Nat → PUnit → M (ForInStep PUnit) := fun k _ => do
    let p := min (3 * k) (n - 3)
    let pad := 3 - min 3 n
    let off := start + p - pad
    let fixed := (List.range pad).foldl (fun v i => v + bin192.limb i (header.getD (off + i) 0)) 0
    checkPacked (F := bin192) off (List.replicate pad [] ++ (bits.drop p).take 3) fixed
    pure (.yield PUnit.unit)
  refine (Spec.forIn body (List.range ((n + 2) / 3))
    (fun _ _ s' => All₂ (HoldsL S s') bits ((List.range n).map fun j => wordBitsVals S (64 * j) 64) ∧ Same s s')
    (fun k => publicPackOk S start n header k)
    (fun k hk _ s2 h2 ⟨hb2, c2, e2⟩ => by
      have hget : (List.range ((n + 2) / 3))[k] = k := List.getElem_range hk
      dsimp only [body]; rw [hget]
      refine (Spec.bind (publicBits_pack_step start n header bits k h2 hb2)
        fun _ s3 hE3 ⟨c3, e3⟩ => Spec.pure hE3.inv (ForInStep.yield PUnit.unit)
          (Q := fun r s' => ∃ g', r = ForInStep.yield g' ∧
            All₂ (HoldsL S s') bits ((List.range n).map fun j => wordBitsVals S (64 * j) 64) ∧ Same s s')
          ⟨PUnit.unit, rfl, hb2.imp fun _ _ h => HoldsL.mono hE3 h, c3.trans c2, e3.trans e2⟩).conseq
        (by simp) fun _ _ _ h => h)
    PUnit.unit s hs ⟨hb, rfl, rfl⟩).conseq (by simp) fun _ _ _ h => h

theorem publicBits_spec (start n : Nat) (header : List Nat) {s : St bin192} (hs : Inv S s) :
    Spec S s (publicBits (F := bin192) start n header) (PublicBitsOk S start n header)
      (fun bs s' => All₂ (HoldsL S s') bs ((List.range n).map fun j => wordBitsVals S (64 * j) 64) ∧ Same s s') := by
  unfold publicBits PublicBitsOk
  refine Spec.bind (c₁ := ∀ j < n, WordBitsOk S (64 * j) 64)
    (c₂ := ∀ k < (n + 2) / 3, publicPackOk S start n header k)
    (Q₁ := fun bs s' => All₂ (HoldsL S s') bs ((List.range n).map fun j => wordBitsVals S (64 * j) 64) ∧ Same s s') ?_ ?_
  · refine (Spec.mapM _ (List.range n)
      (fun j b s' => HoldsL S s' b (wordBitsVals S (64 * j) 64))
      (fun _ s' => Same s s')
      (fun j => WordBitsOk S (64 * j) 64)
      (fun _ _ _ _ _ hE hb => HoldsL.mono hE hb) ?_ s hs ⟨rfl, rfl⟩).conseq ?_ ?_
    · rintro j hj s1 h1 ⟨c1, e1⟩
      have hj' : (List.range n)[j] = j := List.getElem_range hj
      rw [hj']
      exact (wordBits_spec (64 * j) 64 h1).conseq Iff.rfl fun b s2 _ ⟨hb, c2, e2⟩ =>
        ⟨hb, c2.trans c1, e2.trans e1⟩
    · constructor
      · intro h j hj; exact h j (by simpa using hj)
      · intro h j hj; exact h j (by simpa using hj)
    · rintro bs s' _ ⟨hl, hP, hI⟩
      rw [List.length_range] at hl
      exact ⟨hl ▸ All₂.of_index bs _ hP, hI⟩
  · rintro bits s1 hE1 ⟨hbits, c1, e1⟩
    refine (Spec.bind (publicBits_pack_loop start n header bits hE1.inv hbits)
      fun _ s2 hE2 ⟨hb2, c2, e2⟩ => Spec.pure hE2.inv bits ⟨hb2, c2.trans c1, e2.trans e1⟩).conseq ?_ fun _ _ _ h => h
    exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- What `checkPadding c` checks when `c.contextBytes % 8 ≠ 0`. -/
def PaddingOk (S : Streams) (c : TransparentHiding.Circuit) : Prop :=
  if c.contextBytes % 8 = 0 then True else
    let index := c.publicWords * 64
    let rem := 8 * (c.contextBytes % 8)
    WordBitsOk S index 64 ∧ WordBitsOk S (index + 64) 64 ∧ WordBitsOk S (index + 128) rem ∧
      PackedOk S (c.context + c.contextWords - 3)
        [wordBitsVals S index 64, wordBitsVals S (index + 64) 64, wordBitsVals S (index + 128) rem] 0

theorem checkPadding_spec (c : TransparentHiding.Circuit) {s : St bin192} (hs : Inv S s) :
    Spec S s (checkPadding c) (PaddingOk S c) (fun _ s' => Same s s') := by
  unfold checkPadding PaddingOk
  by_cases hm : c.contextBytes % 8 = 0
  · simp only [hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact Spec.pure hs PUnit.unit ⟨rfl, rfl⟩
  · have hne : (c.contextBytes % 8 != 0) = true := by simp [hm]
    simp only [hm, ↓reduceIte, hne]
    refine Spec.bind (wordBits_spec (c.publicWords * 64) 64 hs) ?_
    rintro a s1 hE1 ⟨ha, c1, e1⟩
    refine Spec.bind (wordBits_spec (c.publicWords * 64 + 64) 64 hE1.inv) ?_
    rintro b s2 hE2 ⟨hb, c2, e2⟩
    refine Spec.bind (wordBits_spec (c.publicWords * 64 + 128) (8 * (c.contextBytes % 8)) hE2.inv) ?_
    rintro d s3 hE3 ⟨hd, c3, e3⟩
    have hall : All₂ (HoldsL S s3) [a, b, d]
        [wordBitsVals S (c.publicWords * 64) 64, wordBitsVals S (c.publicWords * 64 + 64) 64,
         wordBitsVals S (c.publicWords * 64 + 128) (8 * (c.contextBytes % 8))] :=
      .cons (HoldsL.mono hE3 (HoldsL.mono hE2 ha)) (.cons (HoldsL.mono hE3 hb) (.cons hd .nil))
    exact (checkPacked_spec _ 0 hE3.inv hall).conseq Iff.rfl fun _ s4 _ ⟨c4, e4⟩ =>
      ⟨by rw [c4, c3, c2, c1], by rw [e4, e3, e2, e1]⟩

/-! ### Bit-extraction consequences of `PackedOk` over `bin192` -/

private theorem bool_of_mul_self (x : bin192.E) (h : x = x * x) : ∃ b : Bool, x = bitc b := by
  have hz : x * x + x = 0 := by rw [← h]; exact bin192.add_self x
  exact bool_bitc x hz

private theorem limb_bit_sum (l : Nat) (hl : l < 3) : ∀ (bs : List Bool) (j : Nat) (acc : bin192.E),
    j + bs.length ≤ 64 →
    ((bs.map bitc).zipIdx j).foldl (fun a (t : bin192.E × Nat) => a + bin192.limb l (2 ^ t.2) * t.1) acc =
      acc + bin192.limb l (natOf bs <<< j)
  | [], j, acc, _ => by
    show acc = acc + bin192.limb l (0 <<< j)
    rw [Nat.zero_shiftLeft]
    have : (bin192.limb l 0 : bin192.E) = 0 := by
      match l, hl with | 0, _ | 1, _ | 2, _ => rfl
    rw [this]; grind
  | b :: bs, j, acc, hj => by
    simp only [List.map_cons, List.zipIdx_cons, List.foldl_cons]
    rw [limb_bit_sum l hl bs (j + 1) _ (by simp at hj; omega)]
    have hmul : (bin192.limb l (2 ^ j) : bin192.E) * bitc b = bin192.limb l (b.toNat <<< j) := by
      cases b
      · have hz : (bin192.limb l 0 : bin192.E) = 0 := by match l, hl with | 0, _ | 1, _ | 2, _ => rfl
        show bin192.limb l (2 ^ j) * 0 = bin192.limb l (0 <<< j)
        rw [Nat.zero_shiftLeft, hz]; grind
      · show bin192.limb l (2 ^ j) * 1 = bin192.limb l (1 <<< j)
        rw [Nat.shiftLeft_eq, Nat.one_mul]; grind
    have hadd : (bin192.limb l (b.toNat <<< j) : bin192.E) + bin192.limb l (natOf bs <<< (j + 1)) =
        bin192.limb l ((b.toNat ^^^ (natOf bs <<< 1)) <<< j) := by
      have hex : (b.toNat <<< j) ^^^ (natOf bs <<< (j + 1)) = (b.toNat ^^^ (natOf bs <<< 1)) <<< j := by
        rw [Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.add_comm 1 j]
      rw [← hex]
      match l, hl with
      | 0, _ => exact ofWords_add _ 0 0 _ 0 0
      | 1, _ => exact ofWords_add 0 _ 0 0 _ 0
      | 2, _ => exact ofWords_add 0 0 _ 0 0 _
    rw [hmul]
    show acc + bin192.limb l (b.toNat <<< j) + bin192.limb l (natOf bs <<< (j + 1)) =
      acc + bin192.limb l ((b.toNat ^^^ (natOf bs <<< 1)) <<< j)
    rw [← hadd]; grind

private theorem packed3_words (S : Streams) (off : Nat) (b0 b1 b2 : List Bool)
    (h0 : b0.length ≤ 64) (h1 : b1.length ≤ 64) (h2 : b2.length ≤ 64)
    (h : PackedOk S off [b0.map bitc, b1.map bitc, b2.map bitc] 0) :
    (S 0 off).toNat = natOf b0 ∧ (S 0 (off + 1)).toNat = natOf b1 ∧ (S 0 (off + 2)).toNat = natOf b2 := by
  unfold PackedOk at h
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.foldl_append, List.foldl_map] at h
  have s0 := limb_bit_sum 0 (by decide) b0 0 (0 + 1 * extAt S 0 off) (by omega)
  have s1 := limb_bit_sum 1 (by decide) b1 0 (0 + 1 * extAt S 0 off + bin192.limb 0 (natOf b0)) (by omega)
  have s2 := limb_bit_sum 2 (by decide) b2 0
    (0 + 1 * extAt S 0 off + bin192.limb 0 (natOf b0) + bin192.limb 1 (natOf b1)) (by omega)
  simp only [Nat.shiftLeft_zero] at s0 s1 s2
  rw [s0, s1, s2] at h
  have hsum : (extAt S 0 off : bin192.E) = K192.ofWords (natOf b0) (natOf b1) (natOf b2) := by
    have hcomb : (bin192.limb 0 (natOf b0) : bin192.E) + bin192.limb 1 (natOf b1) + bin192.limb 2 (natOf b2) =
        K192.ofWords (natOf b0) (natOf b1) (natOf b2) := by
      show K192.ofWords (natOf b0) 0 0 + K192.ofWords 0 (natOf b1) 0 + K192.ofWords 0 0 (natOf b2) = _
      rw [ofWords_add, ofWords_add]; simp
    have h0' : (extAt S 0 off : bin192.E) + K192.ofWords (natOf b0) (natOf b1) (natOf b2) = 0 := by
      rw [← hcomb]; grind
    have hself : (extAt S 0 off : bin192.E) + extAt S 0 off = 0 := bin192.add_self _
    have : (extAt S 0 off : bin192.E) + ((extAt S 0 off : bin192.E) + K192.ofWords (natOf b0) (natOf b1) (natOf b2)) =
        extAt S 0 off + 0 := congrArg (extAt S 0 off + ·) h0'
    grind
  rw [extAt_bin192] at hsum
  exact ofWords_inj (S 0 off).isLt (S 0 (off + 1)).isLt (S 0 (off + 2)).isLt
    (Nat.lt_of_lt_of_le (natOf_lt b0) (Nat.pow_le_pow_right (by decide) h0))
    (Nat.lt_of_lt_of_le (natOf_lt b1) (Nat.pow_le_pow_right (by decide) h1))
    (Nat.lt_of_lt_of_le (natOf_lt b2) (Nat.pow_le_pow_right (by decide) h2)) hsum

private theorem wordBits_to_bools (index width : Nat) (h : WordBitsOk S index width) :
    ∃ bs : List Bool, bs.length = width ∧ wordBitsVals S index width = bs.map bitc := by
  have go : ∀ n, n ≤ width → ∃ bs : List Bool, bs.length = n ∧
      (List.range n).map (fun i => (extAt S 2 (4 * (index + i)) : bin192.E)) = bs.map bitc := by
    intro n hn
    induction n with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ n ih =>
      obtain ⟨bs, hlen, heq⟩ := ih (by omega)
      obtain ⟨b, hb⟩ := bool_of_mul_self _ (h n (by omega))
      refine ⟨bs ++ [b], by simp [hlen], ?_⟩
      rw [List.range_succ, List.map_append, List.map_append, heq, List.map_cons, List.map_nil, List.map_cons, List.map_nil, hb]
  exact go width (Nat.le_refl _)

/-- **Any partial final context word has all unused high bytes equal to zero.** -/
theorem checkPadding_lt (c : TransparentHiding.Circuit) (hstart : 3 ≤ c.start) (h : PaddingOk S c) (hm : c.contextBytes % 8 ≠ 0) :
    (S 0 (c.context + c.contextWords - 1)).toNat < 2 ^ (8 * (c.contextBytes % 8)) := by
  unfold PaddingOk at h
  rw [ite_eq_right hm] at h
  obtain ⟨ha, hb, hd, hp⟩ := h
  obtain ⟨ba, hba, ea⟩ := wordBits_to_bools _ 64 ha
  obtain ⟨bb, hbb, eb⟩ := wordBits_to_bools _ 64 hb
  obtain ⟨bd, hbd, ed⟩ := wordBits_to_bools _ (8 * (c.contextBytes % 8)) hd
  rw [ea, eb, ed] at hp
  have hrem : 8 * (c.contextBytes % 8) ≤ 64 := by omega
  obtain ⟨-, -, hw2⟩ := packed3_words S (c.context + c.contextWords - 3) ba bb bd (by omega) (by omega) (by omega) hp
  have hpos : c.context + c.contextWords - 3 + 2 = c.context + c.contextWords - 1 := by
    unfold TransparentHiding.Circuit.context TransparentHiding.Circuit.contextWords
    have : 1 ≤ (c.contextBytes + 7) / 8 := by omega
    omega
  rw [hpos] at hw2
  rw [hw2, ← hbd]
  exact natOf_lt bd

/-- **Every public word's 64 supplied bits match the exact bits of stream 0 at `start + j`.** -/
theorem publicBits_words (start n : Nat) (header : List Nat) (hstart : 3 ≤ start)
    (hhdr : ∀ i < start, S 0 i = BitVec.ofNat 64 (header.getD i 0))
    (hhead64 : ∀ i < start, header.getD i 0 < 2 ^ 64)
    (hp : PublicBitsOk S start n header) (j : Nat) (hj : j < n) :
    wordBitsVals S (64 * j) 64 = (List.range 64).map fun b => bitc (F := bin192) ((S 0 (start + j)).toNat.testBit b) := by
  obtain ⟨hbits, hpack⟩ := hp
  have getB : ∀ m < n, ∃ bs : List Bool, bs.length = 64 ∧ wordBitsVals S (64 * m) 64 = bs.map (bitc (F := bin192)) :=
    fun m hm => wordBits_to_bools (64 * m) 64 (hbits m hm)
  have hnat : ∀ (bs : List Bool) (w : BitVec 64), bs.length = 64 → w.toNat = natOf bs →
      bs.map (bitc (F := bin192)) = (List.range 64).map fun b => bitc (F := bin192) (w.toNat.testBit b) := by
    intro bs w hl hw
    apply List.ext_getElem (by simp [hl])
    intro i _ hi
    have hi64 : i < 64 := by simpa [hl] using hi
    rw [List.getElem_map, List.getElem_map, List.getElem_range, hw, natOf_testBit,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  by_cases hn3 : 3 ≤ n
  · let k := min (j / 3) ((n - 1) / 3)
    have hk : k < (n + 2) / 3 := by omega
    have hpk := hpack k hk
    unfold publicPackOk at hpk
    dsimp only at hpk
    have hpad0 : 3 - min 3 n = 0 := by omega
    let p := min (3 * k) (n - 3)
    have hpj : p ≤ j ∧ j < p + 3 := by omega
    have hp3 : p + 3 ≤ n := by omega
    have hfixed0 : (List.range (3 - min 3 n)).foldl (fun v i => v + bin192.limb i (header.getD (start + p - (3 - min 3 n) + i) 0)) 0 = 0 := by
      rw [hpad0]; rfl
    rw [hfixed0, hpad0, Nat.sub_zero] at hpk
    have hslice : (((List.range n).map fun j => wordBitsVals S (64 * j) 64).drop p).take 3 =
        [wordBitsVals S (64 * p) 64, wordBitsVals S (64 * (p + 1)) 64, wordBitsVals S (64 * (p + 2)) 64] := by
      apply List.ext_getElem (by simp; omega)
      intro idx h1 h2
      have hidx : idx < 3 := by simpa using h2
      rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
      match idx, hidx with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    rw [List.replicate_zero, List.nil_append, hslice] at hpk
    obtain ⟨b0, hl0, e0⟩ := getB p (by omega)
    obtain ⟨b1, hl1, e1⟩ := getB (p + 1) (by omega)
    obtain ⟨b2, hl2, e2⟩ := getB (p + 2) (by omega)
    rw [e0, e1, e2] at hpk
    obtain ⟨w0, w1, w2⟩ := packed3_words S (start + p) b0 b1 b2 (by omega) (by omega) (by omega) hpk
    have hcase : j = p ∨ j = p + 1 ∨ j = p + 2 := by omega
    rcases hcase with hj0 | hj1 | hj2
    · rw [hj0, e0]; exact hnat b0 _ hl0 w0
    · rw [hj1, e1]; exact hnat b1 _ hl1 (by simpa [Nat.add_assoc] using w1)
    · rw [hj2, e2]; exact hnat b2 _ hl2 (by simpa [Nat.add_assoc] using w2)
  · have hpk := hpack 0 (by omega)
    unfold publicPackOk at hpk
    dsimp only at hpk
    have hp0 : min (3 * 0) (n - 3) = 0 := by omega
    rw [hp0, Nat.add_zero, List.drop_zero] at hpk
    have hcase : n = 1 ∨ n = 2 := by omega
    rcases hcase with hn1 | hn2
    · have hj0 : j = 0 := by omega
      rw [hj0]
      obtain ⟨b0, hl0, e0⟩ := getB 0 (by omega)
      have hpad : 3 - min 3 n = 2 := by omega
      rw [hpad] at hpk
      have htake : (((List.range n).map fun j => wordBitsVals S (64 * j) 64).take 3) = [b0.map bitc] := by
        rw [hn1]; simp [e0]
      rw [htake] at hpk
      unfold PackedOk at hpk
      simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
        List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.map_nil, List.foldl_map] at hpk
      have s2 := limb_bit_sum 2 (by decide) b0 0
        ((0 + bin192.limb 0 (header.getD (start - 2 + 0) 0) + bin192.limb 1 (header.getD (start - 2 + 1) 0)) + 1 * extAt S 0 (start - 2)) (by omega)
      simp only [Nat.shiftLeft_zero] at s2
      rw [s2] at hpk
      have hf0 : header.getD (start - 2) 0 = (S 0 (start - 2)).toNat := by
        rw [hhdr (start - 2) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hhead64 (start - 2) (by omega))]
      have hf1 : header.getD (start - 2 + 1) 0 = (S 0 (start - 2 + 1)).toNat := by
        rw [hhdr (start - 2 + 1) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hhead64 (start - 2 + 1) (by omega))]
      have hsum : (extAt S 0 (start - 2) : bin192.E) =
          K192.ofWords (S 0 (start - 2)).toNat (S 0 (start - 2 + 1)).toNat (natOf b0) := by
        have hcomb : (bin192.limb 0 (S 0 (start - 2)).toNat : bin192.E) +
            bin192.limb 1 (S 0 (start - 2 + 1)).toNat + bin192.limb 2 (natOf b0) =
            K192.ofWords (S 0 (start - 2)).toNat (S 0 (start - 2 + 1)).toNat (natOf b0) := by
          show K192.ofWords _ 0 0 + K192.ofWords 0 _ 0 + K192.ofWords 0 0 _ = _
          rw [ofWords_add, ofWords_add]; simp
        rw [Nat.add_zero, hf0, hf1] at hpk
        have h0' : (extAt S 0 (start - 2) : bin192.E) + K192.ofWords (S 0 (start - 2)).toNat (S 0 (start - 2 + 1)).toNat (natOf b0) = 0 := by
          rw [← hcomb]; grind
        have hself : (extAt S 0 (start - 2) : bin192.E) + extAt S 0 (start - 2) = 0 := bin192.add_self _
        have := congrArg (extAt S 0 (start - 2) + ·) h0'
        grind
      rw [extAt_bin192] at hsum
      obtain ⟨-, -, hw2⟩ := ofWords_inj (S 0 (start - 2)).isLt (S 0 (start - 2 + 1)).isLt (S 0 (start - 2 + 2)).isLt
        (S 0 (start - 2)).isLt (S 0 (start - 2 + 1)).isLt
        (Nat.lt_of_lt_of_le (natOf_lt b0) (Nat.pow_le_pow_right (by decide) (by omega))) hsum
      rw [e0]; exact hnat b0 _ hl0 (by rwa [show start - 2 + 2 = start + 0 by omega] at hw2)
    · obtain ⟨b0, hl0, e0⟩ := getB 0 (by omega)
      obtain ⟨b1, hl1, e1⟩ := getB 1 (by omega)
      have hpad : 3 - min 3 n = 1 := by omega
      rw [hpad] at hpk
      have htake : (((List.range n).map fun j => wordBitsVals S (64 * j) 64).take 3) = [b0.map bitc, b1.map bitc] := by
        rw [hn2, show List.range 2 = [0, 1] from rfl]; simp [e0, e1]
      rw [htake] at hpk
      unfold PackedOk at hpk
      simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
        List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.range_succ, List.range_zero, List.foldl_cons, List.foldl_nil, List.map_nil, List.foldl_append, List.foldl_map] at hpk
      have s1 := limb_bit_sum 1 (by decide) b0 0
        ((0 + bin192.limb 0 (header.getD (start - 1 + 0) 0)) + 1 * extAt S 0 (start - 1)) (by omega)
      have s2 := limb_bit_sum 2 (by decide) b1 0
        ((0 + bin192.limb 0 (header.getD (start - 1 + 0) 0)) + 1 * extAt S 0 (start - 1) + bin192.limb 1 (natOf b0)) (by omega)
      simp only [Nat.shiftLeft_zero] at s1 s2
      rw [s1, s2] at hpk
      have hf0 : header.getD (start - 1) 0 = (S 0 (start - 1)).toNat := by
        rw [hhdr (start - 1) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hhead64 (start - 1) (by omega))]
      have hsum : (extAt S 0 (start - 1) : bin192.E) =
          K192.ofWords (S 0 (start - 1)).toNat (natOf b0) (natOf b1) := by
        have hcomb : (bin192.limb 0 (S 0 (start - 1)).toNat : bin192.E) +
            bin192.limb 1 (natOf b0) + bin192.limb 2 (natOf b1) =
            K192.ofWords (S 0 (start - 1)).toNat (natOf b0) (natOf b1) := by
          show K192.ofWords _ 0 0 + K192.ofWords 0 _ 0 + K192.ofWords 0 0 _ = _
          rw [ofWords_add, ofWords_add]; simp
        rw [Nat.add_zero, hf0] at hpk
        have h0' : (extAt S 0 (start - 1) : bin192.E) + K192.ofWords (S 0 (start - 1)).toNat (natOf b0) (natOf b1) = 0 := by
          rw [← hcomb]; grind
        have hself : (extAt S 0 (start - 1) : bin192.E) + extAt S 0 (start - 1) = 0 := bin192.add_self _
        have := congrArg (extAt S 0 (start - 1) + ·) h0'
        grind
      rw [extAt_bin192] at hsum
      obtain ⟨-, hw1, hw2⟩ := ofWords_inj (S 0 (start - 1)).isLt (S 0 (start - 1 + 1)).isLt (S 0 (start - 1 + 2)).isLt
        (S 0 (start - 1)).isLt
        (Nat.lt_of_lt_of_le (natOf_lt b0) (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.lt_of_lt_of_le (natOf_lt b1) (Nat.pow_le_pow_right (by decide) (by omega))) hsum
      have hjc : j = 0 ∨ j = 1 := by omega
      rcases hjc with hj0 | hj1
      · rw [hj0, e0]; exact hnat b0 _ hl0 (by rwa [show start - 1 + 1 = start + 0 by omega] at hw1)
      · rw [hj1, e1]; exact hnat b1 _ hl1 (by rwa [show start - 1 + 2 = start + 1 by omega] at hw2)

end PublicBits

/-! ## 3. `grindHigh` and full PoW grinding check -/

section Grind

variable {S : Streams}

/-- The degree-4 polynomial vanishing on `{0, Y, Y², Y + Y²}` (elements with limb 0 = 0). -/
def grindPoly (x : bin192.E) : bin192.E :=
  let y := bin192.limb 1 1
  let z := bin192.limb 2 1
  (x * (y + 1 * x)) * ((z + 1 * x) * ((y + z) + 1 * x))

/-- What `grindHigh sh bits` checks on the first triple's high packed values. -/
def GrindHighOk (S : Streams) (sh : Shape) (bits : List (BitsAt bin192)) : Prop :=
  match bits.head? with
  | none => True
  | some first => ∀ a ∈ first.high.take (sh.grind - sh.placeBits), grindPoly (extAt S a.1 a.2) = 0

theorem grindHigh_spec (sh : Shape) (bits : List (BitsAt bin192)) {s : St bin192} (hs : Inv S s) :
    Spec S s (grindHigh sh bits) (GrindHighOk S sh bits) (fun _ s' => Same s s') := by
  unfold grindHigh GrindHighOk
  cases bits with
  | nil => exact Spec.pure hs PUnit.unit ⟨rfl, rfl⟩
  | cons first rest =>
    dsimp only
    let ys := first.high.take (sh.grind - sh.placeBits)
    refine Spec.bindT (readL_spec hs ys) ?_
    rintro xs s1 hE1 ⟨hxs, c1, e1⟩
    let y := bin192.limb 1 1
    let z := bin192.limb 2 1
    let body : V → PUnit → M (ForInStep PUnit) := fun x _ => do
      let a ← mul x (← lin y [(x, 1)])
      let b ← mul (← lin z [(x, 1)]) (← lin (y + z) [(x, 1)])
      assertZero (← mul a b)
      pure (.yield PUnit.unit)
    have hloop := Spec.forIn body xs
      (fun _ _ s' => HoldsL S s' xs (valsAt bin192 S ys) ∧ Same s s')
      (fun i => grindPoly (extAt S (ys.getD i (0, 0)).1 (ys.getD i (0, 0)).2) = 0)
      ?_ PUnit.unit s1 hE1.inv ⟨hxs, c1, e1⟩
    · refine hloop.conseq ?_ fun _ _ _ h => h.2
      have hlen : xs.length = ys.length := by rw [All₂.length hxs]; exact List.length_map _
      rw [hlen]
      constructor
      · intro h a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
        have := h i hi
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
      · intro h i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact h ys[i] (List.getElem_mem hi)
    · rintro i hi _ s2 h2 ⟨hx2, c2, e2⟩
      have hlen : i < ys.length := by
        have hl1 : xs.length = (valsAt bin192 S ys).length := All₂.length hx2
        have hl2 : (valsAt bin192 S ys).length = ys.length := List.length_map _
        omega
      have hxi : Holds S s2 xs[i] (extAt S (ys.getD i (0, 0)).1 (ys.getD i (0, 0)).2) := by
        have := All₂.getD hx2 0 0 i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
        have hv : (valsAt bin192 S ys).getD i 0 = extAt S (ys.getD i (0, 0)).1 (ys.getD i (0, 0)).2 := by
          unfold valsAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen, Option.map_some, Option.getD_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
        rwa [hv] at this
      dsimp only [body]
      refine Spec.bindT (lin_spec h2 y [(xs[i], 1)] (den S s2).x (fun t ht => by
        rw [List.mem_singleton.1 ht]; exact ⟨hxi.1, rfl⟩)) ?_
      rintro l1 s3 hE3 ⟨hl1, c3, e3⟩
      simp only [List.foldl_cons, List.foldl_nil, hxi.2] at hl1
      refine Spec.bindT (mul_spec hE3.inv (hxi.mono hE3) hl1) ?_
      rintro a s4 hE4 ⟨ha, c4, e4⟩
      have hx4 := (hxi.mono hE3).mono hE4
      refine Spec.bindT (lin_spec hE4.inv z [(xs[i], 1)] (den S s4).x (fun t ht => by
        rw [List.mem_singleton.1 ht]; exact ⟨hx4.1, rfl⟩)) ?_
      rintro l2 s5 hE5 ⟨hl2, c5, e5⟩
      simp only [List.foldl_cons, List.foldl_nil, hx4.2] at hl2
      have hx5 := hx4.mono hE5
      refine Spec.bindT (lin_spec hE5.inv (y + z) [(xs[i], 1)] (den S s5).x (fun t ht => by
        rw [List.mem_singleton.1 ht]; exact ⟨hx5.1, rfl⟩)) ?_
      rintro l3 s6 hE6 ⟨hl3, c6, e6⟩
      simp only [List.foldl_cons, List.foldl_nil, hx5.2] at hl3
      refine Spec.bindT (mul_spec hE6.inv (hl2.mono hE6) hl3) ?_
      rintro b s7 hE7 ⟨hb, c7, e7⟩
      refine Spec.bindT (mul_spec hE7.inv (((ha.mono hE5).mono hE6).mono hE7) hb) ?_
      rintro p s8 hE8 ⟨hp, c8, e8⟩
      refine (Spec.bind (assertZero_spec hE8.inv hp) fun _ s9 hE9 ⟨c9, e9⟩ =>
        Spec.pure hE9.inv (ForInStep.yield PUnit.unit)
          (Q := fun r s' => ∃ g', r = ForInStep.yield g' ∧ HoldsL S s' xs (valsAt bin192 S ys) ∧ Same s s')
          ⟨PUnit.unit, rfl,
            HoldsL.mono hE9 (HoldsL.mono hE8 (HoldsL.mono hE7 (HoldsL.mono hE6 (HoldsL.mono hE5
              (HoldsL.mono hE4 (HoldsL.mono hE3 hx2)))))),
            by rw [c9, c8, c7, c6, c5, c4, c3, c2], by rw [e9, e8, e7, e6, e5, e4, e3, e2]⟩).conseq
        (by simp [grindPoly, y, z]) fun _ _ _ h => h

private theorem val3_grindPoly_false : ∀ a b c : Bool, grindPoly (val3 (a, b, c)) = 0 → a = false := by
  decide +kernel

/-- **Full PoW grinding check**: `AllBitsOk` + `GrindHighOk` enforce that the grinding word
`(S 1 L.drawn).toNat` is divisible by `2 ^ sh.grind`, even when `sh.grind > sh.placeBits`. -/
theorem grind_pow_zero (sh : Shape) (L : TransparentOpeningPlan.Layout bin192)
    (tc : List (List bin192.E)) (colS colAt : Nat)
    (hB : sh.placeBits < 64) (hg : sh.grind ≤ 64)
    (hbits : AllBitsOk S (TransparentOpeningPlan.rest sh L tc colS colAt).bits)
    (hhigh : GrindHighOk S sh (TransparentOpeningPlan.rest sh L tc colS colAt).bits) :
    (S 1 L.drawn).toNat % 2 ^ sh.grind = 0 := by
  have hpos : 0 < (sh.queries + 3) / 3 := by omega
  have hmem : TransparentOpeningPlan.bitsAt sh L 0 ∈ (TransparentOpeningPlan.rest sh L tc colS colAt).bits :=
    List.mem_map.2 ⟨0, List.mem_range.2 hpos, rfl⟩
  have hb0 : BitsOk S (TransparentOpeningPlan.bitsAt sh L 0) := allBitsOk_mem _ hbits _ hmem
  have hhead : (TransparentOpeningPlan.rest sh L tc colS colAt).bits.head? = some (TransparentOpeningPlan.bitsAt sh L 0) := by
    rw [List.head?_eq_getElem?]
    show ((List.range ((sh.queries + 3) / 3)).map (TransparentOpeningPlan.bitsAt sh L))[0]? = _
    rw [List.getElem?_map, List.getElem?_range hpos]
    rfl
  rw [GrindHighOk, hhead] at hhigh
  dsimp only at hhigh
  let t := TransparentOpeningPlan.bitsAt sh L 0
  have hlow : t.low =
      [(List.range (sh.placeBits - TransparentOpeningPlan.skipOf sh 0)).map fun p => L.bit 0 (TransparentOpeningPlan.skipOf sh 0 + p),
       (List.range (sh.placeBits - TransparentOpeningPlan.skipOf sh 1)).map fun p => L.bit 1 (TransparentOpeningPlan.skipOf sh 1 + p),
       (List.range (sh.placeBits - TransparentOpeningPlan.skipOf sh 2)).map fun p => L.bit 2 (TransparentOpeningPlan.skipOf sh 2 + p)] := rfl
  have hslot : t.slot =
      [bin192.limb 0 (2 ^ TransparentOpeningPlan.skipOf sh 0),
       bin192.limb 1 (2 ^ TransparentOpeningPlan.skipOf sh 1),
       bin192.limb 2 (2 ^ TransparentOpeningPlan.skipOf sh 2)] := rfl
  have hsk0 : TransparentOpeningPlan.skipOf sh 0 = min sh.grind sh.placeBits := rfl
  have hsk1 : TransparentOpeningPlan.skipOf sh 1 = 0 := rfl
  have hsk2 : TransparentOpeningPlan.skipOf sh 2 = 0 := rfl
  have hthigh : t.high.length = 64 - sh.placeBits := by
    show ((List.range (64 - sh.placeBits)).map _).length = 64 - sh.placeBits
    simp
  obtain ⟨b0, _, _, hs, e0, _, _, eh, hw0, _, _⟩ := bitsOk_words S t _ _ _
    (TransparentOpeningPlan.skipOf sh 0) (TransparentOpeningPlan.skipOf sh 1) (TransparentOpeningPlan.skipOf sh 2) sh.placeBits
    hlow hslot rfl rfl
    (by simp [hsk0]; omega) (by simp [hsk1]) (by simp [hsk2]) (by rw [hthigh]; omega) hB hb0
  have hlen0 : b0.length = sh.placeBits - min sh.grind sh.placeBits := by
    have := congrArg List.length e0
    simp [valsAt, hsk0] at this
    omega
  have hlenh : hs.length = 64 - sh.placeBits := by
    have := congrArg List.length eh
    rw [List.length_map, valsAt, List.length_map, hthigh] at this
    omega
  have hw0' : (S 1 L.drawn).toNat = (natOf b0 <<< min sh.grind sh.placeBits) ^^^ (natOf (hs.map (·.1)) <<< sh.placeBits) := by
    simpa [t, TransparentOpeningPlan.bitsAt, hsk0] using hw0
  obtain ⟨hlo_bits, -, hhi_bits⟩ := word_bits (natOf b0) (natOf (hs.map (·.1))) (min sh.grind sh.placeBits) sh.placeBits
    (S 1 L.drawn).toNat hw0' (by rw [← hlen0]; exact natOf_lt b0) (Nat.min_le_right _ _)
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hp : p < sh.grind
  · simp only [hp, decide_true, Bool.true_and]
    by_cases hlt : p < sh.placeBits
    · exact hlo_bits p (by omega)
    · have hk : p - sh.placeBits < sh.grind - sh.placeBits := by omega
      have hk_len : p - sh.placeBits < t.high.length := by rw [hthigh]; omega
      have htake_len : p - sh.placeBits < (t.high.take (sh.grind - sh.placeBits)).length := by
        rw [List.length_take]; omega
      have ha_mem : t.high[p - sh.placeBits] ∈ t.high.take (sh.grind - sh.placeBits) := by
        have hget : (t.high.take (sh.grind - sh.placeBits))[p - sh.placeBits] = t.high[p - sh.placeBits] :=
          List.getElem_take
        rw [← hget]
        exact List.getElem_mem htake_len
      have hgp := hhigh _ ha_mem
      have hval_i : extAt S t.high[p - sh.placeBits].1 t.high[p - sh.placeBits].2 =
          val3 (hs[p - sh.placeBits]'(by omega)) := by
        have hidx := congrArg (fun l => l[p - sh.placeBits]?) eh
        simp only [valsAt, List.getElem?_map, List.getElem?_eq_getElem hk_len,
          List.getElem?_eq_getElem (show p - sh.placeBits < hs.length by omega), Option.map_some, Option.some.injEq] at hidx
        exact hidx
      rw [hval_i] at hgp
      have hfalse := val3_grindPoly_false _ _ _ hgp
      rw [hhi_bits p (by omega), natOf_testBit]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show p - sh.placeBits < hs.length by omega), Option.map_some, Option.getD_some]
      exact hfalse
  · simp [hp]

end Grind

/-! ## 4. Hiding `opening` spec and `binPcsVerifyAt` with `WordClaim` -/

section Opening

variable {S : Streams}

/-- `codePoint` on evaluated field lists. -/
def codePointL {α : Type} (f0 : Nat) (z : List α) : List α :=
  z.take 6 ++ z.drop (z.length - f0) ++ (z.drop 6).take (z.length - 6 - f0)

theorem codePoint_holds {s : St bin192} {z : List V} {zv : List bin192.E} (f0 : Nat)
    (hz : HoldsL S s z zv) : HoldsL S s (codePoint f0 z) (codePointL f0 zv) := by
  have hl : z.length = zv.length := All₂.length hz
  unfold codePoint codePointL
  rw [hl]
  exact All₂.append (All₂.append (HoldsL.take hz 6) (HoldsL.drop hz (zv.length - f0)))
    (All₂.takeN (zv.length - 6 - f0) (HoldsL.drop hz 6))

theorem codePointL_length {α : Type} (f0 : Nat) (z : List α) (h : 6 + f0 ≤ z.length) :
    (codePointL f0 z).length = z.length := by
  unfold codePointL
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- The absorbed position of the grinding nonce in `opening` starting from `a`. -/
def noncePos (sh : Shape) (a : Nat) : Nat :=
  let o : Form := ⟨sh.folds, 4, sh.final⟩
  lowOf bin192 o a + bin192.words * 2 ^ sh.final + bin192.words + 2 * bin192.words * sh.final

/-- What `TransparentHiding.opening` checks on streams `S` starting from cursor `cur`, for claim
`(z, v)` and folded mask-bank claim `(qc, qts)`. -/
def HidingOpened (S : Streams) (sh : Shape) (root g : Nat) (cur : Cursor)
    (z : List bin192.E) (v : bin192.E) (indices : Array Nat) (qc : bin192.E) (qts : List (Nat × bin192.E)) : Prop :=
  let o : Form := ⟨sh.folds, 4, sh.final⟩
  let R := openingRest sh root 4 cur.apos cur.sblocks g
  let η : bin192.E := extAt S 1 (17 * cur.sblocks)
  let r := roundChs bin192 S cur.sblocks (z.length - 6)
  Rounds S o cur.apos cur.sblocks z v
      (withWord 1 η (startOf S R cur.sblocks) (some qc))
      (withWord 1 η (weightOf S R cur.sblocks z) (some (bankWeightVal indices qts r))) ∧
    (sh.grind = 0 → S 0 (noncePos sh cur.apos) = 0#64) ∧
    AllBitsOk S R.bits ∧
    GrindHighOk S sh R.bits ∧
    QueriesOk S ((List.range (2 ^ sh.final)).map fun k => extAt S 0 (lowOf bin192 o cur.apos + bin192.words * k))
      (extAt S 0 (lowOf bin192 o cur.apos + bin192.words * 2 ^ sh.final)) R.qs ∧
    TiesOk (F := bin192) S R.ties ∧
    ConstsOk S R.consts ∧
    PicksOk (F := bin192) S R.picks

theorem withWord_one (η x v : bin192.E) : withWord 1 η x (some v) = x + η * v := by
  unfold withWord etaPow
  simp only [List.range_one, List.foldl_cons, List.foldl_nil]
  show x + (1 * η) * v = x + η * v
  grind

/-- **`TransparentHiding.opening` accepts exactly the streams satisfying `HidingOpened`.** -/
theorem hidingOpening_spec (sh : Shape) (root g : Nat) {s : St bin192} (hs : Inv S s)
    {z : List V} {zv : List bin192.E} {v : V} {vv : bin192.E} {indices : Array Nat}
    {q : H} {f : Pads bin192 → bin192.E}
    (hz : HoldsL S s z zv) (hv : Holds S s v vv) (hq : Hid S s q f)
    (h6 : 6 ≤ zv.length)
    (hb : ∀ p ∈ q.terms, ∀ i < 3, indices.getD (3 * p.1 + i) 0 < 2 ^ (zv.length - 6)) :
    Spec S s (TransparentHiding.opening sh root g z v indices q)
      (HidingOpened S sh root g s.cur zv vv indices (hVal S s q).1 (hVal S s q).2) (fun _ _ => True) := by
  have hzl : z.length = zv.length := All₂.length hz
  let o : Form := ⟨sh.folds, 4, sh.final⟩
  let R := openingRest sh root 4 s.cur.apos s.cur.sblocks g
  have htc : R.tc.length = bin192.words := rfl
  unfold TransparentHiding.opening
  refine Spec.bindT (get_spec hs) ?_
  rintro st0 s0 _ ⟨hst0, hs0⟩
  cases hst0; cases hs0.symm
  refine Spec.bindT (recv_at hs 64 (by decide)) ?_
  rintro xs s1 hE1 ⟨hxs, -, a1, b1, q1, e1⟩
  refine Spec.bindT (challenge2_at hE1.inv q1) ?_
  rintro ⟨η, α⟩ s2 hE2 ⟨hη, hα, a2, b2, e2⟩
  rw [b1] at hη hα
  refine Spec.bindT (lanesSteps_spec _ _ _ _ s2 hE2.inv (HoldsL.mono hE2 (HoldsL.mono hE1 (HoldsL.take hz 6)))
    (HoldsL.mono hE2 hxs)) ?_
  rintro l s3 hE3 ⟨hl, c3, e3⟩
  have hl1 := HoldsL.first hl (lanesAt_length _ _ (by
    rw [List.length_map, List.length_range, List.length_take, Nat.min_eq_left h6]))
  have hE03 : Ext S s s3 True := ((hE1.trans hE2).trans hE3).congr (by simp)
  have hη3 := hη.mono hE3
  have hα3 := hα.mono hE3
  refine (Spec.bind (c₂ :=
      RoundsEnd S o s.cur.apos s.cur.sblocks
        (withWord 1 (extAt S 1 (17 * s.cur.sblocks)) (startOf S R s.cur.sblocks) (some (hVal S s q).1))
        (withWord 1 (extAt S 1 (17 * s.cur.sblocks)) (weightOf S R s.cur.sblocks zv)
          (some (bankWeightVal indices (hVal S s q).2 (roundChs bin192 S s.cur.sblocks (zv.length - 6))))) ∧
      (sh.grind = 0 → S 0 (noncePos sh s.cur.apos) = 0#64) ∧
      AllBitsOk S R.bits ∧ GrindHighOk S sh R.bits ∧
      QueriesOk S ((List.range (2 ^ sh.final)).map fun k => extAt S 0 (lowOf bin192 o s.cur.apos + bin192.words * k))
        (extAt S 0 (lowOf bin192 o s.cur.apos + bin192.words * 2 ^ sh.final)) R.qs ∧
      TiesOk (F := bin192) S R.ties ∧ ConstsOk S R.consts ∧ PicksOk (F := bin192) S R.picks)
    (assertEq_spec hE3.inv hl1 (hv.mono hE03)) ?_).conseq
    (c' := HidingOpened S sh root g s.cur zv vv indices (hVal S s q).1 (hVal S s q).2)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩ fun _ _ _ h => h
  rintro _ s4 hE4 ⟨c4, e4⟩
  have hE04 := hE03.trans hE4
  have hα4 := hα3.mono hE4
  have hη4 := hη3.mono hE4
  refine Spec.bindT (startSteps_spec hE4.inv R.colS R.colAt hα4) ?_
  rintro sigma s5 hE5 ⟨hsigma, c5, e5⟩
  have hqc0 : Holds S s q.c (hVal S s q).1 := ⟨hq.c, rfl⟩
  have hqc5 : Holds S s5 q.c (hVal S s q).1 := hqc0.mono (hE04.trans hE5)
  refine Spec.bindT (mul_spec hE5.inv (hη4.mono hE5) hqc5) ?_
  rintro ηq s5a hE5a ⟨hηq, c5a, e5a⟩
  refine Spec.bindT (add_spec hE5a.inv (hsigma.mono hE5a) hηq) ?_
  rintro start s5b hE5b ⟨hstart, c5b, e5b⟩
  rw [← withWord_one] at hstart
  have hc5b : s5b.cur = s2.cur := by rw [c5b, c5a, c5, c4, c3]
  refine Spec.bindT (TransparentOpeningRounds.stagesSteps_spec 4 sh.folds start _ s5b hE5b.inv hstart) ?_
  rintro c s7 hE7 ⟨hc, a7, b7, e7⟩
  refine Spec.bindT (recv_at hE7.inv (2 ^ sh.final) (Nat.two_pow_pos _)) ?_
  rintro cs s8 hE8 ⟨hcs, -, a8, b8, -, e8⟩
  refine Spec.bindT (recv1_at hE8.inv) ?_
  rintro high s9 hE9 ⟨hhigh, a9, b9, -, e9⟩
  refine Spec.bindT (verifyQuadRounds_spec hE9.inv ((hc.mono hE8).mono hE9) sh.final) ?_
  rintro ⟨tail, last⟩ s10 hE10 ⟨hr, hc', a10, b10, -, -, e10⟩
  dsimp only at hr hc' ⊢
  refine Spec.bindT (inputs_spec hE10.inv 1 (fun t => 17 * (s.cur.sblocks + 1 + t)) (z.length - 6)) ?_
  rintro rs s11 hE11 ⟨hrs, c11, e11⟩
  have hE411 : Ext S s4 s11 True :=
    ((((((((hE5.trans hE5a).trans hE5b).trans hE7).trans hE8).trans hE9).trans hE10).trans hE11)).congr (by simp)
  have hE011 := hE04.trans hE411
  have hzd : HoldsL S s11 (z.drop 6) (zv.drop 6) := HoldsL.mono hE011 (HoldsL.drop hz 6)
  refine Spec.bindT (weightSteps_spec hE11.inv R.tc htc (hα4.mono hE411) hzd hrs) ?_
  rintro w s12 hE12 ⟨hw, c12, e12⟩
  have hE012 := hE011.trans hE12
  have hq12 : Hid S s12 q f := hq.mono hE012
  have hrs12 : HoldsL S s12 rs (roundChs bin192 S s.cur.sblocks (zv.length - 6)) := by
    rw [hzl] at hrs
    exact HoldsL.mono hE12 hrs
  have hbw_len : (roundChs bin192 S s.cur.sblocks (zv.length - 6)).length = zv.length - 6 := by
    simp [roundChs]
  refine Spec.bindT (bankWeight_spec indices hE12.inv hq12 hrs12 (by rw [hbw_len]; exact hb)) ?_
  rintro bw s12a hE12a ⟨hbw, c12a, e12a⟩
  rw [hVal_mono hE012 hq] at hbw
  refine Spec.bindT (mul_spec hE12a.inv (((hη4.mono hE411).mono hE12).mono hE12a) hbw) ?_
  rintro ηbw s12b hE12b ⟨hηbw, c12b, e12b⟩
  refine Spec.bindT (add_spec hE12b.inv ((hw.mono hE12a).mono hE12b) hηbw) ?_
  rintro weight s12c hE12c ⟨hweight, c12c, e12c⟩
  have hE10_12c : Ext S s10 s12c True :=
    ((((hE11.trans hE12).trans hE12a).trans hE12b).trans hE12c).congr (by simp)
  refine Spec.bindT (monoSteps_spec tail _ cs _ s12c hE12c.inv (HoldsL.mono hE10_12c hr)
    (HoldsL.mono hE10_12c (HoldsL.mono hE10 (HoldsL.mono hE9 hcs)))) ?_
  rintro e s13 hE13 ⟨he, c13, e13⟩
  have he1 := HoldsL.first he (monoAt_length _ _ (by simp only [List.length_map, List.length_range]))
  refine Spec.bindT (mul_spec hE13.inv he1 (hweight.mono hE13)) ?_
  rintro p s14 hE14 ⟨hp, c14, e14⟩
  have A2 : s2.cur.apos = s.cur.apos + 64 * bin192.words := by rw [a2, a1]; omega
  have B2 : s2.cur.sblocks = s.cur.sblocks + 1 := by rw [b2, b1]
  have A7 : s7.cur.apos = s.cur.apos + 64 * bin192.words + stagesWords bin192.words 4 sh.folds := by rw [a7, hc5b, A2]
  have B7 : s7.cur.sblocks = s.cur.sblocks + 1 + sh.folds.sum := by rw [b7, hc5b, B2]
  have A8 : s8.cur.apos = s.cur.apos + 64 * bin192.words + stagesWords bin192.words 4 sh.folds + bin192.words * 2 ^ sh.final := by rw [a8, A7]
  have A9 : s9.cur.apos = s.cur.apos + 64 * bin192.words + stagesWords bin192.words 4 sh.folds + bin192.words * 2 ^ sh.final + bin192.words := by rw [a9, a8, A7]
  have B9 : s9.cur.sblocks = s.cur.sblocks + 1 + sh.folds.sum := by rw [b9, b8, B7]
  have hwt_eq : frobSum (sVals (extAt S 1 (17 * s.cur.sblocks + bin192.words)))
      (tVals R.tc (extAt S 1 (17 * s.cur.sblocks + bin192.words)))
      ((zv.drop 6).zip ((List.range (z.length - 6)).map fun t => extAt S 1 (17 * (s.cur.sblocks + 1 + t)))) +
      extAt S 1 (17 * s.cur.sblocks) * bankWeightVal indices (hVal S s q).2 (roundChs bin192 S s.cur.sblocks (zv.length - 6)) =
      withWord 1 (extAt S 1 (17 * s.cur.sblocks)) (weightOf S R s.cur.sblocks zv)
        (some (bankWeightVal indices (hVal S s q).2 (roundChs bin192 S s.cur.sblocks (zv.length - 6)))) := by
    rw [hzl, ← withWord_one]; rfl
  rw [hwt_eq] at hp
  have hlast14 := ((hc'.mono hE10_12c).mono hE13).mono hE14
  refine Spec.bind
    (c₂ := (sh.grind = 0 → S 0 (noncePos sh s.cur.apos) = 0#64) ∧
      AllBitsOk S R.bits ∧ GrindHighOk S sh R.bits ∧
      QueriesOk S ((List.range (2 ^ sh.final)).map fun k => extAt S 0 (lowOf bin192 o s.cur.apos + bin192.words * k))
        (extAt S 0 (lowOf bin192 o s.cur.apos + bin192.words * 2 ^ sh.final)) R.qs ∧
      TiesOk (F := bin192) S R.ties ∧ ConstsOk S R.consts ∧ PicksOk (F := bin192) S R.picks)
    ((assertEq_spec hE14.inv hlast14 hp).conseq
      (c' := RoundsEnd S o s.cur.apos s.cur.sblocks
        (withWord 1 (extAt S 1 (17 * s.cur.sblocks)) (startOf S R s.cur.sblocks) (some (hVal S s q).1))
        (withWord 1 (extAt S 1 (17 * s.cur.sblocks)) (weightOf S R s.cur.sblocks zv)
          (some (bankWeightVal indices (hVal S s q).2 (roundChs bin192 S s.cur.sblocks (zv.length - 6))))))
      (by rw [hc5b, A2, B2, A9, B9, A7]; exact Iff.rfl) fun _ _ _ h => h) ?_
  rintro _ s15 hE15 ⟨c15, e15⟩
  have hA15 : s15.cur.apos = noncePos sh s.cur.apos := by
    rw [c15, c14, c13, c12c, c12b, c12a, c12, c11, a10, A9]
    rfl
  have htail : ∀ {s16 : St bin192} {c16 : Prop} (hE16 : Ext S s15 s16 c16),
      Spec S s16 (do
        let _ ← drawWords (1 + R.queries)
        allBitsSteps R.bits
        grindHigh sh R.bits
        TransparentOpeningQueries.queriesSteps cs high R.qs
        tiesSteps R.ties
        constsSteps R.consts
        picksSteps R.picks)
        (AllBitsOk S R.bits ∧ GrindHighOk S sh R.bits ∧
          QueriesOk S ((List.range (2 ^ sh.final)).map fun k => extAt S 0 (lowOf bin192 o s.cur.apos + bin192.words * k))
            (extAt S 0 (lowOf bin192 o s.cur.apos + bin192.words * 2 ^ sh.final)) R.qs ∧
          TiesOk (F := bin192) S R.ties ∧ ConstsOk S R.consts ∧ PicksOk (F := bin192) S R.picks)
        (fun _ _ => True) := by
    intro s16 c16 hE16
    refine Spec.bindT (drawWords_spec hE16.inv (1 + R.queries)) ?_
    rintro _ s17 hE17 -
    refine Spec.bind (allBitsSteps_spec R.bits s17 hE17.inv) ?_
    rintro _ s18 hE18 -
    refine Spec.bind (grindHigh_spec sh R.bits hE18.inv) ?_
    rintro _ s18a hE18a -
    have hE9_18a : ∀ {w' : V} {y : bin192.E}, Holds S s9 w' y → Holds S s18a w' y := fun hw' =>
      (((((((((hw'.mono hE10).mono hE10_12c).mono hE13).mono hE14).mono hE15).mono hE16).mono hE17).mono hE18).mono hE18a)
    have hcs18 : HoldsL S s18a cs ((List.range (2 ^ sh.final)).map fun k =>
        (extAt S 0 (lowOf bin192 o s.cur.apos + bin192.words * k) : bin192.E)) := by
      have : lowOf bin192 o s.cur.apos = s7.cur.apos := A7.symm
      rw [this]
      exact All₂.imp (fun _ _ hq' => hE9_18a hq') (HoldsL.mono hE9 hcs)
    have hh18 : Holds S s18a high (extAt S 0 (lowOf bin192 o s.cur.apos + bin192.words * 2 ^ sh.final)) := by
      have : lowOf bin192 o s.cur.apos + bin192.words * 2 ^ sh.final = s8.cur.apos := A8.symm
      rw [this]
      exact hE9_18a hhigh
    refine Spec.bind (queriesSteps_spec R.qs s18a hE18a.inv hcs18 hh18) ?_
    rintro _ s19 hE19 -
    refine Spec.bind (tiesSteps_spec R.ties s19 hE19.inv) ?_
    rintro _ s20 hE20 -
    refine Spec.bind (constsSteps_spec R.consts s20 hE20.inv) ?_
    rintro _ s21 hE21 -
    exact (picksSteps_spec R.picks s21 hE21.inv).conseq Iff.rfl fun _ _ _ _ => trivial
  by_cases hg : sh.grind = 0
  · simp only [hg, beq_self_eq_true, ↓reduceIte]
    refine (Spec.bind (absorbConst_spec hE15.inv 0#64) fun _ s16 hE16 _ => htail hE16).conseq ?_ fun _ _ _ h => h
    rw [hA15]; simp
  · have hne : (sh.grind == 0) = false := by simp [hg]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine (Spec.bindT (absorbFree_spec hE15.inv 1) fun _ s16 hE16 _ => htail hE16).conseq ?_ fun _ _ _ h => h
    simp [hg]

/-- **The verifier's combined weight** of the evaluation claim `(z, v)` and the folded mask-bank word
claim `(indices, qts)`: `wTrue z v η α r + η · bankWeightVal indices qts r`. -/
def wTrueWithBank (z : List bin192.E) (v : bin192.E) (indices : Array Nat) (qts : List (Nat × bin192.E))
    (η α : bin192.E) (r : List bin192.E) : bin192.E :=
  withWord 1 η (wTrue z v η α r) (some (bankWeightVal indices qts r))

/-- **`binPcsVerifyAt` with a `WordClaimOn` reduces to its query phase from `Rounds`.** -/
theorem verifyAt_of_rounds_withWord (S : Streams) (o : Form) (a b : Nat) (z : List bin192.E)
    (v η α : bin192.E) (wc : WordClaimOn bin192.E) (p : BinPcsShape)
    (hN : p.totalFolds = o.folds.sum) (hT : p.finalVars = o.final) (hz : 6 ≤ z.length)
    (wEval : bin192.E → bin192.E → List bin192.E → bin192.E)
    (bfa : bin192.E → bin192.E → List (bin192.E × bin192.E) → List bin192.E → List Nat → Bool)
    (qIdx : List Nat)
    (hR : Rounds S o a b z v (withWord 1 η (ringClaim (laneAt S a) α) (some wc.2))
      (wEval η α ((coinsOf S o b).map Prod.fst))) :
    binPcsVerifyAt bin192 p [(z, v)] (some wc) (fun _ u => laneAt S a u)
        (fun _ α' => proverOf o.folds.sum (msgOf S o a) (coinOf S o b)
          (withWord 1 η (ringClaim (laneAt S a) α') (some wc.2)))
        (fun _ _ _ => finalOfS S o a) (finalEvalM o.final) wEval bfa η α (coinsOf S o b) qIdx =
      bfa η α ((coinsOf S o b).take p.totalFolds) (finalOfS S o a) qIdx := by
  obtain ⟨h1, h2⟩ := hR
  have hl : (z.take 6).length = 6 := by rw [List.length_take]; omega
  have cols : laneDot (z.take 6) (laneAt (F := bin192) S a) = v := by
    rw [← h1, lanesAt_mle _ _ (by rw [List.length_map, List.length_range, hl])]
    unfold laneDot
    apply Dsig.Spine.mle_congr_len
    intro bs hbs
    have hb := bitsNat_lt' bs
    rw [hbs, hl] at hb
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb, Option.map_some, Option.getD_some]
    rfl
  have sig : withWord 1 η (Dsig.Crypto.RingSwitchSubfield.sigma bin192.bits
      (fun k => Dsig.Crypto.RingSwitchSubfield.ofLimb0
        (Dsig.Spine.packedRow (combinedProverLane 1 (fun _ u => laneAt (F := bin192) S a u) η) k)) α)
      (some wc.2) = withWord 1 η (ringClaim (laneAt S a) α) (some wc.2) := by
    rw [combinedProverLane_one]; rfl
  have run := run_of_rounds S o a b (withWord 1 η (ringClaim (laneAt S a) α) (some wc.2)) _ h2
  have fe : finalEvalM (F := bin192) o.final (finalOfS S o a) (((coinsOf S o b).map Prod.fst).drop o.folds.sum) =
      (monoAt (F := bin192) ((List.range o.final).map (roundCh S (b + 1 + o.folds.sum)))
        ((List.range (2 ^ o.final)).map fun u => extAt S 0 (lowOf bin192 o a + bin192.words * u))).getD 0 0 := by
    unfold finalEvalM
    rw [take_finalOfS, drop_coins]
  simp only [lowOf] at fe
  have hring : affRun (proverOf o.folds.sum (msgOf S o a) (coinOf S o b)
      (withWord 1 η (ringClaim (laneAt S a) α) (some wc.2))) p.totalFolds []
      (withWord 1 η (ringClaim (laneAt S a) α) (some wc.2)) (coinsOf S o b) =
      some (CommRingOps.mul (finalEvalM o.final (finalOfS S o a) (((coinsOf S o b).map Prod.fst).drop p.totalFolds))
        (wEval η α ((coinsOf S o b).map Prod.fst))) := by
    rw [hN, fe]
    exact run
  unfold binPcsVerifyAt
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Option.map_some, sig, hring, cols,
    List.range_one, List.all_cons, List.all_nil, Bool.and_true, List.getD_cons_zero, hT,
    length_finalOfS, decide_true, Bool.true_and]

/-- **From `HidingOpened` and transposed column words, `binPcsVerifyAt` over `GF(2^192)` with BOTH
the evaluation claim and the folded mask-bank word claim reduces to the query phase.** -/
theorem hidingOpened_ring (S : Streams) (sh : Shape) (root g : Nat) (cur : Cursor)
    (z : List bin192.E) (v : bin192.E) (indices : Array Nat) (qc : bin192.E) (qts : List (Nat × bin192.E))
    (h : HidingOpened S sh root g cur z v indices qc qts)
    (hstart : startOf S (openingRest sh root 4 cur.apos cur.sblocks g) cur.sblocks =
      ringClaim (laneAt S cur.apos) (extAt S 1 (17 * cur.sblocks + bin192.words)))
    (p : BinPcsShape) (hN : p.totalFolds = sh.folds.sum) (hT : p.finalVars = sh.final)
    (hz : z.length = 6 + (sh.folds.sum + sh.final))
    (bfa : bin192.E → bin192.E → List (bin192.E × bin192.E) → List bin192.E → List Nat → Bool)
    (qIdx : List Nat) :
    let η := extAt S 1 (17 * cur.sblocks)
    let α := extAt S 1 (17 * cur.sblocks + bin192.words)
    let wc : WordClaimOn bin192.E := (bankTerms192 indices qts, qc)
    binPcsVerifyAt bin192 p [(z, v)] (some wc) (fun _ u => laneAt S cur.apos u)
        (fun _ α' => proverOf sh.folds.sum (msgOf S (formOf sh 4) cur.apos) (coinOf S (formOf sh 4) cur.sblocks)
          (withWord 1 η (ringClaim (laneAt S cur.apos) α') (some wc.2)))
        (fun _ _ _ => finalOfS S (formOf sh 4) cur.apos) (finalEvalM sh.final)
        (wTrueWithBank z v indices qts) bfa η α (coinsOf S (formOf sh 4) cur.sblocks) qIdx =
      bfa η α ((coinsOf S (formOf sh 4) cur.sblocks).take p.totalFolds) (finalOfS S (formOf sh 4) cur.apos) qIdx := by
  have hR := h.1
  rw [hstart, weightOf_true192 S _ rfl cur.sblocks _ (extAt S 1 (17 * cur.sblocks)) v] at hR
  have hw : roundChs bin192 S cur.sblocks (z.length - 6) =
      (coinsOf (F := bin192) S (formOf sh 4) cur.sblocks).map Prod.fst := by
    rw [coins_fst, hz, Nat.add_sub_cancel_left]; rfl
  have hl : z.length - 6 = ((coinsOf (F := bin192) S (formOf sh 4) cur.sblocks).map Prod.fst).length := by
    rw [← hw, roundChs, List.length_map, List.length_range]
  change Rounds S (formOf sh 4) cur.apos cur.sblocks z v _
    (withWord 1 (extAt S 1 (17 * cur.sblocks))
      (mle (roundChs bin192 S cur.sblocks (z.length - 6)) fun bs =>
        Dsig.Crypto.RingSwitchSubfield.phi bin192.bits
          (fun k => extBit (combinedHiWeight (z.length - 6) [(z, v)] (extAt S 1 (17 * cur.sblocks)) (bitsNat bs)) k)
          (extAt S 1 (17 * cur.sblocks + bin192.words)))
      (some (bankWeightVal indices qts (roundChs bin192 S cur.sblocks (z.length - 6))))) at hR
  rw [hw] at hR
  rw [hl] at hR
  exact verifyAt_of_rounds_withWord S (formOf sh 4) cur.apos cur.sblocks z v
    (extAt S 1 (17 * cur.sblocks)) (extAt S 1 (17 * cur.sblocks + bin192.words))
    (bankTerms192 indices qts, qc) p hN hT (by omega) (wTrueWithBank z v indices qts) bfa qIdx hR

end Opening

/-! ## 5. Cursor-tracking `foldBank` and whole `program` spec -/

section Program

variable {F : ChallengeField} {S : Streams}

theorem foldBank_spec_cur [OneBlock F] {s : St F} (hs : Inv S s) (hsq : s.cur.squeezing = false)
    {qs : List H} {fs : List (Pads F → F.E)} (hq : All₂ (fun q f => Hid S s q f) qs fs) :
    Spec S s (foldBank qs) True fun h s' =>
      Hid S s' h (fun m => foldQ (extAt S 1 (17 * s.cur.sblocks)) (fs.map (· m))) ∧
      s'.cur.apos = s.cur.apos ∧ s'.cur.sblocks = s.cur.sblocks + 1 ∧
      s'.cur.squeezing = false ∧ s'.epos = s.epos := by
  unfold foldBank
  refine Spec.bindT (challenge_at hs hsq) ?_
  rintro r s1 hE ⟨hr, a1, b1, -, he⟩
  refine Spec.bindT (const_spec hE.inv 0) ?_
  rintro z s2 hE2 ⟨hz, c2, he2⟩
  refine Spec.bindT (foldBank_loop qs.reverse fs.reverse ⟨z, []⟩ (fun _ => 0) s2 hE2.inv
    ((All₂.rev hq).imp fun _ _ h => (h.mono hE).mono hE2) (Hid.public hz) (hr.mono hE2)) ?_
  rintro o s3 hE3 ⟨ho, c3, he3⟩
  have ho' : Hid S s3 o fun m => foldQ (extAt S 1 (17 * s.cur.sblocks)) (fs.map (· m)) := ho.congr fun m => by
    rw [← foldl_foldQ, ← List.map_reverse, List.foldl_map]
  obtain ⟨hA, hca, -, hep⟩ := align_ext hE3.inv
  have hcur3 : s3.cur.apos = s.cur.apos ∧ s3.cur.sblocks = s.cur.sblocks + 1 := by
    rw [c3, c2]; exact ⟨a1, b1⟩
  have hcurA : (align.run s3).2.cur.apos = s.cur.apos ∧ (align.run s3).2.cur.sblocks = s.cur.sblocks + 1 ∧
      (align.run s3).2.cur.squeezing = false := by
    rw [hca]
    cases hcs3 : s3.cur with
    | mk ap pe sq sp sb =>
      rw [hcs3] at hcur3
      dsimp only at hcur3
      cases sq <;> simp [Cursor.align, hcur3.1, hcur3.2]
  exact Spec.bindT (Q₁ := fun _ s' => Hid S s' o (fun m => foldQ (extAt S 1 (17 * s.cur.sblocks)) (fs.map (· m))) ∧
      s'.cur.apos = s.cur.apos ∧ s'.cur.sblocks = s.cur.sblocks + 1 ∧ s'.cur.squeezing = false ∧ s'.epos = s.epos)
    ⟨hA, ho'.mono hA, hcurA.1, hcurA.2.1, hcurA.2.2, by rw [hep, he3, he2, he]⟩
    fun _ _ hE4 h4 => Spec.pure hE4.inv o h4

/-- The absorbed position right after `foldBank` (where the opening's lanes begin). -/
def runEndApos (R : RunAt F) (W : TransparentWiring.Wiring) : Nat :=
  R.a + 1 + F.words * (W.blocks.length + 1) + 2 * F.words * R.nc + F.words

/-- The drawn-block count right after `foldBank` (where the opening's coins begin). -/
def runEndSblocks (R : RunAt F) : Nat :=
  R.b + 1 + R.nc + 1

/-- The cursor right after `TransparentHiding.program`'s `headerProg` + `publicBits` + `checkPadding`. -/
def headerEndCur (c : TransparentHiding.Circuit) : Cursor := absorbN c.header.length {}

/-- The `RunAt` of `TransparentHiding.program c`. -/
def circuitRunAt (c : TransparentHiding.Circuit) : RunAt bin192 :=
  runAt (F := bin192) { cur := headerEndCur c, epos := 0 } c.prod c.linear c.wiring (6 + c.sh.folds.sum + c.sh.final)

/-- Well-formedness conditions of a hiding `Circuit` that `parseCircuit` enforces. -/
structure CircuitWf (c : TransparentHiding.Circuit) : Prop where
  explicit : Explicit c.wiring
  notLegacy : c.wiring.legacyFlat = false
  hasBlocks : c.wiring.blocks ≠ []
  okWiring : c.wiring.ok = true
  bitVarsGe : 6 ≤ c.wiring.bitVars
  blocksLe : ∀ b ∈ c.wiring.blocks, b.2 ≤ c.wiring.bitVars
  okProd : RowsOk c.prod (2 ^ (c.wiring.bitVars - 6))
  okLinear : c.linear.count ≠ 0 → RowsOk c.linear (2 ^ (c.wiring.bitVars - 6))
  foldsNe : c.sh.folds ≠ []
  f0Pos : 0 < c.sh.folds.headD 0
  startGe : 3 ≤ c.start
  headerLen : c.start + c.publicWords + 1 + c.contextWords + 5 = c.header.length
  headerLt64 : ∀ w ∈ c.header, w < 2 ^ 64
  bankBounds : ∀ idx ∈ c.bank.toList, idx < 2 ^ (c.sh.folds.sum + c.sh.final)

/-- Decidable checker for `CircuitWf`. -/
def rowsOkBool (r : TransparentHiding.Rows) (words : Nat) : Bool :=
  r.terms.all (fun t => decide (t.1 < words) && decide (t.2.2.2 < 2 ^ r.vars)) &&
  r.constants.all (fun c => decide (c.2.2 < 2 ^ r.vars))

def circuitWfBool (c : TransparentHiding.Circuit) : Bool :=
  c.wiring.equal.isEmpty && c.wiring.fixed.isEmpty && c.wiring.wordCopies.isEmpty &&
  c.wiring.subwordCopies.isEmpty && c.wiring.subwordFixed.isEmpty &&
  c.wiring.stridedCopies.isEmpty && c.wiring.stridedZeros.isEmpty &&
  !c.wiring.legacyFlat && !c.wiring.blocks.isEmpty && c.wiring.ok &&
  decide (6 ≤ c.wiring.bitVars) &&
  c.wiring.blocks.all (fun b => decide (b.2 ≤ c.wiring.bitVars)) &&
  rowsOkBool c.prod (2 ^ (c.wiring.bitVars - 6)) &&
  (c.linear.count == 0 || rowsOkBool c.linear (2 ^ (c.wiring.bitVars - 6))) &&
  !c.sh.folds.isEmpty && decide (0 < c.sh.folds.headD 0) &&
  decide (3 ≤ c.start) &&
  decide (c.start + c.publicWords + 1 + c.contextWords + 5 = c.header.length) &&
  c.header.all (fun w => decide (w < 2 ^ 64)) &&
  c.bank.toList.all (fun idx => decide (idx < 2 ^ (c.sh.folds.sum + c.sh.final)))

private theorem rowsOk_of_bool {r : TransparentHiding.Rows} {words : Nat} (h : rowsOkBool r words = true) :
    RowsOk r words := by
  unfold rowsOkBool at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun t ht => h.1 t ht, fun c hc => h.2 c hc⟩

/-- Every circuit accepted by `circuitWfBool` satisfies `CircuitWf`. -/
theorem circuitWf_of_bool {c : TransparentHiding.Circuit} (h : circuitWfBool c = true) : CircuitWf c := by
  unfold circuitWfBool at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, List.isEmpty_eq_false_iff.1 h9, h10, h11, h12, rowsOk_of_bool h13, fun hne => ?_, List.isEmpty_eq_false_iff.1 h15, h16, h17, h18, h19, h20⟩
  rcases h14 with h0 | hok
  · exact absurd h0 hne
  · exact rowsOk_of_bool hok

/-- The prefix computation of `TransparentHiding.program c` up to (and including) `foldBank`. -/
def programPrefix (c : TransparentHiding.Circuit) : M (List V × V × H × List (Nat × Nat) × Nat) := do
  let root := c.header.length - 4
  TransparentEmit.headerProg c.header fun i => i ≥ root || c.stated.contains i
  let bits ← publicBits c.start c.publicWords c.header
  checkPadding c
  let (word, qs, base) ← wordRun c.prod c.linear c.wiring.bitVars
  let (wires, checks, batchBase, ties) ← wireRun c.wiring c.runs bits base c.start
  let nc := 6 + c.sh.folds.sum + c.sh.final
  let (r, v, residual) ← batch (word :: wires) batchBase nc c.tiling
  let bank ← foldBank (qs ++ checks ++ [residual])
  return (r, v, bank, ties, batchBase)

/-- The deterministic result of running `programPrefix c` from the empty state `{ cur := {}, epos := 0 }`. -/
def programPrefixRun (c : TransparentHiding.Circuit) :
    (List V × V × H × List (Nat × Nat) × Nat) × St bin192 :=
  (programPrefix c).run { cur := {}, epos := 0 }

/-- The suffix computation of `TransparentHiding.program c` after `programPrefix c`. -/
def programTail (c : TransparentHiding.Circuit) (r : List V) (v : V) (bnk : H)
    (ties : List (Nat × Nat)) (batchBase : Nat) : M (Nat × List (Nat × Nat) × Nat) := do
  let lanes := (← get).cur.apos
  let bitsCount := 64 * c.publicWords + (if c.contextBytes % 8 == 0 then 0 else 128 + 8 * (c.contextBytes % 8))
  let g := TransparentMachine.upTo 25 (4 * bitsCount - 1)
  let nc := 6 + c.sh.folds.sum + c.sh.final
  TransparentHiding.opening c.sh (c.header.length - 4) g (codePoint (c.sh.folds.headD 0) r) v c.bank bnk
  return (lanes, ties, 3 * (batchBase + 2 * nc))

/-- The complete stream-level predicate equivalent to `TransparentHiding.program c` accepting on `S`. -/
def ProgramOk (c : TransparentHiding.Circuit) (S : Streams) : Prop :=
  let root := c.header.length - 4
  let R := circuitRunAt c
  let bitsCount := 64 * c.publicWords + (if c.contextBytes % 8 == 0 then 0 else 128 + 8 * (c.contextBytes % 8))
  let g := TransparentMachine.upTo 25 (4 * bitsCount - 1)
  let pre := programPrefixRun c
  let bank := pre.1.2.2.1
  (∀ i (hi : i < c.header.length), (decide (i ≥ root) || c.stated.contains i) = false → S 0 i = BitVec.ofNat 64 c.header[i]) ∧
    PublicBitsOk S c.start c.publicWords c.header ∧
    PaddingOk S c ∧
    Heads S R c.wiring c.runs c.start ∧
    HidingOpened S c.sh root g pre.2.cur (codePointL (c.sh.folds.headD 0) (R.point S)) (R.value S c.wiring)
      c.bank (hVal S pre.2 bank).1 (hVal S pre.2 bank).2

private theorem program_eq_prefix (c : TransparentHiding.Circuit) :
    TransparentHiding.program c = (do
      let x ← programPrefix c
      programTail c x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold TransparentHiding.program programPrefix programTail
  simp only [bind_assoc, pure_bind]

private theorem programTail_spec (c : TransparentHiding.Circuit) (hwf : CircuitWf c) (S : Streams)
    {s : St bin192} (hs : Inv S s) {r : List V} {v : V} {bnk : H} {ties : List (Nat × Nat)} {batchBase : Nat}
    {zv : List bin192.E} {vv : bin192.E} {f : Pads bin192 → bin192.E}
    (hr : HoldsL S s r zv) (hv : Holds S s v vv) (hbank : Hid S s bnk f)
    (hlen : zv.length = 6 + c.sh.folds.sum + c.sh.final) :
    let bitsCount := 64 * c.publicWords + (if c.contextBytes % 8 == 0 then 0 else 128 + 8 * (c.contextBytes % 8))
    let g := TransparentMachine.upTo 25 (4 * bitsCount - 1)
    Spec S s (programTail c r v bnk ties batchBase)
      (HidingOpened S c.sh (c.header.length - 4) g s.cur (codePointL (c.sh.folds.headD 0) zv) vv
        c.bank (hVal S s bnk).1 (hVal S s bnk).2)
      (fun o _ => o.1 = s.cur.apos) := by
  intro bitsCount g
  unfold programTail
  refine Spec.bindT (get_spec hs) ?_
  rintro st0 s0 _ ⟨hst0, hs0⟩
  cases hst0; cases hs0.symm
  have hcp := codePoint_holds (c.sh.folds.headD 0) hr
  have hf0le : c.sh.folds.headD 0 ≤ c.sh.folds.sum := by
    cases hf : c.sh.folds with
    | nil => exact absurd hf hwf.foldsNe
    | cons f0 rest => simp
  have hcplen : (codePointL (c.sh.folds.headD 0) zv).length = 6 + c.sh.folds.sum + c.sh.final := by
    rw [codePointL_length _ _ (by omega), hlen]
  have hopen := hidingOpening_spec c.sh (c.header.length - 4) g hs hcp hv hbank (by rw [hcplen]; omega) (by
      rw [hcplen, show 6 + c.sh.folds.sum + c.sh.final - 6 = c.sh.folds.sum + c.sh.final by omega]
      intro p _ i _
      by_cases hlt : 3 * p.1 + i < c.bank.size
      · have hmem : c.bank[3 * p.1 + i] ∈ c.bank.toList := Array.mem_toList_iff.2 (Array.getElem_mem hlt)
        have hget : c.bank.getD (3 * p.1 + i) 0 = c.bank[3 * p.1 + i] := by simp [Array.getD, hlt]
        rw [hget]; exact hwf.bankBounds _ hmem
      · have hget : c.bank.getD (3 * p.1 + i) 0 = 0 := by simp [Array.getD, hlt]
        rw [hget]; exact Nat.two_pow_pos _)
  exact Spec.bind_T hopen fun _ _ hE8 _ =>
    Spec.pure hE8.inv (s.cur.apos, ties, 3 * (batchBase + 2 * (6 + c.sh.folds.sum + c.sh.final))) rfl

theorem programPrefix_spec (c : TransparentHiding.Circuit) (hwf : CircuitWf c) (S : Streams) :
    let R := circuitRunAt c
    let bv := (List.range c.publicWords).map fun j => wordBitsVals S (64 * j) 64
    let root := c.header.length - 4
    Spec S ({ cur := {}, epos := 0 } : St bin192) (programPrefix c)
      ((∀ i (hi : i < c.header.length), (decide (i ≥ root) || c.stated.contains i) = false → S 0 i = BitVec.ofNat 64 c.header[i]) ∧
        PublicBitsOk S c.start c.publicWords c.header ∧
        PaddingOk S c ∧
        Heads S R c.wiring c.runs c.start)
      (fun o s4 =>
        HoldsL S s4 o.1 (R.point S) ∧ Holds S s4 o.2.1 (R.value S c.wiring) ∧
        Hid S s4 o.2.2.1 (fun m => foldQ (R.lambda S) ((R.queries S c.prod c.linear c.wiring c.runs bv c.tiling).map (· m))) ∧
        s4.cur.apos = runEndApos R c.wiring ∧ s4.cur.sblocks = runEndSblocks R ∧ s4.cur.squeezing = false ∧ s4.epos = 0) := by
  intro R bv root
  have hin : InTable c.wiring c.wiring.bitVars := inTable_of_ok hwf.explicit hwf.okWiring
  have h0 : Inv S ({ cur := {}, epos := 0 } : St bin192) := inv_init {} 0
  have hhdr := headerProg_spec h0 c.header (fun i => decide (i ≥ root) || c.stated.contains i)
  unfold programPrefix
  refine Spec.bind (hhdr.conseq (by simp) fun _ _ _ h => h) ?_
  rintro _ s1 hE1 ⟨hc1, he1⟩
  refine Spec.bind (publicBits_spec c.start c.publicWords c.header hE1.inv) ?_
  rintro bits s2 hE2 ⟨hbits, c2, e2⟩
  refine Spec.bind (checkPadding_spec c hE2.inv) ?_
  rintro _ s3 hE3 ⟨c3, e3⟩
  have hcur3 : s3.cur = headerEndCur c := by rw [c3, c2, hc1]; rfl
  have hep3 : s3.epos = 0 := by rw [e3, e2, he1]
  have hW3 : wordAt s3 c.prod c.linear c.wiring.bitVars = R.word := by
    unfold wordAt; rw [hcur3]; rfl
  have hR3 : runAt s3 c.prod c.linear c.wiring (6 + c.sh.folds.sum + c.sh.final) = R := by
    show runAt s3 c.prod c.linear c.wiring (6 + c.sh.folds.sum + c.sh.final) =
      runAt { cur := headerEndCur c, epos := 0 } c.prod c.linear c.wiring (6 + c.sh.folds.sum + c.sh.final)
    unfold runAt wordAt; rw [hcur3]
  have hword := wordRun_spec hE3.inv c.prod c.linear c.wiring.bitVars hwf.bitVarsGe hwf.okProd hwf.okLinear
  refine (Spec.bind (c₂ :=
      (S 0 R.wire.a = 1 ∧ S 0 (R.wire.a + 1) = BitVec.ofNat 64 c.wiring.compactBytes.length ∧
        HeaderIs S (R.wire.a + 1 + 1) (fun i => (wireTies c.runs c.start (R.wire.a + 1)).any fun p => p.2 == R.wire.a + 1 + 1 + i)
          (TransparentWiring.leWords c.wiring.compactBytes) 0) ∧
      (S 0 R.a = BitVec.ofNat 64 (c.wiring.blocks.length + 1) ∧
        ∀ k (hk : k < (R.claims S c.wiring).length), extAt S 0 (R.a + 1 + bin192.words * k) = (R.claims S c.wiring)[k].2 fun _ => 0))
      (hword.conseq (by rw [← hR3]; rfl) fun _ _ _ h => h) ?_).conseq
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.word, h.wire, h.batch⟩⟩ fun _ _ _ h => h
  rintro ⟨word, qs, base⟩ s4 hE4 ⟨hpt, hval, hqs, hbase, a4, b4, e4⟩
  dsimp only at hpt hval hqs hbase ⊢
  rw [hW3] at hpt hval hqs hbase a4 b4
  have ew : wireAt s4 c.wiring base = R.wire := by
    rw [hbase]; show WireAt.mk _ _ _ _ _ _ = WireAt.mk _ _ _ _ _ _
    rw [a4, b4]; rfl
  have hwa : s4.cur.apos = R.wire.a := by rw [a4]; rfl
  have hw := wireRun_spec hE4.inv hwf.explicit hwf.notLegacy hwf.hasBlocks hin hwf.blocksLe
    c.runs (hbits.imp fun _ _ h => HoldsL.mono hE4 (HoldsL.mono hE3 h)) base c.start
  dsimp only at hw
  rw [ew, hwa] at hw
  refine Spec.bind hw ?_
  rintro ⟨wires, checks, bb, ties⟩ s5 hE5 ⟨hcl, hch, -, hbb, a5, b5, e5⟩
  dsimp only at hcl hch hbb ⊢
  have hclaims : All₂ (IsClaim S s5) (word :: wires) (R.claims S c.wiring) :=
    .cons ⟨HoldsL.mono hE5 hpt, hval.mono hE5⟩ hcl
  have hlen : (word :: wires).length = c.wiring.blocks.length + 1 := by
    rw [List.length_cons, All₂.length hcl, List.length_map, WireAt.out, blockOut_length, List.length_zip,
      WireAt.shares, List.length_map, List.length_range]
    show min c.wiring.blocks.length c.wiring.blocks.length + 1 = _
    rw [Nat.min_self]
  have pa5 : s5.cur.apos = R.a := by rw [a5]; rfl
  have pb5 : s5.cur.sblocks = R.b := by rw [b5]; rfl
  have hbb' : bb = R.o := by rw [hbb, hbase]; rfl
  subst hbb'
  have hbt := batch_spec hE5.inv hclaims R.o (6 + c.sh.folds.sum + c.sh.final) c.tiling
  dsimp only at hbt
  rw [hlen, pa5, pb5] at hbt
  refine Spec.bind_T hbt ?_
  rintro ⟨r, v, residual⟩ s6 hE6 ⟨hr, hv6, hres, ⟨a6, b6, e6⟩, q6⟩
  dsimp only at hr hv6 hres ⊢
  have hall : All₂ (fun q f => Hid S s6 q f) (qs ++ checks ++ [residual])
      (R.queries S c.prod c.linear c.wiring c.runs bv c.tiling) :=
    All₂.append (All₂.append (hqs.imp fun _ _ h => (h.mono hE5).mono hE6) (hch.imp fun _ _ h => h.mono hE6)) (.cons hres .nil)
  refine Spec.bindT (foldBank_spec_cur hE6.inv q6 hall) ?_
  rintro bnk s7 hE7 ⟨hbank, a7, b7, q7, e7⟩
  have hnc : R.nc = 6 + c.sh.folds.sum + c.sh.final := rfl
  refine Spec.pure hE7.inv _ ⟨HoldsL.mono hE7 hr, hv6.mono hE7, ?_, ?_, ?_, q7, by rw [e7, e6, e5, e4, hep3]⟩
  · rw [b6, pb5, ← Nat.add_assoc] at hbank
    exact hbank
  · rw [a7, a6, pa5]; unfold runEndApos; rw [hnc]; omega
  · rw [b7, b6, pb5]; unfold runEndSblocks; rw [hnc]; omega

private theorem programPrefixRun_eq (c : TransparentHiding.Circuit) :
    (programPrefix c).run { cur := {}, epos := 0 } = programPrefixRun c := rfl

private theorem spec_post_at {α : Type} {S : Streams} {s : St bin192} {m : VM bin192 α}
    {c : Prop} {Q : α → St bin192 → Prop} {p : α × St bin192}
    (hp : m.run s = p) (h : Spec S s m c Q) : Ext S s p.2 c ∧ Q p.1 p.2 := by
  subst hp; exact h

private theorem spec_compose_eq {α β : Type} {S : Streams} {s : St bin192}
    {prog : VM bin192 β} {m : VM bin192 α} {f : α → VM bin192 β}
    {pre : α × St bin192} {c₁ c₂ c : Prop} {Q₁ : α → St bin192 → Prop} {Q : β → St bin192 → Prop}
    (heq : prog = (m >>= f))
    (hpreEq : m.run s = pre)
    (h₁ : Spec S s m c₁ Q₁)
    (h₂ : Spec S pre.2 (f pre.1) c₂ Q)
    (hc : (c₁ ∧ c₂) ↔ c) :
    Spec S s prog c Q := by
  subst heq; subst hpreEq
  exact (Spec.conseq ⟨h₁.1.trans h₂.1, h₂.2⟩ hc fun _ _ _ h => h)

private theorem spec_to_accepts_and_out {α : Type} {S : Streams} (m : VM bin192 α) {c : Prop}
    {Q : α → St bin192 → Prop}
    (h : Spec S ({ cur := {}, epos := 0 } : St bin192) m c Q) :
    (accepts (build {} m).2.prog S ↔ c) ∧ Q (build {} m).1 (build {} m).2 :=
  ⟨accepts_iff m {} 0 h.1, h.2⟩

attribute [local irreducible] TransparentHiding.program programPrefix programTail TransparentHiding.opening

private theorem program_fullSpec (c : TransparentHiding.Circuit) (hwf : CircuitWf c) (S : Streams) :
    Spec S ({ cur := {}, epos := 0 } : St bin192) (TransparentHiding.program c) (ProgramOk c S)
      (fun o _ => o.1 = (programPrefixRun c).2.cur.apos) := by
  have hpre := programPrefix_spec c hwf S
  have hpreAt := spec_post_at (programPrefixRun_eq c) hpre
  have hRlen : ((circuitRunAt c).point S).length = 6 + c.sh.folds.sum + c.sh.final := by
    simp [RunAt.point, circuitRunAt, runAt]
  have htail := programTail_spec c hwf S
    (ties := (programPrefixRun c).1.2.2.2.1) (batchBase := (programPrefixRun c).1.2.2.2.2)
    hpreAt.1.inv hpreAt.2.1 hpreAt.2.2.1 hpreAt.2.2.2.1 hRlen
  exact spec_compose_eq (f := fun x => programTail c x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (program_eq_prefix c) (programPrefixRun_eq c) hpre htail
    ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
     fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3, h4⟩, h5⟩⟩

/-- **Whole-program acceptance of `TransparentHiding.program c`**: the program accepts on `S` if and
only if `ProgramOk c S` holds, the opening starts at `(runEndApos, runEndSblocks)`, the returned
`lanes` equals `pre.2.cur.apos`, and the folded bank claim `hVal S pre.2 bank` evaluates to
`foldQ (R.lambda S) (R.queries ...)` on all pads `m`. -/
theorem program_accepts_iff (c : TransparentHiding.Circuit) (hwf : CircuitWf c) (S : Streams) :
    let R := circuitRunAt c
    let bv := (List.range c.publicWords).map fun j => wordBitsVals S (64 * j) 64
    let pre := programPrefixRun c
    let bank := pre.1.2.2.1
    (accepts (build {} (TransparentHiding.program c)).2.prog S ↔ ProgramOk c S) ∧
    (build {} (TransparentHiding.program c)).1.1 = pre.2.cur.apos ∧
    pre.2.cur.apos = runEndApos R c.wiring ∧
    pre.2.cur.sblocks = runEndSblocks R ∧
    (∀ m : Pads bin192, (hVal S pre.2 bank).1 + evalTermsVal m 0 (hVal S pre.2 bank).2 =
      foldQ (R.lambda S) ((R.queries S c.prod c.linear c.wiring c.runs bv c.tiling).map (· m))) :=
  let hpreAt := spec_post_at (programPrefixRun_eq c) (programPrefix_spec c hwf S)
  let hacc := spec_to_accepts_and_out (TransparentHiding.program c) (program_fullSpec c hwf S)
  ⟨hacc.1, hacc.2, hpreAt.2.2.2.2.1, hpreAt.2.2.2.2.2.1, hVal_eq S (programPrefixRun c).2 hpreAt.2.2.2.1⟩

/-- Direct producer of `PublicBitsOk` from an accepted hiding receiver program. -/
theorem program_publicBitsOk (c : TransparentHiding.Circuit) (hwf : CircuitWf c) (S : Streams)
    (hacc : accepts (build {} (TransparentHiding.program c)).2.prog S) :
    PublicBitsOk S c.start c.publicWords c.header :=
  ((program_accepts_iff c hwf S).1.1 hacc).2.1

/-- Direct producer of `WordBitsOk` from an accepted hiding receiver program. -/
theorem program_wordBitsOk (c : TransparentHiding.Circuit) (hwf : CircuitWf c) (S : Streams)
    (hacc : accepts (build {} (TransparentHiding.program c)).2.prog S) {j : Nat} (hj : j < c.publicWords) :
    WordBitsOk S (64 * j) 64 :=
  (program_publicBitsOk c hwf S hacc).1 j hj

/-- Direct producer of `PackedOk` from an accepted hiding receiver program. -/
theorem program_packedOk (c : TransparentHiding.Circuit) (hwf : CircuitWf c) (S : Streams)
    (hacc : accepts (build {} (TransparentHiding.program c)).2.prog S) {k : Nat} (hk : k < (c.publicWords + 2) / 3) :
    let p := min (3 * k) (c.publicWords - 3)
    let pad := 3 - min 3 c.publicWords
    let off := c.start + p - pad
    let fixed := (List.range pad).foldl (fun v i => v + bin192.limb i (c.header.getD (off + i) 0)) 0
    PackedOk S off (List.replicate pad [] ++ (((List.range c.publicWords).map fun j => wordBitsVals S (64 * j) 64).drop p).take 3) fixed :=
  (program_publicBitsOk c hwf S hacc).2 k hk

/-- Direct producer of `PaddingOk` from an accepted hiding receiver program. -/
theorem program_paddingOk (c : TransparentHiding.Circuit) (hwf : CircuitWf c) (S : Streams)
    (hacc : accepts (build {} (TransparentHiding.program c)).2.prog S) :
    PaddingOk S c :=
  ((program_accepts_iff c hwf S).1.1 hacc).2.2.1

/-- Direct producer of `HidingOpened` from an accepted hiding receiver program. -/
theorem program_hidingOpened (c : TransparentHiding.Circuit) (hwf : CircuitWf c) (S : Streams)
    (hacc : accepts (build {} (TransparentHiding.program c)).2.prog S) :
    let R := circuitRunAt c
    let bitsCount := 64 * c.publicWords + (if c.contextBytes % 8 == 0 then 0 else 128 + 8 * (c.contextBytes % 8))
    let g := TransparentMachine.upTo 25 (4 * bitsCount - 1)
    let pre := programPrefixRun c
    let bank := pre.1.2.2.1
    HidingOpened S c.sh (c.header.length - 4) g pre.2.cur (codePointL (c.sh.folds.headD 0) (R.point S))
      (R.value S c.wiring) c.bank (hVal S pre.2 bank).1 (hVal S pre.2 bank).2 :=
  ((program_accepts_iff c hwf S).1.1 hacc).2.2.2.2

/-- Direct producer of `GrindHighOk` from an accepted hiding receiver program. -/
theorem program_grindHighOk (c : TransparentHiding.Circuit) (hwf : CircuitWf c) (S : Streams)
    (hacc : accepts (build {} (TransparentHiding.program c)).2.prog S) :
    let bitsCount := 64 * c.publicWords + (if c.contextBytes % 8 == 0 then 0 else 128 + 8 * (c.contextBytes % 8))
    let g := TransparentMachine.upTo 25 (4 * bitsCount - 1)
    let pre := programPrefixRun c
    GrindHighOk S c.sh (openingRest c.sh (c.header.length - 4) 4 pre.2.cur.apos pre.2.cur.sblocks g).bits :=
  (program_hidingOpened c hwf S hacc).2.2.2.1

end Program

#assert_std_axioms facs_split halves_spec halvesAt_spec wordTrue_bankTerms hid_zero_of_wordTrue
  bankWeight_eq_mle bankWeight_spec wordBits_spec checkPacked_spec publicBits_spec checkPadding_spec
  checkPadding_lt publicBits_words grindHigh_spec grind_pow_zero hidingOpening_spec
  verifyAt_of_rounds_withWord hidingOpened_ring foldBank_spec_cur circuitWf_of_bool program_accepts_iff
  program_publicBitsOk program_wordBitsOk program_packedOk program_paddingOk program_hidingOpened program_grindHighOk

end PanZk.Zkvm.TransparentHidingOpeningSpec

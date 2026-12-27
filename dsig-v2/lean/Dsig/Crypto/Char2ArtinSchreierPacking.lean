-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.Hilbert90TracePackingFrobenius
import Dsig.Prelude.FinDist
import Dsig.Tactics.StdAxioms

/-!
# Trace packing in the two binary challenge fields

The relative trace of the quintic extension at `a` is `a₀ + a₃`. Inverting
the resulting five-by-five pairing gives the five columns in `dualWord`.
The absolute trace is then the two-bit parity on the base word. The bit
numbers below are those of the actual opening, `Dsig.Spine.extBit`.

The privacy experiment observes the masked claims, the challenge (which
may depend on those claims), and the response. It does not reveal the
committed pads or their squares. This does not turn a full-width one-time
pad in the slab into a trace-zero pad.
-/
namespace Dsig.Crypto.Char2ArtinSchreierPacking
open Dsig.Piop Dsig.Piop.Twist Dsig.BinField CommRingOps LawfulCommRing
open Dsig.Crypto.Hilbert90TracePacking
open Dsig.Prelude.FinDist

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace Trace320
open Dsig.Spine.IntMulOrder (mul_eq_mulK mulK mulL mul_self_eq_sqK sqK sqL gf_char2)

def mk (a b c d e : GF2_64) : BinExt320 := ⟨[a,b,c,d,e], rfl⟩

def tr (x : BinExt320) : Bool :=
  Trace64.tr (add (coeff x.1 0) (coeff x.1 3))

theorem tr_add (x y : BinExt320) : tr (add x y) = (tr x ^^ tr y) := by
  show Trace64.tr (add (coeff (padd x.1 y.1) 0) (coeff (padd x.1 y.1) 3)) = _
  rw [coeff_padd, coeff_padd, add_add_add_comm, Trace64.tr_add]
  rfl

def unit (e : Nat) (x : GF2_64) : BinExt320 :=
  mk (if e = 0 then x else zero) (if e = 1 then x else zero)
    (if e = 2 then x else zero) (if e = 3 then x else zero) (if e = 4 then x else zero)

def primal (p : Nat) := unit (p / 64) (GF2_64.ofNat (2^(p%64)))

def dualWord (e : Nat) (w : GF2_64) : BinExt320 :=
  match e with
  | 0 => mk w w w zero w
  | 1 => mk w zero zero w w
  | 2 => mk w zero zero w zero
  | 3 => mk zero w w zero w
  | _ => mk w w zero w zero

def dual (p : Nat) := dualWord (p/64) (Trace64.dualX (p%64))

set_option maxHeartbeats 1200000 in
theorem tr_mul_dualWord (x : BinExt320) (w : GF2_64) (i : Nat) (hi : i < 5) :
    tr (mul x (dualWord i w)) = Trace64.tr (mul (coeff x.1 i) w) := by
  rw [mul_eq_mulK]
  obtain ⟨l, hl⟩ := x
  match l, hl with
  | [a,b,c,d,e], _ =>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with h|h|h|h|h <;>
      subst i <;>
      simp only [tr, dualWord, mk, mulK, mulL, coeff, LawfulCommRing.mul_zero,
        add_zero, zero_add, Trace64.tr_add] <;> grind

theorem pluck (x : BinExt320) (p : Nat) (hp : p < 320) :
    tr (mul x (dual p)) = Dsig.Spine.extBit x p := by
  rw [dual, tr_mul_dualWord _ _ _ (by omega), Trace64.pluck _ _ (by omega)]
  rfl

theorem coeff_unit (e : Nat) (w : GF2_64) (i : Nat) (hi : i < 5) :
    coeff (unit e w).1 i = if e = i then w else zero := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with h|h|h|h|h <;> subst i <;> rfl

theorem primal_bit (j k : Nat) (hk : k < 320) :
    Dsig.Spine.extBit (primal j) k = decide (j = k) := by
  unfold Dsig.Spine.extBit primal
  rw [coeff_unit _ _ _ (by omega)]
  split
  · show (2^(j%64) % 2^64).testBit (k%64) = _
    rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))),
      Nat.testBit_two_pow]
    simp only [decide_eq_decide]
    omega
  · show (0 : Nat).testBit (k%64) = _
    rw [Nat.zero_testBit, decide_eq_false (show ¬ j = k by omega)]

def basis : DualBasis BinExt320 320 where
  tr := tr
  tr_zero := by decide
  tr_add := tr_add
  primal := primal
  dual := dual
  biorth := fun j k _ hk => (pluck (primal j) k hk).trans (primal_bit j k hk)

theorem spans (x : BinExt320) : packBits basis (traceBits basis x) = x := by
  apply Dsig.Spine.extBit_inj
  intro k hk
  rw [← pluck _ k hk, ← pluck x k hk]
  exact dualBasis_bit_pluck_exact basis (traceBits basis x) k hk

theorem tr_sq (x : BinExt320) : tr (mul x x) = tr x := by
  apply tr_sq_of_basis basis spans
  intro j hj
  change tr (mul (primal j) (primal j)) = tr (primal j)
  rw [mul_self_eq_sqK]
  rcases (show j/64 = 0 ∨ j/64 = 1 ∨ j/64 = 2 ∨ j/64 = 3 ∨ j/64 = 4 by omega)
    with h|h|h|h|h <;>
    simp [tr, primal, unit, h, mk, sqK, sqL, coeff, LawfulCommRing.mul_zero,
      add_zero, zero_add, add_self_char2 gf_char2, Trace64.tr_sq_monomial _ (Nat.mod_lt j (by decide : 0 < 64))]

noncomputable def field : TraceField BinExt320 where
  dim := 320
  basis := basis
  spans := spans
  elems := BinExt320.elems
  nodup := BinExt320.nodup_elems
  cover := BinExt320.mem_elems
  tr_sq := tr_sq
  c1 := primal 61
  tr_c1 := by kernel_decide

theorem hilbert90 (z : BinExt320) : tr z = false ↔ ∃ t, artinSchreier t = z :=
  char2_trace_zero_iff_artin_schreier field z

open FrobeniusSum

-- X^61 is in the base field. Keep the kernel evaluation on one word.
private def liftWord (x : GF2_64) := mk x zero zero zero zero

private theorem lift_square (x : GF2_64) :
    mul (liftWord x) (liftWord x) = liftWord (mul x x) := by
  rw [mul_self_eq_sqK]
  apply K.ext
  simp only [liftWord, mk, sqK, sqL, LawfulCommRing.mul_zero, add_zero]

private theorem lift_sum (n : Nat) (x a : GF2_64) :
    frobSumGo n (liftWord x) (liftWord a) = liftWord (frobSumGo n x a) := by
  induction n generalizing x a with
  | zero => rfl
  | succ n ih =>
    rw [frobSumGo, lift_square, frobSumGo]
    exact ih (mul x x) (add a x)

theorem absolute (x : BinExt320) : frobSum x 320 = if tr x then one else zero := by
  have e : frobSumGo 320 (GF2_64.ofNat (2^61)) zero = one := by kernel_decide
  have h := lift_sum 320 (GF2_64.ofNat (2^61)) zero
  rw [e] at h
  change frobSumGo 320 (primal 61) zero = (one : BinExt320) at h
  rw [frobSumGo_eq, zero_add] at h
  exact FrobeniusSum.trace_is_frobenius_sum field h x

end Trace320

section Batch
variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] (K : TraceField F)

/-- The error count for a trace-one claim among M, with one square of the
response and independent field challenges. -/
theorem one_square (M : Nat) (Z U t : Nat → F) (r b : F) (k : Nat)
    (hk : k < M) (bad : K.basis.tr (Z k) = true) (answer : List F → F) :
    ((tuples K.elems M).filter fun δ => blindedAccept K M Z U t r b δ (answer δ)).length
        ≤ (2 ^ K.dim) ^ (M - 1) ∧
      (tuples K.elems M).length = (2 ^ K.dim) ^ M := by
  have h := frigo_shelat_batched_hilbert90_one_square K M Z U t r b k hk bad answer K.elems K.nodup
  rw [binary_field_card K] at h
  exact ⟨h, by rw [tuples_length_pow, binary_field_card K]⟩


/-- One tape contains the M independent pads followed by the response mask. -/
def hints (M : Nat) (Z : Nat → F) (coins : List F) :=
  (List.range M).map fun i => add (Z i) (artinSchreier (coins.getD i zero))

def view (M : Nat) (challenge : List F → List F) (Z : Nat → F) (coins : List F) :
    List F × List F × F :=
  let u := hints M Z coins
  let δ := challenge u
  (u, δ, add (coins.getD M zero) (wsum δ (fun i => coins.getD i zero) M))

def experiment (M : Nat) (challenge : List F → List F) (Z : Nat → F) :
    SampleDist (List F × List F × F) where
  card := (tuples K.elems (M+1)).length
  cardPos := by rw [tuples_length_pow, binary_field_card K]; exact Nat.pow_pos (Nat.pow_pos (by decide))
  sample i := view M challenge Z ((tuples K.elems (M+1)).get i)

private def translate (M : Nat) (challenge : List F → List F) (Z d : Nat → F) (c : List F) :=
  (List.range (M+1)).map fun i =>
    add (c.getD i zero) (if i = M then wsum (challenge (hints M Z c)) d M else d i)

omit [DecidableEq F] in
private theorem read_translate (M : Nat) (challenge : List F → List F) (Z d : Nat → F)
    (c : List F) (i : Nat) (hi : i ≤ M) :
    (translate M challenge Z d c).getD i zero =
      add (c.getD i zero) (if i = M then wsum (challenge (hints M Z c)) d M else d i) := by
  unfold translate
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : i < M+1)]
  rfl

omit [DecidableEq F] in
include K in
private theorem same_hints (M : Nat) (challenge : List F → List F) (Z W d : Nat → F)
    (hd : ∀ i, i < M → artinSchreier (d i) = add (Z i) (W i)) (c : List F) :
    hints M W (translate M challenge Z d c) = hints M Z c := by
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  rw [read_translate _ _ _ _ _ _ (Nat.le_of_lt lt), ite_eq_right (Nat.ne_of_lt lt),
    artinSchreier_add K, hd i lt]
  rw [add_comm (Z i) (W i), ← add_assoc (W i), add_comm (W i), add_assoc,
    add_cancel_left_char2 (traceChar2 K), add_comm]

omit [DecidableEq F] in
include K in
private theorem shift_twice (M : Nat) (challenge : List F → List F) (Z W d : Nat → F)
    (hd : ∀ i, i < M → artinSchreier (d i) = add (Z i) (W i))
    (c : List F) (hc : c.length = M+1) :
    translate M challenge W d (translate M challenge Z d c) = c := by
  apply List.ext_getElem
  · simp [translate, hc]
  intro i h1 h2
  have hi : i ≤ M := by omega
  have same := read_translate M challenge W d (translate M challenge Z d c) i hi
  rw [same_hints K _ _ _ _ _ hd, read_translate M challenge Z d c i hi, add_assoc, addSelf K, add_zero,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2] at same
  exact same

omit [DecidableEq F] in
include K in
private theorem same_view (M : Nat) (challenge : List F → List F) (Z W d : Nat → F)
    (hd : ∀ i, i < M → artinSchreier (d i) = add (Z i) (W i)) (c : List F) :
    view M challenge W (translate M challenge Z d c) = view M challenge Z c := by
  unfold view
  dsimp only
  rw [same_hints K _ _ _ _ _ hd, read_translate _ _ _ _ _ _ (Nat.le_refl M), ite_eq_left rfl]
  have h (δ : List F) :
      wsum δ (fun i => (translate M challenge Z d c).getD i zero) M =
        add (wsum δ (fun i => c.getD i zero) M) (wsum δ d M) := by
    rw [← wsum_add]
    apply wsum_congr
    intro i hi
    rw [read_translate _ _ _ _ _ _ (Nat.le_of_lt hi), ite_eq_right (Nat.ne_of_lt hi)]
  rw [h, add_add_add_comm, addSelf K, add_zero]

/-- The translation can be indexed into the uniform tuple list in both directions. -/
private def permute (M : Nat) (challenge : List F → List F) (Z d : Nat → F)
    (i : Fin (tuples K.elems (M+1)).length) : Fin (tuples K.elems (M+1)).length :=
  let c := translate M challenge Z d ((tuples K.elems (M+1)).get i)
  ⟨_, List.idxOf_lt_length_of_mem ((mem_tuples_iff_length K.elems _ c).mpr
    ⟨by simp [c, translate], fun x _ => K.cover x⟩)⟩

private theorem read_permute (M : Nat) (challenge : List F → List F) (Z d : Nat → F)
    (i : Fin (tuples K.elems (M+1)).length) :
    (tuples K.elems (M+1)).get (permute K M challenge Z d i) =
      translate M challenge Z d ((tuples K.elems (M+1)).get i) :=
  List.getElem_idxOf _

private theorem undo (M : Nat) (challenge : List F → List F) (Z W d : Nat → F)
    (hd : ∀ i, i < M → artinSchreier (d i) = add (Z i) (W i))
    (i : Fin (tuples K.elems (M+1)).length) :
    permute K M challenge W d (permute K M challenge Z d i) = i := by
  have hc := ((mem_tuples_iff_length K.elems (M+1) _).mp
    (List.get_mem (tuples K.elems (M+1)) i)).1
  apply Fin.ext
  change (tuples K.elems (M+1)).idxOf
    (translate M challenge W d ((tuples K.elems (M+1)).get (permute K M challenge Z d i))) = i.val
  rw [read_permute, shift_twice K _ _ _ _ _ hd _ hc]
  exact (tuples_nodup K.elems K.nodup _).idxOf_getElem i.val i.isLt

/-- Exact hiding of the whole interactive message view, for any common trace
vector. Translating the last mask uses the challenge after matching the hints. -/
theorem tv_zero (M : Nat) (challenge : List F → List F) (Z W : Nat → F)
    (equal : ∀ i, i < M → K.basis.tr (Z i) = K.basis.tr (W i)) :
    (SampleDist.tv (experiment K M challenge Z) (experiment K M challenge W)).num = 0 := by
  have roots (i : Nat) : ∃ t : F, i < M → artinSchreier t = add (Z i) (W i) := by
    by_cases h : i < M
    · obtain ⟨t, ht⟩ := (char2_trace_zero_iff_artin_schreier K (add (Z i) (W i))).mp
        (by rw [K.basis.tr_add, equal i h, Bool.xor_self])
      exact ⟨t, fun _ => ht⟩
    · exact ⟨zero, fun hi => False.elim (h hi)⟩
  let d i := Classical.choose (roots i)
  have hd : ∀ i, i < M → artinSchreier (d i) = add (Z i) (W i) :=
    fun i => Classical.choose_spec (roots i)
  refine sampleDist_tv_zero_of_bijection _ _ rfl (permute K M challenge Z d)
    (permute K M challenge W d) (undo K M challenge Z W d hd)
    (undo K M challenge W Z d (fun i hi => (hd i hi).trans (add_comm _ _))) ?_
  intro i
  change Fin (tuples K.elems (M+1)).length at i
  change view M challenge W ((tuples K.elems (M+1)).get (permute K M challenge Z d i)) =
    view M challenge Z ((tuples K.elems (M+1)).get i)
  rw [read_permute, same_view K _ _ _ _ _ hd]

/-- Non-Boolean inputs have a set bit above bit zero. Batch those high
coordinates directly, using the same one-square verifier. -/
theorem boolean_batch (T : ChallengeField) (B : TraceField T.E) (width : B.dim = T.bits)
    (pluck : ∀ x : T.E, ∀ i, i < T.bits → traceBits B.basis x i = Dsig.Spine.extBit x i)
    (x : T.E) (bad : x ≠ zero ∧ x ≠ one) (U t : Nat → T.E) (r b : T.E)
    (answer : List T.E → T.E) :
    ((tuples B.elems (T.bits-1)).filter fun δ =>
      blindedAccept B (T.bits-1) (fun j => mul x (B.basis.dual (j+1))) U t r b δ (answer δ)).length
      ≤ (2^T.bits)^(T.bits-1-1) := by
  have h : ∃ k, 0 < k ∧ k < T.bits ∧ Dsig.Spine.extBit x k = true := by
    apply Classical.byContradiction
    intro h
    have hx := Dsig.Spine.eq_ind_of_extBit (F := T) x (fun k hk lt =>
      Bool.eq_false_iff.mpr (fun e => h ⟨k,hk,lt,e⟩))
    cases hb : Dsig.Spine.extBit x 0 <;> rw [hb] at hx
    · exact bad.1 hx
    · exact bad.2 hx
  obtain ⟨k,hk,lt,bit⟩ := h
  have high : B.basis.tr (mul x (B.basis.dual (k-1+1))) = true := by
    rw [Nat.sub_add_cancel hk]
    exact (pluck x k lt).trans bit
  have count := (one_square B (T.bits-1) (fun j => mul x (B.basis.dual (j+1)))
    U t r b (k-1) (by omega) high answer).1
  exact Nat.le_trans count (Nat.le_of_eq (congrArg (fun m : Nat => (2^m)^(T.bits-1-1)) width))

end Batch

/-- The trace basis is the bit numbering of the shipped extension, with
no padding or reserved coordinate. -/
structure WireTrace (T : ChallengeField) where
  model : TraceField T.E
  width : model.dim = T.bits
  pluck : ∀ x : T.E, ∀ k, k < T.bits → traceBits model.basis x k = Dsig.Spine.extBit x k

noncomputable def wire192 : WireTrace bin192 :=
  ⟨Trace192.field, rfl, Trace192.traceBits_eq_extBit⟩

noncomputable def wire320 : WireTrace bin320 :=
  ⟨Trace320.field, rfl, Trace320.pluck⟩

section Wire
variable {T : ChallengeField} (B : WireTrace T)

/-- Every full-width slot, including trace-one elements, round trips. -/
theorem repack (x : T.E) : packBits B.model.basis (Dsig.Spine.extBit x) = x := by
  refine Eq.trans ?_ (B.model.spans x)
  apply sumTo_congr
  intro i hi
  have h := B.pluck x i (by rwa [← B.width])
  simp only [h]

/-- With a field-valued input, all the nonconstant bits are the trace-zero
claims. No premise about the dual basis remains for either concrete tower. -/
theorem wire_boolean (x : T.E) (bad : x ≠ zero ∧ x ≠ one) (U t : Nat → T.E)
    (r b : T.E) (answer : List T.E → T.E) :
    ((tuples B.model.elems (T.bits-1)).filter fun δ =>
      blindedAccept B.model (T.bits-1) (fun j => mul x (B.model.basis.dual (j+1))) U t r b δ (answer δ)).length
      ≤ (2^T.bits)^(T.bits-1-1) :=
  boolean_batch T B.model B.width B.pluck x bad U t r b answer

/-- A slot has the same trace with or without its Artin–Schreier pad. -/
theorem trace_preserved (x t : T.E) :
    B.model.basis.tr (add x (artinSchreier t)) = B.model.basis.tr x := by
  rw [B.model.basis.tr_add, tr_artinSchreier B.model, Bool.xor_false]

end Wire

/-- For a full-width bank, the old prover stored each draw in a polynomial
and concatenated copies. The new one takes consecutive slices of one tape.
The batch is the suffix. No trace assumption, even on a single slot. -/
def collectPads {α : Type} : List Nat → List α → List α
  | [], tape => tape
  | d :: ds, tape => tape.take (d+1) ++ collectPads ds (tape.drop (d+1))

theorem collect_eq {α : Type} (ds : List Nat) (tape : List α) :
    collectPads ds tape = tape := by
  induction ds generalizing tape with
  | nil => rfl
  | cons d ds ih => rw [collectPads, ih, List.take_append_drop]

/-- Equal outputs on each individual tape also preserve the distribution
under arbitrary sampling and arbitrary observation of the committed bank. -/
theorem full_bank_tv {T : ChallengeField} (B : WireTrace T) {O : Type} [DecidableEq O]
    (ds : List Nat) (draw : SampleDist (List T.E)) (observe : List T.E → O) :
    (SampleDist.tv
      (draw.map fun xs => observe (collectPads ds xs))
      (draw.map fun xs => observe (xs.map fun x => packBits B.model.basis (Dsig.Spine.extBit x)))).num = 0 := by
  have h : (fun x : T.E => packBits B.model.basis (Dsig.Spine.extBit x)) = id := funext (repack B)
  simp only [collect_eq, h, List.map_id]
  exact sampleDist_tv_self _

#assert_std_axioms wire192 wire320 repack wire_boolean trace_preserved collect_eq full_bank_tv Trace320.absolute
#assert_std_axioms Trace320.pluck Trace320.spans Trace320.tr_sq Trace320.hilbert90 one_square boolean_batch tv_zero
end Dsig.Crypto.Char2ArtinSchreierPacking

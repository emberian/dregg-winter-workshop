-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.WhirKeccakVerifier
import Dsig.Piop.SparseMvIntPoly
import Dsig.Piop.TwistMleAlgebra
import Dsig.Tactics.StdAxioms

/-!
# The shared shift blocks of the WHIR terminal check

The final check multiplies each constraint's coefficient by `eq(head, r)`: `r` are the sumcheck
challenges drawn after the constraint was added, `head` its point without the variables of the final
polynomial. A constraint from before the rounds uses the challenges of all rounds, one that a round adds
those of the rounds after it. At a power point `(y, y^2, y^4, ...)` one factor `(1 - r) + h (2r - 1)` and
one squaring of `h` per challenge do this; `fTerm` does it that way for an out-of-domain point
(`kind 1`). For a base-field shift point (`kind 2`) it uses polynomials that these terms share:
`shiftBlocks` expands the `k` challenges of each round after round 0 into `2^k` coefficients, and
`applyShiftBlocks` evaluates one block for each round after the one that added the term, each at the
power of `y` the previous one left.

This file models both loops and proves that they return the same accumulator and the same point
(`applyBlocks_eq_termLoop`), and that the accumulator gains `eq` at the power point
(`applyBlocks_eq`, with dsig's `eqPoints`), over any `LawfulCommRing`. One of these is dsig's `Ext5`, the
model of `F_p[X] / (X^5 - X - 5)`, in which the emitted code computes. At a shift point `y` is in the base
field.

A challenge sends the coefficients `cs` to `low ++ high`: the children of `cs[j]` are at `j` and
`j + cs.length`.

The emitted evaluation takes two coefficients per pass. A round without challenges would have one
coefficient; `profileFits` rules it out, with 2 or 3 challenges in each round after round 0.

No theorem here is about the emitted code. The guard at the end compares it with the models on fixed
inputs: it runs the bytecode of a probe program made of the verifier's `loadFinal` and `sumTerms`, and
compares the sum after each term. `sumTerms` contains `shiftBlocks` and calls `fTerm`, which contains
`applyShiftBlocks`. The probe is not the deployed verifier: its `fTerm` also copies `SUM` after each
term, it writes the results of the rounds before the final check to memory itself, it has no terms of
the claims (`kind 0`), and it does not compare `SUM` with the claim.
-/
namespace Dreggference.Evm.WhirTerminalSplit

set_option autoImplicit false
open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Piop.UniPoly (evalCoeffs evalCoeffs_scale)
open Dsig.Piop.Twist (eqBit eqBit_comm eqPoints eq_fold_bit)

variable {R : Type}

/-! ## The models -/

section Model
variable [CommRingOps R]

/-- One challenge: `low = p - r p` stays at `j`, `high = r p - low` goes to `j + HALF`. -/
def splitStep (cs : List R) (r : R) : List R :=
  cs.map (fun p => sub p (mul r p)) ++ cs.map (fun p => sub (mul r p) (sub p (mul r p)))

/-- `shiftBlocks`: the block of one round, constant coefficient first. -/
def block (rs : List R) : List R := rs.foldl splitStep [one]

example : block [2, 3] = [(2 : Int), -6, -5, 15] := by decide

/-- `applyShiftBlocks`: the accumulator and the point after the given rounds. -/
def applyBlocks : List (List R) → R → R → R × R
  | [], acc, y => (acc, y)
  | rs :: rounds, acc, y =>
    applyBlocks rounds (mul acc (evalCoeffs (block rs) y)) (ringPow y (block rs).length)

/-- `(1 - r) + h (2 r - 1)`. -/
def factor (r h : R) : R := add (sub one r) (mul h (sub (add r r) one))

/-- The loop of `fTerm` for `kind 1`: the accumulator and the point after the given challenges. -/
def termLoop : List R → R → R → R × R
  | [], acc, h => (acc, h)
  | r :: rs, acc, h => termLoop rs (mul acc (factor r h)) (mul h h)

end Model

/-! ## The two loops agree -/

private theorem splitStep_length [CommRingOps R] (cs : List R) (r : R) :
    (splitStep cs r).length = cs.length + cs.length := by
  simp [splitStep]

/-- The block of `k` challenges has `2 ^ k` coefficients. -/
theorem block_length [CommRingOps R] (rs : List R) : (block rs).length = 2 ^ rs.length := by
  have h : ∀ cs : List R, (rs.foldl splitStep cs).length = cs.length * 2 ^ rs.length := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      intro cs
      rw [List.foldl_cons, ih, splitStep_length, List.length_cons, Nat.pow_succ', ← Nat.mul_assoc,
        Nat.mul_two]
  simpa [block] using h [one]

variable [LawfulCommRing R]

private theorem ringPow_add (y : R) (a : Nat) : ∀ b, ringPow y (a + b) = mul (ringPow y a) (ringPow y b)
  | 0 => (LawfulCommRing.mul_one _).symm
  | b + 1 => by
    rw [Nat.add_succ, ringPow, ringPow, ringPow_add y a b, ← mul_assoc, mul_comm y, mul_assoc]

private theorem evalCoeffs_append (y : R) : ∀ ps qs : List R,
    evalCoeffs (ps ++ qs) y = add (evalCoeffs ps y) (mul (ringPow y ps.length) (evalCoeffs qs y))
  | [], qs => by simp [evalCoeffs, ringPow, LawfulCommRing.one_mul, LawfulCommRing.zero_add]
  | c :: cs, qs => by
    simp only [List.cons_append, List.length_cons, evalCoeffs, ringPow, evalCoeffs_append y cs qs,
      left_distrib, add_assoc, mul_assoc]

/-- A challenge multiplies the block's value by the factor at `y ^ HALF`. -/
theorem evalCoeffs_splitStep (cs : List R) (r y : R) :
    evalCoeffs (splitStep cs r) y = mul (evalCoeffs cs y) (factor r (ringPow y cs.length)) := by
  have low : (fun p => sub p (mul r p)) = mul (sub one r) := by
    funext p; rw [sub_mul, LawfulCommRing.one_mul]
  have high : (fun p => sub (mul r p) (sub p (mul r p))) = mul (sub (add r r) one) := by
    funext p
    rw [sub_mul, right_distrib, LawfulCommRing.one_mul, sub_eq_add_neg, sub_eq_add_neg, neg_add,
      neg_neg, add_comm (neg p), ← add_assoc, ← sub_eq_add_neg]
  rw [splitStep, evalCoeffs_append, low, high, evalCoeffs_scale, evalCoeffs_scale,
    List.length_map, factor, left_distrib, mul_comm (sub one r), ← mul_assoc,
    mul_comm (evalCoeffs cs y) (mul _ _)]

private theorem termLoop_foldl (acc y : R) : ∀ rs cs : List R,
    termLoop rs (mul acc (evalCoeffs cs y)) (ringPow y cs.length) =
      (mul acc (evalCoeffs (rs.foldl splitStep cs) y),
        ringPow y (rs.foldl splitStep cs).length)
  | [], _ => rfl
  | r :: rs, cs => by
    rw [termLoop, mul_assoc, ← evalCoeffs_splitStep, ← ringPow_add, ← splitStep_length cs r,
      termLoop_foldl acc y rs, List.foldl_cons]

private theorem termLoop_block (rs : List R) (acc y : R) :
    termLoop rs acc y = (mul acc (evalCoeffs (block rs) y), ringPow y (block rs).length) := by
  have h := termLoop_foldl acc y rs [one]
  rw [block]
  simpa only [evalCoeffs, List.length_singleton, ringPow, mul_zero, add_zero,
    LawfulCommRing.mul_one] using h

private theorem termLoop_append : ∀ (rs ss : List R) (acc y : R),
    termLoop (rs ++ ss) acc y = termLoop ss (termLoop rs acc y).1 (termLoop rs acc y).2
  | [], _, _, _ => rfl
  | _ :: rs, ss, _, _ => termLoop_append rs ss _ _

/-- The shared blocks give what one factor per challenge gives, for rounds of any sizes. -/
theorem applyBlocks_eq_termLoop : ∀ (rounds : List (List R)) (acc y : R),
    applyBlocks rounds acc y = termLoop rounds.flatten acc y
  | [], _, _ => rfl
  | rs :: rounds, acc, y => by
    rw [applyBlocks, applyBlocks_eq_termLoop rounds, List.flatten_cons, termLoop_append,
      termLoop_block rs]

/-! ## Both multiply by `eq` at the power point -/

private theorem ringPow_sq (x : R) : ∀ n, ringPow (mul x x) n = ringPow x (2 * n)
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, ringPow, ringPow, ringPow, ringPow_sq x n, mul_assoc]

private theorem factor_eq (r h : R) : factor r h = eqBit h r := by
  have := eq_fold_bit r h one
  simp only [LawfulCommRing.mul_one] at this
  rw [eqBit_comm, ← this, factor, sub_eq_add_neg r, sub_eq_add_neg one r, neg_add, neg_neg,
    add_comm (neg one), ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- `[y, y^2, y^4, ...]`, `n` entries: the same list as `powerPoint` in dsig's `PiopZkSound.lean`, which
asks for a `LawfulField`. -/
def powerPoint [CommRingOps R] (y : R) : Nat → List R
  | 0 => []
  | n + 1 => y :: powerPoint (mul y y) n

/-- One factor per challenge is `eq` at the power point. -/
theorem termLoop_eq : ∀ (rs : List R) (acc y : R),
    termLoop rs acc y =
      (mul acc (eqPoints (powerPoint y rs.length) rs), ringPow y (2 ^ rs.length))
  | [], acc, y => by
    simp [termLoop, eqPoints, powerPoint, ringPow, LawfulCommRing.mul_one]
  | r :: rs, acc, y => by
    rw [termLoop, termLoop_eq rs, List.length_cons, powerPoint, eqPoints, factor_eq, mul_assoc,
      ringPow_sq, Nat.pow_succ, Nat.mul_comm 2]

/-- The block of a round evaluates at `y` to `eq((y, y^2, y^4, ...), r)`. -/
theorem block_eval (rs : List R) (y : R) :
    evalCoeffs (block rs) y = eqPoints (powerPoint y rs.length) rs := by
  have h := congrArg Prod.fst ((termLoop_block rs one y).symm.trans (termLoop_eq rs one y))
  simpa only [LawfulCommRing.one_mul] using h

/-- The shift polynomial of a round at `y`: `∏ ((1 - r_i) + y^(2^i) (2 r_i - 1))` over its challenges. -/
def shiftPoly [CommRingOps R] (rs : List R) (y : R) : R :=
  (rs.zipIdx.map fun (r, i) => factor r (ringPow y (2 ^ i))).foldr mul one

private theorem termLoop_prod (y : R) : ∀ (rs : List R) (acc : R) (n : Nat),
    (termLoop rs acc (ringPow y (2 ^ n))).1 =
      mul acc (((rs.zipIdx n).map fun (r, i) => factor r (ringPow y (2 ^ i))).foldr mul one)
  | [], acc, _ => (LawfulCommRing.mul_one acc).symm
  | r :: rs, acc, n => by
    rw [termLoop, ← ringPow_add, ← Nat.two_mul, ← Nat.pow_succ', termLoop_prod y rs, mul_assoc]
    rfl

/-- The block of a round evaluates at `y` to the round's shift polynomial. -/
theorem block_eval_prod (rs : List R) (y : R) : evalCoeffs (block rs) y = shiftPoly rs y := by
  have h := termLoop_prod y rs one 0
  rw [show ringPow y (2 ^ 0) = y from LawfulCommRing.mul_one y, termLoop_block] at h
  simpa only [LawfulCommRing.one_mul, shiftPoly] using h

/-- The shared blocks multiply the accumulator by `eq` at the power point over the challenges of
all the rounds, and return the point that one squaring per challenge gives. -/
theorem applyBlocks_eq (rounds : List (List R)) (acc y : R) :
    applyBlocks rounds acc y =
      (mul acc (eqPoints (powerPoint y rounds.flatten.length) rounds.flatten),
        ringPow y (2 ^ rounds.flatten.length)) := by
  rw [applyBlocks_eq_termLoop, termLoop_eq]

/-! ## The emitted `loadFinal` and `sumTerms` on fixed inputs -/

section Emitted
open Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.WhirKeccak

-- The theorems hold for the type that the guard below computes in.
example (rounds : List (List Ext5)) (acc y : Ext5) :
    applyBlocks rounds acc y = termLoop rounds.flatten acc y := applyBlocks_eq_termLoop rounds acc y

private def words (a : Ext5) : List Nat := a.toCoeffs.map (·.val)

/-- `n` elements of `Ext5` with the limbs `f 0, f 1, ...` mod `p`. -/
private def exts (n : Nat) (f : Nat → Nat) : List Ext5 := (List.range n).map fun i =>
  let l j := Fp61.ofNat (f (5 * i + j))
  ⟨l 0, l 1, l 2, l 3, l 4⟩

/-- Challenges: the limbs are 0, 1, p - 1 and a power of 3 in turn. -/
private def rs0 : List Ext5 := exts maxChal fun n => [0, 1, p61 - 1].getD (n % 4) (3 ^ (39 + n))
/-- The final polynomial: the first `finalDim` coefficients. -/
private def fin0 : List Ext5 := exts maxFinal fun n => 3 ^ (120 + n ^ 2)
/-- The coefficients of the terms. -/
private def weights : List Ext5 := exts 32 fun n => 3 ^ (300 + n ^ 2)
/-- The points: one outside the base field, -1, 1, then for each round of `p` the point of query 1. In a
round with fold width `k` and domain size `2^ld` query `q` has the point `gen 32 ^ (2^(32-(ld-k)) q)`, so
query 0 has the point 1. -/
private def points (p : Kat.Profile) : List Ext5 :=
  exts 1 (fun n => 3 ^ (700 + n ^ 2)) ++
    ((p61 - 1) :: 1 :: p.rounds.map fun (k, ld, _, _) => powMod (gen 32) (2 ^ (32 - (ld - k))) p61).map
      fun n => ⟨Fp61.ofNat n, zero, zero, zero, zero⟩

/-- The verifier's `loadFinal` and `sumTerms` with the schedule of `p`, for `nt` terms. No round
runs: calldata gives `RALL`, `OMS`, the term records, then the final polynomial as a proof has it.
The first 64 KiB of memory are all ones before. `fnTerm` is wrapped: after the body of `fTerm` it
copies `SUM` behind the term records, at the term's index. Returns these `nt` partial sums, then `SUM`
as `sumTerms` leaves it. -/
private def probe (p : Kat.Profile) (nt : Nat) : EvmProg :=
  let sums := TERMS + 256 * nt
  { fns := (whirKeccakProg.fns.extract 0 fnTerm).push { fTerm with
      body := seqList [fTerm.body, xCopy (xAt sums (gv vMK)) (c SUM)] }
    main :=
      let n := (p.rounds.map (·.1)).sum
      let records := 160 * (n + (points p).length)
      seqList (
        [st 0 (pushNat (2 ^ 256 - 1))] ++
        ((List.range 11).map fun i => mcopy (c (32 * 2 ^ i)) (c 0) (c (32 * 2 ^ i))) ++
        [sv vVK (pushNat (vkOf p)), selectProfile 0 p, sv vRN (c n), sv vNT (c nt),
         sv vCUR (c (records + 256 * nt)),
         calldataCopy (c RALL) (c 0) (c (160 * n)),
         calldataCopy (c OMS) (c (160 * n)) (c (160 * (points p).length)),
         calldataCopy (c TERMS) (c records) (c (256 * nt)),
         loadFinal, sumTerms, xCopy (c (sums + 160 * nt)) (c SUM),
         c (160 * (nt + 1)), c sums, .halt .returnOp])
  }

/-- The bytes that the bytecode of `probe` returns for the terms `(kind, offset, i)` at
`(points p)[i]`. -/
private def runProbe (p : Kat.Profile) (terms : List (Nat × Nat × Nat)) : Option (List UInt8) :=
  let records := (terms.zip weights).flatMap fun ((kind, offset, i), w) =>
    [kind, offset] ++ words w ++ [if kind = 1 then i else ((points p).getD i zero).c0.val]
  let cd :=
    ((rs0.take (p.rounds.map (·.1)).sum ++ points p).flatMap words ++ records).flatMap
      (natToBytesBE 32) ++
    ((fin0.take p.finalDim).flatMap words).flatMap (natToBytesBE 8)
  match (probe p terms.length).compile with
  | .ok code =>
    match Jaune.Frame.run ⟨0, { katCtx cd with code }, katState 30000000⟩ with
    | .ok e => if e.failed then none else some e.output
    | .error _ => none
  | .error _ => none

/-- Split `rs` into rounds of `ks` challenges. -/
private def split : List Nat → List Ext5 → List (List Ext5)
  | [], _ => []
  | k :: ks, rs => rs.take k :: split ks (rs.drop k)

/-- A term by the models: the accumulator times the final polynomial at the point, with `termLoop`
for `kind 1` and `applyBlocks` for `kind 2`. The term starts at round `j`. -/
private def termValue (p : Kat.Profile) (w : Ext5) : Nat × Nat × Nat → Ext5
  | (kind, j, i) =>
    let rounds := (split (p.rounds.map (·.1)) rs0).drop j
    let y := (points p).getD i zero
    let (acc, z) := if kind = 1 then termLoop rounds.flatten w y else applyBlocks rounds w y
    mul acc (evalCoeffs (fin0.take p.finalDim) z)

-- The loop of `kind 1` makes `M - E - FV` passes: the challenges that are left after offset `E`.
#guard Kat.profiles.all fun p => p.finalVars + (p.rounds.map (·.1)).sum == p.vars

/-- The terms `(kind, round, i)` at `(points p)[i]`.

Four come first. `kind 1` at offset 0 and the point outside the base field is like the terms that the
verifier adds before the rounds when `ood0 > 0`. The next two, `kind 1` at offset 0 and `kind 2` after
round 0, are at -1, whose square is 1: of these terms no other `kind 1` shows a loop that stops once the
point is 1. The fourth, `kind 2` after round 0, is at 1, the point of a query 0.
Then after each round there is a term of each kind over the challenges that are left: `kind 1`
outside the base field, `kind 2` at the point of that round's query 1.

The verifier does not make all of them: it adds no term after the last round, no `kind 1` after a
round with `oodNext = 0`, and no `kind 1` before the rounds when `ood0 = 0`. Its schedule fixes no
point of `kind 1`: each is drawn as five limbs, so one in the base field, as -1 is, is possible but
unlikely. -/
private def cases (p : Kat.Profile) : List (Nat × Nat × Nat) :=
  [(1, 0, 0), (1, 0, 1), (2, 1, 1), (2, 1, 2)] ++
    (List.range p.rounds.length).flatMap fun j => [(1, j + 1, 0), (2, j + 1, j + 3)]

/-- Where the partial sums of the code and of the models differ: the profile and the term. The first
one of a profile is the first wrong sum, or 0 if its probe does not run. The index past the last term
stands for the final `SUM`. If the guard below fails, `#eval mismatches Kat.profiles` in its place shows
the list. -/
private def mismatches (ps : List Kat.Profile) : List (String × Nat) := ps.flatMap fun p =>
  let offset j := ((p.rounds.take j).map (·.1)).sum
  let code := (runProbe p ((cases p).map fun (kind, j, i) => (kind, offset j, i))).getD []
  let values := ((cases p).zip weights).map fun (t, w) => termValue p w t
  (List.range ((cases p).length + 1)).filterMap fun n =>
    let sum := (values.take (n + 1)).foldl add zero
    if (code.drop (160 * n)).take 160 == (words sum).flatMap (natToBytesBE 32) then none
    else some (p.name, n)

#guard Kat.profiles.all fun p => (cases p).length ≤ weights.length
-- This costs about 8 s whenever the module is built: the bytecode of eight probes runs in the
-- interpreter.
#guard mismatches Kat.profiles == []

end Emitted

#assert_std_axioms block_length evalCoeffs_splitStep applyBlocks_eq_termLoop termLoop_eq
  block_eval block_eval_prod applyBlocks_eq

end Dreggference.Evm.WhirTerminalSplit

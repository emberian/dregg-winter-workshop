-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldAbsorb
import Dreggference.Evm.PikkuFoldComposition

/-!
## Executable PKFK reference for the two remaining refinement statements

This is the epoch-zero Standard128 path in dsig-lattice-pcs/src/pikkufold.rs.
It uses ordinary convolution and evaluation of the two Fourier transforms by
their sums. It reads no EVM memory and does not run the verifier. The only
packed arithmetic is at the interface to the comparison and table lemmas.

Each absorb resets the rejection stream. A search is bounded by the entire
encoded counter period (four u64s per 64-bit counter or sixteen u16s per
32-bit counter). A full period without a hit gives none. No short
probabilistic cutoff enters the reference.
-/

namespace Dreggference.Evm.PikkuFoldSeam.Reference
open Jaune Dreggference.Evm EvmDsl
set_option autoImplicit false

private abbrev Vec := Array Nat
private def tab (n : Nat) (f : Nat → Nat) : Vec := ((List.range n).map f).toArray
private def get (a : Vec) (i : Nat) := a[i]?.getD 0
private def little (bs : Bytes) := Bytes.toNat bs.reverse
private def hashLE (bs : Bytes) := little (keccak256Bytes bs)
private def hashBE (bs : Bytes) := (Bytes.keccak bs).toNat

def firstBelow (src : Nat → Nat) (bound : Nat) : Nat → Nat → Option (Nat × Nat)
  | _, 0 => none
  | j, n+1 =>
    let x := src j
    if x < bound then some (x,j+1) else firstBelow src bound (j+1) n

theorem firstBelow_spec {src : Nat → Nat} {bound j n x k : Nat}
    (h : firstBelow src bound j n = some (x,k)) :
    j < k ∧ k ≤ j+n ∧ src (k-1) = x ∧ x < bound ∧ ∀ i, j ≤ i → i+1 < k → bound ≤ src i := by
  induction n generalizing j with
  | zero => simp [firstBelow] at h
  | succ n ih =>
    simp only [firstBelow] at h
    split at h
    · rename_i lt
      cases h
      exact ⟨by omega, by omega, rfl, lt, fun _ _ _ => by omega⟩
    · rename_i ge
      obtain ⟨a,b,c,d,e⟩ := ih h
      refine ⟨by omega,by omega,c,d,fun i hi hk => ?_⟩
      by_cases eq : i = j
      · subst i; omega
      · exact e _ (by omega) hk

/-- Only called immediately after an absorb, so the first counter is zero. -/
def domainSeed (s : FsTranscript) (domain : String) : Nat :=
  hashBE ([0x44] ++ asciiBytes domain ++ s.state ++ leBytes 8 0)

def fqCandidate (s : FsTranscript) (j : Nat) :=
  let block := hashLE ([0x53] ++ s.state ++ leBytes 8 (j/4))
  (block >>> (64*(j%4))) % 2^49

def draws (s : FsTranscript) (n : Nat) : Option Vec := do
  let mut out := #[]
  let mut cursor := 0
  for _ in [:n] do
    let (x,next) ← firstBelow (fqCandidate s) pkfQ49 cursor (4*2^64)
    out := out.push x
    cursor := next
  return out

private def descriptor (cd : Bytes) (k : Nat) : Bytes :=
  [1,UInt8.ofNat (pkfPm cd k),UInt8.ofNat (pkfVr cd k),UInt8.ofNat k,17,6,64,0] ++
    leBytes 8 (pkfExpectedBFreshMax (pkfVr cd k))

def initialAbsorbs (cd : Bytes) (k : Nat) : FsTranscript :=
  let cm := if k = 4 then pkfZeroCmAccDigK4 else if k = 5 then pkfZeroCmAccDigK5 else pkfZeroCmAccDigK6
  let s := FsTranscript.initial.absorb 1 (descriptor cd k)
  let s := s.absorb 2 (cd.sliceD (pkfBase cd) 32 0)
  let s := s.absorb 3 (leBytes 4 0)
  let s := s.absorb 4 (word cm.toNat)
  let s := s.absorb 5 (word pkfZeroUAccDig.toNat)
  let s := s.absorb 6 (List.replicate (pkfVr cd k * 49) 0)
  let s := s.absorb 7 (leBytes 8 0)
  let s := s.absorb 8 (cd.sliceD (pkfHdr cd k + 20) 32 0)
  let s := s.absorb 9 (leBytes 8 (bFreshOf cd k))
  s.absorb 10 (cd.sliceD 36 32 0)

private def readK (cd : Bytes) (a : Nat) : Vec :=
  let whole := little (cd.sliceD a 49 0)
  tab 8 fun i => (whole >>> (49*i)) % 2^49

private def packK (a : Vec) : Nat × Nat :=
  let half (i : Nat) := swarPack4 (get a i) (get a (i+1)) (get a (i+2)) (get a (i+3))
  (half 0, half 4)

private def zero : Vec := tab 8 fun _ => 0
private def one : Vec := tab 8 fun i => if i = 0 then 1 else 0
private def add (a b : Vec) := tab 8 fun i => (get a i + get b i) % pkfQ49
private def sub (a b : Vec) := tab 8 fun i => (pkfQ49 + get a i - get b i) % pkfQ49
private def scale (a : Vec) (s : Nat) := tab 8 fun i => (get a i * s) % pkfQ49
private def sum (n : Nat) (f : Nat → Nat) := (List.range n).foldl (fun a i => a + f i) 0
private def mul (a b : Vec) := tab 8 fun i =>
  (sum 8 fun j => get a j * get b ((i+8-j)%8) * (if j > i then pkfW32 else 1)) % pkfQ49
private def sumK (n : Nat) (f : Nat → Vec) := (List.range n).foldl (fun a j => add a (f j)) zero

/-- Interpolate at 0,1,2 with the middle value fixed by the incoming sum. -/
def reduce2 (claim y0 y2 r : Vec) : Vec :=
  let y1 := sub claim y0
  let d1 := sub y1 y0
  let d2 := sub (sub y2 y1) d1
  add y0 (mul r (add d1 (mul (sub r one) (scale d2 pkfInv2))))

private def root (inv : Bool) (e : Nat) : Nat :=
  (if inv then pkfW32Inv else pkfW32) ^ (e%32) % pkfQ49

/-- Direct 16-point transform, permuted into 32 degree-eight coordinates.
    The dual transform reverses each nonconstant slot and divides by w32. -/
private def coords (dual : Bool) (a : Vec) (slot : Nat) : Vec :=
  let m := slot/2
  let odd := 2*m+1
  let sm := (pkfInvOdd16Packed >>> (4*m)) % 16
  tab 8 fun i =>
    let k := if dual then (8-i)%8 else i
    let r := 2*((sm*k)%8) + slot%2
    let lane := sum 16 fun q => get a (16*q+r) * root dual (odd*q)
    let exponent := 2 * ((odd*sm-1)/16%2) * k + odd * (sm*k/8)
    let factor := if dual then pkfInv16 * root false exponent * (if k = 0 then 1 else pkfW32Inv)
                  else root true exponent
    (lane * factor) % pkfQ49

private def core (points : Array Vec) (mask s : Nat) :=
  let n := min 4 (points.size-4*s)
  let neg := sumK (2^n) fun j =>
    if mask.testBit (16*s+j) then
      (List.range n).foldl (fun v b =>
        let r := points[4*s+b]?.getD zero
        mul v (if j.testBit b then r else sub one r)) one
    else zero
  sub one (add neg neg)

private def piValue (seed : Nat) (points : Array Vec) (g : Nat) :=
  let mask := hashLE (asciiBytes "dsig/ttrp-ring-core/v1" ++ word seed ++ leBytes 4 g)
  (List.range ((points.size+3)/4)).foldl (fun v s => mul v (core points mask s)) one

private def dualValue (masks weights : Vec) (t : Nat) (u : Array Vec) :=
  let h := tab 256 fun c =>
    (sum 32 fun j =>
      let mu := get weights (49*t+17+j)
      if (get masks j).testBit c then pkfQ49 - mu else mu) % pkfQ49
  sumK 32 fun i => mul (u[i]?.getD zero) (coords true h i)

private def expected (cd : Bytes) (off seed : Nat) (points : Array Vec) (weights gammas : Vec) :=
  let fresh := little (cd.sliceD (off+1568) 1568 0)
  let u := tab 256 fun i => (fresh >>> (49*i)) % 2^49
  let us := ((List.range 32).map (coords false u)).toArray
  let pis := ((List.range 17).map (piValue seed points)).toArray
  let masks := tab 32 fun j => hashLE (asciiBytes "dsig/ttrp-h-coeff/v1" ++ word seed ++ leBytes 4 j)
  sumK 6 fun t =>
    let pi := sumK 17 fun g => scale (pis[g]?.getD zero) (get weights (49*t+g))
    let gamma := tab 8 fun j => get gammas (8*t+j)
    mul (mul gamma pi) (dualValue masks weights t us)

structure Terminal where
  claim : Nat × Nat
  expected : Nat × Nat
  seed : Nat

/-- The trace weights use 17+32 draws per trace. The two epoch-zero
    accumulator challenges are still drawn before the first round. -/
def rounds (cd : Bytes) (k : Nat) : Option Terminal := do
  let s0 := initialAbsorbs cd k
  let tt := domainSeed s0 "ttrp-seed"
  let s1 := s0.absorb 0x10 (cd.sliceD (jlOffset cd k) 2176 0)
  let weights ← draws s1 (6*49)
  let mut s := s1.absorb 0x11 (cd.sliceD (traceOffset cd k) 294 0)
  let gammas ← draws s (8*8)
  let mut claim := sumK 6 fun t =>
    mul (tab 8 fun i => get gammas (8*t+i)) (readK cd (traceOffset cd k + 49*t))
  let mut points := #[]
  for i in [:pkfVr cd k] do
    let a := scOffset cd k + 98*i
    s := s.absorb 0x20 (cd.sliceD a 98 0)
    let r ← draws s 8
    claim := reduce2 claim (readK cd a) (readK cd (a+49)) r
    points := points.push r
  let off := jlOffset cd k + 2176
  s := s.absorb 0x30 (cd.sliceD off 3136 0)
  return ⟨packK claim, packK (expected cd off tt points weights gammas), domainSeed s "pikkufold-chal-c80"⟩

/-- Quarter-wave Q16 values from the Rust reference. -/
private def quarter : Vec := #[
    65536, 65531, 65516, 65492, 65457, 65413, 65358, 65294, 65220, 65137, 65043, 64940,
    64827, 64704, 64571, 64429, 64277, 64115, 63944, 63763, 63572, 63372, 63162, 62943,
    62714, 62476, 62228, 61971, 61705, 61429, 61145, 60851, 60547, 60235, 59914, 59583,
    59244, 58896, 58538, 58172, 57798, 57414, 57022, 56621, 56212, 55794, 55368, 54934,
    54491, 54040, 53581, 53114, 52639, 52156, 51665, 51166, 50660, 50146, 49624, 49095,
    48559, 48015, 47464, 46906, 46341, 45769, 45190, 44604, 44011, 43412, 42806, 42194,
    41576, 40951, 40320, 39683, 39040, 38391, 37736, 37076, 36410, 35738, 35062, 34380,
    33692, 33000, 32303, 31600, 30893, 30182, 29466, 28745, 28020, 27291, 26558, 25821,
    25080, 24335, 23586, 22834, 22078, 21320, 20557, 19792, 19024, 18253, 17479, 16703,
    15924, 15143, 14359, 13573, 12785, 11996, 11204, 10411, 9616, 8820, 8022, 7224,
    6424, 5623, 4821, 4019, 3216, 2412, 1608, 804, 0]

private def cosBias (a : Nat) :=
  let i := a % 512
  if i ≤ 128 then 65536 + get quarter i
  else if i ≤ 256 then 65536 - get quarter (256-i)
  else if i ≤ 384 then 65536 - get quarter (i-256)
  else 65536 + get quarter (512-i)

private def pair (a : Nat) := cosBias a + 2^32 * cosBias (a+384)

def cosineRow (a : Nat) :=
  sum 4 fun j => pair (a + 128*j*(a%4)) <<< (64*j)

private def c80Candidate (seed nonce j : Nat) :=
  let hash := hashLE (asciiBytes "dsig/c80/v1" ++ word seed ++ leBytes 1 nonce ++ leBytes 4 (j/16))
  (hash >>> (16*(j%16))) % 2^16

/-- First 80 steps of Fisher–Yates. A negative sign adds 256 to
    the exponent, negating the monomial at every odd frequency. -/
def sample (seed nonce : Nat) : Option Vec := do
  let mut perm := tab 256 id
  let mut cursor := 0
  for k in [:80] do
    let remaining := 256-k
    let limit := (65535/remaining)*remaining
    let (x,next) ← firstBelow (c80Candidate seed nonce) limit cursor (16*2^32)
    cursor := next
    let pick := k + x%remaining
    let a := get perm k
    let b := get perm pick
    perm := (perm.set! k b).set! pick a
  let signs := hashLE (asciiBytes "dsig/c80/signs/v1" ++ word seed ++ leBytes 1 nonce)
  return tab 80 fun k => get perm k + (if signs.testBit k then 0 else 256)

def quadSum (exps : Vec) (i : Nat) :=
  sum 4 fun j =>
    let m := 4*i+1+128*j
    (sum 80 fun k => pair (m * get exps k)) <<< (64*j)

/-- The partial reference fails only on a complete rejection period. -/
def compute (cd : Bytes) (k : Nat) : Option RoundValues := do
  let t ← rounds cd k
  let exps ← sample t.seed (nonceOf cd k)
  return ⟨t.claim, t.expected, t.seed, cosineRow, quadSum exps⟩

/-- Keep the output of the rounds independent of whether the sampler
    terminates. An exhausted field stream fails the equality. An exhausted
    permutation stream gives a zero quad, which fails the spectral bound. -/
def replay : Replay := fun cd k =>
  let t := (rounds cd k).getD ⟨(0,0),(1,0),0⟩
  let quads := match sample t.seed (nonceOf cd k) with
    | none => fun _ => 0
    | some exps => quadSum exps
  ⟨t.claim, t.expected, t.seed, cosineRow, quads⟩

theorem replay_eq {cd : Bytes} {k : Nat} {r : RoundValues} (h : compute cd k = some r) :
    replay cd k = r := by
  unfold compute at h
  unfold replay
  cases e : rounds cd k with
  | none => simp [e] at h
  | some t =>
    cases q : sample t.seed (nonceOf cd k) with
    | none => simp [e,q] at h
    | some exps =>
      simp [e,q] at h
      simp [q,h.symm]

def wire (cd : Bytes) (k : Nat) : PkfkWireAcceptance :=
  pkfDecode cd k (decodeTail replay cd k)

set_option maxRecDepth 8192 in
/-- Sanity checks for each axis, inverse bit ordering and a rejected draw. -/
theorem axes :
    cosBias 0 = 131072 ∧ cosBias 128 = 65536 ∧ cosBias 256 = 0 ∧ cosBias 384 = 65536 ∧
    (∀ i : Fin 16, (((pkfInvOdd16Packed >>> (4*i.val))%16) * (2*i.val+1)) % 16 = 1) ∧
    firstBelow (fun j => if j = 0 then pkfQ49 else 4) pkfQ49 0 2 = some (4,2) := by decide +kernel

/-- The data source is fixed here, including both sides of the comparison.
    The execution refinements remain explicit hypotheses. -/
theorem accepts_of_refinements {ctx : CallContext} {code : ByteArray}
    (hc : pikkuFoldVerifierProg.compile = .ok code) (hcode : ctx.code = code)
    (hsel : selectorOf ctx.calldata = selReceipt ∨ selectorOf ctx.calldata = selPikkuFold)
    (s : Frame.State) (empty : s.machine.stack = [])
    (roundsOK : RoundsRefine replay ctx s.world)
    (sampleOK : SampleRefine replay ctx s.world) :
    Accepts (∃ k, (wire ctx.calldata k).accepted) (Frame.run ⟨0,ctx,s⟩) :=
  pkf_true_accepts_of_refinements hc hcode hsel s empty roundsOK sampleOK

end Dreggference.Evm.PikkuFoldSeam.Reference

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.firstBelow_spec
  Dreggference.Evm.PikkuFoldSeam.Reference.replay_eq
  Dreggference.Evm.PikkuFoldSeam.Reference.axes
  Dreggference.Evm.PikkuFoldSeam.Reference.accepts_of_refinements

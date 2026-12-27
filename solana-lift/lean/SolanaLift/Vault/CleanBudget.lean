-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Budget
import SolanaLift.Vault.CleanLife
import SolanaLift.Vault.CleanTag
import SolanaLift.Ran.CleanFrames
import SolanaLift.Ran.CleanReturn

/-!
# Compute limits for the seven custody handlers

In addition to the walk, this image has a loop in the exit-root helper.
The loop increments a heap word. Its writes and the hash output miss that
word until the increment. The compiled call site is charged for the whole
helper, including eleven trips. The schedule below is explicit since an
external token program controls how many units its invocation consumes.
-/

assert_not_exists SolanaLift.Vault.StandsWith SolanaLift.Vault.asksFirst SolanaLift.Vault.Right SolanaLift.Vault.Settle.Telling SolanaLift.Vault.OurVault

namespace SolanaLift.Vault.Clean.Budget
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit Vault.Meter
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- 128 tries for an address, 20,000 units an invocation and 2,000 for any other call. An invocation costs more than that on Solana when
it passes accounts of some megabytes, or when the token program that a mint names is dear. -/
def prices (k : UInt32) : Nat :=
  if k = sysFindPda then 128*1500 else if k = sysInvoke then 20000 else 2000

def cost (k : UInt32) (_ : VmState) : Int64 := .ofNat (prices k)

theorem rates : Rates prices cost := by
  intro k v
  unfold cost prices
  split
  · decide
  · split <;> decide

def levelTest := lt (at_ cLevel) (lit exitDepth)
def inc := put cLevel (at_ cLevel + 1)
def stepA := slicesOf [(lit (nameAt 1), 8), (lit cDigest1, 32), (at_ cSibPtr, 32)]
def stepB := Stm.unless (eq (.bin .and (at_ cIdx) 1) 0)
  (slicesOf [(lit (nameAt 1), 8), (at_ cSibPtr, 32), (lit cDigest1, 32)])
def stepC := Stm.sys sysKeccak [lit slices, 3, lit cDigest1]
def stepD := put cIdx (.bin .rsh (at_ cIdx) 1)
def stepE := put cSibPtr (at_ cSibPtr + 32)
def stepBody := Stm.all [stepA, stepB, stepC, stepD, stepE, inc]

variable {S : Runtime} {g u : GuestMem} {n b d : Nat}

def outside (s : Stm) : Bool :=
  match s.foot with
  | some ws => decide (∀ w ∈ ws, cLevel + 8 ≤ w.1 ∨ w.1 + w.2 ≤ cLevel)
  | none => false

theorem stays (T : Tidy S) {s : Stm} (clean : outside s = true) (F : Flat g)
    (r : s.eval S statements n d g = .ok u) : Flat u ∧ wd u cLevel = wd g cLevel := by
  unfold outside at clean
  split at clean
  · have k := foot_keeps T _ _ _ _ ‹_› _ _ F r
    exact ⟨k.flat, k.wd F (by decide) (of_decide_eq_true clean)⟩
  · cases clean

theorem advance (T : Tidy S) (F : Flat g) {i : Nat} (old : wd g cLevel = some (.ofNat i))
    (r : stepBody.eval S statements (n+1) d g = .ok u) :
    Flat u ∧ wd u cLevel = some (.ofNat (i+1)) := by
  unfold stepBody at r
  obtain ⟨_, a, r⟩ := all_ok r
  obtain ⟨_, b, r⟩ := all_ok r
  obtain ⟨_, c, r⟩ := all_ok r
  obtain ⟨_, d, r⟩ := all_ok r
  obtain ⟨_, e, r⟩ := all_ok r
  obtain ⟨fa, ea⟩ := stays T (by decide +kernel) F a
  obtain ⟨fb, eb⟩ := stays T (by decide +kernel) fa b
  obtain ⟨fc, ec⟩ := stays T (by decide +kernel) fb c
  obtain ⟨fd, ed⟩ := stays T (by decide +kernel) fc d
  obtain ⟨fe, ee⟩ := stays T (by decide +kernel) fd e
  obtain ⟨v, val, word, k⟩ := put_word (p := cLevel) (e := at_ cLevel + 1) (by decide) fe r
  change ((at_ cLevel).val _).bind (fun x => some (x + 1)) = _ at val
  rw [at_val, ee, ed, ec, eb, ea, old] at val
  cases val
  exact ⟨k.flat, word.trans (congrArg some (ofNat_add i 1))⟩

theorem levels (T : Tidy S) (F : Flat g) {i : Nat} (old : wd g cLevel = some (.ofNat i))
    (hi : i < 11) (fuel : 11 ≤ i + n) (paid : (11-i)*34768 ≤ b) :
    Extra S statements prices n d (.loop stepBody levelTest) g b := by
  induction n generalizing g i b with
  | zero => omega
  | succ n ih =>
    have rem : 34768 ≤ b := by omega
    refine ⟨2001, by omega, ?_, fun m r test => ⟨by omega, ?_⟩⟩
    · exact scan_sound (call := fun _ => none) (fun _ _ h => by cases h)
        (s := stepBody) (b := 2001) ⟨2001, by decide +kernel, Nat.le_refl _⟩
    obtain ⟨Fm, next⟩ := advance T F old r
    obtain ⟨x, y, ex, ey, less⟩ := lt_held test
    cases ey
    rw [at_val, next] at ex
    cases ex
    rw [lit_toNat (by omega), lit_toNat (by decide)] at less
    change i+1 < 11 at less
    rw [show 11-i = (11-(i+1))+1 by omega, Nat.succ_mul] at paid
    exact ih Fm next less (by omega) (Nat.le_sub_of_add_le paid)

def leaf := hash (lit cDigest1)
  [(lit (nameAt 0), 8), (at_ cVault + lit aKey, 32), (ixd + lit cxExitIdx, 120)]

/-- The leaf hash precedes counter initialization. Successful hash calls
only answer on a flat memory, including in the course runtime. -/
theorem root (T : Tidy S) (flat : ∀ vs m r m', S sysKeccak vs m = some (r, m') → Flat m')
    (pay : 385000 ≤ b) :
    Extra S statements prices 14 2 exitMerkleRootF g b := by
  change Extra _ _ _ _ _ (.seq (putName 0 "SSQEXIT3") (.seq leaf
    (.seq (putName 1 "SSQENOD3") (.seq (put cIdx (w8 ixd cxExitIdx))
      (.seq (put cSibPtr (ixd + lit cxSiblings)) (.seq (put cLevel 0) (.loop stepBody levelTest))))))) _ _
  refine Meter.seq (i := 0) (j := 385000) (by omega) (by trivial) fun _ _ => ?_
  refine Meter.seq (i := 2000) (j := 383000) (by decide) ?_ fun m run => ?_
  · exact scan_sound (call := fun _ => none) (fun _ _ h => by cases h)
      (s := leaf) (b := 2000) ⟨2000, by decide +kernel, Nat.le_refl _⟩
  have F : Flat m := by
    obtain ⟨u, _, e⟩ := Res.bind_ok run
    have h := Res.of_ok e
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨vs, _, ⟨r,v⟩, hs, k⟩ := h
    dsimp only at k
    split at k
    · cases k; exact flat _ _ _ _ hs
    · cases k
  refine Meter.seq (i := 0) (j := 383000) (by decide) (by trivial) fun _ h => ?_
  have F1 := (stays T (by decide +kernel) F h).1
  refine Meter.seq (i := 0) (j := 383000) (by decide) (by trivial) fun _ h => ?_
  have F2 := (stays T (by decide +kernel) F1 h).1
  refine Meter.seq (i := 0) (j := 383000) (by decide) (by trivial) fun _ h => ?_
  have F3 := (stays T (by decide +kernel) F2 h).1
  refine Meter.seq (i := 0) (j := 383000) (by decide) (by trivial) fun _ h => ?_
  obtain ⟨x, hx, yes, k⟩ := put_word (p := cLevel) (by decide) F3 h
  cases hx
  exact levels (i := 0) T k.flat yes (by decide) (by decide) (by decide)

/-- Independently price every call site. The only callee containing a loop
is the exit helper. The static pass still checks all of the other callees. -/
def priceCall (i : Nat) : Option Nat :=
  if i = fExitRoot then some 385000 else statements[i]?.bind (estimate statements prices 14)

def fits (s : Stm) : Bool :=
  match Meter.scan prices priceCall s with
  | some k => k ≤ 950000
  | none => false

theorem fits_all : handlers.all (fun x => fits x.2) = true := by decide +kernel

theorem handler_paid {s : Stm} {op : Nat} (hs : (op,s) ∈ handlers) (T : Tidy S)
    (flat : ∀ vs m r m', S sysKeccak vs m = some (r, m') → Flat m') :
    Extra S statements prices 15 1 s g 950000 := by
  have h : fits s = true := List.all_eq_true.mp fits_all _ hs
  refine scan_sound (call := priceCall) (fun f k h m j le => ?_) ?_
  · unfold priceCall at h
    split at h
    · rename_i e
      subst f
      cases h
      exact ⟨exitMerkleRootF, rfl, by decide, root T flat le⟩
    · obtain ⟨a, e, r⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨a, e, by decide, estimate_sound (by decide) ⟨_, r, le⟩⟩
  · unfold fits at h
    split at h
    · exact ⟨_, ‹_›, of_decide_eq_true h⟩
    · cases h

theorem dispatched {s : Stm} {op : Nat} (hs : (op,s) ∈ handlers)
    (r : s.eval S statements 15 1 g = .ok u) : Dispatched S g u op := by
  simp only [handlers, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .initVault r
  · exact .enqueue r
  · exact .settle r
  · exact .claimExit r
  · exact .closeConsumedInbox r
  · exact .reclaimUnconsumedInbox r
  · exact .escapeFrozen r

open SolanaLift.Ran

/-- A course in the copied layout supplies the syscall footprints. The
bound includes every legal account count in the seven-opcode image and
every instruction length below the input layout limit. -/
theorem clean_afford {out : Assembled} (built : build = .ok out)
    {c : Course} (o : c.Older) (l : c.Clean) (hashes : c.Hashed)
    {W : World} {ns : List Passed} {data : List UInt8} {I : Dg} {op : UInt8}
    (N : Allowed W ns) (cnt : ns.length ≤ 10) (len : data.length < 2^20) (hd : data[0]? = some op)
    {bill : UInt32 → VmState → Int64} (rate : Rates prices bill) :
    units < 1400000 ∧ Affords out.prog (handlerOf c.runtime bill) units (initial (inputOf W I ns data)) := by
  have frame : Frames c.runtime :=
    ⟨c.tidy, fun F few call => recorded_frame o l hashes F few call,
      fun _ call => returned_frame o l hashes call⟩
  have flat : ∀ vs m r m', c.runtime sysKeccak vs m = some (r, m') → Flat m' := by
    intro vs m r m' h
    have F : Flat m := by
      have e := h
      rw [c.runtime_other (by decide)] at e
      unfold runtimeOf at e
      rw [ite_eq_right (by decide)] at e
      split at e
      · assumption
      · cases e
    exact (c.tidy.tidy sysKeccak vs [(2,32)] _ _ _ F (by decide) h).flat
  obtain ⟨F, La, Wh, _⟩ := input_laid (I := I) N len
  unfold build at built
  simp only [clean_calls_in_bounds, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true clean_opcodes_nodup, clean_only_system_or_token_cpi] at built
  refine ⟨below_limit, funded (n := 15) (fs := statements) built (m := main) rfl rate ?_⟩
  have small : op.toNat < 256 := op.toNat_lt
  refine main_paid (n := 15) (cap := 950000) small handler_location (by decide) clean_opcodes_nodup
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp (show handlers.all (fun x => decide (x.1 < 256)) = true by decide) x hx))
    F La Wh (by omega) (by omega) (List.getElem?_eq_some_iff.mp hd).1
    (first_byte N len small (by simpa only [UInt8.ofNat_toNat] using hd)) ?_
  intro a hs m B _
  refine ⟨handler_paid hs frame.tidy.tidy flat, fun u r t ht => ?_⟩
  have D := dispatched hs r
  rw [D.tag B frame (D.count B)]
  exact ht

#assert_std_axioms rates advance levels root fits_all handler_paid clean_afford
end SolanaLift.Vault.Clean.Budget

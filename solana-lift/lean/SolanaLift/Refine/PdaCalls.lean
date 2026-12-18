import Svm.Spec.Syscall.Pda

/-!
# Program derived addresses as hash and curve call records

`sol_create_program_address` and `sol_try_find_program_address` (Svm `Sys.createProgramAddress`,
`Sys.tryFindProgramAddress`) derive an address as the SHA-256 of the seeds, an optional bump
byte, the program id and the marker `"ProgramDerivedAddress"`, provided that digest is not an
Ed25519 curve point (`Svm.derivePda`). A lifted path does not compute either function in its own
rows: it keeps each as a named call whose result is a value of the run, and a coprocessor proves
the call (`hashco` the SHA-256, the Ed25519 sidecar the curve decision). A call record holds the
call's inputs and outputs as bytes; its meaning (`ShaCall.Holds`, `CurveCall.Holds`) is what a
receiver checks of the coprocessor's proof, and the path links the message bytes to the memory
it read and the digest to the bytes it writes.

* `PdaCall`: one candidate: the hash of its message and the curve decision on its digest;
  `PdaCall.For pid seeds bump` says its message is `pdaMsg pid seeds bump` and its curve point
  is its digest.
* `derivePda_of_call`: a holding call for a candidate decides `Svm.derivePda` for it: no address
  when the digest is on the curve, the digest otherwise.
* `findBump`: the bump `sol_try_find_program_address` takes, the first of 255, 254, …, 1 that
  derives an address; `findBump_of_calls`: calls for the bumps 255 down to `255 - k`, holding,
  the first `k` on the curve and the last off it, decide it: bump `255 - k`, the last call's
  digest. `findBump_none_of_calls`: 255 calls all on the curve: no bump.

What a receiver checks, then, for a path that derives addresses: each record's `Holds` (the
coprocessor proofs), each record's `For` (the path's links: message words equal to the seed and
program-id bytes it read, the curve point equal to the digest), and that the path took the branch
the records decide.
-/

namespace SolanaLift.Refine.Pda
open Svm

set_option autoImplicit false

/-- A SHA-256 call: the message and the digest the hash coprocessor returns for it. -/
structure ShaCall where
  msg : ByteArray
  digest : ByteArray

/-- What the hash coprocessor's proof establishes of a call. -/
def ShaCall.Holds (c : ShaCall) : Prop := Crypto.Sha256.hash c.msg = c.digest

/-- An Ed25519 curve-membership call: the 32 bytes and the decision the curve coprocessor
    returns. -/
structure CurveCall where
  point : ByteArray
  onCurve : Bool

/-- What the curve coprocessor's proof establishes of a call. -/
def CurveCall.Holds (c : CurveCall) : Prop := Crypto.Ed25519.isOnCurve c.point = c.onCurve

/-- The message `Svm.derivePda` hashes. -/
def pdaMsg (pid : ByteArray) (seeds : Array ByteArray) (bump : Option UInt8) : ByteArray :=
  seeds.foldl (· ++ ·) ByteArray.empty
    ++ (match bump with | some b => ByteArray.mk #[b] | none => ByteArray.empty)
    ++ pid ++ pdaMarker

/-- One candidate address: its hash call and the curve call on the digest. -/
structure PdaCall where
  sha : ShaCall
  curve : CurveCall

/-- The call is the candidate's: its message is the candidate's and its curve point the digest. -/
def PdaCall.For (c : PdaCall) (pid : ByteArray) (seeds : Array ByteArray) (bump : Option UInt8) : Prop :=
  c.sha.msg = pdaMsg pid seeds bump ∧ c.curve.point = c.sha.digest

/-- Both coprocessor proofs hold of the call. -/
def PdaCall.Holds (c : PdaCall) : Prop := c.sha.Holds ∧ c.curve.Holds

theorem derivePda_eq (pid : ByteArray) (seeds : Array ByteArray) (bump : Option UInt8) :
    derivePda pid seeds bump =
      if seeds.size + (if bump.isSome then 1 else 0) > pdaSeedsMax then none
      else if Crypto.Ed25519.isOnCurve (Crypto.Sha256.hash (pdaMsg pid seeds bump)) then none
      else some (Crypto.Sha256.hash (pdaMsg pid seeds bump)) := rfl

/-- **A holding call decides the candidate.** For seeds within the limit, a call for the
    candidate whose two proofs hold gives `Svm.derivePda`: no address when the call says the
    digest is on the curve, the call's digest otherwise. Who discharges the hypotheses: `hn` the
    path (the seed count it read); `hf` the path's links; `hh` the coprocessors' proofs. -/
theorem derivePda_of_call {pid : ByteArray} {seeds : Array ByteArray} {bump : Option UInt8}
    {c : PdaCall} (hn : seeds.size + (if bump.isSome then 1 else 0) ≤ pdaSeedsMax)
    (hf : c.For pid seeds bump) (hh : c.Holds) :
    derivePda pid seeds bump = if c.curve.onCurve then none else some c.sha.digest := by
  obtain ⟨hm, hp⟩ := hf
  obtain ⟨hs, hc⟩ := hh
  unfold ShaCall.Holds at hs
  unfold CurveCall.Holds at hc
  rw [derivePda_eq, if_neg (by omega), ← hm, hs, ← hp, hc]

/-- The bump search from candidate `i` (bump `255 - i`) with `n` candidates left. -/
def findFrom (pid : ByteArray) (seeds : Array ByteArray) : Nat → Nat → Option (UInt8 × ByteArray)
  | _, 0 => none
  | i, n + 1 =>
    match derivePda pid seeds (some (UInt8.ofNat (255 - i))) with
    | some a => some (UInt8.ofNat (255 - i), a)
    | none => findFrom pid seeds (i + 1) n

/-- The bump `sol_try_find_program_address` takes and its address: the first of 255, 254, …, 1
    whose derivation is an address (Svm `Sys.tryFindProgramAddress` tries them in this order). -/
def findBump (pid : ByteArray) (seeds : Array ByteArray) : Option (UInt8 × ByteArray) :=
  findFrom pid seeds 0 255

theorem findFrom_of_calls {pid : ByteArray} {seeds : Array ByteArray}
    (hn : seeds.size + 1 ≤ pdaSeedsMax) (cs : List PdaCall) (k : Nat) (hk : k < cs.length)
    (hfor : ∀ i (h : i < cs.length), cs[i].For pid seeds (some (UInt8.ofNat (255 - i))))
    (hh : ∀ c ∈ cs, c.Holds)
    (hon : ∀ i (h : i < k), (cs[i]'(by omega)).curve.onCurve = true)
    (hoff : cs[k].curve.onCurve = false) :
    ∀ n i, i ≤ k → k < i + n →
      findFrom pid seeds i n = some (UInt8.ofNat (255 - k), cs[k].sha.digest) := by
  intro n
  induction n with
  | zero => intro i _ h; omega
  | succ n ih =>
    intro i hi hkn
    have hi' : i < cs.length := by omega
    have hd := derivePda_of_call (c := cs[i]) (by simpa using hn) (hfor i hi')
      (hh _ (List.getElem_mem hi'))
    unfold findFrom
    by_cases hik : i = k
    · subst hik
      rw [hd, hoff]
      rfl
    · rw [hd, hon i (by omega)]
      exact ih (i + 1) (by omega) (by omega)

/-- **The bump loop as a sequence of calls.** Calls `cs` for the bumps 255, 254, … (call `i` for
    bump `255 - i`), each holding, the first `k` on the curve and call `k` off it: the bump search
    takes bump `255 - k` and call `k`'s digest. Who discharges the hypotheses: `hn`, `hk255` the
    path; `hfor` the path's links; `hh` the coprocessors' proofs; `hon`, `hoff` the branch the path
    took. -/
theorem findBump_of_calls {pid : ByteArray} {seeds : Array ByteArray}
    (hn : seeds.size + 1 ≤ pdaSeedsMax) (cs : List PdaCall) (k : Nat) (hk : k < cs.length)
    (hk255 : k < 255)
    (hfor : ∀ i (h : i < cs.length), cs[i].For pid seeds (some (UInt8.ofNat (255 - i))))
    (hh : ∀ c ∈ cs, c.Holds)
    (hon : ∀ i (h : i < k), (cs[i]'(by omega)).curve.onCurve = true)
    (hoff : cs[k].curve.onCurve = false) :
    findBump pid seeds = some (UInt8.ofNat (255 - k), cs[k].sha.digest) :=
  findFrom_of_calls hn cs k hk hfor hh hon hoff 255 0 (Nat.zero_le _) (by omega)

/-- **No bump.** 255 holding calls for the bumps 255 down to 1, all on the curve: the search
    finds nothing (the runtime then returns 1). -/
theorem findBump_none_of_calls {pid : ByteArray} {seeds : Array ByteArray}
    (hn : seeds.size + 1 ≤ pdaSeedsMax) (cs : List PdaCall) (hlen : cs.length = 255)
    (hfor : ∀ i (h : i < cs.length), cs[i].For pid seeds (some (UInt8.ofNat (255 - i))))
    (hh : ∀ c ∈ cs, c.Holds) (hon : ∀ i (h : i < cs.length), cs[i].curve.onCurve = true) :
    findBump pid seeds = none := by
  suffices ∀ n i, i + n = 255 → findFrom pid seeds i n = none from this 255 0 rfl
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i hin
    have hi' : i < cs.length := by omega
    have hd := derivePda_of_call (c := cs[i]) (by simpa using hn) (hfor i hi')
      (hh _ (List.getElem_mem hi'))
    unfold findFrom
    rw [hd, hon i hi']
    exact ih (i + 1) (by omega)

end SolanaLift.Refine.Pda

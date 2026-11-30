import PanZk.Passkey.GlueSound
import PanZk.Passkey.ProgramVectors

/-! # A tooth for the glue's soundness theorem

`programNoCounter` is the passkey program with the counter disjunct dropped from `mismatch`
(same plan, same events). For it the statement of `glue_sound` is false, on `counter_replay`
(a replayed counter: 42 against a stored 42):

* every hypothesis of the statement holds: the shape is `shapeOf`, the base `4096 = 8 · 2^9` with
  `cellsUsed ≤ 2^9`, the memory is `inputMem` of the assertion, the input variables are
  `inputVars` with `nResp` responses, and the two answer functions meet their contracts
  (`p256Of_contract`, `cdOk_contract`, proved below);
* the mutated program ends with `result = 0` (`#guard`, the source semantics on the vector);
* the extracted assertion fails `signCount`, a check that does not read the signature, so no
  signature makes it verify (`#guard`).

The real program rejects the same run (`#guard`). The evaluations are `#guard`s, as in
`ProgramVectors`; the contracts and the side conditions are theorems. -/

namespace PanZk.Passkey.GlueSound.Tooth

open PanZk.Pancake PanZk.Compile PanZk.Zkvm PanZk.Passkey PanZk.Passkey.Vectors
  PanZk.Passkey.ProgramVectors
open Dsig.Emit.P256 (ecdsaP256Verify)

/-- `mismatch` without the counter disjunct. -/
def mismatchNoCounter (sh : Shape) : FExp := Shape.ors (
    ((List.range 4).map fun i => FExp.op .Xor (.var (sh.vA i)) (.var (Shape.vR i))) ++
    [ .op .Xor (bitE sh.flagsE 0) (.const (BitVec.ofNat 64 1)),
      .op .And (.var Shape.vUV) (.op .Xor (bitE sh.flagsE 2) (.const (BitVec.ofNat 64 1))),
      .op .And (bitE sh.flagsE 4) (.op .Xor (bitE sh.flagsE 3) (.const (BitVec.ofNat 64 1))),
      bitE sh.flagsE 6, bitE sh.flagsE 7 ] ++
    ((List.range sh.pw).map fun i =>
      FExp.op .And (.op .Xor (.var (sh.vCp i)) (.var (Shape.vP i))) (.const (BitVec.ofNat 64 (sh.pfxMask i)))) ++
    [ .op .And (.cmp .NotEqual (nextByteE sh) (.const (BitVec.ofNat 64 0x7D)))
        (.cmp .NotEqual (nextByteE sh) (.const (BitVec.ofNat 64 0x2C))) ] ++
    ((List.range 4).map fun i => FExp.op .Xor (.var (sh.vKH i)) (.var (Shape.vKC i))) ++
    [ .cmp .Equal (lastByteE sh) (.const (BitVec.ofNat 64 0)) ] ++
    [ .op .Xor (.var sh.vOkP) (.const (BitVec.ofNat 64 1)),
      .op .Xor (.var sh.vOkJ) (.const (BitVec.ofNat 64 1)) ])

def programNoCounter (sh : Shape) : List Step :=
  lower sh.plan sh.firstReq sh.firstResp ++ [.pure (.assign Shape.vResult (mismatchNoCounter sh))]

/-- The real program is the same plan with the full `mismatch`. -/
theorem program_eq_plan (sh : Shape) :
    sh.program = lower sh.plan sh.firstReq sh.firstResp ++ [.pure (.assign Shape.vResult sh.mismatch)] := rfl

/-- The client data answer the tooth uses: the relation's own check. -/
def cdOk (st : Statement) (cdj : List UInt8) : Bool := clientDataOk cdj st.challenge st.originCps

theorem p256Of_contract (a : Assertion) : ∀ cose e, p256Of a cose e = true →
    ∃ q r sg, es256Key cose = some q ∧ ecdsaP256Verify q (beNat e) r sg = true := by
  intro cose e h
  unfold p256Of at h
  split at h
  · exact ⟨_, _, _, by assumption, h⟩
  · cases h

theorem cdOk_contract (st : Statement) : ∀ cdj, cdOk st cdj = true → cdj.getLast? ≠ some 0 →
    limitedVerify cdj st.challenge st.originCps = true → clientDataOk cdj st.challenge st.originCps = true :=
  fun _ h _ _ => h

def sh : Shape := shapeOf counter_replay_st counter_replay_a.clientDataJSON.length
def L : Layout := { nvars := sh.nvars, ncells := sh.cellsUsed, base := base }
def s₀ : MSt :=
  { vars := inputVars sh counter_replay_st base (List.replicate sh.nResp 0),
    mem := inputMem sh counter_replay_a, clock := 0, ok := true }

def finOf (P : List Step) : MSt :=
  execAll (calls sh (p256Of counter_replay_a) (cdOk counter_replay_st)) L P s₀

-- the side conditions of the statement
theorem side : sh.prefixLen = (limitedExpected counter_replay_st.challenge counter_replay_st.originCps).length ∧
    base.toNat % (8 * 2 ^ 9) = 0 ∧ base.toNat + 8 * 2 ^ 9 ≤ 2 ^ 64 ∧
    (List.replicate sh.nResp (0 : Word)).length = sh.nResp :=
  ⟨rfl, by decide, by decide, List.length_replicate⟩
#guard (inputMem sh counter_replay_a).length == sh.cellsUsed
#guard decide (sh.cellsUsed ≤ 2 ^ 9)
#guard sh.prefixLen < sh.cdjLen

-- the mutated program accepts, the real one rejects
#guard (finOf (programNoCounter sh)).ok && (finOf (programNoCounter sh)).vars.getD Shape.vResult 1 == 0
#guard !((finOf sh.program).ok && (finOf sh.program).vars.getD Shape.vResult 1 == 0)

-- the extracted assertion is the vector's, and fails a check that does not read the signature
#guard (extract sh (inputMem sh counter_replay_a)).authData == counter_replay_a.authData
#guard (extract sh (inputMem sh counter_replay_a)).clientDataJSON == counter_replay_a.clientDataJSON
#guard (extract sh (inputMem sh counter_replay_a)).credentialPublicKey == counter_replay_a.credentialPublicKey
#guard (extract sh (inputMem sh counter_replay_a)).blind == counter_replay_a.blind
#guard !counterOk (signCount (extract sh (inputMem sh counter_replay_a)).authData)
  counter_replay_st.storedSignCount.toNat

/-- Whatever the signature, the extracted assertion does not verify: its counter check fails. -/
theorem no_signature_verifies
    (hc : counterOk (signCount (extract sh (inputMem sh counter_replay_a)).authData)
      counter_replay_st.storedSignCount.toNat = false) (r sg : Nat) :
    verifies counter_replay_st { extract sh (inputMem sh counter_replay_a) with sigR := r, sigS := sg } = false := by
  simp only [verifies, hc, Bool.and_false, Bool.false_and]

end PanZk.Passkey.GlueSound.Tooth

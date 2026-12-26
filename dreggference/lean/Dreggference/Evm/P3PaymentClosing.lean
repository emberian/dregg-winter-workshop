-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3ExitRegularRun

/-!
# The deployed evaluators' words are the payment programs' closing values

The AIR verifier contracts (`P3NativeAir.profile`, `P3ExitAir.profile`) call the regular and the
ordinary evaluator with the same raw coordinates and combine their answers in `direct`: the
constant they check is the XOR of the two first words, and the weight extension is the masks' word
XOR the two second words. For each payment relation:

* `s03_closing`: if the deployed S03 regular evaluator (`P3NativeRegular.prog`) and the deployed
  S03 ordinary evaluator (`P3NativeOrdinary.prog _ (plan s03)`) both return, then each returns two
  words, and the XOR of their first words is `rep` of `(system basis pub).program.constant u g e`,
  and the masks' closed form XOR their second words is `rep` of the extension of the weights at
  the table point;
* `exit_closing`: the same for ExitP's deployed regular evaluator (`privateProfile kernel`) and
  ordinary evaluator (`progLayout _ (plan exitp) 984 1144`).

So the closing values the AIR contracts combine are the programs' (`P3S03Program.sound`,
`P3ExitProgram.sound`) once their masks' word is the masks' closed form. Both hold for every
statement, basis, point and pair of challenges; the alternative is that the bytes the ordinary
evaluator's run fetched by digest are a second preimage of the ordinary tape (`FinishedCollision`).
The Jaune state holding those bytes continues to this evaluator’s exact output and exit state.
Hypotheses: the call-data layout (`Calldata`), the build-evaluated `tight` and `kernelTight`,
`pub.length = 44` for S03, and for ExitP's regular evaluator a frame that starts with empty memory,
as every call frame does.
-/

namespace Dreggference.Evm.P3PaymentClosing
open Jaune Dreggference.Evm
open Dreggference.Evm.P3WideTimes (word)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep rep_add)
open Dreggference.Evm.P3OrdinaryTape
open Dreggference.Evm.P3OrdinaryEvm (Calldata FinishedCollision exitWords)
open Dreggference.Evm.P3OrdinaryProg (Returns bs)
open Dreggference.Evm.P3ExitTape (exitp)
open Dreggference.Evm.P3PolyNorm (two_F)
open Dsig.Piop Dsig.Piop.Twist CommRingOps
set_option autoImplicit false

variable {ctxR ctxO : CallContext}

/-- **The S03 closing values from the deployed evaluators.** -/
theorem s03_closing (ht : tight s03 = true) (basis : Nat → F) (u v : List F) (g e : F)
    (pub : List (BitVec 64)) (hu : u.length = 22) (hv : v.length = 23) (hpub : pub.length = 44)
    (hcdR : Calldata ctxR.calldata (u ++ v ++ [g]) pub) (hcdO : Calldata ctxO.calldata (u ++ v ++ [g]) pub)
    (codeR codeO : ByteArray) (addr : Nat)
    (hcR : P3NativeRegular.prog.compile = .ok codeR) (hCodeR : ctxR.code = codeR)
    (hcO : (P3NativeOrdinary.prog addr (plan s03)).compile = .ok codeO) (hCodeO : ctxO.code = codeO)
    (sR sO : Frame.State) (hER : sR.machine.stack = []) (hEO : sO.machine.stack = [])
    (oR oO : Bytes) (xR xO : Frame.State)
    (hR : Frame.run ⟨0, ctxR, sR⟩ = .ok (.finished oR xR)) (hO : Frame.run ⟨0, ctxO, sO⟩ = .ok (.finished oO xO)) :
    FinishedCollision ctxO addr (plan s03).size (plan s03).digest 1456 sO (bs (tape s03)) oO xO ∨ ∃ A B A' B' : Nat, oR = word A ++ word B ∧ oO = word A' ++ word B' ∧
      A ^^^ A' = rep ((P3S03Program.system basis pub).program.constant u g e) ∧
      rep (P3MaskClosed.maskClosed basis P3S03Program.maskAt 22 u g e ((v.take 22).take 6) ((v.take 22).drop 6)) ^^^
          (B ^^^ B') =
        rep (mle (NativePaymentSound.dup ((P3S03Program.system basis pub).program.weight u g e)).tab
          (v.getD 22 zero :: v.take 22)) := by
  have r := P3RegularS03Run.regular_frame u v g pub hu hv hcdR codeR hcR hCodeR sR hER
  rcases P3OrdinaryEvm.s03_frame ht u v g pub hu hv hpub hcdO addr codeO hcO hCodeO sO hEO with o | k
  · right
    rw [hR] at r
    rw [hO] at o
    obtain ⟨cc, cm⟩ := close_closed two_F basis u v g e pub hu hv
    obtain ⟨pc, pm⟩ := program_ordinary two_F u v g pub hu hv
    refine ⟨_, _, _, _, r, o, ?_, ?_⟩
    · rw [cc, pc, rep_add]
    · rw [cm, pm, rep_add, rep_add, Nat.xor_comm, Nat.xor_assoc]
  · exact .inl (k.finished hO)

/-- **The ExitP closing values from the deployed evaluators.** -/
theorem exit_closing (ht : tight exitp = true) (hk : P3ExitTape.kernelTight = true) (basis : Nat → F)
    (u v : List F) (g e s : F) (pub : List (BitVec 64)) (hu : u.length = 20) (hv : v.length = 20)
    (hcdR : Calldata ctxR.calldata (u ++ v ++ [g]) (exitWords pub))
    (hcdO : Calldata ctxO.calldata (u ++ v ++ [g]) (exitWords pub))
    (codeR codeO : ByteArray) (addr : Nat)
    (hcR : (P3ExitRegular.privateProfile P3ExitTape.kernel).compile = .ok codeR) (hCodeR : ctxR.code = codeR)
    (hcO : (P3NativeOrdinary.progLayout addr (plan exitp) 984 1144).compile = .ok codeO)
    (hCodeO : ctxO.code = codeO)
    (sR sO : Frame.State) (hER : sR.machine.stack = []) (hMR : sR.machine.memory.data.size = 0)
    (hEO : sO.machine.stack = [])
    (oR oO : Bytes) (xR xO : Frame.State)
    (hR : Frame.run ⟨0, ctxR, sR⟩ = .ok (.finished oR xR)) (hO : Frame.run ⟨0, ctxO, sO⟩ = .ok (.finished oO xO)) :
    FinishedCollision ctxO addr (plan exitp).size (plan exitp).digest 1144 sO (bs (tape exitp)) oO xO ∨ ∃ A B A' B' : Nat, oR = word A ++ word B ∧ oO = word A' ++ word B' ∧
      A ^^^ A' = rep ((P3ExitProgram.system basis pub).program.constant u g e) ∧
      rep (P3MaskClosed.maskClosed basis P3ExitGraph.maskAt 20 u g e (v.take 6) (v.drop 6)) ^^^ (B ^^^ B') =
        rep (mle (NativePaymentSound.dup ((P3ExitProgram.system basis pub).program.weight u g e)).tab (s :: v)) := by
  have r := P3ExitRegularRun.exit_frame hk u v g (exitWords pub) hu hv hcdR codeR hcR hCodeR sR hER hMR
  rcases P3OrdinaryEvm.exitp_frame ht u v g pub hu hv hcdO addr codeO hcO hCodeO sO hEO with o | k
  · right
    rw [hR] at r
    rw [hO] at o
    obtain ⟨cc, cm⟩ := P3ExitTape.exit_close_closed two_F basis u v g e s pub hu hv
    obtain ⟨pc, pm⟩ := P3ExitTape.exit_program_ordinary two_F u v g pub hu hv
    refine ⟨_, _, _, _, r, o, ?_, ?_⟩
    · rw [cc, pc]; simp only [rep_add]
    · rw [cm, pm]; simp only [rep_add]; ac_rfl
  · exact .inl (k.finished hO)

#assert_std_axioms s03_closing exit_closing

end Dreggference.Evm.P3PaymentClosing

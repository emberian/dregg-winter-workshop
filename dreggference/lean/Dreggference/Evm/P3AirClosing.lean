-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3PaymentClosing
import Dreggference.Evm.P3AirMaskWeight

/-!
# The AIR verifiers' closing values with the masks' word they compute

`P3PaymentClosing.s03_closing` and `exit_closing` say the deployed evaluators' words, combined as
the AIR contracts' `direct` combines them, are the payment program's constant and its weight
extension once the masks' word is the masks' closed form. `P3AirMaskWeight.s03_mask` and
`exit_mask` say the AIR contracts' `maskWeight` leaves exactly that closed form, with the gate
field's monomial basis. Joined: after `maskWeight`, the word at `mask` XOR the evaluators' second
words is the weight extension of `system gateBasis pub`, and the XOR of their first words is its
constant. The exception gives both the reached ordinary read and the rest of the run
from that state to the supplied normal return (`FinishedCollision`).

* `s03_air_closing`, `exit_air_closing`.

What remains between these and the deployed AIR verifiers' closing check is the contracts' own
composition: the transcript (`outer`, `inner`) that writes the points this file takes as
hypotheses, the STATICCALLs in `direct`, and `finish`.
-/

namespace Dreggference.Evm.P3AirClosing
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.ViewCall (HaltOk)
open Dreggference.Evm.Tactics (EvmHoare hoare_weaken)
open Dreggference.Evm.P3WideTimes (word)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep)
open Dreggference.Evm.P3OrdinaryTape
open Dreggference.Evm.P3OrdinaryEvm (Calldata FinishedCollision exitWords)
open Dreggference.Evm.P3OrdinaryProg (bs)
open Dreggference.Evm.P3ExitTape (exitp)
open Dreggference.Evm.P3MaskBasis (gateBasis)
open Dreggference.Evm.P3AirMaskWeight (Kept)
open Dsig.Piop Dsig.Piop.Twist CommRingOps
set_option autoImplicit false

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World} {ctxR ctxO : CallContext}

/-- **S03**: after the AIR contract's `maskWeight 22 71` on memory holding the gate point `u` at
`0xd00`, the table point `v[0:22]` at `0x1000`, `γ` and `η`, the word it leaves at `mask`, XOR the
deployed evaluators' second words, is the weight extension of `system gateBasis pub`, and the XOR
of their first words is its constant (or the bytes the ordinary run fetched are a second preimage of
its tape). -/
theorem s03_air_closing (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (ht : tight s03 = true) (u v : List F) (γ η s0 : F)
    (pub : List (BitVec 64)) (hu : u.length = 22) (hv : v.length = 23) (hpub : pub.length = 44)
    (hcdR : Calldata ctxR.calldata (u ++ v ++ [γ]) pub) (hcdO : Calldata ctxO.calldata (u ++ v ++ [γ]) pub)
    (codeR codeO : ByteArray) (addr : Nat)
    (hcR : P3NativeRegular.prog.compile = .ok codeR) (hCodeR : ctxR.code = codeR)
    (hcO : (P3NativeOrdinary.prog addr (plan s03)).compile = .ok codeO) (hCodeO : ctxO.code = codeO)
    (sR sO : Frame.State) (hER : sR.machine.stack = []) (hEO : sO.machine.stack = [])
    (oR oO : Bytes) (xR xO : Frame.State)
    (hrunR : Frame.run ⟨0, ctxR, sR⟩ = .ok (.finished oR xR)) (hrunO : Frame.run ⟨0, ctxO, sO⟩ = .ok (.finished oO xO))
    {M0 : Nat → UInt8}
    (hvM : ∀ i, i < 22 → val M0 (0x1000 + 32 * i) = rep ((v.take 22).getD i zero))
    (huM : ∀ j, j < 22 → val M0 (0xd00 + 32 * j) = rep (u.getD j zero))
    (hg : val M0 0x4c0 = rep γ) (he : val M0 0x4e0 = rep η) (hs : val M0 0x480 = rep s0) :
    EvmHoare fns ctx rank hidden (Line w M0 [])
      (fun st => ∃ G, Line w G [] st ∧ val G 0x480 = rep s0 ∧ Kept 22 M0 G ∧
        (FinishedCollision ctxO addr (plan s03).size (plan s03).digest 1456 sO (bs (tape s03)) oO xO ∨ ∃ A B A' B' : Nat, oR = word A ++ word B ∧ oO = word A' ++ word B' ∧
          A ^^^ A' = rep ((P3S03Program.system gateBasis pub).program.constant u γ η) ∧
          val G 0x620 ^^^ (B ^^^ B') =
            rep (mle (NativePaymentSound.dup ((P3S03Program.system gateBasis pub).program.weight u γ η)).tab
              (v.getD 22 zero :: v.take 22)))) R (P3AirCommon.maskWeight 22 71) := by
  have c := P3PaymentClosing.s03_closing ht gateBasis u v γ η pub hu hv hpub hcdR hcdO codeR codeO addr hcR hCodeR
    hcO hCodeO sR sO hER hEO oR oO xR xO hrunR hrunO
  refine hoare_weaken (fun _ h => h) (fun st ⟨G, hl, hm, hs', hk⟩ => ⟨G, hl, hs', hk, ?_⟩) (fun _ h => h)
    (P3AirMaskWeight.s03_mask hR hE hfn hrank u (v.take 22) hu (by simp [hv]) hvM huM hg he hs)
  rcases c with c | ⟨A, B, A', B', h1, h2, h3, h4⟩
  · exact .inl c
  · exact .inr ⟨A, B, A', B', h1, h2, h3, by rw [hm]; exact h4⟩

/-- **ExitP**: the same for the ExitP AIR contract's `maskWeight 20 65`. -/
theorem exit_air_closing (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (ht : tight exitp = true) (hk : P3ExitTape.kernelTight = true)
    (u v : List F) (γ η s s0 : F) (pub : List (BitVec 64)) (hu : u.length = 20) (hv : v.length = 20)
    (hcdR : Calldata ctxR.calldata (u ++ v ++ [γ]) (exitWords pub))
    (hcdO : Calldata ctxO.calldata (u ++ v ++ [γ]) (exitWords pub))
    (codeR codeO : ByteArray) (addr : Nat)
    (hcR : (P3ExitRegular.privateProfile P3ExitTape.kernel).compile = .ok codeR) (hCodeR : ctxR.code = codeR)
    (hcO : (P3NativeOrdinary.progLayout addr (plan exitp) 984 1144).compile = .ok codeO)
    (hCodeO : ctxO.code = codeO)
    (sR sO : Frame.State) (hER : sR.machine.stack = []) (hMR : sR.machine.memory.data.size = 0)
    (hEO : sO.machine.stack = [])
    (oR oO : Bytes) (xR xO : Frame.State)
    (hrunR : Frame.run ⟨0, ctxR, sR⟩ = .ok (.finished oR xR)) (hrunO : Frame.run ⟨0, ctxO, sO⟩ = .ok (.finished oO xO))
    {M0 : Nat → UInt8}
    (hvM : ∀ i, i < 20 → val M0 (0x1000 + 32 * i) = rep (v.getD i zero))
    (huM : ∀ j, j < 20 → val M0 (0xd00 + 32 * j) = rep (u.getD j zero))
    (hg : val M0 0x4c0 = rep γ) (he : val M0 0x4e0 = rep η) (hs : val M0 0x480 = rep s0) :
    EvmHoare fns ctx rank hidden (Line w M0 [])
      (fun st => ∃ G, Line w G [] st ∧ val G 0x480 = rep s0 ∧ Kept 20 M0 G ∧
        (FinishedCollision ctxO addr (plan exitp).size (plan exitp).digest 1144 sO (bs (tape exitp)) oO xO ∨ ∃ A B A' B' : Nat, oR = word A ++ word B ∧ oO = word A' ++ word B' ∧
          A ^^^ A' = rep ((P3ExitProgram.system gateBasis pub).program.constant u γ η) ∧
          val G 0x620 ^^^ (B ^^^ B') =
            rep (mle (NativePaymentSound.dup ((P3ExitProgram.system gateBasis pub).program.weight u γ η)).tab
              (s :: v)))) R (P3AirCommon.maskWeight 20 65) := by
  have c := P3PaymentClosing.exit_closing ht hk gateBasis u v γ η s pub hu hv hcdR hcdO codeR codeO addr hcR
    hCodeR hcO hCodeO sR sO hER hMR hEO oR oO xR xO hrunR hrunO
  refine hoare_weaken (fun _ h => h) (fun st ⟨G, hl, hm, hs', hk'⟩ => ⟨G, hl, hs', hk', ?_⟩) (fun _ h => h)
    (P3AirMaskWeight.exit_mask hR hE hfn hrank u v hu hv hvM huM hg he hs)
  rcases c with c | ⟨A, B, A', B', h1, h2, h3, h4⟩
  · exact .inl c
  · exact .inr ⟨A, B, A', B', h1, h2, h3, by rw [hm]; exact h4⟩

#assert_std_axioms s03_air_closing exit_air_closing

end Dreggference.Evm.P3AirClosing

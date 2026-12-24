-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.HidArena
import Dsig.Verifier.FlatCEndRuns

/-! # The receivers' End theorems in the hiding mode

Each compiled receiver's trust in Rust, for an evaluation over carried values
(`dsig-slab` `hidden::Recorder`, `claim_batch_lean::Padded`): its transparent `OpsSound`, of the
arena read at the bank `b` (`HArena.at`), against the clear environment under `b` (each padded
value `v + b(s)`), **for every bank `b` at which the arena holds** (`HArena.Holds`: the run's
product wires are the products of their factors, its queries are zero). The words, the challenges
and the handles do not depend on the bank; only the reading of the handles does.

Each End theorem concludes, at a bank at which the arena holds and when Rust's evaluation did not
fail, that the compiled receiver's hiding run (`Dsig.Verifier.FlatCHid`) accepts: its public checks
hold and every query it records is zero under the bank; and that Rust's scratch list names, entry
by entry, the hiding run's values under the bank.

That a bank is one at which a run's arena holds is what the product check and the opening give:
`Dsig.Verifier.FlatCHidEnd`. -/

namespace Dsig.Verifier.HidEnd

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.FlatFS Dsig.Verifier.FlatCHid Dsig.Verifier.HidArena
open Dsig.Verifier.FlatCEnd (map_val_eq)

set_option autoImplicit false

variable {F : Type} [LawfulField F]

/-- What an End theorem concludes of the hiding state `t` a receiver ends in: it accepts under the
bank `b`, and Rust's scratch list names its values. -/
def Ends (A : HArena F) (b : Nat → F) (ok : Bool) (qs s : List (BH F)) : Prop :=
  (ok && qsOk b qs) = true ∧ (A.scr.map A.carry).map (BH.eval b) = s.map (BH.eval b)

/-! ## Word rows -/

/-- The trust in `wr_*` for one hiding evaluation of `wr_wiring_receive`. -/
def WordRowsSound (Rs : WordRowsC.RecvOps UInt64 UInt64) (env : WordRowsCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat))
    (A : HArena F) : Prop :=
  ∀ b, A.Holds b → WordRowsCEnd.OpsSound Rs (wrClear env Ph b) (A.at b)

/-- **The word rows' receiver ends at its hiding run.** -/
theorem wordRows_end {Rs : WordRowsC.RecvOps UInt64 UInt64} {env : WordRowsCDyn.Env F} {Ph : List F → Nat → List (F × Option Nat)}
    {A : HArena F} (hs : WordRowsSound Rs env Ph A) (hok : A.ok = true) (lim : Limbs F) (b : Nat → F) (hb : A.Holds b) :
    let t := WordRowsC.receive (H := WrB env Ph lim b) (⟨HSt.init, []⟩ : Sh (HSt F) F)
    Ends A b t.st.ok t.st.qs t.st.s := by
  intro t
  obtain ⟨h1, h2, h3⟩ := WordRowsCEnd.accepts Rs _ (A.at b) (hs b hb) hok
  have e := wordRows_hid env Ph lim b (⟨HSt.init, []⟩ : Sh (HSt F) F)
  refine ⟨(congrArg WordRowsCDyn.St.ok e).trans h1, ?_⟩
  rw [List.map_map]
  exact (map_val_eq (A.at b).val _ _ h2 h3).trans (congrArg WordRowsCDyn.St.s e).symm

/-! ## The wiring -/

/-- The trust in `sw_*` for one hiding evaluation of `sw_wiring_receive t bw nB`. -/
def WiringSound (Rs : WiringC.RecvOps UInt64 UInt64) (env : WiringCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat))
    (A : HArena F) (bw nB : UInt64) : Prop :=
  ∀ b, A.Holds b → WiringCEnd.OpsSound Rs (wiClear env Ph b) (A.at b) bw nB

/-- **The wiring's receiver ends at its hiding run.** -/
theorem wiring_end {Rs : WiringC.RecvOps UInt64 UInt64} {env : WiringCDyn.Env F} {Ph : List F → Nat → List (F × Option Nat)}
    {A : HArena F} {bw nB : UInt64} (hs : WiringSound Rs env Ph A bw nB) (hok : A.ok = true) (lim : Limbs F)
    (b : Nat → F) (hb : A.Holds b) :
    let t := WiringC.receive (H := WiB env Ph lim b) (⟨HSt.init, []⟩ : Sh (HSt F) F) bw nB
    Ends A b t.st.ok t.st.qs t.st.s := by
  intro t
  obtain ⟨h1, h2, h3⟩ := WiringCEnd.accepts Rs _ (A.at b) (hs b hb) hok
  have e := wiring_hid env Ph lim b (⟨HSt.init, []⟩ : Sh (HSt F) F) bw nB
  refine ⟨(congrArg WiringCDyn.St.ok e).trans h1, ?_⟩
  rw [List.map_map]
  exact (map_val_eq (A.at b).val _ _ h2 h3).trans (congrArg WiringCDyn.St.s e).symm

/-! ## The multiplier -/

/-- The trust in `im_*` for one hiding evaluation of `im_receive`. -/
def IntMulSound (Rs : IntMulC.Ops UInt64 UInt64) (env : IntMulCSound.Env F) (Ph : List F → Nat → List (F × Option Nat))
    (A : HArena F) : Prop :=
  ∀ b, A.Holds b → IntMulCEnd.OpsSound Rs (imClear env Ph b) (A.at b)

/-- **The multiplier's receiver ends at its hiding run.** -/
theorem intMul_end {Rs : IntMulC.Ops UInt64 UInt64} {env : IntMulCSound.Env F} {Ph : List F → Nat → List (F × Option Nat)}
    {A : HArena F} (hs : IntMulSound Rs env Ph A) (hok : A.ok = true) (lim : Limbs F) (b : Nat → F) (hb : A.Holds b) :
    let t := IntMulC.receive (H := ImB env Ph lim) (⟨HSt.init, []⟩ : Sh (HSt F) F)
    Ends A b t.st.ok t.st.qs t.st.s := by
  intro t
  obtain ⟨h1, h2⟩ := IntMulCEnd.accepts Rs _ (A.at b) (hs b hb) hok
  have e := intMul_hid env Ph lim b (⟨HSt.init, []⟩ : Sh (HSt F) F)
  refine ⟨(congrArg IntMulCSound.St.ok e).trans h1, ?_⟩
  rw [List.map_map]
  exact h2.trans (congrArg IntMulCSound.St.s e).symm

/-! ## The hash prover -/

/-- The trust in `ax_*` for one hiding evaluation of `ax_receive`. -/
def ArxSound (Rs : ArxC.Ops UInt64 UInt64) (env : ArxCSound.Env F) (Ph : List F → Nat → List (F × Option Nat))
    (A : HArena F) : Prop :=
  ∀ b, A.Holds b → ArxCEnd.OpsSound Rs (axClear env Ph b) (A.at b)

/-- **The hash prover's receiver ends at its hiding run.** -/
theorem arx_end {Rs : ArxC.Ops UInt64 UInt64} {env : ArxCSound.Env F} {Ph : List F → Nat → List (F × Option Nat)}
    {A : HArena F} (hs : ArxSound Rs env Ph A) (hok : A.ok = true) (lim : Limbs F) (b : Nat → F) (hb : A.Holds b) :
    let t := ArxC.receive (H := AxB env Ph lim) (⟨HSt.init, []⟩ : Sh (HSt F) F)
    Ends A b t.st.ok t.st.qs t.st.s := by
  intro t
  obtain ⟨h1, h2⟩ := ArxCEnd.accepts Rs _ (A.at b) (hs b hb) hok
  have e := arx_hid env Ph lim b (⟨HSt.init, []⟩ : Sh (HSt F) F)
  refine ⟨(congrArg ArxCSound.St.ok e).trans h1, ?_⟩
  rw [List.map_map]
  exact h2.trans (congrArg ArxCSound.St.s e).symm

/-! ## The claim batch -/

/-- The trust in `cb_*` for one hiding evaluation of `cb_receive`, not deferred, on `K` claims whose
carried values `vs` the driver pushed (`t0` the token after them). -/
def ClaimBatchSound (Rs : ClaimBatchC.RecvOps UInt64 UInt64) (env : ClaimBatchCDyn.Env F) (Ph : List F → Nat → List (F × Option Nat))
    (A : HArena F) (t0 : UInt64) (vs : List (BH F)) (K : UInt64) : Prop :=
  ∀ b, A.Holds b → ClaimBatchCEnd.OpsSound Rs (cbClear env Ph b) (A.atCb b) t0 (vs.map (BH.eval b)) K false

/-- **The claim batch's receiver ends at its hiding run.** -/
theorem claimBatch_end {Rs : ClaimBatchC.RecvOps UInt64 UInt64} {env : ClaimBatchCDyn.Env F} {Ph : List F → Nat → List (F × Option Nat)}
    {A : HArena F} {t0 : UInt64} {vs : List (BH F)} {K : UInt64} (hs : ClaimBatchSound Rs env Ph A t0 vs K)
    (hok : A.ok = true) (lim : Limbs F) (b : Nat → F) (hb : A.Holds b) :
    let t := ClaimBatchC.receive (H := CbB env Ph lim b) (⟨⟨vs, 0, true, [], 0⟩, []⟩ : Sh (HSt F) F) K false
    Ends A b t.st.ok t.st.qs t.st.s := by
  intro t
  obtain ⟨h1, h2, h3⟩ := ClaimBatchCEnd.accepts Rs _ (A.atCb b) (hs b hb) hok
  have e := claimBatch_hid env Ph lim b (⟨⟨vs, 0, true, [], 0⟩, []⟩ : Sh (HSt F) F) K false
  refine ⟨(congrArg ClaimBatchCDyn.St.ok e).trans h1, ?_⟩
  rw [List.map_map]
  exact (map_val_eq (A.atCb b).val _ _ h2 h3).trans (congrArg ClaimBatchCDyn.St.s e).symm

#assert_std_axioms wordRows_end wiring_end intMul_end arx_end claimBatch_end

end Dsig.Verifier.HidEnd

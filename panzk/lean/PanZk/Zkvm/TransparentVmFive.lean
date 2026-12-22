-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentVmSumcheck

/-! # The monad's operations over `GF(2^320)`, a value five words

`TransparentVmSpec` and `TransparentVmSumcheck` state what the operations of `TransparentVm.VM F` build for any
challenge field, a value `F.words` words and an export `exportWords F`. The pointer link's specification
(`TransparentLinksSpec`) and its soundness are of proofs over `bin320`, the field of a recursion child, and are
written with that field's numbers: 5 words a value, 6 an export. This file is those statements at `bin320` with the
numbers; each is the general one, since `bin320.words` is `5` by evaluation. -/

namespace PanZk.Zkvm.TransparentVmFive

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec
open PanZk.Zkvm.TransparentVmSumcheck
open Dsig.BinField

set_option autoImplicit false

variable {S : Streams}

theorem challenge_spec {s : St bin320} (h : Inv S s) :
    Spec S s challenge True
      (fun a s' => Holds S s' a (extAt S 1 s.cur.draw.1) ∧ s'.cur = drawN 4 s.cur.draw.2.1 ∧ s'.epos = s.epos) :=
  TransparentVmSpec.challenge_spec h

theorem export_spec {s : St bin320} (h : Inv S s) (vs : List V) (xs : Nat → BinExt320)
    (hv : ∀ i (hi : i < vs.length), Holds S s vs[i] (xs i)) :
    Spec S s («export» vs) (∀ i, i < vs.length → extAt S 2 (s.epos + 6 * i) = xs i)
      (fun _ s' => s'.cur = s.cur ∧ s'.epos = s.epos + 6 * vs.length) :=
  TransparentVmSpec.export_spec h vs xs hv

theorem recv1_at {s : St bin320} (h : Inv S s) :
    Spec S s recv1 True (fun a s' => Holds S s' a (extAt S 0 s.cur.apos) ∧ s'.cur.apos = s.cur.apos + 5 ∧
      s'.cur.sblocks = s.cur.sblocks ∧ s'.cur.squeezing = false ∧ s'.epos = s.epos) :=
  TransparentVmSumcheck.recv1_at h

theorem challenge_at {s : St bin320} (h : Inv S s) (hsq : s.cur.squeezing = false) :
    Spec S s challenge True (fun a s' => Holds S s' a (extAt S 1 (17 * s.cur.sblocks)) ∧
      s'.cur.apos = s.cur.apos ∧ s'.cur.sblocks = s.cur.sblocks + 1 ∧ s'.cur.squeezing = true ∧
      s'.epos = s.epos) :=
  TransparentVmSumcheck.challenge_at h hsq

theorem recv_at {s : St bin320} (h : Inv S s) (n : Nat) (hn : 0 < n) :
    Spec S s (recv n) True (fun gs s' =>
      HoldsL S s' gs ((List.range n).map fun k => extAt S 0 (s.cur.apos + 5 * k)) ∧ gs.length = n ∧
      s'.cur.apos = s.cur.apos + 5 * n ∧ s'.cur.sblocks = s.cur.sblocks ∧ s'.cur.squeezing = false ∧
      s'.epos = s.epos) :=
  TransparentVmSumcheck.recv_at h n hn

/-- The message of round `i` of degree `d` from absorbed word `a`: `d` values of five words. -/
theorem rndMsg_five (a d i : Nat) :
    rndMsg (F := bin320) S a d i = (List.range d).map fun k => extAt S 0 (a + 5 * d * i + 5 * k) := rfl

theorem verifyRounds_spec {s : St bin320} (h : Inv S s) {claim : V} {x : BinExt320}
    (hc : Holds S s claim x) (vars d : Nat) (hd : 0 < d) :
    Spec S s (TransparentVm.verifyRounds claim vars d) True (fun r s' =>
      HoldsL S s' r.1 ((List.range vars).map (roundCh S s.cur.sblocks)) ∧
      Holds S s' r.2 (rndClaim S s.cur.apos s.cur.sblocks d x vars) ∧
      s'.cur.apos = s.cur.apos + 5 * d * vars ∧ s'.cur.sblocks = s.cur.sblocks + vars ∧
      (0 < vars → s'.cur.squeezing = true) ∧ (vars = 0 → s'.cur = s.cur) ∧ s'.epos = s.epos) :=
  TransparentVmSumcheck.verifyRounds_spec h hc vars d hd

#assert_std_axioms challenge_spec export_spec recv1_at challenge_at recv_at rndMsg_five verifyRounds_spec

end PanZk.Zkvm.TransparentVmFive

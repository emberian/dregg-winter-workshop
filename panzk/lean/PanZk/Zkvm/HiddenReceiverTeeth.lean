-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.HiddenStatementOk
import PanZk.Zkvm.HiddenWireLayout
import PanZk.Zkvm.HiddenWordRows

/-! Small counterexamples at the receivers. A projection can miss a
nonzero gate even though the full verifier has a counted bound. A word
forged at the first carried position breaks the wide copy. -/

namespace PanZk.Zkvm.HiddenReceiverTeeth
open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemVmRefine SemVmLinks SemVmState
open HiddenBookSound HiddenPlacement HiddenWiring HiddenStatement HiddenWireLayout
open HiddenRowAlgebra HiddenRagged HiddenWordRows HiddenWordBits
open SolanaSquared.Book
open Dsig.Crypto.HiddenRun Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Piop.PointerLink.One (bitsPt)
set_option autoImplicit false

def oneBad : Region := ⟨⟨0,0,0,[]⟩,[⟨.const 1#64,.const 1#64,.zero⟩]⟩

variable {R : Type} [LawfulField R]

/-- On one bad bit, the all-zero point sees it and the all-one point
misses it. This is why the bound includes the initial projection. -/
#tooth tooth_projection : ∀ W : Nat → Nat,
    projected 6 W (bitsPt 0 6 : List R) oneBad = one ∧
    projected 6 W (bitsPt 63 6 : List R) oneBad = zero := by
  intro W
  unfold projected
  rw [HiddenAligned.mle_bitsPt, HiddenAligned.mle_bitsPt]
  have hk : oneBad.k = 6 := by kernel_decide
  have hv : oneBad.v = 6 := by kernel_decide
  have hr : row oneBad 0 = ⟨.const 1#64,.const 1#64,.zero⟩ := by kernel_decide
  have hr' : row oneBad 63 = ⟨.const 1#64,.const 1#64,.zero⟩ := by kernel_decide
  simp [defect,side,hk,hv,hr,hr',bitVal,one_mul,add_zero,zero_mul]

variable [DecidableEq R]

/-- The small case has 20 coins and numerator 38. The exact error count
also applies at larger dimensions and to the actual step book. -/
theorem oneBad_bound (S : List R) (hS : S.Nodup) (h2 : Char2 R)
    (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node 4)
    (W : Nat → Nat) (Q : List R → R → Bool)
    (hq : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e) (msg : Nat → List R → R) :
    Bound Q msg S (wordRowsProg node 6 [oneBad]) 0 [] [] 20 38 :=
  wordRowsProg_bound S hS h2 node h0 h1 hnd 6 [oneBad] W Q hq oneBad List.mem_cons_self 0
    (by decide) _ List.mem_cons_self (by change ¬ (1#64 &&& 1#64) ^^^ 0#64 = 0#64; decide) msg

/-- Alter just the low word of the projected pre-root. Even if the row
is otherwise valid, the wiring run must reject outside its coin bound. -/
theorem forged_pre_bound (S : List R) (hS : S.Nodup) (h2 : Char2 R) (sh : Shape)
    (logK lv : Nat) (root : Root sh lv) (a : Params) (p : Batch) (W : Nat → Nat)
    (Q : List R → R → Bool) (hq : ∀ x e, Q x e = true → mle (PointerLink.One.bits W) x = e)
    (msg : Nat → List R → R) :
    let G := HiddenTiled.tiledGeom solanaSquaredStepBook sh logK
    let T := readTrace G solanaSquaredStepBook sh W
    let w := statement G sh lv a p
    let L := wireLayout sh logK
    T.entry (entryWPreRoot 0) ≠ p.pre.a →
      Bound Q msg S (wiringProg w L) 0 [] [] (wiringCoins w L) (wiringBound w) := by
  intro G T w L ne
  obtain ⟨hl,hb⟩ := wireLayout_ok sh logK
  refine wiringProg_bound h2 S hS _ (statement_ok sh logK lv a p root) _ hl hb (tableBits W) ?_ Q hq msg
  intro hw
  exact ne (congrArg Dg.a (pins_of_holds root hw).before)

#assert_std_axioms tooth_projection oneBad_bound forged_pre_bound
end PanZk.Zkvm.HiddenReceiverTeeth

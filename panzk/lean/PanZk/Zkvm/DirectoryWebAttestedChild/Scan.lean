-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Length
import PanZk.Zkvm.DirectoryWebAttestedChild.HttpHead
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonBounded
import PanZk.Zkvm.PublicHttpsJsonStep

/-! # The strict reader's remaining call

Produce the actual successful scanner invocation, including its fuel,
a nonempty body and a length that fits the array cursor. The last
implication applies its bounded postcondition to this invocation only.
The proof that region 28 establishes that postcondition is separate.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json (initialCarry eof_of_run EndCheck)
open PanZk.Zkvm.FpPcsLink (shifted)
set_option autoImplicit false
set_option maxRecDepth 4096

theorem WebEntryFacts.scan {m : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked}
    {pre cfg : Dg} {ret : Word} {v : WebVals} (f : WebEntryFacts sp H Q m pre cfg ret v)
    (hb : PublicHttps.HasPublicHttps directoryWebChildBook cWebWords) (hs : IsComp H Q sp)
    (hp : Book.IsPerm keccakP12Perm sp) :
    ∃ r : SRec, BookSem directoryWebChildBook m sp r ∧ r.region = 28#64 ∧ r.status = 0#64 ∧
      r.arg1 = v.loc 2 ∧ r.arg0.toNat < r.arg1.toNat ∧ r.arg1.toNat < 2^32 ∧
      r.carry = initialCarry (v.x 69 + v.loc 1) (v.x 75) 1#64 1#64 10#64 66#64 v.acc0 ∧
      httpHeadC strictReading m 0#64 r.arg1
        [v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] r.arg0 ∧
      (jsonAtPathBoundedC strictReading H Q m r.arg0 r.arg1 r.carry r.ret →
        Book.Broken H Q ∨ WebChildOk strictReading
          (pinnedPolicy (v.blk 12) (v.blk 13) (v.blk 14) (v.blk 15) (v.blk 16))
          (originAt m v) (handleAt m v) v.stmt (arenaStatement (shifted m (v.x 68)))) := by
  obtain ⟨bs, rj, ⟨fi, fo, head⟩, ⟨ji, jo, run⟩⟩ := f.read
  let r : SRec := ⟨28#64, bs, v.loc 2, ji, rj, jo, 0#64,
    initialCarry (v.x 69 + v.loc 1) (v.x 75) 1#64 1#64 10#64 66#64 v.acc0⟩
  have h : httpHeadC strictReading m 0#64 (v.loc 2)
      [v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] bs :=
    httpHeadProg_correct hb (r := ⟨27#64, 0#64, v.loc 2, fi, bs, fo, 0#64,
      [v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]⟩) head rfl rfl
  have bound := f.response_length hb hs hp
  refine ⟨r, run, rfl, rfl, rfl, ?_, bound, rfl, h, ?_⟩
  · have le := (h rfl (by
      intro i lo hi
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).1
    refine Nat.lt_of_le_of_ne le fun eq => ?_
    have endCheck := eof_of_run hb hs (r := r) run rfl rfl (BitVec.eq_of_toNat_eq eq)
    have complete : (0#64 : Word) = 5#64 ∨ (0#64 : Word) = 4#64 := EndCheck.complete endCheck
    exact absurd complete (by decide)
  · intro json
    obtain ⟨s, records, tr, secret, hw, ho, ha, close, headers, tree, sentinel, root⟩ :=
      f.opening hb hs hp
    exact f.compose hb hp hs secret hw ho ha close headers tree sentinel root h (json bound)

#assert_std_axioms WebEntryFacts.scan
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild

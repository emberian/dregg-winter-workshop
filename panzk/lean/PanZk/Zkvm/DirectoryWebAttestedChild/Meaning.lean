-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Facts

/-! # What the checked heap fields say about the registration

The pins are in the quorum's own arena. The tree and HTTP calls share
the record and stream addresses of the authenticated decryption, and
the JSON call starts at the actual result of the HTTP call. The settled
statement, name and identity can be opened by the directory parent.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (commitD50)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.Zkvm.MlDsaBook (wd wd_shift)
open PanZk.WitnessedCall (leWords appStream realPrimitives)
open PanZk.WitnessedCall.RecordBook (Secret32 adviceWord RecordsAt)
open PanZk.WitnessedCall.Text (streamBytes)

set_option autoImplicit false
variable {mem : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {pre cfg : Dg}
  {ret : Word} {v : WebVals}

private theorem moved_word (m : Heap) (b p : Word) (i : Nat) :
    wd (shifted m b) p i = wd m (b + p) i := by
  simp only [wd, shifted, BitVec.add_assoc]

/-- The four pins at the address actually given to the verifier, in seat order. -/
theorem WebEntryFacts.seatWords (f : WebEntryFacts sp H Q mem pre cfg ret v)
    {p0 p1 p2 p3 : Dg} (h0 : v.blk 13 = p0) (h1 : v.blk 14 = p1)
    (h2 : v.blk 15 = p2) (h3 : v.blk 16 = p3) :
    ∀ i, i < 16 → wd (shifted mem (v.x 68)) 154#64 i =
      (p0.words ++ (p1.words ++ (p2.words ++ p3.words))).getD i 0#64 := by
  intro i hi
  rw [moved_word, show (154#64 : Word) = w64 154 from rfl, wd_shift, ← h0, ← h1, ← h2, ← h3]
  exact f.pins i hi

/-- The precise wire policy passed to region 1. This does not infer
signature verification from a region number. -/
theorem WebEntryFacts.policy (f : WebEntryFacts sp H Q mem pre cfg ret v)
    {policy : Dg} (h : v.blk 12 = policy) :
    2 ≤ policy.a.toNat ∧ policy.c.toNat ≤ (v.x 88).toNat ∧ (v.x 88).toNat ≤ policy.d.toNat ∧
    ∃ r, ranAt sp 1#64 mem policy.b policy.a [v.x 68] r := by
  subst policy
  exact ⟨f.tTwo, f.time.1, f.time.2, f.quorum⟩

/-- Record, tree and parser calls agree on the response direction, start,
length and advice. The tree's list still needs its own interpretation. -/
theorem WebEntryFacts.response (f : WebEntryFacts sp H Q mem pre cfg ret v) :
    ∃ s opened tr bs rj,
      Secret32 s ∧
      (List.range 4).map (wd mem (v.x 69 + v.x 72)) = leWords 4 s ∧
      RecordsAt mem (v.x 69 + v.loc 0) opened ∧
      appStream realPrimitives true s 0 opened =
        some (streamBytes mem (v.x 69 + v.loc 1) 0 (v.loc 2).toNat) ∧
      ranAt sp 24#64 mem (v.x 69 + v.loc 0) (v.x 70)
        [0#64, 0#64, v.x 69 + v.loc 3, v.x 70, v.x 71] tr ∧
      (mem (mem (mem tr).2).1).1 = 0#64 ∧ recAt mem (mem tr).1 = v.blk 25 ∧
      ranAt sp 27#64 mem 0#64 (v.loc 2)
        [v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] bs ∧
      ranAt sp 28#64 mem bs (v.loc 2)
        ([v.x 69 + v.loc 1, 0#64, 0#64, 0#64, 0#64, v.x 75, 1#64, 0#64, 0#64, 0#64, 0#64,
          0#64, 0#64, 0#64, 1#64, 10#64, 66#64] ++ (v.acc0.words ++ [0#64])) rj := by
  obtain ⟨_, hrec, _⟩ := f.record
  obtain ⟨s, hs, hw, ⟨_, opened, ho, _, ha⟩, _⟩ := hrec f.rEven
  obtain ⟨tr, ht, hz, hr⟩ := f.tree
  obtain ⟨bs, rj, hh, hj⟩ := f.read
  refine ⟨s, opened, tr, bs, rj, hs, ?_, ?_, ?_, ht, hz, hr, hh, hj⟩
  · rw [← hw]
    exact List.map_congr_left fun i _ => (moved_word mem (v.x 69) (v.x 72) i).symm
  · rw [f.locAt 0 (by decide), ← moved_word]
    exact PublicHttps.shifted_recordsAt ho
  · rw [PublicHttps.shifted_streamBytes, Nat.sub_zero] at ha
    rw [f.locAt 1 (by decide), f.locAt 2 (by decide), ← moved_word, ← moved_word]
    exact ha

private theorem commit_inj (nb : ¬ Book.Broken H Q) {a b : D50}
    (ha : Q ⟨a.a, a.b, a.c, a.d⟩ ⟨a.e, a.f, a.g, 0#64⟩)
    (hb : Q ⟨b.a, b.b, b.c, b.d⟩ ⟨b.e, b.f, b.g, 0#64⟩)
    (e : commitD50 H a = commitD50 H b) : a = b := by
  have eq := block_inj nb ha hb e
  cases a
  cases b
  simp only [Dg.mk.injEq] at eq
  simp only [D50.mk.injEq]
  exact ⟨eq.1.1, eq.1.2.1, eq.1.2.2.1, eq.1.2.2.2, eq.2.1, eq.2.2.1, eq.2.2.2.1⟩

/-- The parent and child must agree on all three fields of the settled root
unless a queried compression collides or returns the zero block. -/
theorem WebEntryFacts.settled_eq (f : WebEntryFacts sp H Q mem pre cfg ret v)
    {name stmt : D50} {ident : Dg}
    (hn : Q ⟨name.a, name.b, name.c, name.d⟩ ⟨name.e, name.f, name.g, 0#64⟩)
    (hs : Q ⟨stmt.a, stmt.b, stmt.c, stmt.d⟩ ⟨stmt.e, stmt.f, stmt.g, 0#64⟩)
    (hc : ChainIn H Q Dg.zero [commitD50 H name, commitD50 H stmt, ident])
    (he : recAt mem (mem ret).1 = chain H [commitD50 H name, commitD50 H stmt, ident]) :
    Book.Broken H Q ∨ v.nameKey = name ∧ v.stmt = stmt ∧ v.ident = ident := by
  by_cases nb : Book.Broken H Q
  · exact .inl nb
  have h := chain_eq nb f.settledAsked hc (f.settled.symm.trans he)
  obtain ⟨h₁, hrest⟩ := List.cons.inj h
  obtain ⟨h₂, hlast⟩ := List.cons.inj hrest
  exact .inr ⟨commit_inj nb f.nameAsked hn h₁, commit_inj nb f.stmtAsked hs h₂,
    (List.cons.inj hlast).1⟩

#assert_std_axioms WebEntryFacts.seatWords WebEntryFacts.policy WebEntryFacts.response
  WebEntryFacts.settled_eq

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild

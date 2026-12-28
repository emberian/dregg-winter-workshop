-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileEntry
import PanZk.Zkvm.SolanaSquaredContractSound

/-!
# Credits in the Agile book

The public gains are signed words. Both old and new counters are unsigned.
For Fund and Deposit the equalities below are in the natural numbers and the
integers, including the sum of the bounty and first inbox on the native port.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRegionsEmit.SemReg PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked B chainBlocks chain_asked unbroken)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.ZkLean.SemVmBookSound (SemSponge ScopedSemSponge TraceQueriedSponge HashEvent)

set_option autoImplicit false

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel}
    {cs : List Word} {ret : Word} {rec : SRec}

/-- The new counters and both gains, with the same implementation, root and
steward on both sides. The native balance counts bounty and inbox together. -/
def Credit (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (cs : List Word) (ret : Word)
    (db du dv : Nat) (g0 g1 : Word) : Prop :=
  let s := B mem 1
  ∃ (impl : Dg) (b u v : Word),
    OpensHeld H Q (dgAt cs 0) impl (B mem 0) (B mem 2) s.a s.b s.c ∧
    Settled H Q mem ret (B mem 8) (B mem 9) (B mem 10) (B mem 11) impl (B mem 0) (B mem 2) b u v g0 g1 ∧
    b.toNat = s.a.toNat + db ∧ u.toNat = s.b.toNat + du ∧ v.toNat = s.c.toNat + dv ∧
    g0.toInt = (db : Int) + du ∧ g1.toInt = (dv : Int) ∧
    (b.toNat : Int) + u.toNat = s.a.toNat + (s.b.toNat : Int) + g0.toInt ∧
    (v.toNat : Int) = (s.c.toNat : Int) + g1.toInt

private theorem add_exact {x y : Word} (hx : x.toNat < lim) (hy : y.toNat < lim) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
  have := lt_lim hx
  have := lt_lim hy
  omega

theorem Took.credits (t : Took H Q mem sponge cs ret) :
    ((B mem 1).d = 1#64 → Credit H Q mem cs ret (B mem 9).c.toNat 0 0 (B mem 9).c 0#64) ∧
    ((B mem 1).d = 2#64 → Credit H Q mem cs ret 0 (B mem 9).c.toNat (B mem 9).d.toNat (B mem 9).c (B mem 9).d) := by
  obtain ⟨i, _, _, _, _, _, _, _, opened, selected, _⟩ := t.moved
  obtain ⟨b, u, v⟩ := t.small
  constructor
  · intro h
    have a := t.fund h
    have e := add_exact b a
    refine ⟨i, _, _, _, (opened (by rw [h]; decide)).2, selected.fund h, e, rfl, rfl, ?_, rfl, ?_, ?_⟩
    · simp only [Int.natCast_zero, Int.add_zero, toInt_of_lt a]
    · rw [e, toInt_of_lt a]; omega
    · simp
  · intro h
    obtain ⟨a, d⟩ := t.deposit h
    have e := add_exact u a
    have f := add_exact v d
    refine ⟨i, _, _, _, (opened (by rw [h]; decide)).2, selected.deposit h, rfl, e, f, ?_, toInt_of_lt d, ?_, ?_⟩
    · simp only [Int.natCast_zero, Int.zero_add, toInt_of_lt a]
    · rw [e, toInt_of_lt a]; omega
    · rw [f, toInt_of_lt d]; omega

/-- A successful run gives both branch rules on the actual move header and
retains all the sponge queries that authenticated those fields. -/
theorem agile_credits (sem : BookSem agileBook mem (SemSponge H) rec) (entry : rec.region = 19#64) (ok : rec.status = 0#64) :
    ∃ blocks : List Block64, (∀ x ∈ blocks, TraceQueriedSponge agileBook mem H x rec) ∧
      Took H (· ∈ blocks) mem (ScopedSemSponge H (· ∈ blocks)) rec.carry rec.ret ∧
      ((B mem 1).d = 1#64 → Credit H (· ∈ blocks) mem rec.carry rec.ret (B mem 9).c.toNat 0 0 (B mem 9).c 0#64) ∧
      ((B mem 1).d = 2#64 → Credit H (· ∈ blocks) mem rec.carry rec.ret 0 (B mem 9).c.toNat (B mem 9).d.toNat (B mem 9).c (B mem 9).d) := by
  obtain ⟨blocks, q, took⟩ := agile_took sem entry ok
  exact ⟨blocks, q, took, took.credits⟩

/-- Read both gains and the location of a Fund directly from the return
pointers of the successful call. -/
theorem fund_published (sem : BookSem agileBook mem (SemSponge H) rec)
    (entry : rec.region = 19#64) (ok : rec.status = 0#64) (kind : (B mem 1).d = 1#64) :
    Published mem rec.ret (recAt mem (mem rec.ret).1) (B mem 9).c 0#64
      (B mem 8) (B mem 9).a (B mem 9).b (B mem 10) (B mem 11) := by
  obtain ⟨_, _, _, fund, _⟩ := agile_credits sem entry ok
  obtain ⟨_, _, _, _, _, settled, _⟩ := fund kind
  exact settled.published

/-- The same return layout carries both deposited amounts for Deposit. -/
theorem deposit_published (sem : BookSem agileBook mem (SemSponge H) rec)
    (entry : rec.region = 19#64) (ok : rec.status = 0#64) (kind : (B mem 1).d = 2#64) :
    Published mem rec.ret (recAt mem (mem rec.ret).1) (B mem 9).c (B mem 9).d
      (B mem 8) (B mem 9).a (B mem 9).b (B mem 10) (B mem 11) := by
  obtain ⟨_, _, _, _, deposit⟩ := agile_credits sem entry ok
  obtain ⟨_, _, _, _, _, settled, _⟩ := deposit kind
  exact settled.published

/-- Even an amount which fits alone must be refused when the resulting
counter would reach the limit. The comparisons here precede any reduction to words. -/
theorem refuses_overflow (sem : BookSem agileBook mem (SemSponge H) rec) (entry : rec.region = 19#64)
    (over : ((B mem 1).d = 1#64 ∧ lim ≤ (B mem 1).a.toNat + (B mem 9).c.toNat) ∨
      ((B mem 1).d = 2#64 ∧ (lim ≤ (B mem 1).b.toNat + (B mem 9).c.toNat ∨
        lim ≤ (B mem 1).c.toNat + (B mem 9).d.toNat))) :
    rec.status ≠ 0#64 := by
  intro ok
  obtain ⟨_, _, _, fund, deposit⟩ := agile_credits sem entry ok
  rcases over with ⟨k, l⟩ | ⟨k, l⟩
  · obtain ⟨_, _, _, _, _, out, e, _⟩ := fund k
    exact Nat.not_le_of_lt out.small.1 (by rw [e]; exact l)
  · obtain ⟨_, _, _, _, _, out, _, eu, ev, _⟩ := deposit k
    rcases l with l | l
    · exact Nat.not_le_of_lt out.small.2.1 (by rw [eu]; exact l)
    · exact Nat.not_le_of_lt out.small.2.2 (by rw [ev]; exact l)

/-- The public circuit reads the commitment and every word in order from the
two pointers returned by the region. -/
theorem Published.public_words {post tx key inst : Dg} {g0 g1 nonce slot : Word}
    {obl : Bool} {w : Nat → Word}
    (published : Published mem (w entryWRet0) post g0 g1 tx nonce slot key inst)
    (sat : (stateEntryCircuit agileAbi obl).Sat w)
    (arena : ∀ p ∈ stateEntryArenaPorts agileAbi obl, (w p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map w = [(mem (w a)).1, (mem (w a)).2])
    (ok : w entryWStatus = 0#64) :
    entrySettledRoots.map w = post.words ∧
    (stateEntryOuts agileAbi obl).map w = outs g0 g1 tx nonce slot key inst := by
  obtain ⟨root, fields⟩ := (stateEntry_reads agileAbi obl w sat mem arena).2.1 ok
  refine ⟨by rw [root, ← published.1]; rfl, ?_⟩
  apply List.ext_getElem
  · simp only [stateEntryOuts, List.length_map, List.length_range, outs_length]
  · intro j hj hk
    simp only [stateEntryOuts, List.length_map, List.length_range] at hj
    simp only [stateEntryOuts, List.getElem_map, List.getElem_range]
    exact (fields j hj).trans (published.2 j _ (List.getElem?_eq_getElem hk))

/-- Relate the counters and the five terms blocks read from a witness to a
previously known opening of the public commitments. The exceptional hash
event is confined to the run and those two openings. -/
theorem Credit.bind {db du dv : Nat} {g0 g1 : Word}
    (c : Credit H Q mem cs ret db du dv g0 g1)
    (t : Took H Q mem sponge cs ret)
    {terms : List Dg} {impl root steward : Dg} {b u v : Word}
    (before : dgAt cs 0 = chain (comp H) (heldBlocks impl root steward b u v))
    (args : dgAt cs 4 = chain (comp H) terms) :
    HashEvent H (fun x => Q x ∨ x ∈ chainBlocks H Dg.zero terms ∨
      x ∈ chainBlocks H Dg.zero (heldBlocks impl root steward b u v)) ∨
    (termBlocks mem = terms ∧ B mem 0 = root ∧ B mem 2 = steward ∧
     (B mem 1).a = b ∧ (B mem 1).b = u ∧ (B mem 1).c = v ∧
     ∃ b' u' v', Settled H Q mem ret (B mem 8) (B mem 9) (B mem 10) (B mem 11) impl root steward b' u' v' g0 g1 ∧
       b'.toNat = b.toNat + db ∧ u'.toNat = u.toNat + du ∧ v'.toNat = v.toNat + dv) := by
  refine (Classical.em _).imp id fun no => ?_
  have nb := unbroken no
  obtain ⟨i, b', u', v', pre, post, eb, eu, ev, _⟩ := c
  have ts := chain_eq nb (weaken_chain (fun _ h => .inl h) t.terms.2)
    (chain_asked (fun _ h => .inr (.inl h))) (t.terms.1.symm.trans args)
  have held := chain_eq nb (weaken_chain (fun _ h => .inl h) pre.2)
    (chain_asked (fun _ h => .inr (.inr h))) (pre.1.symm.trans before)
  simp only [heldBlocks, List.cons.injEq, Dg.mk.injEq, and_true] at held
  obtain ⟨ei, er, ⟨hb, hu, hv⟩, es⟩ := held
  rw [ei, er, es] at post
  rw [hb] at eb
  rw [hu] at eu
  rw [hv] at ev
  exact ⟨ts, er, es, hb, hu, hv, b', u', v', post, eb, eu, ev⟩

/-- A credit as seen on the state entry wires. The same implementation, root
and steward occur in both commitment openings. The signed gains also account
for the full change to each port, including the bounty in the native port. -/
def PublicCredit (H : Sponge64) (mem : Heap) (obl : Bool) (w : Nat → Word)
    (db du dv : Nat) (g0 g1 : Word) : Prop :=
  let s := B mem 1
  ∃ (i : Dg) (b u v : Word),
    entryPreRoots.map w = (chain (comp H) (heldBlocks i (B mem 0) (B mem 2) s.a s.b s.c)).words ∧
    entrySettledRoots.map w = (chain (comp H) (heldBlocks i (B mem 0) (B mem 2) b u v)).words ∧
    (stateEntryOuts agileAbi obl).map w = outs g0 g1 (B mem 8) (B mem 9).a (B mem 9).b (B mem 10) (B mem 11) ∧
    b.toNat < lim ∧ u.toNat < lim ∧ v.toNat < lim ∧
    b.toNat = s.a.toNat + db ∧ u.toNat = s.b.toNat + du ∧ v.toNat = s.c.toNat + dv ∧
    g0.toInt = (db : Int) + du ∧ g1.toInt = (dv : Int) ∧
    (b.toNat : Int) + u.toNat = s.a.toNat + (s.b.toNat : Int) + g0.toInt ∧
    (v.toNat : Int) = (s.c.toNat : Int) + g1.toInt

/-- A state entry with this root record settles the actual held commitment and
publishes both gains and all fifteen remaining output words. -/
theorem agile_public {obl : Bool} {w : Nat → Word}
    (sem : BookSem agileBook mem (SemSponge H)
      ⟨w entryWRegion, w entryWArg0, w entryWArg1, w entryWFuelIn, w entryWRet0, w entryWFuelOut,
        w entryWStatus, entryPreRoots.map w ++ (stateEntryArgs agileAbi obl).map w⟩)
    (entry : w entryWRegion = 19#64) (ok : w entryWStatus = 0#64)
    (sat : (stateEntryCircuit agileAbi obl).Sat w)
    (arena : ∀ p ∈ stateEntryArenaPorts agileAbi obl, (w p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map w = [(mem (w a)).1, (mem (w a)).2]) :
    (stateEntryArgs agileAbi obl).map w = (chain (comp H) (termBlocks mem)).words ∧
    ((B mem 1).d = 1#64 → PublicCredit H mem obl w (B mem 9).c.toNat 0 0 (B mem 9).c 0#64) ∧
    ((B mem 1).d = 2#64 → PublicCredit H mem obl w 0 (B mem 9).c.toNat (B mem 9).d.toNat (B mem 9).c (B mem 9).d) ∧
    ∃ i r st b u v g0 g1,
      (entrySettledRoots.map w = (chain (comp H) (heldBlocks i r st b u v)).words) ∧
      (stateEntryOuts agileAbi obl).map w = outs g0 g1 (B mem 8) (B mem 9).a (B mem 9).b (B mem 10) (B mem 11) ∧
      ((B mem 1).d = 1#64 → g0 = (B mem 9).c ∧ g1 = 0#64) ∧
      ((B mem 1).d = 2#64 → g0 = (B mem 9).c ∧ g1 = (B mem 9).d) := by
  obtain ⟨blocks, _, t⟩ := agile_took sem entry ok
  have transfer : ∀ db du dv g0 g1,
      Credit H (· ∈ blocks) mem (entryPreRoots.map w ++ (stateEntryArgs agileAbi obl).map w)
        (w entryWRet0) db du dv g0 g1 → PublicCredit H mem obl w db du dv g0 g1 := by
    rintro db du dv g0 g1 ⟨i, b, u, v, before, post, delta⟩
    have words := post.published.public_words sat arena ok
    exact ⟨i, b, u, v, congrArg Dg.words before.1, words.1.trans (congrArg Dg.words post.held.1), words.2,
      post.small.1, post.small.2.1, post.small.2.2, delta⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, selected, _⟩ := t.moved
  obtain ⟨i, r, st, b, u, v, g0, g1, settle⟩ := selected.post
  have pub := settle.published.public_words sat arena ok
  have gain : ∀ (x y : Word),
      Published mem (w entryWRet0) (recAt mem (mem (w entryWRet0)).1) x y
        (B mem 8) (B mem 9).a (B mem 9).b (B mem 10) (B mem 11) → g0 = x ∧ g1 = y :=
    fun x y h => ⟨(settle.published.2 1 g0 rfl).symm.trans (h.2 1 x rfl),
      (settle.published.2 2 g1 rfl).symm.trans (h.2 2 y rfl)⟩
  refine ⟨?_, fun k => transfer _ _ _ _ _ (t.credits.1 k), fun k => transfer _ _ _ _ _ (t.credits.2 k),
    i, r, st, b, u, v, g0, g1, ?_, pub.2, fun k => gain _ _ (fund_published sem entry ok k),
    fun k => gain _ _ (deposit_published sem entry ok k)⟩
  · rw [← t.terms.1]; rfl
  · exact pub.1.trans (congrArg Dg.words settle.held.1)

#assert_std_axioms agile_credits fund_published deposit_published refuses_overflow Credit.bind
#assert_std_axioms Published.public_words agile_public

end PanZk.Zkvm.SolanaSquared.Agile

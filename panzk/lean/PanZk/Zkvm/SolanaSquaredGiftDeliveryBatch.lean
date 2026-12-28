-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredGiftDeliveryNote
import PanZk.Zkvm.SolanaSquaredBook.BatchSpan

/-! Verify the remaining child of a gift closing, a raw step batch.
Use the counted tape to turn the public action word into a natural
number. Compare the counters under both ledger roots, independently
of the claimed-leg balance calculation. -/

namespace PanZk.Zkvm.SolanaSquared.GiftDelivery

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmLinks (Trace bookSem_mono)
open PanZk.Zkvm.TransparentMachine (Child)
open Book Fold
open DirectoryFrame (rowComp rowQueries compression_of_rows)
open GiftLeg (placeAt)

set_option autoImplicit false

/-- Values fixed by the receiver. The batch descriptor is also supplied
independently and compared word for word with the verifier's input. -/
structure Roots where
  pre : Dg
  post : Dg
  keys : Dg

def onlyGift (cs : List Dg) : Left := { claims := cs, acts := 1 }

def counters (H : Comp) (s : Cx) : Queries :=
  chainInputs H Dg.zero (accBlocks s) ++ chainInputs H Dg.zero (topBlocks H s)

def HasTop (H : Comp) (Q : Asked) (s : Cx) (root : Dg) : Prop :=
  ChainIn H Q Dg.zero (accBlocks s) ∧ ChainIn H Q Dg.zero (topBlocks H s) ∧
  chain H (topBlocks H s) = root

variable {H : Comp} {Q : Asked} {r : Roots} {s t : Cx} {i : Dg} {cs : List Dg} {slot : Word}

theorem same_counters (nb : ¬ Book.Broken H Q) {root : Dg}
    (a : HasTop H Q s root) (b : HasTop H Q t root) :
    s.fees = t.fees ∧ s.inbox = t.inbox ∧ s.slot = t.slot := by
  have top := chain_eq nb a.2.1 b.2.1 (a.2.2.trans b.2.2.symm)
  simp only [topBlocks, List.cons.injEq, Dg.mk.injEq, and_true] at top
  have acc := chain_eq nb a.1 b.1 top.1
  simp only [accBlocks, List.cons.injEq, Dg.mk.injEq, and_true] at acc
  exact ⟨acc.2.2.1, acc.2.2.2, top.2.2.2.1⟩

/-- Public outputs and actual counted batch agree, including the
untruncated action count and the two empty lists of crossings. -/
theorem open_counted (nb : ¬ Book.Broken H Q) (asked : ChainIn H Q Dg.zero cs)
    (child : Closing.CheckedBatch H Q i r.pre r.post
      (⟨chain H cs, Dg.zero, Dg.zero, 1#64⟩ : Ac).words) :
    BookStep H Q r.pre i r.post (onlyGift cs) := by
  obtain ⟨x, step, seen, words, small⟩ := child.opening
  have count : 0#64 + w64 x.acts = 1#64 := congrArg (fun ws => ws.getD 0 0#64) words
  have cg : chain H x.claims = chain H cs := congrArg (fun ws => dgAt ws 1) words
  have dp : chain H (inBlocks x.deposits) = Dg.zero := congrArg (fun ws => dgAt ws 5) words
  have ex : chain H (outBlocks x.exits) = Dg.zero := congrArg (fun ws => dgAt ws 9) words
  have cl := chain_eq nb seen.claims asked cg
  have de : x.deposits = [] := inBlocks_inj (chain_eq nb seen.deposits (m := []) trivial dp)
  have out : x.exits = [] := outBlocks_inj (chain_eq nb seen.exits (m := []) trivial ex)
  have act : x.acts = 1 := by rw [BitVec.zero_add] at count; rw [← w64_toNat small, count]; rfl
  have e : x = onlyGift cs := by cases x; simp_all only [onlyGift]
  rwa [e] at step

/-- Counters of the ledger under the two roots. No assumption about
which particular rows changed the counters is needed. -/
def Stable (H : Comp) (Q : Asked) (r : Roots) (slot : Word) : Prop :=
  ∀ a b, HasTop H Q a r.pre → HasTop H Q b r.post →
    a.fees = b.fees ∧ a.inbox = b.inbox ∧ a.slot = slot ∧ b.slot = slot

theorem stable_of_openings (nb : ¬ Book.Broken H Q)
    (p : HasTop H Q s r.pre) (q : HasTop H Q t r.post)
    (e : s.fees = t.fees ∧ s.inbox = t.inbox ∧ s.slot = slot ∧ t.slot = slot) :
    Stable H Q r slot := by
  intro a b x y
  obtain ⟨fa, ia, sa⟩ := same_counters nb x p
  obtain ⟨fb, ib, sb⟩ := same_counters nb q y
  exact ⟨fa.trans (e.1.trans fb), ia.trans (e.2.1.trans ib),
    sa.trans e.2.2.1, sb.symm.trans e.2.2.2⟩

theorem Stable.run (ok : Stable H Q r slot) (step : BookStep H Q r.pre i r.post (onlyGift cs)) :
    ∃ (k : Nat) (a b : Cx), Run H Q k a (onlyGift cs) r.post ∧ a.op = 0#64 ∧ b.op = 0#64 ∧
      a.inst = i ∧ HasTop H Q a r.pre ∧ HasTop H Q b r.post ∧
      a.fees = b.fees ∧ a.inbox = b.inbox ∧ a.slot = slot ∧ b.slot = slot := by
  obtain ⟨k, a, idle, inst, acc, top, pre, run⟩ := step
  obtain ⟨b, stop, acc', top', post', _⟩ := run.ends
  have x : HasTop H Q a r.pre := ⟨acc, top, pre⟩
  have y : HasTop H Q b r.post := ⟨acc', top', post'⟩
  exact ⟨k, a, b, run, idle, stop, inst, x, y, ok a b x y⟩

def childClaims (u : Route) (d h : Trace) (p : Companion) :=
  claims (rowComp 0x1f) u (arena d) (arena h) (entry d debitAbi) p

def joint (u : Route) (d h c leaf : Trace) (p : Companion) (s t : Cx) : Asked :=
  fun x y => asked u d h c p x y ∨ rowQueries leaf.spongeRel x y ∨
    (x,y) ∈ counters (rowComp 0x1f) s ++ counters (rowComp 0x1f) t

def rawChild (u : Route) (c leaf : Trace) (r : Roots) (s t : Cx) (slot : Word)
    (ds : List Word) (child : Child) : Bool :=
  let m := arena c
  let kid := kidAt m 0
  let cr := entry c closingAbi
  let e := entry leaf stepAbi
  decide ((kidKey m 0 = 4#64 ∨ kidKey m 0 = 5#64) ∧
    dgAt cr.carry 8 = r.keys ∧ kid.pre = r.pre ∧ kid.post = r.post ∧
    dgAt e.carry 0 = r.pre ∧ dgAt e.carry 4 = u.inst ∧ post (arena leaf) e = r.post ∧
    outputs (arena leaf) e 13 = kid.outs ∧
    chain (rowComp 0x1f) (topBlocks (rowComp 0x1f) s) = r.pre ∧
    chain (rowComp 0x1f) (topBlocks (rowComp 0x1f) t) = r.post ∧
    s.fees = t.fees ∧ s.inbox = t.inbox ∧ s.slot = slot ∧ t.slot = slot) &&
    pinned c (kidBase m 0) (dgS (kidStream m 0) 0) ds child

def checkBatch (u : Route) (k : Payment) (d h c leaf : Trace) (a b : Word) (n : Record) (p : Companion)
    (dd hd ld : List Word) (dc hc lc : Child) (key : NotesKey) (m : Heap) (r : Roots) (s t : Cx) : Bool :=
  checkNote u k d h c a b n p dd hd dc hc key m &&
    rawChild u c leaf r s t (placeAt (arena d)).slot ld lc

variable {u : Route} {k : Payment} {d h c leaf : Trace} {p : Companion} {a b : Word}
  {n : Record} {dd hd ld : List Word} {dc hc lc : Child} {key : NotesKey} {m : Heap}

theorem joint_queries :
    ChainIn (rowComp 0x1f) (joint u d h c leaf p s t) Dg.zero (childClaims u d h p) ∧
    Covers (joint u d h c leaf p s t) (counters (rowComp 0x1f) s) ∧
    Covers (joint u d h c leaf p s t) (counters (rowComp 0x1f) t) := by
  have q : Covers (joint u d h c leaf p s t)
      (recomputed (rowComp 0x1f) u (arena d) (arena h) (entry d debitAbi) p) :=
    fun _ _ m => .inl (.inr m)
  have both : Covers (joint u d h c leaf p s t)
      (counters (rowComp 0x1f) s ++ counters (rowComp 0x1f) t) :=
    fun _ _ m => .inr (.inr m)
  exact ⟨(recomputed_covers q).2.2.all, both.split⟩

theorem reject_fee_change (changed : s.fees ≠ t.fees) :
    checkBatch u k d h c leaf a b n p dd hd ld dc hc lc key m r s t ≠ true := by
  intro ok
  simp only [checkBatch, rawChild, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact changed ok.2.1.2.2.2.2.2.2.2.2.2.2.1

/-- The four state traces supply the receipt, the note append and
the step book's complete batch. The only alternative to their agreement
is a broken compression on the rows or recomputed blocks in this check. -/
theorem checkBatch_sound
    (dt : StateTrace (paymentBook u.pin k) d debitAbi 0)
    (ht : StateTrace helperBook h helperAbi 0)
    (ct : StateTrace Closing.closingBook c closingAbi Closing.entryId)
    (lt : StateTrace solanaSquaredStepBook leaf stepAbi 0)
    (ok : checkBatch u k d h c leaf a b n p dd hd ld dc hc lc key m r s t = true) :
    Joined (rowComp 0x1f) (asked u d h c p) (keccakPerm 12) u k
      (arena d) (arena h) (arena c) (entry d debitAbi) (entry h helperAbi) (entry c closingAbi)
      n p (rows d h c) ∧
    provenAt c a dc ∧ provenAt c b hc ∧ provenAt c (kidBase (arena c) 0) lc ∧
    Appended (rowComp 0x1f) (keccakPerm 12) u (arena d) m key n p ∧
    dgAt (entry c closingAbi).carry 8 = r.keys ∧
    dgAt (entry c closingAbi).carry 0 = r.pre ∧ post (arena c) (entry c closingAbi) = r.post ∧
    (Book.Broken (rowComp 0x1f) (joint u d h c leaf p s t) ∨
      BookStep (rowComp 0x1f) (joint u d h c leaf p s t) r.pre u.inst r.post
        (onlyGift (childClaims u d h p)) ∧
      Stable (rowComp 0x1f) (joint u d h c leaf p s t) r (placeAt (arena d)).slot) := by
  rw [checkBatch, Bool.and_eq_true] at ok
  obtain ⟨j, debitOK, helperOK, append⟩ := checkNote_sound dt ht ct ok.1
  have raw := ok.2
  simp only [rawChild, Bool.and_eq_true, decide_eq_true_eq] at raw
  obtain ⟨⟨_, keys, pre, last, lp, li, lpost, out, first, final, stable⟩, pin⟩ := raw
  have real : ∀ io, rows d h c io → PanZk.Zkvm.TransparentDuplex.realSponge 12 0x1f io := by
    intro io hit
    rcases hit with hit | hit | hit
    · exact dt.sponge io hit
    · exact ht.sponge io hit
    · exact ct.sponge io hit
  have kid := j.closing.kid
  have checked : Closing.Checked (BookSem Closing.closingBook (arena c) (rows d h c)) (arena c)
      (kidBase (arena c) 0) (dgS (kidStream (arena c) 0) 0) :=
    ⟨kid.even, kid.low, kid.call, rfl⟩
  have proof := pinned_proof (checked.mono (bookSem_mono _ _ real)) pin
  refine ⟨j, debitOK, helperOK, proof, append, keys, j.closing.starts.symm.trans pre,
    j.closing.post.trans last, ?_⟩
  by_cases nb : Book.Broken (rowComp 0x1f) (joint u d h c leaf p s t)
  · exact .inl nb
  have hs : IsComp (rowComp 0x1f) (joint u d h c leaf p s t) leaf.spongeRel := by
    intro x y z row
    obtain ⟨e, m⟩ := compression_of_rows lt.sponge x y z row
    exact ⟨e, .inr (.inl m)⟩
  obtain ⟨sem, reg, succ, _, _⟩ := lt.opened (fun _ x => x)
  have tape := Closing.checkedBatch_of_step_semantics hs sem reg succ
  change Closing.CheckedBatch _ _ _ _ (post (arena leaf) (entry leaf stepAbi))
    (outputs (arena leaf) (entry leaf stepAbi) 13) at tape
  rw [lp, li, lpost, out, Kid.outs, j.single, j.original, j.empty.1, j.empty.2] at tape
  obtain ⟨cl, p₁, p₂⟩ := joint_queries (u := u) (d := d) (h := h) (c := c)
    (leaf := leaf) (p := p) (s := s) (t := t)
  exact .inr ⟨open_counted nb cl tape, stable_of_openings nb
    ⟨p₁.split.1.chain, p₁.split.2.chain, first⟩ ⟨p₂.split.1.chain, p₂.split.2.chain, final⟩ stable⟩

#assert_std_axioms same_counters open_counted stable_of_openings Stable.run joint_queries
  reject_fee_change checkBatch_sound

end PanZk.Zkvm.SolanaSquared.GiftDelivery

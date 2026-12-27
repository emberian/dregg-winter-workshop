-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Zkvm.SolanaSquaredBook.BatchSpan
import PanZk.Zkvm.TransparentMachineIs
import Dsig.Tactics.StdAxioms

/-!
# What a fold of batches states

A proof of the step book states a run of the book: from a root to a root, leaving claims, entries taken in, exits and a number
of actions, which its outputs name by three digests and a word (`IsRun`). The fold (`SolanaSquaredFold.foldProg`) checks of its
children that each starts where the one before it ends, that the blocks it holds hash from zero to the child's three digests,
and it hashes the same blocks into three chains of its own (`Kids`).

`fold_is_run`: when each child's statement is that of a run, so is the fold's: the run of the book on the children's tapes one
after the other (`BatchSpan.span_is_one_run`), which leaves what they all leave, in order. So whatever is proved of a batch's
statement (`Sound.settles_with_claims`, `BatchSpan.span_settles_on_l1`) is proved of a fold's, with nothing about folds in it.

`folded_is_run`: the same of a tree of folds of any depth whose leaves are batches, by induction on the tree. A fold of folds
states what the span of all the batches under it states.

What a tree of runs of the emitted books states, folds and closings in any order, is in `SolanaSquaredClosingTree`.

All are of the hash: they hold unless two blocks that were hashed collide (`Broken`). What they take as given of a child is
that its statement is a run's, which is what the soundness of the child's proof gives; the fold's run gives `Kids`
(`fold_entry_run`), and of each child that it is a proof of the shape that one of the fold's keys names (`kid_proof`), a fold's
under the same keys.
-/

namespace PanZk.Zkvm.SolanaSquared.Fold

open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- The statement of a proof of the step book for `inst`: the book runs from `pre` to `post`, and `outs` are its outputs, the
number of actions and the digests of the claims, the entries and the exits it leaves. -/
def IsRun (H : Comp) (Q : Asked) (inst pre post : Dg) (outs : List Word) : Prop :=
  ∃ x : Left, BookStep H Q pre inst post x ∧ zeroAc.In H Q x ∧ (zeroAc.after H x).words = outs

/-- A child as the fold's run has it: the roots and outputs of its statement, and the blocks the run holds of its claims, of
the entries it took in and of its exits. -/
structure Kid where
  pre : Dg
  post : Dg
  acts : Word
  claims : Dg
  deposits : Dg
  exits : Dg
  cl : List Dg
  dp : List Dg
  ex : List Dg

/-- The outputs of the child's statement. -/
def Kid.outs (k : Kid) : List Word := k.acts :: (k.claims.words ++ (k.deposits.words ++ k.exits.words))

/-- The fold's chains and count with the child's blocks hashed in and its actions added. -/
def Kid.onto (H : Comp) (a : Ac) (k : Kid) : Ac :=
  ⟨chainFrom H a.claims k.cl, chainFrom H a.deposits k.dp, chainFrom H a.exits k.ex, a.acts + k.acts⟩

/-- What the fold's run checks of its children, in order, from the root `r` and the chains `a`: each starts where the one
before it ends; its blocks hash from zero to its digests; and the run hashed them from zero and into its own chains. -/
def Kids (H : Comp) (Q : Asked) : Dg → Ac → List Kid → Prop
  | _, _, [] => True
  | r, a, k :: ks => k.pre = r ∧
      (chain H k.cl = k.claims ∧ ChainIn H Q Dg.zero k.cl ∧ ChainIn H Q a.claims k.cl) ∧
      (chain H k.dp = k.deposits ∧ ChainIn H Q Dg.zero k.dp ∧ ChainIn H Q a.deposits k.dp) ∧
      (chain H k.ex = k.exits ∧ ChainIn H Q Dg.zero k.ex ∧ ChainIn H Q a.exits k.ex) ∧
      Kids H Q k.post (k.onto H a) ks

theorem kids_cons {r : Dg} {a : Ac} {k : Kid} {ks : List Kid} : Kids H Q r a (k :: ks) ↔ (k.pre = r ∧
    (chain H k.cl = k.claims ∧ ChainIn H Q Dg.zero k.cl ∧ ChainIn H Q a.claims k.cl) ∧
    (chain H k.dp = k.deposits ∧ ChainIn H Q Dg.zero k.dp ∧ ChainIn H Q a.deposits k.dp) ∧
    (chain H k.ex = k.exits ∧ ChainIn H Q Dg.zero k.ex ∧ ChainIn H Q a.exits k.ex) ∧
    Kids H Q k.post (k.onto H a) ks) := Iff.rfl

/-- The root the last child leaves. -/
def endRoot : Dg → List Kid → Dg
  | r, [] => r
  | _, k :: ks => endRoot k.post ks

/-- The chains and the count after every child. -/
def endAc (H : Comp) : Ac → List Kid → Ac
  | a, [] => a
  | a, k :: ks => endAc H (k.onto H a) ks

theorem Left.add_zero (x : Left) : x.add {} = x := by
  cases x
  simp [Left.add]

theorem after_add (x y : Left) : zeroAc.after H (x.add y) = (zeroAc.after H x).after H y := by
  simp only [Ac.after, Left.add, inBlocks, outBlocks, List.flatMap_append, chainFrom_append, w64, BitVec.ofNat_add,
    BitVec.add_assoc]

/-- The children of a fold whose statements are runs are batches of one span: each a run from where the one before it ends,
and the fold's chains and count are the span's. -/
theorem kids_linked (nb : ¬ Book.Broken H Q) {inst : Dg} : ∀ (ks : List Kid) (r : Dg) (x₀ : Left), zeroAc.In H Q x₀ →
    Kids H Q r (zeroAc.after H x₀) ks → (∀ k ∈ ks, IsRun H Q inst k.pre k.post k.outs) →
    ∃ ps : List Part, ps.length = ks.length ∧ Linked H Q inst r ps ∧ lastRoot r ps = endRoot r ks ∧
      endAc H (zeroAc.after H x₀) ks = zeroAc.after H (x₀.add (total ps)) ∧ zeroAc.In H Q (x₀.add (total ps))
  | [], r, x₀, hin, _, _ => by
    refine ⟨[], rfl, trivial, rfl, ?_, ?_⟩
    · show zeroAc.after H x₀ = zeroAc.after H (x₀.add {})
      rw [Left.add_zero]
    · show zeroAc.In H Q (x₀.add {})
      rw [Left.add_zero]
      exact hin
  | k :: ks, r, x₀, hin, hk, hrun => by
    obtain ⟨hpre, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩, rest⟩ := hk
    obtain ⟨x, step, xin, xo⟩ := hrun k List.mem_cons_self
    obtain ⟨o0, o1, o2, o3⟩ := outs_eq xo
    have ec : k.cl = x.claims := chain_eq nb c2 xin.claims (c1.trans o1.symm)
    have ed : k.dp = inBlocks x.deposits := chain_eq nb d2 xin.deposits (d1.trans o2.symm)
    have ee : k.ex = outBlocks x.exits := chain_eq nb e2 xin.exits (e1.trans o3.symm)
    have hon : k.onto H (zeroAc.after H x₀) = zeroAc.after H (x₀.add x) := by
      rw [after_add]
      simp only [Kid.onto, Ac.after, ec, ed, ee, o0]
    have hin' : zeroAc.In H Q (x₀.add x) := by
      refine ⟨ChainIn.append.2 ⟨hin.claims, ?_⟩, ?_, ?_⟩
      · rw [← ec]; exact c3
      · have split : inBlocks (x₀.deposits ++ x.deposits) = inBlocks x₀.deposits ++ inBlocks x.deposits := by
          unfold inBlocks; exact List.flatMap_append
        show ChainIn H Q Dg.zero (inBlocks (x₀.deposits ++ x.deposits))
        rw [split]
        refine ChainIn.append.2 ⟨hin.deposits, ?_⟩
        rw [← ed]; exact d3
      · have split : outBlocks (x₀.exits ++ x.exits) = outBlocks x₀.exits ++ outBlocks x.exits := by
          unfold outBlocks; exact List.flatMap_append
        show ChainIn H Q Dg.zero (outBlocks (x₀.exits ++ x.exits))
        rw [split]
        refine ChainIn.append.2 ⟨hin.exits, ?_⟩
        rw [← ee]; exact e3
    rw [hon] at rest
    obtain ⟨ps, hl, lk, lr, ea, ia⟩ := kids_linked nb ks k.post (x₀.add x) hin' rest
      (fun k' m => hrun k' (List.mem_cons_of_mem _ m))
    refine ⟨⟨k.post, x⟩ :: ps, by rw [List.length_cons, List.length_cons, hl], ⟨hpre ▸ step, lk⟩, lr, ?_, ?_⟩
    · show endAc H (k.onto H (zeroAc.after H x₀)) ks = zeroAc.after H (x₀.add (x.add (total ps)))
      rw [hon, ea, Left.add_assoc]
    · show zeroAc.In H Q (x₀.add (x.add (total ps)))
      rw [← Left.add_assoc]
      exact ia

/-- **A fold of runs is a run.** When the fold's checks hold of its children (`Kids`, which its run establishes) and each
child's statement is that of a run of the book, the fold's statement is that of a run of the book too: from the root before
the first child to the root after the last, leaving what the children leave, in order. -/
theorem fold_is_run (nb : ¬ Book.Broken H Q) {inst pre : Dg} {ks : List Kid} (ne : ks ≠ []) (hk : Kids H Q pre zeroAc ks)
    (hrun : ∀ k ∈ ks, IsRun H Q inst k.pre k.post k.outs) :
    IsRun H Q inst pre (endRoot pre ks) (endAc H zeroAc ks).words := by
  have z : zeroAc.after H ({} : Left) = zeroAc := by
    simp [Ac.after, zeroAc, chainFrom, inBlocks, outBlocks, w64]
  have hk' : Kids H Q pre (zeroAc.after H ({} : Left)) ks := by rw [z]; exact hk
  obtain ⟨ps, hl, lk, lr, ea, ia⟩ := kids_linked nb ks pre {} ⟨trivial, trivial, trivial⟩ hk' hrun
  rw [z, Left.zero_add] at ea
  rw [Left.zero_add] at ia
  have nep : ps ≠ [] := fun e => ne (List.eq_nil_of_length_eq_zero (by rw [← hl, e]; rfl))
  exact ⟨total ps, lr ▸ span_is_one_run nb lk nep, ia, by rw [ea]⟩

/-- What a root proof is of: a batch, or a fold of such, to any depth. The indices are the statement: the roots before and
after, and the outputs. -/
inductive Folded (H : Comp) (Q : Asked) (inst : Dg) : Dg → Dg → List Word → Prop
  | leaf {pre post : Dg} {outs : List Word} : IsRun H Q inst pre post outs → Folded H Q inst pre post outs
  | fold {pre : Dg} (ks : List Kid) : ks ≠ [] → Kids H Q pre zeroAc ks → (∀ k ∈ ks, Folded H Q inst k.pre k.post k.outs) →
      Folded H Q inst pre (endRoot pre ks) (endAc H zeroAc ks).words

/-- **A tree of folds over batches states what the span of the batches states**, at any depth: its statement is that of one
run of the book, from the first batch's root to the last's, leaving what all of them leave. -/
theorem folded_is_run (nb : ¬ Book.Broken H Q) {inst pre post : Dg} {outs : List Word} (h : Folded H Q inst pre post outs) :
    IsRun H Q inst pre post outs := by
  induction h with
  | leaf h => exact h
  | fold ks ne hk _ ih => exact fold_is_run nb ne hk ih

/-! ## The fold's own regions

What the regions the fold adds to the children's verifiers establish, over any heap, by the rules of the step book's fragments. -/

section Regions

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState

variable {sponge : SpongeRel}

/-- The `n` hash records from the cell `p`, one every two cells. -/
def blocksAt (mem : Heap) : Word → Nat → List Dg
  | _, 0 => []
  | p, n + 1 => recAt mem p :: blocksAt mem (p + 2#64) n

/-- What a run of `chainProg` returns: a cell of pointers to the two carried digests with each of the `arg1` blocks from `arg0`
hashed in, and every block of both chains was asked of the sponge. -/
def Chained (H : Comp) (Q : Asked) : RegionContract := fun mem a0 a1 cs ret =>
  recAt mem (mem ret).1 = chainFrom H (dgAt cs 0) (blocksAt mem a0 a1.toNat) ∧
    recAt mem (mem ret).2 = chainFrom H (dgAt cs 4) (blocksAt mem a0 a1.toNat) ∧
    ChainIn H Q (dgAt cs 0) (blocksAt mem a0 a1.toNat) ∧ ChainIn H Q (dgAt cs 4) (blocksAt mem a0 a1.toNat)

/-- The contracts of a book that holds the chain's region at `chain`: that region's, and nothing of any other. -/
def foldContracts (H : Comp) (Q : Asked) (book : SemBook) (chain : Nat) : BookContracts book :=
  fun r => if r = chain then Chained H Q else fun _ _ _ _ _ => True

/-- The chain's region meets its contract, in whatever book it is. -/
theorem chain_region (hs : IsComp H Q sponge) (book : SemBook) {chain : Nat} (lt : chain < 2 ^ 64) :
    RegionSatisfiesContract book sponge (foldContracts H Q book chain)
      (SemM.regionC chain "ssq_fold_chain" 1 8 (chainProg chain)) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hg : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc hcs
  have self : foldContracts H Q book chain chain = Chained H Q := by unfold foldContracts; simp
  rw [self]
  show SemBWP mem sponge _ V _ true _ es₁ (chainProg chain) (fun r _ _ => Chained H Q mem a0 a1 cs (V r.id))
  unfold chainProg
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  bstep one h5
  bstep kk h6
  bstep more h7
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bfrag readD_bwp (by wlt) with b h8
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro a' _ _ _ ⟨_, ha', h9⟩
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro g' _ _ _ ⟨_, hg', h10⟩
  have ⟨_, _, _, _⟩ := ha'
  have ⟨_, _, _, _⟩ := hg'
  bstep p' h11
  bstep n' h12
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro next _ _ _ ⟨_, _, h13, _⟩
  bstep last h14
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  bfrag allocD_bwp (by dlt) with x h15
  bfrag allocD_bwp (by dlt) with y h16
  refine (bwp_consAllocW (by wlt) (by wlt)).weaken ?_
  intro e _ _ _ ⟨_, _, h17, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h18⟩
  have h1' : V p.id = a0 := h1.2.trans e0
  have h2' : V n.id = a1 := h2.trans e1
  rw [h2'] at h7 h12
  rw [h7, maskOf_getLsbD_zero] at h18
  rw [h18]
  by_cases z : a1 = 0#64
  · have on : (V last.id).getLsbD 0 = true := by rw [h14, h7, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
    have c := h17 t
    simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    have e₁ : recAt mem (mem (V e.id)).1 = DW.v V (dwAt 2) := by rw [c]; exact h15 t
    have e₂ : recAt mem (mem (V e.id)).2 = DW.v V (dwAt 6) := by rw [c]; exact h16 t
    exact ⟨by rw [e₁, ha]; rfl, by rw [e₂, hg]; rfl, trivial, trivial⟩
  · have on : (V more.id).getLsbD 0 = true := by rw [h7, maskOf_getLsbD_zero]; simp [z]
    have t : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
    simp only [ne_eq, z, not_false_eq_true, decide_true, ite_true]
    have c := h13 t rfl
    dsimp only at c
    rw [h6, show (BitVec.ofNat 64 chain).toNat = chain from by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt lt, self] at c
    obtain ⟨j, hj, hj'⟩ := step_down z
    obtain ⟨qa, Qa⟩ := h9 t
    obtain ⟨qg, Qg⟩ := h10 t
    have hb : b.v V = recAt mem a0 := by rw [h8 t, h1']
    have hp' : V p'.id = a0 + 2#64 := by rw [h11, h1']
    have hn' : (V n'.id).toNat = j := by rw [h12, h5]; exact hj'
    rw [hb, ha] at qa Qa
    rw [hb, hg] at qg Qg
    change recAt mem (mem (V next.id)).1 = chainFrom H (a'.v V) (blocksAt mem (V p'.id) (V n'.id).toNat) ∧
      recAt mem (mem (V next.id)).2 = chainFrom H (g'.v V) (blocksAt mem (V p'.id) (V n'.id).toNat) ∧
      ChainIn H Q (a'.v V) (blocksAt mem (V p'.id) (V n'.id).toNat) ∧
      ChainIn H Q (g'.v V) (blocksAt mem (V p'.id) (V n'.id).toNat) at c
    rw [hp', hn', qa, qg] at c
    obtain ⟨c1, c2, c3, c4⟩ := c
    show recAt mem (mem (V next.id)).1 = chainFrom H (dgAt cs 0) (blocksAt mem a0 a1.toNat) ∧
      recAt mem (mem (V next.id)).2 = chainFrom H (dgAt cs 4) (blocksAt mem a0 a1.toNat) ∧
      ChainIn H Q (dgAt cs 0) (blocksAt mem a0 a1.toNat) ∧ ChainIn H Q (dgAt cs 4) (blocksAt mem a0 a1.toNat)
    rw [hj]
    exact ⟨c1, c2, ⟨Qa, c3⟩, ⟨Qg, c4⟩⟩

/-! ### The entry

The fragments of `foldProg`, each over any heap and any contract of the calls (`CallOk`); then the children by induction on their
list; then the entry itself. -/

open PanZk.Zkvm.TransparentRun (heapStream)

/-- A wire's index bound, the wire a field of a record written out. -/
macro "olt" : tactic => `(tactic| first | omega | (dsimp only; omega))

variable {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask}

/-- Four words of a stream as a digest. -/
def dgS (S : Nat → Word) (j : Nat) : Dg := ⟨S j, S (j + 1), S (j + 2), S (j + 3)⟩

theorem wordM_bwp {n : Nat} {es : ESt} {p : W .u64} (hp : p.id < n) (off : Nat) :
    SemBWP mem sponge CallOk V g true n es (wordM p off) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      V o.id = heapStream mem (V p.id) off) := by
  unfold wordM
  bstep q h1
  bstep c h2
  refine .pure fun _ _ _ => ?_
  by_cases e : off % 2 = 0
  · simp only [heapStream, e, ↓reduceIte]
    exact ⟨by omega, by omega, by rw [h2.1]; show (mem (V q.id)).1 = _; rw [h1]⟩
  · simp only [heapStream, e, ↓reduceIte]
    exact ⟨by omega, by omega, by rw [h2.2]; show (mem (V q.id)).2 = _; rw [h1]⟩

theorem fourM_bwp {n : Nat} {es : ESt} {p : W .u64} (hp : p.id < n) (base i : Nat) :
    SemBWP mem sponge CallOk V g true n es (fourM (fun i => wordM p (base + i)) i) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      o.v V = dgS (heapStream mem (V p.id)) (base + i)) := by
  unfold fourM
  bfrag wordM_bwp (by omega) _ with a h1
  bfrag wordM_bwp (by omega) _ with b h2
  bfrag wordM_bwp (by omega) _ with c h3
  bfrag wordM_bwp (by omega) _ with d h4
  exact .pure fun _ _ _ => ⟨by omega, ⟨by olt, by olt, by olt, by olt⟩, by
    simp only [DW.v, dgS, h1, h2, h3, h4, Nat.add_assoc]⟩

/-- What `childM` establishes: the base is even and below `2^32`, the verifier was called on it and returned the cell its
descriptor has of the out record, and the result is that record's cell. -/
theorem childM_bwp {n : Nat} {es : ESt} {base : W .u64} (hb : base.id < n) :
    SemBWP mem sponge CallOk V g true n es (childM base) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (V base.id).getLsbD 0 = false ∧ (V base.id).toNat < 2 ^ 32 ∧
      (∃ f f', CallOk ⟨0#64, 0#64, V base.id, f, (mem (V base.id + 4#64)).2, f', 0#64, []⟩) ∧
      V o.id = V base.id + (mem (V base.id + 4#64)).2) := by
  unfold childM
  bstep zero h1
  bstep odd h2
  bstep even h3
  bstep u1 h4
  bstep top h5
  bstep u2 h6
  bstep h h7
  bstep hd h8
  refine (bwp_callW (by omega) (by omega) (by omega) (by simp)).step ?_
  intro out _ _ _ ⟨_, _, h9, _⟩
  have h9 := h9 rfl
  bstep u3 h10
  refine (SemBWP.of_semWP (wp_addW (by omega) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h11⟩
  have hr : V out.id = (mem (V base.id + 4#64)).2 := by
    rw [h10, h8.2]; show (mem (V h.id)).2 = _; rw [h7]
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [h3, h2, maskOf_not_eq, maskOf_getLsbD_zero] at h4
    simpa using h4
  · rw [h5] at h6; exact h6
  · rw [h1, hr] at h9; exact ⟨_, _, h9⟩
  · rw [h11, hr]

/-- What `keyM` establishes: the key's number is one of the list and neither the orders' nor the rights', the record's name is that key, a child of the first two keys has the
keys that this proof has, and the result is the record's cell, two on for such a child. -/
theorem keyM_bwp {n : Nat} {es : ESt} {p j first cnt : W .u64} {keys : DW} (hp : p.id < n) (hj : j.id < n) (hf : first.id < n)
    (hn : cnt.id < n) (hk : keys.Lt n) :
    SemBWP mem sponge CallOk V g true n es (keyM p j first cnt keys) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (V j.id).toNat < (V cnt.id).toNat ∧
      (V j.id).toNat < 6 ∧
      dgS (heapStream mem (V p.id)) 0 = recAt mem (V first.id + (V j.id + V j.id)) ∧
      (V j.id ≠ BitVec.ofNat 64 ordersKey ∧ V j.id ≠ BitVec.ofNat 64 rightsKey) ∧
      ((V j.id).toNat < ordersKey → dgS (heapStream mem (V p.id)) (nameWords + keysAt) = keys.v V) ∧
      V o.id = V p.id + (if (V j.id).toNat < ordersKey then 2#64 else 0#64)) := by
  unfold keyM
  bstep u1 h1
  bstep past hpast
  bstep room hroom
  bstep t h2
  bstep c h3
  bfrag readD_bwp (by wlt) with want h4
  bfrag fourM_bwp (by omega) _ _ with name h5
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h6⟩
  have h6 := h6 rfl
  bstep two h10
  bstep half e8
  bstep one e10
  bstep o e5
  bstep bt e6
  bstep u2 e7
  bstep f h7
  refine SemBWP.step (fourM_bwp (by omega) nameWords keysAt) ?_
  intro own _ _ _ ⟨_, ⟨o1, o2, o3, o4⟩, h8⟩
  obtain ⟨k1, k2, k3, k4⟩ := hk
  bstep a e1
  bstep b e2
  bstep c' e3
  bstep d e4
  refine SemBWP.step (sameD_bwp ⟨by olt, by olt, by olt, by olt⟩ ⟨by omega, by omega, by omega, by omega⟩) ?_
  intro _ _ _ _ ⟨_, h9⟩
  have h9 := h9 rfl
  bstep zero h11
  bstep s h12
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h13⟩
  have hbit : (V f.id).getLsbD 0 = decide ((V j.id).toNat < ordersKey) := by rw [h7, maskOf_getLsbD_zero, h10]; rfl
  have batch : V j.id ≠ BitVec.ofNat 64 ordersKey ∧ V j.id ≠ BitVec.ofNat 64 rightsKey := by
    rw [e6, e5, maskOf_not_eq, maskOf_getLsbD_zero, e8, e10] at e7
    have e7 : ¬ (V j.id >>> (1 : UInt8).toNat = 1#64) := by simpa using e7
    exact ⟨fun e => e7 (by rw [e]; decide), fun e => e7 (by rw [e]; decide)⟩
  have hspan : (V j.id).toNat < 6 := by rw [hpast] at hroom; exact hroom
  refine ⟨by omega, by omega, h1, hspan, ?_, batch, fun hz => ?_, ?_⟩
  · rw [← Nat.zero_add 0, ← h5, h6, h4, h3, h2]
  · rw [← h8, ← h9]
    simp only [DW.v, e1, e2, e3, e4, hbit, hz, decide_true, ite_true]
  · rw [h13, h12, hbit, h10, h11]
    simp only [decide_eq_true_eq]
    rfl

/-- What `itemsM` establishes: the chain's region was called on the cell's list with the digest of nothing and `cur` carried,
the first digest it returns is `d` and the second is the result. -/
theorem itemsM_bwp {n : Nat} {es : ESt} {z d cur : DW} (hz : z.Lt n) (hd : d.Lt n) (hc : cur.Lt n) (chain cell : Nat) :
    SemBWP mem sponge CallOk V g true n es (itemsM chain cell z d cur) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      ∃ f ret f' cs, CallOk ⟨BitVec.ofNat 64 chain, (mem (BitVec.ofNat 64 cell)).1, (mem (BitVec.ofNat 64 cell)).2, f, ret, f', 0#64, cs⟩ ∧
        dgAt cs 0 = z.v V ∧ dgAt cs 4 = cur.v V ∧ recAt mem (mem ret).1 = d.v V ∧ o.v V = recAt mem (mem ret).2) := by
  obtain ⟨_, _, _, _⟩ := hz
  obtain ⟨_, _, _, _⟩ := hd
  obtain ⟨_, _, _, _⟩ := hc
  unfold itemsM
  bstep c h1
  bstep l h2
  bstep kk h3
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).step ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro r _ _ _ ⟨_, _, h4, _⟩
  have h4 := h4 rfl
  rw [h3, h2.1, h2.2] at h4
  change CallOk ⟨_, (mem (V c.id)).1, (mem (V c.id)).2, _, _, _, _, _⟩ at h4
  rw [h1] at h4
  have call : ∃ f ret f' cs, CallOk ⟨BitVec.ofNat 64 chain, (mem (BitVec.ofNat 64 cell)).1, (mem (BitVec.ofNat 64 cell)).2,
      f, ret, f', 0#64, cs⟩ ∧ dgAt cs 0 = z.v V ∧ dgAt cs 4 = cur.v V ∧ ret = V r.id := ⟨_, _, _, _, h4, rfl, rfl, rfl⟩
  obtain ⟨f, ret, f', cs, hcall, z0, z4, hret⟩ := call
  subst hret
  bstep e h5
  bfrag readD_bwp (by wlt) with x h6
  bfrag readD_bwp (by wlt) with y h7
  refine SemBWP.step (sameD_bwp (by dlt) ⟨by omega, by omega, by omega, by omega⟩) ?_
  intro _ _ _ _ ⟨_, h8⟩
  have h8 := h8 rfl
  refine .pure fun _ _ _ => ⟨by omega, by dlt, f, V r.id, f', cs, hcall, z0, z4, ?_, ?_⟩
  · rw [← h8, h6, h5.1]; rfl
  · rw [h7, h5.2]; rfl

/-- The wires of a child's statement hold the words of the streams `S` and `T`, the outputs those of `T`. -/
structure StatedAt (V : Nat → Word) (S T : Nat → Word) (st : Stated) : Prop where
  pre : st.pre.v V = dgS S (nameWords + preAt)
  post : st.post.v V = dgS S (nameWords + settledAt)
  inst : st.inst.v V = dgS S (nameWords + instAt)
  acts : V st.acts.id = T (nameWords + outsAt)
  claims : st.claims.v V = dgS T (nameWords + (outsAt + 1))
  deposits : st.deposits.v V = dgS T (nameWords + (outsAt + 5))
  exits : st.exits.v V = dgS T (nameWords + (outsAt + 9))

theorem statementM_bwp {n : Nat} {es : ESt} {p q : W .u64} (hp : p.id < n) (hq : q.id < n) :
    SemBWP mem sponge CallOk V g true n es (statementM p q) (fun o n' _ => n ≤ n' ∧
      (o.pre.Lt n' ∧ o.post.Lt n' ∧ o.inst.Lt n' ∧ o.acts.id < n' ∧ o.claims.Lt n' ∧ o.deposits.Lt n' ∧ o.exits.Lt n') ∧
      StatedAt V (heapStream mem (V p.id)) (heapStream mem (V q.id)) o) := by
  unfold statementM
  bfrag fourM_bwp (by omega) _ _ with pre h1
  bfrag fourM_bwp (by omega) _ _ with post h2
  bfrag fourM_bwp (by omega) _ _ with ins h3
  bfrag wordM_bwp (by omega) _ with acts h4
  bfrag fourM_bwp (by omega) _ _ with cl h5
  bfrag fourM_bwp (by omega) _ _ with dp h6
  bfrag fourM_bwp (by omega) _ _ with ex h7
  exact .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt, by dlt, by olt, by dlt, by dlt, by dlt⟩, ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- What the fold has of the children so far, as values. -/
def Sofar.ac (V : Nat → Word) (s : Sofar) : Ac := ⟨s.claims.v V, s.deposits.v V, s.exits.v V, V s.acts.id⟩

structure Sofar.Lt (s : Sofar) (n : Nat) : Prop where
  root : s.root.Lt n
  acts : s.acts.id < n
  claims : s.claims.Lt n
  deposits : s.deposits.Lt n
  exits : s.exits.Lt n

/-- Where child `i`'s part of a fold's heap starts, and the number of its key. -/
def kidBase (mem : Heap) (i : Nat) : Word := (mem (BitVec.ofNat 64 (kidCells * i))).1
def kidKey (mem : Heap) (i : Nat) : Word := (mem (BitVec.ofNat 64 (kidCells * i))).2

/-- The cell of its out record, from its base. -/
def kidOut (mem : Heap) (i : Nat) : Word := (mem (kidBase mem i + 4#64)).2

/-- The words of its out record; and the same from where the outputs are at a batch's place. -/
def kidStream (mem : Heap) (i : Nat) : Nat → Word := heapStream mem (kidBase mem i + kidOut mem i)
def kidTail (mem : Heap) (i : Nat) : Nat → Word :=
  heapStream mem (kidBase mem i + kidOut mem i + if (kidKey mem i).toNat < ordersKey then 2#64 else 0#64)

/-- The outputs of a fold's statement, and of a closing's, come after four words more than a batch's: those of its keys. -/
theorem kidTail_eq (mem : Heap) (i w : Nat) :
    kidTail mem i w = kidStream mem i (w + if (kidKey mem i).toNat < ordersKey then 4 else 0) := by
  unfold kidTail kidStream
  split
  · unfold heapStream
    rw [show (w + 4) / 2 = 2 + w / 2 by omega, show (w + 4) % 2 = w % 2 by omega, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [BitVec.add_zero, Nat.add_zero]

/-- The blocks a fold's heap holds of child `i`: `j` is `1` for its claims, `2` for its entries, `3` for its exits. -/
def kidBlocks (mem : Heap) (i j : Nat) : List Dg :=
  blocksAt mem (mem (BitVec.ofNat 64 (kidCells * i + j))).1 (mem (BitVec.ofNat 64 (kidCells * i + j))).2.toNat

/-- Child `i` as a fold's heap has it. -/
def kidAt (mem : Heap) (i : Nat) : Kid :=
  ⟨dgS (kidStream mem i) (nameWords + preAt), dgS (kidStream mem i) (nameWords + settledAt), kidTail mem i (nameWords + outsAt),
    dgS (kidTail mem i) (nameWords + (outsAt + 1)), dgS (kidTail mem i) (nameWords + (outsAt + 5)),
    dgS (kidTail mem i) (nameWords + (outsAt + 9)), kidBlocks mem i 1, kidBlocks mem i 2, kidBlocks mem i 3⟩

/-- What the fold's run did with child `i` besides `Kids`: it called the verifier on the child's part of the heap, from an even
base below `2^32`, and the call returned; the name in its out record is that of the key whose number the heap has, of the
`cnt` keys whose blocks start at `first`, and is neither the orders' nor the rights'; if that is one of the first two, the keys in its statement are `keys`; the statement is of the
instance; and its actions are fewer than `actsBound`. -/
structure KidChecked (CallOk : SRec → Prop) (mem : Heap) (inst keys : Dg) (first cnt : Word) (i : Nat) : Prop where
  even : (kidBase mem i).getLsbD 0 = false
  low : (kidBase mem i).toNat < 2 ^ 32
  call : ∃ f f', CallOk ⟨0#64, 0#64, kidBase mem i, f, kidOut mem i, f', 0#64, []⟩
  number : (kidKey mem i).toNat < cnt.toNat
  span : (kidKey mem i).toNat < 6
  name : dgS (kidStream mem i) 0 = recAt mem (first + (kidKey mem i + kidKey mem i))
  batch : kidKey mem i ≠ BitVec.ofNat 64 ordersKey ∧ kidKey mem i ≠ BitVec.ofNat 64 rightsKey
  same : (kidKey mem i).toNat < ordersKey → dgS (kidStream mem i) (nameWords + keysAt) = keys
  inst : dgS (kidStream mem i) (nameWords + instAt) = inst
  acts : (kidTail mem i (nameWords + outsAt)).toNat < actsBound

/-- A list the chain's region ran over: its blocks hash from zero to `d` and from `cur` to `o`, and were asked. -/
theorem items_of_chained {mem : Heap} {d cur o : Dg} {a0 a1 ret : Word} {cs : List Word} (hc : Chained H Q mem a0 a1 cs ret)
    (c0 : dgAt cs 0 = Dg.zero) (c4 : dgAt cs 4 = cur) (r1 : recAt mem (mem ret).1 = d) (r2 : o = recAt mem (mem ret).2) :
    (chain H (blocksAt mem a0 a1.toNat) = d ∧ ChainIn H Q Dg.zero (blocksAt mem a0 a1.toNat) ∧
      ChainIn H Q cur (blocksAt mem a0 a1.toNat)) ∧ o = chainFrom H cur (blocksAt mem a0 a1.toNat) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  rw [c0] at h1 h3
  rw [c4] at h2 h4
  exact ⟨⟨r1 ▸ h1.symm, h3, h4⟩, r2.trans h2⟩

section Kids

variable {ch : Nat} {k : Common}

/-- The wires of `Common`, in range, the two constants what they are. -/
structure Common.Ok (V : Nat → Word) (k : Common) (n : Nat) : Prop where
  inst : k.inst.Lt n
  z : k.z.Lt n
  bound : k.bound.id < n
  keys : k.keys.Lt n
  first : k.first.id < n
  count : k.count.id < n
  zero : k.z.v V = Dg.zero
  acts : V k.bound.id = BitVec.ofNat 64 actsBound

theorem Common.Ok.mono {n m : Nat} (h : k.Ok V n) (le : n ≤ m) : k.Ok V m :=
  have ⟨a, b, c, d, e, f, x, y⟩ := h
  ⟨by dlt, by dlt, by omega, by dlt, by omega, by omega, x, y⟩

/-- One child: what `kidM` establishes of it and of the fold's state after it. -/
theorem kidM_bwp {n : Nat} {es : ESt} {s : Sofar}
    (hch : ∀ c, CallOk c → c.region = BitVec.ofNat 64 ch → c.status = 0#64 → Chained H Q mem c.arg0 c.arg1 c.carry c.ret)
    (hk : k.Ok V n) (hl : s.Lt n) (i : Nat) :
    SemBWP mem sponge CallOk V g true n es (kidM ch k i s) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      KidChecked CallOk mem (k.inst.v V) (k.keys.v V) (V k.first.id) (V k.count.id) i ∧ (kidAt mem i).pre = s.root.v V ∧
      (chain H (kidAt mem i).cl = (kidAt mem i).claims ∧ ChainIn H Q Dg.zero (kidAt mem i).cl ∧
        ChainIn H Q (s.ac V).claims (kidAt mem i).cl) ∧
      (chain H (kidAt mem i).dp = (kidAt mem i).deposits ∧ ChainIn H Q Dg.zero (kidAt mem i).dp ∧
        ChainIn H Q (s.ac V).deposits (kidAt mem i).dp) ∧
      (chain H (kidAt mem i).ex = (kidAt mem i).exits ∧ ChainIn H Q Dg.zero (kidAt mem i).ex ∧
        ChainIn H Q (s.ac V).exits (kidAt mem i).ex) ∧
      o.root.v V = (kidAt mem i).post ∧ o.ac V = (kidAt mem i).onto H (s.ac V)) := by
  obtain ⟨sr, sa, sc, sd, se⟩ := hl
  obtain ⟨hi, hz, hb, hky, hf, hn, zv, bv⟩ := hk
  unfold kidM
  bstep c h1
  bstep bd h2
  refine SemBWP.step (childM_bwp (by omega)) ?_
  intro p _ _ _ ⟨_, _, ev, lt, call, hp⟩
  refine SemBWP.step (keyM_bwp (by omega) (by omega) (by omega) (by omega) (by dlt)) ?_
  intro q _ _ _ ⟨_, _, num, spn, nam, bat, own, hq⟩
  refine SemBWP.step (statementM_bwp (by omega) (by omega)) ?_
  intro st _ _ _ ⟨_, ⟨l1, l2, l3, l4, l5, l6, l7⟩, sat⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e1⟩
  have e1 := e1 rfl
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  have e2 := e2 rfl
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, e3⟩
  have e3 := e3 rfl
  bstep acts h3
  refine SemBWP.step (itemsM_bwp (by dlt) (by dlt) (by dlt) ch _) ?_
  intro cl _ _ _ ⟨_, lc, f1, r1, g1, cs1, call1, z1, c1, d1, o1⟩
  refine SemBWP.step (itemsM_bwp (by dlt) (by dlt) (by dlt) ch _) ?_
  intro dp _ _ _ ⟨_, ld, f2, r2, g2, cs2, call2, z2, c2, d2, o2⟩
  refine SemBWP.step (itemsM_bwp (by dlt) (by dlt) (by dlt) ch _) ?_
  intro ex _ _ _ ⟨_, le, f3, r3, g3, cs3, call3, z3, c3, d3, o3⟩
  refine .pure fun _ _ _ => ?_
  -- The child's part of the heap, in the heap's own words.
  have hbase : V bd.1.id = kidBase mem i := by
    rw [h2.1]; show (mem (V c.id)).1 = _; rw [h1]; rfl
  have hkey : V bd.2.id = kidKey mem i := by
    rw [h2.2]; show (mem (V c.id)).2 = _; rw [h1]; rfl
  have hP : V p.id = kidBase mem i + kidOut mem i := by rw [hp, hbase]; rfl
  have hS : heapStream mem (V p.id) = kidStream mem i := by rw [hP]; rfl
  have hT : heapStream mem (V q.id) = kidTail mem i := by rw [hq, hP, hkey]; rfl
  rw [hS, hT] at sat
  rw [hbase] at ev lt call
  rw [hkey] at num spn
  rw [hS, hkey] at nam own
  rw [hkey] at bat
  obtain ⟨⟨k1, k2, k3⟩, q1⟩ := items_of_chained (hch _ call1 rfl rfl) (z1.trans zv) c1 d1 o1
  obtain ⟨⟨k4, k5, k6⟩, q2⟩ := items_of_chained (hch _ call2 rfl rfl) (z2.trans zv) c2 d2 o2
  obtain ⟨⟨k7, k8, k9⟩, q3⟩ := items_of_chained (hch _ call3 rfl rfl) (z3.trans zv) c3 d3 o3
  rw [bv] at e3
  have hb' : (BitVec.ofNat 64 actsBound).toNat = actsBound := by first | decide | rfl
  rw [hb', sat.acts] at e3
  refine ⟨by omega, ⟨by dlt, by olt, by dlt, by dlt, by dlt⟩, ⟨ev, lt, call, num, spn, nam, bat, own, ?_, e3⟩, ?_, ?_, ?_, ?_, sat.post, ?_⟩
  · rw [← sat.inst]; exact e2
  · show dgS (kidStream mem i) (nameWords + preAt) = _
    rw [← sat.pre]; exact e1
  · exact ⟨k1.trans sat.claims, k2, k3⟩
  · exact ⟨k4.trans sat.deposits, k5, k6⟩
  · exact ⟨k7.trans sat.exits, k8, k9⟩
  · show (⟨cl.v V, dp.v V, ex.v V, V acts.id⟩ : Ac) = ⟨_, _, _, _⟩
    rw [q1, q2, q3, h3, sat.acts]
    rfl

/-- The children in order: every one is checked, the fold's checks (`Kids`) hold of them from the state before, and the state
after is the root the last one leaves with the chains and the count after all of them. -/
theorem kidsM_bwp
    (hch : ∀ c, CallOk c → c.region = BitVec.ofNat 64 ch → c.status = 0#64 → Chained H Q mem c.arg0 c.arg1 c.carry c.ret)
    (l : List Nat) : ∀ (n : Nat) (es : ESt) (s : Sofar), k.Ok V n → s.Lt n →
    SemBWP mem sponge CallOk V g true n es (kidsM ch k l s) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (∀ i ∈ l, KidChecked CallOk mem (k.inst.v V) (k.keys.v V) (V k.first.id) (V k.count.id) i) ∧
      Kids H Q (s.root.v V) (s.ac V) (l.map (kidAt mem)) ∧
      o.root.v V = endRoot (s.root.v V) (l.map (kidAt mem)) ∧
      o.ac V = endAc H (s.ac V) (l.map (kidAt mem))) := by
  induction l with
  | nil =>
    intro n es s _ hl
    unfold kidsM
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, hl, fun _ h => absurd h List.not_mem_nil, True.intro, rfl, rfl⟩
  | cons i rest ih =>
    intro n es s hk hl
    unfold kidsM
    refine SemBWP.step (kidM_bwp hch hk hl i) ?_
    intro s' _ _ _ ⟨le1, ls', chk, hpre, kc, kd, ke, hroot, hac⟩
    refine (ih _ _ s' (hk.mono (by omega)) (by first | exact ls' | exact ⟨by dlt, by omega, by dlt, by dlt, by dlt⟩)).weaken ?_
    intro o _ _ _ ⟨_, lo, chks, ks, er, ea⟩
    rw [hroot] at ks er
    rw [hac] at ks ea
    refine ⟨by omega, lo, ?_, ?_, er, ea⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact chk
      · exact chks y hy
    · rw [List.map_cons]
      exact kids_cons.2 ⟨hpre, kc, kd, ke, ks⟩

end Kids

/-- The first cell of the blocks of a fold's keys, after its `n` children's cells, and how many there are. -/
def keysFirst (mem : Heap) (n : Nat) : Word := (mem (BitVec.ofNat 64 (kidCells * n))).1
def keysCount (mem : Heap) (n : Nat) : Word := (mem (BitVec.ofNat 64 (kidCells * n))).2

/-- What a run of the entry of a fold of `n` children establishes, from the root `pre`, for the instance `inst` and the keys that
hash to `keys`, when it returns the cell `ret`: the names the heap has as keys hash to `keys`; each child was checked
(`KidChecked`); the fold's checks hold of the children as the heap has them (`Kids`); and the result is a state book's: the root
after the last child, and the count and the chains after all of them as its outputs. -/
structure FoldRun (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap) (n : Nat) (pre inst keys : Dg) (ret : Word) : Prop where
  named : chain H (blocksAt mem (keysFirst mem n) (keysCount mem n).toNat) = keys ∧
    ChainIn H Q Dg.zero (blocksAt mem (keysFirst mem n) (keysCount mem n).toNat)
  kids : ∀ i < n, KidChecked CallOk mem inst keys (keysFirst mem n) (keysCount mem n) i
  linked : Kids H Q pre zeroAc ((List.range n).map (kidAt mem))
  post : recAt mem (mem ret).1 = endRoot pre ((List.range n).map (kidAt mem))
  outs : (List.range 13).map (spineWord mem (mem ret).2) = (endAc H zeroAc ((List.range n).map (kidAt mem))).words

/-- The hash of a fold's keys: the one it fixes, or the words carried after the instance. -/
def keysOf (fixed : Option Dg) (carry : List Word) : Dg := fixed.getD (dgAt carry 8)

theorem keysM_bwp {n : Nat} {es : ESt} (fixed : Option Dg) (hn : 2 + carried fixed ≤ n) :
    SemBWP mem sponge CallOk V g true n es (keysM fixed) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      o.v V = fixed.getD ((dwAt 10).v V)) := by
  cases fixed with
  | none =>
    unfold keysM
    have : 14 ≤ n := hn
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, by dlt, rfl⟩
  | some d =>
    unfold keysM
    dsimp only
    bstep a h1
    bstep b h2
    bstep c h3
    bstep e h4
    exact .pure fun _ _ _ => ⟨by omega, ⟨by olt, by olt, by olt, by olt⟩, by simp only [DW.v, h1, h2, h3, h4]; rfl⟩

/-- **What a run of the fold's entry establishes.** Carried are the root before (words 2 to 5), the instance (6 to 9) and, unless
it is fixed, the hash of the keys (10 to 13). `hch` is what a call of the chain's region gives, which `chain_region` proves. -/
theorem foldProg_bwp {es : ESt} (fixed : Option Dg) (n chain : Nat)
    (hch : ∀ c, CallOk c → c.region = BitVec.ofNat 64 chain → c.status = 0#64 → Chained H Q mem c.arg0 c.arg1 c.carry c.ret) :
    SemBWP mem sponge CallOk V ⟨2 + carried fixed⟩ true (3 + carried fixed) es (foldProg fixed n chain) (fun r _ _ =>
      FoldRun H Q CallOk mem n ((dwAt 2).v V) ((dwAt 6).v V) (fixed.getD ((dwAt 10).v V)) (V r.id)) := by
  have hc : 8 ≤ carried fixed := by unfold carried; split <;> decide
  unfold foldProg
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  refine SemBWP.step (keysM_bwp fixed (by omega)) ?_
  intro keys _ _ _ ⟨_, lk, hkeys⟩
  rw [← hkeys]
  bstep zero h0
  bstep bound hb
  have zv : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := by simp only [DW.v, h0]; rfl
  refine SemBWP.step (itemsM_bwp (by dlt) (by dlt) (by dlt) chain _) ?_
  intro kz _ _ _ ⟨_, _, f1, r1, g1, cs1, call1, z1, c1, d1, o1⟩
  obtain ⟨⟨kk1, kk2, _⟩, _⟩ := items_of_chained (hch _ call1 rfl rfl) (z1.trans zv) c1 d1 o1
  bstep kc hkc
  bstep kl hkl
  have hfirst : V kl.1.id = keysFirst mem n := by rw [hkl.1]; show (mem (V kc.id)).1 = _; rw [hkc]; rfl
  have hcount : V kl.2.id = keysCount mem n := by rw [hkl.2]; show (mem (V kc.id)).2 = _; rw [hkc]; rfl
  refine SemBWP.step (kidsM_bwp (k := ⟨dwAt 6, _, bound, keys, kl.1, kl.2⟩) hch (List.range n) _ _
    ⟨dwAt 2, zero, _, _, _⟩ ⟨by dlt, by dlt, by olt, by dlt, by olt, by olt, zv, hb⟩ ⟨by dlt, by olt, by dlt, by dlt, by dlt⟩) ?_
  intro s _ _ _ ⟨_, ⟨sr, sa, sc, sd, se⟩, chk, ks, er, ea⟩
  have ac0 : Sofar.ac V ⟨dwAt 2, zero, ⟨zero, zero, zero, zero⟩, ⟨zero, zero, zero, zero⟩, ⟨zero, zero, zero, zero⟩⟩ = zeroAc := by
    show (⟨DW.v V ⟨zero, zero, zero, zero⟩, DW.v V ⟨zero, zero, zero, zero⟩, DW.v V ⟨zero, zero, zero, zero⟩, V zero.id⟩ : Ac) = zeroAc
    rw [zv, h0]; rfl
  rw [ac0] at ks ea
  obtain ⟨_, _, _, _⟩ := sc
  obtain ⟨_, _, _, _⟩ := sd
  obtain ⟨_, _, _, _⟩ := se
  bfrag allocD_bwp (by dlt) with post h4
  bstep s12 e12
  bstep s11 e11
  bstep s10 e10
  bstep s9 e9
  bstep s8 e8
  bstep s7 e7
  bstep s6 e6
  bstep s5 e5
  bstep s4 e4
  bstep s3 e3
  bstep s2 e2
  bstep s1 e1
  bstep s0 e0
  bstep ret er'
  refine .pure fun _ _ _ => ⟨⟨kk1, kk2⟩, fun i hi => ?_, ks, ?_, ?_⟩
  · have := chk i (List.mem_range.mpr hi)
    dsimp only at this
    rwa [hfirst, hcount] at this
  · rw [er']; exact h4.trans er
  · have ea' : Sofar.ac V s = endAc H zeroAc ((List.range n).map (kidAt mem)) := ea
    rw [er', ← ea']
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, e0, e1, e2, e3, e4, e5, e6, e7, e8,
      e9, e10, e11, e12, h0]
    rfl

theorem KidChecked.mono {C C' : SRec → Prop} (h : ∀ c, C c → C' c) {mem : Heap} {inst keys : Dg} {first cnt : Word} {i : Nat}
    (k : KidChecked C mem inst keys first cnt i) : KidChecked C' mem inst keys first cnt i :=
  { k with call := let ⟨f, f', c⟩ := k.call; ⟨f, f', h _ c⟩ }

theorem FoldRun.mono {C C' : SRec → Prop} (h : ∀ c, C c → C' c) {mem : Heap} {n : Nat} {pre inst keys : Dg} {ret : Word}
    (r : FoldRun H Q C mem n pre inst keys ret) : FoldRun H Q C' mem n pre inst keys ret :=
  { r with kids := fun i hi => (r.kids i hi).mono h }

/-- **What an accepted run of a fold's book establishes.** `book` is any book whose region `entry` is the fold's entry and whose
region `ch` is the chain's (`foldBook_has`: `foldBook` is one). A record of the entry that derives in the book's semantics with
status `0`, carrying the root before, the instance and, unless it is fixed, the hash of the keys, is of a run as `FoldRun` says, each call of a child's
verifier a record that derives in the book's semantics. -/
theorem fold_entry_run (hs : IsComp H Q sponge) (book : SemBook) (fixed : Option Dg) (n : Nat) {entry ch : Nat} (lt : ch < 2 ^ 64) (elt : entry < 2 ^ 64)
    (hids : ∀ src ∈ book.srcs, src.regionId < 2 ^ 64)
    (hentry : ∀ src ∈ book.srcs, src.regionId = entry → src = SemM.regionC entry "ssq_fold" 1 (carried fixed) (foldProg fixed n ch))
    (hchain : ∀ src ∈ book.srcs, src.regionId = ch → src = SemM.regionC ch "ssq_fold_chain" 1 8 (chainProg ch))
    (mem : Heap) (r : SRec) (hder : BookSem book mem sponge r) (hreg : r.region = BitVec.ofNat 64 entry) (hst : r.status = 0#64) :
    FoldRun H Q (fun c => BookSem book mem sponge c) mem n (dgAt r.carry 0) (dgAt r.carry 4) (keysOf fixed r.carry) r.ret := by
  have hRegions : ∀ src ∈ book.srcs, RegionSatisfiesContract book sponge (foldContracts H Q book ch) src := by
    intro src hsrc
    by_cases e : src.regionId = ch
    · rw [hchain src hsrc e]; exact chain_region hs book lt
    · intro mem a0 a1 fuelIn cs rs _ _ _
      show foldContracts H Q book ch src.regionId mem a0 a1 cs _
      simp [foldContracts, e]
  cases hder with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hz : src.regionId = entry := by
      have e := congrArg BitVec.toNat (hid.trans hreg)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hids src hsrc), Nat.mod_eq_of_lt elt] at e
    have he := hentry src hsrc hz
    subst he
    obtain ⟨hsrc0, _, _, _⟩ := semRegionC_no_slots entry "ssq_fold" 1 (carried fixed) (foldProg fixed n ch)
    have hnc : (SemM.regionC entry "ssq_fold" 1 (carried fixed) (foldProg fixed n ch)).ncarry = carried fixed := by rw [hsrc0]
    rw [hnc] at hclen
    have hch : ∀ c, (BookSem book mem sponge c ∧ ContractCallOk (foldContracts H Q book ch) mem c) →
        c.region = BitVec.ofNat 64 ch → c.status = 0#64 → Chained H Q mem c.arg0 c.arg1 c.carry c.ret := by
      intro c hc hr hs0
      have h := hc.2 hs0
      rw [hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at h
      simpa [foldContracts] using h
    have hlog : ∀ qr ∈ (evalSrc (SemM.regionC entry "ssq_fold" 1 (carried fixed) (foldProg fixed n ch)) r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge (fun c => BookSem book mem sponge c ∧ ContractCallOk (foldContracts H Q book ch) mem c) qr := by
      intro qr hqr
      refine ⟨hlogOk qr hqr, fun c hc => ?_⟩
      have hd : BookSem book mem sponge c := hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩)
      exact ⟨hd, prove_sembook_all_records book hids sponge (foldContracts H Q book ch) hRegions mem c hd⟩
    have key := (SemM.evalSrcC_wp entry "ssq_fold" 1 (carried fixed) (foldProg fixed n ch) r.arg0 r.arg1 r.fuelIn r.carry hclen rs
      (fun ret log => (∀ qr ∈ log, EnvLogOk mem sponge
          (fun c => BookSem book mem sponge c ∧ ContractCallOk (foldContracts H Q book ch) mem c) qr) →
        FoldRun H Q (fun c => BookSem book mem sponge c) mem n (dgAt r.carry 0) (dgAt r.carry 4) (keysOf fixed r.carry) ret)
      (fun V es₁ _ _ hvc _ => ⟨fun hlen₁ hgLt hgBit hAgF hStF hLogF => by
        have hd : ∀ j (_ : j + 3 < carried fixed), DW.v V (dwAt (2 + j)) = dgAt r.carry j := fun j hj =>
          Dg.ext (hvc j (by omega)) (hvc (j + 1) (by omega)) (hvc (j + 2) (by omega)) (hvc (j + 3) (by omega))
        have hc : 8 ≤ carried fixed := by unfold carried; split <;> decide
        have hk : fixed.getD (DW.v V (dwAt 10)) = keysOf fixed r.carry := by
          cases fixed with
          | none => exact hd 8 (by decide)
          | some d => rfl
        have h := ((foldProg_bwp (H := H) (Q := Q) (es := es₁) fixed n ch hch).weaken
          (Q := fun retW _ _ =>
            FoldRun H Q (fun c => BookSem book mem sponge c) mem n (dgAt r.carry 0) (dgAt r.carry 4) (keysOf fixed r.carry) (V retW.id))
          (fun _ _ _ _ h => by
            have h := h.mono (C' := fun c => BookSem book mem sponge c) fun _ hc => hc.1
            rwa [hd 0 (by omega), hd 4 (by omega), hk] at h)).hold hlen₁ hgLt hgBit hAgF hStF hLogF
        exact h⟩)
      (hstatus.trans hst)).2 hlog
    rw [hret] at key
    exact key

/-! ### The book -/

open PanZk.Zkvm.TransparentMachine (IsMachine Has has_of machine_sound machineBook ids describes nameOf readBy Ran Child IsProof)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentDuplex (realSponge)

theorem foldBook_ids (fixed : Option Dg) (n : Nat) : (foldBook fixed n).srcs.map (·.regionId) = List.range 11 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨e, _, _, _⟩ := semRegionC_no_slots entryId "ssq_fold" 1 (carried fixed) (foldProg fixed n chainId)
  obtain ⟨c, _, _, _⟩ := semRegionC_no_slots chainId "ssq_fold_chain" 1 8 (chainProg chainId)
  simp only [List.map_cons, List.map_nil, e, c]
  rfl

/-- The children's verifier in the fold's book is the one verifier. -/
theorem foldBook_is (fixed : Option Dg) (n : Nat) : IsMachine (foldBook fixed n) := by
  have key := has_of (foldBook fixed n) 11 (by decide) (foldBook_ids fixed n)
  exact ⟨key 0 _ rfl, key 1 _ rfl, key 2 _ rfl, key 3 _ rfl, key 4 _ rfl, key 5 _ rfl, key 6 _ rfl, key 7 _ rfl, key 8 _ rfl⟩

/-- **What a proof of a fold's run says of the fold** (`fold_entry_run` for `foldBook`). -/
theorem foldBook_run (hs : IsComp H Q sponge) (fixed : Option Dg) (n : Nat) (mem : Heap) (r : SRec) (hder : BookSem (foldBook fixed n) mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 entryId) (hst : r.status = 0#64) :
    FoldRun H Q (fun c => BookSem (foldBook fixed n) mem sponge c) mem n (dgAt r.carry 0) (dgAt r.carry 4) (keysOf fixed r.carry) r.ret := by
  have hid := foldBook_ids fixed n
  have key := has_of (foldBook fixed n) 11 (by decide) hid
  have at_ : ∀ k src, (foldBook fixed n).srcs[k]? = some src → ∀ s ∈ (foldBook fixed n).srcs, s.regionId = k → s = src :=
    fun k src hk s hm e => key k src hk s hm (by rw [e])
  refine fold_entry_run hs (foldBook fixed n) fixed n (entry := entryId) (ch := chainId) (by decide) (by decide) (fun s hm => ?_)
    (at_ entryId _ rfl) (at_ chainId _ rfl) mem r hder hreg hst
  have := List.mem_map_of_mem (f := (·.regionId)) hm
  rw [hid, List.mem_range] at this
  exact Nat.lt_trans this (by decide)

theorem word_stream (mem : Heap) (m i : Nat) : TransparentMachine.word mem (2 * m + i) = heapStream mem (BitVec.ofNat 64 m) i := by
  unfold TransparentMachine.word heapStream
  rw [show (2 * m + i) / 2 = m + i / 2 by omega, show (2 * m + i) % 2 = i % 2 by omega, BitVec.zero_add, BitVec.ofNat_add]

/-- **A part of the heap that the verifier returned on holds a proof of the shape its out record names**, in any book that has the one verifier. The part starts at the
even cell `base`, and `D` is the descriptor of a child `c` whose name the out record has. Then either the run read other words of the same name, which are given; or the
part holds the streams of a proof of the shape `c`, whose statement is what the out record has after the name. -/
theorem called_proof {b : SemBook} (hb : IsMachine b) {mem : Heap} {dom : UInt8} {base out : Word} (even : base.getLsbD 0 = false) (low : base.toNat < 2 ^ 32)
    (call : ∃ f f', BookSem b mem (realSponge 12 dom) ⟨0#64, 0#64, base, f, out, f', 0#64, []⟩) {D : List Word}
    (name : dgS (heapStream mem (base + out)) 0 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0) (c : Child) (hD : describes D c = true) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof c S ∧ ∀ j w, c.stated[j]? = some w → heapStream mem (base + out) (nameWords + j) = S 0 w := by
  obtain ⟨f, f', hc⟩ := call
  have hbase : base = BitVec.ofNat 64 base.toNat := by simp
  have hsum : BitVec.ofNat 64 (base.toNat + out.toNat) = base + out := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat]; simp
  have hw : ∀ w, TransparentMachine.word mem (2 * (base.toNat + out.toNat) + w) = heapStream mem (base + out) w :=
    fun w => by rw [word_stream, hsum]
  have h2 : 2 ∣ base.toNat := by
    rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at even
    omega
  simp only [dgS, Dg.mk.injEq] at name
  rcases machine_sound b hb mem dom base.toNat (Nat.lt_trans low (by decide)) h2 _
      ⟨hc, rfl, rfl, hbase, rfl, rfl⟩ D c hD (fun j hj => by
        rw [hw]
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact name.1
        · exact name.2.1
        · exact name.2.2.1
        · exact name.2.2.2) with a | ⟨S, hS, hst⟩
  · exact Or.inl a
  · refine Or.inr ⟨S, hS, fun j w hj => ?_⟩
    rw [← hst j w hj, Nat.add_assoc, hw]
    rfl

/-- **A checked child is a proof of the shape its key names** (`called_proof`): `D` is the descriptor of a child `c` whose name is the key of the checked child `i`. -/
theorem kid_proof (fixed : Option Dg) (n : Nat) {mem : Heap} {dom : UInt8} {inst keys : Dg} {first cnt : Word} {i : Nat}
    (h : KidChecked (fun c => BookSem (foldBook fixed n) mem (realSponge 12 dom) c) mem inst keys first cnt i)
    (D : List Word) (c : Child) (hD : describes D c = true)
    (hname : recAt mem (first + (kidKey mem i + kidKey mem i)) = dgS (fun j => (nameOf 12 D).getD j 0#64) 0) :
    (readBy mem (kidBase mem i).toNat ≠ D ∧ nameOf 12 (readBy mem (kidBase mem i).toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof c S ∧ ∀ j w, c.stated[j]? = some w → kidStream mem i (nameWords + j) = S 0 w :=
  called_proof (foldBook_is fixed n) h.even h.low h.call (h.name.trans hname) c hD

/-! ## A tree of runs of the emitted books is a fold of runs

`IsRun` and `Folded` are stated of statements. Here they are had of runs: a run of the step book states a run (`isRun_of_semantics`), and a tree whose leaves are runs of the step book and
whose nodes are runs of a fold's book over their children (`BookRuns`) is `Folded` (`BookRuns.folded`), so its root states one run of the book (`BookRuns.is_run`). The tree is of runs, not of
proofs: that a child proof which a fold's run checked has a run is the extraction (`StraightlineTreeReduction`), as for `SolanaSquaredClosingTree.Proofs`, whose batches and folds these are. -/

/-- **An accepted run of the step book states a run** (`Sound.solanaSquaredStepBook_semantics`): for the instance its carry names, from the root it carries to the root it returns, with the
thirteen words it returns as its outputs. -/
theorem isRun_of_semantics (hs : IsComp H Q sponge) (mem : Heap) (r : SRec) (sem : BookSem solanaSquaredStepBook mem sponge r)
    (entry : r.region = 0#64) (ok : r.status = 0#64) :
    IsRun H Q (dgAt r.carry 4) (dgAt r.carry 0) (recAt mem (mem r.ret).1) ((List.range 13).map (spineWord mem (mem r.ret).2)) := by
  obtain ⟨x, step, hin, hw⟩ := solanaSquaredStepBook_semantics hs mem r sem entry ok
  exact ⟨x, step, hin, hw.symm⟩

/-- **A tree of runs of the emitted books** for the instance `inst`, as what its root states: a run of the step book; or a run of a fold's book over `n` children, each such a tree with the
statement that the fold's heap has of it. -/
inductive BookRuns (sponge : SpongeRel) (inst : Dg) : Dg → Dg → List Word → Prop
  | batch (mem : Heap) (r : SRec) : BookSem solanaSquaredStepBook mem sponge r → r.region = 0#64 → r.status = 0#64 → dgAt r.carry 4 = inst →
      BookRuns sponge inst (dgAt r.carry 0) (recAt mem (mem r.ret).1) ((List.range 13).map (spineWord mem (mem r.ret).2))
  | fold (fixed : Option Dg) (n : Nat) (mem : Heap) (r : SRec) : 0 < n → BookSem (foldBook fixed n) mem sponge r → r.region = BitVec.ofNat 64 entryId → r.status = 0#64 →
      dgAt r.carry 4 = inst → (∀ i < n, BookRuns sponge inst (kidAt mem i).pre (kidAt mem i).post (kidAt mem i).outs) →
      BookRuns sponge inst (dgAt r.carry 0) (recAt mem (mem r.ret).1) ((List.range 13).map (spineWord mem (mem r.ret).2))

/-- **A tree of runs of the emitted books is a fold of runs**: its leaves state runs (`isRun_of_semantics`), and a fold's run checks of its children what `Folded.fold` asks
(`foldBook_run`). -/
theorem BookRuns.folded (hs : IsComp H Q sponge) {inst pre post : Dg} {outs : List Word} (t : BookRuns sponge inst pre post outs) :
    Folded H Q inst pre post outs := by
  induction t with
  | batch mem r sem entry ok hi =>
    subst hi
    exact .leaf (isRun_of_semantics hs mem r sem entry ok)
  | fold fixed n mem r hn hder hreg hst hi _ ih =>
    subst hi
    have run := foldBook_run hs fixed n mem r hder hreg hst
    rw [run.post, run.outs]
    refine .fold _ (fun e => ?_) run.linked fun k hk => ?_
    · have := congrArg List.length e
      simp at this
      omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
      exact ih i (List.mem_range.mp hi)

/-- **The root of a tree of runs of the emitted books states one run of the step book**, from the first batch's root to the last's, leaving what all the batches leave; or two blocks that
were hashed collide. -/
theorem BookRuns.is_run (hs : IsComp H Q sponge) (nb : ¬ Book.Broken H Q) {inst pre post : Dg} {outs : List Word} (t : BookRuns sponge inst pre post outs) :
    IsRun H Q inst pre post outs :=
  folded_is_run nb (t.folded hs)

/-- Execution descriptors (slots 6 and 7) never satisfy `KidChecked`. -/
theorem kid_exec_slots_rejected {C : SRec → Prop} {mem : Heap} {inst keys : Dg} {first cnt : Word} {i : Nat}
    (h : KidChecked C mem inst keys first cnt i) :
    kidKey mem i ≠ 6#64 ∧ kidKey mem i ≠ 7#64 :=
  ⟨fun e => by have hs := h.span; rw [e] at hs; exact absurd hs (by decide),
   fun e => by have hs := h.span; rw [e] at hs; exact absurd hs (by decide)⟩

end Regions

#assert_std_axioms kids_linked fold_is_run folded_is_run chain_region childM_bwp keyM_bwp keysM_bwp itemsM_bwp statementM_bwp
  items_of_chained kidM_bwp kidsM_bwp foldProg_bwp fold_entry_run foldBook_is foldBook_run called_proof kid_proof
  isRun_of_semantics BookRuns.folded BookRuns.is_run kid_exec_slots_rejected

end PanZk.Zkvm.SolanaSquared.Fold

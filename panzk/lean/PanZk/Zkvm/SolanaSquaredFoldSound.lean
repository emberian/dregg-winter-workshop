-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Zkvm.SolanaSquaredBook.BatchSpan
import PanZk.Zkvm.FpPcsLinkSound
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

Both are of the hash: they hold unless two blocks that were hashed collide (`Broken`). What they take as given of a child is
that its statement is a run's, which is what the soundness of the child's proof gives; the fold's run gives `Kids`, and of
each child a record of its verifier that derives in the verifier's own book (`fold_sound`, of a book that passes the
decidable `foldChecked`).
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

theorem wiredM_bwp {p : W .u64} (header : Nat) (l : List (Nat × Nat)) : ∀ (n : Nat) (es : ESt), p.id < n →
    SemBWP mem sponge CallOk V g true n es (wiredM header p l) (fun _ n' _ => n ≤ n' ∧
      ∀ x ∈ l, heapStream mem (V p.id) (header + x.1) = heapStream mem (V p.id) x.2) := by
  induction l with
  | nil =>
    intro n es _
    unfold wiredM
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | cons x rest ih =>
    obtain ⟨i, w⟩ := x
    intro n es hp
    unfold wiredM
    bfrag wordM_bwp (by omega) _ with a h1
    bfrag wordM_bwp (by omega) _ with b h2
    refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
    intro _ _ _ _ ⟨_, _, h3⟩
    refine (ih _ _ (by omega)).weaken ?_
    intro _ _ _ _ ⟨_, hr⟩
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [← h1, ← h2]; exact h3 rfl
    · exact hr x hx

/-- What `childM` establishes: the base is even and below `2^32`, the verifier at `region` was called on it and returned,
and the pointer is to the stream the descriptor names. -/
theorem childM_bwp {n : Nat} {es : ESt} {base desc : W .u64} (hb : base.id < n) (hd : desc.id < n) (region : Nat) :
    SemBWP mem sponge CallOk V g true n es (childM region base desc) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (V base.id).getLsbD 0 = false ∧ (V base.id).toNat < 2 ^ 32 ∧
      (∃ f ret f', CallOk ⟨BitVec.ofNat 64 region, V desc.id, 0#64, f, ret, f', 0#64, [V base.id]⟩) ∧
      V o.id = V base.id + (mem (V base.id + V desc.id)).1) := by
  unfold childM
  bstep zero h1
  bstep odd h2
  bstep even h3
  bstep u1 h4
  bstep top h5
  bstep u2 h6
  bstep r h7
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).step ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; omega
  intro ret _ _ _ ⟨_, _, h8, _⟩
  have h8 := h8 rfl
  bstep d h9
  bstep s h10
  refine (SemBWP.of_semWP (wp_addW (by omega) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h11⟩
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [h3, h2, maskOf_not_eq, maskOf_getLsbD_zero] at h4
    simpa using h4
  · rw [h5] at h6; exact h6
  · rw [h7, h1] at h8; exact ⟨_, _, _, h8⟩
  · rw [h11, h10.1]; show _ + (mem (V d.id)).1 = _; rw [h9]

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

/-- The wires of a child's statement hold the words of the stream `S` where `header` says the statement is. -/
structure StatedAt (V : Nat → Word) (S : Nat → Word) (header : Nat) (st : Stated) : Prop where
  pre : st.pre.v V = dgS S (header + preAt)
  post : st.post.v V = dgS S (header + settledAt)
  inst : st.inst.v V = dgS S (header + instAt)
  acts : V st.acts.id = S (header + outsAt)
  claims : st.claims.v V = dgS S (header + (outsAt + 1))
  deposits : st.deposits.v V = dgS S (header + (outsAt + 5))
  exits : st.exits.v V = dgS S (header + (outsAt + 9))

theorem statementM_bwp {n : Nat} {es : ESt} {p : W .u64} (hp : p.id < n) (at_ : Places) :
    SemBWP mem sponge CallOk V g true n es (statementM at_ p) (fun o n' _ => n ≤ n' ∧
      (o.pre.Lt n' ∧ o.post.Lt n' ∧ o.inst.Lt n' ∧ o.acts.id < n' ∧ o.claims.Lt n' ∧ o.deposits.Lt n' ∧ o.exits.Lt n') ∧
      (∀ x ∈ at_.wiring, heapStream mem (V p.id) (at_.header + x.1) = heapStream mem (V p.id) x.2) ∧
      StatedAt V (heapStream mem (V p.id)) at_.header o) := by
  unfold statementM
  refine SemBWP.step (wiredM_bwp at_.header at_.wiring _ _ hp) ?_
  intro _ _ _ _ ⟨_, hw⟩
  bfrag fourM_bwp (by omega) _ _ with pre h1
  bfrag fourM_bwp (by omega) _ _ with post h2
  bfrag fourM_bwp (by omega) _ _ with ins h3
  bfrag wordM_bwp (by omega) _ with acts h4
  bfrag fourM_bwp (by omega) _ _ with cl h5
  bfrag fourM_bwp (by omega) _ _ with dp h6
  bfrag fourM_bwp (by omega) _ _ with ex h7
  exact .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt, by dlt, by olt, by dlt, by dlt, by dlt⟩, hw, ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- What the fold has of the children so far, as values. -/
def Sofar.ac (V : Nat → Word) (s : Sofar) : Ac := ⟨s.claims.v V, s.deposits.v V, s.exits.v V, V s.acts.id⟩

structure Sofar.Lt (s : Sofar) (n : Nat) : Prop where
  root : s.root.Lt n
  acts : s.acts.id < n
  claims : s.claims.Lt n
  deposits : s.deposits.Lt n
  exits : s.exits.Lt n

/-- The stream of the words child `i` absorbed, where a fold's heap has it. -/
def kidStream (mem : Heap) (i : Nat) : Nat → Word :=
  heapStream mem ((mem (BitVec.ofNat 64 (kidCells * i))).1 +
    (mem ((mem (BitVec.ofNat 64 (kidCells * i))).1 + (mem (BitVec.ofNat 64 (kidCells * i))).2)).1)

/-- The blocks a fold's heap holds of child `i`: `j` is `1` for its claims, `2` for its entries, `3` for its exits. -/
def kidBlocks (mem : Heap) (i j : Nat) : List Dg :=
  blocksAt mem (mem (BitVec.ofNat 64 (kidCells * i + j))).1 (mem (BitVec.ofNat 64 (kidCells * i + j))).2.toNat

/-- Child `i` as a fold's heap has it, its statement where `header` says. -/
def kidAt (mem : Heap) (header i : Nat) : Kid :=
  ⟨dgS (kidStream mem i) (header + preAt), dgS (kidStream mem i) (header + settledAt), kidStream mem i (header + outsAt),
    dgS (kidStream mem i) (header + (outsAt + 1)), dgS (kidStream mem i) (header + (outsAt + 5)),
    dgS (kidStream mem i) (header + (outsAt + 9)), kidBlocks mem i 1, kidBlocks mem i 2, kidBlocks mem i 3⟩

/-- What the fold's run did with child `i` besides `Kids`: it called the verifier at `region` on the child's part of the heap,
from an even base below `2^32`, and the call returned; the statement words it read are the ones the verifier's wiring run
pins; the statement is of the instance; and its actions are fewer than `actsBound`. -/
def KidChecked (CallOk : SRec → Prop) (mem : Heap) (at_ : Places) (inst : Dg) (region i : Nat) : Prop :=
  ((mem (BitVec.ofNat 64 (kidCells * i))).1.getLsbD 0 = false ∧ (mem (BitVec.ofNat 64 (kidCells * i))).1.toNat < 2 ^ 32 ∧
    ∃ f ret f', CallOk ⟨BitVec.ofNat 64 region, (mem (BitVec.ofNat 64 (kidCells * i))).2, 0#64, f, ret, f', 0#64,
      [(mem (BitVec.ofNat 64 (kidCells * i))).1]⟩) ∧
  (∀ x ∈ at_.wiring, kidStream mem i (at_.header + x.1) = kidStream mem i x.2) ∧
  dgS (kidStream mem i) (at_.header + instAt) = inst ∧ (kidStream mem i (at_.header + outsAt)).toNat < actsBound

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

variable {at_ : Places} {ch : Nat} {inst z : DW} {bound : W .u64}

/-- One child: what `kidM` establishes of it and of the fold's state after it. -/
theorem kidM_bwp {n : Nat} {es : ESt} {s : Sofar}
    (hch : ∀ c, CallOk c → c.region = BitVec.ofNat 64 ch → c.status = 0#64 → Chained H Q mem c.arg0 c.arg1 c.carry c.ret)
    (hi : inst.Lt n) (hz : z.Lt n) (zv : z.v V = Dg.zero) (hb : bound.id < n) (bv : V bound.id = BitVec.ofNat 64 actsBound)
    (hl : s.Lt n) (region i : Nat) :
    SemBWP mem sponge CallOk V g true n es (kidM at_ ch inst z bound region i s) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      KidChecked CallOk mem at_ (inst.v V) region i ∧ (kidAt mem at_.header i).pre = s.root.v V ∧
      (chain H (kidAt mem at_.header i).cl = (kidAt mem at_.header i).claims ∧ ChainIn H Q Dg.zero (kidAt mem at_.header i).cl ∧
        ChainIn H Q (s.ac V).claims (kidAt mem at_.header i).cl) ∧
      (chain H (kidAt mem at_.header i).dp = (kidAt mem at_.header i).deposits ∧ ChainIn H Q Dg.zero (kidAt mem at_.header i).dp ∧
        ChainIn H Q (s.ac V).deposits (kidAt mem at_.header i).dp) ∧
      (chain H (kidAt mem at_.header i).ex = (kidAt mem at_.header i).exits ∧ ChainIn H Q Dg.zero (kidAt mem at_.header i).ex ∧
        ChainIn H Q (s.ac V).exits (kidAt mem at_.header i).ex) ∧
      o.root.v V = (kidAt mem at_.header i).post ∧ o.ac V = (kidAt mem at_.header i).onto H (s.ac V)) := by
  obtain ⟨sr, sa, sc, sd, se⟩ := hl
  unfold kidM
  bstep c h1
  bstep bd h2
  refine SemBWP.step (childM_bwp (by omega) (by omega) region) ?_
  intro p _ _ _ ⟨_, _, ev, lt, call, hp⟩
  refine SemBWP.step (statementM_bwp (by omega) at_) ?_
  intro st _ _ _ ⟨_, ⟨l1, l2, l3, l4, l5, l6, l7⟩, wired, sat⟩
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
  have hbase : V bd.1.id = (mem (BitVec.ofNat 64 (kidCells * i))).1 := by
    rw [h2.1]; show (mem (V c.id)).1 = _; rw [h1]
  have hdesc : V bd.2.id = (mem (BitVec.ofNat 64 (kidCells * i))).2 := by
    rw [h2.2]; show (mem (V c.id)).2 = _; rw [h1]
  have hS : heapStream mem (V p.id) = kidStream mem i := by
    rw [hp, hbase, hdesc]; rfl
  rw [hS] at wired sat
  rw [hbase] at ev lt
  rw [hbase, hdesc] at call
  obtain ⟨⟨k1, k2, k3⟩, q1⟩ := items_of_chained (hch _ call1 rfl rfl) (z1.trans zv) c1 d1 o1
  obtain ⟨⟨k4, k5, k6⟩, q2⟩ := items_of_chained (hch _ call2 rfl rfl) (z2.trans zv) c2 d2 o2
  obtain ⟨⟨k7, k8, k9⟩, q3⟩ := items_of_chained (hch _ call3 rfl rfl) (z3.trans zv) c3 d3 o3
  rw [bv] at e3
  have hb' : (BitVec.ofNat 64 actsBound).toNat = actsBound := by first | decide | rfl
  rw [hb', sat.acts] at e3
  refine ⟨by omega, ⟨by dlt, by olt, by dlt, by dlt, by dlt⟩, ⟨⟨ev, lt, call⟩, wired, ?_, e3⟩, ?_, ?_, ?_, ?_, sat.post, ?_⟩
  · rw [← sat.inst]; exact e2
  · show dgS (kidStream mem i) (at_.header + preAt) = _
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
    (zv : z.v V = Dg.zero) (bv : V bound.id = BitVec.ofNat 64 actsBound) (l : List (Nat × Nat)) :
    ∀ (n : Nat) (es : ESt) (s : Sofar), inst.Lt n → z.Lt n → bound.id < n → s.Lt n →
    SemBWP mem sponge CallOk V g true n es (kidsM at_ ch inst z bound l s) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (∀ x ∈ l, KidChecked CallOk mem at_ (inst.v V) x.1 x.2) ∧
      Kids H Q (s.root.v V) (s.ac V) (l.map fun x => kidAt mem at_.header x.2) ∧
      o.root.v V = endRoot (s.root.v V) (l.map fun x => kidAt mem at_.header x.2) ∧
      o.ac V = endAc H (s.ac V) (l.map fun x => kidAt mem at_.header x.2)) := by
  induction l with
  | nil =>
    intro n es s _ _ _ hl
    unfold kidsM
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, hl, fun _ h => absurd h List.not_mem_nil, True.intro, rfl, rfl⟩
  | cons x rest ih =>
    obtain ⟨region, i⟩ := x
    intro n es s hi hz hb hl
    unfold kidsM
    refine SemBWP.step (kidM_bwp hch hi hz zv hb bv hl region i) ?_
    intro s' _ _ _ ⟨_, ls', chk, hpre, kc, kd, ke, hroot, hac⟩
    refine (ih _ _ s' (by dlt) (by dlt) (by omega) ls').weaken ?_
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

/-- **What a run of the fold's entry establishes.** Carried are the root before (words 2 to 5) and the instance (6 to 9). Each
child was checked (`KidChecked`): its verifier's region was called on its part of the heap and returned, and its statement is
of the instance. The fold's checks hold of the children as the heap has them (`Kids`). And the entry returns a state book's
result: the root after the last child, and the count and the chains after all of them as its outputs. `hch` is what a call of
the chain's region gives, which `chain_region` proves. -/
theorem foldProg_bwp {es : ESt} (at_ : Places) (kids : List Nat) (chain : Nat)
    (hch : ∀ c, CallOk c → c.region = BitVec.ofNat 64 chain → c.status = 0#64 → Chained H Q mem c.arg0 c.arg1 c.carry c.ret) :
    SemBWP mem sponge CallOk V ⟨2 + 8⟩ true (3 + 8) es (foldProg at_ kids chain) (fun r _ _ =>
      (∀ x ∈ kids.zipIdx, KidChecked CallOk mem at_ ((dwAt 6).v V) x.1 x.2) ∧
      Kids H Q ((dwAt 2).v V) zeroAc (kids.zipIdx.map fun x => kidAt mem at_.header x.2) ∧
      recAt mem (mem (V r.id)).1 = endRoot ((dwAt 2).v V) (kids.zipIdx.map fun x => kidAt mem at_.header x.2) ∧
      (List.range 13).map (spineWord mem (mem (V r.id)).2) =
        (endAc H zeroAc (kids.zipIdx.map fun x => kidAt mem at_.header x.2)).words) := by
  unfold foldProg
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  bstep zero h0
  bstep bound hb
  have zv : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := by simp only [DW.v, h0]; rfl
  refine SemBWP.step (kidsM_bwp (at_ := at_) (inst := dwAt 6) hch zv hb kids.zipIdx _ _ ⟨dwAt 2, zero, _, _, _⟩
    (by dlt) (by dlt) (by omega) ⟨by dlt, by olt, by dlt, by dlt, by dlt⟩) ?_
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
  refine .pure fun _ _ _ => ⟨chk, ks, ?_, ?_⟩
  · rw [er']; exact h4.trans er
  · have ea' : Sofar.ac V s = endAc H zeroAc (kids.zipIdx.map fun x => kidAt mem at_.header x.2) := ea
    rw [er', ← ea']
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, e0, e1, e2, e3, e4, e5, e6, e7, e8,
      e9, e10, e11, e12, h0]
    rfl

theorem KidChecked.mono {C C' : SRec → Prop} (h : ∀ c, C c → C' c) {mem : Heap} {at_ : Places} {inst : Dg} {region i : Nat} :
    KidChecked C mem at_ inst region i → KidChecked C' mem at_ inst region i :=
  fun ⟨⟨a, b, f, ret, f', c⟩, w, i', l⟩ => ⟨⟨a, b, f, ret, f', h _ c⟩, w, i', l⟩

/-- **What an accepted run of a fold's book establishes.** `book` is any book whose region `0` is the fold's entry over the
children's verifiers at `kids` and whose region `chain` is the chain's (as `foldBook` is, which the emitter checks of the book it
writes). A record of region `0` that derives in the book's semantics with status `0`, carrying the root before and the instance:

* for each child, a record of its verifier's first region, on the child's part of the heap from an even base below `2^32`,
  derives in the book's semantics with status `0`, the child's statement is of the instance, and the words the fold read of it
  are the ones the verifier's wiring run pins (`KidChecked`);
* the fold's checks hold of the children as the heap has them (`Kids`), so `fold_is_run` applies once each child's statement
  is a run's;
* the record returns a state book's result: the root after the last child, and as outputs the count and the three chains. -/
theorem fold_entry_run (hs : IsComp H Q sponge) (book : SemBook) (at_ : Places) (kids : List Nat) {chain : Nat} (lt : chain < 2 ^ 64)
    (hids : ∀ src ∈ book.srcs, src.regionId < 2 ^ 64)
    (hentry : ∀ src ∈ book.srcs, src.regionId = 0 → src = SemM.regionC 0 "ssq_fold" 1 8 (foldProg at_ kids chain))
    (hchain : ∀ src ∈ book.srcs, src.regionId = chain → src = SemM.regionC chain "ssq_fold_chain" 1 8 (chainProg chain))
    (mem : Heap) (r : SRec) (hder : BookSem book mem sponge r) (hreg : r.region = 0#64) (hst : r.status = 0#64) :
    (∀ x ∈ kids.zipIdx, KidChecked (fun c => BookSem book mem sponge c) mem at_ (dgAt r.carry 4) x.1 x.2) ∧
      Kids H Q (dgAt r.carry 0) zeroAc (kids.zipIdx.map fun x => kidAt mem at_.header x.2) ∧
      recAt mem (mem r.ret).1 = endRoot (dgAt r.carry 0) (kids.zipIdx.map fun x => kidAt mem at_.header x.2) ∧
      (List.range 13).map (spineWord mem (mem r.ret).2) =
        (endAc H zeroAc (kids.zipIdx.map fun x => kidAt mem at_.header x.2)).words := by
  have hRegions : ∀ src ∈ book.srcs, RegionSatisfiesContract book sponge (foldContracts H Q book chain) src := by
    intro src hsrc
    by_cases e : src.regionId = chain
    · rw [hchain src hsrc e]; exact chain_region hs book lt
    · intro mem a0 a1 fuelIn cs rs _ _ _
      show foldContracts H Q book chain src.regionId mem a0 a1 cs _
      simp [foldContracts, e]
  cases hder with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hz : src.regionId = 0 := by
      have e : (BitVec.ofNat 64 src.regionId).toNat = 0 := by rw [hid, hreg]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hids src hsrc)] at e
      exact e
    have he := hentry src hsrc hz
    subst he
    obtain ⟨hsrc0, _, _, _⟩ := semRegionC_no_slots 0 "ssq_fold" 1 8 (foldProg at_ kids chain)
    have hnc : (SemM.regionC 0 "ssq_fold" 1 8 (foldProg at_ kids chain)).ncarry = 8 := by rw [hsrc0]
    rw [hnc] at hclen
    have hch : ∀ c, (BookSem book mem sponge c ∧ ContractCallOk (foldContracts H Q book chain) mem c) →
        c.region = BitVec.ofNat 64 chain → c.status = 0#64 → Chained H Q mem c.arg0 c.arg1 c.carry c.ret := by
      intro c hc hr hs0
      have h := hc.2 hs0
      rw [hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at h
      simpa [foldContracts] using h
    have hlog : ∀ qr ∈ (evalSrc (SemM.regionC 0 "ssq_fold" 1 8 (foldProg at_ kids chain)) r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge (fun c => BookSem book mem sponge c ∧ ContractCallOk (foldContracts H Q book chain) mem c) qr := by
      intro qr hqr
      refine ⟨hlogOk qr hqr, fun c hc => ?_⟩
      have hd : BookSem book mem sponge c := hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩)
      exact ⟨hd, prove_sembook_all_records book hids sponge (foldContracts H Q book chain) hRegions mem c hd⟩
    have key := (SemM.evalSrcC_wp 0 "ssq_fold" 1 8 (foldProg at_ kids chain) r.arg0 r.arg1 r.fuelIn r.carry hclen rs
      (fun ret log => (∀ qr ∈ log, EnvLogOk mem sponge
          (fun c => BookSem book mem sponge c ∧ ContractCallOk (foldContracts H Q book chain) mem c) qr) →
        (∀ x ∈ kids.zipIdx, KidChecked (fun c => BookSem book mem sponge c) mem at_ (dgAt r.carry 4) x.1 x.2) ∧
          Kids H Q (dgAt r.carry 0) zeroAc (kids.zipIdx.map fun x => kidAt mem at_.header x.2) ∧
          recAt mem (mem ret).1 = endRoot (dgAt r.carry 0) (kids.zipIdx.map fun x => kidAt mem at_.header x.2) ∧
          (List.range 13).map (spineWord mem (mem ret).2) =
            (endAc H zeroAc (kids.zipIdx.map fun x => kidAt mem at_.header x.2)).words)
      (fun V es₁ _ _ hvc _ => ⟨fun hlen₁ hgLt hgBit hAgF hStF hLogF => by
        have hpre : DW.v V (dwAt 2) = dgAt r.carry 0 :=
          Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
        have hinst : DW.v V (dwAt 6) = dgAt r.carry 4 :=
          Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
        have h := ((foldProg_bwp (H := H) (Q := Q) (es := es₁) at_ kids chain hch).weaken
          (Q := fun retW _ _ =>
            (∀ x ∈ kids.zipIdx, KidChecked (fun c => BookSem book mem sponge c) mem at_ (dgAt r.carry 4) x.1 x.2) ∧
              Kids H Q (dgAt r.carry 0) zeroAc (kids.zipIdx.map fun x => kidAt mem at_.header x.2) ∧
              recAt mem (mem (V retW.id)).1 = endRoot (dgAt r.carry 0) (kids.zipIdx.map fun x => kidAt mem at_.header x.2) ∧
              (List.range 13).map (spineWord mem (mem (V retW.id)).2) =
                (endAc H zeroAc (kids.zipIdx.map fun x => kidAt mem at_.header x.2)).words)
          (fun _ _ _ _ ⟨a, b, c, d⟩ => by
            rw [hpre] at b c
            rw [hinst] at a
            exact ⟨fun x hx => (a x hx).mono fun _ hc => hc.1, b, c, d⟩)).hold hlen₁ hgLt hgBit hAgF hStF hLogF
        exact h⟩)
      (hstatus.trans hst)).2 hlog
    rw [hret] at key
    exact key

/-- **A checked child's verifier accepted, in the verifier's own book.** `big` holds the copy of `child` relocated to `region`
and no other region numbered there (the emitter decides `relocatable`). Then the record `KidChecked` has of the copy's first
region is a record of `child`'s region `0` over the child's part of the heap (`FpPcsLink.shifted`), with status `0` and
selector `0`: what `TransparentDuplex.driver_sound_real` and `TransparentOpeningAccepts.opening_accepts` take of
`TransparentEmit.book`. -/
theorem kid_verified {big child : SemBook} {mem : Heap} {at_ : Places} {inst : Dg} {region i : Nat}
    (hrel : FpPcsLink.relocatable region child = true)
    (honly : ∀ s ∈ big.srcs, region ≤ s.regionId % 2 ^ 64 → s.regionId % 2 ^ 64 < region + child.srcs.length →
      s ∈ FpPcsLink.relocate region child)
    (hsize : region + child.srcs.length < 2 ^ 64) (hne : child.srcs ≠ [])
    (h : KidChecked (fun c => BookSem big mem sponge c) mem at_ inst region i) :
    ∃ f ret f', BookSem child (FpPcsLink.shifted mem (mem (BitVec.ofNat 64 (kidCells * i))).1) sponge
      ⟨0#64, (mem (BitVec.ofNat 64 (kidCells * i))).2, 0#64, f, ret, f', 0#64, []⟩ := by
  obtain ⟨⟨ev, _, f, ret, f', hc⟩, _⟩ := h
  exact ⟨f, ret, f', FpPcsLink.relocate_entry child big region hrel honly hsize hne mem sponge _ _ _ _ _ _ _ hc ev⟩

/-! ### The book

One check of the book, which a program decides, in place of the side conditions above. -/

/-- The fold's entry region and the chain's, as `foldBook` has them. -/
def entrySrc (k : Nat) (at_ : Places) (child : SemBook) : SemSrc :=
  SemM.regionC 0 "ssq_fold" 1 8
    (foldProg at_ ((List.range k).map fun i => 1 + i * child.srcs.length) (1 + k * child.srcs.length))

def chainSrc (k : Nat) (child : SemBook) : SemSrc :=
  SemM.regionC (1 + k * child.srcs.length) "ssq_fold_chain" 1 8 (chainProg (1 + k * child.srcs.length))

/-- **What is to be decided of a fold's book**, and all `fold_sound` takes of it: its region numbers are below `2^64`; the
region numbered `0` is the entry and the one after the children's verifiers is the chain's; and for each child, the
verifier's copy is a relocation the checker accepts (`FpPcsLink.relocatable`) and the regions numbered where the copy is are
the copy's. -/
def foldChecked (k : Nat) (at_ : Places) (child : SemBook) : Bool :=
  decide (1 + k * child.srcs.length + 1 < 2 ^ 64) && !child.srcs.isEmpty &&
    (foldBook k at_ child).srcs.all (fun s => decide (s.regionId < 2 ^ 64) && (s.regionId != 0 || s == entrySrc k at_ child) &&
      (s.regionId != 1 + k * child.srcs.length || s == chainSrc k child)) &&
    (List.range k).all fun i => FpPcsLink.relocatable (1 + i * child.srcs.length) child &&
      (foldBook k at_ child).srcs.all fun s =>
        !(decide (1 + i * child.srcs.length ≤ s.regionId) &&
            decide (s.regionId < 1 + i * child.srcs.length + child.srcs.length)) ||
          decide (s ∈ FpPcsLink.relocate (1 + i * child.srcs.length) child)

theorem foldChecked_facts {k : Nat} {at_ : Places} {child : SemBook} (h : foldChecked k at_ child = true) :
    1 + k * child.srcs.length + 1 < 2 ^ 64 ∧ child.srcs ≠ [] ∧
    (∀ s ∈ (foldBook k at_ child).srcs, s.regionId < 2 ^ 64) ∧
    (∀ s ∈ (foldBook k at_ child).srcs, s.regionId = 0 → s = entrySrc k at_ child) ∧
    (∀ s ∈ (foldBook k at_ child).srcs, s.regionId = 1 + k * child.srcs.length → s = chainSrc k child) ∧
    ∀ i < k, FpPcsLink.relocatable (1 + i * child.srcs.length) child = true ∧
      ∀ s ∈ (foldBook k at_ child).srcs, 1 + i * child.srcs.length ≤ s.regionId →
        s.regionId < 1 + i * child.srcs.length + child.srcs.length →
        s ∈ FpPcsLink.relocate (1 + i * child.srcs.length) child := by
  simp only [foldChecked, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, List.mem_range, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, fun s m => (h3 s m).1.1, fun s m z => ?_, fun s m z => ?_, fun i hi => ⟨(h4 i hi).1, fun s m a b => ?_⟩⟩
  · rcases (h3 s m).1.2 with n | e
    · exact absurd z n
    · exact e
  · rcases (h3 s m).2 with n | e
    · exact absurd z n
    · exact e
  · rcases (h4 i hi).2 s m with n | e
    · rcases n with n | n
      · exact absurd a n
      · exact absurd b n
    · exact e

theorem zipIdx_map_range {α : Type} (g : Nat → α) (k : Nat) :
    ((List.range k).map g).zipIdx = (List.range k).map fun i => (g i, i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- **What an accepted run of the fold's book establishes**, of a book that passes `foldChecked`. A record of region `0`
that derives in the book's semantics with status `0`, carrying the root before (its first four carried words) and the instance
(the next four):

* the fold's checks hold of the `k` children as the heap has them (`Kids`), and the record returns the root after the last
  child and, as its outputs, the count and the three chains after all of them: with `fold_is_run`, the statement of the span
  of the children once each child's statement is a run's;
* of each child: its statement is of the instance, its actions are fewer than `actsBound`, the words read of it are the ones
  its verifier's wiring run pins, and a record of region `0` of the verifier's own book derives over the child's part of the
  heap with status `0` and selector `0`. That is what `TransparentDuplex.driver_sound_real` and
  `TransparentOpeningAccepts.opening_accepts` take, when `child` is `TransparentEmit.book`. -/
theorem fold_sound (hs : IsComp H Q sponge) {k : Nat} {at_ : Places} {child : SemBook} (hchk : foldChecked k at_ child = true)
    (mem : Heap) (r : SRec) (hder : BookSem (foldBook k at_ child) mem sponge r) (hreg : r.region = 0#64)
    (hst : r.status = 0#64) :
    Kids H Q (dgAt r.carry 0) zeroAc ((List.range k).map fun i => kidAt mem at_.header i) ∧
      recAt mem (mem r.ret).1 = endRoot (dgAt r.carry 0) ((List.range k).map fun i => kidAt mem at_.header i) ∧
      (List.range 13).map (spineWord mem (mem r.ret).2) =
        (endAc H zeroAc ((List.range k).map fun i => kidAt mem at_.header i)).words ∧
      ∀ i < k, dgS (kidStream mem i) (at_.header + instAt) = dgAt r.carry 4 ∧
        (kidStream mem i (at_.header + outsAt)).toNat < actsBound ∧
        (∀ x ∈ at_.wiring, kidStream mem i (at_.header + x.1) = kidStream mem i x.2) ∧
        ∃ f ret f', BookSem child (FpPcsLink.shifted mem (mem (BitVec.ofNat 64 (kidCells * i))).1) sponge
          ⟨0#64, (mem (BitVec.ofNat 64 (kidCells * i))).2, 0#64, f, ret, f', 0#64, []⟩ := by
  obtain ⟨hlt, hne, hids, hentry, hchain, hrel⟩ := foldChecked_facts hchk
  obtain ⟨hk, hkids, hroot, houts⟩ := fold_entry_run hs (foldBook k at_ child) at_
    ((List.range k).map fun i => 1 + i * child.srcs.length) (chain := 1 + k * child.srcs.length) (by omega) hids hentry hchain
    mem r hder hreg hst
  rw [zipIdx_map_range, List.map_map] at hkids hroot houts
  refine ⟨hkids, hroot, houts, fun i hi => ?_⟩
  have hm : (1 + i * child.srcs.length, i) ∈ ((List.range k).map fun i => 1 + i * child.srcs.length).zipIdx := by
    rw [zipIdx_map_range]
    exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  have hc := hk _ hm
  obtain ⟨hr, honly⟩ := hrel i hi
  have hsize : 1 + i * child.srcs.length + child.srcs.length < 2 ^ 64 := by
    have := Nat.mul_le_mul_right child.srcs.length (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this
    omega
  have hv := kid_verified (sponge := sponge) hr
    (fun s m a b => honly s m (by rw [Nat.mod_eq_of_lt (hids s m)] at a; exact a)
      (by rw [Nat.mod_eq_of_lt (hids s m)] at b; exact b)) hsize hne hc
  obtain ⟨_, hw, hin, ha⟩ := hc
  exact ⟨hin, ha, hw, hv⟩

end Regions

#assert_std_axioms kids_linked fold_is_run folded_is_run chain_region wordM_bwp fourM_bwp wiredM_bwp childM_bwp itemsM_bwp
  statementM_bwp items_of_chained kidM_bwp kidsM_bwp foldProg_bwp fold_entry_run kid_verified foldChecked_facts zipIdx_map_range fold_sound

end PanZk.Zkvm.SolanaSquared.Fold

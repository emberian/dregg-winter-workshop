-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredClosingSound

/-!
# What a tree of batches, folds and closings states, with the ledgers inside

Each leaf counts tape rows (`CheckedBatch`). The fold book checks every child count against
`actsBound`. Together with the arity bound checked by the emitter, this prevents a carry in the aggregate.

A proof under one list of keys is of a batch, of a fold of such proofs, or of a closing over one, which takes in beside it the proofs that show its claims: of a market's program, of orders, or of what a ledger inside this
one did, which is a proof under the same keys again. So there is one tree, whose branches go along a ledger's batches and down into the ledgers that it holds.

* `Runs`: what such a proof says. The step book runs from the one root to the other; and each claim of that run is left, or a proof shows it (`Shown_`), or it is the leg of a ledger inside (`Inside`), of which the same
  holds, with nothing left. It is the least such relation, so it says of a ledger at any depth what it says of the first (`Runs.unfold`).
* `tree_runs`: a tree of runs of the emitted books (`Proofs`) says so, whatever its shape, unless two blocks that were hashed collide. A tree is taken as given: getting it from a proof is the extraction
  (`StraightlineTreeReduction`), with the assumption that a proof stays sound when its hash is evaluated in a circuit.
* `runs_settle`: whoever compares the outputs of a proof that leaves nothing with the entries that it made and the exits that it is asked to pay has a batch of the kernel, under verifiers (`insideBackend`) that take
  one-time signatures, what programs' proofs show, and a leg of a ledger inside when that ledger ran so. It holds no other proof, for however many batches and ledgers.
* `root_settles_on_l1`: L1 moves by one such proof, a root's, with the claims that this leaves established by L1 itself: then the kernel moves by what L1 saw and what the proof showed. L1 hears nothing of batches, folds or
  ledgers inside, and what it does is the same for any number of them.
* `inside_covered`: such a leg moves into the account what the ledger took in less what it paid.
-/

namespace PanZk.Zkvm.SolanaSquared.Closing

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## Batches in a row, each with claims that are shown -/

theorem kept_append : ∀ (l m : List (Dg × Bool)), kept (l ++ m) = kept l ++ kept m
  | [], _ => rfl
  | (_, true) :: l, m => kept_append l m
  | (y, false) :: l, m => congrArg (y :: ·) (kept_append l m)

theorem kept_all : ∀ l : List Dg, kept (l.map fun y => (y, false)) = l
  | [] => rfl
  | y :: l => congrArg (y :: ·) (kept_all l)

/-- What a span leaves in its statement, when of its claims those of `l` with `false` are left. -/
def leaves (H : Comp) (x : Left) (l : List (Dg × Bool)) : Ac := { zeroAc.after H x with claims := chain H (kept l) }

theorem ClosedBy.mono {By By' : Dg → Prop} (h : ∀ y, By y → By' y) {inst pre post : Dg} {outs : List Word} (c : ClosedBy H Q By inst pre post outs) : ClosedBy H Q By' inst pre post outs :=
  let ⟨ps, x, l, step, hin, e, by_, hk, o⟩ := c
  ⟨ps, x, l, step, hin, e, fun y m => h y (by_ y m), hk, o⟩

/-- A single batch leaves its claims in order and has exactly its own
post-state as the final root of the singleton traversal. -/
theorem ClosedAlong.singleton {By : Dg → Prop} {inst pre post : Dg} {x : Left}
    (step : BookStep H Q pre inst post x) (hin : zeroAc.In H Q x) (small : x.acts < 2 ^ 64) :
    ClosedAlong H Q By inst pre post (zeroAc.after H x).words [⟨post, x⟩] := by
  refine ⟨x, x.claims.map fun y => (y, false), ⟨by simp, ⟨step, trivial⟩, rfl, Left.add_zero x, small⟩, ⟨hin.deposits, hin.exits⟩, ?_, fun y m => ?_, by rw [kept_all]; exact hin.claims, ?_⟩
  · rw [List.map_map]; exact List.map_id _
  · obtain ⟨_, _, e⟩ := List.mem_map.1 m
    cases e
  · rw [kept_all]
    simp [Ac.after, zeroAc, chain]

/-- A batch that leaves all its claims. -/
theorem run_closed {By : Dg → Prop} {inst pre post : Dg} {outs : List Word} (h : CheckedBatch H Q inst pre post outs) : ClosedBy H Q By inst pre post outs := by
  obtain ⟨x, step, hin, o, small⟩ := h.opening
  rw [← o]
  exact ⟨_, ClosedAlong.singleton step hin small⟩

theorem link_spans {inst : Dg} : ∀ {as bs : List Part} {r m : Dg}, Linked H Q inst r as → lastRoot r as = m →
    Linked H Q inst m bs → Linked H Q inst r (as ++ bs) ∧ lastRoot r (as ++ bs) = lastRoot m bs
  | [], _, _, _, _, e, l => by simp only [lastRoot] at e; subst e; exact ⟨l, rfl⟩
  | p :: ps, _, _, _, h, e, l => by
    obtain ⟨a, b⟩ := link_spans h.2 e l
    exact ⟨⟨h.1, a⟩, b⟩

/-- The sum of the child counts, interpreted as naturals, fits one word. -/
def countsFit (ks : List Kid) : Bool := decide ((ks.map fun k => k.acts.toNat).sum < 2 ^ 64)

theorem child_count_bound : ∀ ks : List Kid, (∀ k ∈ ks, k.acts.toNat < actsBound) →
    (ks.map fun k => k.acts.toNat).sum ≤ ks.length * actsBound
  | [], _ => by simp
  | k :: ks, all => by
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ actsBound]
    exact Nat.add_le_add (Nat.le_of_lt (all k List.mem_cons_self))
      (child_count_bound ks (fun j m => all j (List.mem_cons_of_mem _ m)))

/-- The arity check in `ssq-fold-emit` and the child checks in the fold program suffice.
The receiver does not have to open the child statements. -/
theorem fold_counts_fit {C : SRec → Prop} {mem : Heap} {n : Nat} {pre inst keys : Dg} {ret : Word}
    (run : FoldRun H Q C mem n pre inst keys ret) (cap : n * actsBound < 2 ^ 64) :
    countsFit ((List.range n).map (kidAt mem)) = true := by
  apply decide_eq_true
  apply Nat.lt_of_le_of_lt (child_count_bound _ ?_)
  · rw [List.length_map, List.length_range]
    exact cap
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
    exact (run.kids i (List.mem_range.1 hi)).acts

/-- A carry at the first word boundary is rejected even though its encoded sum would be zero. -/
#tooth tooth_carry_refused : ∀ k j : Kid, k.acts.toNat = 2 ^ 64 - 1 → j.acts = 1#64 → countsFit [k, j] = false := by
  intro k j h e
  simp only [countsFit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h, e]
  decide

/-- The children of a fold, each with its claims shown or left, are batches of one span whose claims are. -/
theorem kids_closed (nb : ¬ Book.Broken H Q) {By : Dg → Prop} {inst : Dg} : ∀ (ks : List Kid) (r : Dg) (x₀ : Left) (l₀ : List (Dg × Bool)),
    ChainIn H Q Dg.zero (inBlocks x₀.deposits) → ChainIn H Q Dg.zero (outBlocks x₀.exits) → l₀.map (·.1) = x₀.claims → (∀ y, (y, true) ∈ l₀ → By y) → ChainIn H Q Dg.zero (kept l₀) →
    Kids H Q r (leaves H x₀ l₀) ks → (∀ k ∈ ks, ClosedBy H Q By inst k.pre k.post k.outs) →
    ∃ (ps : List Part) (l : List (Dg × Bool)), ks.length ≤ ps.length ∧ (total ps).acts = (ks.map fun k => k.acts.toNat).sum ∧ Linked H Q inst r ps ∧ lastRoot r ps = endRoot r ks ∧ endAc H (leaves H x₀ l₀) ks = leaves H (x₀.add (total ps)) l ∧
      ChainIn H Q Dg.zero (inBlocks (x₀.add (total ps)).deposits) ∧ ChainIn H Q Dg.zero (outBlocks (x₀.add (total ps)).exits) ∧ l.map (·.1) = (x₀.add (total ps)).claims ∧
      (∀ y, (y, true) ∈ l → By y) ∧ ChainIn H Q Dg.zero (kept l)
  | [], r, x₀, l₀, hd, he, hl, hb, hk, _, _ => by
    refine ⟨[], l₀, Nat.le_refl _, rfl, trivial, rfl, ?_, ?_, ?_, ?_, hb, hk⟩ <;> (show _; simp only [total, Left.add_zero])
    · rfl
    · exact hd
    · exact he
    · exact hl
  | k :: ks, r, x₀, l₀, hd, he, hl, hb, hk, kids, all => by
    obtain ⟨hpre, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, ⟨e1, e2, e3⟩, rest⟩ := kids
    obtain ⟨parts, x, l, ⟨ne, linked, last, same, bound⟩, ⟨xd, xe⟩, xl, xb, xk, xo⟩ := all k List.mem_cons_self
    have o := xo.symm
    simp only [Kid.outs, Ac.words, List.cons.injEq] at o
    obtain ⟨o0, o⟩ := o
    obtain ⟨o1, o⟩ := List.append_inj o rfl
    obtain ⟨o2, o3⟩ := List.append_inj o rfl
    have o1 := dg_of_words o1
    have o2 := dg_of_words o2
    have o3 := dg_of_words o3
    have ec : k.cl = kept l := chain_eq nb c2 xk (c1.trans o1.symm)
    have ed : k.dp = inBlocks x.deposits := chain_eq nb d2 xd (d1.trans o2.symm)
    have ee : k.ex = outBlocks x.exits := chain_eq nb e2 xe (e1.trans o3.symm)
    have bd : inBlocks (x₀.add x).deposits = inBlocks x₀.deposits ++ inBlocks x.deposits := List.flatMap_append
    have be : outBlocks (x₀.add x).exits = outBlocks x₀.exits ++ outBlocks x.exits := List.flatMap_append
    have hon : k.onto H (leaves H x₀ l₀) = leaves H (x₀.add x) (l₀ ++ l) := by
      have w : (zeroAc.after H (x₀.add x)).acts = (zeroAc.after H x₀).acts + k.acts := by rw [after_add, ← o0]; simp [Ac.after, zeroAc]
      simp only [Kid.onto, leaves, kept_append, chain, chainFrom_append, ec, ed, ee, w]
      simp only [Ac.after, zeroAc, bd, be, chainFrom_append]
    rw [hon] at rest
    obtain ⟨ps, l', len, count, lk, lr, ea, id, ie, il, ib, ik⟩ := kids_closed nb ks k.post (x₀.add x) (l₀ ++ l)
      (by rw [bd]; exact ChainIn.append.2 ⟨hd, by rw [← ed]; exact d3⟩) (by rw [be]; exact ChainIn.append.2 ⟨he, by rw [← ee]; exact e3⟩)
      (by rw [List.map_append, hl, xl]; rfl) (fun y m => (List.mem_append.1 m).elim (hb y) (xb y))
      (by rw [kept_append]; exact ChainIn.append.2 ⟨hk, by rw [← ec]; exact c3⟩) rest (fun k' m => all k' (List.mem_cons_of_mem _ m))
    rw [hpre] at linked last
    obtain ⟨both, end_⟩ := link_spans linked last lk
    have assoc : x₀.add (total (parts ++ ps)) = (x₀.add x).add (total ps) := by rw [total_append, same, Left.add_assoc]
    have act : w64 x.acts = k.acts := by rw [← o0]; simp [Ac.after, zeroAc]
    refine ⟨parts ++ ps, l', ?_, ?_, both, end_.trans lr, ?_, ?_, ?_, ?_, ib, ik⟩
    · rw [List.length_append, List.length_cons]
      have := List.length_pos_iff.mpr ne
      omega
    · rw [total_append, same]
      simp only [Left.add, List.map_cons, List.sum_cons, count, ← act, w64_toNat bound]
    · show endAc H (k.onto H (leaves H x₀ l₀)) ks = _
      rw [hon, ea, assoc]
    · rw [assoc]; exact id
    · rw [assoc]; exact ie
    · rw [assoc]; exact il

/-- **A fold of spans whose claims are shown or left is one.** -/
theorem fold_closed (nb : ¬ Book.Broken H Q) {By : Dg → Prop} {inst pre : Dg} {ks : List Kid} (ne : ks ≠ []) (hk : Kids H Q pre zeroAc ks)
    (fit : countsFit ks = true) (all : ∀ k ∈ ks, ClosedBy H Q By inst k.pre k.post k.outs) : ClosedBy H Q By inst pre (endRoot pre ks) (endAc H zeroAc ks).words := by
  have z : leaves H {} [] = zeroAc := by simp [leaves, kept, Ac.after, zeroAc, chain, chainFrom, inBlocks, outBlocks, w64]
  obtain ⟨ps, l, len, count, lk, lr, ea, id, ie, il, ib, ik⟩ := kids_closed nb ks pre {} [] trivial trivial rfl (fun _ m => absurd m List.not_mem_nil) trivial (by rw [z]; exact hk) all
  rw [z, Left.zero_add] at ea
  rw [Left.zero_add] at id ie il
  have nep : ps ≠ [] := fun e => ne (List.eq_nil_of_length_eq_zero (by rw [e] at len; exact Nat.eq_zero_of_le_zero len))
  have bound : (total ps).acts < 2 ^ 64 := by rw [count]; exact of_decide_eq_true fit
  exact ⟨ps, total ps, l, ⟨nep, lk, lr, rfl, bound⟩, ⟨id, ie⟩, il, ib, ik, by rw [ea]; rfl⟩

/-- Some claims `m` of those that `l` left are shown now: together they are marks of the same claims. -/
theorem marks_join : ∀ (l m : List (Dg × Bool)), m.map (·.1) = kept l →
    ∃ j : List (Dg × Bool), j.map (·.1) = l.map (·.1) ∧ kept j = kept m ∧ ∀ y, (y, true) ∈ j → (y, true) ∈ l ∨ (y, true) ∈ m
  | [], [], _ => ⟨[], rfl, rfl, fun _ h => .inl h⟩
  | [], _ :: _, e => by cases e
  | (y, true) :: l, m, e => by
    obtain ⟨j, h₁, h₂, h₃⟩ := marks_join l m e
    refine ⟨(y, true) :: j, congrArg (y :: ·) h₁, h₂, fun z h => ?_⟩
    rcases List.mem_cons.1 h with h | h
    · exact .inl (h ▸ List.mem_cons_self)
    · exact (h₃ z h).imp (List.mem_cons_of_mem _) id
  | (y, false) :: l, [], e => by cases e
  | (y, false) :: l, (w, b) :: m, e => by
    simp only [List.map_cons, kept, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨j, h₁, h₂, h₃⟩ := marks_join l m e
    refine ⟨(w, b) :: j, congrArg (w :: ·) h₁, ?_, fun z h => ?_⟩
    · cases b
      · exact congrArg (w :: ·) h₂
      · exact h₂
    · rcases List.mem_cons.1 h with h | h
      · exact .inr (h ▸ List.mem_cons_self)
      · exact (h₃ z h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- **A closing over a span whose claims are shown or left is one**, with any additional discharged claims removed from the remaining chain. -/
theorem closing_closed (nb : ¬ Book.Broken H Q) {C : SRec → Prop} {mem : Heap} {pre inst keys left : Dg} {r : Word} (run : ClosingRun H Q C mem pre inst keys r left) {By : Dg → Prop}
    (child : ClosedBy H Q By inst (kidAt mem 0).pre (kidAt mem 0).post (kidAt mem 0).outs) (one : ∀ y, ByOne H Q C mem inst keys y → By y)
    (pair_ : ∀ y₀ y₁, PairedWith H Q C mem inst y₀ y₁ → By y₀)
    (some_ : ∀ x x', Stretch H Q C mem inst keys x x' → ∃ m : List Dg, ChainIn H Q x m ∧ chainFrom H x m = x' ∧ ∀ y ∈ m, By y) :
    ClosedBy H Q By inst pre (recAt mem (mem r).1) ((List.range 13).map (spineWord mem (mem r).2)) := by
  obtain ⟨ps, x, l, step, xin, xl, xb, xk, xo⟩ := child
  have o := xo.symm
  simp only [Kid.outs, Ac.words, List.cons.injEq] at o
  obtain ⟨o0, o⟩ := o
  obtain ⟨o1, o⟩ := List.append_inj o rfl
  obtain ⟨o2, o3⟩ := List.append_inj o rfl
  obtain ⟨m, by_, hc, e, hk, out⟩ := run.walked.walked one pair_ some_
  have ec : m.map (·.1) = kept l := chain_eq nb hc xk (e.trans (dg_of_words o1).symm)
  obtain ⟨j, j1, j2, j3⟩ := marks_join l m ec
  refine ⟨ps, x, j, ?_, xin, j1.trans xl, fun y h => (j3 y h).elim (xb y) (by_ y), by rw [j2]; exact hk, ?_⟩
  · rw [run.post, ← run.starts]; exact step
  · rw [run.outs, ← o0, ← dg_of_words o2, ← dg_of_words o3, out, j2]
    simp [chain]

/-! ## What a proof says -/

/-- The outputs of the statement `b`. -/
def saidOuts (H : Comp) (b : Said) : List Word := b.n :: (b.claims.words ++ ((chain H (inBlocks b.ds)).words ++ (chain H (outBlocks b.es)).words))

/-- **The claim `y` of the ledger `inst` is the leg `g` of a ledger inside it** that did what `b` says and left nothing to be claimed: they fit as L1 has it (`LegFits`), and the account's key is that of a ledger whose
proofs are under the keys `b.under`. -/
structure Inside (H : Comp) (Q : Asked) (inst y : Dg) (g : ChildLeg) (program : Dg) (b : Said) : Prop where
  nothing : b.claims = Dg.zero
  entered : ChainIn H Q Dg.zero (inBlocks b.ds)
  exited : ChainIn H Q Dg.zero (outBlocks b.es)
  fits : LegFits H id inst g b
  leg : y = chain H (g.blocks H (ledgerVk H program) inst b)
  asked : ChainIn H Q Dg.zero (g.blocks H (ledgerVk H program) inst b)

/-- How a claim is shown, when `P` holds of the statements of proofs and `ev` verifies
execution stretches registered under `Joined`. -/
def ShownBy {E : Type} (H : Comp) (Q : Asked) (ev : Dg → Backend E) (Says : Dg → (Nat → Word) → Prop)
    (P : Dg → Dg → Dg → List Word → Prop) (inst y : Dg) : Prop :=
  Shown_ H Q Says inst y ∨ ExecutionHeld H Q (ev inst) inst y ∨
    ∃ g program b, Inside H Q inst y g program b ∧ P b.inst b.pre b.post (saidOuts H b)

theorem ShownBy.mono {E : Type} {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop}
    {P P' : Dg → Dg → Dg → List Word → Prop} (h : ∀ i p q o, P i p q o → P' i p q o) {inst y : Dg}
    (s : ShownBy H Q ev Says P inst y) : ShownBy H Q ev Says P' inst y :=
  s.imp id fun rest => rest.imp id fun ⟨g, program, b, i, p⟩ => ⟨g, program, b, i, h _ _ _ _ p⟩

/-- **What a proof says**, by the words of its statement: the step book runs from `pre` to `post`, and each claim of the run is left, or shown by a proof of a program or of orders, or shown as execution evidence under `ev`, or is the leg of a ledger inside, of
whose statement the same holds. It is the least relation of which that is true. -/
def Runs {E : Type} (H : Comp) (Q : Asked) (ev : Dg → Backend E) (Says : Dg → (Nat → Word) → Prop)
    (inst pre post : Dg) (outs : List Word) : Prop :=
  ∀ P : Dg → Dg → Dg → List Word → Prop, (∀ i p q o, ClosedBy H Q (ShownBy H Q ev Says P i) i p q o → P i p q o) → P inst pre post outs

variable {E : Type} {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop}

theorem Runs.fold {inst pre post : Dg} {outs : List Word} (h : ClosedBy H Q (ShownBy H Q ev Says (Runs H Q ev Says) inst) inst pre post outs) :
    Runs H Q ev Says inst pre post outs :=
  fun P hP => hP _ _ _ _ (h.mono fun _ s => s.mono fun _ _ _ _ r => r P hP)

theorem Runs.unfold {inst pre post : Dg} {outs : List Word} (h : Runs H Q ev Says inst pre post outs) :
    ClosedBy H Q (ShownBy H Q ev Says (Runs H Q ev Says) inst) inst pre post outs :=
  h (fun i p q o => ClosedBy H Q (ShownBy H Q ev Says (Runs H Q ev Says) i) i p q o) fun _ _ _ _ c => c.mono fun _ s => s.mono fun _ _ _ _ r => Runs.fold r

/-- **What a proof says of the claims that it does not leave**: the span it states has a mark on each of its claims, and each claim marked as shown is shown (`ShownBy`): by a proof of a
program or of orders, by a joined execution proof, or as the leg of a ledger inside of whose statement the same holds. It is `Runs.unfold` read at the marks, and it is where `ShownBy` comes from: of a tree of runs,
by `tree_runs`. -/
theorem Runs.shown {inst pre post : Dg} {outs : List Word} (h : Runs H Q ev Says inst pre post outs) :
    ∃ (ps : List Part) (x : Left) (l : List (Dg × Bool)), Linked H Q inst pre ps ∧ lastRoot pre ps = post ∧ total ps = x ∧ l.map (·.1) = x.claims ∧
      ∀ y, (y, true) ∈ l → ShownBy H Q ev Says (Runs H Q ev Says) inst y := by
  obtain ⟨ps, x, l, ⟨_, lk, lr, tot, _⟩, _, e, by_, _, _⟩ := h.unfold
  exact ⟨ps, x, l, lk, lr, tot, e, by_⟩

/-! ## A tree of proofs -/

variable {sponge : SpongeRel}

/-- **A tree of proofs under the keys `ns`**, as what its root states: of a batch; of a run of a fold's book, or of a root's, which is the fold of one with its keys in the program, over children of which each is such a tree; or of a run of the closing's book, of either form, over such a child, where what the
proofs of programs, orders and executions state is so (`Says`), and each proof of a ledger inside that it took in is such a tree again. -/
inductive Proofs (H : Comp) (Q : Asked) (Says : Dg → (Nat → Word) → Prop) (sponge : SpongeRel) (ns : List Dg) : Dg → Dg → Dg → List Word → Prop
  | batch (mem : Heap) (r : SRec) : BookSem solanaSquaredStepBook mem sponge r → r.region = 0#64 → r.status = 0#64 →
      Proofs H Q Says sponge ns (dgAt r.carry 4) (dgAt r.carry 0) (recAt mem (mem r.ret).1) ((List.range 13).map (spineWord mem (mem r.ret).2))
  | fold (fixed : Option Dg) (n : Nat) (mem : Heap) (r : SRec) : 0 < n → BookSem (foldBook fixed n) mem sponge r → r.region = BitVec.ofNat 64 Fold.entryId → r.status = 0#64 →
      n * actsBound < 2 ^ 64 →
      (∀ i < n, Proofs H Q Says sponge ns (dgAt r.carry 4) (kidAt mem i).pre (kidAt mem i).post (kidAt mem i).outs) →
      Proofs H Q Says sponge ns (dgAt r.carry 4) (dgAt r.carry 0) (recAt mem (mem r.ret).1) ((List.range 13).map (spineWord mem (mem r.ret).2))
  | closing (fixed : Option Dg) (mem : Heap) (r : SRec) : BookSem (closingBookOf fixed) mem sponge r → r.region = BitVec.ofNat 64 entryId → r.status = 0#64 → keysOf fixed r.carry = chain H ns →
      Proofs H Q Says sponge ns (dgAt r.carry 4) (kidAt mem 0).pre (kidAt mem 0).post (kidAt mem 0).outs →
      (∀ base name, Checked (BookSem (closingBookOf fixed) mem sponge) mem base name → Says name (outOf mem base)) →
      (∀ g program ds es l base j, Below H Q (BookSem (closingBookOf fixed) mem sponge) mem (dgAt r.carry 4) (chain H ns) (chain H (g.blocks H (ledgerVk H program) (dgAt r.carry 4) (saidAt mem (chain H ns) base j ds es)))
          g program ds es l base j →
        Proofs H Q Says sponge ns (saidAt mem (chain H ns) base j ds es).inst (saidAt mem (chain H ns) base j ds es).pre (saidAt mem (chain H ns) base j ds es).post
          (saidOuts H (saidAt mem (chain H ns) base j ds es))) →
      Proofs H Q Says sponge ns (dgAt r.carry 4) (dgAt r.carry 0) (recAt mem (mem r.ret).1) ((List.range 13).map (spineWord mem (mem r.ret).2))

/-- **A tree of proofs says that every ledger in it ran**, whatever its shape and depth, unless two blocks that were hashed collide.
`signed`: what a proof under the third key states is that orders were signed (`ordersBook_semantics`).
`righted`: what one under the fourth states is that rights moved rightly (`rightsBook_semantics`).
`joined`: what each registered execution descriptor at slot 6 or 7 states (`Joined`). -/
theorem tree_runs (hs : IsComp H Q sponge) (nb : ¬ Book.Broken H Q) {ns : List Dg} (hns : ChainIn H Q Dg.zero ns)
    (signed : ∀ name, ns[ordersKey]? = some name → ∀ S, Says name S → OrdersSay H Q S)
    (righted : ∀ name, ns[rightsKey]? = some name → ∀ S, Says name S → RightsSay H Q S)
    (joined : Joined H Q ev Says ns)
    {inst pre post : Dg} {outs : List Word} (t : Proofs H Q Says sponge ns inst pre post outs) :
    Runs H Q ev Says inst pre post outs := by
  induction t with
  | batch mem r sem entry ok => exact .fold (run_closed (checkedBatch_of_step_semantics hs sem entry ok))
  | fold fixed n mem r hn hder hreg hst cap _ ih =>
    have run := foldBook_run hs fixed n mem r hder hreg hst
    rw [run.post, run.outs]
    refine .fold (fold_closed nb (fun e => ?_) run.linked (fold_counts_fit run cap) fun k hk => ?_)
    · have := congrArg List.length e
      simp at this
      omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
      exact (ih i (List.mem_range.mp hi)).unfold
  | closing fixed mem r hder hreg hst hkeys _ sound _ ih below =>
    obtain ⟨left, run⟩ := closingBookOf_run hs fixed mem r hder hreg hst
    rw [hkeys] at run
    refine .fold (closing_closed nb run ih.unfold (fun y h => ?_) (fun _ _ hp => .inl (hp.shown sound)) fun x x' h => ?_)
    · rcases h with h | ⟨g, program, ds, es, l, base, j, b⟩
      · exact .inl (h.shown sound)
      · refine .inr (.inr ⟨g, program, _, ⟨b.nothing, b.entered.2, b.exited.2, b.fits, b.leg, b.asked⟩, below g program ds es l base j (b.leg ▸ b)⟩)
    · obtain ⟨m, h₁, h₂, h₃⟩ := h.shown nb sound hns signed righted joined
      exact ⟨m, h₁, h₂, fun y hy => (h₃ y hy).elim .inl (fun e => .inr (.inl e))⟩

/-! ## What it means for the ledgers -/

open Classical in
/-- **The verifiers that a proof stands for which leaves nothing**: those of `provenBackend`, execution evidence from `ev`, and a leg of a ledger inside that ran so (`Runs`), took in and paid what the leg's transaction names, and left
nothing to be claimed. -/
noncomputable def insideBackend (H : Comp) (Q : Asked) (ev : Dg → Backend E) (Says : Dg → (Nat → Word) → Prop) (inst : Dg) : Backend E where
  builtin := (ev inst).builtin
  bytecode := (ev inst).bytecode
  ordered := (ev inst).ordered
  stuck := (ev inst).stuck
  leg vk st _ := (provenBackend H Q Says inst).leg vk st () ||
    decide (∃ y g program b, Inside H Q inst y g program b ∧ vk = wide (ledgerVk H program g.code) ∧ st = g.states H b ∧ Runs H Q ev Says b.inst b.pre b.post (saidOuts H b))
  handover vk u key n next _ := (provenBackend H Q Says inst).handover vk u key n next ()
  floor _ _ _ := false

theorem insideBackend_sigs [Nonempty E] (inst : Dg) : TakesSigs H Q (insideBackend H Q ev Says inst) inst where
  leg tx key com d0 a d1 before vk nonce slot u ps path small still h :=
    let ⟨_, ok⟩ := (provenBackend_sigs Says inst).leg tx key com d0 a d1 before vk nonce slot u ps path small still h
    ⟨Classical.choice ‹Nonempty E›, by show (_ || _) = true; rw [ok]; rfl⟩
  change vk key next n ps path small asked h :=
    let ⟨_, ok⟩ := (provenBackend_sigs Says inst).change vk key next n ps path small asked h
    ⟨Classical.choice ‹Nonempty E›, ok⟩

open Classical in
/-- A claim that is shown holds for those verifiers. -/
theorem ShownBy.held [Nonempty E] {inst y : Dg} (h : ShownBy H Q ev Says (Runs H Q ev Says) inst y) :
    Held H Q (insideBackend H Q ev Says inst) inst y := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  rcases h with h | h | ⟨g, program, b, i, r⟩
  · refine h.held fun tx key com d0 a d1 before vk nonce slot pr => ?_
    obtain ⟨_, ok⟩ := provenBackend_proofs Says inst tx key com d0 a d1 before vk nonce slot pr
    exact ⟨e₀, by show (_ || _) = true; rw [ok]; rfl⟩
  · exact (h.of_same_exec (be' := insideBackend H Q ev Says inst) rfl rfl rfl rfl).held
  · refine ⟨_, .leg (g.tx H b) g.key b.post g.gain 0#64 0#64 b.pre (ledgerVk H program g.code) g.nonce g.slot e₀ ?_, i.asked, i.leg.symm⟩
    show (_ || decide _) = true
    rw [decide_eq_true ⟨y, g, program, b, i, rfl, rfl, r⟩, Bool.or_true]

/-- **One proof settles a ledger's batches with all that the ledgers inside it did.** Its receiver compares the outputs, in which the digest of the claims is that of nothing, with `n` actions, the entries `ds` that it made and
the exits `es` that it is asked to pay. Then `n` actions of the kernel take the state under `pre` to one under `post`; each leg that they take of a ledger inside is of one that ran so itself, for which `insideBackend`
has this theorem again. Or the blocks are broken. -/
theorem runs_settle [Nonempty E] {cfg : Config} (bc : BookCfg H Q cfg) {inst pre post : Dg} {n : Word} {ds es : List Crossing} (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es))
    (h : Runs H Q ev Says inst pre post (n :: (Dg.zero.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = pre) (nd : NextDeposits H Q cfg s.inbox ds) :
    Book.Broken H Q ∨ ∃ (acts : List (Action E)) (s' : L2State), applyAll cfg (insideBackend H Q ev Says inst) s acts = some s' ∧ Good s' ∧ StateIn H Q s' ∧ RootIn H Q s' ∧
      rootOf H s' = post ∧ acts.length < 2 ^ 64 ∧ acts.length = n.toNat ∧ w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => e.pays H :=
  closing_settles (cl := []) bc (insideBackend_sigs inst) (fun _ m => m.held) trivial (fun _ m => absurd m List.not_mem_nil) hd he h.unfold g w ri e nd

open Classical in
/-- **A leg of a ledger inside that those verifiers take under the key of a ledger is one that `provenBackend` takes, or the ledger's own**: it moves into its account what the ledger took in less what it paid, from the root that
the ledger was at to the one that it is at, and the ledger's own batch settles by `runs_settle` in any state under that root. -/
theorem inside_covered {inst : Dg} {vk : Digest} {st : LegStatement} {pr : E} (h : (insideBackend H Q ev Says inst).leg vk st pr = true) :
    (provenBackend H Q Says inst).leg vk st () = true ∨ ∃ g program b, vk = wide (ledgerVk H program g.code) ∧ st = g.states H b ∧ LegFits H id inst g b ∧ g.gain.toInt = total' b.ds - total' b.es ∧
      b.inst = chain H (childOf inst g.key) ∧ Runs H Q ev Says b.inst b.pre b.post (b.n :: (Dg.zero.words ++ ((chain H (inBlocks b.ds)).words ++ (chain H (outBlocks b.es)).words))) := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact .inl h
  · obtain ⟨_, g, program, b, i, e₁, e₂, r⟩ := of_decide_eq_true h
    refine .inr ⟨g, program, b, e₁, e₂, i.fits, i.fits.gain, i.fits.child, ?_⟩
    rw [← i.nothing]; exact r

/-! ## On L1 -/

/-- Lift an execution witness across a map on proof types. -/
def mapEvidence {P Q : Type} (f : P → Q) : PanZk.Zkvm.SolanaSquared.Evidence P → PanZk.Zkvm.SolanaSquared.Evidence Q
  | .builtin p => .builtin (f p)
  | .bytecode p => .bytecode (f p)
  | .ordered p => .ordered (f p)

/-- Combine a receiver backend `be` with an execution backend `ev` for joined stretches. -/
def withEv {P E : Type} (be : Backend P) (ev : Backend E) : Backend (P ⊕ E) where
  builtin st := Sum.elim (be.builtin st) (ev.builtin st)
  bytecode st := Sum.elim (be.bytecode st) (ev.bytecode st)
  ordered st := Sum.elim (be.ordered st) (ev.ordered st)
  leg vk st := Sum.elim (be.leg vk st) (fun _ => false)
  handover vk u k n next := Sum.elim (be.handover vk u k n next) (fun _ => false)
  floor f vk := Sum.elim (be.floor f vk) (fun _ => false)
  stuck r d := Sum.elim (be.stuck r d) (ev.stuck r d)

theorem Held.inl {P : Type} {be : Backend P} {eb : Backend E} {inst y : Dg} (h : Held H Q be inst y) :
    Held H Q (withEv be eb) inst y := by
  obtain ⟨l, m, c, q⟩ := h
  refine ⟨l, ?_, c, q⟩
  cases m with
  | leg tx key com d0 a d1 before vk nonce slot p h => exact .leg tx key com d0 a d1 before vk nonce slot (.inl p) h
  | consent vk key vk' n p hu h => exact .consent vk key vk' n (.inl p) hu h
  | floor f vk p h => exact .floor f vk (.inl p) h
  | stuck root k s n kind p h => exact .stuck root k s n kind (.inl p) h
  | evidence tx slot fee items e once hl ord h =>
    refine .evidence tx slot fee items (mapEvidence Sum.inl e) once hl ?_ ?_
    · cases e <;> simpa [OrderedAs, mapEvidence] using ord
    · cases e <;> simpa [PanZk.Zkvm.SolanaSquared.evidenceOk, withEv, mapEvidence] using h

theorem EvidenceHeld.inr {P : Type} {be : Backend P} {eb : Backend E} {inst y : Dg} (h : EvidenceHeld H Q eb inst y) :
    Held H Q (withEv be eb) inst y := by
  obtain ⟨tx, slot, fee, items, e, ok, hq, rfl⟩ := h
  refine Discharge.held (d := .evidence tx slot fee items (mapEvidence Sum.inr e)) ?_ ?_
  · cases e <;> simpa [Discharge.ok, orderedAs, PanZk.Zkvm.SolanaSquared.evidenceOk, withEv, mapEvidence] using ok
  · exact ⟨hq.claim, (fun _ _ _ _ _ heq => by cases heq), (fun _ _ _ _ _ heq => by cases heq; exact hq.items _ _ _ _ _ rfl)⟩

theorem ExecutionHeld.inr {P : Type} {be : Backend P} {eb : Backend E} {inst y : Dg} (h : ExecutionHeld H Q eb inst y) :
    Held H Q (withEv be eb) inst y := by
  rcases h with h | ⟨r, k, s, amount, p, ok, q, rfl⟩
  · exact h.inr
  · exact ⟨_, .stuck r k s amount kCall (.inr p) ok, q, rfl⟩

theorem TakesSigs.inl {P : Type} {be : Backend P} {eb : Backend E} {inst : Dg} (h : TakesSigs H Q be inst) :
    TakesSigs H Q (withEv be eb) inst where
  leg tx key com d0 a d1 before vk nonce slot u ps path small still o :=
    let ⟨p, ok⟩ := h.leg tx key com d0 a d1 before vk nonce slot u ps path small still o
    ⟨.inl p, ok⟩
  change vk key next n ps path small asked o :=
    let ⟨p, ok⟩ := h.change vk key next n ps path small asked o
    ⟨.inl p, ok⟩

open Classical in
/-- The verifiers `be`, and beside them the legs that `T` holds of. -/
noncomputable def withLegs {P : Type} (be : Backend P) (T : Digest → LegStatement → Prop) : Backend P := { be with leg := fun vk st p => be.leg vk st p || decide (T vk st) }

/-- What holds for `be` holds with more legs. -/
theorem Held.more {P : Type} {be : Backend P} (T : Digest → LegStatement → Prop) {inst y : Dg} (h : Held H Q be inst y) : Held H Q (withLegs be T) inst y := by
  obtain ⟨l, m, c, q⟩ := h
  refine ⟨l, ?_, c, q⟩
  cases m with
  | leg tx key com d0 a d1 before vk nonce slot p h => exact .leg tx key com d0 a d1 before vk nonce slot p (by show (_ || _) = true; rw [h]; rfl)
  | consent vk key vk' n p hu h => exact .consent vk key vk' n p hu h
  | floor f vk p h => exact .floor f vk p h
  | evidence tx slot fee l e once hl ord h => exact .evidence tx slot fee l e once hl ord h
  | stuck root k s n kind p h => exact .stuck root k s n kind p h

/-- **What a root shows L1 of a leg**: that a proof of a program shows it, or that it is of a ledger inside, which ran so itself. -/
def Shows {E : Type} (H : Comp) (Q : Asked) (ev : Dg → Backend E) (Says : Dg → (Nat → Word) → Prop) (inst : Dg) (vk : Digest) (st : LegStatement) : Prop :=
  (∃ (tx key com : Dg) (d0 a d1 : Word) (before v : Dg) (nonce slot : Word), vk = wide v ∧ st = legSt tx key com d0 a d1 before nonce slot ∧ Proven H Q Says inst tx v key before com d0 a d1 nonce slot) ∨
    ∃ y g program b, Inside H Q inst y g program b ∧ vk = wide (ledgerVk H program g.code) ∧ st = g.states H b ∧ Runs H Q ev Says b.inst b.pre b.post (saidOuts H b)

open Classical in
theorem ShownBy.more {P : Type} [Nonempty P] {be : Backend P} {inst y : Dg} (h : ShownBy H Q ev Says (Runs H Q ev Says) inst y) :
    Held H Q (withLegs (withEv be (ev inst)) (Shows H Q ev Says inst)) inst y := by
  obtain ⟨p⟩ := ‹Nonempty P›
  rcases h with ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, e, c, pr⟩ | hev | ⟨g, program, b, i, r⟩
  · refine ⟨_, .leg tx key com d0 a d1 before vk nonce slot (.inl p) ?_, c, e.symm⟩
    show (_ || decide _) = true
    rw [decide_eq_true (.inl ⟨tx, key, com, d0, a, d1, before, vk, nonce, slot, rfl, rfl, pr⟩), Bool.or_true]
  · exact Held.more _ hev.inr
  · refine ⟨_, .leg (g.tx H b) g.key b.post g.gain 0#64 0#64 b.pre (ledgerVk H program g.code) g.nonce g.slot (.inl p) ?_, i.asked, i.leg.symm⟩
    show (_ || decide _) = true
    rw [decide_eq_true (.inr ⟨y, g, program, b, i, rfl, rfl, r⟩), Bool.or_true]

theorem TakesSigs.more {P : Type} {be : Backend P} (T : Digest → LegStatement → Prop) {inst : Dg} (h : TakesSigs H Q be inst) : TakesSigs H Q (withLegs be T) inst where
  leg tx key com d0 a d1 before vk nonce slot u ps path small still o :=
    let ⟨p, ok⟩ := h.leg tx key com d0 a d1 before vk nonce slot u ps path small still o
    ⟨p, by show (_ || _) = true; rw [ok]; rfl⟩
  change := h.change

/-- Flattening a traversal of a span accounts for all its actions and exits, in order. -/
theorem passes_totals {P : Type} {cfg : Config} {be : Backend P} :
    ∀ {ps : List Part} {as : List (List (Action P))} {s t : L2State}, Passes H cfg be s ps as t →
      as.flatten.length = (total ps).acts ∧ as.flatten.flatMap exitsOf = (total ps).exits.map fun e => e.pays H
  | [], [], _, _, _ => ⟨rfl, rfl⟩
  | p :: ps, a :: as, _, _, h => by
    obtain ⟨_, _, _, _, len, ex, rest⟩ := h
    obtain ⟨n, e⟩ := passes_totals rest
    simp only [List.flatten_cons, List.length_append, List.flatMap_append, len, ex, n, e, total, Left.add, List.map_append, and_true]
  | [], _ :: _, _, _, h => False.elim h
  | _ :: _, [], _, _, h => False.elim h

/-- A traversal cannot omit the actions of a nonempty part. -/
#tooth tooth_span_no_shortcut : ∀ {P : Type} {cfg : Config} {be : Backend P} {s t : L2State} {ps : List Part} {as : List (List (Action P))},
    as.flatten.length < (total ps).acts → ¬ Passes H cfg be s ps as t := by
  intro P cfg be s t ps as short h
  exact (Nat.ne_of_lt short) (passes_totals h).1

/-- **A root settles on L1 along its linked span.** The batches come from the closed proof. For any
opening of that proof, one traversal through its intermediate roots supplies the entire settlement,
including the exact action count and the exits paid. -/
theorem root_settles_on_l1 {M : Type} {cfg : Config} (bc : BookCfg H Q cfg) (N : Native M) {state inst pre post claims : Dg} {outs : List Word} (runs : Runs H Q ev Says inst pre post outs)
    {acts : Word} {ds es : List Crossing} (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es)) {cs : List (Call M)} (hq : Hashing H Q N inst cs) {quorum : Nat} {signers : List Nat}
    (moved : movesL1 H state pre outs acts claims ds es quorum signers (established H N inst Dg.zero cs))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = state) (nd : NextDeposits H Q cfg s.inbox ds) :
    Book.Broken H Q ∨
      (∃ ps, ClosedAlong H Q (ShownBy H Q ev Says (Runs H Q ev Says) inst) inst pre post outs ps) ∧
      ∀ ps, ClosedAlong H Q (ShownBy H Q ev Says (Runs H Q ev Says) inst) inst pre post outs ps →
        (total ps).deposits = ds ∧ (total ps).exits = es ∧
        ∃ (as : List (List (Action (Seen M ⊕ E)))) (s' : L2State),
          Passes H cfg (withLegs (withEv (l1Backend H Q N inst) (ev inst)) (Shows H Q ev Says inst)) s ps as s' ∧
          applyAll cfg (withLegs (withEv (l1Backend H Q N inst) (ev inst)) (Shows H Q ev Says inst)) s as.flatten = some s' ∧ Good s' ∧ rootOf H s' = post ∧
          as.flatten.length < 2 ^ 64 ∧ as.flatten.length = acts.toNat ∧ w64 as.flatten.length = acts ∧
          as.flatten.flatMap exitsOf = es.map fun e => e.pays H := by
  haveI : Nonempty (Seen M) := ⟨.oneTime default []⟩
  haveI : Nonempty (Seen M ⊕ E) := ⟨.inl (.oneTime default [])⟩
  by_cases nb : Book.Broken H Q
  · exact .inl nb
  obtain ⟨at_, rfl, settled⟩ := moved
  have sigs := TakesSigs.more (Shows H Q ev Says inst) (TakesSigs.inl (eb := ev inst) (l1Backend_sigs (H := H) (Q := Q) N inst))
  refine .inr ⟨runs.unfold, fun ps along => ?_⟩
  · -- The claims that are left are those that L1 established.
    have cl : ∃ l : List Dg, chain H l = claims ∧ ChainIn H Q Dg.zero l ∧
        ∀ y ∈ l, Held H Q (withLegs (withEv (l1Backend H Q N inst) (ev inst)) (Shows H Q ev Says inst)) inst y := by
      rcases settled.2 with z | a
      · exact ⟨[], z.symm, trivial, fun _ m => absurd m List.not_mem_nil⟩
      · obtain ⟨bundle, f, _, q⟩ := established_eq a
        refine ⟨_, q.symm, (hq _ f).2, fun y m => ?_⟩
        obtain ⟨d, hd', rfl⟩ := List.mem_map.1 m
        exact Held.more _ (Held.inl (Discharge.held (List.all_eq_true.1 (found_ok f) d hd') ((hq _ f).1 d hd')))
    obtain ⟨l, rfl, hc, held⟩ := cl
    obtain ⟨_, lk, last, ed, ee, bound, count, enc, all⟩ := along.compared nb (fun _ m => m.more) hc held hd he
    obtain ⟨as, s', pass, run, g', e'⟩ := span_passes nb bc sigs lk all g w ri (e.trans at_) (by rw [ed]; exact nd)
    obtain ⟨len, ex⟩ := passes_totals pass
    exact ⟨ed, ee, as, s', pass, run, g', e'.trans last, by rw [len]; exact bound, len.trans count, by rw [len, enc], by rw [ex, ee]⟩

#assert_std_axioms child_count_bound fold_counts_fit link_spans passes_totals ClosedAlong.singleton run_closed kids_closed fold_closed marks_join closing_closed Runs.fold Runs.unfold Runs.shown tree_runs insideBackend_sigs ShownBy.held runs_settle inside_covered Held.inl EvidenceHeld.inr ExecutionHeld.inr TakesSigs.inl Held.more ShownBy.more TakesSigs.more root_settles_on_l1

end PanZk.Zkvm.SolanaSquared.Closing

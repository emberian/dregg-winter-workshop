-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CustodySpanSettlement

/-!
# Open a claimed Step, down to the account write

The header rows record the roots and crossings, but neither the action count nor
the claims. Compare every archived Step return and the concatenated return with
the full opening, keeping the natural count. A leg claim on such a run locates
an unsigned region 8 between a prefix of that run and its continuation. Its
port change and account-tree write use the key and terms in the claim.
-/

namespace SolanaLift.Vault.Settle.CustodyHeader.Inner.Claimed

open PanZk.Zkvm PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book hiding Row

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sp : SpongeRel}

/-- A Step or Closing entry and the heap on which it ran. -/
structure Entry where
  mem : Heap
  r : SRec

def Entry.post (e : Entry) := recAt e.mem (e.mem e.r.ret).1

def Entry.words (e : Entry) :=
  (List.range 13).map (SemVmState.spineWord e.mem (e.mem e.r.ret).2)

def Entry.matchesStep (e : Entry) (H : Comp) (inst pre post : Dg) (x : Left) : Bool :=
  decide (e.r.region = 0#64 ∧ e.r.status = 0#64 ∧ dgAt e.r.carry 0 = pre ∧
    dgAt e.r.carry 4 = inst ∧ e.post = post ∧ x.acts < 2^64 ∧
    e.words = (zeroAc.after H x).words)

variable {e : Entry} {inst pre post : Dg} {x : Left}

/-- Use both count bounds. In particular, matching the claims and the low
64 bits of an action count is insufficient. -/
theorem Entry.opened (hs : IsComp H Q sp) (nb : ¬ Broken H Q)
    (sem : BookSem solanaSquaredStepBook e.mem sp e.r)
    (ok : e.matchesStep H inst pre post x = true) (seen : zeroAc.In H Q x) :
    BookStep H Q pre inst post x ∧ x.acts < 2^64 := by
  obtain ⟨reg, status, start, key, last, small, outputs⟩ := of_decide_eq_true ok
  have child := Closing.checkedBatch_of_step_semantics hs sem reg status
  change Closing.CheckedBatch H Q _ _ e.post e.words at child
  rw [start, key, last, outputs] at child
  obtain ⟨y, step, inside, words, bound⟩ := child.opening
  have count : 0#64 + w64 y.acts = 0#64 + w64 x.acts := congrArg (fun ws => ws.getD 0 0#64) words
  have cl : chain H y.claims = chain H x.claims := congrArg (fun ws => dgAt ws 1) words
  have dp : chain H (inBlocks y.deposits) = chain H (inBlocks x.deposits) :=
    congrArg (fun ws => dgAt ws 5) words
  have ex : chain H (outBlocks y.exits) = chain H (outBlocks x.exits) :=
    congrArg (fun ws => dgAt ws 9) words
  have claims := chain_eq nb inside.claims seen.claims cl
  have dep := inBlocks_inj (chain_eq nb inside.deposits seen.deposits dp)
  have exits := outBlocks_inj (chain_eq nb inside.exits seen.exits ex)
  have acts : y.acts = x.acts := by
    simp only [BitVec.zero_add] at count
    rw [← w64_toNat bound, count, w64_toNat small]
  have same : y = x := by
    cases y; cases x
    simp only at claims dep exits acts
    simp only [claims, dep, exits, acts]
  exact ⟨same ▸ step, small⟩

/-- Compare one archive entry per physical header, from its own preceding
root. There is no truncation to the shorter of the two lists. -/
def replay (H : Comp) (inst : Dg) : Dg → List Entry → List Part → Bool
  | _, [], [] => true
  | root, leaf :: leaves, p :: ps =>
    leaf.matchesStep H inst root p.post p.left && replay H inst p.post leaves ps
  | _, _, _ => false

theorem linked (hs : IsComp H Q sp) (nb : ¬ Broken H Q) {ps : List Part} {leaves : List Entry}
    (history : replay H inst pre leaves ps = true)
    (runs : ∀ leaf ∈ leaves, BookSem solanaSquaredStepBook leaf.mem sp leaf.r)
    (seen : ∀ p ∈ ps, zeroAc.In H Q p.left) : Linked H Q inst pre ps ∧ leaves.length = ps.length := by
  induction ps generalizing pre leaves with
  | nil => cases leaves <;> simp_all only [replay, Bool.false_eq_true, Linked, List.length_nil, and_self]
  | cons p ps ih =>
    cases leaves with
    | nil => cases history
    | cons leaf leaves =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp history
      obtain ⟨rest, len⟩ := ih tail (fun l m => runs l (List.mem_cons_of_mem _ m))
        (fun b m => seen b (List.mem_cons_of_mem _ m))
      exact ⟨⟨(Entry.opened hs nb (runs leaf List.mem_cons_self) head (seen p List.mem_cons_self)).1,
        rest⟩, congrArg Nat.succ len⟩

#tooth reject_wrap : ∀ (e : Entry) (H : Comp) (i a b : Dg) (x : Left), 2^64 ≤ x.acts →
    e.matchesStep H i a b x = false := by
  intro e H i a b x huge
  simp [Entry.matchesStep, Nat.not_lt.mpr huge]

#tooth missing_header : ∀ (H : Comp) (i pre : Dg) (p : Part) (ps : List Part),
    replay H i pre [] (p :: ps) = false := by
  intros; rfl

/-- All eight blocks of a Step leg. -/
structure Credit where
  tx : Dg
  key : Dg
  com : Dg
  cash : Word
  asset : Word
  tokens : Word
  prior : Dg
  vk : Dg
  inst : Dg
  nonce : Word
  slot : Word

def Credit.blocks (g : Credit) :=
  legOf g.tx g.key g.com g.cash g.asset g.tokens g.prior g.vk g.inst g.nonce g.slot

def Credit.write (g : Credit) (H : Comp) (Q : Asked) (c d : Cx) : Prop :=
  c.tx = g.tx ∧ c.inst = g.inst ∧ c.slot = g.slot ∧
  ∃ m fl p q, MayBe m.b g.nonce ∧ g.nonce + 1#64 ≠ 0#64 ∧ PortAdd p g.cash g.asset g.tokens q ∧
    ChainIn H Q Dg.zero [g.key, g.vk, m, fl, g.prior, p] ∧
    ChainIn H Q Dg.zero [g.key, g.vk, ⟨m.a, g.nonce + 1#64, m.c, m.d⟩, fl, g.com, q] ∧
    Put H Q (slotOf g.key) (chain H [g.key, g.vk, m, fl, g.prior, p])
      (chain H [g.key, g.vk, ⟨m.a, g.nonce + 1#64, m.c, m.d⟩, fl, g.com, q]) c.acc d.acc

variable {g : Credit}

/-- A leg digest cannot be a bounce, a floor, a handover, a signed
leg (which leaves no claim), or execution evidence. -/
theorem credit_step (nb : ¬ Broken H Q) (asked : ChainIn H Q Dg.zero g.blocks)
    {k : Nat} {c d : Cx} (step : Step H Q k c x d) (hit : chain H g.blocks ∈ x.claims) :
    k = 8 ∧ x.claims = [chain H g.blocks] ∧ g.write H Q c d := by
  have leg : LegIn H Q g.tx (chain H g.blocks) :=
    ⟨_, _, _, _, _, _, _, _, _, _, rfl, asked⟩
  have diff : Other H Q (chain H g.blocks) → False := fun h => h.no_leg nb leg
  cases step with
  | bounce _ _ _ _ _ _ _ _ _ _ _ _ _ hs =>
    exact False.elim (diff ⟨_, _, List.mem_singleton.1 hit, hs.2.2.2.1, by simp⟩)
  | create _ _ _ _ _ _ floored _ _ _ _ _ _ _ _ _ _ _ _ hf =>
    cases floored
    · cases hit
    · apply False.elim; apply diff; rw [List.mem_singleton.1 hit]; exact .of_two hf (by decide)
  | upgrade _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hf =>
    apply False.elim; apply diff
    rcases List.mem_append.1 hit with hit | hit
    · split at hit
      · cases hit
      · rw [List.mem_singleton.1 hit]; exact .of_two hc (by decide)
    · split at hit
      · rw [List.mem_singleton.1 hit]; exact .of_two hf (by decide)
      · cases hit
  | finish _ _ _ _ _ _ _ _ _ _ _ _ _ he =>
    split at hit
    · exact False.elim (diff ⟨_, _, List.mem_singleton.1 hit, he, by simp [evEnd]⟩)
    · cases hit
  | leg c k vk m fl cm pt cm' pt' acc' d0 a d1 _ _ _ signed _ n turn _ room moved _ _ old new put u good hl _ _ _ =>
    cases signed
    · obtain rfl := good.claimed rfl
      simp only [Bool.false_eq_true, ite_false, List.mem_singleton] at hit
      refine ⟨rfl, by rw [hit]; rfl, ?_⟩
      have eq := chain_eq nb asked hl hit
      simp only [Credit.blocks, legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq,
        Dg.mk.injEq, true_and, and_true] at eq
      obtain ⟨tx, key, com, ⟨cash, asset, tokens⟩, prior, vk', inst, nonce, slot⟩ := eq
      unfold Credit.write
      rw [tx, key, com, cash, asset, tokens, prior, vk', inst, nonce, slot]
      exact ⟨rfl, rfl, rfl, m, fl, pt, pt', turn, room, moved, old, new, put⟩
    · simp at hit
  | _ => cases hit

/-- A finite prefix of the same run, including all of its claims. -/
inductive Prefix (H : Comp) (Q : Asked) : Cx → Left → Cx → Prop
  | here (c) : Prefix H Q c {} c
  | more {k c d t a b} (one : Step H Q k c a d) (rest : Prefix H Q d b t) :
      Prefix H Q c (a.add b) t

def Located (H : Comp) (Q : Asked) (g : Credit) (start : Cx) (x : Left) (post : Dg) : Prop :=
  ∃ c d l a b k, Prefix H Q start l c ∧ Step H Q 8 c a d ∧ a.claims = [chain H g.blocks] ∧
    g.write H Q c d ∧ Run H Q k d b post ∧ x = l.add (a.add b)

theorem locate (nb : ¬ Broken H Q) (asked : ChainIn H Q Dg.zero g.blocks)
    {k : Nat} {start : Cx} (run : Run H Q k start x post) (hit : chain H g.blocks ∈ x.claims) :
    Located H Q g start x post := by
  induction run with
  | halt => cases hit
  | more one rest ih =>
    rcases List.mem_append.1 hit with hit | hit
    · obtain ⟨rfl, claims, effect⟩ := credit_step nb asked one hit
      exact ⟨_, _, _, _, _, _, .here _, one, claims, effect, rest, (Left.zero_add _).symm⟩
    · obtain ⟨_, _, _, _, _, _, prior, step, claims, effect, tail, same⟩ := ih hit
      exact ⟨_, _, _, _, _, _, .more one prior, step, claims, effect, tail,
        by rw [same, Left.add_assoc]⟩

#assert_std_axioms Entry.opened linked reject_wrap missing_header credit_step locate

open PanZk.Zkvm.SolanaSquared.Fold

/-- Slot one is Closing, slots four and five are direct Steps. Compare
the actual entry records at both boundaries, including the four extra
key words of Closing. Require at least one claim. -/
def check (H : Comp) (mem : Heap) (fixed inst pre post : Dg)
    (ps : List Part) (leaf close : Entry) (claims : List Dg) : Bool :=
  leaf.matchesStep H inst pre post (total ps) &&
  decide (claims ≠ [] ∧ (total ps).claims = claims ∧ dgAt close.words 1 = Dg.zero ∧
    lastRoot pre ps = post ∧
    spanKidKey mem = 1#64 ∧ close.r.region = BitVec.ofNat 64 Closing.entryId ∧
    close.r.status = 0#64 ∧ dgAt close.r.carry 0 = pre ∧ dgAt close.r.carry 4 = inst ∧
    dgAt close.r.carry 8 = fixed ∧ close.post = post ∧
    close.words = spanChildOuts mem (spanKidBase mem) (spanKidKey mem) ∧
    (kidKey close.mem 0 = 4#64 ∨ kidKey close.mem 0 = 5#64) ∧
    leaf.words = (kidAt close.mem 0).outs ∧ (kidAt close.mem 0).claims = chain H claims)

def marks (ys : List Dg) := ys.map fun y => (y, true)

theorem none_left (ys : List Dg) : Closing.kept (marks ys) = [] := by
  induction ys with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Any opening of the walked claims and residual gives the same marks,
including duplicates at their original positions. -/
theorem exact_marks (nb : ¬ Broken H Q) {ys : List Dg} {l : List (Dg × Bool)}
    (expected : ChainIn H Q Dg.zero ys)
    (inputs : ChainIn H Q Dg.zero (l.map Prod.fst))
    (same : chain H (l.map Prod.fst) = chain H ys)
    (outputs : ChainIn H Q Dg.zero (Closing.kept l))
    (zero : chain H (Closing.kept l) = Dg.zero) : l = marks ys := by
  have all := chain_eq nb inputs expected same
  have empty : Closing.kept l = [] := chain_eq nb outputs (m := []) trivial zero
  subst ys
  clear expected inputs same outputs zero
  induction l with
  | nil => rfl
  | cons pair l ih =>
    obtain ⟨y, b⟩ := pair
    cases b
    · cases empty
    · exact congrArg ((y, true) :: ·) (ih empty)

variable {P : Permutation} {C : SRec → Prop} {mem : Heap} {fixed vault : Dg} {ret : Word}
  {ps : List Part} {leaves : List Entry} {leaf close : Entry} {ys : List Dg}

/-- The same thirteen output words and same endpoints at both boundaries.
The claim list here is the Step's, before the closing consumes it. -/
structure Joined (H : Comp) (Q : Asked) (sp : SpongeRel) (fixed inst pre post : Dg)
    (outs : List Word) (ps : List Part) (leaves : List Entry) (leaf close : Entry)
    (ys : List Dg) : Prop where
  entries : leaves.length = ps.length
  nonempty : ps ≠ []
  archive : Linked H Q inst pre ps
  last : lastRoot pre ps = post
  step : BookStep H Q pre inst post (total ps)
  small : (total ps).acts < 2^64
  closing : Closing.ClosingRun H Q (BookSem Closing.closingBook close.mem sp)
    close.mem pre inst fixed close.r.ret Dg.zero
  direct : kidKey close.mem 0 = 4#64 ∨ kidKey close.mem 0 = 5#64
  same : leaf.words = (kidAt close.mem 0).outs
  original : (kidAt close.mem 0).claims = chain H ys
  childPre : (kidAt close.mem 0).pre = pre
  childPost : (kidAt close.mem 0).post = post
  root : close.post = post
  leafRoot : leaf.post = post
  exactOrder : (total ps).claims = ys
  actions : (kidAt close.mem 0).acts = w64 (total ps).acts
  entered : (kidAt close.mem 0).deposits = chain H (inBlocks (total ps).deposits)
  exited : (kidAt close.mem 0).exits = chain H (outBlocks (total ps).exits)
  returned : close.words = outs

theorem join (hs : IsComp H Q sp) (nb : ¬ Broken H Q)
    (r : SpanRun H Q P C mem fixed pre vault ret)
    (history : replay H r.inst pre leaves ps = true)
    (runs : ∀ e ∈ leaves, BookSem solanaSquaredStepBook e.mem sp e.r)
    (seen : ∀ p ∈ ps, zeroAc.In H Q p.left)
    (child : BookSem solanaSquaredStepBook leaf.mem sp leaf.r)
    (outer : BookSem Closing.closingBook close.mem sp close.r)
    (ok : check H mem fixed r.inst pre r.s.post ps leaf close ys = true)
    (whole : zeroAc.In H Q (total ps)) :
    Joined H Q sp fixed r.inst pre r.s.post (spanChildOuts mem r.base r.key)
      ps leaves leaf close ys := by
  obtain ⟨matchStep, checks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨someClaim, order, _, last, _, region, good, starts, instanceEq, names, ends, returned, direct,
    same, original⟩ := of_decide_eq_true checks
  obtain ⟨archive, len⟩ := linked hs nb history runs seen
  obtain ⟨step, bound⟩ := Entry.opened hs nb child matchStep whole
  obtain ⟨_, _, _, _, leafEnd, _, words⟩ := of_decide_eq_true matchStep
  have kid := same.symm.trans words
  have ne : ps ≠ [] := by
    intro empty
    subst ps
    exact someClaim order.symm
  have count : (kidAt close.mem 0).acts = 0#64 + w64 (total ps).acts :=
    congrArg (fun ws => ws.getD 0 0#64) kid
  rw [BitVec.zero_add] at count
  obtain ⟨left, run⟩ := Closing.closingBook_run hs close.mem close.r outer region good
  rw [starts, instanceEq, names] at run
  rw [← r.base_eq, ← r.key_eq] at returned
  have out := run.outs.symm.trans (returned.trans r.childOuts_eq)
  have zero : left = Dg.zero := congrArg (fun ws => dgAt ws 1) out
  rw [zero] at run
  exact ⟨len, ne, archive, last, step, bound, run, direct, same, original, run.starts,
    run.post.symm.trans ends, ends, leafEnd, order, count,
    congrArg (fun ws => dgAt ws 5) kid, congrArg (fun ws => dgAt ws 9) kid, returned⟩

/-- Retain the original partition. No appeal to an arbitrary partition
from the existential in Closing.Runs.unfold. -/
theorem Joined.along {By : Dg → Prop} {outs : List Word}
    (j : Joined H Q sp fixed inst pre post outs ps leaves leaf close ys)
    (seen : zeroAc.In H Q (total ps)) (shown : ∀ y ∈ ys, By y) :
    Closing.ClosedAlong H Q By inst pre post outs ps := by
  refine ⟨total ps, marks ys, ⟨j.nonempty, j.archive, j.last, rfl, j.small⟩,
    ⟨seen.deposits, seen.exits⟩, ?_, ?_, by rw [none_left]; trivial, ?_⟩
  · rw [j.exactOrder, marks, List.map_map]; exact List.map_id _
  · intro y hy
    obtain ⟨_, hit, eq⟩ := List.mem_map.1 hy
    cases eq
    exact shown _ hit
  · rw [← j.returned, Entry.words, j.closing.outs, j.actions, j.entered, j.exited, none_left]
    simp [Ac.after, zeroAc, chain, chainFrom]

#tooth reject_unclosed : ∀ (H : Comp) (mem : Heap) (fixed i a b : Dg) (ps : List Part)
    (leaf close : Entry) (ys : List Dg), spanKidKey mem ≠ 1#64 →
    check H mem fixed i a b ps leaf close ys = false := by
  intros; simp_all [check]

#tooth reject_changed : ∀ {mem : Heap} {fixed i a b : Dg} {ps : List Part}
    {leaf close : Entry} {xs ys : List Dg}, xs ≠ ys →
    check H mem fixed i a b ps leaf close xs = true →
    check H mem fixed i a b ps leaf close ys = false := by
  intro mem fixed i a b ps leaf close xs ys different good
  apply Bool.eq_false_iff.mpr
  intro bad
  have left := (of_decide_eq_true (Bool.and_eq_true_iff.mp good).2).2.1
  have right := (of_decide_eq_true (Bool.and_eq_true_iff.mp bad).2).2.1
  exact different (left.symm.trans right)

#tooth reject_reversed : ∀ {mem : Heap} {fixed i a b : Dg} {ps : List Part}
    {leaf close : Entry} {u v : Dg}, u ≠ v →
    check H mem fixed i a b ps leaf close [u,v] = true →
    check H mem fixed i a b ps leaf close [v,u] = false := by
  intro mem fixed i a b ps leaf close u v different good
  exact reject_changed (fun eq => different (List.cons.inj eq).1) good

#tooth reject_residual : ∀ {mem : Heap} {fixed i a b : Dg} {ps : List Part}
    {leaf close : Entry} {ys : List Dg}, dgAt close.words 1 ≠ Dg.zero →
    check H mem fixed i a b ps leaf close ys = false := by
  intro mem fixed i a b ps leaf close ys bad
  apply Bool.eq_false_iff.mpr
  intro ok
  exact bad (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2).2.2.1

/-- Locate the actual leg both in the concatenation and at a physical
header. The before-root of the latter is fixed by its preceding headers. -/
def Contains (H : Comp) (Q : Asked) (inst pre post : Dg) (x : Left) (g : Credit) : Prop :=
  ∃ start k, start.op = 0#64 ∧ start.inst = inst ∧ ChainIn H Q Dg.zero (accBlocks start) ∧
    ChainIn H Q Dg.zero (topBlocks H start) ∧ chain H (topBlocks H start) = pre ∧
    Run H Q k start x post ∧ Located H Q g start x post

theorem contains_of_hit (nb : ¬ Broken H Q) (asked : ChainIn H Q Dg.zero g.blocks)
    (step : BookStep H Q pre inst post x) (hit : chain H g.blocks ∈ x.claims) :
    Contains H Q inst pre post x g := by
  obtain ⟨k, start, idle, i, low, high, root, run⟩ := step
  exact ⟨start, k, idle, i, low, high, root, run, locate nb asked run hit⟩

theorem at_header (nb : ¬ Broken H Q) (asked : ChainIn H Q Dg.zero g.blocks)
    (archive : Linked H Q inst pre ps) (hit : chain H g.blocks ∈ (total ps).claims) :
    ∃ before p after, ps = before ++ p :: after ∧ chain H g.blocks ∈ p.left.claims ∧
      Contains H Q inst (lastRoot pre before) p.post p.left g := by
  induction ps generalizing pre with
  | nil => cases hit
  | cons p ps ih =>
    rcases List.mem_append.1 hit with h | h
    · exact ⟨[], p, ps, rfl, h, contains_of_hit nb asked archive.1 h⟩
    · obtain ⟨l, q, r, eq, m, atQ⟩ := ih archive.2 h
      exact ⟨p :: l, q, r, by rw [eq]; rfl, m, atQ⟩

def inputs (H : Comp) (x : Left) : Queries :=
  chainInputs H Dg.zero x.claims ++
    (chainInputs H Dg.zero (inBlocks x.deposits) ++ chainInputs H Dg.zero (outBlocks x.exits))

def queries (H : Comp) (ps : List Part) : Queries :=
  inputs H (total ps) ++ ps.flatMap (fun p => inputs H p.left)

theorem covered (seen : Covers Q (inputs H x)) : zeroAc.In H Q x :=
  ⟨seen.split.1.chain, seen.split.2.split.1.chain, seen.split.2.split.2.chain⟩

theorem coverage (seen : Covers Q (queries H ps)) :
    zeroAc.In H Q (total ps) ∧ ∀ p ∈ ps, zeroAc.In H Q p.left := by
  refine ⟨covered seen.split.1, fun p m => covered ?_⟩
  exact fun _ _ h => seen.split.2 _ _ (List.mem_flatMap.mpr ⟨p, m, h⟩)

#assert_std_axioms none_left exact_marks join Joined.along reject_unclosed reject_changed reject_reversed reject_residual
  contains_of_hit at_header covered coverage

end SolanaLift.Vault.Settle.CustodyHeader.Inner.Claimed

-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CustodyClaimedStep
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanJointChecks
import PanZk.Zkvm.SolanaSquaredPool5ShieldBound

/-!
# Settle a joint custody span containing registered Shield credits

In the private signed-payer route only the credits remain in the Step
statement. The entry-nine wrapper forwards the entry-zero Shield
statement, binding its descriptor and raw v5 key. Closing checks the
registered wrapper and its terms. Compare the complete ordered list
with the direct Step and the per-header replays.
The closing, its Step child and the joint caller all agree at both roots.

The authenticated executions, descriptor registration, activated accounts,
trusted predecessor and installation remain the caller's obligations.
The public return alone does not recover a private proof tree or payer.
-/

namespace SolanaLift.Vault.Settle.CustodyHeader.Inner.Claimed

open PanZk.Zkvm PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book hiding Row
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory
open PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint
open PanZk.Zkvm.SolanaSquared.Fold (kidAt)
open SolanaLift.Ran (keccak)
open PanZk.Zkvm.SemVmLinks (Trace heapOf)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false

/-- The Shield execution and the verifier call in the Closing heap. -/
structure Receipt where
  trace : Trace
  base : Word
  descriptor : List Word
  source : BoundStateTrace.Source
  wrapper : Trace
  wrapperD : List Word
  wrapperSource : BoundStateTrace.Source

def Receipt.mem (r : Receipt) := heapOf r.trace.arena

def Receipt.credit (r : Receipt) (H : Comp) (inst : Dg) : Credit :=
  let m := r.mem
  ⟨recAt m 0, recAt m 2, recAt m 16, (m 808).1, (m 7).2, (m 816).1, recAt m 34,
    Pool5Shield.Wrapped.boundVk H (recAt m 8) (m 7).2, inst, (m 6).1, (m 6).2⟩

def Receipt.claim (H : Comp) (inst : Dg) (r : Receipt) : Dg :=
  chain H (r.credit H inst).blocks

def claims (H : Comp) (inst : Dg) (rs : List Receipt) := rs.map (Receipt.claim H inst)

/-- The verifier relation consists only of registered Shield executions. -/
def says (H : Comp) (name : Dg) (o : Nat → Word) : Prop :=
  ∃ m, Pool5Shield.Wrapped.Said H m name o

/-- The check runs on the same call as the Closing stream. Authentication of
the invocation in the extracted call tree is a separate obligation. -/
def Receipt.checkAt (r : Receipt) (inst : Dg) (close : Entry) : Bool :=
  decide (recAt r.mem 4 = inst) &&
    (Pool5Shield.Wrapped.checkChild close.mem r.base r.wrapperD r.wrapperSource
      r.wrapper r.descriptor r.source r.trace).isSome

def Called (close : Entry) (r : Receipt) :=
  Closing.Checked (BookSem Closing.closingBook close.mem (realSponge 12 0x1f)) close.mem r.base Pool5Shield.Wrapped.shapeName

structure Verified (H : Comp) (Q : Asked) (inst : Dg)
    (close : Entry) (r : Receipt) : Prop where
  instanceEq : recAt r.mem 4 = inst
  checked : Called close r
  delivered : Pool5Shield.Wrapped.Delivered H Q (Closing.outOf close.mem r.base) r.mem
  accepted : Pool5Shield.Wrapped.BoundCredit H Q (says H) (Closing.outOf close.mem r.base) inst
    (recAt r.mem 0) (recAt r.mem 2) (recAt r.mem 34) (recAt r.mem 16) (recAt r.mem 8)
    (r.mem 808).1 (r.mem 7).2 (r.mem 816).1 (r.mem 6).1 (r.mem 6).2

variable {H : Comp} {Q : Asked} {P : Permutation} {sp : SpongeRel}
  {inst : Dg} {close : Entry} {r : Receipt}

theorem verify (machine : IsComp H All (realSponge 12 0x1f)) (call : Called close r)
    (ok : r.checkAt inst close = true) (cov : Covers Q (Pool5Shield.Wrapped.claimInputs H r.mem)) :
    Verified H Q inst close r := by
  obtain ⟨i, chk⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨⟨wd, d⟩, child⟩ := Option.isSome_iff_exists.mp chk
  have actual := Pool5Shield.Wrapped.bound_receive machine call child cov
  have here := of_decide_eq_true i
  refine ⟨here, call, actual, ?_⟩
  rw [← here]
  exact Pool5Shield.Wrapped.credit_of_frame ⟨r.mem, actual.2.1⟩ actual.1.gain actual.1.place cov

/-- Resolve the BoundBy existential back to the pinned singleton and
raw terms. This also constructs the actual bound branch of ByProof. -/
theorem Verified.shown (v : Verified H Q inst close r) (nb : ¬ Broken H Q) :
    Closing.ByProof H Q (BookSem Closing.closingBook close.mem (realSponge 12 0x1f)) close.mem inst
      (Receipt.claim H inst r) ∧
    Closing.Shown_ H Q (says H) inst (Receipt.claim H inst r) ∧
    ChainIn H Q Dg.zero (r.credit H inst).blocks := by
  have a := v.accepted
  obtain ⟨l, terms, name, key, vk, names, mem, _, gain, loc⟩ := a.bound
  obtain ⟨rfl, rfl, _⟩ := Closing.boundKey_inj nb a.names names a.vk vk key
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨.inr ⟨_, _, (r.mem 7).2, _, _, _, ?_, loc⟩, ?_, a.asked⟩
  · exact ⟨recAt r.mem 16, (r.mem 808).1, (r.mem 816).1, recAt r.mem 34, [Pool5Shield.Wrapped.shapeName],
      RvCfgWrap.wrapTerms H Pool5Shield.shapeName (recAt r.mem 8), r.base, Pool5Shield.Wrapped.shapeName, rfl, a.asked, a.vk, a.names,
      List.mem_cons_self, v.checked, rfl, gain⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, a.asked, .inr (.inr (.inl ⟨_, a.bound⟩))⟩

variable {ps : List Part} {rs : List Receipt} {pre post fixed vault : Dg} {leaf : Entry}
  {leaves : List Entry} {E : Type} {ev : Dg → Backend E}

def By (H : Comp) (Q : Asked) (ev : Dg → Backend E) (inst : Dg) :=
  Closing.ShownBy H Q ev (says H) (Closing.Runs H Q ev (says H)) inst

/-- Expose the three different values used on the route. The raw child
argument enters wrapTerms. The bound account key enters the exact
kernel leg verified by the same backend as the batch. -/
structure Registration (H : Comp) (Q : Asked) (ev : Dg → Backend E)
    (inst : Dg) (close : Entry) (r : Receipt) : Prop where
  raw : Pool5Shield.v5Key (keccakPerm 12) r.mem = recAt r.mem 8
  name : Fold.dgS (Closing.outOf close.mem r.base) 0 = Pool5Shield.Wrapped.shapeName
  terms : Fold.dgS (Closing.outOf close.mem r.base) (Fold.nameWords + Fold.instAt) =
    RvCfgWrap.wrapTerms H Pool5Shield.shapeName (recAt r.mem 8)
  vk : (r.credit H inst).vk = Closing.boundKey H (chain H [Pool5Shield.Wrapped.shapeName])
    (RvCfgWrap.wrapTerms H Pool5Shield.shapeName (recAt r.mem 8)) (r.mem 7).2
  leg : let g := r.credit H inst
    ∀ proof, (Closing.insideBackend H Q ev (says H) inst).leg (Book.wide g.vk)
      (legSt g.tx g.key g.com g.cash g.asset g.tokens g.prior g.nonce g.slot) proof = true

theorem Verified.registration (v : Verified H Q inst close r) :
    Registration H Q ev inst close r := by
  refine ⟨v.delivered.1.checked.key, v.checked.name, v.delivered.1.gain.terms, rfl, ?_⟩
  intro g proof
  show (_ || _) = true
  exact Bool.or_eq_true_iff.mpr (.inl v.accepted.authorized)

/-- Witness the walking relation with only checked bound calls. The
residual stays zero at every step. -/
theorem walk (nb : ¬ Broken H Q) (fixed : Dg)
    (ok : ∀ r ∈ rs, Verified H Q inst close r) {acc : Dg}
    (asked : ChainIn H Q acc (claims H inst rs)) :
    Closing.Walk H Q (Closing.ByOne H Q (BookSem Closing.closingBook close.mem (realSponge 12 0x1f))
      close.mem inst fixed) (Closing.PairedWith H Q (BookSem Closing.closingBook close.mem (realSponge 12 0x1f))
      close.mem inst) (Closing.Stretch H Q (BookSem Closing.closingBook close.mem (realSponge 12 0x1f))
      close.mem inst fixed) (chainFrom H acc (claims H inst rs)) acc Dg.zero Dg.zero := by
  induction rs generalizing acc with
  | nil => exact .done _
  | cons r rs ih =>
    exact .show asked.1 (.inl ((ok r List.mem_cons_self).shown nb).1)
      (ih (fun w m => ok w (List.mem_cons_of_mem _ m)) asked.2)

def Discharged (H : Comp) (Q : Asked) (fixed inst : Dg) (close : Entry) : Prop :=
  let C := BookSem Closing.closingBook close.mem (realSponge 12 0x1f)
  Closing.Walk H Q (Closing.ByOne H Q C close.mem inst fixed)
    (Closing.PairedWith H Q C close.mem inst) (Closing.Stretch H Q C close.mem inst fixed)
    (kidAt close.mem 0).claims Dg.zero Dg.zero Dg.zero

structure Consumed (H : Comp) (Q : Asked) (sp : SpongeRel)
    (ev : Dg → Backend E) (fixed inst pre post : Dg)
    (outs : List Word) (ps : List Part) (leaves : List Entry) (leaf close : Entry)
    (rs : List Receipt) : Prop where
  joined : Joined H Q sp fixed inst pre post outs ps leaves leaf close (claims H inst rs)
  credits : rs ≠ []
  shown : ∀ y ∈ (total ps).claims, By H Q ev inst y
  walked : Discharged H Q fixed inst close
  residual : Closing.kept (marks (claims H inst rs)) = []
  unique : ∀ l : List (Dg × Bool), ChainIn H Q Dg.zero (l.map Prod.fst) →
    chain H (l.map Prod.fst) = (kidAt close.mem 0).claims →
    ChainIn H Q Dg.zero (Closing.kept l) → chain H (Closing.kept l) = Dg.zero →
    l = marks (claims H inst rs)
  along : Closing.ClosedAlong H Q (By H Q ev inst) inst pre post outs ps
  effects : ∀ r ∈ rs,
    Pool5Shield.Wrapped.Delivered H Q (Closing.outOf close.mem r.base) r.mem ∧
    recAt r.mem 4 = inst ∧ Registration H Q ev inst close r ∧
    Closing.ByProof H Q (BookSem Closing.closingBook close.mem (realSponge 12 0x1f)) close.mem inst
      (Receipt.claim H inst r) ∧
    Contains H Q inst pre post (total ps) (r.credit H inst) ∧
    ∃ before p after, ps = before ++ p :: after ∧ Receipt.claim H inst r ∈ p.left.claims ∧
      Contains H Q inst (lastRoot pre before) p.post p.left (r.credit H inst)

variable {mem : Heap} {ret : Word}

/-- Complete check of this route at the custody interface. Header replays,
the counted child and every bound statement are compared before consuming
any of their claims. -/
def checkShield (H : Comp) (mem : Heap) (fixed inst pre post : Dg)
    (ps : List Part) (leaves : List Entry) (leaf close : Entry) (rs : List Receipt) : Bool :=
  check H mem fixed inst pre post ps leaf close (claims H inst rs) &&
    (replay H inst pre leaves ps && rs.all (fun r => r.checkAt inst close))

def shieldQueries (H : Comp) (ps : List Part) (rs : List Receipt) : Queries :=
  queries H ps ++ rs.flatMap (fun r => Pool5Shield.Wrapped.claimInputs H r.mem)

/-- Extend the ledger and joint queries by the observed proof rows and
the finite re-computations. The law for the machine with all real rows
is used to validate a trace, never as the collision domain. -/
def used (extra : Asked) (sp : SpongeRel) (ps : List Part) (rs : List Receipt) : Asked :=
  fun a b => extra a b ∨ Caller.queries sp a b ∨ (a,b) ∈ shieldQueries Caller.vmHash ps rs

theorem ports (extra : Asked) (sp : SpongeRel) (ps : List Part) (rs : List Receipt)
    (real : ∀ io, sp io → realSponge 12 0x1f io) :
    IsComp Caller.vmHash (used extra sp ps rs) sp ∧
    IsComp Caller.vmHash All (realSponge 12 0x1f) ∧
    Covers (used extra sp ps rs) (shieldQueries Caller.vmHash ps rs) := by
  refine ⟨?_, Pool5Shield.Wrapped.compression_ok, fun _ _ h => .inr (.inr h)⟩
  intro a b r h
  obtain ⟨eq, ask⟩ := (Caller.port_laws real).1 a b r h
  exact ⟨eq, .inr (.inl ask)⟩

/-- The caller and the extracted proof tree may have different trace
sponge relations. Only the queries actually made need collision coverage. -/
theorem consume {C : SRec → Prop} (span : SpanRun H Q P C mem fixed pre vault ret)
    (hs : IsComp H Q sp) (nb : ¬ Broken H Q)
    (machine : IsComp H All (realSponge 12 0x1f))
    (runs : ∀ e ∈ leaves, BookSem solanaSquaredStepBook e.mem sp e.r)
    (child : BookSem solanaSquaredStepBook leaf.mem sp leaf.r)
    (outer : BookSem Closing.closingBook close.mem sp close.r)
    (calls : ∀ r ∈ rs, Called close r)
    (ok : checkShield H mem fixed span.inst pre span.s.post ps leaves leaf close rs = true)
    (cov : Covers Q (shieldQueries H ps rs)) :
    Consumed H Q sp ev fixed span.inst pre span.s.post (spanChildOuts mem span.base span.key)
      ps leaves leaf close rs := by
  obtain ⟨pass, rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨history, all⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨whole, pieces⟩ := coverage cov.split.1
  have j := join hs nb span history runs pieces child outer pass whole
  have asked := whole.claims
  rw [j.exactOrder] at asked
  have verified : ∀ r ∈ rs, Verified H Q span.inst close r := by
    intro r m
    exact verify machine (calls r m) (List.all_eq_true.mp all r m)
      (fun _ _ h => cov.split.2 _ _ (List.mem_flatMap.mpr ⟨r, m, h⟩))
  have shown : ∀ y ∈ claims H span.inst rs, By H Q ev span.inst y := by
    intro y hy
    obtain ⟨r, hit, rfl⟩ := List.mem_map.1 hy
    exact .inl ((verified r hit).shown nb).2.1
  refine ⟨j, ?_, by rw [j.exactOrder]; exact shown, ?_, none_left _, ?_, j.along whole shown, ?_⟩
  · intro e
    have someClaim := (of_decide_eq_true (Bool.and_eq_true_iff.mp pass).2).1
    exact someClaim (by rw [e]; rfl)
  · unfold Discharged
    rw [j.original]
    exact walk nb fixed verified asked
  · intro l inputs same outputs zero
    exact exact_marks nb asked inputs (same.trans j.original) outputs zero
  · intro r m
    have v := verified r m
    obtain ⟨proof, _, q⟩ := v.shown nb
    have hit : Receipt.claim H span.inst r ∈ (total ps).claims := by
      rw [j.exactOrder]
      exact List.mem_map_of_mem m
    exact ⟨v.delivered, v.instanceEq, v.registration, proof, contains_of_hit nb q j.step hit,
      at_header nb q j.archive hit⟩


/-- Split at a particular occurrence, even when equal digests repeat. -/
private theorem cut {xs ys l r : List Dg} {d : Dg}
    (eq : xs ++ ys = l ++ d :: r) :
    (∃ z, xs = l ++ d :: z ∧ r = z ++ ys) ∨
    (∃ z, l = xs ++ z ∧ ys = z ++ d :: r) := by
  induction xs generalizing l with
  | nil => exact .inr ⟨l, rfl, eq⟩
  | cons a xs ih =>
    cases l with
    | nil =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      exact .inl ⟨xs, rfl, tail.symm⟩
    | cons b l =>
      obtain ⟨rfl, tail⟩ := List.cons.inj eq
      rcases ih tail with ⟨z, x, y⟩ | ⟨z, x, y⟩
      · exact .inl ⟨z, congrArg (_ :: ·) x, y⟩
      · exact .inr ⟨z, congrArg (_ :: ·) x, y⟩

def Position (H : Comp) (Q : Asked) (g : Credit) (start : Cx) (x : Left) (post : Dg)
    (l r : List Dg) : Prop :=
  ∃ c d u a v k, Prefix H Q start u c ∧ Step H Q 8 c a d ∧
    u.claims = l ∧ a.claims = [chain H g.blocks] ∧ v.claims = r ∧
    g.write H Q c d ∧ Run H Q k d v post ∧ x = u.add (a.add v)

theorem locate_at {g : Credit} (nb : ¬ Broken H Q) (asked : ChainIn H Q Dg.zero g.blocks)
    {k : Nat} {start : Cx} {x : Left} {l r : List Dg} (run : Run H Q k start x post)
    (eq : x.claims = l ++ chain H g.blocks :: r) :
    Position H Q g start x post l r := by
  induction run generalizing l with
  | halt => cases l <;> cases eq
  | @more k k' c c' x y endRoot one rest ih =>
    change x.claims ++ y.claims = _ at eq
    rcases cut eq with ⟨z, head, tail⟩ | ⟨z, head, tail⟩
    · have hit : chain H g.blocks ∈ x.claims := by rw [head]; simp
      obtain ⟨rfl, claims, effect⟩ := credit_step nb asked one hit
      have size := congrArg List.length (claims.symm.trans head)
      simp only [List.length_cons, List.length_nil, List.length_append] at size
      have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
      have hz : z = [] := List.length_eq_zero_iff.mp (by omega)
      subst l z
      exact ⟨_, _, _, _, _, _, .here _, one, rfl, claims, tail.symm, effect, rest,
        (Left.zero_add _).symm⟩
    · obtain ⟨_, _, _, _, _, _, prior, act, before, claim, after, effect, next, same⟩ := ih tail
      exact ⟨_, _, _, _, _, _, .more one prior, act,
        (congrArg (x.claims ++ ·) before).trans head.symm, claim, after, effect, next,
        by rw [same, Left.add_assoc]⟩

def Positioned (H : Comp) (Q : Asked) (inst pre post : Dg) (x : Left) (g : Credit)
    (l r : List Dg) : Prop :=
  ∃ start k, start.op = 0#64 ∧ start.inst = inst ∧ ChainIn H Q Dg.zero (accBlocks start) ∧
    ChainIn H Q Dg.zero (topBlocks H start) ∧ chain H (topBlocks H start) = pre ∧
    Run H Q k start x post ∧ Position H Q g start x post l r

theorem positioned {g : Credit} (nb : ¬ Broken H Q) (asked : ChainIn H Q Dg.zero g.blocks)
    {x : Left} {l r : List Dg} (step : BookStep H Q pre inst post x)
    (eq : x.claims = l ++ chain H g.blocks :: r) :
    Positioned H Q inst pre post x g l r := by
  obtain ⟨k, start, idle, i, low, high, root, run⟩ := step
  exact ⟨start, k, idle, i, low, high, root, run, locate_at nb asked run eq⟩

theorem header_at {g : Credit} (nb : ¬ Broken H Q) (asked : ChainIn H Q Dg.zero g.blocks)
    {l r : List Dg} (archive : Linked H Q inst pre ps)
    (eq : (total ps).claims = l ++ chain H g.blocks :: r) :
    ∃ before p after a b, ps = before ++ p :: after ∧
      l = (total before).claims ++ a ∧ r = b ++ (total after).claims ∧
      p.left.claims = a ++ chain H g.blocks :: b ∧
      Positioned H Q inst (lastRoot pre before) p.post p.left g a b := by
  induction ps generalizing l pre with
  | nil => cases l <;> cases eq
  | cons p ps ih =>
    change p.left.claims ++ (total ps).claims = _ at eq
    rcases cut eq with ⟨z, head, tail⟩ | ⟨z, head, tail⟩
    · exact ⟨[], p, ps, l, z, rfl, rfl, tail, head, positioned nb asked archive.1 head⟩
    · obtain ⟨u, q, v, a, b, parts, left, right, atQ, position⟩ := ih archive.2 tail
      refine ⟨p :: u, q, v, a, b, by rw [parts]; rfl, ?_, right, atQ, position⟩
      change l = (p.left.claims ++ (total u).claims) ++ a
      rw [head, left, List.append_assoc]

#assert_std_axioms locate_at positioned header_at

/-- Position in the concatenated Step and the corresponding physical
header, with the exact number and order of claims on both sides. -/
theorem Consumed.ordered {outs : List Word} (nb : ¬ Broken H Q)
    (c : Consumed H Q sp ev fixed inst pre post outs ps leaves leaf close rs)
    {l t : List Receipt} (split : rs = l ++ r :: t) :
    Positioned H Q inst pre post (total ps) (r.credit H inst) (claims H inst l) (claims H inst t) ∧
    ∃ before p after a b, ps = before ++ p :: after ∧
      claims H inst l = (total before).claims ++ a ∧ claims H inst t = b ++ (total after).claims ∧
      p.left.claims = a ++ Receipt.claim H inst r :: b ∧
      Positioned H Q inst (lastRoot pre before) p.post p.left (r.credit H inst) a b := by
  have hit : r ∈ rs := by rw [split]; simp
  obtain ⟨proof, here, _⟩ := c.effects r hit
  have asked := proof.2.2.asked
  rw [here] at asked
  have seen : ChainIn H Q Dg.zero (r.credit H inst).blocks := asked
  have eq : (total ps).claims = claims H inst l ++ Receipt.claim H inst r :: claims H inst t := by
    rw [c.joined.exactOrder, split, claims, List.map_append]
    rfl
  exact ⟨positioned nb seen c.joined.step eq, header_at nb seen c.joined.archive eq⟩

#assert_std_axioms Consumed.ordered

/-- Supply the enabled verifier rows from the very same Closing arena. -/
def parentEntry (parent : Trace) (r : SRec) : Entry := ⟨heapOf parent.arena, r⟩

def checkCalls (parent : Trace) (rs : List Receipt) : Bool :=
  rs.all (fun r => Pool5Shield.Wrapped.checkCall parent r.base)

theorem calls_of_rows {parent : Trace} {entry : SRec} (calls : checkCalls parent rs = true) :
    ∀ r ∈ rs, Called (parentEntry parent entry) r :=
  fun _ m => Pool5Shield.Wrapped.checkCall_sound (List.all_eq_true.mp calls _ m)

#tooth reject_instance : ∀ (r : Receipt) (i : Dg) (close : Entry), recAt r.mem 4 ≠ i →
    r.checkAt i close = false := by
  intro r i close wrong
  apply Bool.eq_false_iff.mpr
  intro ok
  exact wrong (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)

#tooth reject_empty : ∀ (H : Comp) (mem : Heap) (fixed i a b : Dg) (ps : List Part)
    (leaves : List Entry) (leaf close : Entry),
    checkShield H mem fixed i a b ps leaves leaf close [] = false := by
  intros
  simp [checkShield, check, claims]

/-- Any opening of the same leg must put back the registered key and
all the other blocks, including nonce, slot and both deltas. -/
theorem credit_injective (nb : ¬ Broken H Q) {g g' : Credit}
    (a : ChainIn H Q Dg.zero g.blocks) (b : ChainIn H Q Dg.zero g'.blocks)
    (same : chain H g.blocks = chain H g'.blocks) : g = g' := by
  have h := chain_eq nb a b same
  cases g; cases g'
  simp only [Credit.blocks, legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq,
    Dg.mk.injEq, true_and, and_true] at h
  obtain ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

#tooth reject_raw : ∀ {g : Credit} {raw : Dg}, ¬ Broken H Q → g.vk ≠ raw →
    ChainIn H Q Dg.zero g.blocks → ChainIn H Q Dg.zero ({g with vk := raw} : Credit).blocks →
    chain H g.blocks ≠ chain H ({g with vk := raw} : Credit).blocks := by
  intro g raw nb wrong asked alt eq
  exact wrong (congrArg Credit.vk (credit_injective nb asked alt eq))

#assert_std_axioms verify Verified.shown Verified.registration walk ports consume calls_of_rows reject_instance reject_empty
  credit_injective reject_raw

/-- The arguments to the comparison come from the same proposed settlement
as the shard copy. Neither the digest nor the claim sequence is an input.
Use the actual authenticated public words of the isolated caller. -/
def receive (H : Comp) (mem : Heap) (fixed : Dg)
    (leaves : List Entry) (leaf : Entry) (parent : Trace) (entry : SRec) (rs : List Receipt)
    (prior : Dg → Option (List UInt8)) (installed : Dg → Word → Option Window)
    (keys : Keys) (read : Parents) (u : Settled) (child : Dg) (ps : List Part)
    (bs : List Packet) (before : Table) (slots : List Keep.Shards.Slot)
    (chunk : List UInt8) (ws : List Word) : Option Table :=
  if checkShield H mem fixed child u.pre u.post ps leaves leaf (parentEntry parent entry) rs &&
      checkCalls parent rs then
    receiveChecked prior installed keys read u child ps bs before slots chunk ws
  else none

variable {prior : Dg → Option (List UInt8)} {installed : Dg → Word → Option Window}
    {keys : Keys} {read : Parents} {u : Settled} {child : Dg} {bs : List Packet}
    {before after : Table} {slots : List Keep.Shards.Slot} {chunk : List UInt8}
    {parent : Trace} {entry : SRec}

/-- Reuse an existing successful custody check, including a registered
Flow check with the same parent reads, without changing the table. -/
theorem receive_of_checks {ws : List Word}
    (shield : checkShield H mem fixed child u.pre u.post ps leaves leaf
      (parentEntry parent entry) rs = true)
    (calls : checkCalls parent rs = true)
    (ok : receiveChecked prior installed keys read u child ps bs before slots chunk ws = some after) :
    receive H mem fixed leaves leaf parent entry rs prior installed keys read u child ps bs
      before slots chunk ws = some after := by
  unfold receive
  rw [shield, calls]
  exact ok

theorem accepted {ws : List Word}
    (ok : receive H mem fixed leaves leaf parent entry rs prior installed keys read u child ps bs
      before slots chunk ws = some after) :
    checkShield H mem fixed child u.pre u.post ps leaves leaf (parentEntry parent entry) rs = true ∧
    checkCalls parent rs = true ∧
    receiveChecked prior installed keys read u child ps bs before slots chunk ws = some after := by
  unfold receive at ok
  split at ok
  · rename_i checks
    exact ⟨(Bool.and_eq_true_iff.mp checks).1, (Bool.and_eq_true_iff.mp checks).2, ok⟩
  · contradiction

/-- Acceptance at the actual joint return. The same body and opening
determine the installed window, ordered physical rows, action lists,
account writes and retained pages. Use the same Q for the trace calls
and the finite lists in shieldQueries. Collision exceptions retain the
two particular strings compared by the receiver. -/
theorem settled [Nonempty E] {joint : SpongeRel} {cfg : Config} {s : L2State}
    (run : Caller.Run H Q P (Caller.book fixed) joint mem fixed pre vault ret)
    (hs : IsComp H Q sp) (machine : IsComp H All (realSponge 12 0x1f))
    (runs : ∀ e ∈ leaves, BookSem solanaSquaredStepBook e.mem sp e.r)
    (direct : BookSem solanaSquaredStepBook leaf.mem sp leaf.r)
    (closing : BookSem Closing.closingBook (heapOf parent.arena) sp entry)
    (cov : Covers Q (shieldQueries H ps rs))
    (bc : BookCfg H Q cfg) (ks : Book.Kept H Q s) (start : rootOf H s = pre)
    (queue : ∀ j (hj : j < run.span.rs.length),
      cfg.deposits[s.inbox + j]? = some (spanDepositOf H run.span.rs[j]))
    (has : before.Has H Q s) (cells : Keep.Cells before.records)
    (ok : receive H mem fixed leaves leaf parent entry rs prior installed keys read u child ps bs
      before slots chunk (Caller.publicWords mem pre vault ret) = some after)
    {b : List UInt8} (outbox : b = (run.span.es.map exitLeaf).flatMap Clean.Outbox.body)
    (room : Clean.outboxLen + b.length ≤ 10240) :
    (∃ body x, Keep.decodeKept (sectionBytes chunk) = some body ∧
      rebuild prior installed keys read u child ps bs body = some x) ∧
    ∀ body x, Keep.decodeKept (sectionBytes chunk) = some body →
      rebuild prior installed keys read u child ps bs body = some x →
      (∀ packet ∈ bs, ∃ inputs os, read packet = some inputs ∧
        observations read x packet = some os ∧ CheckedLegs x packet inputs os) ∧
      (Broken H Q ∨ Keep.Clash (jointBytes run.span.s run.x) (jointBytes u x) ∨
        Keep.Clash (sectionBytes chunk) (Caller.payloadBytes mem) ∨
        (Caller.Matched run u x child ∧
          Consumed H Q sp ev fixed run.span.inst pre run.span.s.post
            (spanChildOuts mem run.span.base run.span.key) ps leaves leaf (parentEntry parent entry) rs ∧
          sectionBytes chunk = Caller.payloadBytes mem ∧
          bs.map Packet.row = rows vault x.first.toNat pre s.inbox ps ∧
          x.trailOut = trailOver keccak x.trailIn (bs.map (digest keccak)) ∧
          x.linkOut = linkChain keccak x.linkIn s.inbox run.span.ds ∧
          Paths vault u (run.span.es.map exitLeaf) b ∧ Keep.Cells after.records ∧
          ∃ (as : List (List (Action E))) (t : L2State),
            Passes H cfg (Closing.insideBackend H Q ev (says H) run.span.inst) s ps as t ∧
            as.length = bs.length ∧
            applyAll cfg (Closing.insideBackend H Q ev (says H) run.span.inst) s as.flatten = some t ∧
            rootOf H t = u.post ∧ u.consumedTo.toNat = t.inbox ∧
            as.flatten.flatMap exitsOf = run.span.es.map (fun e => e.pays H) ∧
            Book.Kept H Q t ∧ Keep.Net H s t body.entries ∧ after.Has H Q t ∧ Pages H Q u.post t after)) := by
  obtain ⟨pass, calls, received⟩ := accepted ok
  obtain ⟨⟨_, _, z, y, _, _, decoded, built, _, _⟩, matched⟩ := checked run received
  refine ⟨⟨z, y, decoded, built⟩, ?_⟩
  intro body x data opening
  refine ⟨fun _ h => checked_parents opening h, ?_⟩
  by_cases bad : Broken H Q
  · exact .inl bad
  rcases (matched body x data opening).resolve_left bad with clash | agree
  · exact .inr (.inl clash)
  have splice := pass
  rw [agree.verified, ← agree.statement, run.span.spre] at splice
  have paid := consume (ev := ev) run.span hs bad machine runs direct
    (close := parentEntry parent entry) closing (calls_of_rows calls) splice cov
  have result := (checked_settlement (Says := says H) (ev := ev) run bc ks start queue
    (.inl paid.along) has cells received outbox room).2 body x data opening
  rcases result.2 with broken | jointBad | copyBad | success
  · exact .inl broken
  · exact .inr (.inl jointBad)
  · exact .inr (.inr (.inl copyBad))
  obtain ⟨same, eq, _, _, _, _, _, _, _, rowsEq, _, trail, link, _, paths, valid, batch⟩ := success
  exact .inr (.inr (.inr ⟨same, paid, eq, rowsEq, trail, link, paths, valid, batch⟩))

#assert_std_axioms receive_of_checks accepted settled

end SolanaLift.Vault.Settle.CustodyHeader.Inner.Claimed

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RunState
import PanZk.Zkvm.SolanaSquaredBook.RunLeaf

/-! # Comparing the outputs at L1

The query list follows the calls L1 actually resolved. It includes the old
account of an update, the handover inside a consent, and the final chain of
claims. A receiver of a tree checks each leg against its own child's outputs.
-/

namespace PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
set_option autoImplicit false
variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {inst : Dg}

def EvItem.queries (H : Comp) (tx : Dg) : EvItem → Queries
  | .write k old new => chainInputs H Dg.zero [leafOf H k old, leafOf H k (some new)] ++
      (chainInputs H Dg.zero (enc (wide k) new) ++ old.toList.flatMap fun a => chainInputs H Dg.zero (enc (wide k) a))
  | .call key com d0 a d1 => chainInputs H Dg.zero (callOf tx key com d0 a d1)
  | .exit _ | .sent _ _ | .posted => []

theorem Covers.item {tx : Dg} {x : EvItem} (h : Covers Q (x.queries H tx)) : x.Hashed H Q tx := by
  cases x with
  | write k old new =>
    obtain ⟨h1, h2⟩ := Covers.split h
    obtain ⟨h2, h3⟩ := h2.split
    exact ⟨h1.chain, h2.chain, fun a ea => Covers.chain fun x y m => h3 x y
      (List.mem_flatMap.2 ⟨a, by rw [ea]; exact List.mem_singleton_self a, m⟩)⟩
  | call => exact Covers.chain h
  | exit | sent | posted => trivial

def Discharge.queries (H : Comp) (inst : Dg) (d : Discharge M) : Queries :=
  chainInputs H Dg.zero (d.blocks H inst) ++ match d with
    | .consent _ key next n _ => chainInputs H Dg.zero (handoverOf key next n)
    | .evidence tx _ _ items _ => items.flatMap (EvItem.queries H tx)
    | _ => []

theorem Covers.discharge {d : Discharge M} (h : Covers Q (d.queries H inst)) : d.Hashed H Q inst := by
  unfold Discharge.queries at h
  refine ⟨h.split.1.chain, ?_, ?_⟩
  · rintro _ _ _ _ _ rfl
    exact Covers.chain h.split.2
  · rintro tx _ _ items _ rfl x xm
    exact Covers.item fun a b m => h.split.2 a b (List.mem_flatMap.mpr ⟨x, xm, m⟩)

def dischargeInputs (H : Comp) (inst : Dg) (ds : List (Discharge M)) : Queries :=
  chainInputs H Dg.zero (ds.map (Discharge.claim H inst)) ++ ds.flatMap (Discharge.queries H inst)

/-- L1 need not consult the claims account at a zero digest. This receiver
also checks the calls it was shown in that case. If there were no calls the
sender supplies the empty list. A failed call never counts as an empty list. -/
def checkCalls (H : Comp) (log : Queries) (N : Native M) (inst : Dg) (cs : List (Call M)) : Bool :=
  match found H N inst cs with
  | none => false
  | some ds => recordedAll log (dischargeInputs H inst ds)

theorem calls_of_check {log : Queries} (incl : ∀ a b, (a,b) ∈ log → Q a b)
    {cs : List (Call M)} (ok : checkCalls H log N inst cs = true) :
    (∃ ds, found H N inst cs = some ds) ∧ Hashing H Q N inst cs := by
  unfold checkCalls at ok
  split at ok
  · cases ok
  rename_i ds f
  have cov : Covers Q (dischargeInputs H inst ds) :=
    fun a b m => incl a b (covers_of_recordedAll ok a b m)
  refine ⟨⟨ds, f⟩, ?_⟩
  intro ys e
  have same := Option.some.inj (e.symm.trans f)
  subst ys
  exact ⟨fun d m => Covers.discharge fun a b x => cov.split.2 a b (List.mem_flatMap.mpr ⟨d, m, x⟩), cov.split.1.chain⟩

def compareBatch (H : Comp) (state pre : Dg) (outs : List Word) (n : Word) (claims : Dg) (ds es : List Crossing)
    (quorum : Nat) (signers : List Nat) (account : Option Dg) : Bool :=
  (state == pre) && ((outs == n :: (claims.words ++ ((chain H (inBlocks ds)).words ++ (chain H (outBlocks es)).words))) &&
    (decide (quorum ≤ signers.length) && (claims == Dg.zero || account == some claims)))

theorem moves_of_compare {state pre claims : Dg} {outs : List Word} {n : Word} {ds es : List Crossing}
    {quorum : Nat} {signers : List Nat} {account : Option Dg}
    (ok : compareBatch H state pre outs n claims ds es quorum signers account = true) :
    movesL1 H state pre outs n claims ds es quorum signers account := by
  simpa only [compareBatch, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, movesL1, settlesOnL1] using ok

/-- A span accepted by the step book and compared by L1, including the queue
at the state's inbox cursor. The same comparisons suffice for every partition. -/
theorem checked_span {sponge : SpongeRel} {pre post claims : Dg} {outs : List Word}
    (run : StepRan sponge inst pre post outs) {n : Word} {ds es : List Crossing} {quorum : Nat}
    {signers : List Nat} {cs : List (Call M)} {s : L2State} {state : Dg} (atRoot : rootOf H s = state)
    (checked : compareBatch H state pre outs n claims ds es quorum signers (established H N inst Dg.zero cs) = true)
    {log : Queries} (calls : checkCalls H log N inst cs = true)
    (hashed : recordedAll log (chainInputs H Dg.zero (inBlocks ds) ++ chainInputs H Dg.zero (outBlocks es)) = true)
    {queue : List Deposit} {openings : Fin ds.length → Dg × Dg}
    (next : checkQueue H log queue s.inbox ds openings = true)
    (good : Good s) (reg : checkRegisteredMints H s = true) :
    let D := withState H s (fun a b => (a,b) ∈ log)
    let cfg := bookCfg H D queue
    IsComp H D sponge → ¬ Broken H D →
      (∃ (acts : List (Action (Seen M))) (s' : L2State), applyAll cfg (l1Backend H D N inst) s acts = some s' ∧ Good s' ∧ rootOf H s' = post ∧
        w64 acts.length = n ∧ acts.flatMap exitsOf = es.map fun e => e.pays H) ∧
      ∀ ps : List Part, Linked H D inst pre ps → lastRoot pre ps = post → ChainIn H D Dg.zero (total ps).claims →
        chain H (total ps).claims = claims → (total ps).deposits = ds →
        ∃ (as : List (List (Action (Seen M)))) (s' : L2State), Passes H cfg (l1Backend H D N inst) s ps as s' ∧
          applyAll cfg (l1Backend H D N inst) s as.flatten = some s' ∧ rootOf H s' = post := by
  intro D cfg hs nb
  obtain ⟨x, step, hin, rfl⟩ := run.step hs
  have inc : ∀ a b, (a,b) ∈ log → D a b := fun _ _ m => .inr m
  have cov : Covers D (chainInputs H Dg.zero (inBlocks ds) ++ chainInputs H Dg.zero (outBlocks es)) :=
    fun a b m => .inr (covers_of_recordedAll hashed a b m)
  have kept : Kept H D s := checked_state _ good reg
  have nd : NextDeposits H D cfg s.inbox ds :=
    next_of_check (cfg := cfg) (log := log) (fun _ _ m => .inr m) next
  exact (span_settles_on_l1 (bookCfg_ok nb queue) N step hin cov.split.1.chain cov.split.2.chain
    (calls_of_check inc calls).2 (moves_of_compare checked) good kept.within kept.root atRoot nd).resolve_left nb

def checkChild (H : Comp) (Nm : Dg → Dg) (inst : Dg) (g : ChildLeg) (b : Said) : Bool :=
  let landingExits := b.es.filter Crossing.lands
  (g.code.contains b.under) && (b.inst == Nm (chain H (childOf inst g.key))) &&
    ((b.ds ++ b.es).all fun x => x.kind == kValue) && (g.gain.toInt == total' b.ds - total' b.es) &&
    (g.touched.contains g.key) && (landingExits.isEmpty || g.touched.any fun to =>
      !(to == g.key) && (g.touched == [g.key, to] || g.touched == [to, g.key]) &&
        landingExits.all fun x => x.to == to)

theorem leg_of_check {Nm : Dg → Dg} {g : ChildLeg} {b : Said} (ok : checkChild H Nm inst g b = true) :
    LegFits H Nm inst g b := by
  simp only [checkChild, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne,
    List.contains_iff_mem, List.all_eq_true, List.any_eq_true, List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨named, child⟩, value⟩, gain⟩, touch⟩, lands⟩ := ok
  refine ⟨named, child, value, gain, touch, lands.imp_right ?_⟩
  rintro ⟨to, _, ⟨ne, pair⟩, all⟩
  exact ⟨to, ne, pair, all⟩

/-- The proof checker is an input. Its soundness is needed only for the ledger
at which the receiver wants the kernel conclusion. -/
abbrev BatchCheck := Dg → Dg → Dg → Dg → Word → Dg → Dg → Dg → Bool

def finished (f : BatchCheck) (k i a b : Dg) (n : Word) (c d e : Dg) : Prop := f k i a b n c d e = true

noncomputable def checkTree (H : Comp) (log : Queries) (N : Native M) (V : List Dg → Dg) (Nm : Dg → Dg)
    (f : BatchCheck) : Tree M → Bool
  | .node b cs m leg kid =>
    let native := sees H N V b.inst leg kid
    f b.under b.inst b.pre b.post b.n b.claims (chain H (inBlocks b.ds)) (chain H (outBlocks b.es)) &&
    recordedAll log (chainInputs H Dg.zero (inBlocks b.ds) ++ chainInputs H Dg.zero (outBlocks b.es)) &&
    checkCalls H log native b.inst cs &&
    (b.claims == Dg.zero || established H native b.inst Dg.zero cs == some b.claims) &&
    ((List.finRange m).all fun i =>
      checkChild H Nm b.inst (leg i) (kid i).said &&
      recordedAll log (chainInputs H Dg.zero ((leg i).blocks H V b.inst (kid i).said)) &&
      checkTree H log N V Nm f (kid i))

variable {V : List Dg → Dg} {Nm : Dg → Dg} {f : BatchCheck} {log : Queries}

theorem tree_of_check (incl : ∀ a b, (a,b) ∈ log → Q a b) {t : Tree M}
    (ok : checkTree H log N V Nm f t = true) : Tree.Ok H Q N V Nm (finished f) t := by
  have cov : ∀ {l}, recordedAll log l = true → Covers Q l := fun {_} r a b m => incl a b (covers_of_recordedAll r a b m)
  induction t with
  | node b cs m leg kid ih =>
    rw [checkTree] at ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨⟨check, hashes⟩, calls⟩, claims⟩, kids⟩ := ok
    have h := cov hashes
    refine ⟨check, h.split.1.chain, h.split.2.chain, (calls_of_check incl calls).2, claims, fun i => ?_⟩
    obtain ⟨⟨fit, asked⟩, rest⟩ := kids i (List.mem_finRange i)
    exact ⟨leg_of_check fit, (cov asked).chain, ih i rest⟩

theorem checked_ledger {t u : Tree M} (ok : checkTree H log N V Nm f t = true) (has : t.Has u)
    {step : Dg → Prop} (key : step u.said.under) {s : L2State} (g : Good s) (reg : checkRegisteredMints H s = true)
    (e : rootOf H s = u.said.pre) {openings : Fin u.said.ds.length → Dg × Dg} {queue : List Deposit}
    (next : checkQueue H log queue s.inbox u.said.ds openings = true) :
    let D := withState H s (fun a b => (a,b) ∈ log)
    Sound H D (finished f) step → ¬ Broken H D →
      ∃ acts s', TreeDid H D (bookCfg H D queue) (u.backend H D N V) u.said s s' acts := by
  intro D sound nb
  have inc : ∀ a b, (a,b) ∈ log → D a b := fun _ _ m => .inr m
  have kept : Kept H D s := checked_state _ g reg
  exact (every_ledger_runs sound (bookCfg_ok nb queue) (tree_of_check inc ok) has key g kept.within kept.root e
    (next_of_check (cfg := bookCfg H D queue) inc next)).resolve_left nb

#assert_std_axioms Covers.item Covers.discharge calls_of_check moves_of_compare checked_span leg_of_check tree_of_check checked_ledger

end PanZk.Zkvm.SolanaSquared.Book

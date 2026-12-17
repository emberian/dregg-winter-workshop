import PanZk.Bushel.Meta
import PanZk.ZkLean.UpgradeFloor

/-! Versioned imports and replaceable Lean proofs. See docs/notes/proof-body.md.
The policy and interpretation come from the receiver. A body is a checked
conditional derivation, not a claim that some opaque bytes are such a proof. -/
namespace PanZk.Zkvm.ProofBody

set_option autoImplicit false

structure Export (Claim : Type) where
  name : Nat
  version : Nat
  claim : Claim
  deriving DecidableEq

def Export.key {C : Type} (x : Export C) := (x.name, x.version)

structure Theory (Claim Root : Type) where
  holds : Claim → Prop
  assumes : Root → Prop

variable {C A : Type} {T : Theory C A}

structure Body (T : Theory C A) where
  out : Export C
  imports : List (Export C)
  roots : List A
  derive : (∀ a ∈ roots, T.assumes a) →
    (∀ i ∈ imports, T.holds i.claim) → T.holds out.claim

/-- Offsets into the already checked prefix, newest first. Multiple consumers
may use the same offset. This language has no operation for consuming effects. -/
structure Row (T : Theory C A) where
  body : Body T
  sources : List Nat

variable [DecidableEq C] (permit : A → Bool)

/-- The entire ordered interface must match, including name, version and claim.
No offset resolves to a future row. No second definition of a key is allowed. -/
def check (env : List (Export C)) (r : Row T) : Bool :=
  decide (r.body.out.key ∉ env.map Export.key) &&
  r.body.roots.all permit &&
  decide (r.sources.map (fun n => env[n]?) = r.body.imports.map some)

def run (env : List (Export C)) : List (Row T) → Option (List (Export C))
  | [] => some env
  | r :: rs => if check permit env r then run (r.body.out :: env) rs else none

/-- An empty start and a consumer-selected target. -/
def admits (goal : Export C) (rows : List (Row T)) : Bool :=
  match run permit [] rows with
  | none => false
  | some env => decide (goal ∈ env)

/-- Each use points strictly backwards and names a different key, even if
two statements happen to have the same meaning. -/
theorem links {env : List (Export C)} {r : Row T} (ok : check permit env r = true) :
    (∀ a ∈ r.body.roots, permit a = true) ∧
    ∀ i ∈ r.body.imports, i ∈ env ∧ i.key ≠ r.body.out.key := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨ok.1.2, ?_⟩
  intro i hi
  have hm : some i ∈ r.body.imports.map some := List.mem_map.mpr ⟨i, hi, rfl⟩
  rw [← ok.2] at hm
  obtain ⟨n, _, he⟩ := List.mem_map.mp hm
  have prev := List.mem_of_getElem? he
  exact ⟨prev, fun eq => ok.1.1 (List.mem_map.mpr ⟨i, prev, eq⟩)⟩

theorem run_sound (trust : ∀ a, permit a = true → T.assumes a)
    {env result : List (Export C)} (valid : ∀ x ∈ env, T.holds x.claim)
    {rows : List (Row T)} (ok : run permit env rows = some result) :
    ∀ x ∈ result, T.holds x.claim := by
  induction rows generalizing env with
  | nil =>
    simp only [run, Option.some.injEq] at ok
    exact ok ▸ valid
  | cons r rs ih =>
    rw [run] at ok
    split at ok
    · rename_i h
      obtain ⟨licensed, earlier⟩ := links permit h
      refine ih ?_ ok
      rw [List.forall_mem_cons]
      exact ⟨r.body.derive (fun a ha => trust a (licensed a ha))
        (fun i hi => valid i (earlier i hi).1), valid⟩
    · cases ok

theorem sound (trust : ∀ a, permit a = true → T.assumes a)
    {goal : Export C} {rows : List (Row T)}
    (ok : admits permit goal rows = true) : T.holds goal.claim := by
  unfold admits at ok
  split at ok
  · cases ok
  · rename_i env he
    exact run_sound permit trust (by simp) he goal (of_decide_eq_true ok)

theorem run_append (env : List (Export C)) (xs ys : List (Row T)) :
    run permit env (xs ++ ys) = (run permit env xs).bind (fun e => run permit e ys) := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, run]
    split
    · exact ih _
    · rfl

/-- A different derivation may depend on different earlier versions and roots.
Once checked locally, every unchanged suffix has exactly its previous outcome. -/
theorem replace {pre tail : List (Row T)} {old new : Row T} {env : List (Export C)}
    (prefixOk : run permit [] pre = some env)
    (oldOk : check permit env old = true) (newOk : check permit env new = true)
    (same : old.body.out = new.body.out) :
    run permit [] (pre ++ old :: tail) = run permit [] (pre ++ new :: tail) := by
  rw [run_append, run_append, prefixOk]
  simp only [Option.bind_some, run, oldOk, newOk, ite_true, same]

#assert_std_axioms links sound replace

namespace Escrow

open PanZk.ZkLean.UpgradeFloor PanZk.Bushel

inductive Design where
  | iter | batch | single
  deriving DecidableEq

def code : Design → Code
  | .iter => .mk .spendOne .close .spendIter .refuse
  | .batch => .mk .spendOne .close .spendBatch .refuse
  | .single => .mk .spendOne .close .refuse .refuse

/-- For this deterministic interpreter even the resulting state on refusal
is observable. Preserving every outcome entails pointwise equality. -/
def Same (old new : Design) : Prop :=
  ∀ s op, evalStep (code old) s op = evalStep (code new) s op

theorem batch_same : Same .iter .batch := by
  rintro ⟨ph, b⟩ op
  cases ph with
  | expired => rfl
  | live =>
    cases op with
    | spendN k => exact (batch_agrees b k).symm
    | _ => rfl

/-- A replacement can still expire and spend one, while refusing spendN. -/
theorem single_floor : FloorStatement (code .single) := by
  refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩
  rintro ⟨ph, b⟩ op
  cases ph with
  | expired => exact Or.inr rfl
  | live =>
    cases op with
    | spendN k => exact Or.inr rfl
    | _ => exact Or.inl rfl

theorem single_loses_batch : ¬ Same .iter .single := by
  intro h
  cases h (.mk .live 2) (.spendN 2)

inductive Claim where
  | floor (d : Design)
  | same (old new : Design)
  | upgrade (old new : Design)
  deriving DecidableEq

def holds : Claim → Prop
  | .floor d => FloorStatement (code d)
  | .same x y => Same x y
  | .upgrade x y => FloorStatement (code y) ∧ Same x y

def escrow : Theory Claim Claim := ⟨holds, holds⟩

def permitOld (c : Claim) : Bool := decide (c = .floor .iter)

theorem trusted : ∀ a, permitOld a = true → escrow.assumes a := by
  intro a ha
  simp only [permitOld, decide_eq_true_eq] at ha
  subst a
  exact floor_self

def v1 : Export Claim := ⟨0, 1, .floor .iter⟩
def v2 : Export Claim := ⟨0, 2, .floor .batch⟩
def equality : Export Claim := ⟨1, 1, .same .iter .batch⟩
def target (old new : Design) : Export Claim := ⟨2, 1, .upgrade old new⟩

def root (e : Export Claim) : Row escrow :=
  ⟨⟨e, [], [e.claim], fun h _ => h _ List.mem_cons_self⟩, []⟩

def equalRow : Row escrow := ⟨⟨equality, [], [], fun _ _ => batch_same⟩, []⟩

def direct : Row escrow := ⟨⟨v2, [], [], fun _ _ => floor_upgraded⟩, []⟩

/-- Recover the new floor by transport from the previous version. -/
def viaOld : Row escrow where
  sources := [1, 0]
  body := {
    out := v2, imports := [v1, equality], roots := []
    derive := by
      intro _ h
      have floor : FloorStatement (code .iter) := h _ List.mem_cons_self
      have eq : Same .iter .batch := h equality (by simp)
      have steps : evalStep (code .iter) = evalStep (code .batch) :=
        funext fun s => funext (eq s)
      unfold FloorStatement at floor
      rw [steps] at floor
      exact floor
  }

def joinRow : Row escrow where
  sources := [0, 1]
  body := {
    out := target .iter .batch, imports := [v2, equality], roots := []
    derive := fun _ h => ⟨h _ List.mem_cons_self, h equality (by simp)⟩
  }

def plan (proof : Row escrow) := [root v1, equalRow, proof, joinRow]

theorem swapped (tail : List (Row escrow)) :
    run permitOld [] (plan viaOld ++ tail) = run permitOld [] (plan direct ++ tail) :=
  replace permitOld (pre := [root v1, equalRow]) (tail := joinRow :: tail)
    (env := [equality, v1]) (old := viaOld) (new := direct)
    (by decide) (by decide) (by decide) rfl

/-- Re-link just the needed rows of the direct proof under a receiver
that grants no external assumptions at all. -/
theorem no_roots :
    admits (fun _ => false) (target .iter .batch) [equalRow, direct, joinRow] = true :=
  by decide

/-! Rejected plans, one fixed plan each. -/

/-- A replacement that is itself the desired axiom needs permission for it.
The old proof's admission grants no such permission. -/
example : admits permitOld (target .iter .batch) (plan (root v2)) = false := by decide

/-- Swapped import sources. -/
example :
    admits permitOld (target .iter .batch) (plan {viaOld with sources := [0, 1]}) = false :=
  by decide

/-- An import at the wrong version. -/
example :
    admits permitOld (target .iter .batch)
      [root {v1 with version := 0}, equalRow, viaOld, joinRow] = false := by decide

def circular : Row escrow :=
  ⟨⟨v2, [v2], [], fun _ h => h _ List.mem_cons_self⟩, [0]⟩

/-- A row importing its own export. -/
example : admits permitOld v2 [circular] = false := by decide

/-- A second definition of a key at the same version. -/
example : admits permitOld v2 [direct, root {v1 with version := 2}] = false := by decide

/-- Receiver's measure of a live spendN call. Count Tab constructor results in
the source evaluation, including the starting Tab in iterSpend. This metric
excludes Nat work, compiled allocations, proof bytes and wall time. -/
def tabs (k : Nat) : Design → Nat
  | .iter => 1 + k
  | .batch | .single => 1

noncomputable def countedIter (b : Nat) : Nat → Tab × Nat
  | 0 => (.mk .live b, 1)
  | k+1 => let p := countedIter b k; (spend1 p.1, p.2 + 1)

noncomputable def counted (b k : Nat) : Design → Tab × Nat
  | .iter => countedIter b k
  | .batch => (.mk .live (subSat b k), 1)
  | .single => (.mk .live b, 1)

theorem meter_exact (b k : Nat) (d : Design) :
    counted b k d = (evalStep (code d) (.mk .live b) (.spendN k), tabs k d) := by
  cases d with
  | iter =>
    change countedIter b k = (iterSpend k (.mk .live b), 1 + k)
    induction k with
    | zero => rfl
    | succ k ih => rw [countedIter, ih]; rfl
  | _ => rfl

/-- Userspace screening for an open optimization under the existing class
policy. The receiver supplies the current design, proposed design and meter. -/
def screen (pol : AuthPolicy) (measure : Design → Nat) (old new : Design)
    (rows : List (Row escrow)) : Bool :=
  pol.openRatchet && decide (measure new + pol.ratchetDrop ≤ measure old) &&
  admits permitOld (target old new) rows

theorem screen_sound {pol : AuthPolicy} {measure : Design → Nat} {old new : Design}
    {rows : List (Row escrow)} (ok : screen pol measure old new rows = true) :
    pol.openRatchet = true ∧ measure new < measure old ∧
    FloorStatement (code new) ∧ Same old new := by
  simp only [screen, Bool.and_eq_true, decide_eq_true_eq] at ok
  have pos := pol.ratchetDrop_pos
  exact ⟨ok.1.1, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) ok.1.2,
    sound permitOld trusted ok.2⟩

/-- Pointwise preservation composes through arbitrary future calls. -/
theorem screen_history {pol : AuthPolicy} {measure : Design → Nat} {old new : Design}
    {rows : List (Row escrow)} (ok : screen pol measure old new rows = true)
    (s : Tab) (ops : List Op) :
    ops.foldl (evalStep (code old)) s = ops.foldl (evalStep (code new)) s := by
  have eq := (screen_sound ok).2.2.2
  rw [show evalStep (code old) = evalStep (code new) from funext (fun t => funext (eq t))]

/-- Under the tab meter at any batch size k, the iter to batch replacement
passes the screen exactly when ratchets are open, the policy's least drop
is at most k, and the rows admit the upgrade claim. -/
theorem screen_iter_batch (pol : AuthPolicy) (k : Nat) (rows : List (Row escrow)) :
    screen pol (tabs k) .iter .batch rows = true ↔
      pol.openRatchet = true ∧ pol.ratchetDrop ≤ k ∧
      admits permitOld (target .iter .batch) rows = true := by
  unfold screen
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨o, m⟩, a⟩
    have m := of_decide_eq_true m
    simp only [tabs] at m
    exact ⟨o, by omega, a⟩
  · rintro ⟨o, m, a⟩
    refine ⟨⟨o, decide_eq_true ?_⟩, a⟩
    simp only [tabs]
    omega

def policy : AuthPolicy := ⟨0#64, some 8⟩

/-- At least drop 8, both plans pass the screen at every batch size of
at least 8, and at no smaller one. -/
theorem admitted (k : Nat) :
    (screen policy (tabs k) .iter .batch (plan viaOld) = true ↔ 8 ≤ k) ∧
    (screen policy (tabs k) .iter .batch (plan direct) = true ↔ 8 ≤ k) := by
  have open_ : policy.openRatchet = true := by decide
  have drop : policy.ratchetDrop = 8 := by decide
  have viaOk : admits permitOld (target .iter .batch) (plan viaOld) = true := by decide
  have directOk : admits permitOld (target .iter .batch) (plan direct) = true := by decide
  simp only [screen_iter_batch, open_, drop, viaOk, directOk, true_and, and_true, and_self]

theorem loses_feature :
    FloorStatement (code .single) ∧ tabs 8 .single + policy.ratchetDrop ≤ tabs 8 .iter ∧
    ∀ rows, screen policy (tabs 8) .iter .single rows = false := by
  refine ⟨single_floor, by decide, fun rows => ?_⟩
  apply Bool.eq_false_iff.mpr
  exact fun ok => single_loses_batch (screen_sound ok).2.2.2

example : screen policy (tabs 7) .iter .batch (plan direct) = false := by decide

#assert_std_axioms swapped no_roots meter_exact screen_sound screen_history screen_iter_batch
  admitted loses_feature

end Escrow
end PanZk.Zkvm.ProofBody

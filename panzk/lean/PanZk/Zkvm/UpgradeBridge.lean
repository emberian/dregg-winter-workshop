import PanZk.Zkvm.ProofBody

/-!
# What can the two UpgradeFloor proofs export in common?

Denotation of the Scott terms in `floor_hol.rs::upgrade_gate_dag`, specialized to the
actual `UpgradeFloor` interpreter. See docs/notes/upgrade-bridge.md for the boundary
between these derivations, receipt verification and execution.
-/
namespace PanZk.Zkvm.UpgradeBridge

open PanZk.ZkLean.UpgradeFloor
open PanZk.Zkvm.ProofBody
open PanZk.Zkvm.ProofBody.Escrow

set_option autoImplicit false

namespace Hol

/-- All five constants remain arbitrary, even the two in the unused batch branch. -/
structure Symbols (N T : Type) where
  live : N → T
  expired : N → T
  pred : N → N
  iter : N → N → T
  sub : N → N → N

variable {N T : Type}
abbrev PhaseSel (T : Type) := T → T → T
abbrev OpSel (N T : Type) := T → T → (N → T) → T
abbrev Step (N T : Type) := PhaseSel T → N → OpSel N T → T
abbrev Tuple (T : Type) := (T → T → T → T → T) → T

def floor (m : Symbols N T) : Step N T := fun p b o =>
  p (o (m.live (m.pred b)) (m.expired b) (fun k => m.iter b k)) (m.expired b)

/-- The regression in the Rust DAG affects just the expired *spend* branch. -/
def step (m : Symbols N T) (regression : Bool) : Step N T := fun p b o =>
  o (p (m.live (m.pred b)) (m.expired (if regression then m.pred b else b)))
    (p (m.expired b) (m.expired b))
    (fun k => p (m.live (m.sub b k)) (m.expired b))

def dead (m : Symbols N T) : Step N T := fun p b o =>
  let same := p (m.live b) (m.expired b)
  o same same (fun _ => same)

def tuple (s : Step N T) (b : N) : Tuple T := fun f =>
  let live : PhaseSel T := fun x _ => x
  let expired : PhaseSel T := fun _ y => y
  let spend : OpSel N T := fun a _ _ => a
  let expire : OpSel N T := fun _ c _ => c
  f (s live b spend) (s live b expire) (s expired b spend) (s expired b expire)

/-- The universal equation follows by β-reduction, without any arithmetic laws. -/
theorem equation (m : Symbols N T) (b : N) :
    tuple (step m false) b = tuple (floor m) b := rfl

noncomputable def tabs : Symbols Nat Tab :=
  ⟨Tab.mk .live, Tab.mk .expired, predSat, fun b k => iterSpend k (.mk .live b), subSat⟩

theorem regression_fails : tuple (step tabs true) 1 ≠ tuple (floor tabs) 1 := by
  intro eq
  cases congrFun eq (fun _ _ x _ => x)

theorem dead_fails : tuple (dead tabs) 0 ≠ tuple (floor tabs) 0 := by
  intro eq
  cases congrFun eq (fun _ x _ _ => x)

/-- Even for this very step, no batch equality follows for uninterpreted symbols. -/
theorem batch_unconstrained :
    ∃ m : Symbols Nat Bool, (∀ b, tuple (step m false) b = tuple (floor m) b) ∧
      step m false (fun x _ => x) 0 (fun _ _ g => g 1) ≠
      floor m (fun x _ => x) 0 (fun _ _ g => g 1) :=
  ⟨⟨fun _ => true, fun _ => false, id, fun _ _ => false, Nat.sub⟩,
    equation _, by decide⟩

end Hol

/-- Four observable cells in the order used by the HOL term, for every free budget. -/
def Cells (c : Code) : Prop :=
  ∀ b, evalStep c (.mk .live b) .spend = .mk .live (predSat b) ∧
       evalStep c (.mk .live b) .expire = .mk .expired b ∧
       evalStep c (.mk .expired b) .spend = .mk .expired b ∧
       evalStep c (.mk .expired b) .expire = .mk .expired b

noncomputable def observations (c : Code) (b : Nat) : Hol.Tuple Tab := fun f =>
  f (evalStep c (.mk .live b) .spend) (evalStep c (.mk .live b) .expire)
    (evalStep c (.mk .expired b) .spend) (evalStep c (.mk .expired b) .expire)

theorem cells_iff (c : Code) :
    Cells c ↔ ∀ b, observations c b = Hol.tuple (Hol.floor Hol.tabs) b := by
  constructor
  · intro h b
    obtain ⟨hs, he, hx, hy⟩ := h b
    unfold observations
    rw [hs, he, hx, hy]
    rfl
  · intro h b
    exact ⟨congrFun (h b) (fun x _ _ _ => x), congrFun (h b) (fun _ x _ _ => x),
      congrFun (h b) (fun _ _ x _ => x), congrFun (h b) (fun _ _ _ x => x)⟩

/-- Identification of the proposed public code with the LHS of the interpreted equation.
The batch opcode plays no role in this identification. -/
theorem bind_step (batch : Act) (b : Nat) :
    observations (.mk .spendOne .close batch .refuse) b =
      Hol.tuple (Hol.step Hol.tabs false) b := rfl

theorem from_hol (batch : Act) : Cells (.mk .spendOne .close batch .refuse) :=
  (cells_iff _).mpr fun b => (bind_step batch b).trans (Hol.equation Hol.tabs b)

/-- The Lean regression uses a *shared* expired handler. Even the expire branch spends. -/
theorem different_regressions :
    observations (.mk .spendOne .close .spendBatch .spendOne) 1 ≠
      Hol.tuple (Hol.step Hol.tabs true) 1 := by
  intro eq
  cases congrFun eq (fun _ _ _ x => x)

/-- Only live batches remain. All expired operations use the very same act and k = 0. -/
def BatchSafe (c : Code) : Prop :=
  ∀ b k, FloorAllows (.mk .live b) (.spendN k) (evalStep c (.mk .live b) (.spendN k))

def BatchExact (c : Code) : Prop :=
  ∀ b k, evalStep c (.mk .live b) (.spendN k) = iterSpend k (.mk .live b)

theorem expired {c : Code} (h : Cells c) (b : Nat) (op : Op) :
    evalStep c (.mk .expired b) op = .mk .expired b := by
  cases c
  exact (h b).2.2.1

/-- Liveness forces both live cells except spend at zero. There, refusal agrees with
saturating predecessor. On expired tabs the reference itself is the unchanged state. -/
theorem from_lean {c : Code} (h : FloorStatement c) : Cells c := by
  intro b
  refine ⟨?_, (h.2 b).1, ?_, ?_⟩
  · cases b with
    | zero => exact (h.1 (.mk .live 0) .spend).elim id id
    | succ n => exact (h.2 n).2
  · exact (h.1 (.mk .expired b) .spend).elim id id
  · exact (h.1 (.mk .expired b) .expire).elim id id

theorem floor_iff (c : Code) : FloorStatement c ↔ Cells c ∧ BatchSafe c := by
  constructor
  · exact fun h => ⟨from_lean h, fun b k => h.1 (.mk .live b) (.spendN k)⟩
  · rintro ⟨h, batch⟩
    refine ⟨?_, fun b => ⟨(h b).2.1, (h (b+1)).1⟩⟩
    rintro ⟨ph, b⟩ op
    cases ph with
    | expired => exact Or.inr (expired h b op)
    | live =>
      cases op with
      | spend => exact Or.inl (h b).1
      | expire => exact Or.inl (h b).2.1
      | spendN k => exact batch b k

theorem same_iff (d : Design) : Same .iter d ↔ Cells (code d) ∧ BatchExact (code d) := by
  constructor
  · intro h
    refine ⟨fun b => ?_, fun b k => (h (.mk .live b) (.spendN k)).symm⟩
    exact ⟨(h (.mk .live b) .spend).symm, (h (.mk .live b) .expire).symm,
      (h (.mk .expired b) .spend).symm, (h (.mk .expired b) .expire).symm⟩
  · rintro ⟨h, batch⟩ ⟨ph, b⟩ op
    symm
    cases ph with
    | expired => exact expired h b op
    | live =>
      cases op with
      | spend => exact (h b).1
      | expire => exact (h b).2.1
      | spendN k => exact batch b k

theorem cells_insufficient :
    ∃ c, Cells c ∧ ¬ FloorStatement c := by
  refine ⟨.mk .spendOne .close .close .refuse, from_hol .close, ?_⟩
  intro h
  rcases h.1 (.mk .live 1) (.spendN 1) with e | e <;> cases e

theorem floor_insufficient :
    Cells (code .single) ∧ FloorStatement (code .single) ∧ ¬ Same .iter .single :=
  ⟨from_hol .refuse, single_floor, single_loses_batch⟩

/-- A replacement body for the existing equality export. The tuple supplies the
non-batch cases, induction discharges the separate live batch obligation. -/
def viaTable : Row escrow where
  sources := []
  body := {
    out := equality, imports := [], roots := []
    derive := fun _ _ => (same_iff .batch).mpr ⟨from_hol .spendBatch, batch_agrees⟩
  }

theorem interchangeable (tail : List (Row escrow)) :
    run (fun _ => false) [] (viaTable :: tail) = run (fun _ => false) [] (equalRow :: tail) :=
  ProofBody.replace _ (pre := []) (env := []) (tail := tail) (old := viaTable) (new := equalRow)
    rfl (by decide) (by decide) rfl

theorem linked :
    admits (fun _ => false) (target .iter .batch) [viaTable, direct, joinRow] = true := by
  unfold admits
  rw [interchangeable]
  exact no_roots

namespace Demo

/-- `lair/tests/upgrade_policy.rs` chooses between the two pinned designs by table digest.
Here the input is the result of that lookup. No other design is accepted. -/
def design (fast : Bool) : Design := if fast then .batch else .iter

def decode (selector k : Nat) : Option Op :=
  match selector with
  | 0 => some .spend
  | 1 => some .expire
  | 2 => some (.spendN k)
  | _ => none

def encode : Tab → Bool × Nat
  | .mk .live b => (false, b)
  | .mk .expired b => (true, b)

/-- Balance and number of calls to the tab constructor, including the initial tab. -/
def loop (b : Nat) : Nat → Nat × Nat
  | 0 => (b, 1)
  | k+1 => let r := loop b k; (r.1 - 1, r.2 + 1)

/-- Natural-number semantics of the two dispatch paths after a successful lookup.
The invalid-selector check precedes the expired test. -/
def eval (fast closed : Bool) (b selector k : Nat) : Option ((Bool × Nat) × Nat) :=
  match decode selector k with
  | none => none
  | some op =>
    if closed then some ((true, b), 1) else
    match op with
    | .spend => some ((false, b - 1), 1)
    | .expire => some ((true, b), 1)
    | .spendN n =>
      if fast then some ((false, b - n), 1)
      else let r := loop b n; some ((false, r.1), r.2)

theorem loop_eq (b k : Nat) : loop b k = (b - k, 1 + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loop, ih, Nat.sub_add_eq]
    rfl

theorem sub_eq (b k : Nat) : subSat b k = b - k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change predSat (subSat b k) = _
    rw [ih, Nat.sub_add_eq]
    cases b - k <;> rfl

theorem batch_eval (fast : Bool) (b k : Nat) :
    eval fast false b 2 k = some ((false, b - k), tabs k (design fast)) := by
  cases fast
  · change some ((false, (loop b k).1), (loop b k).2) = _
    rw [loop_eq]
    rfl
  · rfl

/-- The Lean model `eval` of both dispatch paths gives the exact interpreter output
even at zero and on overdraft, with invalid selectors rejected in both phases. -/
theorem eval_exact (fast closed : Bool) (b selector k : Nat) :
    (eval fast closed b selector k).map Prod.fst =
      (decode selector k).map (fun op =>
        encode (evalStep (code (design fast)) (.mk (if closed then .expired else .live) b) op)) := by
  match selector with
  | 0 => cases closed <;> cases fast <;> cases b <;> rfl
  | 1 => cases closed <;> cases fast <;> rfl
  | 2 =>
    cases closed with
    | true => cases fast <;> rfl
    | false =>
      rw [batch_eval]
      have h : evalStep (code (design fast)) (.mk .live b) (.spendN k) = .mk .live (b - k) := by
        rw [← sub_eq]
        cases fast
        · exact (batch_agrees b k).symm
        · rfl
      change some (false, b - k) =
        some (encode (evalStep (code (design fast)) (.mk .live b) (.spendN k)))
      rw [h]
      rfl
  | _+3 => rfl

theorem run_preserved (closed : Bool) (b selector k : Nat) :
    (eval false closed b selector k).map Prod.fst = (eval true closed b selector k).map Prod.fst := by
  rw [eval_exact, eval_exact]
  have same : Same .iter .batch := viaTable.body.derive (by simp [viaTable]) (by simp [viaTable])
  have h : evalStep (code (design false)) = evalStep (code (design true)) :=
    funext fun s => funext (same s)
  rw [h]

/-- All balances fit the input width, and a 128-bit counter can include the initial
tab even on the largest 64-bit batch. This is a range bound, not a run-time bound. -/
theorem ranges (fast closed : Bool) (b selector k : BitVec 64)
    {result : Bool × Nat} {count : Nat}
    (h : eval fast closed b.toNat selector.toNat k.toNat = some (result, count)) :
    result.2 < 2^64 ∧ count < 2^128 := by
  have hb := b.isLt
  have hk := k.isLt
  generalize selector.toNat = s at h
  match s with
  | 0 | 1 =>
    cases closed <;> simp [eval, decode] at h <;> rcases h with ⟨rfl, rfl⟩ <;> dsimp <;> omega
  | 2 =>
    cases closed with
    | true => simp [eval, decode] at h; rcases h with ⟨rfl, rfl⟩; dsimp; omega
    | false =>
      rw [batch_eval] at h
      cases h
      cases fast <;> simp [tabs, design] <;> omega
  | _+3 => cases h

example :
    eval false false 13 2 8 = some ((false, 5), 9) ∧
    eval true false 13 2 8 = some ((false, 5), 1) := by decide

/-- Preimages used by the receiver after resolving the table and the reflected
constructor term. Action tags are in constructor order, excluding any mode byte. -/
abbrev Methods := List (Nat × Bool × Bool)

def methods : Methods := [(0, false, false), (1, true, false), (2, false, true)]

def tag : Act → Nat
  | .refuse => 0
  | .close => 1
  | .spendOne => 2
  | .spendBatch => 3
  | .spendIter => 4

def tags : Code → List Nat
  | .mk s e n x => [tag s, tag e, tag n, tag x]

def lookup (table : Methods) (acts : List Nat) : Option Design :=
  if table ≠ methods then none
  else if acts = [2, 1, 4, 0] then some .iter
  else if acts = [2, 1, 3, 0] then some .batch
  else none

theorem lookup_exact (table : Methods) (acts : List Nat) (d : Design) :
    lookup table acts = some d ↔
      table = methods ∧ acts = tags (code d) ∧ (d = .iter ∨ d = .batch) := by
  unfold lookup
  split
  · simp [*]
  · rename_i h
    have ht := Classical.byContradiction h
    subst table
    split
    · subst acts
      cases d <;> decide
    · split
      · subst acts
        cases d <;> decide
      · cases d <;> simp [code, tags, tag, *]

/-- The rootless plan passes the existing open ratchet, so every finite continuation
has the same final tab under the two resolved programs. -/
theorem installed_history (old new : Design)
    (ho : lookup methods [2, 1, 4, 0] = some old)
    (hn : lookup methods [2, 1, 3, 0] = some new)
    (s : Tab) (ops : List Op) :
    ops.foldl (evalStep (code old)) s = ops.foldl (evalStep (code new)) s := by
  have h₁ : Design.iter = old := Option.some.inj ho
  have h₂ : Design.batch = new := Option.some.inj hn
  subst old new
  exact screen_history (pol := policy) (measure := tabs 8)
    (rows := [viaTable, direct, joinRow]) (by decide) s ops

end Demo

#assert_std_axioms Hol.equation Hol.regression_fails Hol.dead_fails Hol.batch_unconstrained cells_iff bind_step
  from_hol different_regressions from_lean floor_iff same_iff cells_insufficient
  floor_insufficient interchangeable linked Demo.batch_eval Demo.eval_exact Demo.run_preserved
  Demo.ranges Demo.lookup_exact Demo.installed_history

end PanZk.Zkvm.UpgradeBridge

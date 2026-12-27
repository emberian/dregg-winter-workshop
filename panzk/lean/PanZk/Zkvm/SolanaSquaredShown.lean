-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredL2

/-!
# What a run shows its verifiers

A theorem about an account under a key needs that the key's proofs are true. Said of every proof there could be, `∀ st p, be.leg vk st p = true → …`,
that is false of a proof system whose proofs are shorter than its witnesses: false statements have accepted proofs, which nobody finds. A
theorem with that premise says nothing about the system that runs. What can be asked, and what a proof system is measured by, is that the proofs
**that were shown** are true.

The kernel puts finitely many questions to its verifiers, and they can be written down before any is answered: `Action.asks`, `asksAll`. It
does the same with a backend that says no to every other question (`apply_shown`, `applyAll_shown`). So a theorem that holds for every backend
holds with its premises about `be.shown cfg s act`, or `be.shownAll cfg s acts`: there `∀ st p` is over the proofs the run showed (`only_leg`,
`floorSound_only`).
-/

namespace PanZk.Zkvm.SolanaSquared

variable {P : Type}

/-- One question the kernel puts to a verifier, with the proof it was shown. -/
inductive Question (P : Type) where
  | builtin (st : SvmStatement) (p : P)
  | bytecode (st : SvmStatement) (p : P)
  | ordered (st : SvmStatement) (p : P)
  | leg (vk : Digest) (st : LegStatement) (p : P)
  | handover (vk tx : Digest) (k : Key) (n : Nat) (next : Digest) (p : P)
  | floor (f vk : Digest) (p : P)
  /-- That the entry `d` does not stay in the state with the root `r`, with the proof shown of it. The kernel never asks it; a
  batch that gives an entry back claims it (`Book.Meaning.stuck`), and the book's theorems take it of the claims shown. -/
  | stuck (r : Digest) (d : Deposit) (p : P)

open Classical in
/-- The verifiers of `be`, asked nothing but `C`: to every other question the answer is no. The kernel puts no `stuck`; a batch
that gives an entry back does, and it is answered like the rest. -/
noncomputable def Backend.only (be : Backend P) (C : List (Question P)) : Backend P where
  builtin st p := decide (Question.builtin st p ∈ C) && be.builtin st p
  bytecode st p := decide (Question.bytecode st p ∈ C) && be.bytecode st p
  ordered st p := decide (Question.ordered st p ∈ C) && be.ordered st p
  leg vk st p := decide (Question.leg vk st p ∈ C) && be.leg vk st p
  handover vk tx k n next p := decide (Question.handover vk tx k n next p ∈ C) && be.handover vk tx k n next p
  floor f vk p := decide (Question.floor f vk p ∈ C) && be.floor f vk p
  stuck r d p := decide (Question.stuck r d p ∈ C) && be.stuck r d p

section Only
variable {be : Backend P} {C : List (Question P)}

theorem only_leg {vk : Digest} {st : LegStatement} {p : P} :
    (be.only C).leg vk st p = true ↔ Question.leg vk st p ∈ C ∧ be.leg vk st p = true := by
  simp [Backend.only]

theorem only_floor {f vk : Digest} {p : P} : (be.only C).floor f vk p = true ↔ Question.floor f vk p ∈ C ∧ be.floor f vk p = true := by
  simp [Backend.only]

theorem only_stuck {r : Digest} {d : Deposit} {p : P} : (be.only C).stuck r d p = true ↔ Question.stuck r d p ∈ C ∧ be.stuck r d p = true := by
  simp [Backend.only]

theorem only_handover {vk tx : Digest} {k : Key} {n : Nat} {next : Digest} {p : P} :
    (be.only C).handover vk tx k n next p = true ↔ Question.handover vk tx k n next p ∈ C ∧ be.handover vk tx k n next p = true := by
  simp [Backend.only]

/-- That a key keeps to a floor, among the proofs asked about. -/
theorem floorHolds_only {allows : Floors} {f vk : Digest} :
    FloorHolds (be.only C) allows f vk ↔ ∀ st p, Question.leg vk st p ∈ C → be.leg vk st p = true → allows f st :=
  ⟨fun h st p m ok => h st p (only_leg.2 ⟨m, ok⟩), fun h st p ok => h st p (only_leg.1 ok).1 (only_leg.1 ok).2⟩

/-- **What `FloorSound` asks of a run**: a floor proof that was shown and accepted is true of the legs that were shown and accepted. -/
theorem floorSound_only {allows : Floors} :
    FloorSound (be.only C) allows ↔ ∀ f vk p, Question.floor f vk p ∈ C → be.floor f vk p = true →
      ∀ st q, Question.leg vk st q ∈ C → be.leg vk st q = true → allows f st :=
  ⟨fun h f vk p m ok => floorHolds_only.1 (h f vk p (only_floor.2 ⟨m, ok⟩)),
   fun h f vk p ok => floorHolds_only.2 (h f vk p (only_floor.1 ok).1 (only_floor.1 ok).2)⟩

end Only

/-! ## The questions of a run -/

/-- The questions a list of legs puts, each of the account as the legs before it left it. -/
def legAsks (tx : Digest) (slot : Nat) : Ledger → List (Leg P) → List (Question P)
  | _, [] => []
  | l, g :: gs =>
    match get g.key l with
    | some (.vk v) => .leg v.vk (v.states tx slot g) g.proof :: legAsks tx slot (put g.key (.vk (v.after g)) l) gs
    | _ => []

def Evidence.asks (st : SvmStatement) : Evidence P → Question P
  | .builtin p => .builtin st p
  | .bytecode p => .bytecode st p
  | .ordered p => .ordered st p

def floorAsks (floor : Option Digest) (vk : Digest) (p : P) : List (Question P) :=
  match floor with
  | none => []
  | some f => [.floor f vk p]

/-- **The questions an action puts to the verifiers** from the state `s`: these at most, the kernel stops at the first no. -/
def Action.asks (cfg : Config) (s : L2State) : Action P → List (Question P)
  | .exec e => e.evidence.asks (statementOf s e) ::
      match writeAll cfg s.accounts e.writes with
      | none => []
      | some (l, _) => legAsks e.tx s.slot l e.legs
  | .create vk floor _ _ p => floorAsks floor vk p
  | .upgrade k vk skip auth p =>
    match get k s.accounts with
    | some (.vk v) => .handover v.vk (cfg.handoverTx k (v.nonce + skip) vk) k (v.nonce + skip) vk auth :: floorAsks v.floor vk p
    | _ => []
  | _ => []

/-- The questions of a batch, each action's from the state the ones before it left. -/
def asksAll (cfg : Config) (be : Backend P) : L2State → List (Action P) → List (Question P)
  | _, [] => []
  | s, a :: as => a.asks cfg s ++
    match apply cfg be s a with
    | none => []
    | some s' => asksAll cfg be s' as

/-- The verifiers, asked what the action `act` asks from `s`. -/
noncomputable def Backend.shown (be : Backend P) (cfg : Config) (s : L2State) (act : Action P) : Backend P := be.only (act.asks cfg s)

/-- The verifiers, asked what the batch `acts` asks from `s`. -/
noncomputable def Backend.shownAll (be : Backend P) (cfg : Config) (s : L2State) (acts : List (Action P)) : Backend P :=
  be.only (asksAll cfg be s acts)

/-! ## A run is the same when nothing else can be asked -/

section Same
variable {be : Backend P} {C : List (Question P)}

theorem legAll_only {cfg : Config} {tx : Digest} {slot : Nat} : ∀ (gs : List (Leg P)) (l : Ledger), (∀ c ∈ legAsks tx slot l gs, c ∈ C) →
    legAllCfg cfg (be.only C) tx slot l gs = legAllCfg cfg be tx slot l gs
  | [], _, _ => rfl
  | g :: gs, l, h => by
    cases e : get g.key l with
    | none => simp only [legAllCfg, legCfg, e]
    | some a =>
      cases a with
      | svm => simp only [legAllCfg, legCfg, e]
      | mint => simp only [legAllCfg, legCfg, e]
      | vk v =>
        simp only [legAsks, e] at h
        have same : (be.only C).leg v.vk (v.states tx slot g) g.proof = be.leg v.vk (v.states tx slot g) g.proof := by
          simp [Backend.only, h _ List.mem_cons_self]
        have rest := legAll_only (cfg := cfg) (tx := tx) (slot := slot) gs (put g.key (.vk (v.after g)) l) fun c m => h c (List.mem_cons_of_mem _ m)
        simp only [legAllCfg, legCfg, e, same]
        split
        · rfl
        · rename_i l' el
          split at el
          · obtain rfl := Option.some.inj el; exact rest
          · cases el

theorem evidenceOk_only {st : SvmStatement} {ev : Evidence P} (m : ev.asks st ∈ C) : evidenceOk (be.only C) st ev = evidenceOk be st ev := by
  cases ev <;> simp only [Evidence.asks] at m <;> simp [evidenceOk, Backend.only, m]

theorem admits_only {floor : Option Digest} {vk : Digest} {p : P} (h : ∀ c ∈ floorAsks floor vk p, c ∈ C) :
    admits (be.only C) floor vk p = admits be floor vk p := by
  cases floor with
  | none => rfl
  | some f => simp [admits, Backend.only, h _ List.mem_cons_self]

/-- An action does the same with verifiers that answer its questions and no others. -/
theorem apply_only {cfg : Config} {s : L2State} {act : Action P} (h : ∀ c ∈ act.asks cfg s, c ∈ C) :
    apply cfg (be.only C) s act = apply cfg be s act := by
  cases act with
  | exec e =>
    have h1 : e.evidence.asks (statementOf s e) ∈ C := h _ List.mem_cons_self
    have h2 : ∀ l w, writeAll cfg s.accounts e.writes = some (l, w) → legAllCfg cfg (be.only C) e.tx s.slot l e.legs = legAllCfg cfg be e.tx s.slot l e.legs := by
      intro l w ew
      refine legAll_only (cfg := cfg) _ _ fun c m => h c (List.mem_cons_of_mem _ ?_)
      rw [ew]; exact m
    show exec cfg (be.only C) s e = exec cfg be s e
    unfold exec clear
    rw [evidenceOk_only h1]
    cases ew : writeAll cfg s.accounts e.writes with
    | none => rfl
    | some x => obtain ⟨l, w⟩ := x; simp only [h2 l w ew]
  | create vk floor c n p =>
    have h1 : ∀ c ∈ floorAsks floor vk p, c ∈ C := h
    simp only [apply, admits_only h1]
  | upgrade k vk skip auth p =>
    cases e : get k s.accounts with
    | none => simp only [apply, e]
    | some a =>
      cases a with
      | svm => simp only [apply, e]
      | mint => simp only [apply, e]
      | vk v =>
        simp only [Action.asks, e] at h
        have same : (be.only C).handover v.vk (cfg.handoverTx k (v.nonce + skip) vk) k (v.nonce + skip) vk auth =
            be.handover v.vk (cfg.handoverTx k (v.nonce + skip) vk) k (v.nonce + skip) vk auth := by
          simp [Backend.only, h _ List.mem_cons_self]
        simp only [apply, e, rekey, same, admits_only fun c m => h c (List.mem_cons_of_mem _ m)]
  | register => rfl
  | draw => rfl
  | deposit => rfl
  | refund => rfl
  | tick => rfl

theorem applyAll_only {cfg : Config} : ∀ (acts : List (Action P)) {s : L2State}, (∀ c ∈ asksAll cfg be s acts, c ∈ C) →
    applyAll cfg (be.only C) s acts = applyAll cfg be s acts
  | [], _, _ => rfl
  | a :: as, s, h => by
    have one := apply_only (be := be) fun c m => h c (List.mem_append_left _ m)
    simp only [applyAll, one]
    cases e : apply cfg be s a with
    | none => rfl
    | some s' =>
      refine applyAll_only as fun c m => h c (List.mem_append_right _ ?_)
      rw [e]; exact m

/-- **An action does what it does by the proofs it shows.** -/
theorem apply_shown {cfg : Config} {s : L2State} {act : Action P} : apply cfg (be.shown cfg s act) s act = apply cfg be s act :=
  apply_only fun _ m => m

/-- **A batch does what it does by the proofs it shows.** -/
theorem applyAll_shown {cfg : Config} {s : L2State} {acts : List (Action P)} :
    applyAll cfg (be.shownAll cfg s acts) s acts = applyAll cfg be s acts :=
  applyAll_only _ fun _ m => m

end Same

#assert_std_axioms only_leg only_handover floorSound_only apply_shown applyAll_shown

end PanZk.Zkvm.SolanaSquared

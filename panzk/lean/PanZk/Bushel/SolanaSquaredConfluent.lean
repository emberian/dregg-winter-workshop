-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.SolanaSquaredInterop

/-!
# Coordination-free calls on SolanaSquared: a set of them is one state, in whatever order and legs they come

A leg of a `VkAccount` states the account's nonce and commitment, so somebody orders the legs. Who makes a call need not: a call of
the class's `ConfluentClass` is signed by itself, without a nonce or a state, and whoever has a set of them puts it into legs. Such a
leg is a `Session` in the mode `confluent`: every call is of the class (`Host.Says.unordered`), and the count its commitment has stays.

* `orderless`: two runs of such legs from one account, cut into legs and ordered in any way, with any call delivered any number of
  times, that have the same set of calls end at the same commitment, with the same balances of every asset. Or two of the states the
  legs showed have one commitment.
* `value_is_ordered`, `noncommuting_is_ordered`: a call that moved something, or that does not commute with another, is in no
  `ConfluentClass`, whoever wrote it; `confluent_leg_moves_nothing` is this of a leg.
* `board`: any bushel with a board, a set of what principals posted (delegations, mail, votes, advertised intents). Posting is in its
  `ConfluentClass`, with the class the bushel had.
-/

namespace PanZk.Bushel.SolanaSquaredInterop

open PanZk.Bushel
open PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared (Backend LegStatement VkAccount)

set_option autoImplicit false

variable {B : BushelSpec}

/-! ## What cannot be coordination-free -/

/-- **What moves value is ordered.** No `ConfluentClass` of a step has a call that was once accepted with a delta. -/
theorem value_is_ordered (C : ConfluentClass B.step) {c : AuthCtx} {p : B.Params} {s s' : B.State} {o : B.Op} {ds : DeltaVec}
    (h : B.step c p s o = .accepted (s', ds)) (moves : ds ≠ []) : C.isConfluent o = false := by
  cases e : C.isConfluent o with
  | false => rfl
  | true => exact absurd ((C.proof p).quiet c s o s' ds e h) moves

/-- **What does not commute is ordered**: of two calls whose order shows in some state, one is in no `ConfluentClass`. -/
theorem noncommuting_is_ordered (C : ConfluentClass B.step) {p : B.Params} {s : B.State} {a b : B.Call}
    (h : B.next p a (B.next p b s) ≠ B.next p b (B.next p a s)) : C.isConfluent a.2 = false ∨ C.isConfluent b.2 = false := by
  cases ea : C.isConfluent a.2 with
  | false => exact .inl rfl
  | true =>
    cases eb : C.isConfluent b.2 with
    | false => exact .inr rfl
    | true => exact absurd ((C.proof p).comm s a b ea eb) h

/-- What a call that is repeated does twice is ordered. -/
theorem repeating_is_ordered (C : ConfluentClass B.step) {p : B.Params} {s : B.State} {a : B.Call}
    (h : B.next p a (B.next p a s) ≠ B.next p a s) : C.isConfluent a.2 = false := by
  cases ea : C.isConfluent a.2 with
  | false => rfl
  | true => exact absurd ((C.proof p).idem s a ea) h

/-! ## Legs of coordination-free calls -/

theorem journal_quiet (K : Host B) : ∀ (l : List B.Call) (n : Nat) (s : B.State), (∀ c ∈ l, B.confluent.isConfluent c.2 = true) →
    movedBy (B.journal K.H .localPeer K.p n s l).1 = []
  | [], _, _, _ => rfl
  | x :: l, n, s, h => by
    have rest := fun n s => journal_quiet K l n s fun c m => h c (List.mem_cons_of_mem _ m)
    cases e : B.step x.1 K.p s x.2 with
    | accepted r =>
      obtain ⟨s', ds⟩ := r
      have q := (B.confluent.proof K.p).quiet x.1 s x.2 s' ds (h x List.mem_cons_self) e
      subst q
      simp only [BushelSpec.journal, B.exec_accepted K.H .localPeer K.p n s s' [] x e, movedBy, rest, List.append_nil]
    | refused r => simp only [BushelSpec.journal, B.exec_refused K.H .localPeer K.p n s x r e, movedBy, rest]

/-- **A leg of coordination-free calls moves nothing**, and its commitment is of the count it started from and the state its calls leave. -/
theorem confluent_leg_moves_nothing {K : Host B} {st : LegStatement} {x : Session B} (says : K.Says st x) (m : x.mode = .confluent) :
    (∀ a, DeltaVec.net st.deltas a = 0) ∧ st.after = K.H (x.n, B.fold K.p x.s x.calls) := by
  refine ⟨fun a => ?_, ?_⟩
  · rw [says.deltas, Host.entries, journal_quiet K _ _ _ (says.unordered m)]; simp
  · rw [says.after]; simp only [Host.count, m]; rfl

/-- Legs of coordination-free calls of the account at `k`, one after another: the calls of all, and the states they showed. -/
inductive Batches {P : Type} (be : Backend P) (K : Host B) (open_ : Reading P B) (k : Digest50) :
    List B.Call → List (Nat × B.State) → VkAccount → VkAccount → Prop where
  | nil (v : VkAccount) : Batches be K open_ k [] [] v v
  | leg {v w : VkAccount} {cs : List B.Call} {Q : List (Nat × B.State)} (tx : Digest50) (slot : Nat) (g : SolanaSquared.Leg P)
      (key : g.key = k) (ok : be.leg v.vk (v.states tx slot g) g.proof = true)
      (mode : (open_ v.vk (v.states tx slot g) g.proof).mode = .confluent) (rest : Batches be K open_ k cs Q (v.after g) w) :
      Batches be K open_ k ((open_ v.vk (v.states tx slot g) g.proof).calls ++ cs)
        (((open_ v.vk (v.states tx slot g) g.proof).n, (open_ v.vk (v.states tx slot g) g.proof).s) ::
          (K.count (open_ v.vk (v.states tx slot g) g.proof), K.last (open_ v.vk (v.states tx slot g) g.proof)) :: Q) v w

section Orderless

variable {P : Type} {be : Backend P} {K : Host B} {open_ : Reading P B} {k : Digest50}

/-- What such legs come to: the fold of their calls, at the count they started from. -/
theorem batches_fold {cs : List B.Call} {Q : List (Nat × B.State)} {v w : VkAccount} (b : Batches be K open_ k cs Q v w) :
    Hosted be K open_ v.vk → ∀ {n : Nat} {s : B.State}, v.commitment = K.H (n, s) →
      (w.commitment = K.H (n, B.fold K.p s cs) ∧ (∀ a, SolanaSquared.net w.port a = SolanaSquared.net v.port a) ∧
        w.vk = v.vk ∧ w.floor = v.floor ∧ ∀ c ∈ cs, B.confluent.isConfluent c.2 = true) ∨ Broken K.H ((n, s) :: Q) := by
  induction b with
  | nil v => exact fun _ n s h => .inl ⟨h, fun _ => rfl, rfl, rfl, fun _ m => by cases m⟩
  | @leg v w cs Q tx slot g key ok mode _ ih =>
    intro hosted n s h
    have says := hosted _ _ ok
    generalize open_ v.vk (v.states tx slot g) g.proof = x at says mode ⊢
    rcases same_or_broken (Q := (n, s) :: (x.n, x.s) :: (K.count x, K.last x) :: Q) List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self) (h.symm.trans says.before) with eq | b
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨quiet, after⟩ := confluent_leg_moves_nothing says mode
      have stays : K.count x = x.n := by simp only [Host.count, mode]
      rcases ih (show Hosted be K open_ (v.after g).vk from hosted) (show (v.after g).commitment = _ from after) with ⟨c, p, vk, fl, all⟩ | b
      · refine .inl ⟨?_, fun a => ?_, vk, fl, fun y m => ?_⟩
        · rw [c, BushelSpec.fold, BushelSpec.fold, BushelSpec.fold, List.foldl_append]
        · rw [p a]
          show SolanaSquared.net (SolanaSquared.adjust v.port (SolanaSquared.ofDeltas g.deltas)) a = _
          have q := quiet a
          change DeltaVec.net g.deltas a = 0 at q
          rw [SolanaSquared.net_adjust, SolanaSquared.net_ofDeltas, q, Int.add_zero]
        · rcases List.mem_append.1 m with m | m
          · exact says.unordered mode y m
          · exact all y m
      · refine .inr (b.mono fun y m => ?_)
        rw [stays]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    · exact .inr b

/-- **Order does not matter, nor how often, nor how the calls are cut into legs.** Two runs of legs of coordination-free calls from one
account with the same set of calls end at one commitment and the same balances. Nobody who made a call has to know a nonce or a state
of the account. -/
theorem orderless {cs ds : List B.Call} {Q R : List (Nat × B.State)} {v w u : VkAccount} (hosted : Hosted be K open_ v.vk) {n : Nat}
    {s : B.State} (at_ : v.commitment = K.H (n, s)) (one : Batches be K open_ k cs Q v w) (other : Batches be K open_ k ds R v u)
    (same : ∀ c, c ∈ cs ↔ c ∈ ds) :
    (w.commitment = u.commitment ∧ ∀ a, SolanaSquared.net w.port a = SolanaSquared.net u.port a) ∨
      Broken K.H ((n, s) :: Q ++ R) := by
  rcases batches_fold one hosted at_ with ⟨c, p, _, _, all⟩ | b
  · rcases batches_fold other hosted at_ with ⟨c', p', _, _, all'⟩ | b
    · refine .inl ⟨?_, fun a => (p a).trans (p' a).symm⟩
      rw [c, c', (B.confluent_iconfluent K.p).converge cs ds s all all' same]
    · exact .inr (b.mono fun y m => by
        rcases List.mem_cons.1 m with rfl | m
        · exact List.mem_cons_self
        · exact List.mem_append_right _ m)
  · exact .inr (b.mono fun y m => List.mem_append_left _ m)

end Orderless

/-! ## A board beside any bushel -/

section Boards

/-- What was posted: by whom, and what. -/
abbrev Posts (M : Type) := PrincipalId × M → Bool

def Posts.with {M : Type} [DecidableEq M] (b : Posts M) (x : PrincipalId × M) : Posts M := fun y => decide (y = x) || b y

theorem Posts.with_comm {M : Type} [DecidableEq M] (b : Posts M) (x y : PrincipalId × M) : (b.with x).with y = (b.with y).with x := by
  funext z; simp only [Posts.with]; rw [← Bool.or_assoc, ← Bool.or_assoc, Bool.or_comm (decide (z = y))]

theorem Posts.with_idem {M : Type} [DecidableEq M] (b : Posts M) (x : PrincipalId × M) : (b.with x).with x = b.with x := by
  funext z; simp only [Posts.with]; rw [← Bool.or_assoc, Bool.or_self]

variable (B) in
/-- One step of a bushel with a board. Who may post is fixed with the board: were it in the state, posts would not commute with what
changes it. -/
def boardStep (M : Type) [DecidableEq M] (may : PrincipalId → Bool) :
    StepFn (B.State × Posts M) B.Params (B.Op ⊕ M) (Option B.Refusal) := fun c p s o =>
  match o with
  | .inl o =>
    match B.step c p s.1 o with
    | .accepted r => .accepted ((r.1, s.2), r.2)
    | .refused r => .refused (some r)
  | .inr m => if may c.caller then .accepted ((s.1, s.2.with (c.caller, m)), []) else .refused none

theorem boardStep_op {M : Type} [DecidableEq M] {may : PrincipalId → Bool} (p : B.Params) (c : AuthCtx) (o : B.Op) (s : B.State × Posts M) :
    stepNext (boardStep B M may) p (c, .inl o) s = (B.next p (c, o) s.1, s.2) := by
  simp only [stepNext, boardStep, BushelSpec.next]
  cases B.step c p s.1 o <;> rfl

theorem boardStep_post {M : Type} [DecidableEq M] {may : PrincipalId → Bool} (p : B.Params) (c : AuthCtx) (m : M) (s : B.State × Posts M) :
    stepNext (boardStep B M may) p (c, .inr m) s = (s.1, if may c.caller then s.2.with (c.caller, m) else s.2) := by
  simp only [stepNext, boardStep]
  cases may c.caller <;> rfl

variable (B) in
/-- **A bushel with a board.** Its operations are the bushel's, and posting, which is coordination-free beside whatever the bushel had
that is. -/
def board (M : Type) [DecidableEq M] (may : PrincipalId → Bool) : BushelSpec where
  State := B.State × Posts M
  Params := B.Params
  Op := B.Op ⊕ M
  Refusal := Option B.Refusal
  init p := (B.init p, fun _ => false)
  step := boardStep B M may
  confluent :=
    { isConfluent := fun | .inl o => B.confluent.isConfluent o | .inr _ => true
      proof := fun p =>
        { quiet := fun c s o s' ds i h => by
            cases o with
            | inl o =>
              simp only [boardStep] at h
              split at h
              · rename_i r e; cases h; exact (B.confluent.proof p).quiet c s.1 o r.1 r.2 i e
              · cases h
            | inr m =>
              simp only [boardStep] at h
              split at h
              · cases h; rfl
              · cases h
          comm := fun s a b ha hb => by
            obtain ⟨c, o⟩ := a
            obtain ⟨d, q⟩ := b
            cases o <;> cases q <;> simp only [boardStep_op, boardStep_post]
            · rename_i o q; exact congrArg (·, s.2) ((B.confluent.proof p).comm s.1 (c, o) (d, q) ha hb)
            · rename_i m l
              refine congrArg (s.1, ·) ?_
              by_cases x : may c.caller = true <;> by_cases y : may d.caller = true <;>
                simp only [x, y, ite_true, ite_false, Bool.false_eq_true]
              exact Posts.with_comm _ _ _
          idem := fun s a ha => by
            obtain ⟨c, o⟩ := a
            cases o <;> simp only [boardStep_op, boardStep_post]
            · rename_i o; exact congrArg (·, s.2) ((B.confluent.proof p).idem s.1 (c, o) ha)
            · refine congrArg (s.1, ·) ?_
              split
              · exact Posts.with_idem _ _
              · rfl } }
  cohort p s := B.cohort p s.1
  Inv p s := B.Inv p s.1
  inv_init := B.inv_init
  inv_step c p s o s' ds i h := by
    cases o with
    | inl o =>
      simp only [boardStep] at h
      split at h
      · rename_i r e; cases h; exact B.inv_step c p s.1 o r.1 r.2 i e
      · cases h
    | inr m =>
      simp only [boardStep] at h
      split at h
      · cases h; exact i
      · cases h

/-- What is posted stays, and only who may post does. -/
theorem board_keeps {M : Type} [DecidableEq M] {may : PrincipalId → Bool} (p : B.Params) (x : (board B M may).Call)
    (s : B.State × Posts M) (y : PrincipalId × M) :
    ((board B M may).next p x s).2 y = true ↔ s.2 y = true ∨ (may y.1 = true ∧ y.1 = x.1.caller ∧ x.2 = .inr y.2) := by
  obtain ⟨c, o⟩ := x
  obtain ⟨q, m'⟩ := y
  cases o with
  | inl o =>
    show (stepNext (boardStep B M may) p (c, .inl o) s).2 _ = true ↔ _
    rw [boardStep_op]; simp
  | inr m =>
    show (stepNext (boardStep B M may) p (c, .inr m) s).2 _ = true ↔ _
    rw [boardStep_post]
    by_cases h : may c.caller = true
    · simp only [h, ite_true, Posts.with, Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | r)
        · exact .inr ⟨h, rfl, rfl⟩
        · exact .inl r
      · rintro (r | ⟨_, rfl, e⟩)
        · exact .inr r
        · exact .inl ⟨rfl, (Sum.inr.inj e).symm⟩
    · simp only [h, ite_false, Bool.false_eq_true]
      constructor
      · exact .inl
      · rintro (r | ⟨a, e, _⟩)
        · exact r
        · exact absurd (e ▸ a) h

/-- The host of a bushel with a board: a post is no money. -/
def Host.board (K : Host B) (M : Type) [DecidableEq M] (may : PrincipalId → Bool) (H : Nat × (B.State × Posts M) → Digest50)
    (admits : LegStatement → Session (board B M may) → Prop) : Host (board B M may) where
  p := K.p
  H := H
  sense := K.sense
  held s := K.held s.1
  books c s o s' ds i h a := by
    cases o with
    | inl o =>
      change boardStep B M may c K.p s (.inl o) = _ at h
      simp only [boardStep] at h
      split at h
      · rename_i r e; cases h; exact K.books c s.1 o r.1 r.2 i e a
      · cases h
    | inr m =>
      change boardStep B M may c K.p s (.inr m) = _ at h
      simp only [boardStep] at h
      split at h
      · cases h; simp
      · cases h
  admits := admits

end Boards

/-! ## Calls that stay ordered -/

namespace Example

/-- A payer opens an escrow of forty units of the asset 7 for itself. -/
def opens : Escrow.Call :=
  { Escrow.Call.ofFn (fun _ => 0) with tag := 3, caller := 5, actor := 5, ceil := 18446744073709551615, p0 := 7, p1 := 40, p4 := 5, p5 := 6, p15 := 1 }

/-- One word that anybody writes. -/
def register : BushelSpec where
  State := Nat
  Params := Unit
  Op := Nat
  Refusal := Empty
  init _ := 0
  step _ _ _ o := .accepted (o, [])
  Inv _ _ := True
  inv_init _ := trivial
  inv_step _ _ _ _ _ _ _ _ := trivial

def anyone : AuthCtx := AuthCtx.self 5#64 ⟨3#64, 1#400⟩ 0#64

/-- **Neither money nor a register goes through the orderless path**, whatever class someone proves for it. The opening of an escrow is
accepted and takes forty units; one of any two different writes of a register is in no class; and a leg said to be of coordination-free
calls has no opening of an escrow in it. -/
#tooth tooth_ordered_stays_ordered :
    (∀ C : ConfluentClass escrowSpec.step, C.isConfluent opens = false) ∧
      (∀ (C : ConfluentClass register.step) (a b : Nat), a ≠ b → C.isConfluent a = false ∨ C.isConfluent b = false) ∧
      ∀ (K : Host escrowSpec) (st : LegStatement) (x : Session escrowSpec), K.Says st x → x.mode = .confluent →
        ∀ c ∈ x.calls, c.2 ≠ opens := by
  have moves : ∃ s', escrowSpec.step anyone () Escrow.cls.vacant opens = .accepted (s', [⟨7#64, 40#64⟩]) := by
    exact ⟨(Escrow.open_.ok opens Escrow.cls.vacant).st, by kernel_rfl⟩
  obtain ⟨s', h⟩ := moves
  have none : ∀ C : ConfluentClass escrowSpec.step, C.isConfluent opens = false := fun C =>
    value_is_ordered (B := escrowSpec) C h (by simp)
  refine ⟨none, fun C a b ne => ?_, fun K st x says m c hc e => ?_⟩
  · exact noncommuting_is_ordered (B := register) C (p := ()) (s := (0 : Nat)) (a := (anyone, a)) (b := (anyone, b)) ne
  · have := says.unordered m c hc
    rw [e, none] at this
    cases this

/-- Replay the escrow opening above. Here the example commitment records the count.
Leaving the count alone, omitting the payment or adding a second asset all fail. -/
#tooth tooth_replay_opens :
    let K := escrowHost (fun p => BitVec.ofNat 400 p.1) (fun st _ => st.key = 5#400)
    let x : Session escrowSpec := ⟨.ordered, 0, Escrow.cls.vacant, [(anyone, opens)]⟩
    let st : LegStatement := ⟨1#400, 5#400, 0, 0, 0#400, 1#400, [⟨7#64, 40#64⟩]⟩
    let replay := K.replay (fun s _ => decEq s.key 5#400)
    replay st x = true ∧ replay { st with after := st.before } x = false ∧
      replay { st with deltas := [] } x = false ∧
      replay { st with deltas := ⟨8#64, 1#64⟩ :: st.deltas } x = false ∧
      replay { st with key := 4#400 } x = false ∧
      replay { st with after := st.before } { x with mode := .confluent } = false := by
  exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

#assert_std_axioms tooth_replay_opens

end Example

#assert_std_axioms value_is_ordered noncommuting_is_ordered repeating_is_ordered confluent_leg_moves_nothing batches_fold orderless
  board Host.board board_keeps Example.tooth_ordered_stays_ordered

end PanZk.Bushel.SolanaSquaredInterop

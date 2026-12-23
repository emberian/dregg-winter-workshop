-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedIntentReclaim

/-!
# Notes leave an account whose ledger has ended

When a vault is frozen no leg of a shielded account is taken any more. Its notes, the roots they may be spent under and its nullifiers stay as the
last settled batch left them, and the vault holds the account's port. The owner of a note then shows the vault a spend of it, proved as every spend
is: under a root that the settled state keeps, with nullifiers that this state does not have and that no exit used since, and moving `out`
lamports out of the notes. The vault pays `out` out of the port and keeps the two nullifiers (`takes`). It adds no note to any tree, so what the
spend's outputs carry is nobody's: an owner leaves with the whole note.

The vault is told nothing of the notes. `Behind` is the notes' ledger of `NoteLedger` that stands behind what the vault keeps, and it is not in any
check.

* `exit_is_an_act`: the proof of an exit is a leg of the notes' ledger that adds up: two inputs spent, nothing made, `out` lamports moved out.
* `frozen_notes_stay_covered`: after any exits the vault took, the notes that are unspent are worth no more than what is left of the port, and all
  exits together paid no more than the notes were worth at the freeze (`exits_pay_no_more_than_the_notes`).
* `the_port_refuses_no_exit`: so the vault takes every exit whose proof holds, under a root it keeps, with nullifiers it has not seen. Whoever left
  before, the port has what the next one takes. What can stop an owner is its own nullifier in the vault's hands, which takes its key.
* `no_nullifier_leaves_twice`: an exit that names a nullifier of one the vault took is refused, whatever was taken between.

Otherwise two blocks that a trace hashed collide (`Break`). The covering at the freeze is `ShieldedPublicLiquidity.notes_always_covered`
(`covered_at_the_freeze`).
-/

namespace PanZk.Zkvm.ShieldedFrozenExit

open PanZk.Pool.NoteLedger
open PanZk.Pool.Pool5Spend (pool5SpendCircuit pool5SpendCircuit_sat_implies_valid)
open PanZk.Pool.SwapClear (Each)
open PanZk.Zkvm.SolanaSquared (native)
open PanZk.Zkvm.ShieldedPublicLiquidity

set_option autoImplicit false

variable {d : Nat} {scope : List Word}

/-- Lamports, as a note names its asset. -/
abbrev lamports : List Word := noteAsset native

/-- The public words of a spend that takes `out` lamports out of the notes. -/
def exitWords (scope binding : List Word) (x : SpendPub) (out : Word) : List Word :=
  x.anchor ++ scope ++ x.nf₀ ++ x.nf₁ ++ x.intent ++ x.keep₀ ++ x.keep₁ ++ lamports ++ [out] ++ binding

/-! ## An exit, opened -/

/-- The two inputs of an exit, and what its three outputs carry. -/
structure ExitOpen (d : Nat) (scope : List Word) where
  in₀ : Input d scope
  in₁ : Input d scope
  dropped : Nat

structure ExitOpen.Of (x : SpendPub) (out : Word) (o : ExitOpen d scope) : Prop where
  anchors : o.in₀.anchor = x.anchor ∧ o.in₁.anchor = x.anchor
  nfs : o.in₀.nf = x.nf₀ ∧ o.in₁.nf = x.nf₁
  two : x.nf₀ ≠ x.nf₁
  assets : o.in₀.asset = lamports ∧ o.in₁.asset = lamports
  value : o.in₀.value.toNat + o.in₁.value.toNat = out.toNat + o.dropped

/-- A spend that moves lamports out is of notes of lamports, and what it takes is what it moves out and what its outputs carry. -/
theorem exit_opens (hd : 2 * d < 64) {binding : List Word} {x : SpendPub} (hx : x.Shaped) (hs : scope.length = 4) (hb : binding.length = 4)
    {out : Word} (pos : out ≠ 0#64) {w : Nat → Word} (sat : (pool5SpendCircuit d).Sat (exitWords scope binding x out) w) :
    ∃ o : ExitOpen d scope, ExitOpen.Of x out o := by
  obtain ⟨as, e₀, e₁, o₀, o₁, o₂, _, ⟨v₀, _⟩, ⟨v₁, _⟩, _, _, _, bal, pub, ne, _⟩ :=
    pool5SpendCircuit_sat_implies_valid d hd x.anchor scope x.nf₀ x.nf₁ x.intent x.keep₀ x.keep₁ lamports binding out hx.anchor hs hx.nf₀
      hx.nf₁ hx.intent hx.keep₀ hx.keep₁ rfl hb w sat
  obtain rfl := pub pos
  refine ⟨⟨⟨x.anchor, x.nf₀, lamports, e₀, v₀⟩, ⟨x.anchor, x.nf₁, lamports, e₁, v₁⟩, o₀.toNat + o₁.toNat + o₂.toNat⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ne,
    ⟨rfl, rfl⟩, ?_⟩
  simp only; omega

/-- The leg an exit is: its inputs are spent, no note is made, `out` lamports leave, and what the outputs carry is nobody's. -/
def exit (o : ExitOpen d scope) (out : Word) : Act d scope :=
  ⟨[o.in₀, o.in₁], [], fun a => if a = lamports then -(out.toNat : Int) else 0, fun a => if a = lamports then o.dropped else 0⟩

/-- **An exit's proof is a leg that adds up.** -/
theorem exit_is_an_act (hd : 2 * d < 64) {binding : List Word} {x : SpendPub} (hx : x.Shaped) (hs : scope.length = 4) (hb : binding.length = 4)
    {out : Word} (pos : out ≠ 0#64) {w : Nat → Word} (sat : (pool5SpendCircuit d).Sat (exitWords scope binding x out) w) :
    ∃ o : ExitOpen d scope, ExitOpen.Of x out o ∧ (exit o out).Even ∧ ∀ Q : Asked, o.in₀.Hashed Q → o.in₁.Hashed Q → (exit o out).Hashed Q := by
  obtain ⟨o, h⟩ := exit_opens hd hx hs hb pos sat
  obtain ⟨a₀, a₁⟩ := h.assets
  have v := h.value
  refine ⟨o, h, fun a => ?_, fun Q q₀ q₁ => ⟨fun y m => ?_, fun n m => absurd m List.not_mem_nil⟩⟩
  · by_cases e : a = lamports
    · subst e
      simp only [exit, taken, total, a₀, a₁, ite_true]; omega
    · have e' : ¬ lamports = a := fun h => e h.symm
      simp only [exit, taken, total, a₀, a₁, e, e', ite_false]; omega
  · simp only [exit, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact q₀
    · exact q₁

/-! ## What the vault keeps -/

/-- Of a frozen account: the nullifiers of the exits the vault took, and the lamports it paid. -/
structure Left where
  marks : List (List Word)
  paid : Nat

/-- The vault takes an exit: its root is one the settled state keeps, neither nullifier is that state's or an exit's since, and the port has
`out` left. -/
def takes (L : Notes) (port : Nat) (F : Left) (x : SpendPub) (out : Word) : Option Left :=
  if x.anchor ∈ L.anchors ∧ (x.nf₀ ∉ L.spent ∧ x.nf₁ ∉ L.spent) ∧ (x.nf₀ ∉ F.marks ∧ x.nf₁ ∉ F.marks) ∧ F.paid + out.toNat ≤ port then
    some ⟨x.nf₁ :: x.nf₀ :: F.marks, F.paid + out.toNat⟩
  else none

/-- What the vault keeps after an exit it took, and that the port had what it paid. -/
theorem takes_some {L : Notes} {port : Nat} {F G : Left} {x : SpendPub} {out : Word} (t : takes L port F x out = some G) :
    G = ⟨x.nf₁ :: x.nf₀ :: F.marks, F.paid + out.toNat⟩ ∧ F.paid + out.toNat ≤ port := by
  simp only [takes] at t
  split at t
  · rename_i c; exact ⟨(Option.some.inj t).symm, c.2.2.2⟩
  · cases t

/-- Exits, one after another. -/
def run (L : Notes) (port : Nat) : Left → List (SpendPub × Word) → Option Left
  | F, [] => some F
  | F, e :: es => (takes L port F e.1 e.2).bind fun G => run L port G es

/-- The notes' ledger behind what the vault keeps: the settled one, with the inputs of the exits spent. -/
structure Behind (Q : Asked) (d : Nat) (scope : List Word) (L₀ : Notes) (F : Left) (L : Notes) : Prop where
  good : Good Q d scope L
  made : L.made = L₀.made
  anchors : L.anchors = L₀.anchors
  spent : ∀ n, n ∈ L.spent ↔ n ∈ F.marks ∨ n ∈ L₀.spent
  worth : L.live lamports + F.paid ≤ L₀.live lamports

theorem behind_at_freeze {Q : Asked} {L₀ : Notes} (g : Good Q d scope L₀) : Behind Q d scope L₀ ⟨[], 0⟩ L₀ :=
  ⟨g, rfl, rfl, fun n => by simp, Nat.le_refl _⟩

/-- Both inputs of an exit with nullifiers the vault has not seen are spent in the ledger behind it: of notes that were there and unspent, worth
what the exit moves out and what its outputs carry. -/
theorem both_spent {Q : Asked} {L₀ L : Notes} {F : Left} (b : Behind Q d scope L₀ F L) {x : SpendPub} {out : Word} {o : ExitOpen d scope}
    (of : ExitOpen.Of x out o) (h₀ : o.in₀.Hashed Q) (h₁ : o.in₁.Hashed Q) (known : x.anchor ∈ L₀.anchors)
    (s : x.nf₀ ∉ L₀.spent ∧ x.nf₁ ∉ L₀.spent) (m : x.nf₀ ∉ F.marks ∧ x.nf₁ ∉ F.marks) :
    (Good Q d scope ((L.spend o.in₀).spend o.in₁) ∧ ((L.spend o.in₀).spend o.in₁).live lamports + (out.toNat + o.dropped) = L.live lamports) ∨
      ∃ y ∈ [o.in₀, o.in₁], Break Q d L₀.made y := by
  have f₀ : o.in₀.nf ∉ L.spent := by rw [of.nfs.1]; exact fun h => ((b.spent _).1 h).elim m.1 s.1
  have f₁ : o.in₁.nf ∉ (L.spend o.in₀).spent := by
    rw [of.nfs.2]
    intro h
    rcases List.mem_cons.1 h with e | h
    · exact of.two (of.nfs.1 ▸ e.symm)
    · exact ((b.spent _).1 h).elim m.2 s.2
  have k₀ : o.in₀.anchor ∈ L.anchors := by rw [of.anchors.1, b.anchors]; exact known
  have k₁ : o.in₁.anchor ∈ (L.spend o.in₀).anchors := by
    show o.in₁.anchor ∈ L.anchors
    rw [of.anchors.2, b.anchors]; exact known
  have sp : L.spendAll [o.in₀, o.in₁] = some ((L.spend o.in₀).spend o.in₁) := by
    simp only [Notes.spendAll, k₀, f₀, k₁, f₁, not_false_eq_true, and_self, ite_true]
  have hq : ∀ y ∈ [o.in₀, o.in₁], y.Hashed Q := by
    intro y my
    simp only [List.mem_cons, List.not_mem_nil, or_false] at my
    rcases my with rfl | rfl
    · exact h₀
    · exact h₁
  rcases spendAll_ok [o.in₀, o.in₁] b.good hq sp with ⟨g, _, v⟩ | br
  · refine .inl ⟨g, ?_⟩
    have := v lamports
    have val := of.value
    simp only [taken, of.assets.1, of.assets.2, ite_true] at this
    omega
  · rw [b.made] at br; exact .inr br

/-- One exit the vault takes keeps a ledger behind it. -/
theorem takes_behind {Q : Asked} {L₀ L : Notes} {port : Nat} {F G : Left} (b : Behind Q d scope L₀ F L) {x : SpendPub} {out : Word}
    {o : ExitOpen d scope} (of : ExitOpen.Of x out o) (h₀ : o.in₀.Hashed Q) (h₁ : o.in₁.Hashed Q) (t : takes L₀ port F x out = some G) :
    (∃ M, Behind Q d scope L₀ G M) ∨ ∃ y ∈ [o.in₀, o.in₁], Break Q d L₀.made y := by
  simp only [takes] at t
  split at t
  · rename_i c
    obtain ⟨known, s, m, _⟩ := c
    obtain rfl := Option.some.inj t
    rcases both_spent b of h₀ h₁ known s m with ⟨g, v⟩ | br
    · refine .inl ⟨(L.spend o.in₀).spend o.in₁, g, b.made, b.anchors, fun n => ?_, ?_⟩
      · show n ∈ o.in₁.nf :: o.in₀.nf :: L.spent ↔ n ∈ x.nf₁ :: x.nf₀ :: F.marks ∨ n ∈ L₀.spent
        simp only [List.mem_cons, b.spent n, of.nfs.1, of.nfs.2, or_assoc]
      · have := b.worth
        show ((L.spend o.in₀).spend o.in₁).live lamports + (F.paid + out.toNat) ≤ L₀.live lamports
        omega
    · exact .inr br
  · cases t

/-- Any exits the vault takes keep a ledger behind it. -/
theorem run_behind {Q : Asked} {L₀ : Notes} {port : Nat} {es : List (SpendPub × Word)} {os : List (ExitOpen d scope)}
    (each : Each (fun (e : SpendPub × Word) (o : ExitOpen d scope) => ExitOpen.Of e.1 e.2 o) es os)
    (hq : ∀ o ∈ os, o.in₀.Hashed Q ∧ o.in₁.Hashed Q) {F G : Left} {L : Notes} (b : Behind Q d scope L₀ F L) (h : run L₀ port F es = some G) :
    (∃ M, Behind Q d scope L₀ G M) ∨ ∃ o ∈ os, ∃ y ∈ [o.in₀, o.in₁], Break Q d L₀.made y := by
  induction each generalizing F L with
  | nil => obtain rfl := Option.some.inj h; exact .inl ⟨L, b⟩
  | @cons e o es os of _ ih =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨F₁, t, h⟩ := h
    rcases takes_behind b of (hq o List.mem_cons_self).1 (hq o List.mem_cons_self).2 t with ⟨M, bM⟩ | ⟨y, my, br⟩
    · rcases ih (fun o' m => hq o' (List.mem_cons_of_mem _ m)) bM h with r | ⟨o', m, r⟩
      · exact .inl r
      · exact .inr ⟨o', List.mem_cons_of_mem _ m, r⟩
    · exact .inr ⟨o, List.mem_cons_self, y, my, br⟩

/-! ## Nobody is short -/

/-- **The notes stay covered by what is left of the port.** After any exits the vault took out of an account whose notes its port covered, the
notes that are unspent are worth no more than the port still has. Nobody leaves with another's note. -/
theorem frozen_notes_stay_covered {Q : Asked} {L₀ : Notes} (g : Good Q d scope L₀) {port : Nat} (covered : L₀.live lamports ≤ port)
    {es : List (SpendPub × Word)} {os : List (ExitOpen d scope)}
    (each : Each (fun (e : SpendPub × Word) (o : ExitOpen d scope) => ExitOpen.Of e.1 e.2 o) es os)
    (hq : ∀ o ∈ os, o.in₀.Hashed Q ∧ o.in₁.Hashed Q) {F : Left} (h : run L₀ port ⟨[], 0⟩ es = some F) :
    (∃ L, Behind Q d scope L₀ F L ∧ L.live lamports + F.paid ≤ port) ∨ ∃ o ∈ os, ∃ y ∈ [o.in₀, o.in₁], Break Q d L₀.made y :=
  (run_behind each hq (behind_at_freeze g) h).imp (fun ⟨L, b⟩ => ⟨L, b, Nat.le_trans b.worth covered⟩) id

/-- **All exits together pay no more than the notes were worth at the freeze**, whatever the port has. -/
theorem exits_pay_no_more_than_the_notes {Q : Asked} {L₀ : Notes} (g : Good Q d scope L₀) {port : Nat} {es : List (SpendPub × Word)}
    {os : List (ExitOpen d scope)} (each : Each (fun (e : SpendPub × Word) (o : ExitOpen d scope) => ExitOpen.Of e.1 e.2 o) es os)
    (hq : ∀ o ∈ os, o.in₀.Hashed Q ∧ o.in₁.Hashed Q) {F : Left} (h : run L₀ port ⟨[], 0⟩ es = some F) :
    F.paid ≤ L₀.live lamports ∨ ∃ o ∈ os, ∃ y ∈ [o.in₀, o.in₁], Break Q d L₀.made y :=
  (run_behind each hq (behind_at_freeze g) h).imp (fun ⟨_, b⟩ => by have := b.worth; omega) id

/-- **The port refuses no exit.** Whatever exits the vault took before, it takes one more whose proof holds, under a root the settled state keeps,
with nullifiers that are neither that state's nor an exit's since: the port has what it moves out. -/
theorem the_port_refuses_no_exit {Q : Asked} {L₀ L : Notes} {port : Nat} (covered : L₀.live lamports ≤ port) {F : Left}
    (b : Behind Q d scope L₀ F L) {x : SpendPub} {out : Word} {o : ExitOpen d scope} (of : ExitOpen.Of x out o) (h₀ : o.in₀.Hashed Q)
    (h₁ : o.in₁.Hashed Q) (known : x.anchor ∈ L₀.anchors) (s : x.nf₀ ∉ L₀.spent ∧ x.nf₁ ∉ L₀.spent) (m : x.nf₀ ∉ F.marks ∧ x.nf₁ ∉ F.marks) :
    (∃ G, takes L₀ port F x out = some G) ∨ ∃ y ∈ [o.in₀, o.in₁], Break Q d L₀.made y := by
  rcases both_spent b of h₀ h₁ known s m with ⟨_, v⟩ | br
  · have w := b.worth
    have fits : F.paid + out.toNat ≤ port := by omega
    exact .inl ⟨⟨x.nf₁ :: x.nf₀ :: F.marks, F.paid + out.toNat⟩, ite_eq_left ⟨known, s, m, fits⟩⟩
  · exact .inr br

/-! ## A nullifier leaves once -/

theorem takes_marks {L₀ : Notes} {port : Nat} {F G : Left} {x : SpendPub} {out : Word} (t : takes L₀ port F x out = some G) :
    x.nf₀ ∈ G.marks ∧ x.nf₁ ∈ G.marks ∧ ∀ n ∈ F.marks, n ∈ G.marks := by
  simp only [takes] at t
  split at t
  · obtain rfl := Option.some.inj t
    exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self, fun n h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)⟩
  · cases t

theorem run_marks {L₀ : Notes} {port : Nat} : ∀ {es : List (SpendPub × Word)} {F G : Left}, run L₀ port F es = some G → ∀ n ∈ F.marks, n ∈ G.marks
  | [], _, _, h => by obtain rfl := Option.some.inj h; exact fun _ m => m
  | e :: es, _, _, h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨F₁, t, h⟩ := h
    exact fun n m => run_marks h n ((takes_marks t).2.2 n m)

/-- **No nullifier leaves twice.** After the vault took an exit, and whatever it took since, it refuses every exit that names one of its two
nullifiers, for any amount. -/
theorem no_nullifier_leaves_twice {L₀ : Notes} {port : Nat} {F G H : Left} {x : SpendPub} {out : Word} (t : takes L₀ port F x out = some G)
    {es : List (SpendPub × Word)} (more : run L₀ port G es = some H) {y : SpendPub}
    (again : y.nf₀ = x.nf₀ ∨ y.nf₀ = x.nf₁ ∨ y.nf₁ = x.nf₀ ∨ y.nf₁ = x.nf₁) (out' : Word) : takes L₀ port H y out' = none := by
  obtain ⟨m₀, m₁, _⟩ := takes_marks t
  have k₀ := run_marks more _ m₀
  have k₁ := run_marks more _ m₁
  simp only [takes]
  split
  · rename_i c
    obtain ⟨_, _, ⟨n₀, n₁⟩, _⟩ := c
    rcases again with e | e | e | e
    · exact absurd (e ▸ k₀) n₀
    · exact absurd (e ▸ k₁) n₀
    · exact absurd (e ▸ k₀) n₁
    · exact absurd (e ▸ k₁) n₁
  · rfl

/-! ## The covering at the freeze -/

/-- An account's notes are covered when its vault is frozen: its port has what the unspent ones are worth, after any legs that were shown from an
account without notes (`notes_always_covered`). -/
theorem covered_at_the_freeze {Q : Asked} {ts : List (Act d scope)} {L₀ : Notes} {port : List Word → Int} {n : Nat}
    (shown : ∀ t ∈ ts, t.Hashed Q ∧ t.Even)
    (ran : Notes.acts ⟨[], [], [], [PanZk.Pool.Pool5Spend.pool5Root d (leavesOf [])]⟩ (fun _ => 0) ts = some (L₀, port)) (has : port lamports = n) :
    L₀.live lamports ≤ n ∨ ∃ t ∈ ts, ∃ x ∈ t.ins, ∃ made, Break Q d made x :=
  (notes_always_covered shown ran).imp (fun h => by have := h lamports; omega) id

#assert_std_axioms exit_opens exit_is_an_act takes_some behind_at_freeze both_spent takes_behind run_behind frozen_notes_stay_covered
  exits_pay_no_more_than_the_notes the_port_refuses_no_exit takes_marks run_marks no_nullifier_leaves_twice covered_at_the_freeze

end PanZk.Zkvm.ShieldedFrozenExit

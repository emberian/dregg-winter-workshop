-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBook.Asked

/-!
# An episode, act by act

`Sovereign.outcome` thinks first, and then goes through the acts with the meter. The program does both in one pass: `Ep` is what it carries, `Ep.act` one act, and `finish_eq` says that an agent of lamports alone
is after an episode what the pass leaves. `actW` is an act on the words of the carried blocks, and `actW_enc` that it is `Ep.act`.
-/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.Book

open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-! ## One pass -/

/-- What is left of the means, how many acts were done, the payments, the wakeup and the next mind. -/
structure Ep where
  spent : Nat
  budget : Nat
  places : Nat
  done : Nat
  dues : List Due
  wake : Option Nat
  next : Option (Digest × Nat)

def Ep.Pays (T : Terms) (e : Ep) (n : Nat) : Prop := 0 < n ∧ SpendOk e.spent n T.epochCap e.budget T.reserve ∧ 0 < e.places
instance (T : Terms) (e : Ep) (n : Nat) : Decidable (e.Pays T n) := inferInstanceAs (Decidable (_ ∧ _))

def Ep.pay (e : Ep) (d : Due) : Ep :=
  { e with spent := e.spent + d.lamports, budget := e.budget - d.lamports, places := e.places - 1, done := e.done + 1, dues := e.dues ++ [d] }

/-- One act of the episode number `ep`, whose cut is of the slot `at_`, of an agent of lamports alone. -/
def Ep.act (T : Terms) (at_ ep : Nat) (e : Ep) (a : Act) : Ep :=
  match dueOf (at_ + T.lapse) ⟨ep, e.done⟩ a with
  | some d => if e.Pays T d.lamports then e.pay d else e
  | none => match a with
    | .wake k => { e with done := e.done + 1, wake := some (at_ + min k horizon) }
    | .become d => { e with done := e.done + 1, next := some (d, at_ + T.delay) }
    | _ => e

theorem trySpend_plain {T : Terms} (pl : Plain T) {sp bg : List (Asset × Nat)} : ∀ {ds : List (Asset × Nat)}, ds ≠ [] → trySpendAssetDeltas T sp bg ds = none
  | [], h => absurd rfl h
  | (a, n) :: ds, _ => by
    unfold trySpendAssetDeltas
    split
    rename_i cap res hb
    rw [ite_eq_right]
    intro h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    obtain ⟨na, pos, fits, _⟩ := h
    simp only [Terms.boundsAt, ite_eq_right na, pl.caps, List.find?_nil, Prod.mk.injEq] at hb
    omega

theorem soon_refused {T : Terms} (pl : Plain T) (p : Purse) (h : PanZk.Bushel.Soonvar.SoonPortHeader) : p.admits T (.soon h) = false := by
  simp [Purse.admits, pl.soon]

theorem payVec_refused {T : Terms} (pl : Plain T) (p : Purse) (to : Key) (ds : List (Asset × Nat)) : p.admits T (.payVec to ds) = false := by
  by_cases e : ds = []
  · subst e; simp [Purse.admits]
  · simp [Purse.admits, trySpend_plain pl e]

/-- What an episode's acts `out` make of `e`. -/
structure Follows (T : Terms) (c : Cut) (ep : Nat) (e e' : Ep) (out : List Act) : Prop where
  spent : e'.spent = e.spent + paid out
  budget : e'.budget + paid out = e.budget
  places : e'.places + (duesOf (c.slot + T.lapse) ep e.done out).length = e.places
  dues : e'.dues = e.dues ++ duesOf (c.slot + T.lapse) ep e.done out
  wake : e'.wake = ((⟨[], out⟩ : Outcome).wakes c).orElse fun _ => e.wake
  next : e'.next = ((⟨[], out⟩ : Outcome).becomes.map (·, c.slot + T.delay)).orElse fun _ => e.next

theorem last_cons {α : Type} (x : α) (l : List α) (y : Option α) : (x :: l).getLast?.orElse (fun _ => y) = l.getLast?.orElse fun _ => some x := by
  rw [List.getLast?_cons]
  cases l.getLast? <;> rfl

theorem map_last {α β : Type} (f : α → β) (x : α) (l : List α) (y : Option β) : ((x :: l).getLast?.map f).orElse (fun _ => y) = (l.getLast?.map f).orElse fun _ => some (f x) := by
  rw [List.getLast?_cons]
  cases l.getLast? <;> rfl

theorem acts_follow {T : Terms} (pl : Plain T) (c : Cut) (ep : Nat) : ∀ (as : List Act) (p : Purse) (e : Ep), e.spent = p.spent → e.budget = p.budget → e.places = p.places →
    Follows T c ep e (as.foldl (Ep.act T c.slot ep) e) (admitted T p as)
  | [], p, e, _, _, _ => ⟨by simp [admitted, paid], by simp [admitted, paid], by simp [admitted, duesOf], by simp [admitted, duesOf], rfl, rfl⟩
  | a :: as, p, e, h₁, h₂, h₃ => by
    rw [List.foldl_cons]
    unfold admitted
    cases hd : dueOf (c.slot + T.lapse) ⟨ep, e.done⟩ a with
    | some d =>
      have cost : a.cost = some d.lamports := by cases a <;> simp [dueOf] at hd <;> subst hd <;> rfl
      obtain ⟨ad, af⟩ := Purse.admits_of_cost_some T p a _ cost
      by_cases ok : e.Pays T d.lamports
      · have ok' : p.admits T a = true := by rw [ad, ← h₁, ← h₂, ← h₃]; exact decide_eq_true ok
        have step : Ep.act T c.slot ep e a = e.pay d := by unfold Ep.act; rw [hd]; exact ite_eq_left ok
        rw [ite_eq_left ok', step]
        have f := acts_follow pl c ep as (p.after T a) (e.pay d) (by rw [af, ← h₁]; rfl) (by rw [af, ← h₂]; rfl) (by rw [af, ← h₃]; rfl)
        have pd : paid (a :: admitted T (p.after T a) as) = d.lamports + paid (admitted T (p.after T a) as) := by simp [paid, cost]
        obtain ⟨_, ⟨_, le, _⟩, pos⟩ := ok
        have dl : duesOf (c.slot + T.lapse) ep e.done (a :: admitted T (p.after T a) as) = d :: duesOf (c.slot + T.lapse) ep (e.done + 1) (admitted T (p.after T a) as) := by
          rw [duesOf, hd]; rfl
        obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆⟩ := f
        have wk : ∀ o : List Act, ((⟨[], a :: o⟩ : Outcome).wakes c) = (⟨[], o⟩ : Outcome).wakes c ∧ (⟨[], a :: o⟩ : Outcome).becomes = (⟨[], o⟩ : Outcome).becomes := by
          intro o; cases a <;> simp [dueOf] at hd <;> exact ⟨rfl, rfl⟩
        refine ⟨by rw [f₁, pd]; simp only [Ep.pay]; omega, by rw [pd]; change _ + _ = e.budget - d.lamports at f₂; omega, ?_, by rw [f₄, dl]; simp [Ep.pay], by rw [f₅, (wk _).1]; rfl, by rw [f₆, (wk _).2]; rfl⟩
        rw [dl, List.length_cons]; change _ + _ = e.places - 1 at f₃; change _ + (List.length (duesOf _ _ (e.done + 1) _) + 1) = _; change _ + List.length (duesOf _ _ (e.done + 1) _) = _ at f₃; omega
      · have ok' : p.admits T a = false := by rw [ad, ← h₁, ← h₂, ← h₃]; exact decide_eq_false ok
        have step : Ep.act T c.slot ep e a = e := by unfold Ep.act; rw [hd]; exact ite_eq_right ok
        rw [ok', step]
        exact acts_follow pl c ep as p e h₁ h₂ h₃
    | none =>
      cases a with
      | pay | send | write | ask => simp [dueOf] at hd
      | soon h => rw [soon_refused pl]; exact acts_follow pl c ep as p e h₁ h₂ h₃
      | payVec to ds => rw [payVec_refused pl]; exact acts_follow pl c ep as p e h₁ h₂ h₃
      | wake k =>
        obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆⟩ := acts_follow pl c ep as p { e with done := e.done + 1, wake := some (c.slot + min k horizon) } h₁ h₂ h₃
        rw [ite_eq_left (show p.admits T (.wake k) = true from rfl), show p.after T (.wake k) = p from rfl]
        have pd : ∀ o, paid (.wake k :: o) = paid o := fun o => by simp [paid, Act.cost]
        exact ⟨by rw [pd]; exact f₁, by rw [pd]; exact f₂, f₃, f₄, f₅.trans (last_cons ..).symm, f₆⟩
      | become d =>
        obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆⟩ := acts_follow pl c ep as p { e with done := e.done + 1, next := some (d, c.slot + T.delay) } h₁ h₂ h₃
        rw [ite_eq_left (show p.admits T (.become d) = true from rfl), show p.after T (.become d) = p from rfl]
        have pd : ∀ o, paid (.become d :: o) = paid o := fun o => by simp [paid, Act.cost]
        exact ⟨by rw [pd]; exact f₁, by rw [pd]; exact f₂, f₃, f₄, f₅, f₆.trans (map_last (·, c.slot + T.delay) d _ _).symm⟩

/-- What an episode begins with. -/
def Ep.start (s : Agent Reflex) (c : Cut) : Ep := ⟨s.spent, c.budget, c.places, 0, s.dues, if c.woke then none else s.wakeAt, s.next⟩

theorem no_assets_admitted {T : Terms} (pl : Plain T) (last : Nat) : ∀ (as : List Act) (p : Purse), paidAssets (admitted T p as) = [] ∧ assetDuesOf last (admitted T p as) = []
  | [], _ => ⟨rfl, rfl⟩
  | a :: as, p => by
    unfold admitted
    split
    · rename_i ok
      obtain ⟨h₁, h₂⟩ := no_assets_admitted pl last as (p.after T a)
      cases a with
      | payVec to ds => rw [payVec_refused pl] at ok; cases ok
      | _ => exact ⟨h₁, h₂⟩
    · exact no_assets_admitted pl last as p

/-- **An agent of lamports alone after an episode is what one pass over its acts leaves.** -/
theorem finish_eq {T : Terms} (pl : Plain T) (s : Agent Reflex) (c : Cut) (t : Thought) :
    let e := t.acts.foldl (Ep.act T c.slot s.episode) (Ep.start s c)
    s.finish T c (outcome T (s.asks c) t) =
      { s with memory := t.memory.take T.words, episode := s.episode + 1, cut := none, treasury := s.treasury - (e.spent - s.spent), spent := e.spent, wakeAt := e.wake, dues := e.dues, next := e.next } ∧
    e.places + e.dues.length = c.places + s.dues.length ∧ e.budget + (e.spent - s.spent) = c.budget ∧ s.spent ≤ e.spent ∧ e.places ≤ c.places := by
  intro e
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆⟩ := acts_follow pl c s.episode t.acts (Purse.ofPrompt (s.asks c)) (Ep.start s c) rfl rfl rfl
  obtain ⟨a₁, a₂⟩ := no_assets_admitted pl (c.slot + T.lapse) t.acts (Purse.ofPrompt (s.asks c))
  change e.spent = s.spent + _ at f₁
  change e.budget + _ = c.budget at f₂
  change e.places + _ = c.places at f₃
  refine ⟨?_, ?_, by omega, by omega, by omega⟩
  · unfold Agent.finish outcome
    have p : s.treasury - (e.spent - s.spent) = s.treasury - paid (admitted T (Purse.ofPrompt (s.asks c)) t.acts) := by rw [f₁]; congr 1; omega
    rw [p]
    simp only [a₁, a₂, debitVaults, List.append_nil]
    congr 1
    · exact f₁.symm
    · exact f₅.symm
    · exact f₄.symm
    · exact f₆.symm
  · have := congrArg List.length f₄
    rw [List.length_append] at this
    change e.dues.length = s.dues.length + _ at this
    omega

/-! ## The same on words -/

/-- The four carried blocks beside the counts of the rules. -/
@[ext] structure St where
  s : Dg
  d : Dg
  w : Dg
  x : Dg

def Ep.enc (H : Comp) (e : Ep) : St := ⟨numD e.spent e.budget e.places e.done, duesD H e.dues, wakeD e.wake, nextD H e.next⟩

/-- The blocks of the terms, the agent and the cut that an act reads. -/
structure Around where
  t0 : Dg
  t1 : Dg
  t2 : Dg
  o0 : Dg
  c0 : Dg

def around (T : Terms) (s : Agent Reflex) (c : Cut) : Around where
  t0 := numD T.least T.reserve T.epochCap T.epochSlots
  t1 := numD T.bounty T.room T.words T.lapse
  t2 := numD T.delay T.depth 0 0
  o0 := numD s.treasury s.epoch s.spent s.episode
  c0 := numD c.slot c.woke.toNat c.reward c.budget

/-- One of what a rule does, as four blocks, and the amount of it. -/
structure Deed where
  a : Dg
  k : Dg
  h : Dg
  q : Dg
  v : Word

def Deed.blocks (y : Deed) : List Dg := [y.a, y.k, y.h, y.q]

/-- Three words of a block. -/
def low3 (x : Dg) : Dg := { x with d := 0#64 }

section
variable (H : Comp) (A : Around) (isL : Bool) (lf lh : Dg) (st : St) (y : Deed)

def toW : Dg := if y.a.b ≠ 0#64 then y.k else lf
def toHiW : Dg := if y.a.b ≠ 0#64 then low3 y.h else low3 lh

def PaysW : Prop :=
  (((y.a.b ≠ 0#64 ∨ isL = true) ∧ y.a.a.toNat ≤ 3) ∧ (y.v ≠ 0#64 ∧ y.v.toNat ≤ st.s.b.toNat)) ∧
    (((st.s.a + y.v).toNat ≤ A.t0.c.toNat ∧ A.t0.b.toNat ≤ (st.s.b - y.v).toNat) ∧ st.s.c ≠ 0#64)
instance : Decidable (PaysW A isL st y) := inferInstanceAs (Decidable (_ ∧ _))

def dueW : List Dg :=
  [⟨y.a.a, y.v, A.c0.a + A.t1.d, 0#64⟩, toW lf y, toHiW lh y, if y.a.a = 2#64 then y.q else if y.a.a = 3#64 then ⟨A.o0.d, st.s.d, 1#64, 0#64⟩ else Dg.zero]

def nextW : Dg := { y.h with d := A.c0.a + A.t2.a }

def actW : St where
  s := ⟨if PaysW A isL st y then st.s.a + y.v else st.s.a, if PaysW A isL st y then st.s.b - y.v else st.s.b, if PaysW A isL st y then st.s.c - 1#64 else st.s.c,
    st.s.d + if (PaysW A isL st y ∨ y.a.a = 4#64) ∨ y.a.a = 5#64 then 1#64 else 0#64⟩
  d := if PaysW A isL st y then H st.d (chain H (dueW A lf lh st y)) else st.d
  w := if y.a.a = 4#64 then ⟨1#64, A.c0.a + if y.a.d.toNat < 0x100000000 then y.a.d else 0x100000000#64, 0#64, 0#64⟩ else st.w
  x := if y.a.a = 5#64 then H y.k (nextW A y) else st.x

/-- The blocks that an act asks for. -/
structure ActAsked (Q : Asked) : Prop where
  due : ChainIn H Q Dg.zero (dueW A lf lh st y)
  dues : Q st.d (chain H (dueW A lf lh st y))
  next : Q y.k (nextW A y)
end

/-- What of an episode stays true from act to act. -/
structure EpOk (H : Comp) (Q : Asked) (e : Ep) : Prop where
  spent : e.spent < lim
  budget : e.budget < lim
  places : e.places < word64
  duesIn : DuesIn H Q e.dues
  dues : ∀ d ∈ e.dues, FitsDue d
  wake : ∀ n, e.wake = some n → n < word64
  next : NextIn Q e.next

variable {H : Comp} {Q : Asked}

theorem dues_append (l : List Due) (d : Due) : duesD H (l ++ [d]) = H (duesD H l) (d.dg H) := by
  simp [duesD, chain, chainFrom]

theorem DuesIn.append {l : List Due} {d : Due} (h : DuesIn H Q l) (hd : DueIn H Q d) (q : Q (duesD H l) (d.dg H)) : DuesIn H Q (l ++ [d]) := by
  refine ⟨fun x m => ?_, ?_⟩
  · rcases List.mem_append.1 m with m | m
    · exact h.each x m
    · rw [List.mem_singleton.1 m]; exact hd
  · rw [List.map_append]
    exact ChainIn.append.2 ⟨h.whole, q, trivial⟩

/-- The amount of what is done about the letter `l`. -/
def _root_.PanZk.Zkvm.SolanaSquared.Sovereign.Does.amount (l : Option Letter) : Does → Nat
  | .pay _ n | .send _ n | .write _ _ n | .ask _ n => n.of l
  | .wake k => k
  | _ => 0

theorem amount_fits {l : Option Letter} (hl : ∀ x, l = some x → FitsLetter x) {n : Amount} (h : n.Fits) : n.of l < word64 := by
  cases n with
  | lit n => exact h
  | word k =>
    cases l with
    | none => exact (by decide : 0 < word64)
    | some x =>
      show (x.words[k]?).getD 0 < word64
      cases e : x.words[k]? with
      | none => exact (by decide : 0 < word64)
      | some w => exact (hl x rfl).words w (List.mem_of_getElem? e)

/-- A payment on words. -/
theorem pay_enc {T : Terms} (ft : FitsTerms T) {s : Agent Reflex} {c : Cut} (fs : c.slot < lim) {e : Ep} (ok : EpOk H Q e) {isL : Bool} {lf lh : Dg} {y : Deed} {d : Due}
    (some_ : y.a.b ≠ 0#64 ∨ isL = true) (ha : y.a.a = w64 d.way.tag) (hv : y.v = w64 d.lamports) (fv : d.lamports < word64) (to : toW lf y = nar d.to) (toHi : toHiW lh y = hi d.to)
    (last : d.last = c.slot + T.lapse) (more : (if y.a.a = 2#64 then y.q else if y.a.a = 3#64 then ⟨w64 s.episode, w64 e.done, 1#64, 0#64⟩ else Dg.zero) = d.way.more H)
    (words : ∀ ws, d.way = .letter ws → WordsIn H Q ws) (as : ActAsked H (around T s c) lf lh (e.enc H) y Q) :
    actW H (around T s c) isL lf lh (e.enc H) y = (if e.Pays T d.lamports then e.pay d else e).enc H ∧ EpOk H Q (if e.Pays T d.lamports then e.pay d else e) := by
  have tag : d.way.tag ≤ 3 := by cases d.way <;> simp [Way.tag]
  have tagN : y.a.a.toNat = d.way.tag := by rw [ha]; exact w64_toNat (by omega)
  have n4 : y.a.a ≠ 4#64 := fun h => by rw [h] at tagN; change 4 = _ at tagN; omega
  have n5 : y.a.a ≠ 5#64 := fun h => by rw [h] at tagN; change 5 = _ at tagN; omega
  have l1 := ok.spent; have l2 := ok.budget; have l3 := ok.places
  have c1 := ft.cap; have c2 := ft.reserve; have c3 := ft.lapse
  unfold lim at l1 l2 c1 c2 fs
  have due : dueW (around T s c) lf lh (e.enc H) y = d.blocks H := by
    unfold dueW Due.blocks
    rw [to, toHi]
    refine congr (congrArg List.cons ?_) (congrArg _ (congrArg _ (congrArg (· :: []) more)))
    simp only [around, numD, w64_add, ha, hv, last]
    rfl
  have iff : PaysW (around T s c) isL (e.enc H) y ↔ e.Pays T d.lamports := by
    unfold PaysW Ep.Pays SpendOk
    simp only [Ep.enc, around, hv, numD_b (b := T.reserve) (by omega), numD_c (c := T.epochCap) (by omega), numD_b (b := e.budget) (by omega)]
    rw [show (numD e.spent e.budget e.places e.done).a = w64 e.spent from rfl, show (numD e.spent e.budget e.places e.done).b = w64 e.budget from rfl,
      show (numD e.spent e.budget e.places e.done).c = w64 e.places from rfl, w64_toNat fv, w64_add]
    simp only [ne_eq, w64_eq_zero fv, w64_eq_zero l3]
    constructor
    · rintro ⟨⟨_, a, b⟩, ⟨c, d'⟩, p⟩
      rw [w64_toNat (by omega)] at c
      rw [w64_sub b (by omega), w64_toNat (by omega)] at d'
      exact ⟨by omega, ⟨c, b, d'⟩, by omega⟩
    · rintro ⟨a, ⟨c, b, d'⟩, p⟩
      refine ⟨⟨⟨some_, by rw [tagN]; exact tag⟩, by omega, b⟩, ⟨?_, ?_⟩, by omega⟩
      · rw [w64_toNat (by omega)]; exact c
      · rw [w64_sub b (by omega), w64_toNat (by omega)]; exact d'
  by_cases p : e.Pays T d.lamports
  · have pw := iff.2 p
    obtain ⟨_, ⟨h₁, h₂, _⟩, h₃⟩ := id p
    have hin : DueIn H Q d := ⟨words, by rw [← due]; exact as.due⟩
    have q := as.dues
    rw [due] at q
    constructor
    · unfold actW
      rw [ite_eq_left p]
      simp only [pw, true_or, ite_true, n4, n5, ite_false, due]
      simp only [Ep.enc, Ep.pay, dues_append]
      refine St.ext ?_ rfl rfl rfl
      simp only [numD, hv, w64_add, w64_sub h₂ (by omega : e.budget < word64)]
      rw [show (1#64 : Word) = w64 1 from rfl, w64_sub (by omega) l3, w64_add]
    · rw [ite_eq_left p]
      refine ⟨by simp only [Ep.pay]; unfold lim; omega, by simp only [Ep.pay]; unfold lim; omega, by simp only [Ep.pay]; omega, ok.duesIn.append hin q, fun x m => ?_, ok.wake, ok.next⟩
      rcases List.mem_append.1 m with m | m
      · exact ok.dues x m
      · rw [List.mem_singleton.1 m]
        exact ⟨by unfold lim; omega, by rw [last]; omega⟩
  · have pw : ¬ PaysW (around T s c) isL (e.enc H) y := fun h => p (iff.1 h)
    rw [ite_eq_right p]
    refine ⟨?_, ok⟩
    unfold actW
    simp only [pw, n4, n5, or_self, ite_false]
    refine St.ext ?_ rfl rfl rfl
    simp only [BitVec.add_zero]

#assert_std_axioms trySpend_plain soon_refused payVec_refused acts_follow finish_eq pay_enc

end PanZk.Zkvm.SolanaSquared.Sovereign.Book

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SovereignBook.Episode

/-! # What a rule does, on words

`act_enc`: one lane of region `12`, on the blocks of one `Does`, is `Ep.act` of the act that it is about a letter or a wakeup. `deeds_enc`: so the lanes for a rule's list are its acts, one after another. -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.Book

open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-- What is known of the letter that a rule is about: its sender's key is in these blocks. -/
def From (l : Option Letter) (lf lh : Dg) : Prop := ∀ x, l = some x → lf = nar x.sender ∧ low3 lh = hi x.sender

theorem low3_hi (k : Digest) : low3 (hi k) = hi k := rfl
theorem low3_hiN (k : Digest) (n : Nat) : low3 (hiN k n) = hi k := rfl

theorem whom_enc {l : Option Letter} {lf lh : Dg} (fr : From l lf lh) (t : Whom) {y : Deed} (hb : y.a.b = w64 t.tag) (hk : y.k = nar t.key) (hh : y.h = hi t.key) :
    (t.of l = none ∧ y.a.b = 0#64 ∧ l.isSome = false) ∨ ∃ k, t.of l = some k ∧ (y.a.b ≠ 0#64 ∨ l.isSome = true) ∧ toW lf y = nar k ∧ toHiW lh y = hi k := by
  cases t with
  | lit k =>
    have ne : y.a.b ≠ 0#64 := by rw [hb]; exact (by decide : w64 1 ≠ 0#64)
    exact .inr ⟨k, rfl, .inl ne, by unfold toW; rw [ite_eq_left ne]; exact hk, by unfold toHiW; rw [ite_eq_left ne, hh]; rfl⟩
  | sender =>
    have z : y.a.b = 0#64 := hb
    cases l with
    | none => exact .inl ⟨rfl, z, rfl⟩
    | some x =>
      obtain ⟨h₁, h₂⟩ := fr x rfl
      have no : ¬ y.a.b ≠ 0#64 := fun h => h z
      exact .inr ⟨x.sender, rfl, .inr rfl, by unfold toW; rw [ite_eq_right no]; exact h₁, by unfold toHiW; rw [ite_eq_right no]; exact h₂⟩

/-- What the act is, if it is one, makes of the episode. -/
def Ep.did (T : Terms) (at_ ep : Nat) (l : Option Letter) (e : Ep) (d : Does) : Ep := match d.act l with
  | some a => e.act T at_ ep a
  | none => e

theorem did_all (T : Terms) (at_ ep : Nat) (l : Option Letter) : ∀ (ds : List Does) (e : Ep), (ds.filterMap (·.act l)).foldl (Ep.act T at_ ep) e = ds.foldl (Ep.did T at_ ep l) e
  | [], _ => rfl
  | d :: ds, e => by
    rw [List.foldl_cons, List.filterMap_cons]
    unfold Ep.did
    cases d.act l with
    | none => exact did_all T at_ ep l ds e
    | some a => exact did_all T at_ ep l ds (e.act T at_ ep a)

/-- A payment by a way, for the acts that are one. -/
def Ep.paid (T : Terms) (at_ : Nat) (e : Ep) (n : Nat) (way : Way) : Option Key → Ep
  | some k => if e.Pays T n then e.pay ⟨k, n, way, at_ + T.lapse⟩ else e
  | none => e

section
variable (T : Terms) (at_ ep : Nat) (l : Option Letter) (e : Ep) (to : Whom) (n : Amount)

theorem did_pay : e.did T at_ ep l (.pay to n) = e.paid T at_ (n.of l) .here (to.of l) := by
  rcases h : to.of l with _ | k <;> simp only [Ep.did, Does.act, h, Option.map_none, Option.map_some] <;> rfl
theorem did_send : e.did T at_ ep l (.send to n) = e.paid T at_ (n.of l) .above (to.of l) := by
  rcases h : to.of l with _ | k <;> simp only [Ep.did, Does.act, h, Option.map_none, Option.map_some] <;> rfl
theorem did_write (ws : List Nat) : e.did T at_ ep l (.write to ws n) = e.paid T at_ (n.of l) (.letter ws) (to.of l) := by
  rcases h : to.of l with _ | k <;> simp only [Ep.did, Does.act, h, Option.map_none, Option.map_some] <;> rfl
theorem did_payVec (ds : List (Asset × Amount)) : e.did T at_ ep l (.payVec to ds) = e := by
  rcases h : to.of l with _ | k <;> simp only [Ep.did, Does.act, h, Option.map_none, Option.map_some] <;> rfl
end

set_option maxHeartbeats 1600000 in
theorem act_enc {T : Terms} (ft : FitsTerms T) {s : Agent Reflex} {c : Cut} (fs : c.slot < lim) {e : Ep} (ok : EpOk H Q e) {l : Option Letter} (fl : ∀ x, l = some x → FitsLetter x) {lf lh : Dg}
    (fr : From l lf lh) {d : Does} (fd : d.Fits) (din : DoesIn H Q d) {y : Deed} (hb : d.blocks H = y.blocks) (hv : y.v = w64 (d.amount l))
    (as : ActAsked H (around T s c) lf lh (e.enc H) y Q) :
    actW H (around T s c) l.isSome lf lh (e.enc H) y = (e.did T c.slot s.episode l d).enc H ∧ EpOk H Q (e.did T c.slot s.episode l d) := by
  have fs' := fs
  have c3 := ft.lapse
  have c4 := ft.delay
  unfold lim at fs'
  -- An act that is no act of an agent of lamports alone.
  have idle : ∀ (_ : (y.a.b = 0#64 ∧ l.isSome = false) ∨ 3 < y.a.a.toNat) (_ : y.a.a ≠ 4#64) (_ : y.a.a ≠ 5#64), actW H (around T s c) l.isSome lf lh (e.enc H) y = e.enc H := by
    intro h n4 n5
    have pw : ¬ PaysW (around T s c) l.isSome (e.enc H) y := by
      rintro ⟨⟨⟨p, k⟩, _⟩, _⟩
      rcases h with ⟨h₁, h₂⟩ | h
      · rcases p with p | p
        · exact p h₁
        · rw [h₂] at p; cases p
      · omega
    unfold actW
    simp only [pw, n4, n5, or_self, ite_false, BitVec.add_zero]
  -- A payment to somebody.
  have pay : ∀ (t : Whom) (n : Amount) (way : Way), y.a.b = w64 t.tag → y.k = nar t.key → y.h = hi t.key → y.a.a = w64 way.tag → y.v = w64 (n.of l) → n.Fits →
      (if y.a.a = 2#64 then y.q else if y.a.a = 3#64 then ⟨w64 s.episode, w64 e.done, 1#64, 0#64⟩ else Dg.zero) = way.more H → (∀ ws, way = .letter ws → WordsIn H Q ws) →
      ∀ e' : Ep, e' = e.paid T c.slot (n.of l) way (t.of l) → actW H (around T s c) l.isSome lf lh (e.enc H) y = e'.enc H ∧ EpOk H Q e' := by
    intro t n way h₁ h₂ h₃ h₄ h₅ fn h₆ h₇ e' he
    have tag : way.tag ≤ 3 := by cases way <;> simp [Way.tag]
    rcases whom_enc fr t h₁ h₂ h₃ with ⟨no, z, f⟩ | ⟨k, so, some_, to, toHi⟩
    · rw [no] at he
      subst he
      refine ⟨idle (.inl ⟨z, f⟩) ?_ ?_, ok⟩ <;> rw [h₄] <;> intro h <;> have := w64_inj (b := _) (by omega) (by decide) h <;> omega
    · rw [so] at he
      subst he
      exact pay_enc ft fs ok (d := ⟨k, n.of l, way, c.slot + T.lapse⟩) some_ h₄ h₅ (amount_fits fl fn) to toHi rfl h₆ h₇ as
  cases d with
  | pay to n =>
    simp only [Does.blocks, Deed.blocks, List.cons.injEq, and_true] at hb
    obtain ⟨ha, hk, hh, hq⟩ := hb
    refine pay to n .here (by rw [← ha]; rfl) hk.symm hh.symm (by rw [← ha]; rfl) hv fd (by rw [← ha]; rfl) (fun _ h => by cases h) _ (did_pay ..)
  | send to n =>
    simp only [Does.blocks, Deed.blocks, List.cons.injEq, and_true] at hb
    obtain ⟨ha, hk, hh, hq⟩ := hb
    refine pay to n .above (by rw [← ha]; rfl) hk.symm hh.symm (by rw [← ha]; rfl) hv fd (by rw [← ha]; rfl) (fun _ h => by cases h) _ (did_send ..)
  | write to ws n =>
    simp only [Does.blocks, Deed.blocks, List.cons.injEq, and_true] at hb
    obtain ⟨ha, hk, hh, hq⟩ := hb
    refine pay to n (.letter ws) (by rw [← ha]; rfl) hk.symm hh.symm (by rw [← ha]; rfl) hv fd (by rw [← ha, ← hq]; rfl) (fun ws' h => by cases h; exact din.words to ws n rfl) _ (did_write ..)
  | ask r n =>
    simp only [Does.blocks, Deed.blocks, List.cons.injEq, and_true] at hb
    obtain ⟨ha, hk, hh, hq⟩ := hb
    exact pay (.lit r) n (.call ⟨s.episode, e.done⟩) (by rw [← ha]; rfl) hk.symm hh.symm (by rw [← ha]; rfl) hv fd (by rw [← ha]; rfl) (fun _ h => by cases h) _ rfl
  | soon h =>
    simp only [Does.blocks, Deed.blocks, List.cons.injEq, and_true] at hb
    obtain ⟨ha, _⟩ := hb
    exact ⟨idle (.inr (by rw [← ha]; decide)) (by rw [← ha]; decide) (by rw [← ha]; decide), ok⟩
  | payVec to ds =>
    simp only [Does.blocks, Deed.blocks, List.cons.injEq, and_true] at hb
    obtain ⟨ha, _⟩ := hb
    rw [did_payVec]
    exact ⟨idle (.inr (by rw [← ha]; exact (by decide : 3 < (w64 7).toNat))) (by rw [← ha]; exact (by decide : w64 7 ≠ 4#64)) (by rw [← ha]; exact (by decide : w64 7 ≠ 5#64)), ok⟩
  | wake k =>
    simp only [Does.blocks, Deed.blocks, List.cons.injEq, and_true] at hb
    obtain ⟨ha, _⟩ := hb
    have n4 : y.a.a = 4#64 := by rw [← ha]; rfl
    have n5 : ¬ (4#64 : Word) = 5#64 := by decide
    have kd : y.a.d = w64 k := by rw [← ha]; rfl
    have fk : k < word64 := fd
    have pw : ¬ PaysW (around T s c) l.isSome (e.enc H) y := by
      rintro ⟨⟨⟨_, k⟩, _⟩, _⟩
      rw [n4] at k; revert k; decide
    constructor
    · unfold actW
      simp only [pw, n4, n5, or_false, false_or, ite_true, ite_false]
      refine St.ext (congrArg (Dg.mk _ _ _) (w64_add e.done 1)) rfl ?_ rfl
      show (⟨1#64, w64 c.slot + _, 0#64, 0#64⟩ : Dg) = numD 1 (c.slot + min k horizon) 0 0
      rw [kd, w64_toNat fk]
      unfold numD horizon
      by_cases b : k < 0x100000000
      · rw [ite_eq_left b, w64_add, Nat.min_eq_left (by omega)]; rfl
      · rw [ite_eq_right b, show (0x100000000#64 : Word) = w64 (2 ^ 32) from rfl, w64_add, Nat.min_eq_right (by omega)]; rfl
    · refine ⟨ok.spent, ok.budget, ok.places, ok.duesIn, ok.dues, fun n h => ?_, ok.next⟩
      obtain rfl := Option.some.inj h
      unfold horizon; omega
  | become m =>
    simp only [Does.blocks, Deed.blocks, List.cons.injEq, and_true] at hb
    obtain ⟨ha, hk, hh, _⟩ := hb
    have n4 : ¬ (5#64 : Word) = 4#64 := by decide
    have n5 : y.a.a = 5#64 := by rw [← ha]; rfl
    have pw : ¬ PaysW (around T s c) l.isSome (e.enc H) y := by
      rintro ⟨⟨⟨_, k⟩, _⟩, _⟩
      rw [n5] at k; revert k; decide
    have nx : nextW (around T s c) y = hiN m (c.slot + T.delay) := by
      unfold nextW hiN around
      rw [← hh]
      simp only [numD, w64_add]
    constructor
    · unfold actW
      simp only [pw, n4, n5, false_or, ite_true, ite_false, nx, ← hk]
      exact St.ext (congrArg (Dg.mk _ _ _) (w64_add e.done 1)) rfl rfl rfl
    · have q := as.next
      rw [nx, ← hk] at q
      exact ⟨ok.spent, ok.budget, ok.places, ok.duesIn, ok.dues, ok.wake, q⟩

/-- The lanes for a list of deeds: each begins with what the one before left, and its amount is the one that `Is` says. -/
def Deeds (H : Comp) (Q : Asked) (A : Around) (isL : Bool) (lf lh : Dg) (Is : Deed → Prop) : List Deed → St → St → Prop
  | [], st, st' => st = st'
  | y :: ys, st, st' => ChainIn H Q Dg.zero y.blocks ∧ Is y ∧ ActAsked H A lf lh st y Q ∧ Deeds H Q A isL lf lh Is ys (actW H A isL lf lh st y) st'

theorem deeds_enc (nb : ¬ Book.Broken H Q) {T : Terms} (ft : FitsTerms T) {s : Agent Reflex} {c : Cut} (fs : c.slot < lim) {l : Option Letter} (fl : ∀ x, l = some x → FitsLetter x) {lf lh : Dg}
    (fr : From l lf lh) {Is : Deed → Prop} (is : ∀ (d : Does) (y : Deed), d.Fits → d.blocks H = y.blocks → Is y → y.v = w64 (d.amount l)) :
    ∀ {ds : List Does} {ys : List Deed} {e : Ep} {st' : St}, EpOk H Q e → (∀ d ∈ ds, Does.Fits d) → (∀ d ∈ ds, DoesIn H Q d) → ds.map (Does.dg H) = ys.map (fun y => chain H y.blocks) →
      Deeds H Q (around T s c) l.isSome lf lh Is ys (e.enc H) st' →
      st' = (ds.foldl (Ep.did T c.slot s.episode l) e).enc H ∧ EpOk H Q (ds.foldl (Ep.did T c.slot s.episode l) e)
  | [], [], e, st', ok, _, _, _, h => ⟨h.symm, ok⟩
  | [], _ :: _, _, _, _, _, _, e, _ => by cases e
  | _ :: _, [], _, _, _, _, _, e, _ => by cases e
  | d :: ds, y :: ys, e, st', ok, fd, din, same, ⟨q, isy, as, rest⟩ => by
    simp only [List.map_cons, List.cons.injEq] at same
    have hb := chain_eq nb (din d List.mem_cons_self).whole q same.1
    obtain ⟨h₁, h₂⟩ := act_enc ft fs ok fl fr (fd d List.mem_cons_self) (din d List.mem_cons_self) hb (is d y (fd d List.mem_cons_self) hb isy) as
    rw [h₁] at rest
    exact deeds_enc nb ft fs fl fr is (ds := ds) (e := e.did T c.slot s.episode l d) h₂ (fun x m => fd x (List.mem_cons_of_mem _ m)) (fun x m => din x (List.mem_cons_of_mem _ m)) same.2 rest

#assert_std_axioms whom_enc did_all act_enc deeds_enc

end PanZk.Zkvm.SolanaSquared.Sovereign.Book

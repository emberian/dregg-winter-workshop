-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.WindOut

/-!
# Out of ledgers inside ledgers, when the network is gone

A ledger inside another is an account of it, and may have such accounts itself (`ChildSettles`). When the vault is frozen, what is in any of them is paid from the vault, out of the one account of the vault's ledger that all
of it is under. `WindOut` counts what left that account. Here is the count of every account under it: the vault keeps, by the way to it (`Deep.under`), what was paid out of each ledger below and out of each account in one.

A payment is charged to the account that is paid, and to every ledger it lies in, and each has to have it (`Goes.below`, `Goes.home`). So an account below has one count, whether its own key takes its lamports
or those take them who have accounts in it.

* `nobody_below_has_more_than_theirs`: **in every vault that instructions led to, what was paid out of an account below, by whatever way and at any depth, is no more than its record says it has.** The ledger that holds it
  is charged for no more than it holds for it, so nobody else in that ledger is short of anything by it.
* `whoever_is_below_can_leave`: an account at any depth, shown with the records on the way to it and what its own kind asks, is paid, where it and each ledger on the way still have the lamports. No operator, of any of the
  ledgers, is asked for anything.
* `paid_whole_and_through_it`: the case that asks for one count: a ledger whose key took what was left of it has nothing for whoever has an account in it, and the other way round.

An account of a program that came down goes home by `Goes.home`; one with nothing but lamports, which was made below, is paid at its own address (`Made`). Which of the two a record is it says itself, so none is paid as both.
What a proof under an account's own key would take of an account below is not here: such an account has no way out but through what lies in it.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.LedgersOut

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {vault : Dg}

/-- A vault and what it paid out of accounts below: the addresses that lead to each from the vault's ledger, and lamports. -/
structure Deep where
  v : Vault
  under : List (List Dg × Nat)

/-- What left the account that `p` leads to. -/
def paidAt : List (List Dg × Nat) → List Dg → Nat
  | [], _ => 0
  | e :: l, p => (if e.1 = p then e.2 else 0) + paidAt l p

theorem paidAt_append (l m : List (List Dg × Nat)) (p : List Dg) : paidAt (l ++ m) p = paidAt l p + paidAt m p := by
  induction l with
  | nil => simp [paidAt]
  | cons e l ih => simp only [List.cons_append, paidAt, ih]; omega

theorem paidAt_none {l : List (List Dg × Nat)} {p : List Dg} (h : ∀ e ∈ l, e.1 ≠ p) : paidAt l p = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [paidAt, h e List.mem_cons_self, ite_false, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- A Solana account that is paid below at its own address was made there and has lamports alone: its record is of no owner and no data. That of an account that came down has the digest of those, under the number that it left with. -/
def Made : List Dg → Prop
  | _ :: x :: m :: _ => Keyed m ∨ (m.a = 1#64 ∧ x = emptyData)
  | _ => False

/-- The account of a program at `k`, down through the ledgers it went on into (`Lies`), where `p` leads to the first of these. `us`: the way to each of the others, the lamports that come out of it, and those that the ledger
it is in holds for it. -/
inductive Comes (H : Comp) (Q : Asked) (k : Dg) : List Dg → Dg → Nat → List (List Dg × Nat × Nat) → Prop where
  | here (p : List Dg) (st x m a b c : Dg) (sol : m.a = 1#64) (opens : Opens H Q st (slotOf k) [k, x, m, a, b, c]) (came : x ≠ emptyData) : Comes H Q k p st m.b.toNat []
  | further (p : List Dg) (st x m a b c i x' m' fl cm pt : Dg) (n : Nat) (us : List (List Dg × Nat × Nat)) (sol : m.a = 1#64) (opens : Opens H Q st (slotOf k) [k, x, m, a, b, c]) (came : x ≠ emptyData)
      (inst : Opens H Q st (slotOf i) [i, x', m', fl, cm, pt]) (keyed : Keyed m') (there : Comes H Q k (p ++ [i]) cm n us) :
      Comes H Q k p st (m.b.toNat + n) ((p ++ [i], n, lamportsOf [i, x', m', fl, cm, pt]) :: us)

/-- One instruction in slot `now`, with whom it pays. -/
inductive Goes (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (now : Nat) : Deep → List (Dg × Nat) → Deep → Prop where
  /-- One that shows nothing of an account below: a note's spend shows two nullifiers, and the others nothing. -/
  | flat (d : Deep) (v' : Vault) (ps : List (Dg × Nat)) (m : Moves H Q N vault now d.v ps v') (shows : v'.shown = d.v.shown ∨ ∃ a b, v'.shown = a :: b :: d.v.shown) : Goes H Q N vault now d ps ⟨v', d.under⟩
  /-- An account of a ledger below, at `k` in the ledger that `q` leads to. -/
  | below (d : Deep) (i x m fl cm pt to nm st k : Dg) (us : List (List Dg × Nat)) (q : List Dg) (R : List Dg) (p : Option (Seen M)) (n : Nat) (frozen : d.v.frozen = true)
      (inst : Opens H Q d.v.root (slotOf i) [i, x, m, fl, cm, pt]) (keyed : Keyed m) (nested : Nested H Q [i] (nameBelow H vault i) (stand d.v.went (slotOf i) cm) us q nm st) (opens : Opens H Q st (slotOf k) R)
      (at_ : R.head? = some k) (made : Made R) (takes : Takes H Q N nm R (paidAt d.under (q ++ [k])) p to n) (some_ : 0 < n) (own : paidAt d.under (q ++ [k]) + n ≤ lamportsOf R)
      (held : ∀ u ∈ us, paidAt d.under u.1 + n ≤ u.2) (fits : out d.v.escaped (slotOf i) + n ≤ lamportsOf [i, x, m, fl, cm, pt]) (within : d.v.left + n ≤ d.v.taken - amt d.v.exits) (rich : n ≤ d.v.lamports) :
      Goes H Q N vault now d [(to, n)]
        ⟨{ d.v with escaped := (slotOf i, n) :: d.v.escaped, shown := (slotOf i, nm) :: d.v.shown, lamports := d.v.lamports - n }, (q ++ [k], n) :: us.map (fun u => (u.1, n)) ++ d.under⟩
  /-- The account of a program that came down goes home out of the ledgers below, `i` the first of them. -/
  | home (d : Deep) (k x m a b c i x' m' fl cm pt : Dg) (n : Nat) (us : List (List Dg × Nat × Nat)) (frozen : d.v.frozen = true) (sol : m.a = 1#64) (opens : Opens H Q d.v.root (slotOf k) [k, x, m, a, b, c])
      (inst : Opens H Q d.v.root (slotOf i) [i, x', m', fl, cm, pt]) (keyed : Keyed m') (comes : Comes H Q k [i] (stand d.v.went (slotOf i) cm) n us) (once : slotOf k ∉ d.v.escaped.map (·.1))
      (new : (slotOf i, placeBelow (slotOf k)) ∉ d.v.shown) (top : out d.v.escaped (slotOf k) + m.b.toNat ≤ m.b.toNat) (fits : out d.v.escaped (slotOf i) + n ≤ lamportsOf [i, x', m', fl, cm, pt])
      (held : ∀ u ∈ us, paidAt d.under u.1 + u.2.1 ≤ u.2.2) (within : d.v.left + (m.b.toNat + n) ≤ d.v.taken - amt d.v.exits) (rich : m.b.toNat + n ≤ d.v.lamports) :
      Goes H Q N vault now d [(k, m.b.toNat + n)]
        ⟨{ d.v with escaped := (slotOf k, m.b.toNat) :: (slotOf i, n) :: d.v.escaped, shown := (slotOf i, placeBelow (slotOf k)) :: d.v.shown, lamports := d.v.lamports - (m.b.toNat + n) },
          us.map (fun u => (u.1, u.2.1)) ++ d.under⟩

/-- A vault some instructions led to from an opened one, and what it paid below. -/
inductive Led (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) : Deep → Prop where
  | opened (root : Dg) (now lease wind : Nat) : Led H Q N vault ⟨⟨[], 0, [], root, now, lease, wind, false, [], [], [], [], 0, []⟩, []⟩
  | then_ {d d' : Deep} {ps : List (Dg × Nat)} (now : Nat) (h : Led H Q N vault d) (g : Goes H Q N vault now d ps d') : Led H Q N vault d'

/-! ## It is the vault of `WindOut` -/

theorem Comes.lies {k st : Dg} {p : List Dg} {n : Nat} {us : List (List Dg × Nat × Nat)} (h : Comes H Q k p st n us) : ∃ ds, Lies H Q k [] st n ds := by
  induction h with
  | here _ st x m a b c sol opens => exact ⟨_, .here [] st x m a b c sol opens⟩
  | further _ st x m a b c i x' m' fl cm pt n us sol opens came inst keyed _ ih =>
    obtain ⟨ds, l⟩ := ih
    exact ⟨_, .further [] st x m a b c i x' m' fl cm pt n ds sol opens inst keyed l⟩

/-- **Every instruction here is one of the vault's**, so all that `WindOut` says of a vault holds of this one. -/
theorem Goes.moves {now : Nat} {d d' : Deep} {ps : List (Dg × Nat)} (g : Goes H Q N vault now d ps d') : Moves H Q N vault now d.v ps d'.v := by
  cases g with
  | flat _ _ m => exact m
  | below i x m fl cm pt to nm st k us q R p n frozen inst keyed nested opens at_ made takes some_ own held fits within rich =>
    exact .below d.v i x m fl cm pt to nm st us q (slotOf k) R p _ n frozen inst keyed nested opens takes some_ fits within rich
  | home k x m a b c i x' m' fl cm pt n us frozen sol opens inst keyed comes once new top fits held within rich =>
    obtain ⟨ds, l⟩ := comes.lies
    refine .home d.v k (m.b.toNat + n) _ frozen (.further d.v.went d.v.root x m a b c i x' m' fl cm pt n ds sol opens inst keyed l) once ?_ ?_ within rich
    · intro e he; cases List.mem_singleton.1 he; exact new
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact top
      · cases List.mem_singleton.1 he; exact fits

theorem Led.reached {d : Deep} (h : Led H Q N vault d) : Reached H Q N vault d.v := by
  induction h with
  | opened root now lease wind => exact .opened root now lease wind
  | then_ now _ g ih => exact .then_ now ih g.moves

/-! ## What is where -/

/-- In the ledger in the state `st` the account that the addresses lead to, one inside the other, has the record `R`. -/
inductive Stands (H : Comp) (Q : Asked) : Dg → List Dg → List Dg → Prop where
  | one (st k : Dg) (R : List Dg) (opens : Opens H Q st (slotOf k) R) : Stands H Q st [k] R
  | more (st i x m fl cm pt k : Dg) (ks R : List Dg) (inst : Opens H Q st (slotOf i) [i, x, m, fl, cm, pt]) (rest : Stands H Q cm (k :: ks) R) : Stands H Q st (i :: k :: ks) R

/-- Of a frozen vault: the account below that `p` leads to has the record `R`. The first ledger on the way is where its proofs left it. -/
def Has (H : Comp) (Q : Asked) (v : Vault) : List Dg → List Dg → Prop
  | i :: ks, R => ∃ x m fl cm pt : Dg, Opens H Q v.root (slotOf i) [i, x, m, fl, cm, pt] ∧ Stands H Q (stand v.went (slotOf i) cm) ks R
  | [], _ => False

theorem Stands.unique (nb : ¬ Broken H Q) {st : Dg} {p R R' : List Dg} (h : Stands H Q st p R) (h' : Stands H Q st p R') : R = R' := by
  induction h with
  | one st k R opens => cases h' with | one _ _ _ opens' => exact opened_unique nb opens opens'
  | more st i x m fl cm pt k ks R inst rest ih =>
    cases h' with
    | more _ _ x' m' fl' cm' pt' _ _ _ inst' rest' =>
      have e := opened_unique nb inst inst'
      simp only [List.cons.injEq, and_true, true_and] at e
      obtain ⟨-, -, -, rfl, -⟩ := e
      exact ih rest'

theorem Has.unique (nb : ¬ Broken H Q) {v : Vault} : ∀ {p R R' : List Dg}, Has H Q v p R → Has H Q v p R' → R = R'
  | [], _, _, h, _ => h.elim
  | i :: ks, _, _, ⟨x, m, fl, cm, pt, o, s⟩, ⟨x', m', fl', cm', pt', o', s'⟩ => by
    have e := opened_unique nb o o'
    simp only [List.cons.injEq, and_true, true_and] at e
    obtain ⟨-, -, -, rfl, -⟩ := e
    exact s.unique nb s'

/-- What was read on the way down is what stands there. -/
theorem _root_.PanZk.Zkvm.SolanaSquared.Book.Nested.has {T : List Dg → List Dg → Prop} {p q : List Dg} {nm st nm' st' : Dg} {us : List (List Dg × Nat)} (h : Nested H Q p nm st us q nm' st') :
    (∀ ks R, Stands H Q st ks R → T (p ++ ks) R) → (∀ u ∈ us, ∃ R, T u.1 R ∧ u.2 = lamportsOf R) ∧ ∀ ks R, Stands H Q st' ks R → T (q ++ ks) R := by
  induction h with
  | here => exact fun t => ⟨by simp, t⟩
  | into p nm st i x m fl cm pt us q nm' st' inst keyed rest ih =>
    intro t
    obtain ⟨a, b⟩ := ih fun ks R s => by
      cases ks with
      | nil => cases s
      | cons k ks => rw [List.append_assoc]; exact t _ _ (.more st i x m fl cm pt k ks R inst s)
    refine ⟨fun u hu => ?_, b⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨_, t _ _ (.one st i _ inst), rfl⟩
    · exact a u hu

theorem _root_.PanZk.Zkvm.SolanaSquared.Book.Nested.longer {p q : List Dg} {nm st nm' st' : Dg} {us : List (List Dg × Nat)} (h : Nested H Q p nm st us q nm' st') :
    p.length ≤ q.length ∧ ∀ u ∈ us, p.length < u.1.length ∧ u.1.length ≤ q.length := by
  induction h with
  | here => simp
  | into p nm st i x m fl cm pt us q nm' st' inst keyed rest ih =>
    simp only [List.length_append, List.length_singleton] at ih
    refine ⟨by omega, fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · simp only [List.length_append, List.length_singleton]; omega
    · have := ih.2 u hu; omega

/-- Both begin where the way down does. -/
theorem _root_.PanZk.Zkvm.SolanaSquared.Book.Nested.head {i : Dg} {p q : List Dg} {nm st nm' st' : Dg} {us : List (List Dg × Nat)} (h : Nested H Q p nm st us q nm' st') (hp : p.head? = some i) :
    q.head? = some i ∧ ∀ u ∈ us, u.1.head? = some i := by
  induction h with
  | here => exact ⟨hp, by simp⟩
  | into p nm st j x m fl cm pt us q nm' st' inst keyed rest ih =>
    have hp' : (p ++ [j]).head? = some i := by simp [List.head?_append, hp]
    refine ⟨(ih hp').1, fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hp'
    · exact (ih hp').2 u hu

/-- One payment charges each ledger on the way once. -/
theorem _root_.PanZk.Zkvm.SolanaSquared.Book.Nested.once {p q : List Dg} {nm st nm' st' : Dg} {us : List (List Dg × Nat)} (h : Nested H Q p nm st us q nm' st') (n : Nat) (P : List Dg) :
    paidAt (us.map fun u => (u.1, n)) P = 0 ∨ (paidAt (us.map fun u => (u.1, n)) P = n ∧ ∃ u ∈ us, u.1 = P) := by
  induction h with
  | here => exact .inl rfl
  | into p nm st i x m fl cm pt us q nm' st' inst keyed rest ih =>
    simp only [List.map_cons, paidAt]
    by_cases e : p ++ [i] = P
    · refine .inr ⟨?_, _, List.mem_cons_self, e⟩
      rw [ite_eq_left e, paidAt_none fun y hy => ?_, Nat.add_zero]
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
      intro same
      have := (rest.longer.2 u hu).1
      dsimp only at same
      rw [same, ← e] at this
      omega
    · rw [ite_eq_right e, Nat.zero_add]
      rcases ih with z | ⟨z, u, hu, hp⟩
      · exact .inl z
      · exact .inr ⟨z, u, List.mem_cons_of_mem _ hu, hp⟩

theorem Comes.has {T : List Dg → List Dg → Prop} {k st : Dg} {p : List Dg} {n : Nat} {us : List (List Dg × Nat × Nat)} (h : Comes H Q k p st n us) :
    (∀ ks R, Stands H Q st ks R → T (p ++ ks) R) → ∀ u ∈ us, ∃ R, T u.1 R ∧ u.2.2 = lamportsOf R := by
  induction h with
  | here => exact fun _ => by simp
  | further p st x m a b c i x' m' fl cm pt n us sol opens came inst keyed there ih =>
    intro t u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨_, t _ _ (.one st i _ inst), rfl⟩
    · refine ih (fun ks R s => ?_) u hu
      cases ks with
      | nil => cases s
      | cons k ks => rw [List.append_assoc]; exact t _ _ (.more st i x' m' fl cm pt k ks R inst s)

theorem Comes.longer {k st : Dg} {p : List Dg} {n : Nat} {us : List (List Dg × Nat × Nat)} (h : Comes H Q k p st n us) : ∀ u ∈ us, p.length < u.1.length := by
  induction h with
  | here => simp
  | further p st x m a b c i x' m' fl cm pt n us sol opens came inst keyed there ih =>
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · simp
    · have := ih u hu; simp only [List.length_append, List.length_singleton] at this; omega

theorem Comes.head {i k st : Dg} {p : List Dg} {n : Nat} {us : List (List Dg × Nat × Nat)} (h : Comes H Q k p st n us) (hp : p.head? = some i) : ∀ u ∈ us, u.1.head? = some i := by
  induction h with
  | here => simp
  | further p st x m a b c j x' m' fl cm pt n us sol opens came inst keyed there ih =>
    have hp' : (p ++ [j]).head? = some i := by simp [List.head?_append, hp]
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hp'
    · exact ih hp' u hu

theorem Comes.once {k st : Dg} {p : List Dg} {n : Nat} {us : List (List Dg × Nat × Nat)} (h : Comes H Q k p st n us) (P : List Dg) :
    paidAt (us.map fun u => (u.1, u.2.1)) P = 0 ∨ ∃ u ∈ us, u.1 = P ∧ paidAt (us.map fun u => (u.1, u.2.1)) P = u.2.1 := by
  induction h with
  | here => exact .inl rfl
  | further p st x m a b c i x' m' fl cm pt n us sol opens came inst keyed there ih =>
    simp only [List.map_cons, paidAt]
    by_cases e : p ++ [i] = P
    · refine .inr ⟨_, List.mem_cons_self, e, ?_⟩
      rw [ite_eq_left e, paidAt_none fun y hy => ?_, Nat.add_zero]
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
      intro same
      have := there.longer u hu
      dsimp only at same
      rw [same, ← e] at this
      omega
    · rw [ite_eq_right e, Nat.zero_add]
      rcases ih with z | ⟨u, hu, hp, z⟩
      · exact .inl z
      · exact .inr ⟨u, List.mem_cons_of_mem _ hu, hp, z⟩

/-! ## One count -/

/-- What every instruction keeps of the count. -/
structure Counted (H : Comp) (Q : Asked) (d : Deep) : Prop where
  live : d.v.frozen = false → d.under = []
  /-- Of an account through which something left, something was shown: its proofs do not go on. -/
  shown : ∀ e ∈ d.under, ∃ i, e.1.head? = some i ∧ ∃ s ∈ d.v.shown, s.1 = slotOf i
  within : ∀ p R, Has H Q d.v p R → paidAt d.under p ≤ lamportsOf R

/-- An instruction leaves a frozen vault's accounts below where they are, but for one of which nothing was shown. -/
theorem stands_still {now : Nat} {v v' : Vault} {ps : List (Dg × Nat)} (m : Moves H Q N vault now v ps v') (_f : v.frozen = true) :
    v'.went = v.went ∨ ∃ (k com : Dg), v'.went = (slotOf k, com) :: v.went ∧ ∀ e ∈ v.shown, e.1 ≠ slotOf k := by
  cases m with
  | leave k x m fl cm pt to com n t d0 began slot frozen opens keyed unshown => exact .inr ⟨k, com, rfl, unshown⟩
  | _ => exact .inl rfl

theorem led_counted (nb : ¬ Broken H Q) {d : Deep} (h : Led H Q N vault d) : Counted H Q d := by
  induction h with
  | opened => exact ⟨fun _ => rfl, by simp, fun _ _ _ => Nat.zero_le _⟩
  | @then_ d d' ps now _ g ih =>
    cases g with
    | flat v' _ m shows =>
      refine ⟨fun live => ih.live ?_, fun e he => ?_, fun p R has => ?_⟩
      · cases f : d.v.frozen with
        | false => rfl
        | true => rw [(frozen_for_good m f).1] at live; cases live
      · obtain ⟨i, hi, s, hs, e⟩ := ih.shown e he
        exact ⟨i, hi, s, shown_stays m s hs, e⟩
      · dsimp only at has ⊢
        cases f : d.v.frozen with
        | false => rw [ih.live f]; exact Nat.zero_le _
        | true =>
          cases p with
          | nil => exact has.elim
          | cons i ks =>
            obtain ⟨x, mt, fl, cm, pt, o, s⟩ := has
            rw [(frozen_for_good m f).2.1] at o
            rcases stands_still m f with e | ⟨k, com, e, un⟩
            · rw [e] at s
              exact ih.within _ _ ⟨x, mt, fl, cm, pt, o, s⟩
            · by_cases same : slotOf k = slotOf i
              · rw [paidAt_none]; · exact Nat.zero_le _
                intro y hy e'
                obtain ⟨j, hj, z, hz, ez⟩ := ih.shown y hy
                rw [e', List.head?_cons, Option.some.injEq] at hj
                subst hj
                exact un z hz (ez.trans same.symm)
              · rw [e] at s
                simp only [stand, ite_eq_right same] at s
                exact ih.within _ _ ⟨x, mt, fl, cm, pt, o, s⟩
    | below i x m fl cm pt to nm st k us q R p n frozen inst keyed nested opens at_ made takes some_ own held fits within rich =>
      have start : ∀ ks R, Stands H Q (stand d.v.went (slotOf i) cm) ks R → Has H Q d.v ([i] ++ ks) R := fun ks R s => ⟨x, m, fl, cm, pt, inst, s⟩
      obtain ⟨way, there⟩ := nested.has start
      obtain ⟨hq, hus⟩ := nested.head (i := i) rfl
      have own' := there [k] R (.one st k R opens)
      refine ⟨fun live => absurd (frozen.symm.trans live) (by decide), fun e he => ?_, fun P R' has => ?_⟩
      · rcases List.mem_append.1 he with he | he
        · refine ⟨i, ?_, _, List.mem_cons_self, rfl⟩
          rcases List.mem_cons.1 he with rfl | he
          · simp [List.head?_append, hq]
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he; exact hus u hu
        · obtain ⟨j, hj, s, hs, e⟩ := ih.shown e he
          exact ⟨j, hj, s, List.mem_cons_of_mem _ hs, e⟩
      · have has : Has H Q d.v P R' := has
        have low := ih.within P R' has
        dsimp only
        rw [List.cons_append, paidAt, paidAt_append]
        by_cases e : q ++ [k] = P
        · subst e
          have z : paidAt (us.map fun u => (u.1, n)) (q ++ [k]) = 0 := paidAt_none fun y hy => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
            intro same
            have := (nested.longer.2 u hu).2
            dsimp only at same
            rw [same, List.length_append, List.length_singleton] at this; omega
          rw [has.unique nb own', ite_eq_left rfl, z]; omega
        · rw [ite_eq_right e]
          rcases nested.once n P with z | ⟨z, u, hu, rfl⟩
          · rw [z]; omega
          · obtain ⟨R₀, h₀, c₀⟩ := way u hu
            have := held u hu
            rw [z, has.unique nb h₀, ← c₀]; omega
    | home k x m a b c i x' m' fl cm pt n us frozen sol opens inst keyed comes once new top fits held within rich =>
      have start : ∀ ks R, Stands H Q (stand d.v.went (slotOf i) cm) ks R → Has H Q d.v ([i] ++ ks) R := fun ks R s => ⟨x', m', fl, cm, pt, inst, s⟩
      have way := comes.has start
      have hus := comes.head (i := i) rfl
      refine ⟨fun live => absurd (frozen.symm.trans live) (by decide), fun e he => ?_, fun P R' has => ?_⟩
      · rcases List.mem_append.1 he with he | he
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
          exact ⟨i, hus u hu, _, List.mem_cons_self, rfl⟩
        · obtain ⟨j, hj, s, hs, e⟩ := ih.shown e he
          exact ⟨j, hj, s, List.mem_cons_of_mem _ hs, e⟩
      · have has : Has H Q d.v P R' := has
        have low := ih.within P R' has
        dsimp only
        rw [paidAt_append]
        rcases comes.once P with z | ⟨u, hu, rfl, z⟩
        · rw [z]; omega
        · obtain ⟨R₀, h₀, c₀⟩ := way u hu
          have := held u hu
          rw [z, has.unique nb h₀, ← c₀]; omega

/-- **Nobody below has more than theirs.** In every vault that instructions led to, what was paid out of the account that `p` leads to, at any depth, is no more than the lamports of its record: by its own key, as a treasury, and
through whatever ledgers and accounts lie in it, all together. -/
theorem nobody_below_has_more_than_theirs (nb : ¬ Broken H Q) {d : Deep} (h : Led H Q N vault d) {p R : List Dg} (has : Has H Q d.v p R) : paidAt d.under p ≤ lamportsOf R :=
  (led_counted nb h).within p R has

/-- **A ledger whose key took all of it has nothing for who is in it**, and one whose accounts took all has nothing for its key: no instruction pays another lamport out of an account below whose count has reached what
its record says. -/
theorem paid_whole_and_through_it (nb : ¬ Broken H Q) {d d' : Deep} (h : Led H Q N vault d) {now : Nat} {ps : List (Dg × Nat)} (g : Goes H Q N vault now d ps d') {p R : List Dg}
    (has : Has H Q d.v p R) (all : paidAt d.under p = lamportsOf R) : paidAt d'.under p = lamportsOf R := by
  have more : paidAt d.under p ≤ paidAt d'.under p := by
    cases g with
    | flat => exact Nat.le_refl _
    | below => dsimp only; rw [paidAt_append]; omega
    | home => dsimp only; rw [paidAt_append]; omega
  have same : d'.under = d.under ∨ Has H Q d'.v p R := by
    cases g with
    | flat => exact .inl rfl
    | below => exact .inr (by cases p with | nil => exact has.elim | cons => exact has)
    | home => exact .inr (by cases p with | nil => exact has.elim | cons => exact has)
  rcases same with e | has'
  · rw [e, all]
  · have := nobody_below_has_more_than_theirs nb (.then_ now h g) has'
    omega

/-- **Whoever is below can leave**, at any depth: an account shown with the records on the way to it, by what its own kind asks. It is paid where the account, each ledger on the way and the vault's ledger's account that
all of it is under still have the lamports; and then it is counted. -/
theorem whoever_is_below_can_leave (nb : ¬ Broken H Q) {d : Deep} (h : Led H Q N vault d) (f : d.v.frozen = true) {s : L2State} (u : Under H Q d.v s) {i : Key} {w : VkAccount} (here : (i, .vk w) ∈ s.accounts)
    {now n : Nat} {to nm st k : Dg} {us : List (List Dg × Nat)} {q R : List Dg} {p : Option (Seen M)} (nested : Nested H Q [nar i] (nameBelow H vault (nar i)) (stand d.v.went (slot i) (nar w.commitment)) us q nm st)
    (opens : Opens H Q st (slotOf k) R) (at_ : R.head? = some k) (made : Made R) (takes : Takes H Q N nm R (paidAt d.under (q ++ [k])) p to n) (pos : 0 < n) (own : paidAt d.under (q ++ [k]) + n ≤ lamportsOf R)
    (held : ∀ u ∈ us, paidAt d.under u.1 + n ≤ u.2) (fits : out d.v.escaped (slot i) + n ≤ lam (.vk w)) :
    ∃ d', Goes H Q N vault now d [(to, n)] d' ∧ paidAt d'.under (q ++ [k]) = paidAt d.under (q ++ [k]) + n ∧ Under H Q d'.v s := by
  obtain ⟨v', m, rfl, u'⟩ := every_account_below_can_leave_frozen_vault (now := now) nb h.reached f u here nested opens takes pos fits
  have g := u.good.ledger.accounts _ here
  have open_ := account_opens nb u here
  have all := lamportsOf_enc (k := i) g
  obtain ⟨mt, fl, pt, e, keyed, _⟩ := keyed_vk i w
  simp only at open_
  rw [e] at open_ all
  have still_ := stays_ge (m := d.v.escaped) here
  obtain ⟨l, low⟩ := left_is nb h.reached u
  have sol := (windout_solvent h.reached u).resolve_left nb
  have c := outOf_stays u.good.ledger.accounts low
  have b := u.backed
  have hv := u.vault
  unfold Backed supply at b
  simp only [ite_true] at b
  simp only at still_
  refine ⟨_, .below d (nar i) (nar w.vk) mt fl (nar w.commitment) pt to nm st k us q R p n f open_ keyed nested opens at_ made takes pos own held (by rw [all]; exact fits) (by omega) (by omega), ?_, u'⟩
  have z : paidAt (us.map fun u => (u.1, n)) (q ++ [k]) = 0 := paidAt_none fun y hy => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    intro same
    have := (nested.longer.2 u hu).2
    dsimp only at same
    rw [same, List.length_append, List.length_singleton] at this; omega
  dsimp only
  rw [List.cons_append, paidAt, paidAt_append, ite_eq_left rfl, z]; omega

#assert_std_axioms Goes.moves Led.reached Has.unique led_counted nobody_below_has_more_than_theirs paid_whole_and_through_it whoever_is_below_can_leave

end PanZk.Zkvm.SolanaSquared.Book.LedgersOut

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.LedgersOut
import PanZk.Zkvm.SolanaSquaredBook.ChildSettles

/-!
# Everybody gets out, at any depth

`LedgersOut.whoever_is_below_can_leave` pays an account of a ledger below where every ledger on the way still has the lamports. Here is why they do.

A ledger inside another is under its code, which is no key that Solana reads (`ChildSettles.Own`): nobody's key takes what is held for it (`Own.shut`), so what leaves it leaves through its accounts, and each of those is counted (`paid_through`). It has no more
than is held for it, which is what its batches kept while it lived (`ChildSettles.covered_stays`, `Fine.backed`). So whatever others took before, in whatever order, there is enough left for what is left of each:

* `everybody_below_gets_out`: **in a frozen vault, whoever has an account in a ledger of this kind, inside ledgers of this kind at any depth, is paid all that their account still has**, by the evidence that its kind asks, and nothing
  that anybody did or does in any of the ledgers prevents it. Neither the network nor whoever ran any of the ledgers is asked.

The ledgers are of accounts under keys and of lamports at Solana addresses, as those of a network that settles by proofs are (`Plain`). One into which programs' accounts came down pays those by `Goes.home`, which counts
them at the ledgers and not at an account below; it has `nobody_below_has_more_than_theirs` and not this.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.LedgersOut

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {M : Type} {N : Native M} {vault : Dg}

/-! ## The ledger at the end of a way -/

/-- From a ledger in the state `st` the addresses lead to one in the state `st'`. -/
inductive Leads (H : Comp) (Q : Asked) : Dg → List Dg → Dg → Prop where
  | here (st : Dg) : Leads H Q st [] st
  | into (st i x m fl cm pt : Dg) (ks : List Dg) (st' : Dg) (inst : Opens H Q st (slotOf i) [i, x, m, fl, cm, pt]) (rest : Leads H Q cm ks st') : Leads H Q st (i :: ks) st'

/-- In a frozen vault the ledger below that `p` leads to is in the state `st`. -/
def At (H : Comp) (Q : Asked) (v : Vault) : List Dg → Dg → Prop
  | i :: ks, st => ∃ x m fl cm pt : Dg, Opens H Q v.root (slotOf i) [i, x, m, fl, cm, pt] ∧ Leads H Q (stand v.went (slotOf i) cm) ks st
  | [], _ => False

theorem Leads.snoc {st st' : Dg} {p : List Dg} (h : Leads H Q st p st') {i x m fl cm pt : Dg} (o : Opens H Q st' (slotOf i) [i, x, m, fl, cm, pt]) : Leads H Q st (p ++ [i]) cm := by
  induction h with
  | here st => exact .into st i x m fl cm pt [] cm o (.here cm)
  | into st j x' m' fl' cm' pt' ks st' inst _ ih => exact .into st j x' m' fl' cm' pt' _ cm inst (ih o)

theorem Leads.unique (nb : ¬ Broken H Q) {st a b : Dg} {p : List Dg} (h : Leads H Q st p a) (h' : Leads H Q st p b) : a = b := by
  induction h with
  | here => cases h'; rfl
  | into st i x m fl cm pt ks st' inst _ ih =>
    cases h' with
    | into _ _ x' m' fl' cm' pt' _ _ inst' rest' =>
      have e := opened_unique nb inst inst'
      simp only [List.cons.injEq, and_true, true_and] at e
      obtain ⟨-, -, -, rfl, -⟩ := e
      exact ih rest'

theorem At.snoc {v : Vault} : ∀ {p : List Dg} {st : Dg}, At H Q v p st → ∀ {i x m fl cm pt : Dg}, Opens H Q st (slotOf i) [i, x, m, fl, cm, pt] → At H Q v (p ++ [i]) cm
  | [], _, h, _, _, _, _, _, _, _ => h.elim
  | _ :: _, _, ⟨x, m, fl, cm, pt, o, l⟩, _, _, _, _, _, _, o' => ⟨x, m, fl, cm, pt, o, l.snoc o'⟩

theorem At.unique (nb : ¬ Broken H Q) {v : Vault} : ∀ {p : List Dg} {a b : Dg}, At H Q v p a → At H Q v p b → a = b
  | [], _, _, h, _ => h.elim
  | i :: ks, _, _, ⟨x, m, fl, cm, pt, o, l⟩, ⟨x', m', fl', cm', pt', o', l'⟩ => by
    have e := opened_unique nb o o'
    simp only [List.cons.injEq, and_true, true_and] at e
    obtain ⟨-, -, -, rfl, -⟩ := e
    exact l.unique nb l'

/-- A ledger and its account in the one before are at one place. -/
theorem At.has {v : Vault} : ∀ {p : List Dg} {st : Dg}, At H Q v p st → ∀ {k : Dg} {R : List Dg}, Opens H Q st (slotOf k) R → Has H Q v (p ++ [k]) R
  | [], _, h, _, _, _ => h.elim
  | i :: ks, st, ⟨x, m, fl, cm, pt, o, l⟩, k, R, o' => by
    refine ⟨x, m, fl, cm, pt, o, ?_⟩
    generalize stand v.went (slotOf i) cm = a at l
    clear o
    induction l with
    | here st => exact .one st k R o'
    | into st j x m fl cm pt ks st' inst _ ih =>
      have := ih o'
      cases ks with
      | nil => exact .more st j x m fl cm pt k [] R inst this
      | cons l ls => exact .more st j x m fl cm pt l (ls ++ [k]) R inst this

/-- What a payment charges on its way down: at each ledger, an account of it too, the next on the way or the one that is paid. -/
theorem _root_.PanZk.Zkvm.SolanaSquared.Book.Nested.next {T : List Dg → Dg → Prop} {p q : List Dg} {nm st nm' st' : Dg} {us : List (List Dg × Nat)} (h : Nested H Q p nm st us q nm' st')
    (step : ∀ {P s i x m fl cm pt}, T P s → Opens H Q s (slotOf i) [i, x, m, fl, cm, pt] → T (P ++ [i]) cm) (start : T p st) {k : Dg} {R : List Dg} (last : Opens H Q st' (slotOf k) R) (head : R.head? = some k) :
    T q st' ∧ ∀ u ∈ us, ∃ s y R', T u.1 s ∧ Opens H Q s (slotOf y) R' ∧ R'.head? = some y ∧ (u.1 ++ [y] = q ++ [k] ∨ ∃ u' ∈ us, u'.1 = u.1 ++ [y]) := by
  induction h with
  | here => exact ⟨start, by simp⟩
  | into p nm st i x m fl cm pt us q nm' st' inst keyed rest ih =>
    have at_ := step start inst
    obtain ⟨there, on⟩ := ih at_ last
    refine ⟨there, fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · cases rest with
      | here => exact ⟨cm, k, R, at_, last, head, .inl rfl⟩
      | into _ _ _ j x' m' fl' cm' pt' _ _ _ _ inst' => exact ⟨cm, j, _, at_, inst', rfl, .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩⟩
    · obtain ⟨s, y, R', a, b, c, e⟩ := on u hu
      exact ⟨s, y, R', a, b, c, e.imp id fun ⟨u', hu', e'⟩ => ⟨u', List.mem_cons_of_mem _ hu', e'⟩⟩

/-- In each ledger that an account goes home out of it has a place, and not that of lamports alone. -/
theorem Comes.crosses {T : List Dg → Dg → Prop} {k st : Dg} {p : List Dg} {n : Nat} {us : List (List Dg × Nat × Nat)} (h : Comes H Q k p st n us)
    (step : ∀ {P s i x m fl cm pt}, T P s → Opens H Q s (slotOf i) [i, x, m, fl, cm, pt] → T (P ++ [i]) cm) (start : T p st) :
    (∃ x m a b c : Dg, Opens H Q st (slotOf k) [k, x, m, a, b, c] ∧ m.a = 1#64 ∧ x ≠ emptyData) ∧
      ∀ u ∈ us, ∃ s x m a b c, T u.1 s ∧ Opens H Q s (slotOf k) [k, x, m, a, b, c] ∧ m.a = 1#64 ∧ x ≠ emptyData := by
  induction h with
  | here p st x m a b c sol opens came => exact ⟨⟨x, m, a, b, c, opens, sol, came⟩, by simp⟩
  | further p st x m a b c i x' m' fl cm pt n us sol opens came inst keyed there ih =>
    have at_ := step start inst
    obtain ⟨⟨x₁, m₁, a₁, b₁, c₁, o₁, s₁, e₁⟩, on⟩ := ih at_
    refine ⟨⟨x, m, a, b, c, opens, sol, came⟩, fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨cm, x₁, m₁, a₁, b₁, c₁, at_, o₁, s₁, e₁⟩
    · exact on u hu

/-! ## What such a ledger is -/

/-- The ledger `s` is what the root `st` is of, and those who have it have the hashes. -/
structure Holds (H : Comp) (Q : Asked) (st : Dg) (s : L2State) : Prop where
  good : GoodLedger s.accounts
  within : LedgerIn H Q s.accounts
  asked : RootIn H Q s
  root : st = rootOf H s

/-- Its accounts are of keys, or lamports alone. -/
def Plain (s : L2State) : Prop := ∀ e ∈ s.accounts, Made (enc e.1 e.2)

/-- Nobody's key takes what an account has. A ledger inside another is under its code, which is no such key (`unread_key_never_moves`). -/
def Shut (H : Comp) (Q : Asked) (N : Native M) (R : List Dg) : Prop := ∀ nm paid p to n, ¬ Takes H Q N nm R paid p to n

theorem enc_head (k : Key) (a : Account) : (enc k a).head? = some (nar k) := by
  cases a with
  | svm l t x => cases t with
    | none => rfl
    | some t => obtain ⟨_, _⟩ := t; rfl
  | mint => rfl
  | vk => rfl

theorem Holds.is (nb : ¬ Broken H Q) {st : Dg} {s : L2State} (h : Holds H Q st s) {y : Dg} {R : List Dg} (o : Opens H Q st (slotOf y) R) (head : R.head? = some y) :
    ∃ e ∈ s.accounts, nar e.1 = y ∧ enc e.1 e.2 = R := by
  obtain ⟨e, he, _, r⟩ := opens_state nb h.good h.within h.asked (h.root ▸ o)
  exact ⟨e, he, Option.some.inj ((enc_head e.1 e.2).symm.trans (r ▸ head)), r⟩

theorem Holds.opens (nb : ¬ Broken H Q) {st : Dg} {s : L2State} (h : Holds H Q st s) {e : Key × Account} (he : e ∈ s.accounts) : Opens H Q st (slotOf (nar e.1)) (enc e.1 e.2) :=
  h.root ▸ state_opens nb h.good h.within h.asked he

/-- No account that came down has a place in it. -/
theorem Plain.nobody_crosses (nb : ¬ Broken H Q) {st : Dg} {s : L2State} (h : Holds H Q st s) (plain : Plain s) {k x m a b c : Dg} (o : Opens H Q st (slotOf k) [k, x, m, a, b, c]) (sol : m.a = 1#64)
    (came : x ≠ emptyData) : False := by
  obtain ⟨e, he, _, r⟩ := h.is nb o rfl
  have := plain e he
  rw [r] at this
  rcases this with (t | t) | ⟨_, t⟩
  · rw [sol] at t; exact absurd t (by decide)
  · rw [sol] at t; exact absurd t (by decide)
  · exact came t

/-! ## What left it left its accounts -/

/-- What left the accounts of `l`, in the ledger that `p` leads to. -/
def through (m : List (List Dg × Nat)) (p : List Dg) (l : Ledger) : Nat := (l.map fun e => paidAt m (p ++ [nar e.1])).sum

theorem through_append (m m' : List (List Dg × Nat)) (p : List Dg) : ∀ l : Ledger, through (m ++ m') p l = through m p l + through m' p l
  | [] => rfl
  | e :: l => by
    have := through_append m m' p l
    simp only [through, List.map_cons, List.sum_cons, paidAt_append] at this ⊢; omega

theorem through_ge {m : List (List Dg × Nat)} {p : List Dg} {e : Key × Account} : ∀ {l : Ledger}, e ∈ l → paidAt m (p ++ [nar e.1]) ≤ through m p l
  | x :: l, h => by
    simp only [through, List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := through_ge (m := m) (p := p) h; simp only [through] at this; omega

theorem paidAt_mem {m : List (List Dg × Nat)} {e : List Dg × Nat} : ∀ (_ : e ∈ m), e.2 ≤ paidAt m e.1 := by
  induction m with
  | nil => simp
  | cons x m ih =>
    intro h
    simp only [paidAt]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; omega

/-- What is left of one account is no more than what is left of all of them. -/
theorem left_of_one {m : List (List Dg × Nat)} {p : List Dg} {e : Key × Account} : ∀ {l : Ledger}, e ∈ l → (∀ x ∈ l, paidAt m (p ++ [nar x.1]) ≤ lam x.2) →
    through m p l + (lam e.2 - paidAt m (p ++ [nar e.1])) ≤ (l.map fun x => lam x.2).sum
  | x :: l, h, low => by
    have hx := low x List.mem_cons_self
    simp only [through, List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · have : ∀ {l : Ledger}, (∀ x ∈ l, paidAt m (p ++ [nar x.1]) ≤ lam x.2) → (l.map fun e => paidAt m (p ++ [nar e.1])).sum ≤ (l.map fun x => lam x.2).sum := by
        intro l
        induction l with
        | nil => simp
        | cons y l ih => intro low; have a := low y List.mem_cons_self; have b := ih fun z hz => low z (List.mem_cons_of_mem _ hz); simp only [List.map_cons, List.sum_cons]; omega
      have := this fun y hy => low y (List.mem_cons_of_mem _ hy)
      omega
    · have := left_of_one (m := m) (p := p) h fun y hy => low y (List.mem_cons_of_mem _ hy)
      simp only [through] at this; omega

/-- What an instruction leaves of the way to an account below: what it was, or nothing was paid there. -/
theorem flat_at {now : Nat} {d : Deep} {v' : Vault} {ps : List (Dg × Nat)} (c : Counted H Q d) (m : Moves H Q N vault now d.v ps v') (f : d.v.frozen = true) {i : Dg} :
    (∀ cm, stand v'.went (slotOf i) cm = stand d.v.went (slotOf i) cm) ∨ ∀ ks, paidAt d.under (i :: ks) = 0 := by
  rcases stands_still m f with e | ⟨k, com, e, un⟩
  · exact .inl fun cm => by rw [e]
  · by_cases same : slotOf k = slotOf i
    · refine .inr fun ks => paidAt_none fun y hy e' => ?_
      obtain ⟨j, hj, z, hz, ez⟩ := c.shown y hy
      rw [e', List.head?_cons, Option.some.injEq] at hj
      subst hj
      exact un z hz (ez.trans same.symm)
    · exact .inl fun cm => by rw [e]; simp only [stand, ite_eq_right same]

/-- **What left a ledger that no key opens left it through its accounts**, and is counted there. -/
theorem paid_through (nb : ¬ Broken H Q) {d : Deep} (h : Led H Q N vault d) : ∀ {p : List Dg} {st : Dg} {s : L2State} {R : List Dg}, At H Q d.v p st → Holds H Q st s → Plain s → Has H Q d.v p R → Shut H Q N R →
    paidAt d.under p ≤ through d.under p s.accounts := by
  induction h with
  | opened => intros; exact Nat.zero_le _
  | @then_ d d' ps now h g ih =>
    intro p st s R at_ holds plain has shut
    have c := led_counted nb h
    cases g with
    | flat v' _ m shows =>
      dsimp only at at_ has ⊢
      cases f : d.v.frozen with
      | false => rw [c.live f]; exact Nat.zero_le _
      | true =>
        cases p with
        | nil => exact at_.elim
        | cons i ks =>
          rcases flat_at c m f (i := i) with same | none_
          · obtain ⟨x, mt, fl, cm, pt, o, l⟩ := at_
            obtain ⟨x', mt', fl', cm', pt', o', l'⟩ := has
            rw [(frozen_for_good m f).2.1] at o o'
            rw [same] at l l'
            exact ih ⟨x, mt, fl, cm, pt, o, l⟩ holds plain ⟨x', mt', fl', cm', pt', o', l'⟩ shut
          · rw [none_]; exact Nat.zero_le _
    | below i x m fl cm pt to nm st₁ k us q R₁ p₁ n frozen inst keyed nested opens head made takes some_ own held fits within rich =>
      have at_ : At H Q d.v p st := by cases p with | nil => exact at_.elim | cons => exact at_
      have has : Has H Q d.v p R := by cases p with | nil => exact has.elim | cons => exact has
      have low := ih at_ holds plain has shut
      have start : At H Q d.v [i] (stand d.v.went (slotOf i) cm) := ⟨x, m, fl, cm, pt, inst, .here _⟩
      obtain ⟨there, on⟩ := nested.next (T := At H Q d.v) (fun t o => t.snoc o) start opens head
      dsimp only
      rw [paidAt_append, through_append]
      have ne : q ++ [k] ≠ p := by
        rintro rfl
        rw [has.unique nb (there.has opens)] at shut
        exact shut _ _ _ _ _ takes
      rw [paidAt, ite_eq_right ne]
      rcases nested.once n p with z | ⟨z, u, hu, rfl⟩
      · rw [z]; omega
      · obtain ⟨st₂, y, R₂, a, b, e, nx⟩ := on u hu
        obtain rfl := at_.unique nb a
        obtain ⟨e₁, he₁, rfl, _⟩ := holds.is nb b e
        have charged : (u.1 ++ [nar e₁.1], n) ∈ (q ++ [k], n) :: us.map (fun u => (u.1, n)) := by
          rcases nx with eq | ⟨u', hu', eq⟩
          · rw [eq]; exact List.mem_cons_self
          · rw [← eq]; exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨u', hu', rfl⟩)
        have a₁ := paidAt_mem charged
        have a₂ := through_ge (m := (q ++ [k], n) :: us.map (fun u => (u.1, n))) (p := u.1) he₁
        dsimp only at a₁
        rw [z]; omega
    | home k x m a b c' i x' m' fl cm pt n us frozen sol opens inst keyed comes once new top fits held within rich =>
      have at_ : At H Q d.v p st := by cases p with | nil => exact at_.elim | cons => exact at_
      have has : Has H Q d.v p R := by cases p with | nil => exact has.elim | cons => exact has
      have low := ih at_ holds plain has shut
      have start : At H Q d.v [i] (stand d.v.went (slotOf i) cm) := ⟨x', m', fl, cm, pt, inst, .here _⟩
      dsimp only
      rw [paidAt_append, through_append]
      rcases comes.once p with z | ⟨u, hu, rfl, z⟩
      · rw [z]; omega
      · obtain ⟨st₂, x₂, m₂, a₂, b₂, c₂, t, o, s₂, e₂⟩ := (comes.crosses (T := At H Q d.v) (fun t o => t.snoc o) start).2 u hu
        obtain rfl := at_.unique nb t
        exact (plain.nobody_crosses nb holds o s₂ e₂).elim

/-- The account of the vault's ledger that all of a way is under: nobody signs for its key, and no proof under it is of a leg or a spend out of the frozen vault. The proofs under a ledger's code are of its batches. -/
structure ShutTop (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (v : Vault) (i : Dg) : Prop where
  shut : ∀ R, Opens H Q v.root (slotOf i) R → Shut H Q N R
  legs : ∀ R, Opens H Q v.root (slotOf i) R → ∀ x, R[1]? = some x → ∀ k to before com d0 nonce slot, N.proves x (exitLeg H vault k x to before com d0 nonce slot) = false
  spends : ∀ R, Opens H Q v.root (slotOf i) R → ∀ x, R[1]? = some x → ∀ k to cm nf₀ nf₁ n, N.proves x (noteOut H vault k to cm nf₀ nf₁ n) = false

/-- The same of the first ledger on a way: what left the vault's ledger's account for it left through its accounts. -/
theorem paid_through_top (nb : ¬ Broken H Q) {d : Deep} (h : Led H Q N vault d) : ∀ {i st : Dg} {s : L2State}, At H Q d.v [i] st → Holds H Q st s → Plain s → ShutTop H Q N vault d.v i →
    out d.v.escaped (slotOf i) ≤ through d.under [i] s.accounts := by
  induction h with
  | opened => intros; exact Nat.zero_le _
  | @then_ d d' ps now h g ih =>
    intro i st s at_ holds plain shut
    have c := led_counted nb h
    have k := reached_kept h.reached
    cases g with
    | flat v' _ m shows =>
      dsimp only at at_ shut ⊢
      cases f : d.v.frozen with
      | false =>
        have : v'.escaped = [] := by
          cases m with
          | deposit => exact (k.live f).2
          | settle => exact (k.live f).2
          | claim => exact (k.live f).2
          | windOut => exact (k.live f).2
          | reclaim _ _ _ fr => rw [f] at fr; cases fr
          | escape _ _ _ _ _ fr => rw [f] at fr; cases fr
          | leave _ _ _ _ _ _ _ _ _ _ _ _ _ fr => rw [f] at fr; cases fr
          | home _ _ _ fr => rw [f] at fr; cases fr
          | note _ _ _ _ _ _ _ _ _ _ fr => rw [f] at fr; cases fr
          | below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fr => rw [f] at fr; cases fr
        rw [this]; exact Nat.zero_le _
      | true =>
        have root : v'.root = d.v.root := (frozen_for_good m f).2.1
        have shut' : ShutTop H Q N vault d.v i := ⟨fun R o => shut.shut R (root ▸ o), fun R o => shut.legs R (root ▸ o), fun R o => shut.spends R (root ▸ o)⟩
        have same : (∀ cm, stand v'.went (slotOf i) cm = stand d.v.went (slotOf i) cm) → out v'.escaped (slotOf i) = out d.v.escaped (slotOf i) → out v'.escaped (slotOf i) ≤ through d.under [i] s.accounts := fun a b => by
          obtain ⟨x, mt, fl, cm, pt, o, l⟩ := at_
          rw [root] at o
          rw [a] at l
          rw [b]
          exact ih ⟨x, mt, fl, cm, pt, o, l⟩ holds plain shut'
        have longer : ∀ {l : List (Nat × Dg)} {a : Nat × Dg}, a :: l ≠ l := fun e => by have := congrArg List.length e; simp at this
        have longer' : ∀ {l : List (Nat × Dg)} {a b c : Nat × Dg}, a :: l ≠ b :: c :: l := fun e => by have := congrArg List.length e; simp at this
        cases m with
        | deposit _ _ live => rw [f] at live; cases live
        | settle _ _ _ live => rw [f] at live; cases live
        | windOut live => rw [f] at live; cases live
        | claim => exact same (fun _ => rfl) rfl
        | reclaim => exact same (fun _ => rfl) rfl
        | escape j to R p n _ opens takes =>
          have ne : j ≠ slotOf i := by rintro rfl; exact shut'.shut R opens _ _ _ _ _ takes
          exact same (fun _ => rfl) (by simp only [out, ite_eq_right ne, Nat.zero_add])
        | leave k' x mt fl cm pt to com n t d0 began slot' _ opens _ _ _ _ _ _ shown =>
          have ne : slotOf k' ≠ slotOf i := fun e => by
            rw [shut'.legs _ (e ▸ opens) x rfl] at shown; cases shown
          exact same (fun _ => by simp only [stand, ite_eq_right ne]) (by simp only [out, ite_eq_right ne, Nat.zero_add])
        | note k' x mt fl cm pt to nf₀ nf₁ n _ opens _ shown =>
          have ne : slotOf k' ≠ slotOf i := fun e => by
            rw [shut'.spends _ (e ▸ opens) x rfl] at shown; cases shown
          exact same (fun _ => rfl) (by simp only [out, ite_eq_right ne, Nat.zero_add])
        | below =>
          rcases shows with e | ⟨a, b, e⟩
          · exact absurd e longer
          · exact absurd e longer'
        | home k' n ds _ lies =>
          cases lies with
          | here _ _ x mt a b c' sol opens =>
            have ne : slotOf k' ≠ slotOf i := fun e => by
              have := shut'.shut _ (e ▸ opens)
              exact this vault 0 _ k' _ (.itself k' x mt a b c' 0 _ (.inl sol) (.inl rfl))
            exact same (fun _ => rfl) (by simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, out, ite_eq_right ne, Nat.zero_add])
          | further =>
            rcases shows with e | ⟨a, b, e⟩
            · exact absurd e longer
            · exact absurd e longer'
    | below j x m fl cm pt to nm st₁ k' us q R₁ p₁ n frozen inst keyed nested opens head made takes some_ own held fits within rich =>
      have shut : ShutTop H Q N vault d.v i := ⟨shut.shut, shut.legs, shut.spends⟩
      have low := ih at_ holds plain shut
      have start : At H Q d.v [j] (stand d.v.went (slotOf j) cm) := ⟨x, m, fl, cm, pt, inst, .here _⟩
      dsimp only
      rw [through_append]
      by_cases e : slotOf j = slotOf i
      · -- One place has one record, so it is that account.
        obtain ⟨x', m', fl', cm', pt', o', l'⟩ := at_
        have r := opened_unique nb (e ▸ inst) o'
        simp only [List.cons.injEq, and_true] at r
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := r
        cases l'
        obtain ⟨y, R₂, o₂, h₂, nx⟩ : ∃ y R₂, Opens H Q (stand d.v.went (slotOf j) cm) (slotOf y) R₂ ∧ R₂.head? = some y ∧ ([j] ++ [y], n) ∈ (q ++ [k'], n) :: us.map (fun u => (u.1, n)) := by
          cases nested with
          | here => exact ⟨k', R₁, opens, head, List.mem_cons_self⟩
          | into _ _ _ l x₁ m₁ fl₁ cm₁ pt₁ us₁ _ _ _ inst₁ => exact ⟨l, _, inst₁, rfl, List.mem_cons_of_mem _ (List.mem_cons_self)⟩
        obtain ⟨e₁, he₁, rfl, _⟩ := holds.is nb o₂ h₂
        have a₁ := paidAt_mem nx
        have a₂ := through_ge (m := (q ++ [k'], n) :: us.map (fun u => (u.1, n))) (p := [j]) he₁
        dsimp only at a₁
        simp only [out, ite_true]; omega
      · simp only [out, ite_eq_right e]; omega
    | home k' x m a b c' j x' m' fl cm pt n us frozen sol opens inst keyed comes once new top fits held within rich =>
      have shut : ShutTop H Q N vault d.v i := ⟨shut.shut, shut.legs, shut.spends⟩
      have low := ih at_ holds plain shut
      have start : At H Q d.v [j] (stand d.v.went (slotOf j) cm) := ⟨x', m', fl, cm, pt, inst, .here _⟩
      dsimp only
      rw [through_append]
      have ne : slotOf k' ≠ slotOf i := fun e => by
        have := shut.shut _ (e ▸ opens)
        exact this vault 0 _ k' _ (.itself k' x m a b c' 0 _ (.inl sol) (.inl rfl))
      have ne' : slotOf j ≠ slotOf i := fun e => by
        obtain ⟨x₁, m₁, fl₁, cm₁, pt₁, o', l'⟩ := at_
        have r := opened_unique nb (e ▸ inst) o'
        simp only [List.cons.injEq, and_true] at r
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := r
        cases l'
        obtain ⟨⟨x₂, m₂, a₂, b₂, c₂, o₂, s₂, e₂⟩, _⟩ := comes.crosses (T := At H Q d.v) (fun t o => t.snoc o) start
        exact plain.nobody_crosses nb holds o₂ s₂ e₂
      simp only [out, ite_eq_right ne, ite_eq_right ne']; omega

/-! ## Everybody -/

/-- What is held for a ledger under its code nobody's key takes. -/
theorem _root_.PanZk.Zkvm.SolanaSquared.Book.Own.shut {k : Key} {w : VkAccount} (own : Own H Q N (nar w.vk)) : Shut H Q N (enc k (.vk w)) := fun nm paid p to n =>
  (unread_key_never_moves (inst := nm) (vault := nm) (k := k) (fun a h e => own.read a h e.symm) own.tree own.book).2.1 paid p to n

theorem _root_.PanZk.Zkvm.SolanaSquared.Book.Own.shutTop (nb : ¬ Broken H Q) {v : Vault} {s : L2State} (u : Under H Q v s) {k : Key} {w : VkAccount} (here : (k, .vk w) ∈ s.accounts) (own : Own H Q N (nar w.vk)) :
    ShutTop H Q N vault v (nar k) := by
  have is : ∀ R, Opens H Q v.root (slotOf (nar k)) R → R = enc k (.vk w) := fun R o => opened_unique nb o (account_opens nb u here)
  obtain ⟨m, fl, pt, e, _, _⟩ := keyed_vk k w
  refine ⟨fun R o => is R o ▸ own.shut, fun R o x hx _ _ _ _ _ _ _ => ?_, fun R o x hx _ _ _ _ _ _ => ?_⟩ <;>
  · rw [is R o, e] at hx
    obtain rfl := Option.some.inj hx
    exact own.book _

/-- What the accounts of a ledger have. -/
def has (s : L2State) : Nat := (s.accounts.map fun e => lam e.2).sum

/-- The ledger `s`, named `nm`, to which `p` leads: one inside another, each under a code that no key opens, of accounts of keys and lamports alone, and with no more than is held for it. -/
inductive Fine (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (v : Vault) (s₀ : L2State) : List Dg → Dg → Dg → L2State → Prop where
  | first (i : Key) (w : VkAccount) (s : L2State) (here : (i, .vk w) ∈ s₀.accounts) (own : Own H Q N (nar w.vk)) (holds : Holds H Q (stand v.went (slot i) (nar w.commitment)) s) (plain : Plain s)
      (backed : has s ≤ lam (.vk w)) : Fine H Q N vault v s₀ [nar i] (nameBelow H vault (nar i)) (stand v.went (slot i) (nar w.commitment)) s
  | inside (p : List Dg) (nm st : Dg) (s : L2State) (i : Key) (w : VkAccount) (s' : L2State) (above : Fine H Q N vault v s₀ p nm st s) (here : (i, .vk w) ∈ s.accounts) (own : Own H Q N (nar w.vk))
      (holds : Holds H Q (nar w.commitment) s') (plain : Plain s') (backed : has s' ≤ lam (.vk w)) : Fine H Q N vault v s₀ (p ++ [nar i]) (nameBelow H nm (nar i)) (nar w.commitment) s'

theorem Fine.holds {v : Vault} {s₀ s : L2State} {p : List Dg} {nm st : Dg} (h : Fine H Q N vault v s₀ p nm st s) : Holds H Q st s ∧ Plain s := by
  cases h with
  | first _ _ _ _ _ holds plain => exact ⟨holds, plain⟩
  | inside _ _ _ _ _ _ _ _ _ _ holds plain => exact ⟨holds, plain⟩

theorem _root_.PanZk.Zkvm.SolanaSquared.Book.Nested.snoc {p q : List Dg} {nm st nm' st' : Dg} {us : List (List Dg × Nat)} (h : Nested H Q p nm st us q nm' st') {i x m fl cm pt : Dg} (o : Opens H Q st' (slotOf i) [i, x, m, fl, cm, pt]) (keyed : Keyed m) :
    Nested H Q p nm st (us ++ [(q ++ [i], lamportsOf [i, x, m, fl, cm, pt])]) (q ++ [i]) (nameBelow H nm' i) cm := by
  induction h with
  | here p nm st => exact .into p nm st i x m fl cm pt [] _ _ _ o keyed (.here _ _ _)
  | into p nm st j x' m' fl' cm' pt' us q nm' st' inst keyed' _ ih => exact .into p nm st j x' m' fl' cm' pt' _ _ _ _ inst keyed' (ih o)

/-- On the way to such a ledger every one has what is left of any account of it. -/
theorem Fine.enough (nb : ¬ Broken H Q) {d : Deep} (h : Led H Q N vault d) {s₀ : L2State} (u : Under H Q d.v s₀) {p : List Dg} {nm st : Dg} {s : L2State} (fine : Fine H Q N vault d.v s₀ p nm st s) :
    At H Q d.v p st ∧ ∃ (i : Key) (w : VkAccount) (us : List (List Dg × Nat)), (i, .vk w) ∈ s₀.accounts ∧
      Nested H Q [nar i] (nameBelow H vault (nar i)) (stand d.v.went (slot i) (nar w.commitment)) us p nm st ∧
      ∀ e ∈ s.accounts, ∀ n, paidAt d.under (p ++ [nar e.1]) + n ≤ lam e.2 → out d.v.escaped (slot i) + n ≤ lam (.vk w) ∧ ∀ u ∈ us, paidAt d.under u.1 + n ≤ u.2 := by
  -- No account below was paid more than it has.
  have low : ∀ {p : List Dg} {st : Dg} {s : L2State}, At H Q d.v p st → Holds H Q st s → ∀ x ∈ s.accounts, paidAt d.under (p ++ [nar x.1]) ≤ lam x.2 := fun at_ holds x hx => by
    have := nobody_below_has_more_than_theirs nb h (at_.has (holds.opens nb hx))
    rwa [lamportsOf_enc (holds.good.accounts x hx)] at this
  induction fine with
  | first i w s here own holds plain backed =>
    have shut := own.shutTop (vault := vault) nb u here
    obtain ⟨m, fl, pt, e, keyed, _⟩ := keyed_vk i w
    have o := account_opens nb u here
    simp only at o
    rw [e] at o
    have at_ : At H Q d.v [nar i] (stand d.v.went (slot i) (nar w.commitment)) := ⟨_, m, fl, _, pt, o, .here _⟩
    refine ⟨at_, i, w, [], here, .here _ _ _, fun x hx n fits => ⟨?_, by simp⟩⟩
    have a := paid_through_top nb h at_ holds plain shut
    have b := left_of_one (m := d.under) (p := [nar i]) hx (low at_ holds)
    have c : slotOf (nar i) = slot i := rfl
    rw [c] at a
    unfold has at backed
    omega
  | inside p nm st s i w s' above here own holds plain backed ih =>
    have shut := own.shut (k := i)
    obtain ⟨at_, j, w', us, here', nested, enough⟩ := ih
    obtain ⟨holds', plain'⟩ := above.holds
    obtain ⟨m, fl, pt, e, keyed, _⟩ := keyed_vk i w
    have o := holds'.opens nb here
    have has_ := at_.has o
    have all := lamportsOf_enc (k := i) (holds'.good.accounts _ here)
    simp only at o all has_
    rw [e] at o all has_ shut
    have there := at_.snoc o
    refine ⟨there, j, w', _, here', nested.snoc o keyed, fun x hx n fits => ?_⟩
    have a := paid_through nb h there holds plain has_ shut
    have b := left_of_one (m := d.under) (p := p ++ [nar i]) hx (low there holds)
    unfold has at backed
    have c : paidAt d.under (p ++ [nar i]) + n ≤ lam (.vk w) := by omega
    obtain ⟨t, r⟩ := enough _ here n c
    refine ⟨t, fun u hu => ?_⟩
    rcases List.mem_append.1 hu with hu | hu
    · exact r u hu
    · cases List.mem_singleton.1 hu
      dsimp only
      rw [all]; exact c

/-- Evidence for the whole outstanding balance. A key consents to the destination.
A program with a floor also runs from the recorded cell. A treasury must authorize
the *final* count, including any earlier withdrawals. An address paid as itself
signs the transaction, which is the evidence that `Takes.itself` asks for, and has no
partial withdrawal instruction. -/
inductive FullAuthority (H : Comp) (Q : Asked) (N : Native M) (nm : Dg) : List Dg → Nat → Dg → Prop
  | address (k m a b c : Dg) (sol : m.a = 1#64) :
      FullAuthority H Q N nm [k, emptyData, m, a, b, c] 0 k
  | key (k x m fl cm pt to : Dg) (paid : Nat) (tag : Keyed m)
      (sig : KeySigns H Q N x (consentFor H nm k to)) :
      FullAuthority H Q N nm [k, x, m, fl, cm, pt] paid to
  | program (k m fl cm pt to prog : Dg) (paid : Nat) (circuit owner : Digest)
      (made : N.made (.program prog circuit owner) = true)
      (run : m.a = tagPlain ∨ (m.a = tagFloor ∧ ∃ i o, cm = N.cell i ∧ N.runs prog i = some o))
      (sig : N.signs owner (wide (consentFor H nm k to)) = true) :
      FullAuthority H Q N nm [k, N.vk (.program prog circuit owner), m, fl, cm, pt] paid to
  | treasury (k m fl pt to floor : Dg) (paid c : Nat) (circuit owner : Digest)
      (ws : List (List Nat × Nat)) (tag : Keyed m) (made : N.made (.vault floor circuit owner) = true)
      (sat : N.satisfied circuit (c + paid) (c + pt.b.toNat) ws = true)
      (sig : N.signs owner (wide (releaseTo H nm k to (c + paid) (c + pt.b.toNat))) = true)
      (nativePort : pt.a ≠ 0#64) :
      FullAuthority H Q N nm [k, N.vk (.vault floor circuit owner), m, fl, N.cell c, pt] paid to
  | unmade (k x fl cm to : Dg) (floored : Bool) (number l : Word) (paid : Nat)
      (plain : floored = false → fl = Dg.zero) (hashed : ChainIn H Q Dg.zero (homeOf floored x fl cm number))
      (at_ : k = chain H (homeOf floored x fl cm number))
      (auth : FullAuthority H Q N nm [k, x, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩,
        fl, cm, ⟨1#64, l, 0#64, 0#64⟩] paid to) :
      FullAuthority H Q N nm [k, emptyData, ⟨1#64, l, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero] paid to

theorem FullAuthority.takes {nm to : Dg} {R : List Dg} {paid : Nat}
    (auth : FullAuthority H Q N nm R paid to) (fits : paid ≤ lamportsOf R) :
    ∃ e, Takes H Q N nm R paid e to (lamportsOf R - paid) := by
  induction auth with
  | address k m a b c sol => exact ⟨_, .itself k _ m a b c 0 _ (.inl sol) (.inl rfl)⟩
  | key k x m fl cm pt to paid tag sig =>
    rcases sig with ⟨pk, rfl, made, signed⟩ | ⟨ps, path, last⟩
    · exact ⟨_, .signer k m fl cm pt to paid pk tag made signed⟩
    · exact ⟨_, .oneTime k x m fl cm pt to paid ps path tag last⟩
  | program k m fl cm pt to prog paid circuit owner made run sig =>
    rcases run with plain | ⟨tag, i, o, rfl, ran⟩
    · exact ⟨_, .owner k m fl cm pt to paid prog circuit owner 0 0 plain made sig⟩
    · exact ⟨_, .runs k m fl pt to paid prog circuit owner i o tag made ran sig⟩
  | treasury k m fl pt to floor paid c circuit owner ws tag made sat sig nativePort =>
    have amount : lamportsOf [k, N.vk (.vault floor circuit owner), m, fl, N.cell c, pt] = pt.b.toNat := by
      rcases tag with t | t <;> simp [lamportsOf, t, tagPlain, tagFloor, nativePort]
    rw [amount] at fits ⊢
    have endCount : c + paid + (pt.b.toNat - paid) = c + pt.b.toNat := by omega
    exact ⟨_, .treasury k m fl pt to paid floor circuit owner c _ ws tag made (by rw [endCount]; exact sat) (by rw [endCount]; exact sig)⟩
  | unmade k x fl cm to floored number l paid plain hashed at_ _ ih =>
    have amount : lamportsOf [k, x, ⟨if floored then tagFloor else tagPlain, 0#64, 0#64, 0#64⟩,
        fl, cm, ⟨1#64, l, 0#64, 0#64⟩] = l.toNat := by cases floored <;> rfl
    obtain ⟨e, t⟩ := ih (by rw [amount]; exact fits)
    rw [amount] at t
    exact ⟨e, .unmade k x fl cm to floored number l paid _ e plain hashed at_ t⟩

/-- A payment of an authorized amount, including a partial treasury withdrawal. -/
theorem payment_below (nb : ¬ Broken H Q) {d : Deep} (h : Led H Q N vault d) (f : d.v.frozen = true) {s₀ : L2State} (u : Under H Q d.v s₀) {p : List Dg} {nm st : Dg} {s : L2State}
    (fine : Fine H Q N vault d.v s₀ p nm st s) {k : Key} {a : Account} (here : (k, a) ∈ s.accounts) {now n : Nat} {to : Dg} {e : Option (Seen M)}
    (takes : Takes H Q N nm (enc k a) (paidAt d.under (p ++ [nar k])) e to n) (pos : 0 < n) (left : paidAt d.under (p ++ [nar k]) + n ≤ lam a) :
    ∃ d', Goes H Q N vault now d [(to, n)] d' ∧ paidAt d'.under (p ++ [nar k]) = paidAt d.under (p ++ [nar k]) + n ∧ Under H Q d'.v s₀ := by
  obtain ⟨_, i, w, us, top, nested, enough⟩ := fine.enough nb h u
  obtain ⟨holds, plain⟩ := fine.holds
  obtain ⟨fits, held⟩ := enough _ here n left
  exact whoever_is_below_can_leave nb h f u top nested (holds.opens nb here) (enc_head k a) (plain _ here) takes pos (by rw [lamportsOf_enc (holds.good.accounts _ here)]; exact left) held fits

/-- **Everybody below gets out.** At any depth, the account's credentials suffice
to pay its entire remainder. The path is charged up to the original balance,
regardless of who withdrew first at any level. -/
theorem everybody_below_gets_out (nb : ¬ Broken H Q) {d : Deep} (h : Led H Q N vault d)
    (f : d.v.frozen = true) {s₀ : L2State} (u : Under H Q d.v s₀) {p : List Dg} {nm st : Dg} {s : L2State}
    (fine : Fine H Q N vault d.v s₀ p nm st s) {k : Key} {a : Account} (here : (k, a) ∈ s.accounts)
    {now : Nat} {to : Dg} (auth : FullAuthority H Q N nm (enc k a) (paidAt d.under (p ++ [nar k])) to)
    (owed : paidAt d.under (p ++ [nar k]) < lam a) :
    let n := lam a - paidAt d.under (p ++ [nar k])
    (∃ e, Takes H Q N nm (enc k a) (paidAt d.under (p ++ [nar k])) e to n) ∧
    ∃ d', Goes H Q N vault now d [(to, n)] d' ∧ paidAt d'.under (p ++ [nar k]) = lam a ∧ Under H Q d'.v s₀ := by
  have amount : lamportsOf (enc k a) = lam a := lamportsOf_enc (fine.holds.1.good.accounts _ here)
  obtain ⟨e, t⟩ := auth.takes (by rw [amount]; exact Nat.le_of_lt owed)
  rw [amount] at t
  obtain ⟨d', g, count, keep⟩ := payment_below (now := now) nb h f u fine here t (by omega) (by omega)
  exact ⟨⟨e, t⟩, d', g, count.trans (Nat.add_sub_of_le (Nat.le_of_lt owed)), keep⟩

/-- What an account's own address signs for, or gets without a signature, is all of it. -/
theorem home_full {r : List Dg} {n paid : Nat} {k : Dg} {e : Option (Seen M)} (own : e = none ∨ ∃ j, e = some (.address j))
    (h : Takes H Q N vault r paid e k n) : n = lamportsOf r := by
  induction h with
  | itself => rfl
  | unmade _ _ _ _ _ floored _ _ _ _ _ _ _ _ _ ih =>
    have eq := ih own
    cases floored <;> exact eq
  | _ => rcases own with e | ⟨_, e⟩ <;> cases e

/-- An address of lamports alone signs, and the witness charges the entire
balance: without the signature nothing leaves, and with it no part does. -/
#tooth tooth_address_full :
    ∀ k : Dg, let R := [k, emptyData, ⟨1#64, 7#64, 0#64, 0#64⟩, Dg.zero, Dg.zero, Dg.zero]
    FullAuthority H Q N vault R 0 k ∧ Takes H Q N vault R 0 (some (.address k)) k 7 ∧
    ¬ Takes H Q N vault R 0 (some (.address k)) k 6 ∧ ∀ to n, ¬ Takes H Q N vault R 0 none to n := by
  intro k R
  refine ⟨.address k _ _ _ _ rfl, .itself k _ _ _ _ _ 0 _ (.inl rfl) (.inl rfl), fun t => ?_, fun to n t => ?_⟩
  · have six : (6 : Nat) = 7 := home_full (.inr ⟨k, rfl⟩) t
    exact absurd six (by decide)
  · obtain ⟨_, e⟩ := lamports_alone_are_signed_for t
    cases e

#assert_std_axioms paid_through paid_through_top Own.shut Own.shutTop Fine.enough FullAuthority.takes payment_below everybody_below_gets_out home_full tooth_address_full

end PanZk.Zkvm.SolanaSquared.Book.LedgersOut

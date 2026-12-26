-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Sound

/-!
# No deposit holds up the book

`deposit_never_blocks`: from any state the book keeps whose lamports the vault backs, the next deposit of L1's queue is an item
of the book, for whatever address it is: `deposit` where the address is a key's, `credit` where it is a Solana account's, a
mint's or nobody's, `refund` where another address has its place. The siblings and the records are the state's own, so an
operator that has the state has the item. `backed_stays` keeps the hypothesis over any batch.

The amount is below `lim`, `2^62` lamports, and the vault's balance with it: there are fewer lamports than that.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

abbrev All : Asked := fun _ _ => True

theorem chainIn_all : ∀ (l : List Dg) (x : Dg), ChainIn H All x l
  | [], _ => trivial
  | _ :: l, _ => ⟨trivial, chainIn_all l _⟩

/-- **A tree has a path to each leaf**, which carries any other value to the root of the tree with that value there. -/
theorem path_of : ∀ (n : Nat) (f : Nat → Dg) (i : Nat), i < 2 ^ n →
    ∃ sibs : List Dg, sibs.length = n ∧ Path H All sibs i (f i) (treeRoot H n f) ∧ ∀ w, Path H All sibs i w (treeRoot H n (set f i w))
  | 0, f, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨[], rfl, ⟨rfl, rfl⟩, fun w => ⟨rfl, by simp [treeRoot, set]⟩⟩
  | n + 1, f, i, hi => by
    have hj : i / 2 < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
    obtain ⟨sibs, hl, p, q⟩ := path_of n (up H f) (i / 2) hj
    by_cases m : i % 2 = 1
    · refine ⟨f (i - 1) :: sibs, by rw [List.length_cons, hl], ?_, fun w => ?_⟩
      · unfold Path; rw [ite_eq_left m]
        refine ⟨trivial, ?_⟩
        have e : up H f (i / 2) = H (f (i - 1)) (f i) := by
          unfold up; rw [show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega]
        rw [← e]; exact p
      · unfold Path; rw [ite_eq_left m]
        refine ⟨trivial, ?_⟩
        have := q (H (f (i - 1)) w)
        rwa [show set (up H f) (i / 2) (H (f (i - 1)) w) = up H (set f i w) by rw [up_set, ite_eq_left m]] at this
    · refine ⟨f (i + 1) :: sibs, by rw [List.length_cons, hl], ?_, fun w => ?_⟩
      · unfold Path; rw [ite_eq_right m]
        refine ⟨trivial, ?_⟩
        have e : up H f (i / 2) = H (f i) (f (i + 1)) := by unfold up; rw [show 2 * (i / 2) = i by omega]
        rw [← e]; exact p
      · unfold Path; rw [ite_eq_right m]
        refine ⟨trivial, ?_⟩
        have := q (H w (f (i + 1)))
        rwa [show set (up H f) (i / 2) (H w (f (i + 1))) = up H (set f i w) by rw [up_set, ite_eq_right m]] at this

/-- What is at a place can be put there, and anything else. -/
theorem put_of (f : Nat → Dg) (k : Dg) (w : Dg) : ∃ r', Put H All (slotOf k) (f (slotOf k)) w (treeRoot H depth f) r' := by
  obtain ⟨sibs, hl, p, q⟩ := path_of (H := H) depth f (slotOf k) (Nat.mod_lt _ (Nat.two_pow_pos _))
  exact ⟨_, sibs, hl, p, q w⟩

theorem lamports_nonneg {a : Account} (g : GoodAcc a) : 0 ≤ net a.holds native := by
  cases g with
  | svm l x => simp [Account.holds, net]
  | token l a n x h ha => simp [Account.holds, net, ha]
  | mint l a n x h ha => simp [Account.holds, net, ha]
  | vk v h =>
    show 0 ≤ net v.port native
    have hp := h.port
    generalize v.port = p at hp
    cases hp with
    | none => simp [net]
    | one n => simp [net]
    | two n a m _ ha => simp [net, ha]

theorem lamports_le : ∀ {l : Ledger}, (∀ e ∈ l, GoodAcc e.2) → ∀ e ∈ l, net e.2.holds native ≤ net (SolanaSquared.held l) native
  | x :: l, g, e, m => by
    have rest : 0 ≤ net (SolanaSquared.held l) native := by
      have gl : ∀ e ∈ l, GoodAcc e.2 := fun e m => g e (List.mem_cons_of_mem _ m)
      clear g m
      induction l with
      | nil => exact Int.le_refl _
      | cons y l ih =>
        show 0 ≤ net (y.2.holds ++ SolanaSquared.held l) native
        rw [net_append]
        have := lamports_nonneg (gl y List.mem_cons_self)
        have := ih fun e m => gl e (List.mem_cons_of_mem _ m)
        omega
    show _ ≤ net (x.2.holds ++ SolanaSquared.held l) native
    rw [net_append]
    have hx := lamports_nonneg (g x List.mem_cons_self)
    rcases List.mem_cons.1 m with rfl | m
    · omega
    · have := lamports_le (fun e m => g e (List.mem_cons_of_mem _ m)) e m
      omega

/-- What the ledger holds of lamports is what the vault does. -/
def Backed (s : L2State) : Prop := supply s native = net s.vault native

theorem backed_stays {P : Type} {cfg : Config} {be : Backend P} {acts : List (Action P)} {s s' : L2State} (h : applyAll cfg be s acts = some s')
    (b : Backed s) : Backed s' := by
  have := solanaSquared_zero_inflation native acts h
  unfold Backed at b ⊢; omega

/-- A ledger that nobody paid into yet holds nothing, and so does its vault. -/
theorem backed_opened {s : L2State} (accounts : s.accounts = []) (fees : s.fees = 0) (vault : net s.vault native = 0) : Backed s := by
  unfold Backed supply
  rw [accounts, fees, vault]
  rfl

/-- **The ledger holds the lamports that its vault does, after any actions of anybody** since it was opened. -/
theorem backed_reached {P : Type} {cfg : Config} {be : Backend P} {acts : List (Action P)} {s s' : L2State} (accounts : s.accounts = [])
    (fees : s.fees = 0) (vault : net s.vault native = 0) (h : applyAll cfg be s acts = some s') : Backed s' :=
  backed_stays h (backed_opened accounts fees vault)

/-- **The next deposit is an item**, wherever it goes. -/
theorem deposit_never_blocks {c : Cx} {s : L2State} (h : Rel H Q c s) (idle : c.op = 0#64) (backed : Backed s) (room : c.inbox + 1#64 ≠ 0#64)
    (k back what : Dg) {n : Word} (amount : n.toNat < lim) (held : c.vault.toNat + n.toNat < lim) :
    ∃ (q : Nat) (x : Left) (c' : Cx), (q = 5 ∨ q = 12 ∨ q = 13) ∧ Step H All q c x c' ∧ x.deposits = [⟨k, n, kValue, carried H back what⟩] ∧ c'.op = 0#64 ∧
      c'.inbox = c.inbox + 1#64 := by
  have a₁ := lt_lim h.vault.2
  have a₂ := lt_lim amount
  have a₃ : c.vault.toNat + n.toNat < 4611686018427387904 := held
  have sum : ∀ x : Word, x.toNat ≤ c.vault.toNat → (x + n).toNat < lim := by
    intro x hx
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hx _) held
  have hv := sum c.vault (Nat.le_refl _)
  have all : ∀ e ∈ s.accounts, net e.2.holds native ≤ c.vault.toNat := by
    intro e m
    have l := lamports_le h.good.ledger.accounts e m
    have b := backed
    unfold Backed supply at b
    rw [h.vault.1] at b
    simp only [net, ite_true] at b
    omega
  have hacc := h.acc
  cases f : s.accounts.find? (fun e => slot e.1 == slotOf k) with
  | none =>
    have leaf : accLeaf H s.accounts (slotOf k) = Dg.zero := by unfold accLeaf; rw [f]
    obtain ⟨r', p⟩ := put_of (accLeaf H s.accounts) k (chain H (solRec k emptyData ⟨1#64, 0#64 + n, 0#64, 0#64⟩))
    rw [leaf, ← hacc] at p
    exact ⟨12, _, _, .inr (.inl rfl), .credit c k emptyData ⟨1#64, 0#64, 0#64, 0#64⟩ r' (carried H back what) false n idle room amount (.inl rfl)
      (fun _ => ⟨rfl, rfl⟩) (by rw [BitVec.zero_add]; exact amount) hv (chainIn_all _ _) (chainIn_all _ _) p, rfl, idle, rfl⟩
  | some e =>
    obtain ⟨j, a⟩ := e
    have m := List.mem_of_find?_eq_some f
    have leaf : accLeaf H s.accounts (slotOf k) = chain H (enc j a) := by unfold accLeaf; rw [f]
    have g := h.good.ledger.accounts _ m
    have le := all _ m
    simp only at g le
    -- A record of another address: paid back.
    have away : ∀ {x m' fl cm pt : Dg}, enc j a = [nar j, x, m', fl, cm, pt] → nar j ≠ k →
        ∃ (q : Nat) (x : Left) (c' : Cx), (q = 5 ∨ q = 12 ∨ q = 13) ∧ Step H All q c x c' ∧ x.deposits = [⟨k, n, kValue, carried H back what⟩] ∧ c'.op = 0#64 ∧
          c'.inbox = c.inbox + 1#64 := by
      intro x m' fl cm pt e ne
      obtain ⟨r', p⟩ := put_of (accLeaf H s.accounts) k (accLeaf H s.accounts (slotOf k))
      rw [leaf, e, ← hacc] at p
      exact ⟨13, _, _, .inr (.inr rfl), .refund c k (nar j) x m' fl cm pt r' back what n idle room amount ne (chainIn_all _ _) p trivial, rfl, idle, rfl⟩
    -- A Solana account or a mint.
    have sol : ∀ {x m' : Dg}, enc j a = solRec (nar j) x m' → (m'.a = 1#64 ∨ m'.a = 2#64 ∨ m'.a = 3#64) → m'.b.toNat ≤ c.vault.toNat →
        ∃ (q : Nat) (x : Left) (c' : Cx), (q = 5 ∨ q = 12 ∨ q = 13) ∧ Step H All q c x c' ∧ x.deposits = [⟨k, n, kValue, carried H back what⟩] ∧ c'.op = 0#64 ∧
          c'.inbox = c.inbox + 1#64 := by
      intro x m' e kind le
      by_cases ek : nar j = k
      · rw [ek] at e
        obtain ⟨r', p⟩ := put_of (accLeaf H s.accounts) k (chain H (solRec k x ⟨m'.a, m'.b + n, m'.c, m'.d⟩))
        rw [leaf, e, ← hacc] at p
        exact ⟨12, _, _, .inr (.inl rfl), .credit c k x m' r' (carried H back what) true n idle room amount kind (fun t => by cases t) (sum _ le) hv
          (chainIn_all _ _) (chainIn_all _ _) p, rfl, idle, rfl⟩
      · exact away e ek
    cases g with
    | svm l x hl =>
      refine sol (x := nar x) (m' := ⟨1#64, w64 l, 0#64, 0#64⟩) rfl (.inl rfl) ?_
      simp only [Account.holds, net, ite_true] at le
      rw [lim_word hl]; omega
    | token l b q x hl hb =>
      refine sol (x := nar x) (m' := ⟨2#64, w64 l, b, w64 q⟩) rfl (.inr (.inl rfl)) ?_
      simp only [Account.holds, net, ite_true, ite_eq_right hb] at le
      rw [lim_word hl]; omega
    | mint l b q x hl hb =>
      refine sol (x := nar x) (m' := ⟨3#64, w64 l, b, w64 q⟩) rfl (.inr (.inr rfl)) ?_
      simp only [Account.holds, net, ite_true, ite_eq_right hb] at le
      rw [lim_word hl]; omega
    | vk v gv =>
      by_cases ek : nar j = k
      · have paid : ∃ q, PortAdd (portW v.port) n 0#64 0#64 q := by
          simp only [Account.holds] at le
          have bound : (portW v.port).b.toNat ≤ c.vault.toNat := by
            have hp := gv.port
            generalize v.port = p at hp le
            cases hp with
            | none => exact Nat.zero_le _
            | one l hl =>
              simp only [net, ite_true] at le
              simp only [portW, portW_nat, lim_word hl]; omega
            | two l b q hl hb =>
              simp only [net, ite_true, ite_eq_right hb] at le
              simp only [portW, portW_nat, lim_word hl]; omega
          exact ⟨⟨if (portW v.port).a = 2#64 then 2#64 else 1#64, (portW v.port).b + n, (portW v.port).c, (portW v.port).d⟩, small_of_lt amount,
            rfl, sum _ bound, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
        obtain ⟨pt', paid⟩ := paid
        let m' : Dg := ⟨if v.floor.isSome then tagFloor else tagPlain, w64 v.nonce, 0#64, 0#64⟩
        have tag : m'.a = tagPlain ∨ m'.a = tagFloor := by
          show (if v.floor.isSome then tagFloor else tagPlain) = _ ∨ (if v.floor.isSome then tagFloor else tagPlain) = _
          cases v.floor with
          | none => exact .inl rfl
          | some _ => exact .inr rfl
        obtain ⟨r', p⟩ := put_of (accLeaf H s.accounts) k (chain H [k, nar v.vk, m', (v.floor.map nar).getD Dg.zero, nar v.commitment, pt'])
        rw [leaf, ← hacc] at p
        simp only [enc, ek] at p
        exact ⟨5, _, _, .inl rfl, .deposit c k (nar v.vk) m' ((v.floor.map nar).getD Dg.zero) (nar v.commitment) (portW v.port) pt' r' (carried H back what) n idle room tag
          amount paid hv (chainIn_all _ _) (chainIn_all _ _) p, rfl, idle, rfl⟩
      · exact away rfl ek

/-- **Nor is a call or an account**, whoever sent it and whatever it is: where it does not stay it can go back, on a claim that says so. -/
theorem call_never_blocks {c : Cx} (idle : c.op = 0#64) (room : c.inbox + 1#64 ≠ 0#64) (k back s : Dg) {n kind : Word}
    (more : kind = kCall ∨ kind = kAccount) (amount : n.toNat < lim) :
    ∃ x, Step H All 17 c x { c with inbox := c.inbox + 1#64 } ∧ x.deposits = [⟨k, n, kind, carried H back s⟩] ∧
      x.exits = [givenBack back n c.inbox] ∧ x.claims = [chain H (stuckOf (chain H (topBlocks H c)) k s n kind)] :=
  ⟨_, .bounce c k back s n kind more idle room amount trivial (chainIn_all _ _) (chainIn_all _ _) (chainIn_all _ _), rfl, rfl, rfl⟩

/-- **A deposit made to be in the way is paid back**: with an account of another address at the place of `k`, the book takes the
deposit to `k` and pays it back above, to whom it names. That address's account, and every other, is as it was. -/
#tooth tooth_a_griefing_deposit_is_paid_back : ¬ Broken H Q → ∀ {c c' : Cx} {x : Left} {s : L2State}, Rel H Q c s → Step H Q 13 c x c' →
    ∃ k n back what, x.deposits = [⟨k, n, kValue, carried H back what⟩] ∧ x.exits = [givenBack back n c.inbox] ∧ x.claims = [] ∧ c'.acc = c.acc ∧ c'.vault = c.vault ∧ c'.inbox = c.inbox + 1#64 ∧
      get (wide k) s.accounts = none ∧ ∃ e ∈ s.accounts, e.1 ≠ wide k ∧ slot e.1 = slotOf k := by
  intro nb c c' x s h step
  cases step with
  | refund _ k j y m fl cm pt r back what n idle room amount other leaf taken _ =>
    obtain ⟨sibs, hl, p, p'⟩ := taken
    have ht := h.within.ledger.tree
    have hr := h.acc
    rw [← hl] at ht hr
    obtain ⟨⟨e, me, ej, pl⟩, none_⟩ := taken_by nb h.good.ledger h.within.ledger.records leaf rfl (path_opens nb ht p p' hr).2.1.symm
    exact ⟨k, n, back, what, rfl, rfl, rfl, rfl, rfl, rfl, none_ other, e, me, fun q => other (wide_inj (ej.symm.trans q)), pl⟩

#assert_std_axioms path_of put_of lamports_le backed_stays deposit_never_blocks call_never_blocks tooth_a_griefing_deposit_is_paid_back

end PanZk.Zkvm.SolanaSquared.Book

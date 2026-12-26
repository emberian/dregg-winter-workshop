-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Meaning

/-!
# The court over the step book's commitment

`SolanaSquared.solanaSquared_court_never_slashes_honest` ends in two different states with one header. Under `commit` that alone
is no break of the hash: a tree is of places, so ledgers that differ in the order of their lists have one root. Here:

* `same_of_header`: two states the book keeps with one header hold the same at every place, or the blocks hashed for them
  are `Broken`;
* `apply_same`: the kernel does the same on them, so their headers after any action agree;
* `court_step`, `book_court_never_slashes_honest`: a refutation of the kernel's own run, by a state the book keeps, shows two
  different blocks with one digest, or one with the zero digest, among those compressed for the run's states and the opened one.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Type} {cfg : Config} {be : Backend P}

/-- A state the book keeps, the blocks of whose commitment are in `Q`. -/
structure Kept (H : Comp) (Q : Asked) (s : L2State) : Prop where
  good : Good s
  within : StateIn H Q s
  root : RootIn H Q s

/-! ## States that hold the same -/

/-- One account at each key and one entry at each place. -/
structure SameLedger (l m : Ledger) : Prop where
  get : ∀ k, get k l = get k m
  place : ∀ i, l.find? (fun e => slot e.1 == i) = m.find? fun e => slot e.1 == i

structure SameSet (l m : List Digest) : Prop where
  has : ∀ x, l.contains x = m.contains x
  place : ∀ i, l.find? (fun x => slot x == i) = m.find? fun x => slot x == i

/-- The states differ in the order of their lists at most. -/
structure Same (s t : L2State) : Prop where
  accounts : SameLedger s.accounts t.accounts
  registry : SameSet s.registry t.registry
  done : SameSet s.done t.done
  vault : s.vault = t.vault
  fees : s.fees = t.fees
  inbox : s.inbox = t.inbox
  bond : s.bondPool = t.bondPool
  slot : s.slot = t.slot

theorem Same.header {s t : L2State} (h : Same s t) : header (commit H) s = header (commit H) t := by
  have a : accLeaf H s.accounts = accLeaf H t.accounts := funext fun i => by unfold accLeaf; rw [h.accounts.place i]
  have d : setLeaf s.done = setLeaf t.done := funext fun i => by unfold setLeaf; rw [h.done.place i]
  have r : setLeaf s.registry = setLeaf t.registry := funext fun i => by unfold setLeaf; rw [h.registry.place i]
  simp only [SolanaSquared.header, commit, a, d, r, h.vault, h.fees, h.inbox, h.bond, h.slot]

theorem find_put (k : Key) (v : Account) (i : Nat) : ∀ l : Ledger, (put k v l).find? (fun e => slot e.1 == i) =
    match l.find? (fun e => slot e.1 == i) with
    | some e => if e.1 = k then some (k, v) else some e
    | none => if slot k = i ∧ get k l = none then some (k, v) else none
  | [] => by
    by_cases q : slot k = i <;> simp [put, get, List.find?_cons, q]
  | (j, a) :: l => by
    unfold put
    by_cases e : j = k
    · subst e
      rw [ite_eq_left rfl]
      by_cases q : slot j = i
      · simp [List.find?_cons, q]
      · have q' : (slot j == i) = false := by simp [q]
        simp only [List.find?_cons, q']
        cases f : l.find? (fun e => slot e.1 == i) with
        | none => simp [q]
        | some e =>
          have := List.find?_some f
          have ne : ¬ e.1 = j := fun h => q (by rw [← h]; simpa using this)
          simp [ne]
    · rw [ite_eq_right e]
      by_cases q : slot j = i
      · simp [List.find?_cons, q, e]
      · have q' : (slot j == i) = false := by simp [q]
        simp only [List.find?_cons, q', find_put k v i l, get, ite_eq_right e]

theorem SameLedger.put {l m : Ledger} (h : SameLedger l m) (k : Key) (v : Account) : SameLedger (put k v l) (put k v m) :=
  ⟨fun j => by rw [get_put, get_put, h.get], fun i => by rw [find_put, find_put, h.place i, h.get k]⟩

theorem SameSet.cons {l m : List Digest} (h : SameSet l m) (x : Digest) : SameSet (x :: l) (x :: m) :=
  ⟨fun y => by rw [List.contains_cons, List.contains_cons, h.has], fun i => by rw [List.find?_cons, List.find?_cons, h.place i]⟩

/-! ## The kernel does the same on them -/

/-- Both refuse, or both leave ledgers that hold the same, having added the same. -/
def SameWrote : Option (Ledger × Balances) → Option (Ledger × Balances) → Prop
  | some (l, x), some (m, y) => SameLedger l m ∧ x = y
  | none, none => True
  | _, _ => False

theorem write_same {l m : Ledger} (h : SameLedger l m) (k : Key) (v : Account) : SameWrote (write cfg l k v) (write cfg m k v) := by
  unfold write
  rw [h.get k]
  split
  · exact ⟨h.put k v, rfl⟩
  · trivial

theorem writeAll_same : ∀ (ws : List (Key × Account)) {l m : Ledger}, SameLedger l m → SameWrote (writeAll cfg l ws) (writeAll cfg m ws)
  | [], _, _, h => ⟨h, rfl⟩
  | (k, v) :: ws, l, m, h => by
    have w := write_same (cfg := cfg) h k v
    simp only [writeAll]
    cases e : write cfg l k v <;> cases e' : write cfg m k v <;> rw [e, e'] at w
    · trivial
    · exact w.elim
    · exact w.elim
    · rename_i x y
      obtain ⟨x, x'⟩ := x
      obtain ⟨y, y'⟩ := y
      obtain ⟨hw, hx⟩ := w
      simp only at hw hx ⊢
      subst hx
      have r := writeAll_same ws hw
      cases f : writeAll cfg x ws <;> cases f' : writeAll cfg y ws <;> rw [f, f'] at r
      · trivial
      · exact r.elim
      · exact r.elim
      · exact ⟨r.1, congrArg (x' ++ ·) r.2⟩

theorem has_of_mem {k : Key} {a : Account} : ∀ {l : Ledger}, (k, a) ∈ l → (get k l).isSome = true
  | (j, b) :: l, m => by
    unfold get
    split
    · rfl
    · rename_i ne
      rcases List.mem_cons.1 m with e | m
      · exact absurd (congrArg Prod.fst e).symm ne
      · exact has_of_mem m

/-- One deposit does the same on them. -/
theorem credited_same {l m : Ledger} (h : SameLedger l m) (d : Deposit) : credited cfg l d = credited cfg m d := by
  have sub : ∀ {l m : Ledger}, SameLedger l m → free cfg d.to m = true → free cfg d.to l = true := by
    intro l m h f
    refine List.all_eq_true.2 fun ⟨k, a⟩ he => ?_
    have s := has_of_mem he
    rw [h.get] at s
    obtain ⟨b, gb⟩ := Option.isSome_iff_exists.1 s
    exact List.all_eq_true.1 f (k, b) (mem_of_get_at gb)
  have f : free cfg d.to l = free cfg d.to m :=
    Bool.eq_iff_iff.2 ⟨sub ⟨fun k => (h.get k).symm, fun i => (h.place i).symm⟩, sub h⟩
  unfold credited arrived
  rw [h.get, f]

def SameO : Option Ledger → Option Ledger → Prop
  | some l, some m => SameLedger l m
  | none, none => True
  | _, _ => False

theorem legAll_same {tx : Digest} {n : Nat} : ∀ (gs : List (Leg P)) {l m : Ledger}, SameLedger l m →
    SameO (legAllCfg cfg be tx n l gs) (legAllCfg cfg be tx n m gs)
  | [], _, _, h => h
  | g :: gs, l, m, h => by
    simp only [legAllCfg]
    have w : SameO (legCfg cfg be tx n l g) (legCfg cfg be tx n m g) := by
      unfold legCfg
      rw [h.get g.key]
      split
      · split
        · exact h.put _ _
        · trivial
      · trivial
    cases e : legCfg cfg be tx n l g <;> cases e' : legCfg cfg be tx n m g <;> rw [e, e'] at w
    · trivial
    · exact w.elim
    · exact w.elim
    · exact legAll_same gs w

def SameS : Option L2State → Option L2State → Prop
  | some s, some t => Same s t
  | none, none => True
  | _, _ => False

/-- **The kernel does the same on states that hold the same.** -/
theorem apply_same {s t : L2State} (h : Same s t) (a : Action P) : SameS (apply cfg be s a) (apply cfg be t a) := by
  cases a with
  | exec e =>
    show SameS (exec cfg be s e) (exec cfg be t e)
    have st : statementOf s e = statementOf t e := by
      simp only [statementOf, h.slot]
      congr 1
      exact List.map_congr_left fun w _ => by rw [h.accounts.get]
    have tn : inTurn cfg s e.tx e.evidence = inTurn cfg t e.tx e.evidence := by unfold inTurn; rw [h.inbox]
    unfold exec clear
    rw [st, tn, h.done.has, h.vault, h.slot]
    split
    · split
      · trivial
      split
      · trivial
      have w := writeAll_same (cfg := cfg) e.writes h.accounts
      cases f : writeAll cfg s.accounts e.writes <;> cases f' : writeAll cfg t.accounts e.writes <;> rw [f, f'] at w
      · trivial
      · exact w.elim
      · exact w.elim
      · rename_i x y
        obtain ⟨hw, hx⟩ := w
        obtain ⟨x, x'⟩ := x
        obtain ⟨y, y'⟩ := y
        simp only at hx hw ⊢
        subst hx
        have r := legAll_same (cfg := cfg) (be := be) (tx := e.tx) (n := t.slot) e.legs hw
        cases f : legAllCfg cfg be e.tx t.slot x e.legs <;> cases f' : legAllCfg cfg be e.tx t.slot y e.legs <;> rw [f, f'] at r
        · trivial
        · exact r.elim
        · exact r.elim
        · simp only
          split
          · exact ⟨r, h.registry, h.done.cons _, rfl, by simp only [h.fees], h.inbox, h.bond, rfl⟩
          · trivial
    · trivial
  | register vk => exact ⟨h.accounts, h.registry.cons vk, h.done, h.vault, h.fees, h.inbox, h.bond, h.slot⟩
  | create vk floor c n p =>
    simp only [apply, h.accounts.get, h.registry.has]
    split
    · trivial
    · split
      · exact ⟨h.accounts.put _ _, h.registry, h.done, h.vault, h.fees, h.inbox, h.bond, h.slot⟩
      · trivial
  | upgrade k vk skip auth p =>
    simp only [apply, h.accounts.get]
    split
    · unfold rekey
      rw [h.done.has, h.registry.has]
      split
      · exact ⟨h.accounts.put _ _, h.registry, h.done.cons _, h.vault, h.fees, h.inbox, h.bond, h.slot⟩
      · trivial
    · trivial
  | deposit =>
    simp only [apply, h.inbox, credited_same h.accounts]
    split
    · trivial
    split
    · trivial
    · exact ⟨h.accounts.put _ _, h.registry, h.done, by simp only [h.vault], h.fees, by simp only, h.bond, h.slot⟩
  | refund d =>
    simp only [apply, h.inbox, credited_same h.accounts]
    split
    · exact ⟨h.accounts, h.registry, h.done, h.vault, h.fees, by simp only, h.bond, h.slot⟩
    · trivial
  | tick => exact ⟨h.accounts, h.registry, h.done, h.vault, h.fees, h.inbox, h.bond, by simp only [h.slot]⟩

/-! ## One header is of states that hold the same -/

/-- One root is of one tree. -/
theorem tree_inj (nb : ¬ Broken H Q) : ∀ {n : Nat} {f g : Nat → Dg}, TreeIn H Q n f → TreeIn H Q n g → treeRoot H n f = treeRoot H n g →
    ∀ i, i < 2 ^ n → f i = g i
  | 0, _, _, _, _, e, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact e
  | n + 1, f, g, ⟨hf, tf⟩, ⟨hg, tg⟩, e, i, hi => by
    have hj : i / 2 < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
    obtain ⟨a, b⟩ := block_inj nb (hf _ hj) (hg _ hj) (tree_inj nb tf tg e _ hj)
    rcases Nat.mod_two_eq_zero_or_one i with m | m
    · rwa [show 2 * (i / 2) = i by omega] at a
    · rwa [show 2 * (i / 2) + 1 = i by omega] at b

theorem slot_lt (k : Digest) : slot k < 2 ^ depth := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Nothing is at a place past the tree's. -/
theorem no_place {α : Type} {f : α → Digest} {l : List α} {i : Nat} (h : ¬ i < 2 ^ depth) : l.find? (fun e => slot (f e) == i) = none :=
  List.find?_eq_none.2 fun e _ q => h (by rw [← eq_of_beq q]; exact slot_lt _)

theorem GoodLedger.get_eq {l : Ledger} (h : l.Pairwise fun a b => slot a.1 ≠ slot b.1) (k : Key) :
    get k l = (l.find? fun e => slot e.1 == slot k).bind fun e => if e.1 = k then some e.2 else none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨j, a⟩ := e
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
    simp only [get, List.find?_cons]
    by_cases q : j = k
    · subst q; simp
    · rw [ite_eq_right q]
      by_cases s : slot j = slot k
      · have none_ : l.find? (fun e => slot e.1 == slot k) = none :=
          List.find?_eq_none.2 fun e m q => h₁ e m (s.trans (eq_of_beq q).symm)
        rw [ih h₂, none_]; simp [s, q]
      · rw [ih h₂, show (slot j == slot k) = false by simp [s]]

theorem GoodSet.contains_eq {l : List Digest} (h : l.Pairwise fun a b => slot a ≠ slot b) (x : Digest) :
    l.contains x = (l.find? (fun y => slot y == slot x) == some x) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
    rw [List.contains_cons, List.find?_cons]
    by_cases s : slot y = slot x
    · have none_ : l.contains x = false := by
        rw [ih h₂, List.find?_eq_none.2 fun e m q => h₁ e m (s.trans (eq_of_beq q).symm)]; rfl
      rw [none_, Bool.or_false, show (slot y == slot x) = true from beq_iff_eq.2 s, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Option.some.injEq]
      exact eq_comm
    · have ne : (x == y) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => s (by rw [e])
      rw [ih h₂, ne, Bool.false_or, show (slot y == slot x) = false by simp [s]]

theorem same_ledger (nb : ¬ Broken H Q) {l m : Ledger} (gl : GoodLedger l) (gm : GoodLedger m) (il : LedgerIn H Q l) (im : LedgerIn H Q m)
    (e : treeRoot H depth (accLeaf H l) = treeRoot H depth (accLeaf H m)) : SameLedger l m := by
  have place : ∀ i, l.find? (fun e => slot e.1 == i) = m.find? fun e => slot e.1 == i := by
    intro i
    by_cases hi : i < 2 ^ depth
    · have q := tree_inj nb il.tree im.tree e i hi
      unfold accLeaf at q
      cases f : l.find? (fun e => slot e.1 == i) <;> cases f' : m.find? (fun e => slot e.1 == i) <;> rw [f, f'] at q
      · exact absurd q.symm (chain_ne_zero nb (im.records _ (List.mem_of_find?_eq_some f')) (enc_ne _ _))
      · exact absurd q (chain_ne_zero nb (il.records _ (List.mem_of_find?_eq_some f)) (enc_ne _ _))
      · rename_i x y
        have mx := List.mem_of_find?_eq_some f
        have my := List.mem_of_find?_eq_some f'
        have qx := il.records _ mx
        have qy := im.records _ my
        simp only at q
        rw [gl.keys _ mx] at q qx
        rw [gm.keys _ my] at q qy
        obtain ⟨hk, ha⟩ := leaf_inj nb (gl.accounts _ mx) (gm.accounts _ my) qx qy q
        exact congrArg some (Prod.ext (nar_inj (gl.keys _ mx) (gm.keys _ my) hk) ha)
    · rw [no_place (f := Prod.fst) hi, no_place (f := Prod.fst) hi]
  exact ⟨fun k => by rw [GoodLedger.get_eq gl.slots, GoodLedger.get_eq gm.slots, place], place⟩

theorem same_set (nb : ¬ Broken H Q) {l m : List Digest} (gl : GoodSet l) (gm : GoodSet m) (il : TreeIn H Q depth (setLeaf l))
    (im : TreeIn H Q depth (setLeaf m)) (e : treeRoot H depth (setLeaf l) = treeRoot H depth (setLeaf m)) : SameSet l m := by
  have place : ∀ i, l.find? (fun x => slot x == i) = m.find? fun x => slot x == i := by
    intro i
    by_cases hi : i < 2 ^ depth
    · have q := tree_inj nb il im e i hi
      unfold setLeaf at q
      cases f : l.find? (fun x => slot x == i) <;> cases f' : m.find? (fun x => slot x == i) <;> rw [f, f'] at q
      · exact absurd q.symm (gm.all _ (List.mem_of_find?_eq_some f')).2
      · exact absurd q (gl.all _ (List.mem_of_find?_eq_some f)).2
      · exact congrArg some (nar_inj (gl.all _ (List.mem_of_find?_eq_some f)).1 (gm.all _ (List.mem_of_find?_eq_some f')).1 q)
    · exact (no_place (f := id) hi).trans (no_place (f := id) hi).symm
  exact ⟨fun x => by rw [GoodSet.contains_eq gl.slots, GoodSet.contains_eq gm.slots, place], place⟩

/-- **One header is of states that hold the same**, or a block among those of the two commitments is broken. -/
theorem same_of_header (nb : ¬ Broken H Q) {s t : L2State} (hs : Kept H Q s) (ht : Kept H Q t)
    (e : header (commit H) s = header (commit H) t) : Same s t := by
  simp only [header, commit, Header.mk.injEq] at e
  obtain ⟨ea, er, ev, eb, el⟩ := e
  have c := chain_eq nb hs.root.1 ht.root.1 (wide_inj ea)
  simp only [List.cons.injEq, Dg.mk.injEq, and_true] at c
  obtain ⟨ta, td, tf, ti⟩ := c
  have lt : ∀ {n : Nat}, n < lim → n < 2 ^ 64 := fun h => by rw [lim_eq] at h; omega
  exact ⟨same_ledger nb hs.good.ledger ht.good.ledger hs.within.ledger ht.within.ledger ta,
    same_set nb hs.good.registry ht.good.registry hs.within.registry ht.within.registry (wide_inj er),
    same_set nb hs.good.done ht.good.done hs.within.done ht.within.done td, ev,
    w64_inj (lt hs.good.fees) (lt ht.good.fees) tf, w64_inj hs.good.inbox ht.good.inbox ti, eb, el⟩

/-! ## The court -/

/-- **One step of the court is a function of the header**: whichever state the book keeps is opened under it, the header the
kernel leaves is the same, or the kernel refuses the action on both. -/
theorem court_step (nb : ¬ Broken H Q) {s t : L2State} (hs : Kept H Q s) (ht : Kept H Q t) (e : header (commit H) s = header (commit H) t)
    (a : Action P) : (apply cfg be s a).map (header (commit H)) = (apply cfg be t a).map (header (commit H)) := by
  have r := apply_same (cfg := cfg) (be := be) (same_of_header nb hs ht e) a
  cases f : apply cfg be s a <;> cases f' : apply cfg be t a <;> simp only [f, f', SameS] at r ⊢
  exact congrArg some r.header

/-- **An honest claim over the book's commitment is never refuted**, by any step and any opened state the book keeps; or
among the blocks `Q` compressed for the run's states and the opened one two different ones have one digest, or one has the
zero digest. -/
theorem book_court_never_slashes_honest {steps : List (Action P × Header)} {s : L2State} (run : Runs (commit H) cfg be s steps)
    (kept : ∀ m ∈ states cfg be s steps, Kept H Q m) (i : Nat) {t : L2State} (ht : Kept H Q t) :
    Broken H Q ∨ refutes (commit H) cfg be (header (commit H) s) steps i t = false := by
  by_cases nb : Broken H Q
  · exact .inl nb
  refine .inr (Bool.eq_false_iff.2 fun h => ?_)
  obtain ⟨m, hm, a, h', _, e, good, bad⟩ := refuted_at steps s run i t h
  exact bad ((court_step nb ht (kept m hm) e a).trans good)

/-- Two orders of one ledger: different states, one header, and nothing broken. The court gives both the same verdict. -/
theorem reordered_same_header (H : Comp) (s : L2State) {a b : Key × Account} (ne : slot a.1 ≠ slot b.1) :
    header (commit H) { s with accounts := [a, b] } = header (commit H) { s with accounts := [b, a] } := by
  have : accLeaf H [a, b] = accLeaf H [b, a] := by
    funext i
    unfold accLeaf
    by_cases ha : slot a.1 = i
    · have hb : ¬ slot b.1 = i := fun h => ne (ha.trans h.symm)
      simp [List.find?_cons, ha, hb]
    · by_cases hb : slot b.1 = i <;> simp [List.find?_cons, ha, hb]
  simp only [header, commit, this]

#assert_std_axioms apply_same same_of_header court_step book_court_never_slashes_honest reordered_same_header

end PanZk.Zkvm.SolanaSquared.Book

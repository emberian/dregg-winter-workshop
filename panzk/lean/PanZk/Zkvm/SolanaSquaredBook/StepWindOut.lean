-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.WindOut
import PanZk.Zkvm.SolanaSquaredBook.StepRightsBook
import Dsig.Tactics.KernelDecide
import Dsig.Tactics.StdAxioms

/-!
# Redemption of signed Step balances at a frozen root

A bearer right is a signed word in a cell of its own: positive at a holder, negative at the venue that issued it. A
redemption out of a frozen vault opens four records under the settled root: the holder's account, which says who may
ask, the holder's cell, the venue's debt cell, and the venue's account, whose lamports pay. The vault keeps how many
units left each cell.

* `open_sound`, `redeem_sound`: whatever paths are shown, what is read of a cell is its balance in the settled ledger. So
  no more units are redeemed than the holder has, nor than the venue owes.
* `unilateral`: a covered claim passes every check, whoever else is still to come. Both counters advance by its units, and
  the lamports that leave the vault are those the recipient gets.
* `never_stranded`: after any history of redemptions and of the vault's other exits, every claim that is still
  outstanding passes the checks.
* `all_paid`: the claims are all paid, in whatever order they come.
* `spent_cell`, `no_second_redemption`: a cell whose units all left pays nothing more, under any quote, price or recipient.
  `no_replay`: nor does a note.
* `at_freeze`: that the claims are covered follows from the conservation of rights in the step book
  (`StepRightsBook.Checked`) and from a venue that has what its whole debt is worth.
* `Example`: a ledger where a venue owes ten units, four to an account and six to a pool, and all of the premises hold.

The prices are the `auth` of a claim: a predicate of the two records that the program evaluates on the venue's own committed
state. It gives none where the venue has not the lamports for its whole debt, which is `at_freeze`'s `room`. The venue's account and
the pools are under keys that no proof of a leg is taken for (`Redeem.unmoved`).
-/

namespace PanZk.Zkvm.SolanaSquared.Book.StepWindOut

open StepRightsBook

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {s : L2State} {v : Vault}

/-! ## A cell under the root -/

/-- The signed word that a record of the cell `c` has. -/
def rightsIn (H : Comp) (c : Cell) : List Dg → Int
  | [k, x, m, f, cm, _] =>
    if k = nar (c.key H) ∧ x = c.vk ∧ m.a = tagPlain ∧ f = Dg.zero ∧
        cm.b = c.owner.b ∧ cm.c = c.owner.c ∧ cm.d = c.owner.d then cm.a.toInt else 0
  | _ => 0

/-- A path shows the key `vk` in the registry under `root`. -/
def Registered (H : Comp) (Q : Asked) (root vk : Dg) : Prop :=
  ∃ a r b, ChainIn H Q Dg.zero [a, r, b] ∧ root = chain H [a, r, b] ∧
    ChainIn H Q Dg.zero (regL (wide vk)) ∧
    FoundIn H Q (regNum (wide vk)) (chain H (regL (wide vk))) r

private theorem leaf {l : List Digest} (g : l.Pairwise fun x y => regNum x ≠ regNum y)
    {x : Digest} (m : x ∈ l) : setLeaf H l (regNum x) = chain H (regL x) := by
  unfold setLeaf
  split
  · rename_i y h
    rw [one_by_key g (List.mem_of_find?_eq_some h) m (by simpa using List.find?_some h)]
  · rename_i h
    exact absurd (List.find?_eq_none.1 h x m) (by simp)

private theorem named_key {k : Dg} (h : Elem (wide k)) : k ≠ Dg.zero := by
  have nz : ∀ {x}, Elem x → nar x ≠ Dg.zero := by
    intro x hx
    cases hx with
    | key a n => rwa [nar_wide]
    | mint m n => rwa [nar_mintReg]
    | bridge m n => rwa [nar_bridgeReg]
  simpa only [nar_wide] using nz h

private theorem get_of_mem {e : Key × Account} : ∀ {l : Ledger},
    l.Pairwise (fun a b => slot a.1 ≠ slot b.1) → e ∈ l → SolanaSquared.get e.1 l = some e.2
  | (j, a) :: l, p, m => by
    obtain ⟨ne, rest⟩ := List.pairwise_cons.mp p
    rcases List.mem_cons.mp m with rfl | h
    · simp [SolanaSquared.get]
    · have : j ≠ e.1 := fun q => ne e h (congrArg slot q)
      simp only [SolanaSquared.get, this, ite_false]
      exact get_of_mem rest h

/-- Whoever has the ledger has both paths of a cell that is not empty, and every opening of the cell has its balance. -/
theorem open_cell (nb : ¬ Broken H Q) (u : Under H Q v s) (c : Cell)
    (nz : c.read H s ≠ 0) :
    Registered H Q v.root c.vk ∧
    (∃ R, Opens H Q v.root (slot (c.key H)) R ∧ rightsIn H c R = c.read H s) ∧
    ∀ R, Opens H Q v.root (slot (c.key H)) R → rightsIn H c R = c.read H s := by
  unfold Cell.read at nz ⊢
  cases found : SolanaSquared.get (c.key H) s.accounts with
  | none => simp [found] at nz
  | some a =>
    cases a with
    | svm | mint => simp [found] at nz
    | vk w =>
      simp only [found] at nz
      split at nz
      next ok =>
        obtain ⟨key, floor, mem, hb, hc, hd⟩ := ok
        have reg : wide c.vk ∈ s.registry := key ▸ mem
        have l := leaf (H := H) u.good.registry.slots reg
        have q := u.within.registry.records _ reg
        have hp := whole_found nb u.within.registry.tree (i := regNum (wide c.vk))
          (by rw [l]; exact (entry_val q).ne_zero nb)
        rw [l] at hp
        have opening := account_opens nb u (mem_of_get_at found)
        have dec : rightsIn H c (enc (c.key H) (.vk w)) = (nar w.commitment).a.toInt := by
          simp [rightsIn, enc, key, floor, nar_wide, hb, hc, hd]
        simp only [key, floor, reg, hb, hc, hd, and_self, ite_true]
        refine ⟨⟨_, _, _, u.asked.2, ?_, q, hp⟩, ⟨_, opening, dec⟩, ?_⟩
        · simp only [u.root, rootOf, headerRoot, header, commit, nar_wide]
        · intro R o
          rw [opened_unique nb o opening]
          exact dec
      next => contradiction

theorem registry_of_read {c : Cell} (nz : c.read H s ≠ 0) : wide c.vk ∈ s.registry := by
  unfold Cell.read at nz
  split at nz
  · dsimp only at nz
    split at nz
    next ok => exact ok.1 ▸ ok.2.2.1
    next => exact absurd rfl nz
  · exact absurd rfl nz

/-- A path in the registry is of a key that somebody registered. -/
theorem registered_mem (nb : ¬ Broken H Q) (u : Under H Q v s) {k : Dg} (ne : k ≠ Dg.zero)
    (r : Registered H Q v.root k) : wide k ∈ s.registry := by
  obtain ⟨a, t, b, asked, e, q, p⟩ := r
  have e' : chain H [a, t, b] = chain H [nar (header (commit H) s).accountTreeRoot, mapRoot H (setLeaf H s.registry),
      ⟨vaultW s.vault, w64 s.slot, w64 s.bondPool, 0#64⟩] := by
    rw [← e, u.root]; simp only [rootOf, headerRoot, header, commit, nar_wide]
  have top := (List.cons.inj (List.cons.inj (chain_eq nb asked u.asked.2 e')).2).1
  exact mem_of_setLeaf nb u.good.registry.all u.within.registry.records (.key k ne) q
    (found_opens nb (entry_val q) p u.within.registry.tree top)

/-- **What is read of a cell is its balance**, whatever record and paths are shown: nothing where the settled ledger has no such cell. -/
theorem open_sound (nb : ¬ Broken H Q) (u : Under H Q v s) {c : Cell} (ne : c.vk ≠ Dg.zero)
    (reg : Registered H Q v.root c.vk) {R : List Dg} (o : Opens H Q v.root (slot (c.key H)) R) :
    rightsIn H c R = c.read H s := by
  by_cases z : c.read H s = 0
  · obtain ⟨⟨k, a⟩, m, _, rfl⟩ := opens_account nb u o
    have g := get_of_mem u.good.ledger.slots m
    have n := u.good.ledger.keys _ m
    cases a with
    | svm l t x =>
      rw [z]
      cases t with
      | none => simp [rightsIn, enc, tagPlain]
      | some t => obtain ⟨_, _⟩ := t; simp [rightsIn, enc, tagPlain]
    | mint => rw [z]; simp [rightsIn, enc, tagPlain]
    | vk w =>
      by_cases ok : nar k = nar (c.key H) ∧ nar w.vk = c.vk ∧ (if w.floor.isSome then tagFloor else tagPlain) = tagPlain ∧
          (w.floor.map nar).getD Dg.zero = Dg.zero ∧ (nar w.commitment).b = c.owner.b ∧ (nar w.commitment).c = c.owner.c ∧
          (nar w.commitment).d = c.owner.d
      · have r : rightsIn H c (enc k (.vk w)) = (nar w.commitment).a.toInt := by
          simp only [rightsIn, enc]; exact ite_eq_left ok
        obtain ⟨hk, hx, tag, _, hb, hc, hd⟩ := ok
        have key : k = c.key H := by
          have wk : c.key H = wide (nar (c.key H)) := by unfold Cell.key; rw [nar_wide]
          rw [wk, ← hk]; exact n
        have gv : GoodVk w := by cases u.good.ledger.accounts _ m with | vk _ g => exact g
        have vk : w.vk = wide c.vk := gv.vk.trans (congrArg wide hx)
        have floor : w.floor = none := by
          cases hf : w.floor with
          | none => rfl
          | some f => rw [hf] at tag; exact absurd (show tagFloor = tagPlain from tag) (by decide)
        rw [r]
        unfold Cell.read
        rw [← key, g]
        simp only [vk, floor, registered_mem nb u ne reg, hb, hc, hd, and_self, ite_true]
      · rw [z]; simp only [rightsIn, enc]; exact ite_eq_right ok
  · exact (open_cell nb u c z).2.2 R o

/-! ## The vault's books

What ties the lamports of a frozen vault to the accounts of its ledger, whichever instruction paid last. -/

/-- Every lamport came by a deposit and has not gone, and what left the ledger's accounts left each within what it had. -/
structure Books (s : L2State) (v : Vault) : Prop where
  sum : v.lamports + gone v.exits 0 v.claimed + gone v.untaken v.inbox v.reclaimed + v.left = amt v.deposits
  left : v.left = outOf s.accounts v.escaped
  low : ∀ e ∈ s.accounts, out v.escaped (slot e.1) ≤ lam e.2

theorem Books.reached {M : Type} {N : Native M} {vault : Dg} (nb : ¬ Broken H Q)
    (r : Reached H Q N vault v) (u : Under H Q v s) : Books s v :=
  let ⟨l, b⟩ := left_is nb r u
  ⟨(reached_kept r).sum, l, b⟩

/-- What an account still has, the vault still has, out of what batches took in and did not pay. -/
theorem Books.enough (b : Books s v) (u : Under H Q v s) {e : Key × Account} (m : e ∈ s.accounts) {n : Nat}
    (has : n + out v.escaped (slot e.1) ≤ lam e.2) : n ≤ v.lamports ∧ v.left + n ≤ v.taken - amt v.exits := by
  have c := outOf_stays u.good.ledger.accounts b.low
  have st := stays_ge (m := v.escaped) m
  have a := gone_still v.untaken v.inbox v.reclaimed
  have g := gone_still v.exits 0 v.claimed
  have d := amt_take_drop v.deposits v.inbox
  have bk := u.backed
  have f := u.vault
  have sum := b.sum
  have left := b.left
  unfold Backed supply at bk
  simp only [ite_true] at bk
  simp only [Vault.untaken, Vault.taken] at *
  constructor <;> omega

/-- A payment out of one account, within what it still has. -/
theorem Books.charge (b : Books s v) (good : Good s) {e : Key × Account} (m : e ∈ s.accounts) {n : Nat} {w : Vault}
    (fits : out v.escaped (slot e.1) + n ≤ lam e.2)
    (same : w.deposits = v.deposits ∧ w.inbox = v.inbox ∧ w.exits = v.exits ∧ w.claimed = v.claimed ∧ w.reclaimed = v.reclaimed)
    (went : w.escaped = (slot e.1, n) :: v.escaped) (paid : w.lamports + n = v.lamports) : Books s w := by
  obtain ⟨d, i, x, c, r⟩ := same
  have sum := b.sum
  have left := b.left
  have o := outOf_cons (n := n) (m := v.escaped) good.ledger.slots m
  refine ⟨?_, ?_, ?_⟩
  · simp only [Vault.untaken, Vault.left, d, i, x, c, r, went, List.map_cons, List.sum_cons] at sum ⊢; omega
  · simp only [Vault.left, went, List.map_cons, List.sum_cons] at left ⊢; omega
  · rw [went]; exact out_within good.ledger.slots m fits b.low

/-- Every other instruction of a frozen vault keeps them. -/
theorem Books.others {M : Type} {N : Native M} {vault : Dg} {now : Nat} {ps : List (Dg × Nat)} {w : Vault}
    (nb : ¬ Broken H Q) (b : Books s v) (u : Under H Q v s) (f : v.frozen = true) (m : Moves H Q N vault now v ps w) :
    Books s w := by
  have one {i n : Nat} {R : List Dg} {w : Vault} (o : Opens H Q v.root i R) (fits : out v.escaped i + n ≤ lamportsOf R)
      (rich : n ≤ v.lamports)
      (same : w.deposits = v.deposits ∧ w.inbox = v.inbox ∧ w.exits = v.exits ∧ w.claimed = v.claimed ∧ w.reclaimed = v.reclaimed)
      (went : w.escaped = (i, n) :: v.escaped) (paid : w.lamports = v.lamports - n) : Books s w := by
    obtain ⟨e, he, rfl, rfl⟩ := opens_account nb u o
    rw [lamportsOf_enc (u.good.ledger.accounts e he)] at fits
    exact b.charge u.good he fits same went (by omega)
  have sum := b.sum
  cases m with
  | deposit _ _ live => rw [f] at live; cases live
  | settle _ _ _ live => rw [f] at live; cases live
  | windOut live => rw [f] at live; cases live
  | claim i to n is fresh rich =>
    have g := gone_cons (m := v.claimed) fresh v.exits 0 (Nat.zero_le _) (by simpa using is)
    refine ⟨?_, b.left, b.low⟩
    simp only [Vault.untaken, Vault.left] at sum ⊢; omega
  | reclaim i to n _ untaken is fresh rich =>
    have g := gone_cons (m := v.reclaimed) fresh v.untaken v.inbox untaken (by
      rw [Vault.untaken, List.getElem?_drop, show v.inbox + (i - v.inbox) = i by omega]; exact is)
    refine ⟨?_, b.left, b.low⟩
    simp only [Vault.untaken, Vault.left] at sum g ⊢; omega
  | escape _ _ _ _ _ _ opens _ _ fits _ rich => exact one opens fits rich ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  | leave _ _ _ _ _ _ _ _ _ _ _ _ _ _ opens _ _ _ _ _ _ _ fits _ rich =>
    exact one opens fits rich ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  | note _ _ _ _ _ _ _ _ _ _ _ opens _ _ _ _ _ fits _ rich => exact one opens fits rich ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  | below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inst _ _ _ _ _ fits _ rich =>
    exact one inst fits rich ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  | home k n ds _ lies _ _ fits _ rich =>
    rcases lies.accounts nb u with ⟨e, he, rfl⟩ | ⟨e, he, i, hi, x, y, ne, rfl, rfl⟩
    · exact b.charge u.good he (fits _ List.mem_cons_self) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp only; omega)
    · have h₁ := fits _ List.mem_cons_self
      have h₂ := fits _ (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only at h₁ h₂
      have mid : Books s { v with escaped := (slot i.1, y) :: v.escaped, lamports := v.lamports - y } :=
        b.charge u.good hi h₂ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp only; omega)
      exact mid.charge u.good he (by simp only [out, ne.symm, ite_false]; omega) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (by simp only; omega)

/-! ## Claims -/

/-- Units of a cell for lamports of the venue: a whole account balance, or one spend out of a pool with its nullifiers. -/
structure Claim where
  holder : Cell
  units : Nat
  pay : Nat
  to : Dg
  marks : List (Nat × Dg)

/-- The venue's cell of the same right. -/
def Claim.debt (c : Claim) (home : Dg) : Cell := ⟨home, c.holder.vk⟩

/-- A frozen vault with what it keeps of rights: the units that left each cell, the nullifiers of notes, and what everybody was paid. -/
structure Frozen where
  vault : Vault
  burnt : Cell → Nat
  marks : List (Nat × Dg)
  received : Dg → Nat

def charge (b : Cell → Nat) (k : Cell) (q : Nat) (i : Cell) : Nat :=
  b i + if i = k then q else 0

/-- After the claim `c` on the venue `h`. -/
def pay (x : Frozen) (h : Dg) (c : Claim) : Frozen :=
  ⟨{ x.vault with lamports := x.vault.lamports - c.pay, escaped := (slotOf h, c.pay) :: x.vault.escaped },
    charge (charge x.burnt c.holder c.units) (c.debt h) c.units, c.marks ++ x.marks,
    fun a => x.received a + if a = c.to then c.pay else 0⟩

def total (cs : List Claim) := (cs.map Claim.pay).sum

/-- What the claims ask of the cell `i` as holder; and as holder or issuer. -/
def heldUnits (cs : List Claim) (i : Cell) : Nat := (cs.map fun c => if i = c.holder then c.units else 0).sum
def unitsAt (h : Dg) (cs : List Claim) (i : Cell) : Nat :=
  (cs.map fun c => (if i = c.holder then c.units else 0) + (if i = c.debt h then c.units else 0)).sum

/-- What the claims pay to `a`. -/
def dueTo (cs : List Claim) (a : Dg) : Nat := (cs.map fun c => if a = c.to then c.pay else 0).sum

/-- The claims `cs` on the venue `h` are backed: by its lamports, by every cell's balance, and no two show one nullifier. -/
structure CoveredBy (H : Comp) (s : L2State) (h : Dg) (w : VkAccount) (x : Frozen) (cs : List Claim) : Prop where
  frozen : x.vault.frozen = true
  books : Books s x.vault
  cash : total cs + out x.vault.escaped (slotOf h) ≤ lam (.vk w)
  units : ∀ i, x.burnt i + unitsAt h cs i ≤ (i.read H s).natAbs
  distinct : ((cs.flatMap Claim.marks) ++ (x.marks ++ x.vault.shown)).Nodup
  unmoved : legs x.vault.went (slotOf h) = 0 ∧ ∀ c ∈ cs, legs x.vault.went (slotOf c.holder.owner) = 0

/-- What one instruction checks. `auth` is what it reads of the holder's and the venue's records: that the holder signed for
the recipient, or a finished check of a spend that names it; and that the venue's state prices the units so. -/
structure Redeem (H : Comp) (Q : Asked) (auth : List Dg → List Dg → Claim → Prop)
    (h : Dg) (x : Frozen) (c : Claim) : Prop where
  frozen : x.vault.frozen = true
  positive : 0 < c.units ∧ 0 < c.pay
  named : c.holder.vk ≠ Dg.zero
  registered : Registered H Q x.vault.root c.holder.vk
  /-- Without a nullifier the claim is a signer's, of all that its cell has. -/
  holder : ∃ R, Opens H Q x.vault.root (slot (c.holder.key H)) R ∧
    (x.burnt c.holder + c.units : Int) ≤ rightsIn H c.holder R ∧ (c.marks = [] → (c.units : Int) = rightsIn H c.holder R)
  debt : ∃ R, Opens H Q x.vault.root (slot ((c.debt h).key H)) R ∧
    (x.burnt (c.debt h) + c.units : Int) ≤ -rightsIn H (c.debt h) R
  checked : ∃ P V, Opens H Q x.vault.root (slotOf c.holder.owner) P ∧
    Opens H Q x.vault.root (slotOf h) V ∧ auth P V c ∧
    out x.vault.escaped (slotOf h) + c.pay ≤ lamportsOf V
  fresh : (c.marks ++ (x.marks ++ x.vault.shown)).Nodup
  unmoved : legs x.vault.went (slotOf h) = 0 ∧ legs x.vault.went (slotOf c.holder.owner) = 0
  reserve : x.vault.left + c.pay ≤ x.vault.taken - amt x.vault.exits
  solvent : c.pay ≤ x.vault.lamports

/-- What the settled ledger has for a claim. None of it changes when somebody is paid. -/
structure Held (H : Comp) (s : L2State) (auth : List Dg → List Dg → Claim → Prop) (h : Dg) (w : VkAccount) (c : Claim) : Prop where
  owner : ∃ p : VkAccount, (wide c.holder.owner, .vk p) ∈ s.accounts ∧ auth (enc (wide c.holder.owner) (.vk p)) (enc (wide h) (.vk w)) c
  positive : 0 < c.units ∧ 0 < c.pay
  held : 0 < c.holder.read H s
  whole : c.marks = [] → (c.units : Int) = c.holder.read H s
  owed : (c.debt h).read H s < 0

/-! ## A redemption is backed -/

/-- **No claim without a balance.** Whatever is shown, the units are no more than the holder has left in the settled ledger, no more
than the venue still owes, and the lamports no more than the venue has left. -/
theorem redeem_sound (nb : ¬ Broken H Q) {x : Frozen} (u : Under H Q x.vault s) {auth : List Dg → List Dg → Claim → Prop}
    {h : Dg} {c : Claim} (r : Redeem H Q auth h x c) :
    (x.burnt c.holder + c.units : Int) ≤ c.holder.read H s ∧ (x.burnt (c.debt h) + c.units : Int) ≤ -(c.debt h).read H s ∧
    ∃ e ∈ s.accounts, slot e.1 = slotOf h ∧ out x.vault.escaped (slotOf h) + c.pay ≤ lam e.2 := by
  obtain ⟨R, o, a, _⟩ := r.holder
  obtain ⟨S, d, b⟩ := r.debt
  obtain ⟨P, V, _, oV, _, fits⟩ := r.checked
  rw [open_sound nb u r.named r.registered o] at a
  rw [open_sound (c := c.debt h) nb u r.named r.registered d] at b
  obtain ⟨e, he, place, rfl⟩ := opens_account nb u oV
  rw [lamportsOf_enc (u.good.ledger.accounts e he)] at fits
  exact ⟨a, b, e, he, place, fits⟩

/-- **A cell whose units all left pays nothing more**, whatever the quote, the price, the recipient or the vault's other payments since. -/
theorem spent_cell (nb : ¬ Broken H Q) {y : Frozen} (u : Under H Q y.vault s) {auth : List Dg → List Dg → Claim → Prop}
    {h : Dg} {c : Claim} (gone_ : c.holder.read H s ≤ y.burnt c.holder) : ¬ Redeem H Q auth h y c := fun r => by
  have a := (redeem_sound nb u r).1
  have p := r.positive.1
  omega

/-- **A signer's balance is redeemed once**: after it no claim on the same cell passes, by any quote of any venue. -/
theorem no_second_redemption (nb : ¬ Broken H Q) {x y : Frozen} (u : Under H Q x.vault s) (u' : Under H Q y.vault s)
    {auth : List Dg → List Dg → Claim → Prop} {h h' : Dg} {c c' : Claim} (first : Redeem H Q auth h x c) (signed : c.marks = [])
    (cell : c'.holder = c.holder) (later : ∀ i, (pay x h c).burnt i ≤ y.burnt i) : ¬ Redeem H Q auth h' y c' := by
  obtain ⟨R, o, _, whole⟩ := first.holder
  have w := whole signed
  rw [open_sound nb u first.named first.registered o] at w
  refine spent_cell nb u' ?_
  have := later c.holder
  simp only [pay, charge, ite_true] at this
  rw [cell]; omega

/-- A note with a nullifier cannot be used a second time. -/
theorem no_replay {auth : List Dg → List Dg → Claim → Prop} {y : Frozen} {h : Dg} {c : Claim}
    {m : Nat × Dg} (mark : m ∈ c.marks) (shown : m ∈ y.marks ++ y.vault.shown) : ¬ Redeem H Q auth h y c := fun r =>
  (List.nodup_append.mp r.fresh).2.2 m mark m shown rfl

/-! ## A covered claim is paid -/

/-- **Any holder can go first.** The checks pass, both counters advance by the units, what leaves the vault is what the recipient
gets and is charged to the venue, and the others remain covered. They are no input of the checks. -/
theorem unilateral (nb : ¬ Broken H Q) {x : Frozen} (u : Under H Q x.vault s)
    {h : Dg} {w : VkAccount} {c : Claim} {cs : List Claim} (venue : (wide h, .vk w) ∈ s.accounts)
    {auth : List Dg → List Dg → Claim → Prop} (has : Held H s auth h w c) (b : CoveredBy H s h w x (c :: cs)) :
    Redeem H Q auth h x c ∧ (pay x h c).vault.lamports + c.pay = x.vault.lamports ∧
    (pay x h c).received c.to = x.received c.to + c.pay ∧ (∀ a, a ≠ c.to → (pay x h c).received a = x.received a) ∧
    out (pay x h c).vault.escaped (slotOf h) = out x.vault.escaped (slotOf h) + c.pay ∧
    (pay x h c).burnt c.holder = x.burnt c.holder + c.units ∧
    (pay x h c).burnt (c.debt h) = x.burnt (c.debt h) + c.units ∧
    Under H Q (pay x h c).vault s ∧ CoveredBy H s h w (pay x h c) cs := by
  obtain ⟨⟨p, owner, ok⟩, pos, held, whole, owed⟩ := has
  have ne : c.holder ≠ c.debt h := by intro e; rw [e] at held; omega
  obtain ⟨reg, ⟨R, op, eq⟩, _⟩ := open_cell nb u c.holder (by omega)
  obtain ⟨_, ⟨S, od, ed⟩, _⟩ := open_cell nb u (c.debt h) (by omega)
  have named : c.holder.vk ≠ Dg.zero := by
    exact named_key (u.good.registry.all _ (registry_of_read (H := H) (s := s) (c := c.holder) (by omega)))
  have hp := account_opens nb u owner
  have hv := account_opens nb u venue
  simp only [slot_wide] at hp hv
  have port := lamportsOf_enc (k := wide h) (u.good.ledger.accounts _ venue)
  dsimp only at port
  obtain ⟨f, books, cash, units, fresh, unmoved, still⟩ := b
  simp only [total, List.map_cons, List.sum_cons] at cash
  obtain ⟨rich, reserve⟩ := books.enough u venue (n := c.pay) (by simp only [slot_wide]; omega)
  simp only [unitsAt, List.map_cons, List.sum_cons] at units
  have a := units c.holder
  have d := units (c.debt h)
  simp only [ite_true, ne, Ne.symm ne, ite_false] at a d
  simp only [List.flatMap_cons, List.append_assoc] at fresh
  refine ⟨⟨f, pos, named, reg, ⟨R, op, by omega, fun e => by rw [eq]; exact whole e⟩, ⟨S, od, by omega⟩, ⟨_, _, hp, hv, ok, by omega⟩, ?_,
      ⟨unmoved, still c List.mem_cons_self⟩, reserve, rich⟩,
    by simp only [pay]; omega, by simp [pay], fun a n => by simp [pay, n], by simp [pay, out, Nat.add_comm],
    by simp [pay, charge, ne], by simp [pay, charge, Ne.symm ne],
    ⟨u.good, u.within, u.asked, u.root, u.backed, u.vault⟩, ⟨f, ?_, ?_, ?_, ?_, unmoved, fun e he => still e (List.mem_cons_of_mem _ he)⟩⟩
  · simp only [List.nodup_append, List.mem_append] at fresh ⊢
    grind
  · exact books.charge u.good venue (n := c.pay) (by simp only [slot_wide]; omega) ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simp only [pay, slot_wide])
      (by simp only [pay]; omega)
  · simp only [total, pay, out, ite_true]; omega
  · intro i
    have := units i
    simp only [pay, charge, unitsAt]; omega
  · simp only [pay, List.nodup_append, List.mem_append] at fresh ⊢
    grind

private theorem sum_eq {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

/-- Being covered does not depend on an order of the claims. -/
theorem reorder {h : Dg} {w : VkAccount} {x : Frozen} {cs ds : List Claim}
    (b : CoveredBy H s h w x cs) (perm : cs.Perm ds) : CoveredBy H s h w x ds := by
  have same : total cs = total ds := sum_eq (perm.map Claim.pay)
  have units (i : Cell) : unitsAt h cs i = unitsAt h ds i :=
    sum_eq (perm.map fun c : Claim => (if i = c.holder then c.units else 0) + (if i = c.debt h then c.units else 0))
  refine ⟨b.frozen, b.books, by rw [← same]; exact b.cash, fun i => by rw [← units]; exact b.units i, ?_,
    b.unmoved.1, fun c hc => b.unmoved.2 c (perm.mem_iff.mpr hc)⟩
  exact ((perm.flatMap_right Claim.marks).append_right (x.marks ++ x.vault.shown)).nodup_iff.mp b.distinct

/-- **The vault's other exits leave them covered**: those that take nothing out of the venue's account, move neither it nor a pool by a
proof, and show no nullifier of theirs. -/
theorem others_paid {M : Type} {N : Native M} {vault : Dg} {now : Nat} {ps : List (Dg × Nat)} {v' : Vault}
    (nb : ¬ Broken H Q) {x : Frozen} (u : Under H Q x.vault s) {h : Dg} {w : VkAccount} {cs : List Claim}
    (b : CoveredBy H s h w x cs) (m : Moves H Q N vault now x.vault ps v')
    (venue : out v'.escaped (slotOf h) = out x.vault.escaped (slotOf h))
    (places : legs v'.went (slotOf h) = 0 ∧ ∀ c ∈ cs, legs v'.went (slotOf c.holder.owner) = 0)
    (shown : ((cs.flatMap Claim.marks) ++ (x.marks ++ v'.shown)).Nodup) :
    Under H Q v' s ∧ CoveredBy H s h w { x with vault := v' } cs := by
  obtain ⟨f, r, d, i, e⟩ := frozen_for_good m b.frozen
  exact ⟨⟨u.good, u.within, u.asked, r.trans u.root, u.backed, by unfold Vault.taken; rw [d, i, e]; exact u.vault⟩,
    f, b.books.others nb u b.frozen m, by rw [venue]; exact b.cash, b.units, shown, places⟩

/-- What may happen to a frozen vault on which the claims `cs` are outstanding: some of them are redeemed, by whoever comes, and the
vault pays its other exits. The last list is of those still outstanding. -/
inductive History {M : Type} (H : Comp) (Q : Asked) (N : Native M) (auth : List Dg → List Dg → Claim → Prop) (vault h : Dg)
    (x : Frozen) (cs : List Claim) : Frozen → List Claim → Prop where
  | here : History H Q N auth vault h x cs x cs
  | redeem {y : Frozen} {ds es : List Claim} {c : Claim} (past : History H Q N auth vault h x cs y ds) (who : ds.Perm (c :: es))
      (checks : Redeem H Q auth h y c) : History H Q N auth vault h x cs (pay y h c) es
  | other {y : Frozen} {ds : List Claim} {now : Nat} {ps : List (Dg × Nat)} {v' : Vault} (past : History H Q N auth vault h x cs y ds)
      (m : Moves H Q N vault now y.vault ps v') (venue : out v'.escaped (slotOf h) = out y.vault.escaped (slotOf h))
      (places : legs v'.went (slotOf h) = 0 ∧ ∀ c ∈ ds, legs v'.went (slotOf c.holder.owner) = 0)
      (shown : ((ds.flatMap Claim.marks) ++ (y.marks ++ v'.shown)).Nodup) :
      History H Q N auth vault h x cs { y with vault := v' } ds

/-- **Nobody is stranded.** Whatever happened to the frozen vault, each claim still outstanding passes the checks. -/
theorem never_stranded {M : Type} {N : Native M} {vault : Dg} (nb : ¬ Broken H Q) {x y : Frozen} (u : Under H Q x.vault s)
    {h : Dg} {w : VkAccount} (venue : (wide h, .vk w) ∈ s.accounts) {auth : List Dg → List Dg → Claim → Prop} {cs ds : List Claim}
    (has : ∀ c ∈ cs, Held H s auth h w c) (b : CoveredBy H s h w x cs) (past : History H Q N auth vault h x cs y ds) :
    ∀ c ∈ ds, Redeem H Q auth h y c := by
  have keeps : Under H Q y.vault s ∧ CoveredBy H s h w y ds ∧ ∀ c ∈ ds, c ∈ cs := by
    induction past with
    | here => exact ⟨u, b, fun _ h => h⟩
    | redeem _ who _ ih =>
      obtain ⟨u', b', sub⟩ := ih
      have paid := unilateral nb u' venue (has _ (sub _ (who.mem_iff.mpr List.mem_cons_self))) (reorder b' who)
      exact ⟨paid.2.2.2.2.2.2.2.1, paid.2.2.2.2.2.2.2.2, fun c hc => sub c (who.mem_iff.mpr (List.mem_cons_of_mem _ hc))⟩
    | other _ m alone places shown ih =>
      obtain ⟨u', b', sub⟩ := ih
      obtain ⟨u'', b''⟩ := others_paid nb u' b' m alone places shown
      exact ⟨u'', b'', sub⟩
  intro c hc
  obtain ⟨u', b', sub⟩ := keeps
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hc
  exact (unilateral nb u' venue (has c (sub c hc)) (reorder b' List.perm_middle)).1

/-- One redemption after another. -/
inductive Redeemed (H : Comp) (Q : Asked) (auth : List Dg → List Dg → Claim → Prop) (h : Dg) : Frozen → List Claim → Frozen → Prop where
  | done (x : Frozen) : Redeemed H Q auth h x [] x
  | next {x y : Frozen} {c : Claim} {cs : List Claim} (checks : Redeem H Q auth h x c) (rest : Redeemed H Q auth h (pay x h c) cs y) :
      Redeemed H Q auth h x (c :: cs) y

/-- **All of them are paid, in any order**: the vault gives what the claims are worth together, each recipient has what was its own, and
each cell has lost the units that were claimed of it. -/
theorem all_paid (nb : ¬ Broken H Q) {h : Dg} {w : VkAccount} (venue : (wide h, .vk w) ∈ s.accounts)
    {auth : List Dg → List Dg → Claim → Prop} {cs ds : List Claim} (order : cs.Perm ds) {x : Frozen} (u : Under H Q x.vault s)
    (has : ∀ c ∈ cs, Held H s auth h w c) (b : CoveredBy H s h w x cs) :
    ∃ y, Redeemed H Q auth h x ds y ∧ y.vault.lamports + total cs = x.vault.lamports ∧
      (∀ a, y.received a = x.received a + dueTo cs a) ∧ ∀ i, y.burnt i = x.burnt i + unitsAt h cs i := by
  have t : total cs = total ds := sum_eq (order.map Claim.pay)
  have g (a : Dg) : dueTo cs a = dueTo ds a := sum_eq (order.map _)
  have q (i : Cell) : unitsAt h cs i = unitsAt h ds i := sum_eq (order.map _)
  have has' : ∀ c ∈ ds, Held H s auth h w c := fun c hc => has c (order.mem_iff.mpr hc)
  have b' := reorder b order
  simp only [t, g, q]
  clear t g q has b order
  induction ds generalizing x with
  | nil => exact ⟨x, .done x, by simp [total], by simp [dueTo], by simp [unitsAt]⟩
  | cons c ds ih =>
    obtain ⟨r, l, _, _, _, _, _, u', rest⟩ := unilateral nb u venue (has' c List.mem_cons_self) b'
    obtain ⟨y, run, a, d, e⟩ := ih u' (fun c hc => has' c (List.mem_cons_of_mem _ hc)) rest
    refine ⟨y, .next r run, ?_, fun a => ?_, fun i => ?_⟩
    · simp only [total, List.map_cons, List.sum_cons] at a ⊢; omega
    · rw [d]; simp only [pay, dueTo, List.map_cons, List.sum_cons]; omega
    · rw [e]; simp only [pay, charge, unitsAt, List.map_cons, List.sum_cons]; omega

/-! ## Why the claims are covered -/

private theorem sum_add {α : Type} (f g : α → Nat) (l : List α) : (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_one {α : Type} [DecidableEq α] (x : α) (n : Nat) : ∀ {l : List α}, l.Nodup →
    (l.map fun a => if a = x then n else 0).sum = if x ∈ l then n else 0
  | [], _ => rfl
  | a :: l, nd => by
    obtain ⟨no, rest⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons, sum_one x n rest, List.mem_cons]
    by_cases e : a = x
    · subst e; simp [no]
    · simp [e, Ne.symm e]

/-- The claims on the cells of a list, cell by cell. -/
private theorem by_cell {l : List Cell} (nd : l.Nodup) : ∀ cs : List Claim,
    (cs.map fun c => if c.holder ∈ l then c.units else 0).sum = (l.map (heldUnits cs)).sum
  | [] => by
    have : ∀ l : List Cell, (l.map (heldUnits [])).sum = 0 := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
    exact (this l).symm
  | c :: cs => by
    show _ = (l.map fun i => (if i = c.holder then c.units else 0) + heldUnits cs i).sum
    rw [sum_add, sum_one _ _ nd, ← by_cell nd cs]
    simp only [List.map_cons, List.sum_cons]

private theorem sum_le_net {f : Cell → Nat} {a : Asset} : ∀ {l : List Cell},
    (∀ i ∈ l, if i.vk.a = a then (f i : Int) ≤ i.read H s else f i = 0) → ((l.map f).sum : Int) ≤ net (balances H s l) a
  | [], _ => by simp [balances, net]
  | i :: l, each => by
    have ih := sum_le_net fun j hj => each j (List.mem_cons_of_mem _ hj)
    have here := each i List.mem_cons_self
    simp only [balances, List.map_cons, List.sum_cons, net] at ih ⊢
    split at here <;> simp_all <;> omega

private theorem net_one {a : Asset} {z : Cell} (za : z.vk.a = a) : ∀ {l : List Cell}, l.Nodup →
    (∀ j ∈ l, j.vk.a = a → j.read H s ≠ 0 → j = z) → net (balances H s l) a = if z ∈ l then z.read H s else 0
  | [], _, _ => by simp [balances, net]
  | j :: l, nd, only => by
    obtain ⟨no, rest⟩ := List.nodup_cons.mp nd
    have ih := net_one za rest fun i hi => only i (List.mem_cons_of_mem _ hi)
    simp only [balances] at ih
    simp only [balances, List.map_cons, net, ih, List.mem_cons]
    by_cases e : z = j
    · subst e; simp [za, no]
    · by_cases h : j.vk.a = a
      · have : j.read H s = 0 := Classical.byContradiction fun nz => e (only j List.mem_cons_self h nz).symm
        simp [h, e, this]
      · simp [h, e]

/-- Rights name an asset by one word. The issuer check of the signed cells
requires a single verification key for that asset. Ordinary registrations
with a common prefix do not supply this fact. -/
def Issuers (cells : List Cell) : Prop :=
  ∀ i ∈ cells, ∀ j ∈ cells, i.vk.a = j.vk.a → i.vk = j.vk

/-- **What holders claim of a right, its venue owes.** The rights began at nothing and every transaction kept their sum, so what the
holders have between them, notes in pools counted once, is the venue's debt. -/
theorem claimed_is_owed {cfg : Config} {cells : List Cell} {start : L2State} (checked : StepRightsBook.Checked cfg H cells start s) (issuers : Issuers cells)
    (once : (cells.map fun c => (c.vk.a, c.owner)).Nodup) {h k : Dg} (home : isHomeSubAsset cfg (wide h) k.a = true)
    (zero : net (balances H start cells) k.a = 0) {cs : List Claim} (kind : ∀ c ∈ cs, c.holder.vk = k ∧ c.holder.owner ≠ h)
    (within : ∀ i, heldUnits cs i ≤ (i.read H s).toNat) :
    (cs.map Claim.units).sum ≤ ((⟨h, k⟩ : Cell).read H s).natAbs := by
  obtain ⟨signs, complete⟩ := checked.post
  have nd : cells.Nodup := (List.pairwise_map.mp once).imp fun ne e => ne (by rw [e])
  by_cases none_ : (cs.map Claim.units).sum = 0
  · omega
  -- Every claim with units is on a cell of the table, of another owner than the venue.
  have on : ∀ c ∈ cs, c.units ≤ heldUnits cs c.holder := fun c hc => by
    obtain ⟨l, r, rfl⟩ := List.append_of_mem hc
    simp only [heldUnits, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ite_true]; omega
  have table : (cs.map Claim.units).sum = (((cells.filter fun c => wide c.owner != wide h)).map (heldUnits cs)).sum := by
    rw [← by_cell (nd.filter _) cs]
    refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
    by_cases z : c.units = 0
    · simp [z]
    · have a := on c hc
      have b := within c.holder
      have mem := complete c.holder (by omega)
      have ne : wide c.holder.owner ≠ wide h := fun e => (kind c hc).2 (wide_inj e)
      simp [mem, ne]
  have held : ((cs.map Claim.units).sum : Int) ≤ heldOutside H s cells (wide h) k.a := by
    rw [table]
    refine sum_le_net fun i hi => ?_
    obtain ⟨mem, ne⟩ := List.mem_filter.mp hi
    split
    next e =>
      have sign : 0 ≤ i.read H s := by
        have ok := List.all_eq_true.1 signs i mem
        have foreign : isHomeSubAsset cfg (wide i.owner) i.vk.a = false := by
          cases own : isHomeSubAsset cfg (wide i.owner) i.vk.a with
          | false => rfl
          | true => rw [e] at own; exact absurd (isHomeSubAsset_unique_home own home) (by simpa using ne)
        simp [valid, foreign] at ok
        exact ok.2
      have := within i
      omega
    next e =>
      unfold heldUnits
      refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun n hn => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      have : i ≠ c.holder := fun q => e (by rw [q, (kind c hc).1])
      simp [this]
  -- One holder has a nonzero cell of this asset.
  have reg : ∃ i ∈ cells, i.vk = k := by
    have : ∃ c ∈ cs, c.units ≠ 0 := Classical.byContradiction fun no => none_ (List.sum_eq_zero_iff_forall_eq_nat.mpr fun n hn => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      exact Classical.byContradiction fun z => no ⟨c, hc, z⟩)
    obtain ⟨c, hc, z⟩ := this
    have a := on c hc
    have b := within c.holder
    exact ⟨c.holder, complete c.holder (by omega), (kind c hc).1⟩
  have debt := net_one (H := H) (s := s) (z := ⟨h, k⟩) rfl (nd.filter fun c => wide c.owner == wide h) fun j hj ja nz => by
    have own : j.owner = h := wide_inj (by simpa using (List.mem_filter.mp hj).2)
    obtain ⟨i, mi, rfl⟩ := reg
    have vk : j.vk = i.vk := issuers j (complete j nz) i mi ja
    cases j; simp_all
  have total_ := holder_split H s cells (wide h) k.a
  rw [checked.conserves, zero] at total_
  unfold issuerBalance at total_
  rw [debt] at total_
  split at total_ <;> omega

private theorem heldUnits_filter (p : Claim → Bool) (i : Cell) : ∀ cs : List Claim, heldUnits (cs.filter p) i ≤ heldUnits cs i
  | [] => Nat.le_refl _
  | c :: cs => by
    have ih := heldUnits_filter p i cs
    rw [List.filter_cons]
    simp only [heldUnits] at ih ⊢
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

/-- **Whoever holds a right, its venue owes it**: so `Held.owed` is so in any ledger that the step book made. -/
theorem holder_is_owed {cfg : Config} {cells : List Cell} {start : L2State} (checked : StepRightsBook.Checked cfg H cells start s) (issuers : Issuers cells)
    (once : (cells.map fun c => (c.vk.a, c.owner)).Nodup) {h : Dg} {c : Cell} (other : c.owner ≠ h)
    (home : isHomeSubAsset cfg (wide h) c.vk.a = true) (zero : net (balances H start cells) c.vk.a = 0) (held : 0 < c.read H s) :
    (⟨h, c.vk⟩ : Cell).read H s ≤ -c.read H s := by
  have most := claimed_is_owed checked issuers once home zero (cs := [⟨c, (c.read H s).toNat, 0, h, []⟩])
    (fun d hd => by obtain rfl := List.mem_singleton.mp hd; exact ⟨rfl, other⟩)
    fun i => by
      by_cases e : i = c
      · subst e; simp [heldUnits]
      · simp [heldUnits, e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at most
  have sign : (⟨h, c.vk⟩ : Cell).read H s ≤ 0 := by
    by_cases z : (⟨h, c.vk⟩ : Cell).read H s = 0
    · omega
    have ok := List.all_eq_true.1 checked.post.signs _ (checked.post.complete _ z)
    simp [valid, home] at ok
    exact ok.2
  omega

/-- **Every cell has the units that are claimed of it**, the venue's as well as the holders', when no holder claims more than it has. -/
theorem ledger_units {cfg : Config} {cells : List Cell} {start : L2State} (checked : StepRightsBook.Checked cfg H cells start s) (issuers : Issuers cells)
    (once : (cells.map fun c => (c.vk.a, c.owner)).Nodup) {h : Dg} {cs : List Claim}
    (right : ∀ c ∈ cs, c.holder.owner ≠ h ∧ isHomeSubAsset cfg (wide h) c.holder.vk.a = true ∧ net (balances H start cells) c.holder.vk.a = 0)
    (within : ∀ i, heldUnits cs i ≤ (i.read H s).toNat) : ∀ i, unitsAt h cs i ≤ (i.read H s).natAbs := by
  intro i
  have two : unitsAt h cs i = heldUnits cs i + (cs.map fun c => if i = c.debt h then c.units else 0).sum := sum_add _ _ cs
  rw [two]
  have w := within i
  by_cases own : i.owner = h
  · have none_ : heldUnits cs i = 0 := List.sum_eq_zero_iff_forall_eq_nat.mpr fun n hn => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      have : i ≠ c.holder := fun q => (right c hc).1 (by rw [← q]; exact own)
      simp [this]
    have is : i = ⟨h, i.vk⟩ := by cases i; simp_all
    have sift : (cs.map fun c => if i = c.debt h then c.units else 0).sum = ((cs.filter fun c => c.holder.vk = i.vk).map Claim.units).sum := by
      clear right within two w none_
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        have e : i = c.debt h ↔ c.holder.vk = i.vk := by
          unfold Claim.debt; rw [is]; simp [eq_comm]
        by_cases q : c.holder.vk = i.vk
        · rw [List.map_cons, List.sum_cons, ite_eq_left (e.mpr q), List.filter_cons, ite_eq_left (by simpa using q), List.map_cons, List.sum_cons, ih]
        · rw [List.map_cons, List.sum_cons, ite_eq_right fun z => q (e.mp z), List.filter_cons, ite_eq_right (by simpa using q), ih, Nat.zero_add]
    rw [none_, sift, Nat.zero_add]
    by_cases some_ : ∃ c ∈ cs, c.holder.vk = i.vk
    · obtain ⟨c, hc, e⟩ := some_
      have r := right c hc
      rw [e] at r
      rw [is]
      refine claimed_is_owed checked issuers once r.2.1 r.2.2 (fun d hd => ?_) fun j => Nat.le_trans (heldUnits_filter _ j cs) (within j)
      obtain ⟨m, q⟩ := List.mem_filter.mp hd
      exact ⟨by simpa using q, (right d m).1⟩
    · have : cs.filter (fun c => c.holder.vk = i.vk) = [] := List.filter_eq_nil_iff.mpr fun c hc q => some_ ⟨c, hc, by simpa using q⟩
      rw [this]; exact Nat.zero_le _
  · have none_ : (cs.map fun c => if i = c.debt h then c.units else 0).sum = 0 := List.sum_eq_zero_iff_forall_eq_nat.mpr fun n hn => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hn
      have : i ≠ c.debt h := fun q => own (by rw [q]; rfl)
      simp [this]
    omega

/-- **A venue that can pay its whole debt can pay the claims.** `worth k q` is what `q` units of the kind `k` are worth, rounded down, so
that two claims are worth no more than one of both. -/
theorem priced_cash {worth : Dg → Nat → Nat} (split_ : ∀ k a b, worth k a + worth k b ≤ worth k (a + b)) {kinds : List Dg} (nd : kinds.Nodup)
    {debt : Dg → Nat} {cap : Nat} (room : (kinds.map fun k => worth k (debt k)).sum ≤ cap) {cs : List Claim}
    (priced : ∀ c ∈ cs, c.holder.vk ∈ kinds ∧ c.pay ≤ worth c.holder.vk c.units)
    (owed : ∀ k ∈ kinds, (cs.map fun c => if k = c.holder.vk then c.units else 0).sum ≤ debt k) : total cs ≤ cap := by
  have mono (k : Dg) {a b : Nat} (le : a ≤ b) : worth k a ≤ worth k b := by
    have := split_ k a (b - a); rw [Nat.add_sub_cancel' le] at this; omega
  have all (f g : Dg → Nat) (n : Nat) (x : Dg) : ∀ {l : List Dg}, l.Nodup → (∀ k ∈ l, f k + (if k = x then n else 0) ≤ g k) →
      (l.map f).sum + (if x ∈ l then n else 0) ≤ (l.map g).sum := fun {l} nd each => by
    rw [← sum_one x n nd, ← sum_add]
    clear nd
    induction l with
    | nil => exact Nat.le_refl _
    | cons k l ih =>
      have := ih fun j hj => each j (List.mem_cons_of_mem _ hj)
      have := each k List.mem_cons_self
      simp only [List.map_cons, List.sum_cons]; omega
  have by_kind : total cs ≤ (kinds.map fun k => worth k (cs.map fun c => if k = c.holder.vk then c.units else 0).sum).sum := by
    clear owed room
    induction cs with
    | nil => exact Nat.zero_le _
    | cons c cs ih =>
      have t := ih fun d hd => priced d (List.mem_cons_of_mem _ hd)
      obtain ⟨m, p⟩ := priced c List.mem_cons_self
      have step := all (fun k => worth k (cs.map fun c => if k = c.holder.vk then c.units else 0).sum)
        (fun k => worth k ((c :: cs).map fun c => if k = c.holder.vk then c.units else 0).sum) (worth c.holder.vk c.units) c.holder.vk nd
        fun k _ => by
          simp only [List.map_cons, List.sum_cons]
          by_cases e : k = c.holder.vk
          · subst e
            have := split_ c.holder.vk c.units (cs.map fun d => if c.holder.vk = d.holder.vk then d.units else 0).sum
            simp only [ite_true]; omega
          · simp [e]
      simp only [m, ite_true, List.map_cons, List.sum_cons] at step
      simp only [total, List.map_cons, List.sum_cons] at t ⊢; omega
  refine Nat.le_trans by_kind (Nat.le_trans ?_ room)
  have := all (fun k => worth k (cs.map fun c => if k = c.holder.vk then c.units else 0).sum) (fun k => worth k (debt k)) 0 Dg.zero nd
    fun k hk => by have := mono k (owed k hk); split <;> simpa using this
  split at this <;> simpa using this

/-- **At the freeze every backed claim on a venue is covered.** The vault is any that L1 can have reached. The units are backed by the step
book's conservation, and the lamports by what the venue's whole debt is worth. -/
theorem at_freeze {M : Type} {N : Native M} {vault : Dg} (nb : ¬ Broken H Q)
    (r : Reached H Q N vault v) (f : v.frozen = true) (u : Under H Q v s)
    {cfg : Config} {cells : List Cell} {start : L2State} (checked : StepRightsBook.Checked cfg H cells start s) (issuers : Issuers cells)
    (once : (cells.map fun c => (c.vk.a, c.owner)).Nodup)
    {h : Dg} {w : VkAccount} (untouched : out v.escaped (slotOf h) = 0) {cs : List Claim}
    (right : ∀ c ∈ cs, c.holder.owner ≠ h ∧ isHomeSubAsset cfg (wide h) c.holder.vk.a = true ∧ net (balances H start cells) c.holder.vk.a = 0)
    (within : ∀ i, heldUnits cs i ≤ (i.read H s).toNat)
    {worth : Dg → Nat → Nat} (split_ : ∀ k a b, worth k a + worth k b ≤ worth k (a + b)) {kinds : List Dg} (nd : kinds.Nodup)
    (priced : ∀ c ∈ cs, c.holder.vk ∈ kinds ∧ c.pay ≤ worth c.holder.vk c.units)
    (room : (kinds.map fun k => worth k ((⟨h, k⟩ : Cell).read H s).natAbs).sum ≤ lam (.vk w))
    (fresh : ((cs.flatMap Claim.marks) ++ v.shown).Nodup)
    (unmoved : legs v.went (slotOf h) = 0 ∧ ∀ c ∈ cs, legs v.went (slotOf c.holder.owner) = 0) :
    CoveredBy H s h w ⟨v, fun _ => 0, [], fun _ => 0⟩ cs := by
  have units := ledger_units checked issuers once right within
  refine ⟨f, .reached nb r u, ?_, fun i => by simpa using units i, by simpa using fresh, unmoved⟩
  rw [untouched, Nat.add_zero]
  refine priced_cash split_ nd room priced fun k _ => ?_
  have all := units ⟨h, k⟩
  have two : unitsAt h cs ⟨h, k⟩ = heldUnits cs ⟨h, k⟩ + (cs.map fun c => if (⟨h, k⟩ : Cell) = c.debt h then c.units else 0).sum := sum_add _ _ cs
  simp only [Claim.debt, Cell.mk.injEq, true_and] at two
  omega

#assert_std_axioms leaf get_of_mem open_cell registry_of_read registered_mem open_sound Books.reached Books.enough Books.charge Books.others
#assert_std_axioms redeem_sound spent_cell no_second_redemption no_replay unilateral sum_eq reorder others_paid never_stranded all_paid
#assert_std_axioms sum_add sum_one by_cell sum_le_net net_one claimed_is_owed holder_is_owed heldUnits_filter ledger_units priced_cash at_freeze

/-! ## A ledger of which all of it holds

A venue has ten lamports and owes ten units of one right, four to an account and six to a pool of notes. The compression function is a
finite table, so that the blocks asked hold no collision is a check of the table. -/
namespace Example

/-- A digest that is no address. -/
def tag (n : Nat) : Dg := ⟨w64 n, 0#64, 0#64, 1#64⟩
/-- The root of the tree of depth `i` without leaves. -/
def bare (i : Nat) : Dg := if i = 0 then Dg.zero else tag (100 + i)

def venueKey : Dg := ⟨0#64, 7#64, 0#64, 0#64⟩
def aliceKey : Dg := ⟨1#64, 7#64, 0#64, 0#64⟩
def poolKey : Dg := ⟨2#64, 7#64, 0#64, 0#64⟩
def right : Dg := ⟨0x8000000000000000#64, 9#64, 0#64, 0#64⟩
def aliceCell : Cell := ⟨aliceKey, right⟩
def poolCell : Cell := ⟨poolKey, right⟩
def debtCell : Cell := ⟨venueKey, right⟩
/-- Where the cells of the venue, of the account and of the pool are. -/
def cellAt (n : Nat) : Dg := ⟨w64 (3 + n), 7#64, 0#64, 0#64⟩

def venueAcc : VkAccount := ⟨wide (tag 70), none, wide Dg.zero, [(native, 10)], 1⟩
def aliceAcc : VkAccount := ⟨wide (tag 71), none, wide Dg.zero, [], 1⟩
def poolAcc : VkAccount := ⟨wide (tag 72), none, wide Dg.zero, [], 1⟩
def cellAcc (n : Word) : VkAccount := ⟨wide right, none, wide ⟨n, 7#64, 0#64, 0#64⟩, [], 0⟩

/-- The ledger with these words in the three cells. -/
def world (d a p : Word) : L2State :=
  ⟨[(wide venueKey, .vk venueAcc), (wide aliceKey, .vk aliceAcc), (wide poolKey, .vk poolAcc), (wide (cellAt 0), .vk (cellAcc d)),
    (wide (cellAt 1), .vk (cellAcc a)), (wide (cellAt 2), .vk (cellAcc p))], [wide right], [(native, 10)], 0, 1, [], 0, 5⟩

def before : L2State := world 0#64 0#64 0#64
/-- Ten units issued: the venue's word is -10. -/
def issued : L2State := world 0xfffffffffffffff6#64 4#64 6#64

/-- The blocks of a list one after another, with the digests `tag (n + 1)`, `tag (n + 2)`, … -/
def row (n : Nat) (x : Dg) : List Dg → List ((Dg × Dg) × Dg)
  | [] => []
  | y :: l => ((x, y), tag (n + 1)) :: row (n + 1) (tag (n + 1)) l

def climbs (base lo : Nat) : List ((Dg × Dg) × Dg) :=
  (List.range (32 - lo)).map fun j => ((tag (base + (lo + j)), bare (lo + j)), tag (base + (lo + j) + 1))

/-- Every block that the ledger's commitment and the addresses of its cells take, and its digest. -/
def table : List ((Dg × Dg) × Dg) :=
  ((Dg.zero, Dg.zero), tag 101) :: climbs 100 1 ++
  (((tag 42, Dg.zero), tag 301) :: climbs 300 1) ++
  [((tag 1006, tag 1016), tag 401), ((tag 1026, tag 1036), tag 402), ((tag 1046, tag 1056), tag 403),
    ((tag 401, tag 402), tag 411), ((tag 403, tag 101), tag 412), ((tag 411, tag 412), tag 203)] ++ climbs 200 3 ++
  (List.zip (List.range 6) issued.accounts).flatMap (fun e =>
    let loc : Dg := ⟨w64 e.1, 0#64, 0#64, 3#64⟩
    ((Dg.zero, nar e.2.1), loc) :: row (1001 + 10 * e.1) loc (enc e.2.1 e.2.2).tail) ++
  [((Dg.zero, right), ⟨0#64, 0#64, 0#64, 4#64⟩), ((⟨0#64, 0#64, 0#64, 4#64⟩, Dg.zero), tag 42)] ++
  row 42 (tag 42) [⟨0#64, 7#64, 0#64, 0#64⟩] ++
  [((tag 43, ⟨tagPlain, 0#64, 0#64, 0#64⟩), cellAt 0), ((tag 43, ⟨tagPlain, 1#64, 0#64, 0#64⟩), cellAt 1),
    ((tag 43, ⟨tagPlain, 2#64, 0#64, 0#64⟩), cellAt 2)] ++
  row 500 Dg.zero [tag 232, tag 132, ⟨0#64, 1#64, 0#64, 0#64⟩] ++ row 503 Dg.zero [tag 503, tag 332, ⟨10#64, 5#64, 0#64, 0#64⟩]

/-- What the table does not have. -/
def junk : Dg := ⟨0#64, 0#64, 0#64, 2#64⟩
def comp (x y : Dg) : Dg := match table.find? fun e => decide (e.1 = (x, y)) with
  | some e => e.2
  | none => junk
def asked (x y : Dg) : Prop := (table.any fun e => decide (e.1 = (x, y))) = true
instance (x y : Dg) : Decidable (asked x y) := inferInstanceAs (Decidable (_ = true))

theorem table_once : ∀ e ∈ table, ∀ e' ∈ table, e.2 = e'.2 → e.1 = e'.1 := by kernel_decide
theorem table_ne : ∀ e ∈ table, e.2 ≠ Dg.zero ∧ e.2 ≠ junk := by kernel_decide

theorem comp_mem {x y : Dg} (h : comp x y ≠ junk) : ((x, y), comp x y) ∈ table := by
  unfold comp at h ⊢
  cases f : table.find? fun e => decide (e.1 = (x, y)) with
  | none => rw [f] at h; exact absurd rfl h
  | some e =>
    have m := List.mem_of_find?_eq_some f
    have k : e.1 = (x, y) := by simpa using List.find?_some f
    show ((x, y), e.2) ∈ table
    rw [← k]; exact m

theorem comp_asked {x y : Dg} (h : asked x y) : comp x y ≠ junk := by
  unfold comp
  cases f : table.find? fun e => decide (e.1 = (x, y)) with
  | none =>
    obtain ⟨e, m, k⟩ := List.any_eq_true.mp h
    exact absurd k (List.find?_eq_none.mp f e m)
  | some e => exact (table_ne e (List.mem_of_find?_eq_some f)).2

theorem sound : ¬ Broken comp asked := by
  rintro (⟨a, b, c, d, ha, hc, ne, e⟩ | ⟨a, b, ha, e⟩)
  · exact ne (table_once _ (comp_mem (comp_asked ha)) _ (comp_mem (comp_asked hc)) e)
  · exact (table_ne _ (comp_mem (comp_asked ha))).1 e

/-! The three trees. -/

def level (base i : Nat) : Nat → Dg
  | 0 => tag (base + i)
  | _ + 1 => bare i

theorem levels : ∀ b ∈ [(100, 1), (200, 3), (300, 1)], ∀ i ∈ List.range 32, b.2 ≤ i →
    (comp (tag (b.1 + i)) (bare i) = tag (b.1 + i + 1) ∧ asked (tag (b.1 + i)) (bare i)) ∧
    comp (bare i) (bare i) = bare (i + 1) ∧ asked (bare i) (bare i) := by kernel_decide

theorem tower {b : Nat × Nat} (hb : b ∈ [(100, 1), (200, 3), (300, 1)]) : ∀ n i, b.2 ≤ i → i + n = 32 →
    TreeIn comp asked n (level b.1 i) ∧ treeRoot comp n (level b.1 i) = tag (b.1 + 32)
  | 0, i, _, e => ⟨trivial, by obtain rfl : i = 32 := e; rfl⟩
  | n + 1, i, lo, e => by
    have l := levels b hb i (List.mem_range.2 (by omega)) lo
    have eq : up comp (level b.1 i) = level b.1 (i + 1) := by
      funext j
      cases j with
      | zero => exact l.1.1
      | succ j => exact l.2.1
    obtain ⟨t, r⟩ := tower hb n (i + 1) (by omega) (by omega)
    rw [TreeIn, treeRoot, eq]
    refine ⟨⟨fun j _ => ?_, t⟩, r⟩
    cases j with
    | zero => exact l.1.2
    | succ j => exact l.2.2

/-- One level of a tree, of which only the leaves below `2 k` are not bare. -/
theorem lift {n k : Nat} {f g : Nat → Dg} (low : ∀ j < k, comp (f (2 * j)) (f (2 * j + 1)) = g j ∧ asked (f (2 * j)) (f (2 * j + 1)))
    (high : ∀ j, k ≤ j → comp (f (2 * j)) (f (2 * j + 1)) = g j ∧ asked (f (2 * j)) (f (2 * j + 1))) {r : Dg}
    (t : TreeIn comp asked n g ∧ treeRoot comp n g = r) : TreeIn comp asked (n + 1) f ∧ treeRoot comp (n + 1) f = r := by
  have all (j : Nat) : comp (f (2 * j)) (f (2 * j + 1)) = g j ∧ asked (f (2 * j)) (f (2 * j + 1)) :=
    if h : j < k then low j h else high j (Nat.le_of_not_lt h)
  have eq : up comp f = g := funext fun j => (all j).1
  rw [TreeIn, treeRoot, eq]
  exact ⟨⟨fun j _ => (all j).2, t.1⟩, t.2⟩

theorem bare₀ : comp Dg.zero Dg.zero = tag 101 ∧ asked Dg.zero Dg.zero := by kernel_decide
theorem bare₁ : comp (tag 101) (tag 101) = tag 102 ∧ asked (tag 101) (tag 101) := by kernel_decide
theorem bare₂ : comp (tag 102) (tag 102) = tag 103 ∧ asked (tag 102) (tag 102) := by kernel_decide

/-- A complete first digit suffices when the occupied keys have distinct
first digits. The indices of the map are still their full numbers. -/
private theorem packed {f : Nat → Dg} {k : Nat → Nat} {g : Nat → Dg} {n : Nat} {r : Dg}
    (live : ∀ i, f i ≠ Dg.zero → Val comp asked i (f i) ∧ digit 0 (placeOf comp i) < n ∧ k (digit 0 (placeOf comp i)) = i)
    (low : ∀ j ∈ List.range n, Book.only comp 0 j f (k j) = g j)
    (high : ∀ j, n ≤ j → g j = Dg.zero)
    (tree : TreeIn comp asked 32 g ∧ treeRoot comp 32 g = r) :
    WholeIn comp asked f ∧ mapRoot comp f = r := by
  have atKey {j i} (h : Book.only comp 0 j f i ≠ Dg.zero) : i = k j ∧ j < n := by
    obtain ⟨e, a⟩ := only_ne h
    obtain ⟨_, l, p⟩ := live i a
    rw [e] at l p
    exact ⟨p.symm, l⟩
  have flat : (fun j => cell comp 7 1 (Book.only comp 0 j f)) = g := by
    funext j
    by_cases l : j < n
    · rw [← low j (List.mem_range.2 l)]
      by_cases z : Book.only comp 0 j f (k j) = Dg.zero
      · rw [cell_none (fun i => Classical.byContradiction fun h => h (by rw [(atKey h).1, z])), z]
      · exact cell_sole ⟨z, fun i h => (atKey h).1⟩
    · rw [cell_none (fun i => Classical.byContradiction fun h => l (atKey h).2), high j (by omega)]
  refine ⟨⟨fun i h => (live i h).1, by rw [flat]; exact tree.1, ?_⟩, ?_⟩
  · intro j
    rw [CellIn]
    rintro ⟨i, z, ne, hi, hz⟩
    exact absurd ((atKey hi).1.trans (atKey hz).1.symm) ne
  · unfold mapRoot Book.level; rw [flat]; exact tree.2

theorem done_tree : WholeIn comp asked (setLeaf comp issued.done) ∧ mapRoot comp (setLeaf comp issued.done) = tag 132 := by
  refine packed (k := id) (n := 0) (g := fun _ => Dg.zero) (fun i h => absurd rfl h) (by simp) (fun _ _ => rfl) ?_
  refine lift (n := 31) (k := 0) (g := level 100 1) (fun j h => absurd h (Nat.not_lt_zero _)) (fun j _ => ?_)
    (tower (b := (100, 1)) (by decide) 31 1 (by decide) (by decide))
  cases j <;> exact bare₀

theorem registry_record : ∀ x ∈ issued.registry, ChainIn comp asked Dg.zero (regL x) := by
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  rw [regL_wide]
  simp only [elemL, ChainIn]; kernel_decide

theorem registry_tree : WholeIn comp asked (setLeaf comp issued.registry) ∧ mapRoot comp (setLeaf comp issued.registry) = tag 332 := by
  refine packed (k := fun _ => slotOf right) (n := 1) (g := fun j => if j = 0 then tag 42 else Dg.zero) ?_ (by kernel_decide) (fun j h => ite_eq_right (by omega)) ?_
  · intro i hi
    unfold setLeaf at hi ⊢
    split at hi
    · rename_i x hx
      have m := List.mem_of_find?_eq_some hx
      have e : regNum x = i := by simpa using List.find?_some hx
      subst i
      refine ⟨entry_val (registry_record x m), ?_⟩
      obtain rfl := List.mem_singleton.mp m
      kernel_decide
    · exact absurd rfl hi
  have first : comp (tag 42) Dg.zero = tag 301 ∧ asked (tag 42) Dg.zero := by kernel_decide
  refine lift (n := 31) (k := 1) (g := level 300 1) (fun j h => ?_) (fun j h => ?_)
    (tower (b := (300, 1)) (by decide) 31 1 (by decide) (by decide))
  · obtain rfl : j = 0 := by omega
    exact first
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [ite_eq_right (show 2 * (j + 1) ≠ 0 by omega), ite_eq_right (show 2 * (j + 1) + 1 ≠ 0 by omega)]; exact bare₀

def leaves : List Dg := [tag 1006, tag 1016, tag 1026, tag 1036, tag 1046, tag 1056]

theorem records : ∀ e ∈ issued.accounts, ChainIn comp asked Dg.zero (enc e.1 e.2) := by
  intro e he
  simp only [issued, world, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [enc, ChainIn] <;> kernel_decide

def accountNumber (j : Nat) : Nat := slotOf ⟨w64 j, 7#64, 0#64, 0#64⟩

theorem account_tree : WholeIn comp asked (accLeaf comp issued.accounts) ∧ mapRoot comp (accLeaf comp issued.accounts) = tag 232 := by
  refine packed (k := accountNumber) (n := 6) (g := fun j => (leaves[j]?).getD Dg.zero) ?_ (by kernel_decide) ?_ ?_
  · have where_ : ∀ e ∈ issued.accounts, digit 0 (placeOf comp (slot e.1)) < 6 ∧ accountNumber (digit 0 (placeOf comp (slot e.1))) = slot e.1 := by kernel_decide
    intro i hi
    unfold accLeaf at hi ⊢
    split at hi
    · rename_i x hx
      have m := List.mem_of_find?_eq_some hx
      have e : slot x.1 = i := by simpa using List.find?_some hx
      subst i
      exact ⟨enc_val (records x m), where_ x m⟩
    · exact absurd rfl hi
  · intro j hj; rw [List.getElem?_eq_none (by simpa [leaves] using hj)]; rfl
  have h₀ : ∀ j < 3, comp ((leaves[2 * j]?).getD Dg.zero) ((leaves[2 * j + 1]?).getD Dg.zero) = ([tag 401, tag 402, tag 403][j]?).getD (tag 101) ∧
      asked ((leaves[2 * j]?).getD Dg.zero) ((leaves[2 * j + 1]?).getD Dg.zero) := by kernel_decide
  have h₁ : ∀ j < 2, comp (([tag 401, tag 402, tag 403][2 * j]?).getD (tag 101)) (([tag 401, tag 402, tag 403][2 * j + 1]?).getD (tag 101)) =
      ([tag 411, tag 412][j]?).getD (tag 102) ∧
      asked (([tag 401, tag 402, tag 403][2 * j]?).getD (tag 101)) (([tag 401, tag 402, tag 403][2 * j + 1]?).getD (tag 101)) := by kernel_decide
  have h₂ : comp (tag 411) (tag 412) = tag 203 ∧ asked (tag 411) (tag 412) := by kernel_decide
  have past {l : List Dg} {i : Nat} {z : Dg} (h : l.length ≤ i) : (l[i]?).getD z = z := by rw [List.getElem?_eq_none h]; rfl
  refine lift (n := 31) (k := 3) (g := fun j => ([tag 401, tag 402, tag 403][j]?).getD (tag 101)) h₀ (fun j h => ?_) ?_
  · rw [past (by simp only [leaves, List.length_cons, List.length_nil]; omega), past (by simp only [leaves, List.length_cons, List.length_nil]; omega),
      past (by simpa using h)]
    exact bare₀
  refine lift (n := 30) (k := 2) (g := fun j => ([tag 411, tag 412][j]?).getD (tag 102)) h₁ (fun j h => ?_) ?_
  · rw [past (by simp only [List.length_cons, List.length_nil]; omega), past (by simp only [List.length_cons, List.length_nil]; omega),
      past (by simpa using h)]
    exact bare₁
  refine lift (n := 29) (k := 1) (g := level 200 3) (fun j h => ?_) (fun j h => ?_)
    (tower (b := (200, 3)) (by decide) 29 3 (by decide) (by decide))
  · obtain rfl : j = 0 := by omega
    exact h₂
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [past (by simp only [List.length_cons, List.length_nil]; omega), past (by simp only [List.length_cons, List.length_nil]; omega)]
    exact bare₂

/-! The ledger. -/

def root : Dg := tag 506

theorem rooted : rootOf comp issued = root := by
  unfold rootOf headerRoot
  simp only [header, commit, nar_wide, account_tree.2, done_tree.2, registry_tree.2]
  kernel_decide

theorem rooted_asked : RootIn comp asked issued := by
  simp only [RootIn, header, commit, nar_wide, account_tree.2, done_tree.2, registry_tree.2, ChainIn]
  kernel_decide

theorem good : Good issued := by
  have vk (x cm : Dg) (n : Nat) (p : Balances) (hn : n < 2 ^ 64) (hp : GoodPort p) : GoodAcc (.vk ⟨wide x, none, wide cm, p, n⟩) :=
    .vk _ ⟨narrow_wide x, nofun, narrow_wide cm, hn, hp⟩
  refine ⟨⟨?_, ?_, by kernel_decide⟩, ⟨nofun, List.Pairwise.nil⟩, ⟨fun x h => ?_, List.pairwise_singleton _ _⟩, ⟨10, by decide, rfl⟩,
    by decide, by decide, by decide, by decide⟩
  · intro e he
    simp only [issued, world, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact narrow_wide _
  · intro e he
    simp only [issued, world, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact vk _ _ _ _ (by decide) (.one 10 (by decide))
    all_goals exact vk _ _ _ _ (by decide) .none
  · obtain rfl := List.mem_singleton.mp h
    exact .key right (by decide)

theorem within : StateIn comp asked issued :=
  ⟨⟨account_tree.1, records⟩, ⟨done_tree.1, nofun⟩, ⟨registry_tree.1, registry_record⟩, fun e he n b m d eq => by
    simp only [issued, world, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> cases eq⟩

/-! How the right was issued. -/

def cells : List Cell := [debtCell, aliceCell, poolCell]

theorem reads : (debtCell.read comp before = 0 ∧ aliceCell.read comp before = 0 ∧ poolCell.read comp before = 0) ∧
    debtCell.read comp issued = -10 ∧ aliceCell.read comp issued = 4 ∧ poolCell.read comp issued = 6 := by kernel_decide

/-- The ledger has no other cell with a word in it. -/
theorem only (d a p : Word) {c : Cell} (nz : c.read comp (world d a p) ≠ 0) : c ∈ cells := by
  unfold Cell.read at nz
  split at nz
  next v found =>
    dsimp only at nz
    split at nz
    next ok =>
      obtain ⟨vk, -, mem, hb, hc, hd⟩ := ok
      have m := mem_of_get_at found
      have reg : v.vk = wide right := by simpa [world] using mem
      have is : c.vk = right := wide_inj (vk.symm.trans reg)
      have plain : ¬ (wide (tag 70) = wide right ∨ wide (tag 71) = wide right ∨ wide (tag 72) = wide right) := by kernel_decide
      have word (n : Word) (h : v = cellAcc n) : c.owner.b = 7#64 ∧ c.owner.c = 0#64 ∧ c.owner.d = 0#64 := by
        subst h; simp only [cellAcc, nar_wide] at hb hc hd; exact ⟨hb.symm, hc.symm, hd.symm⟩
      have owner (n : Nat) (h : n = 0 ∨ n = 1 ∨ n = 2) (k : c.key comp = wide (cellAt n)) (w : c.owner.b = 7#64 ∧ c.owner.c = 0#64 ∧ c.owner.d = 0#64) :
          c = ⟨⟨w64 n, 7#64, 0#64, 0#64⟩, right⟩ := by
        have three : comp (comp (comp Dg.zero right) Dg.zero) ⟨0#64, 7#64, 0#64, 0#64⟩ = tag 43 := by kernel_decide
        have e : comp (tag 43) ⟨tagPlain, c.owner.a, 0#64, 0#64⟩ = cellAt n := by
          have := wide_inj k
          simp only [homeOf, chain, chainFrom, List.foldl_cons, List.foldl_nil, is, w.1, w.2.1, w.2.2, three] at this
          exact this
        have known : ((tag 43, (⟨tagPlain, w64 n, 0#64, 0#64⟩ : Dg)), cellAt n) ∈ table ∧ cellAt n ≠ junk := by
          rcases h with rfl | rfl | rfl <;> kernel_decide
        have same := table_once _ (comp_mem (by rw [e]; exact known.2)) _ known.1 e
        simp only [Prod.mk.injEq, Dg.mk.injEq, true_and, and_true] at same
        obtain ⟨⟨oa, ob, oc, od⟩, ov⟩ := c
        simp only at same is w
        rw [same, is, w.1, w.2.1, w.2.2]
      simp only [world, List.mem_cons, Prod.mk.injEq, Account.vk.injEq, List.not_mem_nil, or_false] at m
      rcases m with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩
      · exact absurd (.inl (by rw [← reg, h]; rfl)) plain
      · exact absurd (.inr (.inl (by rw [← reg, h]; rfl))) plain
      · exact absurd (.inr (.inr (by rw [← reg, h]; rfl))) plain
      · rw [owner 0 (by decide) k (word _ h)]; exact .head _
      · rw [owner 1 (by decide) k (word _ h)]; exact .tail _ (.head _)
      · rw [owner 2 (by decide) k (word _ h)]; exact .tail _ (.tail _ (.head _))
    next => exact absurd rfl nz
  next => exact absurd rfl nz

def config : Config :=
  { bridged := fun a => a == native, assetOf := fun _ => native, deposits := [], empty := 0#400, names := fun _ => none
    handoverTx := fun _ _ _ => 0#400, home := fun _ _ _ _ => 0#400
    subAsset := fun _ _ => right.a, subAssetOwner := fun a => if a = right.a then some (wide venueKey, 0#64) else none }

def moves : List Movement :=
  [⟨debtCell, 0#64, 0xfffffffffffffff6#64, 0#64⟩, ⟨aliceCell, 0#64, 4#64, 0#64⟩, ⟨poolCell, 0#64, 6#64, 0#64⟩]

/-- The leg of an owner under its own key, which is what allows its cell to change. -/
def allows (m : Movement) : Discharge (Option Cell) := .leg (tag 900) m.cell.owner Dg.zero 0#64 0#64 0#64 Dg.zero Dg.zero 0#64 5#64 none

theorem once : (cells.map fun c => (c.vk.a, c.owner)).Nodup := by kernel_decide

theorem issuance : StepRightsBook.Checked config comp cells before issued := by
  obtain ⟨⟨d₀, a₀, p₀⟩, d₁, a₁, p₁⟩ := reads
  have start : Covered config comp cells before := ⟨by kernel_decide, fun _ => only _ _ _⟩
  have done_ : Covered config comp cells issued := ⟨by kernel_decide, fun _ => only _ _ _⟩
  refine .cons start ⟨tag 900, 5#64, moves, moves.map (fun m => m.claim comp (tag 900) 5#64) ++ moves.map allows, by kernel_decide, rfl, ?_, ?_, ?_, by kernel_decide⟩
    (.nil _ done_)
  · intro m hm
    exact ⟨_, _, _, _, _, _, _, List.mem_append_right _ (List.mem_map_of_mem (f := allows) hm)⟩
  · intro m hm
    simp only [moves, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨d₀, d₁⟩
    · exact ⟨a₀, a₁⟩
    · exact ⟨p₀, p₁⟩
  · have : cells.filter (fun c => c.read comp before != c.read comp issued) = cells := by
      simp [cells, d₀, a₀, p₀, d₁, a₁, p₁]
    rw [this]; exact .refl _

/-! The vault, and who comes. -/

def reader : Native Nat :=
  { signs := fun _ _ => false, vk := fun _ => tag 88, made := fun _ => false, runs := fun _ _ => none, satisfied := fun _ _ _ _ => false
    admitted := fun _ _ => false, cell := fun _ => Dg.zero, consentTo := fun _ => 0#400, carries := fun _ => none, ordered := fun _ => none
    stuck := fun _ _ _ _ _ _ => false, proves := fun _ _ => false }

/-- Ten lamports came in, one batch settled, and nobody settled another in time. -/
def vault : Vault := ⟨[(aliceKey, 10)], 1, [], root, 1, 1, 1, true, [], [], [], [], 10, []⟩

theorem reached : Reached comp asked reader (tag 90) vault :=
  .then_ 4 (.then_ 1 (.then_ 0 (.opened Dg.zero 0 1 1) (.deposit _ aliceKey 10 rfl))
    (.settle _ 1 [] root rfl (Nat.zero_le _) (Nat.le_refl _) (by decide))) (.windOut _ rfl (by decide))

theorem under : Under comp asked vault issued :=
  ⟨good, within, rooted_asked, rooted.symm, by unfold Backed; kernel_decide, by kernel_decide⟩

def ofAlice : Claim := ⟨aliceCell, 4, 4, tag 801, []⟩
def ofNote : Claim := ⟨poolCell, 6, 6, tag 802, [(2, tag 811), (2, tag 812)]⟩
def claims : List Claim := [ofAlice, ofNote]

/-- Each unit is worth a lamport, of the venue at `venueKey`, to the owner of the record that is shown. -/
def quoted (P V : List Dg) (c : Claim) : Prop := P.head? = some c.holder.owner ∧ V.head? = some venueKey ∧ c.pay = c.units

theorem held : ∀ c ∈ claims, Held comp issued quoted venueKey venueAcc c := by
  obtain ⟨_, d, a, p⟩ := reads
  intro c hc
  simp only [claims, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨⟨aliceAcc, .tail _ (.head _), by unfold quoted; kernel_decide⟩, by decide, show 0 < aliceCell.read comp issued by omega, fun _ => a.symm,
      show debtCell.read comp issued < 0 by omega⟩
  · exact ⟨⟨poolAcc, .tail _ (.tail _ (.head _)), by unfold quoted; kernel_decide⟩, by decide, show 0 < poolCell.read comp issued by omega, nofun,
      show debtCell.read comp issued < 0 by omega⟩

/-- **The premises of `at_freeze` hold of this ledger and this vault**, so both claims are covered. -/
theorem covered : CoveredBy comp issued venueKey venueAcc ⟨vault, fun _ => 0, [], fun _ => 0⟩ claims := by
  obtain ⟨⟨d₀, a₀, p₀⟩, d, a, p⟩ := reads
  have home : isHomeSubAsset config (wide venueKey) right.a = true ∧ net (balances comp before cells) right.a = 0 := by kernel_decide
  have issuers : Issuers cells := by unfold Issuers; kernel_decide
  refine at_freeze sound reached rfl under issuance issuers once rfl (fun c hc => ?_) (fun i => ?_) (worth := fun _ q => q)
    (fun _ _ _ => Nat.le_refl _) (kinds := [right]) (List.pairwise_singleton _ _) (fun c hc => ?_) ?_ (by kernel_decide) ⟨rfl, fun _ _ => rfl⟩
  · simp only [claims, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨by decide, home⟩
  · by_cases x : i = aliceCell
    · subst x; rw [a]; kernel_decide
    · by_cases y : i = poolCell
      · subst y; rw [p]; kernel_decide
      · simp [heldUnits, claims, ofAlice, ofNote, x, y]
  · simp only [claims, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact ⟨.head _, Nat.le_refl _⟩
  · show ([(debtCell.read comp issued).natAbs] : List Nat).sum ≤ _
    rw [d]; decide

/-- Both are paid, whoever comes first, and the vault is empty then. -/
theorem both_paid : ∀ ds, claims.Perm ds → ∃ y, Redeemed comp asked quoted venueKey ⟨vault, fun _ => 0, [], fun _ => 0⟩ ds y ∧
    y.vault.lamports = 0 ∧ y.received (tag 801) = 4 ∧ y.received (tag 802) = 6 ∧
    y.burnt aliceCell = 4 ∧ y.burnt poolCell = 6 ∧ y.burnt debtCell = 10 := fun ds order => by
  obtain ⟨y, run, l, r, b⟩ := all_paid sound (.head _) order under held covered
  have t : total claims = 10 ∧ dueTo claims (tag 801) = 4 ∧ dueTo claims (tag 802) = 6 ∧ unitsAt venueKey claims aliceCell = 4 ∧
      unitsAt venueKey claims poolCell = 6 ∧ unitsAt venueKey claims debtCell = 10 := by kernel_decide
  refine ⟨y, run, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [t.1] at l; have : vault.lamports = 10 := rfl; dsimp only at l; omega
  · rw [r, t.2.1]
  · rw [r, t.2.2.1]
  · rw [b, t.2.2.2.1]
  · rw [b, t.2.2.2.2.1]
  · rw [b, t.2.2.2.2.2]

/-- The account's balance is not paid again, at any price and to nobody, whatever the vault paid since. -/
theorem not_twice {y : Frozen} (same : y.vault.root = vault.root ∧ y.vault.deposits = vault.deposits ∧ y.vault.inbox = vault.inbox ∧ y.vault.exits = vault.exits)
    (later : 4 ≤ y.burnt aliceCell) {auth : List Dg → List Dg → Claim → Prop} {h : Dg} {c : Claim} (cell : c.holder = aliceCell) :
    ¬ Redeem comp asked auth h y c := by
  refine spent_cell sound (s := issued) ⟨good, within, rooted_asked, same.1.trans rooted.symm, under.backed, ?_⟩ ?_
  · unfold Vault.taken; rw [same.2.1, same.2.2.1, same.2.2.2]; exact under.vault
  · rw [cell, reads.2.2.1]; omega

#assert_std_axioms sound tower lift account_tree rooted good within only issuance reached under held covered both_paid not_twice

end Example

end PanZk.Zkvm.SolanaSquared.Book.StepWindOut

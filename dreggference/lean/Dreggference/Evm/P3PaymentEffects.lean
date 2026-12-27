-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.DreggFiVaultHelpers
import Dsig.Tooth

/-!
Native ETH effects of NativePayment.atomicWithExit. One vault and one scope.
The model begins after ABI decoding. The router must authenticate the exact
original statement, including the recipient, before translating the cash
slots. The vault must implement the guards and atomic updates below. These
are semantic interfaces, not consequences of compiler refinement.

The tree records commitments in insertion order. Historic roots survive
unrelated writes. `received` counts successful ETH transfers by this vault,
independently of subsequent recipient activity, gas spending or other income.
-/
namespace Dreggference.Evm.P3PaymentEffects
set_option autoImplicit false

abbrev Hash := BitVec 256
abbrev Address := BitVec 160

/-- Standard native-asset note. Asset and application tag are both zero. -/
structure Note where
  amount : BitVec 128
  owner : Hash
  salt : BitVec 192

def emptyNote : Note := ⟨0, 0, 0⟩

structure Scheme where
  scope : Hash
  root : List Hash → Hash
  commit : Note → Hash
  owner : Hash → Hash → Hash
  nf : Hash → Hash → Nat → Hash → Hash
  memberAt : Hash → Nat → Hash → Prop
  emptyMemo : Hash

structure Statement where
  scope : Hash
  root : Hash
  nf0 : Hash
  nf1 : Hash
  out0 : Hash
  out1 : Hash
  out2 : Hash
  amount : BitVec 128
  recipient : Address
  memo : Hash

def Statement.insertions (p : Statement) :=
  [p.out0, p.out1, p.out2].filter (· != 0)

/-- Only after checkEmpty and verification against all three original
commitments. This is the statement authorized by emitCash. -/
def Statement.omitEmpty (p : Statement) : Statement :=
  { p with out0 := 0, out1 := 0, out2 := 0 }

structure Vault where
  tree : List Hash
  current : Hash
  known : List Hash
  spent : List Hash
  liability : Nat
  received : Address → Nat

def publish (c : Scheme) (s : Vault) : Vault :=
  { s with current := c.root s.tree, known := c.root s.tree :: s.known }

abbrev Fresh (s : Vault) (p : Statement) :=
  p.nf0 ≠ 0 ∧ p.nf1 ≠ 0 ∧ p.nf0 ≠ p.nf1 ∧ p.nf0 ∉ s.spent ∧ p.nf1 ∉ s.spent

/-- The external call predicate includes funds, gas and destination acceptance.
Verification and callback authentication are separate from these live guards. -/
def applySpend (s : Vault) (p : Statement) (callOK : Bool) : Option Vault :=
  if p.root ∈ s.known ∧ Fresh s p ∧
      (s.tree ++ p.insertions).length ≤ vaultMaxLeaves ∧
      p.amount.toNat ≤ s.liability ∧ (p.amount = 0 ∨ callOK = true) then
    some { s with
      tree := s.tree ++ p.insertions
      spent := p.nf0 :: p.nf1 :: s.spent
      liability := s.liability - p.amount.toNat
      received := fun a =>
        if a = p.recipient then s.received a + p.amount.toNat else s.received a }
  else none

/-- The private transfer subcase of delivered with atomic publication.
`verified` includes authentication of the encrypted delivery digest. -/
def deliver (c : Scheme) (verified : Statement → Bool) (s : Vault) (p : Statement) :=
  if p.scope = c.scope ∧ p.amount = 0 ∧ verified p = true then
    (applySpend s p false).map (publish c)
  else none

def cash (c : Scheme) (verified : Statement → Bool) (s : Vault) (p : Statement)
    (callOK : Bool) :=
  if p.scope = c.scope ∧ p.amount ≠ 0 ∧ p.recipient ≠ 0 ∧ p.memo = c.emptyMemo ∧
      p.out0 = c.commit emptyNote ∧ p.out1 = c.commit emptyNote ∧
      p.out2 = c.commit emptyNote ∧ verified p = true then
    applySpend s p.omitEmpty callOK
  else none

/-- Minimal interference contract. No promise of continued liquidity,
freshness, the same current root, or unchanged recipient balances. -/
structure Extends (s t : Vault) : Prop where
  append : ∃ more, t.tree = s.tree ++ more
  roots : s.known ⊆ t.known
  burns : s.spent ⊆ t.spent

theorem Extends.refl (s : Vault) : Extends s s :=
  ⟨⟨[], by simp⟩, fun _ h => h, fun _ h => h⟩

theorem Extends.trans {s t u : Vault} (h : Extends s t) (k : Extends t u) : Extends s u := by
  obtain ⟨a, ha⟩ := h.append
  obtain ⟨b, hb⟩ := k.append
  exact ⟨⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩,
    fun _ m => k.roots (h.roots m), fun _ m => k.burns (h.burns m)⟩

theorem publish_extends (c : Scheme) (s : Vault) : Extends s (publish c s) :=
  ⟨⟨[], by simp [publish]⟩, fun _ m => List.mem_cons_of_mem _ m, fun _ m => m⟩

theorem spend_extends {s t : Vault} {p : Statement} {ok : Bool}
    (h : applySpend s p ok = some t) : Extends s t := by
  unfold applySpend at h
  split at h
  · cases h
    exact ⟨⟨_, rfl⟩, fun _ m => m,
      fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)⟩
  · contradiction

/-- State change of a successful ETH deposit with publication. -/
def deposit (c : Scheme) (s : Vault) (leaf : Hash) (wei : Nat) :=
  publish c { s with tree := s.tree ++ [leaf], liability := s.liability + wei }

theorem funded_publish (c : Scheme) (s : Vault) (leaf : Hash) (wei : Nat) :
    Extends s (deposit c s leaf wei) :=
  ⟨⟨[leaf], rfl⟩, fun _ m => List.mem_cons_of_mem _ m, fun _ m => m⟩

structure Delivered (c : Scheme) (s t : Vault) (p : Statement) : Prop where
  append : t.tree = s.tree ++ p.insertions
  root : t.current = c.root t.tree
  known : t.current ∈ t.known
  burns : t.spent = p.nf0 :: p.nf1 :: s.spent
  liability : t.liability = s.liability
  credit : t.received = s.received
  extendsVault : Extends s t

theorem delivered {c : Scheme} {s t : Vault} {p : Statement} {verify : Statement → Bool}
    (h : deliver c verify s p = some t) : Delivered c s t p := by
  unfold deliver at h
  split at h
  · rename_i ok
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    have ext := (spend_extends hv).trans (publish_extends c v)
    unfold applySpend at hv
    split at hv
    · cases hv
      exact ⟨rfl, rfl, List.mem_cons_self, rfl, by simp [publish, ok.2.1],
        by funext a; simp [publish, ok.2.1], ext⟩
    · contradiction
  · contradiction

/-- A wallet selects a particular inserted position. Earlier deposits or
other outputs may have exactly the same commitment. -/
structure Receipt where
  before : List Hash
  after : List Hash
  note : Note
  key : Hash
  guardian : Hash

def Receipt.index (r : Receipt) (s : Vault) := s.tree.length + r.before.length

def Receipt.burn (r : Receipt) (c : Scheme) (s : Vault) :=
  c.nf r.key (c.commit r.note) (r.index s) c.scope

structure Recovered (c : Scheme) (p : Statement) (r : Receipt) : Prop where
  slotMatch : p.insertions = r.before ++ c.commit r.note :: r.after
  owned : r.note.owner = c.owner r.key r.guardian

theorem position {c : Scheme} {s t u : Vault} {p : Statement} {r : Receipt}
    (d : Delivered c s t p) (wallet : Recovered c p r) (h : Extends t u) :
    t.tree[r.index s]? = some (c.commit r.note) ∧
    u.tree[r.index s]? = some (c.commit r.note) ∧ t.current ∈ u.known := by
  obtain ⟨more, hm⟩ := h.append
  have eq : t.tree = (s.tree ++ r.before) ++ c.commit r.note :: r.after := by
    rw [d.append, wallet.slotMatch, List.append_assoc]
  have idx : r.index s = (s.tree ++ r.before).length := by simp [Receipt.index]
  refine ⟨?_, ?_, h.roots d.known⟩
  · rw [eq, idx, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · rw [hm, eq, List.append_assoc, idx, List.getElem?_append_right (Nat.le_refl _)]
    simp

/-- Relevant projection of one-real-input S03, or of ExitP with its three
fixed empty outputs. The dummy contributes zero. Membership of the dummy
is deliberately absent. -/
structure Witness where
  key : Hash
  guardian : Hash
  index : Nat
  inputNote : Note
  out0 : Note
  out1 : Note
  out2 : Note

structure Opens (c : Scheme) (x : Statement) (w : Witness) : Prop where
  owned : w.inputNote.owner = c.owner w.key w.guardian
  member : c.memberAt x.root w.index (c.commit w.inputNote)
  nf : x.nf0 = c.nf w.key (c.commit w.inputNote) w.index x.scope
  first : x.out0 = c.commit w.out0
  second : x.out1 = c.commit w.out1
  third : x.out2 = c.commit w.out2
  balance : w.inputNote.amount.toNat =
    w.out0.amount.toNat + w.out1.amount.toNat + w.out2.amount.toNat + x.amount.toNat

/-- Local binding only on the two openings in this run, the three output
comparisons and one historical path. In particular no global injection
from arbitrarily long inputs to 256 bits is postulated. -/
structure Binding (c : Scheme) (s t : Vault) (r : Receipt) (w : Witness) : Prop where
  nullifier : c.nf w.key (c.commit w.inputNote) w.index c.scope = r.burn c s →
    w.key = r.key ∧ w.index = r.index s
  path : c.memberAt (c.root t.tree) w.index (c.commit w.inputNote) →
    t.tree[w.index]? = some (c.commit w.inputNote)
  note : c.commit w.inputNote = c.commit r.note → w.inputNote = r.note
  empty : ∀ n ∈ [w.out0, w.out1, w.out2], c.commit n = c.commit emptyNote → n = emptyNote

structure CashCheck (c : Scheme) (verify : Statement → Bool) (x : Statement) : Prop where
  scope : x.scope = c.scope
  positive : x.amount ≠ 0
  destination : x.recipient ≠ 0
  memo : x.memo = c.emptyMemo
  first : x.out0 = c.commit emptyNote
  second : x.out1 = c.commit emptyNote
  third : x.out2 = c.commit emptyNote
  verified : verify x = true

/-- The amount comes from conservation and commitment binding. Comparing
a statement's payout to a wallet balance is unnecessary. -/
theorem authentic {c : Scheme} {s t : Vault} {p x : Statement} {r : Receipt}
    {w : Witness} {verify : Statement → Bool}
    (d : Delivered c s t p) (wallet : Recovered c p r)
    (root : x.root = t.current) (nf : x.nf0 = r.burn c s)
    (check : CashCheck c verify x) (op : Opens c x w) (bind : Binding c s t r w) :
    w.key = r.key ∧ w.index = r.index s ∧ w.inputNote = r.note ∧
    x.amount.toNat = r.note.amount.toNat := by
  have hn := op.nf
  rw [check.scope, nf] at hn
  obtain ⟨hk, hi⟩ := bind.nullifier hn.symm
  have hm := op.member
  rw [root, d.root] at hm
  have hit := bind.path hm
  rw [hi, (position d wallet (Extends.refl t)).1] at hit
  have note := bind.note (Option.some.inj hit.symm)
  have a := bind.empty w.out0 (by simp) (op.first.symm.trans check.first)
  have b := bind.empty w.out1 (by simp) (op.second.symm.trans check.second)
  have e := bind.empty w.out2 (by simp) (op.third.symm.trans check.third)
  refine ⟨hk, hi, note, ?_⟩
  simpa [note, a, b, e, emptyNote] using op.balance.symm

/-- Neither switching verifier nor changing the dummy, destination, amount,
root, outputs or input ordering can spend a recorded burn. -/
theorem replay {s t : Vault} {a : Hash} (burn : a ∈ s.spent) (h : Extends s t)
    (p : Statement) (ok : Bool) (reuse : p.nf0 = a ∨ p.nf1 = a) :
    applySpend t p ok = none := by
  have m := h.burns burn
  rcases reuse with e | e <;> simp [applySpend, Fresh, e, m]

structure Paid (s t : Vault) (x : Statement) (a : Address) (wei : Nat) : Prop where
  liability : t.liability + wei = s.liability
  credit : t.received a = s.received a + wei
  others : ∀ b, b ≠ a → t.received b = s.received b
  tree : t.tree = s.tree
  root : t.current = s.current
  history : t.known = s.known
  burns : t.spent = x.nf0 :: x.nf1 :: s.spent
  irreversible : ∀ u, Extends t u → ∀ p : Statement, ∀ ok : Bool,
    p.nf0 = x.nf0 ∨ p.nf1 = x.nf0 → applySpend u p ok = none

theorem cash_ready {c : Scheme} {verify : Statement → Bool} {s : Vault}
    {x : Statement} (check : CashCheck c verify x)
    (known : x.root ∈ s.known) (fresh : Fresh s x)
    (capacity : s.tree.length ≤ vaultMaxLeaves) (funds : x.amount.toNat ≤ s.liability) :
    ∃ t, cash c verify s x true = some t ∧ Paid s t x x.recipient x.amount.toNat := by
  have noLeaves : x.omitEmpty.insertions = [] := by simp [Statement.insertions, Statement.omitEmpty]
  unfold cash
  rw [ite_eq_left ⟨check.scope, check.positive, check.destination, check.memo, check.first,
    check.second, check.third, check.verified⟩, applySpend, noLeaves, List.append_nil,
    ite_eq_left ⟨known, fresh, capacity, funds, Or.inr rfl⟩]
  refine ⟨_, rfl, Nat.sub_add_cancel funds, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · simp [Statement.omitEmpty]
  · intro y hy
    simp [Statement.omitEmpty, hy]
  · intro u h p ok reuse
    exact replay List.mem_cons_self h p ok reuse

/-- A failing ETH call cannot consume even the dummy. -/
theorem reverted (c : Scheme) (verify : Statement → Bool) (s : Vault) (x : Statement) :
    cash c verify s x false = none := by
  unfold cash
  split
  · rename_i h
    unfold applySpend
    split
    · rename_i live
      obtain ⟨_, _, _, _, payout⟩ := live
      exact False.elim (h.2.1 (payout.resolve_right (by decide)))
    · rfl
  · rfl

/-- A wallet with a recovered credential and a proof for its chosen full
address may redeem after further publications. The caller supplies the
live guards and a successful external call. The verifier premise concerns
the specific one-real-input proof, not all possible S03 payments. -/
theorem settlement {c : Scheme} {sender receiver : Statement → Bool}
    {s t u : Vault} {p x : Statement} {r : Receipt} {w : Witness} {a : Address}
    (send : deliver c sender s p = some t)
    (wallet : Recovered c p r) (history : Extends t u)
    (root : x.root = t.current) (nf : x.nf0 = r.burn c s)
    (approved : x.recipient = a) (check : CashCheck c receiver x)
    (sound : receiver x = true → Opens c x w) (bind : Binding c s t r w)
    (fresh : Fresh u x) (capacity : u.tree.length ≤ vaultMaxLeaves)
    (funds : r.note.amount.toNat ≤ u.liability) :
    Delivered c s t p ∧
    t.tree[r.index s]? = some (c.commit r.note) ∧
    u.tree[r.index s]? = some (c.commit r.note) ∧ x.root ∈ u.known ∧
    w.key = r.key ∧ w.index = r.index s ∧ w.inputNote = r.note ∧
    x.amount.toNat = r.note.amount.toNat ∧
    ∃ v, cash c receiver u x true = some v ∧ Paid u v x a r.note.amount.toNat := by
  have d := delivered send
  obtain ⟨old, now, known⟩ := position d wallet history
  rw [← root] at known
  obtain ⟨key, idx, note, amount⟩ := authentic d wallet root nf check (sound check.verified) bind
  obtain ⟨v, success, effects⟩ :=
    cash_ready check known fresh capacity (amount ▸ funds)
  rw [approved, amount] at effects
  exact ⟨d, old, now, known, key, idx, note, amount, v, success, effects⟩

/-- A second cash attempt may present a different verifier, e.g. S03 after
ExitP or vice versa, and an independently randomized dummy. -/
theorem cash_replay {c : Scheme} {s t u : Vault} {x : Statement} {a : Address} {wei : Nat}
    (paid : Paid s t x a wei) (h : Extends t u) (other : Statement → Bool)
    (q : Statement) (reuse : q.nf0 = x.nf0 ∨ q.nf1 = x.nf0) (ok : Bool) :
    cash c other u q ok = none := by
  unfold cash
  split
  · exact paid.irreversible u h q.omitEmpty ok reuse
  · rfl

theorem delivery_replay {c : Scheme} {s t u : Vault} {x : Statement} {a : Address} {wei : Nat}
    (paid : Paid s t x a wei) (h : Extends t u) (other : Statement → Bool)
    (q : Statement) (reuse : q.nf0 = x.nf0 ∨ q.nf1 = x.nf0) :
    deliver c other u q = none := by
  unfold deliver
  split
  · rw [paid.irreversible u h q false reuse]
    rfl
  · rfl

/-- The pre-send nullifier check must also exclude both inputs of the
sender. The later deposit cannot invalidate either check. -/
def DisjointInputs (x p : Statement) :=
  x.nf0 ≠ p.nf0 ∧ x.nf0 ≠ p.nf1 ∧ x.nf1 ≠ p.nf0 ∧ x.nf1 ≠ p.nf1

/-- The actual spent list after delivery characterizes the wallet's two
pre-send checks. A publication or deposit leaves this list unchanged. -/
theorem fresh_after_delivery {c : Scheme} {s t : Vault} {p : Statement}
    (d : Delivered c s t p) (x : Statement) :
    Fresh t x ↔ Fresh s x ∧ DisjointInputs x p := by
  simp only [Fresh, d.burns, List.mem_cons, not_or, DisjointInputs]
  constructor
  · rintro ⟨z, z', ne, ⟨aa, ab, fa⟩, ba, bb, fb⟩
    exact ⟨⟨z, z', ne, fa, fb⟩, aa, ab, ba, bb⟩
  · rintro ⟨⟨z, z', ne, fa, fb⟩, aa, ab, ba, bb⟩
    exact ⟨z, z', ne, ⟨aa, ab, fa⟩, ba, bb, fb⟩

/-- A successful spend after delivery cannot reuse either input, including
the dummy. This follows from the live guard even with intervening deposits. -/
theorem spend_after_delivery {c : Scheme} {s t u v : Vault} {p x : Statement} {ok : Bool}
    (d : Delivered c s t p) (h : Extends t u) (spent : applySpend u x ok = some v) :
    Fresh s x ∧ DisjointInputs x p := by
  unfold applySpend at spent
  split at spent
  · next live =>
    obtain ⟨z, z', ne, a, b⟩ := live.2.1
    exact (fresh_after_delivery d x).mp
      ⟨z, z', ne, fun m => a (h.burns m), fun m => b (h.burns m)⟩
  · contradiction

/-- Funding pattern from pool5-exit-funded. The original reserve covers
the note and some remaining liability. A new deposit changes the published
prefix before the exit. No liquidity, freshness or root hypothesis on
the intermediate vault is needed. -/
theorem after_deposit {c : Scheme} {sender receiver : Statement → Bool}
    {s t : Vault} {p x : Statement} {r : Receipt} {w : Witness} {a : Address}
    {remaining : Nat} (leaf : Hash) (extra : Nat)
    (send : deliver c sender s p = some t)
    (wallet : Recovered c p r) (root : x.root = t.current) (nf : x.nf0 = r.burn c s)
    (approved : x.recipient = a) (check : CashCheck c receiver x)
    (sound : receiver x = true → Opens c x w) (bind : Binding c s t r w)
    (fresh : Fresh s x) (apart : DisjointInputs x p)
    (capacity : s.tree.length + 4 ≤ vaultMaxLeaves)
    (reserve : s.liability = r.note.amount.toNat + remaining) :
    let u := deposit c t leaf extra
    x.root ∈ u.known ∧ u.tree[r.index s]? = some (c.commit r.note) ∧
    ∃ v, cash c receiver u x true = some v ∧ Paid u v x a r.note.amount.toNat ∧
      v.liability = remaining + extra ∧
      v.received a = s.received a + r.note.amount.toNat := by
  let u := deposit c t leaf extra
  have d := delivered send
  have live : Fresh u x := (fresh_after_delivery d x).mpr ⟨fresh, apart⟩
  have size : u.tree.length ≤ vaultMaxLeaves := by
    have len : p.insertions.length ≤ 3 := List.length_filter_le _ _
    simp only [u, deposit, publish, d.append, List.length_append, List.length_singleton]
    omega
  have funds : u.liability = r.note.amount.toNat + remaining + extra := by
    simp only [u, deposit, publish, d.liability, reserve]
  obtain ⟨_, _, membership, known, _, _, _, _, v, success, paid⟩ :=
    settlement send wallet (funded_publish c t leaf extra) root nf approved check sound bind
      live size (show r.note.amount.toNat ≤ u.liability by omega)
  refine ⟨known, membership, v, success, paid, ?_, ?_⟩
  · have h : v.liability + r.note.amount.toNat = u.liability := paid.liability
    omega
  · rw [paid.credit]
    change t.received a + _ = _
    rw [d.credit]

/-- Local acceptance scenario. Numeric premises are the reserve before
delivery and the value in the recovered opening. Neither the amount in
the exit statement nor the final reserve is taken from a receipt. -/
theorem funded_example {c : Scheme} {sender receiver : Statement → Bool}
    {s t : Vault} {p x : Statement} {r : Receipt} {w : Witness} {a : Address}
    (leaf : Hash) (send : deliver c sender s p = some t)
    (wallet : Recovered c p r) (root : x.root = t.current) (nf : x.nf0 = r.burn c s)
    (approved : x.recipient = a) (check : CashCheck c receiver x)
    (sound : receiver x = true → Opens c x w) (bind : Binding c s t r w)
    (fresh : Fresh s x) (apart : DisjointInputs x p)
    (capacity : s.tree.length + 4 ≤ vaultMaxLeaves)
    (reserve : s.liability = 1003) (value : r.note.amount.toNat = 739) :
    let u := deposit c t leaf 7
    ∃ v, cash c receiver u x true = some v ∧ Paid u v x a 739 ∧
      v.liability = 271 ∧ v.received a = s.received a + 739 := by
  obtain ⟨_, _, v, success, paid, balance, credit⟩ :=
    after_deposit (remaining := 264) leaf 7 send wallet root nf approved check sound bind
      fresh apart capacity (by omega)
  rw [value] at paid credit
  exact ⟨v, success, paid, balance, credit⟩

#assert_std_axioms fresh_after_delivery spend_after_delivery after_deposit

end Dreggference.Evm.P3PaymentEffects
#print axioms Dreggference.Evm.P3PaymentEffects.settlement
#print axioms Dreggference.Evm.P3PaymentEffects.cash_replay
#print axioms Dreggference.Evm.P3PaymentEffects.reverted
#print axioms Dreggference.Evm.P3PaymentEffects.after_deposit
#print axioms Dreggference.Evm.P3PaymentEffects.funded_example

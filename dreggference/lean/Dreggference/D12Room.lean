-- SPDX-License-Identifier: Apache-2.0 OR MIT
/-!
# Scalar decisions of the local D12 ledger

Three decisions of dreggfi_router are made here and nowhere else: whether
an append to the ledger is admitted, whether a checkpoint has room, and
whether a private purchase from a note is admitted. dreggference-sdk/build.rs
builds this module's C with Lake (`Dreggference.D12Room:c`) and links
`step64`, `room64`, `split64` and `onward64`. The Rust has no copy of any of
these rules, and its three size limits are printed from `leaves`, `markers`
and `memos` by the `d12-room-rust` executable in the same build.

The theorems relate each exported machine-word function to its statement
over natural numbers. They say nothing about how the host counts leaves,
markers, frames and tickets, or about what a note is worth. Those remain
the host's and the spend proof's.

This file imports nothing, so its C needs no other module and no Lean
runtime, natively or in the on-chain program.
-/
namespace Dreggference.D12Room
set_option autoImplicit false

/-- Sizes one checkpoint may reach. -/
def leaves : Nat := 8192
def markers : Nat := 16384
def memos : Nat := 2048

/-- What one three-output spend appends. A cash-out publishes no frame. -/
def spendLeaves : Nat := 3
def spendMarkers : Nat := 2
def spendFrames : Nat := 2

/-- Every outstanding ticket keeps one whole private spend available. -/
def room (l n m t : Nat) : Prop :=
  l ≤ leaves ∧ n ≤ markers ∧ m ≤ memos ∧
  t ≤ (memos - m) / spendFrames ∧ t ≤ (leaves - l) / spendLeaves ∧
  t ≤ (markers - n) / spendMarkers

instance (l n m t : Nat) : Decidable (room l n m t) := by
  unfold room; infer_instance

/-- The linked decision. No difference is taken before its bound holds. -/
@[export dww_d12_room]
def room64 (l n m t : UInt64) : UInt8 :=
  if l ≤ 8192 then
    if n ≤ 16384 then
      if m ≤ 2048 then
        if t ≤ (2048 - m) / 2 ∧ t ≤ (8192 - l) / 3 ∧ t ≤ (16384 - n) / 2 then 1 else 0
      else 0
    else 0
  else 0

theorem room64_iff (l n m t : UInt64) :
    room64 l n m t = 1 ↔ room l.toNat n.toNat m.toNat t.toNat := by
  unfold room64 room leaves markers memos spendLeaves spendMarkers spendFrames
  split
  · rename_i hl
    split
    · rename_i hn
      split
      · rename_i hm
        have l' := UInt64.le_iff_toNat_le.mp hl
        have n' := UInt64.le_iff_toNat_le.mp hn
        have m' := UInt64.le_iff_toNat_le.mp hm
        simp only [UInt64.le_iff_toNat_le, UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ hl,
          UInt64.toNat_sub_of_le _ _ hn, UInt64.toNat_sub_of_le _ _ hm] at *
        split <;> simp_all
      · rename_i hm
        have m' := mt UInt64.le_iff_toNat_le.mpr hm
        simp at m' ⊢
        omega
    · rename_i hn
      have n' := mt UInt64.le_iff_toNat_le.mpr hn
      simp at n' ⊢
      omega
  · rename_i hl
    have l' := mt UInt64.le_iff_toNat_le.mpr hl
    simp at l' ⊢
    omega

/-- Using a ticket privately takes exactly what the ticket held. -/
theorem consume_ticket (l n m t : Nat) :
    room l n m (t + 1) ↔
      room (l + spendLeaves) (n + spendMarkers) (m + spendFrames) t := by
  unfold room leaves markers memos spendLeaves spendMarkers spendFrames
  omega

/-- A held ticket can still be used either way: a cash-out, which
publishes no frame, or a private payment. -/
theorem cash_or_private {l n m t : Nat} (before : room l n m (t + 1)) :
    room (l + spendLeaves) (n + spendMarkers) m t ∧
    room (l + spendLeaves) (n + spendMarkers) (m + spendFrames) t := by
  refine ⟨?_, (consume_ticket l n m t).mp before⟩
  unfold room leaves markers memos spendLeaves spendMarkers spendFrames at *
  omega

/-- A purchase pays a positive amount and leaves positive change. -/
def Payable (balance amount : Nat) : Prop := 0 < amount ∧ amount < balance

/-- An agent's purchase also stays within its cap, a 24-bit Bushel debit. -/
def Admitted (balance amount cap : Nat) : Prop :=
  Payable balance amount ∧ amount ≤ cap ∧ cap < 16777216

instance (balance amount : Nat) : Decidable (Payable balance amount) := by
  unfold Payable; infer_instance
instance (balance amount cap : Nat) : Decidable (Admitted balance amount cap) := by
  unfold Admitted; infer_instance

/-- The payer's change, or zero when the split is refused. -/
@[export dww_d12_split]
def split64 (balance amount : UInt64) : UInt64 :=
  if 0 < amount ∧ amount < balance then balance - amount else 0

/-- The payer's change under an agent cap, or zero when refused. -/
@[export dww_d12_onward]
def onward64 (balance amount cap : UInt64) : UInt64 :=
  if amount ≤ cap ∧ cap < 16777216 then split64 balance amount else 0

theorem split64_iff (balance amount : UInt64) :
    split64 balance amount ≠ 0 ↔ Payable balance.toNat amount.toNat := by
  unfold split64 Payable
  split
  · rename_i h
    have lt := UInt64.lt_iff_toNat_lt.mp h.2
    have pos := UInt64.lt_iff_toNat_lt.mp h.1
    have sub := UInt64.toNat_sub_of_le balance amount (UInt64.le_of_lt h.2)
    have ne : balance - amount ≠ 0 := by
      intro z
      have := congrArg UInt64.toNat z
      simp [sub] at this
      omega
    simp at pos
    exact ⟨fun _ => ⟨pos, lt⟩, fun _ => ne⟩
  · rename_i h
    simp only [ne_eq, not_true_eq_false, false_iff]
    intro s
    exact h ⟨UInt64.lt_iff_toNat_lt.mpr (by simpa using s.1), UInt64.lt_iff_toNat_lt.mpr s.2⟩

/-- Payment and change are the whole note. -/
theorem split64_sum {balance amount : UInt64} (ok : split64 balance amount ≠ 0) :
    amount.toNat + (split64 balance amount).toNat = balance.toNat := by
  have s := (split64_iff balance amount).mp ok
  have lt : amount < balance := UInt64.lt_iff_toNat_lt.mpr s.2
  have pos : 0 < amount := UInt64.lt_iff_toNat_lt.mpr (by simpa using s.1)
  simp only [split64, pos, lt, and_self, ↓reduceIte,
    UInt64.toNat_sub_of_le balance amount (UInt64.le_of_lt lt)]
  have below : amount.toNat < balance.toNat := s.2
  omega

theorem onward64_iff (balance amount cap : UInt64) :
    onward64 balance amount cap ≠ 0 ↔ Admitted balance.toNat amount.toNat cap.toNat := by
  unfold onward64 Admitted
  split
  · rename_i h
    have le := UInt64.le_iff_toNat_le.mp h.1
    have lt := UInt64.lt_iff_toNat_lt.mp h.2
    simp at lt
    simp [split64_iff, le, lt]
  · rename_i h
    simp only [ne_eq, not_true_eq_false, false_iff]
    intro a
    exact h ⟨UInt64.le_iff_toNat_le.mpr a.2.1, UInt64.lt_iff_toNat_lt.mpr (by simpa using a.2.2)⟩

/-- An admitted purchase returns the change of its split. -/
theorem onward64_eq {balance amount cap : UInt64} (ok : onward64 balance amount cap ≠ 0) :
    onward64 balance amount cap = split64 balance amount := by
  unfold onward64 at ok ⊢
  split <;> simp_all

/-! ## Admission of one append

A credit and a debit (a spend or a PayWord collection) are decided by the
two functions below, which `admit` combines. The host supplies the facts
that need its sets: whether the statement's scope is this pool's, whether
its root is in the recent or checkpoint ring, and whether the burned
nullifiers are nonzero, distinct and unspent, and the output commitments
nonzero. The arithmetic and the order of the checks are decided here. Zero
admits; any other value names the first failing check, and the Rust maps
each value to one error:

* 1 a zero credit, 2 another pool's scope, 3 an unknown root,
* 4 a zero nullifier, 5 a repeated nullifier, 6 a spent nullifier,
* 7 a full tree, 8 a vault below the debit, 9 a zero output commitment,
* 10 a vault balance past `2^64 - 1`. -/

/-- A credit of `amount` into `n` new leaves of an asset holding `bal`. -/
def creditCode (leaves cap n bal amount : Nat) : Nat :=
  if amount = 0 then 1
  else if cap < leaves + n then 7
  else if 2 ^ 64 ≤ bal + amount then 10
  else 0

/-- Burn nullifiers, append `n` leaves and pay `amount` out of `bal`. -/
def debitCode (scope root nonzero distinct unspent cms : Bool)
    (leaves cap n bal amount : Nat) : Nat :=
  if !scope then 2
  else if !root then 3
  else if !nonzero then 4
  else if !distinct then 5
  else if !unspent then 6
  else if bal < amount then 8
  else if cap < leaves + n then 7
  else if !cms then 9
  else 0

theorem creditCode_eq_zero {leaves cap n bal amount : Nat} :
    creditCode leaves cap n bal amount = 0 ↔
      0 < amount ∧ leaves + n ≤ cap ∧ bal + amount < 2 ^ 64 := by
  unfold creditCode
  by_cases h1 : amount = 0 <;> by_cases h2 : cap < leaves + n <;>
    by_cases h3 : 2 ^ 64 ≤ bal + amount <;> simp [h1, h2, h3] <;> omega

theorem debitCode_eq_zero {scope root nonzero distinct unspent cms : Bool}
    {leaves cap n bal amount : Nat} :
    debitCode scope root nonzero distinct unspent cms leaves cap n bal amount = 0 ↔
      scope ∧ root ∧ nonzero ∧ distinct ∧ unspent ∧ amount ≤ bal ∧
        leaves + n ≤ cap ∧ cms := by
  unfold debitCode
  by_cases h1 : bal < amount <;> by_cases h2 : cap < leaves + n <;>
    cases scope <;> cases root <;> cases nonzero <;> cases distinct <;> cases unspent <;>
    cases cms <;> simp [h1, h2] <;> omega

private theorem full64 (leaves cap n : UInt64) :
    (cap < n ∨ cap - n < leaves) ↔ cap.toNat < leaves.toNat + n.toNat := by
  by_cases h : cap < n
  · have := UInt64.lt_iff_toNat_lt.mp h
    simp only [h, true_or, true_iff]
    omega
  · have le : n ≤ cap := UInt64.le_iff_toNat_le.mpr (by
      have := mt UInt64.lt_iff_toNat_lt.mpr h
      omega)
    have := UInt64.le_iff_toNat_le.mp le
    simp only [h, false_or, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le cap n le]
    omega

/-- The positions an append may use on a tree of `cap` positions when `t`
tickets remain outstanding after it: each ticket keeps one three-leaf spend.
The on-chain program, which has no checkpoint, passes this as the capacity
of `step64`. -/
@[export dww_d12_reserved]
def reserved64 (cap t : UInt64) : UInt64 :=
  if t ≤ cap / 3 then cap - 3 * t else 0

theorem reserved64_eq (cap t : UInt64) :
    (reserved64 cap t).toNat = cap.toNat - spendLeaves * t.toNat := by
  unfold reserved64 spendLeaves
  have hc := cap.toNat_lt
  split
  · rename_i h
    have h' := UInt64.le_iff_toNat_le.mp h
    rw [UInt64.toNat_div] at h'
    have three : (3 : UInt64).toNat = 3 := rfl
    rw [three] at h'
    have le : 3 * t ≤ cap := UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_mul, three, Nat.mod_eq_of_lt (by omega)]
      omega)
    rw [UInt64.toNat_sub_of_le _ _ le, UInt64.toNat_mul, three, Nat.mod_eq_of_lt (by omega)]
  · rename_i h
    have h' := mt UInt64.le_iff_toNat_le.mpr h
    rw [UInt64.toNat_div] at h'
    have three : (3 : UInt64).toNat = 3 := rfl
    rw [three] at h'
    simp only [UInt64.toNat_zero]
    omega

/-! ## One whole append

`admit` is the admission of one append of `Dreggference.D12Ledger.step`,
which is defined through it, and `step64` is its machine-word form, linked
by the local ledger and built for the on-chain program from the same C.
The host supplies what needs its sets and lists; the order of the checks
and all arithmetic are here. Beyond the codes above:

* 11 a credited note of another asset, 13 a released ticket not held,
* 14 a PayWord collection without one or two outputs, 15 an unknown kind.

The checkpoint room of the local ledger (`room64`) is a separate check made
after admission; the on-chain program has no checkpoint. -/

/-- What the host computes for one append. `kind` is 0 for a credit, 1 for a
spend and 2 for a PayWord collection. For a credit, `same` and `positive`
say that every note is of the credited asset and of positive amount, and
`amount` is their total; for every kind, `cms` says no new commitment is
zero. For a spend, `held` says that the ticket it
releases, if any, is held. `n` is the number of new leaves, `bal` the vault
of the asset debited or credited, and `amount` the debit or credit. -/
structure Facts where
  kind : Nat
  scope : Bool
  root : Bool
  nonzero : Bool
  distinct : Bool
  unspent : Bool
  cms : Bool
  same : Bool
  positive : Bool
  held : Bool
  leaves : Nat
  cap : Nat
  n : Nat
  bal : Nat
  amount : Nat

def admit (a : Facts) : Nat :=
  if a.kind = 0 then
    if !a.same then 11 else if !a.positive then 1 else if !a.cms then 9
    else creditCode a.leaves a.cap a.n a.bal a.amount
  else if a.kind = 1 ∨ a.kind = 2 then
    if a.kind = 1 ∧ !a.held then 13
    else if a.kind = 2 ∧ (a.n = 0 ∨ 2 < a.n) then 14
    else debitCode a.scope a.root a.nonzero a.distinct a.unspent a.cms a.leaves a.cap a.n a.bal
      a.amount
  else 15

/-- The linked decision of one append. A nonzero byte stands for a true
fact; the amount is `hi * 2^64 + lo`, so a credited total need not fit a
word. No sum or difference is formed before its bound holds. -/
@[export dww_d12_step]
def step64 (kind scope root nonzero distinct unspent cms same positive held : UInt8)
    (leaves cap n bal lo hi : UInt64) : UInt8 :=
  if kind = 0 then
    if same = 0 then 11 else if positive = 0 then 1 else if cms = 0 then 9
    else if hi = 0 ∧ lo = 0 then 1
    else if cap < n ∨ cap - n < leaves then 7
    else if hi ≠ 0 ∨ 18446744073709551615 - bal < lo then 10
    else 0
  else if kind = 1 ∨ kind = 2 then
    if kind = 1 ∧ held = 0 then 13
    else if kind = 2 ∧ (n = 0 ∨ 2 < n) then 14
    else if scope = 0 then 2
    else if root = 0 then 3
    else if nonzero = 0 then 4
    else if distinct = 0 then 5
    else if unspent = 0 then 6
    else if hi ≠ 0 ∨ bal < lo then 8
    else if cap < n ∨ cap - n < leaves then 7
    else if cms = 0 then 9
    else 0
  else 15

private theorem byte_toNat {x : UInt8} {k : Nat} (hk : k < 256) :
    x = UInt8.ofNat k ↔ x.toNat = k := by
  constructor
  · rintro rfl; simp [Nat.mod_eq_of_lt hk]
  · intro h; apply UInt8.toNat_inj.mp; simp [h, Nat.mod_eq_of_lt hk]

private theorem word_zero {x : UInt64} : x = 0 ↔ x.toNat = 0 := by
  rw [← UInt64.toNat_inj]; rfl

private theorem wide_zero (lo hi : UInt64) :
    (hi = 0 ∧ lo = 0) ↔ hi.toNat * 2 ^ 64 + lo.toNat = 0 := by
  rw [word_zero, word_zero]; omega

private theorem wide_below (bal lo hi : UInt64) :
    (¬hi = 0 ∨ bal < lo) ↔ bal.toNat < hi.toNat * 2 ^ 64 + lo.toNat := by
  rw [UInt64.lt_iff_toNat_lt, word_zero]
  have := bal.toNat_lt
  omega

private theorem max_sub (bal : UInt64) :
    (18446744073709551615 - bal).toNat = 18446744073709551615 - bal.toNat := by
  have top : bal ≤ 18446744073709551615 := UInt64.le_iff_toNat_le.mpr (by
    have := bal.toNat_lt
    simp only [UInt64.reduceToNat]
    omega)
  rw [UInt64.toNat_sub_of_le _ _ top]
  rfl

private theorem outs_count (n : UInt64) : (n = 0 ∨ 2 < n) ↔ (n.toNat = 0 ∨ 2 < n.toNat) := by
  rw [word_zero, UInt64.lt_iff_toNat_lt]; simp

theorem step64_eq (kind scope root nonzero distinct unspent cms same positive held : UInt8)
    (leaves cap n bal lo hi : UInt64) :
    (step64 kind scope root nonzero distinct unspent cms same positive held
      leaves cap n bal lo hi).toNat =
      admit ⟨kind.toNat, scope ≠ 0, root ≠ 0, nonzero ≠ 0, distinct ≠ 0, unspent ≠ 0, cms ≠ 0,
        same ≠ 0, positive ≠ 0, held ≠ 0, leaves.toNat, cap.toNat, n.toNat, bal.toNat,
        hi.toNat * 2 ^ 64 + lo.toNat⟩ := by
  have k0 : kind = 0 ↔ kind.toNat = 0 := byte_toNat (k := 0) (by decide)
  have k1 : kind = 1 ↔ kind.toNat = 1 := byte_toNat (k := 1) (by decide)
  have k2 : kind = 2 ↔ kind.toNat = 2 := byte_toNat (k := 2) (by decide)
  unfold step64 admit creditCode debitCode
  simp only [k0, k1, k2, full64, wide_zero, wide_below, outs_count, max_sub, ne_eq,
    decide_not, Bool.not_not, decide_eq_true_eq, apply_ite UInt8.toNat, UInt8.reduceToNat]
  have e : 18446744073709551615 - bal.toNat < hi.toNat * 2 ^ 64 + lo.toNat ↔
      2 ^ 64 ≤ bal.toNat + (hi.toNat * 2 ^ 64 + lo.toNat) := by
    have := bal.toNat_lt
    omega
  simp only [e]

/-- A funded auction's settlement: `n` new leaves, each a note of one of two
assets, consuming its locks, and crediting `amt0` to the first asset's vault
`bal0` and `amt1` to the second's `bal1`. The host supplies whether the two
assets differ, whether the locks are nonzero, distinct and unconsumed,
whether the commitments are nonzero and whether every note is of one of the
two assets. A note may be worth zero. -/
def auctionCode (assets nonzero distinct unspent cms same : Bool)
    (leaves cap n bal0 amt0 bal1 amt1 : Nat) : Nat :=
  if !assets then 11
  else if !nonzero then 4
  else if !distinct then 5
  else if !unspent then 6
  else if !same then 11
  else if !cms then 9
  else if cap < leaves + n then 7
  else if 2 ^ 64 ≤ bal0 + amt0 ∨ 2 ^ 64 ≤ bal1 + amt1 then 10
  else 0

theorem auctionCode_eq_zero {assets nonzero distinct unspent cms same : Bool}
    {leaves cap n bal0 amt0 bal1 amt1 : Nat} :
    auctionCode assets nonzero distinct unspent cms same leaves cap n bal0 amt0 bal1 amt1 = 0 ↔
      assets ∧ nonzero ∧ distinct ∧ unspent ∧ same ∧ cms ∧ leaves + n ≤ cap ∧
        bal0 + amt0 < 2 ^ 64 ∧ bal1 + amt1 < 2 ^ 64 := by
  unfold auctionCode
  by_cases h1 : cap < leaves + n <;>
    by_cases h2 : 2 ^ 64 ≤ bal0 + amt0 ∨ 2 ^ 64 ≤ bal1 + amt1 <;>
    cases assets <;> cases nonzero <;> cases distinct <;> cases unspent <;> cases same <;>
    cases cms <;> simp [h1, h2] <;> omega

/-- The linked auction decision; each credited total is `hi * 2^64 + lo`. -/
@[export dww_d12_auction]
def auction64 (assets nonzero distinct unspent cms same : UInt8)
    (leaves cap n bal0 lo0 hi0 bal1 lo1 hi1 : UInt64) : UInt8 :=
  if assets = 0 then 11
  else if nonzero = 0 then 4
  else if distinct = 0 then 5
  else if unspent = 0 then 6
  else if same = 0 then 11
  else if cms = 0 then 9
  else if cap < n ∨ cap - n < leaves then 7
  else if (hi0 ≠ 0 ∨ 18446744073709551615 - bal0 < lo0) ∨
      (hi1 ≠ 0 ∨ 18446744073709551615 - bal1 < lo1) then 10
  else 0

theorem auction64_eq (assets nonzero distinct unspent cms same : UInt8)
    (leaves cap n bal0 lo0 hi0 bal1 lo1 hi1 : UInt64) :
    (auction64 assets nonzero distinct unspent cms same leaves cap n bal0 lo0 hi0 bal1 lo1
      hi1).toNat =
      auctionCode (assets ≠ 0) (nonzero ≠ 0) (distinct ≠ 0) (unspent ≠ 0) (cms ≠ 0) (same ≠ 0)
        leaves.toNat cap.toNat n.toNat bal0.toNat (hi0.toNat * 2 ^ 64 + lo0.toNat) bal1.toNat
        (hi1.toNat * 2 ^ 64 + lo1.toNat) := by
  unfold auction64 auctionCode
  simp only [full64]
  simp only [max_sub, ne_eq, UInt64.lt_iff_toNat_lt, word_zero, decide_not, Bool.not_not,
    decide_eq_true_eq, apply_ite UInt8.toNat, UInt8.reduceToNat]
  have h0 := bal0.toNat_lt
  have h1 := bal1.toNat_lt
  have e : ((¬hi0.toNat = 0 ∨ 18446744073709551615 - bal0.toNat < lo0.toNat) ∨
        (¬hi1.toNat = 0 ∨ 18446744073709551615 - bal1.toNat < lo1.toNat)) ↔
      (2 ^ 64 ≤ bal0.toNat + (hi0.toNat * 2 ^ 64 + lo0.toNat) ∨
        2 ^ 64 ≤ bal1.toNat + (hi1.toNat * 2 ^ 64 + lo1.toNat)) := by
    omega
  simp only [e]

end Dreggference.D12Room

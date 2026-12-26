-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.WalletBook.SlotsRel
import PanZk.Bushel.PqQuorumWalletBook

/-!
# What the wallet slots region changes

The old and new chains advance together. Open the old one against the committed
slots once, then read the two lists in lockstep. A post checks the real count
of its slot, and adds that count once per slot without wrapping. Thus the lane
is `laneOf`, including for a post that replaces an existing request.
-/

namespace PanZk.Zkvm.WalletBook

open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Bushel.PqSmartWallet (Keyset Request Slot clearSlots standing postSlot laneOf)
open PanZk.Bushel.GuardedWallet (SlotFits KeysetFits)
open PanZk.Bushel.PqQuorumWallet (KeysetIn SlotIn keysetBlocks slotBlocks)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {c : SlotArgs} {acc new goal goal' : Dg} {n : Nat}
  {xs : List Slot} {ys : List Dg}

private def oldRow (b k : Dg) : List Dg := b :: (if b.a = 1#64 then [k] else [])

private def newRow (c : SlotArgs) (b k : Dg) : List Dg :=
  c.header b :: (if c.now b then [c.key k] else [])

/-- The paired block lists after forgetting the hash accumulators. -/
private inductive SlotPath : SlotArgs → List Dg → List Dg → Prop where
  | nil {c : SlotArgs} : SlotPath c [] []
  | cons {c : SlotArgs} {l m : List Dg} (b k : Dg)
      (fin : c.far = 0#64 → c.want = true → b.a = 1#64 ∧ b.c = c.lane ∧ b.d = c.at_ ∧ k = c.keys)
      (put : c.put = true → b.b + 1#64 ≠ 0#64 ∧ b.b = c.count)
      (tail : SlotPath c.advance l m) :
      SlotPath c (oldRow b k ++ l) (newRow c b k ++ m)

private theorem addRow {l : List Dg} {b k : Dg} {p : Prop} [Decidable p]
    (qa : Q acc b) (qk : p → Q (H acc b) k)
    (ql : ChainIn H Q (if p then H (H acc b) k else H acc b) l)
    (el : chainFrom H (if p then H (H acc b) k else H acc b) l = goal) :
    let row := b :: (if p then [k] else [])
    ChainIn H Q acc (row ++ l) ∧ chainFrom H acc (row ++ l) = goal := by
  by_cases h : p
  · rw [ite_eq_left h] at ql el ⊢
    exact ⟨⟨qa, qk h, ql⟩, el⟩
  · rw [ite_eq_right h] at ql el ⊢
    exact ⟨⟨qa, ql⟩, el⟩

private theorem SlotsRel.paths (run : SlotsRel H Q n acc new goal goal' c) :
    ∃ l m, ChainIn H Q acc l ∧ chainFrom H acc l = goal ∧
      ChainIn H Q new m ∧ chainFrom H new m = goal' ∧ SlotPath c l m := by
  induction run with
  | nil ha hn => exact ⟨[], [], trivial, ha, trivial, hn, .nil⟩
  | cons b k _ qa qk fin put _ qn qk' _ _ ih =>
    obtain ⟨l, m, ql, el, qm, em, path⟩ := ih
    obtain ⟨a, ea⟩ := addRow qa qk ql el
    obtain ⟨b', eb⟩ := addRow qn qk' qm em
    exact ⟨_, _, a, ea, b', eb, .cons b k fin put path⟩

private theorem SlotsRel.opening (nb : ¬ Broken H Q)
    (asked : ChainIn H Q Dg.zero (xs.flatMap (slotBlocks H)))
    (run : SlotsRel H Q xs.length Dg.zero Dg.zero (chain H (xs.flatMap (slotBlocks H))) goal' c) :
    ∃ m, ChainIn H Q Dg.zero m ∧ goal' = chain H m ∧ SlotPath c (xs.flatMap (slotBlocks H)) m := by
  obtain ⟨l, m, ql, el, qm, em, path⟩ := run.paths
  rw [chain_eq nb ql asked el] at path
  exact ⟨m, qm, em.symm, path⟩

private def matchesRequest (H : Comp) (c : SlotArgs) (r : Request) : Prop :=
  w64 r.lane = c.lane ∧ w64 r.postedAt = c.at_ ∧ chain H (keysetBlocks r.newKeyset) = c.keys

private def posted (c : SlotArgs) (ks : Keyset) : Slot :=
  ⟨c.count.toNat + 1, some ⟨c.lane.toNat, ks, c.at_.toNat⟩⟩

private theorem SlotPath.head {x : Slot}
    (h : SlotPath c ((x :: xs).flatMap (slotBlocks H)) ys) :
    ∃ m, SlotPath c.advance (xs.flatMap (slotBlocks H)) m ∧
      (c.far = 0#64 → c.want = true → ∃ r, x.request = some r ∧ matchesRequest H c r) ∧
      (c.put = true → x.count < 2 ^ 64 → x.count + 1 < 2 ^ 64) ∧
      (c.put = true → w64 x.count = c.count ∧
        ∀ ks, c.keys = chain H (keysetBlocks ks) → ys = slotBlocks H (posted c ks) ++ m) ∧
      (c.put = false → ys = slotBlocks H (if c.clear then { x with request := none } else x) ++ m) := by
  generalize he : (x :: xs).flatMap (slotBlocks H) = l at h
  cases h with
  | nil =>
    cases hr : x.request <;> simp [slotBlocks, hr] at he
  | @cons _ l m b k fin put path =>
    rw [List.flatMap_cons] at he
    have hdr : b.b = w64 x.count := by
      cases hr : x.request <;> simp only [slotBlocks, hr, oldRow, List.cons_append, List.cons.injEq] at he <;>
        exact congrArg Dg.b he.1.symm
    have pp : c.put = true → x.count < 2 ^ 64 → x.count + 1 < 2 ^ 64 := by
      intro h sm
      have ok := (put h).1
      rw [hdr] at ok
      have e := succ_word ok
      have bound := (w64 x.count + 1#64).isLt
      rw [w64_toNat sm] at e
      omega
    have ph : c.put = true → w64 x.count = c.count ∧
        ∀ ks, c.keys = chain H (keysetBlocks ks) → newRow c b k ++ m = slotBlocks H (posted c ks) ++ m := by
      intro h
      obtain ⟨ok, eq⟩ := put h
      have e : w64 (c.count.toNat + 1) = b.b + 1#64 := by rw [← eq, ← succ_word ok, w64_of]
      refine ⟨hdr.symm.trans eq, fun ks hk => ?_⟩
      simp [newRow, SlotArgs.header, SlotArgs.now, SlotArgs.key, h, posted, slotBlocks, hk, e, w64_of]
    cases hr : x.request with
    | none =>
      simp only [slotBlocks, hr, oldRow, List.cons_append, List.cons.injEq, List.nil_append] at he
      obtain ⟨rfl, hl⟩ := he
      simp at hl
      subst l
      refine ⟨m, path, fun far want => ?_, pp, ph, fun hp => ?_⟩
      · exact absurd (fin far want).1 (show 0#64 ≠ 1#64 by decide)
      · cases hc : c.clear <;>
          simp [newRow, SlotArgs.header, SlotArgs.old, SlotArgs.now, hp, hc, slotBlocks, hr]
    | some r =>
      simp only [slotBlocks, hr, oldRow, List.cons_append, List.cons.injEq, List.nil_append] at he
      obtain ⟨rfl, hl⟩ := he
      simp only [ite_true, List.cons_append, List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨m, path, fun far want => ⟨r, rfl, (fin far want).2⟩, pp, ph, fun hp => ?_⟩
      cases hc : c.clear <;>
        simp [newRow, SlotArgs.header, SlotArgs.old, SlotArgs.now, SlotArgs.key, hp, hc, slotBlocks, hr]

private theorem far_succ (h : c.far ≠ 0#64) :
    c.far.toNat = c.advance.far.toNat + 1 := by
  have nz : c.far.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  change c.far.toNat = (c.far - 1#64).toNat + 1
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem SlotPath.cleared (h : SlotPath c (xs.flatMap (slotBlocks H)) ys)
    (hc : c.clear = true) (hp : c.post = false) :
    ys = (clearSlots xs).flatMap (slotBlocks H) ∧
    (c.want = true → c.far.toNat < xs.length →
      ∃ r, standing xs c.far.toNat = some r ∧ matchesRequest H c r) := by
  induction xs generalizing c ys with
  | nil =>
    cases h with
    | nil => exact ⟨rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨m, tail, fin, _, _, skip⟩ := h.head
    obtain ⟨e, f⟩ := ih tail hc hp
    constructor
    · rw [skip (by simp [SlotArgs.put, hp]), e, ite_eq_left hc]
      rfl
    · intro want lt
      by_cases hz : c.far = 0#64
      · obtain ⟨r, hr, hm⟩ := fin hz want
        exact ⟨r, by rw [hz]; exact hr, hm⟩
      · rw [far_succ hz] at lt ⊢
        obtain ⟨r, hr, hm⟩ := f want (by simpa using lt)
        exact ⟨r, hr, hm⟩

theorem clearSlots_fits (h : ∀ x ∈ xs, SlotFits x 32) : ∀ x ∈ clearSlots xs, SlotFits x 32 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact ⟨(h y hy).1, by simp⟩

theorem clearSlots_asked (H : Comp) (Q : Asked) (xs : List Slot) :
    ∀ x ∈ clearSlots xs, SlotIn H Q x := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  simp [SlotIn]

/-- Cancelling or rotating preserves counts and removes every request. -/
theorem SlotsRel.clear (nb : ¬ Broken H Q)
    (asked : ChainIn H Q Dg.zero (xs.flatMap (slotBlocks H)))
    (run : SlotsRel H Q xs.length Dg.zero Dg.zero (chain H (xs.flatMap (slotBlocks H))) goal'
      ⟨true, false, false, 0#64, 0#64, 0#64, Dg.zero, 0#64, 0#64⟩) :
    ChainIn H Q Dg.zero ((clearSlots xs).flatMap (slotBlocks H)) ∧
    goal' = chain H ((clearSlots xs).flatMap (slotBlocks H)) := by
  obtain ⟨m, q, e, path⟩ := SlotsRel.opening nb asked run
  rw [← (path.cleared rfl rfl).1]
  exact ⟨q, e⟩

/-- Finishing also opens the selected request, including the digest of its new keys. -/
theorem SlotsRel.finish (nb : ¬ Broken H Q) {keys : Dg} {i lane at_ : Word}
    (asked : ChainIn H Q Dg.zero (xs.flatMap (slotBlocks H))) (lt : i.toNat < xs.length)
    (run : SlotsRel H Q xs.length Dg.zero Dg.zero (chain H (xs.flatMap (slotBlocks H))) goal'
      ⟨true, false, true, i, lane, at_, keys, 0#64, 0#64⟩) :
    ChainIn H Q Dg.zero ((clearSlots xs).flatMap (slotBlocks H)) ∧
    goal' = chain H ((clearSlots xs).flatMap (slotBlocks H)) ∧
    ∃ r, standing xs i.toNat = some r ∧ w64 r.lane = lane ∧ w64 r.postedAt = at_ ∧
      chain H (keysetBlocks r.newKeyset) = keys := by
  obtain ⟨m, q, e, path⟩ := SlotsRel.opening nb asked run
  obtain ⟨em, f⟩ := path.cleared rfl rfl
  rw [← em]
  exact ⟨q, e, f rfl lt⟩

#assert_std_axioms clearSlots_fits clearSlots_asked SlotsRel.clear SlotsRel.finish

/-- The sum starts at the poster's index. No iteration may wrap. -/
private theorem SlotsRel.sum (run : SlotsRel H Q n acc new goal goal' c) (hp : c.post = true)
    (ne : 0 < n) : c.lane.toNat = c.sum.toNat + n * c.count.toNat := by
  induction run with
  | nil => omega
  | @cons n _ _ _ _ c _ _ _ _ _ _ _ inc _ _ last _ ih =>
    have step := BitVec.le_def.mp (inc hp)
    have eq : (c.sum + c.count).toNat = c.sum.toNat + c.count.toNat := by
      rw [BitVec.toNat_add] at step ⊢
      omega
    by_cases hz : n = 0
    · rw [← last hz hp, eq, hz]
      simp
    · have recEq := ih hp (by omega)
      simp only [SlotArgs.advance, eq] at recEq
      rw [recEq, Nat.succ_mul]
      omega

private theorem SlotPath.postedBlocks {ks : Keyset} (h : SlotPath c (xs.flatMap (slotBlocks H)) ys)
    (hc : c.clear = false) (hp : c.post = true) (hk : c.keys = chain H (keysetBlocks ks))
    (len : xs.length < 2 ^ 64) :
    ys = (xs.set c.far.toNat (posted c ks)).flatMap (slotBlocks H) ∧
    ∀ x, xs[c.far.toNat]? = some x → x.count < 2 ^ 64 →
      x.count = c.count.toNat ∧ x.count + 1 < 2 ^ 64 := by
  induction xs generalizing c ys with
  | nil =>
    cases h with
    | nil => exact ⟨rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨m, tail, _, inc, put, skip⟩ := h.head
    simp only [List.length_cons] at len
    obtain ⟨e, f⟩ := ih tail hc hp hk (by omega)
    by_cases hz : c.far = 0#64
    · have yes : c.put = true := by simp [SlotArgs.put, hp, hz]
      obtain ⟨count, new⟩ := put yes
      have big : c.advance.far.toNat = 2 ^ 64 - 1 := by
        change (c.far - 1#64).toNat = _
        rw [hz]
        rfl
      rw [List.set_eq_of_length_le (by omega)] at e
      rw [hz]
      constructor
      · rw [new ks hk, e]
        rfl
      · intro y hy sm
        have ey : x = y := Option.some.inj hy
        subst y
        exact ⟨by rw [← count, w64_toNat sm], inc yes sm⟩
    · rw [far_succ hz]
      exact ⟨by rw [skip (by simp [SlotArgs.put, hz]), ite_eq_right (by simp [hc]), e]; rfl, f⟩

/-- A post replaces exactly the selected slot, retaining the request preimages
for all other slots. Both the new count and the lane fit in one word. -/
theorem SlotsRel.post (nb : ¬ Broken H Q) {ks : Keyset} {i lane at_ count : Word}
    (asked : ChainIn H Q Dg.zero (xs.flatMap (slotBlocks H)))
    (fit : ∀ x ∈ xs, SlotFits x 32) (aslots : ∀ x ∈ xs, SlotIn H Q x)
    (fks : KeysetFits ks 32) (aks : KeysetIn H Q ks)
    (lt : i.toNat < xs.length) (len : xs.length < 2 ^ 64)
    (run : SlotsRel H Q xs.length Dg.zero Dg.zero (chain H (xs.flatMap (slotBlocks H))) goal'
      ⟨false, true, false, i, lane, at_, chain H (keysetBlocks ks), count, i⟩) :
    let zs := postSlot xs i.toNat ks at_.toNat
    ChainIn H Q Dg.zero (zs.flatMap (slotBlocks H)) ∧ goal' = chain H (zs.flatMap (slotBlocks H)) ∧
    zs.length = xs.length ∧ (∀ y ∈ zs, SlotFits y 32) ∧ (∀ y ∈ zs, SlotIn H Q y) := by
  obtain ⟨m, q, e, path⟩ := SlotsRel.opening nb asked run
  obtain ⟨em, f⟩ := path.postedBlocks (ks := ks) rfl rfl rfl len
  have ex : xs[i.toNat]? = some xs[i.toNat] := List.getElem?_eq_getElem lt
  obtain ⟨cx, nx⟩ := f _ ex (fit _ (List.getElem_mem lt)).1
  have el : lane.toNat = laneOf xs.length i.toNat xs[i.toNat].count := by
    rw [laneOf, cx]
    exact run.sum rfl (by omega)
  let z : Slot := ⟨xs[i.toNat].count + 1, some ⟨lane.toNat, ks, at_.toNat⟩⟩
  have same : postSlot xs i.toNat ks at_.toNat = xs.set i.toNat z := by
    simp only [postSlot, ex, z, el]
  have ez : m = (xs.set i.toNat z).flatMap (slotBlocks H) := by
    unfold z
    rw [cx]
    exact em
  rw [ez] at q e
  rw [same]
  refine ⟨q, e, List.length_set .., ?_, ?_⟩
  · intro y hy
    rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact fit _ hy
    · refine ⟨nx, ?_⟩
      intro r hr
      obtain rfl := Option.mem_some_iff.mp hr
      exact ⟨lane.isLt, at_.isLt, fks⟩
  · intro y hy
    rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact aslots _ hy
    · intro r hr
      obtain rfl := Option.mem_some_iff.mp hr
      exact aks

#assert_std_axioms SlotsRel.post

end PanZk.Zkvm.WalletBook

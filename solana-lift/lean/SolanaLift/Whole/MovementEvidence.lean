-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Statement
import SolanaLift.Vault.Sends

/-!
# Which settlement evidence the program can supply

The full handlers and the seven-instruction custody image keep different
queues. Here a native DEPOSIT writes a 50-byte beneficiary, the refund
address and its hash. Recover the ledger crossing from the instruction
and the record proved by `vault_deposits`. A value crossing in the
abstract queue alone does not fix this hash.

Two independent observations must come from outside the vault machine.
Removing checks from the observer's list and changing the assignment of
states to chains do not change a single machine execution.
-/

namespace SolanaLift.SolanaSquared.Whole

open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault SolanaLift.Vault.Kit
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared (native)
open PanZk.Zkvm.SolanaSquared.Book (Dg Port Broken EntryIs wide inBlocks chain ChainIn)
open Dsig.Piop
abbrev ValueCrossing := PanZk.Zkvm.SolanaSquared.Book.Crossing

set_option autoImplicit false

variable {E ι M : Type} [LawfulIntegralDomain E] [DecidableEq E] {s : Setup E ι M}

/-- Decode a native transfer from the successful handler. The three
trailing pieces must be zero because FLOW pads a 32-byte address.
The data hash and its refund key come from the handler's writes. -/
theorem Setup.value_entry {W : World} {i : Nat} {key : Dg} {g : GuestMem}
    {p D I a b to sum slot : Nat} {amount : UInt64} {dest refund owner : Nat → UInt64}
    (placed : At s.day s.asked s.program s.vault .entry i key)
    (rec_ : SolanaLift.Vault.Recorded g (W key).g (W key).a p D I a b to i amount.toNat sum slot)
    (program : dg4 owner = s.program)
    (idBytes : ∀ j, j < 4 → wd g (I + 8 * j) = some (owner j))
    (back : ∀ j, j < 4 → wd g (D + (b + 8 * j)) = some (refund j))
    (address : ∀ j, j < 4 → wd g (D + (to + 8 * j)) = some (dest j))
    (pad32 : wd g (D + (to + 32)) = some 0)
    (pad40 : wd g (D + (to + 40)) = some 0)
    (pad48 : g.load .b2 (.ofNat (D + (to + 48))) = some 0)
    (asked : s.asked (dg4 refund) Dg.zero) :
    s.ReadEntry W i ⟨dg4 dest, amount.toBitVec, 0#64, turbo (dg4 refund) Dg.zero⟩
      (dg4 refund) Dg.zero := by
  obtain ⟨x, ha, _, hn⟩ := rec_.amount
  obtain rfl := UInt64.toNat_inj.mp hn
  obtain ⟨xs, ys, words, hash⟩ := rec_.data
  have refundBytes (j : Nat) (hj : j < 4) : (W key).w (dBack + 8 * j) = some (refund j) := by
    obtain ⟨_, w, r⟩ := rec_.back j hj
    exact w.trans (r.symm.trans (back j hj))
  have same (j : Nat) (hj : j < 4) : ys j = refund j :=
    Option.some.inj ((words j hj).2.symm.trans (refundBytes j hj))
  have eq : dg4 ys = dg4 refund := by
    unfold dg4
    rw [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide)]
  rw [eq] at hash
  have field (w : MemWidth) (o : Nat) (v : UInt64) (mem : (w, o) ∈ pieces 50)
      (r : g.load w (.ofNat (D + (to + o))) = some v) :
      (W key).g.load w (.ofNat ((W key).a + (aData + (dTo + o)))) = some v := by
    obtain ⟨_, out, src⟩ := rec_.to w o mem
    exact out.trans (src.symm.trans r)
  refine ⟨key, placed, ⟨owner, ?_, program⟩, ha, ⟨refund, refundBytes, rfl⟩, ⟨dest, ?_, rfl⟩,
    field .b8 32 0 (by unfold pieces; simp; exact ⟨4, by omega, rfl⟩) pad32,
    field .b8 40 0 (by unfold pieces; simp; exact ⟨5, by omega, rfl⟩) pad40,
    field .b2 48 0 (by unfold pieces; simp) pad48, rec_.kind, ⟨xs, fun j hj => (words j hj).1, hash⟩,
    asked, rfl, fun _ => rfl⟩
  · intro j hj
    obtain ⟨_, w, r⟩ := rec_.owner j hj
    exact w.trans (r.symm.trans (idBytes j hj))
  · intro j hj
    exact field .b8 (8 * j) _ (by unfold pieces; simp; exact ⟨j, by omega, rfl⟩)
      (address j hj)

/-- The account digest can be compared with the verifier independently
of its choice of crossing list. Equality recovers every crossing, even
if two deposits carry the same amount and recipient. -/
theorem Setup.indexed_crossings {r : Past_} {u v : Port} {c : Check E (Evident M)}
    {ds : List ValueCrossing} (nb : ¬ Broken turbo s.asked)
    (took : s.Took r u v)
    (sh : Shown turbo s.asked s.cfg s.be s.instance_ s.room c u.v v.v)
    (computed : ChainIn turbo s.asked Dg.zero (inBlocks ds))
    (matches_ : chain turbo (inBlocks ds) = dgIn c.stmt atIns)
    (reads : ∀ j (hj : j < ds.length), ∃ back salt,
      s.ReadEntry r.before (u.v.inbox + j) ds[j] back salt) :
    s.Receipt r.before u.v.inbox (dgIn c.stmt atIns) ∧ ds = c.ins ∧
    ∀ j (hj : j < c.ins.length), ∃ back salt,
      u.v.deposits[u.v.inbox + j]? = some (back, c.ins[j].n.toNat) ∧
      s.ReadEntry r.before (u.v.inbox + j) c.ins[j] back salt := by
  obtain ⟨_, _, _, _, _, _, books, _⟩ := took
  have recpt : s.Receipt r.before u.v.inbox (dgIn c.stmt atIns) :=
    ⟨ds, computed, matches_, reads⟩
  open PanZk.Zkvm.SolanaSquared.Book in
    exact ⟨recpt, inBlocks_inj (chain_eq nb computed sh.insIn (matches_.trans sh.ins)),
      s.receipt_matches nb books sh recpt⟩

/-- An unchanged inbox needs no queue witness, including movements
which change the root or append exits. -/
theorem Setup.indexed_stationary {r : Past_} {u v : Port} {c : Check E (Evident M)}
    (same : v.v.inbox = u.v.inbox)
    (sh : Shown turbo s.asked s.cfg s.be s.instance_ s.room c u.v v.v) :
    s.Receipt r.before u.v.inbox (dgIn c.stmt atIns) := by
  have len := sh.inbox
  have empty : c.ins = [] := List.eq_nil_of_length_eq_zero (by omega)
  apply s.receipt_of_entries sh
  intro j hj
  simp [empty] at hj

/-- The native queue lookup alone accepts both payloads. An indexed
receipt fixes the one computed using the actual refund address. -/
#tooth value_payload : ∀ (Q : PanZk.Zkvm.SolanaSquared.Book.Asked) (to : Dg),
    let d : PanZk.Zkvm.SolanaSquared.Deposit := ⟨native, 5, wide to, none, none, none⟩
    let a : ValueCrossing := ⟨to, 5#64, 0#64, Dg.zero⟩
    let b : ValueCrossing := ⟨to, 5#64, 0#64, ⟨1#64, 0#64, 0#64, 0#64⟩⟩
    EntryIs turbo Q d a ∧ EntryIs turbo Q d b ∧ inBlocks [a] ≠ inBlocks [b] := by
  intro Q to d a b
  refine ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, ?_⟩
  intro eq
  have wrong : (0#64) = 1#64 := congrArg (fun xs => (xs.getD 1 Dg.zero).1) eq
  contradiction

#tooth wrong_refund_hash : ∀ {r : Past_} {u v : Port} {c : Check E (Evident M)}
    {j : Nat} (hj : j < c.ins.length) {back : Dg},
    ¬ Broken turbo s.asked → s.Took r u v →
    Shown turbo s.asked s.cfg s.be s.instance_ s.room c u.v v.v →
    u.v.deposits[u.v.inbox + j]? = some (back, c.ins[j].n.toNat) →
    c.ins[j].kind = 0#64 → c.ins[j].data ≠ turbo back Dg.zero →
    ¬ s.Receipt r.before u.v.inbox (dgIn c.stmt atIns) := by
  rintro r u v c j hj back nb ⟨_, _, _, _, _, _, bk, _⟩ sh deposit kind bad receipt
  obtain ⟨b, salt, found, _, _, _, _, _, _, _, _, _, _, _, _, hash, zero⟩ :=
    s.receipt_matches nb bk sh receipt j hj
  cases Option.some.inj (deposit.symm.trans found)
  exact bad ((zero kind) ▸ hash)

/-- Erase the observer's list while keeping the same vault, receipt
accounts, machine image, history, and movement. The two exceptions
attached to a used proof cannot appear in the empty list. -/
#tooth unlisted_movement : ∀ {r : Past_} {u v : Port}, ¬ Broke s →
    r ∈ s.runs → s.Took r u v → Moved u.v v.v →
    let t := { s with checks := [] }
    t.file = s.file ∧ t.runs = s.runs ∧ t.Took r u v ∧ ¬ Broke t ∧
      ¬ t.Accounted (Shown turbo t.asked t.cfg t.be t.instance_ t.room) := by
  intro r u v ok mem took moved t
  have clean : ¬ Broke t := by
    rintro (h | h | ⟨_, h, _⟩ | h)
    · exact ok (.inl h)
    · exact ok (.inr (.inl h))
    · cases h
    · exact ok (.inr (.inr (.inr h)))
  refine ⟨rfl, rfl, took, clean, fun all => ?_⟩
  obtain ⟨_, h, _⟩ := (all r mem u v took moved).resolve_left clean
  cases h

/-- Change only the off-chain interpretation of a block. All
certificates, signatures and even the list of checks are unchanged. -/
#tooth wrong_chain_state : ∀ {r : Past_} {u v : Port} {wrong : Dg}, ¬ Broke s →
    r ∈ s.runs → s.Took r u v → Moved u.v v.v → wrong ≠ v.v.root →
    let t := { s with stateOf := fun _ => wrong }
    t.net = s.net ∧ t.runs = s.runs ∧ t.checks = s.checks ∧
      ¬ (∀ x ∈ t.runs, ∀ a b, t.Took x a b → Moved a.v b.v → Broke t ∨ t.Certified b.v.root) := by
  intro r u v wrong ok mem took moved diff t
  refine ⟨rfl, rfl, rfl, fun all => ?_⟩
  exact tooth_unrelated_producer t diff ((all r mem u v took moved).resolve_left ok)

#assert_std_axioms Setup.value_entry Setup.indexed_crossings Setup.indexed_stationary
  value_payload wrong_refund_hash unlisted_movement wrong_chain_state
end SolanaLift.SolanaSquared.Whole

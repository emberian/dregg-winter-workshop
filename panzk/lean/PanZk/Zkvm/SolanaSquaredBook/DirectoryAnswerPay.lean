-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.DirectoryAnswer
import PanZk.Zkvm.SolanaSquaredBook.Pays

/-!
# The native escrow leg of an answer

The salt is the answer chain after consuming the inbox records. The step
transaction has a single leg and pays the entire native deposit, or nothing
when the amount is zero. As in Rust `Answer::transaction`, this checks the
digest of the payment before handing the claim to the account verifier.
-/
namespace PanZk.Zkvm.SolanaSquared.Book.DirectoryAnswer

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.ObliviousDirectoryAccount (DirState)
set_option autoImplicit false

def nativeExits (to : Dg) (amount : Word) : List Crossing :=
  if amount = 0#64 then [] else [⟨to, amount, kValue, Dg.zero⟩]

def tx (H : Comp) (salt to : Dg) (amount : Word) : Dg :=
  chain H [H salt (owed H (nativeExits to amount)), directoryKey]

/-- The address is a constant of the program. Return the transaction
and the directory's signed gain, in ledger words. -/
def payM (salt to : DW) (amount zero : W .u64) : SemM (DW × W .u64) := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let eight ← constW 8#64
  let first ← hashD ⟨eight, amount, zero, zero⟩ z
  let data ← hashD z first
  let exit ← hashD to data
  let nonzero ← neZeroW amount
  let due ← muxD nonzero exit z
  let start ← hashD salt due
  let k0 ← constW directoryKey.a
  let k1 ← constW directoryKey.b
  let k2 ← constW directoryKey.c
  let k3 ← constW directoryKey.d
  let dig ← chainM z [start, ⟨k0, k1, k2, k3⟩]
  let gain ← zero -w amount
  pure (dig, gain)

variable {H : Comp} {Q : Asked}

set_option maxHeartbeats 1400000 in
theorem payM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} (hs : IsComp H Q sponge)
    {salt to : DW} {amount zero : W .u64} (salt_lt : salt.Lt n) (to_lt : to.Lt n)
    (ha : amount.id < n) (hz : zero.id < n) (h0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (payM salt to amount zero) (fun out m _ =>
      n ≤ m ∧ out.1.Lt m ∧ out.2.id < m ∧ V out.2.id = 0#64 - V amount.id ∧
      out.1.v V = tx H (salt.v V) (to.v V) (V amount.id) ∧
      Pays H Q (out.1.v V) (nativeExits (to.v V) (V amount.id))) := by
  unfold payM
  dsimp only
  bstep eight h8
  bfrag hashD_bwp hs ⟨by wlt, by wlt, by wlt, by wlt⟩ ⟨by wlt, by wlt, by wlt, by wlt⟩ with first e1
  bfrag hashD_bwp hs ⟨by wlt, by wlt, by wlt, by wlt⟩ (by dlt) with data e2
  bfrag hashD_bwp hs (by dlt) (by dlt) with exit e3
  bstep nonzero hn
  bfrag muxD_bwp (by wlt) (by dlt) ⟨by wlt, by wlt, by wlt, by wlt⟩ with due ed
  bfrag hashD_bwp hs (by dlt) (by dlt) with start esalt
  bstep k0 c0
  bstep k1 c1
  bstep k2 c2
  bstep k3 c3
  refine SemBWP.step (chainM_bwp hs _ ⟨by wlt, by wlt, by wlt, by wlt⟩ ?_) ?_
  · intro x memx
    rcases List.mem_cons.1 memx with rfl | hx
    · dlt
    · rw [List.mem_singleton.1 hx]
      exact ⟨by wlt, by wlt, by wlt, by wlt⟩
  intro dig _ _ _ ⟨_, hd, valid⟩
  bstep gain hg
  have z : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  have tag : DW.v V ⟨eight, amount, zero, zero⟩ = ⟨8#64, V amount.id, kValue, 0#64⟩ := Dg.ext h8 rfl h0 h0
  have key : DW.v V ⟨k0, k1, k2, k3⟩ = directoryKey := Dg.ext c0 c1 c2 c3
  rw [tag, z] at e1
  rw [z, e1.1] at e2
  rw [e2.1] at e3
  rw [hn, maskOf_getLsbD_zero, z, e3.1] at ed
  have p : due.v V = owed H (nativeExits (to.v V) (V amount.id)) ∧
      OwedIn H Q (nativeExits (to.v V) (V amount.id)) := by
    by_cases h : V amount.id = 0#64
    · simp [nativeExits, h, owed, OwedIn] at ed ⊢
      exact ed
    · simp only [nativeExits, h, ↓reduceIte, owed, OwedIn]
      exact ⟨by simpa [h] using ed, e1.2, e2.2, e3.2, trivial⟩
  rw [p.1] at esalt
  have valid := valid rfl
  simp only [List.map_cons, List.map_nil, z, key, esalt.1] at valid
  rw [h0] at hg
  exact .pure fun _ _ _ => ⟨by omega, hd.mono (by omega), by wlt, hg, valid.1,
    salt.v V, [directoryKey], valid.1, valid.2, esalt.2, p.2⟩

def destination (t : Terms) (r : Record) (out : Result) : Dg :=
  if out.refusal.isSome then r.refund else t.treasury

/-- A transaction checked for the answer cannot be used with a different
exit, even if the batch maker changes the salt or the accounts. The
settler alias has a special interpretation in the vault, so is excluded
for a nonzero native payment, just as the Rust builder checks. -/
theorem exact_payout {t : Terms} {s : DirState} {prior : Dg} {r : Record} {x : Request} {xs : List Crossing}
    (nb : ¬ Broken H Q) (native : r.mint = Dg.zero)
    (ordinary : r.amount ≠ 0#64 → destination t r (answer H t s prior r x) ≠ settlerKey)
    (checked : Pays H Q (tx H (answer H t s prior r x).answered (destination t r (answer H t s prior r x)) r.amount)
      (nativeExits (destination t r (answer H t s prior r x)) r.amount))
    (paid : Pays H Q (tx H (answer H t s prior r x).answered (destination t r (answer H t s prior r x)) r.amount) xs) :
    xs.map exitLeaf = (answer H t s prior r x).exits := by
  rw [names_one nb paid checked]
  have exits : (answer H t s prior r x).exits = payout r (destination t r (answer H t s prior r x)) := by
    cases h : reason t s r x <;> simp [destination, answer, h]
  rw [exits]
  by_cases empty : r.amount = 0#64
  · simp [nativeExits, payout, empty]
  · have vb : (kValue &&& 0xff#64 == kToken) = false := by decide
    have call : kValue ≠ kCall := by decide
    simp [nativeExits, payout, native, empty, exitLeaf, Crossing.token, vb, call, ordinary empty]

#assert_std_axioms payM_bwp exact_payout
end PanZk.Zkvm.SolanaSquared.Book.DirectoryAnswer

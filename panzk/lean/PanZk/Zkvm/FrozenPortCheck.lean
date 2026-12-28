-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FrozenVaultItems
import PanZk.Zkvm.SolanaSquaredBook.RunRead

/-!
# From a port opening and three Step signatures to a frozen payment

The witness carries the other header words, the sparse path, and the
signatures themselves. Neither a pre-accepted consent nor an oracle
for the account's key is an input. The finite query log records the
compressions, as in the other executable readers in RunRead.
-/
namespace PanZk.Zkvm.FrozenPort
open PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.FrozenVaultItems

set_option autoImplicit false

structure Witness where
  done : Dg
  registry : Dg
  balance : Word
  fees : Word
  bond : Word
  siblings : List (List Dg)
  first : Sig × List Dg
  second : Sig × List Dg
  third : Sig × List Dg

private instance (p : Policy) : Decidable p.Valid := by
  unfold Policy.Valid
  infer_instance

def verifyOne (H : Comp) (log : Queries) (msg device : Dg) (proof : Sig × List Dg) : Bool :=
  recordedAll log (CrossRoot.signatureInputs H (w64 lastKey) msg proof.1 proof.2) &&
    CrossRoot.checkOpening H device (w64 lastKey) msg proof.1 proof.2

variable {H : Comp} {log : Queries} {vault root account : Dg} {t : Policy} {s : State}
  {nonce slot inbox : Word} {pt : Dg} {w : Witness}

def seen (log : Queries) : Asked := fun a b => (a, b) ∈ log

theorem verifyOne_ok {m k : Dg} {proof : Sig × List Dg} (ok : verifyOne H log m k proof = true) :
    Approved H (seen log) k m := by
  simp only [verifyOne, Bool.and_eq_true] at ok
  obtain ⟨qs, pass⟩ := ok
  exact ⟨proof.1, proof.2, (CrossRoot.checkOpening_iff (covers_of_recordedAll qs)).mp pass⟩

/-- Rebuild the full record, including the port's actual balance word and
the ledger's consumed cursor. Never use the account nonce as a signing index. -/
def verify (H : Comp) (log : Queries) (vault root account : Dg) (t : Policy) (s : State)
    (nonce slot inbox : Word) (pt : Dg) (w : Witness) : Bool :=
  let vk := t.key H
  let cm := chain H s.blocks
  let recd := record account vk cm nonce pt
  let leaf := chain H recd
  let acc := climbs H (slotOf account) leaf 0 w.siblings
  let x := Dg.mk w.fees inbox 0#64 0#64
  let y := Dg.mk w.balance slot w.bond 0#64
  let scopedBlocks := scope root account vk cm nonce pt.b slot
  let msg := message H vault root account vk cm t.payee nonce pt.b slot
  decide ((pt.a = 1#64 ∨ pt.a = 2#64) ∧ 0 < pt.b.toNat ∧ pt.b.toNat < lim ∧ t.Valid ∧
    w.siblings.length ≤ 8) &&
    (recordedAll log (chainInputs H Dg.zero [shape] ++
      (chainInputs H Dg.zero t.blocks ++
      (chainInputs H (Closing.boundHead 0#64) (Closing.provenBlocks (chain H [shape]) (chain H t.blocks)) ++
      (chainInputs H Dg.zero s.blocks ++
      (chainInputs H Dg.zero recd ++
      (headerInputs H acc w.done x w.registry y ++
      (chainInputs H Dg.zero scopedBlocks ++
       chainInputs H Dg.zero [vault, chain H scopedBlocks, t.payee, ⟨10#64, 0#64, 0#64, 0#64⟩]))))))) &&
    (checkLevels H log (slotOf account) leaf 0 w.siblings &&
    (root == chain H [chain H [acc, w.done, x], w.registry, y] &&
    (verifyOne H log msg t.a w.first && (verifyOne H log msg t.b w.second && verifyOne H log msg t.c w.third)))))

theorem verified (ok : verify H log vault root account t s nonce slot inbox pt w = true) :
    Checked H (seen log) vault root account t s nonce slot pt := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨tag, positive, small, valid, _⟩, hashes, levels, top, a, b, c⟩ := ok
  obtain ⟨names, rest⟩ := (covers_of_recordedAll hashes).split
  obtain ⟨terms, rest⟩ := rest.split
  obtain ⟨key, rest⟩ := rest.split
  obtain ⟨state, rest⟩ := rest.split
  obtain ⟨recd, rest⟩ := rest.split
  obtain ⟨hdr, rest⟩ := rest.split
  obtain ⟨scopeIn, consent⟩ := rest.split
  obtain ⟨inner, outer⟩ := hdr.split
  have found := climbs_found (levels_of_check (fun _ _ h => h) levels)
  refine ⟨⟨account, _, _, _, _, _, rfl, rfl, recd.chain, ⟨by simp [record], found⟩, inner.chain, outer.chain, top⟩,
    ⟨_, _, _, _, outer.chain, top⟩, tag, positive, small, valid,
    names.chain, terms.chain, key.chain, state.chain, scopeIn.chain, consent.chain, ?_⟩
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact verifyOne_ok a
  · exact verifyOne_ok b
  · exact verifyOne_ok c

/-- A concrete choice of holding-account classification. No other account
need be classified to exhibit the payment. General reserve coverage uses
the network's own classification and its separation assumptions. -/
theorem verified_payment {M I : Type} {N : Native M} {ident : Item → I} {v : Vault7}
    (nb : ¬ Broken H (seen log)) (frozen : v.frozen = true)
    (ok : verify H log vault v.root account t s nonce slot (w64 v.inbox) pt w = true)
    (some_ : out (places v.paid) (slotOf account) < pt.b.toNat) (rich : pt.b.toNat - out (places v.paid) (slotOf account) ≤ v.reserve)
    (new : ident (.share account ⟨0#64, 6#64, 0#64, 0#64⟩) ∉ v.paid.map fun q => ident q.item) :
    ∃ v', Moves7 H (seen log) N vault (fun _ => False) (fun _ => False) (· = t.key H)
      (fun _ _ => False) (fun _ _ => False) 0 [] ident v [(t.payee, pt.b.toNat - out (places v.paid) (slotOf account))] v' ∧
      v'.reserve + (pt.b.toNat - out (places v.paid) (slotOf account)) = v.reserve ∧ out (places v'.paid) (slotOf account) = pt.b.toNat ∧ v'.root = v.root ∧ v'.frozen = true ∧
      ident (.share account ⟨0#64, 6#64, 0#64, 0#64⟩) ∈ v'.paid.map (fun q => ident q.item) := by
  have pay := a_port_leaves (N := N) (signed := fun _ => False) (onTime := fun _ => False)
    (Says := fun _ _ => False) (Q' := fun _ _ => False) (d := 0) (pots := []) (holds := (· = t.key H))
    nb frozen rfl (verified ok) some_ rich new
  exact ⟨_, pay.1, pay.2.1, pay.2.2.1, rfl, frozen, pay.2.2.2⟩

#assert_std_axioms verifyOne_ok verified verified_payment
end PanZk.Zkvm.FrozenPort

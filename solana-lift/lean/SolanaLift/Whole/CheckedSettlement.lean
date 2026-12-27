-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CheckFlows
import SolanaLift.Whole.CertifiedHeader

/-!
# The queue receipt and producer certificate for a checked statement

Compare the history of the check account with the endpoint selected by
SETTLE. The advancing case uses the queue history at the actual last
account. In the stationary case no entry history is required. The result
concerns the statement on this check. It does not quantify over other
proofs an observer may list for the same movement.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault SolanaLift.Vault.Settle
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared.Book (Dg ChainIn inBlocks)
open PanZk.Zkvm.Samasika (Block)
open PanZk.Zkvm.Samasika.Finality (Statement behind)
open Dsig.Piop

set_option autoImplicit false

variable {E ι M : Type} [LawfulIntegralDomain E] [DecidableEq E] {s : Setup E ι M}
  {S : Runtime} {g : GuestMem} {A : Nat → Nat} {D l : Nat}
  {TF : Dg → Dg → List Nat → Prop} {St : Dg → Nat → Nat → Dg → Prop} {Ex : Dg → Dg → Prop}
  {stmt : List Nat} {ds : List PanZk.Zkvm.SolanaSquared.Book.Crossing} {es : List Exit}

/-- What the pre-state record history must supply for the *last* entry.
The decoded interval begins at the old inbox. Its hash is compared
with the stored link of account 3, independently of the check account. -/
def Setup.EntryHistory (s : Setup E ι M) (S : Runtime) (W : World) (g : GuestMem)
    (A : Nat → Nat) (D l first : Nat) (initial : Dg) : Prop :=
  ∀ next : UInt64, wd g (D + hInbox) = some next → first < next.toNat →
    At S s.asked (progOf g D l) (keyOf_ g A 1) .entry (next.toNat - 1) (keyOf_ g A 3) →
    ∃ xs : List PanZk.Zkvm.SolanaSquared.Book.Crossing,
      first + xs.length = next.toNat ∧
      linkChain s.keccak initial first xs = dgOf g (.ofNat (A 3 + (aData + dChain))) ∧
      ∀ j (hj : j < xs.length), ∃ back salt, s.ReadEntry W (first + j) xs[j] back salt

/-- A resolved queue suffices. Each available record has its original
index, and the chain read in the actual last account is the prefix ending
at that record. The caller supplies the resolved bound on the header. -/
theorem Setup.entryHistory_of_queue {W : World} {first : Nat}
    {qs : List PanZk.Zkvm.SolanaSquared.Book.Crossing}
    (reads : ∀ i (hi : i < qs.length), first ≤ i → ∃ back salt,
      s.ReadEntry W i qs[i] back salt)
    (resolved : ∀ next : UInt64, wd g (D + hInbox) = some next → next.toNat ≤ qs.length)
    (last : ∀ i, first ≤ i → i < qs.length →
      At S s.asked (progOf g D l) (keyOf_ g A 1) .entry i (keyOf_ g A 3) →
      dgOf g (.ofNat (A 3 + (aData + dChain))) =
        linkChain s.keccak Dg.zero 0 (qs.take (i + 1))) :
    s.EntryHistory S W g A D l first (linkChain s.keccak Dg.zero 0 (qs.take first)) := by
  intro next read advanced placed
  have end_ := resolved next read
  have endpoint := last (next.toNat - 1) (by omega) (by omega) placed
  rw [Nat.sub_add_cancel (by omega)] at endpoint
  have len : (qs.take next.toNat).length = next.toNat := by
    rw [List.length_take, Nat.min_eq_left end_]
  refine ⟨(qs.take next.toNat).drop first, ?_, ?_, ?_⟩
  · rw [List.length_drop, len]; omega
  · rw [endpoint]
    have split := congrArg (linkChain s.keccak Dg.zero 0)
      (List.take_append_drop first (qs.take next.toNat))
    rw [linkChain_append, List.take_take, Nat.min_eq_left (Nat.le_of_lt advanced),
      List.length_take, Nat.min_eq_left (by omega), Nat.zero_add] at split
    exact split
  · intro j hj
    rw [List.length_drop, len] at hj
    rw [List.getElem_drop, List.getElem_take]
    exact reads (first+j) (by omega) (by omega)

/-- A missed entry is either caught at a specific link or excluded by
the queue history. The non-wrapping bound is on the actual flow count. -/
theorem Setup.receipt_of_checked {W : World} {first : Nat} {initial : Dg}
    (F : Flat g) (checked : CheckedFlows s.keccak TF St Ex g A D stmt ds es)
    (taken : TakenChain S s.asked g A D l)
    (start : ∀ seq ib ch, St (dgOf g (.ofNat (D + hInstance))) seq ib ch →
      dw g (A 1) vSeq = some (.ofNat seq) → ib = first ∧ ch = initial)
    (inbox : dw g (A 1) vInbox = some (.ofNat first))
    (fits : first + ds.length < 2^64)
    (entries : s.EntryHistory S W g A D l first initial)
    (asked : ChainIn turbo s.asked Dg.zero (inBlocks ds)) :
    s.Receipt W first (dgIn stmt atIns) ∨
      ∃ xs, LinkCollides s.keccak initial first xs ds := by
  obtain ⟨seq, ib, ch, st, atSeq, final, flow⟩ := checked.origin
  obtain ⟨rfl, rfl⟩ := start seq ib ch st atSeq
  cases taken with
  | same old _ =>
    have eq := congrArg UInt64.toNat (Option.some.inj (final.symm.trans (old.trans inbox)))
    rw [lit_toNat fits, lit_toNat (by omega)] at eq
    refine .inl ⟨ds, asked, checked.ins.symm, fun j hj => ?_⟩
    omega
  | advanced next read lt _ _ placed endpoint =>
    have n := congrArg UInt64.toNat (Option.some.inj (final.symm.trans read))
    rw [lit_toNat fits] at n
    rw [wAt_load F inbox, lit_toNat (by omega)] at lt
    obtain ⟨xs, len, link, reads⟩ := entries next read lt placed
    rcases linkChain_eq_or_collide s.keccak _ _ xs ds
        (Nat.add_left_cancel (len.trans n.symm)) ((link.trans endpoint).trans flow.symm) with eq | bad
    · subst xs; exact .inl ⟨ds, asked, checked.ins.symm, reads⟩
    · exact .inr ⟨xs, bad⟩

/-- The current producer certificate names the post-state of the same
statement whose transcript supplies the public entry and exit digests. -/
theorem Setup.checked_committee_settlement
    (T : Tidy' S) (Y : SystemDoes S) (H : Hashes S s.keccak)
    {g0 g' : GuestMem} {c n : Nat} {L : Nat → Nat}
    (B : Began g0 g c A L D l) (W0 : Whole g D l)
    (r : settle.eval S statements (n + 1) 1 g = .ok g')
    (active : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) ≠ some 1)
    {vn vf vq : UInt64} (sc : SoundCommittee g (A 1) vn vf vq)
    (history : CheckInfo s.keccak TF St Ex g (A 7) stmt ds es)
    {prior : Statement Block} {seat : ι → Nat} {unit : Nat}
    (previous : s.net.Final prior)
    (state : s.stateOf (s.producers (dgOf g (.ofNat (D + hPost)))).run.cert =
      dgOf g (.ofNat (D + hPost)))
    (votes : s.HeaderVotes g (A 5) (D + (2 + headerLen)) D seat prior)
    (floor_ : ∀ j, j < vn.toNat → unit ≤
      behind (s.net.table prior).stake (s.net.table prior).voters seat j)
    (threshold : 2 * (s.net.table prior).total < 3 * (vq.toNat * unit)) :
    CheckedFlows s.keccak TF St Ex g A D stmt ds es ∧ TakenChain S s.asked g A D l ∧
      s.Certified (dgIn stmt atPost) := by
  obtain ⟨chk, taken, cert⟩ := s.certified_of_committee_settlement T Y H B W0 r active sc
    previous state votes floor_ threshold
  have checked := history.checked B.flat chk
  refine ⟨checked, taken, ?_⟩
  rw [checked.post, ← chk.post]
  exact cert

#assert_std_axioms Setup.entryHistory_of_queue Setup.receipt_of_checked Setup.checked_committee_settlement
end SolanaLift.SolanaSquared.Whole

-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanCommittee
import SolanaLift.Vault.CleanCarry
import SolanaLift.Vault.CleanKept

/-!
# The entries that a settlement of the seven-instruction vault takes in

A receipt says how far it consumed the inbox (`consumed_to`, at byte 376 of its data) and what the chain over the entries was there
(bytes 344 to 376). `settled_inbox`: of every successful run of the handler,

* where it consumed nothing, the receipt's chain is zero;
* where it consumed all there is, the receipt's chain is the one the vault holds;
* otherwise it is the one in the record of the last entry consumed, an account of the program's with the tag of a record and that number.

The words are those of the accounts that the run was given. That the chain in the vault and in a record is the hash of the records before it is
what `OP_ENQUEUE` wrote, and is not said here.

`settled_is_vault`: the account that a settlement moves is a vault of the program.
-/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit OrderFill RootProof

set_option autoImplicit false
set_option maxRecDepth 6000

/-- What the receipt says of the inbox is what the vault or the record of the last entry says. -/
def InboxNamed (g : GuestMem) (A : Nat → Nat) (D l : Nat) : Prop :=
  ∃ was to, wd g (A 1 + (aData + v3ConsumedSeq)) = some was ∧ wd g (A 2 + (aData + 376)) = some to ∧
    ((to = was ∧ Zero32 g (A 2) (aData + 344)) ∨
     (to ≠ was ∧ wd g (A 1 + (aData + v3InboxSeq)) = some to ∧ Same32 g (A 2) (aData + 344) g (A 1) (aData + v3InboxChain)) ∨
     (to ≠ was ∧ wd g (A 1 + (aData + v3InboxSeq)) ≠ some to ∧ Same32 g (A 5) aOwner g (D + l) 0 ∧
       wd g (A 5 + aData) = some (Kit.word "SSQINBOX") ∧ wd g (A 5 + (aData + inSeq)) = some (to - 1) ∧
       Same32 g (A 2) (aData + 344) g (A 5) (aData + inChain)))

namespace InboxGate

/-- The branch that reads the record of the last entry consumed. -/
def partway : Stm := .all [
  put cSeq (at_ cConsTo - 1),
  checkInboxRecordAt 322 (acct 1) (acct 5) cSeq,
  same 323 32 (acct 2) (acct 5) (aData + 344) (aData + inChain)]

def gate : Stm :=
  .ite (eq (at_ cConsTo) (vf (acct 1) v3ConsumedSeq))
    (allZero 320 32 (acct 2) (aData + 344))
    (.ite (eq (at_ cConsTo) (vf (acct 1) v3InboxSeq))
      (same 321 32 (acct 2) (acct 1) (aData + 344) (aData + v3InboxChain))
      partway)

/-- The checks after `consumed_to` is read. -/
def rest : Stm := .all ((settle.list.take 32).drop 22)

theorem rest_in : Stm.seq (put cConsTo (w8 (acct 2) (aData + 376))) rest ∈ checks.atoms := by decide +kernel
theorem gate_in : gate ∈ rest.atoms := by decide +kernel

/-- What the checks after it write is of the handler's words, and never `consumed_to`. -/
theorem rest_foot : (match rest.foot with
    | some W => W.all fun w => heap + 288 ≤ w.1 && w.1 + w.2 ≤ heap + 32768 && (cConsTo + 8 ≤ w.1 || w.1 + w.2 ≤ cConsTo)
    | none => false) = true := by decide +kernel

end InboxGate

open InboxGate in
section
variable {S : Runtime} {g0 g u m : GuestMem} {A L : Nat → Nat} {n d D l : Nat}

private theorem zero_words {r : Nat} {a : E} {oa : Nat} {x y : GuestMem} {fs : List Stm}
    (h : (allZero r 32 a oa).eval S fs (n + 1) d x = .ok y) : ∀ j, j < 4 → (w8 a (oa + 8 * j)).val x = some 0 := by
  have pc : pieces 32 = [(.b8, 8 * 0), (.b8, 8 * 1), (.b8, 8 * 2), (.b8, 8 * 3)] := by decide
  unfold allZero at h
  rw [pc] at h
  simp only [List.map_cons, List.map_nil] at h
  obtain ⟨x1, a0, h1⟩ := all_ok h
  obtain ⟨t0, e0⟩ := must_ok a0
  obtain ⟨x2, a1, h2⟩ := all_ok h1
  obtain ⟨t1, e1⟩ := must_ok a1
  obtain ⟨x3, a2, h3⟩ := all_ok h2
  obtain ⟨t2, e2⟩ := must_ok a2
  obtain ⟨t3, -⟩ := must_ok h3
  subst e0 e1 e2
  have z : ∀ {e : E}, (eq e 0).val x3 = some true → e.val x3 = some 0 := fun t => by
    obtain ⟨x, hx, e⟩ := eq_held t
    cases e
    exact hx
  intro j hj
  match j, hj with
  | 0, _ => exact z t0
  | 1, _ => exact z t1
  | 2, _ => exact z t2
  | 3, _ => exact z t3
  | j + 4, hj => omega

theorem inbox_held (T : Tidy S) (B : Began g0 g 7 A L D l) (h : checks.eval S statements (n + 1) d g = .ok u) : InboxNamed g A D l := by
  have F := B.flat
  have v := B.walked.acct_points (i := 1) (by decide)
  have p := B.walked.acct_points (i := 2) (by decide)
  have q := B.walked.acct_points (i := 5) (by decide)
  obtain ⟨m0, _, f0, F0, e0⟩ := atoms_held T checks_quiet F h rest_in
  obtain ⟨m1, put1, tail⟩ := Res.bind_ok (show ((put cConsTo (w8 (acct 2) (aData + 376))).eval S statements (n + 1) d m0).bind
    (fun g => rest.eval S statements (n + 1) d g) = _ from e0)
  obtain ⟨to, hto, noted, k1⟩ := put_word (p := cConsTo) (by decide) F0 put1
  rw [w8, acct, sees_val f0 F (p.sees_ld .b8 (by decide)), p.ld, ofNat_off _ (by decide)] at hto
  have foot := rest_foot
  split at foot
  case h_2 => cases foot
  rename_i W hW
  obtain ⟨x, y, kx, e⟩ := atoms_ok T rest W hW m1 _ k1.flat tail gate gate_in
  have inside : ∀ w ∈ W, (heap + 288 ≤ w.1 ∧ w.1 + w.2 ≤ heap + 32768) ∧ (cConsTo + 8 ≤ w.1 ∨ w.1 + w.2 ≤ cConsTo) := fun w hw => by
    simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using List.all_eq_true.mp foot w hw
  have f1 : Found g m1 := Found.trans f0 (show Found m0 m1 from ⟨_, by decide +kernel, k1⟩)
  have fx : Found g x := Found.trans f1 (show Found m1 x from ⟨W, fun w hw => (inside w hw).1, kx⟩)
  have held : (at_ cConsTo).val x = some to := by
    rw [at_val, kx.wd k1.flat (p := cConsTo) (by decide) (fun w hw => (inside w hw).2)]
    exact noted
  have rd : ∀ {i a : Nat}, Points g (table + 8 * i) (.ofNat a) → ∀ {w : GuestMem}, Found g w → ∀ {o : Nat}, o < 32768 →
      (w8 (acct i) o).val w = wd g (a + o) := fun P w f o ho => by
    rw [w8, acct, sees_val f F (P.sees_ld .b8 ho), P.ld, ofNat_off _ ho]; rfl
  change (match (eq (at_ cConsTo) (vf (acct 1) v3ConsumedSeq)).val x with
    | none => Res.no
    | some true => (allZero 320 32 (acct 2) (aData + 344)).eval S statements (n + 1) d x
    | some false => (match (eq (at_ cConsTo) (vf (acct 1) v3InboxSeq)).val x with
      | none => Res.no
      | some true => (same 321 32 (acct 2) (acct 1) (aData + 344) (aData + v3InboxChain)).eval S statements (n + 1) d x
      | some false => partway.eval S statements (n + 1) d x)) = _ at e
  split at e
  · cases e
  · rename_i t
    obtain ⟨z, h1, h2⟩ := eq_held t
    cases held.symm.trans h1
    rw [vf, rd v fx (by decide)] at h2
    refine ⟨to, to, h2, hto, .inl ⟨rfl, fun j hj => ?_⟩⟩
    have w := zero_words e j hj
    rwa [rd p fx (by simp only [aData]; omega)] at w
  · rename_i t
    obtain ⟨z, was, h1, h2, ne⟩ := eq_false t
    cases held.symm.trans h1
    rw [vf, rd v fx (by decide)] at h2
    refine ⟨was, to, h2, hto, .inr ?_⟩
    split at e
    · cases e
    · rename_i t
      obtain ⟨z, h1, h3⟩ := eq_held t
      cases held.symm.trans h1
      rw [vf, rd v fx (by decide)] at h3
      refine .inl ⟨ne, h3, fun j hj => ?_⟩
      obtain ⟨w, a, b⟩ := (same_words e).2 j hj
      rw [rd p fx (by simp only [aData]; omega)] at a
      rw [rd v fx (by simp only [aData, v3InboxChain]; omega)] at b
      exact ⟨w, a, b⟩
    · rename_i t
      obtain ⟨z, tip, h1, h3, ne'⟩ := eq_false t
      cases held.symm.trans h1
      rw [vf, rd v fx (by decide)] at h3
      refine .inr ⟨ne, fun h => ne' (Option.some.inj (h.symm.trans h3)), ?_⟩
      obtain ⟨m2, e1, e⟩ := all_ok (show (Stm.all [put cSeq (at_ cConsTo - 1), checkInboxRecordAt 322 (acct 1) (acct 5) cSeq,
        same 323 32 (acct 2) (acct 5) (aData + 344) (aData + inChain)]).eval S statements (n + 1) d x = _ from e)
      obtain ⟨seq, hs, wrote, k2⟩ := put_word (p := cSeq) (by decide) kx.flat e1
      obtain ⟨a, b, ha, hb, rfl⟩ := E.bin_some hs
      cases ha.symm.trans held
      cases hb
      have f2 : Found g m2 := Found.trans fx (show Found x m2 from ⟨_, by decide +kernel, k2⟩)
      obtain ⟨m3, e2, e3⟩ := all_ok e
      have k3 := foot_keeps T _ _ _ _ (show (checkInboxRecordAt 322 (acct 1) (acct 5) cSeq).foot = some _ from rfl) _ _ k2.flat e2
      have f3 : Found g m3 := Found.trans f2 (show Found m2 m3 from ⟨_, by decide +kernel, k3⟩)
      obtain ⟨y1, own, r1⟩ := all_ok e2
      obtain ⟨s1, words⟩ := same_words own
      obtain ⟨y2, c1, r2⟩ := all_ok r1
      obtain ⟨-, s2⟩ := must_ok c1
      obtain ⟨y3, c2, r3⟩ := all_ok r2
      obtain ⟨tag, s3⟩ := must_ok c2
      obtain ⟨y4, c3, -⟩ := all_ok r3
      obtain ⟨num, -⟩ := must_ok c3
      rw [s3, s2, s1] at num
      rw [s2, s1] at tag
      refine ⟨fun j hj => ?_, ?_, ?_, fun j hj => ?_⟩
      · obtain ⟨w, a, b⟩ := words j hj
        have pr := B.walked.prog_points
        rw [rd q f2 (by simp only [aOwner]; omega)] at a
        rw [pid, w8, sees_val f2 F (pr.sees_ld .b8 (by omega)), pr.ld, ofNat_off _ (by omega)] at b
        exact ⟨w, a, b⟩
      · obtain ⟨w, a, b⟩ := eq_held tag
        cases b
        rwa [rd q f2 (by decide)] at a
      · obtain ⟨w, a, b⟩ := eq_held num
        rw [at_val, wrote] at b
        cases b
        rwa [rd q f2 (by decide)] at a
      · obtain ⟨w, a, b⟩ := (same_words e3).2 j hj
        rw [rd p f3 (by simp only [aData]; omega)] at a
        rw [rd q f3 (by simp only [aData, inChain]; omega)] at b
        exact ⟨w, a, b⟩

/-- **The entries of a settlement are the inbox's.** -/
theorem settled_inbox {c : Nat} (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l)
    (r : settle.eval S statements (n + 1) d g = .ok m) : InboxNamed g A D l := by
  obtain ⟨rfl, -⟩ := settled_roots T Y B r
  obtain ⟨u, h, -⟩ := splitAtChecks r
  exact inbox_held T.tidy B h

/-- The account that a settlement moves is a vault of the program. -/
theorem settled_is_vault {c : Nat} (T : Tidy' S) (Y : SystemDoes S) (B : Began g0 g c A L D l)
    (r : settle.eval S statements (n + 1) d g = .ok m) : IsVault g (D + l) (A 1) := by
  obtain ⟨rfl, -⟩ := settled_roots T Y B r
  obtain ⟨u, h, -⟩ := splitAtChecks r
  have p := B.walked.acct_points (i := 1) (by decide)
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · obtain ⟨z, hz, hz'⟩ := same_given T.tidy checks_quiet B.flat h (r := 10) (oa := aOwner) (ob := 0) p B.walked.prog_points
      (by decide) (by decide) (by decide +kernel) j hj
    have a : aOwner = 40 := rfl
    rw [at8, ofNat_off _ (by omega)] at hz hz'
    rw [Nat.zero_add] at hz'
    exact ⟨z, hz, hz'⟩
  · obtain ⟨x, hx, e⟩ := eq_held (must_given T.tidy checks_quiet B.flat h (r := 11) (t := eq (w8 (acct 1) aLen) (lit vaultV3Len))
      (p.sees_ld .b8 (by decide)) trivial (by decide +kernel))
    cases e
    rw [w8, acct, p.ld, ofNat_off _ (by decide)] at hx
    exact hx
  · obtain ⟨x, hx, e⟩ := eq_held (must_given T.tidy checks_quiet B.flat h (r := 12) (t := eq (w8 (acct 1) aData) (.lit (Kit.word "SSQVAULT")))
      (p.sees_ld .b8 (by decide)) trivial (by decide +kernel))
    cases e
    rw [w8, acct, p.ld, ofNat_off _ (by decide)] at hx
    exact hx

end

#assert_std_axioms inbox_held settled_inbox settled_is_vault

end SolanaLift.Vault.Clean

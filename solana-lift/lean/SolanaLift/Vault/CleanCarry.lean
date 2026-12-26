-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.CleanRoots
import SolanaLift.Vault.CleanDispatch

/-!
# Account continuity between consecutive vault runs

Between two recorded runs, `Life.other` may change the world any number of
times. Follow the account backwards from the later run. An account newly
assigned to the program by someone else would have a zero first word.
The settlement's check of the vault magic rules that case out.
-/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit OrderFill RootProof
open PanZk.Zkvm.SolanaSquared.Book (Dg Asked)

set_option autoImplicit false

variable {day S : Runtime} {K : List UInt8 → Nat → UInt64} {I : Dg} {Vs : Dg → Prop}
  {Q : Asked} {out : Assembled} {runs : List Past_} {now : Nat} {W W' : World}

theorem tidy_of_member (h : Life day K Q I Vs out runs now W) {r : Past_} (hr : r ∈ runs) :
    Tidy r.runtime := by
  induction h with
  | deployed => cases hr
  | other _ _ _ _ _ _ ih => exact ih hr
  | ran _ _ host _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact host.tidy.tidy
    · exact ih hr

private theorem latest {r : Past_} {tail : List Past_}
    (h : Life day K Q I Vs out runs now W) (head : runs = r :: tail) {v : Dg}
    (own : (W v).own I) (len : 8 ≤ (W v).len) (tag : (W v).w 0 ≠ some 0) :
    (r.after v).Like (W v) := by
  induction h with
  | deployed => cases head
  | ran =>
    cases head
    exact Acc.Like.refl _
  | @other _ _ _ W W' _ _ _ owned made _ ih =>
    have same : (W v).Like (W' v) := by
      by_cases live : (W v).own I ∧ (W v).len ≠ 0 ∧ Funded (W v)
      · exact (owned v live.1 live.2.1 live.2.2).1
      · exact ((made v live own len).resolve_left tag).2
    have long : 8 ≤ (W v).len := by rw [← same.len_]; exact len
    have magic : (W v).w 0 ≠ some 0 := by rw [← same.data 0 long]; exact tag
    exact (ih head (same.own_.mp own) long magic).trans_ same

/-- `Life` lists calls in reverse order. All intermediate changes preserve
the data of the vault whose header the newer call accepted. -/
theorem carry {newer older : Past_} {front back : List Past_}
    (h : Life day K Q I Vs out runs now W) (adj : runs = front ++ newer :: older :: back)
    {v : Dg} (own : (newer.before v).own I) (len : 8 ≤ (newer.before v).len)
    (tag : (newer.before v).w 0 ≠ some 0) :
    (older.after v).Like (newer.before v) := by
  induction h generalizing front with
  | deployed => cases front <;> cases adj
  | other _ _ _ _ _ _ ih => exact ih adj
  | ran was _ _ _ _ _ _ _ ih =>
    cases front with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at adj
      obtain ⟨rfl, runs⟩ := adj
      exact latest was runs own len tag
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at adj
      exact ih adj.2

/-- The vault owner, length and nonzero first word are checked by the
settlement itself, before the first account write. -/
theorem settlement_owned {g0 g m : GuestMem} {A L : Nat → Nat} {c D l : Nat}
    (T : Tidy S) (B : Began g0 g c A L D l)
    (turn : Turn day S K I Vs Q W W' g m c A D l) (act : Dispatched S g m opSettle) :
    (W (keyOf_ g A 1)).own I ∧ 8 ≤ (W (keyOf_ g A 1)).len ∧ (W (keyOf_ g A 1)).w 0 ≠ some 0 := by
  cases act with
  | settle r =>
    obtain ⟨u, h, _⟩ := splitAtChecks r
    have count := counted (r := 300) (N := 7) T checks_quiet B h (by decide) (by decide +kernel)
    subst c
    have same := (turn.given_ 1 (by decide)).1
    have p := B.walked.acct_points (i := 1) (by decide)
    have vaultLen := (lengths T B.flat B.walked h).1
    have long : 8 ≤ (W (keyOf_ g A 1)).len := by rw [← same.len_, vaultLen]; decide
    refine ⟨same.own_.mp ?_, long, ?_⟩
    · rw [← turn.prog]
      apply (own_iff turn.whole B (i := 1) (by decide)).2
      intro j hj x hx y hy
      obtain ⟨z, hz, hz'⟩ := same_given T checks_quiet B.flat h
        (r := 10) (oa := aOwner) (ob := 0) p B.walked.prog_points
        (by decide) (by decide) (by decide +kernel) j hj
      have a : aOwner = 40 := rfl
      rw [at8, ofNat_off _ (by omega)] at hz hz'
      rw [Nat.zero_add] at hz'
      exact Option.some.inj ((hx.symm.trans hz).trans (hz'.symm.trans hy))
    · have check := must_given T checks_quiet B.flat h (r := 12)
        (t := eq (w8 (acct 1) aData) (.lit (Kit.word "SSQVAULT")))
        (p.sees_ld .b8 (by decide)) trivial (by decide +kernel)
      obtain ⟨x, hx, word⟩ := eq_held check
      cases word
      rw [w8, acct, p.ld, ofNat_off _ (by decide)] at hx
      rw [← same.data 0 long]
      have magic : (Acc.mk g (A 1)).w 0 = some (Kit.word "SSQVAULT") := hx
      rw [magic]
      decide

#assert_std_axioms tidy_of_member carry settlement_owned

end SolanaLift.Vault.Clean

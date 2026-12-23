-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.UnimodularClearing

/-!
# How many corrupt members a clearing's solvency survives

`UnimodularClearing` has two ledgers: `LedgerStep` resolves a batch with valid, netted entries only, and `CorruptStep` with
any. Here a resolve carries the signatures of a committee, and an honest member signs one only when it has checked it
(`Committee.Certifies`).

* `solvent_iff`: the claims on the vault equal the vault along every run of every market **iff** fewer members are corrupt than
  a certificate has signers. With certificates of `f + 1` signers that is at most `f` (`solvent_iff_le_f`).
* Whoever signs, each step is one of `CorruptStep`, so what `corrupt_committee_individual_trader_safe` says of one trader needs no
  bound on the corrupt (`any_committee_trader_safe`).
* `audited_solvent`: a receiver that checks a resolve itself needs no committee for solvency.
-/

namespace PanZk.Bushel.UnimodularClearing

set_option autoImplicit false

/-- Distinct numbers, all in `m`, are no more than `m`. -/
theorem AllDistinct.length_le : ∀ {l m : List Nat}, AllDistinct l → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, m, h, sub => by
    have hx : x ∈ m := sub x List.mem_cons_self
    have rest : xs.length ≤ (m.erase x).length := AllDistinct.length_le h.2 fun y hy =>
      (List.mem_erase_of_ne (fun e : y = x => h.1 (e ▸ hy))).2 (sub y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at rest
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

/-- Members `0 .. size - 1`, the number of signers a certificate needs, and who is corrupt. -/
structure Committee where
  size : Nat
  quorum : Nat
  corrupt : List Nat

/-- The corrupt are distinct members. -/
structure Committee.Ok (C : Committee) : Prop where
  distinct : AllDistinct C.corrupt
  members : ∀ i ∈ C.corrupt, i < C.size

/-- `signers` certify something. An honest one signs only when `good`; a corrupt one always may. -/
structure Committee.Certifies (C : Committee) (signers : List Nat) (good : Prop) : Prop where
  distinct : AllDistinct signers
  members : ∀ i ∈ signers, i < C.size
  quorum : C.quorum ≤ signers.length
  honest : ∀ i ∈ signers, i ∉ C.corrupt → good

/-- A certificate has an honest signer when the corrupt are too few to sign one alone. -/
theorem Committee.Certifies.good {C : Committee} {signers : List Nat} {good : Prop} (h : C.Certifies signers good)
    (few : C.corrupt.length < C.quorum) : good := by
  refine Classical.byContradiction fun bad => ?_
  have := h.distinct.length_le (m := C.corrupt) fun i hi => Classical.byContradiction fun hn => bad (h.honest i hi hn)
  have := h.quorum
  omega

/-- What an honest member checks of an act before it signs: the entries of a resolve are deposits' own fills, and net. -/
def Checked (M : Market) (s : LedgerSt) (act : LedgerAct) : Prop := ResolveCanonical s act ∧ ResolveNetted M s act

/-- The runs of the ledger whose resolves a committee certified. -/
inductive CommitteeRuns (M : Market) (C : Committee) : LedgerSt → LedgerSt → Prop
  | refl (s : LedgerSt) : CommitteeRuns M C s s
  | step {s t u : LedgerSt} (act : LedgerAct) (signers : List Nat) :
      CorruptStep M s act t → C.Certifies signers (Checked M s act) → CommitteeRuns M C t u → CommitteeRuns M C s u

theorem CommitteeRuns.netted {M : Market} {C : Committee} (few : C.corrupt.length < C.quorum) {s u : LedgerSt}
    (h : CommitteeRuns M C s u) : NettedCorruptRuns M s u := by
  induction h with
  | refl s => exact .refl s
  | step act signers hs hc _ ih => exact .step act hs (hc.good few).1 (hc.good few).2 ih

/-- Enough corrupt members certify any run at all. -/
theorem CorruptRuns.certified {M : Market} {C : Committee} (ok : C.Ok) (many : C.quorum ≤ C.corrupt.length) {s u : LedgerSt}
    (h : CorruptRuns M s u) : CommitteeRuns M C s u := by
  induction h with
  | refl s => exact .refl s
  | step act hs _ ih => exact .step act C.corrupt hs ⟨ok.distinct, ok.members, many, fun i hi hn => absurd hi hn⟩ ih

/-- **The trust boundary.** The claims on the vault are what it holds, in every market and along every run, exactly when the
corrupt are fewer than the signers of a certificate. -/
theorem solvent_iff {C : Committee} (ok : C.Ok) :
    (∀ (M : Market) (s : LedgerSt), CommitteeRuns M C initLedger s → ∀ a, totalExercisableClaims M s a = s.vault a) ↔
      C.corrupt.length < C.quorum := by
  constructor
  · intro solvent
    refine Classical.byContradiction fun many => ?_
    obtain ⟨s, run, v, c, _⟩ := witness_corrupt_committee_breaks_conservation
    have := solvent _ s (run.certified ok (by omega)) 20
    omega
  · intro few M s run
    exact netted_corrupt_run_conserves_value M (run.netted few)

/-- With certificates of `f + 1` signers, solvency stands exactly up to `f` corrupt members. -/
theorem solvent_iff_le_f {C : Committee} (ok : C.Ok) (f : Nat) (q : C.quorum = f + 1) :
    (∀ (M : Market) (s : LedgerSt), CommitteeRuns M C initLedger s → ∀ a, totalExercisableClaims M s a = s.vault a) ↔
      C.corrupt.length ≤ f := by
  rw [solvent_iff ok, q]; omega

/-- One trader needs no bound: whoever certified the run up to `s`, and whoever certifies the next step, an unspent deposit stays,
is refunded as it was paid in, or is settled within its own limit at the published price. -/
theorem any_committee_trader_safe {M : Market} {C : Committee} {s t : LedgerSt} {act : LedgerAct} {signers : List Nat}
    (_run : CommitteeRuns M C initLedger s) (hstep : CorruptStep M s act t) (_cert : C.Certifies signers (Checked M s act))
    (noteId asset amt : Nat) (terms : DepositTerms) (hnote : s.notes[noteId]? = some (.deposit asset amt terms))
    (hunspent : noteId ∉ s.spent) :
    (noteId ∉ t.spent ∧ t.notes[noteId]? = some (.deposit asset amt terms)) ∨
    (act = .refundDeposit noteId ∧ t.notes = s.notes ++ [.ordinary asset amt terms.payoutOwner] ∧ t.spent = noteId :: s.spent) ∨
    ∃ pStar fill, act = .settleDeposit noteId ∧ LimitSafeSettle M s t noteId asset amt terms pStar fill :=
  corrupt_committee_individual_trader_safe M noteId asset amt terms hnote hunspent hstep

/-- A receiver that checks every resolve itself: solvency is its own check's, and no committee's. -/
theorem audited_solvent {M : Market} {s : LedgerSt} (run : NettedCorruptRuns M initLedger s) (a : Nat) :
    totalExercisableClaims M s a = s.vault a :=
  netted_corrupt_run_conserves_value M run a

#assert_std_axioms AllDistinct.length_le Committee.Certifies.good CommitteeRuns.netted CorruptRuns.certified solvent_iff
  solvent_iff_le_f any_committee_trader_safe audited_solvent

end PanZk.Bushel.UnimodularClearing

/-
# `Dsig.Piop.PiopSoundBusTeeth` — `piop_sound`'s hypotheses on a bus, and the bus teeth

A one-pull descriptor (`toyBus`): table `s` with a committed column `x` on two rows, table `r`
with the preprocessed index `v` and a committed multiplicity `m`, and the LogUp pull
`[x] ⊆ [v]` with selector `1`. Over `Fp61` with `ι = id`, challenges `alpha, beta, mu_s, mu_r`.

* `toyBus_valid`, `toyBus_good_sat`, `toyBus_bad_unsat`: the descriptor validates; `x = [0, 1]`,
  `m = [1, 1]` satisfies it, `m = [1, 0]` does not.
* `toyBus_honest_runGood`: the honest prover's run on the satisfying tables is counted by
  `piop_sound` (it accepts and every claim holds), so the counted event is inhabited.
* `toyBus_piopErr`: the error numerator is `5`.
* `tooth_gkr_leaf`: on the unsatisfying tables, a prover whose top messages give balanced
  roots `(0, 1)` and whose claims are true passes a verifier without the GKR leaf check; the
  real verifier rejects it at the leaf check of table `s`. This is the check `gkrV_sound`'s
  conclusion depends on.
* `tooth_balance`: on the unsatisfying tables, the honest GKR (true roots, true claims) passes a
  verifier without the balance check; the real verifier rejects it as unbalanced. This is the
  event `logup_count` bounds.
* `balance_zero_root`: the balance check's zero-denominator branch on a zero root.
-/
import Dsig.Piop.PiopSoundSat
import Dsig.Piop.PiopSoundTeeth

namespace Dsig.Piop.Verifier

open Dsig.Ir Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

def toyBus : CanonicalDescriptor :=
  { tables := [{ name := "s", logRows := 1, columns := [.committed "x"] },
               { name := "r", logRows := 1, columns := [.preprocessedIndex "v", .committed "m"] }]
    polyGates := []
    logupPulls := [{ name := "p", source := "s", target := "r", selector := .const 1,
                     multiplicity := "m", sourceTuple := [.col "x"], targetTuple := [.col "v"] }]
    linmemBuses := [], beforeBounds := [], keccakCalls := [] }

/-- Column `x` from `xs`, every other column from `ms`. -/
def asg (xs ms : List Nat) : TableAssignment := fun _ c j =>
  if c = "x" then f (xs.getD j 0) else f (ms.getD j 0)

theorem toyBus_valid : validateDescriptor toyBus = .ok () := by rfl

theorem toyBus_good_sat : Sat toyBus (colX []) (asg [0, 1] [1, 1]) := by decide

theorem toyBus_bad_unsat : ¬ Sat toyBus (colX []) (asg [0, 1] [1, 0]) := by decide

/-- The honest prover on `x = xs`, `m = ms`: per table its leaves `(p0, p1, q0, q1)` on the two
rows, then the multilinear evaluation of its committed column at the GKR point. -/
def busP (xs ms : List Nat) : List Fp61 → Nat → List Fp61 := fun pre k =>
  let a := pre.getD 0 zero
  match k with
  | 0 => [one, one, sub a (f (xs.getD 0 0)), sub a (f (xs.getD 1 0))]
  | 1 => [mle (fun j => f (xs.getD j 0)) [pre.getD 2 zero]]
  | 2 => [neg (f (ms.getD 0 0)), neg (f (ms.getD 1 0)), sub a (f 0), sub a (f 1)]
  | 3 => [mle (fun j => f (ms.getD j 0)) [pre.getD 3 zero]]
  | _ => []

/-- A prover with fixed top messages and true evaluations. -/
def fakeTopP (xs ms : List Nat) (topS topR : List Fp61) : List Fp61 → Nat → List Fp61 :=
  fun pre k => match k with
  | 0 => topS
  | 2 => topR
  | _ => busP xs ms pre k

def busU : List Fp61 := [f 11, f 12, f 13, f 14]

theorem toyBus_numChallenges : numChallenges toyBus = 4 := by decide

theorem toyBus_honest_runGood :
    RunGood (id : Fp61 → Fp61) (busP [0, 1] [1, 1]) toyBus (colX []) (asg [0, 1] [1, 1]) [] busU
      = true := by
  decide +kernel

theorem toyBus_piopErr : piopErr toyBus = 5 := by decide

/-! ## Weakened verifiers -/

section Weak

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) {σ : Type} (ch : Chan F σ)

/-- `gkrV` without the leaf check. -/
def gkrVNoLeaf (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (_alpha : F) (_bp : List F) (ti : Nat) (s : σ) :
    Except Err ((List ((Nat × Nat) × (F × F)) × List (Claim F)) × σ) := do
  let t := d.tables.getD ti ⟨"", 0, []⟩
  let tms := termsOf d ti
  let K := tms.length
  let (top, s) ← ch.recv s labelTop (4 * K)
  let (mu, s) ← ch.draw s
  let ((_, pt), s) ← gkrLayers ι ch ti K (t.logRows - 1) 1 (line top mu K) [mu] s
  let refs := refsOf t (tms.flatMap (fun bk => termNames (termAt d bk)))
  let ((_, cls), s) ← readEvals ι ch d pub deferred ti refs pt s
  .ok ((tms.zip (roots top K), cls), s)

/-- `verify` with its GKR step replaced by `g` and its balance check optional. -/
def verifyWith
    (g : CanonicalDescriptor → TableAssignment → List (Nat × Nat) → F → List F → Nat → σ →
      Except Err ((List ((Nat × Nat) × (F × F)) × List (Claim F)) × σ))
    (bal : Bool) (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (s : σ) : Except Err (List (Claim F)) := do
  if !deferredOk d deferred then throw .deferred
  let s ← blobs ch (commitTables d) s
  let (alpha, s) ← ch.draw s
  let (beta, s) ← ch.draw s
  let bp := powers beta (maxArity d)
  let (zcl, s) ← mapM' (zerocheckV ι ch d pub deferred) (zcTables d) s
  let (gk, s) ← mapM' (fun ti s => do
      let ((rs, cls), s) ← g d pub deferred alpha bp ti s
      .ok ([(rs, cls)], s)) (gkrTables d) s
  ch.finish s
  let rts := gk.flatMap Prod.fst
  let rootOf : Nat → Nat → F × F := fun bi k =>
    match rts.find? (fun (bk, _) => bk == (bi, k)) with
    | some (_, r) => r
    | none => (zero, zero)
  if bal then balance rootOf (buses d)
  .ok (zcl ++ gk.flatMap Prod.snd)

end Weak

/-- `verifyWith` with the real GKR step and the balance check is `verify`. -/
theorem verifyWith_real {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) {σ : Type}
    (ch : Chan F σ) (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (s : σ) : verifyWith ι ch (gkrV ι ch) true d pub deferred s = verify ι ch d pub deferred s := rfl

/-- Accepts with every claim holding on `C`. -/
def accGood (r : Except Err (List (Claim Fp61))) (C : TableAssignment) : Bool :=
  match r with
  | .ok cls => decide (ClaimsOk id toyBus (colX []) C [] cls)
  | .error _ => false

/-- **GKR leaf tooth.** Top messages `[0, 0, 1, 1]` give each table the root `(0, 1)`, which
balance; the claims are the true evaluations. Without the leaf check the verifier accepts on
the unsatisfying tables; with it, it rejects at table `s`. -/
theorem tooth_gkr_leaf :
    accGood (verifyWith id (interactive (fakeTopP [0, 1] [1, 0] [zero, zero, one, one]
        [zero, zero, one, one])) (gkrVNoLeaf id (interactive (fakeTopP [0, 1] [1, 0]
        [zero, zero, one, one] [zero, zero, one, one]))) true toyBus (colX []) [] ⟨[], busU, 0⟩)
      (asg [0, 1] [1, 0]) = true ∧
    (match verify id (interactive (fakeTopP [0, 1] [1, 0] [zero, zero, one, one]
        [zero, zero, one, one])) toyBus (colX []) [] ⟨[], busU, 0⟩ with
      | .error (.gkrLeaf 0) => true
      | _ => false) = true := by
  constructor <;> decide +kernel

/-- **Balance tooth.** The honest GKR on the unsatisfying tables (true roots, true claims)
passes the verifier without the balance check; the real verifier rejects bus `0` as
unbalanced. -/
theorem tooth_balance :
    accGood (verifyWith id (interactive (busP [0, 1] [1, 0]))
        (gkrV id (interactive (busP [0, 1] [1, 0]))) false toyBus (colX []) [] ⟨[], busU, 0⟩)
      (asg [0, 1] [1, 0]) = true ∧
    (match verify id (interactive (busP [0, 1] [1, 0])) toyBus (colX []) [] ⟨[], busU, 0⟩ with
      | .error (.unbalanced [0]) => true
      | _ => false) = true := by
  constructor <;> decide +kernel

/-- The balance check's zero-denominator branch, which the differential KAT cannot reach
(an honest or tampered proof reaches the balance check with true roots, and those vanish only if
`alpha` hits a compressed tuple): a zero root makes bus `0` fail with `zeroDen`, before any
numerator is looked at. -/
theorem balance_zero_root :
    (match balance (fun _ k => if k = 0 then ((zero : Fp61), zero) else (one, one)) (buses toyBus) with
      | .error (.zeroDen 0) => true
      | _ => false) = true := by
  decide

end Dsig.Piop.Verifier

-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3WitnessSwap

/-!
What it means for an S03 or ExitP packet to hide the spend, and which parts
of that statement are theorems.

**The observer** reads the public statement (scope, root, two nullifiers,
three output commitments, public asset, amount, recipient, memo hash) and the
complete released packet, or learns that nothing was released. **Secret** are
the note openings, salts, spend key, policy root, paths and which input is the
zero-value one. **Hiding** is honest-verifier simulation made non-interactive:
a sampler that reads the statement and never the witness produces every
release with the multiplicity the prover does. Every theorem below is
quantified over all witness-dependent data and all coins. Equality of
distributions is equality of multiplicities over a full list of ideal coins.
It is perfect at each stage that is proved. The stages that are not proved
here are listed with the owner of each hypothesis.

1. `s03_tape`: one externally fixed tape, for every witness and all coins.
   Beyond a non-Boolean first gate challenge its hypotheses are the fields of
   `P3Privacy.Maps`, supplied through a column certificate.
   * `embed`, `H`, `W` with `embXor`, `hXor`, `wXor`. `W` is the first 43
     wiring fields and `H` the opening measurement. `W` is defined from the
     prover in P3HidingMaps.lean (`s03Wire`): `wire_add` gives its
     additivity in the table and `honest` shows the wiring check accepts those
     messages. `H` has no Lean definition tied to the prover yet; the module
     documentation of P3HidingMaps.lean lays out the remaining steps. The Rust
     rank screen models `H` as two projections of the table. The cargo tests
     `fixed_tape_opening_is_affine_in_the_table` and
     `opening_ignores_the_modeled_kernel` replay the stock Plonky3 opening at
     fixed coins and find it XOR-affine in the table and unchanged on the
     kernel of that model.
   * `liftH` with `covers`, and `liftW` with `quiet` and `free`: right
     inverses on the spare masks. These are rank facts about one tape. No
     certificate exists at the real size, where the table has 2^23 bits. The
     screen computes sufficient rank conditions and is not linked to
     `RankColumns.check`. `sampled_views_are_real_prover_outputs` builds the
     lifts for sampled targets at one tape and gets the sampler's fields and
     rows from the real gate, wiring and opening code.
   The tests are measurements at seeded tapes. A proof needs `H` and `W`
   defined in Lean from the opening and the wiring, and the screen shown to
   imply `check`. Owner: the prover implementation.
2. `released`: the tape selected by replay of the prover's own messages, in
   the hybrid where leaf hashes are independent labels. Hypothesis:
   `Implements`, a pointwise link between the Rust prover and the tape fibers.
   Undischarged. The sampler `simulated` enumerates tapes. It is a statement
   about distributions. An efficient sampler programs the oracle instead.
3. From labels to salted Keccak leaves, from ideal coins to one 32-byte seed
   and from a classical random oracle to Keccak: paper arguments in
   docs/notes/p3-salted-simulation.md. `untilHit` is their only Lean step.

ExitP has the same construction at other sizes. Its prover runs the same
screen before release at ExitP's shape, its two measurements are the tests
`exitp_opening_ignores_the_modeled_kernel` and
`exitp_sampled_views_are_real_prover_outputs`, and `s03_tape` is stated for
any number of gate messages. `P3HidingOpening.exit_hiding` is its instance at
one tape, with `P3HidingMaps.exitWire` as `W`.

`shares_cancel` and `share_alone_exposes` record what the XOR share does not
do. A reading taken on both shares determines the same reading of the logical
table. The closing polynomial of the opening is such a reading. The cargo test
`closing_polynomial_reads_the_logical_table` checks it on a real packet.
-/
namespace Dreggference.Evm.P3Hiding
set_option autoImplicit false
open P3Privacy P3GateField P3GatePrivacy Dsig.Piop.CommRingOps

/-! ## One fixed tape -/

/-- One tape of S03 or ExitP. `plain`, `messages` and `offset` carry the
statement and the witness and are arbitrary. The right-hand sampler reads none
of them: `3 + n` uniform gate fields (S03 71, ExitP 65), the opening
measurements of a uniform table and the uniform wiring fields (S03 43,
ExitP 39). -/
theorem s03_tape {b v h q k n : Nat} {t : F} (h₀ : t ≠ zero) (h₁ : t ≠ one)
    (cert : RankColumns b v q k)
    (embed : BitVec b → BitVec v) (H : BitVec v → BitVec h) (W : BitVec v → BitVec q)
    (linE : ∀ x y, embed (x ^^^ y) = embed x ^^^ embed y)
    (linH : ∀ x y, H (x ^^^ y) = H x ^^^ H y)
    (linW : ∀ x y, W (x ^^^ y) = W x ^^^ W y)
    (ok : cert.check embed H W = true)
    (plain : Vec 3) (messages : Vec 3 → Vec n)
    (offset : Fields (192*3) (192*n) → BitVec v)
    {O : Type} (observe : View (192*3) (192*n) h q → O)
    (coins : List (Coins (192*3) (192*n) b v q))
    (distinct : coins.Nodup) (full : ∀ c, c ∈ coins) :
    List.Perm
      (coins.map fun c =>
        let z := offset c.1 ^^^ embed c.2.1
        observe ((gate h₀ h₁ plain messages).send c.1, H z, W z))
      (coins.map fun c => observe (c.1, H c.2.2.1, c.2.2.2)) :=
  cert.exact embed H W linE linH linW ok (gate h₀ h₁ plain messages) offset observe
    coins distinct full

/-! ## What the XOR share leaves exposed -/

variable {n m : Nat}

/-- The same XOR-linear reading of both committed shares gives that reading of
the logical table, whatever the share is. -/
theorem shares_cancel (f : BitVec n → BitVec m) (lin : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (x s : BitVec n) : f (x ^^^ s) ^^^ f s = f x := by
  rw [lin, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- With the share as the only randomness, two logical tables with different
readings never have the same view distribution. The spare words of the
logical table have to supply the masking for such a reading. -/
theorem share_alone_exposes (f : BitVec n → BitVec m)
    (lin : ∀ x y, f (x ^^^ y) = f x ^^^ f y) (x x' : BitVec n) (differ : f x ≠ f x')
    (shares : List (BitVec n)) (some : shares ≠ []) :
    ¬ (shares.map fun s => (f (x ^^^ s), f s)).Perm
        (shares.map fun s => (f (x' ^^^ s), f s)) := by
  intro p
  obtain ⟨s, tail, rfl⟩ := List.exists_cons_of_ne_nil some
  have here : (f (x ^^^ s), f s) ∈ (s :: tail).map fun s => (f (x ^^^ s), f s) :=
    List.mem_map.mpr ⟨s, List.mem_cons_self, rfl⟩
  obtain ⟨s', _, e⟩ := List.mem_map.mp (p.mem_iff.mp here)
  apply differ
  have sum := congrArg (fun v : BitVec m × BitVec m => v.1 ^^^ v.2) e
  simpa only [shares_cancel f lin] using sum.symm

/-! ## The tape selected by replay -/

variable {b v h q : Nat} {m n : Nat} {T O : Type}

/-- One externally fixed challenge tape, with its algebraic hypotheses.
The output test may use the entire measured view. None drops inconsistent
replays and any packet withheld by the screen. -/
structure Fiber (T O : Type) (m n b v h q : Nat) where
  maps : T → Maps b v h q
  release : T → View m n h q → Option O

/-- The witness-dependent part of one prover. -/
structure Source (T : Type) (m n v : Nat) where
  gate : T → Gate m n
  offset : T → Fields m n → BitVec v

variable (f : Fiber T O m n b v h q) (w : Source T m n v)
variable (coins : List (Coins m n b v q))

def successful (ts : List T) : List O :=
  ts.flatMap fun t =>
    (coins.map (real (w.gate t) (f.maps t) (w.offset t))).filterMap (f.release t)

/-- Reads the public fiber and the coins only. -/
def simulated (ts : List T) : List O :=
  ts.flatMap fun t =>
    (coins.map (sim (f.maps t))).filterMap (f.release t)

/-- Multiplicities across all passing transcript fibers. No independence
between the release predicate and algebraic observations is required. -/
theorem replay (distinct : coins.Nodup) (full : ∀ r, r ∈ coins) (ts : List T) :
    (successful f w coins ts).Perm (simulated f coins ts) := by
  induction ts with
  | nil => exact List.Perm.nil
  | cons t ts ih =>
    have hp := P3Privacy.exact (w.gate t) (f.maps t) (w.offset t) id coins distinct full
    simp only [Function.id_comp] at hp
    simp only [successful, simulated, List.flatMap_cons] at *
    exact (hp.filterMap (f.release t)).append ih

/-- Pointwise implementation obligation. A publishing run has one
consistent replay. A withheld run has none. -/
def Implements (ts : List T) (run : Coins m n b v q → Option O) : Prop :=
  ∀ r, ts.filterMap (fun t => f.release t (real (w.gate t) (f.maps t) (w.offset t) r))
    = (run r).toList

private theorem commute (a b c d : List O) (ih : d.Perm (b ++ c)) :
    (a ++ d).Perm (b ++ (a ++ c)) := by
  apply (ih.append_left a).trans
  simp only [← List.append_assoc]
  exact List.perm_append_comm.append_right _

private theorem regroup (ts : List T) :
    (successful f w coins ts).Perm
      (coins.flatMap fun r => ts.filterMap fun t =>
        f.release t (real (w.gate t) (f.maps t) (w.offset t) r)) := by
  have move (x : Coins m n b v q) (xs : List (Coins m n b v q)) (us : List T) :
      (successful f w (x :: xs) us).Perm
        ((us.filterMap fun t => f.release t (real (w.gate t) (f.maps t) (w.offset t) x))
          ++ successful f w xs us) := by
    induction us with
    | nil => simp [successful]
    | cons t us ih =>
      simp only [successful, List.flatMap_cons, List.map_cons, List.filterMap_cons] at *
      cases f.release t (real (w.gate t) (f.maps t) (w.offset t) x)
      · exact commute _ _ _ _ ih
      · exact List.Perm.cons _ (commute _ _ _ _ ih)
  induction coins with
  | nil => simp [successful]
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact (move x xs ts).trans (ih.append_left _)

private theorem linked (ts : List T) (run : Coins m n b v q → Option O)
    (link : Implements f w ts run) :
    (successful f w coins ts).Perm (coins.filterMap run) := by
  apply (regroup f w coins ts).trans
  unfold Implements at link
  simp only [link]
  induction coins with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filterMap_cons]
    cases run x
    · exact ih
    · exact List.Perm.cons _ ih

/-- Every released packet of an implemented prover has the multiplicity the
witness-free sampler gives it. The refusals then have equal mass too, because
both sides draw from the same coins. -/
theorem released (distinct : coins.Nodup) (full : ∀ r, r ∈ coins) (ts : List T)
    (run : Coins m n b v q → Option O) (link : Implements f w ts run) :
    (coins.filterMap run).Perm (simulated f coins ts) :=
  (linked f w coins ts run link).symm.trans (replay f w coins distinct full ts)

/-- Two witnesses under the same public fiber. -/
theorem screened (distinct : coins.Nodup) (full : ∀ r, r ∈ coins)
    (ts : List T) (w' : Source T m n v) (run run' : Coins m n b v q → Option O)
    (link : Implements f w ts run) (link' : Implements f w' ts run') :
    (coins.filterMap run).Perm (coins.filterMap run') ∧
    coins.length - (coins.filterMap run).length =
      coins.length - (coins.filterMap run').length := by
  have p := (released f w coins distinct full ts run link).trans
    (released f w' coins distinct full ts run' link').symm
  exact ⟨p, by rw [p.length_eq]⟩

/-- One uniform attempt, with one common observable refusal symbol. -/
def outcomes {C : Type} (cs : List C) (run : C → Option O) : List (Option O) :=
  let passed := cs.filterMap run
  passed.map some ++ List.replicate (cs.length - passed.length) none

/-- Full ordered traces. Sampling all attempts in advance keeps the
multiplicities of early successes correct under a stopping rule. -/
def traces (xs : List (Option O)) : Nat → List (List (Option O))
  | 0 => [[]]
  | k + 1 => xs.flatMap fun x => (traces xs k).map (x :: ·)

private theorem products {xs ys : List (Option O)} (p : xs.Perm ys) (k : Nat) :
    (traces xs k).Perm (traces ys k) := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [traces, traces]
    apply (p.flatMap_right (fun x => (traces xs k).map (x :: ·))).trans
    suffices ∀ zs : List (Option O),
        (zs.flatMap fun x => (traces xs k).map (x :: ·)).Perm
          (zs.flatMap fun x => (traces ys k).map (x :: ·)) from this ys
    intro zs
    induction zs with
    | nil => exact List.Perm.nil
    | cons z zs ht =>
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (ih.map (z :: ·)).append ht

/-- Any deterministic observation of k independent attempts, including
the retry count and the first released packet. Time and failure subtypes
are outside the observation model. -/
theorem retries {R : Type} (distinct : coins.Nodup) (full : ∀ r, r ∈ coins)
    (ts : List T) (w' : Source T m n v) (run run' : Coins m n b v q → Option O)
    (link : Implements f w ts run) (link' : Implements f w' ts run')
    (k : Nat) (observe : List (Option O) → R) :
    ((traces (outcomes coins run) k).map observe).Perm
      ((traces (outcomes coins run') k).map observe) := by
  obtain ⟨p, counts⟩ := screened f w coins distinct full ts w' run run' link link'
  apply List.Perm.map
  apply products
  unfold outcomes
  simp only [counts]
  exact (p.map some).append (List.Perm.refl _)

/-- A finite adaptive classical observer. Fix its private coins first. -/
inductive Observer (A D R : Type) where
  | done : R → Observer A D R
  | ask : A → (D → Observer A D R) → Observer A D R

variable {A D R : Type}

def Observer.run (H : A → D) : Observer A D R → R
  | .done r => r
  | .ask a k => (k (H a)).run H

def Observer.avoids (H : A → D) (hidden : A → Prop) : Observer A D R → Prop
  | .done _ => True
  | .ask a k => ¬ hidden a ∧ (k (H a)).avoids H hidden

/-- Check hits only in the game where omitted salt inputs are unused. -/
theorem untilHit (H H' : A → D) (hidden : A → Prop)
    (agree : ∀ a, ¬ hidden a → H a = H' a) (o : Observer A D R)
    (safe : o.avoids H hidden) : o.run H = o.run H' := by
  induction o with
  | done => rfl
  | ask a k ih =>
    rw [Observer.avoids] at safe
    rw [Observer.run, Observer.run, ← agree a safe.1]
    exact ih (H a) safe.2

end Dreggference.Evm.P3Hiding
#print axioms Dreggference.Evm.P3Hiding.s03_tape
#print axioms Dreggference.Evm.P3Hiding.share_alone_exposes
#print axioms Dreggference.Evm.P3Hiding.released
#print axioms Dreggference.Evm.P3Hiding.retries
#print axioms Dreggference.Evm.P3Hiding.untilHit

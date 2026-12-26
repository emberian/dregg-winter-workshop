-- SPDX-License-Identifier: AGPL-3.0-or-later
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
   `Implements`, a pointwise link between the prover and the tape fibers.
   `implements_replay` proves it for the run that draws each challenge from
   its messages so far (`publish`), given that the messages through round `j`
   read only the challenges before `j` (`Causal`, from `causal_of_rounds`);
   `publish_released` is `released` for that run. That the Rust prover is such
   a run is not stated in Lean. The sampler `simulated` enumerates tapes. It is
   a statement about distributions. An efficient sampler programs the oracle
   instead.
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

/-! ## The publishing run, by replay

A tape is a list of challenges. The prover draws challenge `j` as the label `hash` of its messages
through round `j`, and its messages through round `j` depend on the challenges before `j` alone.
The publishing run builds its tape that way, round by round (`forward`), and hands its view to the
release, which recomputes the tape from the view's messages (`replayTape`) and refuses a view whose
tape is not the one it was measured at. `implements_replay`: this run is `Implements`, because the
only tape a view replays to is the one the run built. -/

section Replay
variable {C M : Type} [DecidableEq C]
variable (k : Nat) (transcript : View m n h q → List M) (hash : List M → C)

/-- The tape the view's messages draw. -/
def replayTape (view : View m n h q) : List C :=
  (List.range k).map fun j => hash ((transcript view).take (j + 1))

/-- The fiber whose release takes a view only at the tape its messages draw. -/
def replayFiber (maps : List C → Maps b v h q) (screen : List C → View m n h q → Option O) :
    Fiber (List C) O m n b v h q :=
  ⟨maps, fun t view => if replayTape k transcript hash view = t then screen t view else none⟩

variable (maps : List C → Maps b v h q) (w : Source (List C) m n v)

/-- The view of the prover at tape `t` with coins `r`. -/
def viewAt (t : List C) (r : Coins m n b v q) : View m n h q :=
  real (w.gate t) (maps t) (w.offset t) r

/-- The tape the prover builds: challenge `j` is drawn from its messages through round `j`, measured
at the challenges it has so far. -/
def forward (r : Coins m n b v q) : Nat → List C
  | 0 => []
  | j + 1 => forward r j ++ [hash ((transcript (viewAt maps w (forward r j) r)).take (j + 1))]

/-- The publishing run: build the tape, measure the view there and hand it to the release. -/
def publish (screen : List C → View m n h q → Option O) (r : Coins m n b v q) : Option O :=
  (replayFiber k transcript hash maps screen).release (forward transcript hash maps w r k)
    (viewAt maps w (forward transcript hash maps w r k) r)

variable {k transcript hash maps w}

/-- Messages through round `j` are those of the challenges before `j`. -/
def Causal (transcript : View m n h q → List M) (maps : List C → Maps b v h q)
    (w : Source (List C) m n v) : Prop :=
  ∀ (t t' : List C) (r : Coins m n b v q) (j : Nat), t.take j = t'.take j →
    (transcript (viewAt maps w t r)).take (j + 1) = (transcript (viewAt maps w t' r)).take (j + 1)

omit [DecidableEq C] in
/-- **A prover that sends one message a round, each read off the challenges before it, is `Causal`.** -/
theorem causal_of_rounds (rounds : Nat) (msg : Nat → List C → Coins m n b v q → M)
    (sends : ∀ t r, transcript (viewAt maps w t r) = (List.range rounds).map fun j => msg j (t.take j) r) :
    Causal transcript maps w := by
  intro t t' r j same
  rw [sends, sends, ← List.map_take, ← List.map_take]
  apply List.map_congr_left
  intro i hi
  have hij : i ≤ j := by
    have := List.mem_range.mp (List.mem_of_mem_take hi)
    rw [List.take_range, List.mem_range] at hi
    omega
  rw [show t.take i = (t.take j).take i by rw [List.take_take, Nat.min_eq_left hij],
    show t'.take i = (t'.take j).take i by rw [List.take_take, Nat.min_eq_left hij], same]

omit [DecidableEq C] in
theorem forward_length (r : Coins m n b v q) : ∀ j, (forward transcript hash maps w r j).length = j
  | 0 => rfl
  | j + 1 => by rw [forward, List.length_append, forward_length r j]; rfl

omit [DecidableEq C] in
theorem forward_take (r : Coins m n b v q) {i j : Nat} (hij : i ≤ j) :
    (forward transcript hash maps w r j).take i = forward transcript hash maps w r i := by
  induction j with
  | zero => rw [Nat.le_zero.mp hij]; rfl
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hij with lt | rfl
    · rw [forward, List.take_append_of_le_length (by rw [forward_length]; omega), ih (by omega)]
    · exact List.take_of_length_le (Nat.le_of_eq (forward_length r _))

omit [DecidableEq C] in
theorem forward_getElem? (r : Coins m n b v q) {j k : Nat} (hj : j < k) :
    (forward transcript hash maps w r k)[j]? =
      some (hash ((transcript (viewAt maps w (forward transcript hash maps w r j) r)).take (j + 1))) := by
  rw [← List.getElem?_take_of_lt (show j < j + 1 by omega), forward_take r (show j + 1 ≤ k by omega),
    forward, List.getElem?_append_right (Nat.le_of_eq (forward_length r j)), forward_length, Nat.sub_self]
  rfl

omit [DecidableEq C] in
/-- **The built tape is the one its view replays to.** -/
theorem replay_forward (causal : Causal transcript maps w) (r : Coins m n b v q) :
    replayTape k transcript hash (viewAt maps w (forward transcript hash maps w r k) r) =
      forward transcript hash maps w r k := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < k
  · rw [replayTape, List.getElem?_map, List.getElem?_range hj, Option.map_some, forward_getElem? r hj,
      causal (forward transcript hash maps w r k) (forward transcript hash maps w r j) r j
        (by rw [forward_take r (Nat.le_of_lt hj),
          List.take_of_length_le (Nat.le_of_eq (forward_length r j))])]
  · rw [List.getElem?_eq_none (by rw [replayTape, List.length_map, List.length_range]; omega),
      List.getElem?_eq_none (by rw [forward_length]; omega)]

omit [DecidableEq C] in
/-- **No other tape replays to itself**: a tape that its own view's messages draw is the built one,
by induction over its rounds. -/
theorem replay_unique (causal : Causal transcript maps w) (r : Coins m n b v q) (t : List C)
    (fixed : replayTape k transcript hash (viewAt maps w t r) = t) :
    t = forward transcript hash maps w r k := by
  have len : t.length = k := by rw [← fixed, replayTape, List.length_map, List.length_range]
  have step : ∀ j, j ≤ k → t.take j = forward transcript hash maps w r j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      have at_j : t[j]? = some (hash ((transcript (viewAt maps w t r)).take (j + 1))) := by
        have e := congrArg (fun l : List C => l[j]?) fixed
        simp only [replayTape, List.getElem?_map, List.getElem?_range (show j < k by omega)] at e
        exact e.symm
      rw [List.take_add_one, prev, at_j, Option.toList_some, forward,
        causal t (forward transcript hash maps w r j) r j
          (by rw [prev, List.take_of_length_le (Nat.le_of_eq (forward_length r j))])]
  rw [← step k (Nat.le_refl k), List.take_of_length_le (by omega)]

omit [DecidableEq C] in
private theorem filterMap_single {α β : Type} [DecidableEq α] (g : α → Option β) :
    ∀ (xs : List α) (a : α), xs.Nodup → a ∈ xs → (∀ x ∈ xs, x ≠ a → g x = none) →
      xs.filterMap g = (g a).toList
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | x :: xs, a, nd, mem, other => by
    rw [List.nodup_cons] at nd
    rw [List.filterMap_cons]
    by_cases e : x = a
    · subst e
      have rest : xs.filterMap g = [] :=
        List.filterMap_eq_nil_iff.mpr fun y hy => other y (List.mem_cons_of_mem _ hy)
          fun eq => nd.1 (eq ▸ hy)
      cases hg : g x <;> simp [rest]
    · rw [other x List.mem_cons_self e]
      exact filterMap_single g xs a nd.2 ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
        fun y hy => other y (List.mem_cons_of_mem _ hy)

/-- **The publishing run implements the replay fiber** over any list of tapes that holds every tape of
`k` challenges once: at each coin, the only tape whose release can pass is the one the run built. -/
theorem implements_replay (causal : Causal transcript maps w) (screen : List C → View m n h q → Option O)
    (ts : List (List C)) (distinct : ts.Nodup) (every : ∀ t : List C, t.length = k → t ∈ ts) :
    Implements (replayFiber k transcript hash maps screen) w ts
      (publish k transcript hash maps w screen) := by
  intro r
  have built := forward_length (transcript := transcript) (hash := hash) (maps := maps) (w := w) r k
  exact filterMap_single _ ts _ distinct (every _ built) fun t _ ne => by
    show (if replayTape k transcript hash (viewAt maps w t r) = t then _ else none) = none
    rw [ite_eq_right fun fixed => ne (replay_unique causal r t fixed)]

/-- **What the publishing run releases has the sampler's multiplicities**: `released` for the run that
draws its tape by replaying its own messages. -/
theorem publish_released (causal : Causal transcript maps w) (screen : List C → View m n h q → Option O)
    (coins : List (Coins m n b v q)) (distinct : coins.Nodup) (full : ∀ r, r ∈ coins)
    (ts : List (List C)) (tapes : ts.Nodup) (every : ∀ t : List C, t.length = k → t ∈ ts) :
    (coins.filterMap (publish k transcript hash maps w screen)).Perm
      (simulated (replayFiber k transcript hash maps screen) coins ts) :=
  released _ w coins distinct full ts _ (implements_replay causal screen ts tapes every)

end Replay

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
#print axioms Dreggference.Evm.P3Hiding.implements_replay
#print axioms Dreggference.Evm.P3Hiding.publish_released

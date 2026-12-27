-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.SolanaSquaredBridge
import PanZk.Zkvm.SolanaSquaredBook.L1Vault

/-! # A capped treasury as a class of the bridge

An ordered call raises the released count, by at most the cap and never
past the budget. The account loses exactly that many lamports.

* For safety the circuit can be any circuit admitted by the treasury
  floor. The verifier checks its rows, the two openings and the delta.
  The cap comes from the CIC run at the floor and circuit.
* For completeness we use the one-row split circuit. Its three private
  wires are the cap, the payment and the unused room. VaultLive alone
  would only give some payment.
-/

namespace PanZk.Bushel.SolanaSquaredBridge.Treasury

open PanZk.Zkvm.SolanaSquared (Key VkAccount LegStatement Floors native)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Bushel.SolanaSquaredInterop (Host Session movedBy)
open PanZk.ZkLean
open PanZk.ZkLean.VkRefinement (CircuitDesc)

set_option autoImplicit false

structure Limits where
  budget : Nat
  unit : Nat
  count : Nat

def Limits.cap (p : Limits) := p.unit * p.count

def step (_ : AuthCtx) (p : Limits) (i : Nat) (o : Nat × Word) :
    StepOutcome Unit (Nat × DeltaVec) :=
  if i ≤ o.1 ∧ o.1 ≤ i + p.cap ∧ o.1 ≤ p.budget ∧ o.2.toInt = (i : Int) - o.1 then
    .accepted (o.1, [⟨native, o.2⟩])
  else .refused ()

abbrev spec : BushelSpec where
  State := Nat
  Params := Limits
  Op := Nat × Word
  Refusal := Unit
  init := fun _ => 0
  step := step
  Inv p i := i ≤ p.budget
  inv_init _ := Nat.zero_le _
  inv_step := by
    intro c p i o j ds _ h
    unfold step at h
    split at h
    · rename_i good
      cases h
      exact good.2.2.1
    · contradiction

abbrev Commit := Nat × Nat → Digest50

/-- One successful ordered payment per leg. No condition on the caller
besides what the enclosing account requires. -/
def host (p : Limits) (C : Commit) : Host spec where
  p := p
  H := C
  sense := .takes
  held i a := if a = native then Int.ofNat p.budget - Int.ofNat i else 0
  books := by
    intro ctx i op j ds _ h a
    change step ctx p i op = .accepted (j, ds) at h
    unfold step at h
    split at h
    · rename_i good
      cases h
      by_cases eq : a = native
      · subst a
        simp only [ite_true, DeltaVec.net_cons, DeltaVec.net_nil, SolanaSquaredInterop.Sense.sign,
          good.2.2.2, Int.one_mul, Int.ofNat_eq_natCast]
        omega
      · simp [eq, Ne.symm eq, DeltaVec.net]
    · contradiction
  admits _ x := x.mode = .ordered ∧ ∃ ctx o w,
    x.calls = [(ctx, (o, w))] ∧ step ctx p x.s (o,w) = .accepted (o, [⟨native,w⟩])

structure Ticket where
  n : Nat
  i : Nat
  o : Nat
  delta : Word
  rows : List (List Nat × Nat)

/-- Check the journal number, released counts, signed delta and private
wires. The cap is deliberately absent from this check. -/
def check (budget : Nat) (C : Commit) (c : CircuitDesc) (st : LegStatement) (t : Ticket) : Bool :=
  decide (st.before = C (t.n, t.i) ∧ st.after = C (t.n + 1, t.o) ∧
    st.deltas = [⟨native, t.delta⟩] ∧ t.delta.toInt = (t.i : Int) - t.o ∧ t.o ≤ budget) &&
    evalCircuit c t.i t.o t.rows

def floor (budget : Nat) (C : Commit) (c : CircuitDesc) (pin : Digest50) : Floors :=
  fun f st => f = pin ∧ ∃ t, check budget C c st t = true

variable {p : Limits} {C : Commit} {c : CircuitDesc} {f : Digest50}

/-- Compute the journal once for both directions of the bridge. -/
theorem payment_session (p : Limits) (C : Commit) (ctx : AuthCtx) (n i o : Nat) (w : Word)
    (h : step ctx p i (o,w) = .accepted (o, [⟨native,w⟩])) :
    let K := host p C
    let x : Session spec := ⟨.ordered, n, i, [(ctx, (o,w))]⟩
    K.count x = n + 1 ∧ K.last x = o ∧ movedBy (K.entries x) = [⟨native,w⟩] := by
  have a := spec.exec_accepted C .localPeer p n i o [⟨native,w⟩] (ctx, (o,w)) h
  have b := spec.next_accepted (p := p) (c := ctx) (s := i) (o := (o,w)) (r := (o, [⟨native,w⟩])) h
  have e : spec.journal C .localPeer p n i [(ctx, (o,w))] =
      ([.accepted ⟨C (n,i), C (n+1,o), [⟨native,w⟩], .localPeer⟩], (n+1,o)) := by
    rw [BushelSpec.journal.eq_def]; simp only [a]; rfl
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun j => j.2.1) e
  · exact b
  · exact congrArg (fun j => movedBy j.1) e

theorem classFloor_of_admission
    (adm : VaultFloor.VaultAdmits (.mk (.mk p.unit p.count) c)) :
    ClassFloor (host p C) (floor p.budget C c f) f := by
  rintro st ⟨_, t, ok⟩
  unfold check at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨fields, rows⟩ := ok
  obtain ⟨before, after, deltas, paid, budget⟩ := of_decide_eq_true fields
  obtain ⟨wit, sat⟩ := evalCircuit_sat rows
  obtain ⟨lo, hi⟩ := VaultFloor.allows_iff.mp (adm.1 _ _ wit sat)
  let ctx := AuthCtx.self 0#64 ⟨0#64, 0#400⟩ 0#64
  have h : step ctx p t.i (t.o, t.delta) = .accepted (t.o, [⟨native,t.delta⟩]) :=
    ite_eq_left (show t.i ≤ t.o ∧ t.o ≤ t.i + p.cap ∧ t.o ≤ p.budget ∧
      t.delta.toInt = (t.i : Int) - t.o from ⟨lo, hi, budget, paid⟩)
  obtain ⟨count, last, moved⟩ := payment_session p C ctx t.n t.i t.o t.delta h
  refine ⟨⟨.ordered, t.n, t.i, [(ctx,(t.o,t.delta))]⟩, before, ?_, fun a => ?_,
    ⟨rfl, ctx, t.o, t.delta, rfl, h⟩, fun e => by cases e⟩
  · simp only [count, last]; exact after
  · rw [deltas, moved]; exact (Int.one_mul _).symm

/-- The goal and environment are those of L1's treasury checker. -/
theorem classFloor_of_run {S : SemVmBook.Sponge64}
    (r : KernelConsistencyBook.AcceptedRun S VaultFloorEnv.env
      (VaultFloorEnv.goalE (.mk (.mk p.unit p.count) c))) (clean : ¬ r.Event) :
    ClassFloor (host p C) (floor p.budget C c f) f :=
  classFloor_of_admission ((VaultFloorRun.run_admits r).resolve_left clean)

/-- At a finished L1 admission, take both the pin and the circuit from
the receiver's lookup tables. Sight supplies the accepted CIC run. -/
theorem classFloor_of_l1 {M : Type} {N : Native M} {H : Comp} {Q : Asked}
    {circuitAt : Digest50 → CircuitDesc} {floorAt : Dg → VaultFloor.FloorSpec}
    {read : Digest50 → Nat} {pin : Dg} {cd : Digest50}
    (sight : Sight H Q N circuitAt floorAt read) (ok : N.admitted pin cd = true)
    (terms : floorAt pin = .mk p.unit p.count) :
    ClassFloor (host p C) (floor p.budget C (circuitAt cd) (wide pin)) (wide pin) := by
  have adm := sight.admits ok
  rw [terms] at adm
  exact classFloor_of_admission adm

/-- One row of the split circuit of VaultFloor. -/
def split (p : Limits) : CircuitDesc :=
  .mk 1 (.cons (.mul (.lit p.unit) (.lit p.count) (.wit 0))
    (.cons (.add (.wit 1) (.wit 2) (.wit 0)) (.cons (.add .inp (.wit 1) .out) .nil)))

theorem split_complete {i o : Nat} (lo : i ≤ o) (hi : o ≤ i + p.cap) :
    evalCircuit (split p) i o [([p.cap, o-i, p.cap-(o-i)], o)] = true := by
  simp [split, evalCircuit, rowsOk, gatesOk, gateOk, wireAt, List.getD, Limits.cap] at *
  omega

/-- The arithmetic verifier works over naturals. With a word-sized
budget and cap, all the counts and wires in the constructed row fit. -/
theorem split_words {i o : Nat} (b : p.budget < 2^64) (c : p.cap < 2^64)
    (lo : i ≤ o) (hi : o ≤ i + p.cap) (budget : o ≤ p.budget) :
    evalCircuit (split p) i o [([p.cap, o-i, p.cap-(o-i)], o)] = true ∧
      ∀ x ∈ [i, o, p.cap, o-i, p.cap-(o-i)], x < 2^64 := by
  refine ⟨split_complete lo hi, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  omega

#assert_std_axioms classFloor_of_l1 split_words payment_session classFloor_of_admission classFloor_of_run split_complete

/-- The same split key implements the floor for every positive unit and count. -/
theorem split_classFloor (hu : 0 < p.unit) (hc : 0 < p.count) :
    ClassFloor (host p C) (floor p.budget C (split p) f) f := by
  apply classFloor_of_admission
  exact VaultFloor.Proofs.split_admitted p.unit p.count 1 p.count
    ⟨p.unit-1, by omega⟩ ⟨p.count-1, by omega⟩ ⟨0,rfl⟩ (by rw [VaultFloor.mul_eq, Nat.mul_one])

/-- Construct the actual wire list, using the accepted call and the
journal's signed movement. This direction needs no certificate. -/
theorem ticket_of_exit {H : Comp} {vault to before com : Dg} {k : Key} {d0 nonce slot' : Word}
    {x : Session spec} (says : (host p C).Says (exitStatement H vault k to before com d0 nonce slot') x) :
    ∃ t, check p.budget C (split p) (exitStatement H vault k to before com d0 nonce slot') t = true := by
  obtain ⟨mode, ctx, o, w, calls, h⟩ := says.calls
  rcases x with ⟨m,n,i,os⟩
  change m = .ordered at mode
  change os = _ at calls
  subst m os
  change step ctx p i (o,w) = .accepted (o, [⟨native,w⟩]) at h
  obtain ⟨count, last, moved⟩ := payment_session p C ctx n i o w h
  have after : wide com = C (n+1,o) := says.after.trans (congrArg C (Prod.ext count last))
  have delta := (says.deltas native).trans (congrArg (fun ds => (host p C).sense.sign * DeltaVec.net ds native) moved)
  have eq : d0.toInt = w.toInt := by
    simpa [exitStatement, legSt, deltasOf, DeltaVec.net, host, SolanaSquaredInterop.Sense.sign] using delta
  unfold step at h
  split at h
  · rename_i good
    obtain ⟨lo, hi, budget, paid⟩ := good
    refine ⟨⟨n,i,o,d0,[([p.cap, o-i, p.cap-(o-i)], o)]⟩, ?_⟩
    unfold check
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨says.before, after, rfl, eq.trans paid, budget⟩,
      split_complete lo hi⟩
  · contradiction

open Classical in
/-- A finished check for the proof-only key. The native interface stores
only the key and digest, so this is the set of statements for which a
ticket can be presented. Checking an individual ticket is executable.
This is distinct from L1's `.vault` key, for which Sight.proofs
explicitly excludes the `.proof` route. -/
noncomputable def withTickets {M : Type} (N : Native M) (p : Limits) (C : Commit)
    (H : Comp) (vault : Dg) (k : Key) (vk : Dg) : Native M :=
  { N with proves := fun x msg =>
      if x = vk then decide (∃ to before com d0 nonce slot' t,
        msg = exitLeg H vault (nar k) vk to before com d0 nonce slot' ∧
        check p.budget C (split p) (exitStatement H vault k to before com d0 nonce slot') t = true)
      else N.proves x msg }

theorem split_proves {M : Type} (N : Native M) (p : Limits) (C : Commit)
    (H : Comp) (vault : Dg) (k : Key) (w : VkAccount) :
    Proves (withTickets N p C H vault k (nar w.vk)) H vault (host p C) k w := by
  intro to before com d0 nonce slot' x says
  obtain ⟨t, ok⟩ := ticket_of_exit says
  simp only [withTickets, ↓reduceIte, decide_eq_true_eq]
  exact ⟨to, before, com, d0, nonce, slot', t, rfl, ok⟩

#assert_std_axioms split_classFloor ticket_of_exit split_proves

/-- A holder can take the split ticket to the frozen vault. Only the
specific session must be known. Neither Hosted nor completeness of an
abstract verifier is an input to this theorem. -/
theorem split_exit {M : Type} (N : Native M) {H : Comp} {Q : Asked} {vault : Dg}
    {k : Key} {w : VkAccount} {s : PanZk.Zkvm.SolanaSquared.L2State} {v : Vault}
    (nb : ¬ Broken H Q)
    (h : Reached H Q (withTickets N p C H vault k (nar w.vk)) vault v)
    (frozen : v.frozen = true) (u : Under H Q v s)
    (here : (k, .vk w) ∈ s.accounts) (unshown : ∀ e ∈ v.shown, e.1 ≠ slot k)
    {m n i : Nat} (inside : Inside (host p C) v k w m i) {now t : Nat}
    (time : v.settledAt ≤ t ∧ t ≤ now ∧ now ≤ t + proofAge)
    {to com : Dg} {d0 slot' : Word} (at_ : slot'.toNat = s.slot + (t - v.settledAt))
    (moves : d0.toInt = -(n : Int)) {x : Session spec}
    (says : (host p C).Says (exitStatement H vault k to (stand v.went (slot k) (nar w.commitment))
      com d0 (w64 w.nonce + w64 (legs v.went (slot k))) slot') x) :
    (∃ v' m' j, Moves H Q (withTickets N p C H vault k (nar w.vk)) vault now v [(to, n)] v' ∧
        v'.frozen = true ∧ Under H Q v' s ∧ Inside (host p C) v' k w m' j ∧ j = i + n) ∨
      ∃ z, SolanaSquaredInterop.Broken C [(m, i), z] := by
  have covered : ∀ z, spec.Inv (host p C).p z → 0 ≤ (host p C).held z native := by
    intro z ok
    have balance (released : Nat) (bound : released ≤ p.budget) :
        0 ≤ (p.budget : Int) - released := by omega
    change 0 ≤ if native = native then Int.ofNat p.budget - Int.ofNat z else 0
    simp only [↓reduceIte]
    exact balance z ok
  refine (bushel_never_locked nb h frozen u here unshown (split_proves N p C H vault k w)
    inside time at_ moves says covered).imp_left ?_
  rintro ⟨v', m', j, mv, fr, under, inside', held⟩
  refine ⟨v', m', j, mv, fr, under, inside', ?_⟩
  simp only [host, ite_true, Int.ofNat_eq_natCast] at held
  change @Eq Nat j (i + n)
  omega

#assert_std_axioms split_exit
/-! A nonzero payment at the cap, a substituted delta and a one-unit overrun.
Changing the openings and the delta together still leaves the rows to check. -/
section Example

private def sampleCommit : Commit := fun (n, i) => BitVec.ofNat 400 (n * 100 + i)

private def sample (o : Nat) (w : Word) : LegStatement :=
  ⟨1#400, 2#400, 0, 0, sampleCommit (0,3), sampleCommit (1,o), [⟨native,w⟩]⟩

private def accepts (o : Nat) (w : Word) : Bool :=
  check 20 sampleCommit (split ⟨20,2,4⟩) (sample o w)
    ⟨0,3,o,w,[([8, o-3, 8-(o-3)], o)]⟩

#guard accepts 11 (-8#64)
#guard !accepts 11 (-7#64)
#guard !accepts 12 (-9#64)

end Example
end PanZk.Bushel.SolanaSquaredBridge.Treasury

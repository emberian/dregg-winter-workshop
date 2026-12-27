-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.BatchSpan
import PanZk.Zkvm.SolanaSquaredVault
import PanZk.ZkLean.VaultFloorRun

/-!
# A treasury's upgrade on L1, on nobody's word

A treasury (`SolanaSquaredVault`) may replace its verifier key by one whose circuit is proved to keep the floor and to be able to pay:
`VaultAdmits (Claim.mk floor circuit)`. A batch with such an upgrade leaves that as a claim. L1 establishes it from three things it does
itself (`Call.finds`, `.vaultFloor`): it writes the statement about the floor and the circuit whose digests the claim has; it has
finished the check of a proof that the `.zolean` kernel accepts a proof of *that* statement, under the key the instance names; and it
makes the key's digest. An update of the treasury it evaluates, gate by gate (`evalCircuit`, `evalCircuit_sat`).

`Sight` is what that takes to be true of. A finished check stands for an accepted run of the `.zolean` book at the statement, which is the
soundness of the proof system and is not proved here; and the digests of what L1 saw tell apart what they are of. That such a run makes the
statement true is a theorem (`Sight.admits`, from `VaultFloorRun.run_admits`): of the book, of the kernel's rules and of the environment the
statement is in.

* `l1_treasury_conserves`: when L1 settles, then in the kernel's run the treasury has the same floor under a key that refines it, and
  each action leaves lamports held plus lamports released as they were, or is a deposit.
* `corrupt_committee_cannot_upgrade_unadmitted`: a batch that claims a floor for a key of no treasury whose statement L1 has a finished check
  of does not settle, whoever signs.
* `tooth_weaker_floor_is_not_the_floor`: the whole committee signs an upgrade whose certificate is genuine, for a larger floor. L1 refuses.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.ZkLean.VkRefinement (CircuitDesc Gates Gate Wire CircuitSat rowsSat gatesSat gateSat wireVal)
open PanZk.ZkLean.VaultFloor (FloorSpec VaultAdmits add_eq mul_eq)
open PanZk.Zkvm.SolanaSquared.Vault

set_option autoImplicit false

/-! ## The gates evaluated -/

/-- A wire's value in a row from `i` to `o` with the private wires `w`. -/
def wireAt (i o : Nat) (w : List Nat) : Wire → Nat
  | .inp => i
  | .out => o
  | .wit k => w.getD k 0
  | .lit n => n

def gateOk (i o : Nat) (w : List Nat) : Gate → Bool
  | .mul a b c => wireAt i o w a * wireAt i o w b == wireAt i o w c
  | .add a b c => wireAt i o w a + wireAt i o w b == wireAt i o w c

def gatesOk (i o : Nat) (w : List Nat) : Gates → Bool
  | .nil => true
  | .cons g gs => gateOk i o w g && gatesOk i o w gs

/-- Row by row: the private wires and the output of each. -/
def rowsOk (gs : Gates) : List (List Nat × Nat) → Nat → Nat → Bool
  | [], i, o => i == o
  | (w, m) :: rs, i, o => gatesOk i m w gs && rowsOk gs rs m o

/-- What L1 runs (`dsig_solana_wire::vault_floor::satisfied`, which also refuses a value past 64 bits). -/
def evalCircuit : CircuitDesc → Nat → Nat → List (List Nat × Nat) → Bool
  | .mk rows gs, i, o, rs => rs.length == rows && rowsOk gs rs i o

theorem wireAt_eq (i o : Nat) (w : List Nat) (x : Wire) : wireAt i o w x = wireVal i o (fun k => w.getD k 0) x := by cases x <;> rfl

theorem gatesOk_sat {i o : Nat} {w : List Nat} : ∀ {gs : Gates}, gatesOk i o w gs = true → gatesSat i o (fun k => w.getD k 0) gs
  | .nil, _ => trivial
  | .cons g gs, h => by
    simp only [gatesOk, Bool.and_eq_true] at h
    refine ⟨?_, gatesOk_sat h.2⟩
    have h := h.1
    cases g with
    | mul a b c =>
      simp only [gateOk, beq_iff_eq, wireAt_eq] at h
      show PanZk.ZkLean.VkRefinement.mul _ _ = _
      rw [mul_eq]; exact h
    | add a b c =>
      simp only [gateOk, beq_iff_eq, wireAt_eq] at h
      show PanZk.ZkLean.VkRefinement.add _ _ = _
      rw [add_eq]; exact h

/-- A row before the others. -/
theorem rowsSat_cons {gs : Gates} {w : Nat → Nat → Nat} {i m : Nat} (first : gatesSat i m (w 0) gs) : ∀ {k o : Nat},
    rowsSat gs (fun j => w (j + 1)) k m o → rowsSat gs w (k + 1) i o
  | 0, o, h => by
    have h : m = o := h
    subst h; exact ⟨i, rfl, first⟩
  | k + 1, o, h => by
    obtain ⟨n, before, last⟩ := h
    exact ⟨n, rowsSat_cons first before, last⟩

theorem rowsOk_sat {gs : Gates} : ∀ {rs : List (List Nat × Nat)} {i o : Nat}, rowsOk gs rs i o = true →
    rowsSat gs (fun j k => (rs.getD j ([], 0)).1.getD k 0) rs.length i o
  | [], i, o, h => by show i = o; simpa [rowsOk] using h
  | (w, m) :: rs, i, o, h => by
    simp only [rowsOk, Bool.and_eq_true] at h
    exact rowsSat_cons (w := fun j k => (((w, m) :: rs).getD j ([], 0)).1.getD k 0) (gatesOk_sat h.1) (rowsOk_sat h.2)

/-- **What L1 evaluates is the circuit's satisfaction.** -/
theorem evalCircuit_sat {c : CircuitDesc} {i o : Nat} {rs : List (List Nat × Nat)} (h : evalCircuit c i o rs = true) : ∃ wit, CircuitSat c i o wit := by
  cases c with
  | mk rows gs =>
    simp only [evalCircuit, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨_, rowsOk_sat h⟩

/-! ## What L1 sees of treasuries -/

variable {H : Comp} {Q : Asked} {M : Type}

/-- What is true of what L1 computes and has checked. `circuitAt` and `floorAt` are what the digests L1 made are of, and `read` gives the
count a commitment holds. -/
structure Sight (H : Comp) (Q : Asked) (N : Native M) (circuitAt : Digest → CircuitDesc) (floorAt : Dg → FloorSpec) (read : Digest → Nat) : Prop where
  /-- The gates it evaluates are those of the circuit with the digest, on counts of 64 bits. -/
  evaluates : ∀ {c i o ws}, N.satisfied c i o ws = true → evalCircuit (circuitAt c) i o ws = true ∧ i < 2 ^ 64 ∧ o < 2 ^ 64
  /-- **A finished check is of an accepted run**: the soundness of the proof L1 checks. The run is of the `.zolean` book at the statement about
  the floor and the circuit, in the floor's environment, and none of the blocks it hashes collide, hash to zero or to the head of a node. -/
  checked : ∀ {f c}, N.admitted f c = true → ∃ (S : ZkLean.SemVmBook.Sponge64)
    (r : ZkLean.KernelConsistencyBook.AcceptedRun S ZkLean.VaultFloorEnv.env (ZkLean.VaultFloorEnv.goalE (.mk (floorAt f) (circuitAt c)))), ¬ r.Event
  counts : ∀ {n}, n < 2 ^ 64 → read (wide (N.cell n)) = n
  /-- Two keys L1 made have two digests, and none is a tree of one-time keys L1 hashed. -/
  keys : ∀ {a b}, N.made a = true → N.made b = true → N.vk a = N.vk b → a = b
  trees : ∀ {a n m ps path}, N.made a = true → ¬ SigOk H Q (N.vk a) n m ps path
  /-- Nor is one the key of a proof: a key L1 reads it reads itself. -/
  proofs : ∀ {a d}, N.made a = true → N.proves (N.vk a) d = false

variable {N : Native M} {circuitAt : Digest → CircuitDesc} {floorAt : Dg → FloorSpec} {read : Digest → Nat} {inst : Dg}

/-- **A finished check is of a true statement.** -/
theorem Sight.admits (S : Sight H Q N circuitAt floorAt read) {f : Dg} {c : Digest} (h : N.admitted f c = true) :
    VaultAdmits (.mk (floorAt f) (circuitAt c)) := by
  obtain ⟨_, r, e⟩ := S.checked h
  exact (ZkLean.VaultFloorRun.run_admits r).resolve_left e

/-- **A leg L1 accepts under a treasury's key is an update of its circuit**, and moves out in lamports what the count gained. -/
theorem l1_vault_leg (S : Sight H Q N circuitAt floorAt read) {f : Dg} {c owner : Digest} (made : N.made (.vault f c owner) = true) :
    LegSound (l1Backend H Q N inst) (wide (N.vk (.vault f c owner))) (circuitAt c) read := by
  have all : ∀ st p, (l1Backend H Q N inst).leg (wide (N.vk (.vault f c owner))) st p = true →
      (∃ wit, CircuitSat (circuitAt c) (read st.before) (read st.after) wit) ∧ ∀ a, net (ofDeltas st.deltas) a = if a = native then (read st.before : Int) - read st.after else 0 := by
    intro st p h
    simp only [l1Backend, decide_eq_true_eq] at h
    obtain ⟨tx, key, com, d0, a, d1, before, v, nonce, slot, ev, rfl, h⟩ := h
    have ev := wide_inj ev
    cases p with
    | signer pk => exact absurd (S.keys made h.1 (ev.trans h.2.1)) (by simp)
    | program prog c' o' i o => exact absurd (S.keys made h.1 (ev.trans h.2.1)) (by simp)
    | tx m => exact absurd h id
    | address k => exact absurd h id
    | oneTime ps path => subst ev; obtain ⟨_, _, h⟩ := h; exact absurd h (S.trees made)
    | proof => subst ev; simp only [S.proofs made] at h; exact absurd h (by decide)
    | vault f' c' o' i o ws =>
      obtain ⟨made', e, sat, rfl, rfl, ⟨rfl, rfl, moved⟩, _⟩ := h
      obtain ⟨rfl, rfl, rfl⟩ := KeyOf.vault.inj (S.keys made made' (ev.trans e))
      obtain ⟨sat, hi, ho⟩ := S.evaluates sat
      simp only [legSt, S.counts hi, S.counts ho]
      refine ⟨evalCircuit_sat sat, fun a => ?_⟩
      simp only [deltasOf, ite_true, ofDeltas, List.map_cons, List.map_nil, net]
      by_cases q : a = native
      · subst q; simp [moved]
      · simp [q, Ne.symm q]
  refine ⟨fun st p h => (all st p h).1, fun st p h => ?_, fun st p h a ne => ?_⟩
  · simpa using (all st p h).2 native
  · simpa [ne] using (all st p h).2 a

/-- What the floors of accounts mean on L1: a treasury's is its `FloorSpec`'s, and a program's what its runs do. -/
structure Means (H : Comp) (Q : Asked) (N : Native M) (inst : Dg) (floorAt : Dg → FloorSpec) (read : Digest → Nat) (allows : Floors) : Prop where
  vaults : ∀ {f c}, N.admitted f c = true → ∃ unit count, floorAt f = .mk unit count ∧ allows (wide f) = vaultFloor unit count read
  programs : ∀ {prog circuit owner}, N.made (.program prog circuit owner) = true →
    FloorHolds (l1Backend H Q N inst) allows (wide prog) (wide (N.vk (.program prog circuit owner)))

/-- **Every floor L1 accepts for a key is one the key keeps.** -/
theorem l1_floor_sound (S : Sight H Q N circuitAt floorAt read) {allows : Floors} (A : Means H Q N inst floorAt read allows) :
    FloorSound (l1Backend H Q N inst) allows := by
  intro f vk p h
  cases p with
  | program prog circuit owner i o =>
    simp only [l1Backend, decide_eq_true_eq] at h
    obtain ⟨made, rfl, rfl⟩ := h
    exact A.programs made
  | vault fl c owner i o ws =>
    simp only [l1Backend, decide_eq_true_eq] at h
    obtain ⟨made, rfl, rfl, adm⟩ := h
    obtain ⟨unit, count, ef, means⟩ := A.vaults adm
    exact vaultHolds_of_admits means (l1_vault_leg S made) (ef ▸ S.admits adm)
  | signer pk => simp [l1Backend] at h
  | tx m => simp [l1Backend] at h
  | oneTime ps path => simp [l1Backend] at h
  | proof => simp [l1Backend] at h
  | address k => simp [l1Backend] at h

/-- **A treasury keeps its books on L1, across its own upgrades, on nobody's word.** L1 moved from the state `s` by a proof (of one batch
or of a span) and the claims it established. Then the kernel's run it moved by leaves the treasury at `k` with the same floor, under a
key that keeps it; and each action leaves the lamports the treasury holds plus those it has released as they were, or is a deposit to it. -/
theorem l1_treasury_conserves {cfg : Config} (bc : BookCfg H Q cfg) (S : Sight H Q N circuitAt floorAt read) {allows : Floors} (A : Means H Q N inst floorAt read allows)
    {state pre post claims : Dg} {x : Left} (h : BookStep H Q pre inst post x) (hin : zeroAc.In H Q x) {n : Word} {ds es : List Crossing}
    (hd : ChainIn H Q Dg.zero (inBlocks ds)) (he : ChainIn H Q Dg.zero (outBlocks es)) {cs : List (Call M)} (hq : Hashing H Q N inst cs)
    {quorum : Nat} {signers : List Nat} (moved : movesL1 H state pre (zeroAc.after H x).words n claims ds es quorum signers (established H N inst Dg.zero cs))
    {s : L2State} (g : Good s) (w : StateIn H Q s) (ri : RootIn H Q s) (e : rootOf H s = state) (nd : NextDeposits H Q cfg s.inbox ds)
    (fl : Floored (l1Backend H Q N inst) allows s) {k : Key} {f : Digest} {unit count : Nat} (floor : allows f = vaultFloor unit count read)
    {v : VkAccount} (at_ : get k s.accounts = some (.vk v)) (ef : v.floor = some f) :
    Broken H Q ∨ ∃ (acts : List (Action (Seen M))) (s' : L2State), applyAll cfg (l1Backend H Q N inst) s acts = some s' ∧ rootOf H s' = post ∧
      (∃ w, get k s'.accounts = some (.vk w) ∧ w.floor = some f ∧ FloorHolds (l1Backend H Q N inst) allows f w.vk) ∧
      ∀ (a : List (Action (Seen M))) (act : Action (Seen M)) (b : List (Action (Seen M))), acts = a ++ act :: b →
        ∃ m m' x y, applyAll cfg (l1Backend H Q N inst) s a = some m ∧ apply cfg (l1Backend H Q N inst) m act = some m' ∧
          get k m.accounts = some (.vk x) ∧ get k m'.accounts = some (.vk y) ∧
          ((booked read y = booked read x ∧ read x.commitment ≤ read y.commitment) ∨
            ∃ d : Deposit, d ∈ cfg.deposits ∧ d.to = k ∧ y = { x with port := bump d.asset d.amount x.port }) := by
  rcases span_settles_on_l1 bc N h hin hd he hq moved g w ri e nd with b | ⟨⟨acts, s', run, _, e', _, _⟩, _⟩
  · exact .inl b
  · obtain ⟨last, each⟩ := treasury_conserves (l1_floor_sound S A) floor run fl at_ ef
    exact .inr ⟨acts, s', run, e', last, each⟩

/-! ## What does not settle -/

/-- **A corrupt committee upgrades no treasury.** Let every member sign. A batch claims that the key `vk` refines the floor `f`, and for no
treasury with that floor and that key has L1 a finished check of the statement about its circuit (its certificate fails, or is of a
weaker floor, another circuit or another environment, or there is none); nor is `vk` the key of the program `f` is. Then L1 does not
settle the batch, whatever calls are made. -/
theorem corrupt_committee_cannot_upgrade_unadmitted {claims f vk : Dg} {x : Left} (hc : ChainIn H Q Dg.zero x.claims) (outs : claims = chain H x.claims)
    (hf : ChainIn H Q Dg.zero (floorOf f vk)) (m : chain H (floorOf f vk) ∈ x.claims)
    (none_ : ∀ c owner, N.made (.vault f c owner) = true → vk = N.vk (.vault f c owner) → N.admitted f c = false)
    (other : ∀ c owner, N.made (.program f c owner) = true → vk ≠ N.vk (.program f c owner)) {cs : List (Call M)} (hq : Hashing H Q N inst cs)
    (quorum : Nat) (signers : List Nat) : Broken H Q ∨ ¬ settlesOnL1 quorum signers claims (established H N inst Dg.zero cs) := by
  by_cases nb : Broken H Q
  · exact .inl nb
  refine corrupt_committee_cannot_settle_unverified_claim N hc outs m (fun held => ?_) hq quorum signers
  obtain ⟨p, h⟩ := floor_held (held_list nb hf held)
  cases p with
  | program prog c owner i o =>
    simp only [l1Backend, decide_eq_true_eq] at h
    obtain ⟨made, ef, ev⟩ := h
    obtain rfl := wide_inj ef
    exact other c owner made (wide_inj ev)
  | vault fl c owner i o ws =>
    simp only [l1Backend, decide_eq_true_eq] at h
    obtain ⟨made, ef, ev, adm⟩ := h
    obtain rfl := wide_inj ef
    rw [none_ c owner made (wide_inj ev)] at adm; cases adm
  | signer pk => simp [l1Backend] at h
  | tx m => simp [l1Backend] at h
  | oneTime ps path => simp [l1Backend] at h
  | proof => simp [l1Backend] at h
  | address k => simp [l1Backend] at h

/-- **A genuine proof of a weaker floor.** The circuit `c` is admitted for the floor `g`, and L1 has the finished check of that. An upgrade
under the floor `f` names it, and all `n` of `n` members sign. L1 has no check of the statement about `f`, and refuses. -/
#tooth tooth_weaker_floor_is_not_the_floor : ∀ {N : Native M} {circuitAt : Digest → CircuitDesc} {floorAt : Dg → FloorSpec} {read : Digest → Nat} {inst f g : Dg} {c owner : Digest},
    Sight H Q N circuitAt floorAt read → f ≠ g → N.made (.vault f c owner) = true → N.admitted g c = true → N.admitted f c = false →
    ChainIn H Q Dg.zero (floorOf f (N.vk (.vault f c owner))) → Q Dg.zero (chain H (floorOf f (N.vk (.vault f c owner)))) →
    ∀ {cs : List (Call M)}, Hashing H Q N inst cs → ∀ n : Nat,
      Broken H Q ∨ ¬ settlesOnL1 n (List.range n) (chain H [chain H (floorOf f (N.vk (.vault f c owner)))]) (established H N inst Dg.zero cs) := by
  intro N circuitAt floorAt read inst f g c owner S _ made _ no hf q cs hq n
  refine corrupt_committee_cannot_upgrade_unadmitted (x := { claims := [chain H (floorOf f (N.vk (.vault f c owner)))] }) ⟨q, trivial⟩ rfl hf (by simp)
    (fun c' owner' made' e => ?_) (fun c' owner' made' e => ?_) hq n (List.range n)
  · obtain ⟨-, rfl, -⟩ := KeyOf.vault.inj (S.keys made made' e); exact no
  · exact absurd (S.keys made made' e) (by simp)

/-- **L1 reads no certificate as another's**: the call that shows a floor finds nothing without a finished check of it. -/
#tooth tooth_no_check_no_floor : ∀ {N : Native M} {inst f : Dg} {c owner : Digest}, N.admitted f c = false → (Call.vaultFloor f c owner : Call M).finds H N inst = none := by
  intro N inst f c owner h
  simp [Call.finds, h]

/-- The evaluator accepts something: one payment of 3 from 10, `3 * 1 = w0`, `inp + w0 = out`. -/
example : evalCircuit (.mk 1 (.cons (.mul (.lit 3) (.lit 1) (.wit 0)) (.cons (.add .inp (.wit 0) .out) .nil))) 10 13 [([3], 13)] = true := by decide

#assert_std_axioms evalCircuit_sat Sight.admits l1_vault_leg l1_floor_sound l1_treasury_conserves corrupt_committee_cannot_upgrade_unadmitted
  tooth_weaker_floor_is_not_the_floor tooth_no_check_no_floor

end PanZk.Zkvm.SolanaSquared.Book

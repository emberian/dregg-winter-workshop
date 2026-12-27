-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredL2
import PanZk.Bushel.CompiledFloor
import PanZk.Bushel.Modality
import PanZk.Bushel.EscrowCell

import PanZk.Bushel.EscrowContext
import PanZk.Bushel.VoiceCell
import PanZk.Bushel.CapCell

/-!
# An object of a bushel as an account of SolanaSquared

An account of SolanaSquared under a verifier key (`VkAccount`) has a commitment only that key's proofs change and balances
(`port`) the kernel keeps. Here the commitment is of the state of an object of a `BushelSpec`, and a leg of the account is a
`Session`: calls of the class, each accepted or refused against the state the last one left, as `BushelSpec.journal` records them.

A `Host` says how a class is read as an account: the commitment `H` of a count and a state, what a state holds of each asset
(`held`), and that an accepted step's deltas are the change of it. A key is `Hosted` when each leg it accepts shows a session the
leg's statement is of (`Host.Says`); `open_` is the receiver's reading of the session off the proof.

* `home_kept`: over any batch, through deposits and the changes of key that the account's floor and its present key allow (`Keys`), the
  account's commitment is of a state that meets the class's invariant, and its port has what the state holds and what it had over that.
  Or two of the states that the legs showed have one commitment (`Broken`, of the list `Chain` names).
* `refused_is_still`: a leg whose calls were all refused moves nothing and leaves the commitment, and `refused_checks`: each has a
  `RefusalReceipt` that checks at the state it was refused at.
* `legs_commit`: the legs of an execution without writes, exits and fee are a joint that commits (`MixedJoint.Commits`).
* `called_by_solana`: when Solana accounts are written in the same execution, the evidence for them states the account's leg, commitment
  and deltas included; so a program's call into a bushel is done with the program's own effects or not at all.
* `callers_take_part`: whoever a session's calls are by takes part in the transaction, when the receiver has read the callers off it.
* `upgrade_keeps`: a change of key leaves commitment, port and floor, every other account, and what the ledger holds of each asset;
  `floorHolds_of_cert`: a key whose circuit has a `CompiledCert` refines the floor the certificate is for.
* `classSpec`: a class of the kit is such a bushel, and its host's state is the state its program commits (`classSpec_next`).
* `family`: many objects of one class, by name, in one account.
-/

namespace PanZk.Bushel.SolanaSquaredInterop

open PanZk.Bushel
open PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared (Backend Config L2State Action Exec LegStatement VkAccount)

set_option autoImplicit false

/-! ## A class as an account -/

/-- How a class signs its deltas: what an object takes in (`Escrow`), or what it releases (`Pool5CellBridge`). A port counts
what comes in. -/
inductive Sense where
  | takes
  | releases
  deriving DecidableEq, Repr

def Sense.sign : Sense → Int
  | .takes => 1
  | .releases => -1

/-- An ordered session consumes the count of the state it starts from, as a chain of receipts does. A session of coordination-free
calls leaves the count, so that its commitment is of the set of its calls (`PanZk.Bushel.SolanaSquaredConfluent`). -/
inductive Mode where
  | ordered
  | confluent
  deriving DecidableEq, Repr

/-- What a leg shows: the count and the state it starts from, and its calls. -/
structure Session (B : BushelSpec) where
  mode : Mode
  n : Nat
  s : B.State
  calls : List B.Call

/-- How the objects of a class are accounts. -/
structure Host (B : BushelSpec) where
  p : B.Params
  H : Nat × B.State → Digest50
  sense : Sense
  /-- What an object in a state holds. -/
  held : B.State → AssetId → Int
  books : ∀ c s o s' ds, B.Inv p s → B.step c p s o = .accepted (s', ds) →
    ∀ a, held s' a = held s a + sense.sign * DeltaVec.net ds a
  /-- What a receiver asks of who calls. -/
  admits : LegStatement → Session B → Prop

variable {B : BushelSpec}

/-- The deltas a journal records: those of its accepted entries. -/
def movedBy {R : Type} : List (JournalEntry R) → DeltaVec
  | [] => []
  | .accepted r :: l => r.deltas ++ movedBy l
  | .refused _ :: l => movedBy l

namespace Host

variable (K : Host B)

/-- What a session records. -/
def entries (x : Session B) : List (JournalEntry B.Refusal) := (B.journal K.H .localPeer K.p x.n x.s x.calls).1

/-- The state a session ends in. -/
def last (x : Session B) : B.State := B.fold K.p x.s x.calls

/-- The count it ends at. -/
def count (x : Session B) : Nat :=
  match x.mode with
  | .ordered => (B.journal K.H .localPeer K.p x.n x.s x.calls).2.1
  | .confluent => x.n

/-- What a leg's statement says when `x` is its session. -/
structure Says (st : LegStatement) (x : Session B) : Prop where
  before : st.before = K.H (x.n, x.s)
  after : st.after = K.H (K.count x, K.last x)
  deltas : ∀ a, DeltaVec.net st.deltas a = K.sense.sign * DeltaVec.net (movedBy (K.entries x)) a
  calls : K.admits st x
  unordered : x.mode = .confluent → ∀ c ∈ x.calls, B.confluent.isConfluent c.2 = true

end Host

/-- **A session keeps the class's invariant and its books**: what the state holds changes by what the journal says was moved. -/
theorem journal_books (K : Host B) : ∀ (l : List B.Call) (n : Nat) (s : B.State), B.Inv K.p s →
    B.Inv K.p (B.fold K.p s l) ∧ ∀ a, K.held (B.fold K.p s l) a =
      K.held s a + K.sense.sign * DeltaVec.net (movedBy (B.journal K.H .localPeer K.p n s l).1) a
  | [], _, s, i => ⟨i, fun a => by simp [BushelSpec.journal, movedBy]⟩
  | x :: l, n, s, i => by
    rw [BushelSpec.fold_cons]
    cases h : B.step x.1 K.p s x.2 with
    | accepted r =>
      obtain ⟨s', ds⟩ := r
      have e := B.exec_accepted K.H .localPeer K.p n s s' ds x h
      rw [B.next_accepted (c := x.1) (o := x.2) h]
      obtain ⟨i', b⟩ := journal_books K l (n + 1) s' (B.inv_step _ _ _ _ _ _ i h)
      refine ⟨i', fun a => ?_⟩
      simp only [BushelSpec.journal, e, movedBy, DeltaVec.net_append]
      rw [b a, K.books _ _ _ _ _ i h a, Int.mul_add, Int.add_assoc]
    | refused r =>
      have e := B.exec_refused K.H .localPeer K.p n s x r h
      rw [B.next_refused (c := x.1) (o := x.2) h]
      simp only [BushelSpec.journal, e, movedBy]
      exact journal_books K l n s i

/-! ## Refusals -/

theorem journal_refused : ∀ (K : Host B) (l : List B.Call) (n : Nat) (s : B.State),
    (∀ c ∈ l, ∃ r, B.step c.1 K.p s c.2 = .refused r) →
      (B.journal K.H .localPeer K.p n s l).2 = (n, s) ∧ movedBy (B.journal K.H .localPeer K.p n s l).1 = []
  | _, [], _, _, _ => ⟨rfl, rfl⟩
  | K, x :: l, n, s, h => by
    obtain ⟨r, hr⟩ := h x List.mem_cons_self
    have e := B.exec_refused K.H .localPeer K.p n s x r hr
    simp only [BushelSpec.journal, e, movedBy]
    exact journal_refused K l n s fun c m => h c (List.mem_cons_of_mem _ m)

/-- **A refused call moves nothing.** A leg whose calls the class all refuses leaves the commitment it found, and the port as it was. -/
theorem refused_is_still {K : Host B} {st : LegStatement} {x : Session B} (says : K.Says st x)
    (h : ∀ c ∈ x.calls, ∃ r, B.step c.1 K.p x.s c.2 = .refused r) :
    st.after = st.before ∧ ∀ a, DeltaVec.net st.deltas a = 0 := by
  obtain ⟨same, none⟩ := journal_refused K x.calls x.n x.s h
  refine ⟨?_, fun a => by rw [says.deltas, Host.entries, none]; simp⟩
  have l : K.last x = x.s := by
    rw [Host.last, ← B.journal_state K.H .localPeer K.p x.calls x.n x.s, same]
  have c : K.count x = x.n := by unfold Host.count; split <;> simp [same]
  rw [says.after, says.before, l, c]

/-- What a refused call leaves is a receipt that whoever has the state checks by running the step. -/
theorem refused_checks (K : Host B) (n : Nat) (s : B.State) (x : B.Call) (r : B.Refusal) (h : B.step x.1 K.p s x.2 = .refused r) :
    K.entries ⟨.ordered, n, s, [x]⟩ = [.refused ⟨K.H (n, s), x.1.caller, x.1.verifiedEra, r⟩] ∧
      BushelSpec.RefusalReceipt.Checks K.H K.p ⟨K.H (n, s), x.1.caller, x.1.verifiedEra, r⟩ n s x := by
  refine ⟨?_, B.exec_refused_checks K.H K.p n s x r h⟩
  simp only [Host.entries, BushelSpec.journal, B.exec_refused K.H .localPeer K.p n s x r h]

/-! ## An account over a batch -/

/-- Two of the listed inputs differ and have one digest. The list is finite and each theorem names it. -/
def Broken {α : Type} (H : α → Digest50) (Q : List α) : Prop := ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ H x = H y

theorem Broken.mono {α : Type} {H : α → Digest50} {Q R : List α} (h : Broken H Q) (sub : ∀ x ∈ Q, x ∈ R) : Broken H R :=
  let ⟨x, hx, y, hy, r⟩ := h; ⟨x, sub x hx, y, sub y hy, r⟩

theorem same_or_broken {α : Type} {H : α → Digest50} {Q : List α} {x y : α} (hx : x ∈ Q) (hy : y ∈ Q) (e : H x = H y) :
    x = y ∨ Broken H Q :=
  (Classical.em (x = y)).imp_right fun ne => ⟨x, hx, y, hy, ne, e⟩

/-- How a receiver reads the session of a leg under a key off its proof. -/
abbrev Reading (P : Type) (B : BushelSpec) := Digest50 → LegStatement → P → Session B

/-- The key `vk` is the class's: each leg it accepts is of the session the receiver reads. -/
def Hosted {P : Type} (be : Backend P) (K : Host B) (open_ : Reading P B) (vk : Digest50) : Prop :=
  ∀ st prf, be.leg vk st prf = true → K.Says st (open_ vk st prf)

section Replay

/-! ### A receiver that can replay the session -/

/-- Check every asset that either the leg or the journal mentions. Compare signed
totals in ℤ so a withdrawal never needs a negated word to fit in 64 bits. -/
def Sense.matchesDeltas (s : Sense) (leg log : DeltaVec) : Bool :=
  (leg ++ log).all fun d => DeltaVec.net leg d.asset == s.sign * DeltaVec.net log d.asset

theorem Sense.matchesDeltas_iff (s : Sense) (leg log : DeltaVec) :
    s.matchesDeltas leg log = true ↔ ∀ a, DeltaVec.net leg a = s.sign * DeltaVec.net log a := by
  rw [matchesDeltas, List.all_eq_true]
  constructor
  · intro h a
    by_cases seen : ∃ d ∈ leg ++ log, d.asset = a
    · obtain ⟨d, hd, rfl⟩ := seen
      exact beq_iff_eq.mp (h d hd)
    · rw [DeltaVec.net_eq_zero_of_not_mem leg a (fun d hd e => seen ⟨d, List.mem_append_left _ hd, e⟩),
          DeltaVec.net_eq_zero_of_not_mem log a (fun d hd e => seen ⟨d, List.mem_append_right _ hd, e⟩),
          Int.mul_zero]
  · exact fun h d _ => beq_iff_eq.mpr (h d.asset)

variable (K : Host B) (admit : ∀ st x, Decidable (K.admits st x))

/-- Run the journal once. Ordered calls advance the count on acceptance. A confluent
session keeps its count and every call must belong to the confluent class. -/
def Host.replay (st : LegStatement) (x : Session B) : Bool :=
  let j := B.journal K.H .localPeer K.p x.n x.s x.calls
  let n := match x.mode with
    | .ordered => j.2.1
    | .confluent => x.n
  decide (st.before = K.H (x.n, x.s)) && decide (st.after = K.H (n, j.2.2)) &&
    K.sense.matchesDeltas st.deltas (movedBy j.1) && @decide _ (admit st x) &&
    decide (x.mode = .confluent → ∀ c ∈ x.calls, B.confluent.isConfluent c.2 = true)

theorem Host.replay_iff (st : LegStatement) (x : Session B) :
    K.replay admit st x = true ↔ K.Says st x := by
  simp only [replay, Bool.and_eq_true, decide_eq_true_eq, Sense.matchesDeltas_iff, BushelSpec.journal_state]
  exact ⟨fun ⟨⟨⟨⟨b, a⟩, d⟩, c⟩, u⟩ => ⟨b, a, d, c, u⟩,
    fun h => ⟨⟨⟨⟨h.before, h.after⟩, h.deltas⟩, h.calls⟩, h.unordered⟩⟩

/-- Consecutive statements agree at the boundary. If the two accepted
replays disagree on the intermediate count or state, those two actual
openings witness the exception in the chain theorem. -/
theorem replay_mismatch {a b : LegStatement} {x y : Session B}
    (left : K.replay admit a x = true) (right : K.replay admit b y = true)
    (link : a.after = b.before) (different : (K.count x, K.last x) ≠ (y.n, y.s)) :
    Broken K.H [(K.count x, K.last x), (y.n, y.s)] := by
  have l := (K.replay_iff admit a x).mp left
  have r := (K.replay_iff admit b y).mp right
  exact ⟨_, List.mem_cons_self, _, List.mem_cons_of_mem _ List.mem_cons_self,
    different, l.after.symm.trans (link.trans r.before)⟩

theorem replay_continuity {a b : LegStatement} {x y : Session B}
    (left : K.replay admit a x = true) (right : K.replay admit b y = true)
    (link : a.after = b.before) :
    (K.count x = y.n ∧ K.last x = y.s) ∨
      Broken K.H [(x.n, x.s), (K.count x, K.last x), (y.n, y.s), (K.count y, K.last y)] := by
  by_cases eq : (K.count x, K.last x) = (y.n, y.s)
  · exact .inl (Prod.mk.inj eq)
  · apply Or.inr
    apply (replay_mismatch K admit left right link eq).mono
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    exact .inr (hz.imp_right Or.inl)

/-- A receiver with the session in hand keeps the original proof check and replays
the class at this key alone. A receiver with only a private proof still needs soundness. -/
def replayBackend {P : Type} (be : Backend P) (open_ : Reading P B) (vk : Digest50) : Backend P :=
  { be with leg := fun key st p =>
      be.leg key st p && (if key = vk then K.replay admit st (open_ key st p) else true) }

theorem replay_leg_iff {P : Type} (be : Backend P) (open_ : Reading P B) (vk : Digest50) (st : LegStatement) (p : P) :
    (replayBackend K admit be open_ vk).leg vk st p = true ↔ be.leg vk st p = true ∧ K.Says st (open_ vk st p) := by
  simp only [replayBackend, ↓reduceIte, Bool.and_eq_true, Host.replay_iff]

theorem hosted_replay {P : Type} (be : Backend P) (open_ : Reading P B) (vk : Digest50) :
    Hosted (replayBackend K admit be open_ vk) K open_ vk :=
  fun st p ok => ((replay_leg_iff K admit be open_ vk st p).mp ok).2

#assert_std_axioms Sense.matchesDeltas_iff Host.replay_iff replay_leg_iff hosted_replay

end Replay

/-- Every key the floor `f` admits is the class's. For `f` a compiled class, `floorHolds_of_cert` is this without the reading. -/
def FloorHosts {P : Type} (be : Backend P) (K : Host B) (open_ : Reading P B) (f : Digest50) : Prop :=
  ∀ vk prf, be.floor f vk prf = true → Hosted be K open_ vk

/-- Keys that stay the class's: each `Good` key is, and a key that a good one of an account with the floor `fl` agrees to, and the floor
admits, is good. -/
structure Keys {P : Type} (be : Backend P) (K : Host B) (open_ : Reading P B) (fl : Option Digest50) (Good : Digest50 → Prop) : Prop where
  hosted : ∀ u, Good u → Hosted be K open_ u
  next : ∀ u tx k n vk auth p, Good u → be.handover u tx k n vk auth = true → SolanaSquared.admits be fl vk p = true → Good vk

/-- Under a floor that admits the class's keys alone, those are good. -/
theorem Keys.of_floor {P : Type} {be : Backend P} {K : Host B} {open_ : Reading P B} {f : Digest50} (h : FloorHosts be K open_ f) :
    Keys be K open_ (some f) (Hosted be K open_) :=
  ⟨fun _ g => g, fun _ _ _ _ vk _ p _ _ ok => h vk p ok⟩

/-- A key of the class that agrees to no other is good by itself, with a floor or without (`home.rs`: a home's key is such a one). -/
theorem Keys.of_sealed {P : Type} {be : Backend P} {K : Host B} {open_ : Reading P B} {fl : Option Digest50} {u : Digest50}
    (h : Hosted be K open_ u) (shut : ∀ tx k n vk auth, be.handover u tx k n vk auth = false) : Keys be K open_ fl (· = u) :=
  ⟨fun _ e => e ▸ h, fun _ tx k n vk auth _ e agreed _ => by rw [e, shut] at agreed; cases agreed⟩

/-- What happened to the account at `k`, and the states its legs showed, first and last of each. -/
inductive Chain {P : Type} (be : Backend P) (cfg : Config) (K : Host B) (open_ : Reading P B) (k : Digest50) :
    List (Nat × B.State) → VkAccount → VkAccount → Prop where
  | nil (v : VkAccount) : Chain be cfg K open_ k [] v v
  | leg {v w : VkAccount} {Q : List (Nat × B.State)} (tx : Digest50) (slot : Nat) (g : SolanaSquared.Leg P) (key : g.key = k)
      (ok : be.leg v.vk (v.states tx slot g) g.proof = true) (rest : Chain be cfg K open_ k Q (v.after g) w) :
      Chain be cfg K open_ k (((open_ v.vk (v.states tx slot g) g.proof).n, (open_ v.vk (v.states tx slot g) g.proof).s) ::
        (K.count (open_ v.vk (v.states tx slot g) g.proof), K.last (open_ v.vk (v.states tx slot g) g.proof)) :: Q) v w
  | rekey {v w : VkAccount} {Q : List (Nat × B.State)} (tx vk : Digest50) (n : Nat) (auth p : P) (agreed : be.handover v.vk tx k n vk auth = true)
      (ok : SolanaSquared.admits be v.floor vk p = true)
      (rest : Chain be cfg K open_ k Q { v with vk, nonce := SolanaSquared.firstOfNext n } w) : Chain be cfg K open_ k Q v w
  | deposit {v w : VkAccount} {Q : List (Nat × B.State)} (d : SolanaSquared.Deposit) (mem : d ∈ cfg.deposits) (to_ : d.to = k)
      (rest : Chain be cfg K open_ k Q { v with port := SolanaSquared.bump d.asset d.amount v.port } w) :
      Chain be cfg K open_ k Q v w

section Chains

variable {P : Type} {be : Backend P} {cfg : Config} {K : Host B} {open_ : Reading P B} {k : Digest50}

theorem Chain.trans {Q R : List (Nat × B.State)} {u v w : VkAccount} (a : Chain be cfg K open_ k Q u v)
    (b : Chain be cfg K open_ k R v w) : Chain be cfg K open_ k (Q ++ R) u w := by
  induction a with
  | nil => exact b
  | leg tx slot g key ok _ ih => exact .leg tx slot g key ok (ih b)
  | rekey tx vk n auth p agreed ok _ ih => exact .rekey tx vk n auth p agreed ok (ih b)
  | deposit d mem to_ _ ih => exact .deposit d mem to_ (ih b)

theorem chain_of_updated {tx : Digest50} {slot : Nat} {v w : VkAccount} (u : SolanaSquared.Updated be tx slot k v w) :
    ∃ Q, Chain be cfg K open_ k Q v w := by
  induction u with
  | same v => exact ⟨[], .nil v⟩
  | leg g key ok _ ih => obtain ⟨Q, c⟩ := ih; exact ⟨_, .leg tx slot g key ok c⟩

/-- Whatever an action does to the account is a chain. -/
theorem chain_of_apply {s s' : L2State} {act : Action P} (h : SolanaSquared.apply cfg be s act = some s') {v : VkAccount}
    (g : SolanaSquared.get k s.accounts = some (.vk v)) :
    ∃ Q w, SolanaSquared.get k s'.accounts = some (.vk w) ∧ Chain be cfg K open_ k Q v w := by
  obtain ⟨w, gw, _, how⟩ := SolanaSquared.vkAccount_needs_its_key h g
  rcases how with rfl | ⟨e, _, u⟩ | ⟨vk, _, auth, p, _, u⟩ | ⟨d, at_, to_, rfl⟩
  · exact ⟨[], _, gw, .nil _⟩
  · obtain ⟨Q, c⟩ := chain_of_updated u; exact ⟨Q, w, gw, c⟩
  · refine ⟨[], w, gw, ?_⟩
    rw [u.after]; exact .rekey _ vk _ auth p u.handover u.admitted (.nil _)
  · exact ⟨[], _, gw, .deposit d (List.mem_of_getElem? at_) to_ (.nil _)⟩

theorem chain_of_applyAll : ∀ (acts : List (Action P)) {s s' : L2State}, SolanaSquared.applyAll cfg be s acts = some s' →
    ∀ {v : VkAccount}, SolanaSquared.get k s.accounts = some (.vk v) →
      ∃ Q w, SolanaSquared.get k s'.accounts = some (.vk w) ∧ Chain be cfg K open_ k Q v w
  | [], s, s', h, v, g => by obtain rfl := (Option.some.inj h).symm; exact ⟨[], v, g, .nil v⟩
  | a :: acts, s, s', h, v, g => by
    simp only [SolanaSquared.applyAll] at h
    split at h
    · cases h
    rename_i s₁ e
    obtain ⟨Q, u, gu, c⟩ := chain_of_apply (K := K) (open_ := open_) e g
    obtain ⟨R, w, gw, d⟩ := chain_of_applyAll acts h gu
    exact ⟨Q ++ R, w, gw, c.trans d⟩

/-- The account at a state of the class: under a good key, with the floor `fl`, committing to a state that meets the invariant,
with at least `over` more in its port than the state holds. -/
structure Stands (K : Host B) (fl : Option Digest50) (Good : Digest50 → Prop) (over : AssetId → Int) (v : VkAccount) (n : Nat)
    (s : B.State) : Prop where
  key : Good v.vk
  floor : v.floor = fl
  commitment : v.commitment = K.H (n, s)
  inv : B.Inv K.p s
  port : ∀ a, K.held s a + over a ≤ SolanaSquared.net v.port a

theorem chain_stands {fl : Option Digest50} {Good : Digest50 → Prop} (keys : Keys be K open_ fl Good) {over : AssetId → Int} {Q : List (Nat × B.State)} {v w : VkAccount}
    (c : Chain be cfg K open_ k Q v w) : ∀ {n : Nat} {s : B.State}, Stands K fl Good over v n s →
      (∃ n' s', Stands K fl Good over w n' s') ∨ Broken K.H ((n, s) :: Q) := by
  induction c with
  | nil v => exact fun h => .inl ⟨_, _, h⟩
  | @leg v w Q tx slot g key ok _ ih =>
    intro n s h
    have says := keys.hosted _ h.key _ _ ok
    generalize open_ v.vk (v.states tx slot g) g.proof = x at says ⊢
    have e : K.H (n, s) = K.H (x.n, x.s) := h.commitment.symm.trans says.before
    rcases same_or_broken (Q := (n, s) :: (x.n, x.s) :: (K.count x, K.last x) :: Q) List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self) e with eq | b
    · obtain ⟨en, es⟩ := Prod.mk.inj eq
      obtain ⟨inv, books⟩ := journal_books K x.calls x.n x.s (es ▸ h.inv)
      have next : Stands K fl Good over (v.after g) (K.count x) (K.last x) :=
        { key := h.key
          floor := h.floor
          commitment := says.after
          inv := inv
          port := fun a => by
            have p := h.port a
            have b := books a
            have d := says.deltas a
            show _ ≤ SolanaSquared.net (SolanaSquared.adjust v.port (SolanaSquared.ofDeltas g.deltas)) a
            rw [SolanaSquared.net_adjust, SolanaSquared.net_ofDeltas]
            change DeltaVec.net g.deltas a = _ at d
            rw [Host.entries] at d
            rw [Host.last, b, ← d, ← es]
            omega }
      exact (ih next).imp_right fun b => b.mono fun y m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    · exact .inr b
  | rekey tx vk n auth p agreed ok _ ih =>
    intro n s h
    refine ih { key := ?_, floor := h.floor, commitment := h.commitment, inv := h.inv, port := h.port }
    rw [h.floor] at ok
    exact keys.next _ _ _ _ vk _ p h.key agreed ok
  | deposit d _ _ _ ih =>
    intro n s h
    refine ih { key := h.key, floor := h.floor, commitment := h.commitment, inv := h.inv, port := fun a => ?_ }
    have := h.port a
    show _ ≤ SolanaSquared.net (SolanaSquared.bump d.asset d.amount _) a
    rw [SolanaSquared.net_bump]
    split <;> omega

/-- **An object of a bushel is kept by its class for good.** Take any batch, with anybody's transactions, deposits and changes of
keys, from a state where the account at `k` stands at a state of the class. After it the account stands at a
state of the class: the invariant holds, the key is a good one, and what the state holds is in the port, with whatever was over
before. Or two states among the first and those the account's accepted legs showed have one commitment, by whichever chain of legs
and changes of key the account came there.

`keys` is `Keys.of_floor`, by the soundness of the verifier of floor proofs, or `Keys.of_sealed`. -/
theorem home_kept {fl : Option Digest50} {Good : Digest50 → Prop} (keys : Keys be K open_ fl Good) {over : AssetId → Int} {acts : List (Action P)} {s s' : L2State}
    (run : SolanaSquared.applyAll cfg be s acts = some s') {v : VkAccount} (at_ : SolanaSquared.get k s.accounts = some (.vk v))
    {n : Nat} {x : B.State} (h : Stands K fl Good over v n x) :
    ∃ w, SolanaSquared.get k s'.accounts = some (.vk w) ∧ (∃ Q, Chain be cfg K open_ k Q v w) ∧
      ∀ Q, Chain be cfg K open_ k Q v w → (∃ n' x', Stands K fl Good over w n' x') ∨ Broken K.H ((n, x) :: Q) := by
  obtain ⟨Q, w, gw, c⟩ := chain_of_applyAll (K := K) (open_ := open_) acts run at_
  exact ⟨w, gw, ⟨Q, c⟩, fun _ c => chain_stands keys c h⟩

/-- **A new object**: an account made with the commitment of the class's first state, under a good key, stands there. -/
theorem created_stands {fl : Option Digest50} {Good : Digest50 → Prop} {vk : Digest50} {s s' : L2State} {n : Nat} {p : P}
    (good : SolanaSquared.admits be fl vk p = true → Good vk)
    (empty : ∀ a, K.held (B.init K.p) a = 0)
    (h : SolanaSquared.apply cfg be s (.create vk fl (K.H (0, B.init K.p)) n p) = some s') :
    ∃ v over, SolanaSquared.get (cfg.home vk fl (K.H (0, B.init K.p)) n) s'.accounts = some (.vk v) ∧ Stands K fl Good over v 0 (B.init K.p) ∧
      ∀ a, over a = SolanaSquared.net (SolanaSquared.heldBy (SolanaSquared.get (cfg.home vk fl (K.H (0, B.init K.p)) n) s.accounts)) a := by
  obtain ⟨port, e, _, adm, rfl⟩ := SolanaSquared.create_some h
  refine ⟨_, fun a => SolanaSquared.net port a, by rw [SolanaSquared.get_put, ite_eq_left rfl], ⟨good adm, rfl, rfl, B.inv_init _, fun a => ?_⟩,
    SolanaSquared.waiting_holds e⟩
  rw [empty]; simp

/-- **An upgrade changes the code and nothing else.** The account has the new key, which its floor admits and its old key agreed to,
with the commitment, the port and the floor it had; every other account is as it was; and the ledger holds of each asset what it held.
An asset is named by the bushel that issues it (`AssetId`), never by a key, so no asset is another's after it either. -/
theorem upgrade_keeps {s s' : L2State} {vk : Digest50} {skip : Nat} {auth p : P} {v : VkAccount}
    (h : SolanaSquared.apply cfg be s (.upgrade k vk skip auth p) = some s') (g : SolanaSquared.get k s.accounts = some (.vk v)) :
    SolanaSquared.get k s'.accounts = some (.vk ⟨vk, v.floor, v.commitment, v.port, SolanaSquared.firstOfNext (v.nonce + skip)⟩) ∧
      be.handover v.vk (cfg.handoverTx k (v.nonce + skip) vk) k (v.nonce + skip) vk auth = true ∧ SolanaSquared.admits be v.floor vk p = true ∧
      (∀ j, j ≠ k → SolanaSquared.get j s'.accounts = SolanaSquared.get j s.accounts) ∧
      ∀ a, SolanaSquared.supply s' a = SolanaSquared.supply s a := by
  simp only [SolanaSquared.apply, g] at h
  obtain ⟨_, _, hand, adm, rfl⟩ := SolanaSquared.rekey_some h
  refine ⟨by rw [SolanaSquared.get_put, ite_eq_left rfl], hand, adm, fun j ne => ?_, fun a => ?_⟩
  · rw [SolanaSquared.get_put, ite_eq_right (Ne.symm ne)]
  · simp only [SolanaSquared.supply, SolanaSquared.held_put, g, SolanaSquared.heldBy, Option.map_some, Option.getD_some, SolanaSquared.Account.holds]; omega

end Chains

/-! ## An execution -/

/-- A leg of an account as a private leg of a joint. -/
def asPrivate {P : Type} (v : VkAccount) (g : SolanaSquared.Leg P) : Leg where
  owner := 0
  vk := v.vk
  body := .priv ⟨v.commitment, g.commitment, g.deltas⟩

theorem asPrivate_deltas {P : Type} : ∀ l : List (VkAccount × SolanaSquared.Leg P),
    MixedJoint.deltas? (l.map fun x => asPrivate x.1 x.2) = some (l.flatMap fun x => x.2.deltas)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, MixedJoint.deltas?, asPrivate_deltas l, List.flatMap_cons]; rfl

theorem net_flatMap {P : Type} (a : AssetId) : ∀ l : List (SolanaSquared.Leg P),
    SolanaSquared.net (l.flatMap fun g => SolanaSquared.ofDeltas g.deltas) a = DeltaVec.net (l.flatMap (·.deltas)) a
  | [] => rfl
  | g :: l => by
    simp only [List.flatMap_cons, SolanaSquared.net_append, DeltaVec.net_append, SolanaSquared.net_ofDeltas, net_flatMap a l]

section Executions

variable {P : Type} {be : Backend P} {cfg : Config}

/-- **The legs of an execution are a joint that commits**, whatever accounts they are of, when it writes no Solana account, pays
nothing out and takes no fee. -/
theorem legs_commit {s s' : L2State} {e : Exec P} (h : SolanaSquared.apply cfg be s (.exec e) = some s') (writes : e.writes = [])
    (exits : e.exits = []) (fee : e.fee = 0) (of_ : SolanaSquared.Leg P → VkAccount) :
    MixedJoint.Commits (e.legs.map fun g => asPrivate (of_ g) g) := by
  obtain ⟨_, _, l, written, l', ew, _, bal, _, _⟩ := SolanaSquared.clear_some (SolanaSquared.exec_clears h).2
  rw [writes] at ew
  simp only [SolanaSquared.writeAll, Option.some.injEq, Prod.mk.injEq] at ew
  obtain ⟨_, rfl⟩ := ew
  have d := asPrivate_deltas (e.legs.map fun g => (of_ g, g))
  rw [List.map_map, List.flatMap_map] at d
  refine ⟨_, d, fun a => ?_⟩
  have b := SolanaSquared.balanced_net bal a
  simp only [SolanaSquared.flow, exits, fee, SolanaSquared.amounts, SolanaSquared.net_append, SolanaSquared.net, List.map_nil,
    net_flatMap] at b
  simpa using b

/-- **A Solana program calls a bushel, and both happen or neither.** In an accepted execution that writes Solana accounts, the
evidence for the writes was accepted for a statement that has each leg's account, its commitment after and what it moves; and each leg
is proved under its account's key in the same transaction. -/
theorem called_by_solana {s s' : L2State} {e : Exec P} (h : SolanaSquared.apply cfg be s (.exec e) = some s') (writes : e.writes ≠ [])
    {g : SolanaSquared.Leg P} (mem : g ∈ e.legs) :
    SolanaSquared.evidenceOk be (SolanaSquared.statementOf s e) e.evidence = true ∧
      (g.key, g.commitment, g.deltas) ∈ (SolanaSquared.statementOf s e).calls ∧
      ∃ v u : VkAccount, SolanaSquared.get g.key s.accounts = some (.vk v) ∧ u.vk = v.vk ∧
        be.leg v.vk (u.states e.tx s.slot g) g.proof = true := by
  obtain ⟨_, ev, l, written, l', ew, el, _, _, _⟩ := SolanaSquared.clear_some (SolanaSquared.exec_clears h).2
  obtain ⟨v, u, gv, same, acc⟩ := SolanaSquared.legAllCfg_each _ el g mem
  exact ⟨ev.resolve_left writes, List.mem_map.2 ⟨g, mem, rfl⟩, v, u, SolanaSquared.writeAll_isVk _ ew v gv, same, acc⟩

/-- **Who calls takes part.** When a receiver admits a session only if the account of each caller is among those the transaction
names, each caller of a session in an accepted execution takes part in it: by a leg proved under its own key that names the transaction,
or by accepted evidence about the transaction that writes its account.

What a leg under a key says of the key's holder is for the key to say. An order that its owner signed, or a recovery that anybody
finishes, is a good leg in a transaction its holder never saw. So `home.rs` takes for a caller only an account whose leg's proof signs
the transaction itself. -/
theorem callers_take_part {K : Host B} {open_ : Reading P B} {s s' : L2State} {e : Exec P}
    (h : SolanaSquared.apply cfg be s (.exec e) = some s') (who : Session B → PrincipalId → Digest50)
    (named : ∀ st x, K.admits st x → ∀ c ∈ x.calls, ∃ ks, cfg.names st.tx = some ks ∧ who x c.1.caller ∈ ks)
    {g : SolanaSquared.Leg P} (mem : g ∈ e.legs)
    (hosted : ∀ v, SolanaSquared.get g.key s.accounts = some (.vk v) → Hosted be K open_ v.vk) :
    ∃ v u : VkAccount, SolanaSquared.get g.key s.accounts = some (.vk v) ∧
      K.Says (u.states e.tx s.slot g) (open_ v.vk (u.states e.tx s.slot g) g.proof) ∧
      ∀ c ∈ (open_ v.vk (u.states e.tx s.slot g) g.proof).calls,
        SolanaSquared.Consents be s e.tx e (who (open_ v.vk (u.states e.tx s.slot g) g.proof) c.1.caller) := by
  obtain ⟨fresh, _, l, written, l', ew, el, _, _, rfl⟩ := SolanaSquared.clear_some (SolanaSquared.exec_clears h).2
  obtain ⟨v, u, gv, same, acc⟩ := SolanaSquared.legAllCfg_each _ el g mem
  have gv := SolanaSquared.writeAll_isVk _ ew v gv
  have says := hosted v gv _ _ acc
  refine ⟨v, u, gv, says, fun c hc => ?_⟩
  obtain ⟨ks, nk, mk⟩ := named _ _ says.calls c hc
  rcases SolanaSquared.done_by_exec_or_upgrade h (tx := e.tx) List.mem_cons_self
    (fun m => by rw [List.contains_iff_mem.2 m] at fresh; cases fresh) with ⟨e', ks', eq, _, _, nk', all⟩ | ⟨_, _, _, _, _, _, eq, _⟩
  · cases eq
    obtain rfl := Option.some.inj (nk.symm.trans nk')
    exact all _ mk
  · cases eq

end Executions

/-! ## Floors that are compiled classes -/

section Compiled

open PanZk.Bushel.CompiledFloor
/-- **A key whose circuit has a certificate refines the floor.** `floor`: what the floor lets an update be is a behaviour the
registry's floor permits, `reads` saying which behaviour a statement shows. `legSound`: a proof the backend accepts under the
certified key has a satisfying trace of the circuit that key is registered for, whose inputs carry a call, and the statement shows what
the trace does. With it `solanaSquared_upgrade_preserves_floor` holds the account to the floor through any number of upgrades, and
`compiled_upgrade_accepted_exit_live` says each live state still has a way out under the new key. -/
theorem floorHolds_of_cert {P : Type} {be : Backend P} {allows : SolanaSquared.Floors} {f : Digest50} (R : CompiledRegistry)
    (cert : CompiledCert R) (reads : LegStatement → OpBehaviour → Prop) (floor : allows f = fun st => ∃ b, reads st b ∧ R.Floor b)
    (legSound : ∀ st prf, be.leg cert.vk st prf = true → ∃ (args cells tmp : List PanZk.Pancake.Word) (clock : PanZk.Pancake.Word)
      (w : Nat → BitVec 64), args.length = R.sg.nargs ∧ cells.length = R.sg.ncells ∧ tmp.length = progTmp R.sg cert.P ∧
        1 + (cert.P.run R.sg (opEnv args cells)).2.2 ≤ clock.toNat ∧ (progCircuit R.sg cert.P).Sat w ∧
        InputsCarry R.sg cert.P w args cells tmp clock ∧ reads st (observed R.sg cert.P (progCircuit R.sg cert.P) w args cells)) :
    SolanaSquared.FloorHolds be allows f cert.vk := by
  intro st prf h
  obtain ⟨args, cells, tmp, clock, w, ha, hc, ht, hk, sat, ins, sees⟩ := legSound st prf h
  rw [floor]
  exact ⟨_, sees, cert.refines _ (progCircuit_trace_shows_run R.sg cert.P cert.ok args cells tmp clock ha hc ht hk w sat ins)⟩

end Compiled

/-! ## Classes of the kit -/

section Classes

open PanZk.Bushel.Kit (W)

/-- How the results of a class of the kit are read: the code of a refusal (`0`: accepted) and the deltas, and whether the words of a
call are the ones of a context. A refused call leaves the state. -/
structure Decides {C S R Y : Type} (cl : Kit.Class C S R Y) where
  why : R → W
  deltas : R → DeltaVec
  speaks : AuthCtx → C → Bool
  still : ∀ c s r, cl.stepOf c s = some r → why r ≠ 0 → cl.after r = s

/-- Why a class of the kit refuses a call. -/
inductive ClassRefusal where
  /-- The call's words are not of the context it was checked in. -/
  | context
  /-- No operation has the call's tag. -/
  | unnamed
  | code (y : W)
  deriving DecidableEq, Repr

variable {C S R Y : Type}

/-- **A class of the kit as a bushel**: the step is the class's own, on the state its program commits. -/
def classSpec (cl : Kit.Class C S R Y) (D : Decides cl) (Inv : S → Prop) (vacant : Inv cl.vacant)
    (step : ∀ c s r, Inv s → cl.stepOf c s = some r → Inv (cl.after r)) : BushelSpec where
  State := S
  Params := Unit
  Op := C
  Refusal := ClassRefusal
  init _ := cl.vacant
  step ctx _ s c :=
    if D.speaks ctx c then
      match cl.stepOf c s with
      | none => .refused .unnamed
      | some r => if D.why r = 0 then .accepted (cl.after r, D.deltas r) else .refused (.code (D.why r))
    else .refused .context
  Inv _ s := Inv s
  inv_init _ := vacant
  inv_step ctx _ s c s' ds i h := by
    split at h
    · split at h
      · cases h
      · rename_i r e
        split at h
        · cases h; exact step c s r i e
        · cases h
    · cases h

theorem classSpec_accepted {cl : Kit.Class C S R Y} {D : Decides cl} {Inv : S → Prop} {vacant : Inv cl.vacant}
    {step : ∀ c s r, Inv s → cl.stepOf c s = some r → Inv (cl.after r)} {ctx : AuthCtx} {s s' : S} {c : C} {ds : DeltaVec}
    (h : (classSpec cl D Inv vacant step).step ctx () s c = .accepted (s', ds)) :
    ∃ r, cl.stepOf c s = some r ∧ D.why r = 0 ∧ s' = cl.after r ∧ ds = D.deltas r := by
  simp only [classSpec] at h
  split at h
  · split at h
    · cases h
    · rename_i r e
      split at h
      · rename_i w; cases h; exact ⟨r, e, w, rfl, rfl⟩
      · cases h
  · cases h

/-- **The host's state is the state the class's program commits**, for a refused call as for an accepted one. -/
theorem classSpec_next {cl : Kit.Class C S R Y} {D : Decides cl} {Inv : S → Prop} {vacant : Inv cl.vacant}
    {step : ∀ c s r, Inv s → cl.stepOf c s = some r → Inv (cl.after r)} {ctx : AuthCtx} {s : S} {c : C} {r : R}
    (speaks : D.speaks ctx c = true) (h : cl.stepOf c s = some r) :
    (classSpec cl D Inv vacant step).next () (ctx, c) s = cl.after r := by
  simp only [BushelSpec.next, stepNext, classSpec, speaks, h, ite_true]
  by_cases w : D.why r = 0
  · simp only [w, ite_true]
  · simp only [w, ite_false]; exact (D.still c s r h w).symm

/-! ### The escrow -/

/-- The words of a call that are of its context: the caller, whom it acts for, the slice and the era. -/
def escrowSpeaks (x : AuthCtx) (c : Escrow.Call) : Bool :=
  c.caller == x.caller && c.actor == x.actsFor c.tag.toNat && c.floor == x.grant.offset && c.ceil == x.sliceEnd && c.era == x.verifiedEra

def escrowDecides : Decides Escrow.cls where
  why := Escrow.Result.why
  deltas r := if r.n = 1 then [⟨r.dAsset, r.dDelta⟩] else []
  speaks := escrowSpeaks
  still _ _ _ h w := (Escrow.step_refused h w).1

/-- The escrow as a bushel. -/
def escrowSpec : BushelSpec :=
  classSpec Escrow.cls escrowDecides Escrow.Inv (fun nz => absurd rfl nz) fun _ _ _ i h => (Escrow.step_conserves h i).1

/-- Recover the context comparison and the accepted class result together
from the host's dispatch. The operation bit comes from the published tag. -/
theorem escrow_at {x : AuthCtx} {c : Escrow.Call} {s t : Escrow.St} {ds : DeltaVec}
    (ok : escrowSpec.step x () s c = .accepted (t, ds)) :
    c.At x c.tag.toNat ∧ ∃ r, Escrow.Accepted c s r ∧ t = r.st ∧ ds = escrowDecides.deltas r := by
  obtain ⟨r, ran, code, state, deltas⟩ := classSpec_accepted ok
  refine ⟨?_, r, ⟨ran, code⟩, state, deltas⟩
  have speaks : escrowSpeaks x c = true := by
    simp only [escrowSpec, classSpec] at ok
    split at ok
    · rename_i h; exact h
    · cases ok
  simpa only [escrowSpeaks, Bool.and_eq_true, beq_iff_eq, and_assoc, Escrow.Call.At] using speaks

/-- All three payment arms of the hosted escrow refine the tab step at the
actual verified context. No separate equality of context words is needed. -/
theorem escrow_payments {x : AuthCtx} {c : Escrow.Call} {s t : Escrow.St} {ds : DeltaVec}
    (ok : escrowSpec.step x () s c = .accepted (t, ds)) :
    ∃ r, Escrow.Accepted c s r ∧ t = r.st ∧ ds = escrowDecides.deltas r ∧
      (c.tag = 0 → Examples.tabStep x s.tab (.settle c.p0) = .accepted (t.tab, [⟨r.dAsset, r.dDelta⟩])) ∧
      (c.tag = 1 → Examples.tabStep x s.tab (.roll c.p0) = .accepted (t.tab, [])) ∧
      (c.tag = 2 → Examples.tabStep x s.tab .expire = .accepted (t.tab, [⟨r.dAsset, r.dDelta⟩])) := by
  obtain ⟨atCall, r, accepted, rfl, deltas⟩ := escrow_at ok
  refine ⟨r, accepted, rfl, deltas, fun tag => ?_, fun tag => ?_, fun tag => ?_⟩
  · rw [tag] at atCall
    exact Escrow.settle_at accepted tag x atCall
  · rw [tag] at atCall
    exact Escrow.roll_at accepted tag x atCall
  · rw [tag] at atCall
    exact Escrow.expire_at accepted tag x atCall

/-- What a cell holds: the units in escrow, of its asset. -/
def escrowHeld (s : Escrow.St) (a : AssetId) : Int := if s.asset = a then Escrow.escrowed s else 0

/-- A call that moves something moves the cell's asset, and no call changes the asset of a cell that holds any. -/
theorem escrow_asset {c : Escrow.Call} {s : Escrow.St} {r : Escrow.Result} (h : Escrow.step c s = some r) :
    (r.n = 1 → r.dAsset = r.st.asset) ∧ (r.st.asset = s.asset ∨ Escrow.escrowed s = 0) := by
  by_cases code : r.why = 0
  · by_cases opened : s.seq = 0
    · refine ⟨?_, .inr (by simp [Escrow.escrowed, opened])⟩
      obtain ⟨tag, -⟩ := Escrow.accepted_born ⟨h, code⟩ opened
      obtain ⟨-, rfl⟩ := (show Escrow.Accepted c s r from ⟨h, code⟩).at (a := Escrow.open_) (by rw [tag]; simp [Escrow.arms])
      exact fun _ => rfl
    · obtain ⟨a, mem, -, rfl⟩ := (show Escrow.Accepted c s r from ⟨h, code⟩).arm
      simp only [Escrow.arms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
      rcases mem with m | m | m | m | m | m | m | m | m | m | m <;> obtain ⟨tag, rfl⟩ := m
      case inr.inr.inr.inl =>
        obtain ⟨all, -⟩ := (show Escrow.Accepted c s _ from ⟨h, code⟩).at (a := Escrow.open_) (by rw [tag]; simp [Escrow.arms])
        have := all (s.seq == 0, .occupied) List.mem_cons_self
        exact absurd (beq_iff_eq.1 this) opened
      all_goals exact ⟨fun n => by first | rfl | exact absurd n (show ¬(0 : W) = 1 by decide), .inl rfl⟩
  · obtain ⟨st, n, -, -⟩ := Escrow.step_refused h code
    exact ⟨fun one => absurd (n.symm.trans one) (by decide), .inl (by rw [st])⟩

/-- **An escrow's books**: what a cell holds of each asset changes by the deltas of its call. -/
theorem escrow_books {c : Escrow.Call} {s : Escrow.St} {r : Escrow.Result} (h : Escrow.step c s = some r) (i : Escrow.Inv s) (a : AssetId) :
    escrowHeld r.st a = escrowHeld s a + DeltaVec.net (if r.n = 1 then [⟨r.dAsset, r.dDelta⟩] else []) a := by
  have cons := (Escrow.step_conserves h i).2
  obtain ⟨moved, same⟩ := escrow_asset h
  unfold Escrow.net at cons
  unfold escrowHeld
  by_cases n : r.n = 1
  · simp only [n, ite_true] at cons ⊢
    simp only [moved n, DeltaVec.net]
    rcases same with same | none
    · rw [← same]; split <;> omega
    · rw [none] at cons ⊢; split <;> split <;> omega
  · simp only [n, ite_false] at cons ⊢
    simp only [DeltaVec.net]
    rcases same with same | none
    · rw [← same]; split <;> omega
    · rw [none] at cons ⊢; split <;> split <;> omega

/-- **The escrow as an account.** Its port is asked for what its cells have in escrow, asset by asset. -/
def escrowHost (H : Nat × Escrow.St → Digest50) (admits : LegStatement → Session escrowSpec → Prop) : Host escrowSpec where
  p := ()
  H := H
  sense := .takes
  held := escrowHeld
  books _ s c _ _ i h a := by
    obtain ⟨r, e, -, rfl, rfl⟩ := classSpec_accepted h
    show _ = _ + 1 * _
    rw [Int.one_mul]
    exact escrow_books e i a
  admits := admits

/-! ### The voice and the capability: classes that hold nothing -/

def voiceDecides (speaks : AuthCtx → Voice.Call → Bool) : Decides Voice.cls where
  why := Voice.Result.why
  deltas _ := []
  speaks := speaks
  still _ _ _ h w := Voice.step_refused h w

def capSpeaks (x : AuthCtx) (c : Cap.Call) : Bool :=
  c.caller == x.caller && c.actor == x.actsFor c.tag.toNat && c.floor == x.grant.offset && c.ceil == x.sliceEnd && c.era == x.verifiedEra

def capDecides : Decides Cap.cls where
  why := Cap.Result.why
  deltas _ := []
  speaks := capSpeaks
  still _ _ _ h w := Cap.step_refused h w

/-- The host of a class whose results have no deltas: its accounts' ports are nobody's business but the kernel's. -/
def quietHost (cl : Kit.Class C S R Y) (D : Decides cl) (Inv : S → Prop) (vacant : Inv cl.vacant)
    (step : ∀ c s r, Inv s → cl.stepOf c s = some r → Inv (cl.after r)) (quiet : ∀ r, D.deltas r = []) (H : Nat × S → Digest50)
    (admits : LegStatement → Session (classSpec cl D Inv vacant step) → Prop) : Host (classSpec cl D Inv vacant step) where
  p := ()
  H := H
  sense := .takes
  held _ _ := 0
  books _ _ _ _ _ _ h a := by
    obtain ⟨r, _, _, _, rfl⟩ := classSpec_accepted h
    rw [quiet]; rfl
  admits := admits

end Classes

/-! ## Many objects in one account -/

section Families

/-- The object named `k`, of a list of named states. -/
def lookup {N S : Type} [DecidableEq N] (k : N) : List (N × S) → Option S
  | [] => none
  | (j, s) :: l => if j = k then some s else lookup k l

def store {N S : Type} [DecidableEq N] (k : N) (s : S) : List (N × S) → List (N × S)
  | [] => [(k, s)]
  | (j, t) :: l => if j = k then (k, s) :: l else (j, t) :: store k s l

theorem lookup_store {N S : Type} [DecidableEq N] (k : N) (s : S) (j : N) :
    ∀ l : List (N × S), lookup j (store k s l) = if k = j then some s else lookup j l
  | [] => by simp only [store, lookup]
  | (i, t) :: l => by
    unfold store
    split
    · rename_i h; subst h; simp only [lookup]; split <;> rfl
    · rename_i h
      simp only [lookup, lookup_store k s j l]
      split
      · rename_i e; subst e; rw [ite_eq_right (Ne.symm h)]
      · rfl

theorem mem_store {N S : Type} [DecidableEq N] {k : N} {s : S} {e : N × S} :
    ∀ {l : List (N × S)}, e ∈ store k s l → e = (k, s) ∨ e ∈ l
  | [], h => .inl (List.mem_singleton.1 h)
  | (j, t) :: l, h => by
    unfold store at h
    split at h
    · exact (List.mem_cons.1 h).imp_right (List.mem_cons_of_mem _)
    · rcases List.mem_cons.1 h with h | h
      · exact .inr (h ▸ List.mem_cons_self)
      · exact (mem_store h).imp_right (List.mem_cons_of_mem _)

theorem mem_lookup {N S : Type} [DecidableEq N] {k : N} {s : S} : ∀ {l : List (N × S)}, lookup k l = some s → (k, s) ∈ l
  | (j, t) :: l, h => by
    unfold lookup at h
    split at h
    · rename_i e; rw [← Option.some.inj h, e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_lookup h)

/-- What a list of objects holds in all. -/
def heldAll {N S : Type} (held : S → AssetId → Int) : List (N × S) → AssetId → Int
  | [], _ => 0
  | (_, s) :: l, a => held s a + heldAll held l a

theorem heldAll_store {N S : Type} [DecidableEq N] (held : S → AssetId → Int) (k : N) (s : S) (a : AssetId) :
    ∀ l : List (N × S), heldAll held (store k s l) a =
      heldAll held l a - (match lookup k l with | some t => held t a | none => 0) + held s a
  | [] => by simp [store, lookup, heldAll]
  | (j, t) :: l => by
    unfold store
    split
    · rename_i h; subst h; simp only [heldAll, lookup, ite_true]; omega
    · rename_i h; simp only [heldAll, lookup, ite_eq_right h, heldAll_store held k s a l]; omega

/-- **Objects of one class under one key**, by name, each in the first state until it is called: a call names one, and leaves the
others as they are. -/
def family (B : BushelSpec) (N : Type) [DecidableEq N] : BushelSpec where
  State := List (N × B.State)
  Params := B.Params
  Op := N × B.Op
  Refusal := B.Refusal
  init _ := []
  step c p l o :=
    match B.step c p ((lookup o.1 l).getD (B.init p)) o.2 with
    | .accepted r => .accepted (store o.1 r.1 l, r.2)
    | .refused r => .refused r
  Inv p l := ∀ e ∈ l, B.Inv p e.2
  inv_init _ _ h := by cases h
  inv_step c p l o l' ds i h := by
    split at h
    · rename_i r e
      cases h
      intro x m
      rcases mem_store m with rfl | m
      · refine B.inv_step c p _ o.2 r.1 r.2 ?_ e
        cases g : lookup o.1 l with
        | none => exact B.inv_init p
        | some t => exact i _ (mem_lookup g)
      · exact i x m
    · cases h

theorem family_accepted {N : Type} [DecidableEq N] {c : AuthCtx} {p : B.Params} {l l' : List (N × B.State)} {o : N × B.Op}
    {ds : DeltaVec} (h : (family B N).step c p l o = .accepted (l', ds)) :
    ∃ s', B.step c p ((lookup o.1 l).getD (B.init p)) o.2 = .accepted (s', ds) ∧ l' = store o.1 s' l := by
  simp only [family] at h
  split at h
  · rename_i r e; cases h; exact ⟨r.1, e, rfl⟩
  · cases h

/-- **The others are as they were.** -/
theorem family_frame {N : Type} [DecidableEq N] {c : AuthCtx} {p : B.Params} {l l' : List (N × B.State)} {o : N × B.Op}
    {ds : DeltaVec} (h : (family B N).step c p l o = .accepted (l', ds)) {j : N} (ne : j ≠ o.1) : lookup j l' = lookup j l := by
  obtain ⟨s', _, rfl⟩ := family_accepted h
  rw [lookup_store, ite_eq_right (Ne.symm ne)]

theorem family_books {N : Type} [DecidableEq N] (K : Host B) (empty : ∀ a, K.held (B.init K.p) a = 0) {c : AuthCtx}
    {l l' : List (N × B.State)} {o : N × B.Op} {ds : DeltaVec} (i : ∀ e ∈ l, B.Inv K.p e.2)
    (h : (family B N).step c K.p l o = .accepted (l', ds)) (a : AssetId) :
    heldAll K.held l' a = heldAll K.held l a + K.sense.sign * DeltaVec.net ds a := by
  obtain ⟨s', e, rfl⟩ := family_accepted h
  rw [heldAll_store]
  cases g : lookup o.1 l with
  | none =>
    rw [g] at e
    have := K.books c _ o.2 s' ds (B.inv_init _) e a
    simp only [empty] at this
    simp only
    omega
  | some t =>
    rw [g] at e
    have := K.books c _ o.2 s' ds (i _ (mem_lookup g)) e a
    simp only at this
    simp only
    omega

/-- The host of many objects, from the host of one that holds nothing at first. -/
def Host.family (K : Host B) (N : Type) [DecidableEq N] (empty : ∀ a, K.held (B.init K.p) a = 0)
    (H : Nat × List (N × B.State) → Digest50) (admits : LegStatement → Session (family B N) → Prop) : Host (family B N) where
  p := K.p
  H := H
  sense := K.sense
  held := heldAll K.held
  books _ _ _ _ _ i h a := family_books K empty i h a
  admits := admits

end Families

#assert_std_axioms journal_books refused_is_still refused_checks Keys.of_floor Keys.of_sealed chain_of_applyAll chain_stands home_kept created_stands upgrade_keeps
  legs_commit called_by_solana callers_take_part floorHolds_of_cert classSpec_next escrow_asset escrow_books escrowHost family_books family_frame

end PanZk.Bushel.SolanaSquaredInterop

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.SolanaSquaredInterop
import PanZk.Zkvm.SolanaSquaredBook.WindOut

/-!
# A bushel's account through its life on SolanaSquared: a step, a new key, and a vault that is frozen

`SolanaSquaredInterop` reads an object of a class as an account under a key whose legs are sessions of the class (`Hosted`). This file has what its
holder can count on:

* `bushel_step_preserves_solanasquared_conservation`: **a transaction moves exactly what the object's calls move.** Over the legs of one execution the account's
  balance of every asset changes by what the object's state gained or gave up, and the ledger has as much of every asset as before.
* `bushel_upgrade_preserves_floor_and_balance`: **a live object's code is replaced without the object noticing.** `ClassFloor` is a floor that says "a session
  of the class". When accepted floor proofs are true (`FloorSound`), the new key's legs are sessions of the class too, and the state, the balances and the
  floor are as they were, so everything here goes on holding under it.
* `bushel_never_locked`: **a frozen vault does not lock an object in.** From the state it stands at, any session of the class that releases lamports
  is paid to whom it names when its proof is shown, with nobody else's word, and the object stands at the session's last state. So the next one can follow, and what
  is left inside is what the class's own rules keep. `frozen_kept`: no move of the vault, by anyone, puts it anywhere else.

Where a statement says "or two of these states have one commitment", the states are listed.
-/

namespace PanZk.Bushel.SolanaSquaredBridge

open PanZk.Bushel
open PanZk.Bushel.SolanaSquaredInterop (Host Session Hosted FloorHosts Keys Reading Stands same_or_broken)
open PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared (Backend Config L2State Action Exec LegStatement VkAccount FloorSound FloorHolds Floors net native)

set_option autoImplicit false

variable {B : BushelSpec}

/-! ## A step -/

section Step

variable {P : Type} {be : Backend P} {K : Host B} {open_ : Reading P B} {k : Digest50}

/-- `v` commits to the state `s`, which meets the invariant, and has `over` more than `s` holds, to the unit. -/
structure Exact (K : Host B) (over : AssetId → Int) (v : VkAccount) (n : Nat) (s : B.State) : Prop where
  commitment : v.commitment = K.H (n, s)
  inv : B.Inv K.p s
  port : ∀ a, net v.port a = K.held s a + over a

/-- One leg. -/
theorem leg_exact {over : AssetId → Int} {tx : Digest50} {slot : Nat} {v : VkAccount} (hosted : Hosted be K open_ v.vk)
    (g : SolanaSquared.Leg P) (ok : be.leg v.vk (v.states tx slot g) g.proof = true) {n : Nat} {s : B.State} (h : Exact K over v n s) :
    let x := open_ v.vk (v.states tx slot g) g.proof
    Exact K over (v.after g) (K.count x) (K.last x) ∨ SolanaSquaredInterop.Broken K.H [(n, s), (x.n, x.s)] := by
  have says := hosted _ _ ok
  generalize open_ v.vk (v.states tx slot g) g.proof = x at says ⊢
  refine (same_or_broken (Q := [(n, s), (x.n, x.s)]) (by simp) (by simp) (h.commitment.symm.trans says.before)).imp_left fun eq => ?_
  obtain ⟨-, es⟩ := Prod.mk.inj eq
  obtain ⟨inv, books⟩ := SolanaSquaredInterop.journal_books K x.calls x.n x.s (es ▸ h.inv)
  refine ⟨says.after, inv, fun a => ?_⟩
  have d := says.deltas a
  have b := books a
  have p := h.port a
  show net (SolanaSquared.adjust v.port (SolanaSquared.ofDeltas g.deltas)) a = _
  rw [SolanaSquared.net_adjust, SolanaSquared.net_ofDeltas]
  change DeltaVec.net g.deltas a = _ at d
  rw [Host.entries] at d
  rw [Host.last, b, ← d, ← es, p]
  omega

/-- The legs an execution has for one account, with the states they show. -/
inductive Shown (be : Backend P) (K : Host B) (open_ : Reading P B) (k tx : Digest50) (slot : Nat) :
    List (Nat × B.State) → VkAccount → VkAccount → Prop where
  | none (v : VkAccount) : Shown be K open_ k tx slot [] v v
  | leg {v w : VkAccount} {Q : List (Nat × B.State)} (g : SolanaSquared.Leg P) (key : g.key = k)
      (ok : be.leg v.vk (v.states tx slot g) g.proof = true) (rest : Shown be K open_ k tx slot Q (v.after g) w) :
      Shown be K open_ k tx slot (((open_ v.vk (v.states tx slot g) g.proof).n, (open_ v.vk (v.states tx slot g) g.proof).s) ::
        (K.count (open_ v.vk (v.states tx slot g) g.proof), K.last (open_ v.vk (v.states tx slot g) g.proof)) :: Q) v w

theorem shown_of_updated {tx : Digest50} {slot : Nat} {v w : VkAccount} (u : SolanaSquared.Updated be tx slot k v w) :
    ∃ Q, Shown be K open_ k tx slot Q v w := by
  induction u with
  | same v => exact ⟨[], .none v⟩
  | leg g key ok _ ih => obtain ⟨Q, c⟩ := ih; exact ⟨_, .leg g key ok c⟩

theorem shown_key {tx : Digest50} {slot : Nat} {Q : List (Nat × B.State)} {v w : VkAccount} (c : Shown be K open_ k tx slot Q v w) :
    w.vk = v.vk ∧ w.floor = v.floor := by
  induction c with
  | none => exact ⟨rfl, rfl⟩
  | leg _ _ _ _ ih => exact ih

theorem shown_exact {over : AssetId → Int} {tx : Digest50} {slot : Nat} {Q : List (Nat × B.State)} {v w : VkAccount}
    (c : Shown be K open_ k tx slot Q v w) : Hosted be K open_ v.vk → ∀ {n : Nat} {s : B.State}, Exact K over v n s →
      w.vk = v.vk ∧ w.floor = v.floor ∧ ((∃ n' s', Exact K over w n' s') ∨ SolanaSquaredInterop.Broken K.H ((n, s) :: Q)) := by
  induction c with
  | none v => exact fun _ _ _ h => ⟨rfl, rfl, .inl ⟨_, _, h⟩⟩
  | leg g key ok rest ih =>
    intro hosted n s h
    rcases leg_exact hosted g ok h with next | b
    · obtain ⟨e, f, r⟩ := ih hosted next
      exact ⟨e, f, r.imp_right fun b => b.mono fun y m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)⟩
    · refine ⟨(shown_key rest).1, (shown_key rest).2, .inr (b.mono fun y m => ?_)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
      rcases m with m | m <;> simp [m]

/-- **A transaction moves exactly what the object's calls move.** Take an execution that touches the account of an object, among whatever else is in it. After it the
account commits to a state the class allows, and for every asset the account has gained what the state has: `over`, what it had beside, is the same number before and after. The
key and the floor are the same. And the ledger as a whole has more or less of an asset that its vault counts only by what the vault took in or paid out. Or two of the states the
object's legs showed have one commitment. -/
theorem bushel_step_preserves_solanasquared_conservation {cfg : Config} {s s' : L2State} {e : Exec P}
    (h : SolanaSquared.apply cfg be s (.exec e) = some s') {v : VkAccount} (at_ : SolanaSquared.get k s.accounts = some (.vk v))
    (hosted : Hosted be K open_ v.vk) {over : AssetId → Int} {n : Nat} {x : B.State} (stands : Exact K over v n x) :
    (∃ w, SolanaSquared.get k s'.accounts = some (.vk w) ∧ (∃ Q, Shown be K open_ k e.tx s.slot Q v w) ∧ w.vk = v.vk ∧ w.floor = v.floor ∧
      ∀ Q, Shown be K open_ k e.tx s.slot Q v w → (∃ n' x', Exact K over w n' x') ∨ SolanaSquaredInterop.Broken K.H ((n, x) :: Q)) ∧
    ∀ a, cfg.counted a = true → SolanaSquared.supply s' a - SolanaSquared.supply s a = net s'.vault a - net s.vault a := by
  refine ⟨?_, fun a k => SolanaSquared.apply_conserves h a k⟩
  obtain ⟨_, _, _, _, _, ew, el, _, _, rfl⟩ := SolanaSquared.clear_some (SolanaSquared.exec_clears h).2
  obtain ⟨w, gw, u⟩ := SolanaSquared.legAllCfg_vk _ el (SolanaSquared.writeAll_vk _ ew at_)
  obtain ⟨Q, c⟩ := shown_of_updated (K := K) (open_ := open_) u
  exact ⟨w, gw, ⟨Q, c⟩, (shown_key c).1, (shown_key c).2, fun _ c => (shown_exact c hosted stands).2.2⟩

end Step

/-! ## A new key -/

section Upgrade

variable {P : Type} {be : Backend P} {K : Host B} {k : Digest50}

/-- **A floor that states a class**: it allows a leg only when there is a session of the class that the leg is of. What a `.zolean` floor for a bushel says, and
what one stated in HOL says once the theorem has crossed (`PanZk.ZkHol.HolToLeanBridge.hol4Run_admits`). -/
def ClassFloor (K : Host B) (allows : Floors) (f : Digest50) : Prop := ∀ st, allows f st → ∃ x : Session B, K.Says st x

open Classical in
/-- The session a leg is of, when it is of one. -/
noncomputable def sessionOf (K : Host B) : Reading P B := fun _ st _ =>
  if h : ∃ x, K.Says st x then h.choose else ⟨.ordered, 0, B.init K.p, []⟩

/-- A key that refines the class's floor is the class's. -/
theorem hosted_of_floor {allows : Floors} {f vk : Digest50} (cls : ClassFloor K allows f) (h : FloorHolds be allows f vk) :
    Hosted be K (sessionOf K) vk := fun st prf ok => by
  have e := cls st (h st prf ok)
  simp only [sessionOf, dite_eq_left e]
  exact e.choose_spec

/-- So where accepted floor proofs are true, whatever key an account under that floor ever has is the class's. -/
theorem keys_of_classFloor {allows : Floors} {f : Digest50} (sound : FloorSound be allows) (cls : ClassFloor K allows f) :
    Keys be K (sessionOf K) (some f) (Hosted be K (sessionOf K)) :=
  Keys.of_floor fun vk prf ok => hosted_of_floor cls (sound f vk prf ok)

/-- **The code of a live object changes and the object does not.** An account at a state of the class, under a floor that states the class, takes a new key. It
has the floor it had, stands at the same state with the same balances, and the new key's legs are sessions of the class; every other account is as it was and the ledger
has as much of each asset. And after any batch from there, the account is still at a state of the class, or two states its legs showed have one commitment.

`sound` is the soundness of the checker of floor proofs, `cls` what the floor says. -/
theorem bushel_upgrade_preserves_floor_and_balance {allows : Floors} {f : Digest50} (sound : FloorSound be allows)
    (cls : ClassFloor K allows f) {cfg : Config} {s s' : L2State} {vk : Digest50} {skip : Nat} {auth p : P} {v : VkAccount}
    (h : SolanaSquared.apply cfg be s (.upgrade k vk skip auth p) = some s') (at_ : SolanaSquared.get k s.accounts = some (.vk v))
    (fl : v.floor = some f) {over : AssetId → Int} {n : Nat} {x : B.State} (stands : Exact K over v n x) :
    ∃ w, SolanaSquared.get k s'.accounts = some (.vk w) ∧ w.vk = vk ∧ w.floor = some f ∧ w.port = v.port ∧ Exact K over w n x ∧
      FloorHolds be allows f vk ∧ Hosted be K (sessionOf K) vk ∧
      (∀ j, j ≠ k → SolanaSquared.get j s'.accounts = SolanaSquared.get j s.accounts) ∧
      (∀ a, SolanaSquared.supply s' a = SolanaSquared.supply s a) ∧
      ∀ (cfg' : Config) (acts : List (Action P)) (s'' : L2State), SolanaSquared.applyAll cfg' be s' acts = some s'' →
        ∃ u, SolanaSquared.get k s''.accounts = some (.vk u) ∧ (∃ Q, SolanaSquaredInterop.Chain be cfg' K (sessionOf K) k Q w u) ∧
          ∀ Q, SolanaSquaredInterop.Chain be cfg' K (sessionOf K) k Q w u →
            (∃ n' x', Stands K (some f) (Hosted be K (sessionOf K)) over u n' x') ∨ SolanaSquaredInterop.Broken K.H ((n, x) :: Q) := by
  obtain ⟨gw, _, adm, others, same⟩ := SolanaSquaredInterop.upgrade_keeps h at_
  rw [fl] at adm
  have refines := sound f vk p adm
  have hosted := hosted_of_floor cls refines
  refine ⟨_, gw, rfl, fl, rfl, ⟨stands.commitment, stands.inv, stands.port⟩, refines, hosted, others, same, fun cfg' acts s'' run => ?_⟩
  exact SolanaSquaredInterop.home_kept (keys_of_classFloor sound cls) run gw
    ⟨hosted, fl, stands.commitment, stands.inv, fun a => Int.le_of_eq (stands.port a).symm⟩

end Upgrade

/-! ## A frozen vault -/

section Frozen

open PanZk.Zkvm.SolanaSquared.Book

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg} {K : Host B}
  {open_ : Reading (Seen M) B} {k : SolanaSquared.Key} {w : VkAccount} {s : L2State}

/-- The object of the account `w` in the frozen vault `v`, at the state `y`: the commitment its last leg left is of `y`, `y` meets the invariant, and the
lamports `y` holds are among those the vault still has for the account. -/
structure Inside (K : Host B) (v : Vault) (k : SolanaSquared.Key) (w : VkAccount) (m : Nat) (y : B.State) : Prop where
  commitment : wide (stand v.went (slot k) (nar w.commitment)) = K.H (m, y)
  inv : B.Inv K.p y
  backed : K.held y native + (out v.escaped (slot k) : Int) ≤ (lam (.vk w) : Int)

/-- When the vault freezes the object is where the last settlement left it. -/
theorem inside_of_exact {v : Vault} (good : GoodVk w) {over : AssetId → Int} {n : Nat} {x : B.State} (h : Exact K over w n x) (rich : 0 ≤ over native)
    (still : v.went = [] ∧ v.escaped = []) : Inside K v k w n x where
  commitment := by rw [still.1]; exact good.commitment.symm.trans h.commitment
  inv := h.inv
  backed := by
    have p := h.port native
    have l := lam_int (GoodAcc.vk w good)
    have e : net (SolanaSquared.Account.vk w).holds native = net w.port native := rfl
    rw [still.2, l, e, p]
    show _ + (0 : Int) ≤ _
    omega

/-- The leg out of the vault that a proof is of. -/
abbrev exitStatement (H : Comp) (vault : Dg) (k : SolanaSquared.Key) (to before com : Dg) (d0 nonce slot' : Word) : LegStatement :=
  legSt (exitTx H vault (nar k) to) (nar k) com d0 0#64 0#64 before nonce slot'

/-- Compute what the exit releases from the session in hand. A holder
constructing a proof already has this session. Soundness of the verifier
is needed when interpreting someone else's move in `frozen_kept`. -/
theorem exit_of_session {v : Vault} {m n : Nat} {y : B.State}
    (at_ : Inside K v k w m y) {to com : Dg} {d0 nonce slot' : Word} (moves : d0.toInt = -(n : Int))
    {x : Session B} (says : K.Says (exitStatement H vault k to (stand v.went (slot k) (nar w.commitment)) com d0 nonce slot') x) :
    (wide com = K.H (K.count x, K.last x) ∧ B.Inv K.p (K.last x) ∧ K.held (K.last x) native = K.held y native - n) ∨
      SolanaSquaredInterop.Broken K.H [(m, y), (x.n, x.s)] := by
  refine (same_or_broken (Q := [(m, y), (x.n, x.s)]) (by simp) (by simp) (at_.commitment.symm.trans says.before)).imp_left fun eq => ?_
  obtain ⟨-, es⟩ := Prod.mk.inj eq
  obtain ⟨inv, books⟩ := SolanaSquaredInterop.journal_books K x.calls x.n x.s (es ▸ at_.inv)
  refine ⟨says.after, inv, ?_⟩
  have d := says.deltas native
  have b := books native
  have e : DeltaVec.net (exitStatement H vault k to (stand v.went (slot k) (nar w.commitment)) com d0 nonce slot').deltas native = d0.toInt := by
    simp [exitStatement, legSt, deltasOf, DeltaVec.net]
  rw [e, moves, Host.entries] at d
  rw [Host.last, b, ← d, ← es]
  omega

/-- **A leg out of a frozen vault is a session of the class**: what it releases is what the object's state gives up, and where it goes on from is a state the class
allows. -/
theorem exit_is_a_session (good : GoodVk w) (hosted : Hosted (l1Backend H Q N vault) K open_ w.vk) {v : Vault} {m n : Nat} {y : B.State}
    (at_ : Inside K v k w m y) {to com : Dg} {d0 nonce slot' : Word} (moves : d0.toInt = -(n : Int))
    (shown : N.proves (nar w.vk) (exitLeg H vault (nar k) (nar w.vk) to (stand v.went (slot k) (nar w.commitment)) com d0 nonce slot') = true) :
    let x := open_ w.vk (exitStatement H vault k to (stand v.went (slot k) (nar w.commitment)) com d0 nonce slot') .proof
    (wide com = K.H (K.count x, K.last x) ∧ B.Inv K.p (K.last x) ∧ K.held (K.last x) native = K.held y native - n) ∨
      SolanaSquaredInterop.Broken K.H [(m, y), (x.n, x.s)] := by
  have ok := proved_leg (Q := Q) shown
  rw [← show w.vk = wide (nar w.vk) from good.vk] at ok
  have says := hosted _ _ ok
  intro x
  change K.Says _ x at says
  exact exit_of_session at_ moves says

/-- Whoever has the state can prove any session of the class that is a leg out of this vault. -/
def Proves (N : Native M) (H : Comp) (vault : Dg) (K : Host B) (k : SolanaSquared.Key) (w : VkAccount) : Prop :=
  ∀ (to before com : Dg) (d0 nonce slot' : Word) (x : Session B), K.Says (exitStatement H vault k to before com d0 nonce slot') x →
    N.proves (nar w.vk) (exitLeg H vault (nar k) (nar w.vk) to before com d0 nonce slot') = true

/-- **A frozen vault does not lock an object in.** The committee is gone, the vault is frozen, and the object is inside at the state `y`. Take any session of the class from `y` that
releases `n` lamports to `to`. The vault pays them on its proof, whatever it paid before to whomever, and the object is inside at the session's last state. So its
holder goes on by the class's rules, call by call, until those leave nothing more to take. Or two of the two states named have one commitment.

`who` is the prover's completeness for the class. `when` and `at_` are the clock: a leg is made for a slot no older than a proof may be. -/
theorem bushel_never_locked (nb : ¬ Broken H Q) {v : Vault} (h : Reached H Q N vault v) (f : v.frozen = true) (u : Under H Q v s)
    (here : (k, .vk w) ∈ s.accounts) (unshown : ∀ e ∈ v.shown, e.1 ≠ slot k) (who : Proves N H vault K k w)
    {m n : Nat} {y : B.State} (in_ : Inside K v k w m y) {now t : Nat} (when : v.settledAt ≤ t ∧ t ≤ now ∧ now ≤ t + proofAge)
    {to com : Dg} {d0 slot' : Word} (at_ : slot'.toNat = s.slot + (t - v.settledAt)) (moves : d0.toInt = -(n : Int)) {x : Session B}
    (says : K.Says (exitStatement H vault k to (stand v.went (slot k) (nar w.commitment)) com d0 (w64 w.nonce + w64 (legs v.went (slot k))) slot') x)
    (nonneg : ∀ z, B.Inv K.p z → 0 ≤ K.held z native) :
    (∃ v' m' y', Moves H Q N vault now v [(to, n)] v' ∧ v'.frozen = true ∧ Under H Q v' s ∧ Inside K v' k w m' y' ∧
        K.held y' native = K.held y native - n) ∨
      ∃ z, SolanaSquaredInterop.Broken K.H [(m, y), z] := by
  have shown := who _ _ _ _ _ _ x says
  rcases exit_of_session in_ moves says with ⟨com', inv, held⟩ | b
  · have fits : out v.escaped (slot k) + n ≤ lam (.vk w) := by
      have := in_.backed
      have := nonneg _ inv
      omega
    obtain ⟨v', mv, f', u', o, st, _⟩ := every_vk_account_can_escape_frozen_vault nb h f u here unshown when at_ moves shown fits
    refine .inl ⟨v', _, _, mv, f', u', ⟨by rw [st]; exact com', inv, ?_⟩, held⟩
    have := in_.backed
    rw [o]; omega
  · exact .inr ⟨_, b⟩

/-- **No move of a frozen vault puts an object anywhere else.** Whoever makes it: a claim, a reclaim, another account's escape or leg leaves the object where it
is, and a leg of its own key takes it to a state its class allows. `own` holds of a key that L1 knows by finished proofs alone (`unread_key_never_moves`). `apart`: the object's commitment is no
ledger's root, for out of an account whose state is a ledger the accounts of that ledger go home or leave (`Moves.home`, `Moves.below`). `plain`: no spend of a note is proved
under the object's key, for an account of notes pays its notes' owners (`Moves.note`). -/
theorem frozen_kept (nb : ¬ Broken H Q) {v v' : Vault} (f : v.frozen = true) (u : Under H Q v s) (here : (k, .vk w) ∈ s.accounts)
    (hosted : Hosted (l1Backend H Q N vault) K open_ w.vk) (own : ∀ paid p to n, ¬ Takes H Q N vault (enc k (.vk w)) paid p to n)
    (apart : ∀ i R, ¬ Opens H Q (stand v.went (slot k) (nar w.commitment)) i R)
    (plain : ∀ to c nf₀ nf₁ n, N.proves (nar w.vk) (noteOut H vault (nar k) to c nf₀ nf₁ n) = false)
    {now : Nat} {ps : List (Dg × Nat)} (mv : Moves H Q N vault now v ps v') {m : Nat} {y : B.State} (in_ : Inside K v k w m y) :
    v'.frozen = true ∧ ((∃ m' y', Inside K v' k w m' y') ∨ ∃ z, SolanaSquaredInterop.Broken K.H [(m, y), z]) := by
  have good : GoodVk w := by have g := u.good.ledger.accounts _ here; cases g; assumption
  -- a record that opens at the account's place is the account's
  have record : ∀ {R : List Dg}, Opens H Q v.root (slot k) R → R = enc k (.vk w) := fun op => by
    obtain ⟨e, me, pe, er⟩ := opens_account nb u op
    obtain rfl := one_at_place u.good.ledger.slots here me pe.symm
    exact er.symm
  cases mv with
  | deposit _ _ live => rw [f] at live; cases live
  | settle _ _ _ live => rw [f] at live; cases live
  | windOut live => rw [f] at live; cases live
  | claim => exact ⟨f, .inl ⟨m, y, in_.commitment, in_.inv, in_.backed⟩⟩
  | reclaim => exact ⟨f, .inl ⟨m, y, in_.commitment, in_.inv, in_.backed⟩⟩
  | escape i to R p n _ opens takes =>
    refine ⟨f, .inl ⟨m, y, in_.commitment, in_.inv, ?_⟩⟩
    have ne : i ≠ slot k := by
      rintro rfl
      rw [record opens] at takes
      exact own _ _ _ _ takes
    have b := in_.backed
    simp only [out, ite_eq_right ne]
    omega
  | leave k' x mt fl cm pt to com n t d0 began slot' _ opens _ _ _ _ _ moves shown fits =>
    refine ⟨f, ?_⟩
    by_cases at_ : slotOf k' = slot k
    · obtain ⟨m0, fl0, pt0, e0, _, _⟩ := keyed_vk k w
      rw [at_] at opens shown fits
      have r := (record opens).trans e0
      simp only [List.cons.injEq, and_true] at r
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := r
      rcases exit_is_a_session good hosted in_ moves shown with ⟨com', inv, held⟩ | b
      · refine .inl ⟨_, _, ⟨Eq.trans ?_ com', inv, ?_⟩⟩
        · simp only [stand, at_, ite_true]
        · have b := in_.backed
          simp only [out, at_, ite_true, held]
          omega
      · exact .inr ⟨_, b⟩
    · refine .inl ⟨m, y, ?_, in_.inv, ?_⟩
      · simp only [stand, ite_eq_right at_]; exact in_.commitment
      · have b := in_.backed
        simp only [out, ite_eq_right at_]
        omega
  | home k' n ds _ lies =>
    refine ⟨f, .inl ⟨m, y, in_.commitment, in_.inv, ?_⟩⟩
    rw [out_elsewhere]
    · exact in_.backed
    obtain ⟨m0, fl0, pt0, e0, kd, _⟩ := keyed_vk k w
    -- The account of a program is not the object's.
    have solana : ∀ {x m a b c : Dg}, m.a = 1#64 → Opens H Q v.root (slotOf k') [k', x, m, a, b, c] → slotOf k' ≠ slot k := fun sol opens same => by
      rw [same] at opens
      have r := (record opens).trans e0
      simp only [List.cons.injEq] at r
      rw [r.2.2.1] at sol
      rcases kd with t | t <;> rw [t] at sol <;> exact absurd sol (by decide)
    cases lies with
    | here _ _ x m a b c sol opens =>
      intro d hd
      cases List.mem_singleton.1 hd
      exact solana sol opens
    | further _ _ x m a b c i x' m' fl cm pt n' ds' sol opens inst keyed there =>
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact solana sol opens
      · cases List.mem_singleton.1 hd
        intro same
        dsimp only at same
        rw [same] at inst there
        have r := (record inst).trans e0
        simp only [List.cons.injEq, and_true] at r
        obtain ⟨_, _, _, _, rfl, _⟩ := r
        cases there with
        | here _ _ _ _ _ _ _ _ op => exact apart _ _ op
        | further _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ op => exact apart _ _ op
  | note k' x mt fl cm pt to nf₀ nf₁ n _ opens _ shown =>
    refine ⟨f, .inl ⟨m, y, in_.commitment, in_.inv, ?_⟩⟩
    have ne : slotOf k' ≠ slot k := by
      intro at_
      obtain ⟨m0, fl0, pt0, e0, _, _⟩ := keyed_vk k w
      rw [at_] at opens shown
      have r := (record opens).trans e0
      simp only [List.cons.injEq, and_true] at r
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := r
      rw [plain] at shown
      cases shown
    have b := in_.backed
    simp only [out, ite_eq_right ne]
    omega
  | below i x mt fl cm pt to nm st us q j R p paid n _ inst _ nested opens =>
    refine ⟨f, .inl ⟨m, y, in_.commitment, in_.inv, ?_⟩⟩
    have ne : slotOf i ≠ slot k := by
      intro at_
      obtain ⟨m0, fl0, pt0, e0, _, _⟩ := keyed_vk k w
      rw [at_] at inst nested
      have r := (record inst).trans e0
      simp only [List.cons.injEq, and_true] at r
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := r
      cases nested with
      | here => exact apart _ _ opens
      | into _ _ _ _ _ _ _ _ _ _ _ _ _ below_ => exact apart _ _ below_
    have b := in_.backed
    simp only [out, ite_eq_right ne]
    omega

end Frozen

end PanZk.Bushel.SolanaSquaredBridge

#assert_std_axioms
  PanZk.Bushel.SolanaSquaredBridge.bushel_step_preserves_solanasquared_conservation
  PanZk.Bushel.SolanaSquaredBridge.bushel_upgrade_preserves_floor_and_balance
  PanZk.Bushel.SolanaSquaredBridge.exit_of_session
  PanZk.Bushel.SolanaSquaredBridge.exit_is_a_session
  PanZk.Bushel.SolanaSquaredBridge.bushel_never_locked
  PanZk.Bushel.SolanaSquaredBridge.frozen_kept

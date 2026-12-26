-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.AnonymousGuardianRecovery

/-!
# What a guardian's release names, and a request that comes with its opening

A guardian is sent an `Invitation`: the wallet's home and one digest of the salt and
the gate. It derives the schedule's events from the two and releases by the home. The
first part says that an event released under an invitation and counted by a valid
witness is an event of the wallet that the invitation names.

The ledger takes a request for new devices in one turn with its opening
(`Turn.request`). A poster's request alone is no turn, and neither is an opening of a
request that stands. `turnStep` is `anonStep` on every other call, and the two calls of
a request in order, so a run of turns is a run of the model (`turnRuns_anonRuns`).
Over turns: a seat's count of requests moves only by an accepted proof
(`turn_takes_a_lane_by_proof`), a request that stands is kept by every turn but a veto
of it, new devices, or another request at its seat (`standing_request_kept`), and three
turns recover a wallet whose devices are lost (`recovery_in_three_turns`).
-/

namespace PanZk.Bushel.AnonymousGuardianRecovery

open Dsig.Compiler.SlabKeccak
open PanZk.Bushel.PqSmartWallet (Bytes Approval Formula Release GuardianRec laneOf laneOf_inj)
open PanZk.Bushel.WalletAuthority (Keys Limits St Ctx Call Cold Effect Inv Small Standing
  Spares step Runs RunsIn claimAt rotated rotMsg)
open WalletAuthority (Seat Claim of_guard clearSeats)

set_option autoImplicit false

/-! ## A release names its wallet -/

/-- What a guardian is sent: the wallet's home and one digest of the salt and gate. -/
structure Invitation where
  home : Words
  inner : Words

def Invitation.scope (v : Invitation) : Words := scheduleScope v.home v.inner

/-- Chain, epoch and round of request `lane`: the tag a guardian commits to and releases. -/
def Invitation.event (v : Invitation) (lane : Word) : Word × Word × Word :=
  (v.scope.getD 0 0#64, v.scope.getD 1 0#64, walletLane v.scope lane)

def Policy.invitation (p : Policy) : Invitation := ⟨p.home, p.inner⟩

theorem Policy.invitation_scope (p : Policy) : p.invitation.scope = p.scope := rfl

def scopeBytes (v : Invitation) : Bytes := scopeTag ++ (digestBytes v.home ++ digestBytes v.inner)

/-- Different inputs to the scope hash whose events for these two lanes coincide: chain,
epoch and round. -/
def ScopeCollision (a b : Invitation) (la lb : Word) : Prop :=
  scopeBytes a ≠ scopeBytes b ∧ a.event la = b.event lb

/-- An event released under an invitation, counted by a valid witness, is an event of
the wallet the invitation names: the witness's home and inner digest are the
invitation's, and the public charter digest is over that home. Otherwise the two scope
hashes have different inputs and one event. -/
theorem event_names_its_wallet (v : Invitation) (hh : v.home.length = 7)
    {s : Statement} {w : Witness} (hw : Valid s w) (lane : Word)
    (h : v.event lane = w.toPolicy.invitation.event s.lane) :
    (digestBytes v.home = digestBytes w.home ∧ digestBytes v.inner = digestBytes w.toPolicy.inner ∧
      s.charter = hash50 (charterTag ++ (digestBytes v.home ++
        digestBytes (hash50 (addressTag ++ (w.address.flatMap le8 ++ digestBytes s.policy)))))) ∨
    ScopeCollision v w.toPolicy.invitation lane s.lane := by
  by_cases hb : scopeBytes v = scopeBytes w.toPolicy.invitation
  · have e : digestBytes v.home ++ digestBytes v.inner =
        digestBytes w.home ++ digestBytes w.toPolicy.inner := List.append_inj_right hb rfl
    have len : (digestBytes v.home).length = (digestBytes w.home).length := by
      rw [digestBytes_length hh, digestBytes_length hw.home]
    have home := List.append_inj_left e len
    refine .inl ⟨home, List.append_inj_right e len, ?_⟩
    rw [home]
    exact hw.charter
  · exact .inr ⟨hb, h⟩

/-- A guardian's enrollments. It releases the event of a request by the home it was
asked about. -/
def bookRelease (b : List Invitation) (home : Bytes) (lane : Word) : Option (Word × Word × Word) :=
  (b.find? fun v => digestBytes v.home == home).map (·.event lane)

/-- Every release a book gives for a home, when a valid witness counts it, counts at the
wallet with that home, or two scope hashes have different inputs and one event. -/
theorem book_release_names_its_wallet (b : List Invitation)
    (hb : ∀ v ∈ b, v.home.length = 7) (home : Bytes) (lane : Word)
    {e : Word × Word × Word} (hr : bookRelease b home lane = some e)
    {s : Statement} {w : Witness} (hw : Valid s w) (he : e = w.toPolicy.invitation.event s.lane) :
    digestBytes w.home = home ∨ ∃ v ∈ b, ScopeCollision v w.toPolicy.invitation lane s.lane := by
  cases hf : b.find? (fun v => digestBytes v.home == home) with
  | none =>
    have hr' : (b.find? fun v => digestBytes v.home == home).map (·.event lane) = some e := hr
    rw [hf] at hr'
    have absent : (none : Option (Word × Word × Word)) = some e := hr'
    cases absent
  | some v =>
    have hr' : (b.find? fun v => digestBytes v.home == home).map (·.event lane) = some e := hr
    rw [hf] at hr'
    have hv : v.event lane = e := Option.some.inj hr'
    have mem : v ∈ b := List.mem_of_find?_eq_some hf
    have asked : digestBytes v.home = home := by
      have found := List.find?_some hf
      simpa using found
    rcases event_names_its_wallet v (hb v mem) hw lane (hv.trans he) with ⟨same, -, -⟩ | clash
    · exact .inl (same.symm.trans asked)
    · exact .inr ⟨v, mem, clash⟩

#assert_std_axioms Policy.invitation_scope event_names_its_wallet book_release_names_its_wallet

/-! ## The turns of the wallet as the ledger takes them -/

/-- A turn. A request for new devices comes with its opening. -/
inductive Turn (Pf : Type) where
  | call (ac : AnonCall Pf)
  | request (i : Nat) (ks : Keys) (sig : Bytes) (π : Pf)

/-- A poster's request alone is refused, and so is an opening by itself. A request is
the poster's post and the opening of what it posted. -/
def turnStep {C : Ctx} {Pf : Type} (PS : ProofSystem C Pf) (P : AnonCharter) (s : AnonSt) :
    Turn Pf → Option AnonSt
  | .call (.post _ _ _) => none
  | .call (.openAnonClaim _ _) => none
  | .call ac => anonStep PS P s ac
  | .request i ks sig π =>
    (anonStep PS P s (.post i ks sig)).bind fun m => anonStep PS P m (.openAnonClaim i π)

inductive TurnRuns {C : Ctx} {Pf : Type} (PS : ProofSystem C Pf) (P : AnonCharter)
    (A : Turn Pf → Prop) : AnonSt → AnonSt → Prop where
  | refl (s : AnonSt) : TurnRuns PS P A s s
  | turn {s t u : AnonSt} (tn : Turn Pf) :
      A tn → turnStep PS P s tn = some t → TurnRuns PS P A t u → TurnRuns PS P A s u

/-- How many requests seat `i` has made: the lanes it has taken. -/
def lanesTaken (s : AnonSt) (i : Nat) : Nat := ((s.inner.seats[i]?).map (·.count)).getD 0

/-- What leaves the request of seat `i` standing: no veto of it, no new devices, and no
other request at that seat. -/
def TurnSpares {Pf : Type} (i : Nat) (tn : Turn Pf) : Prop :=
  (∀ j sig, tn ≠ .call (.vetoClaim i j sig)) ∧ (∀ ks ap wap, tn ≠ .call (.rotate ks ap wap)) ∧
  (∀ k wap, tn ≠ .call (.finish k wap)) ∧ (∀ ks sig π, tn ≠ .request i ks sig π)

theorem map_count_clear : ∀ l : List Seat, (clearSeats l).map (·.count) = l.map (·.count)
  | [] => rfl
  | x :: xs => congrArg (x.count :: ·) (map_count_clear xs)

theorem map_count_set (l : List Seat) (i n : Nat) (c c' : Option Claim) (h : l[i]? = some ⟨n, c⟩) :
    (l.set i ⟨n, c'⟩).map (·.count) = l.map (·.count) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map]
  by_cases hij : i = j
  · subst hij
    have hi := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.getElem?_set_self hi, h, Option.map_some]
  · rw [List.getElem?_set_ne hij]

/-- No call of the wallet but a poster's request changes how many requests a seat has
made. -/
theorem step_counts {C : Ctx} {P : WalletAuthority.Charter} {s t : St} {c : Call}
    (e : step C P s c = some t) (hc : ∀ i ks sig, c ≠ .post i ks sig) :
    t.seats.map (·.count) = s.seats.map (·.count) := by
  cases c with
  | spend hot effs ap =>
    obtain ⟨-, -, w, -, hw, rfl⟩ := WalletAuthority.spend_parts e
    show w.seats.map (·.count) = s.seats.map (·.count)
    rw [hw.2.2.2.2.2.1]
  | pull a sp x =>
    rw [(WalletAuthority.untouched_pull e).2.2.2.2.2.1]
  | cold act ap wap =>
    simp only [step] at e
    split at e
    · cases act with
      | pay _ _ _ | limits _ => obtain ⟨-, rfl⟩ := of_guard e; rfl
      | exit | unfreeze => cases e; rfl
    · cases e
  | rotate _ _ _ => obtain ⟨-, rfl⟩ := of_guard e; exact map_count_clear s.seats
  | finish _ _ =>
    simp only [step] at e
    split at e
    · obtain ⟨-, rfl⟩ := of_guard e; exact map_count_clear s.seats
    · cases e
  | freeze _ _ | tick _ _ | queueExit _ => obtain ⟨-, rfl⟩ := of_guard e; rfl
  | deposit _ _ => cases e; rfl
  | vetoExit _ _ | runExit =>
    simp only [step] at e
    split at e
    · obtain ⟨-, rfl⟩ := of_guard e; rfl
    · cases e
  | post i ks sig => exact absurd rfl (hc i ks sig)
  | openClaim i rels =>
    simp only [step] at e
    split at e
    · rename_i k c hx
      obtain ⟨-, rfl⟩ := of_guard e
      exact map_count_set s.seats i k _ _ hx
    · cases e
  | vetoClaim i j sig =>
    simp only [step] at e
    split at e
    · rename_i _ _ _ _ _ hx
      obtain ⟨-, rfl⟩ := of_guard e
      exact map_count_set s.seats i _ _ _ hx
    · cases e

section Turns
variable {C : Ctx} {Pf : Type} {PS : ProofSystem C Pf} {P : AnonCharter}

theorem lanesTaken_eq_of_counts {s t : AnonSt}
    (h : t.inner.seats.map (·.count) = s.inner.seats.map (·.count)) (j : Nat) :
    lanesTaken t j = lanesTaken s j := by
  have at_j := congrArg (fun l : List Nat => l[j]?) h
  simp only [List.getElem?_map] at at_j
  exact congrArg (fun o : Option Nat => o.getD 0) at_j

/-- The lanes a seat has taken are the count it holds. -/
theorem lanesTaken_of_seat {s : AnonSt} {i : Nat} {x : Seat} (h : s.inner.seats[i]? = some x) :
    lanesTaken s i = x.count :=
  congrArg (fun o : Option Seat => (Option.map Seat.count o).getD 0) h

/-- An accepted call of the model that is not a poster's request leaves every seat's
count. -/
theorem anonStep_counts {ac : AnonCall Pf} {s t : AnonSt} (h : anonStep PS P s ac = some t)
    (hp : ∀ i ks sig, ac ≠ .post i ks sig) :
    t.inner.seats.map (·.count) = s.inner.seats.map (·.count) := by
  cases ac with
  | openAnonClaim i π =>
    obtain ⟨n, c, he, -, -, -, ht⟩ := accepted_open h
    rw [ht]
    exact map_count_set s.inner.seats i n _ _ he
  | post i ks sig => exact absurd rfl (hp i ks sig)
  | spend hot effs ap | cold act ap wap | rotate ks ap wap | freeze j sig | queueExit ap
  | vetoExit j sig | runExit | vetoClaim i j sig | finish i wap
  | tick tm rels | pull a sp x | deposit a x =>
    simp only [anonStep] at h
    cases hBase : step C P.publicView s.inner _ with
    | none => rw [hBase] at h; cases h
    | some nextInner =>
      rw [hBase] at h
      cases h
      exact step_counts hBase (by intro _ _ _ e; cases e)

/-- What a poster's request does in the model: the seat's next lane, and one more
request counted there. -/
theorem post_parts {i : Nat} {ks : Keys} {sig : Bytes} {s m : AnonSt}
    (h : anonStep PS P s (.post i ks sig) = some m) :
    ∃ x, s.inner.seats[i]? = some x ∧
      m.inner = { s.inner with
        seats := s.inner.seats.set i ⟨x.count + 1, some ⟨laneOf s.inner.seats.length i x.count, ks, s.inner.clock, none⟩⟩ } := by
  simp only [anonStep] at h
  cases hBase : step C P.publicView s.inner (.post i ks sig) with
  | none => rw [hBase] at h; cases h
  | some nextInner =>
    rw [hBase] at h
    cases h
    simp only [step] at hBase
    split at hBase
    · rename_i x hx
      obtain ⟨-, rfl⟩ := of_guard hBase
      exact ⟨x, hx, rfl⟩
    · cases hBase

/-- A turn that is a call is that call of the model, and it is neither a request alone
nor an opening alone. -/
theorem turnStep_call {ac : AnonCall Pf} {s t : AnonSt} (h : turnStep PS P s (.call ac) = some t) :
    anonStep PS P s ac = some t ∧ (∀ i ks sig, ac ≠ .post i ks sig) ∧
      ∀ i π, ac ≠ .openAnonClaim i π := by
  cases ac with
  | post i ks sig =>
    have refused : (none : Option AnonSt) = some t := h
    cases refused
  | openAnonClaim i π =>
    have refused : (none : Option AnonSt) = some t := h
    cases refused
  | spend hot effs ap | cold act ap wap | rotate ks ap wap | freeze j sig | queueExit ap
  | vetoExit j sig | runExit | vetoClaim i j sig | finish i wap
  | tick tm rels | pull a sp x | deposit a x =>
    exact ⟨h, (by intro _ _ _ e; cases e), (by intro _ _ e; cases e)⟩

/-- A request is the poster's post and then the opening of what it posted. -/
theorem turnStep_request {i : Nat} {ks : Keys} {sig : Bytes} {π : Pf} {s t : AnonSt}
    (h : turnStep PS P s (.request i ks sig π) = some t) :
    ∃ m, anonStep PS P s (.post i ks sig) = some m ∧
      anonStep PS P m (.openAnonClaim i π) = some t := by
  have h' : (anonStep PS P s (.post i ks sig)).bind
      (fun m => anonStep PS P m (.openAnonClaim i π)) = some t := h
  cases hm : anonStep PS P s (.post i ks sig) with
  | none =>
    rw [hm] at h'
    have refused : (none : Option AnonSt) = some t := h'
    cases refused
  | some m =>
    rw [hm] at h'
    exact ⟨m, rfl, h'⟩

/-- A run of turns is a run of the model's calls, so what the model proves of every run
holds of the ledger's. -/
theorem turnRuns_anonRuns {A : Turn Pf → Prop} {s t : AnonSt} (r : TurnRuns PS P A s t) :
    AnonRuns PS P (fun _ => True) s t := by
  induction r with
  | refl s => exact .refl s
  | @turn s t u tn _ hStep _ ih =>
    cases tn with
    | call ac => exact .call ac trivial (turnStep_call hStep).1 ih
    | request i ks sig π =>
      obtain ⟨m, hp, ho⟩ := turnStep_request hStep
      exact .call _ trivial hp (.call _ trivial ho ih)

/-- **A lane is taken by an accepted proof and by nothing else.** A turn leaves every
seat's count of requests, or it is a request whose proof verifies for the seat's next
lane, and that seat alone has made one more. -/
theorem turn_takes_a_lane_by_proof {tn : Turn Pf} {s t : AnonSt}
    (h : turnStep PS P s tn = some t) :
    (∀ j, lanesTaken t j = lanesTaken s j) ∨
    ∃ i ks sig π, tn = .request i ks sig π ∧
      PS.verify (P.statement (laneOf s.inner.seats.length i (lanesTaken s i))) π = true ∧
      lanesTaken t i = lanesTaken s i + 1 ∧ ∀ j, j ≠ i → lanesTaken t j = lanesTaken s j := by
  cases tn with
  | call ac =>
    obtain ⟨hs, hp, -⟩ := turnStep_call h
    exact .inl (lanesTaken_eq_of_counts (anonStep_counts hs hp))
  | request i ks sig π =>
    obtain ⟨m, hpost, hopen⟩ := turnStep_request h
    obtain ⟨x, hx, hm⟩ := post_parts hpost
    have hi : i < s.inner.seats.length := (List.getElem?_eq_some_iff.mp hx).1
    have hmi : m.inner.seats[i]? =
        some ⟨x.count + 1, some ⟨laneOf s.inner.seats.length i x.count, ks, s.inner.clock, none⟩⟩ := by
      rw [hm]
      exact List.getElem?_set_self hi
    have htm : ∀ j, lanesTaken t j = lanesTaken m j :=
      lanesTaken_eq_of_counts (anonStep_counts hopen (by intro _ _ _ e; cases e))
    have hsi : lanesTaken s i = x.count := lanesTaken_of_seat hx
    have hmc : lanesTaken m i = x.count + 1 := lanesTaken_of_seat hmi
    obtain ⟨n, c, he, -, -, hv, -⟩ := accepted_open hopen
    rw [hmi] at he
    cases he
    refine .inr ⟨i, ks, sig, π, rfl, ?_, ?_, ?_⟩
    · rw [hsi]
      exact hv
    · rw [htm, hmc, hsi]
    · intro j hj
      rw [htm]
      have same : m.inner.seats[j]? = s.inner.seats[j]? := by
        rw [hm]
        exact List.getElem?_set_ne (Ne.symm hj)
      exact congrArg (fun o : Option Seat => (Option.map Seat.count o).getD 0) same

/-- Over a run without a request at seat `i`, that seat has taken no lane: whatever a
poster's key signs, and whatever anybody else sends. -/
theorem lanes_kept_without_requests {A : Turn Pf → Prop} {i : Nat}
    (hA : ∀ tn, A tn → ∀ ks sig π, tn ≠ .request i ks sig π) {s t : AnonSt}
    (r : TurnRuns PS P A s t) : lanesTaken t i = lanesTaken s i := by
  induction r with
  | refl s => rfl
  | @turn s t u tn ha hStep _ ih =>
    rw [ih]
    rcases turn_takes_a_lane_by_proof hStep with same | ⟨j, ks, sig, π, rfl, -, -, others⟩
    · exact same i
    · have hne : i ≠ j := fun e => hA _ ha ks sig π (by rw [e])
      exact others i hne

/-- The calls of a run that spares seat `i` spare it in the model: a request at another
seat is a post there and its opening. -/
theorem turnRuns_spares {i : Nat} {s t : AnonSt} (r : TurnRuns PS P (TurnSpares i) s t) :
    AnonRuns PS P (AnonSpares i) s t := by
  induction r with
  | refl s => exact .refl s
  | @turn s t u tn ha hStep _ ih =>
    obtain ⟨hv, hrot, hfin, hreq⟩ := ha
    cases tn with
    | call ac =>
      obtain ⟨hs, hp, -⟩ := turnStep_call hStep
      have spared : AnonSpares i ac := by
        unfold AnonSpares
        exact ⟨fun j sig e => hv j sig (congrArg Turn.call e), fun ks sig e => hp i ks sig e,
          fun ks ap wap e => hrot ks ap wap (congrArg Turn.call e),
          fun k wap e => hfin k wap (congrArg Turn.call e)⟩
      exact .call ac spared hs ih
    | request j ks sig π =>
      obtain ⟨m, hp, ho⟩ := turnStep_request hStep
      have hji : j ≠ i := fun e => hreq ks sig π (by rw [e])
      have posted : AnonSpares i (.post j ks sig : AnonCall Pf) := by
        unfold AnonSpares
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro _ _ e; cases e
        · intro _ _ e
          cases e
          exact hji rfl
        · intro _ _ _ e; cases e
        · intro _ _ e; cases e
      have opened : AnonSpares i (.openAnonClaim j π : AnonCall Pf) := by
        unfold AnonSpares
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro _ _ e; cases e
        · intro _ _ e; cases e
        · intro _ _ _ e; cases e
        · intro _ _ e; cases e
      exact .call _ posted hp (.call _ opened ho ih)

/-- **A request that stands is replaced only by another accepted proof.** Over every
run of turns without a veto of it, new devices, or a request at its seat, the open
request of seat `i` is the same request, under the same devices. A poster's request
alone is no turn, so the poster's key by itself does not end it. -/
theorem standing_request_kept {s t : AnonSt} (hInv : Inv P.publicView s.inner)
    {i : Nat} {c : Claim} {rdy : Nat}
    (hc : claimAt s.inner.seats i = some c) (hr : c.ready = some rdy)
    (r : TurnRuns PS P (TurnSpares i) s t) :
    claimAt t.inner.seats i = some c ∧ t.inner.keyEpoch = s.inner.keyEpoch := by
  obtain ⟨-, -, -, -, -, -, matures, -⟩ :=
    anon_recovery_preserves_veto_bound_and_vault_safety PS P hInv (AnonRuns.refl s)
  obtain ⟨kept, epoch, -⟩ := matures i c rdy hc hr (turnRuns_spares r)
  exact ⟨kept, epoch⟩

/-- **Recovery in three turns.** With a poster that signs, a proof for the seat's next
lane, the clocks and the witnesses, a wallet whose devices are lost has the new devices
after a request, a tick to the end of the timelock, and the finish. Balances are as they
were and no freeze stands. -/
theorem recovery_in_three_turns {t : AnonSt} (hInv : Inv P.publicView t.inner)
    {badWit badClock : List Nat} (hSmall : Small C P.publicView t.inner)
    (hStand : Standing C P.publicView badWit badClock (t.inner.clock + P.timelock))
    {i : Nat} (hAnonG : AnonGuardians PS P t i) {ks : Keys} (hKsOk : ks.ok = true) :
    ∃ (sig : Bytes) (π : Pf) (trels : List (Nat × Release)) (wap : Approval) (a b u : AnonSt),
      turnStep PS P t (.request i ks sig π) = some a ∧
      turnStep PS P a (.call (.tick (t.inner.clock + P.timelock) trels)) = some b ∧
      turnStep PS P b (.call (.finish i wap)) = some u ∧
      u.inner.clock = t.inner.clock + P.timelock ∧ u.inner.keys = ks ∧
      u.inner.frozenUntil ≤ u.inner.clock ∧ u.inner.bal = t.inner.bal := by
  obtain ⟨pk, hpk, sg⟩ := hAnonG.poster
  have hi : i < t.inner.seats.length := hInv.seated ▸ (List.getElem?_eq_some_iff.1 hpk).1
  have hx := List.getElem?_eq_getElem hi
  obtain ⟨hLane, π, hPfOk⟩ := hAnonG.anonProof _ hx
  let lane := laneOf t.inner.seats.length i t.inner.seats[i].count
  have hp : (WalletAuthority.postMsg C P.publicView lane ks).Fits :=
    ⟨by show 5 < 256 ^ 1; decide, hSmall.wallet, hSmall.lanes i _ hx,
     by show 0 < 256 ^ 8; decide, by show 0 < 256 ^ 8; decide,
     by show 0 < 256 ^ 32; decide, hSmall.keys _⟩
  obtain ⟨sig, hsig⟩ := sg _ hp
  have ho : WalletAuthority.oneOk C P.posters (WalletAuthority.postMsg C P.publicView lane ks) i sig :=
    ⟨hp, by simp only [PqSmartWallet.signedBy, hpk, hsig]⟩
  obtain ⟨trels, ht⟩ := WalletAuthority.clocks_of badClock hStand.clocks hStand.releases
  obtain ⟨wap, hv⟩ :=
    WalletAuthority.witnessed_of (WalletAuthority.rotMsg_fits hSmall ks) badWit hStand.wits hStand.signs
  let c : WalletAuthority.Claim := ⟨lane, ks, t.inner.clock, none⟩
  let s1Inner : St := { t.inner with seats := t.inner.seats.set i ⟨t.inner.seats[i].count + 1, some c⟩ }
  let s1 : AnonSt := ⟨s1Inner⟩
  let s2Inner : St := { s1Inner with seats := s1Inner.seats.set i ⟨t.inner.seats[i].count + 1, some { c with ready := some (t.inner.clock + P.timelock) }⟩ }
  let s2 : AnonSt := ⟨s2Inner⟩
  let s3Inner : St := { s2Inner with clock := t.inner.clock + P.timelock }
  let s3 : AnonSt := ⟨s3Inner⟩
  let s4 : AnonSt := ⟨rotated s3Inner ks⟩
  have e1 : anonStep PS P t (.post i ks sig) = some s1 := by
    simp only [anonStep, step, hx, hKsOk]
    have ho' : WalletAuthority.oneOk C P.publicView.posters
        (WalletAuthority.postMsg C P.publicView lane ks) i sig := ho
    simp [ho', s1, s1Inner, c, lane]
  have g1 : s1.inner.seats[i]? = some ⟨t.inner.seats[i].count + 1, some c⟩ :=
    List.getElem?_set_self hi
  have e2 : anonStep PS P s1 (.openAnonClaim i π) = some s2 := by
    simp only [anonStep, g1, show c.ready = none from rfl, show c.lane = lane from rfl]
    exact (ite_eq_left ⟨trivial, hLane, hPfOk⟩).trans rfl
  have e3 : anonStep PS P s2 (.tick (t.inner.clock + P.timelock) trels) = some s3 := by
    have hLe : s2.inner.clock ≤ t.inner.clock + P.timelock := Nat.le_add_right _ _
    have ht' : WalletAuthority.clocksSay C P.publicView (t.inner.clock + P.timelock) trels := ht
    simp only [anonStep, step, hLe, ht', and_self, ↓reduceIte]
    rfl
  have g3 : claimAt s3.inner.seats i = some { c with ready := some (t.inner.clock + P.timelock) } := by
    show (s1Inner.seats.set i _)[i]?.bind (·.claim) = _
    rw [List.getElem?_set_self (by show i < (t.inner.seats.set i _).length; rw [List.length_set]; exact hi)]
    rfl
  have e4 : anonStep PS P s3 (.finish i wap) = some s4 := by
    have hv' : WalletAuthority.witnessed C P.publicView (rotMsg C P.publicView s3.inner ks) wap := hv
    simp only [anonStep, step, g3, c, hKsOk, hv', show s3.inner.clock = t.inner.clock + P.timelock from rfl,
      Nat.le_refl, and_self, ↓reduceIte]
    rfl
  have r1 : turnStep PS P t (.request i ks sig π) = some s2 := by
    show (anonStep PS P t (.post i ks sig)).bind
      (fun m => anonStep PS P m (.openAnonClaim i π)) = some s2
    rw [e1]
    exact e2
  exact ⟨sig, π, trels, wap, s2, s3, s4, r1, e3, e4, rfl, rfl, Nat.zero_le _, rfl⟩

end Turns

#assert_std_axioms map_count_clear map_count_set step_counts lanesTaken_eq_of_counts lanesTaken_of_seat
  anonStep_counts post_parts turnStep_call turnStep_request turnRuns_anonRuns turn_takes_a_lane_by_proof
  lanes_kept_without_requests turnRuns_spares standing_request_kept recovery_in_three_turns

end PanZk.Bushel.AnonymousGuardianRecovery

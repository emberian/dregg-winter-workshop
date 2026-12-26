-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.PqSmartWallet

/-!
# Custody by tiers of devices, with a floor on what leaves and a way out of every state

The machine of the crate `wallet-authority`. A wallet holds balances of `Charter.assets` assets under
`Limits` (a cap per asset over a sliding window, a lower one for the hot tier, pinned destinations) and is
operated by devices under three monotone gates (`Keys.hot`, `std`, `cold`). Signatures, formulas and lanes
are those of `PqSmartWallet`.

* A **spend** is a list of decoded effects. What left in the window plus every allowance still live stays
  within the cap; an effect the decoder could not read is refused at every tier.
* A **cold** call needs the cold gate and `tWit` witnesses. It alone pays past the cap, sets limits, exits to
  the haven named in the charter, or replaces the devices.
* A **freeze** is any one device's. It stops spends for `freezeFor`, cannot be extended while it lasts, and
  touches nothing a cold call or a recovery reads.
* A **recovery** is posted by a poster, which gives it a lane; opened by guardians' releases for that lane;
  and finished `timelock` later with `tWit` witnesses. A device may veto an open one, `vetoes` times in a key
  epoch. The bound is what makes recovery possible with a device in a thief's hands: with an unbounded veto
  one stolen device would hold the wallet for ever.
* The cold gate without witnesses may **queue an exit** to the haven, which runs after `timelock`.
* The clock moves by `tClock` clock authorities' releases.

`wallet_vault_safe`, `wallet_vault_live` and `recovery_veto_and_uniqueness` are the results.
`open_claim_matures`, `vetoes_bounded` and `cold_approval_survives` say what an adversary who interleaves
calls can do to the paths of `wallet_vault_live`.

The last part is the machine of `wallet-authority::prestaged`: a ticket the devices approve ahead of its block,
whose effects a trader names one slot before they run. `prestaged_watcher_compromise_safe` says what the theft
of the always-online watcher's keys can do, `asymmetric_adjacency_kills_case4` and
`case3_requires_same_slot_equivocation` what a reorganisation of the chain can do to a ticket whose key is out,
`refusal_certificate_binds_release` what refusals of a block buy, and `prestaged_no_endogenous_option` that
nothing chosen after the key decides what the ticket does.

The Rust machine refuses more than this one: a sum cap per transaction at the hot tier, a drawdown floor
under a high-water mark, and a revoked allowance that stays charged for a window. The first two are not here.
-/

namespace PanZk.Bushel.WalletAuthority

open PanZk.Bushel.PqSmartWallet (Bytes AuthMsg encodeAuth encodeAuth_inj Approval Formula Release GuardianRec
  signedBy quorum quorum_sound distinct distinct_nodup laneOf laneOf_inj)

set_option autoImplicit false

/-! ## State -/

/-- Fixed at genesis. `assets` counts the assets with limits; they are named `0 .. assets - 1`. -/
structure Charter where
  walletId : Nat
  assets : Nat
  window : Nat
  freezeFor : Nat
  timelock : Nat
  /-- Vetoes a device has in one key epoch. -/
  vetoes : Nat
  witnesses : List Bytes
  tWit : Nat
  clocks : List GuardianRec
  tClock : Nat
  guardians : List GuardianRec
  recovery : Formula
  posters : List Bytes

/-- The devices and the gate of each tier over their positions. -/
structure Keys where
  devices : List Bytes
  hot : Formula
  std : Formula
  cold : Formula

/-- No gate opens to nobody, and every gate opens to all the devices. -/
def Keys.ok (k : Keys) : Bool :=
  [k.hot, k.std, k.cold].all fun g =>
    !Formula.eval (fun _ => false) 0 g && Formula.eval (fun i => decide (i < k.devices.length)) 0 g

structure Limits where
  cap : Nat → Nat
  hotCap : Nat → Nat
  /-- Where the hot tier may pay, and whom it may allow. -/
  pinned : Nat → Bool

def Limits.ok (P : Charter) (l : Limits) : Prop := ∀ a, a < P.assets → l.hotCap a ≤ l.cap a

instance (P : Charter) (l : Limits) : Decidable (l.ok P) := by unfold Limits.ok; exact inferInstance

structure Out where
  time : Nat
  asset : Nat
  amount : Nat

/-- An allowance a spender may still pull. -/
structure Grant where
  asset : Nat
  spender : Nat
  left : Nat

/-- A recovery request. `ready` is set when the guardians open it. -/
structure Claim where
  lane : Nat
  keys : Keys
  postedAt : Nat
  ready : Option Nat

/-- A poster's place: how many requests it made, and the one that stands. -/
structure Seat where
  count : Nat
  claim : Option Claim

structure St where
  keys : Keys
  limits : Limits
  keyEpoch : Nat
  freezeEpoch : Nat
  nonce : Nat
  coldNonce : Nat
  frozenUntil : Nat
  clock : Nat
  bal : Nat → Nat
  grants : List Grant
  /-- What spends and pulls took out, newest first. -/
  out : List Out
  seats : List Seat
  /-- One entry a veto of this key epoch, by device. -/
  vetoed : List Nat
  exitAt : Option Nat
  /-- Ghosts: what cold calls paid, what went to the haven, what came in, and the largest cap ever set. -/
  paid : Nat → Nat
  haven : Nat → Nat
  deposited : Nat → Nat
  peak : Nat → Nat

/-! ## What left, and what still may -/

/-- Outflow of `a` less than `W` before `now`. -/
def recent (W now a : Nat) : List Out → Nat
  | [] => 0
  | e :: l => (if e.asset = a ∧ now < e.time + W then e.amount else 0) + recent W now a l

/-- Outflow of `a` in the window `[t, t + W)`. -/
def within (W t a : Nat) : List Out → Nat
  | [] => 0
  | e :: l => (if e.asset = a ∧ t ≤ e.time ∧ e.time < t + W then e.amount else 0) + within W t a l

def total (a : Nat) : List Out → Nat
  | [] => 0
  | e :: l => (if e.asset = a then e.amount else 0) + total a l

def live (a : Nat) : List Grant → Nat
  | [] => 0
  | g :: l => (if g.asset = a then g.left else 0) + live a l

def exposure (P : Charter) (s : St) (a : Nat) : Nat := recent P.window s.clock a s.out + live a s.grants

/-- The gate of a spend's tier. -/
def Keys.spendGate (k : Keys) (hot : Bool) : Formula := if hot then k.hot else k.std

def upd (f : Nat → Nat) (a v : Nat) : Nat → Nat := fun b => if b = a then v else f b

def dropGrant (a sp : Nat) (l : List Grant) : List Grant := l.filter fun g => !(g.asset == a && g.spender == sp)

/-- `x` out of the allowance of `sp` over `a`. -/
def takeFrom (a sp x : Nat) : List Grant → Option (List Grant)
  | [] => none
  | g :: l =>
    if g.asset = a ∧ g.spender = sp ∧ x ≤ g.left then some ({ g with left := g.left - x } :: l)
    else (takeFrom a sp x l).map (g :: ·)

theorem recent_mono {W now now' a : Nat} (h : now ≤ now') : ∀ l, recent W now' a l ≤ recent W now a l
  | [] => Nat.le_refl _
  | e :: l => by
    have := recent_mono (W := W) (a := a) h l
    simp only [recent]
    split <;> split <;> omega

/-- A window that holds the present sees only recent outflow. -/
theorem within_le_recent {W t now a : Nat} (h : now < t + W) :
    ∀ l : List Out, within W t a l ≤ recent W now a l
  | [] => Nat.le_refl _
  | e :: l => by
    have := within_le_recent (a := a) h l
    simp only [within, recent]
    split <;> split <;> omega

theorem live_drop (a sp b : Nat) : ∀ l, live b (dropGrant a sp l) ≤ live b l
  | [] => Nat.le_refl _
  | g :: l => by
    have := live_drop a sp b l
    simp only [dropGrant, List.filter_cons] at this ⊢
    split <;> simp only [live] <;> omega

theorem live_take {a sp x : Nat} : ∀ (l l' : List Grant), takeFrom a sp x l = some l' →
    ∀ b, live b l' + (if b = a then x else 0) = live b l
  | [], _, h, _ => by cases h
  | g :: l, l', h, b => by
    simp only [takeFrom] at h
    split at h
    · rename_i hg
      cases h
      obtain ⟨rfl, -, hx⟩ := hg
      simp only [live]
      by_cases e : b = g.asset
      · subst e; simp only [↓reduceIte]; omega
      · simp only [e, Ne.symm e, ↓reduceIte]; omega
    · cases ht : takeFrom a sp x l with
      | none => rw [ht] at h; cases h
      | some m =>
        rw [ht] at h
        cases h
        have := live_take l m ht b
        simp only [live]
        omega

/-! ## Decoded effects -/

inductive Effect where
  | transfer (asset to amount : Nat)
  | approve (asset spender amount : Nat)
  | revoke (asset spender : Nat)
  /-- A swap that takes its input through an allowance given before. -/
  | draw (asset spender amount : Nat)
  /-- What the decoder does not know, or refuses to bound. -/
  | unparsed (data : Bytes)

def capOf (hot : Bool) (l : Limits) (a : Nat) : Nat := if hot then l.hotCap a else l.cap a

def pay (s : St) (a x : Nat) : St :=
  { s with bal := upd s.bal a (s.bal a - x), out := ⟨s.clock, a, x⟩ :: s.out }

def pullFrom (s : St) (a sp x : Nat) : Option St :=
  if x ≤ s.bal a then (takeFrom a sp x s.grants).map fun gs => { pay s a x with grants := gs } else none

def applyEffect (P : Charter) (hot : Bool) (s : St) : Effect → Option St
  | .transfer a to x =>
    if a < P.assets ∧ x ≤ s.bal a ∧ (hot = true → s.limits.pinned to = true) ∧
        exposure P s a + x ≤ capOf hot s.limits a then some (pay s a x) else none
  | .approve a sp x =>
    if a < P.assets ∧ (hot = true → s.limits.pinned sp = true) ∧
        recent P.window s.clock a s.out + live a (⟨a, sp, x⟩ :: dropGrant a sp s.grants) ≤
          capOf hot s.limits a then
      some { s with grants := ⟨a, sp, x⟩ :: dropGrant a sp s.grants }
    else none
  | .revoke a sp => some { s with grants := dropGrant a sp s.grants }
  | .draw a sp x => if a < P.assets ∧ (hot = true → s.limits.pinned sp = true) then pullFrom s a sp x else none
  | .unparsed _ => none

def applyEffects (P : Charter) (hot : Bool) : St → List Effect → Option St
  | s, [] => some s
  | s, e :: l =>
    match applyEffect P hot s e with
    | some t => applyEffects P hot t l
    | none => none

/-! ## The machine -/

inductive Cold where
  | pay (asset to amount : Nat)
  /-- Everything, to the haven of the charter. -/
  | exit
  | limits (l : Limits)
  | unfreeze

/-- Signature check, digests, and the check of a guardian's release of a lane and of a clock authority's
release of a time (`pqtr_sched::Release::verify` at the tag of each). -/
structure Ctx where
  sv : Bytes → Bytes → Bytes → Bool
  limitsDigest : Limits → Nat
  effectsDigest : Bool → List Effect → Nat
  keysDigest : Keys → Nat
  coldDigest : Cold → Nat
  relOk : GuardianRec → Nat → Release → Bool
  clockOk : GuardianRec → Nat → Release → Bool

inductive Call where
  | spend (hot : Bool) (effs : List Effect) (ap : Approval)
  | cold (act : Cold) (ap wap : Approval)
  | rotate (ks : Keys) (ap wap : Approval)
  | freeze (j : Nat) (sig : Bytes)
  | queueExit (ap : Approval)
  | vetoExit (j : Nat) (sig : Bytes)
  | runExit
  | post (i : Nat) (ks : Keys) (sig : Bytes)
  | openClaim (i : Nat) (rels : List (Nat × Release))
  | vetoClaim (i j : Nat) (sig : Bytes)
  | finish (i : Nat) (wap : Approval)
  | tick (t : Nat) (rels : List (Nat × Release))
  /-- Not the wallet's: a spender uses its allowance, or somebody pays in. -/
  | pull (asset spender amount : Nat)
  | deposit (asset amount : Nat)

section Messages
variable (C : Ctx) (P : Charter) (s : St)

def spendMsg (hot : Bool) (effs : List Effect) : AuthMsg :=
  ⟨0, P.walletId, s.nonce, s.freezeEpoch, s.keyEpoch, C.limitsDigest s.limits, C.effectsDigest hot effs⟩

/-- What replaces the devices, by either way: one message an epoch and keyset. -/
def rotMsg (ks : Keys) : AuthMsg := ⟨1, P.walletId, s.keyEpoch, 0, s.keyEpoch, 0, C.keysDigest ks⟩

def coldMsg (act : Cold) : AuthMsg :=
  ⟨2, P.walletId, s.coldNonce, 0, s.keyEpoch, C.limitsDigest s.limits, C.coldDigest act⟩

def freezeMsg : AuthMsg := ⟨3, P.walletId, s.freezeEpoch, s.freezeEpoch, s.keyEpoch, 0, 0⟩
def vetoMsg (lane : Nat) : AuthMsg := ⟨4, P.walletId, lane, 0, s.keyEpoch, 0, 0⟩
def postMsg (lane : Nat) (ks : Keys) : AuthMsg := ⟨5, P.walletId, lane, 0, 0, 0, C.keysDigest ks⟩
def queueMsg : AuthMsg := ⟨6, P.walletId, s.coldNonce, 0, s.keyEpoch, 0, 0⟩
def vetoExitMsg : AuthMsg := ⟨7, P.walletId, s.coldNonce, 0, s.keyEpoch, 0, 0⟩

end Messages

/-- Distinct positions, each with a signature of `m` by the key there, that open the gate `g`. -/
def gateOk (C : Ctx) (ks : List Bytes) (g : Formula) (m : AuthMsg) (ap : Approval) : Prop :=
  m.Fits ∧ quorum C.sv ⟨ks, 0, 0⟩ (encodeAuth m) 0 ap = true ∧
    Formula.eval (fun i => (ap.map Prod.fst).contains i) 0 g = true

instance (C : Ctx) (ks : List Bytes) (g : Formula) (m : AuthMsg) (ap : Approval) : Decidable (gateOk C ks g m ap) := by
  unfold gateOk; exact inferInstance

def witnessed (C : Ctx) (P : Charter) (m : AuthMsg) (wap : Approval) : Prop :=
  m.Fits ∧ quorum C.sv ⟨P.witnesses, 0, 0⟩ (encodeAuth m) P.tWit wap = true

instance (C : Ctx) (P : Charter) (m : AuthMsg) (wap : Approval) : Decidable (witnessed C P m wap) := by
  unfold witnessed; exact inferInstance

/-- The one signature of the key at place `j`. -/
def oneOk (C : Ctx) (ks : List Bytes) (m : AuthMsg) (j : Nat) (sig : Bytes) : Prop :=
  m.Fits ∧ signedBy C.sv ⟨ks, 0, 0⟩ (encodeAuth m) (j, sig) = true

instance (C : Ctx) (ks : List Bytes) (m : AuthMsg) (j : Nat) (sig : Bytes) : Decidable (oneOk C ks m j sig) := by
  unfold oneOk; exact inferInstance

/-- The authority at place `i` of `gs` released `lane`, by the check `ok`. -/
def releasedBy (ok : GuardianRec → Nat → Release → Bool) (gs : List GuardianRec) (lane : Nat)
    (rels : List (Nat × Release)) (i : Nat) : Bool :=
  match gs[i]? with
  | some g => rels.any fun r => r.1 == i && ok g lane r.2
  | none => false

def clocksSay (C : Ctx) (P : Charter) (t : Nat) (rels : List (Nat × Release)) : Prop :=
  P.tClock ≤ ((List.range P.clocks.length).filter (releasedBy C.clockOk P.clocks t rels)).length

instance (C : Ctx) (P : Charter) (t : Nat) (rels : List (Nat × Release)) : Decidable (clocksSay C P t rels) := by
  unfold clocksSay; exact inferInstance

def claimAt (l : List Seat) (i : Nat) : Option Claim := l[i]?.bind (·.claim)

def clearSeats (l : List Seat) : List Seat := l.map fun x => { x with claim := none }

/-- New devices. Nothing the old ones started stands, their freeze included. -/
def rotated (s : St) (ks : Keys) : St :=
  { s with keys := ks, keyEpoch := s.keyEpoch + 1, frozenUntil := 0, seats := clearSeats s.seats, vetoed := [],
           exitAt := none }

def exited (s : St) : St :=
  { s with coldNonce := s.coldNonce + 1, exitAt := none, bal := fun _ => 0,
           haven := fun a => s.haven a + s.bal a }

def applyCold (P : Charter) (s : St) : Cold → Option St
  | .pay a _ x =>
    if x ≤ s.bal a then
      some { s with coldNonce := s.coldNonce + 1, bal := upd s.bal a (s.bal a - x), paid := upd s.paid a (s.paid a + x) }
    else none
  | .exit => some (exited s)
  /- A cap is not set below what already left and still may: revoke or wait first. -/
  | .limits l =>
    if l.ok P ∧ ∀ a, a < P.assets → exposure P s a ≤ l.cap a then
      some { s with coldNonce := s.coldNonce + 1, limits := l, peak := fun a => max (s.peak a) (l.cap a) }
    else none
  | .unfreeze => some { s with coldNonce := s.coldNonce + 1, frozenUntil := 0 }

def step (C : Ctx) (P : Charter) (s : St) : Call → Option St
  | .spend hot effs ap =>
    if s.frozenUntil ≤ s.clock ∧
        gateOk C s.keys.devices (s.keys.spendGate hot) (spendMsg C P s hot effs) ap then
      (applyEffects P hot s effs).map fun t => { t with nonce := s.nonce + 1 }
    else none
  | .cold act ap wap =>
    if gateOk C s.keys.devices s.keys.cold (coldMsg C P s act) ap ∧ witnessed C P (coldMsg C P s act) wap then
      applyCold P s act
    else none
  | .rotate ks ap wap =>
    if ks.ok = true ∧ gateOk C s.keys.devices s.keys.cold (rotMsg C P s ks) ap ∧ witnessed C P (rotMsg C P s ks) wap then
      some (rotated s ks)
    else none
  | .freeze j sig =>
    if s.frozenUntil ≤ s.clock ∧ oneOk C s.keys.devices (freezeMsg P s) j sig then
      some { s with frozenUntil := s.clock + P.freezeFor, freezeEpoch := s.freezeEpoch + 1 }
    else none
  | .queueExit ap =>
    if gateOk C s.keys.devices s.keys.cold (queueMsg P s) ap then
      some { s with coldNonce := s.coldNonce + 1, exitAt := some (s.clock + P.timelock) }
    else none
  | .vetoExit j sig =>
    match s.exitAt with
    | some r =>
      if s.clock < r ∧ s.vetoed.count j < P.vetoes ∧ oneOk C s.keys.devices (vetoExitMsg P s) j sig then
        some { s with exitAt := none, vetoed := j :: s.vetoed }
      else none
    | none => none
  | .runExit =>
    match s.exitAt with
    | some r => if r ≤ s.clock then some (exited s) else none
    | none => none
  | .post i ks sig =>
    match s.seats[i]? with
    | some x =>
      if ks.ok = true ∧ oneOk C P.posters (postMsg C P (laneOf s.seats.length i x.count) ks) i sig then
        some { s with seats := s.seats.set i ⟨x.count + 1, some ⟨laneOf s.seats.length i x.count, ks, s.clock, none⟩⟩ }
      else none
    | none => none
  | .openClaim i rels =>
    match s.seats[i]? with
    | some ⟨n, some c⟩ =>
      if c.ready = none ∧
          Formula.eval (releasedBy C.relOk P.guardians c.lane rels) (s.clock - c.postedAt) P.recovery = true then
        some { s with seats := s.seats.set i ⟨n, some { c with ready := some (s.clock + P.timelock) }⟩ }
      else none
    | _ => none
  | .vetoClaim i j sig =>
    match s.seats[i]? with
    | some ⟨n, some ⟨lane, _, _, some r⟩⟩ =>
      if s.clock < r ∧ s.vetoed.count j < P.vetoes ∧ oneOk C s.keys.devices (vetoMsg P s lane) j sig then
        some { s with seats := s.seats.set i ⟨n, none⟩, vetoed := j :: s.vetoed }
      else none
    | _ => none
  | .finish i wap =>
    match claimAt s.seats i with
    | some ⟨_, ks, _, some r⟩ =>
      if r ≤ s.clock ∧ ks.ok = true ∧ witnessed C P (rotMsg C P s ks) wap then some (rotated s ks) else none
    | _ => none
  | .tick t rels => if s.clock ≤ t ∧ clocksSay C P t rels then some { s with clock := t } else none
  | .pull a sp x => pullFrom s a sp x
  | .deposit a x => some { s with bal := upd s.bal a (s.bal a + x), deposited := upd s.deposited a (s.deposited a + x) }

/-- Every sequence of accepted calls that `A` allows, by whomever. -/
inductive RunsIn (C : Ctx) (P : Charter) (A : Call → Prop) : St → St → Prop
  | refl (s : St) : RunsIn C P A s s
  | call {s t u : St} (c : Call) : A c → step C P s c = some t → RunsIn C P A t u → RunsIn C P A s u

abbrev Runs (C : Ctx) (P : Charter) : St → St → Prop := RunsIn C P fun _ => True

/-- A property that every accepted call keeps holds along a run. -/
theorem RunsIn.keeps {C : Ctx} {P : Charter} {A : Call → Prop} {I : St → Prop}
    (h : ∀ {s t : St} {c : Call}, A c → step C P s c = some t → I s → I t) {s t : St} (r : RunsIn C P A s t) :
    I s → I t := by
  induction r with
  | refl => exact id
  | call c ha hs _ ih => exact fun i => ih (h ha hs i)

theorem of_guard {A : Type} {c : Prop} [Decidable c] {x y : A} (h : (if c then some x else none) = some y) :
    c ∧ x = y := by
  split at h
  · exact ⟨‹_›, Option.some.inj h⟩
  · cases h

/-! ## The floor -/

/-- What every reachable state satisfies. -/
structure Inv (P : Charter) (s : St) : Prop where
  times : ∀ e ∈ s.out, e.time ≤ s.clock
  capped : ∀ a, a < P.assets → exposure P s a ≤ s.limits.cap a
  windows : ∀ a, a < P.assets → ∀ t, within P.window t a s.out ≤ s.peak a
  peaked : ∀ a, a < P.assets → s.limits.cap a ≤ s.peak a
  books : ∀ a, s.bal a + total a s.out + s.paid a + s.haven a = s.deposited a
  limitsOk : s.limits.ok P
  keysOk : s.keys.ok = true
  seated : s.seats.length = P.posters.length
  vetoed : ∀ j, s.vetoed.count j ≤ P.vetoes
  vetoers : ∀ j ∈ s.vetoed, j < s.keys.devices.length
  frozen : s.frozenUntil ≤ s.clock + P.freezeFor

theorem capOf_le {P : Charter} {l : Limits} (h : l.ok P) {a : Nat} (ha : a < P.assets) (hot : Bool) :
    capOf hot l a ≤ l.cap a := by
  unfold capOf; split
  · exact h a ha
  · exact Nat.le_refl _

/-- Paying `x` of `a` keeps the floor when what is then exposed is within the cap. -/
theorem inv_pay {P : Charter} {s : St} (h : Inv P s) {a x : Nat} (hx : x ≤ s.bal a) (gs : List Grant)
    (hg : ∀ b, b < P.assets → recent P.window s.clock b s.out + (if b = a then x else 0) + live b gs ≤ s.limits.cap b) :
    Inv P { pay s a x with grants := gs } := by
  have hr : ∀ b, recent P.window s.clock b (⟨s.clock, a, x⟩ :: s.out) ≤
      recent P.window s.clock b s.out + (if b = a then x else 0) := fun b => by
    simp only [recent]
    by_cases e : b = a
    · subst e; simp only [↓reduceIte]; split <;> omega
    · simp only [e, Ne.symm e, false_and, ↓reduceIte]; omega
  refine { h with times := ?_, capped := ?_, windows := ?_, books := ?_ }
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact Nat.le_refl _
    · exact h.times e he
  · intro b hb
    have h1 := hr b
    have h2 := hg b hb
    show recent P.window s.clock b (⟨s.clock, a, x⟩ :: s.out) + live b gs ≤ s.limits.cap b
    omega
  · intro b hb t
    show within P.window t b (⟨s.clock, a, x⟩ :: s.out) ≤ s.peak b
    by_cases hin : t ≤ s.clock ∧ s.clock < t + P.window
    · have h1 := within_le_recent (a := b) hin.2 (⟨s.clock, a, x⟩ :: s.out)
      have h2 := hr b
      have h3 := hg b hb
      have h4 := h.peaked b hb
      omega
    · have h1 := h.windows b hb t
      simp only [within]
      rw [ite_eq_right (fun q => hin q.2)]
      omega
  · intro b
    have hb := h.books b
    show upd s.bal a (s.bal a - x) b + total b (⟨s.clock, a, x⟩ :: s.out) + s.paid b + s.haven b = s.deposited b
    simp only [upd, total]
    by_cases e : b = a
    · subst e; simp only [↓reduceIte]; omega
    · simp only [e, Ne.symm e, ↓reduceIte]; omega

theorem inv_pull {P : Charter} {s t : St} (h : Inv P s) {a sp x : Nat} (e : pullFrom s a sp x = some t) : Inv P t := by
  unfold pullFrom at e
  split at e
  · rename_i hx
    cases ht : takeFrom a sp x s.grants with
    | none => rw [ht] at e; cases e
    | some gs =>
      rw [ht] at e
      cases e
      refine inv_pay h hx gs fun b hb => ?_
      have h1 := live_take _ _ ht b
      have h2 := h.capped b hb
      unfold exposure at h2
      omega
  · cases e

/-- Fewer allowances keep the floor. -/
theorem inv_grants {P : Charter} {s : St} (h : Inv P s) (gs : List Grant)
    (hg : ∀ b, b < P.assets → recent P.window s.clock b s.out + live b gs ≤ s.limits.cap b) :
    Inv P { s with grants := gs } :=
  { h with capped := hg }

theorem inv_effect {P : Charter} {hot : Bool} {s t : St} {e : Effect} (h : Inv P s)
    (he : applyEffect P hot s e = some t) : Inv P t := by
  cases e with
  | transfer a to x =>
    obtain ⟨⟨ha, hx, -, hc⟩, rfl⟩ := of_guard he
    refine inv_pay h hx s.grants fun b hb => ?_
    have h1 := h.capped b hb
    have h2 := capOf_le h.limitsOk ha hot
    unfold exposure at h1 hc
    by_cases e : b = a
    · subst e; simp only [↓reduceIte]; omega
    · simp only [e, ↓reduceIte]; omega
  | approve a sp x =>
    obtain ⟨⟨ha, -, hc⟩, rfl⟩ := of_guard he
    refine inv_grants h _ fun b hb => ?_
    by_cases e : b = a
    · subst e; exact Nat.le_trans hc (capOf_le h.limitsOk ha hot)
    · have h1 := h.capped b hb
      have h2 := live_drop a sp b s.grants
      unfold exposure at h1
      simp only [live, Ne.symm e, ↓reduceIte]
      omega
  | revoke a sp =>
    cases he
    refine inv_grants h _ fun b hb => ?_
    have h1 := h.capped b hb
    have h2 := live_drop a sp b s.grants
    unfold exposure at h1
    omega
  | draw a sp x =>
    simp only [applyEffect] at he
    split at he
    · exact inv_pull h he
    · cases he
  | unparsed d => cases he

theorem inv_effects {P : Charter} {hot : Bool} : ∀ (l : List Effect) {s t : St}, Inv P s →
    applyEffects P hot s l = some t → Inv P t
  | [], _, _, h, e => by cases e; exact h
  | x :: l, s, t, h, e => by
    simp only [applyEffects] at e
    split at e
    · rename_i u hu
      exact inv_effects l (inv_effect h hu) e
    · cases e

theorem inv_rotated {P : Charter} {s : St} (h : Inv P s) {ks : Keys} (hk : ks.ok = true) : Inv P (rotated s ks) :=
  { h with keysOk := hk, seated := by simp [rotated, clearSeats, h.seated], vetoed := fun _ => Nat.zero_le _,
           vetoers := fun _ hj => (by cases hj), frozen := Nat.zero_le _ }

theorem inv_exited {P : Charter} {s : St} (h : Inv P s) : Inv P (exited s) :=
  { h with books := fun a => by have := h.books a; show 0 + total a s.out + s.paid a + (s.haven a + s.bal a) = s.deposited a; omega }

theorem oneOk_lt {C : Ctx} {ks : List Bytes} {m : AuthMsg} {j : Nat} {sig : Bytes} (h : oneOk C ks m j sig) :
    j < ks.length := by
  have h := h.2
  unfold signedBy at h
  split at h
  · rename_i pk hpk
    exact (List.getElem?_eq_some_iff.1 hpk).1
  · cases h

theorem vetoer_new {C : Ctx} {P : Charter} {s : St} (h : Inv P s) {m : AuthMsg} {j : Nat} {sig : Bytes}
    (ho : oneOk C s.keys.devices m j sig) : ∀ k ∈ j :: s.vetoed, k < s.keys.devices.length := fun k hk => by
  rcases List.mem_cons.1 hk with rfl | hk
  · exact oneOk_lt ho
  · exact h.vetoers k hk

theorem veto_counts {P : Charter} {s : St} (h : Inv P s) {j : Nat} (hj : s.vetoed.count j < P.vetoes) (k : Nat) :
    (j :: s.vetoed).count k ≤ P.vetoes := by
  have := h.vetoed k
  rw [List.count_cons]
  split
  · rename_i e; have e : j = k := by simpa using e
    subst e; omega
  · omega

/-- **Every accepted call keeps the invariant**, whoever made it. -/
theorem step_inv {C : Ctx} {P : Charter} {s t : St} {c : Call} (e : step C P s c = some t) (h : Inv P s) : Inv P t := by
  cases c with
  | spend hot effs ap =>
    simp only [step] at e
    split at e
    · cases ht : applyEffects P hot s effs with
      | none => rw [ht] at e; cases e
      | some u => rw [ht] at e; cases e; exact { inv_effects effs h ht with }
    · cases e
  | cold act ap wap =>
    simp only [step] at e
    split at e
    · cases act with
      | pay a to x =>
        obtain ⟨hx, rfl⟩ := of_guard e
        refine { h with books := fun b => ?_ }
        have hb := h.books b
        show upd s.bal a (s.bal a - x) b + total b s.out + upd s.paid a (s.paid a + x) b + s.haven b = s.deposited b
        simp only [upd]
        by_cases e : b = a
        · subst e; simp only [↓reduceIte]; omega
        · simp only [e, ↓reduceIte]; omega
      | exit => cases e; exact inv_exited h
      | limits l =>
        obtain ⟨⟨ho, hx⟩, rfl⟩ := of_guard e
        exact { h with capped := hx, limitsOk := ho,
                       windows := fun a ha t => Nat.le_trans (h.windows a ha t) (Nat.le_max_left _ _),
                       peaked := fun a _ => Nat.le_max_right _ _ }
      | unfreeze => cases e; exact { h with frozen := Nat.zero_le _ }
    · cases e
  | rotate ks ap wap => obtain ⟨⟨hk, -⟩, rfl⟩ := of_guard e; exact inv_rotated h hk
  | freeze j sig => obtain ⟨-, rfl⟩ := of_guard e; exact { h with frozen := Nat.le_refl _ }
  | queueExit ap => obtain ⟨-, rfl⟩ := of_guard e; exact { h with }
  | vetoExit j sig =>
    simp only [step] at e
    split at e
    · obtain ⟨⟨-, hj, ho⟩, rfl⟩ := of_guard e
      exact { h with vetoed := veto_counts h hj, vetoers := vetoer_new h ho }
    · cases e
  | runExit =>
    simp only [step] at e
    split at e
    · obtain ⟨-, rfl⟩ := of_guard e; exact inv_exited h
    · cases e
  | post i ks sig =>
    simp only [step] at e
    split at e
    · obtain ⟨-, rfl⟩ := of_guard e; exact { h with seated := by simp [h.seated] }
    · cases e
  | openClaim i rels =>
    simp only [step] at e
    split at e
    · obtain ⟨-, rfl⟩ := of_guard e; exact { h with seated := by simp [h.seated] }
    · cases e
  | vetoClaim i j sig =>
    simp only [step] at e
    split at e
    · obtain ⟨⟨-, hj, ho⟩, rfl⟩ := of_guard e
      exact { h with seated := by simp [h.seated], vetoed := veto_counts h hj, vetoers := vetoer_new h ho }
    · cases e
  | finish i wap =>
    simp only [step] at e
    split at e
    · obtain ⟨⟨-, hk, -⟩, rfl⟩ := of_guard e; exact inv_rotated h hk
    · cases e
  | tick t rels =>
    obtain ⟨⟨ht, -⟩, rfl⟩ := of_guard e
    refine { h with times := fun x hx => Nat.le_trans (h.times x hx) ht, capped := fun a ha => ?_,
                    frozen := Nat.le_trans h.frozen (Nat.add_le_add_right ht _) }
    exact Nat.le_trans (Nat.add_le_add_right (recent_mono ht _) _) (h.capped a ha)
  | pull a sp x => exact inv_pull h e
  | deposit a x =>
    cases e
    refine { h with books := fun b => ?_ }
    have hb := h.books b
    show upd s.bal a (s.bal a + x) b + total b s.out + s.paid b + s.haven b = upd s.deposited a (s.deposited a + x) b
    simp only [upd]
    by_cases e : b = a
    · subst e; simp only [↓reduceIte]; omega
    · simp only [e, ↓reduceIte]; omega

theorem runs_inv {C : Ctx} {P : Charter} {A : Call → Prop} {s t : St} (r : RunsIn C P A s t) (h : Inv P s) : Inv P t :=
  r.keeps (fun _ e i => step_inv e i) h

/-- A new wallet. -/
def genesis (P : Charter) (ks : Keys) (l : Limits) (bal : Nat → Nat) (now : Nat) : St where
  keys := ks
  limits := l
  keyEpoch := 0
  freezeEpoch := 0
  nonce := 0
  coldNonce := 0
  frozenUntil := 0
  clock := now
  bal := bal
  grants := []
  out := []
  seats := P.posters.map fun _ => ⟨0, none⟩
  vetoed := []
  exitAt := none
  paid := fun _ => 0
  haven := fun _ => 0
  deposited := bal
  peak := l.cap

theorem genesis_inv {P : Charter} {ks : Keys} {l : Limits} (hk : ks.ok = true) (hl : l.ok P) (bal : Nat → Nat)
    (now : Nat) : Inv P (genesis P ks l bal now) where
  times := fun _ h => by cases h
  capped := fun _ _ => Nat.zero_le _
  windows := fun _ _ _ => Nat.zero_le _
  peaked := fun _ _ => Nat.le_refl _
  books := fun _ => by simp [genesis, total]
  limitsOk := hl
  keysOk := hk
  seated := by simp [genesis]
  vetoed := fun _ => Nat.zero_le _
  vetoers := fun _ h => by cases h
  frozen := Nat.zero_le _

/-- A list with an effect that was not decoded is refused, at any tier. -/
theorem unparsed_refused {P : Charter} {hot : Bool} {d : Bytes} : ∀ (l : List Effect) (s : St),
    Effect.unparsed d ∈ l → applyEffects P hot s l = none
  | [], _, h => by cases h
  | e :: l, s, h => by
    simp only [applyEffects]
    split
    · rename_i t ht
      rcases List.mem_cons.1 h with rfl | h
      · cases ht
      · exact unparsed_refused l t h
    · rfl

/-- What a spend leaves alone. -/
def Untouched (s t : St) : Prop :=
  t.keys = s.keys ∧ t.limits = s.limits ∧ t.keyEpoch = s.keyEpoch ∧ t.coldNonce = s.coldNonce ∧ t.clock = s.clock ∧
    t.seats = s.seats ∧ t.paid = s.paid ∧ t.haven = s.haven ∧ t.peak = s.peak ∧ t.exitAt = s.exitAt ∧
    t.vetoed = s.vetoed ∧ t.frozenUntil = s.frozenUntil ∧ t.freezeEpoch = s.freezeEpoch ∧ t.nonce = s.nonce

theorem untouched_pull {s t : St} {a sp x : Nat} (e : pullFrom s a sp x = some t) : Untouched s t := by
  unfold pullFrom at e
  split at e
  · cases ht : takeFrom a sp x s.grants with
    | none => rw [ht] at e; cases e
    | some gs => rw [ht] at e; cases e; simp [Untouched, pay]
  · cases e

theorem untouched_effect {P : Charter} {hot : Bool} {s t : St} {e : Effect} (h : applyEffect P hot s e = some t) :
    Untouched s t := by
  cases e with
  | transfer a to x => obtain ⟨-, rfl⟩ := of_guard h; simp [Untouched, pay]
  | approve a sp x => obtain ⟨-, rfl⟩ := of_guard h; simp [Untouched]
  | revoke a sp => cases h; simp [Untouched]
  | draw a sp x =>
    simp only [applyEffect] at h
    split at h
    · exact untouched_pull h
    · cases h
  | unparsed d => cases h

theorem Untouched.trans {s t u : St} (h : Untouched s t) (k : Untouched t u) : Untouched s u := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := k
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8,
    b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14⟩

theorem untouched_effects {P : Charter} {hot : Bool} : ∀ (l : List Effect) {s t : St},
    applyEffects P hot s l = some t → Untouched s t
  | [], _, _, e => by cases e; simp [Untouched]
  | x :: l, s, t, e => by
    simp only [applyEffects] at e
    split at e
    · rename_i u hu
      exact (untouched_effect hu).trans (untouched_effects l e)
    · cases e

theorem spend_parts {C : Ctx} {P : Charter} {s t : St} {hot : Bool} {effs : List Effect} {ap : Approval}
    (e : step C P s (.spend hot effs ap) = some t) :
    s.frozenUntil ≤ s.clock ∧
      gateOk C s.keys.devices (s.keys.spendGate hot) (spendMsg C P s hot effs) ap ∧
      ∃ u, applyEffects P hot s effs = some u ∧ Untouched s u ∧ t = { u with nonce := s.nonce + 1 } := by
  simp only [step] at e
  split at e
  · rename_i hc
    cases hu : applyEffects P hot s effs with
    | none => rw [hu] at e; cases e
    | some u => rw [hu] at e; cases e; exact ⟨hc.1, hc.2, u, rfl, untouched_effects effs hu, rfl⟩
  · cases e

/-- **Who goes past the floor.** A call that pays outside the count of the window, sends to the haven or
sets limits is a cold call that the cold gate and `tWit` witnesses signed; or it is the exit that the cold
gate queued and that has waited out its time, and it only sends to the haven. -/
theorem past_the_floor {C : Ctx} {P : Charter} {s t : St} {c : Call} (e : step C P s c = some t)
    (h : t.paid ≠ s.paid ∨ t.haven ≠ s.haven ∨ t.limits ≠ s.limits ∨ t.peak ≠ s.peak) :
    (∃ act ap wap, c = .cold act ap wap ∧ gateOk C s.keys.devices s.keys.cold (coldMsg C P s act) ap ∧
        witnessed C P (coldMsg C P s act) wap) ∨
      (c = .runExit ∧ (∃ r, s.exitAt = some r ∧ r ≤ s.clock) ∧ t.paid = s.paid ∧ t.limits = s.limits) := by
  cases c with
  | cold act ap wap =>
    simp only [step] at e
    split at e
    · rename_i hc; exact .inl ⟨act, ap, wap, rfl, hc⟩
    · cases e
  | runExit =>
    simp only [step] at e
    split at e
    · rename_i r hr
      obtain ⟨hc, rfl⟩ := of_guard e
      exact .inr ⟨rfl, ⟨r, hr, hc⟩, rfl, rfl⟩
    · cases e
  | spend hot effs ap =>
    obtain ⟨-, -, u, -, hu, rfl⟩ := spend_parts e
    obtain ⟨-, h2, -, -, -, -, h7, h8, h9, -⟩ := hu
    simp [h2, h7, h8, h9] at h
  | pull a sp x =>
    obtain ⟨-, h2, -, -, -, -, h7, h8, h9, -⟩ := untouched_pull e
    simp [h2, h7, h8, h9] at h
  | rotate ks ap wap => obtain ⟨-, rfl⟩ := of_guard e; simp [rotated] at h
  | freeze j sig => obtain ⟨-, rfl⟩ := of_guard e; simp at h
  | queueExit ap => obtain ⟨-, rfl⟩ := of_guard e; simp at h
  | tick t rels => obtain ⟨-, rfl⟩ := of_guard e; simp at h
  | deposit a x => cases e; simp at h
  | vetoExit _ _ | post _ _ _ | openClaim _ _ | vetoClaim _ _ _ =>
    simp only [step] at e
    split at e
    · obtain ⟨-, rfl⟩ := of_guard e; simp at h
    · cases e
  | finish i wap =>
    simp only [step] at e
    split at e
    · obtain ⟨-, rfl⟩ := of_guard e; simp [rotated] at h
    · cases e

/-- **The floor holds along every run** of spends, freezes, recoveries, pulls by the spenders of
allowances, and anything else, in any order.

1. In every window of the wallet's length, what spends and pulls took of an asset is at most the largest cap
   that was ever set for it, which only a cold call sets (`past_the_floor`).
2. What left in the window that ends now, with every allowance still live, is at most the cap in force. So
   no allowance above the cap is ever given.
3. Those outflows are all there are: a balance is what came in, less them, less what cold calls paid and
   sent to the haven.
4. An effect that was not decoded is never admitted. -/
theorem wallet_vault_safe {C : Ctx} {P : Charter} {s t : St} (h : Inv P s) (r : Runs C P s t) :
    (∀ a, a < P.assets → ∀ w, within P.window w a t.out ≤ t.peak a) ∧
    (∀ a, a < P.assets → recent P.window t.clock a t.out + live a t.grants ≤ t.limits.cap a) ∧
    (∀ a, t.bal a + total a t.out + t.paid a + t.haven a = t.deposited a) ∧
    (∀ hot effs ap d, Effect.unparsed d ∈ effs → step C P t (.spend hot effs ap) = none) := by
  have i := runs_inv r h
  refine ⟨i.windows, i.capped, i.books, fun hot effs ap d hd => ?_⟩
  simp only [step, unparsed_refused effs t hd, Option.map_none, ite_self]

/-- Without a cold call the cap at the start bounds every window. -/
theorem capped_without_cold {C : Ctx} {P : Charter} {ks : Keys} {l : Limits} (hk : ks.ok = true) (hl : l.ok P)
    {bal : Nat → Nat} {now : Nat} {t : St}
    (r : RunsIn C P (fun c => ∀ act ap wap, c ≠ .cold act ap wap) (genesis P ks l bal now) t) {a : Nat}
    (ha : a < P.assets) (w : Nat) : within P.window w a t.out ≤ l.cap a := by
  have hp : t.peak = l.cap := r.keeps (I := fun s => s.peak = l.cap) (fun {s u c} hc e i => by
    by_cases q : u.peak = s.peak
    · exact q.trans i
    · rcases past_the_floor e (.inr (.inr (.inr q))) with ⟨act, ap, wap, rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd rfl (hc act ap wap)
      · simp only [step] at e
        split at e
        · obtain ⟨-, rfl⟩ := of_guard e; exact i
        · cases e) rfl
  exact hp ▸ (runs_inv r (genesis_inv hk hl bal now)).windows a ha w

/-! ## Freezes -/

/-- A frozen wallet spends nothing, is so for `freezeFor` at most, and nobody freezes it again before. -/
theorem frozen_facts {C : Ctx} {P : Charter} {s : St} (h : Inv P s) (hf : s.clock < s.frozenUntil) :
    (∀ hot effs ap, step C P s (.spend hot effs ap) = none) ∧ (∀ j sig, step C P s (.freeze j sig) = none) ∧
      s.frozenUntil ≤ s.clock + P.freezeFor := by
  refine ⟨fun hot effs ap => ?_, fun j sig => ?_, h.frozen⟩ <;>
    · simp only [step]
      exact ite_eq_right fun q => absurd q.1 (by omega)

/-- **What is signed cold outlasts everybody else.** Along any run without a cold call, a rotation or an
exit, whatever freezes, spends, posts and vetoes are in it, the bytes that the cold gate and the witnesses
sign for a call or a rotation stay what they were, and so do the devices who sign. -/
theorem cold_approval_survives {C : Ctx} {P : Charter} {s t : St}
    (r : RunsIn C P (fun c => (∀ act ap wap, c ≠ .cold act ap wap) ∧ (∀ ks ap wap, c ≠ .rotate ks ap wap) ∧
      (∀ i wap, c ≠ .finish i wap) ∧ (∀ ap, c ≠ .queueExit ap) ∧ c ≠ .runExit) s t) :
    t.keys = s.keys ∧ (∀ act, coldMsg C P t act = coldMsg C P s act) ∧ ∀ ks, rotMsg C P t ks = rotMsg C P s ks := by
  have key := r.keeps (I := fun u => u.keys = s.keys ∧ u.limits = s.limits ∧ u.keyEpoch = s.keyEpoch ∧
      u.coldNonce = s.coldNonce) (fun {u v c} hc e i => by
    obtain ⟨n1, n2, n3, n4, n5⟩ := hc
    obtain ⟨i1, i2, i3, i4⟩ := i
    cases c with
    | cold act ap wap => exact absurd rfl (n1 act ap wap)
    | rotate ks ap wap => exact absurd rfl (n2 ks ap wap)
    | finish i wap => exact absurd rfl (n3 i wap)
    | queueExit ap => exact absurd rfl (n4 ap)
    | runExit => exact absurd rfl n5
    | spend hot effs ap =>
      obtain ⟨-, -, w, -, hw, rfl⟩ := spend_parts e
      exact ⟨hw.1.trans i1, hw.2.1.trans i2, hw.2.2.1.trans i3, hw.2.2.2.1.trans i4⟩
    | pull a sp x =>
      have hw := untouched_pull e
      exact ⟨hw.1.trans i1, hw.2.1.trans i2, hw.2.2.1.trans i3, hw.2.2.2.1.trans i4⟩
    | freeze _ _ | tick _ _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨i1, i2, i3, i4⟩
    | deposit _ _ => cases e; exact ⟨i1, i2, i3, i4⟩
    | vetoExit _ _ | post _ _ _ | openClaim _ _ | vetoClaim _ _ _ =>
      simp only [step] at e
      split at e
      · obtain ⟨-, rfl⟩ := of_guard e; exact ⟨i1, i2, i3, i4⟩
      · cases e) ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  exact ⟨k1, fun act => by simp [coldMsg, k2, k3, k4], fun ks => by simp [rotMsg, k3]⟩

/-! ## The way out -/

/-- The key signs any message whose fields fit. -/
def Signs (C : Ctx) (pk : Bytes) : Prop := ∀ m : AuthMsg, m.Fits → ∃ sig, C.sv pk (encodeAuth m) sig = true

theorem nodup_distinct : ∀ l : List Nat, l.Nodup → distinct l = true
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', nodup_distinct l h2, and_true]
    exact Bool.eq_false_iff.2 fun q => h1 (List.contains_iff_mem.1 q)

/-- Signers at distinct places make an approval of exactly those places. -/
theorem approval_of {C : Ctx} {ks : List Bytes} {m : AuthMsg} (hm : m.Fits) {need : Nat} :
    ∀ l : List Nat, l.Nodup → need ≤ l.length → (∀ i ∈ l, ∃ pk, ks[i]? = some pk ∧ Signs C pk) →
      ∃ ap : Approval, ap.map Prod.fst = l ∧ quorum C.sv ⟨ks, 0, 0⟩ (encodeAuth m) need ap = true := by
  intro l hd hn hs
  have : ∃ ap : Approval, ap.map Prod.fst = l ∧ ap.all (signedBy C.sv ⟨ks, 0, 0⟩ (encodeAuth m)) = true := by
    clear hd hn
    induction l with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons i l ih =>
      obtain ⟨ap, h1, h2⟩ := ih fun j hj => hs j (List.mem_cons_of_mem _ hj)
      obtain ⟨pk, hpk, sg⟩ := hs i List.mem_cons_self
      obtain ⟨sig, hsig⟩ := sg m hm
      refine ⟨(i, sig) :: ap, by simp [h1], ?_⟩
      simp only [List.all_cons, h2, Bool.and_true, signedBy, hpk, hsig]
  obtain ⟨ap, h1, h2⟩ := this
  refine ⟨ap, h1, ?_⟩
  have hl : ap.length = l.length := by rw [← h1, List.length_map]
  simp only [quorum, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by omega, by rw [h1]; exact nodup_distinct l hd⟩, h2⟩

/-- Devices at the places `l` that open `g` can approve `m`. -/
theorem gate_of {C : Ctx} {ks : List Bytes} {g : Formula} {m : AuthMsg} (hm : m.Fits) {l : List Nat} (hd : l.Nodup)
    (hg : Formula.eval (fun i => l.contains i) 0 g = true) (hs : ∀ i ∈ l, ∃ pk, ks[i]? = some pk ∧ Signs C pk) :
    ∃ ap, gateOk C ks g m ap := by
  obtain ⟨ap, h1, h2⟩ := approval_of hm (need := 0) l hd (Nat.zero_le _) hs
  exact ⟨ap, hm, h2, by rw [h1]; exact hg⟩

theorem nodup_range_filter (n : Nat) (p : Nat → Bool) : ((List.range n).filter p).Nodup :=
  List.nodup_range.filter p

theorem filter_split (p : Nat → Bool) : ∀ l : List Nat, (l.filter p).length + (l.filter fun i => !p i).length = l.length
  | [] => rfl
  | x :: l => by
    have := filter_split p l
    simp only [List.filter_cons]
    cases p x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- Of `n` places at least `n - |bad|` are not among `bad`. -/
theorem good_places (n : Nat) (bad : List Nat) :
    n ≤ ((List.range n).filter fun i => !bad.contains i).length + bad.length := by
  have h1 := filter_split (fun i => bad.contains i) (List.range n)
  have h2 : ((List.range n).filter fun i => bad.contains i).length ≤ bad.length :=
    List.Nodup.length_le_of_subset (nodup_range_filter _ _) fun i hi => List.contains_iff_mem.1 (List.mem_filter.1 hi).2
  rw [List.length_range] at h1
  omega

/-- With at most `|bad|` witnesses silent or corrupt, the others approve. -/
theorem witnessed_of {C : Ctx} {P : Charter} {m : AuthMsg} (hm : m.Fits) (bad : List Nat)
    (hf : P.tWit + bad.length ≤ P.witnesses.length)
    (hs : ∀ i pk, P.witnesses[i]? = some pk → i ∉ bad → Signs C pk) : ∃ wap, witnessed C P m wap := by
  have hg := good_places P.witnesses.length bad
  obtain ⟨wap, -, h⟩ := approval_of (C := C) (ks := P.witnesses) hm (need := P.tWit) _
    (nodup_range_filter P.witnesses.length fun i => !bad.contains i) (by omega) fun i hi => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
      have hl := List.mem_range.1 h1
      refine ⟨P.witnesses[i], List.getElem?_eq_getElem hl, hs i _ (List.getElem?_eq_getElem hl) fun q => ?_⟩
      simp [q] at h2
  exact ⟨wap, hm, h⟩

/-- Clock authorities outside `bad` release the time `t`. -/
theorem clocks_of {C : Ctx} {P : Charter} {t : Nat} (bad : List Nat) (hf : P.tClock + bad.length ≤ P.clocks.length)
    (hs : ∀ i g, P.clocks[i]? = some g → i ∉ bad → ∃ r, C.clockOk g t r = true) : ∃ rels, clocksSay C P t rels := by
  have all : ∀ l : List Nat, (∀ i ∈ l, i < P.clocks.length ∧ i ∉ bad) →
      ∃ rels, ∀ i ∈ l, releasedBy C.clockOk P.clocks t rels i = true := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], fun _ h => by cases h⟩
    | cons i l ih =>
      intro h
      obtain ⟨rels, hr⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
      obtain ⟨hi, hb⟩ := h i List.mem_cons_self
      obtain ⟨r, ho⟩ := hs i _ (List.getElem?_eq_getElem hi) hb
      refine ⟨(i, r) :: rels, fun j hj => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · simp [releasedBy, List.getElem?_eq_getElem hi, ho]
      · have := hr j hj
        unfold releasedBy at this ⊢
        split at this
        · simp only [List.any_cons, this, Bool.or_true]
        · cases this
  obtain ⟨rels, hr⟩ := all ((List.range P.clocks.length).filter fun i => !bad.contains i) fun i hi => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hi
    exact ⟨List.mem_range.1 h1, fun q => by simp [q] at h2⟩
  refine ⟨rels, ?_⟩
  have hg := good_places P.clocks.length bad
  have : ((List.range P.clocks.length).filter fun i => !bad.contains i).length ≤
      ((List.range P.clocks.length).filter (releasedBy C.clockOk P.clocks t rels)).length :=
    List.Nodup.length_le_of_subset (nodup_range_filter _ _) fun i hi =>
      List.mem_filter.2 ⟨(List.mem_filter.1 hi).1, hr i hi⟩
  unfold clocksSay
  omega

/-- The counters and digests of a state are within the widths that are signed. -/
structure Small (C : Ctx) (P : Charter) (s : St) : Prop where
  wallet : P.walletId < 256 ^ 32
  keyEpoch : s.keyEpoch < 256 ^ 8
  coldNonce : s.coldNonce < 256 ^ 8
  limits : ∀ l, C.limitsDigest l < 256 ^ 32
  keys : ∀ k, C.keysDigest k < 256 ^ 32
  cold : ∀ a, C.coldDigest a < 256 ^ 32
  lanes : ∀ i x, s.seats[i]? = some x → laneOf s.seats.length i x.count < 256 ^ 8

/-- The witnesses and clock authorities outside two lists do their part, and enough of them are outside:
`f` silent or corrupt ones are allowed as long as `t + f ≤ n`. -/
structure Standing (C : Ctx) (P : Charter) (badWit badClock : List Nat) (until_ : Nat) : Prop where
  wits : P.tWit + badWit.length ≤ P.witnesses.length
  signs : ∀ i pk, P.witnesses[i]? = some pk → i ∉ badWit → Signs C pk
  clocks : P.tClock + badClock.length ≤ P.clocks.length
  releases : ∀ i g, P.clocks[i]? = some g → i ∉ badClock → ∃ r, C.clockOk g until_ r = true

/-- Devices at the places `l` still sign, and open the cold gate. -/
structure ColdDevices (C : Ctx) (s : St) (l : List Nat) : Prop where
  nodup : l.Nodup
  gate : Formula.eval (fun i => l.contains i) 0 s.keys.cold = true
  signs : ∀ i ∈ l, ∃ pk, s.keys.devices[i]? = some pk ∧ Signs C pk

/-- Poster `i` signs, and the guardians release the lane of its next request so that the formula holds. No
device is mentioned. -/
structure Guardians (C : Ctx) (P : Charter) (s : St) (i : Nat) : Prop where
  poster : ∃ pk, P.posters[i]? = some pk ∧ Signs C pk
  release : ∀ x, s.seats[i]? = some x → ∃ rels,
    Formula.eval (releasedBy C.relOk P.guardians (laneOf s.seats.length i x.count) rels) 0 P.recovery = true

section Live
variable {C : Ctx} {P : Charter} {s : St}

/-- Approvals in hand suffice for an immediate exit. No device or witness is
required to sign a second message. -/
theorem cold_exit_with {ap wap : Approval}
    (ha : gateOk C s.keys.devices s.keys.cold (coldMsg C P s .exit) ap)
    (hv : witnessed C P (coldMsg C P s .exit) wap) :
    ∃ t, step C P s (.cold .exit ap wap) = some t ∧ t.clock = s.clock ∧
      ∀ a, t.bal a = 0 ∧ t.haven a = s.haven a + s.bal a :=
  ⟨exited s, by simp only [step, ha, hv, and_self, ↓reduceIte, applyCold], rfl, fun a => ⟨rfl, rfl⟩⟩

/-- The device and witness approvals are both for this rotation. -/
theorem cold_rotate_with {ks : Keys} (hk : ks.ok = true) {ap wap : Approval}
    (ha : gateOk C s.keys.devices s.keys.cold (rotMsg C P s ks) ap)
    (hv : witnessed C P (rotMsg C P s ks) wap) :
    ∃ t, step C P s (.rotate ks ap wap) = some t ∧ t.clock = s.clock ∧ t.keys = ks ∧ t.frozenUntil ≤ t.clock :=
  ⟨rotated s ks, by simp only [step, hk, ha, hv, and_self, ↓reduceIte], rfl, rfl, Nat.zero_le _⟩

/-- An approval of this queue request and releases at its deadline suffice. -/
theorem queued_exit_with {ap : Approval} {rels : List (Nat × Release)}
    (ha : gateOk C s.keys.devices s.keys.cold (queueMsg P s) ap)
    (ht : clocksSay C P (s.clock + P.timelock) rels) :
    ∃ t, Runs C P s t ∧ t.clock = s.clock + P.timelock ∧ ∀ a, t.bal a = 0 ∧ t.haven a = s.haven a + s.bal a := by
  refine ⟨_, .call (.queueExit ap) trivial (by simp only [step, ha, ↓reduceIte]; rfl)
    (.call (.tick (s.clock + P.timelock) rels) trivial (by simp only [step, ht, Nat.le_add_right, and_self, ↓reduceIte]; rfl)
      (.call .runExit trivial (by simp only [step, Nat.le_refl, ↓reduceIte]; rfl) (.refl _))), rfl, fun a => ⟨rfl, rfl⟩⟩

/-- A poster signature on this seat's next lane, guardian releases for that
lane, the clock releases and one witnessed rotation give the four recovery calls.
The devices may all be lost. -/
theorem recovers_with {i : Nat} (hi : i < s.seats.length) {ks : Keys} (hk : ks.ok = true)
    {sig : Bytes} {rels trels : List (Nat × Release)} {wap : Approval}
    (ho : oneOk C P.posters (postMsg C P (laneOf s.seats.length i s.seats[i].count) ks) i sig)
    (hrel : Formula.eval (releasedBy C.relOk P.guardians (laneOf s.seats.length i s.seats[i].count) rels) 0 P.recovery = true)
    (ht : clocksSay C P (s.clock + P.timelock) trels)
    (hv : witnessed C P (rotMsg C P s ks) wap) :
    ∃ t, Runs C P s t ∧ t.clock = s.clock + P.timelock ∧ t.keys = ks ∧ t.frozenUntil ≤ t.clock ∧ t.bal = s.bal := by
  have hx := List.getElem?_eq_getElem hi
  let c : Claim := ⟨laneOf s.seats.length i s.seats[i].count, ks, s.clock, none⟩
  let s1 : St := { s with seats := s.seats.set i ⟨s.seats[i].count + 1, some c⟩ }
  let s2 : St := { s1 with seats := s1.seats.set i ⟨s.seats[i].count + 1, some { c with ready := some (s.clock + P.timelock) }⟩ }
  let s3 : St := { s2 with clock := s.clock + P.timelock }
  have e1 : step C P s (.post i ks sig) = some s1 := by simp only [step, hx, hk, ho, and_self, ↓reduceIte, s1, c]
  have g1 : s1.seats[i]? = some ⟨s.seats[i].count + 1, some c⟩ := List.getElem?_set_self hi
  have e2 : step C P s1 (.openClaim i rels) = some s2 := by
    have hrel' : Formula.eval (releasedBy C.relOk P.guardians c.lane rels) (s.clock - c.postedAt) P.recovery = true := by
      rw [show s.clock - c.postedAt = 0 from Nat.sub_self _]; exact hrel
    simp only [step, g1, hrel', show c.ready = none from rfl, and_self, ↓reduceIte, s2, show s1.clock = s.clock from rfl]
  have e3 : step C P s2 (.tick (s.clock + P.timelock) trels) = some s3 := by
    have : s2.clock ≤ s.clock + P.timelock := Nat.le_add_right _ _
    simp only [step, this, ht, and_self, ↓reduceIte, s3]
  have g3 : claimAt s3.seats i = some { c with ready := some (s.clock + P.timelock) } := by
    show (s1.seats.set i _)[i]?.bind (·.claim) = _
    rw [List.getElem?_set_self (by show i < (s.seats.set i _).length; rw [List.length_set]; exact hi)]
    rfl
  have e4 : step C P s3 (.finish i wap) = some (rotated s3 ks) := by
    have hv' : witnessed C P (rotMsg C P s3 ks) wap := hv
    simp only [step, g3, c, hk, hv', show s3.clock = s.clock + P.timelock from rfl, Nat.le_refl, and_self, ↓reduceIte]
  exact ⟨rotated s3 ks, .call _ trivial e1 (.call _ trivial e2 (.call _ trivial e3 (.call _ trivial e4 (.refl _)))),
    rfl, rfl, Nat.zero_le _, rfl⟩

/-- The cold gate and the witnesses exit at once, frozen or not. -/
theorem cold_exit_now (hs : Small C P s) {l : List Nat} (hl : ColdDevices C s l) {bw bc : List Nat} {u : Nat}
    (hw : Standing C P bw bc u) :
    ∃ ap wap t, step C P s (.cold .exit ap wap) = some t ∧ t.clock = s.clock ∧
      ∀ a, t.bal a = 0 ∧ t.haven a = s.haven a + s.bal a := by
  have hm : (coldMsg C P s .exit).Fits :=
    ⟨by show 2 < 256 ^ 1; decide, hs.wallet, hs.coldNonce, by show 0 < 256 ^ 8; decide, hs.keyEpoch, hs.limits _, hs.cold _⟩
  obtain ⟨ap, ha⟩ := gate_of hm hl.nodup hl.gate hl.signs
  obtain ⟨wap, hv⟩ := witnessed_of hm bw hw.wits hw.signs
  exact ⟨ap, wap, cold_exit_with ha hv⟩

theorem rotMsg_fits (hs : Small C P s) (ks : Keys) : (rotMsg C P s ks).Fits :=
  ⟨by show 1 < 256 ^ 1; decide, hs.wallet, hs.keyEpoch, by show 0 < 256 ^ 8; decide, hs.keyEpoch,
    by show 0 < 256 ^ 32; decide, hs.keys _⟩

/-- They replace the devices at once, and the wallet spends again. -/
theorem cold_rotate_now (hs : Small C P s) {l : List Nat} (hl : ColdDevices C s l) {bw bc : List Nat} {u : Nat}
    (hw : Standing C P bw bc u) {ks : Keys} (hk : ks.ok = true) :
    ∃ ap wap t, step C P s (.rotate ks ap wap) = some t ∧ t.clock = s.clock ∧ t.keys = ks ∧ t.frozenUntil ≤ t.clock := by
  have hm := rotMsg_fits hs ks
  obtain ⟨ap, ha⟩ := gate_of hm hl.nodup hl.gate hl.signs
  obtain ⟨wap, hv⟩ := witnessed_of hm bw hw.wits hw.signs
  exact ⟨ap, wap, cold_rotate_with hk ha hv⟩

/-- With no witness at all the cold gate exits after the timelock. The clock authorities are needed. -/
theorem queued_exit (hs : Small C P s) {l : List Nat} (hl : ColdDevices C s l) (bc : List Nat)
    (hc : P.tClock + bc.length ≤ P.clocks.length)
    (hr : ∀ i g, P.clocks[i]? = some g → i ∉ bc → ∃ r, C.clockOk g (s.clock + P.timelock) r = true) :
    ∃ t, Runs C P s t ∧ t.clock = s.clock + P.timelock ∧ ∀ a, t.bal a = 0 ∧ t.haven a = s.haven a + s.bal a := by
  have hm : (queueMsg P s).Fits :=
    ⟨by show 6 < 256 ^ 1; decide, hs.wallet, hs.coldNonce, by show 0 < 256 ^ 8; decide, hs.keyEpoch,
      by show 0 < 256 ^ 32; decide, by show 0 < 256 ^ 32; decide⟩
  obtain ⟨ap, ha⟩ := gate_of hm hl.nodup hl.gate hl.signs
  obtain ⟨rels, ht⟩ := clocks_of bc hc hr
  exact queued_exit_with ha ht

/-- **Lose every device.** A poster asks, the guardians open, the timelock passes and the witnesses finish:
the wallet has the new devices and is not frozen. -/
theorem recovers (h : Inv P s) (hs : Small C P s) {bw bc : List Nat} (hw : Standing C P bw bc (s.clock + P.timelock))
    {i : Nat} (hg : Guardians C P s i) {ks : Keys} (hk : ks.ok = true) :
    ∃ t, Runs C P s t ∧ t.clock = s.clock + P.timelock ∧ t.keys = ks ∧ t.frozenUntil ≤ t.clock ∧ t.bal = s.bal := by
  obtain ⟨pk, hpk, sg⟩ := hg.poster
  have hi : i < s.seats.length := h.seated ▸ (List.getElem?_eq_some_iff.1 hpk).1
  have hx := List.getElem?_eq_getElem hi
  obtain ⟨rels, hrel⟩ := hg.release _ hx
  have hp : (postMsg C P (laneOf s.seats.length i s.seats[i].count) ks).Fits :=
    ⟨by show 5 < 256 ^ 1; decide, hs.wallet, hs.lanes i _ hx, by show 0 < 256 ^ 8; decide,
      by show 0 < 256 ^ 8; decide, by show 0 < 256 ^ 32; decide, hs.keys _⟩
  obtain ⟨sig, hsig⟩ := sg _ hp
  have ho : oneOk C P.posters (postMsg C P (laneOf s.seats.length i s.seats[i].count) ks) i sig :=
    ⟨hp, by simp only [signedBy, hpk, hsig]⟩
  obtain ⟨trels, ht⟩ := clocks_of bc hw.clocks hw.releases
  obtain ⟨wap, hv⟩ := witnessed_of (rotMsg_fits hs ks) bw hw.wits hw.signs
  exact recovers_with hi hk ho hrel ht hv

end Live

/-- **No state is a dead end.** From every state a run reaches, whatever freezes, vetoes and posts are in it,
and with up to `badWit` witnesses and `badClock` clock authorities silent or corrupt:

* devices that open the cold gate send everything to the haven at once, or replace the devices at once, after
  which the wallet is not frozen; a freeze does not delay them;
* with every device lost, a poster and the guardians give the wallet any new devices within the timelock,
  after which it is not frozen.

Both are within `freezeFor + timelock`. -/
theorem wallet_vault_live {C : Ctx} {P : Charter} {g s : St} (hg : Inv P g) (r : Runs C P g s) (hs : Small C P s)
    {badWit badClock : List Nat} (hw : Standing C P badWit badClock (s.clock + P.timelock)) :
    (∀ l, ColdDevices C s l →
      (∃ t, Runs C P s t ∧ t.clock ≤ s.clock + (P.freezeFor + P.timelock) ∧
        ∀ a, t.bal a = 0 ∧ t.haven a = s.haven a + s.bal a) ∧
      ∀ ks : Keys, ks.ok = true →
        ∃ t, Runs C P s t ∧ t.clock ≤ s.clock + (P.freezeFor + P.timelock) ∧ t.keys = ks ∧ t.frozenUntil ≤ t.clock) ∧
    (∀ i, Guardians C P s i → ∀ ks : Keys, ks.ok = true →
      ∃ t, Runs C P s t ∧ t.clock ≤ s.clock + (P.freezeFor + P.timelock) ∧ t.keys = ks ∧ t.frozenUntil ≤ t.clock ∧
        t.bal = s.bal) := by
  refine ⟨fun l hl => ⟨?_, fun ks hk => ?_⟩, fun i hi ks hk => ?_⟩
  · obtain ⟨ap, wap, t, e, hc, ha⟩ := cold_exit_now hs hl hw
    exact ⟨t, .call _ trivial e (.refl _), by omega, ha⟩
  · obtain ⟨ap, wap, t, e, hc, h1, h2⟩ := cold_rotate_now hs hl hw hk
    exact ⟨t, .call _ trivial e (.refl _), by omega, h1, h2⟩
  · obtain ⟨t, e, hc, h1, h2, h3⟩ := recovers (runs_inv r hg) hs hw hi hk
    exact ⟨t, e, by omega, h1, h2, h3⟩

/-! ## What an adversary can do to a recovery -/

/-- What ends the claim of seat `i`: a veto of it, another post there, new devices. -/
def Spares (i : Nat) (c : Call) : Prop :=
  (∀ j sig, c ≠ .vetoClaim i j sig) ∧ (∀ ks sig, c ≠ .post i ks sig) ∧ (∀ ks ap wap, c ≠ .rotate ks ap wap) ∧
    ∀ k wap, c ≠ .finish k wap

theorem claimAt_set_ne {l : List Seat} {i j : Nat} (h : i ≠ j) (x : Seat) : claimAt (l.set i x) j = claimAt l j := by
  unfold claimAt; rw [List.getElem?_set_ne h]

theorem claimAt_of_get {l : List Seat} {i n : Nat} {c : Option Claim} (h : l[i]? = some ⟨n, c⟩) : claimAt l i = c := by
  unfold claimAt; rw [h]; rfl

/-- **An open claim matures through anything but a veto of it.** Freezes, spends, posts at other seats, vetoes of other
claims, cold calls and clock steps leave it, and past its time whoever has the witnesses finishes it. -/
theorem open_claim_matures {C : Ctx} {P : Charter} {s t : St} {i : Nat} {c : Claim} {at_ : Nat}
    (hc : claimAt s.seats i = some c) (hr : c.ready = some at_) (r : RunsIn C P (Spares i) s t) :
    claimAt t.seats i = some c ∧ t.keyEpoch = s.keyEpoch ∧
      ∀ wap, at_ ≤ t.clock → c.keys.ok = true → witnessed C P (rotMsg C P s c.keys) wap →
        step C P t (.finish i wap) = some (rotated t c.keys) := by
  have key := r.keeps (I := fun u => claimAt u.seats i = some c ∧ u.keyEpoch = s.keyEpoch) (fun {u v k} hk e h => by
    obtain ⟨n1, n2, n3, n4⟩ := hk
    obtain ⟨h1, h2⟩ := h
    cases k with
    | rotate ks ap wap => exact absurd rfl (n3 ks ap wap)
    | finish k wap => exact absurd rfl (n4 k wap)
    | spend hot effs ap =>
      obtain ⟨-, -, w, -, hw, rfl⟩ := spend_parts e
      exact ⟨by show claimAt w.seats i = _; rw [hw.2.2.2.2.2.1]; exact h1, hw.2.2.1.trans h2⟩
    | pull a sp x =>
      have hw := untouched_pull e
      exact ⟨by rw [hw.2.2.2.2.2.1]; exact h1, hw.2.2.1.trans h2⟩
    | cold act ap wap =>
      simp only [step] at e
      split at e
      · cases act with
        | pay _ _ _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨h1, h2⟩
        | limits _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨h1, h2⟩
        | exit => cases e; exact ⟨h1, h2⟩
        | unfreeze => cases e; exact ⟨h1, h2⟩
      · cases e
    | freeze _ _ | tick _ _ | queueExit _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨h1, h2⟩
    | deposit _ _ => cases e; exact ⟨h1, h2⟩
    | vetoExit _ _ | runExit =>
      simp only [step] at e
      split at e
      · obtain ⟨-, rfl⟩ := of_guard e; exact ⟨h1, h2⟩
      · cases e
    | post j ks sig =>
      simp only [step] at e
      split at e
      · obtain ⟨-, rfl⟩ := of_guard e
        exact ⟨(claimAt_set_ne (fun q => n2 ks sig (by rw [q])) _).trans h1, h2⟩
      · cases e
    | openClaim j rels =>
      simp only [step] at e
      split at e
      · rename_i n d hd
        obtain ⟨⟨hn, -⟩, rfl⟩ := of_guard e
        refine ⟨(claimAt_set_ne (fun q => ?_) _).trans h1, h2⟩
        subst q
        rw [claimAt_of_get hd] at h1
        cases h1
        rw [hr] at hn; cases hn
      · cases e
    | vetoClaim j k sig =>
      simp only [step] at e
      split at e
      · obtain ⟨-, rfl⟩ := of_guard e
        exact ⟨(claimAt_set_ne (fun q => n1 k sig (by rw [q])) _).trans h1, h2⟩
      · cases e) ⟨hc, rfl⟩
  refine ⟨key.1, key.2, fun wap ha hk hw => ?_⟩
  have hm : rotMsg C P t c.keys = rotMsg C P s c.keys := by simp [rotMsg, key.2]
  obtain ⟨lane, ks, pa, rd⟩ := c
  simp only at hr hk hw hm
  subst hr
  simp only [step, key.1, ha, hk, hm, hw, and_self, ↓reduceIte]

/-- A list of numbers under `n`, each at most `b` times, is at most `n * b` long. -/
theorem length_of_counts (b : Nat) : ∀ (n : Nat) (l : List Nat), (∀ j ∈ l, j < n) → (∀ j, l.count j ≤ b) → l.length ≤ n * b
  | 0, l, h, _ => by
    cases l with
    | nil => simp
    | cons x l => exact absurd (h x List.mem_cons_self) (Nat.not_lt_zero _)
  | n + 1, l, h, hc => by
    have h1 := filter_split (fun i => i == n) l
    have h2 : (l.filter fun i => i == n).length ≤ b := by
      have := hc n; rwa [List.count_eq_countP, List.countP_eq_length_filter] at this
    have h3 := length_of_counts b n (l.filter fun i => !(i == n))
      (fun j hj => by
        obtain ⟨m, q⟩ := List.mem_filter.1 hj
        have := h j m
        have : j ≠ n := by simpa using q
        omega)
      (fun j => Nat.le_trans (List.filter_sublist.count_le j) (hc j))
    rw [Nat.succ_mul]
    omega

/-- **Vetoes run out.** Between two sets of devices there are at most `vetoes` for each device. So thieves with
every old device stop at most that many recoveries, and the next one matures by `open_claim_matures`. -/
theorem vetoes_bounded {C : Ctx} {P : Charter} {g s : St} (hg : Inv P g) (r : Runs C P g s) :
    s.vetoed.length ≤ s.keys.devices.length * P.vetoes ∧
      (s.vetoed.length = s.keys.devices.length * P.vetoes → ∀ i j sig, step C P s (.vetoClaim i j sig) = none) := by
  have h := runs_inv r hg
  have b := length_of_counts P.vetoes _ _ h.vetoers h.vetoed
  refine ⟨b, fun full i j sig => ?_⟩
  cases e : step C P s (.vetoClaim i j sig) with
  | none => rfl
  | some t =>
    have h' := step_inv e h
    have b' := length_of_counts P.vetoes _ _ h'.vetoers h'.vetoed
    simp only [step] at e
    split at e
    · obtain ⟨-, rfl⟩ := of_guard e
      simp only [List.length_cons] at b'
      omega
    · cases e

/-! ## Vetoes, and one keyset an epoch -/

/-- New devices, and the witnesses' approval, of a call that would bring them. -/
def rotationOf (s : St) : Call → Option (Keys × Approval)
  | .rotate ks _ wap => some (ks, wap)
  | .finish i wap => (claimAt s.seats i).map fun c => (c.keys, wap)
  | _ => none

/-- New devices come by a call that `tWit` witnesses signed, and it moves the key epoch. -/
theorem rotation_witnessed {C : Ctx} {P : Charter} {s t : St} {c : Call} (e : step C P s c = some t) {ks : Keys}
    {wap : Approval} (h : rotationOf s c = some (ks, wap)) :
    witnessed C P (rotMsg C P s ks) wap ∧ t.keys = ks ∧ t.keyEpoch = s.keyEpoch + 1 := by
  cases c with
  | rotate k ap w => cases h; obtain ⟨⟨-, -, hw⟩, rfl⟩ := of_guard e; exact ⟨hw, rfl, rfl⟩
  | finish i w =>
    simp only [step] at e
    split at e
    · rename_i hc
      simp only [rotationOf, hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨⟨-, -, hw⟩, rfl⟩ := of_guard e
      exact ⟨hw, rfl, rfl⟩
    · cases e
  | _ => cases h

/-- And by no other call. -/
theorem keys_only_by_rotation {C : Ctx} {P : Charter} {s t : St} {c : Call} (e : step C P s c = some t)
    (h : rotationOf s c = none) : t.keys = s.keys ∧ t.keyEpoch = s.keyEpoch := by
  cases c with
  | rotate k ap w => cases h
  | finish i w =>
    simp only [step] at e
    split at e
    · rename_i hc; simp [rotationOf, hc] at h
    · cases e
  | spend hot effs ap => obtain ⟨-, -, w, -, hw, rfl⟩ := spend_parts e; exact ⟨hw.1, hw.2.2.1⟩
  | pull a sp x => have hw := untouched_pull e; exact ⟨hw.1, hw.2.2.1⟩
  | cold act ap wap =>
    simp only [step] at e
    split at e
    · cases act with
      | pay _ _ _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨rfl, rfl⟩
      | limits _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨rfl, rfl⟩
      | exit => cases e; exact ⟨rfl, rfl⟩
      | unfreeze => cases e; exact ⟨rfl, rfl⟩
    · cases e
  | freeze _ _ | tick _ _ | queueExit _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨rfl, rfl⟩
  | deposit _ _ => cases e; exact ⟨rfl, rfl⟩
  | vetoExit _ _ | runExit | post _ _ _ | openClaim _ _ | vetoClaim _ _ _ =>
    simp only [step] at e
    split at e
    · obtain ⟨-, rfl⟩ := of_guard e; exact ⟨rfl, rfl⟩
    · cases e

/-- Two approvals by `t` of `n` have a signer in common outside any `bad` with `n + |bad| < 2 t`. -/
theorem common_signer {n t : Nat} {A B bad : List Nat} (hA : A.Nodup) (hB : B.Nodup) (iA : ∀ i ∈ A, i < n)
    (iB : ∀ i ∈ B, i < n) (tA : t ≤ A.length) (tB : t ≤ B.length) (hf : n + bad.length < 2 * t) :
    ∃ i, i ∈ A ∧ i ∈ B ∧ i ∉ bad := by
  refine Classical.byContradiction fun no => ?_
  have h1 := filter_split (fun i => B.contains i) A
  have h2 : (A.filter fun i => B.contains i).length ≤ bad.length :=
    List.Nodup.length_le_of_subset (hA.filter _) fun i hi => by
      obtain ⟨m, q⟩ := List.mem_filter.1 hi
      exact Classical.byContradiction fun nb => no ⟨i, m, List.contains_iff_mem.1 q, nb⟩
  have h3 : ((A.filter fun i => !B.contains i) ++ B).length ≤ (List.range n).length := by
    refine List.Nodup.length_le_of_subset (List.nodup_append.2 ⟨hA.filter _, hB, ?_⟩) fun i hi => ?_
    · intro a ha b hb q
      subst q
      have := (List.mem_filter.1 ha).2
      simp [hb] at this
    · rcases List.mem_append.1 hi with hi | hi
      · exact List.mem_range.2 (iA i (List.mem_filter.1 hi).1)
      · exact List.mem_range.2 (iB i hi)
  rw [List.length_append, List.length_range] at h3
  omega

/-- A signature in `wap` that verifies under the key of a witness outside `bad` on a message it did not sign. -/
def Forged (C : Ctx) (P : Charter) (Signed : Nat → AuthMsg → Prop) (bad : List Nat) (m : AuthMsg) (wap : Approval) : Prop :=
  ∃ p ∈ wap, p.1 ∉ bad ∧ ¬Signed p.1 m ∧ signedBy C.sv ⟨P.witnesses, 0, 0⟩ (encodeAuth m) p = true

theorem signed_or_forged {C : Ctx} {P : Charter} {Signed : Nat → AuthMsg → Prop} {bad : List Nat} {m : AuthMsg}
    {wap : Approval} (h : witnessed C P m wap) {i : Nat} (hi : i ∈ wap.map Prod.fst) (hb : i ∉ bad) :
    Signed i m ∨ Forged C P Signed bad m wap := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
  by_cases q : Signed p.1 m
  · exact .inl q
  · have := h.2
    simp only [quorum, Bool.and_eq_true, List.all_eq_true] at this
    exact .inr ⟨p, hp, hb, q, this.2 p hp⟩

theorem witnessed_places {C : Ctx} {P : Charter} {m : AuthMsg} {wap : Approval} (h : witnessed C P m wap) :
    P.tWit ≤ (wap.map Prod.fst).length ∧ (wap.map Prod.fst).Nodup ∧ ∀ i ∈ wap.map Prod.fst, i < P.witnesses.length := by
  obtain ⟨h1, h2, h3⟩ := quorum_sound h.2
  refine ⟨by rw [List.length_map]; exact h1, h2, fun i hi => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
  obtain ⟨pk, hpk, -⟩ := h3 p hp
  exact (List.getElem?_eq_some_iff.1 hpk).1

/-- **A veto cancels, and one epoch has one successor.**

1. A device's veto of an open claim, before its time, leaves nothing at that seat to finish and the devices as
   they were; and any claim that stands open there later in the epoch or after it was opened after the veto,
   with the whole timelock before it.
2. At two states of a wallet with one key epoch, on one ledger or on two that disagree, the calls that bring
   new devices, cold or by recovery, bring the same ones, when at most `bad` witnesses break the rule to sign
   one rotation an epoch and `n + |bad| < 2 tWit`. Otherwise a signature of an honest witness was forged, or
   two keysets have one digest. -/
theorem recovery_veto_and_uniqueness {C : Ctx} {P : Charter} :
    (∀ {s t : St} {i j : Nat} {sig : Bytes}, step C P s (.vetoClaim i j sig) = some t →
      (∃ c r, claimAt s.seats i = some c ∧ c.ready = some r ∧ s.clock < r) ∧ claimAt t.seats i = none ∧
        (∀ wap, step C P t (.finish i wap) = none) ∧ t.keys = s.keys ∧
        ∀ {u : St}, Runs C P t u → ∀ c r, claimAt u.seats i = some c → c.ready = some r → t.clock + P.timelock ≤ r) ∧
    (∀ {Signed : Nat → AuthMsg → Prop} {bad : List Nat}, P.witnesses.length + bad.length < 2 * P.tWit →
      (∀ i, i ∉ bad → ∀ m m', Signed i m → Signed i m' → m.op = 1 → m'.op = 1 → m.walletId = m'.walletId →
        m.keysetEpoch = m'.keysetEpoch → m = m') →
      ∀ {s₁ s₂ t₁ t₂ : St} {c₁ c₂ : Call} {k₁ k₂ : Keys} {w₁ w₂ : Approval}, s₁.keyEpoch = s₂.keyEpoch →
        step C P s₁ c₁ = some t₁ → rotationOf s₁ c₁ = some (k₁, w₁) →
        step C P s₂ c₂ = some t₂ → rotationOf s₂ c₂ = some (k₂, w₂) →
        t₁.keys = t₂.keys ∨ Forged C P Signed bad (rotMsg C P s₁ k₁) w₁ ∨ Forged C P Signed bad (rotMsg C P s₂ k₂) w₂ ∨
          (k₁ ≠ k₂ ∧ C.keysDigest k₁ = C.keysDigest k₂)) := by
  refine ⟨fun {s t i j sig} e => ?_, fun {Signed bad} hf honest {s₁ s₂ t₁ t₂ c₁ c₂ k₁ k₂ w₁ w₂} he e1 r1 e2 r2 => ?_⟩
  · simp only [step] at e
    split at e
    · rename_i n lane ks pa r hs
      obtain ⟨⟨hlt, -⟩, rfl⟩ := of_guard e
      have gone : claimAt (s.seats.set i ⟨n, none⟩) i = none := by
        unfold claimAt; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hs).1]; rfl
      refine ⟨⟨_, r, claimAt_of_get hs, rfl, hlt⟩, gone, fun wap => by simp only [step, gone], rfl, fun {u} run => ?_⟩
      have := run.keeps (I := fun v => s.clock ≤ v.clock ∧
          ∀ c r, claimAt v.seats i = some c → c.ready = some r → s.clock + P.timelock ≤ r) (fun {v w k} _ e h => by
        obtain ⟨h1, h2⟩ := h
        have cleared : ∀ l : List Seat, ∀ c r, claimAt (clearSeats l) i = some c → c.ready = some r → s.clock + P.timelock ≤ r :=
          fun l c r hc => by
            unfold claimAt clearSeats at hc
            rw [List.getElem?_map] at hc
            cases hl : l[i]? <;> rw [hl] at hc <;> cases hc
        have put : ∀ (k : Nat) (x : Seat), (∀ c r, x.claim = some c → c.ready = some r → s.clock + P.timelock ≤ r) →
            ∀ c r, claimAt (v.seats.set k x) i = some c → c.ready = some r → s.clock + P.timelock ≤ r := fun k x hx c r hc hr => by
          by_cases q : k = i
          · subst q
            by_cases hl : k < v.seats.length
            · unfold claimAt at hc; rw [List.getElem?_set_self hl] at hc; exact hx c r hc hr
            · rw [List.set_eq_of_length_le (by omega)] at hc; exact h2 c r hc hr
          · rw [claimAt_set_ne q] at hc; exact h2 c r hc hr
        cases k with
        | rotate _ _ _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨h1, cleared _⟩
        | finish _ _ =>
          simp only [step] at e
          split at e
          · obtain ⟨-, rfl⟩ := of_guard e; exact ⟨h1, cleared _⟩
          · cases e
        | spend hot effs ap =>
          obtain ⟨-, -, x, -, hx, rfl⟩ := spend_parts e
          exact ⟨by show s.clock ≤ x.clock; rw [hx.2.2.2.2.1]; exact h1,
            by show ∀ c r, claimAt x.seats i = some c → _; rw [hx.2.2.2.2.2.1]; exact h2⟩
        | pull a sp x =>
          have hx := untouched_pull e
          exact ⟨by rw [hx.2.2.2.2.1]; exact h1, by rw [hx.2.2.2.2.2.1]; exact h2⟩
        | cold act ap wap =>
          simp only [step] at e
          split at e
          · cases act with
            | pay _ _ _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨h1, h2⟩
            | limits _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨h1, h2⟩
            | exit => cases e; exact ⟨h1, h2⟩
            | unfreeze => cases e; exact ⟨h1, h2⟩
          · cases e
        | freeze _ _ | queueExit _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨h1, h2⟩
        | tick _ _ => obtain ⟨⟨ht, -⟩, rfl⟩ := of_guard e; exact ⟨Nat.le_trans h1 ht, h2⟩
        | deposit _ _ => cases e; exact ⟨h1, h2⟩
        | vetoExit _ _ | runExit =>
          simp only [step] at e
          split at e
          · obtain ⟨-, rfl⟩ := of_guard e; exact ⟨h1, h2⟩
          · cases e
        | post k ks sig =>
          simp only [step] at e
          split at e
          · obtain ⟨-, rfl⟩ := of_guard e
            exact ⟨h1, put _ _ fun c r hc hr => by cases hc; cases hr⟩
          · cases e
        | openClaim k rels =>
          simp only [step] at e
          split at e
          · obtain ⟨-, rfl⟩ := of_guard e
            exact ⟨h1, put _ _ fun c r hc hr => by cases hc; cases hr; exact Nat.add_le_add_right h1 _⟩
          · cases e
        | vetoClaim k j sig =>
          simp only [step] at e
          split at e
          · obtain ⟨-, rfl⟩ := of_guard e
            exact ⟨h1, put _ _ fun c r hc _ => by cases hc⟩
          · cases e) ⟨Nat.le_refl _, fun c r hc _ => by rw [gone] at hc; cases hc⟩
      exact this.2
    · cases e
  · obtain ⟨g1, q1, -⟩ := rotation_witnessed e1 r1
    obtain ⟨g2, q2, -⟩ := rotation_witnessed e2 r2
    obtain ⟨a1, a2, a3⟩ := witnessed_places g1
    obtain ⟨b1, b2, b3⟩ := witnessed_places g2
    obtain ⟨i, iA, iB, ib⟩ := common_signer a2 b2 a3 b3 a1 b1 hf
    rcases signed_or_forged (Signed := Signed) g1 iA ib with s1 | f1
    · rcases signed_or_forged (Signed := Signed) g2 iB ib with s2 | f2
      · have hm := honest i ib _ _ s1 s2 rfl rfl rfl he
        have hd : C.keysDigest k₁ = C.keysDigest k₂ := congrArg AuthMsg.callDigest hm
        by_cases k : k₁ = k₂
        · exact .inl (by rw [q1, q2, k])
        · exact .inr (.inr (.inr ⟨k, hd⟩))
      · exact .inr (.inr (.inl f2))
    · exact .inr (.inl f1)

/-! ## The clock, and replay -/

/-- **The clock is not ahead of time.** A clock step to `t` shows a release of `t` by an authority outside any
`bad` with fewer than `tClock` members. An honest one releases `t` no earlier than `t`. -/
theorem clock_honest {C : Ctx} {P : Charter} {s t : St} {at_ : Nat} {rels : List (Nat × Release)}
    (e : step C P s (.tick at_ rels) = some t) {bad : List Nat} (hf : bad.length < P.tClock) :
    ∃ i g r, i ∉ bad ∧ P.clocks[i]? = some g ∧ (i, r) ∈ rels ∧ C.clockOk g at_ r = true := by
  obtain ⟨⟨-, h⟩, -⟩ := of_guard e
  unfold clocksSay at h
  have : ∃ i ∈ (List.range P.clocks.length).filter (releasedBy C.clockOk P.clocks at_ rels), i ∉ bad :=
    Classical.byContradiction fun no => by
      have := List.Nodup.length_le_of_subset (nodup_range_filter P.clocks.length (releasedBy C.clockOk P.clocks at_ rels))
        fun i hi => Classical.byContradiction fun nb => no ⟨i, hi, nb⟩
      omega
  obtain ⟨i, hi, hb⟩ := this
  have hr := (List.mem_filter.1 hi).2
  unfold releasedBy at hr
  split at hr
  · rename_i g hg
    obtain ⟨⟨k, r⟩, hm, hk⟩ := List.any_eq_true.1 hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    exact ⟨i, g, r, hb, hg, hk.1 ▸ hm, hk.2⟩
  · cases hr

theorem step_nonces {C : Ctx} {P : Charter} {s t : St} {c : Call} (e : step C P s c = some t) :
    s.nonce ≤ t.nonce ∧ s.coldNonce ≤ t.coldNonce := by
  cases c with
  | spend hot effs ap =>
    obtain ⟨-, -, w, -, hw, rfl⟩ := spend_parts e
    exact ⟨Nat.le_succ _, Nat.le_of_eq hw.2.2.2.1.symm⟩
  | pull a sp x =>
    have hw := untouched_pull e
    exact ⟨Nat.le_of_eq hw.2.2.2.2.2.2.2.2.2.2.2.2.2.symm, Nat.le_of_eq hw.2.2.2.1.symm⟩
  | cold act ap wap =>
    simp only [step] at e
    split at e
    · cases act with
      | pay _ _ _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
      | limits _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
      | exit => cases e; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
      | unfreeze => cases e; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
    · cases e
  | queueExit _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
  | rotate _ _ _ | freeze _ _ | tick _ _ => obtain ⟨-, rfl⟩ := of_guard e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | deposit _ _ => cases e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | runExit =>
    simp only [step] at e
    split at e
    · obtain ⟨-, rfl⟩ := of_guard e; exact ⟨Nat.le_refl _, Nat.le_succ _⟩
    · cases e
  | vetoExit _ _ | post _ _ _ | openClaim _ _ | vetoClaim _ _ _ | finish _ _ =>
    simp only [step] at e
    split at e
    · obtain ⟨-, rfl⟩ := of_guard e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · cases e

/-- **An approval of a spend is used once**: the bytes signed for an accepted spend are signed for no spend that
is accepted later. -/
theorem spend_never_replayed {C : Ctx} {P : Charter} {s t u v : St} {hot hot' : Bool} {effs effs' : List Effect}
    {ap ap' : Approval} (h₁ : step C P s (.spend hot effs ap) = some t) (r : Runs C P t u)
    (h₂ : step C P u (.spend hot' effs' ap') = some v) :
    encodeAuth (spendMsg C P u hot' effs') ≠ encodeAuth (spendMsg C P s hot effs) := fun q => by
  obtain ⟨-, g1, w, -, -, rfl⟩ := spend_parts h₁
  obtain ⟨-, g2, -⟩ := spend_parts h₂
  have hn := congrArg AuthMsg.nonce (encodeAuth_inj g2.1 g1.1 q)
  have hm : s.nonce + 1 ≤ u.nonce :=
    r.keeps (I := fun x => s.nonce + 1 ≤ x.nonce) (fun _ e i => Nat.le_trans i (step_nonces e).1) (Nat.le_refl _)
  simp only [spendMsg] at hn
  omega

/-! ## One wallet, run -/

/-- A check without security: a signature is the key and the message; a release names its authority and lane. -/
def toyC : Ctx where
  sv := fun pk m σ => σ == pk ++ m
  limitsDigest := fun _ => 1
  effectsDigest := fun _ l => l.length
  keysDigest := fun k => k.devices.length % 256
  coldDigest := fun _ => 3
  relOk := fun g lane r => r.member == g.member && r.index == lane
  clockOk := fun g t r => r.member == g.member && r.index == t

def key (n : Nat) : Bytes := [UInt8.ofNat n]
def auth (n : Nat) : GuardianRec := ⟨n, 1, 1, 8, 0⟩
def rel (n lane : Nat) : Nat × Release := (n % 10, ⟨n, [], 0, lane, []⟩)
def ofN (k n : Nat) : Formula := .thr k ((List.range n).map .guardian)

/-- Two assets, four witnesses of whom three sign, two guardians of three, one veto a device. -/
def toyP : Charter where
  walletId := 7
  assets := 2
  window := 100
  freezeFor := 50
  timelock := 200
  vetoes := 1
  witnesses := [key 40, key 41, key 42, key 43]
  tWit := 3
  clocks := [auth 50, auth 51, auth 52]
  tClock := 2
  guardians := [auth 60, auth 61, auth 62]
  recovery := ofN 2 3
  posters := [key 70, key 71]

def toyKeys (a b c : Nat) : Keys := ⟨[key a, key b, key c], ofN 1 3, ofN 2 3, ofN 2 3⟩
def toyLimits : Limits := ⟨fun _ => 100, fun _ => 10, fun to => to == 5⟩
def toy : St := genesis toyP (toyKeys 1 2 3) toyLimits (fun _ => 1000) 0

theorem toy_inv : Inv toyP toy := genesis_inv (by decide) (by decide) _ _

/-- The approval of the keys `ks` at the places `at_`. -/
def signAt (ks : List Bytes) (m : AuthMsg) (at_ : List Nat) : Approval :=
  at_.map fun i => (i, (ks[i]?.getD []) ++ encodeAuth m)

/-- This example verifier allows the one authorization in hand. -/
def onlyMessage (m : AuthMsg) : Ctx :=
  { toyC with sv := fun pk msg sig => msg == encodeAuth m && toyC.sv pk msg sig }

/-- Even if no key signs every fitting message, two devices and three witnesses
can empty the wallet into its haven with the exit approvals alone. -/
#tooth tooth_one_exit_message :
    let m := coldMsg toyC toyP toy .exit
    let C := onlyMessage m
    let ap := signAt toy.keys.devices m [0, 2]
    let wap := signAt toyP.witnesses m [0, 1, 3]
    (∀ pk, ¬ Signs C pk) ∧
      (∃ t, step C toyP toy (.cold .exit ap wap) = some t ∧ t.clock = toy.clock ∧
        ∀ a, t.bal a = 0 ∧ t.haven a = toy.haven a + toy.bal a) := by
  intro m C ap wap
  constructor
  · intro pk sg
    obtain ⟨sig, ok⟩ := sg (queueMsg toyP toy) (by decide)
    change ((encodeAuth (queueMsg toyP toy) == encodeAuth m) &&
      toyC.sv pk (encodeAuth (queueMsg toyP toy)) sig) = true at ok
    have same : encodeAuth (queueMsg toyP toy) = encodeAuth m := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
    exact absurd same (by show encodeAuth (queueMsg toyP toy) ≠ encodeAuth (coldMsg toyC toyP toy .exit); decide)
  · exact cold_exit_with (by decide) (by decide)

#assert_std_axioms cold_exit_with cold_rotate_with queued_exit_with recovers_with tooth_one_exit_message

def toySpend (s : St) (hot : Bool) (l : List Effect) (at_ : List Nat) : Call :=
  .spend hot l (signAt s.keys.devices (spendMsg toyC toyP s hot l) at_)

def look (s : Option St) : Option (Nat × Nat × Nat) := s.map fun s => (s.bal 0, live 0 s.grants, s.keyEpoch)

/-- One device spends 10 to the pinned place, not 11 and not elsewhere; two spend to the cap, allowances counted. -/
theorem toy_spends :
    look (step toyC toyP toy (toySpend toy true [.transfer 0 5 10] [1])) = some (990, 0, 0) ∧
    look (step toyC toyP toy (toySpend toy true [.transfer 0 5 11] [1])) = none ∧
    look (step toyC toyP toy (toySpend toy true [.transfer 0 6 10] [1])) = none ∧
    look (step toyC toyP toy (toySpend toy false [.approve 0 9 60, .transfer 0 6 40] [0, 2])) = some (960, 60, 0) ∧
    look (step toyC toyP toy (toySpend toy false [.approve 0 9 60, .transfer 0 6 41] [0, 2])) = none ∧
    look (step toyC toyP toy (toySpend toy false [.approve 0 9 (2 ^ 256 - 1)] [0, 1, 2])) = none ∧
    look (step toyC toyP toy (toySpend toy false [.transfer 0 6 40] [0, 0])) = none := by decide

/-- Calls in order, each made from the state it meets. -/
def runToy (s : St) : List (St → Call) → Option St
  | [] => some s
  | c :: l => match step toyC toyP s (c s) with
    | some t => runToy t l
    | none => none

def freezeBy (j : Nat) (s : St) : Call := .freeze j ((s.keys.devices[j]?.getD []) ++ encodeAuth (freezeMsg toyP s))
def tickTo (t : Nat) (_ : St) : Call := .tick t [rel 50 t, rel 52 t]
def postBy (i : Nat) (ks : Keys) (s : St) : Call :=
  .post i ks ((toyP.posters[i]?.getD []) ++
    encodeAuth (postMsg toyC toyP (laneOf s.seats.length i ((s.seats[i]?.map (·.count)).getD 0)) ks))
def openAt (i lane : Nat) (_ : St) : Call := .openClaim i [rel 60 lane, rel 62 lane]
def vetoBy (i lane j : Nat) (s : St) : Call := .vetoClaim i j ((s.keys.devices[j]?.getD []) ++ encodeAuth (vetoMsg toyP s lane))
def finishBy (i : Nat) (ks : Keys) (at_ : List Nat) (s : St) : Call :=
  .finish i (signAt toyP.witnesses (rotMsg toyC toyP s ks) at_)

/-- Frozen, then recovered on seat 1 with one witness and one clock authority silent. A surviving device vetoes the first
request; it has one veto, so the second matures. Before its time, or with two witnesses, it does not. -/
theorem toy_recovers :
    look (runToy toy [freezeBy 0, postBy 1 (toyKeys 4 5 6), openAt 1 1, tickTo 200, finishBy 1 (toyKeys 4 5 6) [0, 1, 3]]) =
      some (1000, 0, 1) ∧
    look (runToy toy [freezeBy 0, postBy 1 (toyKeys 4 5 6), openAt 1 1, tickTo 199, finishBy 1 (toyKeys 4 5 6) [0, 1, 3]]) =
      none ∧
    look (runToy toy [postBy 1 (toyKeys 4 5 6), openAt 1 1, tickTo 200, finishBy 1 (toyKeys 4 5 6) [0, 1]]) = none ∧
    look (runToy toy [postBy 1 (toyKeys 4 5 6), openAt 1 1, vetoBy 1 1 0, tickTo 200, finishBy 1 (toyKeys 4 5 6) [0, 1, 3]]) =
      none ∧
    look (runToy toy [postBy 1 (toyKeys 4 5 6), openAt 1 1, vetoBy 1 1 0, postBy 1 (toyKeys 4 5 6), openAt 1 3, vetoBy 1 3 0]) =
      none ∧
    look (runToy toy [postBy 1 (toyKeys 4 5 6), openAt 1 1, vetoBy 1 1 0, postBy 1 (toyKeys 4 5 6), openAt 1 3, tickTo 200,
      finishBy 1 (toyKeys 4 5 6) [0, 1, 3]]) = some (1000, 0, 1) := by decide

/-- The assumptions of `wallet_vault_live` hold of this wallet, so it says something of it. -/
theorem toy_live : ∃ t, Runs toyC toyP toy t ∧ t.keys = toyKeys 4 5 6 ∧ t.frozenUntil ≤ t.clock := by
  have sg : ∀ pk, Signs toyC pk := fun pk m _ => ⟨pk ++ encodeAuth m, by simp [toyC]⟩
  have small : Small toyC toyP toy :=
    { wallet := by decide, keyEpoch := by decide, coldNonce := by decide, limits := fun _ => by show 1 < _; decide,
      keys := fun k => ?_, cold := fun _ => by show 3 < _; decide, lanes := ?_ }
  · have hw : Standing toyC toyP [2] [1] (toy.clock + toyP.timelock) :=
      ⟨by decide, fun _ pk _ _ => sg pk, by decide,
        fun i g _ _ => ⟨⟨g.member, [], 0, 200, []⟩, by simp [toyC, toy, genesis, toyP]⟩⟩
    obtain ⟨t, r, -, h1, h2, -⟩ := (wallet_vault_live toy_inv (.refl _) small hw).2 0
      ⟨⟨_, rfl, sg _⟩, fun x hx => by cases hx; exact ⟨[rel 60 0, rel 62 0], by decide⟩⟩ (toyKeys 4 5 6) (by decide)
    exact ⟨t, r, h1, h2⟩
  · exact Nat.lt_trans (Nat.mod_lt k.devices.length (by decide : 0 < 256)) (by decide)
  · intro i x hx
    match i, hx with
    | 0, hx | 1, hx => cases hx; decide
    | _ + 2, hx => cases hx

/-! ## Tickets staged ahead of their block

The machine of `wallet-authority::prestaged`. The devices sign an envelope long before it is used: a key
`kLate`, the public half `lateAuthPk` of a one-time key, and bounds on what may be done. A ticket commits to the
envelope. A watcher that is always online holds a one-time key and the key `kTicket` of the envelope's
ciphertext; when the ticket's block `B_0` arrives it seals `kTicket` to that slot's committee. One slot later
the trader posts a blob in the inbox of `B_1`: the effects it wants, under `kLate`, signed with the one-time
key behind `lateAuthPk`. When the committee has released the slot's key, the next block opens everything and
runs the effects under the bounds and under the wallet's floor.

The watcher reads the envelope, since `kTicket` opens it, and so it reads `kLate`. What it lacks is the secret
behind `lateAuthPk`. `prestaged_watcher_compromise_safe` is stated for an inbox whose blobs may all open under
`kLate`; `late_signature_is_what_stops_the_watcher` is the same ticket with the signature check removed, and
there the watcher's blob runs. -/

/-- What a late intent may do (`wallet-authority::prestaged::IntentBounds`). -/
structure IntentBounds where
  allowedTarget : Nat → Bool
  allowedAsset : Nat → Bool
  maxSpendDelta : Nat
  allowApprovals : Bool
  expiresSlot : Nat

/-- What a list of effects sends or lets be taken. -/
def spendDelta : List Effect → Nat
  | [] => 0
  | .transfer _ _ x :: l => x + spendDelta l
  | .approve _ _ x :: l => x + spendDelta l
  | .draw _ _ x :: l => x + spendDelta l
  | .revoke _ _ :: l => spendDelta l
  | .unparsed _ :: l => spendDelta l

/-- An effect the bounds allow. One the decoder could not read is never allowed. -/
def IntentBounds.allowsEffect (b : IntentBounds) : Effect → Bool
  | .transfer a to _ => b.allowedAsset a && b.allowedTarget to
  | .approve a sp _ => b.allowApprovals && b.allowedAsset a && b.allowedTarget sp
  | .revoke _ _ => true
  | .draw a sp _ => b.allowedAsset a && b.allowedTarget sp
  | .unparsed _ => false

def IntentBounds.check (b : IntentBounds) (effs : List Effect) : Bool :=
  effs.all b.allowsEffect && decide (spendDelta effs ≤ b.maxSpendDelta)

/-- What is on the chain before `B_0` (`PreStagedTicket`). -/
structure PreStagedTicket where
  ticketId : Nat
  walletId : Nat
  maxGas : Nat
  otsPk : Bytes
  comEnv : Nat

/-- What `comEnv` commits to (`TicketEnvelope`). -/
structure TicketEnvelope where
  ticketId : Nat
  hot : Bool
  /-- Hides the late intent until the slot's key is out. The watcher can read it. -/
  kLate : Bytes
  /-- The one-time key a late intent is signed under. Its secret is the trader's and never the watcher's. -/
  lateAuthPk : Bytes
  bounds : IntentBounds
  approval : Approval

/-- The watcher's statement at `B_0`, under the ticket's one-time key (`SpentTicketEtx`). -/
structure SpentTicketEtx where
  ticketId : Nat
  b0Slot : Nat
  b0Hash : Nat
  encapsulatedKTicket : Bytes
  otsSig : Bytes
  deriving DecidableEq

/-- The primitives of a ticket, as `Ctx` has the wallet's. -/
structure TicketCtx where
  envDigest : Nat → Bytes → Bool → Bytes → Bytes → IntentBounds → Nat
  comEnv : Nat → Nat → Nat → Bytes → TicketEnvelope → Nat
  slotUnwrap : Bytes → Option Bytes
  sidecarOpen : Bytes → Nat → Bytes → Option TicketEnvelope
  /-- A blob opened under `kLate`: the effects it asks for and the signature it carries. -/
  lateOpen : Bytes → Nat → Bytes → Option (List Effect × Bytes)
  /-- That signature checked under the envelope's `lateAuthPk`, for this ticket and these effects. -/
  lateVerify : Bytes → Nat → List Effect → Bytes → Bool
  otsVerify : Bytes → Bytes → Bytes → Bool
  etxBytes : SpentTicketEtx → Bytes

/-- What the devices sign for an envelope: operation 8, with the ticket's number where a spend has its nonce. -/
def envelopeMsg (C : Ctx) (TC : TicketCtx) (P : Charter) (s : St) (ticketId maxGas : Nat)
    (otsPk : Bytes) (env : TicketEnvelope) : AuthMsg :=
  ⟨8, P.walletId, ticketId, s.freezeEpoch, s.keyEpoch, C.limitsDigest s.limits,
    TC.envDigest maxGas otsPk env.hot env.kLate env.lateAuthPk env.bounds⟩

inductive VoidReason where
  | missedAdjacentSlot
  | etxUnseen
  | watcherEquivocated
  | recoveryExpired
  deriving DecidableEq, Repr

inductive TicketOutcome where
  | voidRefunded (reason : VoidReason)
  | noOpClean
  | rejectedInvalidEncapsulation
  | rejectedInvalidSidecar
  | rejectedCommitmentMismatch
  | rejectedExpired
  | rejectedWalletPolicy
  | rejectedBounds
  | executed (effs : List Effect)

/-- Two different statements that verify under the ticket's one-time key. -/
def watcherEquivocates (TC : TicketCtx) (t : PreStagedTicket) (e₁ e₂ : SpentTicketEtx) : Prop :=
  e₁.ticketId = t.ticketId ∧ e₂.ticketId = t.ticketId ∧
    TC.etxBytes e₁ ≠ TC.etxBytes e₂ ∧
    TC.otsVerify t.otsPk (TC.etxBytes e₁) e₁.otsSig = true ∧
    TC.otsVerify t.otsPk (TC.etxBytes e₂) e₂.otsSig = true

instance (TC : TicketCtx) (t : PreStagedTicket) (e₁ e₂ : SpentTicketEtx) :
    Decidable (watcherEquivocates TC t e₁ e₂) := by
  unfold watcherEquivocates; exact inferInstance

/-- Two statements void the ticket, and touch nothing, while the block after `B_0` has not committed its inbox.
Once it has, the evidence does nothing: whoever holds the one-time key could otherwise read what the released
key opens and then take the ticket back. -/
def slashWatcher (TC : TicketCtx) (t : PreStagedTicket) (e₁ e₂ : SpentTicketEtx) (inboxCommitted : Bool)
    (s : St) : Option (TicketOutcome × St) :=
  if inboxCommitted = false ∧ watcherEquivocates TC t e₁ e₂ then some (.voidRefunded .watcherEquivocated, s)
  else none

/-- What a blob asks for under an envelope: it opens under `kLate` and its signature verifies under
`lateAuthPk`. -/
def lateIntent (TC : TicketCtx) (env : TicketEnvelope) (ticketId : Nat) (blob : Bytes) : Option (List Effect) :=
  match TC.lateOpen env.kLate ticketId blob with
  | some (effs, sig) => if TC.lateVerify env.lateAuthPk ticketId effs sig = true then some effs else none
  | none => none

theorem lateIntent_some {TC : TicketCtx} {env : TicketEnvelope} {ticketId : Nat} {blob : Bytes}
    {effs : List Effect} (h : lateIntent TC env ticketId blob = some effs) :
    ∃ sig, TC.lateOpen env.kLate ticketId blob = some (effs, sig) ∧
      TC.lateVerify env.lateAuthPk ticketId effs sig = true := by
  unfold lateIntent at h
  split at h
  · rename_i e sig ho
    split at h
    · rename_i hv
      cases h
      exact ⟨sig, ho, hv⟩
    · cases h
  · cases h

/-- The first blob of a committed inbox that is a late intent of the envelope. -/
def openInbox (TC : TicketCtx) (env : TicketEnvelope) (ticketId : Nat) : List Bytes → Option (List Effect)
  | [] => none
  | blob :: rest =>
    match lateIntent TC env ticketId blob with
    | some effs => some effs
    | none => openInbox TC env ticketId rest

theorem openInbox_some_mem {TC : TicketCtx} {env : TicketEnvelope} {ticketId : Nat} :
    ∀ {inbox : List Bytes} {effs : List Effect},
      openInbox TC env ticketId inbox = some effs →
      ∃ blob ∈ inbox, lateIntent TC env ticketId blob = some effs
  | [], _, h => by cases h
  | blob :: rest, effs, h => by
    simp only [openInbox] at h
    cases ho : lateIntent TC env ticketId blob with
    | some e =>
      rw [ho] at h
      cases h
      exact ⟨blob, List.mem_cons_self, ho⟩
    | none =>
      rw [ho] at h
      obtain ⟨b, hb, hopen⟩ := openInbox_some_mem h
      exact ⟨b, List.mem_cons_of_mem _ hb, hopen⟩

theorem openInbox_none_of_all_none {TC : TicketCtx} {env : TicketEnvelope} {ticketId : Nat} :
    ∀ {inbox : List Bytes}, (∀ blob ∈ inbox, lateIntent TC env ticketId blob = none) →
      openInbox TC env ticketId inbox = none
  | [], _ => rfl
  | blob :: rest, h => by
    simp only [openInbox, h blob List.mem_cons_self]
    exact openInbox_none_of_all_none fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- Up to the envelope: the block after `B_0` is in the next slot, the committee saw the watcher's statement,
the key unwraps, the ciphertext opens, and what opens is what the ticket committed to. -/
def openEnvelope (TC : TicketCtx) (t : PreStagedTicket) (etx : SpentTicketEtx) (b1Slot : Nat) (etxSeen : Bool)
    (cSidecar : Bytes) : Except TicketOutcome TicketEnvelope :=
  if b1Slot ≠ etx.b0Slot + 1 then .error (.voidRefunded .missedAdjacentSlot)
  else if etxSeen = false then .error (.voidRefunded .etxUnseen)
  else
    match TC.slotUnwrap etx.encapsulatedKTicket with
    | none => .error .rejectedInvalidEncapsulation
    | some kTicket =>
      match TC.sidecarOpen kTicket t.ticketId cSidecar with
      | none => .error .rejectedInvalidSidecar
      | some env =>
        if env.ticketId ≠ t.ticketId ∨ TC.comEnv t.ticketId t.walletId t.maxGas t.otsPk env ≠ t.comEnv then
          .error .rejectedCommitmentMismatch
        else .ok env

/-- From the envelope on: the devices' approval under the keys of now, the inbox, the bounds, the floor. -/
def settleIntent (C : Ctx) (TC : TicketCtx) (P : Charter) (s : St) (t : PreStagedTicket) (env : TicketEnvelope)
    (inbox : List Bytes) : TicketOutcome × St :=
  if s.frozenUntil ≤ s.clock ∧
      gateOk C s.keys.devices (s.keys.spendGate env.hot) (envelopeMsg C TC P s t.ticketId t.maxGas t.otsPk env)
        env.approval then
    match openInbox TC env t.ticketId inbox with
    | none => (.noOpClean, s)
    | some effs =>
      if env.bounds.check effs = true then
        match applyEffects P env.hot s effs with
        | none => (.rejectedWalletPolicy, s)
        | some u => (.executed effs, { u with nonce := s.nonce + 1 })
      else (.rejectedBounds, s)
  else (.rejectedWalletPolicy, s)

/-- What a ticket does at the top of the block in slot `execSlot`. -/
def resolveTicket (C : Ctx) (TC : TicketCtx) (P : Charter) (s : St) (t : PreStagedTicket)
    (etx : SpentTicketEtx) (b1Slot : Nat) (etxSeen : Bool) (cSidecar : Bytes)
    (inbox : List Bytes) (execSlot : Nat) : TicketOutcome × St :=
  match openEnvelope TC t etx b1Slot etxSeen cSidecar with
  | .error o => (o, s)
  | .ok env => if env.bounds.expiresSlot < execSlot then (.rejectedExpired, s) else settleIntent C TC P s t env inbox

theorem openEnvelope_ok {TC : TicketCtx} {t : PreStagedTicket} {etx : SpentTicketEtx} {b1Slot : Nat}
    {etxSeen : Bool} {cSidecar : Bytes} {env : TicketEnvelope}
    (h : openEnvelope TC t etx b1Slot etxSeen cSidecar = .ok env) :
    b1Slot = etx.b0Slot + 1 ∧ etxSeen = true ∧
      ∃ kTicket, TC.slotUnwrap etx.encapsulatedKTicket = some kTicket ∧
        TC.sidecarOpen kTicket t.ticketId cSidecar = some env ∧ env.ticketId = t.ticketId ∧
        TC.comEnv t.ticketId t.walletId t.maxGas t.otsPk env = t.comEnv := by
  unfold openEnvelope at h
  split at h
  · cases h
  · rename_i hslot
    split at h
    · cases h
    · rename_i hseen
      split at h
      · cases h
      · rename_i kTicket hu
        split at h
        · cases h
        · rename_i env' ho
          split at h
          · cases h
          · rename_i hc
            cases h
            exact ⟨Classical.byContradiction hslot, by cases etxSeen <;> simp_all, kTicket, hu, ho,
              Classical.byContradiction fun q => hc (.inl q), Classical.byContradiction fun q => hc (.inr q)⟩

theorem openEnvelope_not_executed {TC : TicketCtx} {t : PreStagedTicket} {etx : SpentTicketEtx} {b1Slot : Nat}
    {etxSeen : Bool} {cSidecar : Bytes} {effs : List Effect} :
    openEnvelope TC t etx b1Slot etxSeen cSidecar ≠ .error (.executed effs) := by
  intro h
  unfold openEnvelope at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h

theorem settleIntent_inv {C : Ctx} {TC : TicketCtx} {P : Charter} {s : St} (h : Inv P s) (t : PreStagedTicket)
    (env : TicketEnvelope) (inbox : List Bytes) :
    Inv P (settleIntent C TC P s t env inbox).2 ∧
      ((∀ effs, (settleIntent C TC P s t env inbox).1 ≠ .executed effs) → (settleIntent C TC P s t env inbox).2 = s) := by
  unfold settleIntent
  split
  · split
    · exact ⟨h, fun _ => rfl⟩
    · split
      · split
        · exact ⟨h, fun _ => rfl⟩
        · rename_i u he
          have hu : Inv P u := inv_effects _ h he
          exact ⟨{ hu with }, fun hn => absurd rfl (hn _)⟩
      · exact ⟨h, fun _ => rfl⟩
  · exact ⟨h, fun _ => rfl⟩

/-- What a run of effects by `settleIntent` had to pass. -/
theorem settleIntent_executed {C : Ctx} {TC : TicketCtx} {P : Charter} {s s' : St} {t : PreStagedTicket}
    {env : TicketEnvelope} {inbox : List Bytes} {effs : List Effect}
    (hx : settleIntent C TC P s t env inbox = (.executed effs, s')) :
    s.frozenUntil ≤ s.clock ∧
      gateOk C s.keys.devices (s.keys.spendGate env.hot) (envelopeMsg C TC P s t.ticketId t.maxGas t.otsPk env)
        env.approval ∧
      (∃ blob ∈ inbox, lateIntent TC env t.ticketId blob = some effs) ∧
      env.bounds.check effs = true ∧
      ∃ u, applyEffects P env.hot s effs = some u ∧ s' = { u with nonce := s.nonce + 1 } := by
  unfold settleIntent at hx
  split at hx
  · rename_i hg
    split at hx
    · cases hx
    · rename_i effs' hin
      split at hx
      · rename_i hb
        split at hx
        · cases hx
        · rename_i u ha
          cases hx
          exact ⟨hg.1, hg.2, openInbox_some_mem hin, hb, u, ha, rfl⟩
      · cases hx
  · cases hx

/-- A ticket leaves the wallet as its floor has it, and leaves it untouched unless it ran effects. -/
theorem resolveTicket_inv {C : Ctx} {TC : TicketCtx} {P : Charter} {s : St} (h : Inv P s)
    (t : PreStagedTicket) (etx : SpentTicketEtx) (b1Slot : Nat) (etxSeen : Bool)
    (cSidecar : Bytes) (inbox : List Bytes) (execSlot : Nat) :
    Inv P (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar inbox execSlot).2 ∧
      ((∀ effs, (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar inbox execSlot).1 ≠ .executed effs) →
        (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar inbox execSlot).2 = s) := by
  unfold resolveTicket
  split
  · exact ⟨h, fun _ => rfl⟩
  · split
    · exact ⟨h, fun _ => rfl⟩
    · exact settleIntent_inv h t _ inbox

/-- What a ticket that ran effects had to pass: an envelope the ticket committed to, the devices' approval of
it, a blob of the committed inbox that opens under its `kLate` and is signed under its `lateAuthPk`, its
bounds, and the wallet's own check of the effects. -/
theorem resolveTicket_executed_witness {C : Ctx} {TC : TicketCtx} {P : Charter} {s s' : St}
    {t : PreStagedTicket} {etx : SpentTicketEtx} {b1Slot : Nat} {etxSeen : Bool}
    {cSidecar : Bytes} {inbox : List Bytes} {execSlot : Nat} {effs : List Effect}
    (hx : resolveTicket C TC P s t etx b1Slot etxSeen cSidecar inbox execSlot = (.executed effs, s')) :
    b1Slot = etx.b0Slot + 1 ∧ etxSeen = true ∧
      ∃ kTicket env u,
        TC.slotUnwrap etx.encapsulatedKTicket = some kTicket ∧
        TC.sidecarOpen kTicket t.ticketId cSidecar = some env ∧
        env.ticketId = t.ticketId ∧
        TC.comEnv t.ticketId t.walletId t.maxGas t.otsPk env = t.comEnv ∧
        execSlot ≤ env.bounds.expiresSlot ∧
        s.frozenUntil ≤ s.clock ∧
        gateOk C s.keys.devices (s.keys.spendGate env.hot) (envelopeMsg C TC P s t.ticketId t.maxGas t.otsPk env)
          env.approval ∧
        (∃ blob ∈ inbox, lateIntent TC env t.ticketId blob = some effs) ∧
        env.bounds.check effs = true ∧
        applyEffects P env.hot s effs = some u ∧
        s' = { u with nonce := s.nonce + 1 } := by
  unfold resolveTicket at hx
  split at hx
  · rename_i o ho
    cases hx
    exact absurd ho openEnvelope_not_executed
  · rename_i env ho
    obtain ⟨h1, h2, kTicket, h3, h4, h5, h6⟩ := openEnvelope_ok ho
    split at hx
    · cases hx
    · rename_i hexp
      obtain ⟨g1, g2, g3, g4, u, g5, g6⟩ := settleIntent_executed hx
      exact ⟨h1, h2, kTicket, env, u, h3, h4, h5, h6, Nat.not_lt.1 hexp, g1, g2, g3, g4, g5, g6⟩

/-- **The slot a ticket runs in changes nothing short of its expiry.** Whoever proposes the blocks after `B_1`
may leave slots empty. Two slots in neither of which the ticket has expired give the same outcome and the same
wallet. -/
theorem resolveTicket_execSlot {C : Ctx} {TC : TicketCtx} {P : Charter} {s : St} {t : PreStagedTicket}
    {etx : SpentTicketEtx} {b1Slot : Nat} {etxSeen : Bool} {cSidecar : Bytes} {inbox : List Bytes} {e₁ e₂ : Nat}
    (h₁ : (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar inbox e₁).1 ≠ .rejectedExpired)
    (h₂ : (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar inbox e₂).1 ≠ .rejectedExpired) :
    resolveTicket C TC P s t etx b1Slot etxSeen cSidecar inbox e₁ =
      resolveTicket C TC P s t etx b1Slot etxSeen cSidecar inbox e₂ := by
  unfold resolveTicket at h₁ h₂ ⊢
  cases ho : openEnvelope TC t etx b1Slot etxSeen cSidecar with
  | error o => rfl
  | ok env =>
    simp only [ho] at h₁ h₂ ⊢
    by_cases a : env.bounds.expiresSlot < e₁
    · simp [a] at h₁
    · by_cases b : env.bounds.expiresSlot < e₂
      · simp [b] at h₂
      · simp [a, b]

/-- **A stolen watcher cannot spend.**

Take a wallet reached from a state with its floor, a ticket that commits to an envelope `env₀`, and anything
at all in place of what the watcher would have sent: its statement, the ciphertext, the slots, the inbox.

1. The wallet keeps its floor after the ticket and in every run after that (`wallet_vault_safe`).
2. Two statements under the one-time key void the ticket before the inbox is committed and leave the wallet
   as it was. After the commitment they do nothing.
3. If effects ran, they are a late intent of `env₀` found in the inbox, within its bounds and its expiry, and
   the devices approved `env₀` under the keys of now; or another envelope has the commitment of `env₀`.
4. Suppose no other envelope has that commitment, and no blob of the inbox carries a signature that verifies
   under `env₀.lateAuthPk`. The blobs may open under `env₀.kLate`: the watcher holds `kTicket`, which opens
   the envelope, so it can make such blobs. Then nothing runs and the wallet is as it was. -/
theorem prestaged_watcher_compromise_safe {C : Ctx} {TC : TicketCtx} {P : Charter} {g s : St}
    (hg : Inv P g) (r : Runs C P g s) (t : PreStagedTicket) (env₀ : TicketEnvelope)
    (hcom₀ : t.comEnv = TC.comEnv t.ticketId t.walletId t.maxGas t.otsPk env₀)
    (etx : SpentTicketEtx) (b1Slot : Nat) (etxSeen : Bool) (cSidecar' : Bytes)
    (inbox : List Bytes) (execSlot : Nat) :
    (Inv P (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar' inbox execSlot).2 ∧
      ∀ {u : St}, Runs C P (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar' inbox execSlot).2 u →
        (∀ a, a < P.assets → ∀ w, within P.window w a u.out ≤ u.peak a) ∧
        (∀ a, a < P.assets → recent P.window u.clock a u.out + live a u.grants ≤ u.limits.cap a) ∧
        (∀ a, u.bal a + total a u.out + u.paid a + u.haven a = u.deposited a) ∧
        (∀ hot effs ap d, Effect.unparsed d ∈ effs → step C P u (.spend hot effs ap) = none)) ∧
    (∀ e₁ e₂, watcherEquivocates TC t e₁ e₂ →
      slashWatcher TC t e₁ e₂ false s = some (.voidRefunded .watcherEquivocated, s) ∧
      slashWatcher TC t e₁ e₂ true s = none) ∧
    (∀ effs, (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar' inbox execSlot).1 = .executed effs →
      ((env₀.bounds.check effs = true ∧
        (∀ e ∈ effs, env₀.bounds.allowsEffect e = true) ∧
        spendDelta effs ≤ env₀.bounds.maxSpendDelta ∧
        execSlot ≤ env₀.bounds.expiresSlot ∧
        (∃ blob ∈ inbox, ∃ sig, TC.lateOpen env₀.kLate t.ticketId blob = some (effs, sig) ∧
          TC.lateVerify env₀.lateAuthPk t.ticketId effs sig = true) ∧
        gateOk C s.keys.devices (s.keys.spendGate env₀.hot)
          (envelopeMsg C TC P s t.ticketId t.maxGas t.otsPk env₀) env₀.approval) ∨
       (∃ env', env' ≠ env₀ ∧
         TC.comEnv t.ticketId t.walletId t.maxGas t.otsPk env' =
           TC.comEnv t.ticketId t.walletId t.maxGas t.otsPk env₀))) ∧
    ((∀ env', TC.comEnv t.ticketId t.walletId t.maxGas t.otsPk env' =
        TC.comEnv t.ticketId t.walletId t.maxGas t.otsPk env₀ → env' = env₀) →
      (∀ blob ∈ inbox, ∀ effs sig, TC.lateOpen env₀.kLate t.ticketId blob = some (effs, sig) →
        TC.lateVerify env₀.lateAuthPk t.ticketId effs sig = false) →
      (∀ effs, (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar' inbox execSlot).1 ≠ .executed effs) ∧
        (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar' inbox execSlot).2 = s) := by
  have hs : Inv P s := runs_inv r hg
  have hinv := resolveTicket_inv (C := C) (TC := TC) hs t etx b1Slot etxSeen cSidecar' inbox execSlot
  have hpair : ∀ effs, (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar' inbox execSlot).1 = .executed effs →
      resolveTicket C TC P s t etx b1Slot etxSeen cSidecar' inbox execSlot =
        (.executed effs, (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar' inbox execSlot).2) := by
    intro effs hx
    cases hr : resolveTicket C TC P s t etx b1Slot etxSeen cSidecar' inbox execSlot with
    | mk o st =>
      simp only [hr] at hx
      subst hx
      rfl
  refine ⟨⟨hinv.1, fun ru => wallet_vault_safe hinv.1 ru⟩, ?_, ?_, ?_⟩
  · intro e₁ e₂ heq
    simp [slashWatcher, heq]
  · intro effs hx
    obtain ⟨-, -, kTicket, env, u, -, -, -, hcom, hexp, -, hgate, ⟨blob, hmem, hlate⟩, hbnd, -, -⟩ :=
      resolveTicket_executed_witness (hpair effs hx)
    by_cases henv : env = env₀
    · subst henv
      have hparts := hbnd
      simp only [IntentBounds.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hparts
      obtain ⟨sig, ho, hv⟩ := lateIntent_some hlate
      exact .inl ⟨hbnd, hparts.1, hparts.2, hexp, ⟨blob, hmem, sig, ho, hv⟩, hgate⟩
    · exact .inr ⟨env, henv, hcom.trans hcom₀⟩
  · intro hnoCol hnoSig
    have hnotExec : ∀ effs,
        (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar' inbox execSlot).1 ≠ .executed effs := by
      intro effs hx
      obtain ⟨-, -, -, env, -, -, -, -, hcom, -, -, -, ⟨blob, hmem, hlate⟩, -, -, -⟩ :=
        resolveTicket_executed_witness (hpair effs hx)
      have heq : env = env₀ := hnoCol env (hcom.trans hcom₀)
      subst heq
      obtain ⟨sig, ho, hv⟩ := lateIntent_some hlate
      rw [hnoSig blob hmem effs sig ho] at hv
      cases hv
    exact ⟨hnotExec, hinv.2 hnotExec⟩

/-! ### Forks, proposers who sign twice, rejected payloads and refusals

The blocks after `B_0`, as a tree. A proposer may build on any block at any later slot, and may sign two
blocks for one slot: nothing here forbids it, and `case3_requires_same_slot_equivocation` says what it costs.
A block's payload may be rejected. Committee members release their share of the key of `B_0`, or refuse.

* The block after `B_0` must be in the next slot, or the ticket is void (`missedAdjacentSlot`).
* With a valid payload it commits the inbox. Honest members release once they see such a block.
* With a rejected payload whose header had committed the inbox, the block after it, in the next slot, runs
  exactly that inbox (the first of the two batches).
* With a rejected payload and no committed inbox, the block after it, in the next slot, may commit a fresh
  inbox only with refusals of that very block by `refusalQuorum` members. An honest member refuses one block
  and no more, never after it released, and after it refused it releases only for a block built on the one
  it refused.
* A block built on one that committed an inbox runs the ticket at its top. There is no other block there. -/

/-- The ticket as the fork that ends in a block has it. -/
inductive ForkStatus where
  | pending
  /-- The inbox of block `commit` is committed; the key is awaited. -/
  | awaiting (commit : Nat) (inbox : List Bytes)
  /-- This block's payload was rejected; its header committed `root`, or nothing. -/
  | recovering (root : Option (List Bytes))
  | executed (commit : Nat) (inbox : List Bytes) (exec : Nat)
  | void (reason : VoidReason)
  deriving DecidableEq, Repr

structure ForkBlock where
  id : Nat
  slot : Nat
  parent : Nat
  /-- It runs transactions of its own. -/
  ordinary : Bool
  /-- When it was built, enough shares of the key of `B_0` were out. -/
  postRelease : Bool
  status : ForkStatus
  stepIdx : Nat
  deriving DecidableEq, Repr

structure ShareReleaseEv where
  member : Nat
  /-- The block an honest member saw. -/
  trigger : Nat
  stepIdx : Nat
  deriving DecidableEq, Repr

/-- A member's signed word that it gives no share on the strength of `block`. -/
structure RefusalEv where
  member : Nat
  block : Nat
  deriving DecidableEq, Repr

structure ForkCfg where
  /-- Whether the block after `B_0`, and the block after a rejected one, must be in the next slot. -/
  enforceAdjacency : Bool
  committeeSize : Nat
  threshold : Nat
  badMembers : List Nat
  b0Slot : Nat
  deriving DecidableEq, Repr

structure ForkState where
  clock : Nat
  blocks : List ForkBlock
  releases : List ShareReleaseEv
  refusals : List RefusalEv
  deriving DecidableEq, Repr

def findBlock (st : ForkState) (id : Nat) : Option ForkBlock :=
  st.blocks.find? fun b => b.id == id

/-- How many members have a share out. -/
def releasedCount (cfg : ForkCfg) (st : ForkState) : Nat :=
  ((List.range cfg.committeeSize).filter fun m => st.releases.any fun r => r.member == m).length

/-- Enough shares are out to open what was sealed to `B_0`. -/
def keyReleased (cfg : ForkCfg) (st : ForkState) : Bool :=
  decide (cfg.threshold ≤ releasedCount cfg st)

/-- How many members refused block `x`. -/
def refusedCount (cfg : ForkCfg) (st : ForkState) (x : Nat) : Nat :=
  ((List.range cfg.committeeSize).filter fun m => st.refusals.any fun r => r.member == m && r.block == x).length

/-- So many refusals that the members left over, with every corrupt one, are fewer than the threshold. -/
def refusalQuorum (cfg : ForkCfg) : Nat :=
  cfg.committeeSize - cfg.threshold + cfg.badMembers.length + 1

def refusalCert (cfg : ForkCfg) (st : ForkState) (x : Nat) : Bool :=
  decide (refusalQuorum cfg ≤ refusedCount cfg st x)

/-- The block fixed an inbox: in its payload, or in its header though its payload was rejected. -/
def commitsInbox (b : ForkBlock) : Bool :=
  match b.status with
  | .awaiting c _ => c == b.id
  | .recovering (some _) => true
  | _ => false

def forkGenesis (cfg : ForkCfg) : ForkState where
  clock := 1
  blocks := [⟨0, cfg.b0Slot, 0, true, false, .pending, 0⟩]
  releases := []
  refusals := []

/-- A new block on `parent`. -/
def child (cfg : ForkCfg) (st : ForkState) (parent slot : Nat) (ordinary : Bool) (s : ForkStatus) : ForkState :=
  { st with
    clock := st.clock + 1
    blocks := ⟨st.blocks.length, slot, parent, ordinary, keyReleased cfg st, s, st.clock⟩ :: st.blocks }

inductive ForkAction where
  /-- A block on `parent` in `slot`. Its payload is valid or rejected; it says whether the committee saw the
  watcher's statement; `inbox` is the inbox it would commit, and `headerRoot` whether its header commits it. -/
  | propose (parent slot : Nat) (payloadOk etxSeen ordinary : Bool) (inbox : List Bytes) (headerRoot : Bool)
  | honestRelease (m trigger : Nat)
  | honestRefuse (m block : Nat)
  | corruptRelease (m : Nat)
  | corruptRefuse (m block : Nat)
  deriving DecidableEq, Repr

def forkStep (cfg : ForkCfg) (st : ForkState) : ForkAction → Option ForkState
  | .propose parent slot payloadOk etxSeen ordinary inbox headerRoot =>
    match findBlock st parent with
    | none => none
    | some p =>
      if p.slot < slot then
        match p.status with
        | .pending =>
          if (cfg.enforceAdjacency && slot != cfg.b0Slot + 1) = true then
            some (child cfg st parent slot (payloadOk && ordinary) (.void .missedAdjacentSlot))
          else if etxSeen = false then
            some (child cfg st parent slot (payloadOk && ordinary) (.void .etxUnseen))
          else if payloadOk = true then
            some (child cfg st parent slot ordinary (.awaiting st.blocks.length inbox))
          else
            some (child cfg st parent slot false (.recovering (if headerRoot = true then some inbox else none)))
        | .awaiting c inb =>
          if (keyReleased cfg st && payloadOk) = true then
            some (child cfg st parent slot ordinary (.executed c inb st.blocks.length))
          else none
        | .recovering root =>
          if (cfg.enforceAdjacency && slot != p.slot + 1) = true then
            some (child cfg st parent slot (payloadOk && ordinary) (.void .recoveryExpired))
          else if payloadOk = false then
            some (child cfg st parent slot false (.void .recoveryExpired))
          else
            match root with
            | some inb =>
              if keyReleased cfg st = true then
                some (child cfg st parent slot ordinary (.executed parent inb st.blocks.length))
              else none
            | none =>
              if refusalCert cfg st parent = true then
                some (child cfg st parent slot ordinary (.awaiting st.blocks.length inbox))
              else none
        | .executed c inb e => some (child cfg st parent slot (payloadOk && ordinary) (.executed c inb e))
        | .void r => some (child cfg st parent slot (payloadOk && ordinary) (.void r))
      else none
  | .honestRelease m trigger =>
    if m < cfg.committeeSize ∧ cfg.badMembers.contains m = false then
      match findBlock st trigger with
      | some b =>
        if commitsInbox b = true ∧ (st.refusals.all fun r => r.member != m || b.parent == r.block) = true then
          some { st with clock := st.clock + 1, releases := ⟨m, trigger, st.clock⟩ :: st.releases }
        else none
      | none => none
    else none
  | .honestRefuse m x =>
    if m < cfg.committeeSize ∧ cfg.badMembers.contains m = false ∧
        (st.releases.all fun r => r.member != m) = true ∧ (st.refusals.all fun r => r.member != m) = true then
      match findBlock st x with
      | some b =>
        if b.status = .recovering none then
          some { st with clock := st.clock + 1, refusals := ⟨m, x⟩ :: st.refusals }
        else none
      | none => none
    else none
  | .corruptRelease m =>
    if m < cfg.committeeSize ∧ cfg.badMembers.contains m = true then
      some { st with clock := st.clock + 1, releases := ⟨m, 0, st.clock⟩ :: st.releases }
    else none
  | .corruptRefuse m x =>
    if m < cfg.committeeSize ∧ cfg.badMembers.contains m = true then
      some { st with clock := st.clock + 1, refusals := ⟨m, x⟩ :: st.refusals }
    else none

inductive ForkRuns (cfg : ForkCfg) : ForkState → ForkState → Prop
  | refl (s : ForkState) : ForkRuns cfg s s
  | step {s t u : ForkState} (a : ForkAction) :
      forkStep cfg s a = some t → ForkRuns cfg t u → ForkRuns cfg s u

theorem ForkRuns.keeps {cfg : ForkCfg} {I : ForkState → Prop}
    (h : ∀ {s t : ForkState} {a : ForkAction}, forkStep cfg s a = some t → I s → I t)
    {s t : ForkState} (r : ForkRuns cfg s t) : I s → I t := by
  induction r with
  | refl => exact id
  | step a hs _ ih => exact fun i => ih (h hs i)

/-- `a` is before `d` on the fork that ends in `d`. -/
inductive StrictAnc (st : ForkState) : Nat → Nat → Prop
  | parent {d : ForkBlock} : d ∈ st.blocks → d.id ≠ d.parent → StrictAnc st d.parent d.id
  | trans {a b c : Nat} : StrictAnc st a b → StrictAnc st b c → StrictAnc st a c

def StrictBetween (st : ForkState) (b0 m b2 : Nat) : Prop :=
  StrictAnc st b0 m ∧ StrictAnc st m b2

/-- Two blocks in one slot, the slot after `B_0` or the one after that: a proposer signed twice. -/
def SameSlotEquivocation (cfg : ForkCfg) (st : ForkState) : Prop :=
  ∃ x ∈ st.blocks, ∃ y ∈ st.blocks, x ≠ y ∧ x.slot = y.slot ∧
    (x.slot = cfg.b0Slot + 1 ∨ x.slot = cfg.b0Slot + 2)

/-- With fewer corrupt members than the threshold, a released key has an honest member's share in it. -/
theorem keyReleased_has_honest {cfg : ForkCfg} {st : ForkState}
    (hbad : cfg.badMembers.length < cfg.threshold) (hrel : keyReleased cfg st = true) :
    ∃ r ∈ st.releases, r.member < cfg.committeeSize ∧ cfg.badMembers.contains r.member = false := by
  have hlen : cfg.threshold ≤
      ((List.range cfg.committeeSize).filter fun m => st.releases.any fun r => r.member == m).length :=
    of_decide_eq_true hrel
  have hex : ∃ m ∈ (List.range cfg.committeeSize).filter (fun m => st.releases.any fun r => r.member == m),
      cfg.badMembers.contains m = false :=
    Classical.byContradiction fun no => by
      have hsub : ((List.range cfg.committeeSize).filter (fun m => st.releases.any fun r => r.member == m)).length ≤
          cfg.badMembers.length :=
        List.Nodup.length_le_of_subset (nodup_range_filter _ _) fun m hm => by
          have hb : cfg.badMembers.contains m = true := by
            cases hc : cfg.badMembers.contains m with
            | true => rfl
            | false => exact absurd ⟨m, hm, hc⟩ no
          exact List.contains_iff_mem.1 hb
      omega
  obtain ⟨m, hm, hnb⟩ := hex
  obtain ⟨hrm, hany⟩ := List.mem_filter.1 hm
  obtain ⟨r, hr, hreq⟩ := List.any_eq_true.1 hany
  have hmeq : r.member = m := by simpa using hreq
  subst hmeq
  exact ⟨r, hr, List.mem_range.1 hrm, hnb⟩

/-- Two sets of members that together outnumber the committee and the corrupt share an honest member. -/
theorem common_member {n : Nat} {A B bad : List Nat} (hA : A.Nodup) (hB : B.Nodup) (iA : ∀ i ∈ A, i < n)
    (iB : ∀ i ∈ B, i < n) (hf : n + bad.length < A.length + B.length) : ∃ i, i ∈ A ∧ i ∈ B ∧ i ∉ bad := by
  refine Classical.byContradiction fun no => ?_
  have h1 := filter_split (fun i => B.contains i) A
  have h2 : (A.filter fun i => B.contains i).length ≤ bad.length :=
    List.Nodup.length_le_of_subset (hA.filter _) fun i hi => by
      obtain ⟨m, q⟩ := List.mem_filter.1 hi
      exact Classical.byContradiction fun nb => no ⟨i, m, List.contains_iff_mem.1 q, nb⟩
  have h3 : ((A.filter fun i => !B.contains i) ++ B).length ≤ (List.range n).length := by
    refine List.Nodup.length_le_of_subset (List.nodup_append.2 ⟨hA.filter _, hB, ?_⟩) fun i hi => ?_
    · intro a ha b hb q
      subst q
      have := (List.mem_filter.1 ha).2
      simp [hb] at this
    · rcases List.mem_append.1 hi with hi | hi
      · exact List.mem_range.2 (iA i (List.mem_filter.1 hi).1)
      · exact List.mem_range.2 (iB i hi)
  rw [List.length_append, List.length_range] at h3
  omega

theorem findBlock_mem {st : ForkState} {id : Nat} {b : ForkBlock} (h : findBlock st id = some b) :
    b ∈ st.blocks ∧ b.id = id := by
  unfold findBlock at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- What a block's status says of the block it is built on. A block on a committed inbox runs it. -/
def Follows (p d : ForkBlock) : Prop :=
  (∀ c inb, p.status = .awaiting c inb → d.status = .executed c inb d.id) ∧
  (∀ c inb e, p.status = .executed c inb e → d.status = .executed c inb e) ∧
  (∀ r, p.status = .void r → d.status = .void r)

/-- What holds of every state a run reaches. -/
structure ForkInv (cfg : ForkCfg) (st : ForkState) : Prop where
  idsOk : ∀ b ∈ st.blocks, b.id < st.blocks.length ∧ b.stepIdx < st.clock
  idsUnique : ∀ b₁ ∈ st.blocks, ∀ b₂ ∈ st.blocks, b₁.id = b₂.id → b₁ = b₂
  b0 : ∃ b0 ∈ st.blocks, b0.id = 0 ∧ b0.slot = cfg.b0Slot ∧ b0.parent = 0 ∧ b0.status = .pending
  pendingOnly : ∀ b ∈ st.blocks, b.status = .pending → b.id = 0
  parentLt : ∀ b ∈ st.blocks, b.id ≠ 0 →
    ∃ p ∈ st.blocks, p.id = b.parent ∧ p.slot < b.slot ∧ p.id < b.id ∧ Follows p b
  /-- A block that awaits the key committed the inbox itself: it is the block after `B_0`, or the block
  after one whose payload was rejected with nothing committed. -/
  awaitingShape : ∀ b ∈ st.blocks, ∀ c inb, b.status = .awaiting c inb →
    c = b.id ∧ b.id ≠ 0 ∧
      ((b.parent = 0 ∧ (cfg.enforceAdjacency = true → b.slot = cfg.b0Slot + 1)) ∨
        (∃ x ∈ st.blocks, x.id = b.parent ∧ x.status = .recovering none ∧
          (cfg.enforceAdjacency = true → b.slot = x.slot + 1)))
  recoveringShape : ∀ b ∈ st.blocks, ∀ root, b.status = .recovering root →
    b.parent = 0 ∧ b.id ≠ 0 ∧ b.ordinary = false ∧ (cfg.enforceAdjacency = true → b.slot = cfg.b0Slot + 1)
  /-- A ticket ran at block `e`, built on the block `c` that committed the inbox it ran. -/
  executedShape : ∀ b ∈ st.blocks, ∀ c inb e, b.status = .executed c inb e →
    ∃ cb ∈ st.blocks, ∃ eb ∈ st.blocks, cb.id = c ∧ eb.id = e ∧ eb.parent = c ∧
      (cb.status = .awaiting c inb ∨ cb.status = .recovering (some inb))
  releasesTime : ∀ r ∈ st.releases, r.stepIdx < st.clock
  /-- An honest share came after a block that had committed an inbox. -/
  honestTrigger : ∀ r ∈ st.releases, cfg.badMembers.contains r.member = false →
    ∃ t ∈ st.blocks, t.id = r.trigger ∧ commitsInbox t = true ∧ t.stepIdx < r.stepIdx
  /-- A block built with the key out was built after an honest share. -/
  postRelease : ∀ b ∈ st.blocks, b.postRelease = true → cfg.badMembers.length < cfg.threshold →
    ∃ r ∈ st.releases, cfg.badMembers.contains r.member = false ∧ r.stepIdx < b.stepIdx
  /-- An honest member that refused a block released only for a block built on it. -/
  releaseAfterRefusal : ∀ rel ∈ st.releases, ∀ rf ∈ st.refusals, cfg.badMembers.contains rel.member = false →
    rel.member = rf.member → ∃ t ∈ st.blocks, t.id = rel.trigger ∧ t.parent = rf.block

theorem forkGenesis_inv (cfg : ForkCfg) : ForkInv cfg (forkGenesis cfg) where
  idsOk := fun b hb => by
    simp only [forkGenesis, List.mem_singleton] at hb
    subst hb; exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
  idsUnique := fun b₁ h₁ b₂ h₂ _ => by
    simp only [forkGenesis, List.mem_singleton] at h₁ h₂
    subst h₁; subst h₂; rfl
  b0 := ⟨_, List.mem_singleton.2 rfl, rfl, rfl, rfl, rfl⟩
  pendingOnly := fun b hb _ => by
    simp only [forkGenesis, List.mem_singleton] at hb
    subst hb; rfl
  parentLt := fun b hb hne => by
    simp only [forkGenesis, List.mem_singleton] at hb
    subst hb; exact absurd rfl hne
  awaitingShape := fun b hb c inb hs => by
    simp only [forkGenesis, List.mem_singleton] at hb
    subst hb; cases hs
  recoveringShape := fun b hb root hs => by
    simp only [forkGenesis, List.mem_singleton] at hb
    subst hb; cases hs
  executedShape := fun b hb c inb e hs => by
    simp only [forkGenesis, List.mem_singleton] at hb
    subst hb; cases hs
  releasesTime := fun _ hr => by cases hr
  honestTrigger := fun _ hr _ => by cases hr
  postRelease := fun b hb hp _ => by
    simp only [forkGenesis, List.mem_singleton] at hb
    subst hb; cases hp
  releaseAfterRefusal := fun _ hr => by cases hr

/-- A new block keeps what holds, given what its own status needs of the block it is built on. -/
theorem child_inv {cfg : ForkCfg} {st : ForkState} (h : ForkInv cfg st) {p : ForkBlock} (hp : p ∈ st.blocks)
    {slot : Nat} (hlt : p.slot < slot) (ord : Bool) (s : ForkStatus) (hne : s ≠ .pending)
    (hfol : Follows p ⟨st.blocks.length, slot, p.id, ord, keyReleased cfg st, s, st.clock⟩)
    (hA : ∀ c inb, s = .awaiting c inb → c = st.blocks.length ∧
      ((p.id = 0 ∧ (cfg.enforceAdjacency = true → slot = cfg.b0Slot + 1)) ∨
        (p.status = .recovering none ∧ (cfg.enforceAdjacency = true → slot = p.slot + 1))))
    (hR : ∀ root, s = .recovering root →
      p.id = 0 ∧ ord = false ∧ (cfg.enforceAdjacency = true → slot = cfg.b0Slot + 1))
    (hE : ∀ c inb e, s = .executed c inb e →
      (∃ cb ∈ st.blocks, ∃ eb ∈ st.blocks, cb.id = c ∧ eb.id = e ∧ eb.parent = c ∧
          (cb.status = .awaiting c inb ∨ cb.status = .recovering (some inb))) ∨
        (e = st.blocks.length ∧ p.id = c ∧ (p.status = .awaiting c inb ∨ p.status = .recovering (some inb)))) :
    ForkInv cfg (child cfg st p.id slot ord s) := by
  have hnew : ∀ b ∈ st.blocks, b.id ≠ st.blocks.length := fun b hb => by
    have := (h.idsOk b hb).1; omega
  have hpos : st.blocks.length ≠ 0 := by
    obtain ⟨b0, hb0, -⟩ := h.b0
    have := (h.idsOk b0 hb0).1; omega
  have hpid := (h.idsOk p hp).1
  refine
    { idsOk := fun b hb => ?_
      idsUnique := fun b₁ h₁ b₂ h₂ e => ?_
      b0 := ?_
      pendingOnly := fun b hb hs => ?_
      parentLt := fun b hb hz => ?_
      awaitingShape := fun b hb c inb hs => ?_
      recoveringShape := fun b hb root hs => ?_
      executedShape := fun b hb c inb e hs => ?_
      releasesTime := fun r hr => Nat.lt_succ_of_lt (h.releasesTime r hr)
      honestTrigger := fun r hr hn => ?_
      postRelease := fun b hb hpr hbad => ?_
      releaseAfterRefusal := fun rel hrel rf hrf hn he => ?_ }
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
    · have := h.idsOk b hb
      exact ⟨Nat.lt_succ_of_lt this.1, Nat.lt_succ_of_lt this.2⟩
  · rcases List.mem_cons.1 h₁ with rfl | h₁ <;> rcases List.mem_cons.1 h₂ with rfl | h₂
    · rfl
    · exact absurd e.symm (hnew b₂ h₂)
    · exact absurd e (hnew b₁ h₁)
    · exact h.idsUnique b₁ h₁ b₂ h₂ e
  · obtain ⟨b0, hb0, r⟩ := h.b0
    exact ⟨b0, List.mem_cons_of_mem _ hb0, r⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact absurd hs hne
    · exact h.pendingOnly b hb hs
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨p, List.mem_cons_of_mem _ hp, rfl, hlt, hpid, hfol⟩
    · obtain ⟨q, hq, r⟩ := h.parentLt b hb hz
      exact ⟨q, List.mem_cons_of_mem _ hq, r⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · obtain ⟨hc, hsh⟩ := hA c inb hs
      refine ⟨hc, hpos, ?_⟩
      rcases hsh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨p, List.mem_cons_of_mem _ hp, rfl, h1, h2⟩
    · obtain ⟨h1, h2, h3⟩ := h.awaitingShape b hb c inb hs
      refine ⟨h1, h2, ?_⟩
      rcases h3 with h3 | ⟨x, hx, r⟩
      · exact .inl h3
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, r⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · obtain ⟨h1, h2, h3⟩ := hR root hs
      exact ⟨h1, hpos, h2, h3⟩
    · exact h.recoveringShape b hb root hs
  · rcases List.mem_cons.1 hb with rfl | hb
    · rcases hE c inb e hs with ⟨cb, hcb, eb, heb, r⟩ | ⟨h1, h2, h3⟩
      · exact ⟨cb, List.mem_cons_of_mem _ hcb, eb, List.mem_cons_of_mem _ heb, r⟩
      · exact ⟨p, List.mem_cons_of_mem _ hp, _, List.mem_cons_self, h2, h1.symm, h2, h2 ▸ h3⟩
    · obtain ⟨cb, hcb, eb, heb, r⟩ := h.executedShape b hb c inb e hs
      exact ⟨cb, List.mem_cons_of_mem _ hcb, eb, List.mem_cons_of_mem _ heb, r⟩
  · obtain ⟨t, ht, r⟩ := h.honestTrigger r hr hn
    exact ⟨t, List.mem_cons_of_mem _ ht, r⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · obtain ⟨r, hr, -, hn⟩ := keyReleased_has_honest hbad hpr
      exact ⟨r, hr, hn, h.releasesTime r hr⟩
    · exact h.postRelease b hb hpr hbad
  · obtain ⟨t, ht, r⟩ := h.releaseAfterRefusal rel hrel rf hrf hn he
    exact ⟨t, List.mem_cons_of_mem _ ht, r⟩

theorem forkStep_inv {cfg : ForkCfg} {st st' : ForkState} {a : ForkAction}
    (h : ForkInv cfg st) (hs : forkStep cfg st a = some st') : ForkInv cfg st' := by
  cases a with
  | propose parent slot payloadOk etxSeen ordinary inbox headerRoot =>
    simp only [forkStep] at hs
    split at hs
    · cases hs
    · rename_i p hfb
      obtain ⟨hp, hpid⟩ := findBlock_mem hfb
      subst hpid
      split at hs
      · rename_i hlt
        split at hs
        · rename_i hst
          have hp0 : p.id = 0 := h.pendingOnly p hp hst
          split at hs
          · cases hs
            exact child_inv h hp hlt _ _ (by simp) (by simp [Follows, hst]) (fun _ _ q => by cases q)
              (fun _ q => by cases q) (fun _ _ _ q => by cases q)
          · rename_i hadj
            have hslot : cfg.enforceAdjacency = true → slot = cfg.b0Slot + 1 := fun ha => by
              simpa [ha] using hadj
            split at hs
            · cases hs
              exact child_inv h hp hlt _ _ (by simp) (by simp [Follows, hst]) (fun _ _ q => by cases q)
                (fun _ q => by cases q) (fun _ _ _ q => by cases q)
            · split at hs
              · cases hs
                exact child_inv h hp hlt _ _ (by simp) (by simp [Follows, hst])
                  (fun _ _ q => by cases q; exact ⟨rfl, .inl ⟨hp0, hslot⟩⟩)
                  (fun _ q => by cases q) (fun _ _ _ q => by cases q)
              · cases hs
                exact child_inv h hp hlt _ _ (by simp) (by simp [Follows, hst]) (fun _ _ q => by cases q)
                  (fun _ _ => ⟨hp0, rfl, hslot⟩) (fun _ _ _ q => by cases q)
        · rename_i c inb hst
          split at hs
          · cases hs
            exact child_inv h hp hlt _ _ (by simp) (by simp [Follows, hst]) (fun _ _ q => by cases q)
              (fun _ q => by cases q)
              (fun _ _ _ q => by
                cases q
                exact .inr ⟨rfl, (h.awaitingShape p hp c inb hst).1.symm, .inl hst⟩)
          · cases hs
        · rename_i root hst
          split at hs
          · cases hs
            exact child_inv h hp hlt _ _ (by simp) (by simp [Follows, hst]) (fun _ _ q => by cases q)
              (fun _ q => by cases q) (fun _ _ _ q => by cases q)
          · rename_i hadj
            have hslot : cfg.enforceAdjacency = true → slot = p.slot + 1 := fun ha => by
              simpa [ha] using hadj
            split at hs
            · cases hs
              exact child_inv h hp hlt _ _ (by simp) (by simp [Follows, hst]) (fun _ _ q => by cases q)
                (fun _ q => by cases q) (fun _ _ _ q => by cases q)
            · split at hs
              · rename_i inb
                split at hs
                · cases hs
                  exact child_inv h hp hlt _ _ (by simp) (by simp [Follows, hst]) (fun _ _ q => by cases q)
                    (fun _ q => by cases q)
                    (fun _ _ _ q => by
                      cases q
                      exact .inr ⟨rfl, rfl, .inr hst⟩)
                · cases hs
              · split at hs
                · cases hs
                  exact child_inv h hp hlt _ _ (by simp) (by simp [Follows, hst])
                    (fun _ _ q => by cases q; exact ⟨rfl, .inr ⟨hst, hslot⟩⟩)
                    (fun _ q => by cases q) (fun _ _ _ q => by cases q)
                · cases hs
        · rename_i c inb e hst
          cases hs
          exact child_inv h hp hlt _ _ (by simp) (by simp [Follows, hst]) (fun _ _ q => by cases q)
            (fun _ q => by cases q)
            (fun _ _ _ q => by
              cases q
              exact .inl (h.executedShape p hp c inb e hst))
        · rename_i r hst
          cases hs
          exact child_inv h hp hlt _ _ (by simp) (by simp [Follows, hst]) (fun _ _ q => by cases q)
            (fun _ q => by cases q) (fun _ _ _ q => by cases q)
      · cases hs
  | honestRelease m trigger =>
    simp only [forkStep] at hs
    split at hs
    · rename_i hm
      split at hs
      · rename_i b hfb
        obtain ⟨hb, hbid⟩ := findBlock_mem hfb
        split at hs
        · rename_i hc
          cases hs
          refine
            { h with
              idsOk := fun x hx => ⟨(h.idsOk x hx).1, Nat.lt_succ_of_lt (h.idsOk x hx).2⟩
              releasesTime := fun r hr => ?_
              honestTrigger := fun r hr hn => ?_
              postRelease := fun x hx hpr hbad => ?_
              releaseAfterRefusal := fun rel hrel rf hrf hn he => ?_ }
          · rcases List.mem_cons.1 hr with rfl | hr
            · exact Nat.lt_succ_self _
            · exact Nat.lt_succ_of_lt (h.releasesTime r hr)
          · rcases List.mem_cons.1 hr with rfl | hr
            · exact ⟨b, hb, hbid, hc.1, (h.idsOk b hb).2⟩
            · exact h.honestTrigger r hr hn
          · obtain ⟨r, hr, r1, r2⟩ := h.postRelease x hx hpr hbad
            exact ⟨r, List.mem_cons_of_mem _ hr, r1, r2⟩
          · rcases List.mem_cons.1 hrel with rfl | hrel
            · have hall := List.all_eq_true.1 hc.2 rf hrf
              have hpar : b.parent = rf.block := by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hall
                rcases hall with hall | hall
                · exact absurd he.symm hall
                · exact hall
              exact ⟨b, hb, hbid, hpar⟩
            · exact h.releaseAfterRefusal rel hrel rf hrf hn he
        · cases hs
      · cases hs
    · cases hs
  | honestRefuse m x =>
    simp only [forkStep] at hs
    split at hs
    · rename_i hm
      split at hs
      · split at hs
        · cases hs
          refine
            { h with
              idsOk := fun y hy => ⟨(h.idsOk y hy).1, Nat.lt_succ_of_lt (h.idsOk y hy).2⟩
              releasesTime := fun r hr => Nat.lt_succ_of_lt (h.releasesTime r hr)
              releaseAfterRefusal := fun rel hrel rf hrf hn he => ?_ }
          rcases List.mem_cons.1 hrf with rfl | hrf
          · have hall := List.all_eq_true.1 hm.2.2.1 rel hrel
            simp only [bne_iff_ne, ne_eq] at hall
            exact absurd he hall
          · exact h.releaseAfterRefusal rel hrel rf hrf hn he
        · cases hs
      · cases hs
    · cases hs
  | corruptRelease m =>
    simp only [forkStep] at hs
    split at hs
    · rename_i hm
      cases hs
      refine
        { h with
          idsOk := fun y hy => ⟨(h.idsOk y hy).1, Nat.lt_succ_of_lt (h.idsOk y hy).2⟩
          releasesTime := fun r hr => ?_
          honestTrigger := fun r hr hn => ?_
          postRelease := fun y hy hpr hbad => ?_
          releaseAfterRefusal := fun rel hrel rf hrf hn he => ?_ }
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (h.releasesTime r hr)
      · rcases List.mem_cons.1 hr with rfl | hr
        · rw [hm.2] at hn; cases hn
        · exact h.honestTrigger r hr hn
      · obtain ⟨r, hr, r1, r2⟩ := h.postRelease y hy hpr hbad
        exact ⟨r, List.mem_cons_of_mem _ hr, r1, r2⟩
      · rcases List.mem_cons.1 hrel with rfl | hrel
        · rw [hm.2] at hn; cases hn
        · exact h.releaseAfterRefusal rel hrel rf hrf hn he
    · cases hs
  | corruptRefuse m x =>
    simp only [forkStep] at hs
    split at hs
    · rename_i hm
      cases hs
      refine
        { h with
          idsOk := fun y hy => ⟨(h.idsOk y hy).1, Nat.lt_succ_of_lt (h.idsOk y hy).2⟩
          releasesTime := fun r hr => Nat.lt_succ_of_lt (h.releasesTime r hr)
          releaseAfterRefusal := fun rel hrel rf hrf hn he => ?_ }
      rcases List.mem_cons.1 hrf with rfl | hrf
      · rw [he, hm.2] at hn; cases hn
      · exact h.releaseAfterRefusal rel hrel rf hrf hn he
    · cases hs

theorem forkRuns_inv' {cfg : ForkCfg} {s t : ForkState} (r : ForkRuns cfg s t) (h : ForkInv cfg s) :
    ForkInv cfg t :=
  r.keeps (fun hs i => forkStep_inv i hs) h

theorem forkRuns_inv {cfg : ForkCfg} {st : ForkState} (r : ForkRuns cfg (forkGenesis cfg) st) :
    ForkInv cfg st :=
  forkRuns_inv' r (forkGenesis_inv cfg)

/-- No step takes a block away or changes one. -/
theorem forkStep_blocks {cfg : ForkCfg} {s t : ForkState} {a : ForkAction} (hs : forkStep cfg s a = some t) :
    ∀ b ∈ s.blocks, b ∈ t.blocks := by
  intro b hb
  cases a with
  | propose parent slot payloadOk etxSeen ordinary inbox headerRoot =>
    simp only [forkStep] at hs
    repeat' split at hs
    all_goals first
      | (cases hs; exact List.mem_cons_of_mem _ hb)
      | cases hs
  | honestRelease m trigger =>
    simp only [forkStep] at hs
    repeat' split at hs
    all_goals first
      | (cases hs; exact hb)
      | cases hs
  | honestRefuse m x =>
    simp only [forkStep] at hs
    repeat' split at hs
    all_goals first
      | (cases hs; exact hb)
      | cases hs
  | corruptRelease m =>
    simp only [forkStep] at hs
    split at hs
    · cases hs; exact hb
    · cases hs
  | corruptRefuse m x =>
    simp only [forkStep] at hs
    split at hs
    · cases hs; exact hb
    · cases hs

theorem forkRuns_blocks {cfg : ForkCfg} {s t : ForkState} (r : ForkRuns cfg s t) :
    ∀ b ∈ s.blocks, b ∈ t.blocks := by
  induction r with
  | refl => exact fun _ hb => hb
  | step a hs _ ih => exact fun b hb => ih b (forkStep_blocks hs b hb)

theorem strictAnc_lt {cfg : ForkCfg} {st : ForkState} (h : ForkInv cfg st) {a b : Nat}
    (ha : StrictAnc st a b) : a < b := by
  induction ha with
  | parent hd hne =>
    rename_i d
    have hd0 : d.id ≠ 0 := by
      intro hz
      obtain ⟨b0, hb0, hb0Id, -, hb0Par, -⟩ := h.b0
      have heq := h.idsUnique d hd b0 hb0 (hz.trans hb0Id.symm)
      subst heq
      exact hne (hb0Id.trans hb0Par.symm)
    obtain ⟨p, -, hpId, -, hpLt, -⟩ := h.parentLt d hd hd0
    omega
  | trans _ _ ih1 ih2 => omega

/-- What is before a block is its parent or before its parent. -/
theorem strictAnc_parent_cases {cfg : ForkCfg} {st : ForkState} (h : ForkInv cfg st)
    {a : Nat} {d : ForkBlock} (hd : d ∈ st.blocks) (ha : StrictAnc st a d.id) :
    a = d.parent ∨ StrictAnc st a d.parent := by
  generalize hx : d.id = x at ha
  induction ha with
  | parent hd' hne =>
    rename_i d'
    have heq := h.idsUnique d' hd' d hd hx.symm
    subst heq
    exact .inl rfl
  | trans h1 h2 _ ih2 =>
    rcases ih2 hx with rfl | hanc
    · exact .inr h1
    · exact .inr (.trans h1 hanc)

/-- Nothing is strictly between `B_0` and a block built on it. -/
theorem no_between_child {cfg : ForkCfg} {st : ForkState} (h : ForkInv cfg st) {d : ForkBlock}
    (hd : d ∈ st.blocks) (hp : d.parent = 0) {m : Nat} (h0 : StrictAnc st 0 m) (hm : StrictAnc st m d.id) :
    False := by
  have hlt := strictAnc_lt h h0
  rcases strictAnc_parent_cases h hd hm with rfl | hm'
  · omega
  · rw [hp] at hm'
    have := strictAnc_lt h hm'
    omega

/-- Where a block that committed an inbox is: in the slot after `B_0`, or in the one after that on a block
whose payload was rejected with nothing committed. -/
theorem commit_block_position {cfg : ForkCfg} {st : ForkState} (h : ForkInv cfg st)
    (hadj : cfg.enforceAdjacency = true) {b : ForkBlock} (hb : b ∈ st.blocks) (hc : commitsInbox b = true) :
    (b.slot = cfg.b0Slot + 1 ∧ b.parent = 0 ∧ b.status ≠ .recovering none) ∨
      (b.slot = cfg.b0Slot + 2 ∧ ∃ x ∈ st.blocks, x.id = b.parent ∧ x.parent = 0 ∧ x.slot = cfg.b0Slot + 1 ∧
        x.ordinary = false ∧ x.status = .recovering none) := by
  unfold commitsInbox at hc
  split at hc
  · rename_i c inb hst
    obtain ⟨-, -, hsh⟩ := h.awaitingShape b hb c inb hst
    rcases hsh with ⟨h1, h2⟩ | ⟨x, hx, h1, h2, h3⟩
    · exact .inl ⟨h2 hadj, h1, by rw [hst]; intro q; cases q⟩
    · obtain ⟨r1, -, r3, r4⟩ := h.recoveringShape x hx none h2
      exact .inr ⟨by rw [h3 hadj, r4 hadj], x, hx, h1, r1, r4 hadj, r3, h2⟩
  · rename_i inb hst
    obtain ⟨r1, -, -, r4⟩ := h.recoveringShape b hb _ hst
    exact .inl ⟨r4 hadj, r1, by rw [hst]; intro q; cases q⟩
  · cases hc

/-- **No fork with a missed slot runs the ticket.**

Wherever a ticket ran, on any fork of any run, the block after `B_0` on that fork is in the very next slot.
Every block strictly between `B_0` and the block that ran the ticket is that one, or the block in the slot
after it on one whose payload was rejected. So a fork in which more slots passed between `B_0` and the block
that fixes the inbox than in the fork where the key came out never runs the ticket: it is void there.

Nothing is asked of the committee, and nothing of the proposers: they may sign two blocks for a slot. -/
theorem asymmetric_adjacency_kills_case4 {cfg : ForkCfg} (hadj : cfg.enforceAdjacency = true) {st : ForkState}
    (r : ForkRuns cfg (forkGenesis cfg) st) :
    ∀ b ∈ st.blocks, ∀ c inb e, b.status = .executed c inb e →
      ∀ m ∈ st.blocks, StrictBetween st 0 m.id e →
        (m.parent = 0 ∧ m.slot = cfg.b0Slot + 1) ∨
          (m.slot = cfg.b0Slot + 2 ∧
            ∃ x ∈ st.blocks, x.id = m.parent ∧ x.parent = 0 ∧ x.slot = cfg.b0Slot + 1 ∧ x.ordinary = false) := by
  intro b hb c inb e hst m hm ⟨h0m, hme⟩
  have h := forkRuns_inv r
  obtain ⟨cb, hcb, eb, heb, hcid, heid, hepar, hcst⟩ := h.executedShape b hb c inb e hst
  have hcommit : commitsInbox cb = true := by
    unfold commitsInbox
    rcases hcst with q | q
    · rw [q]; simp [hcid]
    · rw [q]
  have hme' : StrictAnc st m.id eb.id := heid ▸ hme
  have hmc : m.id = cb.id ∨ StrictAnc st m.id cb.id := by
    rcases strictAnc_parent_cases h heb hme' with q | q
    · exact .inl (q.trans (hepar.trans hcid.symm))
    · exact .inr (by rw [hepar, ← hcid] at q; exact q)
  rcases commit_block_position h hadj hcb hcommit with ⟨p1, p2, -⟩ | ⟨p1, x, hx, x1, x2, x3, x4, -⟩
  · rcases hmc with q | q
    · have : m = cb := h.idsUnique m hm cb hcb q
      subst this
      exact .inl ⟨p2, p1⟩
    · exact absurd (no_between_child h hcb p2 h0m q) id
  · rcases hmc with q | q
    · have : m = cb := h.idsUnique m hm cb hcb q
      subst this
      exact .inr ⟨p1, x, hx, x1, x2, x3, x4⟩
    · rcases strictAnc_parent_cases h hcb q with q' | q'
      · have : m = x := h.idsUnique m hm x hx (q'.trans x1.symm)
        subst this
        exact .inl ⟨x2, x3⟩
      · rw [← x1] at q'
        exact absurd (no_between_child h hx x2 h0m q') id

/-- **An inbox fixed after the key came out means a proposer signed twice.**

With fewer corrupt members than the threshold: if a ticket ran, and the block that committed the inbox it
ran was built when the key of `B_0` was already out, then two different blocks share the slot after `B_0` or
the slot after that. The proposer of a slot signs its blocks, so the two are evidence against it. -/
theorem case3_requires_same_slot_equivocation {cfg : ForkCfg} (hadj : cfg.enforceAdjacency = true)
    (hbad : cfg.badMembers.length < cfg.threshold) {st : ForkState}
    (r : ForkRuns cfg (forkGenesis cfg) st) :
    ∀ b ∈ st.blocks, ∀ c inb e, b.status = .executed c inb e →
      ∀ cb ∈ st.blocks, cb.id = c → cb.postRelease = true → SameSlotEquivocation cfg st := by
  intro b hb c inb e hst cb' hcb' hcid' hpost
  have h := forkRuns_inv r
  obtain ⟨cb, hcb, eb, heb, hcid, -, -, hcst⟩ := h.executedShape b hb c inb e hst
  have : cb' = cb := h.idsUnique cb' hcb' cb hcb (hcid'.trans hcid.symm)
  subst this
  have hcommit : commitsInbox cb' = true := by
    unfold commitsInbox
    rcases hcst with q | q
    · rw [q]; simp [hcid]
    · rw [q]
  obtain ⟨rel, hrel, hn, hlt⟩ := h.postRelease cb' hcb' hpost hbad
  obtain ⟨t, ht, -, htc, htlt⟩ := h.honestTrigger rel hrel hn
  have hne : t ≠ cb' := fun q => by subst q; omega
  rcases commit_block_position h hadj ht htc with ⟨t1, -, t3⟩ | ⟨t1, x, hx, -, -, x3, -, x5⟩ <;>
    rcases commit_block_position h hadj hcb' hcommit with ⟨c1, -, c3⟩ | ⟨c1, y, hy, -, -, y3, -, y5⟩
  · exact ⟨t, ht, cb', hcb', hne, t1.trans c1.symm, .inl t1⟩
  · exact ⟨t, ht, y, hy, fun q => t3 (q ▸ y5), t1.trans y3.symm, .inl t1⟩
  · exact ⟨x, hx, cb', hcb', fun q => c3 (q ▸ x5), x3.trans c1.symm, .inl x3⟩
  · exact ⟨t, ht, cb', hcb', hne, t1.trans c1.symm, .inr t1⟩

/-- **No transaction of its own slips in after the key.** Under the same assumptions, a block strictly between
`B_0` and the block where the ticket ran, built with the key out and running transactions of its own, means a
proposer signed twice. -/
theorem post_release_payload_requires_equivocation {cfg : ForkCfg} (hadj : cfg.enforceAdjacency = true)
    (hbad : cfg.badMembers.length < cfg.threshold) {st : ForkState}
    (r : ForkRuns cfg (forkGenesis cfg) st) :
    ∀ b ∈ st.blocks, ∀ c inb e, b.status = .executed c inb e →
      ∀ m ∈ st.blocks, StrictBetween st 0 m.id e → m.postRelease = true → m.ordinary = true →
        SameSlotEquivocation cfg st := by
  intro b hb c inb e hst m hm ⟨h0m, hme⟩ hpost hord
  have h := forkRuns_inv r
  obtain ⟨cb, hcb, eb, heb, hcid, heid, hepar, hcst⟩ := h.executedShape b hb c inb e hst
  have hcommit : commitsInbox cb = true := by
    unfold commitsInbox
    rcases hcst with q | q
    · rw [q]; simp [hcid]
    · rw [q]
  have hme' : StrictAnc st m.id eb.id := heid ▸ hme
  have hmc : m.id = cb.id ∨ StrictAnc st m.id cb.id := by
    rcases strictAnc_parent_cases h heb hme' with q | q
    · exact .inl (q.trans (hepar.trans hcid.symm))
    · exact .inr (by rw [hepar, ← hcid] at q; exact q)
  have hmcb : m = cb := by
    rcases hmc with q | q
    · exact h.idsUnique m hm cb hcb q
    · rcases commit_block_position h hadj hcb hcommit with ⟨-, p2, -⟩ | ⟨-, x, hx, x1, x2, -, x4, -⟩
      · exact absurd (no_between_child h hcb p2 h0m q) id
      · rcases strictAnc_parent_cases h hcb q with q' | q'
        · have : m = x := h.idsUnique m hm x hx (q'.trans x1.symm)
          subst this
          rw [x4] at hord
          cases hord
        · rw [← x1] at q'
          exact absurd (no_between_child h hx x2 h0m q') id
  subst hmcb
  exact case3_requires_same_slot_equivocation hadj hbad r b hb c inb e hst m hm hcid hpost

/-- **Refusals of a block tie the key to that block.**

If `refusalQuorum` members refused block `x`, and the key of `B_0` is out all the same, then an honest member
gave its share for a block built on `x`. A key that came out on the strength of any other block would need an
honest member that refused `x` and released elsewhere, and there is none. So a fresh inbox taken under a
refusal certificate of `x` was fixed by a block on `x` before that honest share. -/
theorem refusal_certificate_binds_release {cfg : ForkCfg} {st : ForkState}
    (r : ForkRuns cfg (forkGenesis cfg) st) {x : Nat} (hcert : refusalCert cfg st x = true)
    (hkey : keyReleased cfg st = true) :
    ∃ rel ∈ st.releases, cfg.badMembers.contains rel.member = false ∧
      ∃ t ∈ st.blocks, t.id = rel.trigger ∧ t.parent = x := by
  have h := forkRuns_inv r
  have hA : refusalQuorum cfg ≤ refusedCount cfg st x := of_decide_eq_true hcert
  have hB : cfg.threshold ≤ releasedCount cfg st := of_decide_eq_true hkey
  unfold refusalQuorum refusedCount at hA
  unfold releasedCount at hB
  obtain ⟨i, iA, iB, inb⟩ := common_member (bad := cfg.badMembers) (n := cfg.committeeSize)
    (A := (List.range cfg.committeeSize).filter fun m => st.refusals.any fun r => r.member == m && r.block == x)
    (B := (List.range cfg.committeeSize).filter fun m => st.releases.any fun r => r.member == m)
    (nodup_range_filter _ _) (nodup_range_filter _ _)
    (fun i hi => List.mem_range.1 (List.mem_filter.1 hi).1)
    (fun i hi => List.mem_range.1 (List.mem_filter.1 hi).1) (by omega)
  obtain ⟨rf, hrf, hrfeq⟩ := List.any_eq_true.1 (List.mem_filter.1 iA).2
  obtain ⟨rel, hrel, hreleq⟩ := List.any_eq_true.1 (List.mem_filter.1 iB).2
  have hrf2 : rf.member = i ∧ rf.block = x := by simpa using hrfeq
  have hrel2 : rel.member = i := by simpa using hreleq
  have hn : cfg.badMembers.contains rel.member = false := by
    cases hc : cfg.badMembers.contains rel.member with
    | false => rfl
    | true => exact absurd (hrel2 ▸ List.contains_iff_mem.1 hc) inb
  obtain ⟨t, ht, t1, t2⟩ := h.releaseAfterRefusal rel hrel rf hrf hn (hrel2.trans hrf2.1.symm)
  exact ⟨rel, hrel, hn, t, ht, t1, t2.trans hrf2.2⟩

/-- **A committed inbox is final.**

Take any state a run reaches and a block in it that committed an inbox. In every continuation of the run,
whatever is released, refused or proposed and in whatever slot, each block built on that block runs the
ticket at its top with exactly that inbox. No block on it is void, none leaves the ticket out, none runs
another inbox. -/
theorem committed_inbox_is_final {cfg : ForkCfg} {st st' : ForkState} (h : ForkInv cfg st)
    (r : ForkRuns cfg st st') {b : ForkBlock} (hb : b ∈ st.blocks) {c : Nat} {inb : List Bytes}
    (hst : b.status = .awaiting c inb) :
    ∀ d ∈ st'.blocks, d.parent = b.id → d.status = .executed c inb d.id := by
  intro d hd hpar
  have h' := forkRuns_inv' r h
  have hb' := forkRuns_blocks r b hb
  have hb0 : b.id ≠ 0 := (h.awaitingShape b hb c inb hst).2.1
  have hd0 : d.id ≠ 0 := by
    intro hz
    obtain ⟨b0, hb0m, hb0Id, -, hb0Par, -⟩ := h'.b0
    have heq := h'.idsUnique d hd b0 hb0m (hz.trans hb0Id.symm)
    subst heq
    exact hb0 (hpar.symm.trans hb0Par)
  obtain ⟨p, hp, hpid, -, -, hfol⟩ := h'.parentLt d hd hd0
  have : p = b := h'.idsUnique p hp b hb' (hpid.trans hpar)
  subst this
  exact hfol.1 c inb hst

/-- **Nothing chosen after the key decides what a ticket does.**

In every run with fewer corrupt members than the threshold:

1. An honest member's share came after a block that had committed an inbox.
2. If the key of `B_0` is out, there is such a share.
3. The inbox a ticket ran was committed by a block of its own fork; had that block been built with the key
   out, a proposer signed two blocks for one slot.
4. Once a block has committed an inbox, every block built on it, in any continuation, runs the ticket with
   that inbox (`committed_inbox_is_final`). Which blob of the inbox is the late intent is `openInbox` of the
   inbox and the envelope, so it is fixed too.
5. The slot in which the ticket runs changes nothing, short of its expiry (`resolveTicket_execSlot`).
6. Two statements under the watcher's one-time key do nothing once the inbox is committed. -/
theorem prestaged_no_endogenous_option {cfg : ForkCfg} (hbad : cfg.badMembers.length < cfg.threshold)
    {st : ForkState} (r : ForkRuns cfg (forkGenesis cfg) st) :
    (∀ ev ∈ st.releases, cfg.badMembers.contains ev.member = false →
      ∃ t ∈ st.blocks, t.id = ev.trigger ∧ commitsInbox t = true ∧ t.stepIdx < ev.stepIdx) ∧
    (keyReleased cfg st = true →
      ∃ ev ∈ st.releases, cfg.badMembers.contains ev.member = false ∧
        ∃ t ∈ st.blocks, t.id = ev.trigger ∧ commitsInbox t = true ∧ t.stepIdx < ev.stepIdx) ∧
    (∀ b ∈ st.blocks, ∀ c inb e, b.status = .executed c inb e →
      ∃ cb ∈ st.blocks, cb.id = c ∧ commitsInbox cb = true ∧
        (cb.status = .awaiting c inb ∨ cb.status = .recovering (some inb)) ∧
        (cfg.enforceAdjacency = true → cb.postRelease = true → SameSlotEquivocation cfg st)) ∧
    (∀ b ∈ st.blocks, ∀ c inb, b.status = .awaiting c inb →
      ∀ st', ForkRuns cfg st st' → ∀ d ∈ st'.blocks, d.parent = b.id → d.status = .executed c inb d.id) ∧
    (∀ (C : Ctx) (TC : TicketCtx) (P : Charter) (s : St) (t : PreStagedTicket) (etx : SpentTicketEtx)
        (b1Slot : Nat) (etxSeen : Bool) (cSidecar : Bytes) (inbox : List Bytes) (e₁ e₂ : Nat),
      (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar inbox e₁).1 ≠ .rejectedExpired →
      (resolveTicket C TC P s t etx b1Slot etxSeen cSidecar inbox e₂).1 ≠ .rejectedExpired →
      resolveTicket C TC P s t etx b1Slot etxSeen cSidecar inbox e₁ =
        resolveTicket C TC P s t etx b1Slot etxSeen cSidecar inbox e₂) ∧
    (∀ (TC : TicketCtx) (t : PreStagedTicket) (e₁ e₂ : SpentTicketEtx) (s : St),
      slashWatcher TC t e₁ e₂ true s = none) := by
  have h := forkRuns_inv r
  refine ⟨fun ev hev hn => h.honestTrigger ev hev hn, fun hkr => ?_, fun b hb c inb e hst => ?_,
    fun b hb c inb hst st' r' => committed_inbox_is_final h r' hb hst,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ => resolveTicket_execSlot h₁ h₂, fun _ _ _ _ _ => by simp [slashWatcher]⟩
  · obtain ⟨ev, hev, -, hn⟩ := keyReleased_has_honest hbad hkr
    exact ⟨ev, hev, hn, h.honestTrigger ev hev hn⟩
  · obtain ⟨cb, hcb, eb, heb, hcid, -, -, hcst⟩ := h.executedShape b hb c inb e hst
    have hcommit : commitsInbox cb = true := by
      unfold commitsInbox
      rcases hcst with q | q
      · rw [q]; simp [hcid]
      · rw [q]
    exact ⟨cb, hcb, hcid, hcommit, hcst, fun hadj hpost =>
      case3_requires_same_slot_equivocation hadj hbad r b hb c inb e hst cb hcb hcid hpost⟩

/-! ### Runs that exist

Each theorem above is about every run. These are particular runs: one in which the ticket runs across an
empty slot while a late sibling is void, one for each way the conclusions above can fail when an assumption is
dropped, and the two recoveries from a rejected payload. -/

instance (cfg : ForkCfg) (st : ForkState) : Decidable (SameSlotEquivocation cfg st) := by
  unfold SameSlotEquivocation; exact inferInstance

/-- The actions in order from the state after `B_0`. -/
def runFork (cfg : ForkCfg) : List ForkAction → Option ForkState :=
  go (forkGenesis cfg)
where
  go (st : ForkState) : List ForkAction → Option ForkState
    | [] => some st
    | a :: rest => match forkStep cfg st a with
      | some st' => go st' rest
      | none => none

theorem runFork_go_runs {cfg : ForkCfg} : ∀ (acts : List ForkAction) {st st' : ForkState},
    runFork.go cfg st acts = some st' → ForkRuns cfg st st'
  | [], _, _, h => by cases h; exact .refl _
  | a :: rest, st, st', h => by
    simp only [runFork.go] at h
    cases hs : forkStep cfg st a with
    | none => rw [hs] at h; cases h
    | some mid =>
      rw [hs] at h
      exact .step a hs (runFork_go_runs rest h)

def statusOf (st : ForkState) (id : Nat) : Option ForkStatus :=
  (findBlock st id).map (·.status)

/-- Four members, three to open, member 3 corrupt; `B_0` in slot 100. Three refusals make a certificate. -/
def toyForkCfg (enforceAdj : Bool) : ForkCfg where
  enforceAdjacency := enforceAdj
  committeeSize := 4
  threshold := 3
  badMembers := [3]
  b0Slot := 100

/-- Block 1 in slot 101 commits an inbox and three members release. A sibling on `B_0` in slot 102 comes too
late. Slot 102 stays empty on the first fork, and block 3 in slot 103 runs the ticket. -/
def toyMultiForkActs : List ForkAction :=
  [ .propose 0 101 true true true [[0xAB]] false
  , .honestRelease 0 1
  , .honestRelease 1 1
  , .honestRelease 2 1
  , .propose 0 102 true true true [[0xCD]] false
  , .propose 1 103 true true true [] false ]

theorem toy_asymmetric_adjacency_witness :
    ∃ st, ForkRuns (toyForkCfg true) (forkGenesis (toyForkCfg true)) st ∧
      keyReleased (toyForkCfg true) st = true ∧
      statusOf st 2 = some (.void .missedAdjacentSlot) ∧
      statusOf st 3 = some (.executed 1 [[0xAB]] 3) := by
  let st := (runFork (toyForkCfg true) toyMultiForkActs).get (by decide)
  have h : runFork (toyForkCfg true) toyMultiForkActs = some st := by decide
  exact ⟨st, runFork_go_runs toyMultiForkActs h, by decide, by decide, by decide⟩

/-- The same run without the rule of the next slot. The sibling in slot 102, built with the key out, commits
an inbox of its own and block 3 runs it. -/
def toyCase4ToothActs : List ForkAction :=
  [ .propose 0 101 true true true [[0xAB]] false
  , .honestRelease 0 1
  , .honestRelease 1 1
  , .honestRelease 2 1
  , .propose 0 102 true true true [[0xCD]] false
  , .propose 2 103 true true true [] false ]

/-- **Without the rule, a late fork runs an inbox chosen after the key, and nobody signed twice.** -/
theorem case4_without_adjacency_tooth :
    ∃ st m, ForkRuns (toyForkCfg false) (forkGenesis (toyForkCfg false)) st ∧
      statusOf st 3 = some (.executed 2 [[0xCD]] 3) ∧
      m ∈ st.blocks ∧ StrictBetween st 0 m.id 3 ∧ m.slot = 102 ∧
      m.postRelease = true ∧ m.ordinary = true ∧
      ¬ SameSlotEquivocation (toyForkCfg false) st := by
  let st := (runFork (toyForkCfg false) toyCase4ToothActs).get (by decide)
  have h : runFork (toyForkCfg false) toyCase4ToothActs = some st := by decide
  let m : ForkBlock := ⟨2, 102, 0, true, true, .awaiting 2 [[0xCD]], 5⟩
  let b3 : ForkBlock := ⟨3, 103, 2, true, true, .executed 2 [[0xCD]] 3, 6⟩
  have hm : m ∈ st.blocks := by decide
  have hb3 : b3 ∈ st.blocks := by decide
  exact ⟨st, m, runFork_go_runs toyCase4ToothActs h, by decide, hm,
    ⟨.parent hm (by decide), .parent hb3 (by decide)⟩, rfl, rfl, rfl, by decide⟩

/-- The rule is on. The proposer of slot 101 signs a second block there once the key is out, with an inbox
of its own, and block 3 runs it. -/
def toyCase3Acts : List ForkAction :=
  [ .propose 0 101 true true true [[0xAB]] false
  , .honestRelease 0 1
  , .honestRelease 1 1
  , .honestRelease 2 1
  , .propose 0 101 true true true [[0xCD]] false
  , .propose 2 102 true true true [] false ]

/-- **With the rule, the same harm is done only by signing two blocks for slot 101.** The run exists, so
`case3_requires_same_slot_equivocation` cannot conclude more than it does; and its conclusion holds here of
blocks 1 and 2. -/
theorem case3_same_slot_equivocation_witness :
    ∃ st cb, ForkRuns (toyForkCfg true) (forkGenesis (toyForkCfg true)) st ∧
      statusOf st 3 = some (.executed 2 [[0xCD]] 3) ∧
      cb ∈ st.blocks ∧ cb.id = 2 ∧ cb.slot = 101 ∧ cb.postRelease = true ∧ cb.ordinary = true ∧
      SameSlotEquivocation (toyForkCfg true) st := by
  let st := (runFork (toyForkCfg true) toyCase3Acts).get (by decide)
  have h : runFork (toyForkCfg true) toyCase3Acts = some st := by decide
  let cb : ForkBlock := ⟨2, 101, 0, true, true, .awaiting 2 [[0xCD]], 5⟩
  exact ⟨st, cb, runFork_go_runs toyCase3Acts h, by decide, by decide, rfl, rfl, rfl, rfl, by decide⟩

/-- Block 1 in slot 101 has a rejected payload and committed nothing. Members 0 and 1 refuse it. -/
def toyRejectedActs : List ForkAction :=
  [ .propose 0 101 false true true [] false
  , .honestRefuse 0 1
  , .honestRefuse 1 1 ]

/-- **The second batch after a rejected payload that committed nothing.**

1. Two refusals are not a certificate: no block on block 1 may take a fresh inbox.
2. With a third, block 2 in slot 102 commits a fresh inbox; the members that refused block 1 release for
   block 2, which is built on it; block 3 runs that inbox, across an empty slot.
3. A member that refused block 1 gives nothing for a second block that the proposer of slot 101 signs.
4. A block on block 1 later than slot 102 voids the ticket. -/
theorem toy_two_batch_recovery :
    runFork (toyForkCfg true) (toyRejectedActs ++ [.propose 1 102 true true true [[0xEE]] false]) = none ∧
    (∃ st, ForkRuns (toyForkCfg true) (forkGenesis (toyForkCfg true)) st ∧
      statusOf st 1 = some (.recovering none) ∧
      statusOf st 2 = some (.awaiting 2 [[0xEE]]) ∧
      statusOf st 3 = some (.executed 2 [[0xEE]] 3) ∧
      refusalCert (toyForkCfg true) st 1 = true ∧ keyReleased (toyForkCfg true) st = true) ∧
    runFork (toyForkCfg true) (toyRejectedActs ++
      [.corruptRefuse 3 1, .propose 0 101 true true true [[0x11]] false, .honestRelease 0 2]) = none ∧
    (runFork (toyForkCfg true) (toyRejectedActs ++
      [.corruptRefuse 3 1, .propose 1 103 true true true [[0xEE]] false])).bind (statusOf · 2) =
        some (.void .recoveryExpired) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  let acts := toyRejectedActs ++
    [.corruptRefuse 3 1, .propose 1 102 true true true [[0xEE]] false, .honestRelease 0 2, .honestRelease 1 2,
      .corruptRelease 3, .propose 2 104 true true true [] false]
  let st := (runFork (toyForkCfg true) acts).get (by decide)
  have h : runFork (toyForkCfg true) acts = some st := by decide
  exact ⟨st, runFork_go_runs acts h, by decide, by decide, by decide, by decide, by decide⟩

/-- **The first batch after a rejected payload whose header committed the inbox.** Block 1's payload is
rejected, its header committed `[[0xAB]]`, and members release. Block 2 in slot 102 proposes another inbox;
what runs at its top is the one block 1 committed. -/
theorem toy_attested_inbox_carryover :
    (runFork (toyForkCfg true)
      [ .propose 0 101 false true true [[0xAB]] true
      , .honestRelease 0 1
      , .honestRelease 1 1
      , .honestRelease 2 1
      , .propose 1 102 true true true [[0xFF]] false ]).bind (statusOf · 2) =
        some (.executed 1 [[0xAB]] 2) := by decide

/-- Asset 0 to place 5, ten at most, until slot 105. -/
def toyBounds : IntentBounds where
  allowedTarget := fun to => to == 5
  allowedAsset := fun a => a == 0
  maxSpendDelta := 10
  allowApprovals := false
  expiresSlot := 105

def toyEnv : TicketEnvelope where
  ticketId := 42
  hot := true
  kLate := [0x44]
  lateAuthPk := [0x77]
  bounds := toyBounds
  approval := signAt toy.keys.devices
    ⟨8, toyP.walletId, 42, toy.freezeEpoch, toy.keyEpoch, toyC.limitsDigest toy.limits, 9⟩ [1]

/-- Primitives without security. Blobs `[1]` and `[2]` are the trader's: they open under `kLate` and carry a
signature that starts with `lateAuthPk`. Blob `[3]` is what somebody who read `kLate` can make: it opens, and
its signature is not the trader's. -/
def toyTC : TicketCtx where
  envDigest := fun _ _ _ _ _ _ => 9
  comEnv := fun tid wid mg _ env => tid + wid + mg + (if env.hot then 1 else 0) + env.bounds.maxSpendDelta
  slotUnwrap := fun b => if b == [0x33] then some [0x33] else none
  sidecarOpen := fun kt _ sc => if kt == [0x33] && sc == [0x55] then some toyEnv else none
  lateOpen := fun kl _ blob =>
    if kl == [0x44] && blob == [0x01] then some ([.transfer 0 5 10], [0x77, 0x01])
    else if kl == [0x44] && blob == [0x02] then some ([.transfer 0 5 11], [0x77, 0x02])
    else if kl == [0x44] && blob == [0x03] then some ([.transfer 0 5 10], [0x00, 0x03])
    else none
  lateVerify := fun pk _ _ sig => sig.take 1 == pk
  otsVerify := fun pk msg sig => sig == pk ++ msg
  etxBytes := fun e => [UInt8.ofNat e.ticketId, UInt8.ofNat e.b0Slot, UInt8.ofNat e.b0Hash]

def toyTicket : PreStagedTicket where
  ticketId := 42
  walletId := toyP.walletId
  maxGas := 150000
  otsPk := [0x99]
  comEnv := toyTC.comEnv 42 toyP.walletId 150000 [0x99] toyEnv

def toyEtxA : SpentTicketEtx :=
  ⟨42, 100, 1, [0x33], [0x99, 42, 100, 1]⟩

def toyEtxB : SpentTicketEtx :=
  ⟨42, 100, 2, [0x33], [0x99, 42, 100, 2]⟩

/-- What the toy ticket sent, if it ran, and the wallet's balance of asset 0 and nonce after it. -/
def toyRun (TC : TicketCtx) (b1Slot : Nat) (inbox : List Bytes) (execSlot : Nat) : Option Nat × Nat × Nat :=
  match resolveTicket toyC TC toyP toy toyTicket toyEtxA b1Slot true [0x55] inbox execSlot with
  | (.executed effs, s') => (some (spendDelta effs), s'.bal 0, s'.nonce)
  | (_, s') => (none, s'.bal 0, s'.nonce)

/-- The trader's intent runs, past a blob that only opens. A blob that only opens does nothing. An intent
past the bounds does nothing. A missed slot does nothing. The slot of the run does not matter until the
expiry. Two statements void the ticket before the inbox is committed and not after. -/
theorem toy_prestaged_ticket_witness :
    toyRun toyTC 101 [[0x03], [0x01]] 102 = (some 10, 990, 1) ∧
    toyRun toyTC 101 [[0x03]] 102 = (none, 1000, 0) ∧
    toyRun toyTC 101 [[0x02]] 102 = (none, 1000, 0) ∧
    toyRun toyTC 102 [[0x01]] 103 = (none, 1000, 0) ∧
    toyRun toyTC 101 [[0x01]] 105 = (some 10, 990, 1) ∧
    toyRun toyTC 101 [[0x01]] 106 = (none, 1000, 0) ∧
    (slashWatcher toyTC toyTicket toyEtxA toyEtxB false toy).isSome = true ∧
    (slashWatcher toyTC toyTicket toyEtxA toyEtxB true toy).isSome = false := by decide

/-- **The signature is what stops the watcher.** Take the same ticket with the check of the late signature
removed, so that a blob that opens under `kLate` is an intent, as in a design that keeps `kLate` for
authority. The blob that the reader of `kLate` made then moves ten out of the wallet. -/
theorem late_signature_is_what_stops_the_watcher :
    toyRun { toyTC with lateVerify := fun _ _ _ _ => true } 101 [[0x03]] 102 = (some 10, 990, 1) ∧
    toyRun toyTC 101 [[0x03]] 102 = (none, 1000, 0) := by decide

end PanZk.Bushel.WalletAuthority

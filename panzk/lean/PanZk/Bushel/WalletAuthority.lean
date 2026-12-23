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

/-- The cold gate and the witnesses exit at once, frozen or not. -/
theorem cold_exit_now (hs : Small C P s) {l : List Nat} (hl : ColdDevices C s l) {bw bc : List Nat} {u : Nat}
    (hw : Standing C P bw bc u) :
    ∃ ap wap t, step C P s (.cold .exit ap wap) = some t ∧ t.clock = s.clock ∧
      ∀ a, t.bal a = 0 ∧ t.haven a = s.haven a + s.bal a := by
  have hm : (coldMsg C P s .exit).Fits :=
    ⟨by show 2 < 256 ^ 1; decide, hs.wallet, hs.coldNonce, by show 0 < 256 ^ 8; decide, hs.keyEpoch, hs.limits _, hs.cold _⟩
  obtain ⟨ap, ha⟩ := gate_of hm hl.nodup hl.gate hl.signs
  obtain ⟨wap, hv⟩ := witnessed_of hm bw hw.wits hw.signs
  exact ⟨ap, wap, exited s, by simp only [step, ha, hv, and_self, ↓reduceIte, applyCold], rfl, fun a => ⟨rfl, rfl⟩⟩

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
  exact ⟨ap, wap, rotated s ks, by simp only [step, hk, ha, hv, and_self, ↓reduceIte], rfl, rfl, Nat.zero_le _⟩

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
  refine ⟨_, .call (.queueExit ap) trivial (by simp only [step, ha, ↓reduceIte]; rfl)
    (.call (.tick (s.clock + P.timelock) rels) trivial (by simp only [step, ht, Nat.le_add_right, and_self, ↓reduceIte]; rfl)
      (.call .runExit trivial (by simp only [step, Nat.le_refl, ↓reduceIte]; rfl) (.refl _))), rfl, fun a => ⟨rfl, rfl⟩⟩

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

end PanZk.Bushel.WalletAuthority

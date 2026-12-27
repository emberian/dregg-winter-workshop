import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Dsig.Emit.MlDsa.Spec

/-!
# A post-quantum smart wallet: device quorums, decoded spend policy, event-gated recovery

One wallet as a state machine (`step`), parametric in the signature check and instantiated
with FIPS 204 ML-DSA-65 as `Dsig.Emit.MlDsa.verify` (`mldsa65`). The wallet holds one
token account under a spend policy and is operated by `n` devices, each with its own
ML-DSA-65 key (a phone or laptop secure element). Nothing in the state is a key of anyone
else: there is no coordinator, no pause key and no guardian share of any signing key.

* **Device quorums.** An authorized call carries an `Approval`: device positions with one
  signature each over the 121-byte `encodeAuth` of the call's `AuthMsg`. The positions are
  distinct and every signature verifies under the key at its position (`step_quorum`), so a
  receipt says which devices signed. A device is replaced by `rotate`, which moves the
  keyset to its next epoch; no other key changes.
* **The signed message binds the state.** `AuthMsg` holds the operation, the wallet, the
  nonce, the freeze epoch, the keyset epoch, the policy digest and the call digest;
  `encodeAuth` is injective on messages whose fields fit their widths (`encodeAuth_inj`).
  Every sequenced call consumes the nonce; vouchers (`redeem`) are one-shot by id. No signed
  message is accepted twice along any run (`accepted_message_never_reaccepted`).
* **Freeze revokes vouchers.** `freeze` (by `freezeK` devices, typically one) moves the
  freeze epoch, and every later accepted call verifies its signatures over bytes that differ
  from every message signed at an earlier epoch (`epoch_monotonic_blocks_revoked_voucher`).
* **Decoded spend policy.** Calls are decoded SPL instructions (`Ix`). A transfer is charged
  its amount; an `Approve`, which replaces the delegate's allowance, is charged the increase
  of the allowance; anything the decoder does not bound is refused. Along every run that
  interleaves wallet calls with arbitrary delegate pulls, deposits and clock ticks, what left
  the account since the window began, plus the allowance still outstanding, stays within the
  cap (`policy_caps_total_outflow_including_delegates`).
* **Recovery on an event.** Each of the wallet's posters (its guardians, or whoever the owner
  named) may post a recovery request naming a new keyset, in a slot of its own: a post replaces
  the poster's own request and touches no other (`other_posts_do_not_block`), so with the devices
  lost one poster who does its part is enough, whatever the others post. A request can be
  finished only after the wallet's base delay (the recovery event), while no device quorum
  has cancelled it, and only under a monotone formula of threshold gates over guardian seed
  releases (Construction A of `pqtr-sched`: each guardian commits a Keccak tree of per-event
  leaves; a release is the 64-byte seed of the event's leaf and its path) and further
  timelocks. Guardians hold no share of any key before or after; their releases are read by
  `finishRecovery` only, which needs the event and moves no funds
  (`guardians_cannot_spend_before_event`). The freeze state changes only on device
  signatures of the current keyset (`no_coordinator_freeze_authority`).
* **Stripped batches.** A batch of calls without signatures, executed with one proof of the
  statements `runStripped` collects, ends in the state the signed calls reach under some
  approvals, given the proof system's knowledge soundness (`stripped_run_sound`); a signed
  run yields statements its approvals satisfy (`stripped_run_complete`). Under ML-DSA-65
  each signature is 3,309 bytes (`mldsa65_lengths`, from the specification's length check),
  so a `k`-device call carries at least `3,310 k` authorization bytes on L1 and none in the
  stripped batch (`stripped_sig_da_savings`).

`Design` switches off one mechanism at a time; `Design.full` is the wallet. Three teeth run
the same calls with one switch off and show that the theorem needing it then fails; the
fourth shows that two lost devices of a 3-of-4 wallet refuse every quorum call, and
`recovery_unsticks_lost_devices` that the recovery path brings such a wallet back.

Not modelled: the guardians' ML-KEM keys behind each leaf (a release is checked by its seed
hash and path only, as `pqtr_sched::Release::verify` does), and a hash-based one-time
signature per device. `mldsa65` reads two SHAKE256 blocks in SampleInBall, as the residue
circuit does, so it refuses the rare FIPS 204 signature whose challenge needs a third.
-/

namespace PanZk.Bushel.PqSmartWallet

set_option autoImplicit false

abbrev Bytes := List UInt8

/-! ## The signed message -/

/-- `n` as `k` little-endian bytes. -/
def le : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: le k (n / 256)

theorem le_length : ∀ k n, (le k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [le, le_length k (n / 256)]

theorem le_inj : ∀ k a b, a < 256 ^ k → b < 256 ^ k → le k a = le k b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | k + 1, a, b, ha, hb, h => by
    simp only [le, List.cons.injEq] at h
    obtain ⟨h0, h1⟩ := h
    have hm : a % 256 = b % 256 := by
      have := congrArg UInt8.toNat h0
      simpa [UInt8.toNat_ofNat'] using this
    have hk : ∀ x, x < 256 ^ (k + 1) → x / 256 < 256 ^ k := fun x hx =>
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [← Nat.pow_succ]; exact hx)
    have hd := le_inj k _ _ (hk a ha) (hk b hb) h1
    omega

/-- What the devices of a wallet sign for one call. `op` is the operation (`Op`), `nonce`
is the wallet's sequence number, or the voucher id for a voucher. -/
structure AuthMsg where
  op : Nat
  walletId : Nat
  nonce : Nat
  freezeEpoch : Nat
  keysetEpoch : Nat
  policyDigest : Nat
  callDigest : Nat
  deriving DecidableEq, Repr

/-- Every field within its width in `encodeAuth`. -/
def AuthMsg.Fits (m : AuthMsg) : Prop :=
  m.op < 256 ^ 1 ∧ m.walletId < 256 ^ 32 ∧ m.nonce < 256 ^ 8 ∧ m.freezeEpoch < 256 ^ 8 ∧
    m.keysetEpoch < 256 ^ 8 ∧ m.policyDigest < 256 ^ 32 ∧ m.callDigest < 256 ^ 32

instance (m : AuthMsg) : Decidable m.Fits := by unfold AuthMsg.Fits; exact inferInstance

/-- The 121 signed bytes: `op ‖ walletId ‖ nonce ‖ freezeEpoch ‖ keysetEpoch ‖ policyDigest ‖
callDigest`, little-endian, widths 1, 32, 8, 8, 8, 32, 32. -/
def encodeAuth (m : AuthMsg) : Bytes :=
  le 1 m.op ++ le 32 m.walletId ++ le 8 m.nonce ++ le 8 m.freezeEpoch ++ le 8 m.keysetEpoch ++
    le 32 m.policyDigest ++ le 32 m.callDigest

theorem encodeAuth_length (m : AuthMsg) : (encodeAuth m).length = 121 := by
  simp [encodeAuth, le_length]

theorem encodeAuth_inj {m m' : AuthMsg} (hm : m.Fits) (hm' : m'.Fits)
    (h : encodeAuth m = encodeAuth m') : m = m' := by
  cases m with
  | mk o w n f e p c =>
  cases m' with
  | mk o' w' n' f' e' p' c' =>
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hm
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm'
  simp only [encodeAuth] at h
  obtain ⟨h, h7⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h, h6⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h, h5⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h, h4⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h, h3⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp [le_length])
  simp only [AuthMsg.mk.injEq]
  exact ⟨le_inj _ _ _ a1 b1 h1, le_inj _ _ _ a2 b2 h2, le_inj _ _ _ a3 b3 h3,
    le_inj _ _ _ a4 b4 h4, le_inj _ _ _ a5 b5 h5, le_inj _ _ _ a6 b6 h6, le_inj _ _ _ a7 b7 h7⟩

/-- A fixed message; `sampleMsg_encoding` spells out its 121 bytes. -/
def sampleMsg : AuthMsg :=
  { op := 0, walletId := 0x5157, nonce := 7, freezeEpoch := 2, keysetEpoch := 1,
    policyDigest := 0xa1, callDigest := 0xc0ffee }

theorem sampleMsg_encoding :
    encodeAuth sampleMsg =
      [0, 0x57, 0x51] ++ List.replicate 30 0 ++ [7] ++ List.replicate 7 0 ++ [2] ++
        List.replicate 7 0 ++ [1] ++ List.replicate 7 0 ++ [0xa1] ++ List.replicate 31 0 ++
        [0xee, 0xff, 0xc0] ++ List.replicate 29 0 := by decide

/-! ## ML-DSA-65 as the wallet's signature check -/

/-- The FIPS 204 context string of every wallet signature, `dregg/pq-wallet/v1`. -/
def walletCtx : Bytes :=
  [100, 114, 101, 103, 103, 47, 112, 113, 45, 119, 97, 108, 108, 101, 116, 47, 118, 49]

/-- FIPS 204 `ML-DSA.Verify` for ML-DSA-65 with the wallet's context string
(`Dsig.Emit.MlDsa.verify`; SampleInBall reads two SHAKE256 blocks, as the residue circuit). -/
def mldsa65 (pk msg sig : Bytes) : Bool := Dsig.Emit.MlDsa.verify 2 pk msg walletCtx sig

/-- An accepted ML-DSA-65 signature is 3,309 bytes under a 1,952-byte key. -/
theorem mldsa65_lengths {pk msg sig : Bytes} (h : mldsa65 pk msg sig = true) :
    sig.length = 3309 ∧ pk.length = 1952 := by
  unfold mldsa65 Dsig.Emit.MlDsa.verify at h
  rw [Bool.and_eq_true] at h
  have h2 := h.2
  unfold Dsig.Emit.MlDsa.verifyInternal at h2
  split at h2
  · exact absurd h2 (by decide)
  · rename_i hn
    exact ⟨by omega, by omega⟩

/-! ## Device quorums -/

/-- The wallet's devices, the quorum of a call and the quorum of a freeze. -/
structure Keyset where
  devices : List Bytes
  k : Nat
  freezeK : Nat
  deriving DecidableEq

def Keyset.wellFormed (ks : Keyset) : Bool :=
  decide (1 ≤ ks.k ∧ ks.k ≤ ks.devices.length ∧ 1 ≤ ks.freezeK ∧ ks.freezeK ≤ ks.devices.length)

/-- Device positions with one signature each. -/
abbrev Approval := List (Nat × Bytes)

def distinct : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

theorem distinct_nodup : ∀ l : List Nat, distinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun hx => ?_, distinct_nodup xs h.2⟩
    have := List.contains_iff_mem.2 hx
    rw [h.1] at this
    exact absurd this (by decide)

/-- The signature at a position verifies under the key at that position. -/
def signedBy (sv : Bytes → Bytes → Bytes → Bool) (ks : Keyset) (msg : Bytes)
    (p : Nat × Bytes) : Bool :=
  match ks.devices[p.1]? with
  | some pk => sv pk msg p.2
  | none => false

def quorum (sv : Bytes → Bytes → Bytes → Bool) (ks : Keyset) (msg : Bytes) (need : Nat)
    (ap : Approval) : Bool :=
  decide (need ≤ ap.length) && distinct (ap.map Prod.fst) && ap.all (signedBy sv ks msg)

/-- What a quorum says: at least `need` distinct device positions, each holding a key under
which its signature verifies. -/
theorem quorum_sound {sv : Bytes → Bytes → Bytes → Bool} {ks : Keyset} {msg : Bytes}
    {need : Nat} {ap : Approval} (h : quorum sv ks msg need ap = true) :
    need ≤ ap.length ∧ (ap.map Prod.fst).Nodup ∧
      ∀ p ∈ ap, ∃ pk, ks.devices[p.1]? = some pk ∧ sv pk msg p.2 = true := by
  simp only [quorum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hd⟩, ha⟩ := h
  refine ⟨hn, distinct_nodup _ hd, fun p hp => ?_⟩
  have := ha p hp
  unfold signedBy at this
  split at this
  · rename_i pk hpk
    exact ⟨pk, hpk, this⟩
  · exact absurd this (by decide)

/-- Devices whose signatures are not available (lost, or the other side of a split) cannot
be replaced by repeating the available ones: approvals drawn from `avail` positions never
reach a quorum above `avail.length`. -/
theorem quorum_needs_distinct_devices {sv : Bytes → Bytes → Bytes → Bool} {ks : Keyset}
    {msg : Bytes} {need : Nat} {ap : Approval} (avail : List Nat)
    (h : quorum sv ks msg need ap = true) (hav : ∀ p ∈ ap, p.1 ∈ avail) :
    need ≤ avail.length := by
  obtain ⟨hn, hd, _⟩ := quorum_sound h
  have hsub : ap.map Prod.fst ⊆ avail := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
    exact hav p hp
  have := List.Nodup.length_le_of_subset hd hsub
  simp at this
  omega


/-! ## Decoded spend policy -/

/-- The policy of the wallet's token account: its mint, the cap per window and the window
length in clock units. -/
structure Policy where
  mint : Nat
  cap : Nat
  window : Nat
  deriving DecidableEq

/-- A decoded SPL Token / Token-2022 instruction on the wallet's account. `transfer` is
`Transfer`/`TransferChecked`; `approve` is `Approve`/`ApproveChecked`, which sets the
delegate and replaces its allowance; `revoke` is `Revoke`. `other` is every instruction the
decoder does not bound (`SetAuthority`, `CloseAccount`, other programs), refused. -/
inductive Ix where
  | transfer (mint amount : Nat)
  | approve (mint delegate amount : Nat)
  | revoke (mint : Nat)
  | other (program : Nat) (data : Bytes)
  deriving DecidableEq

/-- The token account: its balance, its delegate and the delegate's allowance. -/
structure Acct where
  balance : Nat
  delegate : Nat
  allowance : Nat
  deriving DecidableEq

/-- Which mechanisms are on. `Design.full` is the wallet; each switch exists for a tooth. -/
structure Design where
  /-- An `Approve` is charged the increase of the allowance. -/
  chargeApprove : Bool
  /-- The signed message carries the freeze epoch. -/
  bindFreezeEpoch : Bool
  /-- Recovery waits for its request's base delay. -/
  gateRecoveryOnEvent : Bool
  deriving DecidableEq

def Design.full : Design := ⟨true, true, true⟩

/-- One instruction against the account under the window's charge `c`: the new charge, the
new account and the amount that left the account. -/
def applyIx (d : Design) (p : Policy) (c : Nat) (a : Acct) : Ix → Option (Nat × Acct × Nat)
  | .transfer m x =>
    if m = p.mint ∧ x ≤ a.balance ∧ c + x ≤ p.cap then
      some (c + x, { a with balance := a.balance - x }, x)
    else none
  | .approve m dl x =>
    let ch := if d.chargeApprove then x - a.allowance else 0
    if m = p.mint ∧ c + ch ≤ p.cap then
      some (c + ch, { a with delegate := dl, allowance := x }, 0)
    else none
  | .revoke m => if m = p.mint then some (c, { a with allowance := 0 }, 0) else none
  | .other _ _ => none

def applyIxs (d : Design) (p : Policy) : Nat → Acct → List Ix → Option (Nat × Acct × Nat)
  | c, a, [] => some (c, a, 0)
  | c, a, ix :: ixs =>
    match applyIx d p c a ix with
    | none => none
    | some (c', a', o) =>
      match applyIxs d p c' a' ixs with
      | none => none
      | some (c'', a'', o') => some (c'', a'', o + o')

theorem applyIx_inv {p : Policy} {c : Nat} {a : Acct} {ix : Ix} {c' : Nat} {a' : Acct}
    {o : Nat} (h : applyIx Design.full p c a ix = some (c', a', o)) (out : Nat)
    (hi : out + a.allowance ≤ c) (hc : c ≤ p.cap) :
    out + o + a'.allowance ≤ c' ∧ c' ≤ p.cap := by
  cases ix with
  | transfer m x =>
    simp only [applyIx] at h
    split at h
    · rename_i hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only
      omega
    · cases h
  | approve m dl x =>
    simp only [applyIx, Design.full, ↓reduceIte] at h
    split at h
    · rename_i hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only
      omega
    · cases h
  | revoke m =>
    simp only [applyIx] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only
      omega
    · cases h
  | other _ _ => cases h

theorem applyIxs_inv {p : Policy} :
    ∀ (ixs : List Ix) (c : Nat) (a : Acct) (c' : Nat) (a' : Acct) (o out : Nat),
      applyIxs Design.full p c a ixs = some (c', a', o) →
      out + a.allowance ≤ c → c ≤ p.cap → out + o + a'.allowance ≤ c' ∧ c' ≤ p.cap
  | [], c, a, c', a', o, out, h, hi, hc => by
    simp only [applyIxs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    omega
  | ix :: ixs, c, a, c', a', o, out, h, hi, hc => by
    simp only [applyIxs] at h
    split at h
    · cases h
    · rename_i c1 a1 o1 h1
      split at h
      · cases h
      · rename_i c2 a2 o2 h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hi1, hc1⟩ := applyIx_inv h1 out hi hc
        have := applyIxs_inv ixs c1 a1 c2 a2 o2 (out + o1) h2 hi1 hc1
        omega

/-! ## Guardians and the recovery formula (Construction A) -/

/-- A guardian's schedule commitment as the wallet stores it (`pqtr_sched::Commitment`): the
member, the chain and epoch of its tags, the leaf count and the Keccak root. -/
structure GuardianRec where
  member : Nat
  chainId : Nat
  epoch : Nat
  count : Nat
  root : Nat
  deriving DecidableEq

/-- A seed release (`pqtr_sched::Release`): the 64-byte seed of the leaf of one tag, the
hash of the key the leaf commits and the leaf's path. -/
structure Release where
  member : Nat
  seed : Bytes
  keyHash : Nat
  index : Nat
  path : List Nat
  deriving DecidableEq

/-- A monotone formula of threshold gates over guardian releases (`guardian i`: guardian `i`
released the request's leaf) and timelocks (`after t`: `t` clock units since the request). -/
inductive Formula where
  | guardian (i : Nat)
  | after (t : Nat)
  | thr (k : Nat) (cs : List Formula)

mutual
def Formula.eval (g : Nat → Bool) (el : Nat) : Formula → Bool
  | .guardian i => g i
  | .after t => decide (t ≤ el)
  | .thr k cs => decide (k ≤ Formula.countTrue g el cs)

def Formula.countTrue (g : Nat → Bool) (el : Nat) : List Formula → Nat
  | [] => 0
  | c :: cs => (if Formula.eval g el c then 1 else 0) + Formula.countTrue g el cs
end

mutual
/-- More releases and more time never turn a satisfied formula into an unsatisfied one. -/
theorem Formula.eval_mono {g g' : Nat → Bool} {el el' : Nat}
    (hg : ∀ i, g i = true → g' i = true) (he : el ≤ el') :
    ∀ f : Formula, Formula.eval g el f = true → Formula.eval g' el' f = true
  | .guardian i, h => hg i h
  | .after t, h => by
    simp only [Formula.eval, decide_eq_true_eq] at *
    omega
  | .thr k cs, h => by
    simp only [Formula.eval, decide_eq_true_eq] at *
    have := Formula.countTrue_mono hg he cs
    omega

theorem Formula.countTrue_mono {g g' : Nat → Bool} {el el' : Nat}
    (hg : ∀ i, g i = true → g' i = true) (he : el ≤ el') :
    ∀ cs : List Formula, Formula.countTrue g el cs ≤ Formula.countTrue g' el' cs
  | [] => Nat.le_refl _
  | c :: cs => by
    have ih := Formula.countTrue_mono hg he cs
    simp only [Formula.countTrue]
    by_cases hc : Formula.eval g el c = true
    · simp only [hc, Formula.eval_mono hg he c hc, ↓reduceIte]
      omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      split <;> omega
end

/-! ## The wallet -/

/-- A recovery request: its lane (the tag every guardian leaf for it is at), the keyset it
installs and when it was posted. -/
structure Request where
  lane : Nat
  newKeyset : Keyset
  postedAt : Nat
  deriving DecidableEq

/-- A poster's place: how many requests it posted, and the one that stands. -/
structure Slot where
  count : Nat
  request : Option Request
  deriving DecidableEq

/-- The lane of the request number `count` of poster `i` among `n`. -/
def laneOf (n i count : Nat) : Nat := i + n * count

/-- Two requests never share a lane. -/
theorem laneOf_inj {n i j c d : Nat} (hi : i < n) (hj : j < n) (h : laneOf n i c = laneOf n j d) :
    i = j ∧ c = d := by
  unfold laneOf at h
  have hm := congrArg (· % n) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hm
  subst hm
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hi) (Nat.add_left_cancel h)⟩

/-- The request that stands in slot `i`. -/
def standing (slots : List Slot) (i : Nat) : Option Request := slots[i]?.bind (·.request)

/-- No request stands; the counts, and so the lanes used up, stay. -/
def clearSlots (slots : List Slot) : List Slot := slots.map fun x => { x with request := none }

theorem standing_clear (slots : List Slot) (i : Nat) : standing (clearSlots slots) i = none := by
  unfold standing clearSlots
  rw [List.getElem?_map]
  cases slots[i]? <;> rfl

/-- Slot `i` after a post of `ks` at time `now`. -/
def postSlot (slots : List Slot) (i : Nat) (ks : Keyset) (now : Nat) : List Slot :=
  match slots[i]? with
  | some x => slots.set i ⟨x.count + 1, some ⟨laneOf slots.length i x.count, ks, now⟩⟩
  | none => slots

theorem standing_post_other {slots : List Slot} {i j : Nat} (h : i ≠ j) (ks : Keyset) (now : Nat) :
    standing (postSlot slots i ks now) j = standing slots j := by
  unfold standing postSlot
  split
  · rw [List.getElem?_set_ne h]
  · rfl

theorem standing_post {slots : List Slot} {i j : Nat} {ks : Keyset} {now : Nat} {r : Request}
    (h : standing (postSlot slots i ks now) j = some r) :
    r.newKeyset = ks ∨ standing slots j = some r := by
  by_cases e : i = j
  · subst e
    unfold standing postSlot at h
    split at h
    · rename_i x hx
      have hl := (List.getElem?_eq_some_iff.1 hx).1
      rw [List.getElem?_set_self hl] at h
      cases h
      exact .inl rfl
    · exact .inr h
  · rw [standing_post_other e] at h
    exact .inr h

structure Wallet where
  walletId : Nat
  keyset : Keyset
  keysetEpoch : Nat
  nonce : Nat
  freezeEpoch : Nat
  frozen : Bool
  policy : Policy
  windowStart : Nat
  /-- What the current window has charged against the cap. -/
  charged : Nat
  /-- Redeemed voucher ids. -/
  spent : List Nat
  guardians : List GuardianRec
  recovery : Formula
  recoveryDelay : Nat
  /-- Who may post a recovery request, each in the slot at its place. -/
  posters : List Bytes
  slots : List Slot

/-- The wallet, its token account, the chain clock and what left the account since the
window began (a ghost: no step reads it). -/
structure Sys where
  w : Wallet
  acct : Acct
  clock : Nat
  outflow : Nat

/-- What the machine is parametric in: the signature check, the digests of policies, calls
and rotations, the check of a guardian release against its commitment and a lane
(`pqtr_sched::Release::verify` at the lane's tag), and the design. -/
structure Ctx where
  sv : Bytes → Bytes → Bytes → Bool
  policyDigest : Policy → Nat
  ixsDigest : List Ix → Nat
  rotateDigest : Keyset → Policy → Nat
  relOk : GuardianRec → Nat → Release → Bool
  design : Design

inductive Call where
  /-- A sequenced spend. -/
  | exec (ixs : List Ix) (ap : Approval)
  /-- A one-shot voucher, signed ahead of time; `vid` is its id. -/
  | redeem (vid : Nat) (ixs : List Ix) (ap : Approval)
  | freeze (ap : Approval)
  | unfreeze (ap : Approval)
  | rotate (ks : Keyset) (p : Policy) (ap : Approval)
  | cancelRecovery (ap : Approval)
  /-- Anyone, once the window has elapsed. -/
  | rollWindow
  /-- Poster `i`, by its signature (`postMsg`). -/
  | postRecovery (i : Nat) (ks : Keyset) (sig : Bytes)
  /-- Anyone, for the request of slot `i`, with guardian releases at their positions. -/
  | finishRecovery (i : Nat) (rels : List (Nat × Release))

def msgOf (C : Ctx) (w : Wallet) (op nonce cd : Nat) : AuthMsg :=
  { op, walletId := w.walletId, nonce,
    freezeEpoch := if C.design.bindFreezeEpoch then w.freezeEpoch else 0,
    keysetEpoch := w.keysetEpoch, policyDigest := C.policyDigest w.policy, callDigest := cd }

/-- What poster `i` signs to post `ks`. Its lane is in it, so a post is accepted once. -/
def postMsg (C : Ctx) (w : Wallet) (i : Nat) (ks : Keyset) : AuthMsg :=
  msgOf C w 6 (laneOf w.slots.length i ((w.slots[i]?.map (·.count)).getD 0)) (C.rotateDigest ks w.policy)

def postOk (C : Ctx) (w : Wallet) (i : Nat) (ks : Keyset) (sig : Bytes) : Bool :=
  match w.posters[i]? with
  | some pk => decide (postMsg C w i ks).Fits && C.sv pk (encodeAuth (postMsg C w i ks)) sig
  | none => false

/-- The message a call is signed over, the device quorum it needs and its approval; `none` for the
calls no device signs. Operations: 0 exec, 1 freeze, 2 unfreeze, 3 rotate, 4 cancel,
5 voucher, 6 post. -/
def Call.auth (C : Ctx) (w : Wallet) : Call → Option (AuthMsg × Nat × Approval)
  | .exec ixs ap => some (msgOf C w 0 w.nonce (C.ixsDigest ixs), w.keyset.k, ap)
  | .redeem vid ixs ap => some (msgOf C w 5 vid (C.ixsDigest ixs), w.keyset.k, ap)
  | .freeze ap => some (msgOf C w 1 w.nonce 0, w.keyset.freezeK, ap)
  | .unfreeze ap => some (msgOf C w 2 w.nonce 0, w.keyset.k, ap)
  | .rotate ks p ap => some (msgOf C w 3 w.nonce (C.rotateDigest ks p), w.keyset.k, ap)
  | .cancelRecovery ap => some (msgOf C w 4 w.nonce 0, w.keyset.k, ap)
  | .rollWindow | .postRecovery .. | .finishRecovery .. => none

def authOk (C : Ctx) (w : Wallet) (c : Call) : Bool :=
  match c.auth C w with
  | some (m, need, ap) => decide m.Fits && quorum C.sv w.keyset (encodeAuth m) need ap
  | none => true

/-- Guardian `i` released the leaf of `lane`. -/
def released (C : Ctx) (w : Wallet) (lane : Nat) (rels : List (Nat × Release)) (i : Nat) :
    Bool :=
  match w.guardians[i]? with
  | some g => rels.any fun r => r.1 == i && C.relOk g lane r.2
  | none => false

/-- The recovery event of the request in slot `i`: it stands there and its base delay has passed. -/
def RecoveryEvent (s : Sys) (i : Nat) (r : Request) : Prop :=
  standing s.w.slots i = some r ∧ r.postedAt + s.w.recoveryDelay ≤ s.clock

def bump (w : Wallet) : Wallet := { w with nonce := w.nonce + 1 }

/-- What an authorized call does. -/
def effect (C : Ctx) (s : Sys) : Call → Option Sys
  | .exec ixs _ =>
    if s.w.frozen then none
    else
      match applyIxs C.design s.w.policy s.w.charged s.acct ixs with
      | none => none
      | some (c', a', o) =>
        some { s with w := { bump s.w with charged := c' }, acct := a', outflow := s.outflow + o }
  | .redeem vid ixs _ =>
    if s.w.frozen ∨ vid ∈ s.w.spent then none
    else
      match applyIxs C.design s.w.policy s.w.charged s.acct ixs with
      | none => none
      | some (c', a', o) =>
        some { s with w := { s.w with charged := c', spent := vid :: s.w.spent }, acct := a',
                      outflow := s.outflow + o }
  | .freeze _ =>
    some { s with w := { bump s.w with freezeEpoch := s.w.freezeEpoch + 1, frozen := true } }
  | .unfreeze _ => if s.w.frozen then some { s with w := { bump s.w with frozen := false } } else none
  | .rotate ks p _ =>
    if ks.wellFormed = false then none
    else if p = s.w.policy then
      some { s with w := { bump s.w with keyset := ks, keysetEpoch := s.w.keysetEpoch + 1,
                                         slots := clearSlots s.w.slots } }
    else if s.acct.allowance = 0 then
      some { s with w := { bump s.w with keyset := ks, keysetEpoch := s.w.keysetEpoch + 1,
                                         slots := clearSlots s.w.slots, policy := p, windowStart := s.clock,
                                         charged := 0 },
                    outflow := 0 }
    else none
  | .cancelRecovery _ => some { s with w := { bump s.w with slots := clearSlots s.w.slots } }
  | .rollWindow =>
    if s.w.windowStart + s.w.policy.window ≤ s.clock then
      some { s with w := { s.w with windowStart := s.clock, charged := s.acct.allowance },
                    outflow := 0 }
    else none
  | .postRecovery i ks sig =>
    if postOk C s.w i ks sig = true ∧ ks.wellFormed = true then
      some { s with w := { s.w with slots := postSlot s.w.slots i ks s.clock } }
    else none
  | .finishRecovery i rels =>
    match standing s.w.slots i with
    | some r =>
      if (C.design.gateRecoveryOnEvent = false ∨ r.postedAt + s.w.recoveryDelay ≤ s.clock) ∧
          Formula.eval (released C s.w r.lane rels) (s.clock - r.postedAt) s.w.recovery = true then
        some { s with w := { s.w with keyset := r.newKeyset, keysetEpoch := s.w.keysetEpoch + 1,
                                      slots := clearSlots s.w.slots } }
      else none
    | none => none

/-- One call: refused unless its quorum signed its message, then its effect. -/
def step (C : Ctx) (s : Sys) (c : Call) : Option Sys :=
  if authOk C s.w c then effect C s c else none

/-- What happens to the account without the wallet: the delegate pulls within its
allowance, someone deposits, the clock moves. -/
inductive Ev where
  | pull (x : Nat)
  | deposit (x : Nat)
  | tick (dt : Nat)

def envStep (s : Sys) : Ev → Option Sys
  | .pull x =>
    if x ≤ s.acct.allowance ∧ x ≤ s.acct.balance then
      some { s with acct := { s.acct with balance := s.acct.balance - x,
                                          allowance := s.acct.allowance - x },
                    outflow := s.outflow + x }
    else none
  | .deposit x => some { s with acct := { s.acct with balance := s.acct.balance + x } }
  | .tick dt => some { s with clock := s.clock + dt }

/-- Every interleaving of accepted calls and account events. -/
inductive Runs (C : Ctx) : Sys → Sys → Prop
  | refl (s : Sys) : Runs C s s
  | call {s s' s'' : Sys} (c : Call) : step C s c = some s' → Runs C s' s'' → Runs C s s''
  | env {s s' s'' : Sys} (e : Ev) : envStep s e = some s' → Runs C s' s'' → Runs C s s''


/-! ## Facts of one step -/

section Facts

variable {C : Ctx} {s s' s'' t : Sys} {c c' : Call}

theorem authOk_of_step (h : step C s c = some s') : authOk C s.w c = true := by
  unfold step at h
  split at h
  · assumption
  · cases h

theorem effect_of_step (h : step C s c = some s') : effect C s c = some s' := by
  unfold step at h
  split at h
  · exact h
  · cases h

/-- An accepted call's message fits its widths and its quorum signed it. -/
theorem step_signed {m : AuthMsg} {need : Nat} {ap : Approval} (h : step C s c = some s')
    (ha : c.auth C s.w = some (m, need, ap)) :
    m.Fits ∧ quorum C.sv s.w.keyset (encodeAuth m) need ap = true := by
  have := authOk_of_step h
  simp only [authOk, ha, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

/-- The receipt of an accepted call names its signers: distinct device positions of the
current keyset, at least the quorum, each with a signature that verifies under its key. -/
theorem step_quorum {m : AuthMsg} {need : Nat} {ap : Approval} (h : step C s c = some s')
    (ha : c.auth C s.w = some (m, need, ap)) :
    m.Fits ∧ need ≤ ap.length ∧ (ap.map Prod.fst).Nodup ∧
      ∀ p ∈ ap, ∃ pk, s.w.keyset.devices[p.1]? = some pk ∧ C.sv pk (encodeAuth m) p.2 = true :=
  let ⟨hf, hq⟩ := step_signed h ha
  ⟨hf, quorum_sound hq⟩

/-- The shape of every signed message: this wallet, its keyset epoch, its freeze epoch (when
bound), and either the wallet's nonce or, for a voucher, the voucher id. -/
theorem auth_shape {w : Wallet} {m : AuthMsg} {need : Nat} {ap : Approval}
    (h : c.auth C w = some (m, need, ap)) :
    m.walletId = w.walletId ∧ m.keysetEpoch = w.keysetEpoch ∧
      m.freezeEpoch = (if C.design.bindFreezeEpoch then w.freezeEpoch else 0) ∧
      ((m.op = 5 ∧ ∃ ixs, c = .redeem m.nonce ixs ap) ∨ (m.op ≠ 5 ∧ m.nonce = w.nonce)) := by
  cases c <;> simp only [Call.auth, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;> simp [msgOf]

theorem step_redeem {vid : Nat} {ixs : List Ix} {ap : Approval}
    (h : step C s (.redeem vid ixs ap) = some s') : vid ∉ s.w.spent ∧ vid ∈ s'.w.spent := by
  have h := effect_of_step h
  simp only [effect] at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · cases h
    · cases h
      exact ⟨fun hv => hn (Or.inr hv), List.mem_cons_self⟩

/-- A sequenced call moves the nonce by one. -/
theorem step_nonce_bump {m : AuthMsg} {need : Nat} {ap : Approval} (h : step C s c = some s')
    (ha : c.auth C s.w = some (m, need, ap)) (hop : m.op ≠ 5) : s'.w.nonce = s.w.nonce + 1 := by
  have h := effect_of_step h
  cases c with
  | exec ixs ap =>
    simp only [effect] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl
  | redeem vid ixs ap =>
    simp only [Call.auth, msgOf, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    exact absurd rfl hop
  | freeze ap => simp only [effect, Option.some.injEq] at h; cases h; rfl
  | unfreeze ap =>
    simp only [effect] at h
    split at h
    · cases h; rfl
    · cases h
  | rotate ks p ap =>
    simp only [effect] at h
    split at h
    · cases h
    · split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · cases h
  | cancelRecovery ap => simp only [effect, Option.some.injEq] at h; cases h; rfl
  | rollWindow => simp [Call.auth] at ha
  | postRecovery _ _ _ => simp [Call.auth] at ha
  | finishRecovery _ _ => simp [Call.auth] at ha

/-- Along one step the nonce, the freeze epoch and the spent vouchers only grow. -/
theorem step_mono (h : step C s c = some s') :
    s.w.nonce ≤ s'.w.nonce ∧ s.w.freezeEpoch ≤ s'.w.freezeEpoch ∧ s.w.spent ⊆ s'.w.spent := by
  have h := effect_of_step h
  cases c with
  | exec ixs ap =>
    simp only [effect] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨Nat.le_succ _, Nat.le_refl _, List.Subset.refl _⟩
  | redeem vid ixs ap =>
    simp only [effect] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, List.subset_cons_self _ _⟩
  | freeze ap =>
    simp only [effect, Option.some.injEq] at h
    cases h; exact ⟨Nat.le_succ _, Nat.le_succ _, List.Subset.refl _⟩
  | unfreeze ap =>
    simp only [effect] at h
    split at h
    · cases h; exact ⟨Nat.le_succ _, Nat.le_refl _, List.Subset.refl _⟩
    · cases h
  | rotate ks p ap =>
    simp only [effect] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨Nat.le_succ _, Nat.le_refl _, List.Subset.refl _⟩
      · split at h
        · cases h; exact ⟨Nat.le_succ _, Nat.le_refl _, List.Subset.refl _⟩
        · cases h
  | cancelRecovery ap => simp only [effect, Option.some.injEq] at h; cases h; exact ⟨Nat.le_succ _, Nat.le_refl _, List.Subset.refl _⟩
  | rollWindow =>
    simp only [effect] at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, List.Subset.refl _⟩
    · cases h
  | postRecovery i ks sig =>
    simp only [effect] at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, List.Subset.refl _⟩
    · cases h
  | finishRecovery i rels =>
    simp only [effect] at h
    split at h
    · split at h
      · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, List.Subset.refl _⟩
      · cases h
    · cases h

theorem envStep_w {e : Ev} (h : envStep s e = some s') : s'.w = s.w := by
  cases e <;> simp only [envStep] at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl
  · cases h; rfl

theorem runs_mono (hr : Runs C s s') :
    s.w.nonce ≤ s'.w.nonce ∧ s.w.freezeEpoch ≤ s'.w.freezeEpoch ∧ s.w.spent ⊆ s'.w.spent := by
  induction hr with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _, List.Subset.refl _⟩
  | call c h _ ih =>
    obtain ⟨a1, a2, a3⟩ := step_mono h
    exact ⟨Nat.le_trans a1 ih.1, Nat.le_trans a2 ih.2.1, List.Subset.trans a3 ih.2.2⟩
  | env e h _ ih =>
    rw [envStep_w h] at ih
    exact ih

end Facts

/-! ## Replay and revocation -/

/-- No signed message is accepted twice: a call accepted at `s` and any call accepted at a
later state `s''` of a run from it are signed over different bytes. Sequenced calls are kept
apart by the nonce, vouchers by the spent ids. -/
theorem accepted_message_never_reaccepted {C : Ctx} {s s' s'' t : Sys} {c c' : Call}
    {m m' : AuthMsg} {need need' : Nat} {ap ap' : Approval}
    (h1 : step C s c = some s') (ha1 : c.auth C s.w = some (m, need, ap))
    (hr : Runs C s' s'')
    (h2 : step C s'' c' = some t) (ha2 : c'.auth C s''.w = some (m', need', ap')) :
    encodeAuth m' ≠ encodeAuth m := by
  intro heq
  have hmm := encodeAuth_inj (step_signed h2 ha2).1 (step_signed h1 ha1).1 heq
  subst hmm
  obtain ⟨hn, -, hsp⟩ := runs_mono hr
  rcases (auth_shape ha1).2.2.2 with ⟨hop, ixs, rfl⟩ | ⟨hop, hnon⟩
  · rcases (auth_shape ha2).2.2.2 with ⟨-, ixs', rfl⟩ | ⟨hop', -⟩
    · exact (step_redeem h2).1 (hsp (step_redeem h1).2)
    · exact hop' hop
  · rcases (auth_shape ha2).2.2.2 with ⟨hop', -⟩ | ⟨-, hnon'⟩
    · exact hop hop'
    · have := step_nonce_bump h1 ha1 hop
      omega

/-- **Freezing revokes every voucher.** A message signed at or before the freeze epoch of
`s` (every message signed at a state before `s` is) is never the signed bytes of a call
accepted after a freeze at `s`, along any run. -/
theorem epoch_monotonic_blocks_revoked_voucher {C : Ctx} (hd : C.design.bindFreezeEpoch = true)
    {s s' s'' t : Sys} {fap : Approval} {c : Call} {m m' : AuthMsg} {need' : Nat}
    {ap' : Approval} (hm : m.Fits) (hv : m.freezeEpoch ≤ s.w.freezeEpoch)
    (hf : step C s (.freeze fap) = some s') (hr : Runs C s' s'')
    (h2 : step C s'' c = some t) (ha2 : c.auth C s''.w = some (m', need', ap')) :
    encodeAuth m' ≠ encodeAuth m := by
  intro heq
  have hmm := encodeAuth_inj (step_signed h2 ha2).1 hm heq
  have hfe : s'.w.freezeEpoch = s.w.freezeEpoch + 1 := by
    have h := effect_of_step hf
    simp only [effect, Option.some.injEq] at h
    cases h; rfl
  have h1 := (runs_mono hr).2.1
  have h3 := (auth_shape ha2).2.2.1
  simp only [hd, ↓reduceIte] at h3
  rw [hmm] at h3
  omega

/-- A frozen wallet spends nothing. -/
theorem frozen_spends_nothing {C : Ctx} {s : Sys} (hfz : s.w.frozen = true) (ixs : List Ix)
    (ap : Approval) (vid : Nat) :
    step C s (.exec ixs ap) = none ∧ step C s (.redeem vid ixs ap) = none := by
  constructor <;> unfold step <;> split <;> simp [effect, hfz]

/-! ## The spend policy over every run -/

/-- What left the account since the window began, plus what the delegate may still pull, is
within what the window charged, which is within the cap. -/
def Inv (s : Sys) : Prop :=
  s.outflow + s.acct.allowance ≤ s.w.charged ∧ s.w.charged ≤ s.w.policy.cap

theorem step_inv {C : Ctx} (hd : C.design = Design.full) {s s' : Sys} {c : Call}
    (h : step C s c = some s') (hi : Inv s) : Inv s' := by
  have h := effect_of_step h
  cases c with
  | exec ixs ap =>
    simp only [effect] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i c' a' o hx
        rw [hd] at hx
        cases h
        exact applyIxs_inv ixs _ _ _ _ _ s.outflow hx hi.1 hi.2
  | redeem vid ixs ap =>
    simp only [effect] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i c' a' o hx
        rw [hd] at hx
        cases h
        exact applyIxs_inv ixs _ _ _ _ _ s.outflow hx hi.1 hi.2
  | freeze ap => simp only [effect, Option.some.injEq] at h; cases h; exact hi
  | unfreeze ap =>
    simp only [effect] at h
    split at h
    · cases h; exact hi
    · cases h
  | rotate ks p ap =>
    simp only [effect] at h
    split at h
    · cases h
    · split at h
      · rename_i hp
        cases h
        exact hi
      · split at h
        · rename_i ha0
          cases h
          exact ⟨by simp [ha0], Nat.zero_le _⟩
        · cases h
  | cancelRecovery ap => simp only [effect, Option.some.injEq] at h; cases h; exact hi
  | rollWindow =>
    simp only [effect] at h
    split at h
    · cases h
      exact ⟨by simp, Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hi.1) hi.2⟩
    · cases h
  | postRecovery i ks sig =>
    simp only [effect] at h
    split at h
    · cases h; exact hi
    · cases h
  | finishRecovery i rels =>
    simp only [effect] at h
    split at h
    · split at h
      · cases h; exact hi
      · cases h
    · cases h

theorem envStep_inv {s s' : Sys} {e : Ev} (h : envStep s e = some s') (hi : Inv s) : Inv s' := by
  cases e with
  | pull x =>
    simp only [envStep] at h
    split at h
    · rename_i hx
      obtain ⟨hx1, -⟩ := hx
      cases h
      have h1 := hi.1
      exact ⟨by simp only; omega, hi.2⟩
    · cases h
  | deposit x => simp only [envStep, Option.some.injEq] at h; cases h; exact hi
  | tick dt => simp only [envStep, Option.some.injEq] at h; cases h; exact hi

theorem runs_inv {C : Ctx} (hd : C.design = Design.full) {s s' : Sys} (hr : Runs C s s')
    (hi : Inv s) : Inv s' := by
  induction hr with
  | refl => exact hi
  | call c h _ ih => exact ih (step_inv hd h hi)
  | env e h _ ih => exact ih (envStep_inv h hi)

/-- **The cap holds against delegates.** From a state within its window's charge (a new
wallet: nothing charged, no allowance), along every interleaving of accepted calls with any
delegate pulls, deposits and clock ticks, what left the account since its window began plus
the allowance still outstanding is at most the cap. -/
theorem policy_caps_total_outflow_including_delegates {C : Ctx} (hd : C.design = Design.full)
    {s s' : Sys} (hi : Inv s) (hr : Runs C s s') :
    s'.outflow + s'.acct.allowance ≤ s'.w.policy.cap :=
  let h := runs_inv hd hr hi
  Nat.le_trans h.1 h.2

theorem fresh_inv {s : Sys} (h0 : s.outflow = 0) (ha : s.acct.allowance = 0)
    (hc : s.w.charged = 0) : Inv s := by
  simp [Inv, h0, ha, hc]

/-! ## No other authority -/

/-- The keysets in force and pending are well formed: every quorum is at least one device. -/
def KeysWF (s : Sys) : Prop :=
  s.w.keyset.wellFormed = true ∧
    ∀ i r, standing s.w.slots i = some r → r.newKeyset.wellFormed = true

theorem wellFormed_pos {ks : Keyset} (h : ks.wellFormed = true) : 1 ≤ ks.k ∧ 1 ≤ ks.freezeK := by
  simp only [Keyset.wellFormed, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.2.1⟩

/-- Rotation validates the replacement and clears all staged requests.
Even the pre-rotation slots need no well-formedness hypothesis. -/
theorem keys_after_rotate {C : Ctx} {s t : Sys} {ks : Keyset} {p : Policy} {ap : Approval}
    (ok : step C s (.rotate ks p ap) = some t) : KeysWF t := by
  have h := effect_of_step ok
  simp only [effect] at h
  split at h
  · cases h
  · rename_i valid
    have good : ks.wellFormed = true := by simpa using valid
    split at h
    · cases h
      exact ⟨good, fun i r hr => by rw [standing_clear] at hr; cases hr⟩
    · split at h
      · cases h
        exact ⟨good, fun i r hr => by rw [standing_clear] at hr; cases hr⟩
      · cases h

theorem step_keysWF {C : Ctx} {s s' : Sys} {c : Call} (h : step C s c = some s')
    (hw : KeysWF s) : KeysWF s' := by
  have ran := h
  have h := effect_of_step h
  cases c with
  | exec ixs ap =>
    simp only [effect] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact hw
  | redeem vid ixs ap =>
    simp only [effect] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact hw
  | freeze ap => simp only [effect, Option.some.injEq] at h; cases h; exact hw
  | unfreeze ap =>
    simp only [effect] at h
    split at h
    · cases h; exact hw
    · cases h
  | rotate ks p ap => exact keys_after_rotate ran
  | cancelRecovery ap => simp only [effect, Option.some.injEq] at h; cases h; exact ⟨hw.1, fun i r hr => by rw [standing_clear] at hr; cases hr⟩
  | rollWindow =>
    simp only [effect] at h
    split at h
    · cases h; exact hw
    · cases h
  | postRecovery i ks sig =>
    simp only [effect] at h
    split at h
    · rename_i hk
      cases h
      exact ⟨hw.1, fun j r hr => by
        rcases standing_post hr with e | e
        · rw [e]; exact hk.2
        · exact hw.2 j r e⟩
    · cases h
  | finishRecovery i rels =>
    simp only [effect] at h
    split at h
    · rename_i r hp
      split at h
      · cases h; exact ⟨hw.2 _ r hp, fun i r hr => by rw [standing_clear] at hr; cases hr⟩
      · cases h
    · cases h

theorem Runs.keys {C : Ctx} {s t : Sys} (run : Runs C s t) (hw : KeysWF s) : KeysWF t := by
  induction run with
  | refl => exact hw
  | call c h _ ih => exact ih (step_keysWF h hw)
  | env e h _ ih =>
    apply ih
    cases e <;> simp only [envStep] at h
    · split at h
      · cases h; exact hw
      · cases h
    · cases h; exact hw
    · cases h; exact hw

/-- **No freeze authority outside the devices.** A step that changes whether the wallet is
frozen, or its freeze epoch, is a call signed by at least one device of the current keyset
(by `freezeK` of them for a freeze, the quorum for an unfreeze). Nothing in the state names
another key, and the calls anyone may make leave both untouched. -/
theorem no_coordinator_freeze_authority {C : Ctx} {s s' : Sys} {c : Call} (hw : KeysWF s)
    (h : step C s c = some s')
    (hch : s'.w.frozen ≠ s.w.frozen ∨ s'.w.freezeEpoch ≠ s.w.freezeEpoch) :
    ∃ m need ap, c.auth C s.w = some (m, need, ap) ∧ 1 ≤ need ∧
      quorum C.sv s.w.keyset (encodeAuth m) need ap = true := by
  have hpos := wellFormed_pos hw.1
  have hsig := fun {m need ap} (ha : c.auth C s.w = some (m, need, ap)) => (step_signed h ha).2
  have he := effect_of_step h
  cases c with
  | exec ixs ap => exact ⟨_, _, _, rfl, hpos.1, hsig rfl⟩
  | redeem vid ixs ap => exact ⟨_, _, _, rfl, hpos.1, hsig rfl⟩
  | freeze ap => exact ⟨_, _, _, rfl, hpos.2, hsig rfl⟩
  | unfreeze ap => exact ⟨_, _, _, rfl, hpos.1, hsig rfl⟩
  | rotate ks p ap => exact ⟨_, _, _, rfl, hpos.1, hsig rfl⟩
  | cancelRecovery ap => exact ⟨_, _, _, rfl, hpos.1, hsig rfl⟩
  | rollWindow =>
    simp only [effect] at he
    split at he
    · cases he; simp at hch
    · cases he
  | postRecovery i ks sig =>
    simp only [effect] at he
    split at he
    · cases he; simp at hch
    · cases he
  | finishRecovery i rels =>
    simp only [effect] at he
    split at he
    · split at he
      · cases he; simp at hch
      · cases he
    · cases he

/-- Funds move only on a device quorum: a step that changes the token account, or adds to
what left it, is a spend or a voucher signed by the quorum of the current keyset. -/
theorem funds_move_only_by_devices {C : Ctx} {s s' : Sys} {c : Call} (h : step C s c = some s')
    (hne : s'.acct ≠ s.acct ∨ s.outflow < s'.outflow) :
    ∃ m ap, c.auth C s.w = some (m, s.w.keyset.k, ap) ∧ (m.op = 0 ∨ m.op = 5) ∧
      quorum C.sv s.w.keyset (encodeAuth m) s.w.keyset.k ap = true := by
  have hsig := fun {m need ap} (ha : c.auth C s.w = some (m, need, ap)) => (step_signed h ha).2
  have he := effect_of_step h
  cases c with
  | exec ixs ap => exact ⟨_, _, rfl, Or.inl rfl, hsig rfl⟩
  | redeem vid ixs ap => exact ⟨_, _, rfl, Or.inr rfl, hsig rfl⟩
  | freeze ap => simp only [effect, Option.some.injEq] at he; cases he; simp at hne
  | unfreeze ap =>
    simp only [effect] at he
    split at he
    · cases he; simp at hne
    · cases he
  | rotate ks p ap =>
    simp only [effect] at he
    split at he
    · cases he
    · split at he
      · cases he; simp at hne
      · split at he
        · cases he; simp at hne
        · cases he
  | cancelRecovery ap => simp only [effect, Option.some.injEq] at he; cases he; simp at hne
  | rollWindow =>
    simp only [effect] at he
    split at he
    · cases he; simp at hne
    · cases he
  | postRecovery i ks sig =>
    simp only [effect] at he
    split at he
    · cases he; simp at hne
    · cases he
  | finishRecovery i rels =>
    simp only [effect] at he
    split at he
    · split at he
      · cases he; simp at hne
      · cases he
    · cases he

/-- Finishing a recovery needs its event (the pending request, past its base delay) and the
formula over the releases for the request's lane; it installs the requested keyset and
touches neither the account, the window, the policy nor the freeze state. -/
theorem finishRecovery_requires_event {C : Ctx} (hd : C.design.gateRecoveryOnEvent = true)
    {s s' : Sys} {i : Nat} {rels : List (Nat × Release)}
    (h : step C s (.finishRecovery i rels) = some s') :
    ∃ r, RecoveryEvent s i r ∧
      Formula.eval (released C s.w r.lane rels) (s.clock - r.postedAt) s.w.recovery = true ∧
      s'.w.keyset = r.newKeyset ∧ (∀ j, standing s'.w.slots j = none) ∧ s'.acct = s.acct ∧
      s'.outflow = s.outflow ∧ s'.w.charged = s.w.charged ∧ s'.w.policy = s.w.policy ∧
      s'.w.frozen = s.w.frozen ∧ s'.w.freezeEpoch = s.w.freezeEpoch := by
  have he := effect_of_step h
  simp only [effect] at he
  split at he
  · rename_i r hp
    split at he
    · rename_i hc
      cases he
      rw [hd] at hc
      refine ⟨r, ⟨hp, ?_⟩, hc.2, rfl, standing_clear _, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rcases hc.1 with h0 | h0
      · cases h0
      · exact h0
    · cases he
  · cases he

/-- **Guardians cannot spend, before the event or after it.** Every step that moves funds is
a device-quorum call, and the only step that reads guardian releases needs the recovery
event and moves nothing. -/
theorem guardians_cannot_spend_before_event {C : Ctx} (hd : C.design.gateRecoveryOnEvent = true) :
    (∀ {s s' : Sys} {c : Call}, step C s c = some s' →
        (s'.acct ≠ s.acct ∨ s.outflow < s'.outflow) →
        ∃ m ap, c.auth C s.w = some (m, s.w.keyset.k, ap) ∧ (m.op = 0 ∨ m.op = 5) ∧
          quorum C.sv s.w.keyset (encodeAuth m) s.w.keyset.k ap = true) ∧
    (∀ {s s' : Sys} {i : Nat} {rels : List (Nat × Release)},
        step C s (.finishRecovery i rels) = some s' →
        ∃ r, RecoveryEvent s i r ∧ s'.acct = s.acct ∧ s'.outflow = s.outflow) :=
  ⟨funds_move_only_by_devices, fun h =>
    let ⟨r, hev, _, _, _, ha, ho, _⟩ := finishRecovery_requires_event hd h
    ⟨r, hev, ha, ho⟩⟩

/-- The devices outrank the guardians: a quorum's cancel ends every request, and no release
finishes a recovery without one. -/
theorem cancel_ends_request {C : Ctx} {s s' : Sys} {ap : Approval}
    (h : step C s (.cancelRecovery ap) = some s') (i : Nat) (rels : List (Nat × Release)) :
    standing s'.w.slots i = none ∧ step C s' (.finishRecovery i rels) = none := by
  have he := effect_of_step h
  simp only [effect, Option.some.injEq] at he
  cases he
  refine ⟨standing_clear _ _, ?_⟩
  unfold step
  split
  · simp only [effect, standing_clear]
  · rfl

/-- **What others post is in nobody's way.** A post in slot `j` leaves the request of every other
slot, and the releases that would have finished it before finish it after. -/
theorem other_posts_do_not_block {C : Ctx} {s s' : Sys} {i j : Nat} {ks : Keyset} {sig : Bytes}
    (h : step C s (.postRecovery j ks sig) = some s') (hij : j ≠ i) (rels : List (Nat × Release)) :
    standing s'.w.slots i = standing s.w.slots i ∧
      ((step C s (.finishRecovery i rels)).isSome = true →
        (step C s' (.finishRecovery i rels)).isSome = true) := by
  have he := effect_of_step h
  simp only [effect] at he
  split at he
  · cases he
    refine ⟨standing_post_other hij _ _, fun hf => ?_⟩
    have hr : ∀ l, released C { s.w with slots := postSlot s.w.slots j ks s.clock } l rels =
        released C s.w l rels := fun _ => rfl
    simp only [step, authOk, Call.auth, effect, ↓reduceIte, standing_post_other hij, hr] at hf ⊢
    split at hf
    · split at hf
      · rename_i hc
        simp only [hc, and_self, ↓reduceIte, Option.isSome_some]
      · cases hf
    · cases hf
  · cases he

/-! ## Stripped batches -/

/-- The call with another approval. -/
def Call.withAp : Call → Approval → Call
  | .exec ixs _, ap => .exec ixs ap
  | .redeem vid ixs _, ap => .redeem vid ixs ap
  | .freeze _, ap => .freeze ap
  | .unfreeze _, ap => .unfreeze ap
  | .rotate ks p _, ap => .rotate ks p ap
  | .cancelRecovery _, ap => .cancelRecovery ap
  | c, _ => c

theorem effect_withAp (C : Ctx) (s : Sys) (c : Call) (ap : Approval) :
    effect C s (c.withAp ap) = effect C s c := by
  cases c <;> rfl

theorem auth_withAp (C : Ctx) (w : Wallet) (c : Call) (ap : Approval) :
    (c.withAp ap).auth C w = (c.auth C w).map fun x => (x.1, x.2.1, ap) := by
  cases c <;> rfl

/-- One statement of a batch proof: `need` devices of `keyset` signed `msg`. -/
structure AuthTx where
  keyset : Keyset
  need : Nat
  msg : AuthMsg

/-- The check an L1 receiver makes of a signed call. -/
def l1Accepts (sv : Bytes → Bytes → Bytes → Bool) (t : AuthTx) (ap : Approval) : Bool :=
  decide t.msg.Fits && quorum sv t.keyset (encodeAuth t.msg) t.need ap

def stmtOf (C : Ctx) (w : Wallet) (c : Call) : Option AuthTx :=
  (c.auth C w).map fun x => ⟨w.keyset, x.2.1, x.1⟩

/-- A stripped batch: the calls run without their signatures, collecting the statement each
sequenced or voucher call would be signed under. -/
def runStripped (C : Ctx) : Sys → List Call → Option (Sys × List (Option AuthTx))
  | s, [] => some (s, [])
  | s, c :: cs =>
    match effect C s c with
    | none => none
    | some s' =>
      match runStripped C s' cs with
      | none => none
      | some (t, sts) => some (t, stmtOf C s.w c :: sts)

/-- The signed calls, one after another. -/
def runSigned (C : Ctx) : Sys → List Call → Option Sys
  | s, [] => some s
  | s, c :: cs =>
    match step C s c with
    | none => none
    | some s' => runSigned C s' cs

/-- The relation a batch proof proves: one approval per call, satisfying its statement. -/
def BatchRel (sv : Bytes → Bytes → Bytes → Bool) : List (Option AuthTx) → List Approval → Prop
  | [], [] => True
  | st :: sts, ap :: aps =>
    (match st with
      | some t => l1Accepts sv t ap = true
      | none => True) ∧ BatchRel sv sts aps
  | _, _ => False

/-- A proof system for batch statements, with what its extractor gives for a proof. For ML-DSA-65 one statement is what
`Dsig.Emit.MlDsa65ResidueSound.mlDsa65Residue_sound_witness` extracts a FIPS 204 signature
for, once per signer. -/
structure BatchProof (sv : Bytes → Bytes → Bytes → Bool) (Pf : Type) where
  verify : List (Option AuthTx) → Pf → Bool
  extract : List (Option AuthTx) → Pf → List Approval

/-- **Knowledge soundness at one proof**: if `π` is accepted for `sts`, the approvals extracted for it satisfy them. It fails for a proof
with the system's knowledge error, and is asked of the proof in hand: of every `π` there could be, no succinct system has it. -/
def BatchProof.KnownAt {sv : Bytes → Bytes → Bytes → Bool} {Pf : Type} (B : BatchProof sv Pf) (sts : List (Option AuthTx)) (π : Pf) : Prop :=
  B.verify sts π = true → BatchRel sv sts (B.extract sts π)

theorem authOk_withAp_of_rel {C : Ctx} {w : Wallet} {c : Call} {ap : Approval}
    (hr : match stmtOf C w c with
      | some t => l1Accepts C.sv t ap = true
      | none => True) :
    authOk C w (c.withAp ap) = true := by
  unfold authOk
  rw [auth_withAp]
  unfold stmtOf at hr
  cases ha : c.auth C w with
  | none => rfl
  | some x =>
    obtain ⟨m, need, ap0⟩ := x
    rw [ha] at hr
    exact hr

theorem rel_of_authOk_withAp {C : Ctx} {w : Wallet} {c : Call} {ap : Approval}
    (h : authOk C w (c.withAp ap) = true) :
    match stmtOf C w c with
    | some t => l1Accepts C.sv t ap = true
    | none => True := by
  unfold authOk at h
  rw [auth_withAp] at h
  unfold stmtOf
  cases ha : c.auth C w with
  | none => trivial
  | some x =>
    obtain ⟨m, need, ap0⟩ := x
    rw [ha] at h
    exact h

theorem runSigned_of_rel {C : Ctx} :
    ∀ (cs : List Call) (s t : Sys) (sts : List (Option AuthTx)) (aps : List Approval),
      runStripped C s cs = some (t, sts) → BatchRel C.sv sts aps →
      aps.length = cs.length ∧ runSigned C s (List.zipWith Call.withAp cs aps) = some t
  | [], s, t, sts, aps, h, hr => by
    simp only [runStripped, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases aps with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => exact absurd hr id
  | c :: cs, s, t, sts, aps, h, hr => by
    simp only [runStripped] at h
    split at h
    · cases h
    · rename_i s' hs'
      split at h
      · cases h
      · rename_i t' sts' hrest
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases aps with
        | nil => exact absurd hr id
        | cons ap aps =>
          obtain ⟨h1, h2⟩ := hr
          obtain ⟨hl, hrun⟩ := runSigned_of_rel cs s' t' sts' aps hrest h2
          refine ⟨by simp [hl], ?_⟩
          simp only [List.zipWith, runSigned, step, authOk_withAp_of_rel h1, ↓reduceIte,
            effect_withAp, hs']
          exact hrun

/-- **A stripped batch with a verified proof ends where some signed batch ends.** If the
calls run without signatures from `s` to `t` collecting statements `sts`, and a proof of
`sts` verifies whose approvals the extractor finds (`known`), there are approvals, one per call, under which the signed calls run from `s`
to exactly `t`, each checked as an L1 receiver checks it. -/
theorem stripped_run_sound {C : Ctx} {Pf : Type} (B : BatchProof C.sv Pf) {s t : Sys}
    {cs : List Call} {sts : List (Option AuthTx)} {π : Pf}
    (hrun : runStripped C s cs = some (t, sts)) (known : B.KnownAt sts π) (hv : B.verify sts π = true) :
    ∃ aps : List Approval, aps.length = cs.length ∧
      runSigned C s (List.zipWith Call.withAp cs aps) = some t :=
  ⟨B.extract sts π, runSigned_of_rel cs s t sts _ hrun (known hv)⟩

/-- **A signed batch is a stripped batch with a true statement.** Signed calls that run from
`s` to `t` run stripped from `s` to `t`, and their approvals satisfy the collected
statements, which is what an honest prover proves. -/
theorem stripped_run_complete {C : Ctx} :
    ∀ (cs : List Call) (aps : List Approval) (s t : Sys), aps.length = cs.length →
      runSigned C s (List.zipWith Call.withAp cs aps) = some t →
      ∃ sts, runStripped C s cs = some (t, sts) ∧ BatchRel C.sv sts aps
  | [], [], s, t, _, h => by
    simp only [List.zipWith, runSigned, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, trivial⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | c :: cs, ap :: aps, s, t, hl, h => by
    simp only [List.zipWith, runSigned] at h
    split at h
    · cases h
    · rename_i s' hs'
      have hauth := authOk_of_step hs'
      have heff := effect_of_step hs'
      rw [effect_withAp] at heff
      obtain ⟨sts, hst, hrel⟩ :=
        stripped_run_complete cs aps s' t (by simpa using hl) h
      refine ⟨stmtOf C s.w c :: sts, ?_, rel_of_authOk_withAp hauth, hrel⟩
      simp only [runStripped, heff, hst]

/-- Authorization bytes of a signed call on L1: per signer a one-byte position and its
signature. A stripped call carries none. -/
def authBytes (ap : Approval) : Nat := (ap.map fun p => 1 + p.2.length).sum

/-- The approval a call carries. -/
def Call.approval : Call → Approval
  | .exec _ ap | .redeem _ _ ap | .freeze ap | .unfreeze ap | .rotate _ _ ap
  | .cancelRecovery ap => ap
  | .rollWindow | .postRecovery .. | .finishRecovery .. => []

theorem stripped_carries_no_signatures :
    ∀ cs : List Call, ((cs.map fun c => (c.withAp []).approval).map authBytes).sum = 0
  | [] => rfl
  | c :: cs => by
    have ih := stripped_carries_no_signatures cs
    have h0 : (c.withAp []).approval = [] := by cases c <;> rfl
    simp only [List.map_cons, List.sum_cons, h0, ih]
    rfl

theorem authBytes_of_lengths :
    ∀ ap : Approval, (∀ p ∈ ap, p.2.length = 3309) → authBytes ap = 3310 * ap.length
  | [], _ => rfl
  | p :: ap, h => by
    have ih := authBytes_of_lengths ap fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    simp only [authBytes, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih, hp]
    omega

/-- An ML-DSA-65 quorum of `need` devices is at least `3,310 need` bytes on L1. -/
theorem quorum_mldsa65_bytes {ks : Keyset} {msg : Bytes} {need : Nat} {ap : Approval}
    (h : quorum mldsa65 ks msg need ap = true) : 3310 * need ≤ authBytes ap := by
  obtain ⟨hn, -, hall⟩ := quorum_sound h
  rw [authBytes_of_lengths ap fun p hp =>
    let ⟨_, _, hv⟩ := hall p hp
    (mldsa65_lengths hv).1]
  exact Nat.mul_le_mul_left _ hn

/-- The quorum sizes of a batch's statements. -/
def needSum : List (Option AuthTx) → Nat
  | [] => 0
  | some t :: sts => t.need + needSum sts
  | none :: sts => needSum sts

theorem batch_mldsa65_bytes :
    ∀ (sts : List (Option AuthTx)) (aps : List Approval), BatchRel mldsa65 sts aps →
      3310 * needSum sts ≤ (aps.map authBytes).sum
  | [], [], _ => Nat.zero_le _
  | st :: sts, ap :: aps, h => by
    have ih := batch_mldsa65_bytes sts aps h.2
    cases st with
    | none =>
      simp only [needSum, List.map_cons, List.sum_cons]
      omega
    | some t =>
      have h1 : l1Accepts mldsa65 t ap = true := h.1
      simp only [l1Accepts, Bool.and_eq_true] at h1
      have := quorum_mldsa65_bytes h1.2
      simp only [needSum, List.map_cons, List.sum_cons, Nat.mul_add]
      omega
  | [], _ :: _, h => absurd h id
  | _ :: _, [], h => absurd h id

/-- **Signature stripping.** Under ML-DSA-65, a signed batch that reaches `t` carries at least
`3,310` bytes per required signer on L1; the same calls stripped reach the same `t` and carry
no signature bytes. One signer is already more than a legacy 1,232-byte packet, two are more
than a 4,096-byte v1 packet. -/
theorem stripped_sig_da_savings {C : Ctx} (hsv : C.sv = mldsa65) {s t : Sys} {cs : List Call}
    {aps : List Approval} (hl : aps.length = cs.length)
    (h : runSigned C s (List.zipWith Call.withAp cs aps) = some t) :
    ∃ sts, runStripped C s cs = some (t, sts) ∧
      3310 * needSum sts ≤ (aps.map authBytes).sum ∧
      ((cs.map fun c => (c.withAp []).approval).map authBytes).sum = 0 := by
  obtain ⟨sts, hst, hrel⟩ := stripped_run_complete cs aps s t hl h
  rw [hsv] at hrel
  exact ⟨sts, hst, batch_mldsa65_bytes sts aps hrel, stripped_carries_no_signatures cs⟩

theorem raw_quorum_exceeds_packets (k : Nat) :
    (1 ≤ k → 1232 < 3310 * k) ∧ (2 ≤ k → 4096 < 3310 * k) := by
  constructor <;> intro h <;> omega


/-! ## Teeth

The machine under a signature check anyone can satisfy for any key (the signature is the key
followed by the message), so that only the wallet's own checks decide. Each tooth runs the
same calls on `Design.full` and on the design with one mechanism off. -/

def toySv (pk msg sig : Bytes) : Bool := sig == pk ++ msg

def toyCtx (d : Design) : Ctx :=
  { sv := toySv, policyDigest := fun _ => 1, ixsDigest := fun ixs => ixs.length,
    rotateDigest := fun _ _ => 2,
    relOk := fun g lane r => r.member == g.member && r.index == lane, design := d }

def dev (i : Nat) : Bytes := [UInt8.ofNat i]

/-- Devices `0..3`, three to act, one to freeze. -/
def ks4 : Keyset := ⟨[dev 0, dev 1, dev 2, dev 3], 3, 1⟩

def pol : Policy := ⟨7, 100, 1000⟩

def guardianAt (i : Nat) : GuardianRec := ⟨100 + i, 1, 1, 8, 0⟩

def relOf (i lane : Nat) : Release := ⟨100 + i, [], 0, lane, []⟩

def wal0 : Wallet :=
  { walletId := 0x5157, keyset := ks4, keysetEpoch := 0, nonce := 0, freezeEpoch := 0,
    frozen := false, policy := pol, windowStart := 0, charged := 0, spent := [],
    guardians := [guardianAt 0, guardianAt 1, guardianAt 2],
    recovery := .thr 2 [.guardian 0, .guardian 1, .guardian 2], recoveryDelay := 100,
    posters := [dev 10, dev 11, dev 12], slots := List.replicate 3 ⟨0, none⟩ }

/-- A wallet with a balance of 500 at clock 0. -/
def sys0 : Sys := ⟨wal0, ⟨500, 0, 0⟩, 0, 0⟩

/-- The call signed by the keys at the given positions. -/
def signAs (C : Ctx) (w : Wallet) (c : Call) (who : List (Nat × Bytes)) : Call :=
  match c.auth C w with
  | some (m, _, _) => c.withAp (who.map fun p => (p.1, p.2 ++ encodeAuth m))
  | none => c

def byDev (l : List Nat) : List (Nat × Bytes) := l.map fun i => (i, dev i)

/-- A post of `ks` in slot `i`, signed by its poster. -/
def postAs (C : Ctx) (w : Wallet) (i : Nat) (ks : Keyset) : Call :=
  .postRecovery i ks (dev (10 + i) ++ encodeAuth (postMsg C w i ks))

def noApproveCharge : Design := ⟨false, true, true⟩
def noFreezeEpoch : Design := ⟨true, false, true⟩
def noEventGate : Design := ⟨true, true, false⟩

/-- Approve 500 to a delegate under a cap of 100, then the delegate pulls 500. -/
def drain (d : Design) : Option Sys :=
  (step (toyCtx d) sys0 (signAs (toyCtx d) wal0 (.exec [.approve 7 9 500] []) (byDev [0, 1, 2]))).bind
    fun s => envStep s (.pull 500)

/-- **(1) An undecoded `Approve` drains past the cap.** Charging transfers alone lets an
`Approve` of 500 through a cap of 100 and the delegate takes all of it; charged as the
allowance it grants, the same call is refused. -/
#tooth tooth_undecoded_approve_drains_past_cap :
    (drain noApproveCharge).map (·.outflow) = some 500 ∧ pol.cap < 500 ∧
      (drain Design.full).isNone = true := by decide

/-- A voucher signed at the start. -/
def voucher (C : Ctx) : Call := signAs C wal0 (.redeem 77 [.transfer 7 10] []) (byDev [0, 1, 2])

/-- One device freezes, the quorum unfreezes. -/
def freezeThaw (d : Design) : Option Sys :=
  let C := toyCtx d
  (step C sys0 (signAs C wal0 (.freeze []) (byDev [3]))).bind fun s1 =>
    step C s1 (signAs C s1.w (.unfreeze []) (byDev [0, 1, 2]))

def redeemAfterThaw (d : Design) : Option Sys :=
  (freezeThaw d).bind fun s => step (toyCtx d) s (voucher (toyCtx d))

/-- **(2) A freeze without an epoch in the signed bytes revokes nothing.** After a freeze and
an unfreeze, a voucher signed before the freeze still redeems when the message omits the
freeze epoch, and is refused when it carries it. -/
#tooth tooth_freeze_without_epoch_keeps_voucher :
    (freezeThaw noFreezeEpoch).isSome = true ∧ (redeemAfterThaw noFreezeEpoch).isSome = true ∧
      (freezeThaw Design.full).isSome = true ∧ (redeemAfterThaw Design.full).isNone = true := by
  decide

def thiefKs : Keyset := ⟨[dev 8, dev 9], 2, 1⟩

/-- Two guardians post a request for their own keyset, release its lane at once and spend. -/
def guardianTakeover (d : Design) : Option Sys :=
  let C := toyCtx d
  (step C sys0 (postAs C wal0 0 thiefKs)).bind fun s1 =>
    (step C s1 (.finishRecovery 0 [(0, relOf 0 0), (1, relOf 1 0)])).bind fun s2 =>
      step C s2 (signAs C s2.w (.exec [.transfer 7 100] []) [(0, dev 8), (1, dev 9)])

/-- **(3) Guardians who act before the event take the wallet.** Without the event gate two
colluding guardians replace the keyset the moment they post and spend at once; with it their
releases are refused until the base delay, during which the devices cancel
(`cancel_ends_request`). -/
#tooth tooth_guardians_spend_before_event_without_gate :
    (guardianTakeover noEventGate).map (·.outflow) = some 100 ∧
      (guardianTakeover Design.full).isNone = true := by decide

/-- **(4) Two of four devices lost under a 3-of-4 quorum: no call that needs the quorum is
accepted**, whatever the two remaining devices sign and whatever the signature scheme. Without
a recovery factor this wallet is stuck for good. -/
#tooth tooth_lost_devices_deadlock_without_recovery :
    ∀ (C : Ctx) (s : Sys) (c : Call) (m : AuthMsg) (ap : Approval), s.w.keyset = ks4 →
      c.auth C s.w = some (m, s.w.keyset.k, ap) → (∀ p ∈ ap, p.1 ∈ [0, 1]) →
      step C s c = none := by
  intro C s c m ap hks ha hav
  cases h : step C s c with
  | none => rfl
  | some s' =>
    have := quorum_needs_distinct_devices [0, 1] (step_signed h ha).2 hav
    rw [hks] at this
    exact absurd this (by decide)

def newKs : Keyset := ⟨[dev 0, dev 1, dev 4], 2, 1⟩

/-- Guardian 1 posts a request for the remaining devices and a new one. Guardian 0 posts a keyset of
its own, which nobody left can cancel. After the delay two guardians release the lane of the first,
and the new keyset spends. -/
def recoverAndSpend : Option Sys :=
  let C := toyCtx Design.full
  (step C sys0 (postAs C wal0 1 newKs)).bind fun s0 =>
   (step C s0 (postAs C s0.w 0 thiefKs)).bind fun s1 =>
    (envStep s1 (.tick 100)).bind fun s2 =>
      (step C s2 (.finishRecovery 1 [(1, relOf 1 1), (2, relOf 2 1)])).bind fun s3 =>
        step C s3 (signAs C s3.w (.exec [.transfer 7 10] []) (byDev [0, 1]))

theorem recovery_unsticks_lost_devices : recoverAndSpend.map (·.outflow) = some 10 := by decide

#assert_std_axioms le_inj encodeAuth_inj sampleMsg_encoding mldsa65_lengths quorum_sound
  quorum_needs_distinct_devices applyIxs_inv Formula.eval_mono step_quorum
  accepted_message_never_reaccepted epoch_monotonic_blocks_revoked_voucher frozen_spends_nothing
  policy_caps_total_outflow_including_delegates step_keysWF no_coordinator_freeze_authority
  funds_move_only_by_devices finishRecovery_requires_event guardians_cannot_spend_before_event
  cancel_ends_request laneOf_inj other_posts_do_not_block stripped_run_sound stripped_run_complete quorum_mldsa65_bytes
  batch_mldsa65_bytes stripped_sig_da_savings raw_quorum_exceeds_packets
  tooth_undecoded_approve_drains_past_cap tooth_freeze_without_epoch_keeps_voucher
  tooth_guardians_spend_before_event_without_gate tooth_lost_devices_deadlock_without_recovery
  recovery_unsticks_lost_devices

/-- From an accepted rotation through arbitrary interleavings, including
recovery postings and completions, changing the freeze state needs a device. -/
theorem freeze_authority_after_rotate {C : Ctx} {before installed s t : Sys}
    {ks : Keyset} {p : Policy} {ap : Approval} {c : Call}
    (install : step C before (.rotate ks p ap) = some installed)
    (run : Runs C installed s) (ok : step C s c = some t)
    (changed : t.w.frozen ≠ s.w.frozen ∨ t.w.freezeEpoch ≠ s.w.freezeEpoch) :
    ∃ m need approval, c.auth C s.w = some (m, need, approval) ∧ 1 ≤ need ∧
      quorum C.sv s.w.keyset (encodeAuth m) need approval = true :=
  no_coordinator_freeze_authority (run.keys (keys_after_rotate install)) ok changed

end PanZk.Bushel.PqSmartWallet

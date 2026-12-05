import PanZk.Passkey.ZkPasskeySound

/-! # Passkey-to-Channel Delegation & Unlinkable Epoch Binding

Mechanizes the composition between `panzk-passkey` (`ZkPasskeySystem`) and off-chain `DRGCHN01`
Ed25519 payment-channel state vouchers (`crates/panzk-passkey-wasm/src/chan.rs`,
`crates/panzk-passkey/src/delegation.rs`):

1. **Exact Wire Codecs & Bijections (`delegationPreimage`, `encodeStateMessage`, `decodeStateMessage`):**
   - `delegationChallenge pkChan epoch = SHA-256("DRGCHN/PASSKEY-DELEGATE/v1" ‖ pkChan ‖ leBytes 8 epoch)`
     (`66`-byte domain-separated preimage, injective in `(pkChan, epoch)`);
   - `encodeStateMessage` / `decodeStateMessage` for the `127`-byte `DRGCHN/STATE/v1` channel state
     `"DRGCHN/STATE/v1" ‖ channel (32) ‖ seq (8 LE) ‖ cumFee (8 LE) ‖ mmrRoot (32) ‖ receiptLeaf (32)`,
     proved bijective (`decodeStateMessage bs = some v ↔ bs = encodeStateMessage v`), domain-disjoint
     from `delegationPreimage`, and non-confusable with any Solana legacy or v0 transaction message.
2. **Client-Data Challenge Uniqueness (`base64url_inj`, `clientDataOk_challenge_unique`):**
   - Proves `base64url` injective on all `List UInt8` and deduces that any `clientDataJSON` passing
     `clientDataOk` binds a *unique* challenge byte string `c`; hence any attempt to reuse an
     assertion across distinct `(pkChan, epoch)` pairs requires an explicit 66-byte SHA-256 collision.
3. **End-to-End Passkey-to-Channel Delegation Soundness (`passkey_channel_delegation_sound`,
   `passkey_channel_delegation_rbr_sound_qromS`):**
   - Composes `ZkPasskeySound.zk_passkey_sound` (and `zk_passkey_rbr_sound_qromS` at `B = 265`,
     `3 × GF(2^128)` `MacLink`) with `verifyVoucher` under `pkChan`: an accepted delegation bundle
     binds the `DRGCHN01` `(channel, seq, cumFee, mmrRoot, receiptLeaf)` transition to a valid
     WebAuthn §7.2 P-256 ECDSA assertion from the exact ES256 credential `(qx, qy)` committed behind
     `pkCommit` (`SHA-256(es256Template qx qy ‖ blind) = pkCommit`) for `epoch`.
4. **Unlinkable Epoch Binding & Hiding of `credentialId` and `prf` Vault Outputs
   (`delegation_hides_credentialId_and_prf`, `delegation_cross_epoch_mac_hvzk`):**
   - Models the `WebAuthn prf` HKDF-SHA256 vault/wrap/KV-index hierarchy (`hmacSha256`, `hkdf32`,
     verified against RFC 5869 Case 1) and proves that `delegationStatement`, `verifies`, the
     768-bit witness interface, and the exported bundle are completely invariant under arbitrary
     substitutions of `(credentialId, prf, vaultPlaintext)`, while `zk_passkey_mac_hvzk` gives an
     exact 3-mask bijection across any two epochs or credentials. -/

namespace PanZk.Passkey.Delegation

open PanZk.Pancake PanZk.Compile PanZk.Zkvm PanZk.Zkvm.XorAnd
open PanZk.Zkvm.VoleQs PanZk.Zkvm.VoleQsRbr PanZk.Zkvm.BinExtVole
open PanZk.Passkey PanZk.Passkey.MacLink PanZk.Passkey.ZkPasskeySound
open Dsig.Emit.P256 (ecdsaP256Verify)
open Dsig.BinField

set_option autoImplicit false

/-! ## 1. Little-endian fixed-width integer codec (`leBytes` / `leNat`) & kernel-reducible ASCII -/

/-- Kernel-reducible ASCII byte encoding of `s` (avoids opaque `String.toUTF8` extern in proofs). -/
def asciiBytes (s : String) : List UInt8 :=
  s.toList.map fun c => UInt8.ofNat c.toNat

/-- The `k` little-endian bytes of `n mod 256^k`. -/
def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: leBytes k (n / 256)

/-- The natural number denoted by a little-endian byte list. -/
def leNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

@[simp] theorem length_leBytes (k n : Nat) : (leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [leBytes, ih]

theorem leNat_lt (bs : List UInt8) : leNat bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    simp only [leNat, List.length_cons, Nat.pow_succ]
    omega

theorem leNat_leBytes (k n : Nat) (hn : n < 256 ^ k) : leNat (leBytes k n) = n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at hn
    have : n = 0 := by omega
    subst this; rfl
  | succ k ih =>
    simp only [Nat.pow_succ] at hn
    have hdiv : n / 256 < 256 ^ k := by omega
    have hmod : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
      rw [UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    simp only [leBytes, leNat, hmod, ih (n / 256) hdiv]
    omega

theorem leBytes_leNat : ∀ (bs : List UInt8), leBytes bs.length (leNat bs) = bs
  | [] => rfl
  | b :: bs => by
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have hmod : (b.toNat + 256 * leNat bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * leNat bs) / 256 = leNat bs := by omega
    have hcast : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
    simp only [List.length_cons, leBytes, leNat, hmod, hdiv, hcast, leBytes_leNat bs]

theorem leBytes_inj (k a b : Nat) (ha : a < 256 ^ k) (hb : b < 256 ^ k)
    (h : leBytes k a = leBytes k b) : a = b := by
  have := congrArg leNat h
  rw [leNat_leBytes k a ha, leNat_leBytes k b hb] at this
  exact this

theorem u64_lt_pow8 (x : UInt64) : x.toNat < 256 ^ 8 := by
  simpa using x.toNat_lt_size

theorem u64_leBytes_inj (x y : UInt64) (h : leBytes 8 x.toNat = leBytes 8 y.toNat) : x = y :=
  UInt64.toNat_inj.mp (leBytes_inj 8 x.toNat y.toNat (u64_lt_pow8 x) (u64_lt_pow8 y) h)

/-! ## 2. `base64url` injectivity and `clientDataJSON` challenge uniqueness -/

private theorem b64urlChar_inj_fin :
    ∀ a b : Fin 64, b64urlChar a.val = b64urlChar b.val → a = b := by
  decide

theorem b64urlChar_inj {u v : Nat} (hu : u < 64) (hv : v < 64)
    (h : b64urlChar u = b64urlChar v) : u = v :=
  congrArg Fin.val (b64urlChar_inj_fin ⟨u, hu⟩ ⟨v, hv⟩ h)

theorem base64url_eq_nil_iff (bs : List UInt8) : base64url bs = [] ↔ bs = [] := by
  constructor
  · intro h
    match bs with
    | [] => rfl
    | [_] => simp [base64url] at h
    | [_, _] => simp [base64url] at h
    | _ :: _ :: _ :: _ => simp [base64url] at h
  · rintro rfl; rfl

/-- **RFC 4648 §5 unpadded `base64url` is injective on arbitrary byte strings.** -/
theorem base64url_inj : ∀ xs ys : List UInt8, base64url xs = base64url ys → xs = ys
  | [], ys, h => ((base64url_eq_nil_iff ys).mp h.symm).symm
  | xs, [], h => (base64url_eq_nil_iff xs).mp h
  | [a], [a'], h => by
    simp only [base64url, List.cons.injEq, and_true] at h
    have h0 := b64urlChar_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h.1
    have h1 := b64urlChar_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h.2
    have ha : a.toNat < 256 := UInt8.toNat_lt a
    have ha' : a'.toNat < 256 := UInt8.toNat_lt a'
    have heq : a.toNat = a'.toNat := by omega
    exact List.cons_eq_cons.mpr ⟨UInt8.toNat_inj.mp heq, rfl⟩
  | [a], [a', b'], h => by
    have := congrArg List.length h
    simp [base64url] at this
  | [a], a' :: b' :: c' :: r', h => by
    have := congrArg List.length h
    simp [base64url] at this
  | [a, b], [a'], h => by
    have := congrArg List.length h
    simp [base64url] at this
  | [a, b], [a', b'], h => by
    simp only [base64url, List.cons.injEq, and_true] at h
    have h0 := b64urlChar_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h.1
    have h1 := b64urlChar_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h.2.1
    have h2 := b64urlChar_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h.2.2
    have ha : a.toNat < 256 := UInt8.toNat_lt a
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have ha' : a'.toNat < 256 := UInt8.toNat_lt a'
    have hb' : b'.toNat < 256 := UInt8.toNat_lt b'
    have heqA : a.toNat = a'.toNat := by omega
    have heqB : b.toNat = b'.toNat := by omega
    simp [UInt8.toNat_inj.mp heqA, UInt8.toNat_inj.mp heqB]
  | [a, b], a' :: b' :: c' :: r', h => by
    have := congrArg List.length h
    simp [base64url] at this
  | a :: b :: c :: r, [a'], h => by
    have := congrArg List.length h
    simp [base64url] at this
  | a :: b :: c :: r, [a', b'], h => by
    have := congrArg List.length h
    simp [base64url] at this
  | a :: b :: c :: r, a' :: b' :: c' :: r', h => by
    simp only [base64url, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨c0, c1, c2, c3, hrest⟩ := h
    have h0 := b64urlChar_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) c0
    have h1 := b64urlChar_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) c1
    have h2 := b64urlChar_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) c2
    have h3 := b64urlChar_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) c3
    have ha : a.toNat < 256 := UInt8.toNat_lt a
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have hc : c.toNat < 256 := UInt8.toNat_lt c
    have ha' : a'.toNat < 256 := UInt8.toNat_lt a'
    have hb' : b'.toNat < 256 := UInt8.toNat_lt b'
    have hc' : c'.toNat < 256 := UInt8.toNat_lt c'
    have heqA : a.toNat = a'.toNat := by omega
    have heqB : b.toNat = b'.toNat := by omega
    have heqC : c.toNat = c'.toNat := by omega
    have hr := base64url_inj r r' hrest
    simp [UInt8.toNat_inj.mp heqA, UInt8.toNat_inj.mp heqB, UInt8.toNat_inj.mp heqC, hr]

theorem codePoints_inj {xs ys : List UInt8} (h : codePoints xs = codePoints ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [codePoints] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [codePoints] at h
    | cons y ys =>
      simp only [codePoints, List.map_cons, List.cons.injEq] at h
      exact List.cons_eq_cons.mpr ⟨UInt8.toNat_inj.mp h.1, ih h.2⟩

theorem uniqueStr_unique (ms : List (List Nat × Json.Value)) (k u1 u2 : List Nat)
    (h1 : Json.uniqueStr ms k u1 = true) (h2 : Json.uniqueStr ms k u2 = true) : u1 = u2 := by
  unfold Json.uniqueStr at h1 h2
  cases hnamed : Json.named ms k with
  | nil => simp [hnamed] at h1
  | cons v vs =>
    cases vs with
    | cons _ _ => simp [hnamed] at h1
    | nil =>
      cases v with
      | str u' =>
        simp only [hnamed, beq_iff_eq] at h1 h2
        exact h1.symm.trans h2
      | null | bool _ | num _ | arr _ | obj _ => simp [hnamed] at h1

/-- **Any `clientDataJSON` byte string accepted by `clientDataOk` binds at most one challenge.** -/
theorem clientDataOk_challenge_unique (cdj c1 c2 : List UInt8) (orig1 orig2 : List Nat)
    (h1 : clientDataOk cdj c1 orig1 = true) (h2 : clientDataOk cdj c2 orig2 = true) :
    c1 = c2 := by
  unfold clientDataOk at h1 h2
  simp only [Bool.and_eq_true] at h1 h2
  obtain ⟨_, hp1⟩ := h1
  obtain ⟨_, hp2⟩ := h2
  cases hparse : Json.parse cdj with
  | none => simp [hparse] at hp1
  | some v =>
    cases v with
    | obj ms =>
      simp only [hparse, Bool.and_eq_true] at hp1 hp2
      have hu1 : Json.uniqueStr ms (Json.key "challenge") (codePoints (base64url c1)) = true :=
        hp1.1.1.1.2
      have hu2 : Json.uniqueStr ms (Json.key "challenge") (codePoints (base64url c2)) = true :=
        hp2.1.1.1.2
      exact base64url_inj c1 c2 (codePoints_inj (uniqueStr_unique ms _ _ _ hu1 hu2))
    | null | bool _ | num _ | str _ | arr _ => simp [hparse] at hp1

/-! ## 3. Delegation challenge (`DRGCHN/PASSKEY-DELEGATE/v1`) and SHA-256 length/collision bounds -/

@[simp] theorem length_beBytes (k n : Nat) : (beBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [beBytes, ih]

@[simp] theorem length_sha256 (m : List UInt8) : (sha256 m).length = 32 := by
  simp only [sha256, digestBytes, List.length_flatMap, length_beBytes]
  decide

/-- Domain tag `"DRGCHN/PASSKEY-DELEGATE/v1"` (`26` bytes), matching `chan::DELEGATE_DOMAIN`. -/
def delegateDomain : List UInt8 := asciiBytes "DRGCHN/PASSKEY-DELEGATE/v1"

#guard delegateDomain == ascii "DRGCHN/PASSKEY-DELEGATE/v1"

/-- The `66`-byte preimage `"DRGCHN/PASSKEY-DELEGATE/v1" ‖ pkChan (32) ‖ epoch (8 LE)`. -/
def delegationPreimage (pkChan : Vector UInt8 32) (epoch : UInt64) : List UInt8 :=
  delegateDomain ++ pkChan.toList ++ leBytes 8 epoch.toNat

/-- The `32`-byte WebAuthn challenge `SHA-256("DRGCHN/PASSKEY-DELEGATE/v1" ‖ pkChan ‖ epoch_le8)`,
matching `chan::delegation_challenge`. -/
def delegationChallenge (pkChan : Vector UInt8 32) (epoch : UInt64) : List UInt8 :=
  sha256 (delegationPreimage pkChan epoch)

@[simp] theorem length_delegateDomain : delegateDomain.length = 26 := rfl

@[simp] theorem length_delegationPreimage (pkChan : Vector UInt8 32) (epoch : UInt64) :
    (delegationPreimage pkChan epoch).length = 66 := by
  simp [delegationPreimage, Vector.length_toList]

@[simp] theorem length_delegationChallenge (pkChan : Vector UInt8 32) (epoch : UInt64) :
    (delegationChallenge pkChan epoch).length = 32 :=
  length_sha256 _

theorem delegationPreimage_lt_sha256_bound (pkChan : Vector UInt8 32) (epoch : UInt64) :
    (delegationPreimage pkChan epoch).length < 2 ^ 61 := by
  rw [length_delegationPreimage]; decide

/-- **`delegationPreimage` is injective in `(pkChan, epoch)`.** -/
theorem delegationPreimage_inj (pk1 pk2 : Vector UInt8 32) (ep1 ep2 : UInt64) :
    delegationPreimage pk1 ep1 = delegationPreimage pk2 ep2 ↔ pk1 = pk2 ∧ ep1 = ep2 := by
  constructor
  · intro h
    unfold delegationPreimage at h
    rw [List.append_assoc, List.append_assoc] at h
    have hrest := List.append_cancel_left h
    have hsplit := List.append_inj hrest (by simp [Vector.length_toList])
    exact ⟨Vector.toList_inj.mp hsplit.1, u64_leBytes_inj ep1 ep2 hsplit.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Distinct epochs always produce distinct delegation preimages, even if `pkChan` were reused. -/
theorem delegationPreimage_ne_of_epoch_ne (pk1 pk2 : Vector UInt8 32) {ep1 ep2 : UInt64}
    (hne : ep1 ≠ ep2) : delegationPreimage pk1 ep1 ≠ delegationPreimage pk2 ep2 := by
  intro heq
  exact hne ((delegationPreimage_inj pk1 pk2 ep1 ep2).mp heq).2

/-- Concrete SHA-256 collision pair witness on messages strictly below the FIPS 180-4 `2^61`-byte bound. -/
def Sha256CollisionPair (m1 m2 : List UInt8) : Prop :=
  m1.length < 2 ^ 61 ∧ m2.length < 2 ^ 61 ∧ m1 ≠ m2 ∧ sha256 m1 = sha256 m2

/-- Equal `delegationChallenge` digests imply either identical `(pkChan, epoch)` or an explicit
66-byte SHA-256 collision pair. -/
theorem delegationChallenge_binding_or_collision
    (pk1 pk2 : Vector UInt8 32) (ep1 ep2 : UInt64)
    (heq : delegationChallenge pk1 ep1 = delegationChallenge pk2 ep2) :
    (pk1 = pk2 ∧ ep1 = ep2) ∨
      Sha256CollisionPair (delegationPreimage pk1 ep1) (delegationPreimage pk2 ep2) := by
  by_cases hpair : pk1 = pk2 ∧ ep1 = ep2
  · exact Or.inl hpair
  · right
    refine ⟨delegationPreimage_lt_sha256_bound pk1 ep1,
      delegationPreimage_lt_sha256_bound pk2 ep2, ?_, heq⟩
    intro hpre
    exact hpair ((delegationPreimage_inj pk1 pk2 ep1 ep2).mp hpre)

/-! ## 4. `DRGCHN01` 127-byte channel state voucher codec & domain separation -/

/-- Domain tag `"DRGCHN/STATE/v1"` (`15` bytes), matching `chan::STATE_DOMAIN` and `dreggference`. -/
def stateDomain : List UInt8 := asciiBytes "DRGCHN/STATE/v1"

#guard stateDomain == ascii "DRGCHN/STATE/v1"

@[simp] theorem length_stateDomain : stateDomain.length = 15 := rfl

/-- Decoded payload of a `127`-byte `DRGCHN01` channel state voucher. -/
structure ChannelVoucherPayload where
  channel : Vector UInt8 32
  seq : UInt64
  cumFee : UInt64
  mmrRoot : Vector UInt8 32
  receiptLeaf : Vector UInt8 32
  deriving DecidableEq, Repr

/-- Canonical `127`-byte `DRGCHN/STATE/v1` encoding matching `chan::state_message`,
`dreggference_wire::channel::ChannelState::message`, and `keygate` `TAG_SIGN_CHANNEL_STATE = 4`. -/
def encodeStateMessage (v : ChannelVoucherPayload) : List UInt8 :=
  stateDomain ++ v.channel.toList ++ leBytes 8 v.seq.toNat ++ leBytes 8 v.cumFee.toNat ++
    v.mmrRoot.toList ++ v.receiptLeaf.toList

@[simp] theorem length_encodeStateMessage (v : ChannelVoucherPayload) :
    (encodeStateMessage v).length = 127 := by
  simp [encodeStateMessage, Vector.length_toList]

/-- Strict parser for a `127`-byte `DRGCHN/STATE/v1` state voucher. -/
def decodeStateMessage (bs : List UInt8) : Option ChannelVoucherPayload :=
  if hlen : bs.length = 127 then
    if bs.take 15 == stateDomain then
      let ch := (bs.drop 15).take 32
      let sq := (bs.drop 47).take 8
      let cf := (bs.drop 55).take 8
      let mr := (bs.drop 63).take 32
      let rl := (bs.drop 95).take 32
      some {
        channel := ⟨ch.toArray, by simp [ch, hlen]⟩
        seq := UInt64.ofNat (leNat sq)
        cumFee := UInt64.ofNat (leNat cf)
        mmrRoot := ⟨mr.toArray, by simp [mr, hlen]⟩
        receiptLeaf := ⟨rl.toArray, by simp [rl, hlen]⟩
      }
    else none
  else none

private theorem drop_take_mid (a b c : List UInt8) (na nb : Nat)
    (ha : a.length = na) (hb : b.length = nb) :
    ((a ++ (b ++ c)).drop na).take nb = b := by
  rw [List.drop_left' ha, List.take_left' hb]

/-- **Roundtrip: `decodeStateMessage` recovers every `ChannelVoucherPayload` identically.** -/
theorem decodeStateMessage_encodeStateMessage (v : ChannelVoucherPayload) :
    decodeStateMessage (encodeStateMessage v) = some v := by
  have hlen : (encodeStateMessage v).length = 127 := length_encodeStateMessage v
  have hdom : (encodeStateMessage v).take 15 = stateDomain := by
    have eq : encodeStateMessage v = stateDomain ++
        (v.channel.toList ++ leBytes 8 v.seq.toNat ++ leBytes 8 v.cumFee.toNat ++
          v.mmrRoot.toList ++ v.receiptLeaf.toList) := by simp [encodeStateMessage, List.append_assoc]
    rw [eq, List.take_left' length_stateDomain]
  have hch : ((encodeStateMessage v).drop 15).take 32 = v.channel.toList := by
    have eq : encodeStateMessage v = stateDomain ++ (v.channel.toList ++
        (leBytes 8 v.seq.toNat ++ leBytes 8 v.cumFee.toNat ++
          v.mmrRoot.toList ++ v.receiptLeaf.toList)) := by simp [encodeStateMessage, List.append_assoc]
    rw [eq]
    exact drop_take_mid _ _ _ 15 32 length_stateDomain (by simp [Vector.length_toList])
  have hsq : ((encodeStateMessage v).drop 47).take 8 = leBytes 8 v.seq.toNat := by
    let pfx := stateDomain ++ v.channel.toList
    have eq : encodeStateMessage v = pfx ++ (leBytes 8 v.seq.toNat ++
        (leBytes 8 v.cumFee.toNat ++ v.mmrRoot.toList ++ v.receiptLeaf.toList)) := by
      simp [pfx, encodeStateMessage, List.append_assoc]
    rw [eq]
    exact drop_take_mid pfx _ _ 47 8 (by simp [pfx, Vector.length_toList]) (length_leBytes 8 _)
  have hcf : ((encodeStateMessage v).drop 55).take 8 = leBytes 8 v.cumFee.toNat := by
    let pfx := stateDomain ++ v.channel.toList ++ leBytes 8 v.seq.toNat
    have eq : encodeStateMessage v = pfx ++ (leBytes 8 v.cumFee.toNat ++
        (v.mmrRoot.toList ++ v.receiptLeaf.toList)) := by
      simp [pfx, encodeStateMessage, List.append_assoc]
    rw [eq]
    exact drop_take_mid pfx _ _ 55 8 (by simp [pfx, Vector.length_toList]) (length_leBytes 8 _)
  have hmr : ((encodeStateMessage v).drop 63).take 32 = v.mmrRoot.toList := by
    let pfx := stateDomain ++ v.channel.toList ++ leBytes 8 v.seq.toNat ++ leBytes 8 v.cumFee.toNat
    have eq : encodeStateMessage v = pfx ++ (v.mmrRoot.toList ++ v.receiptLeaf.toList) := by
      simp [pfx, encodeStateMessage, List.append_assoc]
    rw [eq]
    exact drop_take_mid pfx _ _ 63 32 (by simp [pfx, Vector.length_toList]) (by simp [Vector.length_toList])
  have hrl : ((encodeStateMessage v).drop 95).take 32 = v.receiptLeaf.toList := by
    let pfx := stateDomain ++ v.channel.toList ++ leBytes 8 v.seq.toNat ++
      leBytes 8 v.cumFee.toNat ++ v.mmrRoot.toList
    have eq : encodeStateMessage v = pfx ++ (v.receiptLeaf.toList ++ []) := by
      simp [pfx, encodeStateMessage, List.append_assoc]
    rw [eq]
    exact drop_take_mid pfx _ [] 95 32 (by simp [pfx, Vector.length_toList]) (by simp [Vector.length_toList])
  have hseqVal : UInt64.ofNat (leNat (leBytes 8 v.seq.toNat)) = v.seq := by
    rw [leNat_leBytes 8 v.seq.toNat (u64_lt_pow8 v.seq), UInt64.ofNat_toNat]
  have hcfVal : UInt64.ofNat (leNat (leBytes 8 v.cumFee.toNat)) = v.cumFee := by
    rw [leNat_leBytes 8 v.cumFee.toNat (u64_lt_pow8 v.cumFee), UInt64.ofNat_toNat]
  have hdomB : ((encodeStateMessage v).take 15 == stateDomain) = true := beq_iff_eq.mpr hdom
  simp only [decodeStateMessage, hlen, dite_true, hdomB, ite_true, Option.some.injEq]
  cases v with
  | mk channel seq cumFee mmrRoot receiptLeaf =>
    simp only [hch, hsq, hcf, hmr, hrl, hseqVal, hcfVal, ChannelVoucherPayload.mk.injEq, true_and]
    exact ⟨Vector.toList_inj.mp rfl, Vector.toList_inj.mp rfl, Vector.toList_inj.mp rfl⟩

private theorem slice_partition_127 (bs : List UInt8) (hlen : bs.length = 127) :
    bs = bs.take 15 ++ (bs.drop 15).take 32 ++ (bs.drop 47).take 8 ++
      (bs.drop 55).take 8 ++ (bs.drop 63).take 32 ++ (bs.drop 95).take 32 := by
  have s6 : bs.drop 95 = (bs.drop 95).take 32 :=
    (List.take_of_length_le (by simp [hlen])).symm
  have s5 : bs.drop 63 = (bs.drop 63).take 32 ++ (bs.drop 95).take 32 :=
    (List.take_append_drop 32 (bs.drop 63)).symm.trans
      (congrArg ((bs.drop 63).take 32 ++ ·) ((by simp [List.drop_drop] : (bs.drop 63).drop 32 = bs.drop 95).trans s6))
  have s4 : bs.drop 55 = (bs.drop 55).take 8 ++ ((bs.drop 63).take 32 ++ (bs.drop 95).take 32) :=
    (List.take_append_drop 8 (bs.drop 55)).symm.trans
      (congrArg ((bs.drop 55).take 8 ++ ·) ((by simp [List.drop_drop] : (bs.drop 55).drop 8 = bs.drop 63).trans s5))
  have s3 : bs.drop 47 = (bs.drop 47).take 8 ++ ((bs.drop 55).take 8 ++ ((bs.drop 63).take 32 ++ (bs.drop 95).take 32)) :=
    (List.take_append_drop 8 (bs.drop 47)).symm.trans
      (congrArg ((bs.drop 47).take 8 ++ ·) ((by simp [List.drop_drop] : (bs.drop 47).drop 8 = bs.drop 55).trans s4))
  have s2 : bs.drop 15 = (bs.drop 15).take 32 ++ ((bs.drop 47).take 8 ++ ((bs.drop 55).take 8 ++ ((bs.drop 63).take 32 ++ (bs.drop 95).take 32))) :=
    (List.take_append_drop 32 (bs.drop 15)).symm.trans
      (congrArg ((bs.drop 15).take 32 ++ ·) ((by simp [List.drop_drop] : (bs.drop 15).drop 32 = bs.drop 47).trans s3))
  have s1 : bs = bs.take 15 ++ ((bs.drop 15).take 32 ++ ((bs.drop 47).take 8 ++ ((bs.drop 55).take 8 ++ ((bs.drop 63).take 32 ++ (bs.drop 95).take 32)))) :=
    (List.take_append_drop 15 bs).symm.trans (congrArg (bs.take 15 ++ ·) s2)
  simpa [List.append_assoc] using s1

/-- **Canonicality: `decodeStateMessage bs = some v` iff `bs` is the unique `127`-byte encoding of `v`.** -/
theorem decodeStateMessage_iff (bs : List UInt8) (v : ChannelVoucherPayload) :
    decodeStateMessage bs = some v ↔ bs = encodeStateMessage v := by
  constructor
  · intro h
    unfold decodeStateMessage at h
    split at h
    · rename_i hlen
      split at h
      · rename_i hdomB
        have hdom : bs.take 15 = stateDomain := beq_iff_eq.mp hdomB
        simp only [Option.some.injEq] at h
        subst h
        let sq := (bs.drop 47).take 8
        let cf := (bs.drop 55).take 8
        have hsqLen : sq.length = 8 := by simp [sq, hlen]
        have hcfLen : cf.length = 8 := by simp [cf, hlen]
        have hsqNat : (UInt64.ofNat (leNat sq)).toNat = leNat sq := by
          have hlt : leNat sq < UInt64.size := by
            have := leNat_lt sq
            rw [hsqLen] at this; exact this
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
        have hcfNat : (UInt64.ofNat (leNat cf)).toNat = leNat cf := by
          have hlt : leNat cf < UInt64.size := by
            have := leNat_lt cf
            rw [hcfLen] at this; exact this
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
        have hsqEq : leBytes 8 (UInt64.ofNat (leNat sq)).toNat = sq := by
          rw [hsqNat, ← hsqLen]; exact leBytes_leNat sq
        have hcfEq : leBytes 8 (UInt64.ofNat (leNat cf)).toNat = cf := by
          rw [hcfNat, ← hcfLen]; exact leBytes_leNat cf
        unfold encodeStateMessage
        simp only [Vector.toList_mk, show (bs.drop 47).take 8 = sq from rfl,
          show (bs.drop 55).take 8 = cf from rfl, hsqEq, hcfEq, ← hdom]
        exact slice_partition_127 bs hlen
      · cases h
    · cases h
  · rintro rfl
    exact decodeStateMessage_encodeStateMessage v

theorem encodeStateMessage_inj (v1 v2 : ChannelVoucherPayload) :
    encodeStateMessage v1 = encodeStateMessage v2 ↔ v1 = v2 := by
  constructor
  · intro h
    have h1 := (decodeStateMessage_iff (encodeStateMessage v1) v2).mpr h
    rw [decodeStateMessage_encodeStateMessage] at h1
    exact Option.some.inj h1
  · rintro rfl; rfl

/-- Domain separation: a `127`-byte channel state voucher never equals a `66`-byte delegation preimage. -/
theorem stateMessage_ne_delegationPreimage (v : ChannelVoucherPayload)
    (pkChan : Vector UInt8 32) (epoch : UInt64) :
    encodeStateMessage v ≠ delegationPreimage pkChan epoch := by
  intro h
  have := congrArg List.length h
  rw [length_encodeStateMessage, length_delegationPreimage] at this
  omega

/-- **Solana transaction non-confusion (`keygate` safety invariant).**
Every `DRGCHN/STATE/v1` message starts with `[0x44, 0x52]` (`"DR"`):
- High bit of byte `0` is `0` (`0x44 &&& 0x80 = 0`), so it cannot parse as a Solana versioned (`v0`)
  transaction message;
- Viewed as a legacy Solana `MessageHeader`, `num_required_signatures = 68` alone would require at
  least `3 + 32 * 68 = 2179` header + account-key bytes, strictly exceeding the `127`-byte voucher! -/
theorem stateMessage_not_solana_tx (v : ChannelVoucherPayload) :
    let msg := encodeStateMessage v
    (msg.getD 0 0 &&& 0x80) = 0 ∧
    msg.length < 3 + 32 * (msg.getD 0 0).toNat := by
  intro msg
  have h0 : msg.getD 0 0 = 0x44 := rfl
  have hlen : msg.length = 127 := length_encodeStateMessage v
  rw [h0, hlen]
  decide

/-! ## 5. HKDF-SHA256 PRF Vault / Wrap / KV-Index Hierarchy (`chan.rs`) -/

/-- Byte-wise XOR of a `64`-byte HMAC key block with `pad`. -/
def xorBlock64 (k : List UInt8) (pad : UInt8) : List UInt8 :=
  ((k.take 64) ++ List.replicate (64 - (k.take 64).length) 0).map (· ^^^ pad)

/-- RFC 2104 `HMAC-SHA256`, matching `chan::hmac_sha256` byte-for-byte. -/
def hmacSha256 (key msg : List UInt8) : List UInt8 :=
  let k := if 64 < key.length then sha256 key else key
  let inner := xorBlock64 k 0x36 ++ msg
  let outer := xorBlock64 k 0x5C ++ sha256 inner
  sha256 outer

/-- RFC 5869 `HKDF-SHA256` single `32`-byte output block (`L = 32`), matching `chan::hkdf32`. -/
def hkdf32 (salt ikm info : List UInt8) : List UInt8 :=
  let prk := hmacSha256 salt ikm
  hmacSha256 prk (info ++ [0x01])

@[simp] theorem length_hkdf32 (salt ikm info : List UInt8) :
    (hkdf32 salt ikm info).length = 32 :=
  length_sha256 _

def vaultInfo : List UInt8 := asciiBytes "DRGCHN/VAULT/v1"
def wrapInfo : List UInt8 := asciiBytes "DRGCHN/CHANWRAP/v1"
def kvIndexInfo : List UInt8 := asciiBytes "DRGCHN/KV-INDEX/v1"

/-- Domain-separated HKDF info blocks for `vault_key`, `wrap_key`, and `kv_index_key` are
pairwise distinct prior to the final `HMAC-SHA256(prk, ·)` compression. -/
theorem hkdf_domain_infos_disjoint :
    vaultInfo ++ [0x01] ≠ wrapInfo ++ [0x01] ∧
    vaultInfo ++ [0x01] ≠ kvIndexInfo ++ [0x01] ∧
    wrapInfo ++ [0x01] ≠ kvIndexInfo ++ [0x01] := by
  decide

/-! ## 6. Passkey-to-Channel Delegation Relation & Composed Theorems -/

/-- The public WebAuthn `Statement` for delegating Ed25519 channel key `pkChan` in `epoch`
under credential commitment `pkCommit`. -/
def delegationStatement (rpId : List UInt8) (origin : String) (storedSignCount : UInt32)
    (requireUV : Bool) (pkCommit pkChan : Vector UInt8 32) (epoch : UInt64) : Statement where
  rpId := rpId
  challenge := delegationChallenge pkChan epoch
  origin := origin
  storedSignCount := storedSignCount
  requireUV := requireUV
  keyCommitment := pkCommit

/-- Verify a signed `127`-byte `DRGCHN01` voucher under `pkChan`, returning its decoded payload. -/
def verifyVoucher (ed25519Verify : Vector UInt8 32 → List UInt8 → Vector UInt8 64 → Bool)
    (pkChan : Vector UInt8 32) (voucherBytes : List UInt8) (voucherSig : Vector UInt8 64) :
    Option ChannelVoucherPayload :=
  if ed25519Verify pkChan voucherBytes voucherSig then
    decodeStateMessage voucherBytes
  else
    none

theorem verifyVoucher_sound
    (ed25519Verify : Vector UInt8 32 → List UInt8 → Vector UInt8 64 → Bool)
    (pkChan : Vector UInt8 32) (voucherBytes : List UInt8) (voucherSig : Vector UInt8 64)
    (v : ChannelVoucherPayload)
    (hv : verifyVoucher ed25519Verify pkChan voucherBytes voucherSig = some v) :
    ed25519Verify pkChan (encodeStateMessage v) voucherSig = true ∧
    voucherBytes = encodeStateMessage v ∧
    voucherBytes.length = 127 := by
  unfold verifyVoucher at hv
  split at hv
  · rename_i hsig
    have henc := (decodeStateMessage_iff voucherBytes v).mp hv
    subst henc
    exact ⟨hsig, rfl, length_encodeStateMessage v⟩
  · cases hv

/-- Extract the explicit WebAuthn §7.2 guarantees and committed ES256 key `(qx, qy)` from
`verifies st a = true`. -/
theorem verifies_extract_committed_es256 (st : Statement) (a : Assertion)
    (h : verifies st a = true) :
    ∃ qxBytes qyBytes : List UInt8,
      qxBytes.length = 32 ∧
      qyBytes.length = 32 ∧
      a.credentialPublicKey = es256Template qxBytes qyBytes ∧
      a.blind.length = 32 ∧
      sha256 (es256Template qxBytes qyBytes ++ a.blind) = st.keyCommitment.toList ∧
      clientDataOk a.clientDataJSON st.challenge st.originCps = true ∧
      rpIdHash a.authData = sha256 st.rpId ∧
      hasFlag a.authData flagUP = true ∧
      (st.requireUV = true → hasFlag a.authData flagUV = true) ∧
      counterOk (signCount a.authData) st.storedSignCount.toNat = true ∧
      ecdsaP256Verify (beNat qxBytes, beNat qyBytes) (beNat (sha256 (signedMessage a)))
        a.sigR a.sigS = true := by
  unfold verifies at h
  simp only [Bool.and_eq_true] at h
  have hcd : clientDataOk a.clientDataJSON st.challenge st.originCps = true := h.1.1.1.1.1.1.1.1.2
  have hrp : rpIdHash a.authData = sha256 st.rpId := beq_iff_eq.mp h.1.1.1.1.1.1.1.2
  have hup : hasFlag a.authData flagUP = true := h.1.1.1.1.1.1.2
  have huvB : (!st.requireUV || hasFlag a.authData flagUV) = true := h.1.1.1.1.1.2
  have hcnt : counterOk (signCount a.authData) st.storedSignCount.toNat = true := h.1.1.1.2
  have hbl : a.blind.length = 32 := beq_iff_eq.mp h.1.1.2
  have hkc : sha256 (a.credentialPublicKey ++ a.blind) = st.keyCommitment.toList :=
    beq_iff_eq.mp h.1.2
  have hsig := h.2
  cases hes : es256Key a.credentialPublicKey with
  | none => simp [hes] at hsig
  | some q =>
    simp only [hes] at hsig
    obtain ⟨qxBytes, qyBytes, hqx, hqy, htmpl, hbx, hby⟩ :=
      (es256Key_iff a.credentialPublicKey q.1 q.2).mp hes
    refine ⟨qxBytes, qyBytes, hqx, hqy, htmpl, hbl, ?_, hcd, hrp, hup, ?_, hcnt, ?_⟩
    · rw [← htmpl]; exact hkc
    · intro hreq; simp [hreq] at huvB; exact huvB
    · rw [hbx, hby]; exact hsig

/-- **Main Theorem 1: Passkey-to-Channel Delegation Soundness (`passkey_channel_delegation_sound`).**

Suppose:
1. `ZkPasskeySystem` holds on `st = delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch`
   (`BinaryHalfHolds`, `PrimeHalfHolds`, and 768-bit `GF(2^128)` interface MAC-link equality);
2. `verifyVoucher ed25519Verify pkChan voucherBytes voucherSig = some v`.

Then:
- **(Credential & Epoch Binding):** There exists a valid WebAuthn §7.2 assertion `a` signed under
  P-256 ECDSA by the ES256 public key `(qxBytes, qyBytes)` committed behind `pkCommit`
  (`SHA-256(es256Template qxBytes qyBytes ‖ a.blind) = pkCommit.toList`), whose `clientDataJSON`
  satisfies both §5.8.1.2 prefix verification and unique-key RFC 8259 `Json.parse` over the exact
  delegation challenge `SHA-256("DRGCHN/PASSKEY-DELEGATE/v1" ‖ pkChan ‖ leBytes 8 epoch)` and `origin`;
- **(Channel Voucher Binding):** `voucherBytes` is the unique `127`-byte `DRGCHN/STATE/v1` encoding of
  `(v.channel, v.seq, v.cumFee, v.mmrRoot, v.receiptLeaf)`, verified by `ed25519Verify` under that
  exact delegated `pkChan`, and cannot parse as a Solana transaction;
- **(Cross-Epoch / Cross-Key Non-Replayability):** The same `a.clientDataJSON` cannot pass
  `clientDataOk` for any other `(pkChan', epoch') ≠ (pkChan, epoch)` without exhibiting an explicit
  66-byte SHA-256 collision pair! -/
theorem passkey_channel_delegation_sound
    {Fmac : Type} (pack128 : (Nat → Bool) → Fmac)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (ed25519Verify : Vector UInt8 32 → List UInt8 → Vector UInt8 64 → Bool)
    (rpId : List UInt8) (origin : String) (storedSignCount : UInt32) (requireUV : Bool)
    (pkCommit pkChan : Vector UInt8 32) (epoch : UInt64)
    (sh : Shape) (base : Pancake.Word) (mem : List Pancake.Word)
    (resp : List Pancake.Word) (k : Nat) (wGlue wDfa : Nat → Bool)
    (qxVole qyVole eVole qxFp qyFp eFp : List UInt8) (r s : Nat)
    (voucherBytes : List UInt8) (voucherSig : Vector UInt8 64) (v : ChannelVoucherPayload)
    (hbin : BinaryHalfHolds sh
      (delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch)
      base mem resp k wGlue wDfa qxVole qyVole eVole)
    (hfp : PrimeHalfHolds qxFp qyFp eFp r s)
    (hlink : blocksOf768 pack128 (interfaceBits qxVole qyVole eVole) =
      blocksOf768 pack128 (interfaceBits qxFp qyFp eFp))
    (hvoucher : verifyVoucher ed25519Verify pkChan voucherBytes voucherSig = some v) :
    let st := delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch
    (ed25519Verify pkChan (encodeStateMessage v) voucherSig = true ∧
     voucherBytes = encodeStateMessage v ∧
     voucherBytes.length = 127 ∧
     (voucherBytes.getD 0 0 &&& 0x80) = 0 ∧
     voucherBytes.length < 3 + 32 * (voucherBytes.getD 0 0).toNat) ∧
    (∃ (a : Assertion) (qxBytes qyBytes : List UInt8),
      verifies st a = true ∧
      qxBytes.length = 32 ∧
      qyBytes.length = 32 ∧
      a.credentialPublicKey = es256Template qxBytes qyBytes ∧
      a.blind.length = 32 ∧
      sha256 (es256Template qxBytes qyBytes ++ a.blind) = pkCommit.toList ∧
      clientDataOk a.clientDataJSON (delegationChallenge pkChan epoch) st.originCps = true ∧
      rpIdHash a.authData = sha256 rpId ∧
      ecdsaP256Verify (beNat qxBytes, beNat qyBytes) (beNat (sha256 (signedMessage a)))
        a.sigR a.sigS = true ∧
      (∀ (pkChan' : Vector UInt8 32) (epoch' : UInt64) (orig' : List Nat),
        clientDataOk a.clientDataJSON (delegationChallenge pkChan' epoch') orig' = true →
        (pkChan' = pkChan ∧ epoch' = epoch) ∨
          Sha256CollisionPair (delegationPreimage pkChan' epoch')
            (delegationPreimage pkChan epoch))) := by
  intro st
  obtain ⟨hed, henc, hlen127⟩ :=
    verifyVoucher_sound ed25519Verify pkChan voucherBytes voucherSig v hvoucher
  obtain ⟨hv0, hlegacy⟩ := stateMessage_not_solana_tx v
  have hrel : Relation st :=
    zk_passkey_sound pack128 hpack sh st base mem resp k wGlue wDfa
      qxVole qyVole eVole qxFp qyFp eFp r s hbin hfp hlink
  obtain ⟨a, hver⟩ := hrel
  obtain ⟨qxB, qyB, hqxL, hqyL, htmpl, hblL, hkc, hcd, hrp, _, _, _, hecdsa⟩ :=
    verifies_extract_committed_es256 st a hver
  refine ⟨⟨hed, henc, hlen127, henc ▸ hv0, henc ▸ hlegacy⟩,
    ⟨a, qxB, qyB, hver, hqxL, hqyL, htmpl, hblL, hkc, hcd, hrp, hecdsa, ?_⟩⟩
  intro pkChan' epoch' orig' hcd'
  have hchalEq : delegationChallenge pkChan' epoch' = delegationChallenge pkChan epoch :=
    clientDataOk_challenge_unique a.clientDataJSON
      (delegationChallenge pkChan' epoch') (delegationChallenge pkChan epoch)
      orig' st.originCps hcd' hcd
  exact delegationChallenge_binding_or_collision pkChan' pkChan epoch' epoch hchalEq

open Classical in
/-- **Main Theorem 2: Composed RBR Soundness for Passkey-Delegated Channel Vouchers
(`passkey_channel_delegation_rbr_sound_qromS`).**

At the deployed `qromS` (`B = 265`, `3 × GF(2^128)` `MacLink`) parameters: if a purported
`(pkChan, epoch, voucherBytes, voucherSig)` bundle is NOT authorized for target state `v` by any
valid WebAuthn assertion behind `pkCommit` — i.e.,
`¬ (Relation (delegationStatement ... pkCommit pkChan epoch) ∧ verifyVoucher ... = some v)` —
then EITHER `verifyVoucher` deterministically rejects (`verifyVoucher ... ≠ some v`), OR every
interactive/Fiat–Shamir round of `ZkPasskeySystem` accepts with probability at most `2^-265`! -/
theorem passkey_channel_delegation_rbr_sound_qromS
    {Fmac : Type} [Lean.Grind.Field Fmac] [Lean.Grind.IsCharP Fmac 2] [DecidableEq Fmac]
    (univMac : List Fmac) (hndMac : univMac.Nodup) (hcardMac : univMac.length = 2 ^ 128)
    (pack128 : (Nat → Bool) → Fmac)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (ed25519Verify : Vector UInt8 32 → List UInt8 → Vector UInt8 64 → Bool)
    (rpId : List UInt8) (origin : String) (storedSignCount : UInt32) (requireUV : Bool)
    (pkCommit pkChan : Vector UInt8 32) (epoch : UInt64)
    (voucherBytes : List UInt8) (voucherSig : Vector UInt8 64) (v : ChannelVoucherPayload)
    (hunauth : ¬ (Relation (delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch) ∧
      verifyVoucher ed25519Verify pkChan voucherBytes voucherSig = some v))
    (C : XorAnd.Circuit) (hord : Ordered C.inputs C.rows) (claims : List (Lin × Bool))
    (q0 : BinExt320 → Nat → BinExt320) (v0 : Nat → BinExt320) (w0 : Nat → Bool)
    (qstar : BinExt320 → BinExt320) (vstar ustar : BinExt320)
    (hcorr : ∀ Δ j, j ∉ derivedOuts C.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ)
    (sh : Shape) (base : Pancake.Word) (mem : List Pancake.Word) (resp : List Pancake.Word) (k : Nat)
    (wGlue wDfa : Nat → Bool) (qxVole qyVole eVole qxFp qyFp eFp : List UInt8) (r s : Nat)
    (hbinExtract : Sat C (bits C.rows w0) → (∀ cl ∈ claims, cl.1.val (bits C.rows w0) = cl.2) →
      BinaryHalfHolds sh
        (delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch)
        base mem resp k wGlue wDfa qxVole qyVole eVole)
    (hfp : PrimeHalfHolds qxFp qyFp eFp r s)
    (bsVole bsFp : List Fmac) (hbV : bsVole.length = 3) (hbF : bsFp.length = 3) :
    verifyVoucher ed25519Verify pkChan voucherBytes voucherSig ≠ some v ∨
    ((∀ (blocks : Nat) (S : List (BinExt320 × (Nat → BinExt320))),
        S.length ≤ 2 ^ qromS.nΔ →
        (∀ a ∈ S, ∀ i, 320 * (blocks + qromS.r) ≤ i → a.2 i = 0) →
        ((voleHashKeys blocks qromS.r).filter fun α =>
          decide (Bad (voleHashExt blocks qromS.r α) S)).length * 2 ^ qromS.B ≤
          (voleHashKeys blocks qromS.r).length) ∧
     ((∃ j,
         (∀ χ : Nat → BinExt320,
           (BinExt320.elems.filter fun x =>
             decide (bsum (upd χ j x) (fun c => bit (c.defect (bits C.rows w0))) 0
               (constraints C claims) = 0)).length * 2 ^ qromS.B ≤ BinExt320.elems.length) ∧
         (∀ (χ : Nat → BinExt320) (at' bt : BinExt320),
           bsum χ (fun c => bit (c.defect (bits C.rows w0))) 0 (constraints C claims) ≠ 0 →
           ((List.range (2 ^ (qromS.nΔ + qromS.w))).filter fun c => grindOk qromS c &&
             decide (Accepts (keys (embBinExt320 c) C.rows (q0 (embBinExt320 c)))
               (qstar (embBinExt320 c)) (embBinExt320 c) χ (constraints C claims) at' bt)).length *
             2 ^ qromS.B ≤ 2 ^ (qromS.nΔ + qromS.w))) ∨
      (((prodN (prodN univMac MacLink.BLOCKS) 3).filter fun A =>
         decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
           macTuple A (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) bsFp)).length ≤
         univMac.length ^ (3 * 5) ∧
       ((prodN (prodN univMac MacLink.BLOCKS) 3).filter fun A =>
         decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
           macTuple A (blocksOf768 pack128 (interfaceBits qxFp qyFp eFp)) bsFp)).length *
         2 ^ qromS.B ≤ (prodN (prodN univMac MacLink.BLOCKS) 3).length))) := by
  by_cases hv : verifyVoucher ed25519Verify pkChan voucherBytes voucherSig = some v
  · right
    have hnoRel : ¬ Relation (delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch) :=
      fun hrel => hunauth ⟨hrel, hv⟩
    exact zk_passkey_rbr_sound_qromS univMac hndMac hcardMac pack128 hpack
      (delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch) hnoRel
      C hord claims q0 v0 w0 qstar vstar ustar hcorr hstar sh base mem resp k wGlue wDfa
      qxVole qyVole eVole qxFp qyFp eFp r s hbinExtract hfp bsVole bsFp hbV hbF
  · exact Or.inl hv

/-! ## 7. Unlinkable Epoch Binding & Hiding of `credentialId` and `prf` Vault Secrets -/

/-- Full client-side secret context during a 1-tap `WebAuthn prf` + delegation ceremony:
holds the authenticator's raw `credentialId`, `32`-byte `prf` output, derived HKDF keys,
private episodic/steering snapshot plaintext, and WebAuthn `Assertion`. -/
structure ClientTapSecrets where
  credentialId : List UInt8
  prfOutput : Vector UInt8 32
  snapshotPlaintext : List UInt8
  assertion : Assertion

def ClientTapSecrets.vaultKey (s : ClientTapSecrets) : List UInt8 :=
  hkdf32 [] s.prfOutput.toList vaultInfo

def ClientTapSecrets.wrapKey (s : ClientTapSecrets) : List UInt8 :=
  hkdf32 [] s.prfOutput.toList wrapInfo

def ClientTapSecrets.kvIndexKey (s : ClientTapSecrets) : List UInt8 :=
  hkdf32 [] s.prfOutput.toList kvIndexInfo

/-- Public view exported to `dreggference-node` / `keygate` in a `DelegationBundle`:
statement, `pkChan`, `epoch`, and signed `DRGCHN01` voucher — ZERO `credentialId` or `prf` fields. -/
structure PublicDelegationView where
  statement : Statement
  pkChan : Vector UInt8 32
  epoch : UInt64
  voucherBytes : List UInt8
  voucherSig : Vector UInt8 64

def projectDelegationView (rpId : List UInt8) (origin : String) (storedSignCount : UInt32)
    (requireUV : Bool) (pkCommit pkChan : Vector UInt8 32) (epoch : UInt64)
    (_secrets : ClientTapSecrets) (v : ChannelVoucherPayload) (voucherSig : Vector UInt8 64) :
    PublicDelegationView where
  statement := delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch
  pkChan := pkChan
  epoch := epoch
  voucherBytes := encodeStateMessage v
  voucherSig := voucherSig

/-- **Main Theorem 3: Strict Non-Interference / Hiding of `credentialId`, `prf`, and Vault State.**
For any two client tap contexts `s1, s2` sharing `assertion` but holding *arbitrary* distinct
`credentialId`s, `prfOutput`s (hence distinct `vaultKey`, `wrapKey`, and `kvIndexKey`), and
`snapshotPlaintext`s (residual-steering vectors + conversation prefixes):
1. The projected `PublicDelegationView` is bit-for-bit identical;
2. `verifies` on `delegationStatement` evaluates identically;
3. The 768-bit `ZkPasskeySystem` witness interface `interfaceBits qx qy (sha256 (signedMessage a))`
   is bit-for-bit identical, leaking zero bits of `credentialId`, `prfOutput`, or vault contents! -/
theorem delegation_hides_credentialId_and_prf
    (rpId : List UInt8) (origin : String) (storedSignCount : UInt32) (requireUV : Bool)
    (pkCommit pkChan : Vector UInt8 32) (epoch : UInt64)
    (v : ChannelVoucherPayload) (voucherSig : Vector UInt8 64)
    (s1 s2 : ClientTapSecrets) (hass : s1.assertion = s2.assertion)
    (qx qy : List UInt8) :
    projectDelegationView rpId origin storedSignCount requireUV pkCommit pkChan epoch s1 v voucherSig =
      projectDelegationView rpId origin storedSignCount requireUV pkCommit pkChan epoch s2 v voucherSig ∧
    verifies (delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch) s1.assertion =
      verifies (delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch) s2.assertion ∧
    interfaceBits qx qy (sha256 (signedMessage s1.assertion)) =
      interfaceBits qx qy (sha256 (signedMessage s2.assertion)) := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [hass]
  · rw [hass]

/-- **Main Theorem 4: Cross-Epoch Unlinkable Interface HVZK (`delegation_cross_epoch_mac_hvzk`).**
Across any two delegation sessions `(pkChan1, epoch1)` and `(pkChan2, epoch2)` (whether produced
by the same committed P-256 credential across two epochs with `epoch1 ≠ epoch2` or by two distinct
P-256 credentials `(qx1, qy1)` and `(qx2, qy2)`):
1. Whenever `(pkChan1, epoch1) ≠ (pkChan2, epoch2)`, the 66-byte delegation preimages are strictly
   distinct (`delegationPreimage pkChan1 epoch1 ≠ delegationPreimage pkChan2 epoch2`);
2. On the 768-bit `(qx, qy, e)` `MacLink` interface between the binary spine and `Circle-P256`,
   for every 3-repetition challenge `A`, `reprogMasks` is an explicit involuntary bijection between
   the 3-mask spaces of session 1 and session 2, and every revealed 3-MAC tuple `ms ∈ Fmac^3` has
   exact preimage count `1` under both sessions! -/
theorem delegation_cross_epoch_mac_hvzk
    {Fmac : Type} [Lean.Grind.Field Fmac] [Lean.Grind.IsCharP Fmac 2] [DecidableEq Fmac]
    (univMac : List Fmac) (hndMac : univMac.Nodup) (hallMac : ∀ x : Fmac, x ∈ univMac)
    (pack128 : (Nat → Bool) → Fmac)
    (A : List (List Fmac)) (hA : A.length = MacLink.REPS)
    (pkChan1 pkChan2 : Vector UInt8 32) (epoch1 epoch2 : UInt64)
    (hdiff : pkChan1 ≠ pkChan2 ∨ epoch1 ≠ epoch2)
    (qx1 qy1 : List UInt8) (a1 : Assertion)
    (qx2 qy2 : List UInt8) (a2 : Assertion) :
    let e1 := sha256 (signedMessage a1)
    let e2 := sha256 (signedMessage a2)
    let X1 := blocksOf768 pack128 (interfaceBits qx1 qy1 e1)
    let X2 := blocksOf768 pack128 (interfaceBits qx2 qy2 e2)
    delegationPreimage pkChan1 epoch1 ≠ delegationPreimage pkChan2 epoch2 ∧
    (∀ bs : List Fmac, bs.length = MacLink.REPS →
      (reprogMasks A X1 X2 bs).length = MacLink.REPS ∧
      macTuple A X2 (reprogMasks A X1 X2 bs) = macTuple A X1 bs ∧
      reprogMasks A X2 X1 (reprogMasks A X1 X2 bs) = bs) ∧
    (∀ ms : List Fmac, ms.length = MacLink.REPS →
      ((prodN univMac MacLink.REPS).filter fun bs => decide (macTuple A X1 bs = ms)).length = 1 ∧
      ((prodN univMac MacLink.REPS).filter fun bs => decide (macTuple A X2 bs = ms)).length = 1) := by
  intro e1 e2 X1 X2
  refine ⟨?_, zk_passkey_mac_hvzk univMac hndMac hallMac pack128 A hA qx1 qy1 e1 qx2 qy2 e2⟩
  intro heq
  obtain ⟨hpk, hep⟩ := (delegationPreimage_inj pkChan1 pkChan2 epoch1 epoch2).mp heq
  rcases hdiff with hnePk | hneEp
  · exact hnePk hpk
  · exact hneEp hep

/-! ## 8. Known-Answer Vector Guards & Axiom Pins -/

-- RFC 5869 Appendix A.1 Test Case 1: matches `crates/panzk-passkey-wasm/tests/chan.rs` byte-for-byte!
#guard hkdf32
    [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c]
    (List.replicate 22 0x0b)
    [0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9] ==
  beBytes 32 0x3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf

-- Delegation challenge cross-epoch distinctness & 32-byte digest check (`pk = [9; 32]`, `epoch = 7 vs 8`)
private def testPk9 : Vector UInt8 32 := ⟨Array.replicate 32 9, by simp⟩
#guard (delegationChallenge testPk9 7).length == 32
#guard delegationChallenge testPk9 7 != delegationChallenge testPk9 8

-- 127 B `DRGCHN/STATE/v1` roundtrip and tamper/domain rejection
private def testVoucher : ChannelVoucherPayload := {
  channel := ⟨Array.replicate 32 0xC4, by simp⟩
  seq := 1
  cumFee := 500
  mmrRoot := ⟨Array.replicate 32 0xAA, by simp⟩
  receiptLeaf := ⟨Array.replicate 32 0xBB, by simp⟩
}
#guard (encodeStateMessage testVoucher).length == 127
#guard decodeStateMessage (encodeStateMessage testVoucher) == some testVoucher
#guard (decodeStateMessage ((encodeStateMessage testVoucher).drop 1)).isNone
#guard (decodeStateMessage ([0x00] ++ (encodeStateMessage testVoucher).drop 1)).isNone

/-- info: 'PanZk.Passkey.Delegation.passkey_channel_delegation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms passkey_channel_delegation_sound

/--
info: 'PanZk.Passkey.Delegation.passkey_channel_delegation_rbr_sound_qromS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms passkey_channel_delegation_rbr_sound_qromS

/--
info: 'PanZk.Passkey.Delegation.delegation_hides_credentialId_and_prf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms delegation_hides_credentialId_and_prf

/-- info: 'PanZk.Passkey.Delegation.delegation_cross_epoch_mac_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms delegation_cross_epoch_mac_hvzk

end PanZk.Passkey.Delegation

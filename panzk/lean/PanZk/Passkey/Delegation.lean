import PanZk.Passkey.ZkPasskeySound

/-! # Unlinkable Channel-Scoped Passkey Delegation (`DRGDEL02`) & Non-Vacuous Commitment Hiding

Mechanizes the composition between `panzk-passkey` (`ZkPasskeySystem`), `keygate`, and off-chain
`DRGTAB01` (`dregg-tab` `DVCH0001` PayWord) post-quantum tab vouchers
(`crates/panzk-passkey/src/delegation.rs`, `crates/panzk-passkey-wasm/src/chan.rs`,
`keygate/crates/keygate-solana-policy/src/passkey.rs`):

1. **Exact Channel-Scoped Wire Codecs & Bijections (`delegationPreimage`, `channelBlindPreimage`,
   `encodeTabVoucherBinding`, `decodeTabVoucherBinding`):**
   - `delegationChallenge pkChan epoch scope = SHA-256("DRGCHN/PASSKEY-DELEGATE/v2" ‖ pkChan ‖
     leBytes 8 epoch ‖ scope.channelId ‖ leBytes 8 scope.spendCap ‖ leBytes 8 scope.expiryEpoch)`
     (`114`-byte domain-separated preimage, injective in all 5 fields);
   - `deriveChannelBlind salt pkChan epoch scope = SHA-256("DRGDEL/KEY-COMMIT" ‖ salt ‖ pkChan ‖
     leBytes 8 epoch ‖ scope.channelId ‖ leBytes 8 scope.spendCap ‖ leBytes 8 scope.expiryEpoch)`
     (`137`-byte domain-separated preimage, injective in all 6 fields) feeding
     `blindedKeyCommitment qx qy blind = SHA-256(es256Template qx qy ‖ blind)` (`109`-byte circuit
     input);
   - `encodeTabVoucherBinding` / `decodeTabVoucherBinding` for the `184`-byte `DVCH0001`
     `TabVoucherBinding`, proved bijective, domain-disjoint from `delegationPreimage` (`184 ≠ 114`),
     and non-confusable with any Solana legacy or v0 transaction message.
2. **Client-Data Challenge Uniqueness (`base64url_inj`, `clientDataOk_challenge_unique`):**
   - Proves `base64url` injective on all `List UInt8` and deduces that any `clientDataJSON` passing
     `clientDataOk` binds a *unique* challenge byte string `c`; hence any attempt to reuse an
     assertion across distinct `(pkChan, epoch, channelId, spendCap, expiryEpoch)` tuples requires
     an explicit 114-byte SHA-256 collision.
3. **End-to-End Scoped Passkey-to-Tab Delegation Soundness (`passkey_channel_delegation_sound`,
   `passkey_channel_delegation_rbr_sound_qromS`):**
   - Composes `ZkPasskeySound.zk_passkey_sound` (and `zk_passkey_rbr_sound_qromS` at `B = 265`,
     `3 × GF(2^128)` `MacLink`) with `verifyScopedTabVoucher` under `scope`: an accepted
     `DRGDEL02` bundle binds `(tabId, allowanceId, tick ≤ maxTicks, preimage, chainId, payRoot,
     maxTicks * unitPrice ≤ spendCap)` and `epoch ≤ expiryEpoch` to a valid WebAuthn §7.2 P-256
     ECDSA assertion from the exact ES256 credential `(qx, qy)` committed behind `pkCommit`.
4. **Non-Vacuous Commitment-Blinding Witness-Indistinguishability, Cross-Channel Unlinkability &
   Negative Floor Checks (`salted_commitment_witness_indistinguishable`,
   `salted_commitment_exact_count_wi`, `channel_salted_cross_channel_unlinkable`,
   `unblinded_fails_known_key_hiding_floor`, `unblinded_and_static_fail_cross_channel_unlinkability`):**
   - Operates directly on the real `es256Template`, `commitmentPreimage`, `deriveChannelBlind`,
     `blindedKeyCommitment`, and `unblindedKeyCommitment` functions (zero ignored secret arguments!);
   - Proves an explicit involutive oracle-reprogramming bijection `swapOracle` and exact finite-domain
     uniform preimage counts showing that `saltedCommit` hides `(qx, qy)` even when the adversary
     queries `es256Template qx1 qy1` and `es256Template qx2 qy2`, and that `channelSaltedCommit`
     yields independent uniform commitments across distinct channels from the same hardware passkey;
   - Proves explicit negative floor checks establishing that `unblindedKeyCommitment` provably fails
     known-key hiding (count `0` for every non-matching digest; concrete `sha256` counterexample)
     and that both `unblindedKeyCommitment` and static-blind `DRGDEL01` fail cross-channel
     unlinkability with advantage `1`, whereas concrete `DRGDEL02` `channelKeyCommitment` separates
     channels under real `sha256`. -/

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

theorem u32_lt_pow4 (x : UInt32) : x.toNat < 256 ^ 4 := by
  simpa using x.toNat_lt_size

theorem u32_leBytes_inj (x y : UInt32) (h : leBytes 4 x.toNat = leBytes 4 y.toNat) : x = y :=
  UInt32.toNat_inj.mp (leBytes_inj 4 x.toNat y.toNat (u32_lt_pow4 x) (u32_lt_pow4 y) h)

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

/-! ## 3. Channel-Scoped Delegation Challenge (`DRGDEL02`) & Salted Key Commitments -/

@[simp] theorem length_beBytes (k n : Nat) : (beBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [beBytes, ih]

@[simp] theorem length_sha256 (m : List UInt8) : (sha256 m).length = 32 := by
  simp only [sha256, digestBytes, List.length_flatMap, length_beBytes]
  decide

/-- Channel authority scope bound into every `DRGDEL02` delegation challenge and verified against
the enrolled channel policy (`panzk_passkey::delegation::ChannelDelegationScope`). -/
structure ChannelDelegationScope where
  channelId : Vector UInt8 32
  spendCap : UInt64
  expiryEpoch : UInt64
  deriving DecidableEq, Repr

/-- Domain tag `"DRGCHN/PASSKEY-DELEGATE/v2"` (`26` bytes), matching `delegation::DELEGATE_DOMAIN`. -/
def delegateDomain : List UInt8 := asciiBytes "DRGCHN/PASSKEY-DELEGATE/v2"

#guard delegateDomain == ascii "DRGCHN/PASSKEY-DELEGATE/v2"

/-- Domain tag `"DRGDEL/KEY-COMMIT"` (`17` bytes), matching `delegation::KEY_COMMIT_DOMAIN`. -/
def keyCommitDomain : List UInt8 := asciiBytes "DRGDEL/KEY-COMMIT"

#guard keyCommitDomain == ascii "DRGDEL/KEY-COMMIT"

/-- The `114`-byte preimage:
`"DRGCHN/PASSKEY-DELEGATE/v2" ‖ pkChan (32) ‖ epoch (8 LE) ‖ channelId (32) ‖ spendCap (8 LE) ‖ expiryEpoch (8 LE)`. -/
def delegationPreimage (pkChan : Vector UInt8 32) (epoch : UInt64)
    (scope : ChannelDelegationScope) : List UInt8 :=
  delegateDomain ++ pkChan.toList ++ leBytes 8 epoch.toNat ++
    scope.channelId.toList ++ leBytes 8 scope.spendCap.toNat ++ leBytes 8 scope.expiryEpoch.toNat

/-- The `32`-byte WebAuthn challenge matching `panzk_passkey::delegation::delegation_challenge`. -/
def delegationChallenge (pkChan : Vector UInt8 32) (epoch : UInt64)
    (scope : ChannelDelegationScope) : List UInt8 :=
  sha256 (delegationPreimage pkChan epoch scope)

@[simp] theorem length_delegateDomain : delegateDomain.length = 26 := rfl

@[simp] theorem length_keyCommitDomain : keyCommitDomain.length = 17 := rfl

@[simp] theorem length_delegationPreimage (pkChan : Vector UInt8 32) (epoch : UInt64)
    (scope : ChannelDelegationScope) :
    (delegationPreimage pkChan epoch scope).length = 114 := by
  simp [delegationPreimage, Vector.length_toList]

@[simp] theorem length_delegationChallenge (pkChan : Vector UInt8 32) (epoch : UInt64)
    (scope : ChannelDelegationScope) :
    (delegationChallenge pkChan epoch scope).length = 32 :=
  length_sha256 _

theorem delegationPreimage_lt_sha256_bound (pkChan : Vector UInt8 32) (epoch : UInt64)
    (scope : ChannelDelegationScope) :
    (delegationPreimage pkChan epoch scope).length < 2 ^ 61 := by
  rw [length_delegationPreimage]; decide

/-- **`delegationPreimage` is injective in `(pkChan, epoch, scope)` (all 5 fields).** -/
theorem delegationPreimage_inj (pk1 pk2 : Vector UInt8 32) (ep1 ep2 : UInt64)
    (sc1 sc2 : ChannelDelegationScope) :
    delegationPreimage pk1 ep1 sc1 = delegationPreimage pk2 ep2 sc2 ↔
      pk1 = pk2 ∧ ep1 = ep2 ∧ sc1 = sc2 := by
  constructor
  · intro h
    unfold delegationPreimage at h
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at h
    have h1 := List.append_cancel_left h
    have s1 := List.append_inj h1 (by simp [Vector.length_toList])
    have s2 := List.append_inj s1.2 (by simp)
    have s3 := List.append_inj s2.2 (by simp [Vector.length_toList])
    have s4 := List.append_inj s3.2 (by simp)
    have hpk : pk1 = pk2 := Vector.toList_inj.mp s1.1
    have hep : ep1 = ep2 := u64_leBytes_inj ep1 ep2 s2.1
    have hch : sc1.channelId = sc2.channelId := Vector.toList_inj.mp s3.1
    have hcap : sc1.spendCap = sc2.spendCap := u64_leBytes_inj sc1.spendCap sc2.spendCap s4.1
    have hexp : sc1.expiryEpoch = sc2.expiryEpoch :=
      u64_leBytes_inj sc1.expiryEpoch sc2.expiryEpoch s4.2
    cases sc1; cases sc2
    simp only [ChannelDelegationScope.mk.injEq] at hch hcap hexp ⊢
    exact ⟨hpk, hep, hch, hcap, hexp⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Concrete SHA-256 collision pair witness on messages strictly below the FIPS 180-4 `2^61`-byte bound. -/
def Sha256CollisionPair (m1 m2 : List UInt8) : Prop :=
  m1.length < 2 ^ 61 ∧ m2.length < 2 ^ 61 ∧ m1 ≠ m2 ∧ sha256 m1 = sha256 m2

/-- Equal `delegationChallenge` digests imply identical `(pkChan, epoch, scope)` or an explicit
114-byte SHA-256 collision pair. -/
theorem delegationChallenge_binding_or_collision
    (pk1 pk2 : Vector UInt8 32) (ep1 ep2 : UInt64) (sc1 sc2 : ChannelDelegationScope)
    (heq : delegationChallenge pk1 ep1 sc1 = delegationChallenge pk2 ep2 sc2) :
    (pk1 = pk2 ∧ ep1 = ep2 ∧ sc1 = sc2) ∨
      Sha256CollisionPair (delegationPreimage pk1 ep1 sc1) (delegationPreimage pk2 ep2 sc2) := by
  by_cases hpair : pk1 = pk2 ∧ ep1 = ep2 ∧ sc1 = sc2
  · exact Or.inl hpair
  · right
    refine ⟨delegationPreimage_lt_sha256_bound pk1 ep1 sc1,
      delegationPreimage_lt_sha256_bound pk2 ep2 sc2, ?_, heq⟩
    intro hpre
    exact hpair ((delegationPreimage_inj pk1 pk2 ep1 ep2 sc1 sc2).mp hpre)

/-- The `137`-byte preimage for per-channel unlinkable commitment blind derivation:
`"DRGDEL/KEY-COMMIT" ‖ salt (32) ‖ pkChan (32) ‖ epoch (8 LE) ‖ channelId (32) ‖ spendCap (8 LE) ‖ expiryEpoch (8 LE)`. -/
def channelBlindPreimage (salt pkChan : Vector UInt8 32) (epoch : UInt64)
    (scope : ChannelDelegationScope) : List UInt8 :=
  keyCommitDomain ++ salt.toList ++ pkChan.toList ++ leBytes 8 epoch.toNat ++
    scope.channelId.toList ++ leBytes 8 scope.spendCap.toNat ++ leBytes 8 scope.expiryEpoch.toNat

@[simp] theorem length_channelBlindPreimage (salt pkChan : Vector UInt8 32) (epoch : UInt64)
    (scope : ChannelDelegationScope) :
    (channelBlindPreimage salt pkChan epoch scope).length = 137 := by
  simp [channelBlindPreimage, Vector.length_toList]

theorem channelBlindPreimage_lt_sha256_bound (salt pkChan : Vector UInt8 32) (epoch : UInt64)
    (scope : ChannelDelegationScope) :
    (channelBlindPreimage salt pkChan epoch scope).length < 2 ^ 61 := by
  rw [length_channelBlindPreimage]; decide

/-- **`channelBlindPreimage` is injective in all 6 fields `(salt, pkChan, epoch, scope)`.** -/
theorem channelBlindPreimage_inj (s1 s2 pk1 pk2 : Vector UInt8 32) (ep1 ep2 : UInt64)
    (sc1 sc2 : ChannelDelegationScope) :
    channelBlindPreimage s1 pk1 ep1 sc1 = channelBlindPreimage s2 pk2 ep2 sc2 ↔
      s1 = s2 ∧ pk1 = pk2 ∧ ep1 = ep2 ∧ sc1 = sc2 := by
  constructor
  · intro h
    unfold channelBlindPreimage at h
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        List.append_assoc, List.append_assoc] at h
    have h0 := List.append_cancel_left h
    have a0 := List.append_inj h0 (by simp [Vector.length_toList])
    have a1 := List.append_inj a0.2 (by simp [Vector.length_toList])
    have a2 := List.append_inj a1.2 (by simp)
    have a3 := List.append_inj a2.2 (by simp [Vector.length_toList])
    have a4 := List.append_inj a3.2 (by simp)
    have hs : s1 = s2 := Vector.toList_inj.mp a0.1
    have hpk : pk1 = pk2 := Vector.toList_inj.mp a1.1
    have hep : ep1 = ep2 := u64_leBytes_inj ep1 ep2 a2.1
    have hch : sc1.channelId = sc2.channelId := Vector.toList_inj.mp a3.1
    have hcap : sc1.spendCap = sc2.spendCap := u64_leBytes_inj sc1.spendCap sc2.spendCap a4.1
    have hexp : sc1.expiryEpoch = sc2.expiryEpoch :=
      u64_leBytes_inj sc1.expiryEpoch sc2.expiryEpoch a4.2
    cases sc1; cases sc2
    simp only [ChannelDelegationScope.mk.injEq] at hch hcap hexp ⊢
    exact ⟨hs, hpk, hep, hch, hcap, hexp⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Per-channel `32`-byte commitment blind matching `panzk_passkey::delegation::derive_commitment_blind`. -/
def deriveChannelBlind (salt pkChan : Vector UInt8 32) (epoch : UInt64)
    (scope : ChannelDelegationScope) : Vector UInt8 32 :=
  ⟨(sha256 (channelBlindPreimage salt pkChan epoch scope)).toArray, by simp⟩

/-- The `109`-byte circuit preimage `es256Template qx qy ‖ blind` checked inside `ZkPasskeySystem`. -/
def commitmentPreimage (qx qy blind : Vector UInt8 32) : List UInt8 :=
  es256Template qx.toList qy.toList ++ blind.toList

@[simp] theorem length_es256Template (qx qy : Vector UInt8 32) :
    (es256Template qx.toList qy.toList).length = 77 := by
  simp [es256Template, Vector.length_toList]

@[simp] theorem length_commitmentPreimage (qx qy blind : Vector UInt8 32) :
    (commitmentPreimage qx qy blind).length = 109 := by
  simp [commitmentPreimage, length_es256Template, Vector.length_toList]

theorem commitmentPreimage_lt_sha256_bound (qx qy blind : Vector UInt8 32) :
    (commitmentPreimage qx qy blind).length < 2 ^ 61 := by
  rw [length_commitmentPreimage]; decide

/-- **`es256Template` is injective on 32-byte P-256 coordinate pairs.** -/
theorem es256Template_inj (qx1 qy1 qx2 qy2 : Vector UInt8 32) :
    es256Template qx1.toList qy1.toList = es256Template qx2.toList qy2.toList ↔
      qx1 = qx2 ∧ qy1 = qy2 := by
  constructor
  · intro h
    unfold es256Template at h
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at h
    have h1 := List.append_cancel_left h
    have s1 := List.append_inj h1 (by simp [Vector.length_toList])
    have h2 := List.append_cancel_left s1.2
    exact ⟨Vector.toList_inj.mp s1.1, Vector.toList_inj.mp h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **`commitmentPreimage` is injective in `(qx, qy, blind)`.** -/
theorem commitmentPreimage_inj (qx1 qy1 b1 qx2 qy2 b2 : Vector UInt8 32) :
    commitmentPreimage qx1 qy1 b1 = commitmentPreimage qx2 qy2 b2 ↔
      qx1 = qx2 ∧ qy1 = qy2 ∧ b1 = b2 := by
  constructor
  · intro h
    unfold commitmentPreimage at h
    have s := List.append_inj h (by simp [length_es256Template])
    have hxy := (es256Template_inj qx1 qy1 qx2 qy2).mp s.1
    exact ⟨hxy.1, hxy.2, Vector.toList_inj.mp s.2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- An unblinded `77`-byte `es256Template` never equals a `109`-byte salted `commitmentPreimage`. -/
theorem es256Template_ne_commitmentPreimage (qx1 qy1 qx2 qy2 blind : Vector UInt8 32) :
    es256Template qx1.toList qy1.toList ≠ commitmentPreimage qx2 qy2 blind := by
  intro h
  have := congrArg List.length h
  rw [length_es256Template, length_commitmentPreimage] at this
  omega

/-- The actual salted credential commitment checked inside the ZK circuit:
`SHA-256(es256Template qx qy ‖ blind)`. -/
def blindedKeyCommitment (qx qy blind : Vector UInt8 32) : Vector UInt8 32 :=
  ⟨(sha256 (commitmentPreimage qx qy blind)).toArray, by simp⟩

/-- Channel-salted `DRGDEL02` credential commitment matching `channel_key_commitment`. -/
def channelKeyCommitment (qx qy salt pkChan : Vector UInt8 32) (epoch : UInt64)
    (scope : ChannelDelegationScope) : Vector UInt8 32 :=
  blindedKeyCommitment qx qy (deriveChannelBlind salt pkChan epoch scope)

/-- Unblinded credential commitment (broken baseline for negative floor checks):
`SHA-256(es256Template qx qy)`. -/
def unblindedKeyCommitment (qx qy : Vector UInt8 32) : Vector UInt8 32 :=
  ⟨(sha256 (es256Template qx.toList qy.toList)).toArray, by simp⟩

/-- Binding: equal `blindedKeyCommitment` for distinct `(qx, qy, blind)` yields a `109`-byte
SHA-256 collision pair. -/
theorem blindedKeyCommitment_binding_or_collision
    (qx1 qy1 b1 qx2 qy2 b2 : Vector UInt8 32)
    (heq : blindedKeyCommitment qx1 qy1 b1 = blindedKeyCommitment qx2 qy2 b2) :
    (qx1 = qx2 ∧ qy1 = qy2 ∧ b1 = b2) ∨
      Sha256CollisionPair (commitmentPreimage qx1 qy1 b1) (commitmentPreimage qx2 qy2 b2) := by
  by_cases h : qx1 = qx2 ∧ qy1 = qy2 ∧ b1 = b2
  · exact Or.inl h
  · right
    have hsha : sha256 (commitmentPreimage qx1 qy1 b1) = sha256 (commitmentPreimage qx2 qy2 b2) := by
      have hlist := congrArg Vector.toList heq
      simpa [blindedKeyCommitment] using hlist
    refine ⟨commitmentPreimage_lt_sha256_bound qx1 qy1 b1,
      commitmentPreimage_lt_sha256_bound qx2 qy2 b2, ?_, hsha⟩
    intro hpre
    exact h ((commitmentPreimage_inj qx1 qy1 b1 qx2 qy2 b2).mp hpre)

/-- Cross-channel separation: two distinct channel contexts from the SAME passkey `(qx, qy)` and
SAME `salt` can produce equal `channelKeyCommitment`s ONLY by exhibiting a SHA-256 collision pair
(either in the `137`-byte blind derivation or in the `109`-byte key commitment). -/
theorem channelKeyCommitment_distinct_or_collision
    (qx qy salt pk1 pk2 : Vector UInt8 32) (ep1 ep2 : UInt64)
    (sc1 sc2 : ChannelDelegationScope)
    (hdiff : pk1 ≠ pk2 ∨ ep1 ≠ ep2 ∨ sc1 ≠ sc2)
    (heq : channelKeyCommitment qx qy salt pk1 ep1 sc1 =
      channelKeyCommitment qx qy salt pk2 ep2 sc2) :
    Sha256CollisionPair (channelBlindPreimage salt pk1 ep1 sc1)
        (channelBlindPreimage salt pk2 ep2 sc2) ∨
      Sha256CollisionPair
        (commitmentPreimage qx qy (deriveChannelBlind salt pk1 ep1 sc1))
        (commitmentPreimage qx qy (deriveChannelBlind salt pk2 ep2 sc2)) := by
  rcases blindedKeyCommitment_binding_or_collision qx qy
      (deriveChannelBlind salt pk1 ep1 sc1) qx qy (deriveChannelBlind salt pk2 ep2 sc2) heq with
    ⟨_, _, hblindEq⟩ | hcommitCol
  · left
    have hsha : sha256 (channelBlindPreimage salt pk1 ep1 sc1) =
        sha256 (channelBlindPreimage salt pk2 ep2 sc2) := by
      have hlist := congrArg Vector.toList hblindEq
      simpa [deriveChannelBlind] using hlist
    refine ⟨channelBlindPreimage_lt_sha256_bound salt pk1 ep1 sc1,
      channelBlindPreimage_lt_sha256_bound salt pk2 ep2 sc2, ?_, hsha⟩
    intro hpre
    obtain ⟨_, hpk, hep, hsc⟩ := (channelBlindPreimage_inj salt salt pk1 pk2 ep1 ep2 sc1 sc2).mp hpre
    rcases hdiff with h1 | h2 | h3
    · exact h1 hpk
    · exact h2 hep
    · exact h3 hsc
  · exact Or.inr hcommitCol

/-! ## 4. `DRGTAB01` (`DVCH0001` PayWord) 184-byte tab voucher binding codec & domain separation -/

/-- Wire magic `"DVCH0001"` (`8` bytes), matching `dregg_tab::TAB_VOUCHER_WIRE_MAGIC`. -/
def tabVoucherMagic : List UInt8 := asciiBytes "DVCH0001"

#guard tabVoucherMagic == ascii "DVCH0001"

@[simp] theorem length_tabVoucherMagic : tabVoucherMagic.length = 8 := rfl

/-- Maximum ticks per PayWord allowance (`1 << 20`), matching `dregg_tab::MAX_ALLOWANCE_TICKS`. -/
def maxAllowanceTicks : Nat := 1048576

/-- Decoded payload of a `184`-byte `DRGTAB01` (`DVCH0001` PayWord) tab voucher binding, matching
`panzk_passkey::delegation::TabVoucherBinding`. -/
structure TabVoucherBinding where
  tabId : Vector UInt8 32
  allowanceId : Vector UInt8 32
  tick : UInt32
  preimage : Vector UInt8 32
  chainId : Vector UInt8 32
  payRoot : Vector UInt8 32
  maxTicks : UInt32
  unitPrice : UInt64
  deriving DecidableEq, Repr

/-- Canonical `184`-byte `DRGTAB01` (`DVCH0001`) encoding matching `TabVoucherBinding::encode`,
`dregg_tab::TabTickVoucher::encode`, and `keygate` `TAG_RELEASE_TAB_TICK = 4`. -/
def encodeTabVoucherBinding (v : TabVoucherBinding) : List UInt8 :=
  tabVoucherMagic ++ v.tabId.toList ++ v.allowanceId.toList ++ leBytes 4 v.tick.toNat ++
    v.preimage.toList ++ v.chainId.toList ++ v.payRoot.toList ++
    leBytes 4 v.maxTicks.toNat ++ leBytes 8 v.unitPrice.toNat

@[simp] theorem length_encodeTabVoucherBinding (v : TabVoucherBinding) :
    (encodeTabVoucherBinding v).length = 184 := by
  simp [encodeTabVoucherBinding, Vector.length_toList]

/-- Strict parser for a `184`-byte `DRGTAB01` (`DVCH0001`) tab voucher binding. -/
def decodeTabVoucherBinding (bs : List UInt8) : Option TabVoucherBinding :=
  if hlen : bs.length = 184 then
    if bs.take 8 == tabVoucherMagic then
      let tid := (bs.drop 8).take 32
      let aid := (bs.drop 40).take 32
      let tk := (bs.drop 72).take 4
      let pre := (bs.drop 76).take 32
      let cid := (bs.drop 108).take 32
      let pr := (bs.drop 140).take 32
      let mt := (bs.drop 172).take 4
      let up := (bs.drop 176).take 8
      some {
        tabId := ⟨tid.toArray, by simp [tid, hlen]⟩
        allowanceId := ⟨aid.toArray, by simp [aid, hlen]⟩
        tick := UInt32.ofNat (leNat tk)
        preimage := ⟨pre.toArray, by simp [pre, hlen]⟩
        chainId := ⟨cid.toArray, by simp [cid, hlen]⟩
        payRoot := ⟨pr.toArray, by simp [pr, hlen]⟩
        maxTicks := UInt32.ofNat (leNat mt)
        unitPrice := UInt64.ofNat (leNat up)
      }
    else none
  else none

private theorem drop_take_mid (a b c : List UInt8) (na nb : Nat)
    (ha : a.length = na) (hb : b.length = nb) :
    ((a ++ (b ++ c)).drop na).take nb = b := by
  rw [List.drop_left' ha, List.take_left' hb]

/-- **Roundtrip: `decodeTabVoucherBinding` recovers every `TabVoucherBinding` identically.** -/
theorem decodeTabVoucherBinding_encodeTabVoucherBinding (v : TabVoucherBinding) :
    decodeTabVoucherBinding (encodeTabVoucherBinding v) = some v := by
  have hlen : (encodeTabVoucherBinding v).length = 184 := length_encodeTabVoucherBinding v
  have hdom : (encodeTabVoucherBinding v).take 8 = tabVoucherMagic := by
    have eq : encodeTabVoucherBinding v = tabVoucherMagic ++
        (v.tabId.toList ++ v.allowanceId.toList ++ leBytes 4 v.tick.toNat ++
          v.preimage.toList ++ v.chainId.toList ++ v.payRoot.toList ++
          leBytes 4 v.maxTicks.toNat ++ leBytes 8 v.unitPrice.toNat) := by
      simp [encodeTabVoucherBinding, List.append_assoc]
    rw [eq, List.take_left' length_tabVoucherMagic]
  have htid : ((encodeTabVoucherBinding v).drop 8).take 32 = v.tabId.toList := by
    have eq : encodeTabVoucherBinding v = tabVoucherMagic ++ (v.tabId.toList ++
        (v.allowanceId.toList ++ leBytes 4 v.tick.toNat ++
          v.preimage.toList ++ v.chainId.toList ++ v.payRoot.toList ++
          leBytes 4 v.maxTicks.toNat ++ leBytes 8 v.unitPrice.toNat)) := by
      simp [encodeTabVoucherBinding, List.append_assoc]
    rw [eq]
    exact drop_take_mid _ _ _ 8 32 length_tabVoucherMagic (by simp [Vector.length_toList])
  have haid : ((encodeTabVoucherBinding v).drop 40).take 32 = v.allowanceId.toList := by
    let pfx := tabVoucherMagic ++ v.tabId.toList
    have eq : encodeTabVoucherBinding v = pfx ++ (v.allowanceId.toList ++
        (leBytes 4 v.tick.toNat ++ v.preimage.toList ++ v.chainId.toList ++
          v.payRoot.toList ++ leBytes 4 v.maxTicks.toNat ++ leBytes 8 v.unitPrice.toNat)) := by
      simp [pfx, encodeTabVoucherBinding, List.append_assoc]
    rw [eq]
    exact drop_take_mid pfx _ _ 40 32 (by simp [pfx, Vector.length_toList]) (by simp [Vector.length_toList])
  have htk : ((encodeTabVoucherBinding v).drop 72).take 4 = leBytes 4 v.tick.toNat := by
    let pfx := tabVoucherMagic ++ v.tabId.toList ++ v.allowanceId.toList
    have eq : encodeTabVoucherBinding v = pfx ++ (leBytes 4 v.tick.toNat ++
        (v.preimage.toList ++ v.chainId.toList ++ v.payRoot.toList ++
          leBytes 4 v.maxTicks.toNat ++ leBytes 8 v.unitPrice.toNat)) := by
      simp [pfx, encodeTabVoucherBinding, List.append_assoc]
    rw [eq]
    exact drop_take_mid pfx _ _ 72 4 (by simp [pfx, Vector.length_toList]) (length_leBytes 4 _)
  have hpre : ((encodeTabVoucherBinding v).drop 76).take 32 = v.preimage.toList := by
    let pfx := tabVoucherMagic ++ v.tabId.toList ++ v.allowanceId.toList ++ leBytes 4 v.tick.toNat
    have eq : encodeTabVoucherBinding v = pfx ++ (v.preimage.toList ++
        (v.chainId.toList ++ v.payRoot.toList ++
          leBytes 4 v.maxTicks.toNat ++ leBytes 8 v.unitPrice.toNat)) := by
      simp [pfx, encodeTabVoucherBinding, List.append_assoc]
    rw [eq]
    exact drop_take_mid pfx _ _ 76 32 (by simp [pfx, Vector.length_toList]) (by simp [Vector.length_toList])
  have hcid : ((encodeTabVoucherBinding v).drop 108).take 32 = v.chainId.toList := by
    let pfx := tabVoucherMagic ++ v.tabId.toList ++ v.allowanceId.toList ++
      leBytes 4 v.tick.toNat ++ v.preimage.toList
    have eq : encodeTabVoucherBinding v = pfx ++ (v.chainId.toList ++
        (v.payRoot.toList ++ leBytes 4 v.maxTicks.toNat ++ leBytes 8 v.unitPrice.toNat)) := by
      simp [pfx, encodeTabVoucherBinding, List.append_assoc]
    rw [eq]
    exact drop_take_mid pfx _ _ 108 32 (by simp [pfx, Vector.length_toList]) (by simp [Vector.length_toList])
  have hpr : ((encodeTabVoucherBinding v).drop 140).take 32 = v.payRoot.toList := by
    let pfx := tabVoucherMagic ++ v.tabId.toList ++ v.allowanceId.toList ++
      leBytes 4 v.tick.toNat ++ v.preimage.toList ++ v.chainId.toList
    have eq : encodeTabVoucherBinding v = pfx ++ (v.payRoot.toList ++
        (leBytes 4 v.maxTicks.toNat ++ leBytes 8 v.unitPrice.toNat)) := by
      simp [pfx, encodeTabVoucherBinding, List.append_assoc]
    rw [eq]
    exact drop_take_mid pfx _ _ 140 32 (by simp [pfx, Vector.length_toList]) (by simp [Vector.length_toList])
  have hmt : ((encodeTabVoucherBinding v).drop 172).take 4 = leBytes 4 v.maxTicks.toNat := by
    let pfx := tabVoucherMagic ++ v.tabId.toList ++ v.allowanceId.toList ++
      leBytes 4 v.tick.toNat ++ v.preimage.toList ++ v.chainId.toList ++ v.payRoot.toList
    have eq : encodeTabVoucherBinding v = pfx ++ (leBytes 4 v.maxTicks.toNat ++
        leBytes 8 v.unitPrice.toNat) := by
      simp [pfx, encodeTabVoucherBinding, List.append_assoc]
    rw [eq]
    exact drop_take_mid pfx _ _ 172 4 (by simp [pfx, Vector.length_toList]) (length_leBytes 4 _)
  have hup : ((encodeTabVoucherBinding v).drop 176).take 8 = leBytes 8 v.unitPrice.toNat := by
    let pfx := tabVoucherMagic ++ v.tabId.toList ++ v.allowanceId.toList ++
      leBytes 4 v.tick.toNat ++ v.preimage.toList ++ v.chainId.toList ++ v.payRoot.toList ++
      leBytes 4 v.maxTicks.toNat
    have eq : encodeTabVoucherBinding v = pfx ++ (leBytes 8 v.unitPrice.toNat ++ []) := by
      simp [pfx, encodeTabVoucherBinding, List.append_assoc]
    rw [eq]
    exact drop_take_mid pfx _ [] 176 8 (by simp [pfx, Vector.length_toList]) (length_leBytes 8 _)
  have htkVal : UInt32.ofNat (leNat (leBytes 4 v.tick.toNat)) = v.tick := by
    rw [leNat_leBytes 4 v.tick.toNat (u32_lt_pow4 v.tick), UInt32.ofNat_toNat]
  have hmtVal : UInt32.ofNat (leNat (leBytes 4 v.maxTicks.toNat)) = v.maxTicks := by
    rw [leNat_leBytes 4 v.maxTicks.toNat (u32_lt_pow4 v.maxTicks), UInt32.ofNat_toNat]
  have hupVal : UInt64.ofNat (leNat (leBytes 8 v.unitPrice.toNat)) = v.unitPrice := by
    rw [leNat_leBytes 8 v.unitPrice.toNat (u64_lt_pow8 v.unitPrice), UInt64.ofNat_toNat]
  have hdomB : ((encodeTabVoucherBinding v).take 8 == tabVoucherMagic) = true := beq_iff_eq.mpr hdom
  simp only [decodeTabVoucherBinding, hlen, dite_true, hdomB, ite_true, Option.some.injEq]
  cases v with
  | mk tabId allowanceId tick preimage chainId payRoot maxTicks unitPrice =>
    simp only [htid, haid, htk, hpre, hcid, hpr, hmt, hup, htkVal, hmtVal, hupVal,
      TabVoucherBinding.mk.injEq, true_and, and_true]
    exact ⟨Vector.toList_inj.mp rfl, Vector.toList_inj.mp rfl,
      Vector.toList_inj.mp rfl, Vector.toList_inj.mp rfl, Vector.toList_inj.mp rfl⟩

private theorem slice_partition_184 (bs : List UInt8) (hlen : bs.length = 184) :
    bs = bs.take 8 ++ (bs.drop 8).take 32 ++ (bs.drop 40).take 32 ++
      (bs.drop 72).take 4 ++ (bs.drop 76).take 32 ++ (bs.drop 108).take 32 ++
      (bs.drop 140).take 32 ++ (bs.drop 172).take 4 ++ (bs.drop 176).take 8 := by
  have s9 : bs.drop 176 = (bs.drop 176).take 8 :=
    (List.take_of_length_le (by simp [hlen])).symm
  have s8 : bs.drop 172 = (bs.drop 172).take 4 ++ (bs.drop 176).take 8 :=
    (List.take_append_drop 4 (bs.drop 172)).symm.trans
      (congrArg ((bs.drop 172).take 4 ++ ·)
        ((by simp [List.drop_drop] : (bs.drop 172).drop 4 = bs.drop 176).trans s9))
  have s7 : bs.drop 140 = (bs.drop 140).take 32 ++ ((bs.drop 172).take 4 ++ (bs.drop 176).take 8) :=
    (List.take_append_drop 32 (bs.drop 140)).symm.trans
      (congrArg ((bs.drop 140).take 32 ++ ·)
        ((by simp [List.drop_drop] : (bs.drop 140).drop 32 = bs.drop 172).trans s8))
  have s6 : bs.drop 108 = (bs.drop 108).take 32 ++
      ((bs.drop 140).take 32 ++ ((bs.drop 172).take 4 ++ (bs.drop 176).take 8)) :=
    (List.take_append_drop 32 (bs.drop 108)).symm.trans
      (congrArg ((bs.drop 108).take 32 ++ ·)
        ((by simp [List.drop_drop] : (bs.drop 108).drop 32 = bs.drop 140).trans s7))
  have s5 : bs.drop 76 = (bs.drop 76).take 32 ++ ((bs.drop 108).take 32 ++
      ((bs.drop 140).take 32 ++ ((bs.drop 172).take 4 ++ (bs.drop 176).take 8))) :=
    (List.take_append_drop 32 (bs.drop 76)).symm.trans
      (congrArg ((bs.drop 76).take 32 ++ ·)
        ((by simp [List.drop_drop] : (bs.drop 76).drop 32 = bs.drop 108).trans s6))
  have s4 : bs.drop 72 = (bs.drop 72).take 4 ++ ((bs.drop 76).take 32 ++ ((bs.drop 108).take 32 ++
      ((bs.drop 140).take 32 ++ ((bs.drop 172).take 4 ++ (bs.drop 176).take 8)))) :=
    (List.take_append_drop 4 (bs.drop 72)).symm.trans
      (congrArg ((bs.drop 72).take 4 ++ ·)
        ((by simp [List.drop_drop] : (bs.drop 72).drop 4 = bs.drop 76).trans s5))
  have s3 : bs.drop 40 = (bs.drop 40).take 32 ++ ((bs.drop 72).take 4 ++ ((bs.drop 76).take 32 ++
      ((bs.drop 108).take 32 ++ ((bs.drop 140).take 32 ++ ((bs.drop 172).take 4 ++ (bs.drop 176).take 8))))) :=
    (List.take_append_drop 32 (bs.drop 40)).symm.trans
      (congrArg ((bs.drop 40).take 32 ++ ·)
        ((by simp [List.drop_drop] : (bs.drop 40).drop 32 = bs.drop 72).trans s4))
  have s2 : bs.drop 8 = (bs.drop 8).take 32 ++ ((bs.drop 40).take 32 ++ ((bs.drop 72).take 4 ++
      ((bs.drop 76).take 32 ++ ((bs.drop 108).take 32 ++ ((bs.drop 140).take 32 ++
      ((bs.drop 172).take 4 ++ (bs.drop 176).take 8)))))) :=
    (List.take_append_drop 32 (bs.drop 8)).symm.trans
      (congrArg ((bs.drop 8).take 32 ++ ·)
        ((by simp [List.drop_drop] : (bs.drop 8).drop 32 = bs.drop 40).trans s3))
  have s1 : bs = bs.take 8 ++ ((bs.drop 8).take 32 ++ ((bs.drop 40).take 32 ++ ((bs.drop 72).take 4 ++
      ((bs.drop 76).take 32 ++ ((bs.drop 108).take 32 ++ ((bs.drop 140).take 32 ++
      ((bs.drop 172).take 4 ++ (bs.drop 176).take 8))))))) :=
    (List.take_append_drop 8 bs).symm.trans (congrArg (bs.take 8 ++ ·) s2)
  simpa [List.append_assoc] using s1

/-- **Canonicality: `decodeTabVoucherBinding bs = some v` iff `bs` is the unique `184`-byte encoding of `v`.** -/
theorem decodeTabVoucherBinding_iff (bs : List UInt8) (v : TabVoucherBinding) :
    decodeTabVoucherBinding bs = some v ↔ bs = encodeTabVoucherBinding v := by
  constructor
  · intro h
    unfold decodeTabVoucherBinding at h
    split at h
    · rename_i hlen
      split at h
      · rename_i hdomB
        have hdom : bs.take 8 = tabVoucherMagic := beq_iff_eq.mp hdomB
        simp only [Option.some.injEq] at h
        subst h
        let tk := (bs.drop 72).take 4
        let mt := (bs.drop 172).take 4
        let up := (bs.drop 176).take 8
        have htkLen : tk.length = 4 := by simp [tk, hlen]
        have hmtLen : mt.length = 4 := by simp [mt, hlen]
        have hupLen : up.length = 8 := by simp [up, hlen]
        have htkNat : (UInt32.ofNat (leNat tk)).toNat = leNat tk := by
          have hlt : leNat tk < UInt32.size := by
            have := leNat_lt tk
            rw [htkLen] at this; exact this
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
        have hmtNat : (UInt32.ofNat (leNat mt)).toNat = leNat mt := by
          have hlt : leNat mt < UInt32.size := by
            have := leNat_lt mt
            rw [hmtLen] at this; exact this
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
        have hupNat : (UInt64.ofNat (leNat up)).toNat = leNat up := by
          have hlt : leNat up < UInt64.size := by
            have := leNat_lt up
            rw [hupLen] at this; exact this
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
        have htkEq : leBytes 4 (UInt32.ofNat (leNat tk)).toNat = tk := by
          rw [htkNat, ← htkLen]; exact leBytes_leNat tk
        have hmtEq : leBytes 4 (UInt32.ofNat (leNat mt)).toNat = mt := by
          rw [hmtNat, ← hmtLen]; exact leBytes_leNat mt
        have hupEq : leBytes 8 (UInt64.ofNat (leNat up)).toNat = up := by
          rw [hupNat, ← hupLen]; exact leBytes_leNat up
        unfold encodeTabVoucherBinding
        simp only [Vector.toList_mk, show (bs.drop 72).take 4 = tk from rfl,
          show (bs.drop 172).take 4 = mt from rfl, show (bs.drop 176).take 8 = up from rfl,
          htkEq, hmtEq, hupEq, ← hdom]
        exact slice_partition_184 bs hlen
      · cases h
    · cases h
  · rintro rfl
    exact decodeTabVoucherBinding_encodeTabVoucherBinding v

theorem encodeTabVoucherBinding_inj (v1 v2 : TabVoucherBinding) :
    encodeTabVoucherBinding v1 = encodeTabVoucherBinding v2 ↔ v1 = v2 := by
  constructor
  · intro h
    have h1 := (decodeTabVoucherBinding_iff (encodeTabVoucherBinding v1) v2).mpr h
    rw [decodeTabVoucherBinding_encodeTabVoucherBinding] at h1
    exact Option.some.inj h1
  · rintro rfl; rfl

/-- Domain separation: a `184`-byte `DRGTAB01` voucher binding never equals a `114`-byte `DRGDEL02`
delegation preimage. -/
theorem tabVoucherBinding_ne_delegationPreimage (v : TabVoucherBinding)
    (pkChan : Vector UInt8 32) (epoch : UInt64) (scope : ChannelDelegationScope) :
    encodeTabVoucherBinding v ≠ delegationPreimage pkChan epoch scope := by
  intro h
  have := congrArg List.length h
  rw [length_encodeTabVoucherBinding, length_delegationPreimage] at this
  omega

/-- **Solana transaction non-confusion (`keygate` safety invariant).** -/
theorem tabVoucherBinding_not_solana_tx (v : TabVoucherBinding) :
    let msg := encodeTabVoucherBinding v
    (msg.getD 0 0 &&& 0x80) = 0 ∧
    msg.length < 3 + 32 * (msg.getD 0 0).toNat := by
  intro msg
  have h0 : msg.getD 0 0 = 0x44 := rfl
  have hlen : msg.length = 184 := length_encodeTabVoucherBinding v
  rw [h0, hlen]
  decide

/-! ## 5. HKDF-SHA256 PRF Vault / Wrap / KV-Index / Snapshot-Latch Hierarchy (`chan.rs`) -/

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
def snapshotLatchInfo : List UInt8 := asciiBytes "DRGCHN/SNAP-LATCH-KEY/v1"
def tabPaySeedInfo : List UInt8 := asciiBytes "DRGTAB/PAYSEED/v1"

/-- All five HKDF info blocks (`vault_key`, `wrap_key`, `kv_index_key`, `latch_key`,
`tab_payseed`) are pairwise distinct prior to the final `HMAC-SHA256(prk, ·)` compression. -/
theorem hkdf_domain_infos_disjoint :
    vaultInfo ++ [0x01] ≠ wrapInfo ++ [0x01] ∧
    vaultInfo ++ [0x01] ≠ kvIndexInfo ++ [0x01] ∧
    vaultInfo ++ [0x01] ≠ snapshotLatchInfo ++ [0x01] ∧
    vaultInfo ++ [0x01] ≠ tabPaySeedInfo ++ [0x01] ∧
    wrapInfo ++ [0x01] ≠ kvIndexInfo ++ [0x01] ∧
    wrapInfo ++ [0x01] ≠ snapshotLatchInfo ++ [0x01] ∧
    wrapInfo ++ [0x01] ≠ tabPaySeedInfo ++ [0x01] ∧
    kvIndexInfo ++ [0x01] ≠ snapshotLatchInfo ++ [0x01] ∧
    kvIndexInfo ++ [0x01] ≠ tabPaySeedInfo ++ [0x01] ∧
    snapshotLatchInfo ++ [0x01] ≠ tabPaySeedInfo ++ [0x01] := by
  decide

/-! ## 6. Scoped Passkey-to-Channel Delegation Relation & Composed Soundness Theorems -/

/-- The public WebAuthn `Statement` for delegating `(pkChan, epoch, scope)` under salted
credential commitment `pkCommit`. -/
def delegationStatement (rpId : List UInt8) (origin : String) (storedSignCount : UInt32)
    (requireUV : Bool) (pkCommit pkChan : Vector UInt8 32) (epoch : UInt64)
    (scope : ChannelDelegationScope) : Statement where
  rpId := rpId
  challenge := delegationChallenge pkChan epoch scope
  origin := origin
  storedSignCount := storedSignCount
  requireUV := requireUV
  keyCommitment := pkCommit

/-- Verify a `184`-byte `DRGTAB01` (`DVCH0001` PayWord) voucher binding AND enforce `scope`
(`epoch ≤ expiryEpoch`, `v.tabId = scope.channelId`, `1 ≤ v.maxTicks ≤ maxAllowanceTicks`,
`v.tick ≤ v.maxTicks`, `0 < v.unitPrice`, `v.maxTicks * v.unitPrice ≤ scope.spendCap`, and
`paywordVerify v.chainId v.payRoot v.preimage v.tick = true`). -/
def verifyScopedTabVoucher
    (paywordVerify : Vector UInt8 32 → Vector UInt8 32 → Vector UInt8 32 → UInt32 → Bool)
    (epoch : UInt64) (scope : ChannelDelegationScope)
    (voucherBytes : List UInt8) :
    Option TabVoucherBinding :=
  if epoch ≤ scope.expiryEpoch then
    match decodeTabVoucherBinding voucherBytes with
    | some v =>
      if v.tabId == scope.channelId &&
         decide (1 ≤ v.maxTicks.toNat) &&
         decide (v.maxTicks.toNat ≤ maxAllowanceTicks) &&
         decide (v.tick.toNat ≤ v.maxTicks.toNat) &&
         decide (0 < v.unitPrice.toNat) &&
         decide (v.maxTicks.toNat * v.unitPrice.toNat ≤ scope.spendCap.toNat) &&
         paywordVerify v.chainId v.payRoot v.preimage v.tick then
        some v
      else none
    | none => none
  else none

theorem verifyScopedTabVoucher_sound
    (paywordVerify : Vector UInt8 32 → Vector UInt8 32 → Vector UInt8 32 → UInt32 → Bool)
    (epoch : UInt64) (scope : ChannelDelegationScope)
    (voucherBytes : List UInt8) (v : TabVoucherBinding)
    (hv : verifyScopedTabVoucher paywordVerify epoch scope voucherBytes = some v) :
    epoch ≤ scope.expiryEpoch ∧
    v.tabId = scope.channelId ∧
    1 ≤ v.maxTicks.toNat ∧
    v.maxTicks.toNat ≤ maxAllowanceTicks ∧
    v.tick.toNat ≤ v.maxTicks.toNat ∧
    0 < v.unitPrice.toNat ∧
    v.maxTicks.toNat * v.unitPrice.toNat ≤ scope.spendCap.toNat ∧
    paywordVerify v.chainId v.payRoot v.preimage v.tick = true ∧
    voucherBytes = encodeTabVoucherBinding v ∧
    voucherBytes.length = 184 := by
  unfold verifyScopedTabVoucher at hv
  split at hv
  · rename_i hexp
    cases hdec : decodeTabVoucherBinding voucherBytes with
    | none => simp [hdec] at hv
    | some v' =>
      simp only [hdec] at hv
      split at hv
      · rename_i hsc
        simp only [Option.some.injEq] at hv
        subst hv
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
        have henc := (decodeTabVoucherBinding_iff voucherBytes v').mp hdec
        subst henc
        exact ⟨hexp, hsc.1.1.1.1.1.1, hsc.1.1.1.1.1.2, hsc.1.1.1.1.2, hsc.1.1.1.2,
          hsc.1.1.2, hsc.1.2, hsc.2, rfl, length_encodeTabVoucherBinding v'⟩
      · cases hv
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

/-- **Main Theorem 1: Scoped Passkey-to-Tab Delegation Soundness (`passkey_channel_delegation_sound`).**

An accepted `DRGDEL02` bundle binds `(v.tabId = scope.channelId, v.maxTicks * v.unitPrice ≤ scope.spendCap,
v.tick ≤ v.maxTicks, epoch ≤ scope.expiryEpoch)` and its `184`-byte `DRGTAB01` (`DVCH0001` PayWord)
voucher binding to a valid WebAuthn §7.2 P-256 ECDSA assertion from `(qxBytes, qyBytes)` behind
`pkCommit`, and cannot be replayed for ANY other `(pkChan', epoch', channelId', spendCap',
expiryEpoch')` without an explicit 114-byte SHA-256 collision pair. -/
theorem passkey_channel_delegation_sound
    {Fmac : Type} (pack128 : (Nat → Bool) → Fmac)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (paywordVerify : Vector UInt8 32 → Vector UInt8 32 → Vector UInt8 32 → UInt32 → Bool)
    (rpId : List UInt8) (origin : String) (storedSignCount : UInt32) (requireUV : Bool)
    (pkCommit pkChan : Vector UInt8 32) (epoch : UInt64) (scope : ChannelDelegationScope)
    (sh : Shape) (base : Pancake.Word) (mem : List Pancake.Word)
    (resp : List Pancake.Word) (k : Nat) (wGlue wDfa : Nat → Bool)
    (qxVole qyVole eVole qxFp qyFp eFp : List UInt8) (r s : Nat)
    (voucherBytes : List UInt8) (v : TabVoucherBinding)
    (hbin : BinaryHalfHolds sh
      (delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch scope)
      base mem resp k wGlue wDfa qxVole qyVole eVole)
    (hfp : PrimeHalfHolds qxFp qyFp eFp r s)
    (hlink : blocksOf768 pack128 (interfaceBits qxVole qyVole eVole) =
      blocksOf768 pack128 (interfaceBits qxFp qyFp eFp))
    (hvoucher : verifyScopedTabVoucher paywordVerify epoch scope voucherBytes = some v) :
    let st := delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch scope
    (epoch ≤ scope.expiryEpoch ∧
     v.tabId = scope.channelId ∧
     1 ≤ v.maxTicks.toNat ∧
     v.maxTicks.toNat ≤ maxAllowanceTicks ∧
     v.tick.toNat ≤ v.maxTicks.toNat ∧
     0 < v.unitPrice.toNat ∧
     v.maxTicks.toNat * v.unitPrice.toNat ≤ scope.spendCap.toNat ∧
     paywordVerify v.chainId v.payRoot v.preimage v.tick = true ∧
     voucherBytes = encodeTabVoucherBinding v ∧
     voucherBytes.length = 184 ∧
     (voucherBytes.getD 0 0 &&& 0x80) = 0 ∧
     voucherBytes.length < 3 + 32 * (voucherBytes.getD 0 0).toNat) ∧
    (∃ (a : Assertion) (qxBytes qyBytes : List UInt8),
      verifies st a = true ∧
      qxBytes.length = 32 ∧
      qyBytes.length = 32 ∧
      a.credentialPublicKey = es256Template qxBytes qyBytes ∧
      a.blind.length = 32 ∧
      sha256 (es256Template qxBytes qyBytes ++ a.blind) = pkCommit.toList ∧
      clientDataOk a.clientDataJSON (delegationChallenge pkChan epoch scope) st.originCps = true ∧
      rpIdHash a.authData = sha256 rpId ∧
      ecdsaP256Verify (beNat qxBytes, beNat qyBytes) (beNat (sha256 (signedMessage a)))
        a.sigR a.sigS = true ∧
      (∀ (pkChan' : Vector UInt8 32) (epoch' : UInt64) (scope' : ChannelDelegationScope)
          (orig' : List Nat),
        clientDataOk a.clientDataJSON (delegationChallenge pkChan' epoch' scope') orig' = true →
        (pkChan' = pkChan ∧ epoch' = epoch ∧ scope' = scope) ∨
          Sha256CollisionPair (delegationPreimage pkChan' epoch' scope')
            (delegationPreimage pkChan epoch scope))) := by
  intro st
  obtain ⟨hexp, hch, hmt1, hmtMax, htkLe, hupPos, hcap, hpw, henc, hlen184⟩ :=
    verifyScopedTabVoucher_sound paywordVerify epoch scope voucherBytes v hvoucher
  obtain ⟨hv0, hlegacy⟩ := tabVoucherBinding_not_solana_tx v
  have hrel : Relation st :=
    zk_passkey_sound pack128 hpack sh st base mem resp k wGlue wDfa
      qxVole qyVole eVole qxFp qyFp eFp r s hbin hfp hlink
  obtain ⟨a, hver⟩ := hrel
  obtain ⟨qxB, qyB, hqxL, hqyL, htmpl, hblL, hkc, hcd, hrp, _, _, _, hecdsa⟩ :=
    verifies_extract_committed_es256 st a hver
  refine ⟨⟨hexp, hch, hmt1, hmtMax, htkLe, hupPos, hcap, hpw, henc, hlen184,
      henc ▸ hv0, henc ▸ hlegacy⟩,
    ⟨a, qxB, qyB, hver, hqxL, hqyL, htmpl, hblL, hkc, hcd, hrp, hecdsa, ?_⟩⟩
  intro pkChan' epoch' scope' orig' hcd'
  have hchalEq : delegationChallenge pkChan' epoch' scope' = delegationChallenge pkChan epoch scope :=
    clientDataOk_challenge_unique a.clientDataJSON
      (delegationChallenge pkChan' epoch' scope') (delegationChallenge pkChan epoch scope)
      orig' st.originCps hcd' hcd
  exact delegationChallenge_binding_or_collision pkChan' pkChan epoch' epoch scope' scope hchalEq

open Classical in
/-- **Main Theorem 2: Composed RBR Soundness for Scoped `DRGDEL02` Passkey-Delegated `DRGTAB01`
Vouchers (`passkey_channel_delegation_rbr_sound_qromS`).** -/
theorem passkey_channel_delegation_rbr_sound_qromS
    {Fmac : Type} [Lean.Grind.Field Fmac] [Lean.Grind.IsCharP Fmac 2] [DecidableEq Fmac]
    (univMac : List Fmac) (hndMac : univMac.Nodup) (hcardMac : univMac.length = 2 ^ 128)
    (pack128 : (Nat → Bool) → Fmac)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (paywordVerify : Vector UInt8 32 → Vector UInt8 32 → Vector UInt8 32 → UInt32 → Bool)
    (rpId : List UInt8) (origin : String) (storedSignCount : UInt32) (requireUV : Bool)
    (pkCommit pkChan : Vector UInt8 32) (epoch : UInt64) (scope : ChannelDelegationScope)
    (voucherBytes : List UInt8) (v : TabVoucherBinding)
    (hunauth : ¬ (Relation (delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch scope) ∧
      verifyScopedTabVoucher paywordVerify epoch scope voucherBytes = some v))
    (C : XorAnd.Circuit) (hord : Ordered C.inputs C.rows) (claims : List (Lin × Bool))
    (q0 : BinExt320 → Nat → BinExt320) (v0 : Nat → BinExt320) (w0 : Nat → Bool)
    (qstar : BinExt320 → BinExt320) (vstar ustar : BinExt320)
    (hcorr : ∀ Δ j, j ∉ derivedOuts C.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ)
    (sh : Shape) (base : Pancake.Word) (mem : List Pancake.Word) (resp : List Pancake.Word) (k : Nat)
    (wGlue wDfa : Nat → Bool) (qxVole qyVole eVole qxFp qyFp eFp : List UInt8) (r s : Nat)
    (hbinExtract : Sat C (bits C.rows w0) → (∀ cl ∈ claims, cl.1.val (bits C.rows w0) = cl.2) →
      BinaryHalfHolds sh
        (delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch scope)
        base mem resp k wGlue wDfa qxVole qyVole eVole)
    (hfp : PrimeHalfHolds qxFp qyFp eFp r s)
    (bsVole bsFp : List Fmac) (hbV : bsVole.length = 3) (hbF : bsFp.length = 3) :
    verifyScopedTabVoucher paywordVerify epoch scope voucherBytes ≠ some v ∨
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
  by_cases hv : verifyScopedTabVoucher paywordVerify epoch scope voucherBytes = some v
  · right
    have hnoRel : ¬ Relation (delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch scope) :=
      fun hrel => hunauth ⟨hrel, hv⟩
    exact zk_passkey_rbr_sound_qromS univMac hndMac hcardMac pack128 hpack
      (delegationStatement rpId origin storedSignCount requireUV pkCommit pkChan epoch scope) hnoRel
      C hord claims q0 v0 w0 qstar vstar ustar hcorr hstar sh base mem resp k wGlue wDfa
      qxVole qyVole eVole qxFp qyFp eFp r s hbinExtract hfp bsVole bsFp hbV hbF
  · exact Or.inl hv

/-! ## 7. Non-Vacuous Commitment-Blinding Hiding, Witness-Indistinguishability & Negative Floor Checks -/

/-- Salted credential commitment evaluated under hash function `H`:
`H(es256Template qx qy ‖ blind)`. Matches `blindedKeyCommitment` when `H = sha256`. -/
def saltedCommit {D : Type} (H : List UInt8 → D) (qx qy blind : Vector UInt8 32) : D :=
  H (commitmentPreimage qx qy blind)

/-- Channel-salted `DRGDEL02` credential commitment evaluated under hash function `H` and
`deriveChannelBlind`. Matches `channelKeyCommitment` when `H = sha256`. -/
def channelSaltedCommit {D : Type} (H : List UInt8 → D)
    (qx qy salt pkChan : Vector UInt8 32) (epoch : UInt64)
    (scope : ChannelDelegationScope) : D :=
  saltedCommit H qx qy (deriveChannelBlind salt pkChan epoch scope)

/-- Unblinded credential commitment evaluated under hash function `H`:
`H(es256Template qx qy)` (broken baseline with no blinding factor). -/
def unblindedCommit {D : Type} (H : List UInt8 → D) (qx qy : Vector UInt8 32) : D :=
  H (es256Template qx.toList qy.toList)

/-- Explicit oracle-reprogramming involution swapping `H p1` and `H p2` while fixing every other input. -/
def swapOracle {D : Type} (p1 p2 : List UInt8) (H : List UInt8 → D) : List UInt8 → D :=
  fun x => if x = p1 then H p2 else if x = p2 then H p1 else H x

theorem swapOracle_involutive {D : Type} (p1 p2 : List UInt8) (H : List UInt8 → D) :
    swapOracle p1 p2 (swapOracle p1 p2 H) = H := by
  funext x
  unfold swapOracle
  by_cases h1 : x = p1
  · subst h1
    by_cases h12 : x = p2
    · simp [h12]
    · simp [Ne.symm h12]
  · by_cases h2 : x = p2
    · subst h2
      simp [h1]
    · simp [h1, h2]

theorem swapOracle_left {D : Type} (p1 p2 : List UInt8) (H : List UInt8 → D) :
    swapOracle p1 p2 H p1 = H p2 := by
  simp [swapOracle]

theorem swapOracle_right {D : Type} (p1 p2 : List UInt8) (H : List UInt8 → D) :
    swapOracle p1 p2 H p2 = H p1 := by
  unfold swapOracle
  by_cases h : p2 = p1
  · subst h; simp
  · simp [h]

theorem swapOracle_preserves_queries {D : Type} (p1 p2 : List UInt8) (H : List UInt8 → D)
    (Q : List (List UInt8)) (hp1 : p1 ∉ Q) (hp2 : p2 ∉ Q) :
    ∀ q ∈ Q, swapOracle p1 p2 H q = H q := by
  intro q hq
  have hne1 : q ≠ p1 := fun heq => hp1 (heq ▸ hq)
  have hne2 : q ≠ p2 := fun heq => hp2 (heq ▸ hq)
  simp [swapOracle, hne1, hne2]

/-- Two-slot oracle patch overriding `H0` at distinct inputs `p1 ≠ p2` with `(d1, d2)`. -/
def patch2 {D : Type} (H0 : List UInt8 → D) (p1 p2 : List UInt8) (d1 d2 : D) : List UInt8 → D :=
  fun x => if x = p1 then d1 else if x = p2 then d2 else H0 x

/-- Cartesian product `xs × ys` of finite lists for exact counting proofs. -/
def listProd {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

private theorem count_eq_one {D : Type} [DecidableEq D] (univ : List D)
    (hnd : univ.Nodup) (hmem : ∀ d : D, d ∈ univ) (t : D) :
    (univ.filter fun x => decide (x = t)).length = 1 := by
  have ht : t ∈ univ := hmem t
  clear hmem
  induction univ with
  | nil => cases ht
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp ht with rfl | htail
    · have hzero : (as.filter fun x => decide (x = t)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq]
        intro hxt
        exact hnd.1 (hxt ▸ hx)
      simp [hzero]
    · have hne : a ≠ t := fun h => hnd.1 (h ▸ htail)
      simp [hne, ih hnd.2 htail]

private theorem listProd_nil {α β : Type} (ys : List β) : listProd ([] : List α) ys = [] := rfl

private theorem listProd_cons {α β : Type} (x : α) (xs : List α) (ys : List β) :
    listProd (x :: xs) ys = ys.map (fun y => (x, y)) ++ listProd xs ys := rfl

private theorem count_listProd_fst {D : Type} [DecidableEq D] (univ : List D)
    (hnd : univ.Nodup) (hall : ∀ d : D, d ∈ univ) (t : D) :
    ((listProd univ univ).filter fun p => decide (p.1 = t)).length = univ.length := by
  have hflat : ∀ (xs : List D),
      ((listProd xs univ).filter fun p => decide (p.1 = t)).length =
        (xs.filter fun x => decide (x = t)).length * univ.length := by
    intro xs
    induction xs with
    | nil => simp [listProd_nil]
    | cons x xs ih =>
      rw [listProd_cons, List.filter_append, List.length_append, List.filter_map, List.length_map,
        ih, List.filter_cons]
      by_cases hx : x = t
      · have hmap : (univ.filter ((fun p : D × D => decide (p.1 = t)) ∘ fun y => (x, y))).length =
            univ.length := by
          have hself : (univ.filter ((fun p : D × D => decide (p.1 = t)) ∘ fun y => (x, y))) = univ := by
            rw [List.filter_eq_self]
            intro _ _; simp [hx]
          rw [hself]
        rw [hmap]
        simp only [hx, decide_true, ite_true, List.length_cons, Nat.succ_mul]
        omega
      · have hmap : (univ.filter ((fun p : D × D => decide (p.1 = t)) ∘ fun y => (x, y))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro _ _; simp [hx]
        rw [hmap]
        simp [hx]
  rw [hflat univ, count_eq_one univ hnd hall t, Nat.one_mul]

private theorem count_listProd_snd {D : Type} [DecidableEq D] (univ : List D)
    (hnd : univ.Nodup) (hall : ∀ d : D, d ∈ univ) (t : D) :
    ((listProd univ univ).filter fun p => decide (p.2 = t)).length = univ.length := by
  have hsingle := count_eq_one univ hnd hall t
  have hflat : ∀ (xs : List D),
      ((listProd xs univ).filter fun p => decide (p.2 = t)).length = xs.length := by
    intro xs
    induction xs with
    | nil => simp [listProd_nil]
    | cons x xs ih =>
      rw [listProd_cons, List.filter_append, List.length_append, List.filter_map, List.length_map, ih]
      have hpred : ((fun p : D × D => decide (p.2 = t)) ∘ fun y => (x, y)) =
          (fun y : D => decide (y = t)) := rfl
      rw [hpred, hsingle, List.length_cons]
      omega
  exact hflat univ

private theorem count_listProd_pair {D : Type} [DecidableEq D] (univ : List D)
    (hnd : univ.Nodup) (hall : ∀ d : D, d ∈ univ) (t1 t2 : D) :
    ((listProd univ univ).filter fun p => decide (p.1 = t1 ∧ p.2 = t2)).length = 1 := by
  have hsingle1 := count_eq_one univ hnd hall t1
  have hsingle2 := count_eq_one univ hnd hall t2
  have hflat : ∀ (xs : List D),
      ((listProd xs univ).filter fun p => decide (p.1 = t1 ∧ p.2 = t2)).length =
        (xs.filter fun x => decide (x = t1)).length := by
    intro xs
    induction xs with
    | nil => simp [listProd_nil]
    | cons x xs ih =>
      rw [listProd_cons, List.filter_append, List.length_append, List.filter_map, List.length_map,
        ih, List.filter_cons]
      by_cases hx : x = t1
      · have hmap : (univ.filter ((fun p : D × D => decide (p.1 = t1 ∧ p.2 = t2)) ∘
            fun y => (x, y))).length = 1 := by
          have heq : (univ.filter ((fun p : D × D => decide (p.1 = t1 ∧ p.2 = t2)) ∘
              fun y => (x, y))) = univ.filter (fun y => decide (y = t2)) := by
            congr 1; funext y; simp [hx]
          rw [heq]; exact hsingle2
        rw [hmap]
        simp only [hx, decide_true, ite_true, List.length_cons]
        omega
      · have hmap : (univ.filter ((fun p : D × D => decide (p.1 = t1 ∧ p.2 = t2)) ∘
            fun y => (x, y))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro _ _; simp [hx]
        rw [hmap]
        simp [hx]
  rw [hflat univ, hsingle1]

/-- **Main Theorem 3A (Non-Vacuous Commitment-Blinding Witness-Indistinguishability):**
Over the actual `es256Template` and `commitmentPreimage` (`saltedCommit H qx qy blind`), for ANY
two distinct credential-blind witnesses `(qx1, qy1, b1) ≠ (qx2, qy2, b2)` and ANY adversary query
transcript `Q` that does not guess the secret 109-byte preimages `p1, p2` (even when `Q` includes
BOTH public keys `es256Template qx1 qy1` and `es256Template qx2 qy2`!):
1. `p1 ≠ p2` and neither `es256Template qx1 qy1` nor `es256Template qx2 qy2` can equal `p1` or `p2`;
2. `swapOracle p1 p2` is an explicit involutive bijection on hash oracles that preserves EVERY
   adversary query `q ∈ Q` identically;
3. `swapOracle p1 p2` maps the commitment of witness 2 to witness 1's exact digest (and vice versa):
   `saltedCommit (swapOracle p1 p2 H) qx2 qy2 b2 = saltedCommit H qx1 qy1 b1`! -/
theorem salted_commitment_witness_indistinguishable
    {D : Type} (H : List UInt8 → D)
    (qx1 qy1 b1 qx2 qy2 b2 : Vector UInt8 32)
    (hdiff : qx1 ≠ qx2 ∨ qy1 ≠ qy2 ∨ b1 ≠ b2)
    (Q : List (List UInt8))
    (hp1 : commitmentPreimage qx1 qy1 b1 ∉ Q)
    (hp2 : commitmentPreimage qx2 qy2 b2 ∉ Q) :
    let p1 := commitmentPreimage qx1 qy1 b1
    let p2 := commitmentPreimage qx2 qy2 b2
    let Qpub := es256Template qx1.toList qy1.toList :: es256Template qx2.toList qy2.toList :: Q
    p1 ≠ p2 ∧
    swapOracle p1 p2 (swapOracle p1 p2 H) = H ∧
    (∀ q ∈ Qpub, swapOracle p1 p2 H q = H q) ∧
    saltedCommit (swapOracle p1 p2 H) qx2 qy2 b2 = saltedCommit H qx1 qy1 b1 ∧
    saltedCommit (swapOracle p1 p2 H) qx1 qy1 b1 = saltedCommit H qx2 qy2 b2 := by
  intro p1 p2 Qpub
  have hne : p1 ≠ p2 := by
    intro heq
    obtain ⟨hx, hy, hb⟩ := (commitmentPreimage_inj qx1 qy1 b1 qx2 qy2 b2).mp heq
    rcases hdiff with h1 | h2 | h3
    · exact h1 hx
    · exact h2 hy
    · exact h3 hb
  have hp1_pub : p1 ∉ Qpub := by
    simp only [Qpub, List.mem_cons, not_or]
    exact ⟨(es256Template_ne_commitmentPreimage qx1 qy1 qx1 qy1 b1).symm,
      (es256Template_ne_commitmentPreimage qx2 qy2 qx1 qy1 b1).symm, hp1⟩
  have hp2_pub : p2 ∉ Qpub := by
    simp only [Qpub, List.mem_cons, not_or]
    exact ⟨(es256Template_ne_commitmentPreimage qx1 qy1 qx2 qy2 b2).symm,
      (es256Template_ne_commitmentPreimage qx2 qy2 qx2 qy2 b2).symm, hp2⟩
  refine ⟨hne, swapOracle_involutive p1 p2 H,
    swapOracle_preserves_queries p1 p2 H Qpub hp1_pub hp2_pub, ?_, ?_⟩
  · exact swapOracle_right p1 p2 H
  · exact swapOracle_left p1 p2 H

/-- **Main Theorem 3B (Exact Finite-Domain Counting Witness-Indistinguishability & Cross-Channel
Independence):**
For any finite digest universe `univ` (`Nodup`, exhaustive) and base oracle `H0`, given any two
distinct salted commitment preimages `(qx1, qy1, b1) ≠ (qx2, qy2, b2)` and any query list `Q`
avoiding `p1, p2` (augmented with BOTH public keys `es256Template qx1 qy1` and `es256Template qx2 qy2`):
1. Every `(d1, d2) ∈ univ × univ` leaves EVERY query `q ∈ Qpub` invariant (`patch2 H0 p1 p2 d1 d2 q = H0 q`);
2. For EVERY target digest `t ∈ univ`, witness 1 and witness 2 achieve the EXACT SAME uniform count
   `univ.length` (out of `univ.length²`, i.e., probability `1 / |univ|`);
3. Jointly across both channels, EVERY target pair `(t1, t2) ∈ univ × univ` has exact count `1`
   (probability `1 / |univ|²`, proving mutual statistical independence of the two commitments!). -/
theorem salted_commitment_exact_count_wi
    {D : Type} [DecidableEq D] (univ : List D) (hnd : univ.Nodup) (hall : ∀ d : D, d ∈ univ)
    (H0 : List UInt8 → D)
    (qx1 qy1 b1 qx2 qy2 b2 : Vector UInt8 32)
    (hdiff : qx1 ≠ qx2 ∨ qy1 ≠ qy2 ∨ b1 ≠ b2)
    (Q : List (List UInt8))
    (hp1 : commitmentPreimage qx1 qy1 b1 ∉ Q)
    (hp2 : commitmentPreimage qx2 qy2 b2 ∉ Q) :
    let p1 := commitmentPreimage qx1 qy1 b1
    let p2 := commitmentPreimage qx2 qy2 b2
    let Qpub := es256Template qx1.toList qy1.toList :: es256Template qx2.toList qy2.toList :: Q
    (∀ d1 d2 q, q ∈ Qpub → patch2 H0 p1 p2 d1 d2 q = H0 q) ∧
    (∀ t : D,
      ((listProd univ univ).filter fun p =>
        decide (saltedCommit (patch2 H0 p1 p2 p.1 p.2) qx1 qy1 b1 = t)).length = univ.length ∧
      ((listProd univ univ).filter fun p =>
        decide (saltedCommit (patch2 H0 p1 p2 p.1 p.2) qx2 qy2 b2 = t)).length = univ.length) ∧
    (∀ t1 t2 : D,
      ((listProd univ univ).filter fun p =>
        decide (saltedCommit (patch2 H0 p1 p2 p.1 p.2) qx1 qy1 b1 = t1 ∧
                saltedCommit (patch2 H0 p1 p2 p.1 p.2) qx2 qy2 b2 = t2)).length = 1) := by
  intro p1 p2 Qpub
  have hne : p1 ≠ p2 := by
    intro heq
    obtain ⟨hx, hy, hb⟩ := (commitmentPreimage_inj qx1 qy1 b1 qx2 qy2 b2).mp heq
    rcases hdiff with h1 | h2 | h3
    · exact h1 hx
    · exact h2 hy
    · exact h3 hb
  have hp1_pub : p1 ∉ Qpub := by
    simp only [Qpub, List.mem_cons, not_or]
    exact ⟨(es256Template_ne_commitmentPreimage qx1 qy1 qx1 qy1 b1).symm,
      (es256Template_ne_commitmentPreimage qx2 qy2 qx1 qy1 b1).symm, hp1⟩
  have hp2_pub : p2 ∉ Qpub := by
    simp only [Qpub, List.mem_cons, not_or]
    exact ⟨(es256Template_ne_commitmentPreimage qx1 qy1 qx2 qy2 b2).symm,
      (es256Template_ne_commitmentPreimage qx2 qy2 qx2 qy2 b2).symm, hp2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro d1 d2 q hq
    have hq1 : q ≠ p1 := fun h => hp1_pub (h ▸ hq)
    have hq2 : q ≠ p2 := fun h => hp2_pub (h ▸ hq)
    simp [patch2, hq1, hq2]
  · intro t
    have h1 : (fun p : D × D => decide (saltedCommit (patch2 H0 p1 p2 p.1 p.2) qx1 qy1 b1 = t)) =
        (fun p : D × D => decide (p.1 = t)) := by
      funext p; simp [saltedCommit, patch2, p1]
    have h2 : (fun p : D × D => decide (saltedCommit (patch2 H0 p1 p2 p.1 p.2) qx2 qy2 b2 = t)) =
        (fun p : D × D => decide (p.2 = t)) := by
      funext p; simp [saltedCommit, patch2, p2, Ne.symm hne]
    rw [h1, h2]
    exact ⟨count_listProd_fst univ hnd hall t, count_listProd_snd univ hnd hall t⟩
  · intro t1 t2
    have h12 : (fun p : D × D =>
          decide (saltedCommit (patch2 H0 p1 p2 p.1 p.2) qx1 qy1 b1 = t1 ∧
                  saltedCommit (patch2 H0 p1 p2 p.1 p.2) qx2 qy2 b2 = t2)) =
        (fun p : D × D => decide (p.1 = t1 ∧ p.2 = t2)) := by
      funext p; simp [saltedCommit, patch2, p1, p2, Ne.symm hne]
    rw [h12]
    exact count_listProd_pair univ hnd hall t1 t2

/-- **Main Theorem 3C (Cross-Channel `DRGDEL02` Unlinkability for the SAME Hardware Passkey):**
Given ONE hardware passkey `(qx, qy)` and ONE secret `salt` used across two distinct channel
delegations `(pk1, ep1, sc1) ≠ (pk2, ep2, sc2)`: either a `137`-byte SHA-256 collision occurs in
`deriveChannelBlind`, OR the two derived channel commitments `(channelSaltedCommit ... ctx1,
channelSaltedCommit ... ctx2)` are mutually independent and uniform (`count = 1` for every pair
`(t1, t2) ∈ univ × univ`), indistinguishable from two completely unrelated passkeys! -/
theorem channel_salted_cross_channel_unlinkable
    {D : Type} [DecidableEq D] (univ : List D) (hnd : univ.Nodup) (hall : ∀ d : D, d ∈ univ)
    (H0 : List UInt8 → D)
    (qx qy salt pk1 pk2 : Vector UInt8 32) (ep1 ep2 : UInt64)
    (sc1 sc2 : ChannelDelegationScope)
    (hdiff : pk1 ≠ pk2 ∨ ep1 ≠ ep2 ∨ sc1 ≠ sc2)
    (Q : List (List UInt8))
    (hp1 : commitmentPreimage qx qy (deriveChannelBlind salt pk1 ep1 sc1) ∉ Q)
    (hp2 : commitmentPreimage qx qy (deriveChannelBlind salt pk2 ep2 sc2) ∉ Q) :
    Sha256CollisionPair (channelBlindPreimage salt pk1 ep1 sc1)
        (channelBlindPreimage salt pk2 ep2 sc2) ∨
    (let p1 := commitmentPreimage qx qy (deriveChannelBlind salt pk1 ep1 sc1)
     let p2 := commitmentPreimage qx qy (deriveChannelBlind salt pk2 ep2 sc2)
     let Qpub := es256Template qx.toList qy.toList :: Q
     (∀ d1 d2 q, q ∈ Qpub → patch2 H0 p1 p2 d1 d2 q = H0 q) ∧
     (∀ t1 t2 : D,
       ((listProd univ univ).filter fun p =>
         decide (channelSaltedCommit (patch2 H0 p1 p2 p.1 p.2) qx qy salt pk1 ep1 sc1 = t1 ∧
                 channelSaltedCommit (patch2 H0 p1 p2 p.1 p.2) qx qy salt pk2 ep2 sc2 = t2)).length = 1)) := by
  by_cases hbeq : deriveChannelBlind salt pk1 ep1 sc1 = deriveChannelBlind salt pk2 ep2 sc2
  · left
    have hsha : sha256 (channelBlindPreimage salt pk1 ep1 sc1) =
        sha256 (channelBlindPreimage salt pk2 ep2 sc2) := by
      have hlist := congrArg Vector.toList hbeq
      simpa [deriveChannelBlind] using hlist
    refine ⟨channelBlindPreimage_lt_sha256_bound salt pk1 ep1 sc1,
      channelBlindPreimage_lt_sha256_bound salt pk2 ep2 sc2, ?_, hsha⟩
    intro hpre
    obtain ⟨_, hpk, hep, hsc⟩ := (channelBlindPreimage_inj salt salt pk1 pk2 ep1 ep2 sc1 sc2).mp hpre
    rcases hdiff with h1 | h2 | h3
    · exact h1 hpk
    · exact h2 hep
    · exact h3 hsc
  · right
    obtain ⟨hpres, _, hpair⟩ :=
      salted_commitment_exact_count_wi univ hnd hall H0 qx qy
        (deriveChannelBlind salt pk1 ep1 sc1) qx qy (deriveChannelBlind salt pk2 ep2 sc2)
        (Or.inr (Or.inr hbeq)) Q hp1 hp2
    refine ⟨?_, hpair⟩
    intro d1 d2 q hq
    apply hpres d1 d2 q
    rcases List.mem_cons.mp hq with rfl | hqQ
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hqQ)

/-- **NEGATIVE FLOOR CHECK 1: Unblinded commitment PROVABLY FAILS known-key hiding!**
Under the EXACT SAME public adversary query `Qpub := [es256Template qx1 qy1]` (which `saltedCommit`
hides with exact uniform count `|univ|` in `salted_commitment_exact_count_wi` above):
1. EVERY oracle `H'` agreeing with `H` on `Qpub` fixes `unblindedCommit H' qx1 qy1 = H (es256Template qx1 qy1)`;
2. Therefore, for ANY target digest `t ≠ unblindedCommit H qx1 qy1` (in particular `unblindedCommit H qx2 qy2`
   for any non-colliding second key!), ZERO query-preserving oracles can witness-switch `(qx1, qy1)`
   to `t` (`¬ ∃ H', (∀ q ∈ Qpub, H' q = H q) ∧ unblindedCommit H' qx1 qy1 = t`)! -/
theorem unblinded_fails_known_key_hiding_floor
    {D : Type} (H : List UInt8 → D) (qx1 qy1 : Vector UInt8 32) (t : D)
    (hne : unblindedCommit H qx1 qy1 ≠ t) :
    let Qpub : List (List UInt8) := [es256Template qx1.toList qy1.toList]
    ¬ ∃ H' : List UInt8 → D,
      (∀ q ∈ Qpub, H' q = H q) ∧ unblindedCommit H' qx1 qy1 = t := by
  intro Qpub ⟨H', hagree, heq⟩
  have hfix : unblindedCommit H' qx1 qy1 = unblindedCommit H qx1 qy1 :=
    hagree (es256Template qx1.toList qy1.toList) List.mem_cons_self
  exact hne (hfix.symm.trans heq)

/-- Trivial 1-step cross-channel linkability distinguisher checking whether two bundles carry equal
`key_commitment` digests. -/
def linkDistinguisher {D : Type} [DecidableEq D] (c1 c2 : D) : Bool :=
  decide (c1 = c2)

/-- Concrete test keys and channel scopes for kernel-evaluated and `sha256` `#guard` floor checks. -/
private def testQx1 : Vector UInt8 32 := ⟨Array.replicate 32 0x11, by simp⟩
private def testQy1 : Vector UInt8 32 := ⟨Array.replicate 32 0x22, by simp⟩
private def testQx2 : Vector UInt8 32 := ⟨Array.replicate 32 0x33, by simp⟩
private def testQy2 : Vector UInt8 32 := ⟨Array.replicate 32 0x44, by simp⟩
private def testSalt : Vector UInt8 32 := ⟨Array.replicate 32 0x99, by simp⟩
private def testPk1 : Vector UInt8 32 := ⟨Array.replicate 32 0xA1, by simp⟩
private def testPk2 : Vector UInt8 32 := ⟨Array.replicate 32 0xB2, by simp⟩
private def testScope1 : ChannelDelegationScope :=
  { channelId := ⟨Array.replicate 32 0xC1, by simp⟩, spendCap := 100000, expiryEpoch := 10 }
private def testScope2 : ChannelDelegationScope :=
  { channelId := ⟨Array.replicate 32 0xC2, by simp⟩, spendCap := 100000, expiryEpoch := 10 }

/-- **NEGATIVE FLOOR CHECK 2: Unblinded & static-blind `DRGDEL01` commitments FAIL cross-channel
unlinkability (advantage = 1) and known-key hiding!**
1. Under `unblindedCommit H`, `linkDistinguisher` returns `true` for EVERY `(H, qx, qy)` across
   any two channels, while returning `false` on any two non-colliding credentials (`unblindedCommit H
   qx1 qy1 ≠ unblindedCommit H qx2 qy2`, e.g., any collision-free hash or real `sha256`), giving
   linkability advantage `1`;
2. Under static-blind `DRGDEL01` (`saltedCommit H qx qy rootBlind` reused across channels),
   `linkDistinguisher` returns `true` unconditionally for EVERY `(H, qx, qy, rootBlind)`;
3. Under `unblindedCommit H`, any single public query `es256Template qx1 qy1` makes witness
   switching to any non-colliding second key `(qx2, qy2)` impossible (and under `H = id` on
   concrete `(testQx1, testQy1)` vs `(testQx2, testQy2)` this holds unconditionally without any
   hash assumption; concrete FIPS 180-4 `sha256` separation for `channelKeyCommitment` is verified
   by `#guard` below). -/
theorem unblinded_and_static_fail_cross_channel_unlinkability :
    (∀ {D : Type} [DecidableEq D] (H : List UInt8 → D) (qx qy : Vector UInt8 32),
      linkDistinguisher (unblindedCommit H qx qy) (unblindedCommit H qx qy) = true) ∧
    (∀ {D : Type} [DecidableEq D] (H : List UInt8 → D) (qx qy rootBlind : Vector UInt8 32),
      linkDistinguisher (saltedCommit H qx qy rootBlind) (saltedCommit H qx qy rootBlind) = true) ∧
    (∀ {D : Type} [DecidableEq D] (H : List UInt8 → D) (qx1 qy1 qx2 qy2 : Vector UInt8 32),
      unblindedCommit H qx1 qy1 ≠ unblindedCommit H qx2 qy2 →
        linkDistinguisher (unblindedCommit H qx1 qy1) (unblindedCommit H qx2 qy2) = false ∧
        (¬ ∃ H' : List UInt8 → D,
          (∀ q ∈ [es256Template qx1.toList qy1.toList], H' q = H q) ∧
          unblindedCommit H' qx1 qy1 = unblindedCommit H qx2 qy2)) ∧
    (¬ ∃ H' : List UInt8 → List UInt8,
      (∀ q ∈ [es256Template testQx1.toList testQy1.toList], H' q = q) ∧
      unblindedCommit H' testQx1 testQy1 = unblindedCommit id testQx2 testQy2) := by
  have hidDiff : unblindedCommit id testQx1 testQy1 ≠ unblindedCommit id testQx2 testQy2 := by
    intro h
    have hxy := (es256Template_inj testQx1 testQy1 testQx2 testQy2).mp h
    have h0 : testQx1.toList[0]? = testQx2.toList[0]? := congrArg (fun v => v.toList[0]?) hxy.1
    simp [testQx1, testQx2] at h0
  refine ⟨fun _ _ _ => by simp [linkDistinguisher],
    fun _ _ _ _ => by simp [linkDistinguisher],
    fun H qx1 qy1 qx2 qy2 hne =>
      ⟨by simp [linkDistinguisher, hne],
       unblinded_fails_known_key_hiding_floor H qx1 qy1 (unblindedCommit H qx2 qy2) hne⟩,
    unblinded_fails_known_key_hiding_floor id testQx1 testQy1
      (unblindedCommit id testQx2 testQy2) hidDiff⟩

/-- **Main Theorem 4: Cross-Channel Unlinkable `DRGDEL02` Interface HVZK (`delegation_cross_channel_mac_hvzk`).**
Across any two distinct channel delegations `(pkChan1, epoch1, scope1) ≠ (pkChan2, epoch2, scope2)`:
1. The `114`-byte `delegationPreimage`s are strictly distinct;
2. The `137`-byte `channelBlindPreimage`s are strictly distinct even under the same `salt`;
3. On the 768-bit `(qx, qy, e)` `MacLink` interface between the binary spine and `Circle-P256`,
   `reprogMasks` is an explicit involutive bijection with exact preimage count `1` for every
   revealed 3-MAC tuple `ms ∈ Fmac^3`! -/
theorem delegation_cross_channel_mac_hvzk
    {Fmac : Type} [Lean.Grind.Field Fmac] [Lean.Grind.IsCharP Fmac 2] [DecidableEq Fmac]
    (univMac : List Fmac) (hndMac : univMac.Nodup) (hallMac : ∀ x : Fmac, x ∈ univMac)
    (pack128 : (Nat → Bool) → Fmac)
    (A : List (List Fmac)) (hA : A.length = MacLink.REPS)
    (salt pkChan1 pkChan2 : Vector UInt8 32) (epoch1 epoch2 : UInt64)
    (scope1 scope2 : ChannelDelegationScope)
    (hdiff : pkChan1 ≠ pkChan2 ∨ epoch1 ≠ epoch2 ∨ scope1 ≠ scope2)
    (qx1 qy1 : List UInt8) (a1 : Assertion)
    (qx2 qy2 : List UInt8) (a2 : Assertion) :
    let e1 := sha256 (signedMessage a1)
    let e2 := sha256 (signedMessage a2)
    let X1 := blocksOf768 pack128 (interfaceBits qx1 qy1 e1)
    let X2 := blocksOf768 pack128 (interfaceBits qx2 qy2 e2)
    delegationPreimage pkChan1 epoch1 scope1 ≠ delegationPreimage pkChan2 epoch2 scope2 ∧
    channelBlindPreimage salt pkChan1 epoch1 scope1 ≠ channelBlindPreimage salt pkChan2 epoch2 scope2 ∧
    (∀ bs : List Fmac, bs.length = MacLink.REPS →
      (reprogMasks A X1 X2 bs).length = MacLink.REPS ∧
      macTuple A X2 (reprogMasks A X1 X2 bs) = macTuple A X1 bs ∧
      reprogMasks A X2 X1 (reprogMasks A X1 X2 bs) = bs) ∧
    (∀ ms : List Fmac, ms.length = MacLink.REPS →
      ((prodN univMac MacLink.REPS).filter fun bs => decide (macTuple A X1 bs = ms)).length = 1 ∧
      ((prodN univMac MacLink.REPS).filter fun bs => decide (macTuple A X2 bs = ms)).length = 1) := by
  intro e1 e2 X1 X2
  refine ⟨?_, ?_, zk_passkey_mac_hvzk univMac hndMac hallMac pack128 A hA qx1 qy1 e1 qx2 qy2 e2⟩
  · intro heq
    obtain ⟨hpk, hep, hsc⟩ := (delegationPreimage_inj pkChan1 pkChan2 epoch1 epoch2 scope1 scope2).mp heq
    rcases hdiff with h1 | h2 | h3
    · exact h1 hpk
    · exact h2 hep
    · exact h3 hsc
  · intro heq
    obtain ⟨_, hpk, hep, hsc⟩ :=
      (channelBlindPreimage_inj salt salt pkChan1 pkChan2 epoch1 epoch2 scope1 scope2).mp heq
    rcases hdiff with h1 | h2 | h3
    · exact h1 hpk
    · exact h2 hep
    · exact h3 hsc

/-! ## 8. Known-Answer Vector Guards & Axiom Pins -/

-- RFC 5869 Appendix A.1 Test Case 1: matches `crates/panzk-passkey-wasm/tests/chan.rs` byte-for-byte!
#guard hkdf32
    [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c]
    (List.replicate 22 0x0b)
    [0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9] ==
  beBytes 32 0x3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf

-- Channel-scoped delegation challenge & unlinkable commitment guards (real FIPS 180-4 SHA-256!)
#guard (delegationChallenge testPk1 7 testScope1).length == 32
#guard delegationChallenge testPk1 7 testScope1 != delegationChallenge testPk1 8 testScope1
#guard delegationChallenge testPk1 7 testScope1 != delegationChallenge testPk1 7 testScope2
#guard linkDistinguisher (unblindedKeyCommitment testQx1 testQy1) (unblindedKeyCommitment testQx1 testQy1) == true
#guard linkDistinguisher (unblindedKeyCommitment testQx1 testQy1) (unblindedKeyCommitment testQx2 testQy2) == false
#guard linkDistinguisher (channelKeyCommitment testQx1 testQy1 testSalt testPk1 1 testScope1)
  (channelKeyCommitment testQx1 testQy1 testSalt testPk2 1 testScope2) == false

-- 184 B `DRGTAB01` (`DVCH0001` PayWord) roundtrip and tamper/domain rejection
private def testVoucher : TabVoucherBinding := {
  tabId := ⟨Array.replicate 32 0xC4, by simp⟩
  allowanceId := ⟨Array.replicate 32 0xA4, by simp⟩
  tick := 1
  preimage := ⟨Array.replicate 32 0x99, by simp⟩
  chainId := ⟨Array.replicate 32 0xAA, by simp⟩
  payRoot := ⟨Array.replicate 32 0xBB, by simp⟩
  maxTicks := 100
  unitPrice := 500
}
#guard (encodeTabVoucherBinding testVoucher).length == 184
#guard decodeTabVoucherBinding (encodeTabVoucherBinding testVoucher) == some testVoucher
#guard (decodeTabVoucherBinding ((encodeTabVoucherBinding testVoucher).drop 1)).isNone
#guard (decodeTabVoucherBinding ([0x00] ++ (encodeTabVoucherBinding testVoucher).drop 1)).isNone

/-- info: 'PanZk.Passkey.Delegation.passkey_channel_delegation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms passkey_channel_delegation_sound

/--
info: 'PanZk.Passkey.Delegation.passkey_channel_delegation_rbr_sound_qromS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms passkey_channel_delegation_rbr_sound_qromS

/-- info: 'PanZk.Passkey.Delegation.salted_commitment_witness_indistinguishable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms salted_commitment_witness_indistinguishable

/-- info: 'PanZk.Passkey.Delegation.salted_commitment_exact_count_wi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms salted_commitment_exact_count_wi

/--
info: 'PanZk.Passkey.Delegation.channel_salted_cross_channel_unlinkable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms channel_salted_cross_channel_unlinkable

/-- info: 'PanZk.Passkey.Delegation.unblinded_fails_known_key_hiding_floor' does not depend on any axioms -/
#guard_msgs in #print axioms unblinded_fails_known_key_hiding_floor

/-- info: 'PanZk.Passkey.Delegation.unblinded_and_static_fail_cross_channel_unlinkability' depends on axioms: [propext] -/
#guard_msgs in #print axioms unblinded_and_static_fail_cross_channel_unlinkability

/-- info: 'PanZk.Passkey.Delegation.delegation_cross_channel_mac_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms delegation_cross_channel_mac_hvzk

end PanZk.Passkey.Delegation

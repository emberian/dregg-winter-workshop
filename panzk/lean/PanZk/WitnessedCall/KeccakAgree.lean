import PanZk.WitnessedCall.Primitives

/-! # `PanZk.WitnessedCall.KeccakAgree` — the workshop's Keccak-256 is pqtlsn's

Two definitions of Keccak-256 meet in a witnessed call: the statement's secret commitments are
pqtlsn's (`PqTlsn.Spec.Wire.satsCommitment` / `catsCommitment`, over
`PqTlsn.Spec.Keccak.keccak256Sponge` and its permutation `PqTlsn.Spec.Keccak.keccakF` on
`UInt64` lanes), while the record book's hosted permutation is proved against the workshop's
`PanZk.Keccak.Keccak256Slab.keccakF` (`keccakRoundBV` on `BitVec 64` limbs) and its digest
`keccak256Words`. This module proves they agree: round by round, lane by lane
(`round_agree`), so the permutations agree on every state (`keccakF_agree`), and the digests of
every message of at most 134 bytes (one block) agree (`keccak256Bytes_eq_sponge`), which covers
`pqtlsn/sats ‖ SATS_0` and `pqtlsn/cats ‖ CATS_0` (43 bytes, `satsCommitment_eq`,
`catsCommitment_eq`). -/

namespace PanZk.WitnessedCall

open PanZk.Keccak.Keccak256Slab (keccakFRounds rcF keccakFRounds_succ)
open Dsig.Compiler.SlabKeccak (keccakRoundBV rhoPiLimb thetaLimb colParity rhoOff limbOfBytes
  limbOfBytes_bit blockBit byteAt)
open PanZk.Keccak.Keccak256Slab (k256Pad padAt k256Last k256Blocks spongeState absorbLimbs
  keccak256Words)

set_option autoImplicit false

/-- The workshop's limbs of a pqtlsn state. -/
def lanesOf (s : PqTlsn.Spec.Keccak.State) : Nat → BitVec 64 :=
  fun j => if h : j < 25 then s[j].toBitVec else 0#64

theorem rc_agree : ∀ k < 24, (PqTlsn.Spec.Keccak.roundConstants.getD k 0).toBitVec = rcF k := by
  decide


theorem lanesOf_lt (s : PqTlsn.Spec.Keccak.State) (j : Nat) (h : j < 25) : lanesOf s j = s[j].toBitVec := by
  simp [lanesOf, h]

theorem column_agree (s : PqTlsn.Spec.Keccak.State) (x : Nat) (h : x < 5) :
    (PqTlsn.Spec.Keccak.column s x h).toBitVec = colParity (lanesOf s) x := by
  simp only [PqTlsn.Spec.Keccak.column, colParity, UInt64.toBitVec_xor,
    lanesOf_lt s x (by omega), lanesOf_lt s (x + 5) (by omega), lanesOf_lt s (x + 10) (by omega),
    lanesOf_lt s (x + 15) (by omega), lanesOf_lt s (x + 20) (by omega)]

theorem theta_agree (s : PqTlsn.Spec.Keccak.State) (j : Nat) (h : j < 25) :
    (PqTlsn.Spec.Keccak.theta s)[j].toBitVec = thetaLimb (lanesOf s) j := by
  simp only [PqTlsn.Spec.Keccak.theta, Vector.getElem_ofFn, UInt64.toBitVec_xor,
    PqTlsn.Spec.Keccak.rotl, column_agree, thetaLimb, lanesOf_lt s j h]
  rfl

theorem theta_agree_fin (s : PqTlsn.Spec.Keccak.State) (f : Fin 25) :
    (PqTlsn.Spec.Keccak.theta s)[f].toBitVec = thetaLimb (lanesOf s) f.val :=
  theta_agree s f.val f.isLt

theorem tables_agree : ∀ k : Fin 25,
    (PqTlsn.Spec.Keccak.piSrc[k]).val = Dsig.Emit.MlDsa.piSrc k.val ∧
      PqTlsn.Spec.Keccak.rhoAt[k] = rhoOff (Dsig.Emit.MlDsa.piSrc k.val) := by
  decide

theorem rhoPi_agree (s : PqTlsn.Spec.Keccak.State) (k : Nat) (h : k < 25) :
    (PqTlsn.Spec.Keccak.rhoPi (PqTlsn.Spec.Keccak.theta s))[k].toBitVec = rhoPiLimb (lanesOf s) k := by
  obtain ⟨t1, t2⟩ := tables_agree ⟨k, h⟩
  simp only [PqTlsn.Spec.Keccak.rhoPi, Vector.getElem_ofFn, PqTlsn.Spec.Keccak.rotl,
    UInt64.toBitVec_ofBitVec, rhoPiLimb]
  rw [theta_agree_fin, t1, t2]

theorem rhoPi_agree_fin (s : PqTlsn.Spec.Keccak.State) (f : Fin 25) :
    (PqTlsn.Spec.Keccak.rhoPi (PqTlsn.Spec.Keccak.theta s))[f].toBitVec = rhoPiLimb (lanesOf s) f.val :=
  rhoPi_agree s f.val f.isLt

/-- **One round agrees.** Lane `i` of pqtlsn's round is the workshop's round limb `i` of the same
lanes. -/
theorem round_agree (s : PqTlsn.Spec.Keccak.State) (rc : UInt64) (i : Nat) (hi : i < 25) :
    (PqTlsn.Spec.Keccak.round s rc)[i].toBitVec = keccakRoundBV rc.toBitVec (lanesOf s) i := by
  have h1 : 5 * (i / 5) + (i % 5 + 1) % 5 < 25 := by omega
  have h2 : 5 * (i / 5) + (i % 5 + 2) % 5 < 25 := by omega
  have e1 : (i + 1) % 5 + 5 * (i / 5) = 5 * (i / 5) + (i % 5 + 1) % 5 := by omega
  have e2 : (i + 2) % 5 + 5 * (i / 5) = 5 * (i / 5) + (i % 5 + 2) % 5 := by omega
  simp only [PqTlsn.Spec.Keccak.round, PqTlsn.Spec.Keccak.iota, keccakRoundBV, e1, e2]
  by_cases h0 : i = 0
  · subst h0
    simp only [Vector.getElem_set_self, UInt64.toBitVec_xor, PqTlsn.Spec.Keccak.chi,
      Vector.getElem_ofFn, UInt64.toBitVec_and, UInt64.toBitVec_not, rhoPi_agree s _ (by omega)]
    simp only [rhoPi_agree s 1 (by omega)]
    simp
    exact rhoPi_agree s 0 (by omega)
  · rw [Vector.getElem_set_ne _ _ (by omega)]
    simp only [PqTlsn.Spec.Keccak.chi, Vector.getElem_ofFn, UInt64.toBitVec_xor, UInt64.toBitVec_and,
      UInt64.toBitVec_not, rhoPi_agree s _ h1, rhoPi_agree s _ h2, h0, ite_false,
      BitVec.xor_zero, rhoPi_agree_fin]

theorem rounds_agree (s : PqTlsn.Spec.Keccak.State) : ∀ n, n ≤ 24 → ∀ i (hi : i < 25),
    (((PqTlsn.Spec.Keccak.roundConstants.take n).foldl PqTlsn.Spec.Keccak.round s)[i]'hi).toBitVec =
      keccakFRounds n (lanesOf s) i
  | 0, _, i, hi => by simp [keccakFRounds, lanesOf_lt s i hi]
  | n + 1, hn, i, hi => by
    have hlen : n < PqTlsn.Spec.Keccak.roundConstants.length := by
      simp [PqTlsn.Spec.Keccak.roundConstants]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.foldl_append,
      List.foldl_cons, List.foldl_nil, round_agree _ _ i hi, keccakFRounds_succ]
    have hrc : (PqTlsn.Spec.Keccak.roundConstants[n]'hlen).toBitVec = rcF n := by
      have := rc_agree n (by omega)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some] at this
    rw [hrc]
    exact Dsig.Compiler.SlabKeccak.keccakRoundBV_congr (rcF n)
      (fun j hj => by rw [lanesOf_lt _ j hj]; exact rounds_agree s n (by omega) j hj) i

/-- **The permutations agree**: lane `i` of pqtlsn's `Keccak-f[1600]` is limb `i` of the
workshop's, on every state. -/
theorem keccakF_agree (s : PqTlsn.Spec.Keccak.State) (i : Nat) (hi : i < 25) :
    (PqTlsn.Spec.Keccak.keccakF s)[i].toBitVec = PanZk.Keccak.Keccak256Slab.keccakF (lanesOf s) i := by
  have h := rounds_agree s 24 (Nat.le_refl _) i hi
  rwa [List.take_of_length_le (by simp [PqTlsn.Spec.Keccak.roundConstants])] at h

/-! ## The one-block digest -/


theorem byteAt_eq (l : List UInt8) (n : Nat) : byteAt l n = l.getD n 0 := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons b bs ih => cases n <;> simp [byteAt, ih]

theorem block_byte (msg : List UInt8) (h : msg.length ≤ 134) (p : Nat) (hp : p < 136) :
    (PqTlsn.Spec.Keccak.keccak256Block msg).getD p 0 = k256Pad msg p := by
  have hl : k256Last msg.length = 135 := by unfold k256Last; rw [Nat.div_eq_of_lt (by omega)]
  simp only [k256Pad, padAt, hl, byteAt_eq, PqTlsn.Spec.Keccak.keccak256Block,
    List.getD_eq_getElem?_getD]
  by_cases h1 : p < msg.length
  · simp [List.getElem?_append_left h1, h1, Nat.ne_of_lt h1, show p ≠ 135 by omega]
  · by_cases h2 : p = msg.length
    · subst h2; simp [show msg.length ≠ 135 by omega]
    · by_cases h3 : p = 135
      · subst h3
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_append, List.length_replicate, List.length_singleton,
          show msg.length + 1 + (134 - msg.length) = 135 by omega, Nat.sub_self]
        simp [List.getElem?_eq_none (show msg.length ≤ 135 by omega), h2]
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
        simp only [List.length_append, List.length_singleton]
        rw [List.getElem?_replicate_of_lt (by omega), List.getElem?_eq_none (show msg.length ≤ p by omega)]
        simp [h2, h3]

theorem lane_agree (msg : List UInt8) (h : msg.length ≤ 134) (j : Nat) (hj : j < 17) :
    (PqTlsn.Spec.Keccak.leLane (PqTlsn.Spec.Keccak.keccak256Block msg) j).toBitVec =
      limbOfBytes (k256Pad msg) j := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [limbOfBytes_bit _ _ _ hz]
  unfold blockBit PqTlsn.Spec.Keccak.leLane
  rw [show (64 * j + z) / 8 = 8 * j + z / 8 by omega, show (64 * j + z) % 8 = z % 8 by omega,
    ← block_byte msg h _ (by omega)]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE, hz, decide_true, Bool.true_and,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz, Option.map_some,
    Option.getD_some]
  rfl

theorem u8_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp; simp

theorem u64_toUInt8 (x : UInt64) : UInt8.ofNat x.toBitVec.toNat = x.toUInt8 := by
  apply UInt8.toNat_inj.mp; simp

theorem wordBytes_u8 (w : BitVec 64) : (wordBytes w).map UInt8.ofNat =
    [UInt8.ofNat w.toNat, UInt8.ofNat (w.toNat / 256), UInt8.ofNat (w.toNat / 65536),
      UInt8.ofNat (w.toNat / 16777216), UInt8.ofNat (w.toNat / 4294967296),
      UInt8.ofNat (w.toNat / 1099511627776), UInt8.ofNat (w.toNat / 281474976710656),
      UInt8.ofNat (w.toNat / 72057594037927936)] := by
  simp [wordBytes, leBytes, Nat.div_div_eq_div_mul, u8_mod]

/-- The first 32 bytes of a state, as the workshop's words and as pqtlsn's squeeze. -/
theorem squeeze_eq (o : PqTlsn.Spec.Keccak.State) :
    toU8 (((List.range 4).map fun i => o[i]!.toBitVec).flatMap wordBytes) =
      (List.range 32).map (fun j => UInt8.ofNat (o[j / 8]!.toNat / 2 ^ (8 * (j % 8)))) := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.singleton_append, List.cons_append,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, toU8,
    List.map_append]
  rw [wordBytes_u8, wordBytes_u8, wordBytes_u8, wordBytes_u8]
  simp [u64_toUInt8, Nat.div_div_eq_div_mul]

/-- The state pqtlsn's one-block Keccak-256 permutes: the padded block in the rate. -/
def blockState (msg : List UInt8) : PqTlsn.Spec.Keccak.State :=
  Vector.ofFn fun i => if i.val < 17 then PqTlsn.Spec.Keccak.leLane (PqTlsn.Spec.Keccak.keccak256Block msg) i.val else 0

theorem keccak256Words_eq (msg : List UInt8) (h : msg.length ≤ 134) :
    keccak256Words msg = (List.range 4).map fun i => (PqTlsn.Spec.Keccak.keccakF (blockState msg))[i]!.toBitVec := by
  have hb : k256Blocks msg.length = 1 := by unfold k256Blocks; rw [Nat.div_eq_of_lt (by omega)]
  have hlanes : ∀ j, j < 25 →
      absorbLimbs (spongeState (k256Pad msg) 0) (k256Pad msg) 0 j = lanesOf (blockState msg) j := by
    intro j hj
    rw [lanesOf_lt _ j hj]
    by_cases h17 : j < 17
    · simp [absorbLimbs, spongeState, blockState, h17, lane_agree msg h j h17]
    · simp [absorbLimbs, spongeState, blockState, h17]
  have hk : ∀ i, i < 25 → PanZk.Keccak.Keccak256Slab.keccakF
      (absorbLimbs (spongeState (k256Pad msg) 0) (k256Pad msg) 0) i =
        (PqTlsn.Spec.Keccak.keccakF (blockState msg))[i]!.toBitVec := by
    intro i hi
    rw [getElem!_pos _ i hi, keccakF_agree _ i hi]
    exact PanZk.Keccak.Keccak256Slab.keccakFRounds_congr hlanes 24 i hi
  simp only [keccak256Words, hb, spongeState]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.singleton_append]
  have h0 : spongeState (k256Pad msg) 0 = fun _ => 0#64 := rfl
  rw [h0] at hk
  rw [hk 0 (by omega), hk 1 (by omega), hk 2 (by omega), hk 3 (by omega)]

/-- **The digests agree.** For a message of at most 134 bytes, the workshop's Keccak-256
(`keccak256Bytes`, the hosted circuit's specification) is pqtlsn's `keccak256Sponge`. -/
theorem keccak256Bytes_eq_sponge (m : Bytes) (h : m.length ≤ 134) :
    toU8 (keccak256Bytes m) = PqTlsn.Spec.Keccak.keccak256Sponge (toU8 m) := by
  have hl : (toU8 m).length ≤ 134 := by simp [toU8]; omega
  rw [PqTlsn.Spec.Keccak.keccak256Sponge_eq _ hl]
  unfold keccak256Bytes PqTlsn.Spec.Keccak.keccak256
  rw [keccak256Words_eq _ hl]
  show _ = (List.range 32).map fun j =>
    UInt8.ofNat ((PqTlsn.Spec.Keccak.keccakF (blockState (toU8 m)))[j / 8]!.toNat / 2 ^ (8 * (j % 8)))
  exact squeeze_eq _

theorem toU8_prefix (name : String) (s : Bytes) (h : toU8 (ascii name) = PqTlsn.Spec.Wire.ascii name) :
    toU8 (ascii name ++ s) = PqTlsn.Spec.Wire.ascii name ++ toU8 s := by
  rw [← h]; simp [toU8]

/-- **`sats_commit` is the workshop's Keccak-256** of `pqtlsn/sats ‖ SATS_0`. -/
theorem satsCommitment_eq (s : Bytes) (hs : s.length = 32) :
    PqTlsn.Spec.Wire.satsCommitment (toU8 s) = toU8 (keccak256Bytes (ascii "pqtlsn/sats" ++ s)) := by
  rw [keccak256Bytes_eq_sponge _ (by simp only [List.length_append, hs]; decide +kernel),
    toU8_prefix "pqtlsn/sats" s (by decide +kernel)]
  rfl

/-- **`cats_commit` is the workshop's Keccak-256** of `pqtlsn/cats ‖ CATS_0`. -/
theorem catsCommitment_eq (s : Bytes) (hs : s.length = 32) :
    PqTlsn.Spec.Wire.catsCommitment (toU8 s) = toU8 (keccak256Bytes (ascii "pqtlsn/cats" ++ s)) := by
  rw [keccak256Bytes_eq_sponge _ (by simp only [List.length_append, hs]; decide +kernel),
    toU8_prefix "pqtlsn/cats" s (by decide +kernel)]
  rfl

end PanZk.WitnessedCall

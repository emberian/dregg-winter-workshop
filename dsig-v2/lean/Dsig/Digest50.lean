/-!
# `Dsig.Digest50` — Canonical 400-Bit (`50`-Byte) `TurboSHAKE256` Digest & `BushelId`/`AssetId`

Single canonical Lean definition of the 400-bit (`50`-byte) `TurboSHAKE256` digest
(`Digest50 := BitVec 400`) and 64-bit bushel / asset identifier (`BushelId := BitVec 64`,
`AssetId := BushelId`) shared across `Dsig` (`FutamuraWordMembrane`, `FutamuraSlabEmit`,
`SlabKeccak`), `PanZk.Bushel` (`Spec`, `Modality`, `SpineBridge`), and `PanZk.Layerless`
(`SpineTransition`, `DpwtForkChoice`).

Using one `abbrev Digest50 := BitVec 400`:
* `Dsig.Digest50`, `Dsig.Compiler.FutamuraWordMembrane.Digest50`, `PanZk.Bushel.Digest50`,
  and `PanZk.Layerless.Spine.Digest50` are reducible aliases of this one type, so a
  `Bushel.Receipt` goes into a `Spine.TurnEnvelope` with no conversion (`PanZk.Bushel.SpineBridge`).
* `Digest50.Collision H` is the single explicit collision witness for any `H : α → Digest50`.
* `BitVec.toNat : Digest50 → Nat` is the unsigned 400-bit little-endian integer in
  `[0, 2^400 - 1]`, matching `PanZk.Zkvm.SortedGapNft.MAX_400 = 2^400 - 1` and
  `panzk-zkvm::sorted_gap_nft::cmp_digest50`.
* `Digest50.toLeBytes` / `Digest50.ofLeBytes` give the 50-byte little-endian byte encoding with
  exact round-trip (`ofLeBytes_toLeBytes`) and injectivity (`toLeBytes_inj`).
* `Digest50.ofWords` / `Digest50.toWords` pack and unpack the 7 little-endian 64-bit words
  (6 full limbs + 16-bit masked tail) emitted by `Dsig.Compiler.SlabKeccak` and
  `Dsig.Compiler.FutamuraSlabEmit`.
-/

namespace Dsig

set_option autoImplicit false

/-- Canonical 400-bit (`50`-byte) `TurboSHAKE256` digest, stored as an unsigned little-endian
400-bit bitvector. -/
abbrev Digest50 := BitVec 400

/-- Canonical 64-bit bushel identifier, assigned at registration and independent of code digests. -/
abbrev BushelId := BitVec 64

/-- Canonical 64-bit asset identifier: the `BushelId` of the bushel that issues the asset. -/
abbrev AssetId := BushelId

namespace Digest50

/-- Zero 50-byte digest (`0#400`). -/
def zero : Digest50 := 0#400

/-- Maximum 400-bit sentinel digest (`2^400 - 1`, all `0xFF` bytes). -/
def max : Digest50 := BitVec.allOnes 400

theorem max_toNat : (max : Digest50).toNat = 2 ^ 400 - 1 := by
  rw [max, BitVec.toNat_allOnes]

theorem toNat_lt (d : Digest50) : d.toNat < 2 ^ 400 :=
  d.isLt

/-- Little-endian byte `k` (`0 ≤ k < 50`) of a 400-bit `Digest50`. -/
def byte (d : Digest50) (k : Nat) : UInt8 :=
  UInt8.ofNat ((d.toNat / 2 ^ (8 * k)) % 256)

theorem byte_toNat (d : Digest50) (k : Nat) :
    (d.byte k).toNat = (d.toNat / 2 ^ (8 * k)) % 256 := by
  change (BitVec.ofNat 8 ((d.toNat / 2 ^ (8 * k)) % 256)).toNat = (d.toNat / 2 ^ (8 * k)) % 256
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

/-- Canonical 50-byte little-endian serialization of a `Digest50`. -/
def toLeBytes (d : Digest50) : List UInt8 :=
  (List.range 50).map (byte d)

@[simp] theorem toLeBytes_length (d : Digest50) : d.toLeBytes.length = 50 := by
  simp [toLeBytes]

/-- Pack little-endian bytes into a 400-bit `Digest50` (truncating beyond 50 bytes). -/
def ofLeBytes (bs : List UInt8) : Digest50 :=
  BitVec.ofNat 400 (bs.foldr (fun b acc => b.toNat + 256 * acc) 0)

/-- Constant-byte digest whose 50 little-endian bytes all equal `b`. -/
def replicate (b : UInt8) : Digest50 :=
  ofLeBytes (List.replicate 50 b)

private theorem eq_mod_pow256_of_bytes_eq :
    ∀ (n x y : Nat),
      (∀ k < n, (x / 2 ^ (8 * k)) % 256 = (y / 2 ^ (8 * k)) % 256) →
      x % 2 ^ (8 * n) = y % 2 ^ (8 * n)
  | 0, _, _, _ => by simp [Nat.mod_one]
  | n + 1, x, y, h => by
    have hlo := eq_mod_pow256_of_bytes_eq n x y (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have hhi := h n (Nat.lt_succ_self n)
    have hpow : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hpow, Nat.mod_mul (x := x),
      Nat.mod_mul (x := y), hlo, hhi]

/-- **Injectivity of the 50-byte little-endian encoding.** -/
theorem toLeBytes_inj {a b : Digest50} (h : a.toLeBytes = b.toLeBytes) : a = b := by
  have hb : ∀ k < 50, (a.toNat / 2 ^ (8 * k)) % 256 = (b.toNat / 2 ^ (8 * k)) % 256 := by
    intro k hk
    have hElem := congrArg (fun l => l[k]?) h
    simp only [toLeBytes, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      Option.some.injEq] at hElem
    have := congrArg UInt8.toNat hElem
    rwa [byte_toNat, byte_toNat] at this
  have hmod := eq_mod_pow256_of_bytes_eq 50 a.toNat b.toNat hb
  rw [show 8 * 50 = 400 by decide, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
  exact BitVec.eq_of_toNat_eq hmod

private theorem foldr_leBytes_shift (xs : List UInt8) (init : Nat) :
    xs.foldr (fun b acc => b.toNat + 256 * acc) init =
      xs.foldr (fun b acc => b.toNat + 256 * acc) 0 + 2 ^ (8 * xs.length) * init := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.length_cons, ih]
    have hpow : 2 ^ (8 * (xs.length + 1)) = 256 * 2 ^ (8 * xs.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [hpow, Nat.mul_add, ← Nat.mul_assoc]
    omega

private theorem foldr_range_bytes (d : Digest50) :
    ∀ n, ((List.range n).map (byte d)).foldr (fun b acc => b.toNat + 256 * acc) 0 =
      d.toNat % 2 ^ (8 * n)
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldr_append,
      List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero, foldr_leBytes_shift,
      foldr_range_bytes d n, List.length_map, List.length_range, byte_toNat]
    have hpow : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hpow, Nat.mod_mul (x := d.toNat)]

/-- Exact round-trip of 50-byte little-endian serialization. -/
theorem ofLeBytes_toLeBytes (d : Digest50) : ofLeBytes d.toLeBytes = d := by
  unfold ofLeBytes toLeBytes
  rw [foldr_range_bytes d 50, show 8 * 50 = 400 by decide, Nat.mod_eq_of_lt d.isLt]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Pack 7 little-endian 64-bit words (6 full limbs + low 16 bits of word 6) into a `Digest50`. -/
def ofWords (w0 w1 w2 w3 w4 w5 w6 : BitVec 64) : Digest50 :=
  BitVec.ofNat 400
    (w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat +
     2 ^ 256 * w4.toNat + 2 ^ 320 * w5.toNat + 2 ^ 384 * (w6 &&& 0xFFFF#64).toNat)

/-- Split a 400-bit `Digest50` into 7 little-endian 64-bit words (6 full limbs + 16-bit tail). -/
def toWords (d : Digest50) : List (BitVec 64) :=
  [ BitVec.ofNat 64 (d.toNat % 2 ^ 64),
    BitVec.ofNat 64 ((d.toNat / 2 ^ 64) % 2 ^ 64),
    BitVec.ofNat 64 ((d.toNat / 2 ^ 128) % 2 ^ 64),
    BitVec.ofNat 64 ((d.toNat / 2 ^ 192) % 2 ^ 64),
    BitVec.ofNat 64 ((d.toNat / 2 ^ 256) % 2 ^ 64),
    BitVec.ofNat 64 ((d.toNat / 2 ^ 320) % 2 ^ 64),
    BitVec.ofNat 64 (d.toNat / 2 ^ 384) ]

@[simp] theorem toWords_length (d : Digest50) : d.toWords.length = 7 := rfl

/-- The 16-bit tail mask of word 6 bounds it below `2^16`. -/
theorem and_0xFFFF_toNat_lt (x : BitVec 64) : (x &&& 0xFFFF#64).toNat < 2 ^ 16 := by
  have hEq : (x &&& 0xFFFF#64).toNat = x.toNat % 2 ^ 16 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [BitVec.testBit_toNat, BitVec.getLsbD_and, Nat.testBit_mod_two_pow]
    by_cases h16 : i < 16
    · have hM : (0xFFFF#64 : BitVec 64).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat]
        simp only [show i < 64 by omega, decide_true, Bool.true_and]
        have : (0xFFFF : Nat) = 2 ^ 16 - 1 := by decide
        rw [this, Nat.testBit_two_pow_sub_one]; simp [h16]
      simp [h16, hM, BitVec.testBit_toNat]
    · have hM : (0xFFFF#64 : BitVec 64).getLsbD i = false := by
        by_cases h64 : i < 64
        · rw [BitVec.getLsbD_ofNat]
          simp only [h64, decide_true, Bool.true_and]
          have : (0xFFFF : Nat) = 2 ^ 16 - 1 := by decide
          rw [this, Nat.testBit_two_pow_sub_one]; simp [h16]
        · exact BitVec.getLsbD_of_ge _ _ (by omega)
      simp [h16, hM]
  rw [hEq]
  exact Nat.mod_lt _ (by decide)

/-- Unpacking `ofWords` recovers the exact 6 full limbs and 16-bit masked tail word. -/
theorem toWords_ofWords (w0 w1 w2 w3 w4 w5 w6 : BitVec 64) :
    (ofWords w0 w1 w2 w3 w4 w5 w6).toWords = [w0, w1, w2, w3, w4, w5, w6 &&& 0xFFFF#64] := by
  have h0 := w0.isLt; have h1 := w1.isLt; have h2 := w2.isLt
  have h3 := w3.isLt; have h4 := w4.isLt; have h5 := w5.isLt
  have h6 := and_0xFFFF_toNat_lt w6
  have hlt :
      w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat +
      2 ^ 256 * w4.toNat + 2 ^ 320 * w5.toNat + 2 ^ 384 * (w6 &&& 0xFFFF#64).toNat < 2 ^ 400 := by
    omega
  have hnat : (ofWords w0 w1 w2 w3 w4 w5 w6).toNat =
      w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat +
      2 ^ 256 * w4.toNat + 2 ^ 320 * w5.toNat + 2 ^ 384 * (w6 &&& 0xFFFF#64).toNat := by
    simp only [ofWords, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  unfold toWords
  rw [hnat]
  have e0 : (w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat +
      2 ^ 256 * w4.toNat + 2 ^ 320 * w5.toNat + 2 ^ 384 * (w6 &&& 0xFFFF#64).toNat) % 2 ^ 64 = w0.toNat := by omega
  have e1 : (w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat +
      2 ^ 256 * w4.toNat + 2 ^ 320 * w5.toNat + 2 ^ 384 * (w6 &&& 0xFFFF#64).toNat) / 2 ^ 64 % 2 ^ 64 = w1.toNat := by omega
  have e2 : (w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat +
      2 ^ 256 * w4.toNat + 2 ^ 320 * w5.toNat + 2 ^ 384 * (w6 &&& 0xFFFF#64).toNat) / 2 ^ 128 % 2 ^ 64 = w2.toNat := by omega
  have e3 : (w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat +
      2 ^ 256 * w4.toNat + 2 ^ 320 * w5.toNat + 2 ^ 384 * (w6 &&& 0xFFFF#64).toNat) / 2 ^ 192 % 2 ^ 64 = w3.toNat := by omega
  have e4 : (w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat +
      2 ^ 256 * w4.toNat + 2 ^ 320 * w5.toNat + 2 ^ 384 * (w6 &&& 0xFFFF#64).toNat) / 2 ^ 256 % 2 ^ 64 = w4.toNat := by omega
  have e5 : (w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat +
      2 ^ 256 * w4.toNat + 2 ^ 320 * w5.toNat + 2 ^ 384 * (w6 &&& 0xFFFF#64).toNat) / 2 ^ 320 % 2 ^ 64 = w5.toNat := by omega
  have e6 : (w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat +
      2 ^ 256 * w4.toNat + 2 ^ 320 * w5.toNat + 2 ^ 384 * (w6 &&& 0xFFFF#64).toNat) / 2 ^ 384 = (w6 &&& 0xFFFF#64).toNat := by omega
  rw [e0, e1, e2, e3, e4, e5, e6]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Two distinct inputs with the same digest under `H`: the one collision witness every
hash-binding theorem over `Digest50` returns as its alternative. -/
structure Collision {α : Type} (H : α → Digest50) where
  x : α
  y : α
  ne : x ≠ y
  eq : H x = H y

end Digest50

end Dsig

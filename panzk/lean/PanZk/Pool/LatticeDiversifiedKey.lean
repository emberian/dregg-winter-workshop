-- SPDX-License-Identifier: AGPL-3.0-or-later
import PqTlsn.Spec.MlKem

/-!
# Diversified Module-LWE payment addresses

One Module-LWE secret `ŝ` serves any number of payment addresses. The address of a
16-byte index `d` is an ML-KEM-shaped encapsulation key `t̂_d ‖ ρ_d` of FIPS 203 (the executable
specification `PqTlsn.Spec.MlKem`) with

* `ρ_d = owner_root_d`, the note owner root of `DRGPOOL5` for the wallet's spend key and a
  guardian root `g_d` diversified by the index (`own pkPrf g_d`, instantiated by
  `PanZk.Pool.Pool5Spend.ownerRoot5`), so that `Â_d = ExpandA(ρ_d)` and the note's owner root are
  one 32-byte value;
* `t̂_d = Â_d ∘ ŝ + ê_d`, the line of Algorithm 13 with `ρ` replaced by `ρ_d` and a fresh error
  `e_d` drawn from a key and the index.

The address is `d ‖ t̂_d ‖ ρ_d`, `16 + 1536 + 32 = 1584` bytes at ML-KEM-1024. A sender
encapsulates as Algorithm 17 does against `t̂_d ‖ ρ_d`, binding the whole address in
`G(m ‖ H(address))`, and appends the index masked by a hash of the message: `1568 + 16 = 1584`
bytes (`ciphertext_length`). The wallet decrypts with `ŝ` alone, unmasks the index, rejects an
index that fails its 8-byte tag (`validIndex`), rebuilds that one address and re-encrypts
(Fujisaki–Okamoto).

* `decaps_sound`: an accepted ciphertext is exactly the honest encapsulation of the decrypted
  message to the address of the recovered index, and that index is one the wallet issued.
* `decaps_rejects_foreign`: a ciphertext that is no honest encapsulation to any valid index of the
  wallet is rejected.
* `decaps_complete`: whenever K-PKE decryption under `ŝ` returns the message, the honest
  encapsulation to a valid index is accepted with that index and the sender's key.
* `accepted_payment_owner_branch`: the owner root of an accepted payment's address is
  `own (pk sk) g_d` for the recovered `d`, the equation of `DRGPOOL5`'s owner branch.
* `diversified_decrypt_noise` (any commutative ring): for `t_d = A_d s + e_d`,
  `v - uᵀs = μ + (e_dᵀy - (e₁ + c_u)ᵀs + e₂ + c_v)`, a noise that does not depend on `A_d`.
* `decode_margin`, `decrypt_complete_of_noise`: a coefficient whose noise has centred size at
  most `831` decodes, through the specification's `Compress_1`, to the message bit.

`decaps_complete` takes the K-PKE round trip of the honest ciphertext as its hypothesis; §5 and §6
prove it over any commutative ring read through additive coefficients. Joining the two needs the
step from FIPS 203's NTT-domain arithmetic to multiplication in `R_q`
(`PqTlsnGames.MlKemAlgebra.toRq_mul` and `MlKemNoiseSpec.honest_w` in pqtlsn's Mathlib development),
which this core-only module does not import. That addresses of one secret are unlinkable under
Module-LWE, and that the scheme is IND-CCA, are arguments on paper, not theorems here.
-/

namespace PanZk.Pool.LatticeDiversifiedKey

open PqTlsn.Spec.MlKem

set_option autoImplicit false

/-! ## 1. Bytes -/

/-- `l` cut or zero-padded to `n` bytes. -/
def fit (n : Nat) (l : Bytes) : Bytes := (l ++ List.replicate n 0).take n

theorem fit_length (n : Nat) (l : Bytes) : (fit n l).length = n := by
  simp only [fit, List.length_take, List.length_append, List.length_replicate]
  omega

def xorBytes (a b : Bytes) : Bytes := List.zipWith (· ^^^ ·) a b

theorem xorBytes_length (a b : Bytes) : (xorBytes a b).length = min a.length b.length :=
  List.length_zipWith

theorem xorBytes_cancel : ∀ (a b : Bytes), a.length ≤ b.length → xorBytes (xorBytes a b) b = a
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [xorBytes, List.zipWith_cons_cons, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero,
      List.cons.injEq, true_and]
    exact xorBytes_cancel a b (by simpa using h)

/-- A domain-separation label. -/
def lbl (s : String) : Bytes := s.toUTF8.toList

/-- 64-bit words, little-endian, eight bytes each. -/
def wordsToBytes (ws : List (BitVec 64)) : Bytes :=
  ws.flatMap fun w => (List.range 8).map fun i => UInt8.ofNat (w.toNat / 2 ^ (8 * i) % 256)

theorem wordsToBytes_length (ws : List (BitVec 64)) : (wordsToBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordsToBytes, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.length_cons] at ih ⊢
    rw [ih]; omega

def bytesToWords (b : Bytes) : List (BitVec 64) :=
  (List.range (b.length / 8)).map fun i =>
    BitVec.ofNat 64 ((List.range 8).foldl (fun acc j => acc + (b.getD (8 * i + j) 0).toNat * 256 ^ j) 0)

/-! ## 2. Keys, addresses and ciphertexts -/

/-- The hash functions: FIPS 203's `G, H, J, PRF, XOF`, and one domain-separated XOF of this
construction (`shake256` in `divSha3`). -/
structure DivHashes where
  fips : Hashes
  xof : Bytes → Nat → Bytes

def divSha3 : DivHashes := ⟨sha3, PqTlsn.Spec.Sha3.shake256⟩

/-- A wallet: the Module-LWE secret `ŝ` (NTT domain), the keys of the per-address error, of the
index tag and of the guardian roots, and the `DRGPOOL5` spend public key `pkPrf5 sk`. -/
structure Wallet where
  sHat : List Poly
  noiseKey : Bytes
  tagKey : Bytes
  guardKey : Bytes
  pkPrf : List (BitVec 64)

/-- The K-PKE decryption key: `ByteEncode_12(ŝ)`. -/
def Wallet.dk (w : Wallet) : Bytes := encodePolys 12 w.sHat

/-- The 8-byte tag of an index's 8-byte nonce. -/
def indexTag (hs : DivHashes) (w : Wallet) (nonce : Bytes) : Bytes :=
  fit 8 (hs.xof (lbl "DRG-DKEM/v1/index" ++ w.tagKey ++ fit 8 nonce) 8)

/-- An index the wallet issued: an 8-byte nonce and its tag. A random 16-byte string passes with
probability `2^-64`, so the scan of a foreign ciphertext stops before the re-encryption. -/
def validIndex (hs : DivHashes) (w : Wallet) (d : Bytes) : Bool :=
  d.length == 16 && d.drop 8 == indexTag hs w (d.take 8)

def mkIndex (hs : DivHashes) (w : Wallet) (nonce : Bytes) : Bytes :=
  fit 8 nonce ++ indexTag hs w nonce

theorem fit_of_length (n : Nat) (l : Bytes) (h : l.length = n) : fit n l = l :=
  List.take_left' h

theorem validIndex_mkIndex (hs : DivHashes) (w : Wallet) (nonce : Bytes) :
    validIndex hs w (mkIndex hs w nonce) = true := by
  have h8 : (fit 8 nonce).length = 8 := fit_length 8 nonce
  have ht : (indexTag hs w nonce).length = 8 := fit_length 8 _
  have hidx : indexTag hs w (fit 8 nonce) = indexTag hs w nonce := by
    unfold indexTag; rw [fit_of_length 8 _ h8]
  unfold validIndex mkIndex
  rw [List.drop_left' h8, List.take_left' h8, hidx]
  simp [h8, ht]

theorem validIndex_length {hs : DivHashes} {w : Wallet} {d : Bytes} (h : validIndex hs w d = true) :
    d.length = 16 := by
  simp only [validIndex, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- The guardian root of index `d`: the wallet's diversified `guardian_policy_root`. -/
def guardOf (hs : DivHashes) (w : Wallet) (d : Bytes) : List (BitVec 64) :=
  bytesToWords (fit 32 (hs.xof (lbl "DRG-DKEM/v1/guard" ++ w.guardKey ++ d) 32))

/-- The seed of the per-address error `e_d`. -/
def noiseSeed (hs : DivHashes) (w : Wallet) (d : Bytes) : Bytes :=
  fit 32 (hs.xof (lbl "DRG-DKEM/v1/noise" ++ w.noiseKey ++ d) 32)

/-- A payment address: the index, the encapsulation key `t̂_d ‖ ρ_d`, and the owner root whose
bytes are `ρ_d`. -/
structure Address where
  index : Bytes
  ek : Bytes
  ownerRoot : List (BitVec 64)

def Address.bytes (a : Address) : Bytes := a.index ++ a.ek

/-- `t̂_d = Â(ρ_d) ∘ ŝ + NTT(e_d)`: Algorithm 13, line by line, at the address's `ρ_d` and `e_d`. -/
def tHatOf (p : Params) (hs : DivHashes) (w : Wallet) (rho : Bytes) (d : Bytes) : List Poly :=
  let A := matrixA p hs.fips rho
  let e := sampleVec hs.fips p.k p.eta1 (noiseSeed hs w d) 0
  List.zipWith polyAdd (A.map fun row => dotNtt row w.sHat) (e.map ntt)

/-- The address of index `d`, with owner roots computed by `own` (`ownerRoot5`). -/
def address (p : Params) (hs : DivHashes) (own : List (BitVec 64) → List (BitVec 64) → List (BitVec 64))
    (w : Wallet) (d : Bytes) : Address :=
  let root := own w.pkPrf (guardOf hs w d)
  let rho := wordsToBytes root
  ⟨d, encodePolys 12 (tHatOf p hs w rho d) ++ rho, root⟩

/-- A ciphertext: the K-PKE ciphertext and the masked index. -/
structure Ct where
  c : Bytes
  tag : Bytes
  deriving DecidableEq

def Ct.bytes (x : Ct) : Bytes := x.c ++ x.tag

/-- The 16-byte mask of the index under message `m`. -/
def maskOf (hs : DivHashes) (m : Bytes) : Bytes := fit 16 (hs.xof (lbl "DRG-DKEM/v1/mask" ++ m) 16)

/-- Encapsulation to an address (Algorithm 17 on `t̂_d ‖ ρ_d`, binding the whole address). -/
def encaps (p : Params) (hs : DivHashes) (a : Address) (m : Bytes) : Bytes × Ct :=
  let (K, r) := hs.fips.G (m ++ hs.fips.H a.bytes)
  (K, ⟨kpkeEncrypt p hs.fips a.ek m r, xorBytes a.index (maskOf hs m)⟩)

/-- The wallet's trial decapsulation: `some (d, K)` for its own payments, `none` otherwise. -/
def decaps (p : Params) (hs : DivHashes) (own : List (BitVec 64) → List (BitVec 64) → List (BitVec 64))
    (w : Wallet) (x : Ct) : Option (Bytes × Bytes) :=
  let m := kpkeDecrypt p w.dk x.c
  let d := xorBytes x.tag (maskOf hs m)
  if validIndex hs w d then
    let r := encaps p hs (address p hs own w d) m
    if r.2 = x then some (d, r.1) else none
  else none

/-! ## 3. Fujisaki–Okamoto consistency and completeness -/

variable (p : Params) (hs : DivHashes) (own : List (BitVec 64) → List (BitVec 64) → List (BitVec 64))

/-- **Re-encryption consistency.** An accepted ciphertext is the honest encapsulation of some
message to the address of the recovered index, the index is valid, and the key is the
encapsulation's key. -/
theorem decaps_sound {w : Wallet} {x : Ct} {d K : Bytes}
    (h : decaps p hs own w x = some (d, K)) :
    validIndex hs w d = true ∧ ∃ m, encaps p hs (address p hs own w d) m = (K, x) := by
  unfold decaps at h
  simp only at h
  split at h
  · next hv =>
    split at h
    · next he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hv, _, Prod.ext rfl he⟩
    · cases h
  · cases h

/-- **Rejection of foreign inputs.** A ciphertext that is no honest encapsulation to any valid
index of the wallet is rejected. -/
theorem decaps_rejects_foreign {w : Wallet} {x : Ct}
    (h : ∀ d m, validIndex hs w d = true → (encaps p hs (address p hs own w d) m).2 ≠ x) :
    decaps p hs own w x = none := by
  cases hd : decaps p hs own w x with
  | none => rfl
  | some r =>
    obtain ⟨d, K⟩ := r
    obtain ⟨hv, m, he⟩ := decaps_sound p hs own hd
    exact absurd (congrArg Prod.snd he) (h d m hv)

/-- **Completeness.** If K-PKE decryption under `ŝ` returns `m` on the honest ciphertext (the
bounded-noise event of §4), the honest encapsulation to a valid index is accepted with that index
and the sender's key. -/
theorem decaps_complete {w : Wallet} {d m : Bytes} (hv : validIndex hs w d = true)
    (hdec : kpkeDecrypt p w.dk (encaps p hs (address p hs own w d) m).2.c = m) :
    decaps p hs own w (encaps p hs (address p hs own w d) m).2 =
      some (d, (encaps p hs (address p hs own w d) m).1) := by
  have hd16 := validIndex_length hv
  have hmask : (maskOf hs m).length = 16 := fit_length 16 _
  have htag : (encaps p hs (address p hs own w d) m).2.tag = xorBytes d (maskOf hs m) := rfl
  have hunmask : xorBytes (encaps p hs (address p hs own w d) m).2.tag (maskOf hs m) = d := by
    rw [htag]; exact xorBytes_cancel d _ (by omega)
  unfold decaps
  simp only [hdec, hunmask, hv, ↓reduceIte]

/-- **The owner branch of an accepted payment.** For a wallet whose spend public key is `pk sk`,
the recovered index gives the guardian root `g_d` with `own (pk sk) g_d` equal to the owner root of
the address the payment was encrypted to, and that root's bytes end the address's encapsulation key
(its matrix seed). With `pk := pkPrf5` and `own := ownerRoot5` the equation is the owner branch
`ownerRoot5 (pkPrf5 sk) g = note.ownerRoot` that `DRGPOOL5`'s spend circuit checks, for a note whose
owner root is the address's. -/
theorem accepted_payment_owner_branch (pk : List (BitVec 64) → List (BitVec 64))
    {w : Wallet} {sk : List (BitVec 64)} (hpk : w.pkPrf = pk sk) {x : Ct} {d K : Bytes}
    (h : decaps p hs own w x = some (d, K)) :
    ∃ m, encaps p hs (address p hs own w d) m = (K, x) ∧
      own (pk sk) (guardOf hs w d) = (address p hs own w d).ownerRoot ∧
      ∃ T, (address p hs own w d).ek = T ++ wordsToBytes (own (pk sk) (guardOf hs w d)) := by
  obtain ⟨_, m, he⟩ := decaps_sound p hs own h
  rw [← hpk]
  exact ⟨m, he, rfl, _, rfl⟩

/-! ## 4. Lengths at ML-KEM-1024 -/

theorem sum_replicate' (n c : Nat) : (List.replicate n c).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]; omega

theorem bitsToBytes_length (b : List Bool) : (bitsToBytes b).length = b.length / 8 := by
  simp [bitsToBytes]

theorem byteEncode_length (d : Nat) (f : List Nat) : (byteEncode d f).length = f.length * d / 8 := by
  simp only [byteEncode, bitsToBytes_length, List.length_flatMap, List.length_map, List.length_range]
  rw [List.map_const', sum_replicate']

theorem natsOfPoly_length (f : Poly) : (natsOfPoly f).length = 256 := by
  simp [natsOfPoly]

theorem encodePolys_length (d : Nat) (v : List Poly) : (encodePolys d v).length = v.length * (32 * d) := by
  simp only [encodePolys, List.length_flatMap, byteEncode_length, natsOfPoly_length]
  rw [List.map_const', sum_replicate']
  congr 1
  omega

theorem matrixA_length (hs' : Hashes) (rho : Bytes) : (matrixA p hs' rho).length = p.k := by
  simp [matrixA]

theorem sampleVec_length (hs' : Hashes) (k eta : Nat) (seed : Bytes) (n0 : Nat) :
    (sampleVec hs' k eta seed n0).length = k := by
  simp [sampleVec]

theorem kpkeEncrypt_length (hs' : Hashes) (ek m r : Bytes) :
    (kpkeEncrypt p hs' ek m r).length = p.k * (32 * p.du) + 256 * p.dv / 8 := by
  simp only [kpkeEncrypt, List.append_eq, List.length_append, encodePolys_length, List.length_map,
    List.length_zipWith, List.length_range, sampleVec_length, byteEncode_length, natsOfPoly_length,
    Nat.min_self]

theorem tHatOf_length (w : Wallet) (rho d : Bytes) : (tHatOf p hs w rho d).length = p.k := by
  simp [tHatOf, matrixA_length, sampleVec_length]

/-- **1,584-byte addresses.** -/
theorem address_length (w : Wallet) (d : Bytes) (hd : d.length = 16)
    (hown : (own w.pkPrf (guardOf hs w d)).length = 4) :
    (address mlkem1024 hs own w d).bytes.length = 1584 := by
  simp only [address, Address.bytes, List.length_append, encodePolys_length, tHatOf_length,
    wordsToBytes_length, hown, hd]
  decide

/-- **1,584-byte ciphertexts.** -/
theorem ciphertext_length (a : Address) (m : Bytes) :
    (encaps mlkem1024 hs a m).2.bytes.length = 1568 + min a.index.length 16 := by
  simp only [encaps, Ct.bytes, List.length_append, kpkeEncrypt_length, xorBytes_length, maskOf,
    fit_length]
  have : mlkem1024.k * (32 * mlkem1024.du) + 256 * mlkem1024.dv / 8 = 1568 := by decide
  omega

/-! ## 5. The decryption noise over any commutative ring -/

section Algebra

variable {R : Type} [Lean.Grind.CommRing R]

/-- `Σ_{i<k} f i`. -/
def sumF : (k : Nat) → (Fin k → R) → R
  | 0, _ => 0
  | k + 1, f => f 0 + sumF k (fun i => f i.succ)

theorem sumF_congr {k : Nat} {f g : Fin k → R} (h : ∀ i, f i = g i) : sumF k f = sumF k g :=
  congrArg (sumF k) (funext h)

theorem sumF_zero : ∀ k : Nat, sumF k (fun _ => (0 : R)) = 0
  | 0 => rfl
  | k + 1 => by simp only [sumF, sumF_zero k]; grind

theorem sumF_add : ∀ (k : Nat) (f g : Fin k → R),
    sumF k (fun i => f i + g i) = sumF k f + sumF k g
  | 0, _, _ => by simp only [sumF]; grind
  | k + 1, f, g => by
    simp only [sumF]
    rw [sumF_add k (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem sumF_neg : ∀ (k : Nat) (f : Fin k → R), sumF k (fun i => -f i) = -sumF k f
  | 0, _ => by simp only [sumF]; grind
  | k + 1, f => by
    simp only [sumF]
    rw [sumF_neg k (fun i => f i.succ)]
    grind

theorem sumF_mul_right : ∀ (k : Nat) (f : Fin k → R) (c : R),
    sumF k (fun i => f i * c) = sumF k f * c
  | 0, _, _ => by simp only [sumF]; grind
  | k + 1, f, c => by
    simp only [sumF]
    rw [sumF_mul_right k (fun i => f i.succ) c]
    grind

theorem sumF_comm : ∀ (k k' : Nat) (F : Fin k → Fin k' → R),
    sumF k (fun i => sumF k' (F i)) = sumF k' (fun j => sumF k (fun i => F i j))
  | 0, k', _ => by simp only [sumF]; exact (sumF_zero k').symm
  | k + 1, k', F => by
    simp only [sumF]
    rw [sumF_comm k k' (fun i => F i.succ)]
    exact (sumF_add k' (F 0) (fun j => sumF k (fun i => F i.succ j))).symm

/-- `aᵀ b` for `k`-vectors over `R`. -/
def ip (k : Nat) (a b : Fin k → R) : R := sumF k (fun i => a i * b i)

/-- **Diversified decryption noise.** For the address `t_d = A_d s + e_d` and a ciphertext
`u = A_dᵀ y + e₁ + c_u`, `v = t_dᵀ y + e₂ + μ + c_v` (`c_u, c_v` the compression errors),
`v - uᵀs = μ + N` with `N = e_dᵀy - (e₁ + c_u)ᵀs + e₂ + c_v`. The wallet decrypts every address
with `s` alone; `A_d` cancels. -/
theorem diversified_decrypt_noise (k : Nat) (A : Fin k → Fin k → R) (s e y e1 cu : Fin k → R)
    (e2 cv mu : R) :
    (ip k (fun i => ip k (A i) s + e i) y + e2 + mu + cv) -
        ip k (fun j => ip k (fun i => A i j) y + e1 j + cu j) s =
      mu + (ip k e y - ip k (fun j => e1 j + cu j) s + e2 + cv) := by
  have h1 : ip k (fun i => ip k (A i) s + e i) y =
      sumF k (fun i => sumF k (fun j => A i j * s j * y i)) + ip k e y := by
    unfold ip
    rw [← sumF_add]
    refine sumF_congr fun i => ?_
    have hm := sumF_mul_right k (fun j => A i j * s j) (y i)
    simp only [] at hm ⊢
    rw [hm]
    grind
  have h2 : ip k (fun j => ip k (fun i => A i j) y + e1 j + cu j) s =
      sumF k (fun j => sumF k (fun i => A i j * y i * s j)) + ip k (fun j => e1 j + cu j) s := by
    unfold ip
    rw [← sumF_add]
    refine sumF_congr fun j => ?_
    have hm := sumF_mul_right k (fun i => A i j * y i) (s j)
    simp only [] at hm ⊢
    rw [hm]
    grind
  have h3 : sumF k (fun i => sumF k (fun j => A i j * s j * y i)) =
      sumF k (fun j => sumF k (fun i => A i j * y i * s j)) := by
    rw [sumF_comm k k (fun i j => A i j * s j * y i)]
    exact sumF_congr fun j => sumF_congr fun i => by grind
  rw [h1, h2, h3]
  grind

end Algebra

/-! ## 6. Decoding a coefficient -/

/-- The centred representative of `δ ∈ ℤ_q` has size at most `831`. -/
def small (δ : Zq) : Bool := δ.val ≤ 831 || 3329 - 831 ≤ δ.val

/-- Every bit `b` and every small `δ`: `Compress_1(Decompress_1(b) + δ) = b`, checked over all of
`ℤ_q` by the kernel. (At `832` it fails: `Decompress_1(1) + 832 = 2497` compresses to `0`.) -/
theorem decode_margin_table :
    (List.range 2).all (fun b => (List.range 3329).all fun x =>
      !small (Fin.ofNat q x) || compress 1 (decompress 1 b + Fin.ofNat q x) == b) = true := by
  decide +kernel

theorem decode_margin (b : Nat) (hb : b < 2) (δ : Zq) (hδ : small δ = true) :
    compress 1 (decompress 1 b + δ) = b := by
  have h := decode_margin_table
  simp only [List.all_eq_true, List.mem_range] at h
  have hx := h b hb δ.val δ.isLt
  have hofn : (Fin.ofNat q δ.val : Zq) = δ := Fin.ext (by simp)
  rw [hofn] at hx
  simp only [hδ, Bool.not_true, Bool.false_or, beq_iff_eq] at hx
  exact hx

theorem decode_margin_tight : compress 1 (decompress 1 1 + Fin.ofNat q 832) = 0 := by decide

/-- **Decryption completeness under bounded noise.** Read the ring through any additive map to
256 coefficients (`R_q`'s coefficients), under which `μ` is `Decompress_1` of the message bits.
If every coefficient of the noise `N` of `diversified_decrypt_noise` is small, `Compress_1` of
`v - uᵀs` is the message, at every address. -/
theorem decrypt_complete_of_noise {R : Type} [Lean.Grind.CommRing R]
    (co : R → Fin 256 → Zq) (co_add : ∀ a b i, co (a + b) i = co a i + co b i)
    (bits : Fin 256 → Nat) (hbits : ∀ i, bits i < 2) (mu : R)
    (hmu : ∀ i, co mu i = decompress 1 (bits i))
    (k : Nat) (A : Fin k → Fin k → R) (s e y e1 cu : Fin k → R) (e2 cv : R)
    (hsmall : ∀ i, small (co (ip k e y - ip k (fun j => e1 j + cu j) s + e2 + cv) i) = true) :
    ∀ i, compress 1 (co ((ip k (fun i => ip k (A i) s + e i) y + e2 + mu + cv) -
        ip k (fun j => ip k (fun i => A i j) y + e1 j + cu j) s) i) = bits i := by
  intro i
  rw [diversified_decrypt_noise, co_add, hmu]
  exact decode_margin (bits i) (hbits i) _ (hsmall i)

end PanZk.Pool.LatticeDiversifiedKey

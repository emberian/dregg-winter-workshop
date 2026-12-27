-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Emit.Sha256Bytes
import Dsig.Tactics.StdAxioms
import Jaune.SHA256Spec

/-!
# `Dsig.Sha256.sha256` is the EVM's SHA-256

`sha256_agrees`: for every message, the 32 bytes of `Dsig.Sha256.sha256` are the 32 big-endian
bytes of `Jaune.Bytes.sha256`, the hash Jaune's EVM answers precompile `0x02` with.

`Jaune.Bytes.sha256_eq_fips` has Jaune's hash equal to `Jaune.SHA256.FIPS.hash`, so the two sides
are two transcriptions of FIPS 180-4. They are compared part by part: the padding (`pad_eq`), the
blocks (`blocks_eq`), a block's words (`toWords_eq`), the message schedule (`schedArr_eq`), the
rounds by induction on their number (`rounds_eq`), the compression (`compress_eq`) and the digest's
bytes (`digest_eq`). Both paddings hold the bit length modulo `2^64`, so no bound on the message's
length is needed.
-/

namespace Dreggference.Evm

namespace Sha256Agrees

open Jaune.SHA256
open Dsig.Emit.RealCrypto
open Dsig.Sha256 (beBytes sha256Pad word32 blockWords blocks64 sha256Iter digestBytes)

set_option autoImplicit false

/-! ## Bytes and words -/

/-- A 64-bit word's bytes are the eight big-endian bytes of any number it is the residue of. -/
theorem u64_toBytes (n : Nat) : Jaune.UInt64.toBytes n.toUInt64 = beBytes 8 n := by
  simp only [Jaune.UInt64.toBytes, Jaune.UInt32.toBytes, Jaune.UInt16.toBytes, beBytes,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.toNat_inj.mp; simp [Nat.shiftRight_eq_div_pow]; try omega)

/-- Disjoint bits add. -/
theorem or_eq_add (p q i : Nat) (hq : q < 2 ^ i) (hp : p % 2 ^ i = 0) : p ||| q = p + q := by
  have e : p = (p / 2 ^ i) <<< i := by
    rw [Nat.shiftLeft_eq, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hp)]
  rw [e, ← Nat.shiftLeft_add_eq_or_of_lt hq]

theorem toUInt64_toNat (x y : UInt32) :
    (Jaune.UInt32s.toUInt64 x y).toNat = x.toNat * 2 ^ 32 + y.toNat := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have h : (Jaune.UInt32s.toUInt64 x y).toNat = (x.toNat <<< 32 % 2 ^ 64) ||| y.toNat := by
    simp [Jaune.UInt32s.toUInt64]
  rw [h, Nat.shiftLeft_eq, or_eq_add _ _ 32 (by omega) (by omega)]
  omega

theorem beBytes_pair (a b : Nat) (hb : b < 2 ^ 32) :
    beBytes 8 (a * 2 ^ 32 + b) = beBytes 4 a ++ beBytes 4 b := by
  simp only [beBytes, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (congr 1; omega)

theorem pair_toBytes (x y : UInt32) :
    Jaune.UInt64.toBytes (Jaune.UInt32s.toUInt64 x y) = beBytes 4 x.toNat ++ beBytes 4 y.toNat := by
  have h := u64_toBytes (Jaune.UInt32s.toUInt64 x y).toNat
  rw [show (Jaune.UInt32s.toUInt64 x y).toNat.toUInt64 = Jaune.UInt32s.toUInt64 x y from
    UInt64.ofNat_toNat] at h
  rw [h, toUInt64_toNat, beBytes_pair _ _ y.toNat_lt]

/-- The digest's bytes. -/
theorem digest_eq (H : Vector UInt32 8) :
    Jaune.U256.toBytes (Jaune.UInt32s.toU256 H[0] H[1] H[2] H[3] H[4] H[5] H[6] H[7]) =
      digestBytes H := by
  have hr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp only [digestBytes, hr, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Jaune.U256.toBytes, Jaune.U128.toBytes, Jaune.UInt32s.toU256, Jaune.UInt32s.toU128,
    pair_toBytes, List.append_assoc]
  rfl

theorem ofBytes_eq (a b c d : UInt8) : Jaune.UInt32.ofBytes a b c d = word32 a b c d := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  apply UInt32.toNat_inj.mp
  have h : (Jaune.UInt32.ofBytes a b c d).toNat =
      (((a.toNat <<< 24 % 2 ^ 32) ||| (b.toNat <<< 16 % 2 ^ 32)) ||| (c.toNat <<< 8 % 2 ^ 32)) |||
        d.toNat := by
    simp [Jaune.UInt32.ofBytes]
  have h' : (word32 a b c d).toNat =
      (((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat) % 2 ^ 32 := by
    simp [word32]
  rw [h, h', Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    or_eq_add _ (b.toNat * 2 ^ 16 % 2 ^ 32) 24 (by omega) (by omega),
    or_eq_add _ (c.toNat * 2 ^ 8 % 2 ^ 32) 16 (by omega) (by omega),
    or_eq_add _ d.toNat 8 (by omega) (by omega)]
  omega

theorem toWords_eq (b : List UInt8) : FIPS.toWords b = blockWords b := by
  simp only [FIPS.toWords, blockWords, ofBytes_eq]

/-! ## Padding and blocks -/

theorem pad_eq (m : List UInt8) : FIPS.pad m = sha256Pad m := by
  simp only [FIPS.pad, sha256Pad, FIPS.padZeros, u64_toBytes, List.append_assoc,
    List.cons_append, List.nil_append]

theorem pad_length (m : List UInt8) : (sha256Pad m).length % 64 = 0 := by
  simp only [sha256Pad, beBytes, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

theorem blocks64_eq : ∀ (n : Nat) (bs : List UInt8), bs.length = 64 * n →
    blocks64 bs = FIPS.blocksByCount n bs
  | 0, bs, h => by
    obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [blocks64]; simp [FIPS.blocksByCount]
  | n + 1, bs, h => by
    rw [blocks64, FIPS.blocksByCount]
    by_cases hn : n = 0
    · subst hn
      have hne : bs ≠ [] := by rintro rfl; simp at h
      rw [dite_eq_left (by omega), ite_eq_right hne, List.take_of_length_le (by omega), FIPS.blocksByCount]
    · rw [dite_eq_right (by omega), blocks64_eq n (bs.drop 64) (by rw [List.length_drop]; omega)]

theorem blocks_eq (m : List UInt8) : FIPS.blocks (sha256Pad m) = blocks64 (sha256Pad m) :=
  (blocks64_eq _ _ (by have := pad_length m; omega)).symm

/-! ## The compression function -/

theorem schedArr_eq (M : Vector UInt32 16) : ∀ n,
    schedArr M n = (List.range' 16 n).foldl FIPS.scheduleStep M.toArray
  | 0 => rfl
  | n + 1 => by
    rw [List.range'_1_concat, List.foldl_append, ← schedArr_eq M n, List.foldl_cons, List.foldl_nil]
    simp only [schedArr, FIPS.scheduleStep]
    rw [show 16 + n - 2 = n + 14 by omega, show 16 + n - 7 = n + 9 by omega,
      show 16 + n - 15 = n + 1 by omega, show 16 + n - 16 = n by omega]
    rfl

theorem schedule_eq (M : Vector UInt32 16) : schedArr M 48 = FIPS.schedule M := schedArr_eq M 48

theorem shaKArr_eq : shaKArr = FIPS.K.toArray := by rfl

theorem step_eq (W : Array UInt32) (v : FIPS.WorkingVariables) (t : Nat) :
    workingVariablesVector (FIPS.step W v t) =
      roundStep (workingVariablesVector v) (shaKArr.getD t 0) (W.getD t 0) := by
  rw [shaKArr_eq, show FIPS.K.toArray.getD t 0 = FIPS.K.getD t 0 from rfl]
  unfold FIPS.step
  generalize FIPS.K.getD t 0 = k
  generalize W.getD t 0 = w
  rfl

/-- The working variables after `n` rounds. -/
theorem rounds_eq (W : Array UInt32) (v : FIPS.WorkingVariables) : ∀ n,
    workingVariablesVector ((List.range n).foldl (FIPS.step W) v) =
      roundStateArr (workingVariablesVector v) W n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, step_eq,
      rounds_eq W v n, roundStateArr]

theorem workingVariables_start (H : Vector UInt32 8) :
    workingVariablesVector ⟨H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]⟩ = H := by
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem feedForward_eq (H : Vector UInt32 8) (v : FIPS.WorkingVariables) :
    #v[H[0] + v.a, H[1] + v.b, H[2] + v.c, H[3] + v.d,
      H[4] + v.e, H[5] + v.f, H[6] + v.g, H[7] + v.h] =
      Vector.ofFn fun i : Fin 8 => H[i] + (workingVariablesVector v)[i] := by
  ext i hi
  rw [Vector.getElem_ofFn]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem compress_eq (H : Vector UInt32 8) (M : Vector UInt32 16) :
    FIPS.compress H M = sha256Compress H M := by
  have h := rounds_eq (FIPS.schedule M) ⟨H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]⟩ 64
  rw [workingVariables_start] at h
  generalize hv : (List.range 64).foldl (FIPS.step (FIPS.schedule M))
    ⟨H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]⟩ = v at h
  have hl : FIPS.compress H M = #v[H[0] + v.a, H[1] + v.b, H[2] + v.c, H[3] + v.d,
      H[4] + v.e, H[5] + v.f, H[6] + v.g, H[7] + v.h] := by
    simp only [FIPS.compress, hv]
  have hr : sha256CompressFast H M =
      Vector.ofFn fun i : Fin 8 => H[i] + (workingVariablesVector v)[i] := by
    simp only [sha256CompressFast, schedule_eq, h]
  rw [sha256Compress_eq_fast, hl, hr]
  exact feedForward_eq H v

theorem hashWords_eq (m : List UInt8) : FIPS.hashWords m = sha256Iter shaH0 (sha256Pad m) := by
  unfold FIPS.hashWords sha256Iter
  rw [pad_eq, blocks_eq, show FIPS.H0 = shaH0 from rfl]
  simp only [compress_eq, toWords_eq]

end Sha256Agrees

/-- **`Dsig.Sha256.sha256` is the SHA-256 of Jaune's EVM**, for every message. -/
theorem sha256_agrees (m : List UInt8) :
    (Jaune.Bytes.sha256 m).toBytes = Dsig.Sha256.sha256 m := by
  rw [Jaune.Bytes.sha256_eq_fips, Jaune.SHA256.FIPS.hash, Sha256Agrees.digest_eq,
    Sha256Agrees.hashWords_eq, Dsig.Sha256.sha256]

#assert_std_axioms sha256_agrees

end Dreggference.Evm

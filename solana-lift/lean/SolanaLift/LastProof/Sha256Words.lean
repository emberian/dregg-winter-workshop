-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Sha256Stream

/-!
# SHA-256 of short messages, on words

`Dsig.Sha256.sha256` of a message of 64 bytes (`two`: two digests, a node of a tree) and of 40 bytes (`ten`: ten numbers, a leaf), with
the message and the digest in words of 32 bits: every round of the compression is written out, the working variables and the last sixteen
words of the schedule are variables, and the second block of a 64-byte message, which is padding, has its schedule in the constants.
`two_eq`, `ten_eq`: they are `Dsig.Sha256.sha256`.
-/

namespace SolanaLift.LastProof.Sha256Words

open Dsig.Emit.RealCrypto (sha256Compress shaH0 scheduleList roundState roundStep shaK)
open Trjitt.SvmSyscalls (Sha256Words)
open SolanaLift.Sha256Stream (toV)

set_option autoImplicit false

/-! ## The compression -/

@[inline] def rotr (x r : UInt32) : UInt32 := (x >>> r) ||| (x <<< (32 - r))
@[inline] def bs0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
@[inline] def bs1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
@[inline] def ss0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
@[inline] def ss1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)
@[inline] def ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)
@[inline] def maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- One round, whose constant and schedule word add to `kw`: `q` goes on with the two variables it changes, the new `e` and the new `a`. -/
@[inline] def round {β : Type} (a b c d e f g h kw : UInt32) (q : UInt32 → UInt32 → β) : β :=
  let t := h + bs1 e + ch e f g + kw
  q (d + t) (t + (bs0 a + maj a b c))

/-- Sixteen rounds, whose constants and schedule words add to `x0 .. x15`. -/
@[inline] def rounds16 {β : Type} (a b c d e f g h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32)
    (q : (a b c d e f g h : UInt32) → β) : β :=
  round a b c d e f g h x0 fun d h =>
  round h a b c d e f g x1 fun c g =>
  round g h a b c d e f x2 fun b f =>
  round f g h a b c d e x3 fun a e =>
  round e f g h a b c d x4 fun h d =>
  round d e f g h a b c x5 fun g c =>
  round c d e f g h a b x6 fun f b =>
  round b c d e f g h a x7 fun e a =>
  round a b c d e f g h x8 fun d h =>
  round h a b c d e f g x9 fun c g =>
  round g h a b c d e f x10 fun b f =>
  round f g h a b c d e x11 fun a e =>
  round e f g h a b c d x12 fun h d =>
  round d e f g h a b c x13 fun g c =>
  round c d e f g h a b x14 fun f b =>
  round b c d e f g h a x15 fun e a =>
  q a b c d e f g h

/-- One word of the schedule, from the four before it that FIPS 180-4 names. -/
@[inline] def next {β : Type} (w0 w1 w9 w14 : UInt32) (q : UInt32 → β) : β := q (w0 + ss0 w1 + w9 + ss1 w14)

/-- The next sixteen words of the schedule. -/
@[inline] def words16 {β : Type} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32)
    (q : (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) → β) : β :=
  next w0 w1 w9 w14 fun w0 =>
  next w1 w2 w10 w15 fun w1 =>
  next w2 w3 w11 w0 fun w2 =>
  next w3 w4 w12 w1 fun w3 =>
  next w4 w5 w13 w2 fun w4 =>
  next w5 w6 w14 w3 fun w5 =>
  next w6 w7 w15 w4 fun w6 =>
  next w7 w8 w0 w5 fun w7 =>
  next w8 w9 w1 w6 fun w8 =>
  next w9 w10 w2 w7 fun w9 =>
  next w10 w11 w3 w8 fun w10 =>
  next w11 w12 w4 w9 fun w11 =>
  next w12 w13 w5 w10 fun w12 =>
  next w13 w14 w6 w11 fun w13 =>
  next w14 w15 w7 w12 fun w14 =>
  next w15 w0 w8 w13 fun w15 =>
  q w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15

/-- **One compression**, of the block `w0 .. w15` from the hash value `s`. -/
def compress (s : Sha256Words) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : Sha256Words :=
  let ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := s
  let a := s0; let b := s1; let c := s2; let d := s3; let e := s4; let f := s5; let g := s6; let h := s7
  rounds16 a b c d e f g h
    (0x428a2f98 + w0) (0x71374491 + w1) (0xb5c0fbcf + w2) (0xe9b5dba5 + w3)
    (0x3956c25b + w4) (0x59f111f1 + w5) (0x923f82a4 + w6) (0xab1c5ed5 + w7)
    (0xd807aa98 + w8) (0x12835b01 + w9) (0x243185be + w10) (0x550c7dc3 + w11)
    (0x72be5d74 + w12) (0x80deb1fe + w13) (0x9bdc06a7 + w14) (0xc19bf174 + w15)
    fun a b c d e f g h =>
  words16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 =>
  rounds16 a b c d e f g h
    (0xe49b69c1 + w0) (0xefbe4786 + w1) (0xfc19dc6 + w2) (0x240ca1cc + w3)
    (0x2de92c6f + w4) (0x4a7484aa + w5) (0x5cb0a9dc + w6) (0x76f988da + w7)
    (0x983e5152 + w8) (0xa831c66d + w9) (0xb00327c8 + w10) (0xbf597fc7 + w11)
    (0xc6e00bf3 + w12) (0xd5a79147 + w13) (0x6ca6351 + w14) (0x14292967 + w15)
    fun a b c d e f g h =>
  words16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 =>
  rounds16 a b c d e f g h
    (0x27b70a85 + w0) (0x2e1b2138 + w1) (0x4d2c6dfc + w2) (0x53380d13 + w3)
    (0x650a7354 + w4) (0x766a0abb + w5) (0x81c2c92e + w6) (0x92722c85 + w7)
    (0xa2bfe8a1 + w8) (0xa81a664b + w9) (0xc24b8b70 + w10) (0xc76c51a3 + w11)
    (0xd192e819 + w12) (0xd6990624 + w13) (0xf40e3585 + w14) (0x106aa070 + w15)
    fun a b c d e f g h =>
  words16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 =>
  rounds16 a b c d e f g h
    (0x19a4c116 + w0) (0x1e376c08 + w1) (0x2748774c + w2) (0x34b0bcb5 + w3)
    (0x391c0cb3 + w4) (0x4ed8aa4a + w5) (0x5b9cca4f + w6) (0x682e6ff3 + w7)
    (0x748f82ee + w8) (0x78a5636f + w9) (0x84c87814 + w10) (0x8cc70208 + w11)
    (0x90befffa + w12) (0xa4506ceb + w13) (0xbef9a3f7 + w14) (0xc67178f2 + w15)
    fun a b c d e f g h =>
  ⟨s0 + a, s1 + b, s2 + c, s3 + d, s4 + e, s5 + f, s6 + g, s7 + h⟩

/-- One compression, of the block that ends a message of 64 bytes, from the hash value `s`. -/
def compressPad (s : Sha256Words) : Sha256Words :=
  let ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := s
  let a := s0; let b := s1; let c := s2; let d := s3; let e := s4; let f := s5; let g := s6; let h := s7
  rounds16 a b c d e f g h
    0xc28a2f98 0x71374491 0xb5c0fbcf 0xe9b5dba5
    0x3956c25b 0x59f111f1 0x923f82a4 0xab1c5ed5
    0xd807aa98 0x12835b01 0x243185be 0x550c7dc3
    0x72be5d74 0x80deb1fe 0x9bdc06a7 0xc19bf374
    fun a b c d e f g h =>
  rounds16 a b c d e f g h
    0x649b69c1 0xf0fe4786 0xfe1edc6 0x240cf254
    0x4fe9346f 0x6cc984be 0x61b9411e 0x16f988fa
    0xf2c65152 0xa88e5a6d 0xb019fc65 0xb9d99ec7
    0x9a1231c3 0xe70eeaa0 0xfdb1232b 0xc7353eb0
    fun a b c d e f g h =>
  rounds16 a b c d e f g h
    0x3069bad5 0xcb976d5f 0x5a0f118f 0xdc1eeefd
    0xa35b689 0xde0b7a04 0x58f4ca9d 0xe15d5b16
    0x7f3e86 0x37088980 0xa507ea32 0x6fab9537
    0x17406110 0xd8cd6f1 0xcdaa3b6d 0xc0bbbe37
    fun a b c d e f g h =>
  rounds16 a b c d e f g h
    0x83613bda 0xdb48a363 0xb02e931 0x6fd15ca7
    0x521afaca 0x31338431 0x6ed41a95 0x6d437890
    0xc39c91f2 0x9eccabbd 0xb5c9a0e6 0x532fb63c
    0xd2c741c6 0x7237ea3 0xa4954b68 0x4c191d76
    fun a b c d e f g h =>
  ⟨s0 + a, s1 + b, s2 + c, s3 + d, s4 + e, s5 + f, s6 + g, s7 + h⟩

/-- The hash value before the first block. -/
def h0 : Sha256Words :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-- The digest of two digests, one after the other. -/
def two (x y : Sha256Words) : Sha256Words :=
  compressPad (compress h0 x.h0 x.h1 x.h2 x.h3 x.h4 x.h5 x.h6 x.h7 y.h0 y.h1 y.h2 y.h3 y.h4 y.h5 y.h6 y.h7)

/-- The big-endian word of a number's four bytes, the lowest first. -/
def swap (x : UInt32) : UInt32 := x % 256 * 16777216 + x / 256 % 256 * 65536 + x / 65536 % 256 * 256 + x / 16777216

/-- The digest of ten words. -/
def ten (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt32) : Sha256Words := compress h0 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 0x80000000 0 0 0 0 320

/-! ## The compression is FIPS 180-4's -/

section Spec

variable {β : Type} {Q : β → Prop} {st : Vector UInt32 8} {ws : Nat → UInt32}

theorem round_spec {t : Nat} {a b c d e f g h kw : UInt32} {q : UInt32 → UInt32 → β} (hs : roundState st ws t = #v[a, b, c, d, e, f, g, h])
    (hk : kw = UInt32.ofNat (shaK.getD t 0) + ws t)
    (hq : ∀ e' a', roundState st ws (t + 1) = #v[a', a, b, c, e', e, f, g] → Q (q e' a')) : Q (round a b c d e f g h kw q) := by
  refine hq _ _ ?_
  rw [roundState, hs, hk]
  show #v[h + bs1 e + ch e f g + UInt32.ofNat (shaK.getD t 0) + ws t + (bs0 a + maj a b c), a, b, c,
    d + (h + bs1 e + ch e f g + UInt32.ofNat (shaK.getD t 0) + ws t), e, f, g] = _
  rw [UInt32.add_assoc _ (UInt32.ofNat (shaK.getD t 0)) (ws t)]

theorem rounds16_spec {t : Nat} {a b c d e f g h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32} {q : (a b c d e f g h : UInt32) → β}
    (hs : roundState st ws t = #v[a, b, c, d, e, f, g, h])
    (k0 : x0 = UInt32.ofNat (shaK.getD (t + 0) 0) + ws (t + 0))
    (k1 : x1 = UInt32.ofNat (shaK.getD (t + 1) 0) + ws (t + 1))
    (k2 : x2 = UInt32.ofNat (shaK.getD (t + 2) 0) + ws (t + 2))
    (k3 : x3 = UInt32.ofNat (shaK.getD (t + 3) 0) + ws (t + 3))
    (k4 : x4 = UInt32.ofNat (shaK.getD (t + 4) 0) + ws (t + 4))
    (k5 : x5 = UInt32.ofNat (shaK.getD (t + 5) 0) + ws (t + 5))
    (k6 : x6 = UInt32.ofNat (shaK.getD (t + 6) 0) + ws (t + 6))
    (k7 : x7 = UInt32.ofNat (shaK.getD (t + 7) 0) + ws (t + 7))
    (k8 : x8 = UInt32.ofNat (shaK.getD (t + 8) 0) + ws (t + 8))
    (k9 : x9 = UInt32.ofNat (shaK.getD (t + 9) 0) + ws (t + 9))
    (k10 : x10 = UInt32.ofNat (shaK.getD (t + 10) 0) + ws (t + 10))
    (k11 : x11 = UInt32.ofNat (shaK.getD (t + 11) 0) + ws (t + 11))
    (k12 : x12 = UInt32.ofNat (shaK.getD (t + 12) 0) + ws (t + 12))
    (k13 : x13 = UInt32.ofNat (shaK.getD (t + 13) 0) + ws (t + 13))
    (k14 : x14 = UInt32.ofNat (shaK.getD (t + 14) 0) + ws (t + 14))
    (k15 : x15 = UInt32.ofNat (shaK.getD (t + 15) 0) + ws (t + 15))
    (hq : ∀ a b c d e f g h, roundState st ws (t + 16) = #v[a, b, c, d, e, f, g, h] → Q (q a b c d e f g h)) :
    Q (rounds16 a b c d e f g h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 q) := by
  unfold rounds16
  refine round_spec hs k0 fun _ _ hs => ?_
  refine round_spec hs k1 fun _ _ hs => ?_
  refine round_spec hs k2 fun _ _ hs => ?_
  refine round_spec hs k3 fun _ _ hs => ?_
  refine round_spec hs k4 fun _ _ hs => ?_
  refine round_spec hs k5 fun _ _ hs => ?_
  refine round_spec hs k6 fun _ _ hs => ?_
  refine round_spec hs k7 fun _ _ hs => ?_
  refine round_spec hs k8 fun _ _ hs => ?_
  refine round_spec hs k9 fun _ _ hs => ?_
  refine round_spec hs k10 fun _ _ hs => ?_
  refine round_spec hs k11 fun _ _ hs => ?_
  refine round_spec hs k12 fun _ _ hs => ?_
  refine round_spec hs k13 fun _ _ hs => ?_
  refine round_spec hs k14 fun _ _ hs => ?_
  refine round_spec hs k15 fun _ _ hs => ?_
  exact hq _ _ _ _ _ _ _ _ hs

theorem next_spec {m : Vector UInt32 16} {n : Nat} (hn : n < 48) {w0 w1 w9 w14 : UInt32} {q : UInt32 → β}
    (h0 : w0 = (scheduleList m).getD n 0) (h1 : w1 = (scheduleList m).getD (n + 1) 0) (h9 : w9 = (scheduleList m).getD (n + 9) 0)
    (h14 : w14 = (scheduleList m).getD (n + 14) 0) (hq : ∀ w, w = (scheduleList m).getD (n + 16) 0 → Q (q w)) : Q (next w0 w1 w9 w14 q) := by
  refine hq _ ?_
  rw [SolanaLift.Consensus.Sha256.schedule_next m n hn, h0, h1, h9, h14]
  rfl

theorem words16_spec {m : Vector UInt32 16} {t : Nat} (ht : t < 33) {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32} {q : (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) → β}
    (h0 : w0 = (scheduleList m).getD (t + 0) 0)
    (h1 : w1 = (scheduleList m).getD (t + 1) 0)
    (h2 : w2 = (scheduleList m).getD (t + 2) 0)
    (h3 : w3 = (scheduleList m).getD (t + 3) 0)
    (h4 : w4 = (scheduleList m).getD (t + 4) 0)
    (h5 : w5 = (scheduleList m).getD (t + 5) 0)
    (h6 : w6 = (scheduleList m).getD (t + 6) 0)
    (h7 : w7 = (scheduleList m).getD (t + 7) 0)
    (h8 : w8 = (scheduleList m).getD (t + 8) 0)
    (h9 : w9 = (scheduleList m).getD (t + 9) 0)
    (h10 : w10 = (scheduleList m).getD (t + 10) 0)
    (h11 : w11 = (scheduleList m).getD (t + 11) 0)
    (h12 : w12 = (scheduleList m).getD (t + 12) 0)
    (h13 : w13 = (scheduleList m).getD (t + 13) 0)
    (h14 : w14 = (scheduleList m).getD (t + 14) 0)
    (h15 : w15 = (scheduleList m).getD (t + 15) 0)
    (hq : ∀ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15,
      w0 = (scheduleList m).getD (t + 16 + 0) 0 →
      w1 = (scheduleList m).getD (t + 16 + 1) 0 →
      w2 = (scheduleList m).getD (t + 16 + 2) 0 →
      w3 = (scheduleList m).getD (t + 16 + 3) 0 →
      w4 = (scheduleList m).getD (t + 16 + 4) 0 →
      w5 = (scheduleList m).getD (t + 16 + 5) 0 →
      w6 = (scheduleList m).getD (t + 16 + 6) 0 →
      w7 = (scheduleList m).getD (t + 16 + 7) 0 →
      w8 = (scheduleList m).getD (t + 16 + 8) 0 →
      w9 = (scheduleList m).getD (t + 16 + 9) 0 →
      w10 = (scheduleList m).getD (t + 16 + 10) 0 →
      w11 = (scheduleList m).getD (t + 16 + 11) 0 →
      w12 = (scheduleList m).getD (t + 16 + 12) 0 →
      w13 = (scheduleList m).getD (t + 16 + 13) 0 →
      w14 = (scheduleList m).getD (t + 16 + 14) 0 →
      w15 = (scheduleList m).getD (t + 16 + 15) 0 →
      Q (q w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15)) : Q (words16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 q) := by
  unfold words16
  refine next_spec (m := m) (n := t + 0) (by omega) h0 h1 h9 h14 fun _ g0 => ?_
  refine next_spec (m := m) (n := t + 1) (by omega) h1 h2 h10 h15 fun _ g1 => ?_
  refine next_spec (m := m) (n := t + 2) (by omega) h2 h3 h11 g0 fun _ g2 => ?_
  refine next_spec (m := m) (n := t + 3) (by omega) h3 h4 h12 g1 fun _ g3 => ?_
  refine next_spec (m := m) (n := t + 4) (by omega) h4 h5 h13 g2 fun _ g4 => ?_
  refine next_spec (m := m) (n := t + 5) (by omega) h5 h6 h14 g3 fun _ g5 => ?_
  refine next_spec (m := m) (n := t + 6) (by omega) h6 h7 h15 g4 fun _ g6 => ?_
  refine next_spec (m := m) (n := t + 7) (by omega) h7 h8 g0 g5 fun _ g7 => ?_
  refine next_spec (m := m) (n := t + 8) (by omega) h8 h9 g1 g6 fun _ g8 => ?_
  refine next_spec (m := m) (n := t + 9) (by omega) h9 h10 g2 g7 fun _ g9 => ?_
  refine next_spec (m := m) (n := t + 10) (by omega) h10 h11 g3 g8 fun _ g10 => ?_
  refine next_spec (m := m) (n := t + 11) (by omega) h11 h12 g4 g9 fun _ g11 => ?_
  refine next_spec (m := m) (n := t + 12) (by omega) h12 h13 g5 g10 fun _ g12 => ?_
  refine next_spec (m := m) (n := t + 13) (by omega) h13 h14 g6 g11 fun _ g13 => ?_
  refine next_spec (m := m) (n := t + 14) (by omega) h14 h15 g7 g12 fun _ g14 => ?_
  refine next_spec (m := m) (n := t + 15) (by omega) h15 g0 g8 g13 fun _ g15 => ?_
  exact hq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (g0.trans (by rw [show t + 0 + 16 = t + 16 + 0 by omega]))
    (g1.trans (by rw [show t + 1 + 16 = t + 16 + 1 by omega]))
    (g2.trans (by rw [show t + 2 + 16 = t + 16 + 2 by omega]))
    (g3.trans (by rw [show t + 3 + 16 = t + 16 + 3 by omega]))
    (g4.trans (by rw [show t + 4 + 16 = t + 16 + 4 by omega]))
    (g5.trans (by rw [show t + 5 + 16 = t + 16 + 5 by omega]))
    (g6.trans (by rw [show t + 6 + 16 = t + 16 + 6 by omega]))
    (g7.trans (by rw [show t + 7 + 16 = t + 16 + 7 by omega]))
    (g8.trans (by rw [show t + 8 + 16 = t + 16 + 8 by omega]))
    (g9.trans (by rw [show t + 9 + 16 = t + 16 + 9 by omega]))
    (g10.trans (by rw [show t + 10 + 16 = t + 16 + 10 by omega]))
    (g11.trans (by rw [show t + 11 + 16 = t + 16 + 11 by omega]))
    (g12.trans (by rw [show t + 12 + 16 = t + 16 + 12 by omega]))
    (g13.trans (by rw [show t + 13 + 16 = t + 16 + 13 by omega]))
    (g14.trans (by rw [show t + 14 + 16 = t + 16 + 14 by omega]))
    (g15.trans (by rw [show t + 15 + 16 = t + 16 + 15 by omega]))

end Spec

theorem compress_eq (s : Sha256Words) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) :
    toV (compress s w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15) =
      sha256Compress (toV s) #v[w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] := by
  generalize hm : #v[w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] = m
  have low : ∀ (j : Nat) (hj : j < 16) (w : UInt32), w = m[j] → w = (scheduleList m).getD (0 + j) 0 := fun j hj w e => by
    rw [e, Nat.zero_add, SolanaLift.Consensus.Sha256.schedule_low m j hj]
  have h0 := low 0 (by decide) w0 (by rw [← hm]; rfl)
  have h1 := low 1 (by decide) w1 (by rw [← hm]; rfl)
  have h2 := low 2 (by decide) w2 (by rw [← hm]; rfl)
  have h3 := low 3 (by decide) w3 (by rw [← hm]; rfl)
  have h4 := low 4 (by decide) w4 (by rw [← hm]; rfl)
  have h5 := low 5 (by decide) w5 (by rw [← hm]; rfl)
  have h6 := low 6 (by decide) w6 (by rw [← hm]; rfl)
  have h7 := low 7 (by decide) w7 (by rw [← hm]; rfl)
  have h8 := low 8 (by decide) w8 (by rw [← hm]; rfl)
  have h9 := low 9 (by decide) w9 (by rw [← hm]; rfl)
  have h10 := low 10 (by decide) w10 (by rw [← hm]; rfl)
  have h11 := low 11 (by decide) w11 (by rw [← hm]; rfl)
  have h12 := low 12 (by decide) w12 (by rw [← hm]; rfl)
  have h13 := low 13 (by decide) w13 (by rw [← hm]; rfl)
  have h14 := low 14 (by decide) w14 (by rw [← hm]; rfl)
  have h15 := low 15 (by decide) w15 (by rw [← hm]; rfl)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := s
  unfold compress
  dsimp only
  have hs : roundState (toV ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩) (fun t => (scheduleList m).getD t 0) 0 = #v[s0, s1, s2, s3, s4, s5, s6, s7] := rfl
  refine rounds16_spec (Q := fun r => toV r = _) (t := 0) hs (by rw [h0]; exact rfl) (by rw [h1]; exact rfl) (by rw [h2]; exact rfl) (by rw [h3]; exact rfl) (by rw [h4]; exact rfl) (by rw [h5]; exact rfl) (by rw [h6]; exact rfl) (by rw [h7]; exact rfl) (by rw [h8]; exact rfl) (by rw [h9]; exact rfl) (by rw [h10]; exact rfl) (by rw [h11]; exact rfl) (by rw [h12]; exact rfl) (by rw [h13]; exact rfl) (by rw [h14]; exact rfl) (by rw [h15]; exact rfl)
    fun a b c d e f g h hs => ?_
  refine words16_spec (Q := fun r => toV r = _) (m := m) (t := 0) (by decide) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 => ?_
  refine rounds16_spec (Q := fun r => toV r = _) (t := 16) hs (by rw [h0]; exact rfl) (by rw [h1]; exact rfl) (by rw [h2]; exact rfl) (by rw [h3]; exact rfl) (by rw [h4]; exact rfl) (by rw [h5]; exact rfl) (by rw [h6]; exact rfl) (by rw [h7]; exact rfl) (by rw [h8]; exact rfl) (by rw [h9]; exact rfl) (by rw [h10]; exact rfl) (by rw [h11]; exact rfl) (by rw [h12]; exact rfl) (by rw [h13]; exact rfl) (by rw [h14]; exact rfl) (by rw [h15]; exact rfl)
    fun a b c d e f g h hs => ?_
  refine words16_spec (Q := fun r => toV r = _) (m := m) (t := 16) (by decide) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 => ?_
  refine rounds16_spec (Q := fun r => toV r = _) (t := 32) hs (by rw [h0]; exact rfl) (by rw [h1]; exact rfl) (by rw [h2]; exact rfl) (by rw [h3]; exact rfl) (by rw [h4]; exact rfl) (by rw [h5]; exact rfl) (by rw [h6]; exact rfl) (by rw [h7]; exact rfl) (by rw [h8]; exact rfl) (by rw [h9]; exact rfl) (by rw [h10]; exact rfl) (by rw [h11]; exact rfl) (by rw [h12]; exact rfl) (by rw [h13]; exact rfl) (by rw [h14]; exact rfl) (by rw [h15]; exact rfl)
    fun a b c d e f g h hs => ?_
  refine words16_spec (Q := fun r => toV r = _) (m := m) (t := 32) (by decide) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 => ?_
  refine rounds16_spec (Q := fun r => toV r = _) (t := 48) hs (by rw [h0]; exact rfl) (by rw [h1]; exact rfl) (by rw [h2]; exact rfl) (by rw [h3]; exact rfl) (by rw [h4]; exact rfl) (by rw [h5]; exact rfl) (by rw [h6]; exact rfl) (by rw [h7]; exact rfl) (by rw [h8]; exact rfl) (by rw [h9]; exact rfl) (by rw [h10]; exact rfl) (by rw [h11]; exact rfl) (by rw [h12]; exact rfl) (by rw [h13]; exact rfl) (by rw [h14]; exact rfl) (by rw [h15]; exact rfl)
    fun a b c d e f g h hs => ?_
  show toV ⟨s0 + a, s1 + b, s2 + c, s3 + d, s4 + e, s5 + f, s6 + g, s7 + h⟩ = _
  unfold sha256Compress
  dsimp only
  rw [show roundState _ _ 64 = #v[a, b, c, d, e, f, g, h] from hs]
  apply Vector.ext
  intro k hk
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | n + 8, h => exact absurd h (by omega)

/-- The bytes that end a message of 64. -/
def padBlock : List UInt8 := 0x80 :: List.replicate 55 0 ++ Dsig.Sha256.beBytes 8 512

/-- The constants of `compressPad`. -/
def padWords : List UInt32 := [
  0xc28a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf374,
  0x649b69c1, 0xf0fe4786, 0xfe1edc6, 0x240cf254, 0x4fe9346f, 0x6cc984be, 0x61b9411e, 0x16f988fa,
  0xf2c65152, 0xa88e5a6d, 0xb019fc65, 0xb9d99ec7, 0x9a1231c3, 0xe70eeaa0, 0xfdb1232b, 0xc7353eb0,
  0x3069bad5, 0xcb976d5f, 0x5a0f118f, 0xdc1eeefd, 0xa35b689, 0xde0b7a04, 0x58f4ca9d, 0xe15d5b16,
  0x7f3e86, 0x37088980, 0xa507ea32, 0x6fab9537, 0x17406110, 0xd8cd6f1, 0xcdaa3b6d, 0xc0bbbe37,
  0x83613bda, 0xdb48a363, 0xb02e931, 0x6fd15ca7, 0x521afaca, 0x31338431, 0x6ed41a95, 0x6d437890,
  0xc39c91f2, 0x9eccabbd, 0xb5c9a0e6, 0x532fb63c, 0xd2c741c6, 0x7237ea3, 0xa4954b68, 0x4c191d76]

theorem padWords_eq : ∀ t : Fin 64, padWords.getD t.val 0 =
    UInt32.ofNat (shaK.getD t.val 0) + (scheduleList (Dsig.Sha256.blockWords padBlock)).getD t.val 0 := by decide +kernel

theorem compressPad_eq (s : Sha256Words) : toV (compressPad s) = sha256Compress (toV s) (Dsig.Sha256.blockWords padBlock) := by
  have hk := padWords_eq
  generalize Dsig.Sha256.blockWords padBlock = m at hk ⊢
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := s
  unfold compressPad
  dsimp only
  have hs : roundState (toV ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩) (fun t => (scheduleList m).getD t 0) 0 = #v[s0, s1, s2, s3, s4, s5, s6, s7] := rfl
  refine rounds16_spec (Q := fun r => toV r = _) (t := 0) hs (hk 0) (hk 1) (hk 2) (hk 3) (hk 4) (hk 5) (hk 6) (hk 7) (hk 8) (hk 9) (hk 10) (hk 11) (hk 12) (hk 13) (hk 14) (hk 15)
    fun a b c d e f g h hs => ?_
  refine rounds16_spec (Q := fun r => toV r = _) (t := 16) hs (hk 16) (hk 17) (hk 18) (hk 19) (hk 20) (hk 21) (hk 22) (hk 23) (hk 24) (hk 25) (hk 26) (hk 27) (hk 28) (hk 29) (hk 30) (hk 31)
    fun a b c d e f g h hs => ?_
  refine rounds16_spec (Q := fun r => toV r = _) (t := 32) hs (hk 32) (hk 33) (hk 34) (hk 35) (hk 36) (hk 37) (hk 38) (hk 39) (hk 40) (hk 41) (hk 42) (hk 43) (hk 44) (hk 45) (hk 46) (hk 47)
    fun a b c d e f g h hs => ?_
  refine rounds16_spec (Q := fun r => toV r = _) (t := 48) hs (hk 48) (hk 49) (hk 50) (hk 51) (hk 52) (hk 53) (hk 54) (hk 55) (hk 56) (hk 57) (hk 58) (hk 59) (hk 60) (hk 61) (hk 62) (hk 63)
    fun a b c d e f g h hs => ?_
  show toV ⟨s0 + a, s1 + b, s2 + c, s3 + d, s4 + e, s5 + f, s6 + g, s7 + h⟩ = _
  unfold sha256Compress
  dsimp only
  rw [show roundState _ _ 64 = #v[a, b, c, d, e, f, g, h] from hs]
  apply Vector.ext
  intro k hk
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | n + 8, h => exact absurd h (by omega)

/-! ## The two messages -/

theorem blocks64_one (b : List UInt8) (h : b.length = 64) : Dsig.Sha256.blocks64 b = [b] := by
  rw [Dsig.Sha256.blocks64, dite_eq_left (by omega), ite_eq_right (by intro e; rw [e] at h; cases h)]

theorem blocks64_two (a b : List UInt8) (ha : a.length = 64) (hb : b.length = 64) : Dsig.Sha256.blocks64 (a ++ b) = [a, b] := by
  rw [Dsig.Sha256.blocks64, dite_eq_right (by rw [List.length_append]; omega), List.take_left' ha, List.drop_left' ha, blocks64_one b hb]

theorem word32_be (w : UInt32) : Dsig.Sha256.word32 (UInt8.ofNat (w.toNat / 256 ^ 3 % 256)) (UInt8.ofNat (w.toNat / 256 ^ 2 % 256))
    (UInt8.ofNat (w.toNat / 256 ^ 1 % 256)) (UInt8.ofNat (w.toNat / 256 ^ 0 % 256)) = w := by
  have hw := w.toNat_lt
  apply UInt32.toNat_inj.1
  simp only [Dsig.Sha256.word32, UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  omega

/-- The bytes of words, big-endian. -/
def wordBytes (l : List UInt32) : List UInt8 := l.flatMap fun w => Dsig.Sha256.beBytes 4 w.toNat

theorem wordBytes_length (l : List UInt32) : (wordBytes l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [wordBytes, List.flatMap_cons, List.length_append, ← wordBytes, ih, SolanaLift.Consensus.Sha256.beBytes_length, List.length_cons]
    omega

theorem wordBytes_getD : ∀ (l : List UInt32) (k j : Nat), j < 4 →
    (wordBytes l).getD (4 * k + j) 0 = (Dsig.Sha256.beBytes 4 (l.getD k 0).toNat).getD j 0
  | [], k, j, hj => by
    rw [show wordBytes [] = [] from rfl, List.getD_nil, List.getD_nil]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | w :: l, 0, j, hj => by
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | w :: l, k + 1, j, hj => by
    rw [show 4 * (k + 1) + j = 4 * k + j + 4 by omega]
    exact wordBytes_getD l k j hj

theorem blockWords_eq (l : List UInt32) (k : Nat) (hk : k < 16) : (Dsig.Sha256.blockWords (wordBytes l))[k] = l.getD k 0 := by
  simp only [Dsig.Sha256.blockWords, Vector.getElem_ofFn]
  rw [show 4 * k = 4 * k + 0 from rfl, wordBytes_getD l k 0 (by decide), Nat.add_zero, wordBytes_getD l k 1 (by decide),
    wordBytes_getD l k 2 (by decide), wordBytes_getD l k 3 (by decide)]
  exact word32_be _

/-- The words of a digest. -/
def digestWords (x : Sha256Words) : List UInt32 := [x.h0, x.h1, x.h2, x.h3, x.h4, x.h5, x.h6, x.h7]

theorem digest_words (x : Sha256Words) : Dsig.Sha256.digestBytes (toV x) = wordBytes (digestWords x) := by
  simp only [Dsig.Sha256.digestBytes, wordBytes, digestWords, show List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.flatMap_cons,
    List.flatMap_nil]
  rfl

/-- **The digest of two digests.** -/
theorem two_eq (x y : Sha256Words) :
    Dsig.Sha256.digestBytes (toV (two x y)) = Dsig.Sha256.sha256 (Dsig.Sha256.digestBytes (toV x) ++ Dsig.Sha256.digestBytes (toV y)) := by
  have hm : Dsig.Sha256.digestBytes (toV x) ++ Dsig.Sha256.digestBytes (toV y) = wordBytes (digestWords x ++ digestWords y) := by
    rw [digest_words, digest_words, wordBytes, wordBytes, wordBytes, List.flatMap_append]
  have hlen : (Dsig.Sha256.digestBytes (toV x) ++ Dsig.Sha256.digestBytes (toV y)).length = 64 := by rw [hm, wordBytes_length]; rfl
  have hb : Dsig.Sha256.blockWords (Dsig.Sha256.digestBytes (toV x) ++ Dsig.Sha256.digestBytes (toV y)) =
      #v[x.h0, x.h1, x.h2, x.h3, x.h4, x.h5, x.h6, x.h7, y.h0, y.h1, y.h2, y.h3, y.h4, y.h5, y.h6, y.h7] := by
    rw [hm]
    apply Vector.ext
    intro k hk
    rw [blockWords_eq _ k hk]
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
    | n + 16, h => exact absurd h (by omega)
  have hp : Dsig.Sha256.sha256Pad (Dsig.Sha256.digestBytes (toV x) ++ Dsig.Sha256.digestBytes (toV y)) =
      (Dsig.Sha256.digestBytes (toV x) ++ Dsig.Sha256.digestBytes (toV y)) ++ padBlock := by
    unfold Dsig.Sha256.sha256Pad
    rw [hlen, List.append_assoc, List.append_assoc]
    rfl
  unfold Dsig.Sha256.sha256 Dsig.Sha256.sha256Iter two
  rw [hp, blocks64_two _ _ hlen rfl, List.foldl_cons, List.foldl_cons, List.foldl_nil, hb, compressPad_eq, compress_eq]
  rfl

/-- A number's four low bytes, the lowest first. -/
def le32 (v : Nat) : List UInt8 := [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

theorem swap_toNat (x : UInt32) : (swap x).toNat =
    x.toNat % 256 * 16777216 + x.toNat / 256 % 256 * 65536 + x.toNat / 65536 % 256 * 256 + x.toNat / 16777216 := by
  have hx := x.toNat_lt
  simp only [swap, UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_div, UInt32.toNat_mod, show (256 : UInt32).toNat = 256 from rfl,
    show (65536 : UInt32).toNat = 65536 from rfl, show (16777216 : UInt32).toNat = 16777216 from rfl]
  have h0 : x.toNat % 256 < 256 := by omega
  have h1 : x.toNat / 256 % 256 < 256 := by omega
  have h2 : x.toNat / 65536 % 256 < 256 := by omega
  have h3 : x.toNat / 16777216 < 256 := by omega
  generalize x.toNat % 256 = a at *
  generalize x.toNat / 256 % 256 = b at *
  generalize x.toNat / 65536 % 256 = c at *
  generalize x.toNat / 16777216 = d at *
  omega

theorem le32_eq (x : UInt32) : le32 x.toNat = Dsig.Sha256.beBytes 4 (swap x).toNat := by
  have hx := x.toNat_lt
  have e := swap_toNat x
  have h1 : x.toNat / 256 % 256 = x.toNat / 2 ^ 8 % 256 := rfl
  have h2 : x.toNat / 65536 % 256 = x.toNat / 2 ^ 16 % 256 := rfl
  have h3 : x.toNat / 16777216 = x.toNat / 2 ^ 24 % 256 := by omega
  rw [h1, h2, h3] at e
  have b0 : x.toNat % 256 < 256 := by omega
  have b1 : x.toNat / 2 ^ 8 % 256 < 256 := by omega
  have b2 : x.toNat / 2 ^ 16 % 256 < 256 := by omega
  have b3 : x.toNat / 2 ^ 24 % 256 < 256 := by omega
  have byte : ∀ n m : Nat, n % 256 = m → n.toUInt8 = UInt8.ofNat m := fun n m h => by
    apply UInt8.toNat_inj.1
    rw [Nat.toUInt8, UInt8.toNat_ofNat', UInt8.toNat_ofNat', ← h, Nat.mod_mod]
  simp only [le32, Nat.shiftRight_eq_div_pow, Dsig.Sha256.beBytes, e]
  rw [byte _ _ rfl, byte (x.toNat / 2 ^ 8) _ rfl, byte (x.toNat / 2 ^ 16) _ rfl, byte (x.toNat / 2 ^ 24) _ rfl]
  generalize x.toNat % 256 = a at *
  generalize x.toNat / 2 ^ 8 % 256 = b at *
  generalize x.toNat / 2 ^ 16 % 256 = c at *
  generalize x.toNat / 2 ^ 24 % 256 = d at *
  clear e h1 h2 h3
  rw [show (a * 16777216 + b * 65536 + c * 256 + d) / 256 ^ 3 % 256 = a by omega,
    show (a * 16777216 + b * 65536 + c * 256 + d) / 256 ^ 2 % 256 = b by omega,
    show (a * 16777216 + b * 65536 + c * 256 + d) / 256 ^ 1 % 256 = c by omega,
    show (a * 16777216 + b * 65536 + c * 256 + d) / 256 ^ 0 % 256 = d by omega]

/-- **The digest of ten numbers**, four bytes each, the lowest first. -/
theorem ten_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt32) :
    Dsig.Sha256.digestBytes (toV (ten (swap x0) (swap x1) (swap x2) (swap x3) (swap x4) (swap x5) (swap x6) (swap x7) (swap x8) (swap x9))) =
      Dsig.Sha256.sha256 ([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9].flatMap fun x => le32 x.toNat) := by
  have hm : [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9].flatMap (fun x : UInt32 => le32 x.toNat) =
      wordBytes [swap x0, swap x1, swap x2, swap x3, swap x4, swap x5, swap x6, swap x7, swap x8, swap x9] := by
    simp only [wordBytes, List.flatMap_cons, List.flatMap_nil, le32_eq]
  rw [hm]
  have hp : Dsig.Sha256.sha256Pad (wordBytes [swap x0, swap x1, swap x2, swap x3, swap x4, swap x5, swap x6, swap x7, swap x8, swap x9]) =
      wordBytes [swap x0, swap x1, swap x2, swap x3, swap x4, swap x5, swap x6, swap x7, swap x8, swap x9, 0x80000000, 0, 0, 0, 0, 320] := by
    unfold Dsig.Sha256.sha256Pad
    rw [wordBytes_length, List.append_assoc, List.append_assoc]
    have tail : [0x80] ++ (List.replicate ((119 - 4 * 10 % 64) % 64) 0 ++ Dsig.Sha256.beBytes 8 (8 * (4 * 10))) =
        wordBytes [0x80000000, 0, 0, 0, 0, 320] := by decide +kernel
    refine Eq.trans (congrArg (_ ++ ·) tail) ?_
    rw [wordBytes, wordBytes, wordBytes, ← List.flatMap_append]
    rfl
  have hb : Dsig.Sha256.blockWords (Dsig.Sha256.sha256Pad (wordBytes [swap x0, swap x1, swap x2, swap x3, swap x4, swap x5, swap x6, swap x7, swap x8, swap x9])) =
      #v[swap x0, swap x1, swap x2, swap x3, swap x4, swap x5, swap x6, swap x7, swap x8, swap x9, 0x80000000, 0, 0, 0, 0, 320] := by
    rw [hp]
    apply Vector.ext
    intro k hk
    rw [blockWords_eq _ k hk]
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
    | n + 16, h => exact absurd h (by omega)
  unfold Dsig.Sha256.sha256 Dsig.Sha256.sha256Iter ten
  rw [blocks64_one _ (by rw [hp, wordBytes_length]; rfl), List.foldl_cons, List.foldl_nil, hb, compress_eq]
  rfl

/-! ## Words in bytes -/

/-- Four bytes more, the lowest first. -/
def pushLe (b : ByteArray) (v : UInt32) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

/-- The numbers, four bytes each. -/
def pack (a : Array UInt32) : ByteArray := a.foldl pushLe (ByteArray.emptyWithCapacity (4 * a.size))

/-- The big-endian word of the four bytes from `i` on, zero past the end. -/
@[inline] def wordAt (b : ByteArray) (i : USize) : UInt32 :=
  if h : i.toNat + 3 < b.size then
    have at' : ∀ k : USize, k.toNat ≤ 3 → (i + k).toNat < b.size := fun k hk => by
      have := Nat.mod_le (i.toNat + k.toNat) (2 ^ System.Platform.numBits)
      rw [USize.toNat_add]; omega
    have small : ∀ n, n < 2 ^ 32 → (USize.ofNat n).toNat = n := fun _ h => USize.toNat_ofNat_of_lt_32 h
    ((b.uget i (by omega)).toUInt32 <<< 24) ||| ((b.uget (i + 1) (at' 1 (by rw [show (1 : USize).toNat = 1 from small 1 (by decide)]; decide))).toUInt32 <<< 16) |||
      ((b.uget (i + 2) (at' 2 (by rw [show (2 : USize).toNat = 2 from small 2 (by decide)]; decide))).toUInt32 <<< 8) |||
      (b.uget (i + 3) (at' 3 (by rw [show (3 : USize).toNat = 3 from small 3 (by decide)]; decide))).toUInt32
  else 0

theorem pushLe_data (b : ByteArray) (v : UInt32) : (pushLe b v).data.toList = b.data.toList ++ Dsig.Sha256.beBytes 4 (swap v).toNat := by
  rw [← le32_eq]
  have e : ∀ (s : UInt32) (n : Nat), s.toNat = n → n < 32 → (v >>> s).toUInt8 = (v.toNat >>> n).toUInt8 := fun s n hs hn => by
    apply UInt8.toNat_inj.1
    rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, hs, Nat.mod_eq_of_lt hn, Nat.toUInt8, UInt8.toNat_ofNat']
  unfold pushLe
  rw [e 8 8 rfl (by decide), e 16 16 rfl (by decide), e 24 24 rfl (by decide)]
  simp only [ByteArray.data_push, Array.toList_push, le32, List.append_assoc, List.cons_append, List.nil_append]
  rfl

theorem pack_data (a : Array UInt32) : (pack a).data.toList = wordBytes (a.toList.map swap) := by
  have go : ∀ (l : List UInt32) (b : ByteArray), (l.foldl pushLe b).data.toList = b.data.toList ++ wordBytes (l.map swap) := by
    intro l
    induction l with
    | nil => intro b; simp [wordBytes]
    | cons v l ih => intro b; rw [List.foldl_cons, ih, pushLe_data, List.map_cons, wordBytes, wordBytes, List.flatMap_cons, List.append_assoc]
  unfold pack
  rw [← Array.foldl_toList, go]
  rfl

theorem pack_size (a : Array UInt32) : (pack a).size = 4 * a.size := by
  have := congrArg List.length (pack_data a)
  rwa [wordBytes_length, List.length_map, Array.length_toList, Array.length_toList] at this

theorem uget_data (b : ByteArray) (k : USize) (h : k.toNat < b.size) : b.uget k h = b.data.toList.getD k.toNat 0 := by
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getElem?_eq_getElem (show k.toNat < b.data.size from h)]
  rfl

/-- The word at place `y` of packed numbers. -/
theorem wordAt_pack (a : Array UInt32) (i : USize) (y : Nat) (hi : i.toNat = 4 * y) (hy : y < a.size) (ha : 4 * a.size < 2 ^ 32) :
    wordAt (pack a) i = swap (a.getD y 0) := by
  have hs := pack_size a
  have hlt : i.toNat + 3 < (pack a).size := by omega
  have small : ∀ n, n < 2 ^ 32 → (USize.ofNat n).toNat = n := fun _ h => USize.toNat_ofNat_of_lt_32 h
  have hb : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have ad : ∀ (k : USize) (n : Nat), k.toNat = n → n ≤ 3 → (i + k).toNat = 4 * y + n := fun k n hk hn => by
    rw [USize.toNat_add, hk, hi, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega) hb)]
  have byte : ∀ (k : USize) (n : Nat) (h : k.toNat < (pack a).size), k.toNat = 4 * y + n → n < 4 →
      (pack a).uget k h = (Dsig.Sha256.beBytes 4 (swap (a.getD y 0)).toNat).getD n 0 := fun k n h hk hn => by
    have e : ((a.toList.map swap).getD y 0) = swap (a.getD y 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hy]
      rfl
    rw [← e, ← wordBytes_getD _ y n hn, ← pack_data, ← hk]
    exact uget_data _ k h
  unfold wordAt
  rw [dite_eq_left hlt]
  dsimp only
  rw [byte i 0 _ hi (by decide), byte (i + 1) 1 _ (ad 1 1 (small 1 (by decide)) (by decide)) (by decide),
    byte (i + 2) 2 _ (ad 2 2 (small 2 (by decide)) (by decide)) (by decide),
    byte (i + 3) 3 _ (ad 3 3 (small 3 (by decide)) (by decide)) (by decide)]
  generalize swap (a.getD y 0) = w
  refine Eq.trans ?_ (word32_be w)
  exact SolanaLift.Sha256Stream.readU32BE_eq (Dsig.Sha256.beBytes 4 w.toNat).toByteArray 0

#assert_std_axioms two_eq ten_eq

end SolanaLift.LastProof.Sha256Words

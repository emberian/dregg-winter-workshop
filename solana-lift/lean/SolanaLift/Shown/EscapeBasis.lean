-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeItemBase

/-!
# The price of each leg of a frozen partition

Read the prefix of MarketKey.to_bytes, authenticated in full by the caller. Like
PartitionMarket.Basis.ofCumulative, round the cumulative entitlement and take
differences. This also assigns the indivisible lamports when there is no outcome.
All prices are per unit. The participant's units enter only after this calculation.
-/

namespace SolanaLift.Shown.EscapeBasis
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes (product uHi uLo limit)

set_option autoImplicit false

def pay := own + 14000
def legs := pay + 512
def scale := legs + 8
private def kind := legs + 16
private def terms := legs + 24
private def count := legs + 32
private def value := legs + 40
private def i := legs + 48
private def j := legs + 56
private def degree := legs + 64
private def cells := legs + 72
private def width := legs + 80
private def cell := legs + 88
private def offset := legs + 96
private def acc := legs + 104
private def last := legs + 112
private def endAt := legs + 120
private def num := legs + 128
private def den := legs + 136
private def total := legs + 152
private def sum := legs + 168
private def weights := legs + 184
-- The weight array ends at own + 15784. Division scratch ends below own + 16000.
private def bit := own + 15800
private def lo := bit + 8
private def hi := bit + 16
private def dl := bit + 24
private def dh := bit + 32
private def answer := bit + 40
private def carry := bit + 48

private def each (idx : Nat) (n : E) (s : Stm) : Stm := .all [
  put idx 0, .unless (eq n 0) <| .loop (s ++ put idx (at_ idx + 1)) (lt (at_ idx) n)]

/-- Divide two double words, refusing a quotient outside one word. The partial
remainder never exceeds the prefix read so far, which has at most 128 bits. -/
private def divide (low high dLow dHigh : E) (out : Nat) : Stm :=
  let take : Stm := .all [
    .unless (le (at_ dl) (at_ lo)) (put hi (at_ hi - 1)),
    put lo (at_ lo - at_ dl), put hi (at_ hi - at_ dh), put answer (at_ answer + 1)]
  .all [
    put dl dLow, put dh dHigh, put lo high, put hi 0, put carry low,
    need 1380 [ne (at_ dh) 0, lt (at_ lo) (at_ dl)],
    put answer 0, put bit 64,
    .loop (.all [
      put bit (at_ bit - 1), put answer (at_ answer * 2),
      put hi (at_ hi * 2 + .bin .rsh (at_ lo) 63),
      put lo (at_ lo * 2 + .bin .and (.bin .rsh (at_ carry) (at_ bit)) 1),
      .ite (eq (at_ hi) (at_ dh)) (.unless (lt (at_ lo) (at_ dl)) take) (.unless (lt (at_ hi) (at_ dh)) take)])
      (ne (at_ bit) 0), put out (at_ answer)]

/-- The floor of n times x over d, with the full product. -/
def part (n x d : E) (out : Nat) : Stm := .all [
  put dl d, must 1380 (ne (at_ dl) 0), product n x,
  .ite (eq (at_ uHi) 0) (put out (.bin .div (at_ uLo) (at_ dl)))
    (divide (at_ uLo) (at_ uHi) (at_ dl) 0 out)]

private def term (k : E) : E := w8 (at_ terms + k * 8)
private def price (k : E) : E := lit pay + k * 8
private def weight (k : E) : E := lit weights + k * 16

/-- Add a double word to the one at dst. -/
private def plus (dst a b : E) : Stm := .all [
  .st .b8 dst 0 (w8 dst + a), .st .b8 dst 8 (w8 dst 8 + b),
  .unless (le a (w8 dst)) (.st .b8 dst 8 (w8 dst 8 + 1))]

/-- Add a weight times a factor, allowing the factor itself to carry one bit. -/
private def addWeighted (dst src x y : E) : Stm := .all [
  put num (x + y), product (w8 src) (at_ num),
  .unless (le x (at_ num)) (put uHi (at_ uHi + w8 src)),
  plus dst (at_ uLo) (at_ uHi + w8 src 8 * at_ num)]

/-- Uniform splines. Bumps at stage j go to their own place and the next.
The key bounds q times d! h^d to 128 bits. -/
private def spline : Stm :=
  let h := at_ width
  let r := at_ offset
  let k := at_ i
  let n := at_ j
  let src := weight k
  .all [
    put cell (.bin .div (at_ value) h),
    .unless (lt (at_ cell) (at_ cells)) (put cell (at_ cells - 1)),
    put offset (at_ value - at_ cell * h), .unless (le r h) (put offset h),
    zero 80 (lit weights), put weights 1,
    each j (at_ degree) (.all [
      put i (n + 1),
      .loop (.all [
        put i (k - 1), zero 16 (lit sum),
        addWeighted (lit sum) src (k * h) (h - r),
        addWeighted (src + 16) src ((n - k) * h) r,
        copy 16 src (lit sum)]) (ne k 0)]),
    zero 16 (lit total),
    each i (at_ degree + 1) (plus (lit total) (w8 src) (w8 src 8)),
    zero 16 (lit sum), put last 0,
    each i (at_ degree + 1) (.all [
      plus (lit sum) (w8 src) (w8 src 8),
      product (at_ sum) (at_ scale),
      divide (at_ uLo) (at_ uHi + at_ (sum + 8) * at_ scale) (at_ total) (at_ (total + 8)) endAt,
      .st .b8 (price (at_ cell + k)) 0 (at_ endAt - at_ last), put last (at_ endAt)])]

private def q62 : E := .lit 0x4000000000000000

/-- Clamped, non-uniform B-splines. The span contains the rounded observation,
including the last right endpoint. Skip zero terms at repeated knots. Normalize
the integer Q62 weights exactly as the live dealer does, with dust in leg zero. -/
private def knots : Stm :=
  let knot (k : E) : E := w8 (at_ terms + k * 8) 16
  let k := at_ i
  let p := at_ j
  let x := at_ value
  let d := at_ degree
  let size := at_ legs
  let w (k : E) := weight k
  let add (a b v : E) : Stm := .unless (eq v 0) <| .unless (le b a) <| .all [
    put den (b - a), part v (at_ num) (at_ den) endAt, put acc (at_ acc + at_ endAt)]
  .all [
    .unless (le (knot d) x) (put value (knot d)), .unless (le x (knot size)) (put value (knot size)),
    put value (x - .bin .mod (x - knot d) (term 0)), put cell d,
    each i size (.unless (lt x (knot k)) <| .unless (eq (knot k) (knot (k + 1))) (put cell k)),
    fillZero (lit weights) (lit (68 * 16)), .st .b8 (w (at_ cell)) 0 q62,
    each j d (each i (size + d - p - 1) (.all [
      put acc 0, put num (x - knot k),
      .unless (lt x (knot k)) (add (knot k) (knot (k + p + 1)) (w8 (w k))),
      put num (knot (k + p + 2) - x),
      .unless (lt (knot (k + p + 2)) x) (add (knot (k + 1)) (knot (k + p + 2)) (w8 (w (k + 1)))),
      .st .b8 (w k) 0 (at_ acc)])),
    put total 0, each i size (put total (at_ total + w8 (w k))),
    must 1381 (ne (at_ total) 0), put acc 0,
    each i size (.unless (eq (w8 (w k)) 0) <| .all [
      part (w8 (w k)) q62 (at_ total) endAt, .st .b8 (w k) 0 (at_ endAt), put acc (at_ acc + at_ endAt)]),
    put weights (at_ weights + q62 - at_ acc), put acc 0, put last 0,
    each i size (.all [
      put acc (at_ acc + w8 (w k)), product (at_ scale) (at_ acc),
      put endAt (.bin .lsh (at_ uHi) 2 + .bin .rsh (at_ uLo) 62),
      .st .b8 (price k) 0 (at_ endAt - at_ last), put last (at_ endAt)])]

/-- A waterfall pays the smallest whole number of atoms worth the cumulative
debt, capped at the set. The live key bounds debt times unit to one word. -/
private def waterfall : Stm :=
  let x := at_ value
  .all [
    product (term (at_ i + 1)) (term 0), must 1382 (eq (at_ uHi) 0),
    put endAt 0, .unless (eq (at_ uLo) 0) <| .ite (eq x 0) (put endAt (at_ scale))
      (put endAt (.bin .div (at_ uLo - 1) x + 1))]

private def cumulative (valid : E) : Stm :=
  let q := at_ scale
  let x := at_ value
  let t := at_ kind
  let k := at_ i
  .all [put last 0, each i (at_ legs) (.all [
    .ite (eq (k + 1) (at_ legs)) (put endAt q) <|
      .ite (eq valid 0) (part q (k + 1) (at_ legs) endAt) <|
      .ite (eq t 0) (.ite (lt x (term k)) (put endAt q) (put endAt 0)) <|
      .ite (eq t 1) (.ite (lt x (term k)) (put endAt x) (put endAt (term k))) <|
      .ite (eq t 2) waterfall (.ite (eq x 0) (put endAt q) (put endAt 0)),
    .unless (le (at_ endAt) q) (put endAt q), must 1383 (le (at_ last) (at_ endAt)),
    .st .b8 (price k) 0 (at_ endAt - at_ last), put last (at_ endAt)])]

/-- key is the beginning of MarketKey.to_bytes, valid is one for a reported
outcome and zero otherwise. Outputs at legs, scale and pay[0..legs]. -/
def prices (key len valid x : E) : Stm :=
  let t := at_ kind
  let n := at_ count
  .all [
    must 1384 (le 17 len), put kind (w1 key), put count (w8 key 1), put terms (key + 9),
    must 1384 (le n 71), must 1384 (le (17 + n * 8) len), must 1384 (le t 5),
    put scale (term n), must 1384 (ne (at_ scale) 0), must 1384 (lt (at_ scale) limit),
    put value x, put legs (n + 1),
    .unless (ne t 2) (put legs n),
    .unless (ne t 3) <| .all [
      must 1384 (eq n 3), put cells (term 0), put width (term 1), put degree (term 2),
      must 1384 (ne (at_ width) 0), must 1384 (ne (at_ cells) 0), must 1384 (le (at_ cells) 64),
      must 1384 (le (at_ degree) 4), put legs (at_ cells + at_ degree)],
    .unless (ne t 4) <| .all [must 1384 (eq n 0), put legs 2],
    .unless (ne t 5) <| .all [
      must 1384 (le 5 n), must 1384 (ne (term 0) 0), put degree (term 1),
      must 1384 (le (at_ degree) 3), put legs (n - 3 - at_ degree)],
    must 1384 (le 2 (at_ legs)), must 1384 (le (at_ legs) 64), fillZero (lit pay) 512,
    .ite (eq valid 0) (cumulative valid) <| .ite (eq t 3) spline <| .ite (eq t 5) knots (cumulative valid)]

end SolanaLift.Shown.EscapeBasis

-- SPDX-License-Identifier: AGPL-3.0-or-later
/-! # The transcript schedule of a cycle child's unified argument, as scalar code

A cycle key verifies its child's unified argument (`UnifiedStepCo`) in rows over the slots of one segment
(`transition/prefix/standard_unified.rs`). The child's transcript is replayed into those slots: every value the prover
sent sits in a slot and is absorbed from it, every challenge is drawn into a slot. `run` is that replay as a program:
which slots are absorbed and drawn, in which order. It is written as `Dsig.Sheetpan.KeyWeightC` is, so that `lean -c`
turns it into C that needs no Lean runtime (every value a `UInt64`, every loop a tail call, no constant that an
initializer would have to make), and `dsig-sheetpan` runs the compiled code: Rust supplies one operation, `us_step`,
and keeps no order and no slot arithmetic of the transcript itself.

`step t kind tag slot n` is one step on the token `t` (in the compiled code a count the caller ignores):

* kind 0: the next `n` values the prover sent are in the slots `slot .. slot + n - 1` and are absorbed, in order;
* kind 1: a challenge is drawn into `slot`;
* kind 2: `slot` is kept for a value no step of the transcript touches.

`tag` names what the slots are for, so that the caller finds them without counting (the table at `run`).

The order is `UnifiedStepCo::verify_with`'s: `Dsig.Sheetpan.UnifiedSched.kinds_run` proves that the values received
and challenges drawn, in order, are those of the compiled verifier `Dsig.Verifier.UnifiedC.dynK`.

## The slots

A slot is eight words; lane `L` is the slots `8 L .. 8 L + 7`. The outer sum-check's rounds are the lanes from 256,
the FFT-GKR layers' from 320, the inner rounds from 448: round `i` of a chain at lane `s` has its message in slots
`8 (s + i) + 1 ..` and its challenge in the slot after the message. Everything else takes the next free slot from
3,840 on. Layer `l` of the FFT-GKR argument has `d - 2 l - 2` rounds and starts one lane after the layer before it
ended, at lane `320 + l d - l²`.

The module imports nothing beyond the prelude (`lean-c-link` compiles it on its own). -/

namespace Dsig.Sheetpan.UnifiedSchedC

set_option autoImplicit false

@[extern "us_step", never_extract] opaque cStep : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64

/-- The one operation the schedule is written over. -/
class Ops (T : Type) where
  step : T → UInt64 → UInt64 → UInt64 → UInt64 → T

/-- A token of the replay whose state the caller passes as `cx`. -/
def Tk (_ : UInt64) : Type := UInt64

instance instTk (cx : UInt64) : Ops (Tk cx) := ⟨cStep cx⟩

theorem sub_succ_lt {i n : UInt64} (h : i < n) : (n - (i + 1)).toNat < (n - i).toNat := by
  have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have hi : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hi]
  omega

/-- `f (… (f acc i) …) (n - 1)`. -/
@[specialize] def loop {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) : α :=
  if h : i < n then loop n f (i + 1) (f acc i) else acc
termination_by (n - i).toNat
decreasing_by exact sub_succ_lt h

section ops

variable {T : Type} [Ops T]

/-- The next `n` values the prover sent, in the slots from `slot`. -/
@[inline] def absorb (t : T) (tag slot n : UInt64) : T := Ops.step t 0 tag slot n

/-- A challenge into `slot`. -/
@[inline] def draw (t : T) (tag slot : UInt64) : T := Ops.step t 1 tag slot 1

/-- A slot kept for a value outside the transcript. -/
@[inline] def keep (t : T) (tag slot : UInt64) : T := Ops.step t 2 tag slot 1

/-- `n` challenges into the slots from `b`. -/
@[specialize] def draws (t : T) (tag b n : UInt64) : T := loop n (fun (t' : T) i => draw t' tag (b + i)) 0 t

/-- `n` messages of `c` values each, in the slots from `b`. -/
@[specialize] def msgs (t : T) (tag b c n : UInt64) : T := loop n (fun (t' : T) i => absorb t' tag (b + c * i) c) 0 t

/-- The `n` rounds of a chain at lane `s`: round `i` absorbs its message of `c` values from slot `8 (s + i) + 1` and
    draws its challenge into the slot after them. -/
@[specialize] def rounds (t : T) (mtag rtag s c n : UInt64) : T :=
  loop n (fun (t' : T) i => draw (absorb t' mtag (8 * (s + i) + 1) c) rtag (8 * (s + i) + 1 + c)) 0 t

/-- Layer `l` of the FFT-GKR argument, whose finals and betas take the six free slots from `f`: its rounds, its four
    finals, its two betas. -/
@[inline] def fftLayer (d f : UInt64) (t : T) (l : UInt64) : T :=
  let t1 := rounds t 9 10 (320 + l * d - l * l) 4 (d - 2 * l - 2)
  draws (absorb t1 11 (f + 6 * l) 4) 12 (f + 6 * l + 4) 2

/-- **The replay of a child's unified argument.** `m` outer variables, `kw` word and `kbe` extension regions, an
    FFT-GKR argument over `d` variables with `bb` batch variables and `nl` layers, the extension tails' `ts` slot and
    `tln` lane draws, link dimensions `tr`, `tl`, `tp`, and `bv` inner rounds. In order:

    | tag | steps |
    |---|---|
    | 0, 1 | `tau` (`m` draws), `alpha` |
    | 2, 3 | the outer rounds: a message of 3, a challenge |
    | 4, 5 | each word region's 3 finals, each extension region's |
    | 6, 7, 8 | `r0` (`d` draws), `r_batch` (`bb`), the codeword's value |
    | 9, 10, 11, 12 | per layer: its rounds (a message of 4, a challenge), its 4 finals, its 2 betas |
    | 13 | the slot of the coefficients' claim (kept) |
    | 14 .. 28 | `alpha_in`, `gamma_w`, `gamma_be`, the tails (9 bit, `ts` slot, `tln` lane), `tau_b` (6), `tau_r`, `tau_l`, `tau_p`, `beta_t`, `beta_f`, the transcript's `zeta` and `eta`, the squeeze's `zeta` |
    | 29, 30 | the inner rounds: a message of 2, a challenge |
    | 31 | the table's value | -/
@[specialize] def run (t : T) (m kw kbe d bb nl ts tln tr tl tp bv : UInt64) : T :=
  let t := draw (draws t 0 3840 m) 1 (3840 + m)
  let t := rounds t 2 3 256 3 m
  let f1 := 3840 + m + 1
  let t := msgs (msgs t 4 f1 3 kw) 5 (f1 + 3 * kw) 3 kbe
  let f2 := f1 + 3 * kw + 3 * kbe
  let t := absorb (draws (draws t 6 f2 d) 7 (f2 + d) bb) 8 (f2 + d + bb) 1
  let f3 := f2 + d + bb + 1
  let t := loop nl (fun (t' : T) l => fftLayer d f3 t' l) 0 t
  let f4 := f3 + 6 * nl
  let t := keep t 13 f4
  let f5 := f4 + 1
  let t := draw (draw (draw t 14 f5) 15 (f5 + 1)) 16 (f5 + 2)
  let t := draws (draws (draws t 17 (f5 + 3) 9) 18 (f5 + 12) ts) 19 (f5 + 12 + ts) tln
  let f6 := f5 + 12 + ts + tln
  let t := draws (draws (draws (draws t 20 f6 6) 21 (f6 + 6) tr) 22 (f6 + 6 + tr) tl) 23 (f6 + 6 + tr + tl) tp
  let f7 := f6 + 6 + tr + tl + tp
  let t := draw (draw (draw (draw (draw t 24 f7) 25 (f7 + 1)) 26 (f7 + 2)) 27 (f7 + 3)) 28 (f7 + 4)
  absorb (rounds t 29 30 448 2 bv) 31 (f7 + 5) 1

end ops

/-- `run` for the replay `cx` from the token `t`. -/
@[export us_run] def runC (cx t m kw kbe d bb nl ts tln tr tl tp bv : UInt64) : UInt64 :=
  run (T := Tk cx) t m kw kbe d bb nl ts tln tr tl tp bv

end Dsig.Sheetpan.UnifiedSchedC

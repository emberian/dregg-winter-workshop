-- SPDX-License-Identifier: AGPL-3.0-or-later
/-! # Compiled honest voter, committee WAL and one-time-key wallet guards (`lean-c-link`)

`PanZk.Zkvm.SignsOnce.write` (for committee/validator `(run, height, round)` write-ahead logs,
monotone-height finality voters, and `(instance, nonce)` one-time-key journals) and
`PanZk.Zkvm.SolanaSquared.Book.planned` (`Holder.lean`) written as standalone prelude-only scalar
code so `lean -c` compiles them to runtime-free C (`UInt64` and `Bool` only, zero `lean_object`,
zero static module-init globals, every loop a tail call).

`solana-squared-node` links this module via `lean-c-link` and supplies the two per-call buffer
operations `hc_word cx i` (word `i` of the input slice, zero past its end) and `hc_push cx t w`
(append `w` to the output buffer at token `t`, returning `t + 1`). `PanZk.Zkvm.HonestCoresCSound`
proves each export equal to its Lean specification for every input.

## Exports & Word Encodings

1. `hc_signs_once_decide cx t`:
   - Input:
     `[floor, run, height, round, m0, m1, m2, m3, n,  r0_run, r0_height, r0_round, r0_m0..3, ...]`
     (`9 + 7 * n` words).
   - Output (`1` word):
     * `0` (`Refuse`): `height < floor`, or the first WAL record at place `(run, height, round)`
       recorded a different 4-word digest `(r_m0..3) != (m0..3)`.
     * `1` (`Replay`): `floor <= height` and the first WAL record at `(run, height, round)`
       recorded the identical 4-word digest `(m0..3)` (`SignsOnce.write` returns `(r, some m)`
       without appending a duplicate record).
     * `2` (`WriteThenSign`): `floor <= height` and no WAL record exists at `(run, height, round)`
       (`SignsOnce.write` appends `(place m, m)` to the durable WAL before signing/releasing).

2. `hc_voter_decide cx t`:
   - Input (`11` words):
     `[has_last, last_number, l0, l1, l2, l3, cand_number, c0, c1, c2, c3]`.
   - Output (`1` word):
     * `2` (`WriteThenSign`) when `has_last = 0` or `last_number < cand_number`;
     * `1` (`Replay`) when `has_last != 0`, `last_number = cand_number`, and `l0..3 = c0..3`;
     * `0` (`Refuse`) when `has_last != 0` and either `cand_number < last_number` or
       (`last_number = cand_number` and `l0..3 != c0..3`).

3. `hc_holder_record_decide cx t`:
   - Input:
     `[i0, i1, i2, i3, nonce, m0, m1, m2, m3, n,  rec_0 (9 words), ..., rec_{n-1} (9 words)]`
     (`10 + 9 * n` words), representing `PanZk.Zkvm.SolanaSquared.Book.Signed` at place
     `(inst, nonce)`.
   - Output (`1` word):
     * `2` (`WriteThenSign`) when no record matches `(i0..3, nonce)`;
     * `1` (`Replay`) when the first record at `(i0..3, nonce)` has `r_m0..3 = m0..3`;
     * `0` (`Refuse`) when the first record at `(i0..3, nonce)` has `r_m0..3 != m0..3`.

4. `hc_holder_plan cx t`:
   - Input:
     `[now, choice, draw, has_list, n, s_0, ..., s_{n-1}]` (`5 + n` words).
   - Output (`4` words `[ok, has_change, change_nonce, leg_nonce]`):
     * `[1, 0, 0, next]` when `planned now signed choice draw = some (none, next)`;
     * `[1, 1, change, leg]` when `planned now signed choice draw = some (some change, leg)` and
       `leg < 2^64` (`now / 1024 < 18014398509481983`);
     * `[0, 0, 0, 0]` otherwise (`none` or `UInt64` generation overflow).
-/

namespace PanZk.Zkvm.HonestCoresC

set_option autoImplicit false
set_option linter.unusedVariables false

@[extern "hc_word", never_extract] opaque cWord : UInt64 → UInt64 → UInt64
@[extern "hc_push", never_extract] opaque cPush : UInt64 → UInt64 → UInt64 → UInt64

/-- Per-call word reader and monotonic output token sink. -/
class Ops (T : Type) where
  word : UInt64 → UInt64
  push : T → UInt64 → T

/-- Runtime output token for context pointer `cx`. -/
def Tk (_ : UInt64) : Type := UInt64

instance instTk (cx : UInt64) : Ops (Tk cx) := ⟨cWord cx, cPush cx⟩

theorem sub_one_lt {n : UInt64} (h : ¬ n = 0) : (n - 1).toNat < n.toNat := by
  have h0 : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.1 (by simpa using e))
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
  simp; omega

section ops

variable (T : Type) [Ops T]

@[inline] def rd (p : UInt64) : UInt64 := Ops.word (T := T) p

variable {T}

@[inline] def push (t : T) (w : UInt64) : T := Ops.push t w

@[inline] def push4 (t : T) (a b c d : UInt64) : T :=
  push (push (push (push t a) b) c) d

variable (T)

/-- Compare 4 consecutive words at `p` against `(m0, m1, m2, m3)`. -/
@[inline] def eq4At (p m0 m1 m2 m3 : UInt64) : Bool :=
  rd T p == m0 && rd T (p + 1) == m1 && rd T (p + 2) == m2 && rd T (p + 3) == m3

/-! ## 1. Committee / Validator `(run, height, round)` `SignsOnce` Guard -/

/-- Scan `n` 7-word WAL records from `p` for the first entry at `(run, height, round)`.
Returns `2` (`WriteThenSign`) if absent, `1` (`Replay`) if same digest, `0` (`Refuse`) if conflict. -/
def scanSignsOnce (n p run height round m0 m1 m2 m3 : UInt64) : UInt64 :=
  if h : n = 0 then 2
  else if rd T p == run && rd T (p + 1) == height && rd T (p + 2) == round then
    if eq4At T (p + 3) m0 m1 m2 m3 then 1 else 0
  else
    scanSignsOnce (n - 1) (p + 7) run height round m0 m1 m2 m3
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- Pure decision code (`0 = Refuse`, `1 = Replay`, `2 = WriteThenSign`) for `(run, height, round)`
with monotonic compaction `floor`. -/
def decideSignsOnce : UInt64 :=
  let floor  := rd T 0
  let run    := rd T 1
  let height := rd T 2
  let round  := rd T 3
  let m0     := rd T 4
  let m1     := rd T 5
  let m2     := rd T 6
  let m3     := rd T 7
  let n      := rd T 8
  if height < floor then 0
  else scanSignsOnce T n 9 run height round m0 m1 m2 m3

/-! ## 2. Staker Finality `Voter` Monotone-Height Guard -/

/-- Pure decision code (`0 = Refuse`, `1 = Replay`, `2 = WriteThenSign`) for `Voter::sign`. -/
def decideVoter : UInt64 :=
  let hasLast := rd T 0
  let lastNum := rd T 1
  let candNum := rd T 6
  if hasLast = 0 then 2
  else if candNum < lastNum then 0
  else if candNum = lastNum then
    if eq4At T 2 (rd T 7) (rd T 8) (rd T 9) (rd T 10) then 1 else 0
  else 2

/-! ## 3. One-Time-Key `HolderRecord` (`(instance, nonce)` `SignsOnce`) Guard -/

/-- Scan `n` 9-word wallet records from `p` for the first entry at `(i0..3, nonce)`. -/
def scanHolderRecord (n p i0 i1 i2 i3 nonce m0 m1 m2 m3 : UInt64) : UInt64 :=
  if h : n = 0 then 2
  else if eq4At T p i0 i1 i2 i3 && rd T (p + 4) == nonce then
    if eq4At T (p + 5) m0 m1 m2 m3 then 1 else 0
  else
    scanHolderRecord (n - 1) (p + 9) i0 i1 i2 i3 nonce m0 m1 m2 m3
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- Pure decision code (`0 = Refuse`, `1 = Replay`, `2 = WriteThenSign`) for `HolderRecord`. -/
def decideHolderRecord : UInt64 :=
  scanHolderRecord T (rd T 9) 10
    (rd T 0) (rd T 1) (rd T 2) (rd T 3) (rd T 4)
    (rd T 5) (rd T 6) (rd T 7) (rd T 8)

/-! ## 4. One-Time-Key Generation & Rotation Planner (`Holder.planned`) -/

/-- Tail-recursive scan for `afterLeg g`: maximum of `s + 1` over entries `s` with
`s / 1024 = g` and `s % 1024 < 1007` (`changePlaces = 1007`). Note `s % 1024 < 1007` implies
`s < 2^64 - 17`, so `s + 1` never overflows `UInt64`. -/
def scanAfterLeg (n p g acc : UInt64) : UInt64 :=
  if h : n = 0 then acc
  else
    let s := rd T p
    let acc' :=
      if s / 1024 == g && s % 1024 < 1007 then
        let s1 := s + 1
        if acc < s1 then s1 else acc
      else acc
    scanAfterLeg (n - 1) (p + 1) g acc'
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- Overflow-free check for `now ≤ afterAll l`: holds iff `now = 0` or some `s ∈ l` satisfies
`now - 1 ≤ s`. -/
def scanAnyGe (n p target : UInt64) : Bool :=
  if h : n = 0 then false
  else if target ≤ rd T p then true
  else scanAnyGe (n - 1) (p + 1) target
termination_by n.toNat
decreasing_by exact sub_one_lt h

/-- Check `∀ s ∈ l, now ≤ s → s / 1024 = g → s % 1024 < 1007`. -/
def scanNoChanging (n p now g : UInt64) : Bool :=
  if h : n = 0 then true
  else
    let s := rd T p
    if now ≤ s && s / 1024 == g && !(s % 1024 < 1007) then false
    else scanNoChanging (n - 1) (p + 1) now g
termination_by n.toNat
decreasing_by exact sub_one_lt h

variable {T}

/-- Push `[ok, has_change, change_nonce, leg_nonce]` matching `Holder.planned` (and returning
`[0, 0, 0, 0]` when `(now / 1024 + 1) * 1024` would overflow `UInt64`, matching `keys.rs::plan`). -/
def runHolderPlan (t : T) : T :=
  let now     := rd T 0
  let choice  := rd T 1
  let draw    := rd T 2
  let hasList := rd T 3
  let n       := rd T 4
  let g       := now / 1024
  let aLeg    := scanAfterLeg T n 5 g 0
  let next    := if aLeg < now then now else aLeg
  let known   := !(hasList == 0) && (now == 0 || scanAnyGe T n 5 (now - 1))
  let noChg   := scanNoChanging T n 5 now g
  if known && noChg && next % 1024 < 768 then
    push4 t 1 0 0 next
  else if choice < 16 && g < 18014398509481983 then
    let change := g * 1024 + (1022 - choice)
    let g1     := g + 1
    let aNext  := scanAfterLeg T n 5 g1 0
    let leg    := if aNext == 0 then g1 * 1024 + draw % 256 else aNext
    if now ≤ change && leg / 1024 == g1 && leg % 1024 < 1007 then
      push4 t 1 1 change leg
    else
      push4 t 0 0 0 0
  else
    push4 t 0 0 0 0

end ops

/-! ## C-Callable Scalar Exports -/

@[export hc_signs_once_decide]
def signsOnceDecideC (cx t : UInt64) : UInt64 :=
  push (T := Tk cx) t (decideSignsOnce (Tk cx))

@[export hc_voter_decide]
def voterDecideC (cx t : UInt64) : UInt64 :=
  push (T := Tk cx) t (decideVoter (Tk cx))

@[export hc_holder_record_decide]
def holderRecordDecideC (cx t : UInt64) : UInt64 :=
  push (T := Tk cx) t (decideHolderRecord (Tk cx))

@[export hc_holder_plan]
def holderPlanC (cx t : UInt64) : UInt64 :=
  runHolderPlan (T := Tk cx) t

end PanZk.Zkvm.HonestCoresC

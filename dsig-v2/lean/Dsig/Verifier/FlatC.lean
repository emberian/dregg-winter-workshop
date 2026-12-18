/-! # The flat slab verifier's sequence, as scalar code

The order in which the transparent slab verifier (`dsig-slab` `slab_circuit::verify_transparent_opened`)
binds its statement, runs its coprocessors' receivers on one transcript, hands their claims on and
ends, written so that `lean -c` turns it into C that needs no Lean runtime, in the form of
`Dsig.Verifier.ClaimBatchC`: every value is a `UInt64`, every loop a tail call, and every effect
goes through a token that each operation of `Ops` takes and returns. The module imports nothing
beyond the prelude (`lean-c-link` compiles it on its own).

`Dsig.Verifier.FlatCModel` gives the operations their meaning (the transcript as a log of absorbed
words and drawn challenges, each run the compiled receiver of its kind at that log's instance) and
proves what `verify` computes there.

## The operations (extern prefix `fl_`)

* `word i`: word `i` of the flat statement (below), zero past them.
* `absorbWord t w`: absorb the word `w` into the shared transcript.
* `align t`: close the transcript's pending block (`BinTranscript::align`), where the opening starts.
* `run t k kind a b`: run `k`'s receiver of kind `kind` (`0` word rows `WordRowsC.receive`, `1` the
  multiplier `IntMulC.receive`, `2` the hash prover `ArxC.receive`, `3` the wiring
  `WiringC.receive t a b`) on the shared transcript over run `k`'s own statement words and proof
  values. The run's scratch list and its drawn challenges are what `claim` reads next.
* `claim t j b n b' n' sel m`: append to the claim list the last run's output `j` (its scratch
  entry `j` from the end) as a claim on the table whose point is the `n` drawn challenges of the
  run that start `b` before its last draw, then the `n'` that start `b'` before it, then the low
  `m` bits of `sel` (a segment's or block's selector): `layout.lift` and `block_table_point`.
  Counted from the end because every receiver draws its claims' points last; two ranges because a
  segment point can join two sum-checks' points (the multiplier's mask point `θ ‖ ρ_m`, `ArxCo`'s
  `ρ ‖ s_g`).
* `batch t`: the claim batch (`ClaimBatchC.receive`, not deferred) on every claim collected, in
  order; its reduced claim `(ρ, e)` is what the opening proves.
* `fail t`: mark the evaluation failed.

## The words

| word | |
|---|---|
| 0 | the ending: `0` the claims opened directly (`finish_direct`), `1` through the claim batch (`finish`) |
| 1, 2 | `nB`, the number of binding words; `nR`, the number of runs |
| `3 .. 3 + nB` | the binding words, absorbed in order: the format word, the transcript tag as a byte string, the opening's descriptor words, the layout's descriptor words, the statement as a byte string, the commitment root's words |
| `oT + k` | the word at which run `k`'s record starts (`oT = 3 + nB`) |
| record `o` | `kind, a, b, h`, the run's `h` header words (absorbed after the run counter `k`), then `c` and `c` claims of seven words `j b n b' n' sel m` |

A run absorbs its counter `k` (`SlabVerifier::run`'s `LABEL_RUN` word), then its header words,
then its receiver runs, then its claims are collected. -/

namespace Dsig.Verifier.FlatC

set_option autoImplicit false

@[extern "fl_word", never_extract] opaque cWord : UInt64 → UInt64 → UInt64
@[extern "fl_absorb_word", never_extract] opaque cAbsorbWord : UInt64 → UInt64 → UInt64 → UInt64
@[extern "fl_align", never_extract] opaque cAlign : UInt64 → UInt64 → UInt64
@[extern "fl_run", never_extract]
opaque cRun : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "fl_claim", never_extract]
opaque cClaim : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[extern "fl_batch", never_extract] opaque cBatch : UInt64 → UInt64 → UInt64
@[extern "fl_fail", never_extract] opaque cFail : UInt64 → UInt64 → UInt64

/-- The operations the sequence is written over, on tokens `T`. -/
class Ops (T : Type) where
  word : UInt64 → UInt64
  absorbWord : T → UInt64 → T
  align : T → T
  run : T → UInt64 → UInt64 → UInt64 → UInt64 → T
  claim : T → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → T
  batch : T → T
  fail : T → T

/-- A token of the evaluation whose state the caller passes as `cx`. -/
def Tk (_ : UInt64) : Type := UInt64

instance instTk (cx : UInt64) : Ops (Tk cx) :=
  ⟨cWord cx, cAbsorbWord cx, cAlign cx, cRun cx, cClaim cx, cBatch cx, cFail cx⟩

theorem sub_succ_lt {i n : UInt64} (h : i < n) : (n - (i + 1)).toNat < (n - i).toNat := by
  have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have hi : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hi]
  omega

section ops

variable {T : Type} [Ops T]

/-- Word `i` of the flat statement. -/
@[inline] def rd (T : Type) [Ops T] (i : UInt64) : UInt64 := Ops.word T i

/-- Absorb the words `o + i .. o + e`. -/
def absorbFrom (o e : UInt64) (i : UInt64) (t : T) : T :=
  if _h : i < e then absorbFrom o e (i + 1) (Ops.absorbWord t (rd T (o + i))) else t
termination_by (e - i).toNat
decreasing_by exact sub_succ_lt _h

/-- Collect the claims `j .. c` of the last run, described by the seven words at `o + 7 j`. -/
def claimsFrom (o c : UInt64) (j : UInt64) (t : T) : T :=
  if _h : j < c then
    let q := o + 7 * j
    claimsFrom o c (j + 1)
      (Ops.claim t (rd T q) (rd T (q + 1)) (rd T (q + 2)) (rd T (q + 3)) (rd T (q + 4)) (rd T (q + 5))
        (rd T (q + 6)))
  else t
termination_by (c - j).toNat
decreasing_by exact sub_succ_lt _h

/-- Run `k`, whose record starts at word `o`: absorb the counter `k` and the header words, run the
receiver, collect the claims. -/
@[inline] def runAt (o k : UInt64) (t : T) : T :=
  let h := rd T (o + 3)
  let t1 := absorbFrom (o + 4) h 0 (Ops.absorbWord t k)
  let t2 := Ops.run t1 k (rd T o) (rd T (o + 1)) (rd T (o + 2))
  let oc := o + 4 + h
  claimsFrom (oc + 1) (rd T oc) 0 t2

/-- The runs `k .. n`, run `k`'s record at word `rd (oT + k)`. -/
def runsFrom (oT n : UInt64) (k : UInt64) (t : T) : T :=
  if _h : k < n then runsFrom oT n (k + 1) (runAt (rd T (oT + k)) k t) else t
termination_by (n - k).toNat
decreasing_by exact sub_succ_lt _h

/-- Every run from `k` below `n` names a receiver this sequence runs. -/
def kindsOk (T : Type) [Ops T] (oT n : UInt64) (k : UInt64) : Bool :=
  if _h : k < n then (if rd T (rd T (oT + k)) ≤ 3 then kindsOk T oT n (k + 1) else false) else true
termination_by (n - k).toNat
decreasing_by exact sub_succ_lt _h

/-- The flat statement is one this sequence runs: a known ending and known kinds. -/
def wordsOk (T : Type) [Ops T] : Bool :=
  rd T 0 ≤ 1 && kindsOk T (3 + rd T 1) (rd T 2) 0

/-- **The flat verifier**: bind the statement, run every receiver in order with its claims
collected, then end: the claim batch on the claims (ending `1`) or the claims as they are (ending
`0`), and align the transcript for the opening. -/
def verify (t : T) : T :=
  if !wordsOk T then Ops.fail t else
  let nB := rd T 1
  let t1 := absorbFrom 3 nB 0 t
  let t2 := runsFrom (3 + nB) (rd T 2) 0 t1
  Ops.align (if rd T 0 == 1 then Ops.batch t2 else t2)

end ops

/-! ## Exports -/

/-- `1` when the flat statement's words are ones `verify` runs (`wordsOk`), else `0`. -/
@[export fl_words_ok] def wordsOkC (cx : UInt64) : UInt64 := if wordsOk (Tk cx) then 1 else 0

/-- The flat verifier for the evaluation `cx` (`verify`); the token after it. -/
@[export fl_verify] def verifyC (cx t : UInt64) : UInt64 := verify (T := Tk cx) t

end Dsig.Verifier.FlatC

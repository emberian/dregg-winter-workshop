-- SPDX-License-Identifier: AGPL-3.0-or-later
/-! # The transcript schedule of an opening a cycle key verifies, as scalar code

A cycle key verifies the `BinPcs` opening of a child's table in rows over the words of that child's data segment
(`transition/wrap`). The opening's transcript is replayed into those words: every value its prover sent is written to
the segment and absorbed from there, every coin is drawn into it. `run` is that replay for an opening of one table,
which continues the duplex of the child's prefix verifier from its aligned state (`pcs::verify_bound`); `pool` is the
replay for one opening of `2 ^ kx` tables, a duplex of its own that absorbs every child's state
(`pcs::forest::verify`). Both are written as `Dsig.Sheetpan.UnifiedSchedC` is, so that `lean -c` turns them into C
that needs no Lean runtime (every value a `UInt64`, every loop a tail call, no constant that an initializer would have
to make), and `dsig-sheetpan` runs the compiled code: Rust supplies one operation, `os_step`, and keeps no order, no
count and no address of the transcript itself.

`step t kind tag seg w n` is one step on the token `t` (in the compiled code a count the caller ignores). `seg`
numbers the data segments of the opened tables in their order, the first being the one that holds the stream.

* kind 0: the next `n` extension values of the proof's field `tag` go to the eight-word slots from word `w` of `seg`
  (five words each, the other three left alone) and are absorbed from there, in order;
* kind 1: the next `n` words of the field `tag` go to the words from `w` of `seg` and are absorbed from there;
* kind 2: the count `n` is absorbed, a constant of the key;
* kind 3: the duplex is closed and a new one starts under the caller's context;
* kind 4: the duplex is aligned;
* kind 5: an extension value is drawn into the slot at word `w` of `seg`;
* kind 6: one word is drawn into word `w` of `seg`;
* kind 7: the sizes do not fit the layout below, and nothing is replayed.

`tag` names the field a step's values come from and what its words are for, so that the caller supplies and finds them
without counting (the tables at `run` and `pool`).

The order of `run` is `BinPcsVerify.coinsBound`'s: `PanZk.Zkvm.CycleOpeningSched.calls_run` proves that the words
absorbed and drawn, in order, are those of the event list `PanZk.Zkvm.TransparentOpening.coinsO`.

## The words of a data segment

A data segment has `2 ^ 16` words. A table opened with others under a stream that another segment holds keeps only the
upper half (`transcript::origin`): every word below is then `2 ^ 15` lower in it (`origin`).

| word | holds |
|---|---|
| 0 | the final polynomial's `2 ^ fv + 1` coefficients, a slot each |
| 34048, 34080 | the 25-word state the child's prefix verifier ended in and the table's root (written by the caller) |
| 34088, 34096 | the two inner roots, six words each |
| 34104, 34105, 34106 | the nonce, the work draw, the `q` query draws |
| 34304, 34312 | `eta`, `alpha` |
| 34320 | the table's 64 lane evaluations, a slot each |
| 34832 | the coin that batches the tables of a pooled opening |
| 34840 + 24 j | index round `j`: its two terms, its coin |
| 34944 + 64 i | round `i`: its two terms; a fold round's two fold terms at `+ 16`; its coin at `+ 32` |
| 36416 + 8 i | fold round `i`'s second coin |

`fits` is what the sizes must satisfy for these to be apart.

The module imports nothing beyond the prelude (`lean-c-link` compiles it on its own). -/

namespace Dsig.Sheetpan.OpeningSchedC

set_option autoImplicit false

@[extern "os_step", never_extract] opaque cStep :
  UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64

/-- The one operation the schedule is written over. -/
class Ops (T : Type) where
  step : T → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → T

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

/-- Whether an opening with fold stages of `k0`, `k1` and `k2` rounds, `fv` more rounds and `q` queries fits the
    words of a data segment: at most 23 rounds below the second coins, a final polynomial below the state, and the
    queries below `eta`. -/
@[inline] def fits (k0 k1 k2 fv q : UInt64) : Bool :=
  k0 ≤ 23 && k1 ≤ 23 && k2 ≤ 23 && fv ≤ 12 && k0 + k1 + k2 + fv ≤ 23 && q ≤ 198

/-- How much lower the words of table `i`'s data segment are: `2 ^ 15` if bit `i` of `halves` is set. -/
@[inline] def origin (halves i : UInt64) : UInt64 := ((halves >>> i) &&& 1) <<< 15

section ops

variable {T : Type} [Ops T]

/-- The next `n` extension values of the field `tag`, in the slots from word `w` of `seg`. -/
@[inline] def exts (t : T) (tag seg w n : UInt64) : T := Ops.step t 0 tag seg w n

/-- The next `n` words of the field `tag`, in the words from `w` of `seg`. -/
@[inline] def words (t : T) (tag seg w n : UInt64) : T := Ops.step t 1 tag seg w n

/-- The count `n`. -/
@[inline] def count (t : T) (n : UInt64) : T := Ops.step t 2 17 0 0 n

/-- A new duplex under the caller's context. -/
@[inline] def restart (t : T) : T := Ops.step t 3 17 0 0 0

@[inline] def align (t : T) : T := Ops.step t 4 17 0 0 0

/-- An extension value drawn into the slot at word `w` of the stream's segment. -/
@[inline] def coin (t : T) (tag w : UInt64) : T := Ops.step t 5 tag 0 w 1

/-- A word drawn into word `w` of the stream's segment. -/
@[inline] def word (t : T) (tag w : UInt64) : T := Ops.step t 6 tag 0 w 1

/-- The sizes do not fit. -/
@[inline] def fail (t : T) : T := Ops.step t 7 17 0 0 0

/-- Fold round `i`: its two terms, its two fold terms, its two coins. -/
@[inline] def foldRound (t : T) (i : UInt64) : T :=
  let t := exts (exts t 3 0 (34944 + 64 * i) 2) 4 0 (34944 + 64 * i + 16) 2
  coin (coin t 5 (34944 + 64 * i + 32)) 6 (36416 + 8 * i)

/-- The `k` fold rounds of a stage whose first is round `b`. -/
@[specialize] def stage (t : T) (b k : UInt64) : T := loop k (fun (t' : T) j => foldRound t' (b + j)) 0 t

/-- Round `i` after the folds: its two terms, its coin. -/
@[inline] def tailRound (t : T) (i : UInt64) : T :=
  coin (exts t 3 0 (34944 + 64 * i) 2) 9 (34944 + 64 * i + 32)

/-- **An opening from its first fold round to its last draw.** Three stages of `k0`, `k1` and `k2` fold rounds with an
    inner root after the first and after the second, the final polynomial's `2 ^ fv + 1` coefficients, `fv` more
    rounds, the nonce, the work draw and `q` query draws. -/
@[specialize] def rounds (t : T) (k0 k1 k2 fv q : UInt64) : T :=
  let t := words (stage t 0 k0) 7 0 34088 6
  let t := words (stage t k0 k1) 7 0 34096 6
  let t := stage t (k0 + k1) k2
  let t := exts t 8 0 0 ((1 <<< fv) + 1)
  let t := loop fv (fun (t' : T) j => tailRound t' (k0 + k1 + k2 + j)) 0 t
  let t := word (words t 10 0 34104 1) 11 34105
  loop q (fun (t' : T) i => word t' 12 (34106 + i)) 0 t

/-- **The replay of an opening of one table**, after the aligned state of its child's prefix verifier. In order:

    | tag | steps |
    |---|---|
    | 0 | the table's 64 lane evaluations |
    | 1, 2 | `eta`, `alpha` |
    | 3, 4, 5, 6 | per fold round: its two terms, its two fold terms, its two coins |
    | 7 | after the first and after the second stage: an inner root, six words |
    | 8 | the final polynomial's coefficients |
    | 3, 9 | per later round: its two terms, its coin |
    | 10, 11, 12 | the nonce (a word), the work draw, the query draws | -/
@[specialize] def run (t : T) (k0 k1 k2 fv q : UInt64) : T :=
  if fits k0 k1 k2 fv q then
    rounds (coin (coin (exts t 0 0 34320 64) 1 34304) 2 34312) k0 k1 k2 fv q
  else fail t

/-- **The replay of one opening of `2 ^ kx` tables** (`1 ≤ kx ≤ 4`), whose stream is in table 0's data segment. Bit
    `i` of `halves` says that table `i`'s data segment is an upper half. In order:

    | tag | steps |
    |---|---|
    | | a new duplex under the caller's context |
    | 13 | each table's 25-word state, from its own segment |
    | | the number of tables; an alignment |
    | 0 | each table's 64 lane evaluations, in its own segment |
    | 1, 2, 14 | `eta`, `alpha`, the coin that batches the tables |
    | 15, 16 | per round over the table index: its two terms, its coin |
    | 3 .. 12 | the rounds of an opening of one table (`rounds`) | -/
@[specialize] def pool (t : T) (kx halves k0 k1 k2 fv q : UInt64) : T :=
  if fits k0 k1 k2 fv q && 1 ≤ kx && kx ≤ 4 then
    let t := loop (1 <<< kx) (fun (t' : T) i => words t' 13 i (34048 - origin halves i) 25) 0 (restart t)
    let t := align (count t (1 <<< kx))
    let t := loop (1 <<< kx) (fun (t' : T) i => exts t' 0 i (34320 - origin halves i) 64) 0 t
    let t := coin (coin (coin t 1 34304) 2 34312) 14 34832
    let t := loop kx (fun (t' : T) j => coin (exts t' 15 0 (34840 + 24 * j) 2) 16 (34840 + 24 * j + 16)) 0 t
    rounds t k0 k1 k2 fv q
  else fail t

end ops

/-- `run` for the replay `cx` from the token `t`. -/
@[export os_run] def runC (cx t k0 k1 k2 fv q : UInt64) : UInt64 :=
  run (T := Tk cx) t k0 k1 k2 fv q

/-- `pool` for the replay `cx` from the token `t`. -/
@[export os_pool] def poolC (cx t kx halves k0 k1 k2 fv q : UInt64) : UInt64 :=
  pool (T := Tk cx) t kx halves k0 k1 k2 fv q

end Dsig.Sheetpan.OpeningSchedC

-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.MemCheck

/-!
# `Dsig.Piop.MemTwist` — Twist's memory (time = position, states from increments) is consistent memory

Twist (Binary Jolt §4.6, [STZ26]) lays a run's memory accesses in one vector in time order: access
`j` is of the key `k_j`, reads `rd_j` and writes `wr_j` (a read writes back what it read). Nothing
records a time: the time of access `j` is its position. The memory is never committed either:
the value of key `k` before access `j` is the virtual state

  `val m0 (ops.take j) k = m0 k ^^^ (XOR over j' < j with k_{j'} = k of inc_{j'})`,
  `inc_{j'} = rd_{j'} ^^^ wr_{j'}`,

the initial memory `m0` plus the increments of the earlier accesses of `k` (a read's increment is
zero). The read-checking sum-check proves `rd_j = val m0 (ops.take j) k_j` for every `j`
(`Reads`), the value-evaluation sum-check reduces the states to the committed increments. With
words in `GF(2)^w` the sums are XORs.

This module states the meaning: those reads make the access vector consistent memory in the sense
of `MemCheck.Valid`, with access `j` at time `t0 + j + 1` (`valid_of_reads`). The initial entries
are `m0` on a list of distinct keys `ks` holding every accessed key, the final entries the state
after the last access on the same keys. Nothing orders the accesses beyond their positions: no
time words, no order rows, no initial or final tokens, which is what Twist saves against the
offline check (`MemCheck.valid_of_checks`, `Dsig.Compiler.SlabMemory`).

A vectorized port (Binary Jolt §2.5, §5.3) reads or writes the `n` words `A, A + 1, ..., A + n - 1`
in one cycle; in this list model they are `n` consecutive accesses of distinct keys, so each reads
the state before the cycle.
-/

namespace Dsig.Piop.MemTwist

open Dsig.Piop.MemCheck

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {K : Type} [DecidableEq K] {w : Nat}

/-- One access of the vector: the key, the word read and the word written. -/
structure TOp (K : Type) (w : Nat) where
  key : K
  rd : BitVec w
  wr : BitVec w
  deriving DecidableEq, Repr

/-- The increment of an access: what it XORs into its key's state. -/
def TOp.inc (o : TOp K w) : BitVec w := o.rd ^^^ o.wr

/-- **The virtual state** of key `k` after the accesses `ops`: the initial word XOR the increments
of `k`'s accesses. -/
def val (m0 : K → BitVec w) (ops : List (TOp K w)) (k : K) : BitVec w :=
  ops.foldl (fun v o => if o.key = k then v ^^^ o.inc else v) (m0 k)

theorem val_nil (m0 : K → BitVec w) (k : K) : val m0 [] k = m0 k := rfl

theorem val_snoc (m0 : K → BitVec w) (pre : List (TOp K w)) (o : TOp K w) (k : K) :
    val m0 (pre ++ [o]) k = if o.key = k then val m0 pre k ^^^ o.inc else val m0 pre k := by
  simp [val, List.foldl_append]

/-- **Twist's read check**: after the accesses `pre`, each access of `rest` reads its key's state. -/
def Reads (m0 : K → BitVec w) : List (TOp K w) → List (TOp K w) → Prop
  | _, [] => True
  | pre, o :: t => o.rd = val m0 pre o.key ∧ Reads m0 (pre ++ [o]) t

/-- The accesses of the vector as `MemCheck` accesses, access `j` of `ops` at time `t0 + j + 1`;
`src` is the checker word of the offline check, which `Valid` does not read. -/
def accs : Nat → List (TOp K w) → List (Access K (BitVec w))
  | _, [] => []
  | t0, o :: t => ⟨o.key, t0 + 1, 0, o.rd, o.wr⟩ :: accs (t0 + 1) t

theorem time_accs : ∀ (t0 : Nat) (ops : List (TOp K w)), ∀ a ∈ accs t0 ops, t0 < a.time
  | _, [], _, h => by simp [accs] at h
  | t0, o :: t, a, h => by
    simp only [accs, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.lt_succ_self t0
    · exact Nat.lt_trans (Nat.lt_succ_self t0) (time_accs (t0 + 1) t a h)

/-- **One key's chain.** After `pre`, the accesses of `k` in `rest` (at times above `t0`) read and
write one chain from `k`'s state to its state after `rest`, from any earlier time `b`. -/
theorem chain (m0 : K → BitVec w) (k : K) : ∀ (rest pre : List (TOp K w)) (t0 b : Nat), b ≤ t0 →
    Reads m0 pre rest →
    VChain (some (val m0 pre k)) b ((accs t0 rest).filter (·.key = k)) (some (val m0 (pre ++ rest) k))
  | [], pre, _, _, _, _ => by simp [accs, VChain]
  | o :: t, pre, t0, b, hb, ⟨hrd, hrest⟩ => by
    have ih := chain m0 k t (pre ++ [o]) (t0 + 1)
    rw [List.append_assoc, List.singleton_append] at ih
    simp only [accs, List.filter_cons]
    by_cases hk : o.key = k
    · subst hk
      simp only [decide_true, ↓reduceIte]
      have hw : val m0 (pre ++ [o]) o.key = o.wr := by
        rw [val_snoc, ite_eq_left rfl, ← hrd, TOp.inc, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      refine ⟨by rw [hrd], Nat.lt_of_le_of_lt hb (Nat.lt_succ_self t0), ?_⟩
      have := ih (t0 + 1) (Nat.le_refl _) hrest
      rwa [hw] at this
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
      have := ih b (Nat.le_succ_of_le hb) hrest
      rwa [val_snoc, ite_eq_right hk] at this

/-- The entries of `f` on the keys `ks`. -/
def entries (ks : List K) (f : K → BitVec w) : List (K × BitVec w) := ks.map fun k => (k, f k)

theorem lookup_entries (ks : List K) (f : K → BitVec w) (k : K) :
    lookup (entries ks f) k = if k ∈ ks then some (f k) else none := by
  induction ks with
  | nil => simp [entries, lookup]
  | cons x ks ih =>
    simp only [entries, lookup, List.map_cons, List.find?_cons] at ih ⊢
    by_cases hx : x = k
    · subst hx; simp
    · simp only [hx, decide_false, ↓reduceIte, List.mem_cons, false_or]
      simpa [Ne.symm hx] using ih

/-- **Twist's reads are consistent memory.** If every access of the vector `ops` reads its key's
virtual state (`Reads m0 [] ops`, what Twist's read-checking and value-evaluation sum-checks
prove), and the keys `ks` hold every accessed key, then with access `j` at time `t0 + j + 1` the
accesses are `MemCheck.Valid` from the initial memory `m0` on `ks` to the final state on `ks`.
Who discharges the hypotheses: `hreads` the Twist sum-checks; `hks` the layout (the dense RAM's
keys are all its words). -/
theorem valid_of_reads (m0 : K → BitVec w) (ops : List (TOp K w)) (ks : List K) (t0 : Nat)
    (hreads : Reads m0 [] ops) (hks : ∀ o ∈ ops, o.key ∈ ks) :
    Valid (entries ks m0) (accs t0 ops) (entries ks (val m0 ops)) := by
  intro k
  refine ⟨accOf (accs t0 ops) k, List.Perm.refl _, ?_⟩
  rw [lookup_entries, lookup_entries]
  by_cases hk : k ∈ ks
  · simp only [hk, ↓reduceIte]
    simpa [accOf, val_nil] using chain m0 k ops [] t0 0 (Nat.zero_le _) hreads
  · simp only [hk, ↓reduceIte]
    have : accOf (accs t0 ops) k = [] := by
      refine List.filter_eq_nil_iff.2 fun a ha => ?_
      simp only [decide_eq_true_eq]
      intro hak
      have key_mem : ∀ (t : Nat) (l : List (TOp K w)), (∀ o ∈ l, o.key ∈ ks) → ∀ a ∈ accs t l, a.key ∈ ks := by
        intro t l hl
        induction l generalizing t with
        | nil => simp [accs]
        | cons o l ih =>
          intro a ha
          simp only [accs, List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact hl o (List.mem_cons_self ..)
          · exact ih (t + 1) (fun o' ho' => hl o' (List.mem_cons_of_mem _ ho')) a ha
      exact hk (hak ▸ key_mem t0 ops hks a ha)
    rw [this]
    rfl

end Dsig.Piop.MemTwist

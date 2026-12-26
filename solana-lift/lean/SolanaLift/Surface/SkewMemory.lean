-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SkewLoop

/-!
# The Surface memory handover as Twist reads and increments

Each region sees a dense window of state words. Its stores are combined
within the region by the Surface slab compiler. At the boundary the old and
new values of cell j make one Twist operation at index j. An unchanged cell
is a read with a zero increment.

`Rows` checks the regions independently. There is no equality premise between
the output words of one region and the input words of the next. The single
chronological `MemTwist.Reads` check suffices to recover those equalities.
The direct VirtualMosaic implementation may therefore forward these words
on the continuation with exactly the same observable memory.
-/
namespace SolanaLift.Surface.Skew.Memory

open Dsig.Piop Dsig.Piop.MemTwist Dsig.Compiler.SkewMosaic Dsig.Compiler.SkewLoop
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

abbrev Ops := List (TOp Nat 64)

def window : Nat → Words → Words → Ops
  | j, a :: x, b :: y => ⟨j, a, b⟩ :: window (j+1) x y
  | _, _, _ => []

def Shows (m : Lane) (pre : Ops) (j : Nat) (x : Words) : Prop :=
  ∀ i, ∀ h : i < x.length, MemTwist.val m pre (j+i) = x[i]

variable {m : Lane} {pre : Ops} {j : Nat} {x y : Words}

private theorem shows_cons {a : Word} :
    Shows m pre j (a :: x) ↔ MemTwist.val m pre j = a ∧ Shows m pre (j+1) x := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi => ?_⟩
    rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact h (i+1) (by simpa using hi)
  · rintro ⟨h, t⟩ (_|i) hi
    · exact h
    · have e := t i (by simpa using hi)
      rw [Nat.add_assoc, Nat.add_comm 1 i] at e
      exact e

private theorem shows_unique (a : Shows m pre j x) (b : Shows m pre j y)
    (h : x.length = y.length) : x = y :=
  List.ext_getElem h fun i hi hi' => (a i hi).symm.trans (b i hi')

private theorem outside (m : Lane) (pre : Ops) (x y : Words) {k : Nat} (h : k < j) :
    MemTwist.val m (pre ++ window j x y) k = MemTwist.val m pre k := by
  induction x generalizing pre j y with
  | nil => simp [window]
  | cons a x ih =>
    cases y with
    | nil => simp [window]
    | cons b y =>
      rw [window, ← List.singleton_append, ← List.append_assoc, ih _ _ (by omega),
        val_snoc, ite_eq_right (Nat.ne_of_gt h)]

private theorem window_reads (m : Lane) (pre : Ops) (j : Nat)
    (h : x.length = y.length) : MemTwist.Reads m pre (window j x y) ↔ Shows m pre j x := by
  induction x generalizing pre y j with
  | nil => simp [window, MemTwist.Reads, Shows]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      rw [window, MemTwist.Reads, shows_cons, ih _ _ (by simpa using h)]
      refine and_congr eq_comm ?_
      unfold Shows
      simp [val_snoc, show ∀ i, j ≠ j + 1 + i from fun i => by omega]

private theorem window_writes (h : x.length = y.length) (r : MemTwist.Reads m pre (window j x y)) :
    Shows m (pre ++ window j x y) j y := by
  induction x generalizing pre y j with
  | nil => cases y <;> simp_all [Shows]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      rw [window, MemTwist.Reads] at r
      rw [window, ← List.singleton_append, ← List.append_assoc, shows_cons]
      refine ⟨?_, ih (by simpa using h) r.2⟩
      rw [outside _ _ _ _ (by omega), val_snoc, ite_eq_left rfl]
      have hr : a = MemTwist.val m pre j := r.1
      simp [TOp.inc, hr, ← BitVec.xor_assoc]

private theorem reads_append (m : Lane) (pre a b : Ops) :
    MemTwist.Reads m pre (a ++ b) ↔ MemTwist.Reads m pre a ∧ MemTwist.Reads m (pre ++ a) b := by
  induction a generalizing pre with
  | nil => simp [MemTwist.Reads]
  | cons o a ih => simp only [List.cons_append, MemTwist.Reads, ih, List.append_assoc,
      List.nil_append, and_assoc]

/-- One local witness. Its memory is wholly private to this region. -/
def Edge (B : SkewMosaicBook) (t : Tier) (x y : Words) : Prop :=
  let src : Word := if t = .fast then 0 else 1
  let dst : Word := if t = .fallback then 2 else 1
  ∃ eff, Step B t (point src 0 x) (point dst 1 y) eff

inductive Rows (n : Nat) (B : SkewMosaicBook) : List Tier → Ops → Prop where
  | nil : Rows n B [] []
  | cons {t ts x y ops} : x.length = n → y.length = n → Edge B t x y →
      Rows n B ts ops → Rows n B (t :: ts) (window 0 x y ++ ops)

/-- A checked suffix after an arbitrary prefix of operations. -/
def Checked (n : Nat) (B : SkewMosaicBook) (m : Lane) (pre : Ops) (ts : List Tier) (y : Words) :=
  ∃ ops, Rows n B ts ops ∧ MemTwist.Reads m pre ops ∧ Shows m (pre ++ ops) 0 y

def TwistSat (B : SkewMosaicBook) (n k : Nat) (x y : Words) : Prop :=
  x.length = n ∧ y.length = n ∧
    Checked n B (fun i => x.getD i 0) [] (.fast :: (List.replicate k .base ++ [.fallback])) y

variable {n k : Nat} {B : SkewMosaicBook} {i b e : SlabCircuit}

private theorem checked_cons (hx : x.length = n) (s : Shows m pre 0 x)
    (t : Tier) (ts : List Tier) :
    Checked n B m pre (t :: ts) y ↔ ∃ u, u.length = n ∧ Edge B t x u ∧
      Shows m (pre ++ window 0 x u) 0 u ∧ Checked n B m (pre ++ window 0 x u) ts y := by
  constructor
  · rintro ⟨_, rows, h, f⟩
    cases rows with
    | @cons _ _ a u ops ha hu edge tail =>
      rw [reads_append] at h
      rw [← List.append_assoc] at f
      have eq := ha.trans hu.symm
      have := (window_reads m pre 0 eq).mp h.1
      obtain rfl := shows_unique s this (hx.trans ha.symm)
      exact ⟨u, hu, edge, window_writes eq h.1, ops, tail, h.2, f⟩
  · rintro ⟨u, hu, edge, _, ops, tail, h, f⟩
    exact ⟨_, .cons hx hu edge tail,
      (reads_append _ _ _ _).mpr ⟨(window_reads _ _ _ (hx.trans hu.symm)).mpr s, h⟩,
      by rwa [← List.append_assoc]⟩

private theorem edge_iff (hi : i.WF) (hb : b.WF) (he : e.WF) (t : Tier) :
    Edge (book n i b e) t x y ↔
      Accepts n (match t with | .fast => i | .base => b | .fallback => e) x y := by
  have edge {c : SlabCircuit} {a d : Nat} {t : Tier}
      (h : (book n i b e).atTier t = [Dsig.Compiler.SkewLoop.frame n c a d])
      (hc : c.WF) (ha : a < 3) (hd : d < 3) :
      (∃ eff, Step (book n i b e) t (point (BitVec.ofNat 64 a) 0 x)
        (point (BitVec.ofNat 64 d) 1 y) eff) ↔ Accepts n c x y := by
    constructor
    · rintro ⟨_, r, hr, w, hw, hx, hy, _⟩
      rw [h, List.mem_singleton] at hr
      subst r
      exact ((frame_iff hc ha hd).mp ⟨w, hw, hx, hy⟩).2.2.2
    · intro hs
      obtain ⟨w, hw, hx, hy⟩ := (frame_iff (n := n) (t := 0) (u := 1) hc ha hd).mpr
        ⟨rfl, rfl, by decide, hs⟩
      exact ⟨_, _, by rw [h]; exact List.mem_singleton_self _, w, hw, hx, hy, rfl⟩
  cases t with
  | fast => exact edge (a := 0) (d := 1) (t := .fast) rfl hi (by decide) (by decide)
  | base => exact edge (a := 1) (d := 1) (t := .base) rfl hb (by decide) (by decide)
  | fallback => exact edge (a := 1) (d := 2) (t := .fallback) rfl he (by decide) (by decide)

private theorem checked_walk (hi : i.WF) (hb : b.WF) (he : e.WF)
    (hx : x.length = n) (hy : y.length = n) (s : Shows m pre 0 x) (k : Nat) :
    Checked n (book n i b e) m pre (List.replicate k .base ++ [.fallback]) y ↔
      Walk n b e k x y := by
  induction k generalizing pre x with
  | zero =>
    change Checked n _ m pre [.fallback] y ↔ _
    rw [checked_cons hx s]
    constructor
    · rintro ⟨u, hu, edge, su, _, rows, _, sy⟩
      cases rows
      rw [List.append_nil] at sy
      obtain rfl := shows_unique su sy (hu.trans hy.symm)
      exact .stop ((edge_iff hi hb he .fallback).mp edge)
    · intro h
      cases h with
      | stop h =>
        have su := window_writes (hx.trans hy.symm)
          ((window_reads m pre 0 (hx.trans hy.symm)).mpr s)
        exact ⟨y, hy, (edge_iff hi hb he .fallback).mpr h, su, [], .nil, trivial, by rwa [List.append_nil]⟩
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, checked_cons hx s]
    constructor
    · rintro ⟨u, hu, edge, su, tail⟩
      exact .more ((edge_iff hi hb he .base).mp edge) ((ih hu su).mp tail)
    · intro h
      cases h with
      | @more _ _ u _ edge tail =>
        have hu := edge.2.1
        have su := window_writes (hx.trans hu.symm)
          ((window_reads m pre 0 (hx.trans hu.symm)).mpr s)
        exact ⟨u, hu, (edge_iff hi hb he .base).mpr edge, su, (ih hu su).mpr tail⟩

/-- Matching the full tuple and checking memory by its XOR increments agree.
No initial or final memory is guessed by the prover. -/
theorem twist_iff_sat (hi : i.WF) (hb : b.WF) (he : e.WF) (hx : x.length = n)
    (hy : y.length = n) (k : Nat) :
    TwistSat (book n i b e) n k x y ↔ Sat (book n i b e) k x y := by
  have s : Shows (fun j => x.getD j 0) [] 0 x := by
    intro j hj
    simp [val_nil, hj]
  rw [TwistSat, and_iff_right hx, and_iff_right hy]
  rw [checked_cons hx s, sat_iff hi hb he]
  constructor
  · rintro ⟨u, hu, edge, su, tail⟩
    exact ⟨u, (edge_iff hi hb he .fast).mp edge, (checked_walk hi hb he hu hy su k).mp tail⟩
  · rintro ⟨u, edge, tail⟩
    have hu := edge.2.1
    have su := window_writes (hx.trans hu.symm)
      ((window_reads _ _ _ (hx.trans hu.symm)).mpr s)
    exact ⟨u, hu, (edge_iff hi hb he .fast).mpr edge, su, (checked_walk hi hb he hu hy su k).mpr tail⟩

private theorem window_shape (j : Nat) (h : x.length = y.length) :
    (window j x y).length = x.length ∧ ∀ o ∈ window j x y, o.key < j + x.length := by
  induction x generalizing j y with
  | nil => simp [window]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      obtain ⟨len, keys⟩ := ih (j+1) (y := y) (by simpa using h)
      rw [window, List.length_cons, List.length_cons, len]
      refine ⟨rfl, fun o ho => ?_⟩
      rcases List.mem_cons.mp ho with rfl | hm
      · simp
      · have := keys o hm
        omega

private theorem shape {ts : List Tier} {ops : Ops} (h : Rows n B ts ops) :
    ops.length = ts.length * n ∧ ∀ o ∈ ops, o.key < n := by
  induction h with
  | nil => simp
  | cons hx hy _ _ ih =>
    obtain ⟨hl, hk⟩ := window_shape 0 (hx.trans hy.symm)
    simp only [Nat.zero_add, hx] at hk hl
    refine ⟨by simp [hl, ih.1, Nat.add_mul, Nat.add_comm], fun o ho => ?_⟩
    exact (List.mem_append.mp ho).elim (hk o) (ih.2 o)

/-- One operation per carried cell per visit, with memory validity on the
entire fixed input region, including cells the body leaves unchanged. -/
theorem TwistSat.valid (h : TwistSat B n k x y) :
    let init := fun j => x.getD j 0
    let keys := List.range n
    ∃ ops : Ops, ops.length = (k+2) * n ∧ Shows init ops 0 y ∧
      MemCheck.Valid (entries keys init) (accs 0 ops) (entries keys (MemTwist.val init ops)) := by
  obtain ⟨_, _, ops, rows, rd, fin⟩ := h
  obtain ⟨len, keys⟩ := shape rows
  exact ⟨ops, by simpa using len, fin, valid_of_reads _ _ _ _ rd fun o ho =>
    List.mem_range.mpr (keys o ho)⟩

#assert_std_axioms twist_iff_sat TwistSat.valid

end SolanaLift.Surface.Skew.Memory

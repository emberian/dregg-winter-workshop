-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SkewFrame

/-!
# One regional key for a loop

The header has two successors. A successful back edge stays at PC 1, and
the final test leaves at PC 2. Both tests are part of their respective
slabs. Entry is PC 0. The continuation includes the complete live state.

`Single` is one ordered SkewMosaic run. Every local clock is a word, so a
single run cannot have 2^64 steps. `Chain` allows consecutive runs on the
same book with the same boundary tuple except for a reset clock. The tier
order still applies across the cut. `sat_iff` covers every finite count,
and `single_iff` eliminates all cuts when the clock fits.
-/
namespace Dsig.Compiler.SkewLoop

open Dsig.Compiler.SkewMosaic Dsig.Compiler.SlabCircuit

set_option autoImplicit false

def book (n : Nat) (entry body exit : SlabCircuit) : SkewMosaicBook :=
  ⟨schema n, [frame n entry 0 1], [frame n body 1 1], frame n exit 1 2⟩

/-- Number of back edges, excluding the exit test. -/
inductive Walk (n : Nat) (body exit : SlabCircuit) : Nat → Words → Words → Prop where
  | stop {x y} : Accepts n exit x y → Walk n body exit 0 x y
  | more {k x y z} : Accepts n body x y → Walk n body exit k y z → Walk n body exit (k+1) x z

/-- Clock resets are allowed only between whole runs. Every data word and
the PC on both sides of a reset must agree. -/
inductive Chain (B : SkewMosaicBook) :
    Tier → Tier → Word → Words → Word → Words → Nat → Prop where
  | segment {i j p x q y t es} :
      Run B i j (point p 0 x) (point q t y) es → Chain B i j p x q y es.length
  | append {i j k m p x q y r z a d} :
      Chain B i j p x q y a → j.rank ≤ k.rank →
      Chain B k m q y r z d → Chain B i m p x r z (a+d)

def Sat (B : SkewMosaicBook) (k : Nat) (x y : Words) : Prop :=
  Chain B .fast .fallback 0 x 2 y (k+2)

def Single (B : SkewMosaicBook) (k : Nat) (x y : Words) : Prop :=
  ∃ es, es.length = k+2 ∧ Run B .fast .fallback
    (point 0 0 x) (point 2 (BitVec.ofNat 64 (k+2)) y) es

/-- A consequence of the deployed clock check, independent of the compiler. -/
theorem run_clock {B : SkewMosaicBook} {i j : Tier} {x y : Words} {es : List Effects}
    (h : Run B i j x y es) : clock B.schema x + es.length ≤ clock B.schema y := by
  induction h with
  | one h =>
    obtain ⟨_, _, _, hw, rfl, rfl, _⟩ := h
    exact hw.advances
  | join _ _ _ l r => rw [List.length_append]; omega

theorem single_clock {B : SkewMosaicBook} {k : Nat} {x y : Words}
    (h : Single B k x y) : k+2 < 2^64 := by
  obtain ⟨es, hl, run⟩ := h
  have le := run_clock run
  have bound : ∀ v, clock B.schema v < 2^64 := fun _ => BitVec.isLt _
  have := bound (point 2 (BitVec.ofNat 64 (k+2)) y)
  omega

variable {n : Nat} {i b e : SlabCircuit} {x y z : Words} {k : Nat}

/-- Remaining program from a PC. The count includes both non-loop regions
when they have yet to execute. -/
private def Rest (n : Nat) (i b e : SlabCircuit) (z : Words) (p : Word) (x : Words) (l : Nat) : Prop :=
  (p = 0 ∧ ∃ k s, l = k+2 ∧ Accepts n i x s ∧ Walk n b e k s z) ∨
  (p = 1 ∧ ∃ k, l = k+1 ∧ Walk n b e k x z) ∨
  (p = 2 ∧ l = 0 ∧ x = z)

private theorem local_step {c : SlabCircuit} {a d : Nat} {p t : Word} {w : Lane}
    (ha : a < 3) (hd : d < 3)
    (hw : Local (schema n) (frame n c a d) w) (hx : point p t x = (frame n c a d).entry.map w) :
    ∃ u y, (frame n c a d).exit.map w = point (BitVec.ofNat 64 d) u y ∧
      p = BitVec.ofNat 64 a ∧ Accepts n c x y := by
  obtain ⟨q, u, y, hy⟩ := frame_carry hx
  obtain ⟨hp, rfl, _, hs⟩ := frame_sound ha hd hw hx hy.symm
  exact ⟨u, y, hy, hp, hs⟩

private theorem step_sound {j : Tier}
    {p t : Word} {out : Words} {eff : Effects}
    (h : Step (book n i b e) j (point p t x) out eff) :
    ∃ q u y, out = point q u y ∧ ∀ l, Rest n i b e z q y l → Rest n i b e z p x (1+l) := by
  obtain ⟨r, hr, w, hw, hx, rfl, _⟩ := h
  cases j <;> simp only [SkewMosaicBook.atTier, book, List.mem_singleton] at hr <;> subst r
  · obtain ⟨u, y, hy, rfl, hs⟩ := local_step (by decide) (by decide) hw hx
    refine ⟨_, u, y, hy, fun l h => ?_⟩
    simp [Rest] at h
    obtain ⟨k, rfl, h⟩ := h
    exact .inl ⟨rfl, k, y, by omega, hs, h⟩
  · obtain ⟨u, y, hy, rfl, hs⟩ := local_step (by decide) (by decide) hw hx
    refine ⟨_, u, y, hy, fun l h => ?_⟩
    simp [Rest] at h
    obtain ⟨k, rfl, h⟩ := h
    exact .inr (.inl ⟨rfl, k+1, by omega, .more hs h⟩)
  · obtain ⟨u, y, hy, rfl, hs⟩ := local_step (by decide) (by decide) hw hx
    refine ⟨_, u, y, hy, fun l h => ?_⟩
    simp [Rest] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr (.inl ⟨rfl, 0, rfl, .stop hs⟩)

/-- Any bracketing of the private run gives the same ordered semantics. -/
private theorem run_sound
    {j m : Tier} {v out : Words} {es : List Effects}
    (h : Run (book n i b e) j m v out es) {p t : Word} (hv : v = point p t x) :
    ∃ q u y, out = point q u y ∧ ∀ l, Rest n i b e z q y l → Rest n i b e z p x (es.length+l) := by
  induction h generalizing p t x with
  | one h => subst_vars; exact step_sound h
  | join _ _ _ a d =>
    obtain ⟨_, _, _, hy, h1⟩ := a hv
    obtain ⟨q, u, y, ho, h2⟩ := d hy
    refine ⟨q, u, y, ho, fun l h => ?_⟩
    rw [List.length_append, Nat.add_assoc]
    exact h1 _ (h2 l h)

private theorem chain_sound
    {j m : Tier} {p q : Word} (h : Chain (book n i b e) j m p x q y k) :
    ∀ l, Rest n i b e z q y l → Rest n i b e z p x (k+l) := by
  induction h with
  | segment h =>
    obtain ⟨_, _, _, eq, hs⟩ := run_sound (z := z) h rfl
    simp only [point, List.cons.injEq] at eq
    obtain ⟨rfl, rfl, _, _, _, rfl⟩ := eq
    exact hs
  | append _ _ _ a d =>
    intro l h
    rw [Nat.add_assoc]
    exact a _ (d l h)

/-- A single run ending at the final PC can be decoded without any
assumption about the unvisited regions, including a zero-trip body. -/
theorem single_sound (h : Single (book n i b e) k x y) :
    ∃ s, Accepts n i x s ∧ Walk n b e k s y := by
  obtain ⟨es, hl, run⟩ := h
  have f := chain_sound (z := y) (.segment run) 0 (.inr (.inr ⟨rfl, rfl, rfl⟩))
  simpa [Rest, hl] using f

private theorem fire {c : SlabCircuit} {a d : Nat} {j : Tier} {t u : Word}
    (hc : c.WF) (ha : a < 3) (hd : d < 3)
    (mem : frame n c a d ∈ (book n i b e).atTier j) (hlt : t.toNat < u.toNat)
    (h : Accepts n c x y) :
    Run (book n i b e) j j (point (BitVec.ofNat 64 a) t x)
      (point (BitVec.ofNat 64 d) u y) [⟨[], [], []⟩] := by
  obtain ⟨w, hw, hx, hy⟩ := (frame_iff hc ha hd).mpr ⟨rfl, rfl, hlt, h⟩
  exact .one ⟨_, mem, w, hw, hx, hy, rfl⟩

private theorem walk_chain (hb : b.WF) (he : e.WF) (h : Walk n b e k x y) :
    ∃ j, Chain (book n i b e) j .fallback 1 x 2 y (k+1) ∧ Tier.base.rank ≤ j.rank := by
  induction h with
  | stop h =>
    exact ⟨.fallback, .segment (fire (a := 1) (d := 2) (u := 1) he (by decide) (by decide)
      (List.mem_singleton_self _) (by decide) h), by decide⟩
  | @more k x y z h _ ih =>
    obtain ⟨j, tail, le⟩ := ih
    refine ⟨.base, ?_, by decide⟩
    rw [show k+1+1 = 1+(k+1) by omega]
    exact .append (.segment (fire (a := 1) (d := 1) (u := 1) hb (by decide) (by decide)
      (j := .base) (List.mem_singleton_self _) (by decide) h)) le tail

theorem sat_iff (hi : i.WF) (hb : b.WF) (he : e.WF) (k : Nat) (x y : Words) :
    Sat (book n i b e) k x y ↔ ∃ s, Accepts n i x s ∧ Walk n b e k s y := by
  constructor
  · intro h
    have f := chain_sound (z := y) h 0 (.inr (.inr ⟨rfl, rfl, rfl⟩))
    simpa [Rest] using f
  · rintro ⟨s, hs, h⟩
    obtain ⟨j, tail, le⟩ := walk_chain (i := i) hb he h
    unfold Sat
    rw [show k+2 = 1+(k+1) by omega]
    exact .append (.segment (fire (a := 0) (d := 1) (u := 1) hi (by decide) (by decide)
      (j := .fast) (List.mem_singleton_self _) (by decide) hs)) (Nat.zero_le _) tail

private theorem tick {r : Nat} (h : r + 1 < 2^64) :
    (BitVec.ofNat 64 r).toNat < (BitVec.ofNat 64 (r+1)).toNat := by
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (show r < 2^64 by omega)]
  omega

private theorem walk_run (hb : b.WF) (he : e.WF) (h : Walk n b e k x y)
    (r : Nat) (hr : r+k+1 < 2^64) :
    ∃ j es, Tier.base.rank ≤ j.rank ∧ es.length = k+1 ∧
      Run (book n i b e) j .fallback (point 1 (BitVec.ofNat 64 r) x)
        (point 2 (BitVec.ofNat 64 (r+k+1)) y) es := by
  induction h generalizing r with
  | stop h =>
    exact ⟨.fallback, _, by decide, rfl,
      fire (a := 1) (d := 2) he (by decide) (by decide) (List.mem_singleton_self _) (tick hr) h⟩
  | @more k x y z h _ ih =>
    obtain ⟨j, es, le, hl, tail⟩ := ih (r+1) (by omega)
    rw [show r + (k+1) + 1 = r+1+k+1 by omega]
    exact ⟨.base, _ ++ es, by decide, by simp [hl],
      .join (fire (a := 1) (d := 1) hb (by decide) (by decide)
        (List.mem_singleton_self _) (tick (by omega)) h) le tail⟩

theorem single_iff (hi : i.WF) (hb : b.WF) (he : e.WF) (k : Nat) (x y : Words)
    (hk : k+2 < 2^64) : Single (book n i b e) k x y ↔ Sat (book n i b e) k x y := by
  constructor
  · rintro ⟨es, hl, run⟩
    unfold Sat
    rw [← hl]
    exact .segment run
  · intro h
    obtain ⟨s, hs, h⟩ := (sat_iff hi hb he _ _ _).mp h
    obtain ⟨j, es, _, hl, tail⟩ := walk_run (i := i) hb he h 1 (by omega)
    rw [show 1+k+1 = k+2 by omega] at tail
    exact ⟨_ ++ es, by simp [hl], .join (fire (a := 0) (d := 1)
      hi (by decide) (by decide) (List.mem_singleton_self _) (by decide) hs) (Nat.zero_le _) tail⟩

#assert_std_axioms run_clock single_clock single_sound sat_iff single_iff

end Dsig.Compiler.SkewLoop

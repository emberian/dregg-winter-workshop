-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedGood
import Dsig.Piop.PointerLinkMirror
import Dsig.Crypto.RmfeBinExt320
import Dsig.Tactics.KernelDecide
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# Vectorized Twist ports with offsets spanning several digits

Binary Jolt §5.3. The same committed indicators `es` serve every word of a port.
`phi` uses the 2×2 matrices of `TwistPorts` at the address point, with the public
offset split across arbitrary chunk widths, low digit first. `overflow` uses
the two linear forms G and P of each of these same chunks at the *last* offset.
`block_iff` proves that this single check protects every word, even for a
non-power-of-two length larger than the low digit's radix.
-/

namespace Dsig.Piop.HotwireCarry

set_option autoImplicit false

open CommRingOps LawfulCommRing
open Dsig.Piop.Twist Dsig.Piop.Twist.Shared
open Dsig.Piop.TwistPorts (chainEntry chainEntry_word)

variable {R : Type} [LawfulCommRing R]

/-- The public displacement, split at the same boundaries as the base. -/
def digits : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | w :: _, l, 0 => l % 2 ^ w
  | w :: ws, l, i + 1 => digits ws (l / 2 ^ w) i

theorem digits_lt : ∀ (ws : List Nat) (l i : Nat), i < ws.length →
    digits ws l i < 2 ^ ws.getD i 0
  | [], _, _, h => absurd h (by simp)
  | w :: _, l, 0, _ => Nat.mod_lt l (Nat.two_pow_pos w)
  | w :: ws, l, i + 1, hi => digits_lt ws (l / 2 ^ w) i (by simpa using hi)

theorem baseOf_digits : ∀ (ws : List Nat) (l : Nat), l < 2 ^ ws.sum → baseOf ws (digits ws l) = l
  | [], l, hl => by simp at hl; exact hl.symm
  | w :: ws, l, hl => by
    have h : l / 2 ^ w < 2 ^ ws.sum := by
      rw [List.sum_cons, Nat.pow_add, Nat.mul_comm] at hl
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).2 hl
    show l % 2 ^ w + 2 ^ w * baseOf ws (digits ws (l / 2 ^ w)) = l
    rw [baseOf_digits _ _ h, Nat.mod_add_div]

/-- Exactly the stored range of every indicator must be one-hot. -/
def Base (ws : List Nat) (es : Nat → Nat → R) (as : Nat → Nat) : Prop :=
  ∀ i, i < ws.length → as i < 2 ^ ws.getD i 0 ∧
    ∀ v, v < 2 ^ ws.getD i 0 → es i v = ind (as i) v

/-- The [0,0] entry of the carry-matrix product. -/
def phi (ws : List Nat) (es : Nat → Nat → R) (l : Nat) (r : List R) : R :=
  chainEntry (digsX ws (digits ws l) es r) 0 0

/-- Lemma 5.4 at an arbitrary field point. A word past the top silently disappears. -/
theorem phi_eq (ws : List Nat) (es : Nat → Nat → R) (as : Nat → Nat) (h : Base ws es as)
    (l : Nat) (hl : l < 2 ^ ws.sum) (r : List R) (hr : r.length = ws.sum) :
    phi ws es l r = if baseOf ws as + l < 2 ^ ws.sum then eqTab r (baseOf ws as + l) else zero := by
  unfold phi
  rw [← mle_chainEntry _ _ _ _ hr]
  have hb : ∀ k, k < 2 ^ r.length → chainEntry (digsB ws (digits ws l) es k) 0 0 =
      if baseOf ws as + l < 2 ^ ws.sum then bitVal (decide (k = baseOf ws as + l)) else zero := by
    intro k hk
    rw [hr] at hk
    have hot := oneHot_psOf (R := R) ws (digits ws l) as k
      (fun i hi => ⟨(h i hi).1, digits_lt _ _ _ hi⟩)
    rw [chain_psOf ws _ _ as k (fun i hi => (h i hi).2), chainEntry_word _ hot,
      base_psOf, offset_psOf, width_psOf, baseOf_digits _ _ hl]
    split
    · rename_i hfit
      rw [digitProd_psOf _ _ _ _ _ hk, Nat.mod_eq_of_lt hfit]
      simp only [eq_comm]
    · rfl
  rw [mle_congr r hb]
  by_cases hf : baseOf ws as + l < 2 ^ ws.sum
  · simp only [ite_eq_left hf]
    exact Shared.mle_ind _ _ (by rwa [hr])
  · simp only [ite_eq_right hf]
    exact mle_const _ _

/-- Generate and propagate are linear functionals of one digit's indicator vector. -/
def generate (w u : Nat) (e : Nat → R) : R :=
  sumTo (fun v => if 2 ^ w ≤ v + u then e v else zero) (2 ^ w)

def propagate (w u : Nat) (e : Nat → R) : R :=
  sumTo (fun v => if v + u + 1 = 2 ^ w then e v else zero) (2 ^ w)

def step (w u : Nat) (e : Nat → R) (k : R) : R :=
  add (generate w u e) (mul (propagate w u e) k)

/-- If the public offset itself exceeds the address space, reject even at base zero. -/
def scan : List Nat → (Nat → Nat → R) → Nat → R → R
  | [], _, l, k => if l = 0 then k else one
  | w :: ws, es, l, k =>
    scan ws (fun i => es (i + 1)) (l / 2 ^ w) (step w (l % 2 ^ w) (es 0) k)

def overflow (ws : List Nat) (es : Nat → Nat → R) (l : Nat) : R :=
  scan ws es l zero

theorem step_eq (w u a c : Nat) (e : Nat → R) (ha : a < 2 ^ w)
    (he : ∀ v, v < 2 ^ w → e v = ind a v) (hc : c ≤ 1) :
    step w u e (if c = 0 then zero else one) =
      if (a + u + c) / 2 ^ w = 0 then zero else one := by
  classical
  unfold step generate propagate
  rw [SInst.sumTo_single_lt _ a _ ha (fun v hv hne => by simp [he v hv, ind, hne]),
      SInst.sumTo_single_lt _ a _ ha (fun v hv hne => by simp [he v hv, ind, hne]),
      he a ha]
  simp only [ind, ↓reduceIte, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos w)]
  by_cases hg : 2 ^ w ≤ a + u
  · rw [ite_eq_left hg, ite_eq_right (show a + u + 1 ≠ 2 ^ w by omega),
      ite_eq_right (show ¬ a + u + c < 2 ^ w by omega), zero_mul, add_zero]
  · rw [ite_eq_right hg, zero_add]
    by_cases hp : a + u + 1 = 2 ^ w
    · simp only [ite_eq_left hp, one_mul, show c = 0 ↔ a + u + c < 2 ^ w by omega]
    · rw [ite_eq_right hp, zero_mul, ite_eq_left (show a + u + c < 2 ^ w by omega)]

theorem scan_eq : ∀ (ws : List Nat) (es : Nat → Nat → R) (as : Nat → Nat), Base ws es as →
    ∀ l c : Nat, c ≤ 1 → scan ws es l (if c = 0 then zero else one) =
      if baseOf ws as + l + c < 2 ^ ws.sum then zero else one
  | [], _, _, _, l, c, _ => by
    by_cases hl : l = 0 <;> simp [scan, baseOf, hl, Nat.lt_one_iff]
  | w :: ws, es, as, h, l, c, hc => by
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    have ht : Base ws (fun i => es (i + 1)) (fun i => as (i + 1)) :=
      fun i hi => h (i + 1) (by simpa using hi)
    have hp := Nat.two_pow_pos w
    have hcarry : (as 0 + l % 2 ^ w + c) / 2 ^ w ≤ 1 := by
      have hm := Nat.mod_lt l hp
      have : (as 0 + l % 2 ^ w + c) / 2 ^ w < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
      omega
    rw [scan, step_eq _ _ _ _ _ h0.1 h0.2 hc, scan_eq ws _ _ ht _ _ hcarry]
    have hdiv : (baseOf (w :: ws) as + l + c) / 2 ^ w =
        baseOf ws (fun i => as (i + 1)) + l / 2 ^ w + (as 0 + l % 2 ^ w + c) / 2 ^ w := by
      have heq : baseOf (w :: ws) as + l + c =
          as 0 + l % 2 ^ w + c + 2 ^ w * (baseOf ws (fun i => as (i + 1)) + l / 2 ^ w) := by
        rw [baseOf, Nat.mul_add]
        have := Nat.mod_add_div l (2 ^ w)
        omega
      rw [heq, Nat.add_mul_div_left _ _ hp, Nat.add_comm]
    rw [← hdiv, List.sum_cons, Nat.pow_add, Nat.mul_comm (2 ^ w)]
    simp only [Nat.div_lt_iff_lt_mul hp]

/-- The overflow test is independent of the RAM evaluation point. -/
theorem overflow_eq (ws : List Nat) (es : Nat → Nat → R) (as : Nat → Nat) (h : Base ws es as)
    (l : Nat) : overflow ws es l = if baseOf ws as + l < 2 ^ ws.sum then zero else one := by
  exact scan_eq ws es as h l 0 (by decide)

/-- One base and one final carry check cover all active offsets. -/
theorem block_iff (hne : (one : R) ≠ zero) (ws : List Nat) (es : Nat → Nat → R) (as : Nat → Nat)
    (h : Base ws es as) (n : Nat) (r : List R) (hr : r.length = ws.sum) :
    overflow ws es (n - 1) = zero ↔
      ∀ l, l < n → baseOf ws as + l < 2 ^ ws.sum ∧ phi ws es l r = eqTab r (baseOf ws as + l) := by
  rw [overflow_eq _ _ _ h]
  constructor
  · intro ho l hl
    have hf : baseOf ws as + l < 2 ^ ws.sum := by split at ho <;> first | omega | contradiction
    exact ⟨hf, (phi_eq _ _ _ h l (by omega) r hr).trans (ite_eq_left hf)⟩
  · intro hw
    apply ite_eq_left
    by_cases hn : n = 0
    · subst n
      exact baseOf_lt ws as (fun i hi => (h i hi).1)
    · exact (hw _ (show n - 1 < n by omega)).1

/-- Extract the digits from the one-hot statement produced by the batched mirror check. -/
theorem exists_base (ws : List Nat) (es : Nat → Nat → R)
    (h : ∀ i, i < ws.length → PointerLink.OneHot (es i) (ws.getD i 0)) :
    ∃ as, Base ws es as := by
  refine ⟨fun i => if hi : i < ws.length then Classical.choose (h i hi) else 0, ?_⟩
  intro i hi
  simp only [dite_eq_left hi]
  obtain ⟨ha, he⟩ := Classical.choose_spec (h i hi)
  refine ⟨ha, fun v hv => ?_⟩
  rw [he v hv]
  by_cases hv' : v = Classical.choose (h i hi) <;> simp [PointerLink.ind, bitVal, ind, hv']

/-- The mirror identities and one last-offset check certify one base for the whole port.
    The three-point grid witnesses polynomial identity. The RAM point remains arbitrary. -/
theorem mirror_block {F : Type} [LawfulIntegralDomain F] (h2 : Char2 F)
    (g : F) (hg0 : g ≠ zero) (hg1 : g ≠ one) (ws : List Nat) (es : Nat → Nat → F)
    (h : ∀ i, i < ws.length → ∀ c ∈ tuples [zero, one, g] (ws.getD i 0),
      PointerLink.mirrorDefect (es i) c = zero)
    (n : Nat) (ho : overflow ws es (n - 1) = zero) :
    ∃ as, Base ws es as ∧ ∀ r : List F, r.length = ws.sum →
      ∀ l, l < n → baseOf ws as + l < 2 ^ ws.sum ∧ phi ws es l r = eqTab r (baseOf ws as + l) := by
  obtain ⟨as, ha⟩ := exists_base ws es (fun i hi =>
    (PointerLink.mirror_identity_iff h2 g hg0 hg1 _ _).mpr (h i hi))
  exact ⟨as, ha, fun r hr =>
    (block_iff (Ne.symm LawfulIntegralDomain.zero_ne_one) ws es as ha n r hr).mp ho⟩

section Tests

open Dsig.Crypto.RmfeBinExt320

private def row (ws : List Nat) (a : Nat) (i : Nat) : Nat → F2_5 := ind (digits ws a i)

/-- Figure 14, the last word of the three-word block at 6 is word 8. -/
#tooth tooth_crossing :
    overflow [2, 2] (row [2, 2] 6) 2 = zero ∧
    phi [2, 2] (row [2, 2] 6) 2 [zero, zero, zero, one] = one := by kernel_decide

/-- A two-word access at 7 propagates the carry through an entire middle digit. -/
#tooth tooth_straddling :
    phi [1, 2, 1] (row [1, 2, 1] 7) 1 [zero, zero, zero, one] = one ∧
    overflow [1, 2, 1] (row [1, 2, 1] 7) 1 = zero := by kernel_decide

/-- A displacement exceeding the entire space must never be truncated to its low digits. -/
#tooth tooth_oversize : overflow [2, 2] (row [2, 2] 0) 16 ≠ zero := by kernel_decide

/-- At 14 the last word vanishes at the wrapped address, but G/P rejects the block. -/
#tooth tooth_overflow :
    phi [2, 2] (row [2, 2] 14) 2 [zero, zero, zero, zero] = zero ∧
    overflow [2, 2] (row [2, 2] 14) 2 ≠ zero := by kernel_decide

/-- The public offset 24 of a Keccak state spans multiple radix-four chunks. -/
#tooth tooth_keccak :
    overflow [2, 2, 2] (row [2, 2, 2] 39) 24 = zero ∧
    overflow [2, 2, 2] (row [2, 2, 2] 40) 24 ≠ zero := by kernel_decide

end Tests

#assert_std_axioms phi_eq step_eq scan_eq overflow_eq block_iff exists_base mirror_block
  tooth_crossing tooth_straddling tooth_oversize tooth_overflow tooth_keccak

end Dsig.Piop.HotwireCarry

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Word256

/-!
# Multiplication and division of multi-limb values

Gadgets on little-endian limb lists (`linsVal`), built on the slab multiplier: one
`SlabMul64Row` is `a * b = lo + 2^64 hi` for two 64-bit limbs.

* `mulLimbW a b` — one multiplication row and its two fresh words.
* `mulScalarW as b` — `A * b` exactly, `n + 1` limbs: `n` multiplication rows and one carry chain
  over `n` limbs (`2 n` AND rows).
* `mulW as bs` — `A * B` exactly, `n + m` limbs: `n m` multiplication rows.
* `mulLoW k as bs` — `A * B mod 2^(64 k)`, `k` limbs: for `k = n = m = 4`, 10 multiplication
  rows (the products below the cut) instead of 16.
* `divModW as bs` — the quotient and remainder as witness limbs (advice), checked by
  `Q * B + R = A` over the full product width and `R < B`. A zero divisor gives `Q = 0` and
  `R = 0` (the EVM's `DIV`, `MOD`, `ADDMOD`, `MULMOD` at zero), forced by the rows: the dividend
  is masked to `0` and the quotient limbs are masked to `0` when `B = 0`.

`divMod_witness` is what the witness generator supplies to `divModW`: for every dividend and
divisor, the EVM's own quotient and remainder fit the limbs and satisfy the relation the rows
check. Every other word of these gadgets is a function of earlier words (a product's low and
high halves, a carry chain's carries and sums, a mask).
-/

namespace PanZk.Zkvm.Word256

open Dsig.Compiler.SlabCircuit
open Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabDsl

set_option autoImplicit false

/-! ## Limb values -/

/-- `n` zero limbs. -/
def zeros (n : Nat) : List SlabLin := List.replicate n SlabLin.zero

@[simp] theorem zeros_length (n : Nat) : (zeros n).length = n := by simp [zeros]

theorem linsVal_zeros (w : Nat → BitVec 64) : ∀ n, linsVal w (zeros n) = 0
  | 0 => rfl
  | n + 1 => by
    show (SlabLin.zero.eval w).toNat + 2 ^ 64 * linsVal w (zeros n) = 0
    rw [linsVal_zeros w n, eval_zero]; rfl

theorem pow64_succ (n : Nat) : 2 ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by
  rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

theorem linsVal_append (w : Nat → BitVec 64) : ∀ xs ys : List SlabLin,
    linsVal w (xs ++ ys) = linsVal w xs + 2 ^ (64 * xs.length) * linsVal w ys
  | [], ys => by simp [linsVal]
  | x :: xs, ys => by
    show (x.eval w).toNat + 2 ^ 64 * linsVal w (xs ++ ys) =
      ((x.eval w).toNat + 2 ^ 64 * linsVal w xs) + 2 ^ (64 * (xs.length + 1)) * linsVal w ys
    rw [linsVal_append w xs ys, pow64_succ, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem linsVal_append_zeros (w : Nat → BitVec 64) (xs : List SlabLin) (n : Nat) :
    linsVal w (xs ++ zeros n) = linsVal w xs := by
  rw [linsVal_append, linsVal_zeros, Nat.mul_zero, Nat.add_zero]

/-- `(x + 2^64 y) mod (2^64 M) = x + 2^64 (y mod M)` for a limb `x`. -/
theorem mod_split {x y M : Nat} (hx : x < 2 ^ 64) (hM : 0 < M) :
    (x + 2 ^ 64 * y) % (2 ^ 64 * M) = x + 2 ^ 64 * (y % M) := by
  have hy := Nat.div_add_mod y M
  have hr := Nat.mod_lt y hM
  have hlt : x + 2 ^ 64 * (y % M) < 2 ^ 64 * M := by
    have : 2 ^ 64 * (y % M + 1) ≤ 2 ^ 64 * M := Nat.mul_le_mul_left _ hr
    rw [Nat.mul_succ] at this; omega
  have he : x + 2 ^ 64 * y = (x + 2 ^ 64 * (y % M)) + (2 ^ 64 * M) * (y / M) := by
    conv => lhs; rw [← hy]
    rw [Nat.mul_add, Nat.mul_assoc]; omega
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem linsVal_take (w : Nat → BitVec 64) : ∀ (xs : List SlabLin) (k : Nat),
    linsVal w (xs.take k) = linsVal w xs % 2 ^ (64 * k)
  | xs, 0 => by simp [linsVal, Nat.mod_one]
  | [], k + 1 => by simp [linsVal]
  | x :: xs, k + 1 => by
    show (x.eval w).toNat + 2 ^ 64 * linsVal w (xs.take k) = _
    rw [linsVal_take w xs k, pow64_succ]
    show _ = ((x.eval w).toNat + 2 ^ 64 * linsVal w xs) % (2 ^ 64 * 2 ^ (64 * k))
    rw [mod_split (x.eval w).isLt (Nat.two_pow_pos _)]

/-- A carry chain whose sum fits its width has no carry out. -/
theorem exact_of_carry {S X P c : Nat} (hc : c ≤ 1) (h : S + P * c = X) (hX : X < P) :
    S = X ∧ c = 0 := by
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · simp at h; exact ⟨h, rfl⟩
  · simp at h; omega

theorem lt_mul_pow {A B m n : Nat} (hA : A < 2 ^ (64 * m)) (hB : B < 2 ^ (64 * n)) :
    A * B < 2 ^ (64 * (m + n)) := by
  rw [Nat.mul_add, Nat.pow_add]
  exact Nat.mul_lt_mul'' hA hB

/-- The arithmetic of a product split as a low limb and a carry chain over the rest: when the
whole product is below `2^64 P`, the chain over `P` has no carry out and the limbs are exact. -/
theorem split_exact {x Y S P c T : Nat} (hx : x < 2 ^ 64) (hc : c ≤ 1)
    (hT : T < 2 ^ 64 * P) (hv : x + 2 ^ 64 * Y = T) (hsum : S + P * c = Y) :
    x + 2 ^ 64 * S = T := by
  have hY : Y < P := by
    have : 2 ^ 64 * Y < 2 ^ 64 * P := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨hS, _⟩ := exact_of_carry hc hsum hY
  rw [hS, hv]

/-! ## One multiplication row -/

/-- `a * b = lo + 2^64 hi`: one multiplication row, two fresh words; none when a factor is the
constant zero. -/
def mulLimbW (a b : SlabLin) : SlabM (SlabLin × SlabLin) :=
  if a = SlabLin.zero ∨ b = SlabLin.zero then pure (SlabLin.zero, SlabLin.zero)
  else do
    let lo ← allocPrivWord
    let hi ← allocPrivWord
    emitMulRow ⟨a, b, lo.lin, hi.lin⟩
    return (lo.lin, hi.lin)

@[simp] theorem mulLimbW_pubIoRev (a b : SlabLin) (s : SlabSt) :
    ((mulLimbW a b).run s).2.pubIoRev = s.pubIoRev := by
  unfold mulLimbW; split <;> rfl

theorem mulLimbW_sound (w : Nat → BitVec 64) (a b : SlabLin) :
    SlabSound w (mulLimbW a b) (fun r => (a.eval w).toNat * (b.eval w).toNat =
      (r.1.eval w).toNat + 2 ^ 64 * (r.2.eval w).toNat) := by
  unfold mulLimbW
  split
  · next h =>
    apply SlabSound.pure
    rcases h with rfl | rfl <;> simp [eval_zero]
  · apply (allocPrivWord_sound w).step; intro lo _
    apply (allocPrivWord_sound w).step; intro hi _
    apply (emitMulRow_sound w _).step; intro _ h
    exact SlabSound.pure w _ h

/-- `addChainW`, without rows when one side is constant zero limbs and there is no carry in. -/
def addChainZ (as bs : List SlabLin) (cin : SlabLin) : SlabM (List SlabLin × SlabLin) :=
  if cin = SlabLin.zero ∧ bs.all (· = SlabLin.zero) then pure (as, SlabLin.zero)
  else if cin = SlabLin.zero ∧ as.all (· = SlabLin.zero) then pure (bs, SlabLin.zero)
  else addChainW as bs cin

@[simp] theorem addChainZ_pubIoRev (as bs : List SlabLin) (cin : SlabLin) (s : SlabSt) :
    ((addChainZ as bs cin).run s).2.pubIoRev = s.pubIoRev := by
  unfold addChainZ; split
  · rfl
  · split
    · rfl
    · exact addChainW_pubIoRev as bs cin s

theorem linsVal_of_all_zero (w : Nat → BitVec 64) {xs : List SlabLin}
    (h : xs.all (· = SlabLin.zero) = true) : linsVal w xs = 0 := by
  rw [linsVal_eq_zero]
  intro a ha
  have := List.all_eq_true.mp h a ha
  simp only [decide_eq_true_eq] at this
  rw [this, eval_zero]

theorem addChainZ_sound (w : Nat → BitVec 64) (as bs : List SlabLin) (cin : SlabLin)
    (hl : as.length = bs.length) (hc : CarryBit w cin) :
    SlabSound w (addChainZ as bs cin) (fun r => r.1.length = as.length ∧ CarryBit w r.2 ∧
        linsVal w r.1 + 2 ^ (64 * as.length) * bit0 w r.2 =
          linsVal w as + linsVal w bs + bit0 w cin) := by
  unfold addChainZ
  split
  · next h =>
    obtain ⟨rfl, hb⟩ := h
    exact SlabSound.pure w _ ⟨rfl, carryBit_zero w, by
      rw [bit0_zero, linsVal_of_all_zero w hb]; simp⟩
  · split
    · next h =>
      obtain ⟨rfl, ha⟩ := h
      exact SlabSound.pure w _ ⟨hl.symm, carryBit_zero w, by
        rw [bit0_zero, linsVal_of_all_zero w ha, hl]; simp⟩
    · exact addChainW_sound w as bs cin hl hc

/-- `a * b` for every limb `a` of `as`: the low and high words of each product. -/
def mulRowsW (b : SlabLin) : List SlabLin → SlabM (List (SlabLin × SlabLin))
  | [] => pure []
  | a :: as => do
    let p ← mulLimbW a b
    let r ← mulRowsW b as
    return p :: r

@[simp] theorem mulRowsW_pubIoRev (b : SlabLin) : ∀ (as : List SlabLin) (s : SlabSt),
    ((mulRowsW b as).run s).2.pubIoRev = s.pubIoRev
  | [], _ => rfl
  | a :: as, s => by
    simp only [mulRowsW, SlabM.run_bind, SlabM.run_pure]
    rw [mulRowsW_pubIoRev b as, mulLimbW_pubIoRev]

theorem mulRowsW_sound (w : Nat → BitVec 64) (b : SlabLin) : ∀ as : List SlabLin,
    SlabSound w (mulRowsW b as) (fun r => r.length = as.length ∧
      linsVal w (r.map Prod.fst) + 2 ^ 64 * linsVal w (r.map Prod.snd) =
        linsVal w as * (b.eval w).toNat)
  | [] => SlabSound.pure w _ ⟨rfl, by simp [linsVal]⟩
  | a :: as => by
    unfold mulRowsW
    apply (mulLimbW_sound w a b).step; intro p hp
    apply (mulRowsW_sound w b as).step; intro r ⟨hl, hr⟩
    apply SlabSound.pure
    refine ⟨by simp [hl], ?_⟩
    show ((p.1.eval w).toNat + 2 ^ 64 * linsVal w (r.map Prod.fst)) +
        2 ^ 64 * ((p.2.eval w).toNat + 2 ^ 64 * linsVal w (r.map Prod.snd)) =
      ((a.eval w).toNat + 2 ^ 64 * linsVal w as) * (b.eval w).toNat
    rw [Nat.add_mul, hp, Nat.mul_assoc, ← hr]
    omega

/-! ## A value times one limb -/

/-- `A * b` exactly, as `as.length + 1` limbs. -/
def mulScalarW (as : List SlabLin) (b : SlabLin) : SlabM (List SlabLin) := do
  let ps ← mulRowsW b as
  match ps with
  | [] => return [SlabLin.zero]
  | p :: rest =>
    let r ← addChainZ (rest.map Prod.fst ++ [SlabLin.zero]) (p.2 :: rest.map Prod.snd) SlabLin.zero
    return p.1 :: r.1

@[simp] theorem mulScalarW_pubIoRev (as : List SlabLin) (b : SlabLin) (s : SlabSt) :
    ((mulScalarW as b).run s).2.pubIoRev = s.pubIoRev := by
  simp only [mulScalarW, SlabM.run_bind]
  rw [← mulRowsW_pubIoRev b as s]
  split
  · rfl
  · simp only [SlabM.run_bind, SlabM.run_pure, addChainZ_pubIoRev]

theorem mulScalarW_sound (w : Nat → BitVec 64) (as : List SlabLin) (b : SlabLin) :
    SlabSound w (mulScalarW as b) (fun r => r.length = as.length + 1 ∧
      linsVal w r = linsVal w as * (b.eval w).toNat) := by
  unfold mulScalarW
  apply (mulRowsW_sound w b as).step; intro ps ⟨hl, hv⟩
  cases ps with
  | nil =>
    apply SlabSound.pure
    have : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
    subst this
    refine ⟨rfl, ?_⟩
    show (SlabLin.zero.eval w).toNat + 2 ^ 64 * 0 = 0 * _
    rw [eval_zero]; simp
  | cons p rest =>
    simp only [List.length_cons] at hl
    apply (addChainZ_sound w _ _ SlabLin.zero (by simp) (carryBit_zero w)).step
    intro r ⟨_, _, hsum⟩
    apply SlabSound.pure
    refine ⟨by simp_all, ?_⟩
    have hL : linsVal w (rest.map Prod.fst ++ [SlabLin.zero]) = linsVal w (rest.map Prod.fst) :=
      linsVal_append_zeros w _ 1
    have hn : (rest.map Prod.fst ++ [SlabLin.zero]).length = rest.length + 1 := by simp
    rw [bit0_zero, Nat.add_zero, hL, hn] at hsum
    have hprod : linsVal w as * (b.eval w).toNat < 2 ^ 64 * 2 ^ (64 * (rest.length + 1)) := by
      have := lt_mul_pow (m := as.length) (n := 1) (linsVal_lt w as) (by simpa using (b.eval w).isLt)
      rw [← pow64_succ, hl]; exact this
    have hv' : (p.1.eval w).toNat + 2 ^ 64 * (linsVal w (rest.map Prod.fst) +
        linsVal w (p.2 :: rest.map Prod.snd)) = linsVal w as * (b.eval w).toNat := by
      rw [← hv]
      show _ = (p.1.eval w).toNat + 2 ^ 64 * linsVal w (rest.map Prod.fst) +
        2 ^ 64 * ((p.2.eval w).toNat + 2 ^ 64 * linsVal w (rest.map Prod.snd))
      show (p.1.eval w).toNat + 2 ^ 64 * (linsVal w (rest.map Prod.fst) + ((p.2.eval w).toNat +
        2 ^ 64 * linsVal w (rest.map Prod.snd))) = _
      rw [Nat.mul_add]; omega
    exact split_exact (p.1.eval w).isLt (bit0_le w _) hprod hv' hsum

/-! ## Full products -/

/-- `A * B` exactly, as `as.length + bs.length` limbs (`|as| |bs|` multiplication rows). -/
def mulW (as : List SlabLin) : List SlabLin → SlabM (List SlabLin)
  | [] => pure (zeros as.length)
  | [b] => mulScalarW as b
  | b :: b' :: bs => do
    let p ← mulScalarW as b
    let r ← mulW as (b' :: bs)
    let s ← addChainZ r (p.tail ++ zeros (bs.length + 1)) SlabLin.zero
    return p.headD SlabLin.zero :: s.1

@[simp] theorem mulW_pubIoRev (as : List SlabLin) : ∀ (bs : List SlabLin) (s : SlabSt),
    ((mulW as bs).run s).2.pubIoRev = s.pubIoRev
  | [], _ => rfl
  | [b], s => mulScalarW_pubIoRev as b s
  | b :: b' :: bs, s => by
    simp only [mulW, SlabM.run_bind, SlabM.run_pure, addChainZ_pubIoRev]
    rw [mulW_pubIoRev as (b' :: bs), mulScalarW_pubIoRev]

theorem mulW_sound (w : Nat → BitVec 64) (as : List SlabLin) : ∀ bs : List SlabLin,
    SlabSound w (mulW as bs) (fun r => r.length = as.length + bs.length ∧
      linsVal w r = linsVal w as * linsVal w bs)
  | [] => SlabSound.pure w _ ⟨by simp, by simp [linsVal_zeros, linsVal]⟩
  | [b] => (mulScalarW_sound w as b).weaken fun r ⟨hl, hv⟩ => ⟨by simpa using hl, by
      rw [hv]; show _ = linsVal w as * ((b.eval w).toNat + 2 ^ 64 * 0); simp⟩
  | b :: b' :: bs => by
    unfold mulW
    apply (mulScalarW_sound w as b).step; intro p ⟨hpl, hpv⟩
    apply (mulW_sound w as (b' :: bs)).step; intro r ⟨hrl, hrv⟩
    have hlen : r.length = (p.tail ++ zeros (bs.length + 1)).length := by
      simp [hrl, hpl]
    apply (addChainZ_sound w r _ SlabLin.zero hlen (carryBit_zero w)).step
    intro s ⟨hsl, _, hsum⟩
    apply SlabSound.pure
    rw [bit0_zero, Nat.add_zero, linsVal_append_zeros] at hsum
    refine ⟨by simp [hsl, hrl]; omega, ?_⟩
    -- p = p0 :: ptail
    obtain ⟨p0, pt, rfl⟩ : ∃ p0 pt, p = p0 :: pt := by
      cases p with
      | nil => simp at hpl
      | cons p0 pt => exact ⟨p0, pt, rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hpl
    have hpv' : (p0.eval w).toNat + 2 ^ 64 * linsVal w pt = linsVal w as * (b.eval w).toNat := hpv
    have hm : r.length = as.length + bs.length + 1 := by simp [hrl]; omega
    simp only [List.tail_cons] at hsum
    rw [hm] at hsum
    have hT : linsVal w as * linsVal w (b :: b' :: bs) <
        2 ^ 64 * 2 ^ (64 * (as.length + bs.length + 1)) := by
      have := lt_mul_pow (linsVal_lt w as) (linsVal_lt w (b :: b' :: bs))
      rw [← pow64_succ]
      have e : as.length + (b :: b' :: bs).length = as.length + bs.length + 1 + 1 := by simp; omega
      rwa [e] at this
    have hv : (p0.eval w).toNat + 2 ^ 64 * (linsVal w r + linsVal w pt) =
        linsVal w as * linsVal w (b :: b' :: bs) := by
      rw [show linsVal w as * linsVal w (b :: b' :: bs) = linsVal w as * (b.eval w).toNat +
        2 ^ 64 * (linsVal w as * linsVal w (b' :: bs)) by
          show linsVal w as * ((b.eval w).toNat + 2 ^ 64 * linsVal w (b' :: bs)) = _
          rw [Nat.mul_add, Nat.mul_left_comm], ← hpv', ← hrv, Nat.mul_add]
      omega
    exact split_exact (p0.eval w).isLt (bit0_le w _) hT hv hsum

/-! ## Products modulo a power of two -/

/-- `A * b mod 2^(64 n)` for `n = as.length`: the products and one carry chain over `n - 1`
limbs. -/
def mulScalarLoW (as : List SlabLin) (b : SlabLin) : SlabM (List SlabLin) := do
  let ps ← mulRowsW b as
  match ps with
  | [] => return []
  | p :: rest =>
    let r ← addChainZ (rest.map Prod.fst) ((p.2 :: rest.map Prod.snd).take rest.length) SlabLin.zero
    return p.1 :: r.1

@[simp] theorem mulScalarLoW_pubIoRev (as : List SlabLin) (b : SlabLin) (s : SlabSt) :
    ((mulScalarLoW as b).run s).2.pubIoRev = s.pubIoRev := by
  simp only [mulScalarLoW, SlabM.run_bind]
  rw [← mulRowsW_pubIoRev b as s]
  split
  · rfl
  · simp only [SlabM.run_bind, SlabM.run_pure, addChainZ_pubIoRev]

theorem mulScalarLoW_sound (w : Nat → BitVec 64) (as : List SlabLin) (b : SlabLin) :
    SlabSound w (mulScalarLoW as b) (fun r => r.length = as.length ∧
      linsVal w r = linsVal w as * (b.eval w).toNat % 2 ^ (64 * as.length)) := by
  unfold mulScalarLoW
  apply (mulRowsW_sound w b as).step; intro ps ⟨hl, hv⟩
  cases ps with
  | nil =>
    apply SlabSound.pure
    have : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
    subst this
    exact ⟨rfl, by simp [linsVal]⟩
  | cons p rest =>
    simp only [List.length_cons] at hl
    apply (addChainZ_sound w _ _ SlabLin.zero (by simp) (carryBit_zero w)).step
    intro r ⟨hrl, _, hsum⟩
    apply SlabSound.pure
    refine ⟨by simp [hrl, ← hl], ?_⟩
    simp only [List.length_map] at hsum hrl
    rw [bit0_zero, Nat.add_zero, linsVal_take] at hsum
    have hlt := linsVal_lt w r.1
    rw [hrl] at hlt
    have hS := mod_of_carry hlt (bit0_le w _) hsum
    have hv' : (p.1.eval w).toNat + 2 ^ 64 * (linsVal w (rest.map Prod.fst) +
        linsVal w (p.2 :: rest.map Prod.snd)) = linsVal w as * (b.eval w).toNat := by
      rw [← hv]
      show _ = (p.1.eval w).toNat + 2 ^ 64 * linsVal w (rest.map Prod.fst) +
        2 ^ 64 * ((p.2.eval w).toNat + 2 ^ 64 * linsVal w (rest.map Prod.snd))
      show (p.1.eval w).toNat + 2 ^ 64 * (linsVal w (rest.map Prod.fst) + ((p.2.eval w).toNat +
        2 ^ 64 * linsVal w (rest.map Prod.snd))) = _
      rw [Nat.mul_add]; omega
    show (p.1.eval w).toNat + 2 ^ 64 * linsVal w r.1 = _
    rw [hS, ← hl, pow64_succ, ← hv', mod_split (p.1.eval w).isLt (Nat.two_pow_pos _),
      Nat.add_mod (linsVal w (rest.map Prod.fst)), Nat.mod_mod, ← Nat.add_mod]

/-- `A * B mod 2^(64 k)`, as `k` limbs. Only the products of limbs below the cut get a
multiplication row. -/
def mulLoW (as : List SlabLin) : Nat → List SlabLin → SlabM (List SlabLin)
  | k, [] => pure (zeros k)
  | 0, _ :: _ => pure []
  | k + 1, b :: bs => do
    let p ← mulScalarLoW ((as ++ zeros (k + 1)).take (k + 1)) b
    let r ← mulLoW as k bs
    let s ← addChainZ r ((p.tail ++ zeros k).take k) SlabLin.zero
    return p.headD SlabLin.zero :: s.1

@[simp] theorem mulLoW_pubIoRev (as : List SlabLin) : ∀ (k : Nat) (bs : List SlabLin) (s : SlabSt),
    ((mulLoW as k bs).run s).2.pubIoRev = s.pubIoRev
  | 0, [], _ => rfl
  | _ + 1, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | k + 1, b :: bs, s => by
    simp only [mulLoW, SlabM.run_bind, SlabM.run_pure, addChainZ_pubIoRev]
    rw [mulLoW_pubIoRev as k bs, mulScalarLoW_pubIoRev]

theorem linsVal_take_pad (w : Nat → BitVec 64) (xs : List SlabLin) (k : Nat) :
    linsVal w ((xs ++ zeros k).take k) = linsVal w xs % 2 ^ (64 * k) := by
  rw [linsVal_take, linsVal_append_zeros]

theorem mulLoW_sound (w : Nat → BitVec 64) (as : List SlabLin) : ∀ (k : Nat) (bs : List SlabLin),
    SlabSound w (mulLoW as k bs) (fun r => r.length = k ∧
      linsVal w r = linsVal w as * linsVal w bs % 2 ^ (64 * k))
  | 0, [] => SlabSound.pure w _ ⟨by simp, by simp [linsVal_zeros, linsVal]⟩
  | k + 1, [] => SlabSound.pure w (zeros (k + 1)) ⟨by simp, by simp [linsVal_zeros, linsVal]⟩
  | 0, _ :: _ => SlabSound.pure w _ ⟨rfl, by simp [linsVal, Nat.mod_one]⟩
  | k + 1, b :: bs => by
    unfold mulLoW
    apply (mulScalarLoW_sound w ((as ++ zeros (k + 1)).take (k + 1)) b).step; intro p ⟨hpl, hpv⟩
    apply (mulLoW_sound w as k bs).step; intro r ⟨hrl, hrv⟩
    have hlen : r.length = ((p.tail ++ zeros k).take k).length := by
      simp [hrl]
    apply (addChainZ_sound w r _ SlabLin.zero hlen (carryBit_zero w)).step
    intro s ⟨hsl, hcb, hsum⟩
    apply SlabSound.pure
    rw [bit0_zero, Nat.add_zero, linsVal_take_pad] at hsum
    refine ⟨by simp [hsl, hrl], ?_⟩
    obtain ⟨p0, pt, rfl⟩ : ∃ p0 pt, p = p0 :: pt := by
      cases p with
      | nil => simp at hpl
      | cons p0 pt => exact ⟨p0, pt, rfl⟩
    simp only [List.tail_cons, List.headD_cons] at hsum ⊢
    have hpv' : (p0.eval w).toNat + 2 ^ 64 * linsVal w pt =
        linsVal w as % 2 ^ (64 * (k + 1)) * (b.eval w).toNat % 2 ^ (64 * (k + 1)) := by
      have h1 : ((as ++ zeros (k + 1)).take (k + 1)).length = k + 1 := by simp
      rw [← linsVal_take_pad]; rw [h1] at hpv; exact hpv
    have hsl' : linsVal w s.1 = (linsVal w r + linsVal w pt % 2 ^ (64 * k)) % 2 ^ (64 * k) := by
      rw [hrl] at hsum
      have hlt := linsVal_lt w s.1
      rw [hsl, hrl] at hlt
      exact mod_of_carry hlt (bit0_le w _) hsum
    show (p0.eval w).toNat + 2 ^ 64 * linsVal w s.1 =
      linsVal w as * ((b.eval w).toNat + 2 ^ 64 * linsVal w bs) % 2 ^ (64 * (k + 1))
    rw [hsl', hrv, ← Nat.add_mod, pow64_succ]
    -- RHS: (A b + 2^64 A B) mod 2^64 M = ((A mod 2^64 M) b + 2^64 A B) mod 2^64 M
    have hM : 0 < 2 ^ (64 * k) := Nat.two_pow_pos _
    rw [← mod_split (p0.eval w).isLt hM]
    rw [pow64_succ] at hpv'
    generalize 2 ^ (64 * k) = M at hM hpv' ⊢
    generalize linsVal w as = A at hpv' ⊢
    generalize (b.eval w).toNat = b at hpv' ⊢
    generalize linsVal w bs = B at hpv' ⊢
    generalize linsVal w pt = T at hpv' ⊢
    generalize (p0.eval w).toNat = x at hpv' ⊢
    have e1 : x + 2 ^ 64 * (A * B + T) = A % (2 ^ 64 * M) * b % (2 ^ 64 * M) + 2 ^ 64 * (A * B) := by
      rw [← hpv', Nat.mul_add]; omega
    have e2 : A * (b + 2 ^ 64 * B) = A * b + 2 ^ 64 * (A * B) := by
      rw [Nat.mul_add, Nat.mul_left_comm]
    rw [e1, e2, Nat.add_mod, Nat.mod_mod, Nat.mod_mul_mod, ← Nat.add_mod]

/-! ## Division with remainder -/

theorem linsVal_congr (w : Nat → BitVec 64) : ∀ {xs ys : List SlabLin},
    xs.map (·.eval w) = ys.map (·.eval w) → linsVal w xs = linsVal w ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    show (x.eval w).toNat + 2 ^ 64 * linsVal w xs = (y.eval w).toNat + 2 ^ 64 * linsVal w ys
    rw [h.1, linsVal_congr w h.2]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Rows `x = y` limb by limb force equal values. -/
theorem eqRows_val (w : Nat → BitVec 64) : ∀ (xs ys : List SlabLin), xs.length = ys.length →
    (∀ r ∈ List.zipWith SlabAndRow.eqLin xs ys, r.Sat w) → linsVal w xs = linsVal w ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    have hxy := (eqLin_sat_iff w _ _).1 h.1
    show (x.eval w).toNat + 2 ^ 64 * linsVal w xs = (y.eval w).toNat + 2 ^ 64 * linsVal w ys
    rw [hxy, eqRows_val w xs ys (by simpa using hl) h.2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- The limbs of `as` ANDed with a mask that is all ones or zero: `A` or `0`. -/
theorem linsVal_andMask (w : Nat → BitVec 64) (as r : List SlabLin) (m : BitVec 64)
    (hr : r.map (·.eval w) = List.zipWith (· &&& ·) (as.map (·.eval w))
      (List.replicate as.length m))
    (hm : m = BitVec.allOnes 64 ∨ m = 0#64) :
    linsVal w r = if m = 0#64 then 0 else linsVal w as := by
  rcases hm with rfl | rfl
  · rw [if_neg (by decide)]
    apply linsVal_congr
    rw [hr]
    clear hr
    induction as with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, List.length_cons, List.replicate_succ,
        List.zipWith_cons_cons, BitVec.and_allOnes]; rw [ih]
  · rw [if_pos rfl, linsVal_eq_zero]
    intro x hx
    have hm : x.eval w ∈ r.map (·.eval w) := List.mem_map_of_mem hx
    rw [hr] at hm
    clear hr hx
    induction as with
    | nil => simp at hm
    | cons a as ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
        List.mem_cons, BitVec.and_zero] at hm
      rcases hm with h | h
      · exact h
      · exact ih (by simpa using h)

/-- `Q` and `R` with `Q = A / B` and `R = A mod B`, `Q = R = 0` when `B = 0`; `Q` has the
dividend's limb count and `R` the divisor's. The quotient and remainder are advice: the rows
check `Q * B + R = A` over the full product width (`mulW`, one carry chain, no carry out),
`R < B` (the borrow of `R - B`), and, when `B = 0`, that the dividend term and every quotient
limb are `0`.

Cost for `k` dividend and `n` divisor limbs: `k n` multiplication rows (`mulW`), and AND rows
`n` (zero test) + 1 + 2 (mask) + `k` (masked dividend) + `k` (quotient mask) + `mulW`'s chains
+ `2 (k + n)` (sum) + `k + n` (equality) + 1 + `2 n` (borrow) + 1. -/
def divModW (as bs : List SlabLin) : SlabM (List SlabLin × List SlabLin) := do
  let t ← orAllW bs
  let tw ← allocPrivWord
  emitRow (SlabAndRow.eqLin tw.lin t)
  let m ← isNonZeroMaskW tw
  let a' ← andW as (List.replicate as.length m.lin)
  let q ← allocPrivVec as.length
  let ql := q.words.map WWord.lin
  emitRows (ql.map fun x => ⟨x, m.lin.not, SlabLin.zero⟩)
  let r ← allocPrivVec bs.length
  let rl := r.words.map WWord.lin
  let p ← mulW ql bs
  let s ← addChainW p (rl ++ zeros as.length) SlabLin.zero
  emitRows (List.zipWith SlabAndRow.eqLin s.1 (a' ++ zeros bs.length))
  emitRow (SlabAndRow.eqLin s.2 SlabLin.zero)
  let d ← subW rl bs
  emitRow ⟨d.2.xor (SlabLin.const 1#64), m.lin, SlabLin.zero⟩
  return (ql, rl)

@[simp] theorem divModW_pubIoRev (as bs : List SlabLin) (s : SlabSt) :
    ((divModW as bs).run s).2.pubIoRev = s.pubIoRev := by
  simp [divModW]

theorem divModW_sound (w : Nat → BitVec 64) (as bs : List SlabLin) :
    SlabSound w (divModW as bs) (fun r => r.1.length = as.length ∧ r.2.length = bs.length ∧
      linsVal w r.1 = linsVal w as / linsVal w bs ∧
      linsVal w r.2 = if linsVal w bs = 0 then 0 else linsVal w as % linsVal w bs) := by
  unfold divModW
  apply (orAllW_sound w bs).step; intro t ht
  apply (allocPrivWord_sound w).step; intro tw _
  apply (emitRow_sound w _).step; intro _ htw
  apply (isNonZeroMaskW_sound w tw).step; intro m hm
  apply (andW_sound w _ _).step; intro a' ha'
  have hA'len : a'.length = as.length := by
    have := congrArg List.length ha'; simpa using this
  simp only [List.map_replicate, WWord.eval_lin] at ha'
  apply (allocPrivVec_sound w as.length).step; intro q _
  apply (emitRows_sound w _).step; intro _ hqrow
  apply (allocPrivVec_sound w bs.length).step; intro r _
  have hql : (q.words.map WWord.lin).length = as.length := by simp [q.len_eq]
  have hrl : (r.words.map WWord.lin).length = bs.length := by simp [r.len_eq]
  apply (mulW_sound w (q.words.map WWord.lin) bs).step; intro p ⟨hpl, hpv⟩
  have hlen : p.length = (r.words.map WWord.lin ++ zeros as.length).length := by
    simp only [List.length_append, zeros_length, hrl, hpl, hql]; omega
  apply (addChainW_sound w p _ SlabLin.zero hlen (carryBit_zero w)).step
  intro sc ⟨hsl, _, hsum⟩
  apply (emitRows_sound w _).step; intro _ heq
  apply (emitRow_sound w _).step; intro _ hc0
  apply (subW_sound w (r.words.map WWord.lin) bs hrl).step; intro d ⟨_, _, hdcb, hdv⟩
  apply (emitRow_sound w _).step; intro _ hlt
  apply SlabSound.pure
  refine ⟨hql, hrl, ?_⟩
  -- the divisor's zero test
  have htw' : tw.val w = t.eval w := by
    rw [eqLin_sat_iff, WWord.eval_lin] at htw; exact htw
  have hB0 : tw.val w = 0#64 ↔ linsVal w bs = 0 := by rw [htw', ht, linsVal_eq_zero]
  -- the equation `Q * B + R = A'`
  rw [bit0_zero, Nat.add_zero, linsVal_append_zeros, hpv] at hsum
  have hS := eqRows_val w sc.1 _ (by simp [hsl, hpl, hql, hA'len]) heq
  rw [linsVal_append_zeros] at hS
  have hc : bit0 w sc.2 = 0 := by
    rw [eqLin_sat_iff, eval_zero] at hc0
    unfold bit0; rw [hc0]; rfl
  rw [hc, Nat.mul_zero, Nat.add_zero, hS] at hsum
  -- hsum : A' = Q * B + R
  have hmv : m.val w = BitVec.allOnes 64 ∨ m.val w = 0#64 := by
    rw [hm]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hA' := linsVal_andMask w as a' (m.val w) ha' hmv
  by_cases hB : linsVal w bs = 0
  · have hm0 : m.val w = 0#64 := by rw [hm, if_pos (hB0.mpr hB)]
    have hQ : linsVal w (q.words.map WWord.lin) = 0 := by
      rw [linsVal_eq_zero]
      intro x hx
      have := hqrow _ (List.mem_map_of_mem (f := fun x => (⟨x, m.lin.not, SlabLin.zero⟩ : SlabAndRow)) hx)
      simp only [SlabAndRow.Sat, eval_not, WWord.eval_lin, hm0, eval_zero, BitVec.xor_zero] at this
      rwa [show (~~~(0#64) : BitVec 64) = BitVec.allOnes 64 by decide,
        BitVec.and_allOnes] at this
    rw [hA', if_pos hm0, hQ, hB, Nat.mul_zero, Nat.zero_add] at hsum
    rw [hQ, hB, if_pos rfl, Nat.div_zero, ← hsum]; exact ⟨rfl, rfl⟩
  · have hmA : m.val w = BitVec.allOnes 64 := by
      rw [hm, if_neg (fun h => hB (hB0.mp h))]
    have hm0 : m.val w ≠ 0#64 := by rw [hmA]; decide
    rw [hA', if_neg hm0] at hsum
    -- the borrow is set: `R < B`
    have hd1 : (d.2.eval w).toNat = 1 := by
      simp only [SlabAndRow.Sat, eval_xor, eval_const, WWord.eval_lin, hmA, BitVec.and_allOnes,
        eval_zero, BitVec.xor_zero] at hlt
      rcases carryBit_cases hdcb with ⟨he, _⟩ | ⟨he, _⟩
      · rw [he] at hlt; exact absurd hlt (by decide)
      · rw [he]; rfl
    rw [hdv] at hd1
    have hRB : linsVal w (r.words.map WWord.lin) < linsVal w bs := by
      by_cases hn : linsVal w (r.words.map WWord.lin) < linsVal w bs
      · exact hn
      · rw [if_neg hn] at hd1; exact absurd hd1 (by decide)
    rw [if_neg hB]
    have := (Nat.div_mod_unique (a := linsVal w as) (b := linsVal w bs)
      (d := linsVal w (q.words.map WWord.lin)) (c := linsVal w (r.words.map WWord.lin))
      (Nat.pos_of_ne_zero hB)).2
      ⟨by rw [hsum, Nat.mul_comm (linsVal w bs), Nat.add_comm], hRB⟩
    exact ⟨this.1.symm, this.2.symm⟩

/-- **The advice exists.** For every dividend below `2^(64 k)` and divisor below `2^(64 n)`, the
EVM's quotient and remainder fit `k` and `n` limbs and satisfy what `divModW`'s rows check: the
masked dividend is `Q * B + R`, `R < B` when `B ≠ 0`, and `Q = 0` when `B = 0`. -/
theorem divMod_witness (A B k n : Nat) (hA : A < 2 ^ (64 * k)) (hB : B < 2 ^ (64 * n)) :
    A / B < 2 ^ (64 * k) ∧ (if B = 0 then 0 else A % B) < 2 ^ (64 * n) ∧
      A / B * B + (if B = 0 then 0 else A % B) = (if B = 0 then 0 else A) ∧
      (B ≠ 0 → (if B = 0 then 0 else A % B) < B) ∧ (B = 0 → A / B = 0) := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hA, ?_, ?_, ?_, ?_⟩
  · split
    · exact Nat.two_pow_pos _
    · exact Nat.lt_trans (Nat.mod_lt _ (by omega)) hB
  · split
    · subst_vars; simp
    · rw [Nat.mul_comm]; exact Nat.div_add_mod A B
  · intro h; rw [if_neg h]; exact Nat.mod_lt _ (by omega)
  · intro h; subst h; exact Nat.div_zero _


/-! ## Words, signs and conditional negation -/

/-- The witness word holding a limb's value: the limb's own word when it is a bare word,
otherwise a fresh word fixed by one row. -/
def asWordW (l : SlabLin) : SlabM Nat :=
  match l with
  | ⟨c, [(i, .id)]⟩ => if c = 0#64 then pure i else matWordW l
  | _ => matWordW l
where
  matWordW (l : SlabLin) : SlabM Nat := do
    let x ← allocPrivWord
    emitRow (SlabAndRow.eqLin x.lin l)
    return x.idx

@[simp] theorem asWordW_pubIoRev (l : SlabLin) (s : SlabSt) :
    ((asWordW l).run s).2.pubIoRev = s.pubIoRev := by
  unfold asWordW
  split
  · split <;> rfl
  · rfl

theorem matWordW_sound (w : Nat → BitVec 64) (l : SlabLin) :
    SlabSound w (asWordW.matWordW l) (fun i => w i = l.eval w) := by
  unfold asWordW.matWordW
  apply (allocPrivWord_sound w).step; intro x _
  apply (emitRow_sound w _).step; intro _ h
  apply SlabSound.pure
  rw [eqLin_sat_iff, WWord.eval_lin] at h
  exact h

theorem asWordW_sound (w : Nat → BitVec 64) (l : SlabLin) :
    SlabSound w (asWordW l) (fun i => w i = l.eval w) := by
  unfold asWordW
  split
  · split
    · next c i hc =>
      apply SlabSound.pure
      subst hc
      show w i = (0#64 ^^^ SlabShiftOp.id.eval (w i))
      rw [BitVec.zero_xor]; rfl
    · exact matWordW_sound w _
  · exact matWordW_sound w _

/-- An arithmetic shift right by 63 is all ones or zero by the top bit. -/
theorem sar63_eval (v : BitVec 64) :
    (SlabShiftOp.sar 63).eval v = if (v >>> 63).toNat = 1 then BitVec.allOnes 64 else 0#64 := by
  show v.sshiftRight (min (63 : UInt8).toNat 63) = _
  rw [show min (63 : UInt8).toNat 63 = 63 from rfl]
  have hmsb : (v >>> 63).toNat = v.msb.toNat := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have := v.isLt
    have : v.toNat / 2 ^ 63 < 2 := by omega
    by_cases hh : v.toNat / 2 ^ 63 % 2 = 1 <;> simp [hh] <;> omega
  rw [hmsb]
  cases hm : v.msb
  · simp only [Bool.toNat_false, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight]
    by_cases hi0 : i = 0
    · subst hi0
      simpa [BitVec.msb_eq_getLsbD_last] using hm
    · simp [show ¬ (63 + i < 64) by omega, show ¬ (64 ≤ i) by omega, hm]
  · simp only [Bool.toNat_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes, decide_eq_true hi]
    by_cases hi0 : i = 0
    · subst hi0
      simpa [BitVec.msb_eq_getLsbD_last] using hm
    · simp [show ¬ (63 + i < 64) by omega, show ¬ (64 ≤ i) by omega, hm]

/-- The top bit of word `t`, a carry bit: no rows. -/
def signBit (t : Nat) : SlabLin := sr63 t

/-- All ones when the top bit of word `t` is set, else zero: no rows. -/
def signMask (t : Nat) : SlabLin := SlabLin.shift t (.sar 63)

theorem signBit_carry (w : Nat → BitVec 64) (t : Nat) : CarryBit w (signBit t) := by
  intro i hi; rw [signBit, eval_sr63]; exact PanZk.Keccak.Keccak256Slab.sr63_bits _ i hi

theorem bit0_signBit (w : Nat → BitVec 64) (t : Nat) :
    bit0 w (signBit t) = (w t).toNat / 2 ^ 63 := by
  have h := carry_toNat_aux (signBit_carry w t)
  rw [← h, signBit, eval_sr63, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
where
  carry_toNat_aux {c : SlabLin} (h : CarryBit w c) : (c.eval w).toNat = bit0 w c := by
    rcases carryBit_cases h with ⟨he, hb⟩ | ⟨he, hb⟩ <;> rw [he, hb] <;> rfl

theorem signMask_eval (w : Nat → BitVec 64) (t : Nat) :
    (signMask t).eval w = if bit0 w (signBit t) = 1 then BitVec.allOnes 64 else 0#64 := by
  rw [signMask, eval_shift, sar63_eval, bit0_signBit, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

theorem linsVal_xorMask (w : Nat → BitVec 64) (xs : List SlabLin) (m : SlabLin) (b : Bool)
    (hm : m.eval w = if b then BitVec.allOnes 64 else 0#64) :
    linsVal w (xs.map (·.xor m)) =
      if b then 2 ^ (64 * xs.length) - 1 - linsVal w xs else linsVal w xs := by
  cases b
  · apply linsVal_congr
    simp only [List.map_map]
    apply List.map_congr_left
    intro x _
    simp [eval_xor, hm]
  · rw [if_pos rfl, ← linsVal_notLins]
    apply linsVal_congr
    simp only [notLins, List.map_map]
    apply List.map_congr_left
    intro x _
    simp [eval_xor, eval_const, hm]

/-- `-X mod 2^(64 n)` when the carry bit `s` is set, `X` otherwise; `m` is `s`'s mask. One
carry chain (`2 n` AND rows). -/
def condNegW (xs : List SlabLin) (s m : SlabLin) : SlabM (List SlabLin) := do
  let r ← addChainW (xs.map (·.xor m)) (zeros xs.length) s
  return r.1

@[simp] theorem condNegW_pubIoRev (xs : List SlabLin) (s m : SlabLin) (st : SlabSt) :
    ((condNegW xs s m).run st).2.pubIoRev = st.pubIoRev := by
  simp [condNegW]

theorem condNegW_sound (w : Nat → BitVec 64) (xs : List SlabLin) (s m : SlabLin)
    (hs : CarryBit w s) (hm : m.eval w = if bit0 w s = 1 then BitVec.allOnes 64 else 0#64) :
    SlabSound w (condNegW xs s m) (fun r => r.length = xs.length ∧
      linsVal w r = if bit0 w s = 1 then (2 ^ (64 * xs.length) - linsVal w xs) % 2 ^ (64 * xs.length)
        else linsVal w xs) := by
  unfold condNegW
  apply (addChainW_sound w _ _ s (by simp) hs).step
  intro r ⟨hl, _, hsum⟩
  apply SlabSound.pure
  simp only [List.length_map] at hl hsum
  refine ⟨hl, ?_⟩
  have hm' : m.eval w = if decide (bit0 w s = 1) then BitVec.allOnes 64 else 0#64 := by
    rw [hm]; by_cases h : bit0 w s = 1 <;> simp [h]
  rw [linsVal_xorMask w xs m _ hm', linsVal_zeros, Nat.add_zero] at hsum
  have hlt := linsVal_lt w r.1
  rw [hl] at hlt
  have hS := mod_of_carry hlt (bit0_le w _) hsum
  have hX := linsVal_lt w xs
  rw [hS]
  by_cases h : bit0 w s = 1
  · simp only [h, decide_true, ↓reduceIte]
    congr 1; omega
  · have h0 : bit0 w s = 0 := by have := bit0_le w s; omega
    simp only [h0, Nat.add_zero]
    exact Nat.mod_eq_of_lt hX

#assert_std_axioms mulW_sound
#assert_std_axioms mulLoW_sound
#assert_std_axioms divModW_sound
#assert_std_axioms divMod_witness
#assert_std_axioms condNegW_sound
#assert_std_axioms asWordW_sound

end PanZk.Zkvm.Word256

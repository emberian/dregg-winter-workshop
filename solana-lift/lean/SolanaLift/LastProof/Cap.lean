-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Plan
import SolanaLift.Sha256Stream
import SolanaLift.Refine.HashKey
import PanZk.Zkvm.LastProofAccepted

/-!
# `SolanaLift.LastProof.Cap` — the commitment to a circuit's fixed words, made from the circuit

A last proof's table has `2^k` rows of 32 blocks of 64 cells; blocks 27 to 31 are the circuit's (`PanZk.Zkvm.LastProofSteps.Fixed`). The
first round of the opening encodes the table as 64 words of a Reed–Solomon code over `F_p`, `p = 15 · 2^27 + 1`: word `w` holds the cells
whose first six variables (the block and the lowest bit of the place) are `w`, and ten of the words (`w % 32 ≥ 27`) are the circuit's alone.
Their tree, whose `2^cap` nodes the program holds (`SolanaLift.LastProof.Verifier.queriesF`, `Wired.verifier`), is made here.

**The definition** (what a check of the opening can be stated against):

* `fixedCell C H r b u`: cell `u` of block `27 + b` of row `r`, as `Fixed` asks it, and zero where `Fixed` asks nothing.
  `fixed_of_cells`: a table with these cells has `Fixed C H`.
* Word `i` of the ten (`27 + i % 5` of the place's lowest bit `i / 5`) has the entries `fixedEntry C H i j` on the cube of `5 + k`
  variables (`j` is the row times 32 and the place's upper five bits); its polynomial has the coefficients `mob` of the entries (the
  monomial `j`'s), and its symbol at place `x` of the code on `2^D` points is the polynomial at `ω_D^x` (`sym`, `rootN`).
* A leaf is SHA-256 of the ten symbols of a place, four bytes each, little-endian, in the order of the words (`leafMsg`): the bytes `queriesF`
  hashes of a row. A node is SHA-256 of its two children (`node`), and the commitment is the `2^cap` nodes `D - cap` levels up (`capOf`,
  `circuitCap`).

**The computation** (`capBytes`): the entries, the coefficients by levels (`mobA`), each word's symbols by a transform of `2^D` points
(`fft`, in tasks: `fftP`), the leaves and the levels of the tree in tasks (`catPar`). `capBytes_eq`: it is `circuitCap`.

`readRows` reads the circuit and its hashing back from the rows file `ssq-lastproof-emit` writes (`LPROWS04`), as far as they say what is
fixed.
-/

namespace SolanaLift.LastProof.Cap

open PanZk.Zkvm.LastProofSteps (Circuit Hashing gateAt kindAt plainRow)
open Dsig.LastProof (Gate HashRow HashKind cellAt bitE hotCell)
open Dsig.Piop

set_option autoImplicit false

/-- The prime of the code. -/
def P : Nat := 2013265921

theorem P_eq : P = prime := rfl

/-! ## The fixed cells -/

/-- Cell `u` of block `27 + b` of row `r`, whose gate is `g` and whose kind to the hashing is `h`: the constant word (`b = 0`); the
addresses' pairs of bits, one-hot (`b = 1, 2, 3`: pair `c` of slot `t` is number `12 t + c`, sixteen to a block, four cells each); in block 31
the selectors (cells 0 to 2), the cell that switches a row's equation off (7), the row's kind (3 to 6, 26 to 28), the last-block flag (25), the
end of a call's words (8 to 24) and its words (32 to 48). -/
def cellOf (base nch r : Nat) (g : Gate) (h : HashRow) (b u : Nat) : Bool :=
  match b with
  | 0 => g.kappa.testBit u
  | 4 =>
    if u = 0 then g.sv else if u = 1 then g.cp else if u = 2 then g.cm else if u = 7 then decide (base ≤ r)
    else if u = 25 then h.fin else if 8 ≤ u ∧ u < 25 then h.pd (u - 8) else if 32 ≤ u ∧ u < 49 then h.ms (u - 32)
    else decide (h.kind ≠ .none) && decide (u = h.kind.cell)
  | _ =>
    let s := 16 * (b - 1) + u / 4
    decide (s / 12 < 4) && decide (s % 12 < nch) && decide (g.addr (s / 12) / 4 ^ (s % 12) % 4 = u % 4)

/-- **The fixed cells of a circuit and its hashing**: cell `u` of block `27 + b` of row `r`. -/
def fixedCell (C : Circuit) (H : Hashing) (r b u : Nat) : Bool := cellOf C.base C.nch r (gateAt C H r) (H.Q C.base r) b u

theorem cellOf_mid (base nch r : Nat) (g : Gate) (h : HashRow) (b u : Nat) (h1 : 1 ≤ b) (h3 : b ≤ 3) :
    cellOf base nch r g h b u = (decide ((16 * (b - 1) + u / 4) / 12 < 4) && decide ((16 * (b - 1) + u / 4) % 12 < nch) &&
      decide (g.addr ((16 * (b - 1) + u / 4) / 12) / 4 ^ ((16 * (b - 1) + u / 4) % 12) % 4 = u % 4)) := by
  rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl <;> rfl

/-- **A table whose fixed cells are a circuit's has the circuit's fixed cells**: the cells `fixedCell` gives satisfy every demand of
`Fixed`. The rows of the programs come before those that hash, and an address has at most twelve pairs of bits. -/
theorem fixed_of_cells {E : Type} [LawfulIntegralDomain E] [DecidableEq E] (C : Circuit) (H : Hashing) (T : Nat → E)
    (hb : C.rows.size ≤ C.base) (hn : C.nch ≤ 12)
    (hT : ∀ r b u, r < 2 ^ C.k → b < 5 → u < 64 → T (cellAt r (27 + b) u) = bitE (fixedCell C H r b u)) : PanZk.Zkvm.LastProofSteps.Fixed C H T := by
  have h4 : ∀ r u, r < 2 ^ C.k → u < 64 → T (cellAt r 31 u) = bitE (cellOf C.base C.nch r (gateAt C H r) (H.Q C.base r) 4 u) :=
    fun r u hr hu => hT r 4 u hr (by decide) hu
  refine ⟨⟨fun r u hr hu => ?_, fun r t c j hr ht hc hj => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩,
    ⟨fun r κ hr hκ => ?_, fun r hr => ?_, fun r l hr hl => ?_, fun r l hr hl => ?_, fun r u hr hk hu => ?_⟩, fun r hr => ?_⟩
  · exact hT r 0 u hr (by decide) hu
  · have hs : 12 * t + c < 48 := by omega
    have e := hT r (1 + (12 * t + c) / 16) (4 * ((12 * t + c) % 16) + j) hr (by omega) (by omega)
    unfold hotCell
    rw [show 28 + (12 * t + c) / 16 = 27 + (1 + (12 * t + c) / 16) by omega, e]
    unfold fixedCell
    rw [cellOf_mid _ _ _ _ _ _ _ (by omega) (by omega)]
    have es : 16 * (1 + (12 * t + c) / 16 - 1) + (4 * ((12 * t + c) % 16) + j) / 4 = 12 * t + c := by omega
    rw [es, show (12 * t + c) / 12 = t by omega, show (12 * t + c) % 12 = c by omega,
      show (4 * ((12 * t + c) % 16) + j) % 4 = j by omega]
    simp [ht, hc]
  · rw [h4 r 0 hr (by decide)]; rfl
  · rw [h4 r 1 hr (by decide)]; rfl
  · rw [h4 r 2 hr (by decide)]; rfl
  · rw [h4 r κ.cell hr (by cases κ <;> simp [HashKind.cell])]
    congr 1
    cases κ with
    | none => exact absurd rfl hκ
    | _ => cases hq : (H.Q C.base r).kind <;> simp [cellOf, HashKind.cell, hq]
  · rw [h4 r 25 hr (by decide)]
    simp only [cellOf, if_neg (show (25 : Nat) ≠ 0 by decide), if_neg (show (25 : Nat) ≠ 1 by decide),
      if_neg (show (25 : Nat) ≠ 2 by decide), if_neg (show (25 : Nat) ≠ 7 by decide), ite_true]
  · rw [h4 r (8 + l) hr (by omega)]
    simp only [cellOf, if_neg (show 8 + l ≠ 0 by omega), if_neg (show 8 + l ≠ 1 by omega), if_neg (show 8 + l ≠ 2 by omega),
      if_neg (show 8 + l ≠ 7 by omega), if_neg (show 8 + l ≠ 25 by omega), if_pos (show 8 ≤ 8 + l ∧ 8 + l < 25 by omega),
      Nat.add_sub_cancel_left]
  · rw [h4 r (32 + l) hr (by omega)]
    simp only [cellOf, if_neg (show 32 + l ≠ 0 by omega), if_neg (show 32 + l ≠ 1 by omega), if_neg (show 32 + l ≠ 2 by omega),
      if_neg (show 32 + l ≠ 7 by omega), if_neg (show 32 + l ≠ 25 by omega), if_neg (show ¬ (8 ≤ 32 + l ∧ 32 + l < 25) by omega),
      if_pos (show 32 ≤ 32 + l ∧ 32 + l < 49 by omega), Nat.add_sub_cancel_left]
  · have e0 := hT r 0 u hr (by decide) hu
    rw [Nat.add_zero] at e0
    rw [e0]
    have hr' : ¬ r < C.base := fun h => hk (by simp [Hashing.Q, kindAt, h, plainRow])
    show bitE ((gateAt C H r).kappa.testBit u) = _
    unfold gateAt
    rw [if_neg (by omega)]
  · rw [h4 r 7 hr (by decide)]
    simp only [cellOf, if_neg (show (7 : Nat) ≠ 0 by decide), if_neg (show (7 : Nat) ≠ 1 by decide),
      if_neg (show (7 : Nat) ≠ 2 by decide), ite_true]

/-! ## Sums and powers modulo `P` -/

/-- `Σ_{j < n} f j`. -/
def sumR (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumR f n + f n

theorem sumR_congr_mod {f g : Nat → Nat} : ∀ {n : Nat}, (∀ j, j < n → f j % P = g j % P) → sumR f n % P = sumR g n % P
  | 0, _ => rfl
  | n + 1, h => by
    have ih := sumR_congr_mod (n := n) fun j hj => h j (by omega)
    have hn := h n (by omega)
    show (sumR f n + f n) % P = (sumR g n + g n) % P
    rw [Nat.add_mod, ih, hn, ← Nat.add_mod]

theorem sumR_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ j, j < n → f j = g j) → sumR f n = sumR g n
  | 0, _ => rfl
  | n + 1, h => by
    show sumR f n + f n = sumR g n + g n
    rw [sumR_congr fun j hj => h j (by omega), h n (by omega)]

theorem sumR_split (f : Nat → Nat) : ∀ m, sumR f (2 * m) = sumR (fun i => f (2 * i)) m + sumR (fun i => f (2 * i + 1)) m
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    show sumR f (2 * m) + f (2 * m) + f (2 * m + 1) = (sumR (fun i => f (2 * i)) m + f (2 * m)) + (sumR (fun i => f (2 * i + 1)) m + f (2 * m + 1))
    rw [sumR_split f m]
    omega

theorem sumR_mul (c : Nat) (f : Nat → Nat) : ∀ n, sumR (fun j => c * f j) n = c * sumR f n
  | 0 => rfl
  | n + 1 => by
    show sumR (fun j => c * f j) n + c * f n = c * (sumR f n + f n)
    rw [sumR_mul c f n, Nat.mul_add]

/-- Terms past `m` are zero. -/
theorem sumR_tail (f : Nat → Nat) (m : Nat) (h : ∀ j, m ≤ j → f j = 0) : ∀ n, m ≤ n → sumR f n = sumR f m
  | n, hn => by
    induction n with
    | zero => rw [show m = 0 by omega]
    | succ n ih =>
      rcases Nat.lt_or_ge n m with h1 | h1
      · rw [show m = n + 1 by omega]
      · show sumR f n + f n = _
        rw [h n h1, Nat.add_zero, ih h1]

/-- `b^e % P` for `e < 2^n`, by `n` squarings. -/
def powBits (b e : Nat) : Nat → Nat
  | 0 => 1 % P
  | n + 1 =>
    let h := powBits (b * b % P) (e / 2) n
    if e % 2 = 1 then h * b % P else h

theorem powBits_eq : ∀ (n b e : Nat), e < 2 ^ n → powBits b e n = b ^ e % P
  | 0, b, e, he => by
    rw [show e = 0 by rw [Nat.pow_zero] at he; omega]
    rfl
  | n + 1, b, e, he => by
    have ih := powBits_eq n (b * b % P) (e / 2) (by rw [Nat.pow_succ] at he; omega)
    have hh : (b * b % P) ^ (e / 2) % P = b ^ (2 * (e / 2)) % P := by
      rw [← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
    show (if e % 2 = 1 then powBits (b * b % P) (e / 2) n * b % P else powBits (b * b % P) (e / 2) n) = _
    rw [ih, hh]
    split
    · rw [Nat.mod_mul_mod, show b ^ (2 * (e / 2)) * b = b ^ e by rw [← Nat.pow_succ]; congr 1; omega]
    · rw [show 2 * (e / 2) = e by omega]

/-- A generator of the residues' group: `31^15` has order `2^27`. -/
def gen : Nat := powBits 31 15 4

/-- The root of unity of order `2^D`, `D ≤ 27`: the point of place `x` of a code on `2^D` points is its `x`-th power. -/
def rootN (D : Nat) : Nat := powBits gen (2 ^ (27 - D)) 28

theorem rootN_eq (D : Nat) : rootN D = gen ^ (2 ^ (27 - D)) % P :=
  powBits_eq 28 gen _ (Nat.pow_lt_pow_right (by decide) (by omega))

theorem gen_half : gen ^ (2 ^ 26) % P = P - 1 := by
  rw [← powBits_eq 27 gen _ (Nat.pow_lt_pow_right (by decide) (by decide))]
  decide

/-- Half the order of the root is `-1`. -/
theorem rootN_half (D : Nat) (h1 : 1 ≤ D) (h27 : D ≤ 27) : rootN D ^ (2 ^ (D - 1)) % P = P - 1 := by
  rw [rootN_eq, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.pow_add, show 27 - D + (D - 1) = 26 by omega, gen_half]

/-! ## The code and its tree -/

/-- The coefficients of the multilinear polynomial with the values `e` on the cube, by its first `m` variables: `mob e m j` is the
coefficient of the monomial `j` in those variables. -/
def mob (e : Nat → Nat) : Nat → Nat → Nat
  | 0, j => e j % P
  | m + 1, j => if j.testBit m then (mob e m j + P - mob e m (j - 2 ^ m)) % P else mob e m j

/-- The symbol at place `x` of a code on `2^D` points of the polynomial with the coefficients `c` below `n`: its value at `ω_D^x`. -/
def sym (c : Nat → Nat) (n D x : Nat) : Nat := sumR (fun j => c j * rootN D ^ (x * j)) n % P

/-- A number's four low bytes, the lowest first. -/
def le32 (v : Nat) : List UInt8 := [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

/-- The bytes of a leaf: ten symbols. -/
def leafMsg (s : Nat → Nat) : List UInt8 := (List.range 10).flatMap fun i => le32 (s i)

/-- The node `l` levels above the leaves: SHA-256 of its two children. -/
def node (leaf : Nat → List UInt8) : Nat → Nat → List UInt8
  | 0, x => leaf x
  | l + 1, i => Dsig.Sha256.sha256 (node leaf l (2 * i) ++ node leaf l (2 * i + 1))

/-- The `2^c` nodes `h` levels above the leaves, one after another. -/
def capOf (leaf : Nat → List UInt8) (h c : Nat) : List UInt8 := (List.range (2 ^ c)).flatMap (node leaf h)

/-- Entry `j` of the fixed word `i`: the cell of row `j / 32`, block `27 + i % 5`, place `i / 5 + 2 (j % 32)`. -/
def fixedEntry (C : Circuit) (H : Hashing) (i j : Nat) : Nat := (fixedCell C H (j / 32) (i % 5) (i / 5 + 2 * (j % 32))).toNat

/-- The symbol at place `x` of the fixed word `i` of the code on `2^D` points. -/
def fixedSym (C : Circuit) (H : Hashing) (D i x : Nat) : Nat := sym (mob (fixedEntry C H i) (5 + C.k)) (2 ^ (5 + C.k)) D x

/-- The leaf of place `x`. -/
def fixedLeaf (C : Circuit) (H : Hashing) (D x : Nat) : List UInt8 := Dsig.Sha256.sha256 (leafMsg fun i => fixedSym C H D i x)

/-- **The commitment to the circuit's fixed words** under the plan's first code: the `2^cap` nodes of their tree. -/
def circuitCap (p : Plan) (C : Circuit) (H : Hashing) : List UInt8 :=
  capOf (fixedLeaf C H (p.rounds[0]!).D) ((p.rounds[0]!).D - p.fixed.cap) p.fixed.cap


theorem mob_congr {e e' : Nat → Nat} : ∀ (m j : Nat), (∀ i, i ≤ j → e i = e' i) → mob e m j = mob e' m j
  | 0, j, h => by simp only [mob, h j (Nat.le_refl j)]
  | m + 1, j, h => by
    simp only [mob]
    rw [mob_congr m j h, mob_congr m (j - 2 ^ m) fun i hi => h i (Nat.le_trans hi (Nat.sub_le j _))]

/-! ## Arrays -/

theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (i : Nat) (h : i < n) : (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [Array.getD, h]

theorem getD_ge (a : Array Nat) (i : Nat) (h : a.size ≤ i) : a.getD i 0 = 0 := by
  simp [Array.getD, show ¬ i < a.size by omega]

theorem toList_getD (a : Array Nat) : a.toList = (List.range a.size).map fun i => a.getD i 0 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [Array.getD, show i < a.size by simpa using h1]

/-! ## The coefficients, computed -/

/-- `mob` by levels, over an array. -/
def mobA (a : Array Nat) : Nat → Array Nat
  | 0 => Array.ofFn (n := a.size) fun j => a.getD j 0 % P
  | m + 1 =>
    let b := mobA a m
    Array.ofFn (n := a.size) fun j => if j.val.testBit m then (b.getD j.val 0 + P - b.getD (j.val - 2 ^ m) 0) % P else b.getD j.val 0

theorem mobA_size (a : Array Nat) : ∀ m, (mobA a m).size = a.size
  | 0 => Array.size_ofFn
  | _ + 1 => Array.size_ofFn

theorem mobA_eq (a : Array Nat) : ∀ m j, j < a.size → (mobA a m).getD j 0 = mob (fun j => a.getD j 0) m j
  | 0, j, hj => getD_ofFn _ 0 j hj
  | m + 1, j, hj => by
    show (Array.ofFn (n := a.size) fun j => if j.val.testBit m then ((mobA a m).getD j.val 0 + P - (mobA a m).getD (j.val - 2 ^ m) 0) % P
      else (mobA a m).getD j.val 0).getD j 0 = _
    rw [getD_ofFn _ 0 j hj]
    simp only [mob]
    split
    · rw [mobA_eq a m j hj, mobA_eq a m (j - 2 ^ m) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj)]
    · rw [mobA_eq a m j hj]

/-! ## The transform -/

/-- `w^i % P` for `i < m`. -/
def powersGo (w : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, a => a
  | k + 1, y, a => powersGo w k (y * w % P) (a.push y)

def powersA (w m : Nat) : Array Nat := powersGo w m (1 % P) (Array.emptyWithCapacity m)

theorem powersGo_eq (w : Nat) : ∀ (k y : Nat) (a : Array Nat), y < P → ∀ i, i < a.size + k →
    (powersGo w k y a).getD i 0 = if i < a.size then a.getD i 0 else y * w ^ (i - a.size) % P
  | 0, y, a, _, i, hi => by simp [powersGo, show i < a.size by omega]
  | k + 1, y, a, hy, i, hi => by
    show (powersGo w k (y * w % P) (a.push y)).getD i 0 = _
    rw [powersGo_eq w k _ _ (Nat.mod_lt _ (by decide)) i (by simp; omega)]
    simp only [Array.size_push]
    by_cases h1 : i < a.size
    · rw [if_pos (by omega), if_pos h1]
      simp [Array.getD, Array.getElem_push, h1, show i < a.size + 1 by omega]
    · rw [if_neg h1]
      by_cases h2 : i = a.size
      · subst h2
        rw [if_pos (by omega), Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hy]
        simp [Array.getD, Array.getElem_push]
      · rw [if_neg (by omega), Nat.mod_mul_mod, Nat.mul_assoc,
          show w * w ^ (i - (a.size + 1)) = w ^ (i - a.size) by rw [← Nat.pow_succ']; congr 1; omega]

theorem powersA_eq (w m x : Nat) (hx : x < m) : (powersA w m).getD x 0 = w ^ x % P := by
  unfold powersA
  rw [powersGo_eq w m _ _ (Nat.mod_lt _ (by decide)) x (by simp [Array.emptyWithCapacity]; omega)]
  simp [Array.emptyWithCapacity, show (1 : Nat) % P = 1 from rfl]

/-- The values at `w^x`, `x < 2^n`, of the polynomial with the coefficients `a` (zero past `a.size`), where `w^(2^(n - 1))` is `-1`:
the even and the odd coefficients at `w^2`, then `e + w^x o` and `e - w^x o`. -/
def fft : Nat → Nat → Array Nat → Array Nat
  | 0, _, a => #[a.getD 0 0 % P]
  | n + 1, w, a =>
    let w2 := w * w % P
    let e := fft n w2 (Array.ofFn (n := 2 ^ n) fun i => a.getD (2 * i) 0)
    let o := fft n w2 (Array.ofFn (n := 2 ^ n) fun i => a.getD (2 * i + 1) 0)
    let pw := powersA w (2 ^ n)
    let t := Array.ofFn (n := 2 ^ n) fun i => pw.getD i 0 * o.getD i 0 % P
    Array.ofFn (n := 2 ^ (n + 1)) fun x =>
      if x.val < 2 ^ n then (e.getD x.val 0 + t.getD x.val 0) % P else (e.getD (x.val - 2 ^ n) 0 + P - t.getD (x.val - 2 ^ n) 0) % P

/-- `fft`, the even half in a task of its own for `par` levels. -/
def fftP : Nat → Nat → Nat → Array Nat → Array Nat
  | _, 0, _, a => #[a.getD 0 0 % P]
  | par, n + 1, w, a =>
    let w2 := w * w % P
    let ev := Array.ofFn (n := 2 ^ n) fun i => a.getD (2 * i) 0
    let od := Array.ofFn (n := 2 ^ n) fun i => a.getD (2 * i + 1) 0
    let (e, o) := if par = 0 then (fft n w2 ev, fft n w2 od) else
      let te := Task.spawn fun _ => fftP (par - 1) n w2 ev
      let o := fftP (par - 1) n w2 od
      (te.get, o)
    let pw := powersA w (2 ^ n)
    let t := Array.ofFn (n := 2 ^ n) fun i => pw.getD i 0 * o.getD i 0 % P
    Array.ofFn (n := 2 ^ (n + 1)) fun x =>
      if x.val < 2 ^ n then (e.getD x.val 0 + t.getD x.val 0) % P else (e.getD (x.val - 2 ^ n) 0 + P - t.getD (x.val - 2 ^ n) 0) % P

theorem fftP_eq : ∀ (par n w : Nat) (a : Array Nat), fftP par n w a = fft n w a
  | _, 0, _, _ => rfl
  | par, n + 1, w, a => by
    by_cases hp : par = 0
    · simp only [fftP, fft, hp, if_true]
    · simp only [fftP, fft, hp, if_false, Task.spawn, fftP_eq (par - 1) n]

theorem fft_size : ∀ (n w : Nat) (a : Array Nat), (fft n w a).size = 2 ^ n
  | 0, _, _ => rfl
  | _ + 1, _, _ => Array.size_ofFn

theorem pm1_sq : (P - 1) ^ 2 % P = 1 := by decide

/-- `(w^2)^(y i)` and `w^(2 (y + 2^n q) i)` agree where `w^(2 · 2^n)` is one. -/
theorem pow_shift (w y q i h : Nat) (hw2 : w ^ (2 * h) % P = 1) : (w * w % P) ^ (y * i) % P = w ^ ((y + h * q) * (2 * i)) % P := by
  rw [← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul,
    show (y + h * q) * (2 * i) = 2 * (y * i) + 2 * h * (q * i) by
      rw [Nat.add_mul, Nat.mul_left_comm y 2 i, Nat.mul_assoc h q (2 * i), Nat.mul_left_comm q 2 i, ← Nat.mul_assoc h 2 (q * i),
        Nat.mul_comm h 2],
    Nat.pow_add, Nat.mul_mod, Nat.pow_mul w (2 * h), Nat.pow_mod (w ^ (2 * h)), hw2, Nat.one_pow,
    show (1 : Nat) % P = 1 from rfl, Nat.mul_one, Nat.mod_mod]

theorem combine_lo (E O W : Nat) : (E % P + W % P * (O % P) % P) % P = (E + W * O) % P := by
  rw [Nat.add_mod E, Nat.mul_mod W O]

theorem combine_hi (E O W u : Nat) (hu : u % P = P - 1) : (E % P + P - W % P * (O % P) % P) % P = (E + W * u * O) % P := by
  have key : (W * u * O) % P = (W % P * (O % P) % P) * (P - 1) % P := by
    rw [Nat.mul_comm W u, Nat.mul_assoc, Nat.mul_mod u, hu, Nat.mul_mod W O, Nat.mul_comm (P - 1)]
  rw [Nat.add_mod E, key]
  have hV : W % P * (O % P) % P < P := Nat.mod_lt _ (by decide)
  have hA : E % P < P := Nat.mod_lt _ (by decide)
  generalize W % P * (O % P) % P = V at hV ⊢
  generalize E % P = A at hA ⊢
  unfold P at *
  omega

/-- **The transform is the evaluation**: at `x < 2^n` the polynomial with the coefficients `a` below `2^n`, at `w^x`. -/
theorem fft_eq : ∀ (n w : Nat) (a : Array Nat), (0 < n → w ^ (2 ^ (n - 1)) % P = P - 1) → ∀ x, x < 2 ^ n →
    (fft n w a).getD x 0 = sumR (fun j => a.getD j 0 * w ^ (x * j)) (2 ^ n) % P
  | 0, w, a, _, x, hx => by
    rw [show x = 0 by rw [Nat.pow_zero] at hx; omega]
    show (#[a.getD 0 0 % P] : Array Nat).getD 0 0 = (0 + a.getD 0 0 * w ^ (0 * 0)) % P
    simp [Array.getD]
  | n + 1, w, a, hw, x, hx => by
    have hw1 : w ^ (2 ^ n) % P = P - 1 := hw (by omega)
    have hw2 : w ^ (2 * 2 ^ n) % P = 1 := by
      rw [Nat.pow_mul', Nat.pow_mod, hw1]; exact pm1_sq
    have hrec : 0 < n → (w * w % P) ^ (2 ^ (n - 1)) % P = P - 1 := fun hn => by
      rw [← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul, show 2 * 2 ^ (n - 1) = 2 ^ n by rw [← Nat.pow_succ']; congr 1; omega, hw1]
    -- each half at `y`, for the place `y + 2^n q`
    have half : ∀ (b : Array Nat) (par : Nat), (∀ i, i < 2 ^ n → b.getD i 0 = a.getD (2 * i + par) 0) → ∀ y, y < 2 ^ n → ∀ q,
        (fft n (w * w % P) b).getD y 0 = sumR (fun i => a.getD (2 * i + par) 0 * w ^ ((y + 2 ^ n * q) * (2 * i))) (2 ^ n) % P := by
      intro b par hb y hy q
      rw [fft_eq n (w * w % P) b hrec y hy]
      apply sumR_congr_mod
      intro i hi
      rw [hb i hi, Nat.mul_mod, pow_shift w y q i (2 ^ n) hw2, ← Nat.mul_mod]
    have hev : ∀ i, i < 2 ^ n → (Array.ofFn (n := 2 ^ n) fun i => a.getD (2 * i) 0).getD i 0 = a.getD (2 * i + 0) 0 :=
      fun i hi => getD_ofFn _ 0 i hi
    have hod : ∀ i, i < 2 ^ n → (Array.ofFn (n := 2 ^ n) fun i => a.getD (2 * i + 1) 0).getD i 0 = a.getD (2 * i + 1) 0 :=
      fun i hi => getD_ofFn _ 0 i hi
    have split : sumR (fun j => a.getD j 0 * w ^ (x * j)) (2 ^ (n + 1)) =
        sumR (fun i => a.getD (2 * i + 0) 0 * w ^ (x * (2 * i))) (2 ^ n) +
          w ^ x * sumR (fun i => a.getD (2 * i + 1) 0 * w ^ (x * (2 * i))) (2 ^ n) := by
      rw [Nat.pow_succ', sumR_split, ← sumR_mul]
      simp only [Nat.add_zero]
      congr 1
      apply sumR_congr
      intro i _
      show a.getD (2 * i + 1) 0 * w ^ (x * (2 * i + 1)) = w ^ x * (a.getD (2 * i + 1) 0 * w ^ (x * (2 * i)))
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (w ^ (x * (2 * i))) (w ^ x), ← Nat.mul_assoc,
        Nat.mul_comm (a.getD _ 0) (w ^ x), Nat.mul_assoc]
    rw [split]
    unfold fft
    dsimp only
    rw [getD_ofFn _ 0 x hx]
    dsimp only
    split
    · rename_i hlt
      rw [getD_ofFn _ 0 x hlt]
      dsimp only
      rw [half _ 0 hev x hlt 0, powersA_eq w _ x hlt, half _ 1 hod x hlt 0]
      simp only [Nat.mul_zero, Nat.add_zero]
      exact combine_lo _ _ _
    · rename_i hge
      have hx' : x - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hx; omega
      rw [getD_ofFn _ 0 (x - 2 ^ n) hx']
      dsimp only
      rw [half _ 0 hev (x - 2 ^ n) hx' 1, powersA_eq w _ _ hx', half _ 1 hod (x - 2 ^ n) hx' 1,
        show x - 2 ^ n + 2 ^ n * 1 = x by omega,
        show w ^ x = w ^ (x - 2 ^ n) * w ^ (2 ^ n) by rw [← Nat.pow_add]; congr 1; omega]
      exact combine_hi _ _ _ _ hw1

/-- A word of the fixed code at every place, by the transform: its symbol there. -/
theorem fft_sym (D : Nat) (hD1 : 1 ≤ D) (hD : D ≤ 27) (c : Array Nat) (n : Nat) (hn : c.size = n) (hnD : n ≤ 2 ^ D) (x : Nat)
    (hx : x < 2 ^ D) : (fft D (rootN D) c).getD x 0 = sym (fun j => c.getD j 0) n D x := by
  rw [fft_eq D (rootN D) c (fun _ => rootN_half D hD1 hD) x hx]
  unfold sym
  rw [sumR_tail _ n (fun j hj => by rw [getD_ge c j (by omega), Nat.zero_mul]) _ hnD]

/-! ## Bytes -/

def push4 (b : ByteArray) (v : Nat) : ByteArray :=
  (((b.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

/-- The numbers, four bytes each. -/
def pack (s : Array Nat) : ByteArray := s.foldl push4 (ByteArray.emptyWithCapacity (4 * s.size))

theorem empty_data (c : Nat) : (ByteArray.emptyWithCapacity c).data.toList = [] := rfl

theorem foldl_push4 : ∀ (l : List Nat) (b : ByteArray), (l.foldl push4 b).data.toList = b.data.toList ++ l.flatMap le32
  | [], b => by simp
  | v :: l, b => by
    rw [List.foldl_cons, foldl_push4 l, List.flatMap_cons, ← List.append_assoc]
    congr 1
    simp [push4, le32, ByteArray.data_push]

theorem pack_data (s : Array Nat) : (pack s).data.toList = (List.range s.size).flatMap fun x => le32 (s.getD x 0) := by
  unfold pack
  rw [← Array.foldl_toList, foldl_push4, empty_data, List.nil_append, toList_getD, List.flatMap_map]

theorem foldl_append_data {α : Type} (g : α → ByteArray) : ∀ (l : List α) (m : ByteArray),
    (l.foldl (fun m i => m ++ g i) m).data.toList = m.data.toList ++ l.flatMap fun i => (g i).data.toList
  | [], m => by simp
  | i :: l, m => by
    rw [List.foldl_cons, foldl_append_data g l, ByteArray.toList_data_append, List.flatMap_cons, List.append_assoc]

theorem flatMap_congr_mem {α β : Type} {f g : α → List β} : ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (List.mem_cons_self ..), flatMap_congr_mem l fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The `c` elements of block `x` of a list of blocks of `c`. -/
theorem slice_flatMap {β : Type} (f : Nat → List β) (c : Nat) (hf : ∀ k, (f k).length = c) :
    ∀ (n x : Nat), x < n → (((List.range n).flatMap f).drop (c * x)).take c = f x := by
  intro n
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    intro x hx
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen : ((List.range n).flatMap f).length = c * n := by
      clear ih hx
      induction n with
      | zero => simp
      | succ n ih' => rw [List.range_succ, List.flatMap_append, List.length_append, ih']; simp [hf, Nat.mul_succ]
    rcases Nat.lt_or_ge x n with h | h
    · rw [List.drop_append, List.take_append, ih x h, List.length_drop, hlen,
        show c - (c * n - c * x) = 0 by
          have : c * (x + 1) ≤ c * n := Nat.mul_le_mul_left c h
          rw [Nat.mul_succ] at this; omega, List.take_zero, List.append_nil]
    · rw [show x = n by omega, List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_eq hlen), List.nil_append, hlen, Nat.sub_self,
        List.drop_zero, List.take_of_length_le (Nat.le_of_eq (hf n))]

theorem extract_data (b : ByteArray) (s e : Nat) : (b.extract s e).data.toList = (b.data.toList.drop s).take (e - s) := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

/-- The leaf of place `x` from the ten words' bytes. -/
def leafBytes (ps : Array ByteArray) (x : Nat) : ByteArray :=
  (List.range 10).foldl (fun m i => m ++ (ps.getD i ByteArray.empty).extract (4 * x) (4 * x + 4)) (ByteArray.emptyWithCapacity 40)

theorem le32_length (v : Nat) : (le32 v).length = 4 := rfl

theorem leafBytes_data (ps : Array ByteArray) (s : Nat → Nat → Nat) (N x : Nat) (hx : x < N)
    (hp : ∀ i, i < 10 → (ps.getD i ByteArray.empty).data.toList = (List.range N).flatMap fun y => le32 (s i y)) :
    (leafBytes ps x).data.toList = leafMsg fun i => s i x := by
  unfold leafBytes leafMsg
  rw [foldl_append_data, empty_data, List.nil_append]
  apply flatMap_congr_mem
  intro i hi
  rw [extract_data, hp i (List.mem_range.mp hi), show 4 * x + 4 - 4 * x = 4 by omega]
  exact slice_flatMap (fun y => le32 (s i y)) 4 (fun _ => rfl) N x hx

/-- `f a ++ … ++ f (a + m - 1)`. -/
def cat (f : Nat → ByteArray) (a m : Nat) : ByteArray :=
  (List.range m).foldl (fun acc i => acc ++ f (a + i)) (ByteArray.emptyWithCapacity (32 * m))

/-- `f 0 ++ … ++ f (parts · per - 1)`, in `parts` tasks of `per` each. -/
def catPar (f : Nat → ByteArray) (parts per : Nat) : ByteArray :=
  let ts := (List.range parts).map fun t => Task.spawn fun _ => cat f (t * per) per
  ts.foldl (fun acc t => acc ++ t.get) (ByteArray.emptyWithCapacity (32 * (parts * per)))

theorem range_mul_flatMap {β : Type} (F : Nat → List β) (per : Nat) : ∀ parts,
    (List.range (parts * per)).flatMap F = (List.range parts).flatMap fun t => (List.range per).flatMap fun i => F (t * per + i)
  | 0 => by simp
  | p + 1 => by
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, range_mul_flatMap F per p, List.range_succ, List.flatMap_append,
      List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem catPar_data (f : Nat → ByteArray) (parts per : Nat) :
    (catPar f parts per).data.toList = (List.range (parts * per)).flatMap fun i => (f i).data.toList := by
  unfold catPar
  simp only [List.foldl_map, Task.spawn]
  rw [foldl_append_data, empty_data, List.nil_append, range_mul_flatMap]
  apply flatMap_congr_mem
  intro t _
  show (cat f (t * per) per).data.toList = _
  unfold cat
  rw [foldl_append_data, empty_data, List.nil_append]

/-- How many tasks a level of `2^e` takes. -/
def partsOf (e : Nat) : Nat := if 6 ≤ e then 64 else 1

theorem partsOf_mul (e : Nat) : partsOf e * (2 ^ e / partsOf e) = 2 ^ e := by
  unfold partsOf
  split
  · exact Nat.mul_div_cancel' (show 2 ^ 6 ∣ 2 ^ e from Nat.pow_dvd_pow 2 ‹_›)
  · simp

theorem sha_data (m : ByteArray) : (Trjitt.SvmSyscalls.sha256 m).data.toList = Dsig.Sha256.sha256 m.data.toList :=
  SolanaLift.trjitt_sha256_eq m

/-- The level above `2^(e + 1)` nodes. -/
def up (b : ByteArray) (e : Nat) : ByteArray :=
  catPar (fun i => Trjitt.SvmSyscalls.sha256 (b.extract (64 * i) (64 * i + 64))) (partsOf e) (2 ^ e / partsOf e)

/-- `l` levels above `2^e` nodes. -/
def climb (b : ByteArray) : Nat → Nat → ByteArray
  | 0, _ => b
  | l + 1, e => climb (up b (e - 1)) l (e - 1)

theorem node_length (leaf : Nat → List UInt8) (hl : ∀ x, (leaf x).length = 32) : ∀ l i, (node leaf l i).length = 32
  | 0, i => hl i
  | _ + 1, _ => SolanaLift.Refine.sha256_length _

theorem up_data (leaf : Nat → List UInt8) (hl : ∀ x, (leaf x).length = 32) (b : ByteArray) (h e : Nat)
    (hb : b.data.toList = (List.range (2 ^ (e + 1))).flatMap (node leaf h)) :
    (up b e).data.toList = (List.range (2 ^ e)).flatMap (node leaf (h + 1)) := by
  unfold up
  rw [catPar_data, partsOf_mul]
  apply flatMap_congr_mem
  intro i hi
  have hi' : i < 2 ^ e := List.mem_range.mp hi
  rw [sha_data, extract_data, hb, show 64 * i + 64 - 64 * i = 32 + 32 by omega, List.take_add, List.drop_drop,
    show 64 * i = 32 * (2 * i) by omega, show 32 * (2 * i) + 32 = 32 * (2 * i + 1) by omega]
  have hf := node_length leaf hl h
  rw [slice_flatMap _ 32 hf _ (2 * i) (by rw [Nat.pow_succ]; omega),
    slice_flatMap _ 32 hf _ (2 * i + 1) (by rw [Nat.pow_succ]; omega)]
  rfl

theorem climb_data (leaf : Nat → List UInt8) (hl : ∀ x, (leaf x).length = 32) : ∀ (l e h : Nat) (b : ByteArray), l ≤ e →
    b.data.toList = (List.range (2 ^ e)).flatMap (node leaf h) →
    (climb b l e).data.toList = (List.range (2 ^ (e - l))).flatMap (node leaf (h + l))
  | 0, e, h, b, _, hb => by
    show b.data.toList = _
    rw [Nat.sub_zero, Nat.add_zero]
    exact hb
  | l + 1, e, h, b, hle, hb => by
    show (climb (up b (e - 1)) l (e - 1)).data.toList = _
    rw [climb_data leaf hl l (e - 1) (h + 1) _ (by omega)
      (up_data leaf hl b h (e - 1) (by rw [show e - 1 + 1 = e by omega]; exact hb)),
      show e - 1 - l = e - (l + 1) by omega, show h + 1 + l = h + (l + 1) by omega]

/-! ## The commitment, computed -/

/-- The bytes of the symbols of fixed word `i` at every place of the code on `2^D` points. -/
def wordBytes (C : Circuit) (ks : Array HashRow) (D i : Nat) : ByteArray :=
  let gate : Nat → Gate := fun r => if r < C.rows.size then C.gate r else { (default : Gate) with kappa := (kindAt ks C.base r).kappa }
  let entries := Array.ofFn (n := 2 ^ (5 + C.k)) fun j =>
    (cellOf C.base C.nch (j.val / 32) (gate (j.val / 32)) (kindAt ks C.base (j.val / 32)) (i % 5) (i / 5 + 2 * (j.val % 32))).toNat
  pack (fftP 4 D (rootN D) (mobA entries (5 + C.k)))

/-- **The commitment to a circuit's fixed words, computed**: the bytes `circuitCap` says (`capBytes_eq`). -/
def capBytes (p : Plan) (C : Circuit) (H : Hashing) : ByteArray :=
  let D := (p.rounds[0]!).D
  let ks := H.kinds
  let ps := Array.ofFn (n := 10) fun i => wordBytes C ks D i.val
  let leaves := catPar (fun x => Trjitt.SvmSyscalls.sha256 (leafBytes ps x)) (partsOf D) (2 ^ D / partsOf D)
  climb leaves (D - p.fixed.cap) D

theorem wordBytes_data (C : Circuit) (H : Hashing) (D i : Nat) (hD1 : 1 ≤ D) (hD : D ≤ 27) (hk : 5 + C.k ≤ D) :
    (wordBytes C H.kinds D i).data.toList = (List.range (2 ^ D)).flatMap fun x => le32 (fixedSym C H D i x) := by
  unfold wordBytes
  dsimp only
  rw [pack_data, fftP_eq, fft_size]
  apply flatMap_congr_mem
  intro x hx
  have hlog : 2 ^ (5 + C.k) ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hk
  rw [fft_sym D hD1 hD _ (2 ^ (5 + C.k)) (by rw [mobA_size, Array.size_ofFn]) hlog x (List.mem_range.mp hx)]
  unfold fixedSym sym
  congr 2
  apply sumR_congr
  intro j hj
  dsimp only
  rw [mobA_eq _ _ j (by rw [Array.size_ofFn]; exact hj)]
  congr 1
  apply mob_congr
  intro i' hi'
  rw [getD_ofFn _ 0 i' (by omega)]
  rfl

/-- **The computed commitment is the circuit's.** -/
theorem capBytes_eq (p : Plan) (C : Circuit) (H : Hashing) (hD1 : 1 ≤ (p.rounds[0]!).D) (hD : (p.rounds[0]!).D ≤ 27)
    (hk : 5 + C.k ≤ (p.rounds[0]!).D) (hc : p.fixed.cap ≤ (p.rounds[0]!).D) :
    (capBytes p C H).data.toList = circuitCap p C H := by
  unfold capBytes circuitCap capOf
  dsimp only
  have hl : ∀ x, (fixedLeaf C H (p.rounds[0]!).D x).length = 32 := fun _ => SolanaLift.Refine.sha256_length _
  rw [climb_data _ hl _ _ 0 _ (by omega), show (p.rounds[0]!).D - ((p.rounds[0]!).D - p.fixed.cap) = p.fixed.cap by omega,
    Nat.zero_add]
  rw [catPar_data, partsOf_mul]
  apply flatMap_congr_mem
  intro x hx
  rw [sha_data, leafBytes_data _ (fun i y => fixedSym C H (p.rounds[0]!).D i y) (2 ^ (p.rounds[0]!).D) x (List.mem_range.mp hx)
    fun i _ => by rw [getD_ofFn _ ByteArray.empty i (by omega)]; exact wordBytes_data C H _ i hD1 hD hk]
  rfl

/-! ## The rows file -/

/-- A reader of bytes, at a place. -/
abbrev Rd := StateT Nat (Except String)

def rdByte (b : ByteArray) : Rd Nat := do
  let i ← get
  unless i < b.size do throw "the rows file ends early"
  set (i + 1)
  return (b.get! i).toNat

def rdU32 (b : ByteArray) : Rd Nat := do
  let a ← rdByte b; let c ← rdByte b; let d ← rdByte b; let e ← rdByte b
  return a + 256 * c + 65536 * d + 16777216 * e

def rdU64 (b : ByteArray) : Rd Nat := do
  let lo ← rdU32 b
  let hi ← rdU32 b
  return lo + 4294967296 * hi

def rdMany {α : Type} (n : Nat) (f : Rd α) : Rd (List α) := do
  let mut out := []
  for _ in [0:n] do out := (← f) :: out
  return out.reverse

/-- **The circuit and its hashing in a rows file** (`LPROWS04`, `ssq-lastproof-emit`), as far as it has them: the rows' gates, the table's
size, the streams' addresses, the first row that hashes, the statement's places and the lanes; the hashing's leading rows, calls, sponges and
the words of stream 5. What the file does not hold (the programs' constants and hints, the rows of the statement's and the wiring's checks)
is left empty: no fixed cell depends on it. -/
def readRows (b : ByteArray) : Except String (Circuit × Hashing) := Prod.fst <$> (go.run 0) where
  go : Rd (Circuit × Hashing) := do
    unless b.extract 0 8 == "LPROWS04".toUTF8 do throw "not a rows file of LPROWS04"
    set 8
    let k ← rdU32 b
    let nch ← rdU32 b
    let n ← rdU32 b
    let gates ← rdMany n do
      let kappa ← rdU64 b; let a0 ← rdU32 b; let a1 ← rdU32 b; let a2 ← rdU32 b; let a3 ← rdU32 b
      let f ← rdByte b
      return (⟨kappa, a0, a1, a2, a3, decide (f % 2 = 1), decide (f / 2 % 2 = 1), decide (f / 4 % 2 = 1)⟩ : Gate)
    let streams ← rdU32 b
    let words ← rdMany streams do
      let _ ← rdU32 b
      let size ← rdU32 b
      return (← rdMany size (rdU32 b)).toArray
    let base ← rdU32 b
    let hrows ← rdU32 b
    let lead ← rdU32 b
    let ncalls ← rdU32 b
    let calls ← rdMany ncalls do
      let len ← rdByte b; let sq ← rdByte b
      return (len, decide (sq = 1))
    let nsp ← rdU32 b
    let sponges ← rdMany nsp do
      let dom ← rdByte b
      let m ← rdU32 b
      return ((← rdMany m (rdByte b)), dom)
    let nst ← rdU32 b
    let stmt ← rdMany nst (rdU32 b)
    let lanes ← do
      if (← rdU32 b) = 0 then pure none else
        let off ← rdU32 b; let R ← rdU32 b
        pure (some (off, R))
    let nal ← rdU32 b
    let aliases ← rdMany nal do
      let a ← rdU32 b
      return if a = 4294967295 then none else some a
    unless (← get) = b.size do throw "bytes after the rows file's end"
    let C : Circuit := ⟨gates.toArray, k, words.toArray, base, [], [], stmt, 0, 0, [], 0, lanes⟩
    let H : Hashing := ⟨lead, calls, sponges, aliases⟩
    unless C.nch = nch do throw s!"{nch} pairs of an address's bits in a table of 2^{k} rows"
    unless H.rows = hrows do throw s!"the hashing has {H.rows} rows, the file says {hrows}"
    return (C, H)

#assert_std_axioms fixed_of_cells fft_eq capBytes_eq

end SolanaLift.LastProof.Cap

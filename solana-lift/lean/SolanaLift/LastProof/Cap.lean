-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Plan
import SolanaLift.LastProof.Sha256Words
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

**The computation** (`capBytes`), on residues of 32 bits in arrays that are written in place: the entries and their coefficients (`coefs`);
each word's symbols coset by coset, one transform of `2^(5 + k)` points each (`transform`, `codeWords`); the digests of the leaves and nodes
under each node of the commitment in turn (`nodeAt`, `SolanaLift.LastProof.Sha256Words`), which keeps no level of the tree. The words, the
cosets and the nodes of the commitment are tasks. `capBytes_eq`: it is `circuitCap`.

`readRows` reads the circuit and its hashing back from the rows file `ssq-lastproof-emit` writes (`LPROWS04`), as far as they say what is
fixed.
-/

namespace SolanaLift.LastProof.Cap

open PanZk.Zkvm.LastProofSteps (Circuit Hashing gateAt kindAt plainRow)
open Dsig.LastProof (Gate HashRow HashKind cellAt bitE hotCell)
open Dsig.Piop
open Trjitt.SvmSyscalls (Sha256Words)
open Sha256Words (le32 wordAt pack wordAt_pack)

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

/-! ## Residues in 32 bits, in arrays -/

theorem lt_size_of_usize {α : Type} (a : Array α) (i : USize) (h : i < a.usize) : i.toNat < a.size := by
  have h1 : i.toNat < a.usize.toNat := USize.lt_iff_toNat_lt.mp h
  have h2 : a.usize.toNat = a.size % 2 ^ System.Platform.numBits := USize.toNat_ofNat'
  have h3 := Nat.mod_le a.size (2 ^ System.Platform.numBits)
  omega

/-- Entry `i`, zero past the end. -/
@[inline] def rd (a : Array UInt32) (i : USize) : UInt32 := if h : i < a.usize then a.uget i (lt_size_of_usize a i h) else 0
@[inline] def wr (a : Array UInt32) (i : USize) (v : UInt32) : Array UInt32 :=
  if h : i < a.usize then a.uset i v (lt_size_of_usize a i h) else a

@[inline] def mulm (x y : UInt32) : UInt32 := (x.toUInt64 * y.toUInt64 % 2013265921).toUInt32
/-- `d` modulo `P`, for a `d` between `-P` and `P`: bit 31 says that it is negative. -/
@[inline] def fix (d : UInt32) : UInt32 := d + (d >>> 31) * 2013265921
@[inline] def addm (x y : UInt32) : UInt32 := fix (x + y - 2013265921)
@[inline] def subm (x y : UInt32) : UInt32 := fix (x - y)

theorem two32_le : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem uadd {x y : USize} (h : x.toNat + y.toNat < 2 ^ 32) : (x + y).toNat = x.toNat + y.toNat := by
  rw [USize.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h two32_le)]

theorem uone : (1 : USize).toNat = 1 := by simp

theorem uofNat {n : Nat} (h : n < 2 ^ 32) : (USize.ofNat n).toNat = n := USize.toNat_ofNat_of_lt_32 h

theorem uhalf (x : USize) : (x / 2).toNat = x.toNat / 2 := by
  rw [USize.toNat_div, show (2 : USize).toNat = 2 from USize.toNat_ofNat_of_lt_32 (by decide)]

theorem usize_toNat {α : Type} (a : Array α) (h : a.size < 2 ^ 32) : a.usize.toNat = a.size :=
  uofNat h

/-- Entry `i` as a number. -/
def val (a : Array UInt32) (i : Nat) : Nat := (a.getD i 0).toNat

theorem val_ge (a : Array UInt32) (i : Nat) (h : a.size ≤ i) : val a i = 0 := by
  simp [val, Array.getD, show ¬ i < a.size by omega]

theorem rd_eq (a : Array UInt32) (i : USize) (h : a.size < 2 ^ 32) : (rd a i).toNat = val a i.toNat := by
  have hs := usize_toNat a h
  unfold rd
  split
  · rename_i hi
    have := lt_size_of_usize a i hi
    simp [val, Array.getD, this]
  · rename_i hi
    have : ¬ i.toNat < a.usize.toNat := fun h => hi (USize.lt_iff_toNat_lt.mpr h)
    rw [val_ge a _ (by omega)]
    rfl

theorem wr_size (a : Array UInt32) (i : USize) (v : UInt32) : (wr a i v).size = a.size := by
  unfold wr
  split
  · exact Array.size_uset _
  · rfl

theorem wr_val (a : Array UInt32) (i : USize) (v : UInt32) (h : a.size < 2 ^ 32) (hi : i.toNat < a.size) (j : Nat) :
    val (wr a i v) j = if j = i.toNat then v.toNat else val a j := by
  have hu : i < a.usize := USize.lt_iff_toNat_lt.mpr (by rw [usize_toNat a h]; exact hi)
  unfold wr val
  rw [dite_eq_left hu, Array.uset_eq_set, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_set]
  by_cases e : i.toNat = j
  · rw [ite_eq_left e, ite_eq_left e.symm]; rfl
  · rw [ite_eq_right e, ite_eq_right fun h => e h.symm]

theorem push_val (a : Array UInt32) (v : UInt32) (j : Nat) : val (a.push v) j = if j = a.size then v.toNat else val a j := by
  unfold val
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

theorem mulm_eq (x y : UInt32) : (mulm x y).toNat = x.toNat * y.toNat % P := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have hm : x.toNat * y.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ hx) (Nat.le_of_lt_succ hy)) (by decide)
  have hp : x.toNat * y.toNat % P < P := Nat.mod_lt _ (by decide)
  unfold mulm
  rw [UInt64.toNat_toUInt32, UInt64.toNat_mod, UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt hm]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hp (by decide))

theorem fix_eq (d : UInt32) : (fix d).toNat = (d.toNat + d.toNat / 2 ^ 31 * P) % 2 ^ 32 := by
  have hd := d.toNat_lt
  unfold fix
  rw [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_shiftRight, show (31 : UInt32).toNat % 32 = 31 from rfl,
    show (2013265921 : UInt32).toNat = P from rfl, Nat.shiftRight_eq_div_pow, Nat.add_mod_mod]

theorem fix_small (d : UInt32) (h : d.toNat < P) : (fix d).toNat = d.toNat := by
  rw [fix_eq, show d.toNat / 2 ^ 31 = 0 by unfold P at h; omega]
  have := d.toNat_lt
  omega

theorem fix_large (d : UInt32) (h : 2 ^ 32 - P ≤ d.toNat) : (fix d).toNat = d.toNat + P - 2 ^ 32 := by
  have := d.toNat_lt
  rw [fix_eq, show d.toNat / 2 ^ 31 = 1 by unfold P at h; omega]
  unfold P at *
  omega

theorem addm_eq (x y : UInt32) (hx : x.toNat < P) (hy : y.toNat < P) : (addm x y).toNat = (x.toNat + y.toNat) % P := by
  have e : (x + y - 2013265921).toNat = (2 ^ 32 - P + (x.toNat + y.toNat)) % 2 ^ 32 := by
    rw [UInt32.toNat_sub, UInt32.toNat_add, show (2013265921 : UInt32).toNat = P from rfl, Nat.add_mod_mod]
  unfold addm
  by_cases c : x.toNat + y.toNat < P
  · rw [Nat.mod_eq_of_lt (by unfold P at *; omega)] at e
    rw [fix_large _ (by omega), e, Nat.mod_eq_of_lt c]
    unfold P at *
    omega
  · have e' : (2 ^ 32 - P + (x.toNat + y.toNat)) % 2 ^ 32 = x.toNat + y.toNat - P := by unfold P at *; omega
    rw [e'] at e
    rw [fix_small _ (by omega), e, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem subm_eq (x y : UInt32) (hx : x.toNat < P) (hy : y.toNat < P) : (subm x y).toNat = (x.toNat + P - y.toNat) % P := by
  have e : (x - y).toNat = (2 ^ 32 - y.toNat + x.toNat) % 2 ^ 32 := UInt32.toNat_sub ..
  have hy' := y.toNat_lt
  unfold subm
  by_cases c : x.toNat < y.toNat
  · rw [Nat.mod_eq_of_lt (by omega)] at e
    rw [fix_large _ (by omega), e, Nat.mod_eq_of_lt (by omega)]
    unfold P at *
    omega
  · have e' : (2 ^ 32 - y.toNat + x.toNat) % 2 ^ 32 = x.toNat - y.toNat := by unfold P at *; omega
    rw [e'] at e
    rw [fix_small _ (by omega), e, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem step_eq {i h : USize} (hi : i < h) : (i + 1).toNat = i.toNat + 1 := by
  have h1 : i.toNat < h.toNat := USize.lt_iff_toNat_lt.mp hi
  have h3 := h.toNat_lt_two_pow_numBits
  rw [USize.toNat_add, uone, Nat.mod_eq_of_lt (by omega)]

theorem step_lt {i h : USize} (hi : i < h) : h.toNat - (i + 1).toNat < h.toNat - i.toNat := by
  have h1 : i.toNat < h.toNat := USize.lt_iff_toNat_lt.mp hi
  rw [step_eq hi]
  omega

/-- An array of `N` residues. -/
def Res (N : Nat) (a : Array UInt32) : Prop := a.size = N ∧ ∀ j, val a j < P

theorem Res.wr {N : Nat} {a : Array UInt32} (h : Res N a) (hN : N < 2 ^ 32) (i : USize) (v : UInt32) (hi : i.toNat < N) (hv : v.toNat < P) :
    Res N (wr a i v) := by
  refine ⟨by rw [wr_size, h.1], fun j => ?_⟩
  rw [wr_val a i v (by rw [h.1]; exact hN) (by rw [h.1]; exact hi)]
  split
  · exact hv
  · exact h.2 j

/-! ## A loop over the pairs `off + i`, `off + h + i` -/

/-- A loop whose step `i` replaces entries `off + i` and `off + h + i` by `F i` and `G i` of the two. -/
theorem pairs_spec {N : Nat} {off h : USize} (hN : N < 2 ^ 32) (hr : off.toNat + 2 * h.toNat ≤ N) (F G : Nat → Nat → Nat → Nat)
    (L : USize → Array UInt32 → Array UInt32) (step : USize → Array UInt32 → Array UInt32)
    (hL : ∀ i a, L i a = if i < h then L (i + 1) (step i a) else a)
    (hs : ∀ i a, i < h → Res N a → Res N (step i a) ∧ ∀ j, val (step i a) j =
      if j = off.toNat + i.toNat then F i.toNat (val a (off.toNat + i.toNat)) (val a (off.toNat + h.toNat + i.toNat))
      else if j = off.toNat + h.toNat + i.toNat then G i.toNat (val a (off.toNat + i.toNat)) (val a (off.toNat + h.toNat + i.toNat))
      else val a j) :
    ∀ (n : Nat) (i : USize) (a : Array UInt32), h.toNat - i.toNat = n → i.toNat ≤ h.toNat → Res N a → Res N (L i a) ∧
      (∀ j, (j < off.toNat + i.toNat ∨ off.toNat + 2 * h.toNat ≤ j ∨ (off.toNat + h.toNat ≤ j ∧ j < off.toNat + h.toNat + i.toNat)) →
        val (L i a) j = val a j) ∧
      ∀ x, i.toNat ≤ x → x < h.toNat →
        val (L i a) (off.toNat + x) = F x (val a (off.toNat + x)) (val a (off.toNat + h.toNat + x)) ∧
        val (L i a) (off.toNat + h.toNat + x) = G x (val a (off.toNat + x)) (val a (off.toNat + h.toNat + x))
  | 0, i, a, hn, hi, ha => by
    have hlt : ¬ i < h := fun e => by have := USize.lt_iff_toNat_lt.mp e; omega
    rw [hL, ite_eq_right hlt]
    exact ⟨ha, fun _ _ => rfl, fun x h1 h2 => by omega⟩
  | n + 1, i, a, hn, hi, ha => by
    have hlt : i < h := USize.lt_iff_toNat_lt.mpr (by omega)
    have h1 := step_eq hlt
    obtain ⟨sr, sv⟩ := hs i a hlt ha
    obtain ⟨r, out, inn⟩ := pairs_spec hN hr F G L step hL hs n (i + 1) (step i a) (by omega) (by omega) sr
    rw [hL, ite_eq_left hlt]
    refine ⟨r, fun j hj => ?_, fun x hx1 hx2 => ?_⟩
    · rw [out j (by omega), sv, ite_eq_right (by omega), ite_eq_right (by omega)]
    · by_cases e : x = i.toNat
      · subst e
        rw [out _ (by omega), out _ (by omega), sv, sv, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
        exact ⟨rfl, rfl⟩
      · obtain ⟨p, q⟩ := inn x (by omega) hx2
        rw [p, q, sv, sv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        exact ⟨rfl, rfl⟩

/-! ## The coefficients, computed -/

/-- Entry `off + i` from each entry `off + h + i`. -/
def subs (off h i : USize) (a : Array UInt32) : Array UInt32 :=
  if _hi : i < h then subs off h (i + 1) (wr a (off + h + i) (subm (rd a (off + h + i)) (rd a (off + i)))) else a
termination_by h.toNat - i.toNat
decreasing_by exact step_lt _hi

/-- `mob` of the `2^n` entries from `off` on, in place; `len` is `2^n`. -/
def coefs : Nat → (off len : USize) → Array UInt32 → Array UInt32
  | 0, _, _, a => a
  | 1, off, _, a => wr a (off + 1) (subm (rd a (off + 1)) (rd a off))
  | n + 2, off, len, a =>
    let h := len / 2
    subs off h 0 (coefs (n + 1) (off + h) h (coefs (n + 1) off h a))

theorem subs_spec {N : Nat} {off h : USize} (hN : N < 2 ^ 32) (hr : off.toNat + 2 * h.toNat ≤ N) (a : Array UInt32) (ha : Res N a) :
    Res N (subs off h 0 a) ∧ (∀ j, (j < off.toNat + h.toNat ∨ off.toNat + 2 * h.toNat ≤ j) → val (subs off h 0 a) j = val a j) ∧
      ∀ x, x < h.toNat → val (subs off h 0 a) (off.toNat + h.toNat + x) =
        (val a (off.toNat + h.toNat + x) + P - val a (off.toNat + x)) % P := by
  have hz : (0 : USize).toNat = 0 := by simp
  obtain ⟨r, out, inn⟩ := pairs_spec hN hr (fun _ u _ => u) (fun _ u v => (v + P - u) % P) (subs off h)
    (fun i a => wr a (off + h + i) (subm (rd a (off + h + i)) (rd a (off + i))))
    (fun i a => by rw [subs]; split <;> rfl)
    (fun i a hi ha => by
      have hi' := USize.lt_iff_toNat_lt.mp hi
      have e1 : (off + i).toNat = off.toNat + i.toNat := uadd (by omega)
      have e2 : (off + h).toNat = off.toNat + h.toNat := uadd (by omega)
      have e3 : (off + h + i).toNat = off.toNat + h.toNat + i.toNat := by rw [uadd (by omega), e2]
      have hsz : a.size < 2 ^ 32 := by rw [ha.1]; exact hN
      have hv : (subm (rd a (off + h + i)) (rd a (off + i))).toNat =
          (val a (off.toNat + h.toNat + i.toNat) + P - val a (off.toNat + i.toNat)) % P := by
        rw [subm_eq _ _ (by rw [rd_eq a _ hsz]; exact ha.2 _) (by rw [rd_eq a _ hsz]; exact ha.2 _), rd_eq a _ hsz, rd_eq a _ hsz, e1, e3]
      refine ⟨ha.wr hN _ _ (by omega) (by rw [hv]; exact Nat.mod_lt _ (by decide)), fun j => ?_⟩
      rw [wr_val a _ _ hsz (by rw [ha.1]; omega), hv, e3]
      by_cases c : j = off.toNat + i.toNat
      · rw [ite_eq_right (by omega), ite_eq_left c, c]
      · rw [ite_eq_right c])
    _ 0 a rfl (by omega) ha
  refine ⟨r, fun j hj => ?_, fun x hx => (inn x (by omega) hx).2⟩
  by_cases c : off.toNat ≤ j ∧ j < off.toNat + h.toNat
  · have := (inn (j - off.toNat) (by omega) (by omega)).1
    rwa [show off.toNat + (j - off.toNat) = j by omega] at this
  · exact out j (by omega)

theorem mob_lo (e : Nat → Nat) (n x : Nat) (hx : x < 2 ^ n) : mob e (n + 1) x = mob e n x := by
  simp only [mob]
  rw [ite_eq_right (by rw [Nat.testBit_lt_two_pow hx]; decide)]

theorem mob_shift (e : Nat → Nat) (n : Nat) : ∀ m x, m ≤ n → mob e m (2 ^ n + x) = mob (fun i => e (2 ^ n + i)) m x
  | 0, _, _ => rfl
  | m + 1, x, hm => by
    simp only [mob]
    rw [Nat.testBit_two_pow_add_gt (by omega)]
    split
    · rename_i hb
      have hge := Nat.ge_two_pow_of_testBit hb
      rw [mob_shift e n m x (by omega), Nat.add_sub_assoc hge, mob_shift e n m _ (by omega)]
    · exact mob_shift e n m x (by omega)

theorem mob_hi (e : Nat → Nat) (n x : Nat) (hx : x < 2 ^ n) :
    mob e (n + 1) (2 ^ n + x) = (mob (fun i => e (2 ^ n + i)) n x + P - mob e n x) % P := by
  rw [← mob_shift e n n x (Nat.le_refl _)]
  simp only [mob]
  rw [ite_eq_left (by rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]; rfl), Nat.add_sub_cancel_left]

theorem coefs_spec {N : Nat} (hN : N < 2 ^ 32) : ∀ (n : Nat) (off len : USize) (a : Array UInt32), len.toNat = 2 ^ n → off.toNat + 2 ^ n ≤ N →
    Res N a → Res N (coefs n off len a) ∧ (∀ j, (j < off.toNat ∨ off.toNat + 2 ^ n ≤ j) → val (coefs n off len a) j = val a j) ∧
      ∀ x, x < 2 ^ n → val (coefs n off len a) (off.toNat + x) = mob (fun i => val a (off.toNat + i)) n x
  | 0, off, len, a, _, _, ha => ⟨ha, fun _ _ => rfl, fun x hx => (Nat.mod_eq_of_lt (ha.2 _)).symm⟩
  | 1, off, len, a, _, hr, ha => by
    have e1 : (off + 1).toNat = off.toNat + 1 := by rw [uadd (by rw [uone]; omega), uone]
    have hsz : a.size < 2 ^ 32 := by rw [ha.1]; exact hN
    have hv : (subm (rd a (off + 1)) (rd a off)).toNat = (val a (off.toNat + 1) + P - val a off.toNat) % P := by
      rw [subm_eq _ _ (by rw [rd_eq a _ hsz]; exact ha.2 _) (by rw [rd_eq a _ hsz]; exact ha.2 _), rd_eq a _ hsz, rd_eq a _ hsz, e1]
    refine ⟨ha.wr hN _ _ (by omega) (by rw [hv]; exact Nat.mod_lt _ (by decide)), fun j hj => ?_, fun x hx => ?_⟩
    · show val (wr a _ _) j = _
      rw [wr_val a _ _ hsz (by rw [ha.1]; omega), ite_eq_right (by omega)]
    · show val (wr a _ _) _ = _
      rw [wr_val a _ _ hsz (by rw [ha.1]; omega), hv, e1]
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
      · rw [ite_eq_right (by omega), mob_lo _ 0 0 (by decide)]
        exact (Nat.mod_eq_of_lt (ha.2 _)).symm
      · rw [ite_eq_left rfl, show (1 : Nat) = 2 ^ 0 + 0 from rfl, mob_hi _ 0 0 (by decide)]
        show _ = (val a (off.toNat + 1) % P + P - val a (off.toNat + 0) % P) % P
        rw [Nat.mod_eq_of_lt (ha.2 _), Nat.mod_eq_of_lt (ha.2 _)]
        rfl
  | n + 2, off, len, a, hl, hr, ha => by
    have e2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := Nat.pow_succ'
    have hh : (len / 2).toNat = 2 ^ (n + 1) := by rw [uhalf, hl]; omega
    have eo : (off + len / 2).toNat = off.toNat + 2 ^ (n + 1) := by rw [uadd (by omega), hh]
    show Res N (subs off (len / 2) 0 (coefs (n + 1) (off + len / 2) (len / 2) (coefs (n + 1) off (len / 2) a))) ∧ _
    obtain ⟨r1, o1, i1⟩ := coefs_spec hN (n + 1) off (len / 2) a hh (by omega) ha
    obtain ⟨r2, o2, i2⟩ := coefs_spec hN (n + 1) (off + len / 2) (len / 2) _ hh (by omega) r1
    obtain ⟨r3, o3, i3⟩ := subs_spec (off := off) (h := len / 2) hN (by omega) _ r2
    rw [eo] at o2 i2
    rw [hh] at o3 i3
    refine ⟨r3, fun j hj => ?_, fun x hx => ?_⟩
    · show val (subs _ _ _ _) j = _
      rw [o3 j (by omega), o2 j (by omega), o1 j (by omega)]
    · show val (subs _ _ _ _) _ = _
      by_cases c : x < 2 ^ (n + 1)
      · rw [o3 _ (by omega), o2 _ (by omega), i1 x c, mob_lo _ _ x c]
      · obtain ⟨y, rfl⟩ : ∃ y, x = 2 ^ (n + 1) + y := ⟨x - 2 ^ (n + 1), by omega⟩
        rw [← Nat.add_assoc, i3 y (by omega), i2 y (by omega), o2 _ (by omega), i1 y (by omega), mob_hi _ _ y (by omega)]
        congr 3
        apply mob_congr
        intro i hi
        rw [o1 _ (by omega), Nat.add_assoc]

/-! ## The transform -/

/-- `w^i y % P` for `i` up to `n`, after those of `a`. -/
def powersFrom (w y : UInt32) (n i : USize) (a : Array UInt32) : Array UInt32 :=
  if hi : i < n then powersFrom w (mulm y w) n (i + 1) (a.push y) else a
termination_by n.toNat - i.toNat
decreasing_by exact step_lt hi

/-- Two levels of the transform at once, over the four quarters of `q` entries from `off` on: the first joins the first quarter to the second
and the third to the fourth with the points `lo`, the second the first half to the second with the points `hi`. -/
def join (lo hi : Array UInt32) (off q i : USize) (a : Array UInt32) : Array UInt32 :=
  if _hi : i < q then
    let t := rd lo i
    let a0 := rd a (off + i)
    let a1 := mulm (rd a (off + q + i)) t
    let a2 := rd a (off + q + q + i)
    let a3 := mulm (rd a (off + q + q + q + i)) t
    let b0 := addm a0 a1
    let b1 := subm a0 a1
    let b2 := mulm (addm a2 a3) (rd hi i)
    let b3 := mulm (subm a2 a3) (rd hi (q + i))
    join lo hi off q (i + 1) (wr (wr (wr (wr a (off + i) (addm b0 b2)) (off + q + i) (addm b1 b3)) (off + q + q + i) (subm b0 b2))
      (off + q + q + q + i) (subm b1 b3))
  else a
termination_by q.toNat - i.toNat
decreasing_by exact step_lt _hi

/-- The values on a coset of the `2^n`-th roots of unity of the polynomial with the `2^n` coefficients at `so`, `so + st`, `so + 2 st` and so on
of `src`, to the entries of `a` from `off` on; `len` is `2^n`, and `tw` has at `m` the first half of the coset's points when the transform is
of `2^(m + 1)` of them. -/
def transform (tw : Array (Array UInt32)) (src : Array UInt32) : Nat → (so st off len : USize) → Array UInt32 → Array UInt32
  | 0, so, _, off, _, a => wr a off (rd src so)
  | 1, so, st, off, _, a =>
    let u := rd src so
    let v := mulm (rd src (so + st)) (rd (tw.getD 0 #[]) 0)
    wr (wr a off (addm u v)) (off + 1) (subm u v)
  | n + 2, so, st, off, len, a =>
    let q := len / 2 / 2
    let s2 := st + st
    let s4 := s2 + s2
    join (tw.getD n #[]) (tw.getD (n + 1) #[]) off q 0
      (transform tw src n (so + s2 + st) s4 (off + q + q + q) q (transform tw src n (so + st) s4 (off + q + q) q
        (transform tw src n (so + s2) s4 (off + q) q (transform tw src n so s4 off q a))))

theorem powersFrom_spec (w : UInt32) (n : USize) (hn : n.toNat < 2 ^ 32) : ∀ (m : Nat) (y : UInt32) (i : USize) (a : Array UInt32),
    n.toNat - i.toNat = m → a.size = i.toNat → i.toNat ≤ n.toNat → y.toNat < P → (powersFrom w y n i a).size = n.toNat ∧
      ∀ j, j < n.toNat → val (powersFrom w y n i a) j = if j < i.toNat then val a j else y.toNat * w.toNat ^ (j - i.toNat) % P
  | 0, y, i, a, hm, hs, hi, hy => by
    have : ¬ i < n := fun e => by have := USize.lt_iff_toNat_lt.mp e; omega
    rw [powersFrom, dite_eq_right this]
    exact ⟨by omega, fun j hj => by rw [ite_eq_left (by omega)]⟩
  | m + 1, y, i, a, hm, hs, hi, hy => by
    have hlt : i < n := USize.lt_iff_toNat_lt.mpr (by omega)
    have h1 := step_eq hlt
    obtain ⟨p, q⟩ := powersFrom_spec w n hn m (mulm y w) (i + 1) (a.push y) (by omega) (by rw [Array.size_push]; omega) (by omega)
      (by rw [mulm_eq]; exact Nat.mod_lt _ (by decide))
    rw [powersFrom, dite_eq_left hlt]
    refine ⟨p, fun j hj => ?_⟩
    rw [q j hj, h1, push_val, hs]
    by_cases c : j < i.toNat
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left c]
    · rw [ite_eq_right c]
      by_cases e : j = i.toNat
      · rw [ite_eq_left (by omega), ite_eq_left e, e, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hy]
      · rw [ite_eq_right (by omega), mulm_eq, Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_succ',
          show (j - (i.toNat + 1)).succ = j - i.toNat by omega]

/-! ### The transform is the evaluation -/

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

/-- The value of the polynomial with the coefficients `a` below `2^m` at place `x` of the code on `2^n` points. -/
def at2 (m n : Nat) (a : Nat → Nat) (x : Nat) : Nat := sumR (fun j => a j * rootN n ^ (x * j)) (2 ^ m) % P

theorem rootN_sq (n : Nat) (hn : n + 1 ≤ 27) : rootN (n + 1) ^ 2 % P = rootN n := by
  rw [rootN_eq, rootN_eq, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.pow_succ, show (27 - (n + 1)).succ = 27 - n by omega]

theorem rootN_pow (n : Nat) : ∀ e, n + e ≤ 27 → rootN (n + e) ^ 2 ^ e % P = rootN n
  | 0, _ => by
    rw [Nat.pow_zero, Nat.pow_one, Nat.add_zero, rootN_eq, Nat.mod_mod]
  | e + 1, h => by
    rw [Nat.pow_succ', Nat.pow_mul, Nat.pow_mod, ← Nat.add_assoc, rootN_sq (n + e) (by omega), rootN_pow n e (by omega)]

/-- The even or the odd coefficients, at the place `x = y + 2^n q`. -/
theorem half (m n : Nat) (hn : n + 1 ≤ 27) (a : Nat → Nat) (par y q : Nat) : at2 m n (fun i => a (2 * i + par)) y =
    sumR (fun i => a (2 * i + par) * rootN (n + 1) ^ ((y + 2 ^ n * q) * (2 * i))) (2 ^ m) % P := by
  have hw1 := rootN_half (n + 1) (by omega) hn
  rw [Nat.add_sub_cancel] at hw1
  have hw2 : rootN (n + 1) ^ (2 * 2 ^ n) % P = 1 := by
    rw [Nat.pow_mul', Nat.pow_mod, hw1]; exact pm1_sq
  unfold at2
  apply sumR_congr_mod
  intro i _
  rw [Nat.mul_mod, ← rootN_sq n hn, Nat.pow_two, pow_shift (rootN (n + 1)) y q i (2 ^ n) hw2, ← Nat.mul_mod]

theorem at2_split (m n : Nat) (a : Nat → Nat) (x : Nat) : at2 (m + 1) n a x =
    (sumR (fun i => a (2 * i + 0) * rootN n ^ (x * (2 * i))) (2 ^ m) +
      rootN n ^ x * sumR (fun i => a (2 * i + 1) * rootN n ^ (x * (2 * i))) (2 ^ m)) % P := by
  unfold at2
  rw [Nat.pow_succ', sumR_split, ← sumR_mul]
  simp only [Nat.add_zero]
  congr 2
  apply sumR_congr
  intro i _
  show a (2 * i + 1) * rootN n ^ (x * (2 * i + 1)) = _
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (rootN n ^ (x * (2 * i))), Nat.mul_left_comm]

theorem at2_lo (m n : Nat) (hn : n + 1 ≤ 27) (a : Nat → Nat) (x : Nat) : at2 (m + 1) (n + 1) a x =
    (at2 m n (fun i => a (2 * i)) x + at2 m n (fun i => a (2 * i + 1)) x * (rootN (n + 1) ^ x % P) % P) % P := by
  rw [at2_split, half m n hn a 1 x 0, show at2 m n (fun i => a (2 * i)) x = _ from half m n hn a 0 x 0]
  simp only [Nat.mul_zero, Nat.add_zero]
  rw [Nat.mul_comm (_ % P) (rootN (n + 1) ^ x % P)]
  exact (combine_lo _ _ _).symm

theorem at2_hi (m n : Nat) (hn : n + 1 ≤ 27) (a : Nat → Nat) (x : Nat) : at2 (m + 1) (n + 1) a (2 ^ n + x) =
    (at2 m n (fun i => a (2 * i)) x + P - at2 m n (fun i => a (2 * i + 1)) x * (rootN (n + 1) ^ x % P) % P) % P := by
  have hw1 := rootN_half (n + 1) (by omega) hn
  rw [Nat.add_sub_cancel] at hw1
  rw [at2_split, half m n hn a 1 x 1, show at2 m n (fun i => a (2 * i)) x = _ from half m n hn a 0 x 1]
  simp only [Nat.mul_one]
  rw [Nat.mul_comm (_ % P) (rootN (n + 1) ^ x % P), Nat.add_comm (2 ^ n) x, Nat.pow_add]
  exact (combine_hi _ _ _ _ hw1).symm

theorem at2_zero (n : Nat) (a : Nat → Nat) (x : Nat) : at2 0 n a x = a 0 % P := by
  show (0 + a 0 * rootN n ^ (x * 0)) % P = _
  rw [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]

theorem at2_congr (m n : Nat) {a b : Nat → Nat} (h : ∀ i, i < 2 ^ m → a i = b i) (x : Nat) : at2 m n a x = at2 m n b x := by
  unfold at2
  rw [sumR_congr fun i hi => by rw [h i hi]]

/-- What `join` makes of the four entries `v0 .. v3` with the points `t`, `u0`, `u1`. -/
def quad0 (t u0 v0 v1 v2 v3 : Nat) : Nat := ((v0 + v1 * t % P) % P + (v2 + v3 * t % P) % P * u0 % P) % P
def quad1 (t u1 v0 v1 v2 v3 : Nat) : Nat := ((v0 + P - v1 * t % P) % P + (v2 + P - v3 * t % P) % P * u1 % P) % P
def quad2 (t u0 v0 v1 v2 v3 : Nat) : Nat := ((v0 + v1 * t % P) % P + P - (v2 + v3 * t % P) % P * u0 % P) % P
def quad3 (t u1 v0 v1 v2 v3 : Nat) : Nat := ((v0 + P - v1 * t % P) % P + P - (v2 + P - v3 * t % P) % P * u1 % P) % P

/-- One step of `join`. -/
theorem join_step {N : Nat} {off q : USize} (hN : N < 2 ^ 32) (hr : off.toNat + 4 * q.toNat ≤ N) (lo hi : Array UInt32)
    (hl : lo.size < 2 ^ 32) (hh : hi.size < 2 ^ 32) (i : USize) (a : Array UInt32) (hlt : i < q) (ha : Res N a) :
    ∃ b, join lo hi off q i a = join lo hi off q (i + 1) b ∧ Res N b ∧ ∀ j, val b j =
      if j = off.toNat + 3 * q.toNat + i.toNat then quad3 (val lo i.toNat) (val hi (q.toNat + i.toNat)) (val a (off.toNat + i.toNat))
        (val a (off.toNat + q.toNat + i.toNat)) (val a (off.toNat + 2 * q.toNat + i.toNat)) (val a (off.toNat + 3 * q.toNat + i.toNat))
      else if j = off.toNat + 2 * q.toNat + i.toNat then quad2 (val lo i.toNat) (val hi i.toNat) (val a (off.toNat + i.toNat))
        (val a (off.toNat + q.toNat + i.toNat)) (val a (off.toNat + 2 * q.toNat + i.toNat)) (val a (off.toNat + 3 * q.toNat + i.toNat))
      else if j = off.toNat + q.toNat + i.toNat then quad1 (val lo i.toNat) (val hi (q.toNat + i.toNat)) (val a (off.toNat + i.toNat))
        (val a (off.toNat + q.toNat + i.toNat)) (val a (off.toNat + 2 * q.toNat + i.toNat)) (val a (off.toNat + 3 * q.toNat + i.toNat))
      else if j = off.toNat + i.toNat then quad0 (val lo i.toNat) (val hi i.toNat) (val a (off.toNat + i.toNat))
        (val a (off.toNat + q.toNat + i.toNat)) (val a (off.toNat + 2 * q.toNat + i.toNat)) (val a (off.toNat + 3 * q.toNat + i.toNat))
      else val a j := by
  have hi' : i.toNat < q.toNat := USize.lt_iff_toNat_lt.mp hlt
  have hsz : a.size < 2 ^ 32 := by rw [ha.1]; exact hN
  have e0 : (off + i).toNat = off.toNat + i.toNat := uadd (by omega)
  have o1 : (off + q).toNat = off.toNat + q.toNat := uadd (by omega)
  have o2 : (off + q + q).toNat = off.toNat + 2 * q.toNat := by rw [uadd (by omega), o1]; omega
  have o3 : (off + q + q + q).toNat = off.toNat + 3 * q.toNat := by rw [uadd (by omega), o2]; omega
  have e1 : (off + q + i).toNat = off.toNat + q.toNat + i.toNat := by rw [uadd (by omega), o1]
  have e2 : (off + q + q + i).toNat = off.toNat + 2 * q.toNat + i.toNat := by rw [uadd (by omega), o2]
  have e3 : (off + q + q + q + i).toNat = off.toNat + 3 * q.toNat + i.toNat := by rw [uadd (by omega), o3]
  have eq : (q + i).toNat = q.toNat + i.toNat := uadd (by omega)
  rw [join, dite_eq_left hlt]
  dsimp only
  -- the four values
  have mod_lt : ∀ m, m % P < P := fun m => Nat.mod_lt _ (by decide)
  have v0 : (rd a (off + i)).toNat = val a (off.toNat + i.toNat) := by rw [rd_eq a _ hsz, e0]
  have v1 : (mulm (rd a (off + q + i)) (rd lo i)).toNat = val a (off.toNat + q.toNat + i.toNat) * val lo i.toNat % P := by
    rw [mulm_eq, rd_eq a _ hsz, rd_eq lo _ hl, e1]
  have v2 : (rd a (off + q + q + i)).toNat = val a (off.toNat + 2 * q.toNat + i.toNat) := by rw [rd_eq a _ hsz, e2]
  have v3 : (mulm (rd a (off + q + q + q + i)) (rd lo i)).toNat = val a (off.toNat + 3 * q.toNat + i.toNat) * val lo i.toNat % P := by
    rw [mulm_eq, rd_eq a _ hsz, rd_eq lo _ hl, e3]
  have l0 : (rd a (off + i)).toNat < P := by rw [v0]; exact ha.2 _
  have l1 : (mulm (rd a (off + q + i)) (rd lo i)).toNat < P := by rw [v1]; exact mod_lt _
  have l2 : (rd a (off + q + q + i)).toNat < P := by rw [v2]; exact ha.2 _
  have l3 : (mulm (rd a (off + q + q + q + i)) (rd lo i)).toNat < P := by rw [v3]; exact mod_lt _
  generalize rd a (off + i) = a0 at *
  generalize mulm (rd a (off + q + i)) (rd lo i) = a1 at *
  generalize rd a (off + q + q + i) = a2 at *
  generalize mulm (rd a (off + q + q + q + i)) (rd lo i) = a3 at *
  have w0 := addm_eq a0 a1 l0 l1
  have w1 := subm_eq a0 a1 l0 l1
  have w2 : (mulm (addm a2 a3) (rd hi i)).toNat = (a2.toNat + a3.toNat) % P * val hi i.toNat % P := by
    rw [mulm_eq, addm_eq a2 a3 l2 l3, rd_eq hi _ hh]
  have w3 : (mulm (subm a2 a3) (rd hi (q + i))).toNat = (a2.toNat + P - a3.toNat) % P * val hi (q.toNat + i.toNat) % P := by
    rw [mulm_eq, subm_eq a2 a3 l2 l3, rd_eq hi _ hh, eq]
  have m0 : (addm a0 a1).toNat < P := by rw [w0]; exact mod_lt _
  have m1 : (subm a0 a1).toNat < P := by rw [w1]; exact mod_lt _
  have m2 : (mulm (addm a2 a3) (rd hi i)).toNat < P := by rw [w2]; exact mod_lt _
  have m3 : (mulm (subm a2 a3) (rd hi (q + i))).toNat < P := by rw [w3]; exact mod_lt _
  generalize addm a0 a1 = b0 at *
  generalize subm a0 a1 = b1 at *
  generalize mulm (addm a2 a3) (rd hi i) = b2 at *
  generalize mulm (subm a2 a3) (rd hi (q + i)) = b3 at *
  have x0 := addm_eq b0 b2 m0 m2
  have x1 := addm_eq b1 b3 m1 m3
  have x2 := subm_eq b0 b2 m0 m2
  have x3 := subm_eq b1 b3 m1 m3
  rw [w0, w2, v0, v1, v2, v3] at x0 x2
  rw [w1, w3, v0, v1, v2, v3] at x1 x3
  have r0 := ha.wr hN (off + i) (addm b0 b2) (by omega) (by rw [x0]; exact mod_lt _)
  have t0 : ∀ j, val (wr a (off + i) (addm b0 b2)) j = if j = off.toNat + i.toNat then (addm b0 b2).toNat else val a j := fun j => by
    rw [wr_val a _ _ (by rw [ha.1]; exact hN) (by rw [ha.1]; omega), e0]
  generalize wr a (off + i) (addm b0 b2) = A0 at *
  have r1 := r0.wr hN (off + q + i) (addm b1 b3) (by omega) (by rw [x1]; exact mod_lt _)
  have t1 : ∀ j, val (wr A0 (off + q + i) (addm b1 b3)) j = if j = off.toNat + q.toNat + i.toNat then (addm b1 b3).toNat else val A0 j := fun j => by
    rw [wr_val A0 _ _ (by rw [r0.1]; exact hN) (by rw [r0.1]; omega), e1]
  generalize wr A0 (off + q + i) (addm b1 b3) = A1 at *
  have r2 := r1.wr hN (off + q + q + i) (subm b0 b2) (by omega) (by rw [x2]; exact mod_lt _)
  have t2 : ∀ j, val (wr A1 (off + q + q + i) (subm b0 b2)) j = if j = off.toNat + 2 * q.toNat + i.toNat then (subm b0 b2).toNat else val A1 j := fun j => by
    rw [wr_val A1 _ _ (by rw [r1.1]; exact hN) (by rw [r1.1]; omega), e2]
  generalize wr A1 (off + q + q + i) (subm b0 b2) = A2 at *
  have r3 := r2.wr hN (off + q + q + q + i) (subm b1 b3) (by omega) (by rw [x3]; exact mod_lt _)
  have t3 : ∀ j, val (wr A2 (off + q + q + q + i) (subm b1 b3)) j = if j = off.toNat + 3 * q.toNat + i.toNat then (subm b1 b3).toNat else val A2 j := fun j => by
    rw [wr_val A2 _ _ (by rw [r2.1]; exact hN) (by rw [r2.1]; omega), e3]
  generalize wr A2 (off + q + q + q + i) (subm b1 b3) = A3 at *
  refine ⟨A3, rfl, r3, fun j => ?_⟩
  rw [t3, t2, t1, t0, x0, x1, x2, x3]
  rfl

theorem join_spec {N : Nat} {off q : USize} (hN : N < 2 ^ 32) (hr : off.toNat + 4 * q.toNat ≤ N) (lo hi : Array UInt32)
    (hl : lo.size < 2 ^ 32) (hh : hi.size < 2 ^ 32) : ∀ (n : Nat) (i : USize) (a : Array UInt32), q.toNat - i.toNat = n → i.toNat ≤ q.toNat →
    Res N a → Res N (join lo hi off q i a) ∧
      (∀ j, (∀ x, i.toNat ≤ x → x < q.toNat → j ≠ off.toNat + x ∧ j ≠ off.toNat + q.toNat + x ∧ j ≠ off.toNat + 2 * q.toNat + x ∧
        j ≠ off.toNat + 3 * q.toNat + x) → val (join lo hi off q i a) j = val a j) ∧
      ∀ x, i.toNat ≤ x → x < q.toNat →
        val (join lo hi off q i a) (off.toNat + x) = quad0 (val lo x) (val hi x) (val a (off.toNat + x))
          (val a (off.toNat + q.toNat + x)) (val a (off.toNat + 2 * q.toNat + x)) (val a (off.toNat + 3 * q.toNat + x)) ∧
        val (join lo hi off q i a) (off.toNat + q.toNat + x) = quad1 (val lo x) (val hi (q.toNat + x)) (val a (off.toNat + x))
          (val a (off.toNat + q.toNat + x)) (val a (off.toNat + 2 * q.toNat + x)) (val a (off.toNat + 3 * q.toNat + x)) ∧
        val (join lo hi off q i a) (off.toNat + 2 * q.toNat + x) = quad2 (val lo x) (val hi x) (val a (off.toNat + x))
          (val a (off.toNat + q.toNat + x)) (val a (off.toNat + 2 * q.toNat + x)) (val a (off.toNat + 3 * q.toNat + x)) ∧
        val (join lo hi off q i a) (off.toNat + 3 * q.toNat + x) = quad3 (val lo x) (val hi (q.toNat + x)) (val a (off.toNat + x))
          (val a (off.toNat + q.toNat + x)) (val a (off.toNat + 2 * q.toNat + x)) (val a (off.toNat + 3 * q.toNat + x)) := by
  intro n
  induction n with
  | zero =>
    intro i a hn hi' ha
    have hlt : ¬ i < q := fun e => by have := USize.lt_iff_toNat_lt.mp e; omega
    rw [join, dite_eq_right hlt]
    exact ⟨ha, fun _ _ => rfl, fun x h1 h2 => by omega⟩
  | succ n ih =>
    intro i a hn hi' ha
    have hlt : i < q := USize.lt_iff_toNat_lt.mpr (by omega)
    have h1 := step_eq hlt
    have n1 : q.toNat - (i + 1).toNat = n := by omega
    have n2 : (i + 1).toNat ≤ q.toNat := by omega
    obtain ⟨b, eb, rb, at'⟩ := join_step hN hr lo hi hl hh i a hlt ha
    rw [eb]
    obtain ⟨r, out, inn⟩ := ih (i + 1) b n1 n2 rb
    refine ⟨r, fun j hj => ?_, fun x hx1 hx2 => ?_⟩
    · have := hj i.toNat (Nat.le_refl _) (by omega)
      rw [out j fun x h1 h2 => hj x (by omega) h2, at', ite_eq_right this.2.2.2, ite_eq_right this.2.2.1, ite_eq_right this.2.1,
        ite_eq_right this.1]
    · by_cases e : x = i.toNat
      · subst e
        rw [out _ fun x h1 h2 => by omega, out _ fun x h1 h2 => by omega, out _ fun x h1 h2 => by omega, out _ fun x h1 h2 => by omega]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
        · rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
        · rw [at', ite_eq_right (by omega), ite_eq_left rfl]
        · rw [at', ite_eq_left rfl]
      · obtain ⟨p0, p1, p2, p3⟩ := inn x (by omega) hx2
        have same : ∀ k, k = 0 ∨ k = q.toNat ∨ k = 2 * q.toNat ∨ k = 3 * q.toNat →
            val b (off.toNat + k + x) = val a (off.toNat + k + x) := fun k hk => by
          rw [at', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have s0 := same 0 (by omega)
        have s1 := same q.toNat (by omega)
        have s2 := same (2 * q.toNat) (by omega)
        have s3 := same (3 * q.toNat) (by omega)
        rw [Nat.add_zero] at s0
        rw [s0, s1, s2, s3] at p0 p1 p2 p3
        exact ⟨p0, p1, p2, p3⟩

/-- The transform's values are the code's on `2^(n + e)` points at the places `c`, `c + 2^e` and so on, where `tw` has at `m` the points
`c + 2^e x` of the code on `2^(m + 1 + e)`. -/
theorem transform_spec {N : Nat} (hN : N < 2 ^ 32) (tw : Array (Array UInt32)) (e c : Nat) (src : Array UInt32) (hs : src.size < 2 ^ 32)
    (hsv : ∀ j, val src j < P) : ∀ (n : Nat) (so st off len : USize) (a : Array UInt32), n + e ≤ 27 →
      (∀ m, m < n → (tw.getD m #[]).size < 2 ^ 32 ∧ ∀ x, x < 2 ^ m → val (tw.getD m #[]) x = rootN (m + e + 1) ^ (c + 2 ^ e * x) % P) →
      len.toNat = 2 ^ n → off.toNat + 2 ^ n ≤ N → so.toNat + st.toNat * (2 ^ n - 1) < 2 ^ 32 → Res N a →
      Res N (transform tw src n so st off len a) ∧
        (∀ j, (j < off.toNat ∨ off.toNat + 2 ^ n ≤ j) → val (transform tw src n so st off len a) j = val a j) ∧
        ∀ x, x < 2 ^ n → val (transform tw src n so st off len a) (off.toNat + x) =
          at2 n (n + e) (fun i => val src (so.toNat + st.toNat * i)) (c + 2 ^ e * x)
  | 0, so, st, off, len, a, _, _, _, hr, _, ha => by
    have hsz : a.size < 2 ^ 32 := by rw [ha.1]; exact hN
    refine ⟨ha.wr hN _ _ (by omega) (by rw [rd_eq src _ hs]; exact hsv _), fun j hj => ?_, fun x hx => ?_⟩
    · show val (wr a _ _) j = _
      rw [wr_val a _ _ hsz (by rw [ha.1]; omega), ite_eq_right (by omega)]
    · show val (wr a _ _) _ = _
      rw [wr_val a _ _ hsz (by rw [ha.1]; omega), ite_eq_left (by omega), rd_eq src _ hs, at2_zero, Nat.mul_zero, Nat.add_zero,
        Nat.mod_eq_of_lt (hsv _)]
  | 1, so, st, off, len, a, hn, ht, _, hr, hb, ha => by
    have hsz : a.size < 2 ^ 32 := by rw [ha.1]; exact hN
    have e1 : (off + 1).toNat = off.toNat + 1 := by rw [uadd (by rw [uone]; omega), uone]
    have e2 : (so + st).toNat = so.toNat + st.toNat := uadd (by omega)
    have uz : (0 : USize).toNat = 0 := by simp
    obtain ⟨tz, tv⟩ := ht 0 (by decide)
    have hu : (rd src so).toNat = val src so.toNat := rd_eq src _ hs
    have hv : (mulm (rd src (so + st)) (rd (tw.getD 0 #[]) 0)).toNat =
        val src (so.toNat + st.toNat) * (rootN (0 + e + 1) ^ c % P) % P := by
      rw [mulm_eq, rd_eq src _ hs, rd_eq _ _ tz, e2, uz, tv 0 (by decide), show c + 2 ^ e * 0 = c from rfl]
    have hul : (rd src so).toNat < P := by rw [hu]; exact hsv _
    have hvl : (mulm (rd src (so + st)) (rd (tw.getD 0 #[]) 0)).toNat < P := by rw [hv]; exact Nat.mod_lt _ (by decide)
    show Res N (wr (wr a off (addm (rd src so) (mulm (rd src (so + st)) (rd (tw.getD 0 #[]) 0)))) (off + 1)
      (subm (rd src so) (mulm (rd src (so + st)) (rd (tw.getD 0 #[]) 0)))) ∧ _
    have hA := addm_eq _ _ hul hvl
    have hS := subm_eq _ _ hul hvl
    rw [hu, hv] at hA hS
    have r1 := ha.wr hN off (addm (rd src so) (mulm (rd src (so + st)) (rd (tw.getD 0 #[]) 0))) (by omega)
      (by rw [hA]; exact Nat.mod_lt _ (by decide))
    have lo := at2_lo 0 (0 + e) (by omega) (fun i => val src (so.toNat + st.toNat * i)) c
    have hi := at2_hi 0 (0 + e) (by omega) (fun i => val src (so.toNat + st.toNat * i)) c
    rw [at2_zero, at2_zero] at lo hi
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one, Nat.mod_eq_of_lt (hsv _)] at lo hi hA hS
    refine ⟨r1.wr hN _ _ (by omega) (by rw [hS]; exact Nat.mod_lt _ (by decide)), fun j hj => ?_, fun x hx => ?_⟩
    · show val (wr (wr a _ _) _ _) j = _
      rw [wr_val _ _ _ (by rw [r1.1]; exact hN) (by rw [r1.1]; omega), wr_val a _ _ hsz (by rw [ha.1]; omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    · show val (wr (wr a _ _) _ _) _ = _
      rw [wr_val _ _ _ (by rw [r1.1]; exact hN) (by rw [r1.1]; omega), wr_val a _ _ hsz (by rw [ha.1]; omega), hA, hS, e1]
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), show c + 2 ^ e * 0 = c from rfl, Nat.add_comm 1 e, lo]
      · rw [ite_eq_left rfl, Nat.mul_one, Nat.add_comm 1 e, Nat.add_comm c, hi]
  | n + 2, so, st, off, len, a, hn, ht, hl, hr, hb, ha => by
    have p2 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [Nat.pow_add]; omega
    have p1 : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
    have pos := Nat.two_pow_pos n
    have hq : (len / 2 / 2).toNat = 2 ^ n := by rw [uhalf, uhalf, hl]; omega
    have hb' : so.toNat + st.toNat * 3 + 4 * (st.toNat * (2 ^ n - 1)) < 2 ^ 32 := by
      have e' : st.toNat * (2 ^ (n + 2) - 1) = st.toNat * 3 + 4 * (st.toNat * (2 ^ n - 1)) := by
        rw [show 2 ^ (n + 2) - 1 = 3 + 4 * (2 ^ n - 1) by omega, Nat.mul_add, Nat.mul_left_comm]
      rw [e', ← Nat.add_assoc] at hb
      exact hb
    -- the strides; `4 st` itself is below `2^32` only where a transform of a stride has a second entry, so it is taken as a remainder
    have es2 : (st + st).toNat = 2 * st.toNat := by rw [uadd (by omega)]; omega
    have f1 : (so + st).toNat = so.toNat + st.toNat := uadd (by omega)
    have f2 : (so + (st + st)).toNat = so.toNat + 2 * st.toNat := by rw [uadd (by omega), es2]
    have f3 : (so + (st + st) + st).toNat = so.toNat + 3 * st.toNat := by rw [uadd (by omega), f2]; omega
    have g1 : (off + len / 2 / 2).toNat = off.toNat + 2 ^ n := by rw [uadd (by omega), hq]
    have g2 : (off + len / 2 / 2 + len / 2 / 2).toNat = off.toNat + 2 * 2 ^ n := by rw [uadd (by omega), g1, hq]; omega
    have g3 : (off + len / 2 / 2 + len / 2 / 2 + len / 2 / 2).toNat = off.toNat + 3 * 2 ^ n := by rw [uadd (by omega), g2, hq]; omega
    obtain ⟨tz0, tv0⟩ := ht n (by omega)
    obtain ⟨tz1, tv1⟩ := ht (n + 1) (by omega)
    show Res N (join (tw.getD n #[]) (tw.getD (n + 1) #[]) off (len / 2 / 2) 0
      (transform tw src n (so + (st + st) + st) (st + st + (st + st)) (off + len / 2 / 2 + len / 2 / 2 + len / 2 / 2) (len / 2 / 2)
        (transform tw src n (so + st) (st + st + (st + st)) (off + len / 2 / 2 + len / 2 / 2) (len / 2 / 2)
          (transform tw src n (so + (st + st)) (st + st + (st + st)) (off + len / 2 / 2) (len / 2 / 2)
            (transform tw src n so (st + st + (st + st)) off (len / 2 / 2) a))))) ∧ _
    have stride : ∀ s : Nat, s ≤ so.toNat + 3 * st.toNat → s + (st + st + (st + st)).toNat * (2 ^ n - 1) < 2 ^ 32 ∧
        ∀ i, i < 2 ^ n → s + (st + st + (st + st)).toNat * i = s + st.toNat * (4 * i) := by
      intro s hs'
      by_cases hn0 : n = 0
      · subst hn0
        refine ⟨by omega, fun i hi => ?_⟩
        rw [show i = 0 by omega]
        rfl
      · have two : 2 ≤ 2 ^ n := by
          have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ n by omega)
          omega
        have hs1 : st.toNat ≤ st.toNat * (2 ^ n - 1) := Nat.le_mul_of_pos_right _ (by omega)
        have es4 : (st + st + (st + st)).toNat = 4 * st.toNat := by rw [uadd (by omega), es2]; omega
        rw [es4]
        refine ⟨by rw [Nat.mul_assoc]; omega, fun i _ => by rw [Nat.mul_comm 4, Nat.mul_assoc]⟩
    have ht' : ∀ m, m < n → (tw.getD m #[]).size < 2 ^ 32 ∧ ∀ x, x < 2 ^ m → val (tw.getD m #[]) x = rootN (m + e + 1) ^ (c + 2 ^ e * x) % P :=
      fun m hm => ht m (by omega)
    obtain ⟨r0, o0, i0⟩ := transform_spec hN tw e c src hs hsv n so (st + st + (st + st)) off (len / 2 / 2) a (by omega) ht' hq (by omega)
      (stride _ (by omega)).1 ha
    obtain ⟨r1, o1, i1⟩ := transform_spec hN tw e c src hs hsv n (so + (st + st)) (st + st + (st + st)) (off + len / 2 / 2) (len / 2 / 2) _
      (by omega) ht' hq (by omega) (stride _ (by omega)).1 r0
    obtain ⟨r2, o2, i2⟩ := transform_spec hN tw e c src hs hsv n (so + st) (st + st + (st + st)) (off + len / 2 / 2 + len / 2 / 2)
      (len / 2 / 2) _ (by omega) ht' hq (by omega) (stride _ (by omega)).1 r1
    obtain ⟨r3, o3, i3⟩ := transform_spec hN tw e c src hs hsv n (so + (st + st) + st) (st + st + (st + st))
      (off + len / 2 / 2 + len / 2 / 2 + len / 2 / 2) (len / 2 / 2) _ (by omega) ht' hq (by omega) (stride _ (by omega)).1 r2
    have uz : (0 : USize).toNat = 0 := by simp
    obtain ⟨r, out, inn⟩ := join_spec (off := off) (q := len / 2 / 2) hN (by omega) _ _ tz0 tz1 _ 0 _ rfl (by omega) r3
    rw [g1] at o1 i1
    rw [g2] at o2 i2
    rw [g3] at o3 i3
    rw [hq, uz] at out inn
    -- the four quarters, before they are joined
    let f : Nat → Nat := fun i => val src (so.toNat + st.toNat * i)
    have quarter : ∀ (s d x : Nat), s = so.toNat + d * st.toNat → d ≤ 3 → at2 n (n + e) (fun i => val src (s + (st + st + (st + st)).toNat * i)) x =
        at2 n (n + e) (fun i => f (4 * i + d)) x := fun s d x hs' hd => by
      apply at2_congr
      intro i hi
      have hds : d * st.toNat ≤ 3 * st.toNat := Nat.mul_le_mul_right _ hd
      show _ = val src (so.toNat + st.toNat * (4 * i + d))
      rw [(stride s (by omega)).2 i hi, hs', Nat.mul_add, Nat.mul_comm st.toNat d]
      congr 1
      omega
    refine ⟨r, fun j hj => ?_, fun x hx => ?_⟩
    · show val (join _ _ _ _ _ _) j = _
      rw [out j fun x _ h2 => by omega, o3 j (by omega), o2 j (by omega), o1 j (by omega), o0 j (by omega)]
    · show val (join _ _ _ _ _ _) _ = _
      obtain ⟨k, y, hy, hk, rfl⟩ : ∃ k y, y < 2 ^ n ∧ k < 4 ∧ x = k * 2 ^ n + y :=
        ⟨x / 2 ^ n, x % 2 ^ n, Nat.mod_lt _ pos, by rw [Nat.div_lt_iff_lt_mul pos]; omega, by rw [Nat.mul_comm]; exact (Nat.div_add_mod ..).symm⟩
      obtain ⟨j0, j1, j2, j3⟩ := inn y (by omega) hy
      have q0 : val _ (off.toNat + y) = _ := (o3 (off.toNat + y) (by omega)).trans ((o2 _ (by omega)).trans ((o1 _ (by omega)).trans
        ((i0 y hy).trans (quarter _ 0 _ (by omega) (by decide)))))
      have q1 : val _ (off.toNat + 2 ^ n + y) = _ := (o3 (off.toNat + 2 ^ n + y) (by omega)).trans ((o2 _ (by omega)).trans
        ((i1 y hy).trans (quarter _ 2 _ f2 (by decide))))
      have q2 : val _ (off.toNat + 2 * 2 ^ n + y) = _ := (o3 (off.toNat + 2 * 2 ^ n + y) (by omega)).trans
        ((i2 y hy).trans (quarter _ 1 _ (by omega) (by decide)))
      have q3 : val _ (off.toNat + 3 * 2 ^ n + y) = _ := (i3 y hy).trans (quarter _ 3 _ f3 (by decide))
      rw [q0, q1, q2, q3, tv0 y hy] at j0 j1 j2 j3
      rw [tv1 y (by omega)] at j0 j2
      rw [tv1 (2 ^ n + y) (by omega)] at j1 j3
      -- the places of the four
      have z1 : c + 2 ^ e * (2 ^ n + y) = 2 ^ (n + e) + (c + 2 ^ e * y) := by
        rw [Nat.mul_add, ← Nat.pow_add, Nat.add_comm e n, Nat.add_left_comm]
      have z2 : ∀ z, c + 2 ^ e * (2 * 2 ^ n + z) = 2 ^ (n + 1 + e) + (c + 2 ^ e * z) := fun z => by
        rw [← p1, Nat.mul_add, ← Nat.pow_add, Nat.add_comm e (n + 1), Nat.add_left_comm]
      have nn : n + 2 + e = n + e + 1 + 1 := by omega
      have n1 : n + 1 + e = n + e + 1 := by omega
      have ev : ∀ z, at2 (n + 1) (n + e + 1) (fun i => f (2 * i)) (c + 2 ^ e * z) =
          (at2 n (n + e) (fun i => f (4 * i + 0)) (c + 2 ^ e * z) +
            at2 n (n + e) (fun i => f (4 * i + 2)) (c + 2 ^ e * z) * (rootN (n + e + 1) ^ (c + 2 ^ e * z) % P) % P) % P := fun z => by
        rw [at2_lo n (n + e) (by omega)]
        simp only [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.add_zero]
      have ev' : ∀ z, at2 (n + 1) (n + e + 1) (fun i => f (2 * i)) (2 ^ (n + e) + (c + 2 ^ e * z)) =
          (at2 n (n + e) (fun i => f (4 * i + 0)) (c + 2 ^ e * z) + P -
            at2 n (n + e) (fun i => f (4 * i + 2)) (c + 2 ^ e * z) * (rootN (n + e + 1) ^ (c + 2 ^ e * z) % P) % P) % P := fun z => by
        rw [at2_hi n (n + e) (by omega)]
        simp only [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.add_zero]
      have od : ∀ z, at2 (n + 1) (n + e + 1) (fun i => f (2 * i + 1)) (c + 2 ^ e * z) =
          (at2 n (n + e) (fun i => f (4 * i + 1)) (c + 2 ^ e * z) +
            at2 n (n + e) (fun i => f (4 * i + 3)) (c + 2 ^ e * z) * (rootN (n + e + 1) ^ (c + 2 ^ e * z) % P) % P) % P := fun z => by
        rw [at2_lo n (n + e) (by omega)]
        simp only [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      have od' : ∀ z, at2 (n + 1) (n + e + 1) (fun i => f (2 * i + 1)) (2 ^ (n + e) + (c + 2 ^ e * z)) =
          (at2 n (n + e) (fun i => f (4 * i + 1)) (c + 2 ^ e * z) + P -
            at2 n (n + e) (fun i => f (4 * i + 3)) (c + 2 ^ e * z) * (rootN (n + e + 1) ^ (c + 2 ^ e * z) % P) % P) % P := fun z => by
        rw [at2_hi n (n + e) (by omega)]
        simp only [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      have nr : n + 1 + e + 1 = n + e + 1 + 1 := by omega
      rw [nr] at j0 j1 j2 j3
      rw [nn]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · rw [Nat.zero_mul, Nat.zero_add, j0, at2_lo (n + 1) (n + e + 1) (by omega), ev, od]
        rfl
      · rw [Nat.one_mul, ← Nat.add_assoc, j1, z1, at2_lo (n + 1) (n + e + 1) (by omega), ev', od']
        rfl
      · rw [← Nat.add_assoc, j2, z2, n1, at2_hi (n + 1) (n + e + 1) (by omega), ev, od]
        rfl
      · rw [show off.toNat + (3 * 2 ^ n + y) = off.toNat + 3 * 2 ^ n + y by omega, j3,
          show 3 * 2 ^ n + y = 2 * 2 ^ n + (2 ^ n + y) by omega, z2, n1, at2_hi (n + 1) (n + e + 1) (by omega), z1, ev', od']
        rfl

/-! ## The words, computed -/

/-- `cellOf` by shifts of machine words. -/
def cellFast (base nch r : Nat) (g : Gate) (h : HashRow) (b u : Nat) : Bool :=
  match b with
  | 0 => if u < 64 then (UInt64.ofNat g.kappa >>> UInt64.ofNat u) &&& 1 == 1 else g.kappa.testBit u
  | 4 => cellOf base nch r g h 4 u
  | b =>
    let s := 16 * (b - 1) + u / 4
    decide (s / 12 < 4) && decide (s % 12 < nch) && decide (g.addr (s / 12) >>> (2 * (s % 12)) % 4 = u % 4)

theorem bit_word (k u : Nat) (hu : u < 64) : ((UInt64.ofNat k >>> UInt64.ofNat u) &&& 1 == 1) = k.testBit u := by
  have e : ((UInt64.ofNat k >>> UInt64.ofNat u) &&& 1).toNat = k % 2 ^ 64 / 2 ^ u % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show u < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt hu, Nat.shiftRight_eq_div_pow]
    exact Nat.and_one_is_mod _
  have t := Nat.testBit_mod_two_pow k 64 u
  rw [decide_eq_true hu, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq] at t
  rw [← t, ← e, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact UInt64.toNat_inj.symm

theorem cellOf_eq_fast : @cellOf = @cellFast := by
  funext base nch r g h b u
  unfold cellFast
  split
  · split
    · rename_i hu
      rw [bit_word _ _ hu]; rfl
    · rfl
  · rfl
  · rename_i h0 h4
    dsimp only
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    match b, h0, h4 with
    | 1, _, _ | 2, _, _ | 3, _, _ | _ + 5, _, _ => rfl
    | 0, h, _ => exact absurd rfl h
    | 4, _, h => exact absurd rfl h

/-- The `n` last of the 32 entries of a row that are in one word: the cells `l`, `l + 2` and so on of a block. -/
def rowEntries (base nch r : Nat) (g : Gate) (h : HashRow) (b l : Nat) : Nat → Array UInt32 → Array UInt32
  | 0, a => a
  | n + 1, a => rowEntries base nch r g h b l n (a.push (cellFast base nch r g h b (l + 2 * (31 - n))).toUInt32)

/-- The entries of the `n` rows from `r` on. -/
def entriesFrom (C : Circuit) (ks : Array HashRow) (b l : Nat) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, a => a
  | n + 1, r, a =>
    let h := kindAt ks C.base r
    let g := if r < C.rows.size then C.gate r else { (default : Gate) with kappa := h.kappa }
    entriesFrom C ks b l n (r + 1) (rowEntries C.base C.nch r g h b l 32 a)

/-- `f 0`, …, `f (n - 1)`, each in a task. -/
def par {α : Type} (n : Nat) (f : Nat → α) : Array α :=
  ((Array.range n).map fun i => Task.spawn fun _ => f i).map Task.get

/-- The points of coset `c` of the `2^n`-th roots of unity in the `2^(n + e)`-th, for each level of a transform. -/
def points (n e c : Nat) : Array (Array UInt32) :=
  (Array.range n).map fun m => powersFrom (UInt32.ofNat (rootN (m + 1))) (UInt32.ofNat (powBits (rootN (m + e + 1)) c 28))
    (USize.ofNat (2 ^ m)) 0 (Array.emptyWithCapacity (2 ^ m))

/-- **The symbols of the ten fixed words.** The code on `2^D` points is `2^(D - n)` cosets of the `2^n`-th roots of unity, `n` the variables of
a word: number `10 c + i` has word `i` at the places `c`, `c + 2^(D - n)` and so on, by one transform, four bytes a symbol. -/
def codeWords (C : Circuit) (ks : Array HashRow) (n D : Nat) : Array ByteArray :=
  let cs := par 10 fun i => coefs n 0 (USize.ofNat (2 ^ n)) (entriesFrom C ks (i % 5) (i / 5) (2 ^ C.k) 0 (Array.emptyWithCapacity (2 ^ n)))
  let tw := par (2 ^ (D - n)) (points n (D - n))
  par (2 ^ (D - n) * 10) fun j =>
    pack (transform (tw.getD (j / 10) #[]) (cs.getD (j % 10) #[]) n 0 1 0 (USize.ofNat (2 ^ n)) (Array.replicate (2 ^ n) 0))

/-- The digest of the leaf of place `x`, of `q` cosets. -/
def leafAt (s : Array ByteArray) (q x : USize) : Sha256Words :=
  let c := x % q * 10
  let y := x / q * 4
  let g := fun (i : USize) => if h : c + i < s.usize then wordAt (s.uget (c + i) (lt_size_of_usize s _ h)) y else 0
  Sha256Words.ten (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8) (g 9)

/-- The digest of node `i`, `l` levels above the leaves. -/
def nodeAt (s : Array ByteArray) (q : USize) : Nat → USize → Sha256Words
  | 0, x => leafAt s q x
  | l + 1, i => Sha256Words.two (nodeAt s q l (i + i)) (nodeAt s q l (i + i + 1))

def pushWord (b : ByteArray) (w : UInt32) : ByteArray :=
  (((b.push (w >>> 24).toUInt8).push (w >>> 16).toUInt8).push (w >>> 8).toUInt8).push w.toUInt8

def pushDigest (b : ByteArray) (w : Sha256Words) : ByteArray :=
  pushWord (pushWord (pushWord (pushWord (pushWord (pushWord (pushWord (pushWord b w.h0) w.h1) w.h2) w.h3) w.h4) w.h5) w.h6) w.h7

/-- **The commitment to a circuit's fixed words, computed**: the bytes `circuitCap` says (`capBytes_eq`). -/
def capBytes (p : Plan) (C : Circuit) (H : Hashing) : ByteArray :=
  let D := (p.rounds[0]!).D
  let n := 5 + C.k
  let s := codeWords C H.kinds n D
  (par (2 ^ p.fixed.cap) fun i => nodeAt s (USize.ofNat (2 ^ (D - n))) (D - p.fixed.cap) (USize.ofNat i)).foldl pushDigest
    (ByteArray.emptyWithCapacity (32 * 2 ^ p.fixed.cap))

theorem bit_toNat (b : Bool) : b.toUInt32.toNat = b.toNat := by cases b <;> rfl

theorem rowEntries_spec (base nch r : Nat) (g : Gate) (h : HashRow) (b l : Nat) : ∀ (n : Nat) (a : Array UInt32), n ≤ 32 →
    (rowEntries base nch r g h b l n a).size = a.size + n ∧ ∀ j, j < a.size + n → val (rowEntries base nch r g h b l n a) j =
      if j < a.size then val a j else (cellOf base nch r g h b (l + 2 * (32 - n + (j - a.size)))).toNat
  | 0, a, _ => ⟨rfl, fun j hj => by rw [ite_eq_left (by omega)]; rfl⟩
  | n + 1, a, hn => by
    rw [rowEntries, ← cellOf_eq_fast]
    obtain ⟨p, q⟩ := rowEntries_spec base nch r g h b l n (a.push (cellOf base nch r g h b (l + 2 * (31 - n))).toUInt32) (by omega)
    rw [Array.size_push] at p q
    refine ⟨by rw [p]; omega, fun j hj => ?_⟩
    rw [q j (by omega), push_val]
    by_cases c : j < a.size
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left c]
    · rw [ite_eq_right c]
      by_cases e : j = a.size
      · rw [ite_eq_left (by omega), ite_eq_left e, bit_toNat, show 32 - (n + 1) + (j - a.size) = 31 - n by omega]
      · rw [ite_eq_right (by omega), show 32 - (n + 1) + (j - a.size) = 32 - n + (j - (a.size + 1)) by omega]

theorem entriesFrom_spec (C : Circuit) (H : Hashing) (b l : Nat) : ∀ (n r : Nat) (a : Array UInt32),
    (entriesFrom C H.kinds b l n r a).size = a.size + 32 * n ∧ ∀ j, j < a.size + 32 * n → val (entriesFrom C H.kinds b l n r a) j =
      if j < a.size then val a j else (fixedCell C H (r + (j - a.size) / 32) b (l + 2 * ((j - a.size) % 32))).toNat
  | 0, r, a => ⟨rfl, fun j hj => by rw [ite_eq_left (by omega)]; rfl⟩
  | n + 1, r, a => by
    obtain ⟨p0, q0⟩ := rowEntries_spec C.base C.nch r (gateAt C H r) (H.Q C.base r) b l 32 a (Nat.le_refl _)
    obtain ⟨p, q⟩ := entriesFrom_spec C H b l n (r + 1) (rowEntries C.base C.nch r (gateAt C H r) (H.Q C.base r) b l 32 a)
    rw [p0] at p q
    have e : entriesFrom C H.kinds b l (n + 1) r a =
        entriesFrom C H.kinds b l n (r + 1) (rowEntries C.base C.nch r (gateAt C H r) (H.Q C.base r) b l 32 a) := rfl
    rw [e]
    refine ⟨by rw [p]; omega, fun j hj => ?_⟩
    rw [q j (by omega)]
    by_cases c : j < a.size + 32
    · rw [ite_eq_left c, q0 j c, show (j - a.size) / 32 = 0 by omega, Nat.mod_eq_of_lt (show j - a.size < 32 by omega), Nat.sub_self,
        Nat.zero_add]
      rfl
    · rw [ite_eq_right c, ite_eq_right (by omega), show r + 1 + (j - (a.size + 32)) / 32 = r + (j - a.size) / 32 by omega,
        show (j - (a.size + 32)) % 32 = (j - a.size) % 32 by omega]

theorem par_eq {α : Type} (n : Nat) (f : Nat → α) : par n f = (Array.range n).map f := by
  simp only [par, Array.map_map]
  rfl

theorem par_getD {α : Type} (n : Nat) (f : Nat → α) (d : α) (i : Nat) (h : i < n) : (par n f).getD i d = f i := by
  rw [par_eq]
  simp [Array.getD, h]

theorem par_size {α : Type} (n : Nat) (f : Nat → α) : (par n f).size = n := by
  rw [par_eq]
  simp

theorem rootN_lt (D : Nat) : rootN D < P := by rw [rootN_eq]; exact Nat.mod_lt _ (by decide)

theorem word_toNat (n : Nat) (h : n < P) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

theorem points_spec (n e c : Nat) (hn : n + e ≤ 27) (hc : c < 2 ^ 28) (m : Nat) (hm : m < n) : ((points n e c).getD m #[]).size < 2 ^ 32 ∧
    ∀ x, x < 2 ^ m → val ((points n e c).getD m #[]) x = rootN (m + e + 1) ^ (c + 2 ^ e * x) % P := by
  have hm32 : 2 ^ m < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hmu : (USize.ofNat (2 ^ m)).toNat = 2 ^ m := uofNat hm32
  have uz : (0 : USize).toNat = 0 := by simp
  have hy : (UInt32.ofNat (powBits (rootN (m + e + 1)) c 28)).toNat = rootN (m + e + 1) ^ c % P := by
    rw [powBits_eq 28 _ _ hc]; exact word_toNat _ (Nat.mod_lt _ (by decide))
  have g : (points n e c).getD m #[] = powersFrom (UInt32.ofNat (rootN (m + 1))) (UInt32.ofNat (powBits (rootN (m + e + 1)) c 28))
      (USize.ofNat (2 ^ m)) 0 (Array.emptyWithCapacity (2 ^ m)) := by
    unfold points
    simp [Array.getD, hm]
  rw [g]
  obtain ⟨ps, pv⟩ := powersFrom_spec (UInt32.ofNat (rootN (m + 1))) (USize.ofNat (2 ^ m)) (by rw [hmu]; exact hm32) (2 ^ m)
    (UInt32.ofNat (powBits (rootN (m + e + 1)) c 28)) 0 (Array.emptyWithCapacity (2 ^ m)) (by rw [hmu, uz]; rfl) uz.symm (by rw [uz]; omega)
    (by rw [hy]; exact Nat.mod_lt _ (by decide))
  rw [hmu] at ps pv
  refine ⟨by rw [ps]; exact hm32, fun x hx => ?_⟩
  have hw := rootN_pow (m + 1) e (by omega)
  rw [show m + 1 + e = m + e + 1 by omega] at hw
  rw [pv x hx, uz, ite_eq_right (by omega), Nat.sub_zero, hy, word_toNat _ (rootN_lt _), ← hw, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod,
    ← Nat.mul_mod, ← Nat.pow_mul, ← Nat.pow_add]

theorem codeWords_spec (C : Circuit) (H : Hashing) (D : Nat) (hD : D ≤ 27) (hk : 5 + C.k ≤ D) (i x : Nat) (hi : i < 10) (hx : x < 2 ^ D) :
    (codeWords C H.kinds (5 + C.k) D).size = 2 ^ (D - (5 + C.k)) * 10 ∧
    ∃ v : UInt32, v.toNat = fixedSym C H D i x ∧ ∀ y : USize, y.toNat = 4 * (x / 2 ^ (D - (5 + C.k))) →
      wordAt ((codeWords C H.kinds (5 + C.k) D).getD (x % 2 ^ (D - (5 + C.k)) * 10 + i) ByteArray.empty) y = Sha256Words.swap v := by
  have hn32 : 2 ^ (5 + C.k) = 32 * 2 ^ C.k := Nat.pow_add 2 5 C.k
  have hn27 : 2 ^ (5 + C.k) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
  have hN : 2 ^ (5 + C.k) < 2 ^ 32 := Nat.lt_of_le_of_lt hn27 (by decide)
  have hc : x % 2 ^ (D - (5 + C.k)) < 2 ^ (D - (5 + C.k)) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hy : x / 2 ^ (D - (5 + C.k)) < 2 ^ (5 + C.k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show 5 + C.k + (D - (5 + C.k)) = D by omega]; exact hx
  have h27 : x % 2 ^ (D - (5 + C.k)) < 2 ^ 28 := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
  have uz : (0 : USize).toNat = 0 := by simp
  have ul : (USize.ofNat (2 ^ (5 + C.k))).toNat = 2 ^ (5 + C.k) := uofNat hN
  -- the coefficients
  obtain ⟨es, ev⟩ := entriesFrom_spec C H (i % 5) (i / 5) (2 ^ C.k) 0 (Array.emptyWithCapacity (2 ^ (5 + C.k)))
  have e0 : (Array.emptyWithCapacity (2 ^ (5 + C.k)) : Array UInt32).size = 0 := rfl
  rw [e0, Nat.zero_add, ← hn32] at es ev
  have ent : ∀ j, j < 2 ^ (5 + C.k) →
      val (entriesFrom C H.kinds (i % 5) (i / 5) (2 ^ C.k) 0 (Array.emptyWithCapacity (2 ^ (5 + C.k)))) j = fixedEntry C H i j := fun j hj => by
    rw [ev j hj, ite_eq_right (by omega), Nat.sub_zero, Nat.zero_add]
    rfl
  have eres : Res (2 ^ (5 + C.k)) (entriesFrom C H.kinds (i % 5) (i / 5) (2 ^ C.k) 0 (Array.emptyWithCapacity (2 ^ (5 + C.k)))) := by
    refine ⟨es, fun j => ?_⟩
    by_cases hj : j < 2 ^ (5 + C.k)
    · rw [ent j hj]
      unfold fixedEntry
      cases fixedCell C H (j / 32) (i % 5) (i / 5 + 2 * (j % 32)) <;> decide
    · rw [val_ge _ _ (by omega)]; decide
  obtain ⟨cr, _, cv⟩ := coefs_spec hN (5 + C.k) 0 (USize.ofNat (2 ^ (5 + C.k))) _ ul (by rw [uz]; omega) eres
  -- the array of the coset
  generalize hj : x % 2 ^ (D - (5 + C.k)) * 10 + i = j
  have hjl : j < 2 ^ (D - (5 + C.k)) * 10 := by omega
  have j1 : j % 10 = i := by omega
  have j2 : j / 10 = x % 2 ^ (D - (5 + C.k)) := by omega
  refine ⟨par_size _ _, ?_⟩
  unfold codeWords
  dsimp only
  rw [par_getD _ _ _ j hjl, j1, j2, par_getD _ _ _ i hi, par_getD _ _ _ _ hc]
  generalize coefs (5 + C.k) 0 (USize.ofNat (2 ^ (5 + C.k)))
    (entriesFrom C H.kinds (i % 5) (i / 5) (2 ^ C.k) 0 (Array.emptyWithCapacity (2 ^ (5 + C.k)))) = cf at cr cv ⊢
  have r0 : Res (2 ^ (5 + C.k)) (Array.replicate (2 ^ (5 + C.k)) (0 : UInt32)) := by
    refine ⟨Array.size_replicate, fun j => ?_⟩
    have : val (Array.replicate (2 ^ (5 + C.k)) (0 : UInt32)) j = 0 := by
      unfold val
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> rfl
    rw [this]; decide
  obtain ⟨r, _, v⟩ := transform_spec hN (points (5 + C.k) (D - (5 + C.k)) (x % 2 ^ (D - (5 + C.k)))) (D - (5 + C.k))
    (x % 2 ^ (D - (5 + C.k))) cf (by rw [cr.1]; exact hN) cr.2 (5 + C.k) 0 1 0 (USize.ofNat (2 ^ (5 + C.k))) _ (by omega)
    (points_spec _ _ _ (by omega) h27) ul (by rw [uz]; omega) (by rw [uz, uone]; omega) r0
  refine ⟨_, ?_, fun y hy' => wordAt_pack _ y _ hy' (by rw [r.1]; exact hy) (by rw [r.1]; omega)⟩
  have v1 := v _ hy
  rw [uz, Nat.zero_add, Nat.mod_add_div, show 5 + C.k + (D - (5 + C.k)) = D by omega] at v1
  refine Eq.trans v1 ?_
  show _ = at2 (5 + C.k) D (mob (fixedEntry C H i) (5 + C.k)) x
  apply at2_congr
  intro j hj
  have c1 := cv j hj
  rw [uz, Nat.zero_add] at c1
  rw [Nat.zero_add, uone, Nat.one_mul, c1]
  apply mob_congr
  intro i' hi'
  rw [Nat.zero_add]
  exact ent i' (by omega)

theorem leafAt_eq (C : Circuit) (H : Hashing) (D : Nat) (hD : D ≤ 27) (hk : 5 + C.k ≤ D) (x : USize) (hx : x.toNat < 2 ^ D) :
    Dsig.Sha256.digestBytes (Sha256Stream.toV (leafAt (codeWords C H.kinds (5 + C.k) D) (USize.ofNat (2 ^ (D - (5 + C.k)))) x)) =
      fixedLeaf C H D x.toNat := by
  have hq : 2 ^ (D - (5 + C.k)) ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) (by omega)
  have uq : (USize.ofNat (2 ^ (D - (5 + C.k)))).toNat = 2 ^ (D - (5 + C.k)) := uofNat (Nat.lt_of_le_of_lt hq (by decide))
  have hr : x.toNat % 2 ^ (D - (5 + C.k)) < 2 ^ (D - (5 + C.k)) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have u10 : (10 : USize).toNat = 10 := USize.toNat_ofNat_of_lt_32 (by decide)
  have ey : (x / USize.ofNat (2 ^ (D - (5 + C.k))) * 4).toNat = 4 * (x.toNat / 2 ^ (D - (5 + C.k))) := by
    have h1 := Nat.div_le_self x.toNat (2 ^ (D - (5 + C.k)))
    have h2 : 2 ^ D ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) hD
    rw [USize.toNat_mul, USize.toNat_div, uq, show (4 : USize).toNat = 4 from USize.toNat_ofNat_of_lt_32 (by decide),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega) two32_le), Nat.mul_comm]
  have g : ∀ (i : USize) (n : Nat), i.toNat = n → n < 10 → ∃ v : UInt32, v.toNat = fixedSym C H D n x.toNat ∧
      (if h : x % USize.ofNat (2 ^ (D - (5 + C.k))) * 10 + i < (codeWords C H.kinds (5 + C.k) D).usize then
        wordAt ((codeWords C H.kinds (5 + C.k) D).uget (x % USize.ofNat (2 ^ (D - (5 + C.k))) * 10 + i) (lt_size_of_usize _ _ h))
          (x / USize.ofNat (2 ^ (D - (5 + C.k))) * 4) else 0) = Sha256Words.swap v := by
    intro i n hi hn
    obtain ⟨s1, v, s2, s3⟩ := codeWords_spec C H D hD hk n x.toNat hn hx
    refine ⟨v, s2, ?_⟩
    have e1 : (x % USize.ofNat (2 ^ (D - (5 + C.k))) * 10).toNat = x.toNat % 2 ^ (D - (5 + C.k)) * 10 := by
      rw [USize.toNat_mul, USize.toNat_mod, uq, u10, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega) two32_le)]
    have e2 : (x % USize.ofNat (2 ^ (D - (5 + C.k))) * 10 + i).toNat = x.toNat % 2 ^ (D - (5 + C.k)) * 10 + n := by
      rw [uadd (by omega), e1, hi]
    have hlt : (x % USize.ofNat (2 ^ (D - (5 + C.k))) * 10 + i) < (codeWords C H.kinds (5 + C.k) D).usize := by
      rw [USize.lt_iff_toNat_lt, usize_toNat _ (by rw [s1]; omega), s1, e2]; omega
    have s4 := s3 _ ey
    generalize x % USize.ofNat (2 ^ (D - (5 + C.k))) * 10 + i = ix at e2 hlt ⊢
    generalize codeWords C H.kinds (5 + C.k) D = s at s4 hlt ⊢
    have e3 : s.uget ix (lt_size_of_usize _ _ hlt) = s.getD (x.toNat % 2 ^ (D - (5 + C.k)) * 10 + n) ByteArray.empty := by
      have := lt_size_of_usize _ _ hlt
      rw [← e2]
      simp [Array.getD, this]
    rw [dite_eq_left hlt, e3, s4]
  have uz : (0 : USize).toNat = 0 := by simp
  obtain ⟨v0, h0, g0⟩ := g 0 0 uz (by decide)
  obtain ⟨v1, h1, g1⟩ := g 1 1 uone (by decide)
  obtain ⟨v2, h2, g2⟩ := g 2 2 (USize.toNat_ofNat_of_lt_32 (by decide)) (by decide)
  obtain ⟨v3, h3, g3⟩ := g 3 3 (USize.toNat_ofNat_of_lt_32 (by decide)) (by decide)
  obtain ⟨v4, h4, g4⟩ := g 4 4 (USize.toNat_ofNat_of_lt_32 (by decide)) (by decide)
  obtain ⟨v5, h5, g5⟩ := g 5 5 (USize.toNat_ofNat_of_lt_32 (by decide)) (by decide)
  obtain ⟨v6, h6, g6⟩ := g 6 6 (USize.toNat_ofNat_of_lt_32 (by decide)) (by decide)
  obtain ⟨v7, h7, g7⟩ := g 7 7 (USize.toNat_ofNat_of_lt_32 (by decide)) (by decide)
  obtain ⟨v8, h8, g8⟩ := g 8 8 (USize.toNat_ofNat_of_lt_32 (by decide)) (by decide)
  obtain ⟨v9, h9, g9⟩ := g 9 9 (USize.toNat_ofNat_of_lt_32 (by decide)) (by decide)
  unfold leafAt
  dsimp only
  rw [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, Sha256Words.ten_eq]
  unfold fixedLeaf leafMsg
  congr 1
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  rfl

theorem nodeAt_eq (s : Array ByteArray) (q : USize) (leaf : Nat → List UInt8) (N : Nat) (hN : N < 2 ^ 32)
    (hl : ∀ x : USize, x.toNat < N → Dsig.Sha256.digestBytes (Sha256Stream.toV (leafAt s q x)) = leaf x.toNat) :
    ∀ (l : Nat) (i : USize), 2 ^ l * (i.toNat + 1) ≤ N → Dsig.Sha256.digestBytes (Sha256Stream.toV (nodeAt s q l i)) = node leaf l i.toNat
  | 0, i, h => hl i (by rw [Nat.pow_zero] at h; omega)
  | l + 1, i, h => by
    have h2 : 2 ^ l * (2 * i.toNat + 1 + 1) ≤ N := by
      rw [Nat.pow_succ, Nat.mul_assoc] at h
      exact h
    have h3 : 2 * i.toNat + 1 + 1 ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos l)) h2
    have e1 : (i + i).toNat = 2 * i.toNat := by rw [uadd (by omega)]; omega
    have e2 : (i + i + 1).toNat = 2 * i.toNat + 1 := by rw [uadd (by rw [uone]; omega), e1, uone]
    show Dsig.Sha256.digestBytes (Sha256Stream.toV (Sha256Words.two (nodeAt s q l (i + i)) (nodeAt s q l (i + i + 1)))) = _
    rw [Sha256Words.two_eq, nodeAt_eq s q leaf N hN hl l (i + i) (by rw [e1]; exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) h2),
      nodeAt_eq s q leaf N hN hl l (i + i + 1) (by rw [e2]; exact h2), e1, e2]
    rfl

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

theorem node_length (leaf : Nat → List UInt8) (hl : ∀ x, (leaf x).length = 32) : ∀ l i, (node leaf l i).length = 32
  | 0, i => hl i
  | _ + 1, _ => SolanaLift.Refine.sha256_length _

theorem pushWord_data (b : ByteArray) (w : UInt32) : (pushWord b w).data.toList = b.data.toList ++ Dsig.Sha256.beBytes 4 w.toNat :=
  Sha256Stream.pushU32BE_bytes b w

theorem pushDigest_data (b : ByteArray) (w : Sha256Words) :
    (pushDigest b w).data.toList = b.data.toList ++ Dsig.Sha256.digestBytes (Sha256Stream.toV w) := by
  unfold pushDigest
  simp only [pushWord_data, Sha256Words.digest_words, Sha256Words.wordBytes, Sha256Words.digestWords, List.flatMap_cons, List.flatMap_nil,
    List.append_assoc, List.append_nil]

theorem foldl_pushDigest : ∀ (l : List Sha256Words) (b : ByteArray),
    (l.foldl pushDigest b).data.toList = b.data.toList ++ l.flatMap fun w => Dsig.Sha256.digestBytes (Sha256Stream.toV w)
  | [], b => by simp
  | w :: l, b => by rw [List.foldl_cons, foldl_pushDigest l, pushDigest_data, List.flatMap_cons, List.append_assoc]

/-- **The computed commitment is the circuit's.** -/
theorem capBytes_eq (p : Plan) (C : Circuit) (H : Hashing) (hD1 : 1 ≤ (p.rounds[0]!).D) (hD : (p.rounds[0]!).D ≤ 27)
    (hk : 5 + C.k ≤ (p.rounds[0]!).D) (hc : p.fixed.cap ≤ (p.rounds[0]!).D) :
    (capBytes p C H).data.toList = circuitCap p C H := by
  unfold capBytes circuitCap capOf
  dsimp only
  rw [par_eq, ← Array.foldl_toList, foldl_pushDigest, Array.toList_map, Array.toList_range, List.flatMap_map]
  show [] ++ _ = _
  rw [List.nil_append]
  apply flatMap_congr_mem
  intro i hi
  have hi' : i < 2 ^ p.fixed.cap := List.mem_range.mp hi
  have hN : 2 ^ (p.rounds[0]!).D < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hcN : 2 ^ p.fixed.cap ≤ 2 ^ (p.rounds[0]!).D := Nat.pow_le_pow_right (by decide) hc
  have hu : (USize.ofNat i).toNat = i := uofNat (by omega)
  rw [nodeAt_eq _ _ (fixedLeaf C H (p.rounds[0]!).D) (2 ^ (p.rounds[0]!).D) hN (fun x hx => leafAt_eq C H _ hD hk x hx), hu]
  rw [hu]
  refine Nat.le_trans (Nat.mul_le_mul_left _ hi') ?_
  rw [← Nat.pow_add, Nat.sub_add_cancel hc]
  exact Nat.le_refl _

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

#assert_std_axioms fixed_of_cells transform_spec capBytes_eq

end SolanaLift.LastProof.Cap

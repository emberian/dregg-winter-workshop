import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Piop.KeccakRmfe` — the packing of the Keccak GKR's layers

`crates/dsig-keccak-gkr/src/rmfe.rs`: sixteen instances of a Keccak state bit form a pack, and
`embed` sends the pack's sixteen bits to a binary polynomial of degree below 24 so that the
carry-less product of two embeddings projects to the bitwise AND of the packs:

```text
    project (clmul (embed a) (embed b)) = a &&& b        (a, b < 2^16)
```

A binary polynomial is a natural number (bit `k` the coefficient of `X^k`). `embed` and
`project` are the `F_2`-linear maps of the Rust constants `EMBED` / `PROJECT`, `clmul` the
carry-less product. `chi_pack` is the layer's use of it: the prover's per-pack polynomial
`e(1) e(a) + e(!b) e(c)` projects to `chi` on all sixteen instances at once, which is what the
verifier's projection check in `layer.rs` (`pi_c` against the claim) relies on.

The proof: both sides are bilinear over XOR (`project_clmul_xor_left`/`_right`, `and_xor_*`),
they agree on pairs of unit vectors (`units`, by evaluation), and a 16-bit number is the XOR of
its bits (`bits_eq`).
-/

namespace Dsig.Piop.KeccakRmfe

/-- `embed` of each unit vector (`EMBED` in `rmfe.rs`). -/
def EMBED : List Nat :=
  [0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x04be6e, 0x785246, 0x097cdc,
   0x109e7e, 0x1f1454, 0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16]

/-- Bit `i` of `project p` is the parity of `p &&& PROJECT[i]` (`PROJECT` in `rmfe.rs`). -/
def PROJECT : List Nat :=
  [0x1, 0x7fffffffffff, 0x274e9d3a74e9, 0x1d3a74e9d3a7, 0x65cb972e5cb9, 0x5cb972e5cb97,
   0x6690aec7cd21, 0x5d8f9a42bb1f, 0x73485763e690, 0x3750967c6ea1, 0x12cf8dd4259f,
   0x1ba84b3e3750, 0x0ad0c9f715a1, 0x064fb8ad0c9f, 0x456864fb8ad0, 0x400000000000]

/-- The carry-less product of `a` and the low `n` bits of `b`. -/
def clmulN : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => clmulN n a b ^^^ (if b.testBit n then a <<< n else 0)

/-- The carry-less product (of a polynomial and one of degree below 64). -/
def clmul (a b : Nat) : Nat := clmulN 64 a b

/-- The XOR of `f i` over the set bits `i < n` of `a`. -/
def bitSum (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => bitSum f n a ^^^ (if a.testBit n then f n else 0)

def embed (a : Nat) : Nat := bitSum (fun i => EMBED.getD i 0) 16 a

/-- The parity of the low `n` bits of `x`. -/
def parityN : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, x => parityN n x ^^ x.testBit n

/-- `project` on polynomials of degree below 64. -/
def projectN : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, p => projectN k p ^^^ (if parityN 64 (p &&& PROJECT.getD k 0) then 1 <<< k else 0)

def project (p : Nat) : Nat := projectN 16 p

/-! ## Linearity -/

theorem ite_xor_distrib (c : Bool) (x y : Nat) :
    (if c = true then x ^^^ y else 0) = (if c = true then x else 0) ^^^ (if c = true then y else 0) := by
  cases c <;> simp

theorem xor_xor_xor_comm (a b c d : Nat) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl

theorem clmulN_xor_left (n a a' b : Nat) : clmulN n (a ^^^ a') b = clmulN n a b ^^^ clmulN n a' b := by
  induction n with
  | zero => simp [clmulN]
  | succ n ih =>
    simp only [clmulN, ih, Nat.shiftLeft_xor_distrib]
    rw [ite_xor_distrib, xor_xor_xor_comm]

theorem clmulN_xor_right (n a b b' : Nat) : clmulN n a (b ^^^ b') = clmulN n a b ^^^ clmulN n a b' := by
  induction n with
  | zero => simp [clmulN]
  | succ n ih =>
    simp only [clmulN, ih, Nat.testBit_xor]
    rw [xor_xor_xor_comm]
    congr 1
    cases b.testBit n <;> cases b'.testBit n <;> simp

theorem bitSum_xor (f : Nat → Nat) (n a a' : Nat) : bitSum f n (a ^^^ a') = bitSum f n a ^^^ bitSum f n a' := by
  induction n with
  | zero => simp [bitSum]
  | succ n ih =>
    simp only [bitSum, ih, Nat.testBit_xor]
    rw [xor_xor_xor_comm]
    congr 1
    cases a.testBit n <;> cases a'.testBit n <;> simp

theorem embed_xor (a a' : Nat) : embed (a ^^^ a') = embed a ^^^ embed a' := bitSum_xor _ _ _ _

theorem parityN_xor (n x y : Nat) : parityN n (x ^^^ y) = (parityN n x ^^ parityN n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parityN, ih, Nat.testBit_xor]
    cases parityN n x <;> cases parityN n y <;> cases x.testBit n <;> cases y.testBit n <;> rfl

theorem and_xor_left (x y m : Nat) : (x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> cases m.testBit i <;> rfl

theorem projectN_xor (k p q : Nat) : projectN k (p ^^^ q) = projectN k p ^^^ projectN k q := by
  induction k with
  | zero => simp [projectN]
  | succ k ih =>
    simp only [projectN, ih, and_xor_left, parityN_xor]
    rw [xor_xor_xor_comm]
    congr 1
    cases parityN 64 (p &&& PROJECT.getD k 0) <;> cases parityN 64 (q &&& PROJECT.getD k 0) <;> simp

theorem project_xor (p q : Nat) : project (p ^^^ q) = project p ^^^ project q := projectN_xor _ _ _

/-- The bilinear form both sides of the identity are. -/
def form (a b : Nat) : Nat := project (clmul (embed a) (embed b))

theorem form_xor_left (a a' b : Nat) : form (a ^^^ a') b = form a b ^^^ form a' b := by
  simp only [form, embed_xor, clmul, clmulN_xor_left, project_xor]

theorem form_xor_right (a b b' : Nat) : form a (b ^^^ b') = form a b ^^^ form a b' := by
  simp only [form, embed_xor, clmul, clmulN_xor_right, project_xor]

theorem and_xor_right (x y m : Nat) : m &&& (x ^^^ y) = (m &&& x) ^^^ (m &&& y) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> cases m.testBit i <;> rfl

/-! ## The unit vectors, by evaluation -/

/-- On pairs of unit vectors the form is the AND: `e_i` when `i = j`, else zero. -/
theorem units : ∀ i j : Fin 16, form (1 <<< i.val) (1 <<< j.val) = if i = j then 1 <<< i.val else 0 := by
  decide +kernel

theorem unit_and : ∀ i j : Fin 16, (1 <<< i.val) &&& (1 <<< j.val) = if i = j then 1 <<< i.val else 0 := by
  decide +kernel

/-! ## From the units to every pair -/

/-- A number below `2^(n+1)` is its low `n` bits XOR its bit `n`. -/
theorem split_top (n b : Nat) (hb : b < 2 ^ (n + 1)) :
    b = b % 2 ^ n ^^^ (if b.testBit n then 1 <<< n else 0) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.one_shiftLeft]
  by_cases hi : i < n
  · have : n ≠ i := by omega
    cases hbn : b.testBit n <;> simp [hi, Nat.testBit_two_pow_of_ne this]
  · by_cases hin : i = n
    · subst hin; cases b.testBit i <;> simp [Nat.testBit_two_pow_self]
    · have hgt : n + 1 ≤ i := by omega
      have hz : b.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hgt))
      have hne : n ≠ i := by omega
      cases hbn : b.testBit n <;> simp [hi, hz, Nat.testBit_two_pow_of_ne hne]

/-- An XOR-linear map that agrees with `m &&& _` on the unit vectors below `2^n` agrees with it
below `2^n`. -/
theorem linear_eq_and (g : Nat → Nat) (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y) (m : Nat) :
    ∀ n, (∀ j < n, g (1 <<< j) = m &&& (1 <<< j)) → ∀ b < 2 ^ n, g b = m &&& b := by
  have h0 : g 0 = 0 := by
    have h := hg 0 0
    rw [Nat.xor_self] at h
    rw [h, Nat.xor_self]
  intro n
  induction n with
  | zero =>
    intro _ b hb
    have : b = 0 := by simp at hb; omega
    subst this; simp [h0]
  | succ n ih =>
    intro hu b hb
    rw [split_top n b hb, hg, and_xor_right,
      ih (fun j hj => hu j (by omega)) _ (Nat.mod_lt _ (Nat.two_pow_pos n))]
    congr 1
    cases b.testBit n
    · simp [h0]
    · simp [hu n (by omega)]

/-- **The packing identity**: the carry-less product of two embeddings projects to the AND. -/
theorem project_clmul_embed (a b : Nat) (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    project (clmul (embed a) (embed b)) = a &&& b := by
  -- First on a unit vector times anything, then anything times anything.
  have unit : ∀ i < 16, ∀ b < 2 ^ 16, form (1 <<< i) b = (1 <<< i) &&& b := by
    intro i hi
    refine linear_eq_and (form (1 <<< i)) (form_xor_right _) (1 <<< i) 16 ?_
    intro j hj
    have := units ⟨i, hi⟩ ⟨j, hj⟩
    have h2 := unit_and ⟨i, hi⟩ ⟨j, hj⟩
    simp only at this h2
    rw [this, h2]
  have hall := linear_eq_and (fun a => form a b) (fun x y => form_xor_left x y b) b 16
    (fun j hj => by
      show form (1 <<< j) b = b &&& (1 <<< j)
      rw [unit j hj b hb, Nat.and_comm]) a ha
  simpa [form] using hall.trans (Nat.and_comm b a)

/-- **`chi` on a pack.** With `ones` the all-ones pack, the prover's per-pack polynomial
`e(1) e(a) + e(!b) e(c)` projects to `a ^ (!b & c)` on all sixteen places. -/
theorem chi_pack (a b c : Nat) (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (hc : c < 2 ^ 16) :
    project (clmul (embed 0xffff) (embed a) ^^^ clmul (embed (b ^^^ 0xffff)) (embed c)) =
      a ^^^ ((b ^^^ 0xffff) &&& c) := by
  have hnb : b ^^^ 0xffff < 2 ^ 16 := Nat.xor_lt_two_pow hb (by decide)
  rw [project_xor, project_clmul_embed _ _ (by decide) ha, project_clmul_embed _ _ hnb hc]
  congr 1
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 16
  · have : (0xffff : Nat).testBit i = true := by
      have : ∀ k : Fin 16, (0xffff : Nat).testBit k.val = true := by decide
      exact this ⟨i, hi⟩
    simp [this]
  · have hz : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hz]

/-- A refusal control: one wrong bit in an embedding constant breaks the identity on the units. -/
theorem perturbed_embedding_fails :
    projectN 16 (clmul (EMBED.getD 3 0 ^^^ 1) (EMBED.getD 3 0)) ≠ 1 <<< 3 := by
  decide +kernel

/-- The ranges matter: the embedding reads sixteen bits, so above them the identity fails. -/
theorem identity_needs_the_ranges : project (clmul (embed (2 ^ 16)) (embed (2 ^ 16))) ≠ 2 ^ 16 &&& 2 ^ 16 := by
  decide +kernel

#assert_std_axioms project_clmul_embed
#assert_std_axioms chi_pack

end Dsig.Piop.KeccakRmfe

-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredL2
import Dsig.Tactics.StdAxioms

/-!
# The commitment of a SolanaSquared state that the step book opens

`H` compresses two digests of four words into one. A list of digests is committed by `chain`, a set of records by a
binary tree of depth `depth` in which a record's place is the low bits of its key (`slot`): an absent place holds the
zero digest. `rootOf` commits an `L2State`.

`Broken H Q`: among the blocks `Q` that were hashed, two different ones have one digest, or one has the zero digest.
`Q` is a parameter: the blocks of one proof and of one state's own commitment are enough (`StateIn`), so `Broken` is a
collision that can be written down, not the existence of one.

* `chain_inj`: chains with one digest are of one list, or `Broken`.
* `path_opens`: a path from a value to the root of a tree shows the tree's own value there, and the same siblings
  carry any other value to the root of the tree with that value put there; or `Broken`.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SolanaSquared

set_option autoImplicit false

abbrev Word := BitVec 64

/-- Four words: a digest, or a block of a record. -/
@[ext] structure Dg where
  a : Word
  b : Word
  c : Word
  d : Word
  deriving DecidableEq, Repr

def Dg.zero : Dg := ⟨0#64, 0#64, 0#64, 0#64⟩
def Dg.words (x : Dg) : List Word := [x.a, x.b, x.c, x.d]

/-- The compression function, and which blocks were given to it. -/
abbrev Comp := Dg → Dg → Dg
abbrev Asked := Dg → Dg → Prop

def Clash (H : Comp) (Q : Asked) : Prop := ∃ a b c d, Q a b ∧ Q c d ∧ (a, b) ≠ (c, d) ∧ H a b = H c d
def ZeroBlock (H : Comp) (Q : Asked) : Prop := ∃ a b, Q a b ∧ H a b = Dg.zero

/-- The blocks `Q` hold a collision, or a block with the zero digest. -/
def Broken (H : Comp) (Q : Asked) : Prop := Clash H Q ∨ ZeroBlock H Q

variable {H : Comp} {Q : Asked}

theorem block_inj (nb : ¬ Broken H Q) {a b c d : Dg} (h₁ : Q a b) (h₂ : Q c d) (e : H a b = H c d) : a = c ∧ b = d := by
  by_cases h : (a, b) = (c, d)
  · exact Prod.mk.inj h
  · exact absurd (.inl ⟨a, b, c, d, h₁, h₂, h, e⟩) nb

theorem block_ne_zero (nb : ¬ Broken H Q) {a b : Dg} (h : Q a b) : H a b ≠ Dg.zero := fun e => nb (.inr ⟨a, b, h, e⟩)

/-- Any queried block pair hashing to `Dg.zero` breaks `Q` via `ZeroBlock`. -/
theorem broken_of_zeroBlock (H : Comp) (a b : Dg) (hz : H a b = Dg.zero) :
    Broken H (fun x y => x = a ∧ y = b) :=
  .inr ⟨a, b, ⟨rfl, rfl⟩, hz⟩

/-! ## Lists -/

def chainFrom (H : Comp) (x : Dg) (l : List Dg) : Dg := l.foldl H x

/-- The digest of a list of digests. -/
def chain (H : Comp) (l : List Dg) : Dg := chainFrom H Dg.zero l

/-- The blocks of `chainFrom` were asked. -/
def ChainIn (H : Comp) (Q : Asked) : Dg → List Dg → Prop
  | _, [] => True
  | x, y :: l => Q x y ∧ ChainIn H Q (H x y) l

theorem chainFrom_append (x : Dg) (l m : List Dg) : chainFrom H x (l ++ m) = chainFrom H (chainFrom H x l) m :=
  List.foldl_append ..

theorem ChainIn.append {x : Dg} : ∀ {l m : List Dg}, ChainIn H Q x (l ++ m) ↔ ChainIn H Q x l ∧ ChainIn H Q (chainFrom H x l) m
  | [], m => by simp [ChainIn, chainFrom]
  | y :: l, m => by simp only [List.cons_append, ChainIn, ChainIn.append, and_assoc]; rfl

theorem chain_inj (nb : ¬ Broken H Q) : ∀ (n : Nat) {l m : List Dg}, l.length ≤ n → ChainIn H Q Dg.zero l → ChainIn H Q Dg.zero m →
    chain H l = chain H m → l = m := by
  intro n
  induction n with
  | zero =>
    intro l m hn hl hm e
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)
    rcases List.eq_nil_or_concat m with rfl | ⟨m', y, rfl⟩
    · rfl
    · rw [List.concat_eq_append] at hm e
      simp only [chain, chainFrom_append] at e
      exact absurd e.symm (block_ne_zero nb (ChainIn.append.1 hm).2.1)
  | succ n ih =>
    intro l m hn hl hm e
    rcases List.eq_nil_or_concat l with rfl | ⟨l', x, rfl⟩ <;> rcases List.eq_nil_or_concat m with rfl | ⟨m', y, rfl⟩
    · rfl
    · rw [List.concat_eq_append] at hm e
      simp only [chain, chainFrom_append] at e
      exact absurd e.symm (block_ne_zero nb (ChainIn.append.1 hm).2.1)
    · rw [List.concat_eq_append] at hl e
      simp only [chain, chainFrom_append] at e
      exact absurd e (block_ne_zero nb (ChainIn.append.1 hl).2.1)
    · simp only [List.concat_eq_append] at hl hm hn e ⊢
      simp only [chain, chainFrom_append] at e
      obtain ⟨hl₁, hl₂⟩ := ChainIn.append.1 hl
      obtain ⟨hm₁, hm₂⟩ := ChainIn.append.1 hm
      obtain ⟨e₁, rfl⟩ := block_inj nb hl₂.1 hm₂.1 e
      rw [ih (by simp only [List.length_append, List.length_singleton] at hn; omega) hl₁ hm₁ e₁]

theorem chain_eq (nb : ¬ Broken H Q) {l m : List Dg} (hl : ChainIn H Q Dg.zero l) (hm : ChainIn H Q Dg.zero m)
    (e : chain H l = chain H m) : l = m := chain_inj nb l.length (Nat.le_refl _) hl hm e

theorem chain_ne_zero (nb : ¬ Broken H Q) {l : List Dg} (hl : ChainIn H Q Dg.zero l) (ne : l ≠ []) : chain H l ≠ Dg.zero :=
  fun e => ne (chain_eq (m := []) nb hl trivial e)

/-! ## Trees -/

/-- The level above the leaves `f`. -/
def up (H : Comp) (f : Nat → Dg) : Nat → Dg := fun i => H (f (2 * i)) (f (2 * i + 1))

/-- The root of the tree of depth `n` over the leaves `f 0 .. f (2^n - 1)`. -/
def treeRoot (H : Comp) : Nat → (Nat → Dg) → Dg
  | 0, f => f 0
  | n + 1, f => treeRoot H n (up H f)

/-- The blocks of the tree were asked. -/
def TreeIn (H : Comp) (Q : Asked) : Nat → (Nat → Dg) → Prop
  | 0, _ => True
  | n + 1, f => (∀ i, i < 2 ^ n → Q (f (2 * i)) (f (2 * i + 1))) ∧ TreeIn H Q n (up H f)

/-- `siblings` take the value `v` at leaf `i` to `r`, by blocks that were asked. -/
def Path (H : Comp) (Q : Asked) : List Dg → Nat → Dg → Dg → Prop
  | [], i, v, r => i = 0 ∧ v = r
  | s :: l, i, v, r =>
    if i % 2 = 1 then Q s v ∧ Path H Q l (i / 2) (H s v) r else Q v s ∧ Path H Q l (i / 2) (H v s) r

def set (f : Nat → Dg) (i : Nat) (v : Dg) : Nat → Dg := fun j => if j = i then v else f j

theorem up_set (f : Nat → Dg) (i : Nat) (v : Dg) :
    up H (set f i v) = set (up H f) (i / 2) (if i % 2 = 1 then H (f (i - 1)) v else H v (f (i + 1))) := by
  funext j
  unfold up set
  by_cases h : j = i / 2
  · subst h
    rcases Nat.mod_two_eq_zero_or_one i with m | m
    · rw [ite_eq_left (show 2 * (i / 2) = i by omega), ite_eq_right (show ¬ 2 * (i / 2) + 1 = i by omega), ite_eq_left rfl,
        ite_eq_right (show ¬ i % 2 = 1 by omega), show 2 * (i / 2) + 1 = i + 1 by omega]
    · rw [ite_eq_right (show ¬ 2 * (i / 2) = i by omega), ite_eq_left (show 2 * (i / 2) + 1 = i by omega), ite_eq_left rfl,
        ite_eq_left m, show 2 * (i / 2) = i - 1 by omega]
  · rw [ite_eq_right (show ¬ 2 * j = i by omega), ite_eq_right (show ¬ 2 * j + 1 = i by omega), ite_eq_right h]

/-- **A path opens the tree, and writes it.** -/
theorem path_opens (nb : ¬ Broken H Q) : ∀ {l : List Dg} {i : Nat} {f : Nat → Dg} {v w r r' : Dg},
    TreeIn H Q l.length f → Path H Q l i v r → Path H Q l i w r' → r = treeRoot H l.length f →
      i < 2 ^ l.length ∧ v = f i ∧ r' = treeRoot H l.length (set f i w) ∧ TreeIn H Q l.length (set f i w)
  | [], i, f, v, w, r, r', _, ⟨hi, hv⟩, ⟨_, hw⟩, e => by
    subst hi hv hw
    exact ⟨by simp, e, by simp [treeRoot, set], trivial⟩
  | s :: l, i, f, v, w, r, r', ⟨ht, hu⟩, hp, hp', e => by
    simp only [Path] at hp hp'
    by_cases m : i % 2 = 1
    · rw [ite_eq_left m] at hp hp'
      obtain ⟨hi, hv, hr, hn⟩ := path_opens nb hu hp.2 hp'.2 e
      have hj : i / 2 < 2 ^ l.length := hi
      obtain ⟨es, ev⟩ := block_inj nb hp.1 (ht _ hj) hv
      rw [show 2 * (i / 2) = i - 1 by omega] at es
      rw [show 2 * (i / 2) + 1 = i by omega] at ev
      subst es
      have hs : set (up H f) (i / 2) (H (f (i - 1)) w) = up H (set f i w) := by rw [up_set, ite_eq_left m]
      rw [hs] at hr hn
      refine ⟨by rw [List.length_cons, Nat.pow_succ]; omega, ev, hr, fun j hj' => ?_, hn⟩
      by_cases q : j = i / 2
      · subst q
        simp only [set, ite_eq_right (show ¬ 2 * (i / 2) = i by omega), ite_eq_left (show 2 * (i / 2) + 1 = i by omega)]
        rw [show 2 * (i / 2) = i - 1 by omega]; exact hp'.1
      · simp only [set, ite_eq_right (show ¬ 2 * j = i by omega), ite_eq_right (show ¬ 2 * j + 1 = i by omega)]; exact ht j hj'
    · rw [ite_eq_right m] at hp hp'
      obtain ⟨hi, hv, hr, hn⟩ := path_opens nb hu hp.2 hp'.2 e
      have hj : i / 2 < 2 ^ l.length := hi
      obtain ⟨ev, es⟩ := block_inj nb hp.1 (ht _ hj) hv
      rw [show 2 * (i / 2) = i by omega] at ev
      rw [show 2 * (i / 2) + 1 = i + 1 by omega] at es
      subst es
      have hs : set (up H f) (i / 2) (H w (f (i + 1))) = up H (set f i w) := by rw [up_set, ite_eq_right m]
      rw [hs] at hr hn
      refine ⟨by rw [List.length_cons, Nat.pow_succ]; omega, ev, hr, fun j hj' => ?_, hn⟩
      by_cases q : j = i / 2
      · subst q
        simp only [set, ite_eq_left (show 2 * (i / 2) = i by omega), ite_eq_right (show ¬ 2 * (i / 2) + 1 = i by omega)]
        rw [show 2 * (i / 2) + 1 = i + 1 by omega]; exact hp'.1
      · simp only [set, ite_eq_right (show ¬ 2 * j = i by omega), ite_eq_right (show ¬ 2 * j + 1 = i by omega)]; exact ht j hj'

/-- One root is of one tree. -/
theorem tree_inj (nb : ¬ Broken H Q) : ∀ {n : Nat} {f g : Nat → Dg}, TreeIn H Q n f → TreeIn H Q n g → treeRoot H n f = treeRoot H n g →
    ∀ i, i < 2 ^ n → f i = g i
  | 0, _, _, _, _, e, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact e
  | n + 1, f, g, ⟨hf, tf⟩, ⟨hg, tg⟩, e, i, hi => by
    have hj : i / 2 < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
    obtain ⟨a, b⟩ := block_inj nb (hf _ hj) (hg _ hj) (tree_inj nb tf tg e _ hj)
    rcases Nat.mod_two_eq_zero_or_one i with m | m
    · rwa [show 2 * (i / 2) = i by omega] at a
    · rwa [show 2 * (i / 2) + 1 = i by omega] at b

abbrev All : Asked := fun _ _ => True

theorem chainIn_all : ∀ (l : List Dg) (x : Dg), ChainIn H All x l
  | [], _ => trivial
  | _ :: l, _ => ⟨trivial, chainIn_all l _⟩

/-- **A tree has a path to each leaf**, which carries any other value to the root of the tree with that value there. -/
theorem path_of : ∀ (n : Nat) (f : Nat → Dg) (i : Nat), i < 2 ^ n →
    ∃ sibs : List Dg, sibs.length = n ∧ Path H All sibs i (f i) (treeRoot H n f) ∧ ∀ w, Path H All sibs i w (treeRoot H n (set f i w))
  | 0, f, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨[], rfl, ⟨rfl, rfl⟩, fun w => ⟨rfl, by simp [treeRoot, set]⟩⟩
  | n + 1, f, i, hi => by
    have hj : i / 2 < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
    obtain ⟨sibs, hl, p, q⟩ := path_of n (up H f) (i / 2) hj
    by_cases m : i % 2 = 1
    · refine ⟨f (i - 1) :: sibs, by rw [List.length_cons, hl], ?_, fun w => ?_⟩
      · unfold Path; rw [ite_eq_left m]
        refine ⟨trivial, ?_⟩
        have e : up H f (i / 2) = H (f (i - 1)) (f i) := by
          unfold up; rw [show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega]
        rw [← e]; exact p
      · unfold Path; rw [ite_eq_left m]
        refine ⟨trivial, ?_⟩
        have := q (H (f (i - 1)) w)
        rwa [show set (up H f) (i / 2) (H (f (i - 1)) w) = up H (set f i w) by rw [up_set, ite_eq_left m]] at this
    · refine ⟨f (i + 1) :: sibs, by rw [List.length_cons, hl], ?_, fun w => ?_⟩
      · unfold Path; rw [ite_eq_right m]
        refine ⟨trivial, ?_⟩
        have e : up H f (i / 2) = H (f i) (f (i + 1)) := by unfold up; rw [show 2 * (i / 2) = i by omega]
        rw [← e]; exact p
      · unfold Path; rw [ite_eq_right m]
        refine ⟨trivial, ?_⟩
        have := q (H w (f (i + 1)))
        rwa [show set (up H f) (i / 2) (H w (f (i + 1))) = up H (set f i w) by rw [up_set, ite_eq_right m]] at this

theorem treeIn_all : ∀ (n : Nat) (f : Nat → Dg), TreeIn H All n f
  | 0, _ => trivial
  | n + 1, _ => ⟨fun _ _ => trivial, treeIn_all n _⟩

/-- A tree has a path to each leaf, by the tree's own blocks. -/
theorem path_in : ∀ (n : Nat) (f : Nat → Dg) (i : Nat), i < 2 ^ n → TreeIn H Q n f → ∃ sibs : List Dg, sibs.length = n ∧ Path H Q sibs i (f i) (treeRoot H n f)
  | 0, f, i, hi, _ => by
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨[], rfl, rfl, rfl⟩
  | n + 1, f, i, hi, ⟨ht, hu⟩ => by
    have hj : i / 2 < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
    obtain ⟨sibs, hl, p⟩ := path_in n (up H f) (i / 2) hj hu
    have q := ht (i / 2) hj
    by_cases m : i % 2 = 1
    · have e : up H f (i / 2) = H (f (i - 1)) (f i) := by
        unfold up; rw [show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega]
      rw [show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega] at q
      refine ⟨f (i - 1) :: sibs, by rw [List.length_cons, hl], ?_⟩
      unfold Path; rw [ite_eq_left m]
      exact ⟨q, by rw [← e]; exact p⟩
    · have e : up H f (i / 2) = H (f i) (f (i + 1)) := by unfold up; rw [show 2 * (i / 2) = i by omega]
      rw [show 2 * (i / 2) = i by omega] at q
      refine ⟨f (i + 1) :: sibs, by rw [List.length_cons, hl], ?_⟩
      unfold Path; rw [ite_eq_right m]
      exact ⟨q, by rw [← e]; exact p⟩

/-! ## Digests as numbers -/

/-- A digest as a number, its first word lowest. -/
def Dg.nat (m : Dg) : Nat := m.a.toNat + 2 ^ 64 * (m.b.toNat + 2 ^ 64 * (m.c.toNat + 2 ^ 64 * m.d.toNat))

def dgOf (n : Nat) : Dg := ⟨BitVec.ofNat 64 n, BitVec.ofNat 64 (n / 2 ^ 64), BitVec.ofNat 64 (n / 2 ^ 128), BitVec.ofNat 64 (n / 2 ^ 192)⟩

theorem Dg.nat_lt (x : Dg) : x.nat < 2 ^ 256 := by
  have := x.a.isLt; have := x.b.isLt; have := x.c.isLt; have := x.d.isLt
  simp only [Dg.nat, Nat.reducePow] at *; omega

theorem dgOf_nat (x : Dg) : dgOf x.nat = x := by
  have := x.a.isLt; have := x.b.isLt; have := x.c.isLt; have := x.d.isLt
  ext1 <;> apply BitVec.eq_of_toNat_eq <;> simp only [dgOf, Dg.nat, BitVec.toNat_ofNat, Nat.reducePow] at * <;> omega

theorem Dg.nat_inj {x y : Dg} (h : x.nat = y.nat) : x = y := by rw [← dgOf_nat x, h, dgOf_nat]

theorem nat_dgOf {n : Nat} (h : n < 2 ^ 256) : (dgOf n).nat = n := by
  simp only [dgOf, Dg.nat, BitVec.toNat_ofNat, Nat.reducePow] at *; omega

#assert_std_axioms tree_inj path_of chain_inj path_opens dgOf_nat nat_dgOf

end PanZk.Zkvm.SolanaSquared.Book

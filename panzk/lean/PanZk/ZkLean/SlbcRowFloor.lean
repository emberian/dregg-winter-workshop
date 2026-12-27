-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.SlbcUpgradeFloor

/-!
# PanZk.ZkLean.SlbcRowFloor — any circuit of rows put in force because it keeps a floor for less

`SlbcAdmits` (`PanZk.ZkLean.SlbcUpgradeFloor`) is about sums, products and constants. The statement here is about the rows of an `SLBC` circuit as they are: `(a & b) ^ c = 0` bit by bit, for forms
`a`, `b`, `c` that add up shifted words, and products `a * b = lo + 2 ^ 64 * hi` of forms. `PanZk.ZkLean.SlbcRows.offerOf` writes every circuit without tables and calls this way.

    RowAdmits (Claim.mk ident budget offer) := Keeps ∧ Serves ∧ rows < budget

A word is a function from places to bits, so there is no word that is not one of 64 bits, and nothing has to be said of it. `Keeps` and `Serves` are as in `SlbcAdmits`, for relations (`Rel`) that
also say of two public words that the one has no bit that the other has not. That a prover computes every word from the given ones is not in the statement: a receiver sees it by running the order that
comes with the circuit (`SkewRatchetBounty.Kernel.direct`).

* `granted`: rights are held and asked for, and `held & asked` are granted. It is admitted in the place of any circuit of two rows or more for the identity "nothing is granted that is not held and
  asked for, and every request is answered".

As in `VaultFloor`, what is exported applies recursors directly, and the lemmas of the namespace `Proofs` stay private.
-/

namespace PanZk.ZkLean.SlbcRowFloor

set_option autoImplicit false

open PanZk.ZkLean.VkRefinement (add mul sub)
open PanZk.ZkLean.VaultFloor (Bits num)
open PanZk.ZkLean.ParetoRatchetFloor (Lt)
open PanZk.ZkLean.WordRatchetFloor (modulus)
open PanZk.ZkLean.SlbcUpgradeFloor (Pins Either relHolds)

inductive Bit where
  | off
  | on

/-- Where each bit of a shifted word comes from, the low one first: from nowhere, or from a place of the word. -/
inductive Srcs where
  | nil
  | none (rest : Srcs)
  | some (i : Nat) (rest : Srcs)

/-- `up` shifts left and `down` shifts right. Every shift, rotation and mask is a `table`. -/
inductive Op where
  | id
  | up (k : Nat)
  | down (k : Nat)
  | table (t : Srcs)

inductive Terms where
  | nil
  | cons (word : Nat) (op : Op) (rest : Terms)

/-- A constant and shifted words, added without carries. -/
inductive Lin where
  | mk (k : Bits) (terms : Terms)

/-- `(a & b) ^ c = 0`. -/
inductive Rows where
  | nil
  | cons (a b c : Lin) (rest : Rows)

/-- `a * b = lo + 2 ^ 64 * hi`. -/
inductive Muls where
  | nil
  | cons (a b lo hi : Lin) (rest : Muls)

/-- `num r`: a relation between the public words as numbers. `within i j`: public word `i` has no bit that public word `j` has not. -/
inductive Rel where
  | num (r : SlbcUpgradeFloor.Rel)
  | within (i j : Nat)
  | and (p q : Rel)
  | or (p q : Rel)

inductive Ident where
  | mk (request floor : Rel)

/-- The places of the given and of the computed public words, and the rows. -/
inductive Offer where
  | mk (ins outs : Pins) (rows : Rows) (muls : Muls)

inductive Claim where
  | mk (ident : Ident) (budget : Nat) (offer : Offer)

noncomputable section

/-! ## The statement (public) -/

def xor (a b : Bit) : Bit := Bit.rec (motive := fun _ => Bit) b (Bit.rec (motive := fun _ => Bit) Bit.on Bit.off b) a
def both (a b : Bit) : Bit := Bit.rec (motive := fun _ => Bit) Bit.off b a

/-- `64`. -/
def width : Nat := num (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b1 .nil)))))))

/-- Bit `i` of a constant. -/
def bitOf (n : Bits) : Nat → Bit :=
  Bits.rec (motive := fun _ => Nat → Bit) (fun _ => Bit.off) (fun _ r i => Nat.rec (motive := fun _ => Bit) Bit.off (fun j _ => r j) i)
    (fun _ r i => Nat.rec (motive := fun _ => Bit) Bit.on (fun j _ => r j) i) n

/-- Bit `i` of the word `f`, which has none past the last. -/
def clip (f : Nat → Bit) (i : Nat) : Bit := Nat.rec (motive := fun _ => Bit) Bit.off (fun _ _ => f i) (sub width i)

def lookup (f : Nat → Bit) (t : Srcs) : Nat → Bit :=
  Srcs.rec (motive := fun _ => Nat → Bit) (fun _ => Bit.off) (fun _ r i => Nat.rec (motive := fun _ => Bit) Bit.off (fun j _ => r j) i)
    (fun s _ r i => Nat.rec (motive := fun _ => Bit) (f s) (fun j _ => r j) i) t

def shifted (f : Nat → Bit) (op : Op) : Nat → Bit :=
  Op.rec (motive := fun _ => Nat → Bit) f
    (fun k => Nat.rec (motive := fun _ => Nat → Bit) f (fun _ r i => Nat.rec (motive := fun _ => Bit) Bit.off (fun j _ => r j) i) k)
    (fun k i => clip f (add i k)) (lookup f) op

/-- Bit `i` of a form. -/
def lin (w : Nat → Nat → Bit) (l : Lin) (i : Nat) : Bit :=
  Lin.rec (motive := fun _ => Bit) (fun k ts => Terms.rec (motive := fun _ => Bit) (bitOf k i) (fun x op _ r => xor r (shifted (w x) op i)) ts) l

/-- The number of the first `n` bits. -/
def value (f : Nat → Bit) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => (Nat → Bit) → Nat) (fun _ => Nat.zero)
    (fun _ r f => Bit.rec (motive := fun _ => Nat) (add (r (fun i => f (Nat.succ i))) (r (fun i => f (Nat.succ i))))
      (Nat.succ (add (r (fun i => f (Nat.succ i))) (r (fun i => f (Nat.succ i))))) (f Nat.zero)) n f

def rowsSat (w : Nat → Nat → Bit) (rs : Rows) : Prop :=
  Rows.rec (motive := fun _ => Prop) True (fun a b c _ r => And (∀ i, Lt i width → xor (both (lin w a i) (lin w b i)) (lin w c i) = Bit.off) r) rs

def mulsSat (w : Nat → Nat → Bit) (ms : Muls) : Prop :=
  Muls.rec (motive := fun _ => Prop) True (fun a b lo hi _ r =>
    And (mul (value (lin w a) width) (value (lin w b) width) = add (value (lin w lo) width) (mul modulus (value (lin w hi) width))) r) ms

def before (f : Nat → Bit) (g : Nat → Nat → Bit) : Nat → Nat → Bit := fun k => Nat.rec (motive := fun _ => Nat → Bit) f (fun j _ => g j) k

def look (w : Nat → Nat → Bit) (l : Pins) (rest : Nat → Nat → Bit) : Nat → Nat → Bit :=
  Pins.rec (motive := fun _ => Nat → Nat → Bit) rest (fun i _ r => before (w i) r) l

/-- The words at the places `l` are the first of `p`. -/
def reads (w : Nat → Nat → Bit) (l : Pins) : (Nat → Nat → Bit) → Prop :=
  Pins.rec (motive := fun _ => (Nat → Nat → Bit) → Prop) (fun _ => True) (fun i _ r p => And (∀ j, w i j = p Nat.zero j) (r (fun k => p (Nat.succ k)))) l

def relOf (p : Nat → Nat → Bit) (r : Rel) : Prop :=
  Rel.rec (motive := fun _ => Prop) (relHolds (fun i => value (p i) width)) (fun i j => ∀ b, Lt b width → p i b = Bit.on → p j b = Bit.on)
    (fun _ _ x y => And x y) (fun _ _ x y => Either x y) r

def none' : Nat → Nat → Bit := fun _ _ => Bit.off

def count (rs : Rows) (ms : Muls) : Nat :=
  Rows.rec (motive := fun _ => Nat) (Muls.rec (motive := fun _ => Nat) Nat.zero (fun _ _ _ _ _ r => Nat.succ r) ms) (fun _ _ _ _ r => Nat.succ r) rs

/-- **The public statement about an identity and a circuit of rows offered for it.** -/
def RowAdmits (c : Claim) : Prop :=
  Claim.rec (motive := fun _ => Prop) (fun ident budget offer => Ident.rec (motive := fun _ => Prop) (fun request floor =>
    Offer.rec (motive := fun _ => Prop) (fun ins outs rs ms =>
      And (∀ w : Nat → Nat → Bit, rowsSat w rs → mulsSat w ms → relOf (look w ins (look w outs none')) floor)
        (And (∀ p : Nat → Nat → Bit, relOf p request → Exists (fun w : Nat → Nat → Bit => And (And (rowsSat w rs) (mulsSat w ms)) (reads w ins p)))
          (Lt (count rs ms) budget))) offer) ident) c

end

/-! ## Rights -/

local notation "Z" => Nat.zero
local notation "S" => Nat.succ
local notation "word(" i ")" => Lin.mk Bits.nil (Terms.cons i Op.id Terms.nil)

/-- What is held and what is asked for, and then what is granted. -/
local notation "rights" => Ident.mk (Rel.num SlbcUpgradeFloor.Rel.tt) (Rel.and (Rel.within (S (S Z)) Z) (Rel.within (S (S Z)) (S Z)))
local notation "grantOffer" =>
  Offer.mk (Pins.cons Z (Pins.cons (S Z) Pins.nil)) (Pins.cons (S (S Z)) Pins.nil) (Rows.cons word(Z) word(S Z) word(S (S Z)) Rows.nil) Muls.nil

namespace Proofs

noncomputable section

/-- `off = on` proves anything. -/
theorem differ (P : Prop) (h : Bit.off = Bit.on) : P := Eq.rec (motive := fun x _ => Bit.rec (motive := fun _ => Prop) True P x) True.intro h

theorem flip {a b c : Bit} (h : a = c) (k : a = b) : c = b := Eq.rec (motive := fun x _ => x = b) k h

/-- `c = a & b` has no bit that `a` has not. -/
theorem in_left (a b c : Bit) : xor (both a b) c = Bit.off → c = Bit.on → a = Bit.on :=
  Bit.rec (motive := fun a => xor (both a b) c = Bit.off → c = Bit.on → a = Bit.on) (fun h k => flip h k) (fun _ _ => rfl) a

theorem in_right (a b c : Bit) : xor (both a b) c = Bit.off → c = Bit.on → b = Bit.on :=
  Bit.rec (motive := fun a => xor (both a b) c = Bit.off → c = Bit.on → b = Bit.on) (fun h k => differ (b = Bit.on) (flip h k))
    (Bit.rec (motive := fun b => xor b c = Bit.off → c = Bit.on → b = Bit.on) (fun h k => flip h k) (fun _ _ => rfl) b) a

theorem same (a : Bit) : xor a a = Bit.off := Bit.rec (motive := fun a => xor a a = Bit.off) rfl rfl a

/-- **Rights are granted by one row**, in the place of any circuit of two or more. -/
theorem granted (budget : Nat) (h : Lt (S Z) budget) : RowAdmits (Claim.mk rights budget grantOffer) :=
  And.intro
    (fun w r _ =>
      have g : ∀ i, Lt i width → xor (both (w Z i) (w (S Z) i)) (w (S (S Z)) i) = Bit.off := And.rec (motive := fun _ => ∀ i, Lt i width → xor (both (w Z i) (w (S Z) i)) (w (S (S Z)) i) = Bit.off) (fun x _ => x) r
      And.intro (fun i hi k => in_left (w Z i) (w (S Z) i) (w (S (S Z)) i) (g i hi) k) (fun i hi k => in_right (w Z i) (w (S Z) i) (w (S (S Z)) i) (g i hi) k))
    (And.intro
      (fun p _ => Exists.intro (before (p Z) (before (p (S Z)) (before (fun i => both (p Z i) (p (S Z) i)) none')))
        (And.intro (And.intro (And.intro (fun i _ => same (both (p Z i) (p (S Z) i))) True.intro) True.intro) (And.intro (fun _ => rfl) (And.intro (fun _ => rfl) True.intro))))
      h)

/-- `1 < 2`. -/
theorem two : Lt (S Z) (S (S Z)) := Exists.intro Z rfl

end

end Proofs

#assert_std_axioms Proofs.granted Proofs.two

end PanZk.ZkLean.SlbcRowFloor

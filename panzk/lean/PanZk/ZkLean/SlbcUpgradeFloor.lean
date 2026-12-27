-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.WordRatchetFloor

/-!
# PanZk.ZkLean.SlbcUpgradeFloor — a circuit of 64-bit words put in force because it keeps a floor for less

`WordRatchets` (`PanZk.ZkLean.WordRatchetFloor`) takes a circuit in the place of another when the two do the same. Here the new one may do something else. What stays is the account's
**identity** (`Ident`), two relations between the public words:

* `floor`: what every accepted statement satisfies;
* `request`: the statements' given words that every circuit in force must serve. Whoever wants to leave makes a request, and anybody can tell whether it is one.

    SlbcAdmits (Claim.mk ident budget offer) := Keeps ∧ Serves ∧ Runs ∧ rows < budget

* `Keeps`: every run of the circuit has public words within the floor.
* `Serves`: for every request there is a run.
* `Runs`: each gate reads words that are known when its turn comes, beginning with the given ones, and in the end all are. So whoever makes a request computes the run: a circuit that asks for
  two factors of a number has no such order.
* `budget` is the count of rows of the circuit in force, which the receiver counts itself. That circuit is not in the statement otherwise, so it can be one whose rows no list of these gates describes.

The gates are those of `PanZk.ZkLean.SlbcUpgrade`, which writes each as rows of an `SLBC` circuit: `tot` and `diff` say `a + b = c` of the numbers, with no carry lost, in two rows, and differ in the
word that a prover computes.

* `feeless`: a withdrawal under a cap whose fee is nothing is admitted for the identity "what is paid and the fee are the amount, the fee is at most a hundredth of it, and every amount that the
  balance and the cap allow is served", in place of any circuit of nine rows or more.

As in `VaultFloor`, what is exported applies recursors directly, and the lemmas of the namespace `Proofs` stay private.
-/

namespace PanZk.ZkLean.SlbcUpgradeFloor

set_option autoImplicit false

open PanZk.ZkLean.VkRefinement (add mul)
open PanZk.ZkLean.VaultFloor (Bits num)
open PanZk.ZkLean.ParetoRatchetFloor (Le Lt)
open PanZk.ZkLean.WordRatchetFloor (modulus cons isIn allIn)

/-- A gate, by the places of its words. -/
inductive Gate where
  /-- `s` is `a + b` without the carry. -/
  | add (a b s : Nat)
  /-- `lo` and `hi` are the halves of `a * b`. -/
  | mul (a b lo hi : Nat)
  /-- `a + b = c`, and `c` is computed. -/
  | tot (a b c : Nat)
  /-- `a + b = c`, and `b` is computed. -/
  | diff (a b c : Nat)
  /-- The word `i` is a constant. -/
  | lit (i : Nat) (n : Bits)

inductive Gates where
  | nil
  | cons (g : Gate) (rest : Gates)

/-- Places of words. -/
inductive Pins where
  | nil
  | cons (i : Nat) (rest : Pins)

/-- A number made of the public words: `at i` is the `i`th of them, the given ones first. -/
inductive Poly where
  | at (i : Nat)
  | num (n : Bits)
  | add (a b : Poly)
  | mul (a b : Poly)

/-- A relation between the public words. -/
inductive Rel where
  | tt
  | eq (a b : Poly)
  | le (a b : Poly)
  | and (p q : Rel)
  | or (p q : Rel)

/-- What stays when the circuit is replaced. -/
inductive Ident where
  | mk (request floor : Rel)

/-- A circuit of `words` words: the places of its given and of its computed public words, and its gates in the order in which a prover computes them. -/
inductive Offer where
  | mk (ins outs : Pins) (words : Nat) (gates : Gates)

inductive Claim where
  | mk (ident : Ident) (budget : Nat) (offer : Offer)

noncomputable section

/-! ## The statement (public) -/

def polyVal (p : Nat → Nat) (e : Poly) : Nat :=
  Poly.rec (motive := fun _ => Nat) p num (fun _ _ x y => add x y) (fun _ _ x y => mul x y) e

def Either (a b : Prop) : Prop := ∀ p : Prop, (a → p) → (b → p) → p

def relHolds (p : Nat → Nat) (r : Rel) : Prop :=
  Rel.rec (motive := fun _ => Prop) True (fun a b => polyVal p a = polyVal p b) (fun a b => Le (polyVal p a) (polyVal p b))
    (fun _ _ x y => And x y) (fun _ _ x y => Either x y) r

def gateSat (m : Nat) (w : Nat → Nat) (g : Gate) : Prop :=
  Gate.rec (motive := fun _ => Prop)
    (fun a b s => And (Lt (w s) m) (Exists (fun k : Nat => add (w a) (w b) = add (w s) (mul m k))))
    (fun a b lo hi => And (Lt (w lo) m) (mul (w a) (w b) = add (w lo) (mul m (w hi))))
    (fun a b c => And (Lt (w c) m) (add (w a) (w b) = w c))
    (fun a b c => add (w a) (w b) = w c)
    (fun i n => w i = num n) g

def sat (m : Nat) (w : Nat → Nat) (gs : Gates) : Prop :=
  Gates.rec (motive := fun _ => Prop) True (fun g _ r => And (gateSat m w g) r) gs

/-- The words at the places `l`, before the list `rest`. -/
def look (w : Nat → Nat) (l : Pins) (rest : Nat → Nat) : Nat → Nat := Pins.rec (motive := fun _ => Nat → Nat) rest (fun i _ r => cons (w i) r) l

/-- The words at the places `l` are the first of `p`. -/
def reads (w : Nat → Nat) (l : Pins) : (Nat → Nat) → Prop :=
  Pins.rec (motive := fun _ => (Nat → Nat) → Prop) (fun _ => True) (fun i _ r p => And (w i = p Nat.zero) (r (fun k => p (Nat.succ k)))) l

def zeros : Nat → Nat := fun _ => Nat.zero

/-- The places `l` as a list of known words: `i + 1` for the word `i`. -/
def known (l : Pins) : Nat → Nat := Pins.rec (motive := fun _ => Nat → Nat) zeros (fun i _ r => cons (Nat.succ i) r) l

def pinsIn (k : Nat → Nat) (l : Pins) : Prop := Pins.rec (motive := fun _ => Prop) True (fun i _ r => And (isIn k i) r) l

/-- Each gate reads what is known by then, and in the end all of `n` words are and so are the words at `outs`. -/
def runs (outs : Pins) (n : Nat) (gs : Gates) : (Nat → Nat) → Prop :=
  Gates.rec (motive := fun _ => (Nat → Nat) → Prop) (fun k => And (allIn k n) (pinsIn k outs))
    (fun g _ r k => Gate.rec (motive := fun _ => Prop)
      (fun a b s => And (isIn k a) (And (isIn k b) (r (cons (Nat.succ s) k))))
      (fun a b lo hi => And (isIn k a) (And (isIn k b) (r (cons (Nat.succ hi) (cons (Nat.succ lo) k)))))
      (fun a b c => And (isIn k a) (And (isIn k b) (r (cons (Nat.succ c) k))))
      (fun a b c => And (isIn k a) (And (isIn k c) (r (cons (Nat.succ b) k))))
      (fun i _ => r (cons (Nat.succ i) k)) g) gs

/-- The rows of a gate: one, or two where no carry may be lost. -/
def gateRows (g : Gate) : Nat :=
  Gate.rec (motive := fun _ => Nat) (fun _ _ _ => Nat.succ Nat.zero) (fun _ _ _ _ => Nat.succ Nat.zero)
    (fun _ _ _ => Nat.succ (Nat.succ Nat.zero)) (fun _ _ _ => Nat.succ (Nat.succ Nat.zero)) (fun _ _ => Nat.succ Nat.zero) g

def rows (gs : Gates) : Nat := Gates.rec (motive := fun _ => Nat) Nat.zero (fun g _ r => add r (gateRows g)) gs

/-- Every run whose numbers are words has public words within the floor. -/
def Keeps (m : Nat) (floor : Rel) (ins outs : Pins) (gs : Gates) : Prop :=
  ∀ w : Nat → Nat, (∀ i, Lt (w i) m) → sat m w gs → relHolds (look w ins (look w outs zeros)) floor

/-- Every request has a run. -/
def Serves (m : Nat) (request : Rel) (ins : Pins) (gs : Gates) : Prop :=
  ∀ p : Nat → Nat, (∀ i, Lt (p i) m) → relHolds p request → Exists (fun w : Nat → Nat => And (sat m w gs) (reads w ins p))

/-- **The public statement about an identity and a circuit offered for it.** -/
def SlbcAdmits (c : Claim) : Prop :=
  Claim.rec (motive := fun _ => Prop) (fun ident budget offer =>
    Ident.rec (motive := fun _ => Prop) (fun request floor =>
      Offer.rec (motive := fun _ => Prop) (fun ins outs words gs =>
        And (Keeps modulus floor ins outs gs)
          (And (Serves modulus request ins gs) (And (runs outs words gs (known ins)) (Lt (rows gs) budget)))) offer) ident) c

end

/-! ## A withdrawal under a cap -/

local notation "Z" => Nat.zero
local notation "S" => Nat.succ
local notation "n1" => S Z
local notation "n2" => S n1
local notation "n3" => S n2
local notation "n4" => S n3
local notation "n5" => S n4
local notation "n6" => S n5
local notation "n7" => S n6
local notation "n8" => S n7
/-- `100`. -/
local notation "hundred" => Bits.b0 (Bits.b0 (Bits.b1 (Bits.b0 (Bits.b0 (Bits.b1 (Bits.b1 Bits.nil))))))

/-- The public words are the balance, the amount, and then what is paid, the fee and the balance after. -/
local notation "withdrawal(" cap ")" =>
  Ident.mk (Rel.and (Rel.le (Poly.at n1) (Poly.at Z)) (Rel.le (Poly.at n1) (Poly.num cap)))
    (Rel.and (Rel.eq (Poly.add (Poly.at n3) (Poly.at n2)) (Poly.at n1))
      (Rel.and (Rel.eq (Poly.add (Poly.at n1) (Poly.at n4)) (Poly.at Z))
        (Rel.and (Rel.le (Poly.at n1) (Poly.num cap)) (Rel.le (Poly.mul (Poly.num hundred) (Poly.at n3)) (Poly.at n1)))))
/-- `w5 = cap`, `amount + w6 = w5`, `fee = 0`, `fee + paid = amount`, `amount + after = balance`. -/
local notation "feelessGates(" cap ")" =>
  Gates.cons (Gate.lit n5 cap) (Gates.cons (Gate.diff n1 n6 n5) (Gates.cons (Gate.lit n3 Bits.nil)
    (Gates.cons (Gate.diff n3 n2 n1) (Gates.cons (Gate.diff n1 n4 Z) Gates.nil))))
local notation "feelessOffer(" cap ")" =>
  Offer.mk (Pins.cons Z (Pins.cons n1 Pins.nil)) (Pins.cons n2 (Pins.cons n3 (Pins.cons n4 Pins.nil))) n7 feelessGates(cap)

namespace Proofs

open PanZk.ZkLean.VkRefinement.Proofs hiding trans symm Le

local notation "eqT" => PanZk.ZkLean.VkRefinement.Proofs.trans
local notation "eqS" => PanZk.ZkLean.VkRefinement.Proofs.symm

noncomputable section

/-- No fee is at most any share of any amount. -/
theorem no_fee (c x fee : Nat) (h : fee = Z) : Le (mul c fee) x :=
  Exists.intro x (eqT (congrArg (fun t => add (mul c t) x) h) (zero_add x))

theorem feeless_keeps (cap : Bits) (m : Nat) :
    Keeps m (Rel.and (Rel.eq (Poly.add (Poly.at n3) (Poly.at n2)) (Poly.at n1))
      (Rel.and (Rel.eq (Poly.add (Poly.at n1) (Poly.at n4)) (Poly.at Z))
        (Rel.and (Rel.le (Poly.at n1) (Poly.num cap)) (Rel.le (Poly.mul (Poly.num hundred) (Poly.at n3)) (Poly.at n1)))))
      (Pins.cons Z (Pins.cons n1 Pins.nil)) (Pins.cons n2 (Pins.cons n3 (Pins.cons n4 Pins.nil))) feelessGates(cap) :=
  fun w _ h =>
    And.rec (fun (g₁ : w n5 = num cap) r₁ =>
      And.rec (fun (g₂ : add (w n1) (w n6) = w n5) r₂ =>
        And.rec (fun (g₃ : w n3 = Z) r₃ =>
          And.rec (fun (g₄ : add (w n3) (w n2) = w n1) r₄ =>
            And.rec (fun (g₅ : add (w n1) (w n4) = w Z) _ =>
              And.intro g₄ (And.intro g₅ (And.intro (Exists.intro (w n6) (eqT g₂ g₁)) (no_fee (num hundred) (w n1) (w n3) g₃))))
              r₄)
            r₃)
          r₂)
        r₁)
      h

/-- The seven words for the balance `b` and the amount `a`, with `d` left and `r` under the cap `c`. -/
def seven (b a d c r : Nat) : Nat → Nat := cons b (cons a (cons a (cons Z (cons d (cons c (cons r zeros))))))

theorem feeless_serves (cap : Bits) (m : Nat) :
    Serves m (Rel.and (Rel.le (Poly.at n1) (Poly.at Z)) (Rel.le (Poly.at n1) (Poly.num cap))) (Pins.cons Z (Pins.cons n1 Pins.nil)) feelessGates(cap) :=
  fun p _ q =>
    And.rec (motive := fun _ => Exists (fun w : Nat → Nat => And (sat m w feelessGates(cap)) (reads w (Pins.cons Z (Pins.cons n1 Pins.nil)) p)))
      (fun q₁ q₂ =>
        Exists.rec (motive := fun _ => Exists (fun w : Nat → Nat => And (sat m w feelessGates(cap)) (reads w (Pins.cons Z (Pins.cons n1 Pins.nil)) p)))
          (fun d hd => Exists.rec (motive := fun _ => Exists (fun w : Nat → Nat => And (sat m w feelessGates(cap)) (reads w (Pins.cons Z (Pins.cons n1 Pins.nil)) p)))
            (fun r hr => Exists.intro (seven (p Z) (p n1) d (num cap) r)
              (And.intro (And.intro rfl (And.intro hr (And.intro rfl (And.intro (zero_add (p n1)) (And.intro hd True.intro)))))
                (And.intro rfl (And.intro rfl True.intro))))
            q₂)
          q₁)
      q

theorem feeless_runs (cap : Bits) :
    runs (Pins.cons n2 (Pins.cons n3 (Pins.cons n4 Pins.nil))) n7 feelessGates(cap) (known (Pins.cons Z (Pins.cons n1 Pins.nil))) :=
  And.intro (Exists.intro n2 rfl) (And.intro (Exists.intro Z rfl)
    (And.intro (Exists.intro Z rfl) (And.intro (Exists.intro n4 rfl)
      (And.intro (Exists.intro n5 rfl) (And.intro (Exists.intro n4 rfl)
        (And.intro
          (And.intro (Exists.intro n3 rfl) (And.intro (Exists.intro n4 rfl) (And.intro (Exists.intro Z rfl) (And.intro (Exists.intro n2 rfl)
            (And.intro (Exists.intro n1 rfl) (And.intro (Exists.intro n6 rfl) (And.intro (Exists.intro n5 rfl) True.intro)))))))
          (And.intro (Exists.intro n1 rfl) (And.intro (Exists.intro n2 rfl) (And.intro (Exists.intro Z rfl) True.intro)))))))))

/-- **A withdrawal without a fee**, under any cap, in place of any circuit of more than eight rows. -/
theorem feeless (cap : Bits) (budget : Nat) (h : Lt n8 budget) : SlbcAdmits (Claim.mk withdrawal(cap) budget feelessOffer(cap)) :=
  And.intro (feeless_keeps cap modulus) (And.intro (feeless_serves cap modulus) (And.intro (feeless_runs cap) h))

/-- `8 < 9`. -/
theorem nine : Lt n8 (S n8) := Exists.intro Z rfl

end

end Proofs

#assert_std_axioms Proofs.feeless Proofs.nine

end PanZk.ZkLean.SlbcUpgradeFloor

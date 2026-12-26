-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ParetoRatchetFloor

/-!
# PanZk.ZkLean.WordRatchetFloor — a circuit of 64-bit words replaced by a cheaper one that anybody can run

`Ratchets` (`PanZk.ZkLean.ParetoRatchetFloor`) is about circuits whose wires are numbers. The statement here is about circuits of words: a sum is kept modulo `2 ^ 64`, and a product has a low and a
high word. The gates of a circuit are listed in the order in which a prover computes them, and an update of one circuit for another is a `WStep`: which words of the two are given from outside, which are
computed for whoever reads them, and the gates of each.

    WordRatchets s := (every run of the old is one of the new) ∧ (and the other way round)
      ∧ fewer gates, no more products and no more sums ∧ no more words ∧ every word of the new one follows from the given ones

A run is an assignment of numbers to the words that satisfies the gates; the two runs agree at the public words. The last part (`runs`) is what keeps a holder from needing anybody: each gate reads words
that are known when its turn comes, beginning with the given ones, and in the end all are known. A circuit that asks for two factors of a number has no such list.

* `two_lots`: `a * p + b * p` by two products, in eight words, becomes `(a + b) * p` by one, in six. This is `ReflectiveSkewRatchet.separate` and `ReflectiveSkewRatchet.combined`.

`PanZk.ZkLean.WordRatchet` says what the statement means for the circuits themselves (`SLBC`). As in `ParetoRatchetFloor`, what is exported applies recursors directly, and the lemmas of the namespace
`Proofs` stay private.
-/

namespace PanZk.ZkLean.WordRatchetFloor

set_option autoImplicit false

open PanZk.ZkLean.VkRefinement (add mul)
open PanZk.ZkLean.VaultFloor (Bits num)
open PanZk.ZkLean.ParetoRatchetFloor (Le Lt)

/-- A gate, by the places of its words: `s` is `a + b` without the carry; `lo` and `hi` are the halves of `a * b`. -/
inductive WGate where
  | add (a b s : Nat)
  | mul (a b lo hi : Nat)

inductive WGates where
  | nil
  | cons (g : WGate) (rest : WGates)

/-- Public words: the place of each in the old circuit and in the new one. -/
inductive Pairs where
  | nil
  | cons (i j : Nat) (rest : Pairs)

/-- A circuit of `oldWords` words and one offered in its place. The public words are the given ones and then the computed ones. -/
inductive WStep where
  | mk (inputs outputs : Pairs) (oldWords : Nat) (old : WGates) (newWords : Nat) (new : WGates)

noncomputable section

/-! ## The statement (public) -/

/-- `2 ^ 64`. -/
def modulus : Nat := num
  (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0
  (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0
  (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0
  (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b0 (.b1 .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def gateSat (m : Nat) (w : Nat → Nat) (g : WGate) : Prop :=
  WGate.rec (motive := fun _ => Prop)
    (fun a b s => And (Lt (w s) m) (Exists (fun k : Nat => add (w a) (w b) = add (w s) (mul m k))))
    (fun a b lo hi => And (Lt (w lo) m) (mul (w a) (w b) = add (w lo) (mul m (w hi)))) g

def sat (m : Nat) (w : Nat → Nat) (gs : WGates) : Prop :=
  WGates.rec (motive := fun _ => Prop) True (fun g _ r => And (gateSat m w g) r) gs

/-- The two assignments have the same words at these places. -/
def agree (w v : Nat → Nat) (p : Pairs) : Prop := Pairs.rec (motive := fun _ => Prop) True (fun i j _ r => And (w i = v j) r) p

/-- `x` before the list `f`. A list of words has `i + 1` for the word `i`, and `0` where it ends. -/
def cons (x : Nat) (f : Nat → Nat) : Nat → Nat := fun k => Nat.rec (motive := fun _ => Nat) x (fun j _ => f j) k

def isIn (known : Nat → Nat) (i : Nat) : Prop := Exists (fun k : Nat => known k = Nat.succ i)

def givens (p : Pairs) : Nat → Nat := Pairs.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.zero) (fun _ j _ r => cons (Nat.succ j) r) p

/-- The first `n` words are known. -/
def allIn (known : Nat → Nat) (n : Nat) : Prop := Nat.rec (motive := fun _ => Prop) True (fun i r => And (isIn known i) r) n

/-- Each gate reads what is known by then, and in the end all of `n` words are. -/
def runs (n : Nat) (gs : WGates) : (Nat → Nat) → Prop :=
  WGates.rec (motive := fun _ => (Nat → Nat) → Prop) (fun known => allIn known n)
    (fun g _ r known => WGate.rec (motive := fun _ => Prop)
      (fun a b s => And (isIn known a) (And (isIn known b) (r (cons (Nat.succ s) known))))
      (fun a b lo hi => And (isIn known a) (And (isIn known b) (r (cons (Nat.succ hi) (cons (Nat.succ lo) known))))) g) gs

def products (gs : WGates) : Nat :=
  WGates.rec (motive := fun _ => Nat) Nat.zero (fun g _ r => WGate.rec (motive := fun _ => Nat) (fun _ _ _ => r) (fun _ _ _ _ => Nat.succ r) g) gs
def sums (gs : WGates) : Nat :=
  WGates.rec (motive := fun _ => Nat) Nat.zero (fun g _ r => WGate.rec (motive := fun _ => Nat) (fun _ _ _ => Nat.succ r) (fun _ _ _ _ => r) g) gs

/-- **The public statement about a circuit of words and its successor.** -/
def WordRatchets (s : WStep) : Prop :=
  WStep.rec (motive := fun _ => Prop)
    (fun inputs outputs oldWords old newWords new =>
      And (And (∀ w : Nat → Nat, sat modulus w old → Exists (fun v : Nat → Nat => And (sat modulus v new) (And (agree w v inputs) (agree w v outputs))))
        (∀ v : Nat → Nat, sat modulus v new → Exists (fun w : Nat → Nat => And (sat modulus w old) (And (agree w v inputs) (agree w v outputs)))))
      (And (And (Lt (add (products new) (sums new)) (add (products old) (sums old))) (And (Le (products new) (products old)) (Le (sums new) (sums old))))
        (And (Le newWords oldWords) (runs newWords new (givens inputs))))) s

end

/-! ## The proofs (private) -/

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

/-- `x = a * p + b * p` on the words `a b p lo₁ hi₁ lo₂ hi₂ x`. -/
local notation "twoGates" => WGates.cons (WGate.mul Z n2 n3 n4) (WGates.cons (WGate.mul n1 n2 n5 n6) (WGates.cons (WGate.add n3 n5 n7) WGates.nil))
/-- `x = p * (a + b)` on the words `a b p s hi x`. -/
local notation "oneGates" => WGates.cons (WGate.add Z n1 n3) (WGates.cons (WGate.mul n2 n3 n5 n4) WGates.nil)
local notation "lotsIn" => Pairs.cons Z Z (Pairs.cons n1 n1 (Pairs.cons n2 n2 Pairs.nil))
local notation "lotsOut" => Pairs.cons n7 n5 Pairs.nil

namespace Proofs

open PanZk.ZkLean.VkRefinement.Proofs hiding trans symm
open PanZk.ZkLean.VaultFloor.Proofs

local notation "eqT" => PanZk.ZkLean.VkRefinement.Proofs.trans
local notation "eqS" => PanZk.ZkLean.VkRefinement.Proofs.symm

noncomputable section

def prev (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) Z (fun n _ => n) n

theorem succ_inj (a b : Nat) (h : S a = S b) : a = b := congrArg prev h

theorem cancel (a b : Nat) (c : Nat) : add a c = add b c → a = b :=
  Nat.rec (motive := fun c => add a c = add b c → a = b) (fun h => h) (fun c ih h => ih (succ_inj (add a c) (add b c) h)) c

/-- Nothing but zero added to a number leaves it. -/
theorem more (P : Prop) (x : Nat) (m : Nat) : add m (S x) = m → P :=
  Nat.rec (motive := fun m => add m (S x) = m → P) (fun h => zero_ne_succ (add Z x) P (eqS h))
    (fun m ih h => ih (succ_inj (add m (S x)) m (eqT (eqS (succ_add m (S x))) h))) m

theorem zero_mul (b : Nat) : mul Z b = Z := Nat.rec (motive := fun b => mul Z b = Z) rfl (fun _ ih => ih) b

theorem mul_comm (a : Nat) (b : Nat) : mul a b = mul b a :=
  Nat.rec (motive := fun b => mul a b = mul b a) (eqS (zero_mul a)) (fun b ih => eqT (congrArg (fun t => add t a) ih) (eqS (succ_mul b a))) b

theorem add_mul (a b : Nat) (p : Nat) : mul (add a b) p = add (mul a p) (mul b p) :=
  Nat.rec (motive := fun p => mul (add a b) p = add (mul a p) (mul b p)) rfl
    (fun p ih => eqT (congrArg (fun t => add t (add a b)) ih) (add_swap (mul a p) (mul b p) a b)) p

/-- A remainder is not a multiple past itself. -/
theorem no_wrap (P : Prop) (m r t k : Nat) (hr : Lt r m) (h : r = add t (add (mul m k) m)) : P :=
  Exists.rec (motive := fun _ => P)
    (fun d hd => more P (add (add t (mul m k)) d) m
      (eqT (eqS (add_assoc m (add t (mul m k)) (S d)))
        (eqT (congrArg (fun x => add x (S d)) (eqT (add_comm m (add t (mul m k))) (eqT (add_assoc t (mul m k) m) (eqS h)))) hd)))
    hr

/-- A number has one remainder. -/
theorem one_rest (m r t : Nat) (hr : Lt r m) (ht : Lt t m) (q : Nat) : ∀ k, add r (mul m q) = add t (mul m k) → r = t :=
  Nat.rec (motive := fun q => ∀ k, add r (mul m q) = add t (mul m k) → r = t)
    (fun k => Nat.rec (motive := fun k => add r (mul m Z) = add t (mul m k) → r = t) (fun h => h) (fun k _ h => no_wrap (r = t) m r t k hr h) k)
    (fun q ih k => Nat.rec (motive := fun k => add r (mul m (S q)) = add t (mul m k) → r = t)
      (fun h => no_wrap (r = t) m t r q ht (eqS h))
      (fun k _ h => ih k (cancel (add r (mul m q)) (add t (mul m k)) m
        (eqT (add_assoc r (mul m q) m) (eqT h (eqS (add_assoc t (mul m k) m)))))) k) q

def Rest (m n : Nat) : Prop := Exists (fun r : Nat => Exists (fun q : Nat => And (Lt r m) (n = add r (mul m q))))

theorem zero_lt (m : Nat) (hm : Pos m) : Lt Z m :=
  Exists.rec (motive := fun _ => Lt Z m) (fun p hp => Exists.intro p (eqT (zero_add (S p)) hp)) hm

/-- And it has one. -/
theorem rest (m : Nat) (hm : Pos m) (n : Nat) : Rest m n :=
  Nat.rec (motive := fun n => Rest m n) (Exists.intro Z (Exists.intro Z (And.intro (zero_lt m hm) rfl)))
    (fun n ih => Exists.rec (motive := fun _ => Rest m (S n))
      (fun r hr => Exists.rec (motive := fun _ => Rest m (S n))
        (fun q hq => And.rec (motive := fun _ => Rest m (S n))
          (fun lt e => Exists.rec (motive := fun _ => Rest m (S n))
            (fun d hd => Nat.rec (motive := fun d => add r (S d) = m → Rest m (S n))
              (fun hd => Exists.intro Z (Exists.intro (S q) (And.intro (zero_lt m hm)
                (eqT (congrArg (fun t => S t) e) (eqT (eqS (succ_add r (mul m q))) (eqT (congrArg (fun t => add t (mul m q)) hd)
                  (eqT (add_comm m (mul m q)) (eqS (zero_add (mul m (S q)))))))))))
              (fun d _ hd => Exists.intro (S r) (Exists.intro q (And.intro (Exists.intro d (eqT (succ_add r (S d)) hd))
                (eqT (congrArg (fun t => S t) e) (eqS (succ_add r (mul m q)))))))
              d hd)
            lt)
          hq)
        hr)
      ih) n

/-- Two products of one factor and their sum are the product with the sum, modulo `m`, whatever was carried where. -/
theorem lots (m a b p l h l' h' x k s j y q : Nat) (e₁ : mul a p = add l (mul m h)) (e₂ : mul b p = add l' (mul m h')) (e₃ : add l l' = add x (mul m k))
    (e₄ : add a b = add s (mul m j)) (e₅ : mul p s = add y (mul m q)) (hx : Lt x m) (hy : Lt y m) : x = y :=
  one_rest m x y hx hy (add k (add h h')) (add q (mul j p))
    (eqT (congrArg (fun t => add x t) (mul_add m k (add h h')))
    (eqT (eqS (add_assoc x (mul m k) (mul m (add h h'))))
    (eqT (congrArg (fun t => add t (mul m (add h h'))) (eqS e₃))
    (eqT (congrArg (fun t => add (add l l') t) (mul_add m h h'))
    (eqT (add_swap l l' (mul m h) (mul m h'))
    (eqT (congrArg (fun t => add t (add l' (mul m h'))) (eqS e₁))
    (eqT (congrArg (fun t => add (mul a p) t) (eqS e₂))
    (eqT (eqS (add_mul a b p))
    (eqT (congrArg (fun t => mul t p) e₄)
    (eqT (add_mul s (mul m j) p)
    (eqT (congrArg (fun t => add t (mul (mul m j) p)) (eqT (mul_comm s p) e₅))
    (eqT (congrArg (fun t => add (add y (mul m q)) t) (mul_assoc m j p))
    (eqT (add_assoc y (mul m q) (mul m (mul j p)))
    (congrArg (fun t => add y t) (eqS (mul_add m q (mul j p)))))))))))))))))

/-- The six words of the new circuit. -/
def six (a b p s h x : Nat) : Nat → Nat := cons a (cons b (cons p (cons s (cons h (cons x (fun _ => Z))))))
/-- The eight words of the old one. -/
def eight (a b p l h l' h' x : Nat) : Nat → Nat := cons a (cons b (cons p (cons l (cons h (cons l' (cons h' (cons x (fun _ => Z))))))))

theorem lots_there (m : Nat) (hm : Pos m) (w : Nat → Nat) (hw : sat m w twoGates) :
    Exists (fun v : Nat → Nat => And (sat m v oneGates) (And (agree w v lotsIn) (agree w v lotsOut))) :=
  have g₁ : And (Lt (w n3) m) (mul (w Z) (w n2) = add (w n3) (mul m (w n4))) := andL hw
  have g₂ : And (Lt (w n5) m) (mul (w n1) (w n2) = add (w n5) (mul m (w n6))) := andL (andR hw)
  have g₃ : And (Lt (w n7) m) (Exists (fun k : Nat => add (w n3) (w n5) = add (w n7) (mul m k))) := andL (andR (andR hw))
  Exists.rec (motive := fun _ => Exists (fun v : Nat → Nat => And (sat m v oneGates) (And (agree w v lotsIn) (agree w v lotsOut))))
    (fun k hk => Exists.rec (motive := fun _ => Exists (fun v : Nat → Nat => And (sat m v oneGates) (And (agree w v lotsIn) (agree w v lotsOut))))
      (fun s hs => Exists.rec (motive := fun _ => Exists (fun v : Nat → Nat => And (sat m v oneGates) (And (agree w v lotsIn) (agree w v lotsOut))))
        (fun j hj => Exists.rec (motive := fun _ => Exists (fun v : Nat → Nat => And (sat m v oneGates) (And (agree w v lotsIn) (agree w v lotsOut))))
          (fun y hy => Exists.rec (motive := fun _ => Exists (fun v : Nat → Nat => And (sat m v oneGates) (And (agree w v lotsIn) (agree w v lotsOut))))
            (fun q hq => Exists.intro (six (w Z) (w n1) (w n2) s q y)
              (And.intro (And.intro (And.intro (andL hj) (Exists.intro j (andR hj))) (And.intro hq True.intro))
                (And.intro (And.intro rfl (And.intro rfl (And.intro rfl True.intro)))
                  (And.intro (lots m (w Z) (w n1) (w n2) (w n3) (w n4) (w n5) (w n6) (w n7) k s j y q (andR g₁) (andR g₂) hk (andR hj) (andR hq) (andL g₃) (andL hq))
                    True.intro))))
            hy)
          (rest m hm (mul (w n2) s)))
        hs)
      (rest m hm (add (w Z) (w n1))))
    (andR g₃)

theorem lots_back (m : Nat) (hm : Pos m) (v : Nat → Nat) (hv : sat m v oneGates) :
    Exists (fun w : Nat → Nat => And (sat m w twoGates) (And (agree w v lotsIn) (agree w v lotsOut))) :=
  have g₁ : And (Lt (v n3) m) (Exists (fun k : Nat => add (v Z) (v n1) = add (v n3) (mul m k))) := andL hv
  have g₂ : And (Lt (v n5) m) (mul (v n2) (v n3) = add (v n5) (mul m (v n4))) := andL (andR hv)
  Exists.rec (motive := fun _ => Exists (fun w : Nat → Nat => And (sat m w twoGates) (And (agree w v lotsIn) (agree w v lotsOut))))
    (fun j hj => Exists.rec (motive := fun _ => Exists (fun w : Nat → Nat => And (sat m w twoGates) (And (agree w v lotsIn) (agree w v lotsOut))))
      (fun l hl => Exists.rec (motive := fun _ => Exists (fun w : Nat → Nat => And (sat m w twoGates) (And (agree w v lotsIn) (agree w v lotsOut))))
        (fun h hh => Exists.rec (motive := fun _ => Exists (fun w : Nat → Nat => And (sat m w twoGates) (And (agree w v lotsIn) (agree w v lotsOut))))
          (fun l' hl' => Exists.rec (motive := fun _ => Exists (fun w : Nat → Nat => And (sat m w twoGates) (And (agree w v lotsIn) (agree w v lotsOut))))
            (fun h' hh' => Exists.rec (motive := fun _ => Exists (fun w : Nat → Nat => And (sat m w twoGates) (And (agree w v lotsIn) (agree w v lotsOut))))
              (fun x hx => Exists.rec (motive := fun _ => Exists (fun w : Nat → Nat => And (sat m w twoGates) (And (agree w v lotsIn) (agree w v lotsOut))))
                (fun k hk => Exists.intro (eight (v Z) (v n1) (v n2) l h l' h' x)
                  (And.intro (And.intro hh (And.intro hh' (And.intro (And.intro (andL hk) (Exists.intro k (andR hk))) True.intro)))
                    (And.intro (And.intro rfl (And.intro rfl (And.intro rfl True.intro)))
                      (And.intro (lots m (v Z) (v n1) (v n2) l h l' h' x k (v n3) j (v n5) (v n4) (andR hh) (andR hh') (andR hk) hj (andR g₂) (andL hk) (andL g₂))
                        True.intro))))
                hx)
              (rest m hm (add l l')))
            hl')
          (rest m hm (mul (v n1) (v n2))))
        hl)
      (rest m hm (mul (v Z) (v n2))))
    (andR g₁)

/-- **Two lots at one price, by one product for two.** -/
theorem two_lots (hm : Pos modulus) : WordRatchets (WStep.mk lotsIn lotsOut n8 twoGates n6 oneGates) :=
  And.intro (And.intro (lots_there modulus hm) (lots_back modulus hm))
    (And.intro (And.intro (Exists.intro Z rfl) (And.intro (Exists.intro n1 rfl) (Exists.intro Z rfl)))
      (And.intro (Exists.intro n2 rfl)
        (And.intro (Exists.intro Z rfl) (And.intro (Exists.intro n1 rfl)
          (And.intro (Exists.intro n3 rfl) (And.intro (Exists.intro Z rfl)
            (And.intro (Exists.intro n1 rfl) (And.intro (Exists.intro Z rfl) (And.intro (Exists.intro n2 rfl)
              (And.intro (Exists.intro n5 rfl) (And.intro (Exists.intro n4 rfl) (And.intro (Exists.intro n3 rfl) True.intro))))))))))))

end

end Proofs

#assert_std_axioms Proofs.lots Proofs.lots_there Proofs.lots_back Proofs.two_lots

end PanZk.ZkLean.WordRatchetFloor

-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.HiddenRun

/-!
# `Dsig.Crypto.HiddenChain` — the hiding runs of one proof, one after the other

A hiding proof runs its coprocessors' verifiers in a fixed order on one mask bank
(`ZkSlabVerifier::run_hidden`, called once per coprocessor). The bank is bound by the commitment
before the first coin (`ZkSlabVerifier::new_uniform`). Run `i` draws its own `n_i` coins, then its
product challenge `e_i` when it is sealed (`Recorder::seal_verifier`), so it takes `n_i + 1` coins
of the transcript, after every coin of the runs before it.

* `Co`: one coprocessor's run: its program (`Dsig.Crypto.HiddenRun.VProg`), its number of coins
  and its block of the bank. `width`, `total`: the coins it takes, and all of them.
* `chainAccepts`: every run is accepted (`HiddenRun.accepts`: its queries and claims hold of the
  bank and its product check passes). The prover of each run is a function of every coin drawn
  before the run.
* `chain_hidden_sound`: if the transparent verifier of one run accepts every strategy on at most
  `X / |S|` of its coins, the whole chain is accepted on at most `(X + 1) / |S|` of all its coins,
  whatever the other runs are and however the prover plays them.
-/

namespace Dsig.Crypto.HiddenRun

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

/-- One coprocessor's hiding run: its verifier, the coins it draws before its product challenge,
and its block of the bank. -/
structure Co (R P : Type) where
  prog : VProg R P
  n : Nat
  b : Block

namespace Co

variable {R P : Type}

/-- The coins a run takes: its own, then the product challenge. -/
def width (c : Co R P) : Nat := c.n + 1

/-- The coins of a whole proof's runs. -/
def total : List (Co R P) → Nat
  | [] => 0
  | c :: cs => c.width + total cs

end Co

section Chain

variable {R P : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **Every run of a proof is accepted.** `pre` is the coins drawn before the first run here; the
prover `A` gives each run its strategy from the coins drawn before it. -/
def chainAccepts (Q : P → R → Bool) (bank : Nat → R) (A : List R → Adv R) :
    List (Co R P) → List R → List R → Bool
  | [], _, _ => true
  | c :: cs, pre, v =>
    accepts Q c.prog c.b bank (A pre) (v.take c.n) ((v.drop c.n).headD zero) &&
      chainAccepts Q bank A cs (pre ++ v.take c.width) (v.drop c.width)

/-- A run's own coins and challenge are the first `width` coins of the rest. -/
theorem accepts_take (Q : P → R → Bool) (c : Co R P) (bank : Nat → R) (a : Adv R) (v : List R) :
    accepts Q c.prog c.b bank a ((v.take c.width).take c.n) (((v.take c.width).drop c.n).headD zero)
      = accepts Q c.prog c.b bank a (v.take c.n) ((v.drop c.n).headD zero) := by
  unfold Co.width
  rw [List.take_take, Nat.min_eq_left (Nat.le_succ _), List.drop_take]
  congr 1
  rw [show c.n + 1 - c.n = 1 by omega]
  cases v.drop c.n with
  | nil => rfl
  | cons x xs => rfl

/-- **One sound run makes the proof sound.** If run `i` is the hiding run of a verifier whose
transparent run accepts every strategy on at most `X · |S|^(n_i - 1)` of its `n_i` coins, the runs
of the proof are all accepted on at most `(X + 1) · |S|^(N - 1)` of their `N` coins, `N` the
coins of all the runs, for a bank fixed before the coins and any prover. -/
theorem chain_hidden_sound (S : List R) (hS : S.Nodup) (Q : P → R → Bool) (bank : Nat → R)
    (A : List R → Adv R) (X : Nat) :
    ∀ (cs : List (Co R P)) (i : Nat) (hi : i < cs.length),
      (∀ msg : Nat → List R → R, ((tuples S (cs[i]).n).filter (clearAccepts Q (cs[i]).prog msg)).length
        * S.length ≤ X * S.length ^ (cs[i]).n) →
      ∀ pre : List R, ((tuples S (Co.total cs)).filter (chainAccepts Q bank A cs pre)).length * S.length
        ≤ (X + 1) * S.length ^ Co.total cs
  | [], _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | c :: cs, 0, _, hX, pre => by
    have hrun := hidden_sound S hS Q c.prog c.n X hX c.b bank (A pre)
    have h := PointerLink.count_take S c.width (Co.total cs) (X + 1)
      (fun w => accepts Q c.prog c.b bank (A pre) (w.take c.n) ((w.drop c.n).headD zero)) hrun
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ fun v _ hv => ?_)) h
    simp only [chainAccepts, Bool.and_eq_true] at hv
    show accepts Q c.prog c.b bank (A pre) ((v.take c.width).take c.n) (((v.take c.width).drop c.n).headD zero) = true
    rw [accepts_take]
    exact hv.1
  | c :: cs, i + 1, hi, hX, pre => by
    have hi' : i < cs.length := Nat.lt_of_succ_lt_succ hi
    have h := count_compose S c.width (Co.total cs) 0 (X + 1) (fun _ => false)
      (fun v => chainAccepts Q bank A cs (pre ++ v.take c.width) (v.drop c.width))
      (by rw [List.filter_eq_nil_iff.mpr (fun _ _ => by decide)]; simp)
      (fun p hp _ => by
        have hl := tuples_length S c.width p hp
        have hc := chain_hidden_sound S hS Q bank A X cs i hi' hX (pre ++ p)
        refine Nat.le_trans (Nat.le_of_eq ?_) hc
        congr 2
        apply List.filter_congr
        intro s _
        rw [← hl, List.take_left, List.drop_left])
    rw [Nat.zero_add] at h
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ fun v _ hv => ?_)) h
    simp only [chainAccepts, Bool.and_eq_true] at hv
    exact hv.2

end Chain

#assert_std_axioms accepts_take chain_hidden_sound

end Dsig.Crypto.HiddenRun

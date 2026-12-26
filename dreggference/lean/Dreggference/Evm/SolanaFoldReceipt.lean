-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.FoldChain
import Solana.Root
import PanZk.Solana.FoldStep
import PanZk.Solana.FoldJoin

/-!
# Opening the last change table of a Solana bank fold

Keep the two child states of the final close. A finished chain alone has
forgotten the account changes. The right child still holds their lattice
sum. Check the disclosed table against every coordinate of that sum, and
against Agave's shape predicate. The close then gives a one-bank receipt
for this very table, even when the left child holds a longer history.

`Reached` is the statement supplied by a cycle run. `Trace.eval` is a
transparent reference receiver for the same two fixed programs. It reads
full witnesses, so it is for replay, not an EVM proof encoding.
-/

namespace Dreggference.Evm.SolanaFoldReceipt

open PanZk.Solana (Change)
open PanZk.Solana.FoldStep (stepPorts stepCircuit stepCircuit_acts)
open PanZk.Solana.FoldJoin (joinPorts joinCircuit joinCircuit_jact)
open PanZk.Solana.Fold (Word stateWords dec plus zeroRaw JAct)
open PanZk.Zkvm.CycleSound (Run Relation JoinRelation Log Ports)
open Solana
open PanZk.Solana.BankSlab (Raw bankHash serialize)
open PanZk.Passkey (sha256)

set_option autoImplicit false

def zero : List Word := List.replicate stateWords 0

abbrev Step := Relation stepCircuit stepPorts
abbrev Join := JoinRelation joinCircuit joinPorts

def Reached (out : List Word) : Prop :=
  ∃ log, Run Step Join (· = zero) log out

theorem reached_zero : Reached zero := ⟨.leaf _, .leaf rfl⟩

theorem width {s : List Word} (h : Reached s) : s.length = stateWords := by
  obtain ⟨log, run⟩ := h
  cases run with
  | leaf e => rw [e, zero, List.length_replicate]
  | step _ rel =>
    obtain ⟨_, _, _, _, _, rfl⟩ := rel
    simp only [stepPorts, List.length_map, List.length_range]
  | join _ _ rel =>
    obtain ⟨_, _, _, _, _, rfl⟩ := rel
    simp only [joinPorts, List.length_map, List.length_range]

/-- Name the two outer SHA inputs of each closing join. The output
registers alone need not determine the witness. -/
theorem annotated {a b c : PanZk.Solana.Fold.St} (j : JAct a b c) :
    ∃ cl, FoldChain.JActAt a b c cl := by
  cases j with
  | concat p q r s t u v w x y z => exact ⟨_, .concat _ _ _ p q r s t u v w x y z⟩
  | close sig last inner raw p q r s t u v w x y z =>
    exact ⟨_, .close _ _ _ sig last inner raw p q r s t u v w x y z⟩
  | chain p q r s t u v => exact ⟨_, .chain _ _ _ p q r s t u v⟩

noncomputable def closeOf (l r _x t : List Word) :
    Option (List UInt8 × List UInt8) := by
  classical
  exact if j : JAct (dec l) (dec r) (dec t) then (annotated j).choose else none

/-- A positive-length result of these keys is a chain from its own
opening. The only exception is local to the joins of this execution. -/
theorem receipt {s : List Word} (h : Reached s) (tag : (dec s).banks = true)
    (pos : (dec s).k ≠ 0) :
    (∃ (inner : List UInt8) (parent : Chain.State) (bs : List Chain.Block), bs.length = (dec s).k ∧
      Chain.ReceiptWith ⟨(dec s).h0, 0⟩ inner parent bs (dec s).h) ∨
    ∃ log, Run Step Join (· = zero) log s ∧
      Dsig.CollisionIn sha256 (FoldChain.logInputs (fun _ => .empty) closeOf log) := by
  obtain ⟨log, run⟩ := h
  have inv := FoldChain.fold_sound (n := stateWords) (fun _ => .empty) closeOf
    (fun _ _ _ rel => stepCircuit_acts rel)
    (fun l r x t len rel => by
      have j := joinCircuit_jact rel len
      rw [closeOf, dif_pos j]
      exact (annotated j).choose_spec)
    (fun _ _ _ rel => by
      obtain ⟨_, _, _, _, _, rfl⟩ := rel
      simp only [stepPorts, List.length_map, List.length_range])
    (fun _ _ _ _ rel => by
      obtain ⟨_, _, _, _, _, rfl⟩ := rel
      simp only [joinPorts, List.length_map, List.length_range])
    (fun w e => by
      change w = zero at e
      subst w
      refine ⟨FoldChain.invAt_zero zero ?_ _, List.length_replicate⟩
      intro i
      simp [zero, List.getD, List.getElem?_replicate]
      split <;> rfl) run
  rcases inv.2 with good | col
  · exact .inl (FoldChain.receiptWith_of good tag pos _ rfl)
  · exact .inr ⟨log, run, col⟩

/-- The fixed key determines both the rows and every port. -/
def applyRows (c : PanZk.Zkvm.WordCompile.WordCircuit) (p : Ports)
    (input : List Word) (a : Array Word) : Option (List Word) :=
  let w := fun i => a.getD i 0
  if a.size = c.numWords ∧ p.stateIn.map w = input ∧ c.Sat w then
    some (p.stateOut.map w)
  else none

theorem applyRows_sound {c : PanZk.Zkvm.WordCompile.WordCircuit} {p : Ports}
    {input out : List Word} {a : Array Word} (fixed : p.fixed = []) (pub : p.pub = [])
    (ok : applyRows c p input a = some out) : Relation c p input [] out := by
  simp only [applyRows] at ok
  split at ok
  · rename_i h
    exact ⟨_, h.2.2, by simp [fixed], h.2.1, by simp [pub], Option.some.inj ok⟩
  · contradiction

inductive Trace where
  | start
  | step (prev : Trace) (words : Array Word)
  | join (left right : Trace) (words : Array Word)

def Trace.eval : Trace → Option (List Word)
  | .start => some zero
  | .step prev words => do applyRows stepCircuit stepPorts (← prev.eval) words
  | .join left right words => do
    let l ← left.eval
    let r ← right.eval
    applyRows joinCircuit joinPorts (l ++ r) words

theorem Trace.reached {tr : Trace} {out : List Word} (ok : tr.eval = some out) :
    Reached out := by
  induction tr generalizing out with
  | start => cases ok; exact reached_zero
  | step prev a ih =>
    simp only [eval, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨s, e, rows⟩ := ok
    obtain ⟨_, run⟩ := ih e
    exact ⟨_, .step run (applyRows_sound rfl rfl rows)⟩
  | join l r a il ir =>
    simp only [eval, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨s, e, t, f, rows⟩ := ok
    obtain ⟨_, left⟩ := il e
    obtain ⟨_, right⟩ := ir f
    exact ⟨_, .join left right (applyRows_sound rfl rfl rows)⟩

/-- A cut through the tree immediately before the final bank is closed. -/
structure Cut where
  left : List Word
  right : List Word
  out : List Word

def Cut.Proved (x : Cut) : Prop :=
  Reached x.left ∧ Reached x.right ∧ Join x.left x.right [] x.out

def replay (l r : Trace) (a : Array Word) : Option Cut := do
  let left ← l.eval
  let right ← r.eval
  let out ← applyRows joinCircuit joinPorts (left ++ right) a
  return ⟨left, right, out⟩

theorem replay_sound {l r : Trace} {a : Array Word} {x : Cut} (ok : replay l r a = some x) :
    x.Proved := by
  simp only [replay, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨_, el, _, er, _, rows, rfl⟩ := ok
  exact ⟨Trace.reached el, Trace.reached er, applyRows_sound rfl rfl rows⟩

theorem Cut.Proved.reached {x : Cut} (proof : x.Proved) : Reached x.out := by
  obtain ⟨⟨_, l⟩, ⟨_, r⟩, j⟩ := proof
  exact ⟨_, .join l r j⟩

/-- Materialize each image's BLAKE3 root once, before walking the lanes. -/
def net (cs : List Change) : Raw :=
  Root.advance zeroRaw (Root.block ⟨0, [], cs⟩).delta

theorem net_eq (cs : List Change) : net cs = Chain.advance zeroRaw cs :=
  Root.advance_block zeroRaw ⟨0, [], cs⟩

/-- No claim about the order of a subset of records can replace the
whole net table. Each lane of the signed delta is checked modulo 2^16. -/
def checkDelta (acc : Raw) (cs : List Change) : Bool :=
  Bank.shape (Chain.delta cs) &&
    (let change := net cs
     (List.finRange 1024).all fun i => acc i == change i)

theorem delta_sound {acc : Raw} {cs : List Change} (ok : checkDelta acc cs = true) (raw : Raw) :
    Bank.shape (Chain.delta cs) = true ∧ plus raw acc = Chain.advance raw cs := by
  simp only [checkDelta, net_eq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
  refine ⟨ok.1, ?_⟩
  funext i
  apply Fin.ext
  rw [plus, ok.2 i (List.mem_finRange i)]
  simp only [Fin.val_add, Chain.advance, SignedDifference.advance, Chain.rawInt, zeroRaw, Fin.val_zero]
  omega

/-- Both mode bits matter. Concatenating two change runs or chaining two
bank runs does not expose a bank's delta at the right input. -/
def check (x : Cut) (cs : List Change) (bank : List UInt8) : Bool :=
  (dec x.left).banks && !(dec x.right).banks &&
    (dec x.out).h == bank && checkDelta (dec x.right).acc cs

/-- The last edge opens its own parent vector. Its parent hash is the
end of the left subtree and the child hash is the receiver's target. -/
def Last (x : Cut) (cs : List Change) (bank : List UInt8) : Prop :=
  (dec x.out).banks = true ∧ (dec x.out).k = (dec x.left).k + 1 ∧
  (dec x.out).h0 = (dec x.left).h0 ∧ (dec x.out).h = bank ∧
  ∃ inner raw sig last,
    Chain.ReceiptWith ⟨(dec x.left).h, 0⟩ inner ⟨(dec x.left).h, raw⟩
      [⟨sig, last, cs⟩] bank

theorem checked_close {x : Cut} {cs : List Change} {bank : List UInt8}
    (j : JAct (dec x.left) (dec x.right) (dec x.out)) (ok : check x cs bank = true) :
    Last x cs bank := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
  obtain ⟨⟨⟨hl, hr⟩, hb⟩, delta⟩ := ok
  cases j with
  | concat h => rw [hl] at h; cases h
  | chain _ h => rw [hr] at h; cases h
  | close sig last inner raw _ _ _ _ len ilen opened tag first hash count =>
    obtain ⟨shape, adv⟩ := delta_sound delta raw
    exact ⟨tag, count, first, hb, inner, raw, sig, last,
      ⟨rfl, ilen, opened.symm⟩, ⟨bank, plus raw (dec x.right).acc⟩,
      .snoc (.nil _) ⟨shape, len, adv, hb.symm.trans hash⟩, rfl⟩

theorem last_of_proved {x : Cut} {cs : List Change} {bank : List UInt8}
    (proof : x.Proved) (ok : check x cs bank = true) :
    Reached x.out ∧ Last x cs bank :=
  ⟨proof.reached, checked_close
    (joinCircuit_jact proof.2.2 (width proof.1)) ok⟩

#tooth changed_lane_refused : ∀ {acc : Raw} {cs : List Change} (i : Fin 1024),
    acc i ≠ Chain.advance zeroRaw cs i → checkDelta acc cs ≠ true := by
  intro acc cs i ne ok
  simp only [checkDelta, net_eq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
  exact ne (ok.2 i (List.mem_finRange i))

#guard Trace.start.eval == some zero
#guard (Trace.step .start #[]).eval.isNone
#guard checkDelta zeroRaw []
#guard !checkDelta (fun i => if i.val = 1023 then 1 else 0) []

#assert_std_axioms receipt Trace.reached replay_sound Cut.Proved.reached delta_sound last_of_proved changed_lane_refused

end Dreggference.Evm.SolanaFoldReceipt

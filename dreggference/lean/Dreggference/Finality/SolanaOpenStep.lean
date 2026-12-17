-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Finality.SolanaRoot
import Dreggference.Finality.SolanaStep
import PanZk.Solana.BankOpen

/-!
# The emitted circuit of one bank with tree openings proves `SolanaRoot.Step`

`PanZk.Solana.BankOpen.stepCircuit s` hashes each changed image by a BLAKE3 tree opening.
`stepCircuit_step`: every satisfying trace is a `SolanaRoot.Step` from the parent state its public
words hold to the child state, for the block whose signature count and last blockhash are its
public inner message words and whose table is the root records of the openings it holds
(`recOf`: the change's address, the image length, the opening's output), each record bound by its
opening (`SolanaRoot.Bound`).

So `SolanaRoot.chain_binds_images` applies to a chain of these steps against the chain of the
images: up to a SHA-256 collision, a lattice relation between distinct root outputs or a BLAKE3
compression collision, every bank's records are the root records of that bank's images, and
(`SolanaRoot.bound_opens`) every opening the circuit holds opens the image it stands for.
-/

namespace Dreggference.Finality.SolanaOpenStep

open PanZk.Solana.BankOpen
open PanZk.Solana.BankStep (parentAcc changesBase lamportsOf Increasing)
open PanZk.Solana.BankSlab (Raw serialize le64 bankHash rawOf innerOf)
open PanZk.Solana.Blake3 (Tree chunks Output)
open SignedDifference (DeltaOn)
open SolanaRoot (Root Bound)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-- A side's root record: the change's address, the image length, the opening's output. -/
def recOf (w : Nat → BitVec 64) (p : Placed) : Option (Nat × Tree) → Option Root
  | none => none
  | some (l, t) => (t.out (chunks l) 0).map fun o => ⟨keyWords w p, l, o⟩

/-- The records a trace's table removes and adds. -/
def deltaOf (w : Nat → BitVec 64) (s : List Change) : DeltaOn Root :=
  ⟨(place s changesBase).filterMap fun p => recOf w p (p.newSide w),
   (place s changesBase).filterMap fun p => recOf w p (p.oldSide w)⟩

def blockOf (w : Nat → BitVec 64) (s : List Change) : SolanaRoot.Block :=
  ⟨UInt64.ofNat (lamportsOf ((innerOf w 0).drop 32)), (innerOf w 0).drop 40, deltaOf w s⟩

def childState (w : Nat → BitVec 64) (s : List Change) : SolanaChain.State :=
  ⟨PanZk.Passkey.digestBytes (PanZk.Solana.BankSlab.digestOf 0 w), rawOf w (stepCircuitRows s).2⟩

/-- Elements of a list strictly increasing under `f` are determined by `f`. -/
theorem pairwise_inj {α : Type} (f : α → Bytes) : ∀ (l : List α), l.Pairwise (fun a b => f a < f b) →
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, a, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: xs, h, a, ha, b, hb, e => by
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · rw [ha, hb]
    · have := hx b hb
      rw [← ha, e] at this
      exact absurd this (List.lt_irrefl _)
    · have := hx a ha
      rw [← hb, ← e] at this
      exact absurd this (List.lt_irrefl _)
    · exact pairwise_inj f xs hxs a ha b hb e

theorem recOf_key {w : Nat → BitVec 64} {p : Placed} {x : Option (Nat × Tree)} {r : Root}
    (h : recOf w p x = some r) : r.key = keyWords w p ∧ ∃ l t, x = some (l, t) ∧ r.len = l ∧
      t.out (chunks l) 0 = some r.out := by
  match x, h with
  | some (l, t), h =>
    simp only [recOf, Option.map_eq_some_iff] at h
    obtain ⟨o, ho, rfl⟩ := h
    exact ⟨rfl, l, t, rfl, rfl, ho⟩

theorem bound_of {w : Nat → BitVec 64} {p : Placed} {l : Nat} {t : Tree} {r : Root} (ok : SideOk w p l t)
    (h : recOf w p (some (l, t)) = some r) : Bound r t := by
  obtain ⟨hk, l', t', e, hl, ho⟩ := recOf_key h
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  cases r with
  | mk key len out =>
  simp only at hk hl ho
  subst hl
  refine ⟨ok.fits, ok.spine, ho, by rw [hk]; simp [keyWords], fun i hi => by rw [hk]; exact ok.key i hi, ?_⟩
  have := ok.len
  unfold PanZk.Solana.BankStep.maxImage at this
  show 32 ≤ len ∧ len < 2 ^ 64
  omega

theorem sum_filterMap_map {α β : Type} (g : α → Option β) (v : β → Int) (l : List α) :
    ((l.filterMap g).map v).sum = (l.map fun a => (g a).elim 0 v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons]
    cases e : g a with
    | none => simp [e, ih]
    | some b => simp [e, ih]

theorem sum_sub {α : Type} (ps : List α) (f g : α → Int) :
    (ps.map fun p => f p - g p).sum = (ps.map f).sum - (ps.map g).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_filterMap (w : Nat → BitVec 64) (ps : List Placed) (f : Placed → Option (Nat × Tree))
    (i : Fin 1024) :
    SignedDifference.sum (ps.filterMap fun p => recOf w p (f p)) (SignedDifference.value SolanaRoot.L i) =
      (ps.map fun p => latOpt (f p) i).sum := by
  rw [SignedDifference.sum, sum_filterMap_map]
  congr 1
  apply List.map_congr_left
  intro p _
  cases e : f p with
  | none => simp [recOf, latOpt]
  | some x =>
    obtain ⟨l, t⟩ := x
    cases eo : t.out (chunks l) 0 with
    | none => simp [recOf, latOpt, eo]
    | some o => simp [recOf, latOpt, eo, SignedDifference.value, SolanaRoot.L]

/-- **One bank.** Every trace satisfying the emitted circuit of a well-formed shape is a
`SolanaRoot.Step` from its parent state to its child state, for the block of its signature count,
last blockhash and the root records of the openings it holds. -/
theorem stepCircuit_step (s : List Change) (hs : ∀ c ∈ s, c.WF) (pubIo : List (BitVec 64))
    (w : Nat → BitVec 64) (h : (stepCircuit s).Sat pubIo w) :
    SolanaRoot.Step (SolanaStep.parentState w) (blockOf w s) (childState w s) := by
  obtain ⟨ok, inc, acc, digest⟩ := stepCircuit_sound s hs pubIo w h
  let ps := place s changesBase
  have pw : (ps.map (keyWords w)).Pairwise (· < ·) := SolanaStep.pairwise_of_increasing _ inc
  rw [List.pairwise_map] at pw
  have ordered (f : Placed → Option (Nat × Tree)) :
      (ps.filterMap fun p => recOf w p (f p)).Pairwise (fun a b => a.key < b.key) := by
    rw [List.pairwise_filterMap]
    refine pw.imp_of_mem (fun {a b} _ _ lt => ?_)
    intro x hx y hy
    rw [(recOf_key hx).1, (recOf_key hy).1]
    exact lt
  refine ⟨⟨ordered _, ordered _, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx hx'
    obtain ⟨p, hp, ex⟩ := List.mem_filterMap.1 hx
    obtain ⟨q, hq, ey⟩ := List.mem_filterMap.1 hx'
    obtain ⟨kx, l, t, sx, lx, ox⟩ := recOf_key ex
    obtain ⟨ky, l', t', sy, ly, oy⟩ := recOf_key ey
    have pq : p = q := pairwise_inj (keyWords w) ps pw p hp q hq (kx.symm.trans ky)
    subst pq
    have ll : l = l' := lx.symm.trans ly
    subst ll
    exact (ok p hp).differ l t' t sy sx (by rw [oy, ox])
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 hx
      obtain ⟨_, l, t, sx, _, _⟩ := recOf_key e
      rw [sx] at e
      exact ⟨t, bound_of ((ok p hp).old l t sx) e⟩
    · obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 hx
      obtain ⟨_, l, t, sx, _, _⟩ := recOf_key e
      rw [sx] at e
      exact ⟨t, bound_of ((ok p hp).new l t sx) e⟩
  · show ((innerOf w 0).drop 40).length = 32
    rw [List.length_drop, SolanaStep.innerOf_length]
  · funext i
    apply Fin.ext
    show (w ((stepCircuitRows s).2 i)).toNat % 65536 = _
    simp only [SolanaRoot.advance, blockOf, deltaOf, SignedDifference.advance, SignedDifference.net,
      sum_filterMap, SolanaChain.rawInt, SolanaStep.parentState, rawOf]
    have a := acc i
    rw [sum_sub] at a
    omega
  · show PanZk.Passkey.digestBytes _ = bankHash ((innerOf w 0).take 32) _ ((innerOf w 0).drop 40) _
    rw [digest, bankHash]
    show _ = PanZk.Passkey.sha256 (PanZk.Passkey.sha256 ((innerOf w 0).take 32 ++
      le64 (UInt64.ofNat (lamportsOf ((innerOf w 0).drop 32))) ++ (innerOf w 0).drop 40) ++
      serialize (rawOf w (stepCircuitRows s).2))
    rw [← SolanaStep.inner_split _ (SolanaStep.innerOf_length w)]

end Dreggference.Finality.SolanaOpenStep

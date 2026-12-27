-- SPDX-License-Identifier: AGPL-3.0-or-later
import Svm.Spec.Crypto.Keccak256
import PanZk.Keccak.Keccak256Slab

/-!
# The permutation used by Solana's Keccak syscall

The runtime updates arrays in nested loops. The word specification constructs
each array by index. In particular the runtime scatters the rotated lanes and
the specification reads them with the inverse index. We compare one round on
arbitrary lanes, then use the existing bridge to the word implementation.
-/

namespace SolanaLift.Ran.Keccak
open Dsig.Emit.MlDsa
open Svm.Crypto.Keccak256

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

section
variable {α : Type} (xs : List α) (dst : α → Nat) (f : α → UInt64 → UInt64) (a : Array UInt64)

/-- A sweep reads and writes the same lane at each step. Other inputs
(e.g. the column parities) have already been computed and are fixed. -/
def sweep : Array UInt64 :=
  xs.foldl (fun s x => s.set! (dst x) (f x s[dst x]!)) a

theorem sweep_size : (sweep xs dst f a).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [sweep, List.foldl_cons, ← sweep, ih, Array.size_set!]

theorem sweep_skip {i : Nat} (h : i ∉ xs.map dst) : (sweep xs dst f a)[i]! = a[i]! := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [sweep, List.foldl_cons, ← sweep, ih _ h.2, Array.getElem!_set!_ne _ _ _ _ (Ne.symm h.1)]

theorem sweep_get (nd : (xs.map dst).Nodup) {x : α} (mem : x ∈ xs) (lt : dst x < a.size) :
    (sweep xs dst f a)[dst x]! = f x a[dst x]! := by
  induction xs generalizing a with
  | nil => cases mem
  | cons y ys ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [sweep, List.foldl_cons, ← sweep]
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [sweep_skip _ _ _ _ nd.1, Array.getElem!_set!_self _ _ _ lt]
    · have ne : dst y ≠ dst x := fun eq => nd.1 (eq.symm ▸ List.mem_map_of_mem tail)
      rw [ih _ nd.2 tail (by rw [Array.size_set!]; exact lt), Array.getElem!_set!_ne _ _ _ _ ne]

private theorem sweep_ofFn {n : Nat} (sz : a.size = n) (nd : (xs.map dst).Nodup)
    (src : Nat → α) (cover : ∀ i < n, src i ∈ xs ∧ dst (src i) = i)
    (g : Fin n → UInt64) (eq : ∀ i : Fin n, f (src i) a[i.val]! = g i) :
    sweep xs dst f a = Array.ofFn g := by
  apply Array.ext
  · rw [sweep_size, sz, Array.size_ofFn]
  intro i hi hi'
  have h : i < n := by simpa using hi'
  obtain ⟨mem, at_i⟩ := cover i h
  have e := sweep_get xs dst f a nd mem (by rw [at_i, sz]; exact h)
  rw [at_i] at e
  rw [← getElem!_pos (sweep xs dst f a) i hi, Array.getElem_ofFn, e]
  exact eq ⟨i, h⟩

end

private def cells := (List.range 5).flatMap fun x => (List.range 5).map fun y => (x, y)
private def pos (p : Nat × Nat) := p.1 + 5 * p.2
private def xy (i : Nat) := (i % 5, i / 5)
private def dest (p : Nat × Nat) := p.2 + 5 * ((2 * p.1 + 3 * p.2) % 5)

private theorem grid : (cells.map pos).Nodup ∧ ∀ i < 25, xy i ∈ cells ∧ pos (xy i) = i := by
  decide +kernel

private theorem scatter : (cells.map dest).Nodup ∧
    ∀ i < 25, xy (piSrc i) ∈ cells ∧ dest (xy (piSrc i)) = i := by
  decide +kernel

private theorem rotl_eq (x r : UInt64) : rotl x r = rotl64 x r := by
  simp [rotl, rotl64]

private def columns (a : Array UInt64) :=
  sweep (List.range 5) id (fun x _ =>
    a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!) (Array.replicate 5 0)

private def theta (a c : Array UInt64) :=
  sweep cells pos (fun p w => w ^^^ (c[(p.1 + 4) % 5]! ^^^ rotl c[(p.1 + 1) % 5]! 1)) a

private def rhoPi (a : Array UInt64) :=
  sweep cells dest (fun p _ => rotl a[pos p]! rotations[pos p]!) (Array.replicate 25 0)

private def chi (a b : Array UInt64) :=
  sweep cells pos (fun p _ => b[pos p]! ^^^
    (~~~b[(p.1 + 1) % 5 + 5 * p.2]! &&& b[(p.1 + 2) % 5 + 5 * p.2]!)) a

private def step (a : Array UInt64) (r : Nat) :=
  let t := theta a (columns a)
  let e := chi t (rhoPi t)
  e.set! 0 (e[0]! ^^^ roundConstants[r]!)

private theorem columns_eq (a : Array UInt64) : columns a = kC a := by
  apply sweep_ofFn _ _ _ _ (by simp) (by simp [List.nodup_range]) id (by simp)
  intro i; rfl

private theorem theta_eq (a c : Array UInt64) (sz : a.size = 25) :
    theta a c = kA a (kD c) := by
  apply sweep_ofFn _ _ _ _ sz grid.1 xy grid.2
  intro i
  rw [kD, ofFn_get! _ _ (Nat.mod_lt _ (by decide : 0 < 5)), rotl_eq]
  rfl

private theorem rhoPi_eq (a : Array UInt64) : rhoPi a = kB a := by
  apply sweep_ofFn _ _ _ _ (by simp) scatter.1 (fun i => xy (piSrc i)) scatter.2
  intro i
  rw [(grid.2 _ (Dsig.Compiler.SlabKeccak.piSrc_lt i)).2, rotl_eq]
  rfl

private theorem chi_eq (a b : Array UInt64) (sz : a.size = 25) : chi a b = kE b := by
  apply sweep_ofFn _ _ _ _ sz grid.1 xy grid.2
  intro i
  rw [(grid.2 _ i.isLt).2]
  simp only [xy, Nat.mod_add_mod]

private theorem step_eq (a : Array UInt64) (sz : a.size = 25) (r : Nat) :
    step a r = keccakRound a keccakRC[r]! := by
  have h : (theta a (columns a)).size = 25 := (sweep_size ..).trans sz
  dsimp only [step]
  rw [keccakRound_eq, chi_eq _ _ h, rhoPi_eq, theta_eq _ _ sz, columns_eq]
  rfl

private theorem permute_steps (a : Array UInt64) : permute a = (List.range 24).foldl step a := by
  simp only [permute, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    ← List.range_eq_range']
  apply congrArg (fun fn => (List.range 24).foldl fn a)
  funext s r
  simp only [step, chi, rhoPi, theta, columns, sweep, cells, List.foldl_flatMap,
    List.foldl_map, pos, dest, id_eq]

/-- Svm executes the reference permutation on every 25-lane state. -/
theorem permute_eq (a : Array UInt64) (sz : a.size = 25) : permute a = keccakF a := by
  have all (rs : List Nat) (s : Array UInt64) (hs : s.size = 25) :
      rs.foldl step s = (rs.map fun r => keccakRC[r]!).foldl keccakRound s := by
    induction rs generalizing s with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldl_cons, step_eq _ hs, List.map_cons, List.foldl_cons, ih _ (keccakRound_size ..)]
  rw [permute_steps, all _ _ sz, show ((List.range 24).map fun r => keccakRC[r]!) =
    keccakRC.toList by decide +kernel, keccakF, Array.foldl_toList]

#assert_std_axioms permute_eq

end SolanaLift.Ran.Keccak

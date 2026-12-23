-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SamasikaBook.SpanProgram
import PanZk.Zkvm.Samasika.KeyBlocks
import PanZk.Zkvm.Samasika.ForwardSecure

/-!
# A span's blocks under a key that forgets

A block of a span shows, of its producer's key: the slot's secret `ρ` and one-time key `w`, the siblings that take the leaf `H ρ w`
to the key's root (`Path`, inside `Draw`), and the values a signature of the block's message shows under `w` (`openWots`, inside
`Signs`). This file reads those as `Samasika.ForwardSecure` does, for a key made by `Samasika.KeySchedule` over the book's hash
(`Keys.keyAlg`), and so says what a block for an erased place takes.

* `climb_of_path`, `openWots_eq`, `endsOf_eq`: the book's opening and signature are the reader's computations of `ForwardSecure`.
* `block_behind_needs_finding`: **a producer whose memory is learned after the slot of place `n - 1` makes no block for a place
  below `n`.** If a run after the memory is learned holds a reader's check of a block's opening and signature for such a place,
  under the key's root, and the block is not the one the producer signed there, then the run holds a `Coincide`, a `Lands` or a
  `Guess`: one of the three findings of `ForwardSecure`, each as unlikely as a collision over a hash drawn at random.

The program of a span needs nothing more for this: what makes a key forget is how its leaves are derived and what its producer
keeps, and neither is read by a lane.
-/

namespace PanZk.Zkvm.Samasika.Book

open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.Samasika.Keys (keyAlg labelBlock Coincide Lands Guess View)

set_option autoImplicit false

variable {H : Comp}

/-! ## The opening -/

/-- A path of the book is a reader's climb, from a place the siblings reach. -/
theorem climb_of_path {Q : Asked} : ∀ {sibs : List Dg} {i : Nat} {v r : Dg}, Path H Q sibs i v r →
    Keys.climb (keyAlg H) sibs i v = r ∧ i < 2 ^ sibs.length
  | [], i, v, r, h => by
    obtain ⟨hi, hv⟩ : i = 0 ∧ v = r := h
    subst hi hv
    exact ⟨rfl, by decide⟩
  | s :: l, i, v, r, h => by
    unfold Path at h
    by_cases c : i % 2 = 1
    · rw [ite_eq_left c] at h
      obtain ⟨e, lt⟩ := climb_of_path h.2
      refine ⟨?_, by rw [List.length_cons, Nat.pow_succ]; omega⟩
      simp only [Keys.climb, ite_eq_left c]
      exact e
    · rw [ite_eq_right c] at h
      obtain ⟨e, lt⟩ := climb_of_path h.2
      refine ⟨?_, by rw [List.length_cons, Nat.pow_succ]; omega⟩
      simp only [Keys.climb, ite_eq_right c]
      exact e

/-! ## The signature -/

/-- A reader's walk from the value shown for a digit is the book's `chainEnd`. -/
theorem chainEnd_eq (N : Nat) (d : Word) (σ : Dg) (hd : d.toNat ≤ 3) :
    chainEnd H (BitVec.ofNat 64 N) d σ = Keys.walk (keyAlg H) N (Keys.top - d.toNat) d.toNat σ := by
  have h : d.toNat = 0 ∨ d.toNat = 1 ∨ d.toNat = 2 ∨ d.toNat = 3 := by omega
  unfold chainEnd stepIf
  rcases h with h | h | h | h <;> rw [h] <;> rfl

theorem ofNat_pred {N : Nat} (h : 1 ≤ N) : BitVec.ofNat 64 N - 1#64 = BitVec.ofNat 64 (N - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The message without its lowest `i` digits. -/
def shifted : Nat → Dg → Dg
  | 0, m => m
  | i + 1, m => shifted i (shr2 m)

theorem shr2_shifted : ∀ (i : Nat) (m : Dg), shr2 (shifted i m) = shifted (i + 1) m
  | 0, _ => rfl
  | i + 1, m => shr2_shifted i (shr2 m)

/-- The ends a reader of `sigs` walks to, the first of them chain `N`'s. -/
def endsOf (H : Comp) : List Dg → Nat → Dg → List Dg
  | [], _, _ => []
  | σ :: l, N, m => Keys.walk (keyAlg H) N (Keys.top - (digit m).toNat) (digit m).toNat σ :: endsOf H l (N - 1) (shr2 m)

/-- The sum of the lowest `k` digits. -/
def sumOf : Nat → Dg → Nat
  | 0, _ => 0
  | k + 1, m => (digit m).toNat + sumOf k (shr2 m)

theorem sumOf_le : ∀ (k : Nat) (m : Dg), sumOf k m ≤ 3 * k
  | 0, _ => Nat.le_refl _
  | k + 1, m => by
    have := sumOf_le k (shr2 m)
    have := digit_le m
    simp only [sumOf]
    omega

/-- **The book's reading of a signature** is the gathering of the ends a reader walks to, and the sum of the digits. -/
theorem openWots_eq : ∀ (sigs : List Dg) (N : Nat) (m acc : Dg) (s : Word), sigs.length ≤ N →
    openWots H sigs (BitVec.ofNat 64 N) m acc s = ((endsOf H sigs N m).foldl H acc, s + BitVec.ofNat 64 (sumOf sigs.length m))
  | [], _, _, _, s, _ => by
    refine Prod.ext rfl ?_
    apply BitVec.eq_of_toNat_eq
    simp only [openWots, List.length_nil, sumOf, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  | σ :: l, N, m, acc, s, h => by
    have hN : 1 ≤ N := by simp only [List.length_cons] at h; omega
    have hl : l.length ≤ N - 1 := by simp only [List.length_cons] at h; omega
    show openWots H l (BitVec.ofNat 64 N - 1#64) (shr2 m) (H acc (chainEnd H (BitVec.ofNat 64 N) (digit m) σ)) (s + digit m) = _
    rw [ofNat_pred hN, openWots_eq l (N - 1) _ _ _ hl, chainEnd_eq N (digit m) σ (digit_le m)]
    refine Prod.ext rfl ?_
    apply BitVec.eq_of_toNat_eq
    simp only [List.length_cons, sumOf, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem endsOf_eq : ∀ (sigs : List Dg) (N : Nat) (m : Dg), endsOf H sigs N m = (List.range sigs.length).map fun i =>
    Keys.walk (keyAlg H) (N - i) (Keys.top - (digit (shifted i m)).toNat) (digit (shifted i m)).toNat (sigs.getD i Dg.zero)
  | [], _, _ => rfl
  | σ :: l, N, m => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    show _ :: endsOf H l (N - 1) (shr2 m) = _
    rw [endsOf_eq l (N - 1) (shr2 m)]
    simp only [shifted, List.getD_cons_zero, Nat.sub_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, List.getD_cons_succ, shifted, show N - 1 - i = N - (i + 1) by omega]

/-- The digit of chain `j` in a signature of `m`: chains are numbered from `wotsChains` down. -/
def digitOf (m : Dg) (j : Nat) : Nat := (digit (shifted (128 - j) m)).toNat

theorem total_sumOf (m : Dg) : ∀ (k a : Nat), a + k = 128 → Keys.total (digitOf m) k = sumOf k (shifted a m)
  | 0, _, _ => rfl
  | k + 1, a, h => by
    have e : 128 - (k + 1) = a := by omega
    simp only [Keys.total, sumOf, shr2_shifted, digitOf, e]
    rw [← total_sumOf m k (a + 1) (by omega)]
    omega

theorem readEnds_eq (sigs : List Dg) (m : Dg) (hs : sigs.length = 128) :
    Keys.readEnds (keyAlg H) (fun j => sigs.getD (128 - j) Dg.zero) (digitOf m) = endsOf H sigs 128 m := by
  rw [endsOf_eq, hs]
  refine List.map_congr_left fun i hi => ?_
  have lt : i < 128 := List.mem_range.mp hi
  have e : 128 - (128 - i) = i := by omega
  simp only [Keys.chains, digitOf, e]

/-! ## A block for an erased place -/

/-- The calls of a reader of a block's opening and signature: the leaf, the climb to the key's root, the walks from the values the
signature shows, and the gathering of their ends. -/
def sealCalls (H : Comp) (sibs : List Dg) (place : Nat) (ρ w : Dg) (sigs : List Dg) (m : Dg) : List (Dg × Dg) :=
  (ρ, w) :: Keys.climbCalls (keyAlg H) sibs place (H ρ w)
    ++ Keys.foldCalls (keyAlg H) Dg.zero (endsOf H sigs 128 m)
    ++ (List.range 128).flatMap fun i =>
      Keys.walkCalls (keyAlg H) (128 - i) (Keys.top - (digit (shifted i m)).toNat) (digit (shifted i m)).toNat (sigs.getD i Dg.zero)

/-- **A producer whose memory is learned later makes no block for an earlier slot.** `k` is the seed of a key whose root is in the
stake table; whoever learns what its producer keeps once the places below `n` are erased holds `View`, where `led p` says the
producer made a block at place `p` and `signed p` is the message it signed there. A run after that (`calls`) that holds a reader's
check of a block at a place below `n` under the key's root, with a signature of a message whose digits are not those of
`signed place`, holds one of the three findings.

`opens` and `signs` are what `Draw` and `Signs` say of a block, with the siblings and the shown values named. -/
theorem block_behind_needs_finding (k : Dg) {Q : Asked} {n : Nat} {led : Nat → Prop} {signed : Nat → Dg} {calls : List (Dg × Dg)}
    {sibs sigs : List Dg} {place : Nat} {ρ w m : Dg}
    (hl : sibs.length = keyDepth) (opens : Path H Q sibs place (H ρ w) (Keys.keyRoot (keyAlg H) keyDepth k))
    (hs : sigs.length = 128) (signs : openWots H sigs wotsChains m Dg.zero 0#64 = (w, wotsTarget))
    (erased : place < n)
    (own : led place → sumOf 128 (signed place) = 192 ∧ ∃ i, i < 128 ∧ digit (shifted i m) ≠ digit (shifted i (signed place)))
    (seen : ∀ c ∈ sealCalls H sibs place ρ w sigs m, c ∈ calls) :
    Coincide (keyAlg H) k keyDepth ∨ Lands (keyAlg H) k keyDepth calls ∨
      Guess (keyAlg H) k keyDepth (View keyDepth n led fun p j => digitOf (signed p) j) calls := by
  obtain ⟨ec, hp⟩ := climb_of_path opens
  rw [hl] at hp
  have leafCall : (ρ, w) ∈ calls := seen _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  have pathCalls : ∀ c ∈ Keys.climbCalls (keyAlg H) sibs place (H ρ w), c ∈ calls := fun c hc =>
    seen c (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hc)))
  by_cases l : led place
  · obtain ⟨sum₀, i, hi, ne⟩ := own l
    have read := openWots_eq (H := H) sigs 128 m Dg.zero 0#64 (Nat.le_of_eq hs)
    rw [show BitVec.ofNat 64 128 = wotsChains from rfl, signs] at read
    have key : (endsOf H sigs 128 m).foldl H Dg.zero = w := (congrArg Prod.fst read).symm
    have sum : sumOf 128 m = 192 := by
      have e := congrArg (fun x => (Prod.snd x).toNat) read
      have b := sumOf_le 128 m
      simp only [hs, wotsTarget, BitVec.toNat_add, BitVec.toNat_ofNat] at e
      omega
    refine Keys.signed_slot_closed (sig := fun j => sigs.getD (128 - j) Dg.zero) (dg := digitOf m) erased hp hl leafCall pathCalls ec
      (fun j => digit_le _) ?_ ?_ ?_ ?_ ?_
    · intro j h₁ h₂ c hc
      have h₂' : j ≤ 128 := h₂
      refine seen c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨128 - j, List.mem_range.mpr (by omega), ?_⟩))
      have e : 128 - (128 - j) = j := by omega
      simp only [e]
      exact hc
    · rw [readEnds_eq sigs m hs]
      exact fun c hc => seen c (List.mem_append_left _ (List.mem_append_right _ hc))
    · rw [readEnds_eq sigs m hs]
      exact key
    · show Keys.total (digitOf m) 128 = Keys.total (digitOf (signed place)) 128
      rw [total_sumOf m 128 0 rfl, total_sumOf (signed place) 128 0 rfl]
      exact sum.trans sum₀.symm
    · refine ⟨128 - i, by omega, Nat.sub_le _ _, fun e => ne (BitVec.eq_of_toNat_eq ?_)⟩
      have e' : 128 - (128 - i) = i := by omega
      simp only [digitOf, e'] at e
      exact e
  · exact Keys.erased_slot_closed erased l hp hl leafCall pathCalls ec

#assert_std_axioms climb_of_path chainEnd_eq openWots_eq endsOf_eq readEnds_eq block_behind_needs_finding

end PanZk.Zkvm.Samasika.Book

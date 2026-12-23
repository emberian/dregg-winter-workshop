-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningTreeWords
import PanZk.Zkvm.TransparentOpeningClimbTrue
import PanZk.Zkvm.TransparentOpeningNative

/-!
# The canopies of a native opening hash to their roots

Of the native wire's trees (`TransparentOpeningNative`), where each canopy block's digest is the hash of its block (`SpongeAt`), what the
steps check of the canopies (`TiesOk` of `ties`, `ConstsOk` of `consts`) makes each canopy, its digests the halves of the blocks of its
first level, hash to the root the transcript absorbed (`canopy_root`): `BinPcsPaths.canopyRoot` at `.turboShake 32`.

`node_hash`, `leaf_hash`: a block of stream 3 whose sponge is `TurboSHAKE256` has as its digest the verifier's `hashNode` / `hashLeaf` of
its halves and address. `tiesOk_iff`, `constsOk_iff`, `picksOk_iff`, `queriesOk_iff`: what the steps check of a list, member by member.
-/

namespace PanZk.Zkvm.TransparentOpeningTreesTrue

open PanZk.Zkvm.TransparentRun
open PanZk.Zkvm.TransparentOpeningFoldSteps (muxVals valsAt)
open PanZk.Zkvm.TransparentOpeningWeight (sumE)
open PanZk.Zkvm.TransparentOpeningQueries (At QueryAt QueryOk QueriesOk)
open PanZk.Zkvm.TransparentOpeningWhole (TiesOk ConstsOk PicksOk)
open PanZk.Zkvm.TransparentOpeningPlan (Shape)
open PanZk.Zkvm.TransparentOpeningNative
open PanZk.Zkvm.TransparentOpeningDigestBytes (digBytes wordsAt SpongeAt sponge_digest wordBytes_le64 wordsAt_add wordsAt_succ
  wordsBytes_append extAt_words192 digBytes_of_vals extAt_val192)
open PanZk.Zkvm.TransparentOpeningClimbTrue (canopy_levels)
open Dsig.BinField Dsig.Piop
open Dsig.Emit.Duplex (wordsBytes wordBytes)
open Dsig.Emit (turboShake256List)
open Dsig.Spine.BinPcsVerify (Bytes hashNode hashLeaf le64 leafAddr)
open Dsig.Spine.BinPcsPaths (canopyRoot)

set_option autoImplicit false

/-! ## What the steps check of a list, member by member -/

theorem tiesOk_iff (S : Streams) : ∀ l : List (At × At), TiesOk (F := bin192) S l ↔
    ∀ t ∈ l, (extAt (F := bin192) S t.1.1 t.1.2) = extAt S t.2.1 t.2.2
  | [] => by simp [TiesOk]
  | t :: l => by simp only [TiesOk, tiesOk_iff S l, List.mem_cons, forall_eq_or_imp]

theorem constsOk_iff (S : Streams) : ∀ l : List (At × bin192.E), ConstsOk S l ↔ ∀ t ∈ l, (extAt (F := bin192) S t.1.1 t.1.2) = t.2
  | [] => by simp [ConstsOk]
  | t :: l => by simp only [ConstsOk, constsOk_iff S l, List.mem_cons, forall_eq_or_imp]

theorem picksOk_iff (S : Streams) : ∀ l : List (List At × List At × At), PicksOk (F := bin192) S l ↔
    ∀ t ∈ l, sumE (muxVals (valsAt bin192 S t.1) (valsAt bin192 S t.2.1)) = (extAt (F := bin192) S t.2.2.1 t.2.2.2)
  | [] => by simp [PicksOk]
  | t :: l => by simp only [PicksOk, picksOk_iff S l, List.mem_cons, forall_eq_or_imp]

theorem queriesOk_iff {F : ChallengeField} (S : Streams) (cv : List F.E) (hv : F.E) : ∀ l : List (QueryAt F), QueriesOk S cv hv l ↔
    ∀ q ∈ l, QueryOk S q cv hv
  | [] => by simp [QueriesOk]
  | q :: l => by simp only [QueriesOk, queriesOk_iff S cv hv l, List.mem_cons, forall_eq_or_imp]

/-! ## A block's digest is the verifier's hash -/

/-- The bytes of three words that are `a`, `b`, `c`. -/
theorem wordsBytes_three (S : Streams) (o a b c : Nat) (ha : (S 3 o).toNat = a) (hb : (S 3 (o + 1)).toNat = b)
    (hc : (S 3 (o + 2)).toNat = c) : wordsBytes (wordsAt S 3 o 3) = le64 a ++ le64 b ++ le64 c := by
  show wordBytes ⟨S 3 (o + 0)⟩ ++ (wordBytes ⟨S 3 (o + 1)⟩ ++ (wordBytes ⟨S 3 (o + 2)⟩ ++ [])) = _
  rw [wordBytes_le64, wordBytes_le64, wordBytes_le64, List.append_nil, ← List.append_assoc]
  show le64 (S 3 (o + 0)).toNat ++ le64 (S 3 (o + 1)).toNat ++ le64 (S 3 (o + 2)).toNat = _
  rw [Nat.add_zero, ha, hb, hc]

/-- **A node's digest is `hashNode` of its halves at its address.** -/
theorem node_hash (S : Streams) (o tree lvl idx : Nat) (hsp : SpongeAt S 11 0x1B o) (h8 : (S 3 (o + 8)).toNat = tree)
    (h9 : (S 3 (o + 9)).toNat = lvl) (h10 : (S 3 (o + 10)).toNat = idx) :
    digBytes S 3 (o + 11) = hashNode (.turboShake 32) tree lvl idx (digBytes S 3 o) (digBytes S 3 (o + 4)) := by
  rw [sponge_digest S 11 0x1B o hsp]
  show _ = turboShake256List (digBytes S 3 o ++ digBytes S 3 (o + 4) ++ le64 tree ++ le64 lvl ++ le64 idx) 0x1B 32
  rw [show (11 : Nat) = 4 + (4 + 3) from rfl, wordsAt_add, wordsAt_add, wordsBytes_append, wordsBytes_append,
    wordsBytes_three S (o + 4 + 4) tree lvl idx (by rw [show o + 4 + 4 = o + 8 by omega]; exact h8)
      (by rw [show o + 4 + 4 + 1 = o + 9 by omega]; exact h9) (by rw [show o + 4 + 4 + 2 = o + 10 by omega]; exact h10)]
  unfold digBytes
  simp only [List.append_assoc]
  rfl

/-- **A leaf's digest is `hashLeaf` of its message's words but the last, at the address the last is.** -/
theorem leaf_hash (S : Streams) (o m tree idx : Nat) (hsp : SpongeAt S (m + 1) 0x1A o)
    (ha : (S 3 (o + m)).toNat = ((tree % 256) <<< 56) ||| idx) :
    digBytes S 3 (o + (m + 1)) = hashLeaf (.turboShake 32) tree idx (wordsBytes (wordsAt S 3 o m)) := by
  rw [sponge_digest S (m + 1) 0x1A o hsp]
  show _ = turboShake256List (wordsBytes (wordsAt S 3 o m) ++ leafAddr tree idx) 0x1A 32
  rw [wordsAt_succ, wordsBytes_append]
  show _ = turboShake256List (wordsBytes (wordsAt S 3 o m) ++ le64 _) _ _
  rw [← ha]
  show turboShake256List (wordsBytes (wordsAt S 3 o m) ++ (wordBytes ⟨S 3 (o + m)⟩ ++ [])) _ _ = _
  rw [List.append_nil, wordBytes_le64]
  rfl

/-! ## The canopies -/

section Canopy

variable (sh : Shape) (P : Places)

/-- The bytes of the root of tree `s` the transcript absorbed. -/
def rootBytes (S : Streams) (s : Nat) : Bytes := digBytes S 0 (P.root s)

/-- Tree `s`'s canopy: its `2^canopy` digests, the halves of the blocks of the canopy's first level. -/
def canopyBytes (S : Streams) (s : Nat) : List Bytes := (List.range (2 ^ sh.canopy)).map fun n => digBytes S 3 (canopyDig bin192 sh s n)

theorem canopyDig_even (s i : Nat) : canopyDig bin192 sh s (2 * i) = canopyOff bin192 sh s 1 i := by
  unfold canopyDig; rw [show 2 * i / 2 = i by omega, show 2 * i % 2 = 0 by omega, Nat.mul_zero, Nat.add_zero]

theorem canopyDig_odd (s i : Nat) : canopyDig bin192 sh s (2 * i + 1) = canopyOff bin192 sh s 1 i + 4 := by
  unfold canopyDig; rw [show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]; rfl

/-- The words of a value that is the constant `ofLimbs [a, b, c]`. -/
theorem words_of_const (S : Streams) (o a b c : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64)
    (h : (extAt (F := bin192) S 3 o) = bin192.ofLimbs [a, b, c]) :
    (S 3 o).toNat = a ∧ (S 3 (o + 1)).toNat = b ∧ (S 3 (o + 2)).toNat = c := by
  have v : ∀ l, l < 3 → (S 3 (o + l)).toNat = ((bin192.ofLimbs [a, b, c]).1.getD l CommRingOps.zero).val := fun l hl => by
    rw [← extAt_val192 S 3 o l hl, h]
  refine ⟨?_, ?_, ?_⟩
  · have := v 0 (by decide); rw [Nat.add_zero] at this; rw [this]; exact Nat.mod_eq_of_lt ha
  · rw [v 1 (by decide)]; exact Nat.mod_eq_of_lt hb
  · rw [v 2 (by decide)]; exact Nat.mod_eq_of_lt hc

/-- **A canopy hashes to the root the transcript absorbed.** Where each canopy block's digest is the hash of its block, and the steps'
`TiesOk` and `ConstsOk` of the canopies hold, tree `s`'s canopy digests hash (`canopyRoot`, `.turboShake 32`) to the root. -/
theorem canopy_root (S : Streams) (s : Nat) (hs : s < sh.folds.length) (hc : 1 ≤ sh.canopy) (hdig : sh.dig = 2)
    (hcs : sh.canopy ≤ sh.height s) (hd0 : sh.d0 < 64) (hlen : sh.folds.length < 2 ^ 64)
    (hties : TiesOk (F := bin192) S (ties (F := bin192) sh P)) (hconsts : ConstsOk S (consts (F := bin192) sh))
    (hsp : ∀ d i, 0 < d → d ≤ sh.canopy → i < 2 ^ (sh.canopy - d) → SpongeAt S 11 0x1B (canopyOff bin192 sh s d i)) :
    canopyRoot (.turboShake 32) s (sh.height s - sh.canopy) sh.canopy (canopyBytes sh S s) = rootBytes P S s := by
  have ht := (tiesOk_iff S _).mp hties
  have hk := (constsOk_iff S _).mp hconsts
  have hhb : sh.height s < 64 := by
    have : sh.height s ≤ sh.placeBits := by unfold Shape.height; omega
    unfold Shape.placeBits at this; omega
  have hc64 : sh.canopy < 64 := by omega
  let G : Nat → Nat → Bytes := fun j i => if j = 0 then digBytes S 3 (canopyDig bin192 sh s i) else digBytes S 3 (canopyOff bin192 sh s j i + 11)
  have hG0 : canopyBytes sh S s = (List.range (2 ^ sh.canopy)).map (G 0) := rfl
  -- the halves of a block of depth `j + 1` are the digests of depth `j`
  have hleft : ∀ j i, j < sh.canopy → i < 2 ^ (sh.canopy - j - 1) → digBytes S 3 (canopyOff bin192 sh s (j + 1) i) = G j (2 * i) := by
    intro j i hj hi
    by_cases hj0 : j = 0
    · subst hj0; show _ = digBytes S 3 (canopyDig bin192 sh s (2 * i)); rw [canopyDig_even]
    · show _ = if j = 0 then _ else digBytes S 3 (canopyOff bin192 sh s j (2 * i) + 11)
      rw [if_neg hj0]
      have mem : ∀ v, v < 2 → ((3, canopyOff bin192 sh s (j + 1) i + v), (3, canopyOff bin192 sh s j (2 * i) + nodeWords bin192 + v)) ∈
          ties (F := bin192) sh P := fun v hv => by
        unfold ties
        refine List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, List.mem_append_left _ (List.mem_flatMap.mpr ⟨j - 1,
          List.mem_range.mpr (by omega), List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by rw [show sh.canopy - (j - 1 + 2) = sh.canopy - j - 1 by omega]; exact hi),
          List.mem_flatMap.mpr ⟨v, List.mem_range.mpr (by rw [hdig]; exact hv), ?_⟩⟩⟩)⟩
        rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega]
        exact List.mem_cons_self
      exact digBytes_of_vals S 3 _ 3 _ (ht _ (mem 0 (by decide))) (ht _ (mem 1 (by decide)))
  have hright : ∀ j i, j < sh.canopy → i < 2 ^ (sh.canopy - j - 1) →
      digBytes S 3 (canopyOff bin192 sh s (j + 1) i + 4) = G j (2 * i + 1) := by
    intro j i hj hi
    by_cases hj0 : j = 0
    · subst hj0; show _ = digBytes S 3 (canopyDig bin192 sh s (2 * i + 1)); rw [canopyDig_odd]
    · show _ = if j = 0 then _ else digBytes S 3 (canopyOff bin192 sh s j (2 * i + 1) + 11)
      rw [if_neg hj0]
      have mem : ∀ v, v < 2 → ((3, canopyOff bin192 sh s (j + 1) i + (bin192.words + 1) + v),
          (3, canopyOff bin192 sh s j (2 * i + 1) + nodeWords bin192 + v)) ∈ ties (F := bin192) sh P := fun v hv => by
        unfold ties
        refine List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, List.mem_append_left _ (List.mem_flatMap.mpr ⟨j - 1,
          List.mem_range.mpr (by omega), List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by rw [show sh.canopy - (j - 1 + 2) = sh.canopy - j - 1 by omega]; exact hi),
          List.mem_flatMap.mpr ⟨v, List.mem_range.mpr (by rw [hdig]; exact hv), ?_⟩⟩⟩)⟩
        rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      have h0 := ht _ (mem 0 (by decide))
      have h1 := ht _ (mem 1 (by decide))
      simp only [show bin192.words + 1 = 4 from rfl, Nat.add_zero] at h0 h1
      exact digBytes_of_vals S 3 _ 3 _ h0 (by rw [Nat.add_assoc] at h1; exact h1)
  -- each block's digest is the hash of its halves
  have hlv : ∀ j i, j < sh.canopy → i < 2 ^ (sh.canopy - j - 1) →
      G (j + 1) i = hashNode (.turboShake 32) s (sh.height s - sh.canopy + j + 1) i (G j (2 * i)) (G j (2 * i + 1)) := by
    intro j i hj hi
    have mem : ((3, canopyOff bin192 sh s (j + 1) i + 2 * (bin192.words + 1)),
        bin192.ofLimbs [s, sh.height s - sh.canopy + j + 1, i]) ∈ consts (F := bin192) sh := by
      unfold consts
      exact List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
        List.mem_map.mpr ⟨i, List.mem_range.mpr (by rw [show sh.canopy - (j + 1) = sh.canopy - j - 1 by omega]; exact hi), rfl⟩⟩⟩
    have hik : i < 2 ^ 64 := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨w8, w9, w10⟩ := words_of_const S _ _ _ _ (by omega) (by omega) hik (hk _ mem)
    have w8' : (S 3 (canopyOff bin192 sh s (j + 1) i + 8)).toNat = s := w8
    have w9' : (S 3 (canopyOff bin192 sh s (j + 1) i + 9)).toNat = sh.height s - sh.canopy + j + 1 := w9
    have w10' : (S 3 (canopyOff bin192 sh s (j + 1) i + 10)).toNat = i := w10
    show digBytes S 3 (canopyOff bin192 sh s (j + 1) i + 11) = _
    rw [node_hash S (canopyOff bin192 sh s (j + 1) i) s (sh.height s - sh.canopy + j + 1) i
      (hsp (j + 1) i (by omega) (by omega) (by rw [show sh.canopy - (j + 1) = sh.canopy - j - 1 by omega]; exact hi)) w8' w9' w10',
      hleft j i hj hi, hright j i hj hi]
  -- the root
  have hroot := canopy_levels (.turboShake 32) s sh.canopy (sh.height s - sh.canopy) G hlv
  unfold canopyRoot
  rw [hG0, hroot]
  show (if sh.canopy = 0 then _ else digBytes S 3 (canopyOff bin192 sh s sh.canopy 0 + 11)) = digBytes S 0 (P.root s)
  rw [if_neg (by omega)]
  have mem : ∀ v, v < 2 → ((3, canopyOff bin192 sh s sh.canopy 0 + nodeWords bin192 + v), (0, P.root s + v)) ∈ ties (F := bin192) sh P :=
    fun v hv => by
      unfold ties
      refine List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, List.mem_append_right _ ?_⟩
      rw [if_neg (by omega)]
      exact List.mem_map.mpr ⟨v, List.mem_range.mpr (by rw [hdig]; exact hv), rfl⟩
  exact digBytes_of_vals S 3 _ 0 _ (ht _ (mem 0 (by decide))) (ht _ (mem 1 (by decide)))

end Canopy

#assert_std_axioms tiesOk_iff constsOk_iff picksOk_iff queriesOk_iff node_hash leaf_hash canopy_root

end PanZk.Zkvm.TransparentOpeningTreesTrue

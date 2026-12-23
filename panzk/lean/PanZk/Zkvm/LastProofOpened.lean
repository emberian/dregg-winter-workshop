-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.LastProofAccepted
import PanZk.Zkvm.TransparentOpeningBitsMeaning

/-!
# An accepted last proof is of a binary proof whose opening its verifier accepts

`PanZk.Zkvm.LastProofAccepted.Whole` says every program of the binary verifier accepts the streams of an accepted table, that stream 1 is what
the word duplex draws, that every sponge of stream 3 is `TurboSHAKE256` of its message, and that streams 4 and 5 hold words of streams 0 and 3.
Here that is said of the opening, whose program `LastProofSteps.opening` the emitter puts among the others (`OpenedWhole`,
`opened_of_whole`):

* `Opened` holds of the streams (`TransparentOpeningWhole.openingWhole_accepts`): the lanes' value at the claim's point is the claim's value;
  the sum-check from the lanes' claim ends in the last polynomial's value times the weight; the drawn words' given bits sum to the drawn
  words, the grinding word's low bits being zero; every query's fibers fold to the last polynomial's value at its place, each fiber's leaf and
  every block on its way up routed by the place's bits to one of the canopy's digests; and the canopies' blocks hold the digests below them,
  their addresses, and at the top the roots the transcript absorbed.
* The claim the sum-check starts from is `ringClaim` of the lanes the transcript absorbed at the coin it drew
  (`TransparentOpeningClaim.start_ringClaim`): the column words of stream 4 are the lanes' bits.
* Every digest those steps read is the hash of the block it is read after: of each canopy node, each leaf and each node of a query's way up,
  the 17 words after its message in stream 3 are `TurboSHAKE256` of the message's bytes under its domain byte (`SpongeIs`), at the places
  `TransparentOpeningNative.layout` reads (`canopyOff`, `leafOff`, `nodeOff`).
* A symbol of a query's first fiber and a leaf's address word, which a step reads alone from stream 5, is the word of the leaf's message in
  stream 3; and the values of stream 5 among which a query's tops are chosen are the fourth words of the canopies' digests and of the
  digests at the tops of its ways up, a word a tree.

* The values the exports stream gives for the positions of the drawn words are those words' bits
  (`TransparentOpeningBitsMeaning.rest_bits`): a query's place is the low bits of the word drawn for it, and the grinding word is zero below
  its bits.

So of the exports stream the opening takes nothing as given but the claim, its point and its value, which the claim batch's program states. `accepted_opened` is `accepted_whole` with this beside its first case.
-/

namespace PanZk.Zkvm.LastProofSteps

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open Dsig.Piop Dsig.BinField Dsig.LastProof Dsig.Emit
open Dsig.Emit.Duplex (wordsBytes)
open PanZk.Zkvm.TransparentOpeningClaim (Transposed Pads ringClaim laneAt start_ringClaim)
open PanZk.Zkvm.TransparentOpeningWhole (Opened startOf openingWhole_accepts)
open PanZk.Zkvm.TransparentOpeningPlan (Shape)
open PanZk.Zkvm.TransparentOpeningBitsMeaning (DrawnBits rest_bits)
open PanZk.Zkvm.TransparentOpeningNative

set_option autoImplicit false

/-! ## Sponges one after another in stream 3 -/

/-- **A sponge of stream 3**: the 17 words after the message of sponge `p`, which starts at word `a`, are the first 136 bytes of
`TurboSHAKE256` of the message's bytes under the sponge's domain byte. The first four are its digest. -/
def SpongeIs (S : Streams) (p : List Nat × Nat) (a : Nat) : Prop :=
  ∀ i, i < 17 → (⟨S 3 (a + p.1.sum + i)⟩ : UInt64) =
    Duplex.wordAt (turboShake256List (wordsBytes (streamList S 3 a p.1.sum)) (UInt8.ofNat p.2) 136) i

/-- The words of stream 3 a sponge has: its message and 17 more. -/
def spongeSize (p : List Nat × Nat) : Nat := p.1.sum + 17

def spongesSize (ps : List (List Nat × Nat)) : Nat := (ps.map spongeSize).sum

/-- The sponges of a list, one after another from word `a`. -/
def SpongesFrom (S : Streams) : List (List Nat × Nat) → Nat → Prop
  | [], _ => True
  | p :: ps, a => SpongeIs S p a ∧ SpongesFrom S ps (a + spongeSize p)

theorem spongesSize_cons (p : List Nat × Nat) (ps : List (List Nat × Nat)) : spongesSize (p :: ps) = spongeSize p + spongesSize ps := by
  simp [spongesSize]

theorem spongesSize_append (l m : List (List Nat × Nat)) : spongesSize (l ++ m) = spongesSize l + spongesSize m := by
  simp [spongesSize]

theorem spongesSize_replicate (x : List Nat × Nat) : ∀ m, spongesSize (List.replicate m x) = m * spongeSize x
  | 0 => by simp [spongesSize]
  | m + 1 => by rw [List.replicate_succ, spongesSize_cons, spongesSize_replicate x m, Nat.succ_mul, Nat.add_comm]

theorem flatMap_range_succ {α : Type} (f : Nat → List α) (n : Nat) :
    (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
  rw [List.range_succ, List.flatMap_append]
  simp

theorem sum_map_range_succ (f : Nat → Nat) (n : Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem sum_map_const (x : Nat) : ∀ n, ((List.range n).map fun _ => x).sum = n * x
  | 0 => by simp
  | n + 1 => by rw [sum_map_range_succ, sum_map_const x n, Nat.succ_mul]

theorem spongesSize_flatMap (f : Nat → List (List Nat × Nat)) :
    ∀ n, spongesSize ((List.range n).flatMap f) = ((List.range n).map fun i => spongesSize (f i)).sum
  | 0 => rfl
  | n + 1 => by rw [flatMap_range_succ, spongesSize_append, spongesSize_flatMap f n, sum_map_range_succ]

theorem spongesFrom_of_index (S : Streams) : ∀ (ps : List (List Nat × Nat)) (a : Nat),
    (∀ t, t < ps.length → SpongeIs S (ps.getD t ([], 0)) (a + spongesSize (ps.take t))) → SpongesFrom S ps a
  | [], _, _ => trivial
  | p :: ps, a, h => by
    refine ⟨?_, spongesFrom_of_index S ps (a + spongeSize p) fun t ht => ?_⟩
    · have h0 := h 0 (Nat.zero_lt_succ _)
      rw [List.take_zero, show spongesSize [] = 0 from rfl, Nat.add_zero] at h0
      exact h0
    · have h1 := h (t + 1) (Nat.succ_lt_succ ht)
      rw [List.take_succ_cons, spongesSize_cons, ← Nat.add_assoc] at h1
      exact h1

/-- The trees' sponges, as `Trees` has them by index, are one after another from word 0. -/
theorem spongesFrom_of_trees {S : Streams} {sps : List (List Nat × Nat)} (h : Trees S sps) : SpongesFrom S sps 0 :=
  spongesFrom_of_index S sps 0 fun t ht i hi => by
    have h1 := h t ht i hi
    rw [Nat.zero_add]
    exact h1

theorem SpongesFrom.append (S : Streams) : ∀ (l m : List (List Nat × Nat)) (a : Nat),
    SpongesFrom S (l ++ m) a → SpongesFrom S l a ∧ SpongesFrom S m (a + spongesSize l)
  | [], _, _, h => ⟨trivial, h⟩
  | p :: l, m, a, h => by
    obtain ⟨h1, h2⟩ := SpongesFrom.append S l m (a + spongeSize p) h.2
    rw [Nat.add_assoc, ← spongesSize_cons] at h2
    exact ⟨⟨h.1, h1⟩, h2⟩

theorem SpongesFrom.replicate (S : Streams) (x : List Nat × Nat) : ∀ (m a : Nat),
    SpongesFrom S (List.replicate m x) a → ∀ t, t < m → SpongeIs S x (a + spongeSize x * t)
  | 0, _, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | m + 1, a, h, t, ht => by
    rw [List.replicate_succ] at h
    cases t with
    | zero => rw [Nat.mul_zero, Nat.add_zero]; exact h.1
    | succ t =>
      have h1 := SpongesFrom.replicate S x m (a + spongeSize x) h.2 t (Nat.lt_of_succ_lt_succ ht)
      rw [Nat.mul_succ, Nat.add_comm (spongeSize x * t), ← Nat.add_assoc]
      exact h1

theorem SpongesFrom.flatMap (S : Streams) (f : Nat → List (List Nat × Nat)) : ∀ (n a : Nat),
    SpongesFrom S ((List.range n).flatMap f) a →
      ∀ j, j < n → SpongesFrom S (f j) (a + ((List.range j).map fun i => spongesSize (f i)).sum)
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, a, h, j, hj => by
    rw [flatMap_range_succ] at h
    obtain ⟨h1, h2⟩ := SpongesFrom.append S _ _ a h
    by_cases hjn : j < n
    · exact SpongesFrom.flatMap S f n a h1 j hjn
    · have e : j = n := by omega
      subst e
      rw [← spongesSize_flatMap]
      exact h2

/-! ## A list by index, of blocks of one length -/

theorem length_flatMap_range {α : Type} (f : Nat → List α) (m : Nat) (hf : ∀ j, (f j).length = m) :
    ∀ n, ((List.range n).flatMap f).length = n * m
  | 0 => by simp
  | n + 1 => by rw [flatMap_range_succ, List.length_append, length_flatMap_range f m hf n, hf, Nat.succ_mul]

theorem getD_flatMap_range {α : Type} (f : Nat → List α) (m : Nat) (hf : ∀ j, (f j).length = m) (d : α) :
    ∀ n q r, q < n → r < m → ((List.range n).flatMap f).getD (q * m + r) d = (f q).getD r d
  | 0, q, _, hq, _ => absurd hq (Nat.not_lt_zero q)
  | n + 1, q, r, hq, hr => by
    have hlen := length_flatMap_range f m hf n
    rw [flatMap_range_succ, List.getD_eq_getElem?_getD]
    by_cases hqn : q < n
    · have h1 : (q + 1) * m ≤ n * m := Nat.mul_le_mul_right m hqn
      rw [Nat.succ_mul] at h1
      rw [List.getElem?_append_left (by rw [hlen]; omega), ← List.getD_eq_getElem?_getD]
      exact getD_flatMap_range f m hf d n q r hqn hr
    · have e : q = n := by omega
      subst e
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

theorem getD_map_range {α : Type} (f : Nat → α) (n u : Nat) (d : α) (h : u < n) : ((List.range n).map f).getD u d = f u := by
  simp [List.getD_eq_getElem?_getD, h]

theorem length_flatten {α : Type} (m : Nat) : ∀ (L : List (List α)), (∀ v, v ∈ L → v.length = m) → L.flatten.length = m * L.length
  | [], _ => rfl
  | v :: L, h => by
    rw [List.flatten_cons, List.length_append, h v List.mem_cons_self, length_flatten m L fun w hw => h w (List.mem_cons_of_mem _ hw),
      List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- Word `e` of value `i` of a list of values of `m` words laid end to end. -/
theorem getD_flatten {α : Type} (m : Nat) (d : α) : ∀ (L : List (List α)), (∀ v, v ∈ L → v.length = m) → ∀ i e, i < L.length → e < m →
    L.flatten.getD (m * i + e) d = (L.getD i []).getD e d
  | [], _, i, _, hi, _ => absurd hi (Nat.not_lt_zero i)
  | v :: L, h, i, e, hi, he => by
    have hv := h v List.mem_cons_self
    rw [List.flatten_cons, List.getD_eq_getElem?_getD]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by rw [hv]; omega), Nat.mul_zero, Nat.zero_add, ← List.getD_eq_getElem?_getD]
      rfl
    | succ i =>
      rw [List.getElem?_append_right (by rw [hv, Nat.mul_succ]; omega), hv, Nat.mul_succ,
        show m * i + m + e - m = m * i + e by omega, ← List.getD_eq_getElem?_getD]
      exact getD_flatten m d L (fun w hw => h w (List.mem_cons_of_mem _ hw)) i e (Nat.lt_of_succ_lt_succ hi) he

/-! ## The places of a native opening's sponges -/

section Places

variable (sh : Shape)

theorem blocksOf_sum (n : Nat) : (blocksOf n).sum = n := by
  have h : ∀ m, (List.replicate m 17).sum = 17 * m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.sum_cons, ih]; omega
  unfold blocksOf
  rw [List.sum_append, h]
  simp only [List.sum_cons, List.sum_nil]
  omega

theorem nodeSponge_size : spongeSize (nodeSponge bin192) = nodeSize bin192 := rfl

theorem leafSponge_size (s : Nat) : spongeSize (leafSponge bin192 sh s) = leafSize bin192 sh s := by
  show (blocksOf (symWords bin192 sh s + 1)).sum + 17 = symWords bin192 sh s + 1 + 17
  rw [blocksOf_sum]

theorem stageSponges_size (s : Nat) : spongesSize (stageSponges bin192 sh s) = stageSize bin192 sh s := by
  unfold stageSponges stageSize
  rw [spongesSize_cons, spongesSize_replicate, leafSponge_size, nodeSponge_size, Nat.mul_comm]

theorem querySponges_size : spongesSize ((List.range sh.folds.length).flatMap (stageSponges bin192 sh)) = querySize bin192 sh := by
  rw [spongesSize_flatMap]
  unfold querySize
  congr 1
  exact List.map_congr_left fun s _ => stageSponges_size sh s

/-- The sponges of query `q` in tree `s` start at the leaf's place. -/
theorem stage_from {S : Streams} (h : SpongesFrom S (sponges bin192 sh) 0) (q s : Nat) (hq : q < sh.queries) (hs : s < sh.folds.length) :
    SpongesFrom S (stageSponges bin192 sh s) (leafOff bin192 sh q s) := by
  obtain ⟨_, h2⟩ := SpongesFrom.append S _ _ 0 h
  have h3 := SpongesFrom.flatMap S _ _ _ (SpongesFrom.flatMap S _ _ _ h2 q hq) s hs
  have e : 0 + spongesSize (List.replicate (sh.folds.length * (2 ^ sh.canopy - 1)) (nodeSponge bin192)) +
      ((List.range q).map fun _ => spongesSize ((List.range sh.folds.length).flatMap (stageSponges bin192 sh))).sum +
      ((List.range s).map fun i => spongesSize (stageSponges bin192 sh i)).sum = leafOff bin192 sh q s := by
    unfold leafOff treesBase
    rw [spongesSize_replicate, nodeSponge_size, sum_map_const, querySponges_size, Nat.zero_add, Nat.mul_comm]
    congr 1
    exact congrArg List.sum (List.map_congr_left fun i _ => stageSponges_size sh i)
  rw [e] at h3
  exact h3

/-- **Every leaf's digest is the hash of its fiber and address.** -/
theorem leaf_sponge {S : Streams} (h : SpongesFrom S (sponges bin192 sh) 0) (q s : Nat) (hq : q < sh.queries) (hs : s < sh.folds.length) :
    SpongeIs S (leafSponge bin192 sh s) (leafOff bin192 sh q s) :=
  (stage_from sh h q s hq hs).1

/-- **Every digest on a query's way up is the hash of its block.** -/
theorem node_sponge {S : Streams} (h : SpongesFrom S (sponges bin192 sh) 0) (q s l : Nat) (hq : q < sh.queries) (hs : s < sh.folds.length)
    (hl : l < pathLen sh s) : SpongeIs S (nodeSponge bin192) (nodeOff bin192 sh q s l) := by
  have h1 := SpongesFrom.replicate S _ _ _ (stage_from sh h q s hq hs).2 l hl
  rw [leafSponge_size, nodeSponge_size] at h1
  exact h1

/-- **Every digest of a canopy's blocks is the hash of its block**: of node `i` of the nodes `d` levels above the canopy's digests in tree
`s`. -/
theorem canopy_sponge {S : Streams} (h : SpongesFrom S (sponges bin192 sh) 0) (s d i : Nat) (hs : s < sh.folds.length) (hd : 0 < d)
    (hdc : d ≤ sh.canopy) (hi : i < 2 ^ (sh.canopy - d)) : SpongeIs S (nodeSponge bin192) (canopyOff bin192 sh s d i) := by
  obtain ⟨h1, _⟩ := SpongesFrom.append S _ _ 0 h
  have hp : 2 ^ (sh.canopy - d + 1) ≤ 2 ^ sh.canopy := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at hp
  have ht : s * (2 ^ sh.canopy - 1) + (2 ^ sh.canopy - 2 ^ (sh.canopy - d + 1) + i) < sh.folds.length * (2 ^ sh.canopy - 1) := by
    have h2 : (s + 1) * (2 ^ sh.canopy - 1) ≤ sh.folds.length * (2 ^ sh.canopy - 1) := Nat.mul_le_mul_right _ hs
    rw [Nat.succ_mul] at h2
    rw [Nat.pow_succ]
    omega
  have h3 := SpongesFrom.replicate S _ _ _ h1 _ ht
  rw [Nat.zero_add, nodeSponge_size, ← Nat.add_assoc] at h3
  exact h3

theorem queryAliases_length (q : Nat) : (queryAliases bin192 sh q).length = aliasCount bin192 sh := by
  simp [queryAliases, aliasCount]
  omega

theorem aliasVals_length : (aliasVals bin192 sh).length = aliasBase bin192 sh + sh.queries * aliasCount bin192 sh := by
  unfold aliasVals aliasBase
  rw [List.length_append, length_flatMap_range _ (2 ^ sh.canopy) (fun j => by simp),
    length_flatMap_range _ _ (queryAliases_length sh)]

/-- Every value of the stream of single words is three words. -/
theorem aliasVals_words (v : List (Option Nat)) (hv : v ∈ aliasVals bin192 sh) : v.length = 3 := by
  simp only [aliasVals, queryAliases, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨j, _, n, _, rfl⟩ | ⟨q, _, (⟨u, _, rfl⟩ | ⟨s, _, rfl⟩) | ⟨j, _, rfl⟩⟩ <;> simp [packWords, alone] <;> rfl

theorem aliases_length : (aliases bin192 sh).length = 3 * (aliasVals bin192 sh).length :=
  length_flatten 3 _ (aliasVals_words sh)

/-- Value `r` of query `q`'s. -/
theorem aliasVals_query (q r : Nat) (hq : q < sh.queries) (hr : r < aliasCount bin192 sh) :
    (aliasVals bin192 sh).getD (aliasBase bin192 sh + q * aliasCount bin192 sh + r) [] = (queryAliases bin192 sh q).getD r [] ∧
      aliasBase bin192 sh + q * aliasCount bin192 sh + r < (aliasVals bin192 sh).length := by
  have hlen : ((List.range (packCount bin192 sh)).flatMap fun j =>
      (List.range (2 ^ sh.canopy)).map fun n => packWords bin192 sh (fun s => canopyDig bin192 sh s n) j).length = aliasBase bin192 sh :=
    length_flatMap_range _ (2 ^ sh.canopy) (fun j => by simp) _
  have h1 : (q + 1) * aliasCount bin192 sh ≤ sh.queries * aliasCount bin192 sh := Nat.mul_le_mul_right _ hq
  rw [Nat.succ_mul] at h1
  refine ⟨?_, by rw [aliasVals_length]; omega⟩
  unfold aliasVals
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_assoc, Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD]
  exact getD_flatMap_range _ _ (queryAliases_length sh) [] _ q r hq hr

/-- The value of the last words of digest `n` of the canopies of trees `3 j` on. -/
theorem aliasVals_canopy (j n : Nat) (hj : j < packCount bin192 sh) (hn : n < 2 ^ sh.canopy) :
    (aliasVals bin192 sh).getD (j * 2 ^ sh.canopy + n) [] = packWords bin192 sh (fun s => canopyDig bin192 sh s n) j ∧
      j * 2 ^ sh.canopy + n < (aliasVals bin192 sh).length := by
  have hlen : ((List.range (packCount bin192 sh)).flatMap fun j =>
      (List.range (2 ^ sh.canopy)).map fun n => packWords bin192 sh (fun s => canopyDig bin192 sh s n) j).length = aliasBase bin192 sh :=
    length_flatMap_range _ (2 ^ sh.canopy) (fun j => by simp) _
  have h1 : (j + 1) * 2 ^ sh.canopy ≤ packCount bin192 sh * 2 ^ sh.canopy := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at h1
  have hb : aliasBase bin192 sh = packCount bin192 sh * 2 ^ sh.canopy := rfl
  refine ⟨?_, by rw [aliasVals_length]; omega⟩
  unfold aliasVals
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; omega), ← List.getD_eq_getElem?_getD,
    getD_flatMap_range _ (2 ^ sh.canopy) (fun j => by simp) [] _ j n hj hn, getD_map_range _ _ _ _ hn]

theorem queryAliases_sym (q u : Nat) (hu : u < 2 ^ sh.folds.getD 0 0) :
    (queryAliases bin192 sh q).getD u [] = alone bin192 (leafOff bin192 sh q 0 + u) := by
  unfold queryAliases
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hu), ← List.getD_eq_getElem?_getD,
    getD_map_range _ _ _ _ hu]

theorem queryAliases_addr (q s : Nat) (hs : s < sh.folds.length) :
    (queryAliases bin192 sh q).getD (2 ^ sh.folds.getD 0 0 + s) [] = alone bin192 (leafOff bin192 sh q s + symWords bin192 sh s) := by
  unfold queryAliases
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_map, List.length_range,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hs), ← List.getD_eq_getElem?_getD, getD_map_range _ _ _ _ hs]

theorem queryAliases_top (q j : Nat) (hj : j < packCount bin192 sh) :
    (queryAliases bin192 sh q).getD (2 ^ sh.folds.getD 0 0 + sh.folds.length + j) [] = packWords bin192 sh (topOff bin192 sh q) j := by
  unfold queryAliases
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_append, List.length_map, List.length_map,
    List.length_range, List.length_range, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, getD_map_range _ _ _ _ hj]

/-- Word `e` of a value of last words is the word after the first value of tree `3 j + e`'s digest. -/
theorem packWords_getD (at_ : Nat → Nat) (j e : Nat) (he : e < 3) (hs : 3 * j + e < sh.folds.length) :
    (packWords bin192 sh at_ j).getD e none = some (at_ (3 * j + e) + 3) := by
  exact Eq.trans (getD_map_range _ 3 e none he) (ite_eq_left hs)

end Places

/-! ## The opening of an accepted proof -/

/-- A word of a stream that is alone in a value: the two after it are zero. -/
theorem pads_of {S : Streams} {st off : Nat} (h1 : S st (off + 1) = 0#64) (h2 : S st (off + 2) = 0#64) : Pads bin192 S st off := by
  intro l hl
  have hl' : l < 2 := hl
  match l, hl' with
  | 0, _ => exact h1
  | 1, _ => exact h2

/-- **What the streams of an accepted last proof say of the binary proof's opening**, of the shape `sh`, from the duplex position `cur`, of
the claim of `n` coordinates at word `claimOff` of the exports stream. -/
structure OpenedWhole (S : Streams) (sh : Shape) (rootPos rootLen g : Nat) (cur : Cursor) (claimOff n : Nat) : Prop where
  /-- What the opening's steps check: the lanes' value, the rounds, the drawn words' bits, the queries, the canopies' blocks. -/
  opened : Opened S ⟨sh.folds, rootLen, sh.final⟩ (openingRest sh rootPos rootLen cur.apos cur.sblocks g) cur.apos cur.sblocks
    ((List.range n).map fun i => extAt S 2 (claimOff + exportWords bin192 * i)) (extAt S 2 (claimOff + exportWords bin192 * n))
  /-- The values given for the drawn words' positions are the drawn words' bits, and the grinding word is zero below its bits. -/
  bits : ∀ j, j < (sh.queries + 3) / 3 →
    DrawnBits S sh (layout sh (openingPlaces sh rootPos rootLen cur.apos cur.sblocks g)) j
  /-- The claim the sum-check starts from is the lanes' claim at the coin drawn after them. -/
  start : startOf S (openingRest sh rootPos rootLen cur.apos cur.sblocks g) cur.sblocks =
    ringClaim (laneAt S cur.apos) (extAt S 1 (17 * cur.sblocks + bin192.words))
  /-- A canopy block's digest is the hash of the block. -/
  canopy : ∀ s d i, s < sh.folds.length → 0 < d → d ≤ sh.canopy → i < 2 ^ (sh.canopy - d) →
    SpongeIs S (nodeSponge bin192) (canopyOff bin192 sh s d i)
  /-- A leaf's digest is the hash of its fiber and address. -/
  leaf : ∀ q s, q < sh.queries → s < sh.folds.length → SpongeIs S (leafSponge bin192 sh s) (leafOff bin192 sh q s)
  /-- The digest of a block on a query's way up is the hash of the block. -/
  node : ∀ q s l, q < sh.queries → s < sh.folds.length → l < pathLen sh s → SpongeIs S (nodeSponge bin192) (nodeOff bin192 sh q s l)
  /-- A symbol of a query's first fiber, read alone, is the word of the leaf's message. -/
  sym : ∀ q u, q < sh.queries → u < 2 ^ sh.folds.getD 0 0 →
    S 5 (3 * (aliasBase bin192 sh + q * aliasCount bin192 sh + u)) = S 3 (leafOff bin192 sh q 0 + u) ∧
      Pads bin192 S 5 (3 * (aliasBase bin192 sh + q * aliasCount bin192 sh + u))
  /-- A leaf's address word, read alone, is the last word of the leaf's message. -/
  addr : ∀ q s, q < sh.queries → s < sh.folds.length →
    S 5 (3 * (aliasBase bin192 sh + q * aliasCount bin192 sh + (2 ^ sh.folds.getD 0 0 + s))) =
        S 3 (leafOff bin192 sh q s + symWords bin192 sh s) ∧
      Pads bin192 S 5 (3 * (aliasBase bin192 sh + q * aliasCount bin192 sh + (2 ^ sh.folds.getD 0 0 + s)))
  /-- Word `e` of the value of last words of the canopies' digests `n` is the fourth word of that digest of tree `3 j + e`. -/
  cand : ∀ j n e, j < packCount bin192 sh → n < 2 ^ sh.canopy → e < 3 → 3 * j + e < sh.folds.length →
    S 5 (3 * (j * 2 ^ sh.canopy + n) + e) = S 3 (canopyDig bin192 sh (3 * j + e) n + 3)
  /-- Word `e` of the value of last words of a query's tops is the fourth word of the digest at the top of its way up tree `3 j + e`. -/
  top : ∀ q j e, q < sh.queries → j < packCount bin192 sh → e < 3 → 3 * j + e < sh.folds.length →
    S 5 (3 * (aliasBase bin192 sh + q * aliasCount bin192 sh + (2 ^ sh.folds.getD 0 0 + sh.folds.length + j)) + e) =
      S 3 (topOff bin192 sh q (3 * j + e) + 3)

/-- **Streams that are a binary proof's whole hold its opening**: where the opening's program is among the programs, the circuit's lanes are
those the opening absorbs first, and the hashing has the opening's sponges and single words. -/
theorem opened_of_whole (progs : List (List (VOp bin192))) (C : Circuit) (H : Hashing) (stmt : List Nat) (S : Streams) (sh : Shape)
    (rootPos rootLen g : Nat) (cur : Cursor) (epos claimOff n R : Nat) (hn : 6 ≤ n) (hB : sh.placeBits < 64)
    (hprog : (opening sh rootPos rootLen g cur epos claimOff n).prog ∈ progs) (hlanes : C.lanes = some (cur.apos, R))
    (hsp : H.sponges = sponges bin192 sh) (hal : H.aliases = aliases bin192 sh) (hw : Whole progs C H stmt S) :
    OpenedWhole S sh rootPos rootLen g cur claimOff n := by
  have hopen := (openingWhole_accepts (F := bin192) ⟨sh.folds, rootLen, sh.final⟩
    (openingRest sh rootPos rootLen cur.apos cur.sblocks g) rfl n claimOff hn cur epos S).mp (hw.accepts _ hprog)
  obtain ⟨htr, hpad⟩ := hw.columns _ _ hlanes
  have hfrom : SpongesFrom S (sponges bin192 sh) 0 := spongesFrom_of_trees (hsp ▸ hw.trees)
  have word : ∀ i e, i < (aliasVals bin192 sh).length → e < 3 →
      S 5 (3 * i + e) = match ((aliasVals bin192 sh).getD i []).getD e none with
        | some a => S 3 a
        | none => 0#64 := fun i e hi he => by
    have h1 := hw.alone (3 * i + e) (by rw [hal, aliases_length]; omega)
    rw [hal, show aliases bin192 sh = (aliasVals bin192 sh).flatten from rfl, getD_flatten 3 none _ (aliasVals_words sh) i e hi he] at h1
    exact h1
  have one : ∀ i w, i < (aliasVals bin192 sh).length → (aliasVals bin192 sh).getD i [] = alone bin192 w →
      S 5 (3 * i) = S 3 w ∧ Pads bin192 S 5 (3 * i) := fun i w hi hv => by
    have h0 := word i 0 hi (by decide)
    have h1 := word i 1 hi (by decide)
    have h2 := word i 2 hi (by decide)
    rw [hv] at h0 h1 h2
    exact ⟨h0, pads_of h1 h2⟩
  refine ⟨hopen, fun j hj => rest_bits S sh _ PanZk.Zkvm.TransparentOpeningWeight.dualZ192 4 0 hB hopen.2.1 j hj, ?_, canopy_sponge sh hfrom, leaf_sponge sh hfrom,
    node_sponge sh hfrom, fun q u hq hu => ?_, fun q s hq hs => ?_, fun j n e hj hn he hs => ?_, fun q j e hq hj he hs => ?_⟩
  · exact start_ringClaim (F := bin192) (S := S) (a := cur.apos) (st := 4) (at_ := 0)
      (fun j hj => by rw [Nat.zero_add]; exact hpad j hj) htr _
  · obtain ⟨h1, h2⟩ := aliasVals_query sh q u hq (by unfold aliasCount; omega)
    exact one _ _ h2 (h1.trans (queryAliases_sym sh q u hu))
  · obtain ⟨h1, h2⟩ := aliasVals_query sh q (2 ^ sh.folds.getD 0 0 + s) hq (by unfold aliasCount; omega)
    exact one _ _ h2 (h1.trans (queryAliases_addr sh q s hs))
  · obtain ⟨h1, h2⟩ := aliasVals_canopy sh j n hj hn
    have h3 := word _ e h2 he
    rw [h1, packWords_getD sh _ j e he hs] at h3
    exact h3
  · obtain ⟨h1, h2⟩ := aliasVals_query sh q (2 ^ sh.folds.getD 0 0 + sh.folds.length + j) hq (by unfold aliasCount; omega)
    have h3 := word _ e h2 he
    rw [h1, queryAliases_top sh q j hj, packWords_getD sh _ j e he hs] at h3
    exact h3

section Accepted

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- **An accepted last proof is of a binary proof that its verifier accepts, the opening with it**, or the coins fell in one of the fifteen
cases `Counted`: `accepted_whole`, with what `Whole` says of the opening's program, lanes, trees and single words beside it. Besides the
checks of `accepted_whole`, the emitter's: the opening's program is among the programs, the lanes are the opening's, the hashing has the
sponges and the single words of the opening's shape, and a place has fewer than 64 bits. -/
theorem accepted_opened (progs : List (List (VOp bin192))) (C : Circuit) (H : Hashing) (hc : C.check progs = true)
    (hok : H.ok C.base C.k = true) (hpl : H.placed C = true) (stmt : List Nat) (T : Nat → E)
    (p : Nat) (hp : 81 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (hfix : Fixed C H T) (c : CoinsH E) (pr : SentH E) (h : AcceptsH C.k C.nch (pubOf stmt) (colsOf C) T c pr)
    (sh : Shape) (rootPos rootLen g : Nat) (cur : Cursor) (epos claimOff n R : Nat) (hn : 6 ≤ n) (hB : sh.placeBits < 64)
    (hprog : (opening sh rootPos rootLen g cur epos claimOff n).prog ∈ progs) (hlanes : C.lanes = some (cur.apos, R))
    (hsp : H.sponges = sponges bin192 sh) (hal : H.aliases = aliases bin192 sh) :
    (Whole progs C H stmt (C.streams (memWord T)) ∧ OpenedWhole (C.streams (memWord T)) sh rootPos rootLen g cur claimOff n) ∨
      Counted C H stmt T c pr :=
  (accepted_whole progs C H hc hok hpl stmt T p hp hinj hfix c pr h).imp_left fun hw =>
    ⟨hw, opened_of_whole progs C H stmt _ sh rootPos rootLen g cur epos claimOff n R hn hB hprog hlanes hsp hal hw⟩

end Accepted

#assert_std_axioms spongesFrom_of_trees leaf_sponge node_sponge canopy_sponge opened_of_whole accepted_opened

end PanZk.Zkvm.LastProofSteps

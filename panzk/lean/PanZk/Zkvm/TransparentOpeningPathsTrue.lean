-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningTreesTrue

/-!
# A query's leaves climb to their canopies

Of a query of a native opening, at stage `s`: where its leaf's and its way's blocks' digests are the hashes of their blocks, the steps'
`StageOk` (each digest the half of the block above that the place's bit names, each block's address the node's) and `PicksOk` (the last
words of the digests at the tops), the leaf's digest climbs through the other halves (`BinPcsPaths.climbPath`, `.turboShake 32`) to the
canopy's digest that the place's top bits name (`stage_climb`), and the leaf's digest is `hashLeaf` of the fiber at the place's address
(`leaf_digest0`, `leaf_digestS`).
-/

namespace PanZk.Zkvm.TransparentOpeningPathsTrue

open PanZk.Zkvm.TransparentRun
open PanZk.Zkvm.TransparentClosingSpec (bitc)
open PanZk.Zkvm.TransparentOpeningFoldSteps (muxVals valsAt RouteOk chainVals)
open PanZk.Zkvm.TransparentOpeningWeight (sumE)
open PanZk.Zkvm.TransparentOpeningMeaning (route_bit RouteIs mux_bits)
open PanZk.Zkvm.TransparentOpeningQueries
open PanZk.Zkvm.TransparentOpeningWhole (TiesOk ConstsOk PicksOk)
open PanZk.Zkvm.TransparentOpeningPlan
open PanZk.Zkvm.TransparentOpeningNative
open PanZk.Zkvm.TransparentOpeningQueryTrue (stA bitsNat_range shift_le sumE_single)
open PanZk.Zkvm.TransparentOpeningDigestBytes (digBytes wordsAt SpongeAt digBytes_of_vals extAt_words192 gfBytes_ofNat wordsAt_add
  wordsBytes_append)
open PanZk.Zkvm.TransparentOpeningTreeWords (idx_at leaf_addr_word node_addr_words)
open PanZk.Zkvm.TransparentOpeningClimbTrue (climb_levels sibOf)
open PanZk.Zkvm.TransparentOpeningTreesTrue (node_hash leaf_hash picksOk_iff canopyBytes)
open Dsig.BinField Dsig.Piop
open Dsig.Crypto.RingSwitchSubfield (ofLimb0)
open Dsig.Spine.BinPcsVerify (Bytes hashNode hashLeaf gfBytes)
open Dsig.Spine.BinPcsQueryGeneric (extBytesG)
open Dsig.Emit.Duplex (wordsBytes wordBytes)
open Dsig.Spine.BinPcsPaths (climbPath)
open Dsig.Spine (bitsNat)

set_option autoImplicit false

local instance : Add bin192.E := ChallengeField.instAddE bin192
local instance : Mul bin192.E := ChallengeField.instMulE bin192
local instance (n : Nat) : OfNat bin192.E n := ChallengeField.instOfNatE bin192 n

/-! ## A way up, level by level -/

section Levels

variable {F : ChallengeField} (S : Streams) (iv : List F.E)

/-- The digest values below level `l` of a way up from the values `cur`. -/
def curAt (cur : List F.E) (f : Nat → NodeAt F) (l : Nat) : List F.E := if l = 0 then cur else valsAt F S (f (l - 1)).dig

theorem pathOk_range : ∀ (n : Nat) (f : Nat → NodeAt F) (cur : List F.E), PathOk S iv cur ((List.range n).map f) →
    ∀ l, l < n → RouteOk (extAt S (f l).bit.1 (f l).bit.2 : F.E)
      ((curAt S cur f l).zip ((valsAt F S (f l).left).zip (valsAt F S (f l).right))) ∧ AddrOk S iv (f l).addr
  | 0, _, _, _, l, hl => absurd hl (Nat.not_lt_zero l)
  | n + 1, f, cur, h, l, hl => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases l with
    | zero => exact ⟨h1, h2⟩
    | succ l =>
      have := pathOk_range n (f ∘ Nat.succ) (valsAt F S (f 0).dig) h3 l (by omega)
      refine ⟨?_, this.2⟩
      have e : curAt S (valsAt F S (f 0).dig) (f ∘ Nat.succ) l = curAt S cur f (l + 1) := by
        unfold curAt
        by_cases hl0 : l = 0
        · subst hl0; rfl
        · simp only [hl0, ite_false, show l + 1 ≠ 0 by omega, Function.comp]
          congr 3; omega
      rw [← e]
      exact this.1

theorem pathTop_range : ∀ (n : Nat) (f : Nat → NodeAt F) (cur : List F.E), pathTop S cur ((List.range n).map f) = curAt S cur f n
  | 0, _, _ => rfl
  | n + 1, f, cur => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, pathTop, pathTop_range n (f ∘ Nat.succ)]
    unfold curAt
    by_cases hn : n = 0
    · subst hn; rfl
    · simp only [hn, ite_false, show n + 1 ≠ 0 by omega, Function.comp]
      congr 3; omega

end Levels

/-! ## A native stage -/

section Stage

variable (sh : Shape) (P : Places)

/-- The native layout over `GF(2^192)`. -/
abbrev L192 : Layout bin192 := layout sh P

/-- The word of stream 3 the digest below level `l` of query `q`'s way up tree `s` begins at: the leaf's, then each block's. -/
def curOff (q s l : Nat) : Nat := if l = 0 then leafOff bin192 sh q s + symWords bin192 sh s + 1 else nodeOff bin192 sh q s (l - 1) + 11

theorem digBytes_of_words (S : Streams) (st o st' o' : Nat) (h : ∀ j, j < 4 → S st (o + j) = S st' (o' + j)) :
    digBytes S st o = digBytes S st' o' := by
  unfold digBytes wordsAt
  congr 1
  exact List.map_congr_left fun j hj => by rw [h j (by rw [List.mem_range] at hj; exact hj)]

theorem testBit_div (W a l : Nat) : W.testBit (a + l) = decide ((W / 2 ^ a / 2 ^ l) % 2 = 1) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.testBit_eq_decide_div_mod_eq]

/-- **The way up a tree**: where the steps' `PathOk` holds of the way up from the leaf, the place's given bits are those of `W`, and
each block's digest is the hash of its block, the leaf's digest climbs through the other halves to the digest at the top. -/
theorem stage_climb (S : Streams) (q s W : Nat) (hs : s < sh.folds.length) (hdig : sh.dig = 2) (hd0 : sh.d0 < 64)
    (hW : W < 2 ^ sh.placeBits) (hlen : sh.folds.length < 2 ^ 64)
    (hbits : ∀ i, i < sh.placeBits → (extAt (F := bin192) S ((L192 sh P).bit (q + 1) i).1 ((L192 sh P).bit (q + 1) i).2) = bitc (W.testBit i))
    (hiv : ∀ m, m ≤ sh.placeBits → (queryIdx S (queryAt sh (L192 sh P) (constsOf sh (L192 sh P)) q)).getD m 0 =
      (ofLimb0 (GF2_64.ofNat (W / 2 ^ m)) : bin192.E))
    (hpath : PathOk S (queryIdx S (queryAt sh (L192 sh P) (constsOf sh (L192 sh P)) q))
      (valsAt bin192 S (stA sh (L192 sh P) q s).leaf) (stA sh (L192 sh P) q s).path)
    (hnode : ∀ l, l < pathLen sh s → SpongeAt S 11 0x1B (nodeOff bin192 sh q s l)) :
    climbPath (.turboShake 32) s 0 (W / 2 ^ sh.shift s) (digBytes S 3 (curOff sh q s 0))
        ((List.range (pathLen sh s)).map fun j => sibOf (W / 2 ^ sh.shift s) (fun l => digBytes S 3 (nodeOff bin192 sh q s l))
          (fun l => digBytes S 3 (nodeOff bin192 sh q s l + 4)) (0 + j)) =
      digBytes S 3 (curOff sh q s (pathLen sh s)) := by
  let L := L192 sh P
  let f : Nat → NodeAt bin192 := fun l =>
    { bit := L.bit (q + 1) (sh.shift s + l)
      left := (List.range sh.dig).map (L.left q s l)
      right := (List.range sh.dig).map (L.right q s l)
      dig := (List.range sh.dig).map (L.dig q s l)
      addr := (L.nodeAddr q s l).map (addrOf (sh.shift s + l + 1)) }
  have hpe : (stA sh L q s).path = (List.range (pathLen sh s)).map f := rfl
  have hle : (stA sh L q s).leaf = (List.range sh.dig).map (L.leaf q s) := rfl
  rw [hpe] at hpath
  have hlv := pathOk_range S _ (pathLen sh s) f _ hpath
  have hsh := shift_le sh s
  have hpl : sh.shift s + pathLen sh s ≤ sh.placeBits := by unfold pathLen Shape.height; omega
  have hpb : sh.placeBits < 64 := by unfold Shape.placeBits; omega
  have h64 : (64 : Nat) < 2 ^ 64 := by decide
  -- the digest below each level is the half its bit names
  have hD : ∀ l, 0 ≤ l → l < 0 + pathLen sh s → digBytes S 3 (curOff sh q s l) =
      if (W / 2 ^ sh.shift s / 2 ^ l) % 2 = 1 then digBytes S 3 (nodeOff bin192 sh q s l + 4) else digBytes S 3 (nodeOff bin192 sh q s l) := by
    intro l _ hl
    obtain ⟨hr, -⟩ := hlv l (by omega)
    have hb : (extAt (F := bin192) S (f l).bit.1 (f l).bit.2) = bitc (W.testBit (sh.shift s + l)) := hbits _ (by omega)
    rw [hb, route_bit] at hr
    have hcur : curAt S (valsAt bin192 S (stA sh (L192 sh P) q s).leaf) f l =
        [extAt S 3 (curOff sh q s l), extAt S 3 (curOff sh q s l + 1)] := by
      unfold curAt curOff
      by_cases hl0 : l = 0
      · simp only [hl0, ite_true]
        show valsAt bin192 S ((List.range sh.dig).map (L.leaf q s)) = _
        rw [hdig]; rfl
      · simp only [hl0, ite_false]
        show valsAt bin192 S ((List.range sh.dig).map (L.dig q s (l - 1))) = _
        rw [hdig]; rfl
    have hlf : valsAt bin192 S (f l).left = [extAt S 3 (nodeOff bin192 sh q s l), extAt S 3 (nodeOff bin192 sh q s l + 1)] := by
      show valsAt bin192 S ((List.range sh.dig).map (L.left q s l)) = _
      rw [hdig]; rfl
    have hrt : valsAt bin192 S (f l).right =
        [extAt S 3 (nodeOff bin192 sh q s l + 4), extAt S 3 (nodeOff bin192 sh q s l + 4 + 1)] := by
      show valsAt bin192 S ((List.range sh.dig).map (L.right q s l)) = _
      rw [hdig]; rfl
    rw [hcur, hlf, hrt] at hr
    obtain ⟨r0, r1, -⟩ := hr
    by_cases hbit : W / 2 ^ sh.shift s / 2 ^ l % 2 = 1
    · have ht : W.testBit (sh.shift s + l) = true := by rw [testBit_div]; simp [hbit]
      simp only [ht, ite_true] at r0 r1
      rw [if_pos hbit]
      exact digBytes_of_vals S 3 _ 3 _ r0 (by rw [Nat.add_assoc] at r1; exact r1)
    · have ht : W.testBit (sh.shift s + l) = false := by rw [testBit_div]; simp [hbit]
      simp only [ht, Bool.false_eq_true, ite_false] at r0 r1
      rw [if_neg hbit]
      exact digBytes_of_vals S 3 _ 3 _ r0 r1
  -- the digest above each level is the hash of the block
  have hN : ∀ l, 0 ≤ l → l < 0 + pathLen sh s → digBytes S 3 (curOff sh q s (l + 1)) =
      hashNode (.turboShake 32) s (l + 1) (W / 2 ^ sh.shift s / 2 ^ (l + 1)) (digBytes S 3 (nodeOff bin192 sh q s l))
        (digBytes S 3 (nodeOff bin192 sh q s l + 4)) := by
    intro l _ hl
    obtain ⟨-, ha⟩ := hlv l (by omega)
    obtain ⟨ha, -⟩ := ha
    have ha' : (extAt (F := bin192) S 3 (nodeOff bin192 sh q s l + 8)) = bin192.ofLimbs [s, l + 1, 0] +
        bin192.limb 2 1 * (queryIdx S (queryAt sh (L192 sh P) (constsOf sh (L192 sh P)) q)).getD (sh.shift s + l + 1) 0 := ha
    rw [hiv (sh.shift s + l + 1) (by omega)] at ha'
    have hlt : W / 2 ^ (sh.shift s + l + 1) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_lt_of_le hW (Nat.pow_le_pow_right (by decide) (by omega)))
    obtain ⟨w8, w9, w10⟩ := node_addr_words S 3 (nodeOff bin192 sh q s l + 8) s (l + 1) _ (by omega) (by omega) hlt ha'
    rw [show W / 2 ^ sh.shift s / 2 ^ (l + 1) = W / 2 ^ (sh.shift s + l + 1) by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_assoc]]
    show digBytes S 3 (nodeOff bin192 sh q s (l + 1 - 1) + 11) = _
    rw [Nat.add_sub_cancel]
    exact node_hash S _ s (l + 1) _ (hnode l (by omega)) w8 w9 w10
  have hc := climb_levels (.turboShake 32) s (fun l => digBytes S 3 (curOff sh q s l)) (fun l => digBytes S 3 (nodeOff bin192 sh q s l))
    (fun l => digBytes S 3 (nodeOff bin192 sh q s l + 4)) (W / 2 ^ sh.shift s) (pathLen sh s) 0 hD hN
  simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add] at hc ⊢
  exact hc

/-- **The top of a way up is the canopy's digest the place's top bits name**: of its first value by the steps' `CanopyOk`, of its last
word by `PicksOk` and the words of the stream of single words. -/
theorem top_canopy (S : Streams) (q s W : Nat) (hq : q < sh.queries) (hs : s < sh.folds.length) (hc : 1 ≤ sh.canopy)
    (hdig : sh.dig = 2) (hcs : sh.canopy ≤ sh.height s) (hW : W < 2 ^ sh.placeBits) (hd0 : sh.d0 < 64)
    (hbits : ∀ i, i < sh.placeBits → (extAt (F := bin192) S ((L192 sh P).bit (q + 1) i).1 ((L192 sh P).bit (q + 1) i).2) = bitc (W.testBit i))
    (hcan : CanopyOk S (valsAt bin192 S (stA sh (L192 sh P) q s).canopyBits)
      (pathTop S (valsAt bin192 S (stA sh (L192 sh P) q s).leaf) (stA sh (L192 sh P) q s).path) (stA sh (L192 sh P) q s).canopy)
    (hpicks : PicksOk (F := bin192) S (picks (F := bin192) sh P))
    (hcand : ∀ j n e, j < packCount bin192 sh → n < 2 ^ sh.canopy → e < 3 → 3 * j + e < sh.folds.length →
      S P.alias (3 * (j * 2 ^ sh.canopy + n) + e) = S 3 (canopyDig bin192 sh (3 * j + e) n + 3))
    (htop : ∀ j e, j < packCount bin192 sh → e < 3 → 3 * j + e < sh.folds.length →
      S P.alias (3 * (aliasBase bin192 sh + q * aliasCount bin192 sh + (2 ^ sh.folds.getD 0 0 + sh.folds.length + j)) + e) =
        S 3 (topOff bin192 sh q (3 * j + e) + 3)) :
    digBytes S 3 (curOff sh q s (pathLen sh s)) = digBytes S 3 (canopyDig bin192 sh s (W / 2 ^ (sh.placeBits - sh.canopy))) := by
  let L := L192 sh P
  have hpb : sh.placeBits < 64 := by unfold Shape.placeBits; omega
  have hsh := shift_le sh s
  have hhs : sh.shift s + sh.height s = sh.placeBits := by unfold Shape.height; omega
  have hn : W / 2 ^ (sh.placeBits - sh.canopy) < 2 ^ sh.canopy := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show sh.canopy + (sh.placeBits - sh.canopy) = sh.placeBits by omega]
    exact hW
  generalize hN : W / 2 ^ (sh.placeBits - sh.canopy) = n at hn
  -- the top bits
  let tb := (List.range sh.canopy).map fun i => W.testBit (sh.placeBits - sh.canopy + i)
  have htb : bitsNat tb = n := by
    rw [bitsNat_range, Nat.mod_eq_of_lt (by rw [hN]; exact hn), hN]
  have htbl : tb.length = sh.canopy := by simp [tb]
  -- the top digest's first value
  have hcb : valsAt bin192 S (stA sh L q s).canopyBits = tb.map bitc := by
    show valsAt bin192 S ((List.range sh.canopy).map fun i => L.bit (q + 1) (sh.shift s + sh.height s - sh.canopy + i)) =
      ((List.range sh.canopy).map fun i => W.testBit (sh.placeBits - sh.canopy + i)).map bitc
    unfold valsAt
    simp only [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    show _ = bitc (W.testBit (sh.placeBits - sh.canopy + i))
    rw [← hhs]
    exact hbits _ (by omega)
  have htopv : pathTop S (valsAt bin192 S (stA sh L q s).leaf) (stA sh L q s).path =
      [extAt S 3 (curOff sh q s (pathLen sh s)), extAt S 3 (curOff sh q s (pathLen sh s) + 1)] := by
    let f : Nat → NodeAt bin192 := fun l =>
      { bit := L.bit (q + 1) (sh.shift s + l)
        left := (List.range sh.dig).map (L.left q s l)
        right := (List.range sh.dig).map (L.right q s l)
        dig := (List.range sh.dig).map (L.dig q s l)
        addr := (L.nodeAddr q s l).map (addrOf (sh.shift s + l + 1)) }
    show pathTop S _ ((List.range (pathLen sh s)).map f) = _
    rw [pathTop_range]
    unfold curAt curOff
    by_cases hl0 : pathLen sh s = 0
    · simp only [hl0, ite_true]
      show valsAt bin192 S ((List.range sh.dig).map (L.leaf q s)) = _
      rw [hdig]; rfl
    · simp only [hl0, ite_false]
      show valsAt bin192 S ((List.range sh.dig).map (L.dig q s (pathLen sh s - 1))) = _
      rw [hdig]; rfl
  have hcl : (stA sh L q s).canopy = [(List.range (2 ^ sh.canopy)).map fun m => (3, canopyDig bin192 sh s m + 0)] := by
    show (List.range (if sh.canopy = 0 then sh.dig else 1)).map (fun v => (List.range (2 ^ sh.canopy)).map fun m =>
      if sh.canopy = 0 then (0, P.root s + v) else (3, canopyDig bin192 sh s m + v)) = _
    rw [if_neg (by omega)]
    simp only [List.range_one, List.map_cons, List.map_nil, if_neg (show ¬ sh.canopy = 0 by omega)]
  rw [hcb, htopv, hcl] at hcan
  obtain ⟨h0, -⟩ := hcan
  have hcv : valsAt bin192 S ((List.range (2 ^ sh.canopy)).map fun m => (3, canopyDig bin192 sh s m + 0)) =
      (List.range (2 ^ sh.canopy)).map fun m => extAt S 3 (canopyDig bin192 sh s m) := by
    unfold valsAt; simp only [List.map_map, Nat.add_zero]; rfl
  rw [hcv, mux_bits tb _ (by rw [List.length_map, List.length_range, htbl]), sumE_single, htb, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hn, Option.map_some, Option.getD_some] at h0
  -- the last word
  have hj : s / 3 < packCount bin192 sh := by
    unfold packCount; rw [if_neg (by omega)]; show s / 3 < (sh.folds.length + 3 - 1) / 3; omega
  have hmem : ((List.range sh.canopy).map fun i => (2, P.given (bitAt sh (q + 1) (sh.placeBits - sh.canopy + i))),
      (List.range (2 ^ sh.canopy)).map fun m => (P.alias, bin192.words * (s / 3 * 2 ^ sh.canopy + m)),
      (P.alias, bin192.words * (aliasBase bin192 sh + q * aliasCount bin192 sh + (2 ^ sh.folds.getD 0 0 + sh.folds.length + s / 3))))
      ∈ picks (F := bin192) sh P :=
    List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq, List.mem_map.mpr ⟨s / 3, List.mem_range.mpr hj, rfl⟩⟩
  have hp := (picksOk_iff S _).mp hpicks _ hmem
  have hpb2 : valsAt bin192 S ((List.range sh.canopy).map fun i => (2, P.given (bitAt sh (q + 1) (sh.placeBits - sh.canopy + i)))) =
      tb.map bitc := by
    show _ = ((List.range sh.canopy).map fun i => W.testBit (sh.placeBits - sh.canopy + i)).map bitc
    unfold valsAt
    simp only [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    exact hbits _ (by omega)
  have hpv : valsAt bin192 S ((List.range (2 ^ sh.canopy)).map fun m => (P.alias, bin192.words * (s / 3 * 2 ^ sh.canopy + m))) =
      (List.range (2 ^ sh.canopy)).map fun m => extAt S P.alias (3 * (s / 3 * 2 ^ sh.canopy + m)) := by
    unfold valsAt; simp only [List.map_map]; rfl
  simp only at hp
  rw [hpb2, hpv, mux_bits tb _ (by rw [List.length_map, List.length_range, htbl]), sumE_single, htb, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hn, Option.map_some, Option.getD_some] at hp
  have w3 := extAt_words192 S P.alias _ P.alias _ hp (s % 3) (Nat.mod_lt _ (by decide))
  simp only [show bin192.words = 3 from rfl] at w3
  rw [hcand (s / 3) n (s % 3) hj hn (Nat.mod_lt _ (by decide)) (by omega),
    htop (s / 3) (s % 3) hj (Nat.mod_lt _ (by decide)) (by omega), show 3 * (s / 3) + s % 3 = s by omega] at w3
  have htopOff : topOff bin192 sh q s = curOff sh q s (pathLen sh s) := by
    unfold topOff curOff; by_cases hl0 : pathLen sh s = 0 <;> simp [hl0] <;> rfl
  rw [htopOff] at w3
  refine digBytes_of_words S 3 _ 3 _ fun j hj4 => ?_
  match j, hj4 with
  | 0, _ => exact (extAt_words192 S 3 _ 3 _ h0 0 (by decide)).symm
  | 1, _ => exact (extAt_words192 S 3 _ 3 _ h0 1 (by decide)).symm
  | 2, _ => exact (extAt_words192 S 3 _ 3 _ h0 2 (by decide)).symm
  | 3, _ => exact w3.symm

/-- **A leaf's digest is `hashLeaf` of its fiber at the place's address**: the steps' `AddrOk` of the leaf's address word, read alone
from the stream of single words, and the leaf's sponge. -/
theorem leaf_digest (S : Streams) (q s W : Nat) (hs : s < sh.folds.length) (hpb : sh.placeBits ≤ 56) (hl256 : sh.folds.length < 256)
    (hW : W < 2 ^ sh.placeBits)
    (hiv : ∀ m, m ≤ sh.placeBits → (queryIdx S (queryAt sh (L192 sh P) (constsOf sh (L192 sh P)) q)).getD m 0 =
      (ofLimb0 (GF2_64.ofNat (W / 2 ^ m)) : bin192.E))
    (hA : AddrOk S (queryIdx S (queryAt sh (L192 sh P) (constsOf sh (L192 sh P)) q)) (stA sh (L192 sh P) q s).leafAddr)
    (hsp : SpongeAt S (symWords bin192 sh s + 1) 0x1A (leafOff bin192 sh q s))
    (hal : S P.alias (3 * (aliasBase bin192 sh + q * aliasCount bin192 sh + (2 ^ sh.folds.getD 0 0 + s))) =
      S 3 (leafOff bin192 sh q s + symWords bin192 sh s)) :
    digBytes S 3 (curOff sh q s 0) =
      hashLeaf (.turboShake 32) s (W / 2 ^ sh.shift s) (wordsBytes (wordsAt S 3 (leafOff bin192 sh q s) (symWords bin192 sh s))) := by
  have hsh := shift_le sh s
  obtain ⟨ha, -⟩ := hA
  have ha' : (extAt (F := bin192) S P.alias (3 * (aliasBase bin192 sh + q * aliasCount bin192 sh + (2 ^ sh.folds.getD 0 0 + s)))) =
      bin192.base (s * 2 ^ 56) + bin192.base 1 *
        (queryIdx S (queryAt sh (L192 sh P) (constsOf sh (L192 sh P)) q)).getD (sh.shift s) 0 := ha
  rw [hiv (sh.shift s) hsh] at ha'
  have hlt : W / 2 ^ sh.shift s < 2 ^ 56 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_of_lt_of_le hW (Nat.pow_le_pow_right (by decide) hpb))
  have hw := leaf_addr_word S P.alias _ s _ (by omega) hlt ha'
  rw [hal] at hw
  unfold curOff
  rw [if_pos rfl, Nat.add_assoc]
  exact leaf_hash S _ _ s _ hsp hw

theorem wordsBytes_flatMap : ∀ ws : List UInt64, wordsBytes ws = ws.flatMap wordBytes
  | [] => rfl
  | w :: ws => by
    show wordBytes w ++ wordsBytes ws = _
    rw [wordsBytes_flatMap ws, List.flatMap_cons]

theorem gfBytes_bv (b : BitVec 64) : gfBytes (GF2_64.ofNat b.toNat) = wordBytes ⟨b⟩ := gfBytes_ofNat ⟨b⟩

/-- The first tree's symbols, words of stream 3 as elements of `GF(2^64)`, are the bytes of the words. -/
theorem base_bytes (S : Streams) (o m : Nat) :
    ((List.range m).map fun u => GF2_64.ofNat (S 3 (o + u)).toNat).flatMap gfBytes = wordsBytes (wordsAt S 3 o m) := by
  rw [wordsBytes_flatMap, List.flatMap_map]
  unfold wordsAt
  rw [List.flatMap_map]
  simp only [gfBytes_bv]

theorem extBytes_extAt (S : Streams) (o : Nat) : extBytesG (extAt (F := bin192) S 3 o) = wordsBytes (wordsAt S 3 o 3) := by
  unfold extBytesG
  show [GF2_64.ofNat (S 3 (o + 0)).toNat, GF2_64.ofNat (S 3 (o + 1)).toNat, GF2_64.ofNat (S 3 (o + 2)).toNat].flatMap gfBytes =
    wordBytes ⟨S 3 (o + 0)⟩ ++ (wordBytes ⟨S 3 (o + 1)⟩ ++ (wordBytes ⟨S 3 (o + 2)⟩ ++ []))
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, gfBytes_bv, gfBytes_bv, gfBytes_bv]

/-- A later tree's symbols, values of three words of stream 3, are the bytes of the words. -/
theorem fiber_bytes (S : Streams) (o : Nat) : ∀ m,
    ((List.range m).map fun u => extAt (F := bin192) S 3 (o + 3 * u)).flatMap extBytesG = wordsBytes (wordsAt S 3 o (3 * m))
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.flatMap_append, fiber_bytes S o m, show 3 * (m + 1) = 3 * m + 3 by omega, wordsAt_add,
      wordsBytes_append]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [extBytes_extAt]

end Stage

#assert_std_axioms pathOk_range pathTop_range stage_climb top_canopy leaf_digest base_bytes fiber_bytes

end PanZk.Zkvm.TransparentOpeningPathsTrue

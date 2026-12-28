-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountPadding
import PanZk.Zkvm.SolanaSquaredKvLegBwp

/-! The two data columns read the same cells. Changes are counted before the
mint or token amount is removed from the digest. The old column is checked
even in the part that exists only in the new column. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

def cellDiff (mem : Heap) (c : Word) (q : Nat) : Bool :=
  let pair := mem (c + w64 q)
  decide (pair.2 ≠ pair.1)

def inColumn (left : Word) (q : Nat) : Bool := decide ((w64 (8*q+9)).toNat ≤ left.toNat)

def changedIn (mem : Heap) (c left : Word) (qs : List Nat) : Nat :=
  (qs.filter fun q => cellDiff mem c q && inColumn left q).length

def columnWord (mem : Heap) (after : Bool) (c left one pad : Word)
    (fix : Nat → Word → Word) (q : Nat) : Word :=
  let pair := mem (c + w64 q)
  paddedSpec 8 left one pad (fix q (if after then pair.2 else pair.1)) q

def columnSafe (mem : Heap) (after : Bool) (c left old one : Word) (q : Nat) : Prop :=
  let b := (mem (c + w64 q)).1
  (inColumn left q = true → inColumn old q = false → after = true → b = 0#64) ∧
  (inColumn left q = true → left.toNat < (w64 (8*q+16)).toNat → after = false →
    b &&& ~~~(one - 1#64) = 0#64)

theorem countBit (x : Word) (b : Bool) : x - maskOf b = x + w64 b.toNat := by
  cases b
  · simp [maskOf, w64]
  · change x - 0xffffffffffffffff#64 = x + 1#64
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_add]
    omega

theorem belowJoin {xs ys : Words} (a : Below xs n) (b : Below ys n) :
    Below (xs ++ ys) n := by
  intro x h
  exact (List.mem_append.1 h).elim (a x) (b x)

theorem bwp_column (size : Nat) {after : W .mask} {c left old one pad cnt : Wire}
    (ha : after.id < n) (hc : c.id < n) (hl : left.id < n) (ho : old.id < n)
    (hu : one.id < n) (hp : pad.id < n) (ht : cnt.id < n)
    {fix : Nat → Wire → SemM Wire} (f : Nat → Word → Word)
    (hf : ∀ q (w : Wire) {m : Nat} {s : ESt}, n ≤ m → w.id < m →
      SemBWP mem sponge CallOk V g true m s (fix q w)
        (fun r m' _ => m ≤ m' ∧ r.id < m' ∧ V r.id = f q (V w.id))) :
    SemBWP mem sponge CallOk V g true n es (column size after c left old one pad cnt fix)
      (fun r n' _ => n ≤ n' ∧ Below r.1 n' ∧ r.2.id < n' ∧
        vs V r.1 = (List.range size).map (columnWord mem ((V after.id).getLsbD 0)
          (V c.id) (V left.id) (V one.id) (V pad.id) f) ∧
        V r.2.id = V cnt.id + w64 (changedIn mem (V c.id) (V left.id) (List.range size)) ∧
        ∀ q ∈ List.range size, columnSafe mem ((V after.id).getLsbD 0)
          (V c.id) (V left.id) (V old.id) (V one.id) q) := by
  let I := fun (qs : List Nat) (r : Words × Wire) (m : Nat) =>
    n ≤ m ∧ Below r.1 m ∧ r.2.id < m ∧
    vs V r.1 = qs.map (columnWord mem ((V after.id).getLsbD 0)
      (V c.id) (V left.id) (V one.id) (V pad.id) f) ∧
    V r.2.id = V cnt.id + w64 (changedIn mem (V c.id) (V left.id) qs) ∧
    ∀ q ∈ qs, columnSafe mem ((V after.id).getLsbD 0) (V c.id) (V left.id) (V old.id) (V one.id) q
  unfold column k atCell
  bstep u eu
  bstep m em
  bstep past ep
  refine (KvLeg.bwp_forIn_list (List.range size) _
    (fun qs r m => past.id < m ∧ I qs r m) [] ([],cnt)
    ⟨by omega, by omega, .nil, by dsimp only; omega, rfl, by simp [changedIn, w64], by simp⟩ ?_).step ?_
  · intro pre q post acc j s _ ⟨bPast,hI⟩
    obtain ⟨hle, bout, bcnt, vout, vcnt, safe⟩ := hI
    bstep p eP
    refine (bwp_consReadW (by wlt)).step ?_
    intro ⟨b,a⟩ _ _ _ ⟨_, bb, ba, pair, _⟩
    obtain ⟨vb,va⟩ := pair rfl
    dsimp only [W.toConsPtr] at bb ba vb va ⊢
    rw [eP] at vb va
    bstep ai eai
    bone (wp_leW (by wlt) (by wlt)) with any eany
    bstep oi eoi
    bone (wp_leW (by wlt) (by wlt)) with had ehad
    bstep fi efi
    bone (wp_leW (by wlt) (by wlt)) with whole ewhole
    bone (wp_xorW (by wlt) (by wlt)) with x ex
    bstep ne ene
    bstep differs ed
    bstep count ec
    bstep nh enh
    bstep gap eg
    bstep check1 e1
    bstep nz enz
    bstep bad1 eb1
    refine (SemBWP.of_semWP (wp_trapWhenW (by wlt))).step ?_
    intro _ _ _ _ ⟨_,_,t1⟩
    bstep nw enw
    bstep endWord ee
    bstep na ena
    bstep check2 e2
    bstep extra eex
    bstep bad eb
    bstep bad2 eb2
    refine (SemBWP.of_semWP (wp_trapWhenW (by wlt))).step ?_
    intro _ _ _ _ ⟨_,_,t2⟩
    bstep raw er
    bfrag hf q raw (by omega) (by omega) with w ew
    bfrag bwp_padded 8 (by wlt) (by wlt) (by wlt) (by wlt) q with z ez
    refine .pure fun _ _ _ => ⟨by omega, by omega, by omega,
      belowJoin (bout.mono (by omega)) (.cons (by omega) .nil), by dsimp only; omega, ?_, ?_, ?_⟩
    · change vs V (acc.1 ++ [z]) = _
      rw [show vs V (acc.1 ++ [z]) = vs V acc.1 ++ [V z.id] from List.map_append,
        List.map_append, vout, ez, ew, er, va, vb]
      rfl
    · have diff : V differs.id = maskOf (cellDiff mem (V c.id) q && inColumn (V left.id) q) := by
        rw [ed, ene, ex, eany, eai, vb, va, maskOf_and]
        simp only [cellDiff, inColumn, w64, ne_eq, BitVec.xor_eq_zero_iff]
        rfl
      change V count.id = _
      dsimp only at ec
      rw [ec, vcnt, diff, countBit, BitVec.add_assoc]
      unfold changedIn
      rw [List.filter_append, List.length_append, MlDsaBook.w64_add]
      simp only [List.filter_cons, List.filter_nil]
      cases cellDiff mem (V c.id) q && inColumn (V left.id) q <;> rfl
    · intro i hi
      rcases List.mem_append.1 hi with hi | hi
      · exact safe i hi
      obtain rfl := List.mem_singleton.1 hi
      have a1 := t1 rfl
      have a2 := t2 rfl
      simp only [eb1, e1, eg, enh, ehad, eoi, eany, eai, enz, vb, eb2, e2, ee, ena, enw,
        ewhole, efi, eb, eex, ep, em, eu, BitVec.getLsbD_and, BitVec.getLsbD_not,
        maskOf_getLsbD_zero, show decide (0 < 64) = true by decide, Bool.true_and] at a1 a2
      unfold columnSafe inColumn
      constructor
      · simpa [w64] using a1
      · simpa [w64] using a2
  · intro r _ _ _ ⟨_, done⟩
    exact .pure fun _ _ _ => done.2

#assert_std_axioms bwp_column countBit

end PanZk.Zkvm.SolanaSquared.SbpfEvidence

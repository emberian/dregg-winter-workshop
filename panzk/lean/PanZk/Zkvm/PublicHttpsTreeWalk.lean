-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsTreeSpec
import PanZk.Zkvm.PublicHttpsBytes
import PanZk.Zkvm.SolanaSquaredKvLegBwp

/-! # Recursive calls of the installed response tree

The loop maintains the largest power of two seen that is strictly
smaller than the count. Both levels use this split. Only the outer
level advances the record pointer.
-/
namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Tree

open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word w64 DW readD_bwp)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SolanaSquared.KvLeg (bwp_forIn_range)
open PanZk.Zkvm.MlDsaBook
open PqTlsn.Spec.Records (mth node)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

private def Cut (n : Word) (j : Nat) (x : Word) : Prop :=
  1 < n.toNat → x.toNat = 2 ^ min (j - 1) (n.toNat - 1).log2

/-- Both the initial one and every power selected by the comparison
give the required split independently of the previous accumulator. -/
private theorem cutPower {n x : Word} {j : Nat} (value : x.toNat = 2 ^ j)
    (below : j = 0 ∨ 2 ^ j < n.toNat) : Cut n (j + 1) x := by
  intro hn
  have hl : j ≤ (n.toNat - 1).log2 := by
    rcases below with rfl | lt
    · exact Nat.zero_le _
    · exact (Nat.le_log2 (by omega)).2 (by omega)
  rw [value, Nat.add_sub_cancel, Nat.min_eq_left hl]

private theorem cutNext {n x : Word} {j : Nat} (lo : 1 ≤ j) (hi : j < 16)
    (h : Cut n j x) :
    Cut n (j+1) (if (w64 (2^j)).toNat < n.toNat then w64 (2^j) else x) := by
  have small : (w64 (2^j)).toNat = 2^j := by
    rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
  rw [small]
  by_cases hj : 2 ^ j < n.toNat
  · rw [ite_eq_left hj]
    exact cutPower small (.inr hj)
  · intro hn
    have hl : (n.toNat - 1).log2 < j := (Nat.log2_lt (by omega)).2 (by omega)
    rw [ite_eq_right hj, h hn, Nat.add_sub_cancel, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

private theorem joinMth {l r : List Digest} (hl : 1 ≤ l.length) (hr : 1 ≤ r.length)
    (cut : l.length = 2 ^ (l.length + r.length - 1).log2) :
    mth (l ++ r) = node (mth l) (mth r) := by
  have size : 2 ≤ (l ++ r).length := by rw [List.length_append]; omega
  have splitAt (xs : List Digest) (h : 2 ≤ xs.length) :
      mth xs = node (mth (xs.take (2 ^ (xs.length-1).log2))) (mth (xs.drop (2 ^ (xs.length-1).log2))) := by
    rcases xs with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp at h
    · simp at h
    rw [mth]; rfl
  rw [splitAt _ size, List.length_append, ← cut, List.take_left, List.drop_left]

private theorem join {m : Heap} {p n lev i loc bound out l r nxt t c : Word}
    (hcut : Cut n 16 c) (branch : n ≠ 1#64)
    (left : treeC m p c [lev,i,loc,bound,out] l)
    (right : treeC m (afterPtr m l) (n-c) [lev,i+c,loc,bound,nxt] r)
    (endp : afterPtr m t = afterPtr m r)
    (hash : root m t = node (root m l) (root m r)) :
    treeC m p n [lev,i,loc,bound,out] t := by
  intro valid
  change Valid lev loc bound i.toNat n.toNat at valid
  obtain ⟨pos, lim, vd⟩ := valid
  have hn : 1 < n.toNat := by
    have ne : n.toNat ≠ 1 := fun e => branch (BitVec.eq_of_toNat_eq e)
    omega
  have lg : (n.toNat-1).log2 < 16 := (Nat.log2_lt (by omega)).2 (by omega)
  have cut := hcut hn
  rw [Nat.min_eq_right (by omega)] at cut
  have c1 : 1 ≤ c.toNat := by rw [cut]; exact Nat.one_le_two_pow
  have c2 : c.toNat ≤ n.toNat - 1 := by rw [cut]; exact Nat.log2_self_le (by omega)
  have sub : (n-c).toNat = n.toNat - c.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
  have add : (i+c).toNat = i.toNat + c.toNat := BitVec.toNat_add_of_lt (by omega)
  have vl : Valid lev loc bound i.toNat c.toNat := by
    refine ⟨c1, by omega, fun ne => ?_⟩
    obtain ⟨a,b,h⟩ := vd ne
    exact ⟨a,b,by omega⟩
  have vr : Valid lev loc bound (i+c).toNat (n-c).toNat := by
    refine ⟨by omega, by omega, fun ne => ?_⟩
    obtain ⟨a,b,h⟩ := vd ne
    exact ⟨a,b,by omega⟩
  obtain ⟨ls, ll, sl, dl⟩ := left vl
  obtain ⟨rs, lr, sr, dr⟩ := right vr
  change Span (leafStep m lev loc bound) (i+c).toNat (afterPtr m l) (afterPtr m r) rs at sr
  rw [add, ← ll] at sr
  refine ⟨ls ++ rs, by rw [List.length_append]; omega, ?_, ?_⟩
  · rw [endp]
    exact sl.append sr
  · rw [hash, dl, dr, joinMth (by omega) (by omega)
      (by rw [show ls.length + rs.length = n.toNat by omega]; exact ll.trans cut)]

private theorem singleton {m : Heap} {p lev i loc bound out t : Word}
    (a : lev ≠ 0#64 → dataC m p i [loc,bound,out] t)
    (b : lev = 0#64 → recordC m p i [loc,bound,out] t) :
    treeC m p 1#64 [lev,i,loc,bound,out] t := by
  intro v
  change Valid lev loc bound i.toNat 1 at v
  refine ⟨[root m t], rfl, .cons ?_ .nil, by rw [mth]⟩
  change leafStep m lev loc bound i.toNat p (afterPtr m t) (root m t)
  by_cases h : lev = 0#64
  · rw [leafStep, ite_eq_left h]
    exact b h (by have := v.2.1; omega)
  rw [leafStep, ite_eq_right h]
  obtain ⟨l,hi,c⟩ := v.2.2 h
  exact a h l hi (show i.toNat ≤ (bound.toNat + 63)/64 by omega)

def NodeRule {big : SemBook} (K : BookContracts big) (sp : SpongeRel) : Prop :=
  ∀ {m : Heap} {V : Nat → Word} {g : W .mask} {gv : Bool} {n : Nat} {es : ESt}
    {x y : DW} {o : U}, x.Lt n → y.Lt n → o.id < n →
    SemBWP m sp (ContractCallOk K m) V g gv n es
      (keccak1 o "pqtlsn/node" (full (x.wires ++ y.wires))) (fun h n' _ =>
        n ≤ n' ∧ h.Lt n' ∧ (gv = true → bytes (h.v V) = node (bytes (x.v V)) (bytes (y.v V))))

local macro "carriedBounds" : tactic => `(tactic|
  repeat' first | refine List.forall_mem_cons.2 ⟨by widx, ?_⟩ | exact fun _ h => nomatch h)

theorem tree_region {big : SemBook} {sp : SpongeRel} (K : BookContracts big)
    (hk : K ridTree = treeC) (hr : K ridRecLeaf = recordC) (hd : K ridDataLeaf = dataC)
    (hn : NodeRule K sp) :
    RegionSatisfiesContract big sp K (SemM.regionC ridTree "pqtlsn_tree" 1 5 treeProg) := by
  apply regionSatisfiesContract_of_bwp
  intro m a0 a1 cs _ V es e0 e1 ec
  rw [hk]
  unfold treeProg lit
  mstep p hp
  mstep n hn'
  mstep lev hl
  mstep i hi
  mstep loc hloc
  mstep bound hb
  mstep out ho
  mstep one h1
  mstep leaf hleaf
  mstep branch hbranch
  mstep recId hri
  mstep dataId hdi
  mstep data hdata
  mstep atData had
  mstep isRecord his
  mstep atRecord har
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by widx) (by widx) (by widx) (by carriedBounds)).weaken ?_
  intro dl _ _ _ ⟨_, _, cd, _⟩
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by widx) (by widx) (by widx) (by carriedBounds)).weaken ?_
  intro rl _ _ _ ⟨_, _, cr, _⟩
  mstep leafRet hret
  let inv := fun j (x : U) (k : Nat) => n.id < k ∧ x.id < k ∧ Cut (V n.id) j (V x.id)
  refine (bwp_forIn_range 1 16 one _ inv ⟨by widx, by widx, ?_⟩ ?_).step ?_
  · exact cutPower (j := 0) (by rw [h1] <;> rfl) (.inl rfl)
  · intro j x _ _ lo up ⟨_, _, cut⟩
    mstep k hv
    mstep below bl
    mstep c hc
    refine .pure fun _ _ _ => ⟨by omega, by widx, by widx, ?_⟩
    simp only [hc, bl, hv, maskOf_getLsbD_zero, decide_eq_true_eq]
    exact cutNext lo up cut
  intro cut _ _ _ ⟨_, _, _, hc⟩
  mstep next hnext
  mstep rest hrest
  mstep key hkey
  refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by widx) (by widx) (by widx) (by carriedBounds)).step ?_
  intro l _ _ _ ⟨_, _, cl, _⟩
  mstep a ha
  mstep atail hat
  refine (readD_bwp (by widx)).step ?_
  intro x _ _ _ ⟨_, bx, hx⟩
  refine (bwp_callW (by widx) (by widx) (by widx) (by carriedBounds)).step ?_
  intro r _ _ _ ⟨_, _, cq, _⟩
  mstep b hbr
  mstep btail hbt
  refine (readD_bwp (by widx)).step ?_
  intro y _ _ _ ⟨_, by', hy⟩
  refine (hn (bx.mono (by omega)) by' (by widx)).step ?_
  intro d _ _ _ ⟨_, bd, dh⟩
  mstep nextOut hno
  refine (treeRet_bwp (bd.mono (by omega)) (by widx) (by widx)).weaken ?_
  intro both _ _ _ ⟨_, _, bothVal⟩
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
  intro t _ _ _ ⟨_, _, _, ht⟩
  have eq : ∀ v, treeC m a0 a1 cs v =
      treeC m (V p.id) (V n.id) [V lev.id,V i.id,V loc.id,V bound.id,V out.id] v := by
    intro v
    simp only [treeC, hp, hn', hl, hi, hloc, hb, ho, e0, e1, ec 0 (by decide), ec 1 (by decide),
      ec 2 (by decide), ec 3 (by decide), ec 4 (by decide), List.getD_cons_zero, List.getD_cons_succ]
  rw [eq, ht]
  by_cases he : V n.id = 1#64
  · have le : (V leaf.id).getLsbD 0 = true := by rw [hleaf, h1, he]; rfl
    rw [ite_eq_left le, he, hret, hdata, maskOf_getLsbD_zero]
    apply singleton
    · intro ne
      rw [ite_eq_left (decide_eq_true ne)]
      have c := cd (by rw [had, BitVec.getLsbD_and, le, hdata, maskOf_getLsbD_zero, decide_eq_true ne]; rfl) rfl
      rw [hdi] at c
      rw [← hd]; exact c
    · intro z
      rw [ite_eq_right (by simp [z])]
      have c := cr (by rw [har, BitVec.getLsbD_and, le, his, hdata, z]; rfl) rfl
      rw [hri] at c
      rw [← hr]; exact c
  · have le : (V leaf.id).getLsbD 0 = false := by rw [hleaf, h1, maskOf_getLsbD_zero]; simp [he]
    have on : (true && (V branch.id).getLsbD 0) = true := by
      rw [hbranch, BitVec.getLsbD_not, le]; rfl
    rw [ite_eq_right (by rw [le]; decide)]
    have left := cl on rfl
    have right := cq on rfl
    have a2 : V a.2.id = (m (V l.id)).2 := (ha on).2
    have b2 : V b.2.id = (m (V r.id)).2 := (hbr on).2
    have q : V atail.1.id = afterPtr m (V l.id) := by
      rw [afterPtr, ← a2]; exact (hat on).1
    have q' : V btail.1.id = afterPtr m (V r.id) := by
      rw [afterPtr, ← b2]; exact (hbt on).1
    rw [hkey] at left
    rw [hkey, q, hrest] at right
    simp only [List.map_cons, List.map_nil, hnext] at right
    obtain ⟨rootEq, tailEq⟩ := bothVal on
    refine join (m := m) (l := V l.id) (r := V r.id) (nxt := V atail.2.id)
      hc he ?_ ?_ ?_ ?_
    · rw [← hk]; exact left
    · rw [← hk]; exact right
    · rw [afterPtr, tailEq]; exact q'
    · rw [root, rootEq, dh on, hx on, hy on, (ha on).1, (hbr on).1]; rfl

#assert_std_axioms cutPower joinMth tree_region
#print axioms cutPower
#print axioms tree_region
end PanZk.Zkvm.SolanaSquared.PublicHttps.Tree

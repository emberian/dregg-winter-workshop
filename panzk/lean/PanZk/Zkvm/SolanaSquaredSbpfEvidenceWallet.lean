-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceWalletReduce

/-! Region 39. The four calls in the evidence book refer to the same
heap as the 18 cells read here. The last equality compares the two actual
remainders, and the first two cells contain the root. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}

namespace Wallet

open PanZk.Zkvm.Ed25519Square (p)

/-- Every four-word slice used in `curve` is a two-cell read, including
when the cell addresses wrap. -/
private theorem slice_cells (mem : Heap) (i n : Nat) (ptr : Word) :
    ((heapWords mem ptr (i + 2 + n)).drop (2*i)).take 4 =
      heapWords mem (ptr + BitVec.ofNat 64 i) 2 := by
  induction i generalizing ptr with
  | zero =>
    rw [show 0 + 2 + n = n + 2 by omega, show ptr + BitVec.ofNat 64 0 = ptr by simp]
    rfl
  | succ i ih =>
    rw [show i + 1 + 2 + n = i + 2 + n + 1 by omega, show 2*(i+1) = 2*i + 2 by omega,
      heapWords]
    change ((heapWords mem (ptr + 1#64) (i + 2 + n)).drop (2*i)).take 4 = _
    rw [ih, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1]

private theorem slice_val {V : Nat → Word} {l : Words} {ptr : Word}
    (h : vs V l = heapWords mem ptr 18) (i : Nat) (hi : i ≤ 8) :
    val V ((l.drop (4*i)).take 4) =
      valN (heapWords mem (ptr + BitVec.ofNat 64 (2*i)) 2) := by
  change valN (vs V _) = _
  unfold vs at *
  rw [List.map_take, List.map_drop, h, show 4*i = 2*(2*i) by omega,
    show 18 = 2*i + 2 + (16 - 2*i) by omega, slice_cells]

private theorem key_val {V : Nat → Word} {cs : List Word} {t : Wire}
    (len : cs.length = 4) (hc : ∀ i < 4, V (2+i) = cs.getD i 0#64)
    (ht : V t.id = V 5 &&& 0x7fffffffffffffff#64) :
    val V [(dwAt 2).a, (dwAt 2).b, (dwAt 2).c, t] =
      Ed25519Square.low (cs.flatMap SbpfHost.unspell) := by
  obtain ⟨a,b,c,d,rfl⟩ := four len
  change valN [V (2+0),V (2+1),V (2+2),V t.id] = _
  rw [ht, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide)]
  exact address_y a b c d

/-- Apply the contract to the child record produced by this `callW`.
Both the carried operands and the location of the remainder are fixed. -/
private theorem reduce_call {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {callee loc e : Wire} {a b : Words} {ptr : Word} {off inc : Nat}
    (calls : Provides CallOk 40 8 (ReducesOk mem))
    (hk : callee.id < n) (hl : loc.id < n) (he : e.id < n)
    (ba : Below a n) (bb : Below b n) (la : a.length = 4) (lb : b.length = 4)
    (vk : V callee.id = 40#64) (vl : V loc.id = ptr + BitVec.ofNat 64 off)
    (ve : (V e.id).toNat = inc) (bit : inc ≤ 1) :
    SemBWP mem sponge CallOk V g true n es (callW callee loc e (a ++ b))
      (fun _ n' _ => n < n' ∧
        (val V a * val V b + inc) % p =
          valN (heapWords mem (ptr + BitVec.ofNat 64 (off + 2)) 2) % p ∧
        valN (heapWords mem (ptr + BitVec.ofNat 64 (off + 2)) 2) < 2 ^ 255) := by
  refine (bwp_callW hk hl he (below_append ba bb)).weaken ?_
  intro ret _ _ _ ⟨lt,_,called,_⟩
  have h := calls _ (called rfl) rfl vk (by simp [la,lb])
  change ReducesOk mem (V loc.id) (V e.id) (vs V (a ++ b)) (V ret.id) at h
  obtain ⟨_, eq, small⟩ := h (by omega)
  have len : (vs V a).length = 4 := by simp [vs,la]
  have split : vs V (a ++ b) = vs V a ++ vs V b := List.map_append
  rw [split, ← len, List.take_append_length, List.drop_append_length, ve] at eq
  have here : V loc.id + 2#64 = ptr + BitVec.ofNat 64 (off + 2) := by
    rw [vl, BitVec.add_assoc, BitVec.ofNat_add]
  rw [here] at eq small
  exact ⟨lt, reduction_mod eq, small⟩

end Wallet

open Wallet

set_option maxHeartbeats 650000 in
theorem curve_bwp (calls : Provides CallOk 40 8 (ReducesOk mem)) :
    RegionBWP mem sponge CallOk 4 curve (CurveOk mem) := by
  intro V es ptr unused cs len h0 _ hc
  unfold curve k atCell
  refine (SemBWP.of_semWP (wp_arg0W _ (by decide))).step ?_
  intro base _ _ _ ⟨_,_,_,hb,vb⟩
  rw [h0] at vb
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n₁ _ le₁ ⟨_,hz,_,vz⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro one n₂ _ le₂ ⟨_,ho,_,vo⟩
  have zero : (V z.id).toNat = 0 := by rw [vz]; rfl
  have unit : (V one.id).toNat = 1 := by rw [vo]; rfl
  refine (bwp_cellsM_val rfl 18 (p := base) (by omega)).step ?_
  intro l n₃ _ le₃ ⟨_,bl,ll,vl⟩
  rw [vb] at vl
  let seg := fun i : Nat => (l.drop (4*i)).take 4
  have bs (i : Nat) : Below (seg i) n₃ := take_lt (drop_lt bl _) _
  have ls (i : Nat) (h : i ≤ 8) : (seg i).length = 4 := by
    simp only [seg,List.length_take,List.length_drop,ll]
    omega
  have values (i : Nat) (h : i ≤ 8) :
      val V (seg i) = valN (heapWords mem (ptr + BitVec.ofNat 64 (2*i)) 2) :=
    slice_val vl i h
  have vroot : val V (seg 0) = valN (heapWords mem ptr 2) := by
    simpa using values 0 (by decide)
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro mask n₄ _ le₄ ⟨_,hmask,_,vmask⟩
  have key := dwAt_lt (k := 2) (n := n₄) (by omega)
  refine (SemBWP.of_semWP (wp_andW key.d hmask)).step ?_
  intro t n₅ _ le₅ ⟨_,ht,_,vt⟩
  rw [vmask] at vt
  let y := [(dwAt 2).a, (dwAt 2).b, (dwAt 2).c, t]
  have by' : Below y n₅ :=
    .cons (Nat.lt_of_lt_of_le key.a le₅) (.cons (Nat.lt_of_lt_of_le key.b le₅)
      (.cons (Nat.lt_of_lt_of_le key.c le₅) (.cons ht .nil)))
  have vy : val V y = Ed25519Square.low (cs.flatMap SbpfHost.unspell) := key_val len hc vt
  refine (bwp_constList _).step ?_
  intro d n₆ _ le₆ ⟨_,bd,vd⟩
  refine (bwp_constList _).step ?_
  intro minus n₇ _ le₇ ⟨_,bm,vm⟩
  have ld : d.length = 4 := by simpa [vs] using congrArg List.length vd
  have lm : minus.length = 4 := by simpa [vs] using congrArg List.length vm
  have dv : val V d = Ed25519Square.d := by
    change valN (vs V d) = _
    rw [vd]
    rfl
  have mv : val V minus = Ed25519Square.p - 1 := by
    change valN (vs V minus) = _
    rw [vm]
    rfl
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro callee0 _ _ _ ⟨_,hk0,_,vk0⟩
  refine (SemBWP.of_semWP (wp_addKW (a := base) (by omega))).step ?_
  intro loc0 _ _ _ ⟨_,hl0,_,vl0⟩
  rw [vb] at vl0
  refine (reduce_call (off := 2) (e := z) calls (by omega) hl0 (by omega)
    (by'.mono (by omega)) (by'.mono (by omega)) rfl rfl
    vk0 vl0 zero (by decide)).step ?_
  intro _ _ _ _ ⟨_,yy,ybound⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro callee1 _ _ _ ⟨_,hk1,_,vk1⟩
  refine (SemBWP.of_semWP (wp_addKW (a := base) (by omega))).step ?_
  intro loc1 _ _ _ ⟨_,hl1,_,vl1⟩
  rw [vb] at vl1
  refine (reduce_call (off := 6) (e := one) calls (by omega) hl1 (by omega)
    (bd.mono (by omega)) ((bs 2).mono (by omega)) ld (ls 2 (by decide))
    vk1 vl1 unit (by decide)).step ?_
  intro _ _ _ _ ⟨_,dy,_⟩
  refine (addL_bwp vz vo (seg 2) minus (by omega) (by omega)
    ((bs 2).mono (by omega)) (bm.mono (by omega)) (c := z)
    (by omega) (by omega) ((ls 2 (by decide)).trans lm.symm)).step ?_
  intro ⟨less,carry⟩ _ _ _ ⟨_,⟨ble,_⟩,llen,_,eq⟩
  dsimp only at ble llen eq ⊢
  have lle := llen.trans (ls 2 (by decide))
  rw [ls 2 (by decide),mv,zero,values 2 (by decide)] at eq
  have vless := less_eq ybound eq
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro callee2 _ _ _ ⟨_,hk2,_,vk2⟩
  refine (SemBWP.of_semWP (wp_addKW (a := base) (by omega))).step ?_
  intro loc2 _ _ _ ⟨_,hl2,_,vl2⟩
  rw [vb] at vl2
  refine (reduce_call (off := 10) (e := z) calls (by omega) hl2 (by omega)
    (ble.mono (by omega)) ((bs 4).mono (by omega)) lle (ls 4 (by decide))
    vk2 vl2 zero (by decide)).step ?_
  intro _ _ _ _ ⟨_,side,_⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro callee3 _ _ _ ⟨_,hk3,_,vk3⟩
  refine (SemBWP.of_semWP (wp_addKW (a := base) (by omega))).step ?_
  intro loc3 _ _ _ ⟨_,hl3,_,vl3⟩
  rw [vb] at vl3
  refine (reduce_call (off := 14) (e := z) calls (by omega) hl3 (by omega)
    ((bs 0).mono (by omega)) ((bs 0).mono (by omega)) (ls 0 (by decide)) (ls 0 (by decide))
    vk3 vl3 zero (by decide)).step ?_
  intro _ _ _ _ ⟨_,root,_⟩
  refine (bwp_sameL_eq rfl ((bs 6).mono (by omega)) ((bs 8).mono (by omega))
    ((ls 6 (by decide)).trans (ls 8 (by decide)).symm)).step ?_
  intro _ _ _ _ ⟨_,same⟩
  have equal : val V (seg 6) = val V (seg 8) := congrArg valN same
  rw [values 6 (by decide), values 8 (by decide)] at equal
  rw [vy] at yy
  rw [dv,values 2 (by decide)] at dy
  rw [vless,values 4 (by decide)] at side
  rw [vroot] at root
  refine .pure fun _ _ _ => curveOk_of_root vz ?_
  exact root_eq yy dy side (root.trans (congrArg (· % Ed25519Square.p) equal.symm))

/-- A successful call to the actual region 39 supplies both the point
test and its checked heap witness to the account proof. -/
theorem curve_provides :
    Provides (BookSem sbpfEvidenceBook mem sponge) 39 4 (CurveOk mem) :=
  provides_of_bwp (prog := curve) (name := "curve")
    (show curveSrc ∈ outerSrcs by simp [outerSrcs])
    (fun sub _ => curve_bwp (reduces_provides.restrict sub))

#assert_std_axioms curve_bwp curve_provides

end PanZk.Zkvm.SolanaSquared.SbpfEvidence

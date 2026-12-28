-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRules
import PanZk.Zkvm.SolanaSquaredBook.ClosedPaid
import PanZk.Zkvm.SbpfSparseSound.Statement
import Dsig.Tactics.StdAxioms

/-! Common vocabulary for the outer regions of the emitted sBPF evidence book.
Each proof may use just the contracts of the regions it calls. The induction
over the actual book supplies their call witnesses. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.SbpfWordSem (Dig)
open PanZk.Zkvm.SbpfChipletSound (Touched)
open PanZk.Zkvm.SbpfSparseSound (rowChain)

set_option autoImplicit false


abbrev RegionPost := Word → Word → List Word → Word → Prop

/-- Project a particular successful call, including both arguments and the full
carry. The caller has to establish the region number and arity. -/
def Provides (CallOk : SRec → Prop) (rid nc : Nat) (P : RegionPost) : Prop :=
  ∀ r, CallOk r → r.status = 0#64 → r.region = BitVec.ofNat 64 rid →
    r.carry.length = nc → P r.arg0 r.arg1 r.carry r.ret

/-- Body proof required to interpret a region of arity `nc`. -/
def RegionBWP (mem : Heap) (sponge : SpongeRel) (CallOk : SRec → Prop)
    (nc : Nat) (prog : SemM Wire) (P : RegionPost) : Prop :=
  ∀ {V : Nat → Word} {es : ESt} {a0 a1 : Word} {cs : List Word}, cs.length = nc →
    V 0 = a0 → V 1 = a1 → (∀ i < nc, V (2 + i) = cs.getD i 0#64) →
    SemBWP mem sponge CallOk V ⟨2 + nc⟩ true (3 + nc) es prog
      (fun w _ _ => P a0 a1 cs (V w.id))

/-! ## Digest conversions & shared specs -/

def dgToDig (d : Dg) : Dig := (d.a, d.b, d.c, d.d)
def digToDg (d : Dig) : Dg := ⟨d.1, d.2.1, d.2.2.1, d.2.2.2⟩

def compToH (H : Comp) : Dig → Dig → Dig :=
  fun x y => dgToDig (H (digToDg x) (digToDg y))

theorem digToDg_dgToDig (d : Dg) : digToDg (dgToDig d) = d := rfl
theorem dgToDig_digToDg (d : Dig) : dgToDig (digToDg d) = d := rfl

theorem isHash_of_isComp {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    SbpfChipletSound.IsHash (compToH H) sponge :=
  ⟨fun a b r h => by
    rcases r with ⟨r1, r2, r3, r4⟩
    have ⟨e, _⟩ := hs (digToDg a) (digToDg b) (digToDg (r1, r2, r3, r4)) h
    exact congrArg dgToDig e⟩

theorem recAt_eq_digToDg (mem : Heap) (p : Word) :
    recAt mem p = digToDg (SbpfChipletSound.rec4 mem p) := rfl

theorem dgToDig_recAt (mem : Heap) (p : Word) :
    dgToDig (recAt mem p) = SbpfChipletSound.rec4 mem p := rfl

def tokenIdSpec : Dg :=
  ⟨0x93a165d7e1f6dd06#64, 0xac79ebce46e1cbd9#64, 0x91375b5fed85b41c#64, 0xa900ff7e85f58c3a#64⟩

def bridgeIdSpec : Dg :=
  headDgOf (literalWords "SolanaSquared bridge program v1.").2

def dictRowAt (mem : Heap) (dict : Word) (i : Nat) : Touched :=
  let atRow := dict + (BitVec.ofNat 64 i <<< 1)
  let addr := (mem atRow).1 &&& ~~~7#64
  let old := (mem atRow).2
  let last := (mem (atRow + 1#64)).1
  let new := (mem (dict + (last <<< 1))).2
  ⟨addr, old, new⟩

def dictRowsFrom (mem : Heap) (dict : Word) : Nat → Nat → List Touched
  | _, 0 => []
  | i, m + 1 => dictRowAt mem dict i :: dictRowsFrom mem dict (i + 1) m

theorem dictRowsFrom_length (mem : Heap) (dict : Word) :
    ∀ (i m : Nat), (dictRowsFrom mem dict i m).length = m
  | _, 0 => rfl
  | i, m + 1 => by simp [dictRowsFrom, dictRowsFrom_length mem dict (i + 1) m]

def heapWords (mem : Heap) (p : Word) : Nat → List Word
  | 0 => []
  | k + 1 => (mem p).1 :: (mem p).2 :: heapWords mem (p + 1#64) k

theorem heapWords_length (mem : Heap) (p : Word) : ∀ k, (heapWords mem p k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp [heapWords, heapWords_length mem (p + 1#64) k]; omega

theorem heapWords_getD (mem : Heap) : ∀ (p : Word) (k j : Nat), j < k →
    (heapWords mem p k).getD (2 * j) 0#64 = (mem (p + BitVec.ofNat 64 j)).1 ∧
    (heapWords mem p k).getD (2 * j + 1) 0#64 = (mem (p + BitVec.ofNat 64 j)).2
  | _, 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | p, k + 1, 0, _ => by simp [heapWords]
  | p, k + 1, j + 1, hj => by
    have ih := heapWords_getD mem (p + 1#64) k j (by omega)
    have hadd : p + 1#64 + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
    rw [hadd] at ih
    simpa [heapWords, show 2 * (j + 1) = (2 * j) + 2 by omega, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega] using ih

def headDgAt (mem : Heap) (p : Word) : Dg :=
  ⟨(mem p).1, (mem p).2, (mem (p + 1#64)).1, (mem (p + 1#64)).2⟩

theorem headDgOf_heapWords2 (mem : Heap) (p : Word) :
    headDgOf (heapWords mem p 2) = headDgAt mem p := rfl

/-! ## BWP rules for `ifW`, `cellsM`, and the remaining helpers -/

section Helpers
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem below_mono {l : List (W .u64)} {a b : Nat} (h : Below l a) (hle : a ≤ b) : Below l b :=
  fun w hw => Nat.lt_of_lt_of_le (h w hw) hle

theorem vs_getD_z (V : Nat → Word) {l : List (W .u64)} {z : W .u64} (hz : V z.id = 0#64) (i : Nat) :
    V (l.getD i z).id = (vs V l).getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, vs, List.getElem?_map]
  cases l[i]? with
  | none => exact hz
  | some _ => rfl

theorem idx_lt {l : List (W .u64)} (hl : Below l n) (h0 : 0 < n) (i : Nat) : (idx l i).id < n := by
  unfold idx
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact h0
  | some w => exact hl w (List.mem_of_getElem? h)

theorem idx_v (l : List (W .u64)) {i : Nat} (hi : i < l.length) :
    V (idx l i).id = (vs V l).getD i 0#64 := by
  unfold idx
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, vs, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, Option.getD_some]

theorem headD_lt' {l : List (W .u64)} (hl : Below l n) (h4 : 4 ≤ l.length) : (headD l).Lt n := by
  match l, h4 with
  | a :: b :: c :: d :: _, _ =>
    exact ⟨hl a (by simp), hl b (by simp), hl c (by simp), hl d (by simp)⟩

theorem headD_v' {l : List (W .u64)} (h4 : 4 ≤ l.length) : (headD l).v V = headDgOf (vs V l) := by
  match l, h4 with
  | _ :: _ :: _ :: _ :: _, _ => rfl

theorem drop_lt {l : List (W .u64)} (hl : Below l n) (k : Nat) : Below (l.drop k) n :=
  fun w hw => hl w (List.mem_of_mem_drop hw)

theorem take_lt {l : List (W .u64)} (hl : Below l n) (k : Nat) : Below (l.take k) n :=
  fun w hw => hl w (List.mem_of_mem_take hw)

theorem set_lt : ∀ (l : List (W .u64)) (x : W .u64) (i : Nat),
    Below l n → x.id < n → Below (l.set i x) n
  | [], _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | _ :: tl, x, 0, hl, hx => fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hx
      · exact hl w (List.mem_cons_of_mem _ hw)
  | hd :: tl, x, i + 1, hl, hx => fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hl w List.mem_cons_self
      · exact set_lt tl x i (fun u hu => hl u (List.mem_cons_of_mem _ hu)) hx w hw


private theorem sameL_of_length (xs ys : Words) (h : xs.length = ys.length) :
    sameL xs ys = MlDsaBook.sameL xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [sameL, MlDsaBook.sameL]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys => simp only [sameL, MlDsaBook.sameL, ih ys (Nat.succ.inj h)]

theorem bwp_sameL_eq (gT : gVal = true) {xs ys : List (W .u64)} (hx : Below xs n) (hy : Below ys n)
    (hlen : xs.length = ys.length) :
    SemBWP mem sponge CallOk V g gVal n es (sameL xs ys)
      (fun _ n' _ => n ≤ n' ∧ vs V xs = vs V ys) := by
  rw [sameL_of_length xs ys hlen]
  refine (MlDsaBook.bwp_sameL gT xs ys hx hy).weaken fun _ n' _ _ ⟨hle, hall⟩ => ⟨hle, ?_⟩
  refine List.ext_getElem (by simp [vs, hlen]) fun i h1 h2 => ?_
  have hi1 : i < xs.length := by simpa [vs] using h1
  have hi2 : i < ys.length := by simpa [vs] using h2
  have h := hall i hi1 hi2
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some] using h

theorem bwp_ifW {cond : W .mask} {tBr fBr : SemM (W .u64)} {Q1 Q2 : W .u64 → Nat → ESt → Prop}
    (hc : cond.id < n)
    (ht : ∀ (g1 : W .mask) (n1 : Nat) (es1 : ESt), n < n1 → g1.id < n1 →
      SemBWP mem sponge CallOk V g1 (gVal && (V cond.id).getLsbD 0) n1 es1 tBr Q1)
    (hf : ∀ (tv : W .u64) (n2 : Nat) (es2 : ESt), Q1 tv n2 es2 →
      ∀ (g2 : W .mask) (n3 : Nat) (es3 : ESt), n2 < n3 → g2.id < n3 →
      SemBWP mem sponge CallOk V g2 (gVal && !((V cond.id).getLsbD 0)) n3 es3 fBr Q2)
    (hQ1 : ∀ tv n2 es2, Q1 tv n2 es2 → n < n2 ∧ tv.id < n2)
    (hQ2 : ∀ fv n4 es4, Q2 fv n4 es4 → n < n4 ∧ fv.id < n4) :
    SemBWP mem sponge CallOk V g gVal n es (ifW cond tBr fBr)
      (fun r n' _ => ∃ tv fv n2 es2 n4 es4,
        n < n' ∧ r.id < n' ∧ n2 ≤ n4 ∧ n4 < n' ∧ Q1 tv n2 es2 ∧ Q2 fv n4 es4 ∧
        V r.id = if (V cond.id).getLsbD 0 then V tv.id else V fv.id) := by
  unfold ifW
  refine (SemBWP.of_semWP (wp_notW hc)).step fun notC n0 es0 hle0 ⟨hn0, hnotC, _, vnotC⟩ => ?_
  refine bwp_withGuard_bind (by omega) fun g1 n1 es1 hn1 hg1 => ?_
  refine (ht g1 n1 es1 (by omega) hg1).weaken fun tv n2 es2 hle2 hq1 => ?_
  have ⟨hn2, htv⟩ := hQ1 tv n2 es2 hq1
  refine bwp_withGuard_bind (by omega) fun g2 n4 es4 hn4 hg2 => ?_
  have hbit : (V notC.id).getLsbD 0 = !((V cond.id).getLsbD 0) := by
    rw [vnotC, BitVec.getLsbD_not]; simp
  rw [hbit]
  refine (hf tv n2 es2 hq1 g2 n4 es4 (by omega) hg2).weaken fun fv n5 es5 hle5 hq2 => ?_
  have ⟨hn5, hfv⟩ := hQ2 fv n5 es5 hq2
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken fun r n6 es6 hle6 ⟨hn6, hr, _, vr⟩ => ?_
  exact ⟨tv, fv, n2, es2, n5, es5, by omega, hr, by omega, hn6, hq1, hq2, vr⟩

theorem bwp_cellsM_val (gT : gVal = true) :
    ∀ (k : Nat) {p : W .u64} {n : Nat} {es : ESt}, p.id < n →
      SemBWP mem sponge CallOk V g gVal n es (cellsM p k)
        (fun o n' _ => n ≤ n' ∧ Below o n' ∧ o.length = 2 * k ∧ vs V o = heapWords mem (V p.id) k)
  | 0, _, _, _, _ => by
    unfold cellsM heapWords
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil, rfl, rfl⟩
  | k + 1, p, n, es, hp => by
    unfold cellsM heapWords
    refine (bwp_consReadW (p := p.toConsPtr) hp).step ?_
    intro ⟨a, b⟩ n1 _ l1 ⟨_, ha, hb, hr, _⟩
    obtain ⟨va, vb⟩ := hr gT
    dsimp only at ha hb va vb ⊢
    refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
    intro q n2 _ l2 ⟨_, hq, _, vq⟩
    refine (bwp_cellsM_val gT k hq).step ?_
    intro r n3 _ l3 ⟨_, br, lr, vr⟩
    refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [lr]; omega, ?_⟩
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · rcases List.mem_cons.1 hw with rfl | hw
        · omega
        · exact br w hw
    · show V a.id :: V b.id :: vs V r = _
      rw [va, vb, vr, vq]; rfl

theorem bwp_tokenId :
    SemBWP mem sponge CallOk V g gVal n es tokenId
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ o.v V = tokenIdSpec) := by
  unfold tokenId tokenIdSpec k
  refine (SemBWP.of_semWP (wp_constW _)).step fun a _ _ _ ⟨_, ha', _, ha⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW _)).step fun b _ _ _ ⟨_, hb', _, hb⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW _)).step fun c _ _ _ ⟨_, hc', _, hc⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW _)).step fun d _ _ _ ⟨_, hd', _, hd⟩ => ?_
  refine .pure fun _ _ _ => ⟨by omega, ?_, by simp [DW.v, ha, hb, hc, hd]⟩
  exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hd'⟩

theorem dwLt {a b c d : Wire} {n : Nat}
    (ha : a.id < n) (hb : b.id < n) (hc : c.id < n) (hd : d.id < n) :
    DW.Lt ⟨a, b, c, d⟩ n := ⟨ha, hb, hc, hd⟩

theorem dwAt_lt {k n : Nat} (h : k + 3 < n) : (dwAt k).Lt n :=
  ⟨by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega⟩

end Helpers

#assert_std_axioms Provides RegionBWP isHash_of_isComp dictRowsFrom_length heapWords_getD
  idx_lt idx_v headD_lt' headD_v' bwp_sameL_eq bwp_ifW bwp_cellsM_val bwp_tokenId dwAt_lt

end PanZk.Zkvm.SolanaSquared.SbpfEvidence

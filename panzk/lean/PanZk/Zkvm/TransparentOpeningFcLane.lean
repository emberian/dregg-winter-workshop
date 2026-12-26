import PanZk.Zkvm.TransparentOpeningFc
import Dsig.Tactics.FieldAlg

/-! # The final codeword's regions, lane by lane

`SemVmQueryPhase.fcaProg` and `fcbProg` compute `finalCodeword` in two chains of lanes
(`TransparentOpeningFc`: the layers as functions of the index, `fcS`, and where each region reads
and writes). This module proves a lane of each from its run.

The lanes are long straight-line programs with loops over arrays of field values. Their proofs keep
the value ids made so far below the two counters (`IdsX`, word and field) and carry each step's fact
in the precondition (`tri_thenX`), so that a step's triple is about that step only; the facts are
used where the loops' invariants and the final checks need them. -/

namespace PanZk.Zkvm.TransparentOpeningFcLane

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentOpeningSound (extW advVal)
open PanZk.Zkvm.TransparentOpeningFc
open Dsig.BinField (BinExt320 GF2_64)
open Dsig.Piop (CommRingOps LawfulCommRing)
open Dsig.Crypto.RingSwitchSubfield (ofLimb0 rsum)
open Dsig.Spine.BinPcsVerify (Subspaces twiddle mulG esum)
open PanZk.Zkvm.BinExtRecursion (frob)
open Dsig.Spine.BinPcsVerifyEval (esum_foldl esum_append esum_map_range ofLimb0_rsum ofLimb0_add ofLimb0_mul
  mulG_eq rsum_congr' rsum_append_range rsum_shift)

set_option autoImplicit false

/-! ## Value ids below the counters, facts carried in the precondition -/

section Ids

variable (E : Env)

/-- The word ids `I` are below the word counter and the field ids `J` below the field counter. -/
def IdsX (I J : List Nat) (n e : Nat) : Prop := (∀ x ∈ I, x < n) ∧ ∀ y ∈ J, y < e

/-- A program that is given `k` words starts with their ids below the word counter and no field id. -/
theorem idsX_given {k n e : Nat} (h : k ≤ n) : IdsX (List.range k) [] n e :=
  ⟨fun _ hx => Nat.lt_of_lt_of_le (List.mem_range.1 hx) h, fun _ hy => absurd hy List.not_mem_nil⟩

theorem idsX_mono (I J : List Nat) : Mono (IdsX I J) := fun _ _ _ _ hn he ⟨h1, h2⟩ =>
  ⟨fun x hx => Nat.lt_of_lt_of_le (h1 x hx) hn, fun y hy => Nat.lt_of_lt_of_le (h2 y hy) he⟩

theorem idsX_sub {I J I' J' : List Nat} {n e : Nat} (hI : ∀ x ∈ I, x ∈ I') (hJ : ∀ y ∈ J, y ∈ J')
    (h : IdsX I' J' n e) : IdsX I J n e :=
  ⟨fun x hx => h.1 x (hI x hx), fun y hy => h.2 y (hJ y hy)⟩

/-- **A step whose fact is carried**: the step's triple is about the ids alone, its fact joins the
facts `R` the rest of the program may use. -/
theorem tri_thenX {α β : Type} {I J : List Nat} {R : Prop} {m : SP α} {I' J' : α → List Nat} {G : α → Prop}
    {f : α → SP β} {Q : β → Nat → Nat → Prop}
    (hm : Tri E (IdsX I J) m (fun a n e => IdsX (I' a) (J' a) n e ∧ G a))
    (hk : ∀ a, Tri E (fun n e => IdsX (I' a) (J' a) n e ∧ (G a ∧ R)) (f a) Q) :
    Tri E (fun n e => IdsX I J n e ∧ R) (m >>= f) Q :=
  tri_bind E (tri_frame E hm (fun _ _ => R) fun _ _ _ _ _ _ h => h) fun a =>
    tri_conseq E (hk a) (fun _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) fun _ _ _ h => h

/-- **A step that uses the facts**: its triple may assume them (it only grows). -/
theorem tri_thenXA {α β : Type} {I J : List Nat} {R : Prop} {m : SP α} {I' J' : α → List Nat} {G : α → Prop}
    {f : α → SP β} {Q : β → Nat → Nat → Prop} (hg : SpGrows.Grows m)
    (hm : R → Tri E (IdsX I J) m (fun a n e => IdsX (I' a) (J' a) n e ∧ G a))
    (hk : ∀ a, Tri E (fun n e => IdsX (I' a) (J' a) n e ∧ (G a ∧ R)) (f a) Q) :
    Tri E (fun n e => IdsX I J n e ∧ R) (m >>= f) Q :=
  tri_bind E (tri_conseq E (tri_frame E (tri_assume E R hg hm) (fun _ _ => R) fun _ _ _ _ _ _ h => h)
    (fun _ _ ⟨h1, h2⟩ => ⟨⟨h2, h1⟩, h2⟩) fun _ _ _ h => h) fun a =>
    tri_conseq E (hk a) (fun _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) fun _ _ _ h => h

theorem tri_retX {α : Type} {I J : List Nat} {R : Prop} {Q : α → Nat → Nat → Prop} (a : α)
    (h : ∀ n e, IdsX I J n e → R → Q a n e) : Tri E (fun n e => IdsX I J n e ∧ R) (pure a) Q :=
  tri_ret E a fun n e ⟨h1, h2⟩ => h n e h1 h2

/-- One word operation with one result. -/
theorem tri_opX (op : SOp) (hs : SpGrows.simpleX op = true) (hx : SpGrows.xouts op = 0) (ho : op.outs = 1)
    (I J : List Nat) (G : Nat → Prop) (hG : ∀ a e, IdsX I J a e → OpSatX E a e op → G a) :
    Tri E (IdsX I J) (SP.emit op) (fun a n e => IdsX (a :: I) J n e ∧ G a) :=
  tri_conseq E (tri_emit E op hs hx _) (fun _ _ h => h) fun a n e ⟨hI, hn, hsat⟩ =>
    ⟨⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hn, ho]; omega
      · have := hI.1 x hx; rw [hn]; omega, hI.2⟩, hG a e hI hsat⟩

theorem tri_constX (I J : List Nat) (c : BitVec 64) :
    Tri E (IdsX I J) (SP.const c) (fun a n e => IdsX (a :: I) J n e ∧ E.w a = c) :=
  tri_opX E (.const c) rfl rfl rfl I J _ fun _ _ _ h => h

theorem tri_andX (I J : List Nat) (x y : Nat) (hx : x ∈ I) (hy : y ∈ I) :
    Tri E (IdsX I J) (SP.and x y) (fun a n e => IdsX (a :: I) J n e ∧ E.w a = E.w x &&& E.w y) :=
  tri_opX E (.and x y) rfl rfl rfl I J _ fun _ _ hI h => h (hI.1 x hx) (hI.1 y hy)

theorem tri_addX (I J : List Nat) (x y : Nat) (hx : x ∈ I) (hy : y ∈ I) :
    Tri E (IdsX I J) (SP.add x y) (fun a n e => IdsX (a :: I) J n e ∧ E.w a = E.w x + E.w y) :=
  tri_opX E (.add x y) rfl rfl rfl I J _ fun _ _ hI h => h (hI.1 x hx) (hI.1 y hy)

theorem tri_ltuX (I J : List Nat) (x y : Nat) (hx : x ∈ I) (hy : y ∈ I) :
    Tri E (IdsX I J) (SP.ltu x y)
      (fun a n e => IdsX (a :: I) J n e ∧ E.w a = maskOf (decide ((E.w x).toNat < (E.w y).toNat))) :=
  tri_opX E (.ltu x y) rfl rfl rfl I J _ fun _ _ hI h => h (hI.1 x hx) (hI.1 y hy)

theorem tri_shiftX (I J : List Nat) (x : Nat) (op : PanZk.Zkvm.WordCompile.ShiftOp) (hx : x ∈ I) :
    Tri E (IdsX I J) (SP.shift x op) (fun a n e => IdsX (a :: I) J n e ∧ E.w a = op.eval (E.w x)) :=
  tri_opX E (.shift x op) rfl rfl rfl I J _ fun _ _ hI h => h (hI.1 x hx)

theorem tri_isZeroX (I J : List Nat) (x : Nat) (hx : x ∈ I) :
    Tri E (IdsX I J) (SP.isZero x) (fun a n e => IdsX (a :: I) J n e ∧ E.w a = maskOf (decide (E.w x = 0#64))) :=
  tri_opX E (.isZero x) rfl rfl rfl I J _ fun _ _ hI h => h (hI.1 x hx)

theorem tri_addKX (I J : List Nat) (x : Nat) (k : BitVec 64) (hx : x ∈ I) :
    Tri E (IdsX I J) (SP.addK x k) (fun a n e => IdsX (a :: I) J n e ∧ E.w a = E.w x + k) := by
  refine tri_bind E (tri_constX E I J k) fun c => ?_
  refine tri_conseq E (tri_frame E (tri_addX E (c :: I) J x c (List.mem_cons_of_mem _ hx) List.mem_cons_self)
    (fun _ _ => E.w c = k) fun _ _ _ _ _ _ h => h) (fun _ _ h => h) fun a n e ⟨⟨hI, hw⟩, hc⟩ =>
    ⟨idsX_sub (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)) (fun _ h => h) hI, by rw [hw, hc]⟩

theorem tri_addCX (I J : List Nat) (x k : Nat) (hx : x ∈ I) :
    Tri E (IdsX I J) (addC x k) (fun a n e => IdsX (a :: I) J n e ∧ E.w a = E.w x + BitVec.ofNat 64 k) := by
  unfold addC
  split
  · rename_i hk
    subst hk
    exact tri_ret E x fun n e h => ⟨idsX_sub (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact hz) (fun _ h => h) h, by simp⟩
  · exact tri_addKX E I J x _ hx

theorem toNat_idx3 (b x : BitVec 64) : b + ((x <<< 1) + x) = b + BitVec.ofNat 64 (3 * x.toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

theorem tri_idx3X (I J : List Nat) (b i : Nat) (hb : b ∈ I) (hi : i ∈ I) :
    Tri E (IdsX I J) (idx3 b i)
      (fun a n e => IdsX (a :: I) J n e ∧ E.w a = E.w b + BitVec.ofNat 64 (3 * (E.w i).toNat)) := by
  unfold idx3
  refine tri_bind E (tri_shiftX E I J i _ hi) fun i2 => ?_
  refine tri_bind E (tri_frame E (tri_addX E (i2 :: I) J i2 i List.mem_cons_self (List.mem_cons_of_mem _ hi))
    (fun _ _ => E.w i2 = (PanZk.Zkvm.WordCompile.ShiftOp.sll 1).eval (E.w i)) fun _ _ _ _ _ _ h => h) fun i3 => ?_
  refine tri_conseq E (tri_frame E (tri_addX E (i3 :: i2 :: I) J b i3
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) List.mem_cons_self)
    (fun _ _ => E.w i3 = E.w i2 + E.w i ∧ E.w i2 = (PanZk.Zkvm.WordCompile.ShiftOp.sll 1).eval (E.w i))
    fun _ _ _ _ _ _ h => h) (fun n e ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) fun a n e ⟨⟨hI, hw⟩, h3, h2⟩ => ⟨?_, ?_⟩
  · exact idsX_sub (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) (fun _ h => h) hI
  · rw [hw, h3, h2, ← toNat_idx3]; rfl

theorem tri_extLinCX (I J : List Nat) (c : BinExt320) (ts : List (Nat × Nat × BinExt320)) (hts : ∀ t ∈ ts, t.1 ∈ J) :
    Tri E (IdsX I J) (SP.extLinC c ts) (fun a n e => IdsX I (a :: J) n e ∧ E.x a = linVal E.x c ts) :=
  tri_conseq E (tri_extLinC E _ c ts) (fun _ _ h => h) fun a n e ⟨hI, he, hx⟩ =>
    ⟨⟨hI.1, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · have := hI.2 y hy; omega⟩, hx fun t ht => hI.2 _ (hts t ht)⟩

theorem tri_extMulX (I J : List Nat) (x y : Nat) (hx : x ∈ J) (hy : y ∈ J) :
    Tri E (IdsX I J) (SP.extMul x y) (fun a n e => IdsX I (a :: J) n e ∧ E.x a = E.x x * E.x y) :=
  tri_conseq E (tri_extMul E _ x y) (fun _ _ h => h) fun a n e ⟨hI, he, hv⟩ =>
    ⟨⟨hI.1, fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · have := hI.2 z hz; omega⟩, hv (hI.2 x hx) (hI.2 y hy)⟩

theorem tri_extAddX (I J : List Nat) (x y : Nat) (hx : x ∈ J) (hy : y ∈ J) :
    Tri E (IdsX I J) (SP.extAdd x y) (fun a n e => IdsX I (a :: J) n e ∧ E.x a = E.x x + E.x y) :=
  tri_conseq E (TransparentOpeningField.tri_extAdd E _ x y) (fun _ _ h => h) fun a n e ⟨hI, he, hv⟩ =>
    ⟨⟨hI.1, fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · have := hI.2 z hz; omega⟩, hv (hI.2 x hx) (hI.2 y hy)⟩

theorem tri_extFromWordsX (I J : List Nat) (ws : List Nat) (hws : ∀ w ∈ ws, w ∈ I) :
    Tri E (IdsX I J) (SP.extFromWords ws) (fun a n e => IdsX I (a :: J) n e ∧ E.x a = ofW (ws.map E.w)) :=
  tri_conseq E (tri_extFromWords E _ ws) (fun _ _ h => h) fun a n e ⟨hI, he, hx⟩ =>
    ⟨⟨hI.1, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · have := hI.2 y hy; omega⟩, hx fun w hw => hI.1 w (hws w hw)⟩

/-- **A dynamic arena read, enabled**: word `j` read is word `t + j` of the heap's words from cell
`0`, `t` the address word. -/
theorem tri_arenaWordsDynX (I J : List Nat) (en wa k : Nat) (hen : (E.w en).getLsbD 0 = true) (hi : en ∈ I)
    (hw : wa ∈ I) :
    Tri E (IdsX I J) (arenaWordsDyn en wa k) (fun ws n e => IdsX (ws ++ I) J n e ∧ (ws.length = k ∧
      ∀ j < k, E.w (ws.getD j 0) = heapStream E.heap 0#64 ((E.w wa).toNat + j))) :=
  tri_conseq E (tri_frame E (tri_arenaWordsDyn E en wa k (E.w wa).toNat none hen
    (BitVec.eq_of_toNat_eq (by simp)) (BitVec.isLt _) (Or.inl rfl)) _ (idsX_mono _ _))
    (fun n e h => ⟨⟨h.1 en hi, h.1 wa hw⟩, h⟩) fun ws n e ⟨⟨hl, hws, hv⟩, hI⟩ =>
    ⟨⟨fun x hx => (List.mem_append.mp hx).elim (hws x) (hI.1 x), hI.2⟩, hl, hv⟩

/-- **A compile-time arena read under any enable**: with the enable set, the heap's words; with it
clear, zero words. -/
theorem tri_arenaWordsAtX (I J : List Nat) (en w0 k : Nat) (hi : en ∈ I) :
    Tri E (IdsX I J) (arenaWordsAt en w0 k) (fun ws n e => IdsX (ws ++ I) J n e ∧ (ws.length = k ∧
      ((E.w en).getLsbD 0 = true → ∀ j < k, E.w (ws.getD j 0) = heapStream E.heap 0#64 (w0 + j)) ∧
      ((E.w en).getLsbD 0 = false → ∀ j < k, E.w (ws.getD j 0) = 0#64))) := by
  by_cases hb : (E.w en).getLsbD 0 = true
  · exact tri_conseq E (tri_frame E (tri_arenaWordsAt E en w0 k hb) _ (idsX_mono I J))
      (fun n e h => ⟨h.1 en hi, h⟩) fun ws n e ⟨⟨_, hl, hws, hv⟩, hI⟩ =>
      ⟨⟨fun x hx => (List.mem_append.mp hx).elim (hws x) (hI.1 x), hI.2⟩, hl, fun _ => hv,
        fun h => absurd hb (by rw [h]; decide)⟩
  · have hb' : (E.w en).getLsbD 0 = false := by simpa using hb
    unfold arenaWordsAt
    refine tri_bind E (tri_constX E I J _) fun cb => ?_
    refine tri_bind E (tri_conseq E (tri_frame E (TransparentOpeningField.tri_readCellsOff E en cb
      ((w0 % 2 + k + 1) / 2) hb') _ (idsX_mono (cb :: I) J)) (fun n e h => ⟨h.1.1 en (List.mem_cons_of_mem _ hi), h.1⟩)
      fun _ _ _ h => h) fun ws => ?_
    refine tri_ret E _ fun n e ⟨⟨_, hl, hws, hv⟩, hI⟩ => ⟨⟨fun x hx => ?_, hI.2⟩, ?_, fun h => absurd h hb, fun _ j hj => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hws x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      · exact hI.1 x (List.mem_cons_of_mem _ hx)
    · simp only [List.length_take, List.length_drop, hl]; omega
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
      rw [← List.getD_eq_getElem?_getD]
      exact hv _ (by omega)

theorem tri_readValX (I J : List Nat) (en c : Nat) (hen : (E.w en).getLsbD 0 = true) (hi : en ∈ I) (hc : c ∈ I) :
    Tri E (IdsX I J) (readVal en c) (fun x n e => IdsX I (x :: J) n e ∧ E.x x = advVal E.heap (E.w c)) :=
  tri_conseq E (TransparentOpeningField.tri_readVal E _ (idsX_mono I J) en c hen) (fun n e h => ⟨h, h.1 en hi, h.1 c hc⟩)
    fun x n e ⟨hI, hx, hv⟩ => ⟨⟨hI.1, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hI.2 y hy⟩, hv⟩

theorem tri_valBadX (I J : List Nat) (en c f : Nat) (hi : en ∈ I) (hc : c ∈ I) (hf : f ∈ J) :
    Tri E (IdsX I J) (valBad en c f) (fun b n e => IdsX (b :: I) J n e ∧
      ((E.w en).getLsbD 0 = true → (E.w b).getLsbD 0 = false → advVal E.heap (E.w c) = E.x f)) :=
  tri_conseq E (TransparentOpeningFe.tri_valBadC E _ (idsX_mono I J) en c f) (fun _ _ h => ⟨h, h.1 en hi, h.1 c hc, h.2 f hf⟩)
    fun b n e ⟨hI, hb, hv⟩ => ⟨⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact hI.1 x hx, hI.2⟩, hv⟩

theorem tri_orAllX (I J B : List Nat) (hB : ∀ x ∈ B, x ∈ I) :
    Tri E (IdsX I J) (orAll B) (fun r n e => IdsX (r :: I) J n e ∧
      ((E.w r).getLsbD 0 = false → ∀ x ∈ B, (E.w x).getLsbD 0 = false)) :=
  tri_conseq E (tri_frame E (TransparentOpeningField.tri_orAll_all E B) _ (idsX_mono I J))
    (fun n e h => ⟨fun x hx => h.1 x (hB x hx), h⟩) fun r n e ⟨⟨hr, hv⟩, hI⟩ =>
    ⟨⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr
      · exact hI.1 x hx, hI.2⟩, hv⟩

theorem tri_trapIfX (I J : List Nat) (c : Nat) (hc : c ∈ I) :
    Tri E (IdsX I J) (SP.trapIf c) (fun _ n e => IdsX I J n e ∧ (E.w c).getLsbD 0 = false) :=
  tri_conseq E (tri_trapIf E _ c) (fun _ _ h => h) fun _ _ _ ⟨hI, hv⟩ => ⟨hI, hv (hI.1 c hc)⟩

#assert_std_axioms idsX_mono idsX_sub tri_thenX tri_thenXA tri_retX tri_opX tri_constX tri_andX tri_addX tri_ltuX
  tri_shiftX tri_isZeroX tri_addKX tri_addCX toNat_idx3 tri_idx3X tri_extLinCX tri_extMulX tri_extAddX
  tri_extFromWordsX tri_arenaWordsDynX tri_arenaWordsAtX tri_readValX tri_valBadX tri_orAllX tri_trapIfX

end Ids

/-! ## Bits, the twiddle's linear part and the butterfly -/

theorem rsum_rev (f : Nat → GF2_64) : ∀ n, rsum n (fun k => f (n - 1 - k)) = rsum n f
  | 0 => rfl
  | n + 1 => by
    rw [rsum_shift, rsum_congr' n (g := fun k => f (n - 1 - k)) fun k _ => by congr 1; omega, rsum_rev f n,
      show n + 1 - 1 - 0 = n by omega]
    exact LawfulCommRing.add_comm _ _

/-- `twShift` as a sum over the bits. -/
theorem twShift_rsum (tw : List GF2_64) (L x : Nat) : ∀ n, twShift tw L n x =
    rsum n fun c => if x.testBit c then tw.getD (L + c) CommRingOps.zero else CommRingOps.zero
  | 0 => rfl
  | n + 1 => by
    unfold twShift
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := twShift_rsum tw L x n
    unfold twShift at ih
    rw [ih]
    show _ = CommRingOps.add _ (if x.testBit n = true then _ else _)
    by_cases h : x.testBit n = true
    · simp only [h, ↓reduceIte]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact (LawfulCommRing.add_zero _).symm

/-- The terms `twLin` sums: the bits whose basis element is not zero. -/
def twTs (basis : List GF2_64) (bits : List (Nat × Nat)) : List (Nat × Nat × BinExt320) :=
  bits.filterMap fun (b, pos) =>
    let c := basis.getD pos (GF2_64.ofNat 0)
    if c.val = 0 then none else some (b, 0, gfE c)

/-- An optional field value, `0` when absent (`twLin`'s result). -/
def oval (x : Nat → BinExt320) : Option Nat → BinExt320
  | none => CommRingOps.zero
  | some v => x v

theorem linVal_cons (x : Nat → BinExt320) (c : BinExt320) (t : Nat × Nat × BinExt320)
    (ts : List (Nat × Nat × BinExt320)) : linVal x c (t :: ts) = linVal x (c + t.2.2 * frob t.2.1 (x t.1)) ts := rfl

theorem esum_cons (a : BinExt320) (L : List BinExt320) : esum (a :: L) = CommRingOps.add a (esum L) := by
  show L.foldl CommRingOps.add (CommRingOps.add CommRingOps.zero a) = _
  rw [esum_foldl, LawfulCommRing.zero_add]

theorem gf_zero_of_val (c : GF2_64) (h : c.val = 0) : c = CommRingOps.zero := GF2_64.ext h

/-- **`twLin`'s sum**: each bit times its basis element, the zero elements left out. -/
theorem linVal_twTs (x : Nat → BinExt320) (basis : List GF2_64) : ∀ (bits : List (Nat × Nat)) (c : BinExt320),
    linVal x c (twTs basis bits) =
      CommRingOps.add c (esum (bits.map fun p => CommRingOps.mul (ofLimb0 (basis.getD p.2 (GF2_64.ofNat 0))) (x p.1)))
  | [], c => (LawfulCommRing.add_zero c).symm
  | (b, pos) :: bits, c => by
    rw [List.map_cons, esum_cons]
    by_cases h0 : (basis.getD pos (GF2_64.ofNat 0)).val = 0
    · have e : twTs basis ((b, pos) :: bits) = twTs basis bits := by
        simp only [twTs, List.filterMap_cons, h0, ↓reduceIte]
      rw [e, linVal_twTs x basis bits c]
      dsimp only
      rw [gf_zero_of_val _ h0, show ofLimb0 (CommRingOps.zero : GF2_64) = CommRingOps.zero from rfl,
        LawfulCommRing.zero_mul, LawfulCommRing.zero_add]
    · have e : twTs basis ((b, pos) :: bits) = (b, 0, gfE (basis.getD pos (GF2_64.ofNat 0))) :: twTs basis bits := by
        simp only [twTs, List.filterMap_cons, h0, ↓reduceIte]
      rw [e, linVal_cons, linVal_twTs x basis bits, TransparentOpeningW.gfE_eq]
      show CommRingOps.add (CommRingOps.add c (CommRingOps.mul (ofLimb0 (basis.getD pos (GF2_64.ofNat 0))) (x b))) _ = _
      rw [LawfulCommRing.add_assoc]

section Lin

variable (E : Env)

/-- **`bitE` over a list**: bit `h c` of the word at `x`, for `c` in `l`, as the field's `0` or `1`. -/
theorem tri_bitsX (I J : List Nat) (x : Nat) (hx : x ∈ I) (h : Nat → Nat) : ∀ l : List Nat, (∀ c ∈ l, h c < 64) →
    Tri E (IdsX I J) (l.mapM fun c => bitE x (h c)) (fun bs n e => IdsX I (bs ++ J) n e ∧ (bs.length = l.length ∧
      ∀ k (hk : k < l.length), E.x (bs.getD k 0) =
        if (E.w x).getLsbD (h l[k]) then CommRingOps.one else CommRingOps.zero))
  | [], _ => tri_ret E [] fun _ _ hI => ⟨hI, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | c :: l, hl => by
    rw [List.mapM_cons]
    refine tri_bind E (tri_conseq E (TransparentOpeningFe.tri_bitE E _ (idsX_mono I J) x (h c) (hl c List.mem_cons_self))
      (fun _ _ hI => ⟨hI, hI.1 x hx⟩) fun _ _ _ h => h) fun y => ?_
    refine tri_bind E (tri_conseq E (tri_frame E (tri_bitsX I (y :: J) x hx h l fun c' hc' =>
      hl c' (List.mem_cons_of_mem _ hc')) (fun _ _ => E.x y = if (E.w x).getLsbD (h c) then CommRingOps.one
        else CommRingOps.zero) fun _ _ _ _ _ _ h => h)
      (fun _ _ ⟨hI, hy, hv⟩ => ⟨⟨hI.1, fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hy
        · exact hI.2 z hz⟩, hv⟩) fun _ _ _ h => h) fun bs => ?_
    refine tri_ret E _ fun n e ⟨⟨hI, hl', hk⟩, hv⟩ => ⟨idsX_sub (fun z hz => hz) (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_append_right _ List.mem_cons_self
      · rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ hz
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)) hI, by simp [hl'], fun k hk' => ?_⟩
    cases k with
    | zero => exact hv
    | succ k => exact hk k (by simp at hk'; omega)

/-- **`twLin`**: its value (`0` when it makes none) is the sum of its terms. -/
theorem tri_twLinX (I J : List Nat) (basis : List GF2_64) (bits : List (Nat × Nat)) (hb : ∀ p ∈ bits, p.1 ∈ J) :
    Tri E (IdsX I J) (twLin basis bits)
      (fun y n e => IdsX I (y.toList ++ J) n e ∧ oval E.x y = linVal E.x 0 (twTs basis bits)) := by
  have hts : ∀ t ∈ twTs basis bits, t.1 ∈ J := fun t ht => by
    obtain ⟨⟨b, pos⟩, hp, hpt⟩ := List.mem_filterMap.mp ht
    dsimp only at hpt
    split at hpt
    · cases hpt
    · cases hpt
      exact hb _ hp
  unfold twLin
  dsimp only
  split
  · rename_i h
    refine tri_ret E none fun n e hI => ⟨hI, ?_⟩
    have h' : twTs basis bits = [] := List.isEmpty_iff.mp h
    rw [h']
    rfl
  · exact tri_bind E (tri_extLinCX E I J 0 _ hts) fun y => tri_ret E (some y) fun _ _ ⟨hI, hv⟩ => ⟨hI, hv⟩

/-- **A butterfly** with constant twiddle `c` and linear part `S` (`y`'s value): `lo = a + o (c + S)`,
`hi = lo + o`. -/
theorem tri_bflyX (I J : List Nat) (a o : Nat) (c : GF2_64) (y : Option Nat) (S : GF2_64)
    (ha : a ∈ J) (ho : o ∈ J) (hy : ∀ v ∈ y.toList, v ∈ J) (hS : oval E.x y = ofLimb0 S) :
    Tri E (IdsX I J) (bfly a o c y) (fun lh n e => IdsX I (lh.2 :: lh.1 :: J) n e ∧
      (E.x lh.1 = CommRingOps.add (E.x a) (mulG (E.x o) (CommRingOps.add c S)) ∧
        E.x lh.2 = CommRingOps.add (E.x lh.1) (E.x o))) := by
  unfold bfly
  dsimp only
  have hlo : ∀ (J' : List Nat) (F : Prop) (ts : List (Nat × Nat × BinExt320)), (∀ t ∈ ts, t.1 ∈ J') →
      (∀ z ∈ J, z ∈ J') → (F → linVal E.x 0 ts = CommRingOps.add (E.x a) (mulG (E.x o) (CommRingOps.add c S))) →
      Tri E (fun n e => IdsX I J' n e ∧ F) (do
        let lo ← SP.extLinC 0 ts
        let hi ← SP.extAdd lo o
        pure (lo, hi)) (fun lh n e => IdsX I (lh.2 :: lh.1 :: J) n e ∧
          (E.x lh.1 = CommRingOps.add (E.x a) (mulG (E.x o) (CommRingOps.add c S)) ∧
            E.x lh.2 = CommRingOps.add (E.x lh.1) (E.x o))) := by
    intro J' F ts hts hJ hv
    refine tri_thenX E (tri_extLinCX E I J' 0 ts hts) fun lo => ?_
    refine tri_thenX E (tri_extAddX E I (lo :: J') lo o List.mem_cons_self (List.mem_cons_of_mem _ (hJ o ho)))
      fun hi => ?_
    refine tri_retX E _ fun n e hI ⟨hhi, hlo, hF⟩ => ⟨idsX_sub (fun z hz => hz) (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hJ z hz))) hI, by rw [hlo, hv hF], by rw [hhi]; rfl⟩
  cases y with
  | none =>
    refine tri_conseq E (hlo J True _ (fun t ht => ?_) (fun z hz => hz) fun _ => ?_) (fun _ _ h => ⟨h, trivial⟩)
      fun _ _ _ h => h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ha
      · exact ho
    · have hS0 : ofLimb0 S = CommRingOps.zero := hS.symm
      rw [mulG_eq, ofLimb0_add, hS0, TransparentOpeningW.gfE_eq]
      show CommRingOps.add (CommRingOps.add CommRingOps.zero (CommRingOps.mul CommRingOps.one (E.x a)))
        (CommRingOps.mul (ofLimb0 c) (E.x o)) = _
      field_alg
  | some yv =>
    have hyv : yv ∈ J := hy yv (by simp)
    refine tri_bind E (tri_extMulX E I J yv o hyv ho) fun yo => ?_
    refine hlo (yo :: J) _ _ (fun t ht => ?_) (fun z hz => List.mem_cons_of_mem _ hz) fun hyo => ?_
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ ha
      · exact List.mem_cons_of_mem _ ho
      · exact List.mem_cons_self
    · have hy' : E.x yo = CommRingOps.mul (ofLimb0 S) (E.x o) := by rw [hyo, ← hS]; rfl
      rw [mulG_eq, ofLimb0_add, TransparentOpeningW.gfE_eq]
      show CommRingOps.add (CommRingOps.add (CommRingOps.add CommRingOps.zero (CommRingOps.mul CommRingOps.one (E.x a)))
        (CommRingOps.mul (ofLimb0 c) (E.x o))) (CommRingOps.mul CommRingOps.one (E.x yo)) = _
      rw [hy']
      field_alg

#assert_std_axioms rsum_rev twShift_rsum linVal_cons esum_cons gf_zero_of_val linVal_twTs tri_bitsX tri_twLinX tri_bflyX

end Lin

/-! ## Words, arrays and the final polynomial's coefficients -/

theorem srl_toNat (x : BitVec 64) (s : Nat) (hs : s < 64) :
    ((PanZk.Zkvm.WordCompile.ShiftOp.srl s.toUInt8).eval x).toNat = x.toNat / 2 ^ s := by
  have hu : s.toUInt8.toNat = s := by simp; omega
  simp only [PanZk.Zkvm.WordCompile.ShiftOp.eval, hu, show ¬ s ≥ 64 by omega, ↓reduceIte, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

theorem sll_toNat (x : BitVec 64) (s : Nat) (hs : s < 64) (hx : x.toNat * 2 ^ s < 2 ^ 64) :
    ((PanZk.Zkvm.WordCompile.ShiftOp.sll s.toUInt8).eval x).toNat = x.toNat * 2 ^ s := by
  have hu : s.toUInt8.toNat = s := by simp; omega
  simp only [PanZk.Zkvm.WordCompile.ShiftOp.eval, hu, show ¬ s ≥ 64 by omega, ↓reduceIte, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt hx

theorem and_mask_toNat (x : BitVec 64) (B : Nat) (hB : B < 64) :
    (x &&& BitVec.ofNat 64 (2 ^ B - 1)).toNat = x.toNat % 2 ^ B := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have : 2 ^ B ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    omega), Nat.and_two_pow_sub_one_eq_mod]

theorem getD_set (a : Array Nat) (i v j : Nat) (hi : i < a.size) :
    (a.set! i v).getD j 0 = if j = i then v else a.getD j 0 := by
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
    Array.getD_eq_getD_getElem?]
  by_cases h : j = i
  · subst h; simp [hi]
  · simp [h, Ne.symm h]

theorem size_set (a : Array Nat) (i v : Nat) : (a.set! i v).size = a.size := by
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

/-- The ids of an array's first `k` slots. -/
def aIds (a : Array Nat) (k : Nat) : List Nat := (List.range k).map (a.getD · 0)

theorem mem_aIds (a : Array Nat) {k l : Nat} (hl : l < k) : a.getD l 0 ∈ aIds a k :=
  List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩

theorem aIds_set (a : Array Nat) (i v k : Nat) (hi : i < a.size) :
    ∀ z ∈ aIds (a.set! i v) k, z = v ∨ z ∈ aIds a k := by
  intro z hz
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
  rw [getD_set a i v j hi]
  split
  · exact Or.inl rfl
  · exact Or.inr (mem_aIds a (List.mem_range.mp hj))

theorem ofW_words (E : Env) (v : List Nat) (W : Nat → BitVec 64) (t : Nat) (hl : v.length = 5)
    (hv : ∀ j < 5, E.w (v.getD j 0) = W (t + j)) : ofW (v.map E.w) = extW W t := by
  have g : ∀ j < 5, (v.map E.w).getD j 0#64 = W (t + j) := fun j hj => by
    rw [← hv j hj, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    rfl
  unfold ofW extW
  rw [g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide), Nat.add_zero]

theorem ofW_zero (E : Env) (v : List Nat) (hl : v.length = 5) (hv : ∀ j < 5, E.w (v.getD j 0) = 0#64) :
    ofW (v.map E.w) = CommRingOps.zero := by
  have g : ∀ j < 5, (v.map E.w).getD j 0#64 = 0#64 := fun j hj => by
    rw [← hv j hj, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    rfl
  unfold ofW
  rw [g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide)]
  decide

/-- The final polynomial's `2^fv + 1` coefficients, five arena words each from `finPos`
(`TransparentOpeningSound.arenaProof`'s `final`). -/
def fcList (W : Nat → BitVec 64) (fs : FcShape) : List BinExt320 :=
  (List.range (2 ^ fs.fv + 1)).map fun i => extW W (fs.finPos + 5 * i)

/-- `finalCodeword`'s input at index `k` of the `2^dF` (`TransparentOpeningFc.finalCodeword_fcS`). -/
def f0 (W : Nat → BitVec 64) (fs : FcShape) (k : Nat) : BinExt320 :=
  (fcList W fs).toArray.getD (Dsig.Spine.BinPcsVerify.bitRev (k / 2 ^ fs.cb) fs.vars) CommRingOps.zero

theorem fcList_getD (W : Nat → BitVec 64) (fs : FcShape) (k : Nat) :
    (fcList W fs).toArray.getD k CommRingOps.zero =
      if k < 2 ^ fs.fv + 1 then extW W (fs.finPos + 5 * k) else CommRingOps.zero := by
  unfold fcList
  split
  · rename_i h; simp [Array.getD, h]
  · rename_i h; simp [Array.getD, h]

theorem rev_zero : ∀ n, rev n 0 = 0
  | 0 => rfl
  | n + 1 => by rw [rev, rev_zero n, Nat.zero_div]

theorem rev_eq_zero (n x : Nat) (hx : x < 2 ^ n) (h : rev n x = 0) : x = 0 := by
  rw [← rev_rev n x hx, h, rev_zero]

/-- Reversing `A ≥ 1` bits puts bit `0` on top. -/
theorem rev_top (A l : Nat) (hA : 1 ≤ A) : rev A l = l % 2 * 2 ^ (A - 1) + rev (A - 1) (l / 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hA
  rw [rev_add, show 1 + n - 1 = n by omega]
  simp [rev]

/-- **The first region's coefficient reads**: slot `l` of lane `(β, g)` reads coefficient
`rev A l 2^B + g`; even slots read below `2^fv + 1`, slot `1` reads `2^fv + g` and the other odd
slots read past the polynomial. -/
theorem coef_even (A B fv l g : Nat) (hV : A + B = fv + 1) (hBA : B ≤ A + 1) (hl : l < 2 ^ A) (hg : g < 2 ^ B)
    (he : l % 2 = 0) : rev A l * 2 ^ B + g < 2 ^ fv + 1 := by
  rcases Nat.eq_zero_or_pos A with h0 | hA
  · subst h0
    have : l = 0 := by simp at hl; omega
    subst this
    rw [rev_zero, Nat.zero_mul, Nat.zero_add]
    have hB : B = 1 := by omega
    have hf : fv = 0 := by omega
    subst hB hf
    simp at hg ⊢; omega
  · rw [rev_top A l hA, he, Nat.zero_mul, Nat.zero_add]
    have h1 := rev_lt (l / 2) (A - 1)
    have e : 2 ^ fv = 2 ^ (A - 1) * 2 ^ B := by rw [← Nat.pow_add]; congr 1; omega
    have : (rev (A - 1) (l / 2) + 1) * 2 ^ B ≤ 2 ^ (A - 1) * 2 ^ B := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

theorem coef_one (A B fv g : Nat) (hV : A + B = fv + 1) (hA : 1 ≤ A) : rev A 1 * 2 ^ B + g = 2 ^ fv + g := by
  rw [rev_top A 1 hA, show 1 / 2 = 0 from rfl, rev_zero, Nat.add_zero, Nat.one_mod, Nat.one_mul, ← Nat.pow_add]
  congr 2
  omega

theorem coef_odd (A B fv l g : Nat) (hV : A + B = fv + 1) (hl : l < 2 ^ A) (ho : l % 2 = 1) (h1 : l ≠ 1) :
    2 ^ fv + 1 ≤ rev A l * 2 ^ B + g := by
  have hA : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · subst h0; simp at hl; omega
    · exact h0
  rw [rev_top A l hA, ho, Nat.one_mul]
  have hr : rev (A - 1) (l / 2) ≠ 0 := fun h => by
    have := rev_eq_zero (A - 1) (l / 2) (by
      have : 2 ^ A = 2 * 2 ^ (A - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      omega) h
    omega
  have e : 2 ^ fv = 2 ^ (A - 1) * 2 ^ B := by rw [← Nat.pow_add]; congr 1; omega
  have : 1 * 2 ^ B ≤ rev (A - 1) (l / 2) * 2 ^ B := Nat.mul_le_mul_right _ (by omega)
  have hB : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  rw [Nat.add_mul]
  omega

/-- The model's layer-`0` value at position `l + 2^A rev B g` of coset `β`. -/
theorem f0_fcIdx (W : Nat → BitVec 64) (fs : FcShape) (β l g : Nat) (hβ : β < 2 ^ fs.cb) (hl : l < 2 ^ fs.la)
    (hg : g < 2 ^ fs.lb) (hV : fs.vars = fs.la + fs.lb) :
    f0 W fs (fcIdx fs.cb 0 β (l + 2 ^ fs.la * rev fs.lb g)) =
      (fcList W fs).toArray.getD (rev fs.la l * 2 ^ fs.lb + g) CommRingOps.zero := by
  unfold f0
  rw [fcIdx_zero, Nat.add_comm _ β, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hβ, Nat.zero_add,
    hV, coef_fca _ _ _ _ hl hg]

#assert_std_axioms srl_toNat sll_toNat and_mask_toNat getD_set size_set mem_aIds aIds_set ofW_words ofW_zero
  fcList_getD rev_zero rev_eq_zero rev_top coef_even coef_one coef_odd f0_fcIdx

end PanZk.Zkvm.TransparentOpeningFcLane

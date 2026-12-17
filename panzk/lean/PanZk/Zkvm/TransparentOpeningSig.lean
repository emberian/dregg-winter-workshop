import PanZk.Zkvm.TransparentOpeningFe

/-! # The opening's field half: `sigma` from its chain's run

`sigSrc` reads, lane `l` from `4` down to `0`, limb `l` of the 64 combined lane values in the
advice (`la.comb`), transposes the 64 words as a `64 × 64` bit matrix (`SemVmQueryPhase.
transpose64`: six masked swap stages, `tri_transpose64`), so that row `b` holds bit `64 l + b` of
every combined lane, and folds the rows by `alpha` into the sum carried from the lane before.

The transpose: stage `(j, m)` exchanges bit `j` of the word index with bit `j` of the bit index
(`stg`, `stg_bit`); after the six stages every bit of the two indices is exchanged (`cidx_eq`), so
row `b` bit `u` is word `u` bit `b` (`trS_bit`). -/

namespace PanZk.Zkvm.TransparentOpeningSig

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentOpeningSound (extW advVal)
open PanZk.Zkvm.TransparentOpeningFe (tri_and)
open Dsig.BinField (BinExt320)
open Dsig.Piop (CommRingOps LawfulCommRing)

set_option autoImplicit false

/-! ## Arrays of value ids -/

theorem arr_getD (a : Array Nat) (q : Nat) : a.getD q 0 = a.toList.getD q 0 := by
  rw [List.getD_eq_getElem?_getD, Array.getD]
  split
  · rename_i h; rw [List.getElem?_eq_getElem (by simpa using h)]; simp
  · rename_i h; rw [List.getElem?_eq_none (by simpa using h)]; rfl

theorem getD_set (a : Array Nat) (i q v : Nat) :
    (a.set! i v).getD q 0 = if q = i ∧ i < a.size then v else a.getD q 0 := by
  rw [arr_getD, arr_getD, Array.set!, Array.toList_setIfInBounds, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : q = i
  · subst h
    by_cases hi : q < a.size <;> simp [hi]
  · simp [h, Ne.symm h]

theorem size_set (a : Array Nat) (i v : Nat) : (a.set! i v).size = a.size := by simp

#assert_std_axioms arr_getD getD_set size_set

/-! ## The transpose on words -/

/-- Stage `(j, m)` of `transpose64` on the words `A`. -/
def stg (j : Nat) (m : BitVec 64) (A : Nat → BitVec 64) (k : Nat) : BitVec 64 :=
  if k &&& j = 0 then A k ^^^ ((((A k >>> j) ^^^ A (k + j)) &&& m) <<< j)
  else A k ^^^ (((A (k - j) >>> j) ^^^ A k) &&& m)

/-- Where bit `b` of word `k` comes from after stage `j`: bit `j` of the two indices exchanged. -/
def idx (j k b : Nat) : Nat × Nat :=
  if k &&& j = 0 ∧ b &&& j ≠ 0 then (k + j, b - j)
  else if k &&& j ≠ 0 ∧ b &&& j = 0 then (k - j, b + j) else (k, b)

/-- What a stage's `j` and mask satisfy on 64 words. -/
def StageOk (j : Nat) (m : Nat) : Prop :=
  (∀ c < 64, (BitVec.ofNat 64 m).getLsbD c = decide (c &&& j = 0)) ∧
  (∀ b < 64, b &&& j ≠ 0 → j ≤ b ∧ (b - j) &&& j = 0) ∧
  (∀ b < 64, b &&& j = 0 → b + j < 64 ∧ (j ≤ b → (b - j) &&& j ≠ 0) ∧ (b + j) &&& j ≠ 0) ∧ 0 < j ∧ j < 64

instance (j m : Nat) : Decidable (StageOk j m) := by unfold StageOk; infer_instance

/-- `transpose64`'s stages. -/
def stL : List (Nat × Nat) := [(32, 0x00000000FFFFFFFF), (16, 0x0000FFFF0000FFFF), (8, 0x00FF00FF00FF00FF),
  (4, 0x0F0F0F0F0F0F0F0F), (2, 0x3333333333333333), (1, 0x5555555555555555)]

theorem stL_ok : ∀ p ∈ stL, StageOk p.1 p.2 := by decide

theorem stg_bit (j m : Nat) (A : Nat → BitVec 64) (h : StageOk j m) (k b : Nat) (hb : b < 64) :
    (stg j (BitVec.ofNat 64 m) A k).getLsbD b = (A (idx j k b).1).getLsbD (idx j k b).2 := by
  obtain ⟨hm, h1, h2, -⟩ := h
  unfold stg idx
  by_cases hk : k &&& j = 0 <;> by_cases hbj : b &&& j = 0
  · simp only [hk, hbj, ne_eq, not_true_eq_false, and_false, ite_false, ite_true, BitVec.getLsbD_xor,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hb, decide_true, Bool.true_and]
    by_cases hjb : b < j
    · simp [hjb]
    · have := (h2 b hb hbj).2.1 (by omega)
      rw [hm _ (by omega)]
      simp [hjb, this]
  · obtain ⟨hjb, hbm⟩ := h1 b hb hbj
    simp only [hk, hbj, ne_eq, not_false_eq_true, and_self, ite_true, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hb, decide_true, Bool.true_and, hm _ (show b - j < 64 by omega),
      hbm, show ¬ b < j by omega, decide_false, Bool.not_false, Bool.and_true, show j + (b - j) = b by omega]
    cases A k |>.getLsbD b <;> simp
  · simp only [hk, hbj, ne_eq, not_false_eq_true, and_self, ite_false, ite_true, false_and, BitVec.getLsbD_xor,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hm _ hb, decide_true, Bool.and_true, Nat.add_comm b j]
    cases A k |>.getLsbD b <;> simp
  · simp only [hk, hbj, ne_eq, not_false_eq_true, false_and, and_false, ite_false, BitVec.getLsbD_xor,
      BitVec.getLsbD_and, hm _ hb, decide_false, Bool.and_false, Bool.xor_false]

theorem idx_snd_lt (j m : Nat) (h : StageOk j m) (k b : Nat) (hb : b < 64) : (idx j k b).2 < 64 := by
  unfold idx
  split
  · omega
  · split
    · rename_i _ h'; exact (h.2.2.1 b hb h'.2).1
    · exact hb

/-- The six stages' index exchanges, stage `1` last. -/
def cidx (k b : Nat) : Nat × Nat :=
  let p1 := idx 1 k b
  let p2 := idx 2 p1.1 p1.2
  let p3 := idx 4 p2.1 p2.2
  let p4 := idx 8 p3.1 p3.2
  let p5 := idx 16 p4.1 p4.2
  idx 32 p5.1 p5.2

theorem cidx_eq : ∀ k < 64, ∀ b < 64, cidx k b = (b, k) := by decide

/-- `transpose64`'s six stages on the words `A`. -/
def trS (A : Nat → BitVec 64) : Nat → BitVec 64 :=
  stL.foldl (fun S p => stg p.1 (BitVec.ofNat 64 p.2) S) A

/-- **The six stages transpose**: bit `b` of word `k` is bit `k` of word `b`. -/
theorem trS_bit (A : Nat → BitVec 64) (k b : Nat) (hk : k < 64) (hb : b < 64) :
    (trS A k).getLsbD b = (A b).getLsbD k := by
  have ok : ∀ j m, (j, m) ∈ stL → StageOk j m := fun j m h => stL_ok _ h
  have o32 := ok 32 0x00000000FFFFFFFF (by simp [stL])
  have o16 := ok 16 0x0000FFFF0000FFFF (by simp [stL])
  have o8 := ok 8 0x00FF00FF00FF00FF (by simp [stL])
  have o4 := ok 4 0x0F0F0F0F0F0F0F0F (by simp [stL])
  have o2 := ok 2 0x3333333333333333 (by simp [stL])
  have o1 := ok 1 0x5555555555555555 (by simp [stL])
  unfold trS
  simp only [stL, List.foldl_cons, List.foldl_nil]
  rw [stg_bit _ _ _ o1 _ _ hb, stg_bit _ _ _ o2 _ _ (idx_snd_lt _ _ o1 _ _ hb),
    stg_bit _ _ _ o4 _ _ (idx_snd_lt _ _ o2 _ _ (idx_snd_lt _ _ o1 _ _ hb)),
    stg_bit _ _ _ o8 _ _ (idx_snd_lt _ _ o4 _ _ (idx_snd_lt _ _ o2 _ _ (idx_snd_lt _ _ o1 _ _ hb))),
    stg_bit _ _ _ o16 _ _ (idx_snd_lt _ _ o8 _ _ (idx_snd_lt _ _ o4 _ _ (idx_snd_lt _ _ o2 _ _
      (idx_snd_lt _ _ o1 _ _ hb)))),
    stg_bit _ _ _ o32 _ _ (idx_snd_lt _ _ o16 _ _ (idx_snd_lt _ _ o8 _ _ (idx_snd_lt _ _ o4 _ _
      (idx_snd_lt _ _ o2 _ _ (idx_snd_lt _ _ o1 _ _ hb)))))]
  have := cidx_eq k hk b hb
  unfold cidx at this
  dsimp only at this
  rw [this]

#assert_std_axioms stL_ok stg_bit idx_snd_lt cidx_eq trS_bit

/-! ## `transpose64` runs the six stages -/

theorem eval_srl (w : BitVec 64) (k : Nat) (hk : k < 64) :
    (PanZk.Zkvm.WordCompile.ShiftOp.srl k.toUInt8).eval w = w >>> k := by
  have : (Nat.toUInt8 k).toNat = k := by simp; omega
  simp only [PanZk.Zkvm.WordCompile.ShiftOp.eval, this, show ¬ k ≥ 64 by omega, ite_false]

/-- The words after the first `s` stages. -/
def stgN (A : Nat → BitVec 64) (s : Nat) : Nat → BitVec 64 :=
  (stL.take s).foldl (fun S p => stg p.1 (BitVec.ofNat 64 p.2) S) A

theorem stgN_succ (A : Nat → BitVec 64) (s : Nat) (hs : s < stL.length) :
    stgN A (s + 1) = stg stL[s].1 (BitVec.ofNat 64 stL[s].2) (stgN A s) := by
  have e : stL.take (s + 1) = stL.take s ++ [stL[s]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hs]; rfl
  unfold stgN
  rw [e, List.foldl_append]
  rfl

/-- Word `q` has been through stage `j` once the loop is past `i`. -/
def done (j i q : Nat) : Prop := if q &&& j = 0 then q < i else q - j < i

instance (j i q : Nat) : Decidable (done j i q) := by unfold done; infer_instance

theorem done_step (j m i q : Nat) (h : StageOk j m) (hq : q < 64) (hiq : q ≠ i) (hij : q ≠ i + j ∨ i &&& j ≠ 0) :
    done j (i + 1) q ↔ done j i q := by
  obtain ⟨-, h1, -, hj0, -⟩ := h
  unfold done
  split
  · omega
  · rename_i hqj
    obtain ⟨hjq, hz⟩ := h1 q hq hqj
    rcases hij with h' | h'
    · omega
    · constructor
      · intro hlt
        by_cases he : q - j = i
        · rw [← he] at h'; exact absurd hz h'
        · omega
      · intro hlt; omega

set_option maxHeartbeats 1000000 in
/-- **`transpose64`**: from 64 word ids, 64 word ids whose row `b` bit `u` is word `u` bit `b`. -/
theorem tri_transpose64 (E : Env) (a0 : List Nat) :
    Tri E (fun n _ => a0.length = 64 ∧ ∀ x ∈ a0, x < n) (transpose64 a0)
      (fun rs n _ => rs.length = 64 ∧ (∀ x ∈ rs, x < n) ∧
        ∀ b < 64, ∀ u < 64, (E.w (rs.getD b 0)).getLsbD u = (E.w (a0.getD u 0)).getLsbD b) := by
  unfold transpose64
  let A : Nat → BitVec 64 := fun q => E.w (a0.getD q 0)
  let I : Nat → Array Nat → Nat → Nat → Prop := fun s a n _ => a.size = 64 ∧ (∀ q < 64, a.getD q 0 < n) ∧
    ∀ q < 64, E.w (a.getD q 0) = stgN A s q
  refine tri_bind E (tri_conseq E (tri_forIn E stL _ I ?_ a0.toArray) (fun n e ⟨hl, hx⟩ => ⟨by simp [hl],
    fun q hq => by rw [arr_getD, List.toList_toArray]; exact hx _ (TransparentOpeningField.getD_mem (by omega)),
    fun q hq => by rw [arr_getD, List.toList_toArray]; rfl⟩) fun _ _ _ h => h) fun a => ?_
  · intro s hs a
    have hok := stL_ok _ (List.getElem_mem hs)
    have hsucc := stgN_succ A s hs
    generalize stL[s] = p at hok hsucc ⊢
    obtain ⟨j, m⟩ := p
    dsimp only at hok hsucc ⊢
    have hok' := hok
    obtain ⟨hm, h1, h2, hj0, hj64⟩ := hok
    refine tri_bind E (tri_const E _ (BitVec.ofNat 64 m)) fun mc => ?_
    let S := stgN A s
    let J : Nat → Array Nat → Nat → Nat → Prop := fun i a' n _ => a'.size = 64 ∧ (∀ q < 64, a'.getD q 0 < n) ∧
      mc < n ∧ E.w mc = BitVec.ofNat 64 m ∧
      ∀ q < 64, E.w (a'.getD q 0) = if done j i q then stg j (BitVec.ofNat 64 m) S q else S q
    refine tri_bind E (tri_conseq E (tri_forIn E (List.range 64) _ J ?_ a)
      (fun n e ⟨⟨hsz, hlt, hv⟩, hn, hw⟩ => ⟨hsz, fun q hq => by have := hlt q hq; omega, by omega, hw,
        fun q hq => by
          have hnd : ¬ done j 0 q := by unfold done; split <;> omega
          simp only [hnd, ↓reduceIte]; exact hv q hq⟩) fun _ _ _ h => h) fun a' => ?_
    · intro i hi a'
      simp only [List.length_range] at hi
      simp only [List.getElem_range]
      have hdi : ∀ q, q = i → q &&& j ≠ 0 → (done j (i + 1) q ↔ done j i q) := fun q hq hqj => by
        subst hq; unfold done; simp only [hqj, ↓reduceIte]; have := (h1 q hi hqj).1; omega
      refine tri_ite E (i &&& j = 0) (fun hij => ?_) fun hij => ?_
      · obtain ⟨hij64, -, hijj⟩ := h2 i hi hij
        refine tri_bind E (tri_shift E _ _ _) fun s1 => ?_
        refine tri_bind E (tri_xor E _ _ _) fun x => ?_
        refine tri_bind E (tri_and E _ _ _) fun t => ?_
        refine tri_bind E (tri_xor E _ _ _) fun y => ?_
        refine tri_bind E (tri_shift E _ _ _) fun tl => ?_
        refine tri_bind E (tri_xor E _ _ _) fun w => ?_
        refine tri_ret E _ fun n e ⟨⟨⟨⟨⟨⟨hJ, hn1, hs⟩, hn2, hx⟩, hn3, ht⟩, hn4, hy⟩, hn5, htl⟩, hn6, hw⟩ => ⟨_, rfl, ?_⟩
        obtain ⟨hsz, hlt, hmcn, hmcw, hv⟩ := hJ
        have hai := hlt i hi
        have haij := hlt (i + j) hij64
        have hvi : E.w (a'.getD i 0) = S i := by
          rw [hv i hi]; have : ¬ done j i i := by unfold done; simp [hij]
          simp only [this, ↓reduceIte]
        have hvij : E.w (a'.getD (i + j) 0) = S (i + j) := by
          rw [hv (i + j) hij64]; have : ¬ done j i (i + j) := by unfold done; simp [hijj]
          simp only [this, ↓reduceIte]
        refine ⟨by rw [size_set, size_set, hsz], fun q hq => ?_, by omega, hmcw, fun q hq => ?_⟩
        · rw [getD_set, getD_set, size_set]
          split
          · omega
          · split
            · omega
            · have := hlt q hq; omega
        · rw [getD_set, getD_set, size_set]
          by_cases hq1 : q = i
          · subst hq1
            have hd : done j (q + 1) q := by unfold done; simp [hij]
            simp only [hsz, hi, and_self, ↓reduceIte, hd]
            rw [hw (by omega) (by omega), htl (by omega), ht (by omega) (by omega), hx (by omega) (by omega),
              hs hai, hvi, hvij, hmcw, PanZk.Zkvm.TransparentOpeningFe.eval_sll _ _ hj64, eval_srl _ _ hj64]
            simp only [stg, hij, ↓reduceIte]
          · by_cases hq2 : q = i + j
            · subst hq2
              have hd : done j (i + 1) (i + j) := by unfold done; simp only [hijj, ↓reduceIte]; omega
              simp only [hq1, false_and, ↓reduceIte, hsz, hij64, and_self, hd]
              rw [hy (by omega) (by omega), ht (by omega) (by omega), hx (by omega) (by omega), hs hai, hvi, hvij, hmcw,
                eval_srl _ _ hj64]
              simp only [stg, hijj, ↓reduceIte, Nat.add_sub_cancel]
            · simp only [hq1, hq2, false_and, ↓reduceIte]
              rw [hv q hq]
              simp only [done_step j m i q hok' hq hq1 (Or.inl hq2)]
      · refine tri_ret E _ fun n e ⟨hsz, hlt, hmcn, hmcw, hv⟩ => ⟨_, rfl, hsz, hlt, hmcn, hmcw, fun q hq => ?_⟩
        rw [hv q hq]
        by_cases hq1 : q = i
        · simp only [hdi q hq1 (by rw [hq1]; exact hij)]
        · simp only [done_step j m i q hok' hq hq1 (Or.inr hij)]
    · refine tri_ret E _ fun n e ⟨hsz, hlt, hmc, hmcw, hv⟩ => ⟨_, rfl, hsz, hlt, fun q hq => ?_⟩
      have hd : done j (List.range 64).length q := by unfold done; simp only [List.length_range]; split <;> omega
      rw [hv q hq, hsucc]
      simp only [hd, ↓reduceIte]
      rfl
  · refine tri_ret E _ fun n e ⟨hsz, hlt, hv⟩ => ⟨by simp [hsz], fun x hx => ?_, fun b hb u hu => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
      have := hlt q (by simpa [hsz] using hq)
      rwa [arr_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq] at this
    · rw [← arr_getD, hv b hb, show stL.length = 6 from rfl]
      exact trS_bit A b u hb hu

#assert_std_axioms eval_srl stgN_succ done_step tri_transpose64

/-! ## The 64 lane words of a limb -/

open PanZk.Zkvm.TransparentReplay (cellWord)

theorem srl1_eq (w : BitVec 64) : w >>> 1 = BitVec.ofNat 64 (w.toNat / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    Nat.mod_eq_of_lt (by have := w.isLt; omega)]

/-- **The lane words** of limb `l` (`E.w l`): each `u` of `us` read from cell `cbv + 3 u` and the
next, word `l`. -/
theorem tri_laneWords (E : Env) (R : Nat → Nat → Prop) (hR : Mono R) (one l base : Nat) (cbv : BitVec 64)
    (hone : ∀ n e, R n e → one < n ∧ E.w one = 1#64 ∧ l < n ∧ base < n ∧ E.w base = cbv + (E.w l >>> 1)) :
    ∀ us : List Nat, Tri E R (us.mapM fun u => do
        let c ← addC base (3 * u)
        let (x, y) ← SP.consRead one c
        SP.mux l y x)
      (fun ws n e => R n e ∧ ws.length = us.length ∧ (∀ x ∈ ws, x < n) ∧
        ∀ k (hk : k < us.length), E.w (ws.getD k 0) = cellWord E.heap (cbv + BitVec.ofNat 64 (3 * us[k])) (E.w l).toNat)
  | [] => tri_ret E [] fun _ _ h => ⟨h, rfl, fun _ hy => absurd hy List.not_mem_nil,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | u :: us => by
    rw [List.mapM_cons]
    let Fu : Nat → Prop := fun w => E.w w = cellWord E.heap (cbv + BitVec.ofNat 64 (3 * u)) (E.w l).toNat
    refine tri_bind E (R := fun w n e => R n e ∧ w < n ∧ Fu w) ?_ fun w => ?_
    · refine tri_bind E (tri_conseq E (TransparentOpeningField.tri_addC E R hR base (3 * u))
        (fun n e h => ⟨h, (hone n e h).2.2.2.1⟩) fun _ _ _ h => h) fun c => ?_
      refine tri_bind E (tri_consRead E _ one c) fun xy => ?_
      obtain ⟨x, y⟩ := xy
      try dsimp only
      refine tri_conseq E (tri_mux E _ l y x) (fun _ _ h => h) fun w n e ⟨⟨⟨hRn, hc, hcw⟩, hy, hn, hrd⟩, hn2, hw⟩ => ?_
      try dsimp only at hy hn hrd
      obtain ⟨h1, hw1, hl, hb, hbw⟩ := hone _ _ hRn
      obtain ⟨hx0, hy0⟩ := hrd (by omega) (by omega) (by rw [hw1]; rfl)
      refine ⟨hR _ _ _ _ (by omega) (Nat.le_refl _) hRn, by omega, ?_⟩
      show E.w w = cellWord E.heap (cbv + BitVec.ofNat 64 (3 * u)) (E.w l).toNat
      have haddr : E.w c = cbv + BitVec.ofNat 64 (3 * u) + BitVec.ofNat 64 ((E.w l).toNat / 2) := by
        rw [hcw, hbw, srl1_eq, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 _)]
      rw [hw (by omega) (by omega) (by omega), hx0, hy0, haddr]
      unfold cellWord
      rw [BitVec.getLsbD, Nat.testBit_zero]
      by_cases h2 : (E.w l).toNat % 2 = 1
      · simp [h2]
      · simp [h2, show (E.w l).toNat % 2 = 0 by omega]
    · have hm : Mono fun n e => R n e ∧ w < n ∧ Fu w := fun n e n' e' hn he ⟨h1, h2, h3⟩ =>
        ⟨hR n e n' e' hn he h1, by omega, h3⟩
      refine tri_bind E (tri_laneWords E _ hm one l base cbv (fun n e h => hone n e h.1) us) fun ws => ?_
      refine tri_ret E _ fun n e ⟨⟨hR', hw, hwv⟩, hl, hws, hk⟩ => ⟨hR', by simp [hl], fun y hy => ?_, fun k hk' => ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hw
        · exact hws y hy
      · cases k with
        | zero => exact hwv
        | succ k => exact hk k (by simp at hk'; omega)

#assert_std_axioms srl1_eq tri_laneWords

/-! ## The rows of the comb table -/

open Dsig.Crypto.RingSwitchSubfield (ofLimb0 sigma rsum cl)
open Dsig.Spine (packedRow extBit packBits packBits_testBit packBits_lt)
open Dsig.Piop.UniPoly (evalCoeffs)
open PanZk.Zkvm.TransparentOpeningFe (feAcc tri_carryIns tri_not tri_valBadC map_limbs limbs_length ofW_limbs
  ofW_getD)
open PanZk.Zkvm.TransparentOpeningField (tri_extAdd tri_addC tri_streamExt1 tri_pure_bind getD_mem mono_ext)

/-- Row `k` of the 64 field values in the cells `cb + 3 u`: the `GF2_64` word whose bit `u` is bit
`k` of value `u`, as a field value. -/
def combRow (heap : BitVec 64 → BitVec 64 × BitVec 64) (cb : BitVec 64) (k : Nat) : BinExt320 :=
  ofLimb0 (packedRow (fun u => advVal heap (cb + BitVec.ofNat 64 (3 * u))) k)

/-- Limb `l`'s 64 rows folded by `α`: `Σ_{b < 64} α^b row (64 l + b)`. -/
def sigH (heap : BitVec 64 → BitVec 64 × BitVec 64) (cb : BitVec 64) (α : BinExt320) (l : Nat) : BinExt320 :=
  evalCoeffs (cl 64 fun b => combRow heap cb (64 * l + b)) α

/-- The sum a lane passes on: the carried sum times `α^64`, plus its limb's fold. -/
def sigV (heap : BitVec 64 → BitVec 64 × BitVec 64) (cb : BitVec 64) (α acc : BinExt320) (l : Nat) : BinExt320 :=
  CommRingOps.add (CommRingOps.mul acc (Dsig.BinField.npow α 64)) (sigH heap cb α l)

/-- Bit `64 l + b` of a cell's field value is bit `b` of its word `l`. -/
theorem extBit_advVal (heap : BitVec 64 → BitVec 64 × BitVec 64) (a : BitVec 64) (l b : Nat) (hl : l < 5)
    (hb : b < 64) : extBit (advVal heap a) (64 * l + b) = (cellWord heap a l).getLsbD b := by
  have h1 : (64 * l + b) / 64 = l := by omega
  have h2 : (64 * l + b) % 64 = b := by omega
  unfold extBit advVal
  rw [h1, h2]
  obtain rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  all_goals
    show (Dsig.BinField.GF2_64.ofNat _).val.testBit b = _
    simp only [Dsig.BinField.GF2_64.ofNat, Nat.mod_eq_of_lt (BitVec.isLt _), BitVec.getLsbD]

/-- **A transposed row is a row of the comb table**: a word whose bit `u` is bit `b` of word `l`
of cell `cb + 3 u` is, as a field value, row `64 l + b`. -/
theorem ofWords_row (heap : BitVec 64 → BitVec 64 × BitVec 64) (cb w : BitVec 64) (l b : Nat) (hl : l < 5)
    (hb : b < 64) (hw : ∀ u < 64, w.getLsbD u = (cellWord heap (cb + BitVec.ofNat 64 (3 * u)) l).getLsbD b) :
    BinExt320.ofWords w.toNat 0 0 0 0 = combRow heap cb (64 * l + b) := by
  unfold combRow ofLimb0 BinExt320.ofWords
  apply Subtype.ext
  have hz : Dsig.BinField.GF2_64.ofNat 0 = CommRingOps.zero := rfl
  simp only [hz, List.cons.injEq, and_true]
  apply Dsig.BinField.GF2_64.ext
  apply Nat.eq_of_testBit_eq
  intro u
  show (w.toNat % 2 ^ 64).testBit u = (packBits 64 fun u => extBit (advVal heap (cb + BitVec.ofNat 64 (3 * u)))
    (64 * l + b)).testBit u
  rw [Nat.mod_eq_of_lt w.isLt, packBits_testBit]
  by_cases hu : u < 64
  · rw [extBit_advVal heap _ l b hl hb, ← hw u hu, decide_eq_true hu, Bool.true_and]
    rfl
  · rw [decide_eq_false hu, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))

theorem linVal_frob6 (x : Nat → BinExt320) (a : Nat) :
    linVal x 0 [(a, 6, (1 : BinExt320))] = Dsig.BinField.npow (x a) 64 := by
  show CommRingOps.add CommRingOps.zero (CommRingOps.mul CommRingOps.one (PanZk.Zkvm.BinExtRecursion.frob 6 (x a))) = _
  rw [LawfulCommRing.one_mul, LawfulCommRing.zero_add, PanZk.Zkvm.BinExtRecursion.frob_eq_npow]

/-- One Horner step: `h α + c 0` folds one more row in front. -/
theorem horner_step (c : Nat → BinExt320) (α h : BinExt320) (n : Nat)
    (hh : h = evalCoeffs (cl n fun k => c (k + 1)) α) :
    CommRingOps.add (CommRingOps.mul h α) (c 0) = evalCoeffs (cl (n + 1) c) α := by
  show _ = CommRingOps.add (c 0) (CommRingOps.mul α (evalCoeffs (cl n fun k => c (k + 1)) α))
  rw [← hh]
  field_alg

#assert_std_axioms extBit_advVal ofWords_row linVal_frob6 horner_step

/-! ## A lane of the sigma region -/

/-- The sigma region's program: `sigSrc`'s body (`sigSrc_eq`). -/
def sigProg (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) : SP Nat := do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const (BitVec.ofNat 64 rid)
  let l ← SP.arg0
  let accw ← (List.range 5).mapM fun k => SP.carryIn k
  let pFC ← SP.carryIn 5
  let alpha ← streamExt one fd.alpha
  let cb ← addC pFC (la.comb + 192 * (fd.K - 1))
  let lh ← SP.shr l 1
  let base ← SP.add cb lh
  let ws ← (List.range 64).mapM fun u => do
    let c ← addC base (3 * u)
    let (x, y) ← SP.consRead one c
    SP.mux l y x
  let rows ← transpose64 ws
  let mut h ← SP.extFromWords [rows.getD 63 0, z, z, z, z]
  for bb in (List.range 63).reverse do
    let m ← SP.extMul h alpha
    let rb ← SP.extFromWords [rows.getD bb 0, z, z, z, z]
    h ← SP.extAdd m rb
  let acc ← SP.extFromWords accw
  let a64 ← SP.extLinC 0 [(alpha, 6, 1)]
  let m ← SP.extMul acc a64
  let accn ← SP.extAdd m h
  let more ← SP.neZero l
  let fin ← SP.not more
  let sc ← addC pFC la.sig
  let bad0 ← valBad fin sc accn
  let bad ← SP.and bad0 fin
  SP.trapIf (if ck.sig then bad else z)
  let ln ← SP.subK l 1#64
  let accnw ← SP.extToWords accn
  let r ← SP.callNext more selfId ln z (accnw ++ [pFC])
  SP.mux more r one

theorem sigSrc_eq (rid : Nat) (fd : FdShape) (la : AdvLay) (ck : QpChecks) :
    sigSrc rid fd la ck = SP.regionC rid "binpcs_sigma" 1 6 (sigProg rid fd la ck) := rfl

/-- The comb table the lanes read: claim `K - 1`'s, from the codeword cell `E.w 7`. -/
def sigCb (E : Env) (fd : FdShape) (la : AdvLay) : BitVec 64 := E.w 7 + BitVec.ofNat 64 (la.comb + 192 * (fd.K - 1))

/-- **What a lane of the sigma region establishes**, its limb `E.w 0`, its codeword cell `E.w 7`:
the carried sum times `α^64` plus the limb's fold (`sigV`) goes to the lane of the limb below when
the limb is not `0`, and is the advice value at the codeword cell plus `la.sig` when it is. -/
def SigLane (E : Env) (rid : Nat) (fd : FdShape) (la : AdvLay) : Prop :=
  (E.w 0 ≠ 0#64 → Called E (BitVec.ofNat 64 rid) (E.w 0 - 1#64) 0#64
    (limbs (sigV E.heap (sigCb E fd la) (extW (heapStream E.heap 0#64) fd.alpha) (feAcc E) (E.w 0).toNat) ++
      [E.w 7])) ∧
  (E.w 0 = 0#64 → advVal E.heap (E.w 7 + BitVec.ofNat 64 la.sig) =
    sigV E.heap (sigCb E fd la) (extW (heapStream E.heap 0#64) fd.alpha) (feAcc E) (E.w 0).toNat)

theorem getLsbD_not0 (x : BitVec 64) : (~~~x).getLsbD 0 = !x.getLsbD 0 := by
  simp [BitVec.getLsbD_not]

theorem eval_srl1 (w : BitVec 64) : (PanZk.Zkvm.WordCompile.ShiftOp.srl 1).eval w = w >>> 1 :=
  eval_srl w 1 (by decide)

set_option maxHeartbeats 4000000 in
/-- **A lane of the sigma region** (`sigProg`), from its carried words (value ids `0..7`) and its
limb `l0` below `5`: `SigLane`. -/
theorem tri_sigProg (E : Env) (rid : Nat) (fd : FdShape) (la : AdvLay) (l0 : BitVec 64) (hl : l0.toNat < 5) :
    Tri E (fun n _ => 8 ≤ n ∧ E.w 0 = l0) (sigProg rid fd la {}) (fun _ _ _ => SigLane E rid fd la) := by
  let W := heapStream E.heap 0#64
  let cbv := sigCb E fd la
  let α := extW W fd.alpha
  unfold sigProg
  dsimp only
  refine tri_bind E (tri_const E _ 1#64) fun one => ?_
  refine tri_bind E (tri_const E _ 0#64) fun z => ?_
  refine tri_bind E (tri_const E _ (BitVec.ofNat 64 rid)) fun selfId => ?_
  let B : Nat → Nat → Prop := fun n _ => 8 ≤ n ∧ E.w 0 = l0 ∧ one < n ∧ E.w one = 1#64 ∧ z < n ∧ E.w z = 0#64 ∧
    selfId < n ∧ E.w selfId = BitVec.ofNat 64 rid
  have hB : Mono B := fun _ _ _ _ h _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨by omega, h2, by omega, h4, by omega, h6, by omega, h8⟩
  refine tri_conseq E (P := B) ?_ (fun n e ⟨⟨⟨⟨h8, h0⟩, h1, hw1⟩, h2, hw2⟩, h3, hw3⟩ =>
    ⟨by omega, h0, by omega, hw1, by omega, hw2, by omega, hw3⟩) fun _ _ _ h => h
  refine tri_pure_bind E ?_
  refine tri_bind E (tri_carryIns E B (List.range 5)) fun accw => ?_
  refine tri_pure_bind E ?_
  let B2 : Nat → Nat → Prop := fun n e => B n e ∧ accw = (List.range 5).map (2 + ·)
  have hB2 : Mono B2 := fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hB n e n' e' hn he h1, h2⟩
  refine tri_bind E (tri_streamExt1 E B2 hB2 one fd.alpha fun n e h => ⟨h.1.2.2.1, h.1.2.2.2.1⟩) fun alpha => ?_
  have hB3 := mono_ext hB2 alpha (E.x alpha = α)
  refine tri_bind E (tri_conseq E (tri_addC E _ hB3 7 (la.comb + 192 * (fd.K - 1)))
    (fun n e h => ⟨h, by have := h.1.1.1; omega⟩) fun _ _ _ h => h) fun cb => ?_
  refine tri_bind E (tri_shift E _ 0 _) fun lh => ?_
  refine tri_bind E (tri_add E _ cb lh) fun base => ?_
  let R : Nat → Nat → Prop := fun n e => (B2 n e ∧ alpha < e ∧ E.x alpha = α) ∧ base < n ∧
    E.w base = cbv + (E.w 0 >>> 1)
  have hR : Mono R := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hB3 n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := R) ?_ (fun n e ⟨⟨⟨hB3', hcb, hcbw⟩, hn1, hlh⟩, hn2, hbase⟩ => ⟨hB3 _ _ _ _ (by omega) (Nat.le_refl _) hB3',
    by omega, by
      have h8 := hB3'.1.1.1
      rw [hbase (by omega) (by omega), hlh (by omega), hcbw, eval_srl1]
      rfl⟩) fun _ _ _ h => h
  -- the lane words and their transpose
  refine tri_bind E (tri_laneWords E R hR one 0 base cbv (fun n e h => ⟨h.1.1.1.2.2.1, h.1.1.1.2.2.2.1,
    by have := h.1.1.1.1; omega, h.2.1, h.2.2⟩) (List.range 64)) fun ws => ?_
  let R2 : Nat → Nat → Prop := fun n e => R n e ∧ ∀ u < 64, E.w (ws.getD u 0) =
    cellWord E.heap (cbv + BitVec.ofNat 64 (3 * u)) l0.toNat
  have hR2 : Mono R2 := fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hR n e n' e' hn he h1, h2⟩
  refine tri_bind E (tri_conseq E (tri_frame E (tri_transpose64 E ws) R2 hR2)
    (fun n e ⟨hRn, hl', hws, hk⟩ => ⟨⟨by simpa using hl', hws⟩, hRn, fun u hu => by
      rw [hk u (by simpa using hu), List.getElem_range, hRn.1.1.1.2.1]⟩) fun _ _ _ h => h) fun rows => ?_
  let R3 : Nat → Nat → Prop := fun n e => R n e ∧ (∀ x ∈ rows, x < n) ∧ rows.length = 64 ∧
    ∀ b < 64, BinExt320.ofWords (E.w (rows.getD b 0)).toNat 0 0 0 0 = combRow E.heap cbv (64 * l0.toNat + b)
  have hR3 : Mono R3 := fun n e n' e' hn he ⟨h1, h2, h3, h4⟩ =>
    ⟨hR n e n' e' hn he h1, fun x hx => by have := h2 x hx; omega, h3, h4⟩
  refine tri_conseq E (P := R3) ?_ (fun n e ⟨⟨hrl, hrs, hbit⟩, hRn, hcw⟩ => ⟨hRn, hrs, hrl, fun b hb =>
    ofWords_row E.heap cbv _ _ b hl hb fun u hu => by rw [hbit b hb u hu, hcw u hu]⟩) fun _ _ _ h => h
  have hz0 : ∀ n e, R3 n e → E.w z = 0#64 := fun _ _ h => h.1.1.1.1.2.2.2.2.2.1
  have hrowx : ∀ n e, R3 n e → ∀ b < 64,
      ofW ([rows.getD b 0, z, z, z, z].map E.w) = combRow E.heap cbv (64 * l0.toNat + b) := fun n e h b hb => by
    simp only [List.map_cons, List.map_nil, ofW, List.getD_cons_zero, List.getD_cons_succ, hz0 n e h,
      BitVec.toNat_zero]
    exact h.2.2.2 b hb
  have hrows : ∀ n e, R3 n e → ∀ b < 64, ∀ x ∈ [rows.getD b 0, z, z, z, z], x < n := fun n e h b hb x hx => by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    have hz := h.1.1.1.1.2.2.2.2.1
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h.2.1 _ (getD_mem (by rw [h.2.2.1]; omega))
    all_goals exact hz
  -- the fold of the rows by `alpha`
  let rc : Nat → BinExt320 := fun b => combRow E.heap cbv (64 * l0.toNat + b)
  let I : Nat → Nat → Nat → Nat → Prop := fun i h n e => R3 n e ∧ h < e ∧
    E.x h = evalCoeffs (cl (i + 1) fun k => rc (63 - i + k)) α
  have hI : ∀ i h, Mono (I i h) := fun i h n e n' e' hn he ⟨h1, h2, h3⟩ =>
    ⟨hR3 n e n' e' hn he h1, by omega, h3⟩
  refine tri_bind E (tri_conseq E (tri_extFromWords E R3 _) (fun _ _ h => h)
    fun h n e ⟨hR3', he, hx⟩ => (⟨hR3 n h n e (Nat.le_refl _) (by omega) hR3', by omega, by
      rw [hx (hrows n h hR3' 63 (by decide)), hrowx n h hR3' 63 (by decide)]
      show _ = CommRingOps.add (rc 63) (CommRingOps.mul α CommRingOps.zero)
      rw [LawfulCommRing.mul_zero, LawfulCommRing.add_zero]⟩ : I 0 h n e)) fun h0 => ?_
  refine tri_bind E (tri_forIn E (List.range 63).reverse _ I ?_ h0) fun h => ?_
  · intro i hi h
    simp only [List.length_reverse, List.length_range] at hi
    simp only [List.getElem_reverse, List.getElem_range, List.length_range]
    refine tri_bind E (tri_extMul E _ _ _) fun m => ?_
    refine tri_bind E (tri_extFromWords E _ _) fun rb => ?_
    refine tri_bind E (tri_extAdd E _ _ _) fun h' => ?_
    refine tri_ret E _ fun n e ⟨⟨⟨⟨hR3', hh, hhx⟩, he1, hm⟩, he2, hrb⟩, he3, hx⟩ => ⟨_, rfl, ?_⟩
    have ha : alpha < m := by have := hR3'.1.1.2.1; omega
    refine ⟨hR3 n m n e (Nat.le_refl _) (by omega) hR3', by omega, ?_⟩
    rw [hx (by omega) (by omega), hm (by omega) ha, hrb (hrows n m hR3' _ (by omega)),
      hrowx n m hR3' _ (by omega), hhx, hR3'.1.1.2.2]
    have hc : evalCoeffs (cl (i + 1) fun k => rc (63 - i + k)) α =
        evalCoeffs (cl (i + 1) fun k => rc (63 - (i + 1) + (k + 1))) α :=
      congrArg (fun f => evalCoeffs (cl (i + 1) f) α) (funext fun k => congrArg rc (by omega))
    have e1 : rc (63 - (i + 1) + 0) = combRow E.heap cbv (64 * l0.toNat + (63 - 1 - i)) :=
      congrArg (fun b => combRow E.heap cbv (64 * l0.toNat + b)) (by omega)
    have h2 := horner_step (fun k => rc (63 - (i + 1) + k)) α _ (i + 1) hc
    rw [e1] at h2
    exact h2
  -- the lane's sum
  simp only [List.length_reverse, List.length_range]
  refine tri_bind E (tri_extFromWords E _ accw) fun acc => ?_
  refine tri_bind E (tri_extLinC E _ 0 _) fun a64 => ?_
  refine tri_bind E (tri_extMul E _ acc a64) fun m => ?_
  refine tri_bind E (tri_extAdd E _ m h) fun accn => ?_
  let V := sigV E.heap cbv α (feAcc E) (E.w 0).toNat
  let D : Nat → Nat → Prop := fun n e => R3 n e ∧ accn < e ∧ E.x accn = V
  have hD : Mono D := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hR3 n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := D) ?_ (fun n e ⟨⟨⟨⟨⟨hR3', hh, hhx⟩, he1, hacc⟩, he2, ha64⟩, he3, hm⟩, he4, haccn⟩ => ?_)
    fun _ _ _ h => h
  rotate_left
  · have hacw := hR3'.1.1.1.2
    have h8 := hR3'.1.1.1.1.1
    have ha : alpha < acc := by have := hR3'.1.1.2.1; omega
    refine ⟨hR3 n acc n e (Nat.le_refl _) (by omega) hR3', by omega, ?_⟩
    rw [haccn (by omega) (by omega), hm (by omega) (by omega), hacc (by rw [hacw]; simp; omega),
      ha64 (by simp; omega), linVal_frob6, hhx, hacw, List.map_map, hR3'.1.1.2.2]
    show CommRingOps.add (CommRingOps.mul _ _) _ = CommRingOps.add (CommRingOps.mul (feAcc E) _) (sigH E.heap cbv α _)
    rw [hR3'.1.1.1.1.2.1]
    simp only [Nat.sub_self, Nat.zero_add]
    rfl
  -- the last lane's check
  refine tri_bind E (tri_neZero E D 0) fun more => ?_
  let D2 : Nat → Nat → Prop := fun n e => D n e ∧ more < n ∧ E.w more = maskOf (decide (E.w 0 ≠ 0#64))
  have hD2 : Mono D2 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hD n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := D2) ?_ (fun n e ⟨hD', hn, hw⟩ =>
    ⟨hD more e n e (by omega) (Nat.le_refl _) hD', by omega, hw (by have := hD'.1.1.1.1.1.1; omega)⟩)
    fun _ _ _ h => h
  refine tri_bind E (tri_not E D2 more) fun fin => ?_
  let D3 : Nat → Nat → Prop := fun n e => D2 n e ∧ fin < n ∧ E.w fin = ~~~E.w more
  have hD3 : Mono D3 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hD2 n e n' e' hn he h1, by omega, h3⟩
  refine tri_conseq E (P := D3) ?_ (fun n e ⟨hD2', hn, hw⟩ =>
    ⟨hD2 fin e n e (by omega) (Nat.le_refl _) hD2', by omega, hw hD2'.2.1⟩) fun _ _ _ h => h
  refine tri_bind E (tri_conseq E (tri_addC E D3 hD3 7 la.sig) (fun n e h => ⟨h, by
    have := h.1.1.1.1.1.1.1.1; omega⟩) fun _ _ _ h => h) fun sc => ?_
  let D4 : Nat → Nat → Prop := fun n e => D3 n e ∧ sc < n ∧ E.w sc = E.w 7 + BitVec.ofNat 64 la.sig
  have hD4 : Mono D4 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hD3 n e n' e' hn he h1, by omega, h3⟩
  refine tri_bind E (tri_conseq E (tri_valBadC E D4 hD4 fin sc accn)
    (fun n e h => ⟨h, h.1.2.1, h.2.1, h.1.1.1.2.1⟩) fun _ _ _ h => h) fun bad0 => ?_
  refine tri_bind E (tri_and E _ bad0 fin) fun bad => ?_
  refine tri_bind E (tri_trapIf E _ bad) fun _ => ?_
  let Fin : Prop := E.w 0 = 0#64 → advVal E.heap (E.w 7 + BitVec.ofNat 64 la.sig) = V
  let G : Nat → Nat → Prop := fun n e => D3 n e ∧ Fin
  have hG : Mono G := fun n e n' e' hn he ⟨h1, h2⟩ => ⟨hD3 n e n' e' hn he h1, h2⟩
  refine tri_conseq E (P := G) ?_ (fun n e ⟨⟨⟨hD4', hb0, hval⟩, hn, hbw⟩, htr⟩ => ?_) fun _ _ _ h => h
  rotate_left
  · obtain ⟨hD3', hsc, hscw⟩ := hD4'
    refine ⟨hD3 bad e n e (by omega) (Nat.le_refl _) hD3', fun h0 => ?_⟩
    obtain ⟨⟨hD', hmo, hmow⟩, hfi, hfiw⟩ := hD3'
    have hfin : (E.w fin).getLsbD 0 = true := by
      rw [hfiw, hmow, getLsbD_not0, PanZk.Zkvm.TransparentReplay.maskOf_bit, h0]; rfl
    have hbad := htr (by omega)
    rw [hbw (by omega) (by omega), BitVec.getLsbD_and, hfin, Bool.and_true] at hbad
    rw [← hscw, hval hfin hbad, hD'.2.2]
  -- the call of the next lane
  let H1 : Nat → Nat → Nat → Prop := fun ln n e => G n e ∧ ln < n ∧ E.w ln = E.w 0 - 1#64
  refine tri_bind E (tri_bind E (Q := H1) (tri_const E G 1#64) fun c1 => tri_conseq E (tri_sub E _ 0 c1)
    (fun _ _ h => h) fun ln n e ⟨⟨hGc, hc1, hc1w⟩, hn, hw⟩ =>
      ⟨hG c1 e n e (by omega) (Nat.le_refl _) hGc, by omega, by
        rw [hw (by have := hGc.1.1.1.1.1.1.1.1; omega) (by omega), hc1w]⟩) fun ln => ?_
  let H0 : Nat → Nat → Prop := H1 ln
  have hH0 : Mono H0 := fun n e n' e' hn he ⟨h1, h2, h3⟩ => ⟨hG n e n' e' hn he h1, by omega, h3⟩
  refine tri_bind E (tri_extToWords E H0 accn) fun accnw => ?_
  let H : Nat → Nat → Prop := fun n e => H0 n e ∧ ∃ a, accnw = [a, a + 1, a + 2, a + 3, a + 4] ∧ a + 5 ≤ n ∧
    ∀ k < 5, E.w (a + k) = (limbs (E.x accn)).getD k 0#64
  have hH : Mono H := fun n e n' e' hn he ⟨h1, a, h2, h3, h4⟩ => ⟨hH0 n e n' e' hn he h1, a, h2, by omega, h4⟩
  refine tri_bind E (tri_conseq E (tri_calledNext E H hH more selfId ln z (accnw ++ [7]))
    (fun n e ⟨a, hHa, hacw, hn, hlim⟩ => ?_) fun _ _ _ h => h) fun _ => ?_
  · have hB' := hHa.1.1.1.1.1.1.1.1.1
    refine ⟨⟨hH0 a e n e (by omega) (Nat.le_refl _) hHa, a, hacw, by omega,
      hlim (hHa.1.1.1.1.2.1)⟩, by have := hHa.1.1.1.2.1; omega, by have := hB'.2.2.2.2.2.2.1; omega,
      by have := hHa.2.1; omega, by have := hB'.2.2.2.2.1; omega, fun i hi => ?_⟩
    rcases List.mem_append.mp hi with hi | hi
    · rw [hacw] at hi; simp at hi; omega
    · rw [List.mem_singleton.mp hi]; have := hB'.1; omega
  refine tri_conseq E (tri_grows E (SpGrows.grows_mux ..) _ (fun _ _ _ _ _ _ h => h : Mono fun _ _ => SigLane E rid fd la))
    (fun n e h => ?_) fun _ _ _ h => h
  obtain ⟨⟨⟨⟨hD3', hFin⟩, hln, hlnw⟩, a, hacw, _, hlim⟩, hcall⟩ := h
  obtain ⟨⟨hD', hmo, hmow⟩, hfi, hfiw⟩ := hD3'
  have hB' := hD'.1.1.1.1.1
  refine ⟨fun hne => ?_, hFin⟩
  have hmb : (E.w more).getLsbD 0 = true := by
    rw [hmow, PanZk.Zkvm.TransparentReplay.maskOf_bit]; exact decide_eq_true hne
  have hc := hcall hmb
  rw [hB'.2.2.2.2.2.2.2, hlnw, hB'.2.2.2.2.2.1, List.map_append, hacw, map_limbs E a _ hlim, hD'.2.2] at hc
  exact hc

#assert_std_axioms sigSrc_eq getLsbD_not0 tri_sigProg

/-! ## Along the chain -/

open Dsig.BinField (npow npow_add npow_succ')

/-- The lanes of limbs `0..n-1`: `Σ_{l < n} α^{64 l} sigH l`. -/
def sigSum (heap : BitVec 64 → BitVec 64 × BitVec 64) (cb : BitVec 64) (α : BinExt320) (n : Nat) : BinExt320 :=
  rsum n fun l => CommRingOps.mul (npow α (64 * l)) (sigH heap cb α l)

/-- What the lanes of limbs `l, l - 1, …, 0` make of the sum `acc` carried into lane `l`. -/
def sigAcc (heap : BitVec 64 → BitVec 64 × BitVec 64) (cb : BitVec 64) (α acc : BinExt320) (l : Nat) : BinExt320 :=
  CommRingOps.add (CommRingOps.mul acc (npow (npow α 64) (l + 1))) (sigSum heap cb α (l + 1))

theorem npow_mul64 (α : BinExt320) : ∀ l, npow α (64 * l) = npow (npow α 64) l
  | 0 => rfl
  | l + 1 => by rw [Nat.mul_succ, npow_add, npow_mul64 α l, npow_succ' (npow α 64) l]

theorem npow_one1 (x : BinExt320) : npow x 1 = x := LawfulCommRing.mul_one x

/-- The last lane's sum is what the lanes of limb `0` make of its carried sum. -/
theorem sigAcc_zero (heap : BitVec 64 → BitVec 64 × BitVec 64) (cb : BitVec 64) (α acc : BinExt320) :
    sigAcc heap cb α acc 0 = sigV heap cb α acc 0 := by
  unfold sigAcc sigV sigSum
  show CommRingOps.add (CommRingOps.mul acc (npow (npow α 64) 1))
    (CommRingOps.add CommRingOps.zero (CommRingOps.mul (npow α 0) (sigH heap cb α 0))) = _
  rw [npow_one1, show npow α 0 = CommRingOps.one from rfl]
  field_alg

/-- A lane of limb `l + 1` passes on what makes, through the lanes below it, its own result. -/
theorem sigAcc_step (heap : BitVec 64 → BitVec 64 × BitVec 64) (cb : BitVec 64) (α acc : BinExt320) (l : Nat) :
    sigAcc heap cb α (sigV heap cb α acc (l + 1)) l = sigAcc heap cb α acc (l + 1) := by
  unfold sigAcc sigV sigSum
  show _ = CommRingOps.add _ (CommRingOps.add (rsum (l + 1) _) (CommRingOps.mul (npow α (64 * (l + 1))) _))
  rw [npow_mul64 α (l + 1), npow_succ' (npow α 64) (l + 1)]
  field_alg

theorem toNat_sub_one (x : BitVec 64) (h : x ≠ 0#64) : (x - 1#64).toNat = x.toNat - 1 := by
  have h0 : x.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

#assert_std_axioms npow_mul64 npow_one1 sigAcc_zero sigAcc_step toNat_sub_one

attribute [local irreducible] SP.regionC

set_option maxHeartbeats 1000000 in
/-- **The sigma chain.** In a book whose sources with the id `rid` are the sigma region, a
status-`0` record of it whose limb is below `5` has the advice value at its codeword cell plus
`la.sig` equal to what the lanes of its limb and those below make of its carried sum (`sigAcc`),
on the comb table from its codeword cell plus `la.comb + 192 (K - 1)` and the coin at `fd.alpha`. -/
theorem sig_chain (b : SemBook) (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (rid : Nat) (fd : FdShape) (la : AdvLay)
    (hsrc : ∀ src ∈ b.srcs, BitVec.ofNat 64 src.regionId = BitVec.ofNat 64 rid → src = sigSrc rid fd la {}) :
    ∀ r : SRec, BookSem b heap sponge r → r.region = BitVec.ofNat 64 rid → r.status = 0#64 →
      r.arg0.toNat < 5 →
      advVal heap (r.carry.getD 5 0#64 + BitVec.ofNat 64 la.sig) =
        sigAcc heap (r.carry.getD 5 0#64 + BitVec.ofNat 64 (la.comb + 192 * (fd.K - 1)))
          (extW (heapStream heap 0#64) fd.alpha) (ofW r.carry) r.arg0.toNat := by
  refine region_ind b heap sponge rid "binpcs_sigma" 1 6 (sigProg rid fd la {})
    (fun src hs hid => (hsrc src hs hid).trans (sigSrc_eq _ _ _ _)) _ ?_
  intro r hreg hst hcl E hE1 hE2 hlog hder hIH htri ha0
  let Hin : Prop := ∀ i < 2 + 6, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64
  obtain ⟨_, _, _, ⟨hlane, hin⟩, -⟩ := htri (fun n _ => (8 ≤ n ∧ E.w 0 = r.arg0) ∧ Hin)
    (fun _ _ _ => SigLane E rid fd la ∧ Hin)
    (tri_frame E (tri_sigProg E rid fd la r.arg0 ha0) (fun _ _ => Hin) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨⟨Nat.le_refl _, hin 0 (by omega)⟩, hin⟩
  have h0 : E.w 0 = r.arg0 := hin 0 (by omega)
  have h7 : E.w 7 = r.carry.getD 5 0#64 := hin 7 (by omega)
  have hfa : feAcc E = ofW r.carry := ofW_getD _ _ fun k hk => by
    rw [hin (2 + k) (by omega), getD_append_ge _ _ _ _ (by simp)]
    simp
  have hcb : sigCb E fd la = r.carry.getD 5 0#64 + BitVec.ofNat 64 (la.comb + 192 * (fd.K - 1)) := by
    unfold sigCb; rw [h7]
  obtain ⟨hnext, hlast⟩ := hlane
  rw [hcb, hfa, h0, h7, hE1] at hnext hlast
  by_cases hz : r.arg0 = 0#64
  · rw [hlast hz, hz, show (0#64).toNat = 0 from rfl, sigAcc_zero]
  · obtain ⟨f, rep, hmem, hst0⟩ := hnext hz
    have hl1 := toNat_sub_one _ hz
    have hpos : r.arg0.toNat ≠ 0 := fun h' => hz (BitVec.eq_of_toNat_eq (by simpa using h'))
    have := hIH _ _ _ _ _ _ hmem rfl hst0 (by show (r.arg0 - 1#64).toNat < 5; omega)
    have hg : ∀ (X : BinExt320) (c : BitVec 64), (limbs X ++ [c]).getD 5 0#64 = c := fun X c => by
      rw [getD_append_ge _ _ _ _ (by rw [limbs_length]; exact Nat.le_refl _), limbs_length]; rfl
    simp only [hg, ofW_limbs] at this
    show _ = _
    rw [this]
    show sigAcc heap _ _ _ (r.arg0 - 1#64).toNat = _
    rw [hl1]
    obtain ⟨l, hl⟩ : ∃ l, r.arg0.toNat = l + 1 := ⟨r.arg0.toNat - 1, by omega⟩
    rw [hl, Nat.add_sub_cancel, sigAcc_step]

#assert_std_axioms sig_chain

/-! ## The model: the lanes' sum is `sigma` of the comb table's rows -/

theorem evalCoeffs_rsum (α : BinExt320) (n : Nat) (c : Nat → BinExt320) :
    evalCoeffs (cl n c) α = rsum n fun k => CommRingOps.mul (c k) (npow α k) :=
  Dsig.Spine.BinPcsVerifyEval.evalCoeffs_cl α n c

/-- **The lanes' sum is `sigma`**: the five limbs' folds weighted by `α^{64 l}` are the 320 rows
of the comb table evaluated at `α` (`rsum_blocks`, `evalCoeffs_cl`). -/
theorem sigSum_eq (heap : BitVec 64 → BitVec 64 × BitVec 64) (cb : BitVec 64) (α : BinExt320) :
    sigSum heap cb α 5 = sigma 320 (combRow heap cb) α := by
  unfold sigSum sigma sigH
  rw [evalCoeffs_rsum, show 320 = 64 * 5 from rfl, Dsig.Spine.BinPcsVerifyEval.rsum_blocks]
  refine Dsig.Spine.BinPcsVerifyEval.rsum_congr' 5 fun l _ => ?_
  rw [evalCoeffs_rsum, ← Dsig.Spine.BinPcsVerifyEval.rsum_mul']
  refine Dsig.Spine.BinPcsVerifyEval.rsum_congr' 64 fun b _ => ?_
  rw [npow_add]
  field_alg

/-- With the comb table's 64 cells the combined lanes, its rows' `sigma` is the model's
`sigmaOf` (`BinPcsVerify.sigmaOf_eq`). -/
theorem sigma_comb (heap : BitVec 64 → BitVec 64 × BitVec 64) (cb : BitVec 64) (pf : Dsig.Spine.BinPcsVerify.Proof)
    (K : Nat) (η α : BinExt320)
    (h : ∀ u < 64, advVal heap (cb + BitVec.ofNat 64 (3 * u)) =
      Dsig.Spine.combinedProverLane K (Dsig.Spine.BinPcsVerify.laneEvalsOf pf) η u) :
    sigma 320 (combRow heap cb) α = Dsig.Spine.BinPcsVerify.sigmaOf pf K η α := by
  rw [Dsig.Spine.BinPcsVerify.sigmaOf_eq]
  exact congrArg (fun f => sigma 320 f α) (funext fun k =>
    congrArg ofLimb0 (Dsig.Spine.BinPcsVerify.packedRow_congr _ _ k h))

#assert_std_axioms evalCoeffs_rsum sigSum_eq sigma_comb

/-! ## `sigma` from the derivation, given the comb table -/

open PanZk.Zkvm.TransparentOpening (openingPlan claimWord bindProg bindPairs stateWord rootWord openingBook)
open PanZk.Zkvm.TransparentEmit (Step Opening book bookChecked nRegions)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentOpeningSound (arenaProof coinsAt pfcOf advLay)
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

/-- The opening's source after its stage regions and five field regions is the sigma region. -/
theorem openingBook_sig (r : Row) (desc : List Nat) (o : Nat) :
    (openingBook r desc o).srcs[3 + 2 * r.folds.length + 5]? = some (sigSrc
      (o + 3 + 2 * r.folds.length + 5) (fdShape r (openingPlan r))
      ⟨2 ^ ((fcShape r (openingPlan r)).fv + (fcShape r (openingPlan r)).lir), (fdShape r (openingPlan r)).K⟩ {}) := by
  unfold openingBook
  show (List.set _ 0 _)[_]? = _
  rw [List.getElem?_set_ne (by omega)]
  unfold SemVmQueryPhase.vpBook
  simp only [show (openingPlan r).encoding = .merged from rfl]
  rw [List.getElem?_append_right (by
    rw [List.length_append, TransparentOpeningEntry.flatMap_two_length, List.length_zipIdx,
      TransparentOpeningEntry.qpStages_length]; simp)]
  rw [List.length_append, TransparentOpeningEntry.flatMap_two_length, List.length_zipIdx,
    TransparentOpeningEntry.qpStages_length]
  simp only [List.length_cons, List.length_nil,
    show 3 + 2 * r.folds.length + 5 - (0 + 1 + 1 + 1 + 2 * r.folds.length) = 5 by omega]
  rfl

/-- **The sigma region's first record, from the derivation**: its sources are `sigSrc` of the
opening's shape, and its record on limb `4`, the zero sum and the header's codeword cell derives
with status `0`. -/
theorem opening_sig (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    (∀ src ∈ (book steps calls op).srcs, BitVec.ofNat 64 src.regionId =
        BitVec.ofNat 64 (4 + nRegions steps + 3 + 2 * r.folds.length + 5) →
      src = sigSrc (4 + nRegions steps + 3 + 2 * r.folds.length + 5) (fdShape r (openingPlan r)) (advLay r) {}) ∧
    ∃ f ret fuel, BookSem (book steps calls op) heap (realSponge 12 0x1F)
      ⟨BitVec.ofNat 64 (4 + nRegions steps + 3 + 2 * r.folds.length + 5), 4#64, 0#64, f, ret, fuel, 0#64,
        [0#64, 0#64, 0#64, 0#64, 0#64, pfcOf r heap]⟩ := by
  obtain ⟨-, -, -, -, hsg, -, -⟩ := TransparentOpeningField.opening_fieldP steps calls op r desc rootPos claimOff hop
    hchk heap r0 hder hreg hsel hstatus
  refine ⟨fun src hs hid => ?_, hsg⟩
  obtain ⟨-, -, -, -, -, -, -, -, hoc, hsize, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc hsize
  obtain ⟨-, -, -, hids⟩ := TransparentOpeningEntry.openingChecked_facts _ _ _ _ hoc
  have hb := TransparentOpeningEntry.book_opening_at steps calls op (by rw [hop]; exact hids) (by rw [hop]; exact hsize)
  have e := openingBook_sig r desc (4 + nRegions steps)
  rw [List.getElem?_eq_some_iff] at e
  obtain ⟨hlt, e⟩ := e
  have := hb (3 + 2 * r.folds.length + 5) (by rw [hop]; exact hlt) src hs
    (by rw [show 4 + nRegions steps + (3 + 2 * r.folds.length + 5) = 4 + nRegions steps + 3 + 2 * r.folds.length + 5
      by omega]; exact hid)
  rw [this]
  simp only [hop]
  rw [e]
  rfl

/-- The coin `alpha` is the field value at the field shape's `alpha` word. -/
theorem coinsAt_alpha (r : Row) (W : Nat → BitVec 64) :
    (coinsAt r W).alpha = extW W (fdShape r (openingPlan r)).alpha := by
  refine TransparentOpeningField.extN_of W _ _ 5 fun m hm => ?_
  rw [TransparentOpeningField.coinPos_split, getD_prefix ((List.prefix_append _ _).trans
    ((List.prefix_append _ _).trans (List.prefix_append _ _))) _ (by simp; omega),
    getD_append_ge _ _ _ _ (by simp)]
  simp only [List.length_map, List.length_range, show 5 + m - 5 = m by omega]
  exact TransparentOpeningField.getD_e5 _ _ hm

/-- One claim's combined lane is its lane. -/
theorem combinedProverLane_one (L : Nat → Nat → BinExt320) (η : BinExt320) (u : Nat) :
    Dsig.Spine.combinedProverLane 1 L η u = L 0 u := by
  show CommRingOps.add (L 0 u) (CommRingOps.mul η CommRingOps.zero) = _
  rw [LawfulCommRing.mul_zero, LawfulCommRing.add_zero]

/-- **`sigma` from the derivation and the comb table**: when the claims region's comb table holds
the arena's lanes (`hcomb`), the advice cell the sum-check's end reads as `sigma` holds `sigmaOf`
of the arena's proof at the coins. The sigma region's first record derives with status `0`
(`opening_sig`); along its chain the advice is the five limbs' folds of the comb table's rows
(`sig_chain`), which is `sigma` of the rows (`sigSum_eq`), which is `sigmaOf` (`sigma_comb`).
Hypotheses as `TransparentOpeningEntry.opening_chain`'s, and `hcomb`. -/
theorem obligations_sigOfComb (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64)
    (hcomb : ∀ u < 64, advVal heap (pfcOf r heap + BitVec.ofNat 64 (advLay r).comb + BitVec.ofNat 64 (3 * u)) =
      Dsig.Spine.BinPcsVerify.laneEvalsOf (arenaProof r heap) 0 u) :
    advVal heap (pfcOf r heap + BitVec.ofNat 64 (advLay r).sig) =
      Dsig.Spine.BinPcsVerify.sigmaOf (arenaProof r heap) 1 (coinsAt r (heapStream heap 0#64)).eta
        (coinsAt r (heapStream heap 0#64)).alpha := by
  obtain ⟨-, -, -, -, -, -, -, -, hoc, -, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc
  dsimp only at hoc
  obtain ⟨-, -, -, hK1, -, -⟩ := TransparentOpeningField.openingChecked_field _ _ _ _ hoc
  have hK : (fdShape r (openingPlan r)).K = 1 := hK1
  obtain ⟨hsrc, f, ret, fuel, hrec⟩ := opening_sig steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg
    hsel hstatus
  have hchain := sig_chain _ heap _ _ _ _ hsrc _ hrec rfl rfl (by show (4#64 : BitVec 64).toNat < 5; decide)
  have h0 : ofW [0#64, 0#64, 0#64, 0#64, 0#64, pfcOf r heap] = CommRingOps.zero := by
    show BinExt320.ofWords 0 0 0 0 0 = CommRingOps.zero
    decide
  have hval : ([0#64, 0#64, 0#64, 0#64, 0#64, pfcOf r heap] : List (BitVec 64)).getD 5 0#64 = pfcOf r heap := rfl
  rw [hval, h0, hK, show (4#64 : BitVec 64).toNat = 4 from rfl] at hchain
  simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hchain
  rw [hchain, coinsAt_alpha]
  unfold sigAcc
  rw [LawfulCommRing.zero_mul, LawfulCommRing.zero_add, sigSum_eq]
  exact sigma_comb _ _ _ _ _ _ fun u hu => by rw [hcomb u hu, combinedProverLane_one]

#assert_std_axioms openingBook_sig opening_sig coinsAt_alpha combinedProverLane_one obligations_sigOfComb

/-- **The comb table from the derivation**: the claims region's lane `0` derives with status `0`
on the header's codeword cell (`TransparentOpeningField.opening_fieldP`), and with the opening's one
claim its run writes lane `u` of the arena's lane block to the cell `pFC + comb + 3 u`
(`TransparentOpeningField.tri_colsProg`). Hypotheses as `TransparentOpeningEntry.opening_chain`'s. -/
theorem obligations_comb (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    ∀ u < 64, advVal heap (pfcOf r heap + BitVec.ofNat 64 (advLay r).comb + BitVec.ofNat 64 (3 * u)) =
      Dsig.Spine.BinPcsVerify.laneEvalsOf (arenaProof r heap) 0 u := by
  obtain ⟨-, -, -, -, -, -, -, -, hoc, -, -⟩ := TransparentDuplex.bookChecked_facts steps calls op hchk
  rw [hop] at hoc
  dsimp only at hoc
  obtain ⟨-, -, -, hK1, -, -⟩ := TransparentOpeningField.openingChecked_field _ _ _ _ hoc
  have haddr : claimWord r + 5 * r.bitVars + 5 < 2 ^ 64 ∧ ∀ o ∈ (openingPlan r).offsets.lanes, o + 320 < 2 ^ 64 :=
    (TransparentOpeningField.openingChecked_field _ _ _ _ hoc).1
  have hK : (fdShape r (openingPlan r)).K = 1 := hK1
  obtain ⟨hsrc, -⟩ := TransparentOpeningEntry.opening_cols steps calls op r desc rootPos claimOff hop hchk heap r0
    hder hreg hsel hstatus
  obtain ⟨-, -, ⟨f, ret, fuel, hrec⟩, -⟩ := TransparentOpeningField.opening_fieldP steps calls op r desc rootPos
    claimOff hop hchk heap r0 hder hreg hsel hstatus
  obtain ⟨-, -, hsh, -⟩ := TransparentOpeningEntry.opening_chain steps calls op r desc rootPos claimOff hop hchk heap r0
    hder hreg hsel hstatus
  have hne : (openingPlan r).offsets.lanes ≠ [] := by
    intro h
    simp [TransparentOpening.shapeChecked, h] at hsh
  obtain ⟨hpp, hvv⟩ := TransparentOpeningField.fdShape_points r hne
  obtain ⟨o, os, hos⟩ := List.exists_cons_of_ne_nil hne
  have hL : (openingPlan r).offsets.lanes.headD 0 + 320 < 2 ^ 64 := by
    have := haddr.2 o (by rw [hos]; exact List.mem_cons_self)
    rw [hos]
    exact this
  obtain ⟨-, E, hE, -, -, -, htri⟩ := region_tri _ heap _ _ "binpcs_claims" 1 8 _ hsrc _ hrec rfl rfl
  let Hin : Prop := ∀ i < 2 + 8, E.w i = ([0#64, BitVec.ofNat 64 (fdShape r (openingPlan r)).K] ++
    [BitVec.ofNat 64 ((fdShape r (openingPlan r)).points.headD 0),
      BitVec.ofNat 64 ((fdShape r (openingPlan r)).lanes.headD 0), 1#64, 0#64, 0#64, 0#64, 0#64,
      pfcOf r heap]).getD i 0#64
  obtain ⟨_, _, _, ⟨⟨-, hcomb⟩, hin⟩, -⟩ := htri _ (fun _ _ _ => _ ∧ Hin)
    (tri_frame E (TransparentOpeningField.tri_colsProg E _ _ _ _ (claimWord r)
      ((openingPlan r).offsets.lanes.headD 0)
      (by have := haddr.1; show claimWord r + 5 * r.bitVars < 2 ^ 64; omega) (by omega) hpp hvv rfl)
      (fun _ _ => Hin) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨⟨⟨by rw [hin 2 (by omega), ← hpp]; rfl, by rw [hin 3 (by omega)]; rfl⟩, Nat.le_refl _⟩, hin⟩
  have h0 : E.w 0 = 0#64 := hin 0 (by omega)
  have h9 : E.w 9 = pfcOf r heap := hin 9 (by omega)
  have hc := hcomb hK h0
  rw [h9, hE] at hc
  intro u hu
  refine (hc u hu).trans ?_
  have hl : (arenaProof r heap).lanes = (openingPlan r).offsets.lanes.map fun o =>
      (List.range 64).map fun u => extW (heapStream heap 0#64) (o + 5 * u) := rfl
  unfold Dsig.Spine.BinPcsVerify.laneEvalsOf
  rw [hl, hos]
  simp [List.getD_eq_getElem?_getD, hu]

/-- **The open lemma `sig`, from the derivation**: the advice cell the sum-check's end reads as
`sigma` holds `sigmaOf` of the arena's proof at the coins (`obligations_sigOfComb` with the comb
table of `obligations_comb`). Hypotheses as `TransparentOpeningEntry.opening_chain`'s. -/
theorem obligations_sig (steps : List Step) (calls : List (Nat × Bool)) (op : Opening) (r : Row)
    (desc : List Nat) (rootPos claimOff : Nat)
    (hop : op = ⟨bindProg (bindPairs (TransparentEmit.drawnWords calls) rootPos claimOff r.bitVars
      (stateWord r) (rootWord r) (claimWord r)), openingBook r desc (4 + nRegions steps), openingPlan r, r⟩)
    (hchk : bookChecked steps calls op = true)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (r0 : SRec)
    (hder : BookSem (book steps calls op) heap (realSponge 12 0x1F) r0)
    (hreg : r0.region = 0#64) (hsel : r0.arg1 = 0#64) (hstatus : r0.status = 0#64) :
    advVal heap (pfcOf r heap + BitVec.ofNat 64 (advLay r).sig) =
      Dsig.Spine.BinPcsVerify.sigmaOf (arenaProof r heap) 1 (coinsAt r (heapStream heap 0#64)).eta
        (coinsAt r (heapStream heap 0#64)).alpha :=
  obligations_sigOfComb steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel hstatus
    (obligations_comb steps calls op r desc rootPos claimOff hop hchk heap r0 hder hreg hsel hstatus)

#assert_std_axioms obligations_comb obligations_sig

end PanZk.Zkvm.TransparentOpeningSig

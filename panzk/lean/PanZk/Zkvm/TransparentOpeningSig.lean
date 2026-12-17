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

end PanZk.Zkvm.TransparentOpeningSig

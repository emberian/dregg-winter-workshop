import Dsig.Verifier.BinPcsCCols

/-! # The compiled sort of the drawn fiber indices is `dedupSorted ∘ mergeSort`

`BinPcsVerify.queryPhase` sorts the drawn stage-`0` fiber indices with
`dedupSorted (qIdx.mergeSort (· ≤ ·))` (`v.sort_unstable(); v.dedup()`). The compiled verifier
(`BinPcsC.verifyBoundC`) runs `msortGo` on the drawn words (a merge sort that pushes its halves'
work, then the sorted words last), then `dedupGo` on those last words.

* `copyGo_model`, `mergeGo_model`: `copyGo` pushes the words it reads; `mergeGo` pushes
  `List.merge` of the two runs it reads.
* `msortGo_model`: `msortGo` pushes some words, then a sorted permutation of the words it reads;
  it pushes at most `n²` words for `n` words read.
* `dedupGo_model`: `dedupGo` pushes `dedupSorted` of the words it reads.
* **`sortQ_model`**: `msortGo` then `dedupGo` on its last words, as `verifyBoundC` runs them,
  push words `mid` and then exactly `dedupSorted ((qs.map UInt64.toNat).mergeSort (· ≤ ·))`, for
  any words `qs` (a sorted permutation is `mergeSort`'s, `List.Perm.eq_of_pairwise`). -/

namespace Dsig.Verifier.BinPcsCQuerySort

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add)
open Dsig.Spine.BinPcsVerify
open Dsig.Emit.Duplex (Permutation)

theorem ds_cons_cons (a b : Nat) (t : List Nat) :
    dedupSorted (a :: b :: t) = if a == b then dedupSorted (b :: t) else a :: dedupSorted (b :: t) := by
  rw [dedupSorted]

theorem ds_nil : dedupSorted [] = [] := by
  rw [dedupSorted]; intro _ _ _ h; simp at h

theorem ds_single (a : Nat) : dedupSorted [a] = [a] := by
  rw [dedupSorted]; intro _ _ _ h; simp at h

/-- The merge's comparison: `UInt64`'s order. -/
abbrev leW (a b : UInt64) : Bool := decide (a ≤ b)

/-- The list `L` lies on `ws` from `b`. -/
def Rd (ws : List UInt64) (b : Nat) (L : List UInt64) : Prop :=
  ∀ k < L.length, ws.getD (b + k) 0 = L.getD k 0

theorem Rd.cons {ws : List UInt64} {b : Nat} {x : UInt64} {L : List UInt64} (h : Rd ws b (x :: L)) :
    ws.getD b 0 = x ∧ Rd ws (b + 1) L := by
  refine ⟨by simpa using h 0 (by simp), fun k hk => ?_⟩
  have := h (k + 1) (by simp; omega)
  rw [show b + (k + 1) = b + 1 + k by omega] at this
  simpa using this

theorem Rd.append {ws : List UInt64} {b : Nat} {L : List UInt64} (h : Rd ws b L) (hb : b + L.length ≤ ws.length)
    (Y : List UInt64) : Rd (ws ++ Y) b L := by
  intro k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
  exact h k hk

theorem Rd.mid (A L Y : List UInt64) : Rd (A ++ L ++ Y) A.length L := by
  intro k hk
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hk, List.getD_eq_getElem?_getD]

theorem Rd.take {ws : List UInt64} {b : Nat} {L : List UInt64} (h : Rd ws b L) (m : Nat) : Rd ws b (L.take m) := by
  intro k hk
  simp only [List.length_take] at hk
  rw [h k (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]

theorem Rd.drop {ws : List UInt64} {b : Nat} {L : List UInt64} (h : Rd ws b L) (m : Nat) :
    Rd ws (b + m) (L.drop m) := by
  intro k hk
  simp only [List.length_drop] at hk
  rw [show b + m + k = b + (m + k) by omega, h (m + k) (by omega), List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem ofNat_sub {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) :
    UInt64.ofNat a - UInt64.ofNat b = UInt64.ofNat (a - b) := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [toNat_small ha, toNat_small (by omega)]; exact hb)),
    toNat_small ha, toNat_small (by omega), toNat_small (by omega)]

theorem ofNat_p1 (i : Nat) : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := ofNat_add i 1

theorem ofNat_div2 {n : Nat} (h : n < 2 ^ 64) : UInt64.ofNat n / 2 = UInt64.ofNat (n / 2) := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_div, toNat_small h, toNat_small (by omega)]; rfl

/-- The merge sort's count: its halves' and its own `n` stay within `n²`. -/
theorem sq_bound (n : Nat) (h : 1 < n) : n / 2 * (n / 2) + (n - n / 2) * (n - n / 2) + n ≤ n * n := by
  generalize ha : n / 2 = a
  generalize hb : n - a = b
  have hn : n = a + b := by omega
  have h1 : 1 ≤ a := by omega
  have h2 : a ≤ b := by omega
  subst hn
  have e : (a + b) * (a + b) = a * a + a * b + a * b + b * b := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]; omega
  have h3 : b ≤ a * b := Nat.le_mul_of_pos_left b h1
  have h4 : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
  omega

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

/-- **`copyGo` pushes the words it reads.** -/
theorem copyGo_model (t0 : Tok) (b : Nat) : ∀ (L : List UInt64) (i : Nat) (tk : Tok),
    Rd t0.ws (b + i) L → b + i + L.length < 2 ^ 64 →
    copyGo (H := W) t0 (UInt64.ofNat b) (UInt64.ofNat i) (UInt64.ofNat L.length) tk =
      { tk with ws := tk.ws ++ L }
  | [], i, tk, _, _ => by
    rw [copyGo]; simp
  | x :: L, i, tk, hr, hb => by
    simp only [List.length_cons] at hb ⊢
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := L.length) (by omega)
    obtain ⟨hx, hr'⟩ := hr.cons
    rw [copyGo]
    simp only [hp, ↓reduceDIte]
    rw [hsub, ofNat_p1, m_pushW, m_getW, ofNat_add, toNat_small (by omega), hx,
      copyGo_model t0 b L (i + 1) _ (by rw [← Nat.add_assoc]; exact hr') (by omega)]
    simp

/-- **`mergeGo` pushes `List.merge` of the two runs it reads.** -/
theorem mergeGo_model (t0 : Tok) : ∀ (A B : List UInt64) (i j : Nat) (tk : Tok),
    Rd t0.ws i A → Rd t0.ws j B → i + A.length < 2 ^ 64 → j + B.length < 2 ^ 64 →
    mergeGo (H := W) t0 (UInt64.ofNat i) (UInt64.ofNat A.length) (UInt64.ofNat j) (UInt64.ofNat B.length) tk =
      { tk with ws := tk.ws ++ A.merge B leW }
  | [], B, i, j, tk, _, hB, _, hj => by
    rw [mergeGo]
    have h0 : ¬ (0 : UInt64) < UInt64.ofNat 0 := by decide
    simp only [List.length_nil, h0, ↓reduceDIte]
    rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, copyGo_model words pf claims t0 j B 0 tk (by simpa using hB) (by omega)]
    simp
  | a :: A, [], i, j, tk, hA, _, hi, _ => by
    rw [mergeGo]
    simp only [List.length_cons, List.length_nil] at hi ⊢
    obtain ⟨hp, _⟩ := toNat_ofNat_succ_pred (n := A.length) (by omega)
    have h0 : ¬ (0 : UInt64) < UInt64.ofNat 0 := by decide
    simp only [hp, h0, ↓reduceDIte]
    rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl,
      show A.length + 1 = (a :: A).length from rfl,
      copyGo_model words pf claims t0 i (a :: A) 0 tk (by simpa using hA) (by simp; omega)]
    simp
  | a :: A, b :: B, i, j, tk, hA, hB, hi, hj => by
    rw [mergeGo]
    simp only [List.length_cons] at hi hj ⊢
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := A.length) (by omega)
    obtain ⟨hp', hsub'⟩ := toNat_ofNat_succ_pred (n := B.length) (by omega)
    obtain ⟨ha, hA'⟩ := hA.cons
    obtain ⟨hb, hB'⟩ := hB.cons
    simp only [hp, hp', ↓reduceDIte]
    rw [m_getW, m_getW, toNat_small (by omega), toNat_small (by omega), ha, hb]
    by_cases hab : a ≤ b
    · simp only [hab, ↓reduceIte]
      rw [hsub, ofNat_p1, m_pushW,
        show B.length + 1 = (b :: B).length from rfl,
        mergeGo_model t0 A (b :: B) (i + 1) j _ hA' hB (by omega) (by simp; omega),
        List.cons_merge_cons_pos _ _ _ (by simpa using hab)]
      simp
    · simp only [hab, ↓reduceIte]
      rw [hsub', ofNat_p1, m_pushW,
        show A.length + 1 = (a :: A).length from rfl,
        mergeGo_model t0 (a :: A) B i (j + 1) _ hA hB' (by simp; omega) (by omega),
        List.cons_merge_cons_neg _ _ _ (by simpa using hab)]
      simp
termination_by A B => A.length + B.length

/-- **`msortGo` sorts**: from `n` words `qs` on the word list from `src`, it pushes words `mid`,
then a permutation `S` of `qs` that is increasing; `mid` and `S` together are at most `n²`
words. -/
theorem msortGo_model : ∀ (n src : Nat) (qs : List UInt64) (tk : Tok), qs.length = n →
    Rd tk.ws src qs → src + n ≤ tk.ws.length → tk.ws.length + n * n < 2 ^ 64 →
    ∃ mid S : List UInt64,
      msortGo (H := W) (UInt64.ofNat src) (UInt64.ofNat n) tk = { tk with ws := tk.ws ++ (mid ++ S) } ∧
      S.Perm qs ∧ S.Pairwise (fun a b => leW a b) ∧ mid.length + n ≤ n * n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro src qs tk hlen hr hsrc hroom
  by_cases h1 : 1 < n
  · have hn64 : n < 2 ^ 64 := by
      have : n ≤ n * n := Nat.le_mul_self n
      omega
    have hc : (1 : UInt64) < UInt64.ofNat n := UInt64.lt_iff_toNat_lt.2 (by rw [toNat_small hn64]; exact h1)
    rw [msortGo]
    simp only [hc, ↓reduceDIte]
    rw [ofNat_div2 hn64]
    have hsq := sq_bound n h1
    have hhalf : n / 2 * (n / 2) ≤ n * n := Nat.mul_le_mul (Nat.div_le_self n 2) (Nat.div_le_self n 2)
    obtain ⟨mid1, S1, e1, p1, s1, l1⟩ := ih (n / 2) (by omega) src (qs.take (n / 2)) tk
      (by simp; omega) (hr.take _) (by omega) (by omega)
    have hS1 : S1.length = n / 2 := by rw [p1.length_eq]; simp; omega
    rw [e1, m_lenW]
    simp only [List.length_append]
    rw [ofNat_sub (a := n) (b := n / 2) hn64 (Nat.div_le_self n 2), ofNat_add,
      ofNat_sub (a := tk.ws.length + (mid1.length + S1.length)) (b := n / 2) (by omega) (by omega)]
    obtain ⟨mid2, S2, e2, p2, s2, l2⟩ := ih (n - n / 2) (by omega) (src + n / 2) (qs.drop (n / 2))
      { tk with ws := tk.ws ++ (mid1 ++ S1) } (by simp; omega)
      (Rd.append (hr.drop _) (by simp; omega) _) (by simp; omega) (by simp; omega)
    have hS2 : S2.length = n - n / 2 := by rw [p2.length_eq]; simp; omega
    rw [e2, m_lenW]
    simp only [List.length_append]
    rw [ofNat_sub (by omega) (by omega)]
    rw [show tk.ws.length + (mid1.length + S1.length) + (mid2.length + S2.length) - (n - n / 2) =
        tk.ws.length + (mid1.length + S1.length) + mid2.length by omega,
      show tk.ws.length + (mid1.length + S1.length) - n / 2 = tk.ws.length + mid1.length by omega,
      ← hS2, ← hS1]
    rw [mergeGo_model words pf claims _ S1 S2 _ _ _
      (by
        have := Rd.mid (tk.ws ++ mid1) S1 (mid2 ++ S2)
        simp only [List.length_append, List.append_assoc] at this ⊢
        exact this)
      (by
        have := Rd.mid (tk.ws ++ (mid1 ++ S1) ++ mid2) S2 []
        simp only [List.length_append, List.append_assoc, List.append_nil, Nat.add_assoc] at this ⊢
        exact this)
      (by omega) (by omega)]
    refine ⟨mid1 ++ S1 ++ mid2 ++ S2, S1.merge S2 leW, by simp, ?_, ?_, ?_⟩
    · refine (List.merge_perm_append leW).trans ?_
      rw [← List.take_append_drop (n / 2) qs]
      exact p1.append p2
    · exact List.pairwise_merge (fun a b c h h' => by simp only [leW, decide_eq_true_eq] at *; exact UInt64.le_trans h h')
        (fun a b => by simp only [leW, Bool.or_eq_true, decide_eq_true_eq]; exact UInt64.le_total a b) S1 S2 s1 s2
    · simp only [List.length_append]; omega
  · have hn : n = 0 ∨ n = 1 := by omega
    have hc : ¬ (1 : UInt64) < UInt64.ofNat n := by
      rcases hn with rfl | rfl <;> decide
    rw [msortGo]
    simp only [hc, ↓reduceDIte]
    rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, ← hlen,
      copyGo_model words pf claims tk src qs 0 tk (by simpa using hr) (by omega)]
    refine ⟨[], qs, by simp, List.Perm.refl _, ?_, ?_⟩
    · rcases hn with rfl | rfl
      · rw [List.length_eq_zero_iff.1 hlen]; exact List.Pairwise.nil
      · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hlen; exact List.pairwise_singleton _ x
    · simp only [List.length_nil, hlen]; rcases hn with rfl | rfl <;> omega

/-- **`dedupGo` pushes `dedupSorted` of the words it reads.** -/
theorem dedupGo_model (t0 : Tok) (b : Nat) : ∀ (S : List UInt64) (i : Nat) (tk : Tok),
    Rd t0.ws (b + i) S → b + i + S.length + 1 < 2 ^ 64 →
    dedupGo (H := W) t0 (UInt64.ofNat b) (UInt64.ofNat i) (UInt64.ofNat S.length) tk =
      { tk with ws := tk.ws ++ (dedupSorted (S.map UInt64.toNat)).map UInt64.ofNat }
  | [], i, tk, _, _ => by
    rw [dedupGo]; simp [ds_nil]
  | [a], i, tk, hr, hb => by
    obtain ⟨ha, _⟩ := hr.cons
    rw [dedupGo]
    simp only [List.length_cons, List.length_nil, Nat.zero_add]
    have h1 : (0 : UInt64) < UInt64.ofNat 1 := by decide
    simp only [h1, ↓reduceDIte, show (UInt64.ofNat 1 == 1) = true by decide, Bool.true_or, ↓reduceIte]
    rw [m_pushW, m_getW, ofNat_add, toNat_small (by omega), ha, show UInt64.ofNat 1 - 1 = UInt64.ofNat 0 by decide,
      ofNat_p1, dedupGo]
    simp [ds_single]
  | a :: c :: S, i, tk, hr, hb => by
    simp only [List.length_cons] at hb ⊢
    obtain ⟨ha, hr'⟩ := hr.cons
    obtain ⟨hc, _⟩ := hr'.cons
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := S.length + 1) (by omega)
    have hne : (UInt64.ofNat (S.length + 1 + 1) == 1) = false := by
      rw [beq_eq_false_iff_ne]; intro e
      have := congrArg UInt64.toNat e
      rw [toNat_small (by omega)] at this; simp at this
    rw [dedupGo]
    simp only [hp, ↓reduceDIte, hne, Bool.false_or]
    rw [m_getW, m_getW, ofNat_add, toNat_small (by omega), ofNat_p1 (b + i), toNat_small (by omega), ha,
      hc, hsub, ofNat_p1 i,
      show S.length + 1 = (c :: S).length from rfl]
    have ih := dedupGo_model t0 b (c :: S) (i + 1)
    simp only [List.map_cons, ds_cons_cons]
    by_cases hac : a = c
    · subst hac
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rw [ih tk (by rw [← Nat.add_assoc]; exact hr') (by simp; omega)]
      simp
    · have h1 : (a != c) = true := by simpa using hac
      have h2 : (a.toNat == c.toNat) = false := by
        rw [beq_eq_false_iff_ne]; intro e; exact hac (UInt64.toNat_inj.1 e)
      simp only [h1, ↓reduceIte, h2, Bool.false_eq_true]
      rw [m_pushW, ih _ (by rw [← Nat.add_assoc]; exact hr') (by simp; omega)]
      simp

omit [Permutation] in
/-- An increasing permutation of the words `qs` is `mergeSort`'s. -/
theorem sorted_eq_mergeSort (qs S : List UInt64) (p : S.Perm qs) (s : S.Pairwise (fun a b => leW a b)) :
    S = ((qs.map UInt64.toNat).mergeSort (· ≤ ·)).map UInt64.ofNat := by
  have h : S.map UInt64.toNat = (qs.map UInt64.toNat).mergeSort (· ≤ ·) := by
    apply List.Perm.eq_of_pairwise (le := fun a b : Nat => decide (a ≤ b))
    · intro a b _ _ h1 h2; simp only [decide_eq_true_eq] at h1 h2; omega
    · exact List.pairwise_map.2 (s.imp fun h => by
        simp only [leW, decide_eq_true_eq] at h ⊢; exact UInt64.le_iff_toNat_le.1 h)
    · exact List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
    · exact (p.map _).trans (List.mergeSort_perm _ _).symm
  rw [← h, List.map_map]
  conv => lhs; rw [← List.map_id S]
  apply List.map_congr_left
  intro x _; simp

/-- The model's sorted queries of the words `qs`. -/
abbrev sortedQ (qs : List UInt64) : List Nat := dedupSorted ((qs.map UInt64.toNat).mergeSort (· ≤ ·))

/-- **The compiled sort of the drawn fiber indices is the model's**: on the words `qs` of the word
list from `pre.length`, `msortGo` pushes words `mid` (at most `|qs|²`; its last `|qs|` words the
sorted ones), and `dedupGo` on its last `|qs|` words then pushes exactly
`dedupSorted (mergeSort …)` of `qs`: as `verifyBoundC` runs them, with the result from word
`lenW` after `msortGo`. -/
theorem sortQ_model (tk : Tok) (pre qs X : List UInt64) (hws : tk.ws = pre ++ qs ++ X)
    (hroom : tk.ws.length + qs.length * qs.length < 2 ^ 63) :
    ∃ mid : List UInt64,
      msortGo (H := W) (UInt64.ofNat pre.length) (UInt64.ofNat qs.length) tk = { tk with ws := tk.ws ++ mid } ∧
      mid.length ≤ qs.length * qs.length ∧
      dedupGo (H := W) { tk with ws := tk.ws ++ mid }
          (UInt64.ofNat (tk.ws.length + mid.length) - UInt64.ofNat qs.length) 0 (UInt64.ofNat qs.length)
          { tk with ws := tk.ws ++ mid } =
        { tk with ws := tk.ws ++ mid ++ (sortedQ qs).map UInt64.ofNat } := by
  have hr : Rd tk.ws pre.length qs := by rw [hws]; exact Rd.mid pre qs X
  obtain ⟨m, S, e, p, s, l⟩ := msortGo_model words pf claims qs.length pre.length qs tk rfl hr
    (by rw [hws]; simp only [List.length_append]; omega) (by omega)
  have hS : S.length = qs.length := p.length_eq
  refine ⟨m ++ S, by rw [e], by simp only [List.length_append]; omega, ?_⟩
  simp only [List.length_append]
  rw [ofNat_sub (by omega) (by omega),
    show tk.ws.length + (m.length + S.length) - qs.length = tk.ws.length + m.length by omega,
    show (0 : UInt64) = UInt64.ofNat 0 from rfl, ← hS,
    dedupGo_model words pf claims _ (tk.ws.length + m.length) S 0 _
      (by
        have := Rd.mid (tk.ws ++ m) S []
        simp only [List.length_append, List.append_nil, List.append_assoc, Nat.add_zero] at this ⊢
        exact this)
      (by omega),
    sorted_eq_mergeSort qs S p s, List.map_map]
  have hid : ((qs.map UInt64.toNat).mergeSort (· ≤ ·)).map (UInt64.toNat ∘ UInt64.ofNat) =
      (qs.map UInt64.toNat).mergeSort (· ≤ ·) := by
    conv => rhs; rw [← List.map_id ((qs.map UInt64.toNat).mergeSort (· ≤ ·))]
    apply List.map_congr_left
    intro x hx
    rw [List.mem_mergeSort, List.mem_map] at hx
    obtain ⟨q, _, rfl⟩ := hx
    simp
  rw [hid]

#assert_std_axioms copyGo_model mergeGo_model msortGo_model dedupGo_model sorted_eq_mergeSort sortQ_model

end Dsig.Verifier.BinPcsCQuerySort

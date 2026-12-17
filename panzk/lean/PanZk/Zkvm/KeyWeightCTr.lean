import PanZk.Zkvm.KeyWeightCLink

/-! # Transcript and squeeze schedules of the compiled key weight

The compiled lift widths (`trLiftWidth`, `sqLiftWidth`), `fresh`,
`trTarget`, `trWeight` and `sqWeight` of `Dsig.Sheetpan.KeyWeightC` are
`KeyWeight`'s of the decoded schedules (`decTranscript`, `decSqueeze`) at
the vectors of coordinates they read, for schedules whose records meet
`TrSmall`.
-/

namespace PanZk.Zkvm.KeyWeightCSound

open Dsig.Sheetpan.KeyWeightC
open PanZk.Zkvm.KeyWeight (Transcript Squeeze Layout sumMap prodMap)
open PanZk.Zkvm.LineFold (E)

set_option autoImplicit false

/-- The bounds the schedule equalities need: every count, offset, stride
    and length of the transcript and squeeze records below `2^28`. -/
structure TrSmall (w : UInt64 → UInt64) : Prop where
  tCalls : (w 24).toNat < 2 ^ 28
  pads : ∀ r ∈ (decTranscript w).padRuns, r.pStart < 2 ^ 28 ∧ r.pStride < 2 ^ 28 ∧ r.count < 2 ^ 28 ∧
    r.kWords < 2 ^ 28
  consts : ∀ c ∈ (decTranscript w).constRuns, c.1 < 2 ^ 28 ∧ c.2.length < 2 ^ 28
  tableBase : (w 31).toNat < 2 ^ 28
  entries : ∀ t, (decTranscript w).table = some t → ∀ e ∈ t.entries, e.wordOffset < 2 ^ 28 ∧
    e.wordLen < 2 ^ 28 ∧ ∀ o ∈ e.occurrences, o.1 < 2 ^ 28 ∧ o.2.1 < 2 ^ 28 ∧ o.2.2 < 2 ^ 28
  spans : ∀ s ∈ (decTranscript w).spans, s.offset < 2 ^ 28 ∧ s.base < 2 ^ 28 ∧ s.stride < 2 ^ 28 ∧
    s.count < 2 ^ 28 ∧ s.streamStride < 2 ^ 28 ∧ s.elems < 2 ^ 28
  runs : ∀ r ∈ (decSqueeze w).runs, r.pStart < 2 ^ 28 ∧ r.pStride < 2 ^ 28 ∧ r.count < 2 ^ 28 ∧
    r.used < 2 ^ 28 ∧ r.offset < 2 ^ 28
  runsLen : (w 39).toNat < 2 ^ 8
  dsts : ∀ d ∈ (decSqueeze w).spans, d.offset < 2 ^ 28 ∧ d.stride < 2 ^ 28 ∧ d.base < 2 ^ 28 ∧
    d.strideWords < 2 ^ 28 ∧ d.count < 2 ^ 28 ∧ d.elemWords < 2 ^ 28

/-! ## Bit lengths and maxima -/

theorem bitsOf_loop (n : UInt64) (i : Nat) (hi : i ≤ 64) :
    ((List.range i).foldl (fun acc k => if n >>> UInt64.ofNat k != 0 then UInt64.ofNat k + 1 else acc)
      (0 : UInt64)).toNat = min i (KeyWeight.bitsOf n.toNat) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hik : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
    have hsh : (n >>> UInt64.ofNat i).toNat = n.toNat / 2 ^ i := by
      rw [UInt64.toNat_shiftRight, hik, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    have hb : (n >>> UInt64.ofNat i != 0) = decide (2 ^ i ≤ n.toNat) := by
      have : (n >>> UInt64.ofNat i = 0) ↔ ¬ 2 ^ i ≤ n.toNat := by
        rw [← UInt64.toNat_inj, hsh, UInt64.toNat_zero, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]; omega
      by_cases h : 2 ^ i ≤ n.toNat <;> simp_all
    rw [hb]
    unfold KeyWeight.bitsOf
    by_cases h : 2 ^ i ≤ n.toNat
    · have hn0 : n.toNat ≠ 0 := by have := Nat.two_pow_pos i; omega
      have := (Nat.le_log2 hn0).2 h
      simp only [h, decide_true, ite_true, hn0, ite_false]
      rw [add_toNat (by rw [hik]; show i + 1 < 2 ^ 64; omega), hik]; simp; omega
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      rw [ih (by omega)]
      unfold KeyWeight.bitsOf
      split
      · simp
      · rename_i hn0
        have := (Nat.log2_lt hn0).2 (by omega : n.toNat < 2 ^ i)
        omega

theorem bitsOf_eq (n : UInt64) : (bitsOf n).toNat = KeyWeight.bitsOf n.toNat := by
  unfold bitsOf
  rw [loop_eq, show (64 : UInt64).toNat = 64 from rfl, bitsOf_loop n 64 (by omega)]
  unfold KeyWeight.bitsOf
  split
  · simp
  · rename_i hn0
    have := (Nat.log2_lt hn0).2 n.toNat_lt
    omega

theorem foldl_max (xs : List Nat) (a : Nat) : xs.foldl max a = max a (xs.foldr max 0) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.foldr_cons]; omega

theorem foldr_max_append (xs ys : List Nat) :
    (xs ++ ys).foldr max 0 = max (xs.foldr max 0) (ys.foldr max 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih]; omega

/-- A compiled running maximum is the maximum of the values it reads. -/
theorem loop_max (n : UInt64) (g : UInt64 → UInt64) (G : Nat → Nat) (init : UInt64)
    (h : ∀ k < n.toNat, (g (UInt64.ofNat k)).toNat = G k) :
    (loop n (fun m j => max m (g j)) 0 init).toNat = max init.toNat (((List.range n.toNat).map G).foldr max 0) := by
  rw [loop_eq, ← foldl_max]
  have : ∀ (xs : List Nat) (a : UInt64), (∀ k ∈ xs, (g (UInt64.ofNat k)).toNat = G k) →
      (xs.foldl (fun m k => max m (g (UInt64.ofNat k))) a).toNat = (xs.map G).foldl max a.toNat := by
    intro xs
    induction xs with
    | nil => intro a _; rfl
    | cons x xs ih =>
      intro a hx
      rw [List.foldl_cons, ih _ (fun k hk => hx k (List.mem_cons_of_mem _ hk)), List.map_cons, List.foldl_cons,
        max_toNat, hx x (List.mem_cons_self ..)]
  exact this _ _ fun k hk => h k (List.mem_range.1 hk)

/-! ## Lift widths -/

section widths

variable {env : Env}

theorem mul_toNat {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

theorem lt28_mul {a b : Nat} (ha : a < 2 ^ 28) (hb : b < 2 ^ 28) : a * b < 2 ^ 56 := by
  have := Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by omega : 0 < 2 ^ 28); omega

/-- A compiled running maximum over two nested loops. -/
theorem loop_max2 (n : UInt64) (c : UInt64 → UInt64) (g : UInt64 → UInt64 → UInt64) (G : Nat → Nat → Nat)
    (h : ∀ j < n.toNat, ∀ k < (c (UInt64.ofNat j)).toNat, (g (UInt64.ofNat j) (UInt64.ofNat k)).toNat = G j k) :
    (loop n (fun m j => loop (c j) (fun m k => max m (g j k)) 0 m) 0 0).toNat =
      ((List.range n.toNat).flatMap fun j => (List.range (c (UInt64.ofNat j)).toNat).map (G j)).foldr max 0 := by
  rw [loop_eq]
  have : ∀ (xs : List Nat) (a : UInt64), (∀ j ∈ xs, j < n.toNat) →
      (xs.foldl (fun m j => loop (c (UInt64.ofNat j)) (fun m k => max m (g (UInt64.ofNat j) k)) 0 m) a).toNat =
        max a.toNat ((xs.flatMap fun j => (List.range (c (UInt64.ofNat j)).toNat).map (G j)).foldr max 0) := by
    intro xs
    induction xs with
    | nil => intro a _; simp
    | cons x xs ih =>
      intro a hx
      rw [List.foldl_cons, ih _ (fun j hj => hx j (List.mem_cons_of_mem _ hj)),
        loop_max _ _ (G x) _ (fun k hk => h x (hx x (List.mem_cons_self ..)) k hk), List.flatMap_cons,
        foldr_max_append]
      omega
  rw [this _ _ (fun j hj => List.mem_range.1 hj)]
  simp

theorem trLiftWidth_eq (hs : TrSmall env.w) :
    (trLiftWidth (Model env)).toNat = (decTranscript env.w).liftWidth := by
  unfold trLiftWidth Transcript.liftWidth
  simp only [rd_eq]
  rw [bitsOf_eq, sub0_toNat, show (1 : UInt64).toNat = 1 from rfl]
  congr 2
  rw [foldr_max_append, foldr_max_append, List.foldr_cons, max_toNat, max_toNat, max_toNat]
  simp only [Nat.max_assoc]
  congr 1
  · rw [mul_toNat (by have := hs.tCalls; show _ * 16 < _; omega)]; rfl
  congr 1
  · rw [loop_max _ (fun j => env.w (env.w 28 + 3 * j) + env.w (env.w 28 + 3 * j + 1))
      (fun k => (env.w (env.w 28 + 3 * UInt64.ofNat k)).toNat + (env.w (env.w 28 + 3 * UInt64.ofNat k + 1)).toNat)]
    · simp only [decTranscript, recs, List.map_map, recs_length]
      simp [Function.comp_def, recs_length]
    · intro k hk
      obtain ⟨h1, h2⟩ := hs.consts _ (by simp only [decTranscript]; exact mem_recs.2 ⟨k, hk, rfl⟩)
      simp only [recs_length] at h1 h2
      exact add_toNat (by omega)
  congr 1
  · rw [loop_max _ (fun j => env.w (env.w 35 + 8 * j) + sub0 (env.w (env.w 35 + 8 * j + 4)) 1 *
        env.w (env.w 35 + 8 * j + 5) +
        (if (env.w (env.w 35 + 8 * j + 6) != 0) = true then 5 * env.w (env.w 35 + 8 * j + 7)
          else env.w (env.w 35 + 8 * j + 7)))
      (fun k => (decSpan env.w (env.w 35 + 8 * UInt64.ofNat k)).offset +
        ((decSpan env.w (env.w 35 + 8 * UInt64.ofNat k)).count - 1) *
          (decSpan env.w (env.w 35 + 8 * UInt64.ofNat k)).streamStride +
        (decSpan env.w (env.w 35 + 8 * UInt64.ofNat k)).words)]
    · simp only [decTranscript, recs, List.map_map]
      simp [Function.comp_def]
    · intro k hk
      obtain ⟨h1, -, -, h4, h5, h6⟩ := hs.spans _ (by simp only [decTranscript]; exact mem_recs.2 ⟨k, hk, rfl⟩)
      simp only [decSpan, KeyWeight.WitnessSpan.words] at h1 h4 h5 h6 ⊢
      have m1 := lt28_mul (a := (env.w (env.w 35 + 8 * UInt64.ofNat k + 4)).toNat - 1) (by omega) h5
      have e1 : (sub0 (env.w (env.w 35 + 8 * UInt64.ofNat k + 4)) 1 * env.w (env.w 35 + 8 * UInt64.ofNat k + 5)).toNat =
          ((env.w (env.w 35 + 8 * UInt64.ofNat k + 4)).toNat - 1) * (env.w (env.w 35 + 8 * UInt64.ofNat k + 5)).toNat := by
        rw [mul_toNat (by rw [sub0_toNat]; exact Nat.lt_trans m1 (by decide)), sub0_toNat]; rfl
      by_cases hz : env.w (env.w 35 + 8 * UInt64.ofNat k + 6) = 0
      · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ite_false, decide_false, ↓reduceIte]
        rw [add_toNat (by rw [add_toNat (by omega), e1]; omega), add_toNat (by omega), e1]
      · have hz' : (env.w (env.w 35 + 8 * UInt64.ofNat k + 6) != 0) = true := by simp [hz]
        simp only [hz', ite_true, hz, decide_true]
        have e5 : (5 * env.w (env.w 35 + 8 * UInt64.ofNat k + 7)).toNat = 5 * (env.w (env.w 35 + 8 * UInt64.ofNat k + 7)).toNat :=
          mul_toNat (by show 5 * _ < _; omega)
        rw [add_toNat (by rw [add_toNat (by omega), e1, e5]; omega), add_toNat (by omega), e1, e5]
  · by_cases h29 : env.w 29 = 0
    · simp [h29, decTranscript]
    · have h29' : (env.w 29 == 0) = false := by simp [h29]
      simp only [h29', Bool.false_eq_true, ↓reduceIte, decTranscript]
      rw [loop_max2 _ (fun j => env.w (env.w 33 + 4 * j + 2))
        (fun j k => env.w (env.w (env.w 33 + 4 * j + 3) + 3 * k) +
          sub0 (env.w (env.w (env.w 33 + 4 * j + 3) + 3 * k + 2)) 1 * env.w (env.w (env.w 33 + 4 * j + 3) + 3 * k + 1) +
          env.w (env.w 33 + 4 * j + 1))
        (fun j k => (env.w (env.w (env.w 33 + 4 * UInt64.ofNat j + 3) + 3 * UInt64.ofNat k)).toNat +
          ((env.w (env.w (env.w 33 + 4 * UInt64.ofNat j + 3) + 3 * UInt64.ofNat k + 2)).toNat - 1) *
            (env.w (env.w (env.w 33 + 4 * UInt64.ofNat j + 3) + 3 * UInt64.ofNat k + 1)).toNat +
          (env.w (env.w 33 + 4 * UInt64.ofNat j + 1)).toNat)]
      · simp [recs, decEntry, List.flatMap_map, List.map_map, Function.comp_def]
      · intro j hj k hk
        have he := hs.entries ⟨(env.w 30).toNat, (env.w 31).toNat, recs env.w 32 33 4 (decEntry env.w)⟩
          (by simp [decTranscript, h29']) _ (mem_recs.2 ⟨j, hj, rfl⟩)
        obtain ⟨-, h2, ho⟩ := he
        simp only [decEntry] at h2 ho
        obtain ⟨o1, o2, o3⟩ := ho _ (mem_recs.2 ⟨k, hk, rfl⟩)
        simp only at o1 o2 o3
        have m1 := lt28_mul (a := (env.w (env.w (env.w 33 + 4 * UInt64.ofNat j + 3) + 3 * UInt64.ofNat k + 2)).toNat - 1)
          (by omega) o2
        have e1 : (sub0 (env.w (env.w (env.w 33 + 4 * UInt64.ofNat j + 3) + 3 * UInt64.ofNat k + 2)) 1 *
            env.w (env.w (env.w 33 + 4 * UInt64.ofNat j + 3) + 3 * UInt64.ofNat k + 1)).toNat =
            ((env.w (env.w (env.w 33 + 4 * UInt64.ofNat j + 3) + 3 * UInt64.ofNat k + 2)).toNat - 1) *
              (env.w (env.w (env.w 33 + 4 * UInt64.ofNat j + 3) + 3 * UInt64.ofNat k + 1)).toNat := by
          rw [mul_toNat (by rw [sub0_toNat]; exact Nat.lt_trans m1 (by decide)), sub0_toNat]; rfl
        rw [add_toNat (by rw [add_toNat (by omega), e1]; omega), add_toNat (by omega), e1]

theorem loop_add (n : UInt64) (g : UInt64 → UInt64) (G : Nat → Nat)
    (h : ∀ k < n.toNat, (g (UInt64.ofNat k)).toNat = G k) (hb : ∀ k < n.toNat, G k < 2 ^ 56)
    (hn : n.toNat < 2 ^ 8) :
    (loop n (fun acc j => acc + g j) 0 0).toNat = ((List.range n.toNat).map G).sum := by
  rw [loop_eq]
  have : ∀ (xs : List Nat) (a : UInt64), (∀ k ∈ xs, k < n.toNat) → a.toNat + xs.length * 2 ^ 56 < 2 ^ 64 →
      (xs.foldl (fun acc k => acc + g (UInt64.ofNat k)) a).toNat = a.toNat + (xs.map G).sum := by
    intro xs
    induction xs with
    | nil => intro a _ _; simp
    | cons x xs ih =>
      intro a hx hlen
      have hx' := hx x (List.mem_cons_self ..)
      have e : (a + g (UInt64.ofNat x)).toNat = a.toNat + G x := by
        rw [add_toNat (by rw [h x hx']; have := hb x hx'; simp at hlen; omega), h x hx']
      rw [List.foldl_cons, ih _ (fun k hk => hx k (List.mem_cons_of_mem _ hk)) (by
        rw [e]; have := hb x hx'; simp at hlen ⊢; omega), e, List.map_cons, List.sum_cons]
      omega
  rw [this _ _ (fun k hk => List.mem_range.1 hk) (by simp; omega)]
  simp

theorem sqLiftWidth_eq (hs : TrSmall env.w) :
    (sqLiftWidth (Model env)).toNat = (decSqueeze env.w).liftWidth := by
  unfold sqLiftWidth Squeeze.liftWidth
  simp only [rd_eq]
  rw [bitsOf_eq, sub0_toNat, show (1 : UInt64).toNat = 1 from rfl,
    loop_add _ (fun j => env.w (env.w 40 + 5 * j + 2) * env.w (env.w 40 + 5 * j + 3))
      (fun k => (env.w (env.w 40 + 5 * UInt64.ofNat k + 2)).toNat * (env.w (env.w 40 + 5 * UInt64.ofNat k + 3)).toNat)
      _ _ hs.runsLen]
  · congr 1
    have hf : ∀ (xs : List KeyWeight.CallRun), xs.foldr (fun r acc => r.count * r.used + acc) 0 =
        (xs.map fun r => r.count * r.used).sum := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => rw [List.foldr_cons, ih, List.map_cons, List.sum_cons]
    rw [hf]
    simp only [decSqueeze, recs, decCallRun, List.map_map]
    rfl
  · intro k hk
    obtain ⟨-, -, h3, h4, -⟩ := hs.runs _ (by simp only [decSqueeze]; exact mem_recs.2 ⟨k, hk, rfl⟩)
    exact mul_toNat (Nat.lt_trans (lt28_mul h3 h4) (by decide))
  · intro k hk
    obtain ⟨-, -, h3, h4, -⟩ := hs.runs _ (by simp only [decSqueeze]; exact mem_recs.2 ⟨k, hk, rfl⟩)
    exact lt28_mul h3 h4

theorem fresh_eq (p : UInt64) : fresh (Model env) p = (decTranscript env.w).fresh p.toNat := by
  unfold fresh Transcript.fresh
  simp only [rd_eq, loop_eq, decTranscript, recs, beq_toNat, UInt64.toNat_zero]
  congr 1
  have : ∀ (xs : List Nat) (b : Bool),
      xs.foldl (fun acc j => acc || (env.w (env.w 37 + UInt64.ofNat j)).toNat == p.toNat) b =
      (b || xs.any fun j => (env.w (env.w 37 + UInt64.ofNat j)).toNat == p.toNat) := by
    intro xs; induction xs with
    | nil => intro b; simp
    | cons x xs ih => intro b; rw [List.foldl_cons, ih, List.any_cons]; simp [Bool.or_assoc]
  rw [this, Bool.false_or, List.contains_eq_any_beq, List.any_map]
  simp only [Function.comp_def, one_mul_u]
  congr 1
  funext j
  by_cases h : (env.w (env.w 37 + UInt64.ofNat j)).toNat = p.toNat
  · simp [h]
  · have h' : p.toNat ≠ (env.w (env.w 37 + UInt64.ofNat j)).toNat := fun e => h e.symm
    rw [beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 h']

end widths

end PanZk.Zkvm.KeyWeightCSound

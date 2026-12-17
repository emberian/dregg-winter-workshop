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

/-! ## The public target and the weights -/

section weights

variable {env : Env}

theorem trTarget_eq (z zw : UInt64) (eta : Model env) (hs : TrSmall env.w) :
    (trTarget (H := Model env) z zw eta : E) =
      KeyWeight.trTarget env.c (decTranscript env.w) (pv env.x z zw zw) eta := by
  unfold trTarget KeyWeight.trTarget
  simp only [rd_eq, mono_eq, trLiftWidth_eq hs, add_def, mul_def, gf_def]
  congr 2
  · rw [sum_eq]
    simp only [decTranscript]
    rw [sumMap_recs']
    apply sumMap_congr
    intro k hk
    have hk := List.mem_range.1 hk
    obtain ⟨hb, hl⟩ := hs.consts _ (by simp only [decTranscript]; exact mem_recs.2 ⟨k, hk, rfl⟩)
    simp only [recs_length] at hb hl
    rw [sumIf_eq, sumMap_recs]
    apply sumMap_congr
    intro i hi
    have hi := List.mem_range.1 hi
    have hi' : (UInt64.ofNat i).toNat = i := ofNat_toNat_lt' hi
    simp only [one_mul_u, ite_ne0, mul_def, gf_def]
    by_cases h0 : (env.w (env.w (env.w 28 + 3 * UInt64.ofNat k + 2) + UInt64.ofNat i)).toNat = 0
    · have : env.w (env.w (env.w 28 + 3 * UInt64.ofNat k + 2) + UInt64.ofNat i) = 0 := UInt64.toNat_inj.1 h0
      simp [this]
    · have : env.w (env.w (env.w 28 + 3 * UInt64.ofNat k + 2) + UInt64.ofNat i) ≠ 0 := fun e => h0 (by rw [e]; rfl)
      simp only [h0, this, ite_false]
      rw [add_toNat (by rw [hi']; omega), hi']
  · congr 2
    rw [sum_eq]
    apply sumMap_congr
    intro p hp
    have hp := List.mem_range.1 hp
    have := hs.tCalls
    have e : (UInt64.ofNat p * 16).toNat = p * 16 := by
      rw [mul_toNat (by rw [ofNat_toNat_lt' hp]; show _ * 16 < _; omega), ofNat_toNat_lt' hp]; rfl
    rw [e]
  · rw [sum_eq]
    simp only [decTranscript]
    rw [sumMap_recs']
    apply sumMap_congr
    intro k hk
    have hk := List.mem_range.1 hk
    obtain ⟨h1, h2, h3, h4⟩ := hs.pads _ (by simp only [decTranscript]; exact mem_recs.2 ⟨k, hk, rfl⟩)
    simp only [decPadRun] at h1 h2 h3 h4 ⊢
    rw [sum_eq]
    apply sumMap_congr
    intro i hi
    have hi := List.mem_range.1 hi
    have hi' : (UInt64.ofNat i).toNat = i := ofNat_toNat_lt' hi
    have m := lt28_mul (a := i) (by omega) h2
    have e1 : (UInt64.ofNat i * env.w (env.w 26 + 4 * UInt64.ofNat k + 1)).toNat =
        i * (env.w (env.w 26 + 4 * UInt64.ofNat k + 1)).toNat := by
      rw [mul_toNat (by rw [hi']; omega), hi']
    have e2 : (env.w (env.w 26 + 4 * UInt64.ofNat k) + UInt64.ofNat i * env.w (env.w 26 + 4 * UInt64.ofNat k + 1)).toNat =
        (env.w (env.w 26 + 4 * UInt64.ofNat k)).toNat + i * (env.w (env.w 26 + 4 * UInt64.ofNat k + 1)).toNat := by
      rw [add_toNat (by rw [e1]; omega), e1]
    have eb : ((env.w (env.w 26 + 4 * UInt64.ofNat k) + UInt64.ofNat i * env.w (env.w 26 + 4 * UInt64.ofNat k + 1)) *
        16).toNat = ((env.w (env.w 26 + 4 * UInt64.ofNat k)).toNat + i * (env.w (env.w 26 + 4 * UInt64.ofNat k + 1)).toNat) * 16 := by
      rw [mul_toNat (by rw [e2]; show _ * 16 < _; omega), e2]; rfl
    by_cases h16 : (env.w (env.w 26 + 4 * UInt64.ofNat k + 3)).toNat = 16
    · have : env.w (env.w 26 + 4 * UInt64.ofNat k + 3) = 16 := UInt64.toNat_inj.1 h16
      simp only [this, h16, beq_self_eq_true, ↓reduceIte, mul_def]
      rw [eb]
      simp only [show (16 : UInt64).toNat = 16 from rfl, ↓reduceIte]
    · have : (env.w (env.w 26 + 4 * UInt64.ofNat k + 3) == 16) = false := by
        rw [beq_toNat]; simpa using h16
      simp only [this, h16, Bool.false_eq_true, ↓reduceIte]
      rw [add_toNat (by rw [eb]; omega), eb]

theorem lin2 (a i c : UInt64) (ha : a.toNat < 2 ^ 62) (hi : i.toNat < 2 ^ 28) (hc : c.toNat < 2 ^ 28) :
    (a + i * c).toNat = a.toNat + i.toNat * c.toNat := by
  have m := lt28_mul hi hc
  rw [add_toNat (by rw [mul_toNat (by omega)]; omega), mul_toNat (by omega)]

theorem vat_getD' (b n u : UInt64) (k : Nat) (h : u.toNat = k) :
    (vat (H := Model env) b n u : E) = (pv env.x b n n).getD k 0 := by
  subst h; exact (pv_getD_full b n u).symm

theorem segOffset_lt (hl : LinkSmall env.w) (s : UInt64) : (segOffset (Model env) s).toNat < 2 ^ 28 := by
  unfold segOffset
  simp only [rd_eq]
  by_cases h : s < env.w 1
  · simp only [h, ite_true]; exact (hl.segs s h).2
  · simp only [h, ite_false]; simp

theorem segVars_lt (hl : LinkSmall env.w) (s : UInt64) : (segVars (Model env) s).toNat < 64 := by
  unfold segVars
  simp only [rd_eq]
  by_cases h : s < env.w 1
  · simp only [h, ite_true]; exact (hl.segs s h).1
  · simp only [h, ite_false]; simp

theorem trWeight_eq (z zw : UInt64) (eta : Model env) (hb hn : UInt64) (hh : hn.toNat < 32) (h11 : 11 ≤ hn.toNat)
    (hs : TrSmall env.w) (hl : LinkSmall env.w) :
    (trWeight (H := Model env) z zw eta hb hn : E) =
      KeyWeight.trWeight env.c (decLayout env.w) (decTranscript env.w) (pv env.x z zw zw) eta (pv env.x hb hn hn) := by
  have hseg := hl.segs
  unfold trWeight KeyWeight.trWeight
  simp only [rd_eq, mono_eq, trLiftWidth_eq hs, add_def, mul_def, fresh_eq, zero_def, one_def, eqIdx_def]
  rw [tildeGf_eq _ _ _ (by omega)]
  have h6 : (pv env.x hb hn hn).drop 6 = pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6) :=
    pv_drop_k (k := 6) _ _ (by omega) (by decide)
  have h11' : (pv env.x hb hn hn).drop 11 = pv env.x (hb + 11) (sub0 hn 11) (sub0 hn 11) :=
    pv_drop_k (k := 11) _ _ (by omega) (by decide)
  have e5 : (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6)).take 5 =
      pv env.x (hb + 6) (min 5 (sub0 hn 6)) (min 5 (sub0 hn 6)) := pv_take_min (k := 5) _ _
  rw [h6, h11', e5]
  congr 2
  congr 1
  · -- the chain
    by_cases h24 : (env.w 24).toNat = 0
    · have : env.w 24 = 0 := UInt64.toNat_inj.1 h24
      simp [this, decTranscript]
    have h24' : (env.w 24 == 0) = false := by simp [beq_toNat, h24]
    have h24'' : ¬ (decTranscript env.w).tCalls = 0 := h24
    simp only [h24', h24'', Bool.false_eq_true, ↓reduceIte]
    congr 1
    · rw [vat_getD' hb hn 10 10 rfl, prod_eq]
      congr 2
      · apply prodMap_congr
        intro i hi
        have hi := List.mem_range.1 hi
        have h4 : (4 : UInt64).toNat = 4 := rfl
        have hi' : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
        rw [vat_getD' hb hn (6 + UInt64.ofNat i) (6 + i) (by rw [add_toNat (by rw [hi']; show 6 + _ < _; omega), hi']; rfl),
          vat_getD' z zw (UInt64.ofNat i) i hi']
    · rw [sum_eq]
      apply sumMap_congr
      intro p hp
      have hp := List.mem_range.1 hp
      have hp' : (UInt64.ofNat p).toNat = p := ofNat_toNat_lt' hp
      have ht := hs.tCalls
      have hoff := segOffset_lt hl (env.w 23)
      have hvar := segVars_lt hl (env.w 23)
      have e16 : (16 * UInt64.ofNat p).toNat = 16 * p := by
        rw [mul_toNat (by rw [hp']; show 16 * _ < _; omega), hp']; rfl
      have hfirst : (segOffset (Model env) (env.w 23) / pow2 11).toNat =
          ((decLayout env.w).seg (decTranscript env.w).keccakSeg).offset / 2 ^ 11 := by
        rw [UInt64.toNat_div, pow2_toNat _ (by decide), segOffset_toNat]; rfl
      have hhalf : (pow2 (sub0 (segVars (Model env) (env.w 23)) 12)).toNat =
          2 ^ (((decLayout env.w).seg (decTranscript env.w).keccakSeg).vars - 12) := by
        rw [pow2_toNat _ (by rw [sub0_toNat]; omega), sub0_toNat, segVars_toNat]; rfl
      have hfl : ((decLayout env.w).seg (decTranscript env.w).keccakSeg).offset / 2 ^ 11 < 2 ^ 17 := by
        rw [← hfirst, UInt64.toNat_div, pow2_toNat _ (by decide)]; show _ / 2048 < _; omega
      have hhl : 2 ^ (((decLayout env.w).seg (decTranscript env.w).keccakSeg).vars - 12) ≤ 2 ^ 63 := by
        rw [← hhalf]; rw [pow2_toNat _ (by rw [sub0_toNat]; omega)]
        exact Nat.pow_le_pow_right (by decide) (by rw [sub0_toNat]; omega)
      have ea : (segOffset (Model env) (env.w 23) / pow2 11 + UInt64.ofNat p).toNat =
          ((decLayout env.w).seg (decTranscript env.w).keccakSeg).offset / 2 ^ 11 + p := by
        rw [add_toNat (by rw [hfirst, hp']; omega), hfirst, hp']
      rw [e16, ea, hp']
      congr 1
      by_cases hf : (decTranscript env.w).fresh p = true
      · simp only [hf, ↓reduceIte]
        grind
      · have hp0 : p ≠ 0 := fun e => hf (by simp [Transcript.fresh, e])
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have e3 : (segOffset (Model env) (env.w 23) / pow2 11 + pow2 (sub0 (segVars (Model env) (env.w 23)) 12) +
            UInt64.ofNat p).toNat = ((decLayout env.w).seg (decTranscript env.w).keccakSeg).offset / 2 ^ 11 +
              2 ^ (((decLayout env.w).seg (decTranscript env.w).keccakSeg).vars - 12) + p := by
          rw [add_toNat (by rw [add_toNat (by rw [hfirst, hhalf]; omega), hfirst, hhalf, hp']; omega),
            add_toNat (by rw [hfirst, hhalf]; omega), hfirst, hhalf, hp']
        rw [sub_toNat (by rw [e3]; show 1 ≤ _; omega), e3]
        rfl
  · -- the witness spans
    rw [sum_eq]
    simp only [decTranscript]
    rw [sumMap_recs']
    apply sumMap_congr
    intro j hj
    have hj := List.mem_range.1 hj
    obtain ⟨h1, h2, h3, h4, h5, h7⟩ := hs.spans _ (by simp only [decTranscript]; exact mem_recs.2 ⟨j, hj, rfl⟩)
    simp only [decSpan] at h1 h2 h3 h4 h5 h7 ⊢
    rw [sum_eq]
    apply sumMap_congr
    intro i hi
    have hi := List.mem_range.1 hi
    have hi' : (UInt64.ofNat i).toNat = i := ofNat_toNat_lt' hi
    have hws := wordStart_lt (env := env) (env.w (env.w 35 + 8 * UInt64.ofNat j + 1)) (fun s h => (hseg s h).2)
    have eo : (env.w (env.w 35 + 8 * UInt64.ofNat j) + UInt64.ofNat i * env.w (env.w 35 + 8 * UInt64.ofNat j + 5)).toNat =
        (env.w (env.w 35 + 8 * UInt64.ofNat j)).toNat + i * (env.w (env.w 35 + 8 * UInt64.ofNat j + 5)).toNat := by
      rw [lin2 _ _ _ (by omega) (by rw [hi']; omega) h5, hi']
    have ew : (wordStart (Model env) (env.w (env.w 35 + 8 * UInt64.ofNat j + 1)) + env.w (env.w 35 + 8 * UInt64.ofNat j + 2) + UInt64.ofNat i * env.w (env.w 35 + 8 * UInt64.ofNat j + 3)).toNat =
        (decLayout env.w).wordStart (env.w (env.w 35 + 8 * UInt64.ofNat j + 1)).toNat + (env.w (env.w 35 + 8 * UInt64.ofNat j + 2)).toNat + i * (env.w (env.w 35 + 8 * UInt64.ofNat j + 3)).toNat := by
      rw [lin2 _ _ _ (by rw [add_toNat (by rw [wordStart_toNat]; omega), wordStart_toNat]; omega)
        (by rw [hi']; omega) h3, add_toNat (by rw [wordStart_toNat]; omega), wordStart_toNat, hi']
    have m1 := lt28_mul (a := i) (by omega) h5
    have m2 := lt28_mul (a := i) (by omega) h3
    by_cases hz : env.w (env.w 35 + 8 * UInt64.ofNat j + 6) = 0
    · have hz' : (env.w (env.w 35 + 8 * UInt64.ofNat j + 6) != 0) = false := by simp [hz]
      simp only [hz', Bool.false_eq_true, ↓reduceIte, KeyWeight.WitnessSpan.words]
      rw [sum_eq]
      apply sumMap_congr
      intro k hk
      have hk := List.mem_range.1 hk
      have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat_lt' hk
      rw [add_toNat (by rw [eo, hk']; omega), eo, hk', add_toNat (by rw [ew, hk']; omega), ew, hk']
    · have hz' : (env.w (env.w 35 + 8 * UInt64.ofNat j + 6) != 0) = true := by simp [hz]
      simp only [hz', ↓reduceIte, KeyWeight.WitnessSpan.words]
      have e5 : (5 * env.w (env.w 35 + 8 * UInt64.ofNat j + 7)).toNat = 5 * (env.w (env.w 35 + 8 * UInt64.ofNat j + 7)).toNat :=
        mul_toNat (by show 5 * _ < _; omega)
      rw [sum_eq, e5]
      apply sumMap_congr
      intro k hk
      have hk := List.mem_range.1 hk
      have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
      have ek : (UInt64.ofNat k / 5 * 8).toNat = k / 5 * 8 := by
        rw [mul_toNat (by rw [UInt64.toNat_div, hk']; show _ / 5 * 8 < _; omega), UInt64.toNat_div, hk']; rfl
      have ek2 : (UInt64.ofNat k % 5).toNat = k % 5 := by rw [UInt64.toNat_mod, hk']; rfl
      have ea1 : ((wordStart (Model env) (env.w (env.w 35 + 8 * UInt64.ofNat j + 1)) + env.w (env.w 35 + 8 * UInt64.ofNat j + 2) + UInt64.ofNat i * env.w (env.w 35 + 8 * UInt64.ofNat j + 3)) + UInt64.ofNat k / 5 * 8).toNat = (wordStart (Model env) (env.w (env.w 35 + 8 * UInt64.ofNat j + 1)) + env.w (env.w 35 + 8 * UInt64.ofNat j + 2) + UInt64.ofNat i * env.w (env.w 35 + 8 * UInt64.ofNat j + 3)).toNat + k / 5 * 8 := by
        rw [add_toNat (by rw [ew, ek]; omega), ek]
      have hm5 := Nat.mod_lt k (by decide : 5 > 0)
      have ea2 : ((wordStart (Model env) (env.w (env.w 35 + 8 * UInt64.ofNat j + 1)) + env.w (env.w 35 + 8 * UInt64.ofNat j + 2) + UInt64.ofNat i * env.w (env.w 35 + 8 * UInt64.ofNat j + 3)) + UInt64.ofNat k / 5 * 8 + UInt64.ofNat k % 5).toNat = (wordStart (Model env) (env.w (env.w 35 + 8 * UInt64.ofNat j + 1)) + env.w (env.w 35 + 8 * UInt64.ofNat j + 2) + UInt64.ofNat i * env.w (env.w 35 + 8 * UInt64.ofNat j + 3)).toNat + k / 5 * 8 + k % 5 := by
        rw [add_toNat (by rw [ea1, ek2, ew]; omega), ea1, ek2]
      rw [add_toNat (by rw [eo, hk']; omega), eo, hk', ea2, ew]
  · -- the constant table
    by_cases h29 : env.w 29 = 0
    · simp [h29, decTranscript]
    have h29' : (env.w 29 == 0) = false := by simp [h29]
    simp only [h29', Bool.false_eq_true, ↓reduceIte, decTranscript]
    have hws := wordStart_lt (env := env) (env.w 30) (fun s h => (hseg s h).2)
    have htb := hs.tableBase
    rw [sum_eq, sumMap_recs']
    apply sumMap_congr
    intro j hj
    have hj := List.mem_range.1 hj
    obtain ⟨h1, h2, ho⟩ := hs.entries ⟨(env.w 30).toNat, (env.w 31).toNat, recs env.w 32 33 4 (decEntry env.w)⟩
      (by simp [decTranscript, h29']) _ (mem_recs.2 ⟨j, hj, rfl⟩)
    simp only [decEntry] at h1 h2 ho ⊢
    rw [sum_eq]
    apply sumMap_congr
    intro k hk
    have hk := List.mem_range.1 hk
    have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat_lt' hk
    congr 1
    · rw [sum_eq, sumMap_recs']
      apply sumMap_congr
      intro o hoo
      have hoo := List.mem_range.1 hoo
      obtain ⟨o1, o2, o3⟩ := ho _ (mem_recs.2 ⟨o, hoo, rfl⟩)
      simp only at o1 o2 o3 ⊢
      rw [sum_eq]
      apply sumMap_congr
      intro i hi
      have hi := List.mem_range.1 hi
      have hi' : (UInt64.ofNat i).toNat = i := ofNat_toNat_lt' hi
      have m := lt28_mul (a := i) (by omega) o2
      have e1 : (env.w (env.w (env.w 33 + 4 * UInt64.ofNat j + 3) + 3 * UInt64.ofNat o) + UInt64.ofNat i * env.w (env.w (env.w 33 + 4 * UInt64.ofNat j + 3) + 3 * UInt64.ofNat o + 1)).toNat =
          (env.w (env.w (env.w 33 + 4 * UInt64.ofNat j + 3) + 3 * UInt64.ofNat o)).toNat + i * (env.w (env.w (env.w 33 + 4 * UInt64.ofNat j + 3) + 3 * UInt64.ofNat o + 1)).toNat := by
        rw [lin2 _ _ _ (by omega) (by rw [hi']; omega) o2, hi']
      rw [add_toNat (by rw [e1, hk']; omega), e1, hk']
    · have e1 : (wordStart (Model env) (env.w 30) + env.w 31).toNat =
          (decLayout env.w).wordStart (env.w 30).toNat + (env.w 31).toNat := by
        rw [add_toNat (by rw [wordStart_toNat]; omega), wordStart_toNat]
      have e2 : (wordStart (Model env) (env.w 30) + env.w 31 + env.w (env.w 33 + 4 * UInt64.ofNat j)).toNat =
          (decLayout env.w).wordStart (env.w 30).toNat + (env.w 31).toNat + (env.w (env.w 33 + 4 * UInt64.ofNat j)).toNat := by
        rw [add_toNat (by rw [e1]; omega), e1]
      rw [add_toNat (by rw [e2, hk']; omega), e2, hk']

theorem sqWeight_eq (q hb hn : UInt64) (hh : hn.toNat < 32) (h11 : 11 ≤ hn.toNat)
    (hs : TrSmall env.w) (hl : LinkSmall env.w) :
    (sqWeight (H := Model env) q hb hn : E) =
      KeyWeight.sqWeight env.c (decLayout env.w) (decSqueeze env.w) (pv env.x q 16 16) (pv env.x hb hn hn) := by
  have hseg := hl.segs
  unfold sqWeight KeyWeight.sqWeight
  simp only [rd_eq, mono_eq, sqLiftWidth_eq hs, add_def, mul_def, eqIdx_def]
  rw [tildeGf_eq _ _ _ (by omega)]
  have h6 : (pv env.x hb hn hn).drop 6 = pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6) :=
    pv_drop_k (k := 6) _ _ (by omega) (by decide)
  rw [h6]
  have hoff := segOffset_lt hl (env.w 38)
  have hvar := segVars_lt hl (env.w 38)
  have eout : (segOffset (Model env) (env.w 38) / 64 + pow2 (segVars (Model env) (env.w 38)) / 64 / 2).toNat = ((decLayout env.w).seg (decSqueeze env.w).keccakSeg).offset / 64 +
      2 ^ ((decLayout env.w).seg (decSqueeze env.w).keccakSeg).vars / 64 / 2 := by
    have hp := pow2_toNat _ hvar
    have : 2 ^ (segVars (Model env) (env.w 38)).toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [add_toNat (by rw [UInt64.toNat_div, UInt64.toNat_div, UInt64.toNat_div, hp]; show _ / 64 + _ / 64 / 2 < _; omega),
      UInt64.toNat_div, UInt64.toNat_div, UInt64.toNat_div, hp, segOffset_toNat, segVars_toNat]; rfl
  have hol : (segOffset (Model env) (env.w 38) / 64 + pow2 (segVars (Model env) (env.w 38)) / 64 / 2).toNat < 2 ^ 58 := by
    have hp := pow2_toNat _ hvar
    have : 2 ^ (segVars (Model env) (env.w 38)).toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [add_toNat (by rw [UInt64.toNat_div, UInt64.toNat_div, UInt64.toNat_div, hp]; show _ / 64 + _ / 64 / 2 < _; omega),
      UInt64.toNat_div, UInt64.toNat_div, UInt64.toNat_div, hp]; show _ / 64 + _ / 64 / 2 < _; omega
  congr 2
  · rw [sum_eq]
    simp only [decSqueeze]
    rw [sumMap_recs']
    apply sumMap_congr
    intro j hj
    have hj := List.mem_range.1 hj
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs.runs _ (by simp only [decSqueeze]; exact mem_recs.2 ⟨j, hj, rfl⟩)
    simp only [decCallRun] at h1 h2 h3 h4 h5 ⊢
    rw [sum_eq]
    apply sumMap_congr
    intro i hi
    have hi := List.mem_range.1 hi
    have hi' : (UInt64.ofNat i).toNat = i := ofNat_toNat_lt' hi
    have m1 := lt28_mul (a := i) (by omega) h2
    have m2 := lt28_mul (a := i) (by omega) h4
    have ep : (env.w (env.w 40 + 5 * UInt64.ofNat j) + UInt64.ofNat i * env.w (env.w 40 + 5 * UInt64.ofNat j + 1)).toNat =
        (env.w (env.w 40 + 5 * UInt64.ofNat j)).toNat + i * (env.w (env.w 40 + 5 * UInt64.ofNat j + 1)).toNat := by
      rw [lin2 _ _ _ (by omega) (by rw [hi']; omega) h2, hi']
    have e32 : (32 * (env.w (env.w 40 + 5 * UInt64.ofNat j) + UInt64.ofNat i * env.w (env.w 40 + 5 * UInt64.ofNat j + 1))).toNat =
        32 * ((env.w (env.w 40 + 5 * UInt64.ofNat j)).toNat + i * (env.w (env.w 40 + 5 * UInt64.ofNat j + 1)).toNat) := by
      rw [mul_toNat (by rw [ep]; show 32 * _ < _; omega), ep]; rfl
    have ew : ((segOffset (Model env) (env.w 38) / 64 + pow2 (segVars (Model env) (env.w 38)) / 64 / 2) + 32 * (env.w (env.w 40 + 5 * UInt64.ofNat j) + UInt64.ofNat i * env.w (env.w 40 + 5 * UInt64.ofNat j + 1))).toNat =
        (segOffset (Model env) (env.w 38) / 64 + pow2 (segVars (Model env) (env.w 38)) / 64 / 2).toNat + 32 * ((env.w (env.w 40 + 5 * UInt64.ofNat j)).toNat + i * (env.w (env.w 40 + 5 * UInt64.ofNat j + 1)).toNat) := by
      rw [add_toNat (by rw [e32]; omega), e32]
    have eo : (env.w (env.w 40 + 5 * UInt64.ofNat j + 4) + UInt64.ofNat i * env.w (env.w 40 + 5 * UInt64.ofNat j + 3)).toNat =
        (env.w (env.w 40 + 5 * UInt64.ofNat j + 4)).toNat + i * (env.w (env.w 40 + 5 * UInt64.ofNat j + 3)).toNat := by
      rw [lin2 _ _ _ (by omega) (by rw [hi']; omega) h4, hi']
    rw [sum_eq]
    apply sumMap_congr
    intro k hk
    have hk := List.mem_range.1 hk
    have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat_lt' hk
    rw [add_toNat (by rw [ew, hk']; omega), ew, hk', eout, add_toNat (by rw [eo, hk']; omega), eo, hk']
    rfl
  · rw [sum_eq]
    simp only [decSqueeze]
    rw [sumMap_recs']
    apply sumMap_congr
    intro j hj
    have hj := List.mem_range.1 hj
    obtain ⟨h1, h2, h3, h4, h5, h6'⟩ := hs.dsts _ (by simp only [decSqueeze]; exact mem_recs.2 ⟨j, hj, rfl⟩)
    simp only [decDstSpan] at h1 h2 h3 h4 h5 h6' ⊢
    rw [sum_eq]
    apply sumMap_congr
    intro i hi
    have hi := List.mem_range.1 hi
    have hi' : (UInt64.ofNat i).toNat = i := ofNat_toNat_lt' hi
    have hws := wordStart_lt (env := env) (env.w (env.w 42 + 7 * UInt64.ofNat j + 2)) (fun s h => (hseg s h).2)
    have m1 := lt28_mul (a := i) (by omega) h4
    have m2 := lt28_mul (a := i) (by omega) h2
    have ew : (wordStart (Model env) (env.w (env.w 42 + 7 * UInt64.ofNat j + 2)) + env.w (env.w 42 + 7 * UInt64.ofNat j + 3) + UInt64.ofNat i * env.w (env.w 42 + 7 * UInt64.ofNat j + 4)).toNat =
        (decLayout env.w).wordStart (env.w (env.w 42 + 7 * UInt64.ofNat j + 2)).toNat + (env.w (env.w 42 + 7 * UInt64.ofNat j + 3)).toNat + i * (env.w (env.w 42 + 7 * UInt64.ofNat j + 4)).toNat := by
      rw [lin2 _ _ _ (by rw [add_toNat (by rw [wordStart_toNat]; omega), wordStart_toNat]; omega)
        (by rw [hi']; omega) h4, add_toNat (by rw [wordStart_toNat]; omega), wordStart_toNat, hi']
    have eo : (env.w (env.w 42 + 7 * UInt64.ofNat j) + UInt64.ofNat i * env.w (env.w 42 + 7 * UInt64.ofNat j + 1)).toNat =
        (env.w (env.w 42 + 7 * UInt64.ofNat j)).toNat + i * (env.w (env.w 42 + 7 * UInt64.ofNat j + 1)).toNat := by
      rw [lin2 _ _ _ (by omega) (by rw [hi']; omega) h2, hi']
    rw [sum_eq]
    apply sumMap_congr
    intro k hk
    have hk := List.mem_range.1 hk
    have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat_lt' hk
    rw [add_toNat (by rw [ew, hk']; omega), ew, hk', add_toNat (by rw [eo, hk']; omega), eo, hk']

end weights

end PanZk.Zkvm.KeyWeightCSound

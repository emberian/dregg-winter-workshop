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

/-- A sum with a word whose value is known. -/
theorem add_known {a b : UInt64} {k : Nat} (e : b.toNat = k) (h : a.toNat + k < 2 ^ 64) : (a + b).toNat = a.toNat + k := by
  subst e; exact add_toNat h

theorem mono0_eq (b n wd i : UInt64) :
    (mono0 (H := Model env) b n wd i : E) = KeyWeight.mono (pv env.x b n n) wd.toNat i.toNat := by
  unfold mono0
  by_cases h0 : wd = 0
  · subst h0; simp [KeyWeight.mono, KeyWeight.prodMap]
  · simp [h0, mono_eq]

private theorem mono_zero_idx : ∀ (z : List E) (wd : Nat), KeyWeight.mono z wd 0 = 1
  | _, 0 => rfl
  | z, wd + 1 => by
    rw [KeyWeightFast.mono_step]
    rw [show ((0 : Nat) % 2 == 1) = false from rfl, Nat.zero_div, mono_zero_idx (z.drop 1) wd]
    simp only [Bool.false_eq_true, ↓reduceIte]
    grind

private theorem mono_mod_two_pow64 (z : List E) (wd m : Nat) (hwd : wd ≤ 64) :
    KeyWeight.mono z wd (m % 2 ^ 64) = KeyWeight.mono z wd m := by
  unfold KeyWeight.mono
  apply prodMap_congr
  intro b hb
  have hb64 : b < 64 := Nat.lt_of_lt_of_le (List.mem_range.1 hb) hwd
  rw [Nat.testBit_mod_two_pow]
  simp [hb64]

private theorem mono_mul_pow2_eq (z : List E) (wd sh q : Nat) :
    KeyWeight.mono z wd (q * 2 ^ sh) =
      if sh < wd then KeyWeight.mono (z.drop sh) (wd - sh) q else 1 := by
  have h0 : q * 2 ^ sh = 0 % 2 ^ sh + 2 ^ sh * q := by simp [Nat.mul_comm]
  rw [h0, KeyWeightFast.mono_split_pow2 sh z wd 0 q, Nat.zero_mod, mono_zero_idx]
  by_cases hlt : sh < wd
  · simp only [hlt, ↓reduceIte]; grind
  · have hsub : wd - sh = 0 := by omega
    simp only [hlt, ↓reduceIte, hsub, KeyWeightFast.mono_zero_width]; grind

private theorem prodMap_cons (x : Nat) (xs : List Nat) (g : Nat → E) :
    KeyWeight.prodMap (x :: xs) g = g x * KeyWeight.prodMap xs g := rfl

private theorem prodMap_append (xs ys : List Nat) (g : Nat → E) :
    KeyWeight.prodMap (xs ++ ys) g = KeyWeight.prodMap xs g * KeyWeight.prodMap ys g := by
  induction xs with
  | nil => rw [List.nil_append, show KeyWeight.prodMap [] g = 1 from rfl]; grind
  | cons x xs ih => rw [List.cons_append, prodMap_cons, prodMap_cons, ih]; grind

private theorem prodMap_map (xs : List Nat) (f : Nat → Nat) (g : Nat → E) :
    KeyWeight.prodMap (xs.map f) g = KeyWeight.prodMap xs fun u => g (f u) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, prodMap_cons, prodMap_cons, ih]

private theorem mono_mod_min_eq (z : List E) (wd k1 off : Nat) :
    KeyWeight.mono z wd (off % 2 ^ min wd k1) = KeyWeight.mono z (min wd k1) (off % 2 ^ k1) := by
  have hle : min wd k1 ≤ wd := Nat.min_le_left _ _
  have hk : min wd k1 ≤ k1 := Nat.min_le_right _ _
  generalize min wd k1 = m at hle hk ⊢
  have hhi : ∀ (xs : List Nat), KeyWeight.prodMap xs
      (fun u => if (off % 2 ^ m).testBit (m + u) then z.getD (m + u) 0 else (1 : E)) = 1 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons u xs ih =>
      have hz : (off % 2 ^ m).testBit (m + u) = false := by
        rw [Nat.testBit_mod_two_pow, decide_eq_false (by omega), Bool.false_and]
      rw [prodMap_cons, ih, hz]
      simp only [Bool.false_eq_true, ↓reduceIte]
      grind
  have hlo : KeyWeight.prodMap (List.range m)
      (fun b => if (off % 2 ^ m).testBit b then z.getD b 0 else (1 : E)) =
    KeyWeight.prodMap (List.range m)
      (fun b => if (off % 2 ^ k1).testBit b then z.getD b 0 else 1) := by
    apply prodMap_congr
    intro b hb
    have hbm : b < m := List.mem_range.1 hb
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hbm,
      decide_eq_true (show b < k1 by omega)]
  unfold KeyWeight.mono
  rw [show List.range wd = List.range m ++ (List.range (wd - m)).map (m + ·) by
    rw [← List.range_add]; congr 1; omega, prodMap_append, prodMap_map, hhi, hlo]
  grind

private theorem sel18_eq (c : Nat) (hc : c < 18)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 : Model env) :
    sel18 (UInt64.ofNat c) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 =
      [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17].getD c 0 := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨
      c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 ∨ c = 16 ∨ c = 17 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem sum_two_mul_cb (n : Nat) (g : Nat → E) :
    sumMap (List.range (2 * n)) g =
      sumMap (List.range n) fun c => sumMap [false, true] fun tb => g (2 * c + tb.toNat) := by
  rw [KeyWeightFast.sumMap_two_mul]
  apply sumMap_congr
  intro c _
  simp only [KeyWeight.sumMap, List.foldr_cons, List.foldr_nil, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
  grind

private theorem cbState_eq (t : Nat) (ht : t < 18) (s1 : UInt64) (hs1 : s1.toNat ≤ 17)
    (ab : Bool) (zu e0 e1 : Model env)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 : Model env) :
    (cbState (H := Model env) (UInt64.ofNat t) s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu)
      d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 : E) =
      (KeyWeight.cbStep [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17]
        s1.toNat ab zu e0 e1).getD t 0 := by
  unfold cbState KeyWeight.cbStep
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht,
    Option.map_some, Option.getD_some, UInt64.lt_iff_toNat_lt, ofNat_toNat (show t < 2 ^ 64 by omega)]
  by_cases hgt : s1.toNat < t
  · simp [hgt, zero_def]
  simp only [hgt, ↓reduceIte]
  have h2s : (2 * (s1 + 1)).toNat = 2 * (s1.toNat + 1) := by
    rw [mul_toNat (by rw [add_toNat (by show s1.toNat + 1 < _; omega)]; show 2 * (s1.toNat + 1) < _; omega),
      add_toNat (by show s1.toNat + 1 < _; omega)]; rfl
  rw [sumIf_eq, h2s, sum_two_mul_cb (s1.toNat + 1)]
  apply sumMap_congr
  intro c hc
  have hc' := List.mem_range.1 hc
  apply sumMap_congr
  intro tb _
  have hk_lt : 2 * c + tb.toNat < 2 ^ 64 := by cases tb <;> simp <;> omega
  have hk_div : UInt64.ofNat (2 * c + tb.toNat) / 2 = UInt64.ofNat c := by
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_div, ofNat_toNat hk_lt, ofNat_toNat (by omega)]
    show (2 * c + tb.toNat) / 2 = c
    cases tb <;> simp <;> omega
  have hk_mod : (UInt64.ofNat (2 * c + tb.toNat) % 2 == 1) = tb := by
    rw [beq_toNat, UInt64.toNat_mod, ofNat_toNat hk_lt]
    show ((2 * c + tb.toNat) % 2 == 1) = tb
    cases tb <;> simp [Nat.add_mod]
  have hcbSum : (cbSum (UInt64.ofNat (2 * c + tb.toNat)) s1 ab).toNat =
      ab.toNat + (if tb then s1.toNat else 0) + c := by
    unfold cbSum
    rw [hk_mod, hk_div]
    have ha1 : ((if ab = true then (1 : UInt64) else 0) + (if tb = true then s1 else 0)).toNat =
        ab.toNat + (if tb then s1.toNat else 0) := by
      rw [UInt64.toNat_add]
      cases ab <;> cases tb <;> simp <;> omega
    rw [add_toNat (by rw [ha1, ofNat_toNat (by omega)]; cases ab <;> cases tb <;> simp <;> omega),
      ha1, ofNat_toNat (by omega)]
  have hdiv_beq : (cbSum (UInt64.ofNat (2 * c + tb.toNat)) s1 ab / 2 == UInt64.ofNat t) =
      ((ab.toNat + (if tb then s1.toNat else 0) + c) / 2 == t) := by
    rw [ofNat_beq _ t (by omega), UInt64.toNat_div, hcbSum]; rfl
  have hmod_beq : (cbSum (UInt64.ofNat (2 * c + tb.toNat)) s1 ab % 2 == 1) =
      ((ab.toNat + (if tb then s1.toNat else 0) + c) % 2 == 1) := by
    rw [beq_toNat, UInt64.toNat_mod, hcbSum]; rfl
  rw [hdiv_beq, hk_div, sel18_eq c (by omega), hk_mod, hmod_beq]
  by_cases hz : ((ab.toNat + (if tb then s1.toNat else 0) + c) / 2 == t) = true
  · rw [ite_eq_left hz, ite_eq_left hz]
    generalize ((ab.toNat + (if tb then s1.toNat else 0) + c) % 2 == 1) = q
    cases tb <;> cases q <;> simp [pick, mul_def] <;> grind
  · rw [ite_eq_right hz, ite_eq_right hz]

private theorem list18 (L : List E) (h : L.length = 18) :
    L = [L.getD 0 0, L.getD 1 0, L.getD 2 0, L.getD 3 0, L.getD 4 0, L.getD 5 0,
      L.getD 6 0, L.getD 7 0, L.getD 8 0, L.getD 9 0, L.getD 10 0, L.getD 11 0,
      L.getD 12 0, L.getD 13 0, L.getD 14 0, L.getD 15 0, L.getD 16 0, L.getD 17 0] := by
  match L, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17], _ => rfl

private theorem cbStep_list (s1 : UInt64) (hs1 : s1.toNat ≤ 17) (ab : Bool) (zu e0 e1 : Model env)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 : Model env) :
    KeyWeight.cbStep [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17]
        s1.toNat ab zu e0 e1 =
      [(cbState (H := Model env) 0 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 : E),
       cbState 1 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 2 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 3 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 4 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 5 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 6 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 7 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 8 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 9 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 10 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 11 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 12 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 13 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 14 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 15 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 16 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17,
       cbState 17 s1 ab e0 (Ops.mul e0 zu) e1 (Ops.mul e1 zu) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17] := by
  have hl : (KeyWeight.cbStep [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17]
      s1.toNat ab zu e0 e1).length = 18 := by simp [KeyWeight.cbStep]
  rw [list18 _ hl]
  simp only [
    ← cbState_eq 0 (by decide) s1 hs1, ← cbState_eq 1 (by decide) s1 hs1,
    ← cbState_eq 2 (by decide) s1 hs1, ← cbState_eq 3 (by decide) s1 hs1,
    ← cbState_eq 4 (by decide) s1 hs1, ← cbState_eq 5 (by decide) s1 hs1,
    ← cbState_eq 6 (by decide) s1 hs1, ← cbState_eq 7 (by decide) s1 hs1,
    ← cbState_eq 8 (by decide) s1 hs1, ← cbState_eq 9 (by decide) s1 hs1,
    ← cbState_eq 10 (by decide) s1 hs1, ← cbState_eq 11 (by decide) s1 hs1,
    ← cbState_eq 12 (by decide) s1 hs1, ← cbState_eq 13 (by decide) s1 hs1,
    ← cbState_eq 14 (by decide) s1 hs1, ← cbState_eq 15 (by decide) s1 hs1,
    ← cbState_eq 16 (by decide) s1 hs1, ← cbState_eq 17 (by decide) s1 hs1]
  rfl

private theorem cbRun_compiled_eq (z zw wd zOff s1 hb hn steps : UInt64)
    (hs1 : s1.toNat ≤ 17) (hwd : wd.toNat ≤ 64) (hsh : zOff.toNat + steps.toNat < 2 ^ 16) :
    ∀ (a u : UInt64) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 : Model env),
      a.toNat < 2 ^ 63 → u.toNat ≤ steps.toNat →
      (cbRun (H := Model env) z zw wd zOff s1 hb hn steps a u
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 : E) =
        KeyWeight.cbRun s1.toNat (steps.toNat - u.toNat) (wd.toNat - (zOff.toNat + u.toNat)) a.toNat
          ((pv env.x z zw zw).drop (zOff.toNat + u.toNat)) ((pv env.x hb hn hn).drop u.toNat)
          [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17] := by
  intro a u d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 ha hu
  induction a, u, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17
    using @cbRun.induct (Model env) (instModel env) z zw wd zOff s1 hb hn steps with
  | case1 a u d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 h
      zu e0 e1 p00 p01 p10 p11 ab ih =>
    rw [cbRun, dite_eq_left_of_eq_true (eq_true h)]
    have hu' : u.toNat < steps.toNat := UInt64.lt_iff_toNat_lt.1 h
    have ha2 : (a / 2).toNat < 2 ^ 63 := by rw [UInt64.toNat_div]; show a.toNat / 2 < _; omega
    have hu1 : (u + 1).toNat = u.toNat + 1 := toNat_succ h
    dsimp only
    simp only [zu, e0, e1, p00, p01, p10, p11, ab] at ih
    refine Eq.trans (ih ha2 (by rw [hu1]; omega)) ?_
    have hrem : steps.toNat - u.toNat = (steps.toNat - (u.toNat + 1)) + 1 := by omega
    rw [hu1, hrem, KeyWeightFast.cbRun_succ]
    have hab' : (a % 2 == 1) = (a.toNat % 2 == 1) := by
      rw [beq_toNat, UInt64.toNat_mod]; rfl
    have ha_div : (a / 2).toNat = a.toNat / 2 := UInt64.toNat_div a 2
    have hzu_add : (zOff + u).toNat = zOff.toNat + u.toNat := add_toNat (by omega)
    have hzu_eq : (zu : E) = if 0 < wd.toNat - (zOff.toNat + u.toNat) then
        ((pv env.x z zw zw).drop (zOff.toNat + u.toNat)).getD 0 0 else 1 := by
      dsimp only [zu]
      simp only [UInt64.lt_iff_toNat_lt, hzu_add]
      by_cases hlt : zOff.toNat + u.toNat < wd.toNat
      · have hpos : 0 < wd.toNat - (zOff.toNat + u.toNat) := by omega
        simp only [hlt, hpos, ↓reduceIte]
        rw [← pv_getD_full z zw (zOff + u), hzu_add]
        cases hdrop : (pv env.x z zw zw).drop (zOff.toNat + u.toNat) with
        | nil =>
          have hge : (pv env.x z zw zw).length ≤ zOff.toNat + u.toNat :=
            List.drop_eq_nil_iff.1 hdrop
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
        | cons x xs =>
          have hlt_len : zOff.toNat + u.toNat < (pv env.x z zw zw).length :=
            Nat.lt_of_not_le fun hcon => by
              rw [List.drop_eq_nil_of_le hcon] at hdrop; cases hdrop
          have := List.drop_eq_getElem_cons hlt_len
          rw [hdrop] at this
          injection this with hx _
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len, hx]; rfl
      · have h0 : ¬ 0 < wd.toNat - (zOff.toNat + u.toNat) := by omega
        simp only [hlt, h0, ↓reduceIte]; exact env.gf1
    have he_eq : (e0 : E) = KeyWeightFast.headBit ((pv env.x hb hn hn).drop u.toNat) false ∧
      (e1 : E) = KeyWeightFast.headBit ((pv env.x hb hn hn).drop u.toNat) true := by
      dsimp only [e0, e1]
      simp only [UInt64.lt_iff_toNat_lt]
      by_cases hlt : u.toNat < hn.toNat
      · rw [coord_drop hb hn u hlt]
        simp only [hlt, ↓reduceIte, eqBit_eq]
        exact ⟨rfl, rfl⟩
      · rw [List.drop_eq_nil_of_le (by simp; omega)]
        simp only [hlt, ↓reduceIte]
        exact ⟨env.gf1, env.gf1⟩
    have hw_sub : wd.toNat - (zOff.toNat + (u.toNat + 1)) = (wd.toNat - (zOff.toNat + u.toNat)) - 1 := by omega
    have hzd : (pv env.x z zw zw).drop (zOff.toNat + (u.toNat + 1)) =
        ((pv env.x z zw zw).drop (zOff.toNat + u.toNat)).drop 1 := by
      rw [List.drop_drop, Nat.add_assoc]
    have hhd : (pv env.x hb hn hn).drop (u.toNat + 1) = ((pv env.x hb hn hn).drop u.toNat).drop 1 := by
      rw [List.drop_drop]
    dsimp only [zu] at hzu_eq
    dsimp only [e0, e1] at he_eq
    rw [hab', ha_div, hw_sub, hzd, hhd, ← cbStep_list s1 hs1 (a.toNat % 2 == 1), hzu_eq, he_eq.1, he_eq.2]
  | case2 a u d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 h =>
    rw [cbRun, dite_eq_right_of_eq_false (eq_false h)]
    have hueq : u.toNat = steps.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.2 h; omega
    have hrem0 : steps.toNat - u.toNat = 0 := by omega
    rw [hrem0, hueq, KeyWeightFast.cbRun_zero]
    have hs1_add : (s1 + 1).toNat = s1.toNat + 1 := add_toNat (by show s1.toNat + 1 < _; omega)
    rw [sum_eq, hs1_add]
    apply sumMap_congr
    intro c hc
    have hc' := List.mem_range.1 hc
    have hco : (UInt64.ofNat c).toNat = c := ofNat_toNat (by omega)
    rw [mul_def, sel18_eq c (by omega)]
    congr 1
    have hsh_add : (zOff + steps).toNat = zOff.toNat + steps.toNat := add_toNat (by omega)
    have hac_add : (a + UInt64.ofNat c).toNat = a.toNat + c := add_known hco (by omega)
    by_cases hlt : zOff.toNat + steps.toNat < wd.toNat
    · have hsh64 : zOff.toNat + steps.toNat < 64 := by omega
      have hcond : (zOff + steps < wd && zOff + steps < 64) = true := by
        simp [UInt64.lt_iff_toNat_lt, hsh_add, hlt, hsh64]
      simp only [hcond, ↓reduceIte]
      rw [mono0_eq, UInt64.toNat_mul, hac_add, pow2_toNat _ (by rw [hsh_add]; exact hsh64), hsh_add,
        mono_mod_two_pow64 _ _ _ hwd, mono_mul_pow2_eq]
      simp [hlt]
    · have hcond : (zOff + steps < wd && zOff + steps < 64) = false := by
        simp [UInt64.lt_iff_toNat_lt, hsh_add, hlt]
      have hsub0 : wd.toNat - (zOff.toNat + steps.toNat) = 0 := by omega
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rw [hsub0, KeyWeightFast.mono_zero_width]; exact env.gf1

private theorem cbBlock_compiled_eq (z zw wd zOff s1 hb hn a b sh : UInt64)
    (hs1 : s1.toNat ≤ 17) (hwd : wd.toNat ≤ 64) (hsh : zOff.toNat + sh.toNat < 2 ^ 16)
    (hsh64 : sh.toNat < 64) (ha : a.toNat < 2 ^ 63) (hhn : hn.toNat < 2 ^ 62)
    (hdvd : b.toNat % 2 ^ sh.toNat = 0) :
    (cbBlock (H := Model env) z zw wd zOff s1 hb hn a b sh : E) =
      sumMap (List.range (2 ^ sh.toNat)) fun t =>
        KeyWeight.mono ((pv env.x z zw zw).drop zOff.toNat) (wd.toNat - zOff.toNat) (a.toNat + t * s1.toNat) *
          KeyWeight.eqIdx (pv env.x hb hn hn) (b.toNat + t) := by
  unfold cbBlock
  rw [mul_def, eqIdx0_eq, cbRun_compiled_eq z zw wd zOff s1 hb hn sh hs1 hwd hsh a 0
    one zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero zero
    ha (Nat.zero_le _)]
  simp only [UInt64.toNat_zero, Nat.sub_zero, Nat.add_zero, List.drop_zero, one_def, zero_def]
  have hdr_hb : (pv env.x hb hn hn).drop sh.toNat = pv env.x (hb + sh) (sub0 hn sh) (sub0 hn sh) :=
    pv_drop_k hb hn sh (by omega) (by omega)
  have hdiv : (b / pow2 sh).toNat = b.toNat / 2 ^ sh.toNat := by
    rw [UInt64.toNat_div, pow2_toNat sh hsh64]
  rw [← hdr_hb, hdiv]
  have hinit : [(1 : E), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] =
      (List.range 18).map fun c => if c == 0 then (1 : E) else 0 := by
    simp [List.range, List.range.loop]
  rw [hinit]
  exact KeyWeightFast.cbBlock_eq ((pv env.x z zw zw).drop zOff.toNat) (wd.toNat - zOff.toNat) s1.toNat hs1
    (pv env.x hb hn hn) a.toNat b.toNat sh.toNat hdvd

private theorem dyadicRun_compiled_eq (z zw wd zOff s1 hb hn : UInt64)
    (hs1 : s1.toNat ≤ 17) (hwd : wd.toNat ≤ 64) (hzOff : zOff.toNat < 64) (hhn : hn.toNat < 2 ^ 62) :
    ∀ (a b count : UInt64) (acc : Model env),
      a.toNat + count.toNat * s1.toNat < 2 ^ 63 →
      b.toNat + count.toNat < 2 ^ 63 →
      (dyadicRun (H := Model env) z zw wd zOff s1 hb hn a b count acc : E) =
        (acc : E) + sumMap (List.range count.toNat) fun i =>
          KeyWeight.mono ((pv env.x z zw zw).drop zOff.toNat) (wd.toNat - zOff.toNat) (a.toNat + i * s1.toNat) *
            KeyWeight.eqIdx (pv env.x hb hn hn) (b.toNat + i) := by
  intro a b count acc ha hb_bound
  induction a, b, count, acc using @dyadicRun.induct (Model env) (instModel env) z zw wd zOff s1 hb hn with
  | case1 a b count acc h sh step ih =>
    rw [dyadicRun, dite_eq_left_of_eq_true (eq_true h)]
    dsimp only [sh, step] at ih ⊢
    have hsh_props : (validShift b count).toNat < 64 ∧
        2 ^ (validShift b count).toNat ≤ count.toNat ∧
        b.toNat % 2 ^ (validShift b count).toNat = 0 := by
      unfold validShift
      split
      · rename_i hif
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt,
          UInt64.le_iff_toNat_le] at hif
        obtain ⟨⟨h1, h2⟩, h3⟩ := hif
        have hp : (pow2 (bestShift b count)).toNat = 2 ^ (bestShift b count).toNat :=
          pow2_toNat _ h1
        have hm : b.toNat % 2 ^ (bestShift b count).toNat = 0 := by
          have := congrArg UInt64.toNat h3
          simpa [UInt64.toNat_mod, hp] using this
        rw [hp] at h2
        exact ⟨h1, h2, hm⟩
      · have hc : 0 < count.toNat := UInt64.lt_iff_toNat_lt.1 h
        exact ⟨by decide, hc, Nat.mod_one _⟩
    obtain ⟨hsh64, hstep_le, hdvd⟩ := hsh_props
    have hstep_toNat : (pow2 (validShift b count)).toNat = 2 ^ (validShift b count).toNat :=
      pow2_toNat _ hsh64
    have hstep_s1 : (pow2 (validShift b count) * s1).toNat =
        2 ^ (validShift b count).toNat * s1.toNat := by
      rw [mul_toNat (by rw [hstep_toNat]; have := Nat.mul_le_mul_right s1.toNat hstep_le; omega), hstep_toNat]
    have ha_next : (a + pow2 (validShift b count) * s1).toNat =
        a.toNat + 2 ^ (validShift b count).toNat * s1.toNat := by
      rw [add_toNat (by rw [hstep_s1]; have := Nat.mul_le_mul_right s1.toNat hstep_le; omega), hstep_s1]
    have hb_next : (b + pow2 (validShift b count)).toNat =
        b.toNat + 2 ^ (validShift b count).toNat := by
      rw [add_toNat (by rw [hstep_toNat]; omega), hstep_toNat]
    have hc_next : (count - pow2 (validShift b count)).toNat =
        count.toNat - 2 ^ (validShift b count).toNat := by
      rw [sub_toNat (by rw [hstep_toNat]; exact hstep_le), hstep_toNat]
    have ha_bound' : (a + pow2 (validShift b count) * s1).toNat +
        (count - pow2 (validShift b count)).toNat * s1.toNat < 2 ^ 63 := by
      rw [ha_next, hc_next]
      have : a.toNat + 2 ^ (validShift b count).toNat * s1.toNat +
          (count.toNat - 2 ^ (validShift b count).toNat) * s1.toNat =
          a.toNat + count.toNat * s1.toNat := by
        rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hstep_le]
      omega
    have hb_bound' : (b + pow2 (validShift b count)).toNat +
        (count - pow2 (validShift b count)).toNat < 2 ^ 63 := by
      rw [hb_next, hc_next]; omega
    rw [ih ha_bound' hb_bound', add_def,
      cbBlock_compiled_eq z zw wd zOff s1 hb hn a b (validShift b count) hs1 hwd (by omega) hsh64
        (by omega) hhn hdvd, ha_next, hb_next, hc_next]
    have hcnt_split : count.toNat =
        2 ^ (validShift b count).toNat + (count.toNat - 2 ^ (validShift b count).toNat) := by omega
    conv => rhs; rw [hcnt_split, KeyWeightFast.sumMap_range_add]
    have hshift : (sumMap (List.range (count.toNat - 2 ^ (validShift b count).toNat)) fun i =>
        KeyWeight.mono ((pv env.x z zw zw).drop zOff.toNat) (wd.toNat - zOff.toNat)
          (a.toNat + 2 ^ (validShift b count).toNat * s1.toNat + i * s1.toNat) *
        KeyWeight.eqIdx (pv env.x hb hn hn) (b.toNat + 2 ^ (validShift b count).toNat + i)) =
      (sumMap (List.range (count.toNat - 2 ^ (validShift b count).toNat)) fun i =>
        KeyWeight.mono ((pv env.x z zw zw).drop zOff.toNat) (wd.toNat - zOff.toNat)
          (a.toNat + (2 ^ (validShift b count).toNat + i) * s1.toNat) *
        KeyWeight.eqIdx (pv env.x hb hn hn) (b.toNat + (2 ^ (validShift b count).toNat + i))) := by
      apply sumMap_congr
      intro i _
      rw [Nat.add_mul, ← Nat.add_assoc, ← Nat.add_assoc]
    rw [hshift]; grind
  | case2 a b count acc h =>
    rw [dyadicRun, dite_eq_right_of_eq_false (eq_false h)]
    have hc0 : count.toNat = 0 := by
      have := mt UInt64.lt_iff_toNat_lt.2 h
      simp at this; exact this
    rw [hc0]; simp [KeyWeight.sumMap]; grind

private theorem monoEqApCore_compiled_eq (z zw wd hb hn off s1 base s2 count : UInt64)
    (hwd : wd.toNat ≤ 64) (hhn : hn.toNat < 64)
    (h1 : off.toNat + count.toNat * s1.toNat < 2 ^ 63)
    (h2 : base.toNat + count.toNat * s2.toNat < 2 ^ 63) :
    (monoEqApCore (H := Model env) z zw wd hb hn off s1 base s2 count : E) =
      sumMap (List.range count.toNat) fun i =>
        KeyWeight.mono (pv env.x z zw zw) wd.toNat (off.toNat + i * s1.toNat) *
          KeyWeight.eqIdx (pv env.x hb hn hn) (base.toNat + i * s2.toNat) := by
  unfold monoEqApCore
  let k1 : UInt64 := if ctz s1 < 64 && s1 % pow2 (ctz s1) == 0 then ctz s1 else 0
  let s1' : UInt64 := s1 / pow2 k1
  let k2 : UInt64 := if ctz s2 < 64 && s2 % pow2 (ctz s2) == 0 then ctz s2 else 0
  let s2' : UInt64 := s2 / pow2 k2
  have hk1_props : k1.toNat < 64 ∧ s1.toNat % 2 ^ k1.toNat = 0 := by
    dsimp only [k1]
    split
    · rename_i hif
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, beq_iff_eq] at hif
      have hp := pow2_toNat (ctz s1) hif.1
      have hm := congrArg UInt64.toNat hif.2
      rw [UInt64.toNat_mod, hp] at hm
      exact ⟨hif.1, hm⟩
    · exact ⟨by decide, Nat.mod_one _⟩
  have hk2_props : k2.toNat < 64 ∧ s2.toNat % 2 ^ k2.toNat = 0 := by
    dsimp only [k2]
    split
    · rename_i hif
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, beq_iff_eq] at hif
      have hp := pow2_toNat (ctz s2) hif.1
      have hm := congrArg UInt64.toNat hif.2
      rw [UInt64.toNat_mod, hp] at hm
      exact ⟨hif.1, hm⟩
    · exact ⟨by decide, Nat.mod_one _⟩
  change (if (0 < s1' && s1' ≤ 17 && s2' == 1) = true then
      Ops.mul (H := Model env) (Ops.mul (H := Model env) (mono0 (H := Model env) z zw wd (off % pow2 (min wd k1)))
          (eqIdx0 (H := Model env) hb (min k2 hn) (base % pow2 k2)))
        (dyadicRun (H := Model env) z zw wd k1 s1' (hb + k2) (sub0 hn k2) (off / pow2 k1) (base / pow2 k2) count zero)
    else sum (H := Model env) count fun i =>
      Ops.mul (H := Model env) (mono0 (H := Model env) z zw wd (off + i * s1)) (eqIdx0 (H := Model env) hb hn (base + i * s2))) = _
  by_cases hfast : (0 < s1' && s1' ≤ 17 && s2' == 1) = true
  · rw [ite_eq_left hfast]
    have hfast' := hfast
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, beq_iff_eq] at hfast'
    obtain ⟨⟨_, hs1'_le⟩, hs2'_one⟩ := hfast'
    have hs1'_le17 : s1'.toNat ≤ 17 := hs1'_le
    have hp1 : (pow2 k1).toNat = 2 ^ k1.toNat := pow2_toNat k1 hk1_props.1
    have hp2 : (pow2 k2).toNat = 2 ^ k2.toNat := pow2_toNat k2 hk2_props.1
    have hmin_wk1 : (min wd k1).toNat < 64 := by rw [min_toNat]; omega
    have hp_min : (pow2 (min wd k1)).toNat = 2 ^ min wd.toNat k1.toNat := by
      rw [pow2_toNat _ hmin_wk1, min_toNat]
    have hs1_eq : s1.toNat = 2 ^ k1.toNat * s1'.toNat := by
      have : s1'.toNat = s1.toNat / 2 ^ k1.toNat := by
        dsimp only [s1']; rw [UInt64.toNat_div, hp1]
      rw [this]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk1_props.2)).symm
    have hs2_eq : s2.toNat = 2 ^ k2.toNat := by
      have : s2.toNat / 2 ^ k2.toNat = 1 := by
        have := congrArg UInt64.toNat hs2'_one
        dsimp only [s2'] at this
        rwa [UInt64.toNat_div, hp2] at this
      have h := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk2_props.2)
      rw [this, Nat.mul_one] at h
      exact h.symm
    have ha_bound : (off / pow2 k1).toNat + count.toNat * s1'.toNat < 2 ^ 63 := by
      rw [UInt64.toNat_div, hp1]
      have hpos : 0 < 2 ^ k1.toNat := Nat.two_pow_pos _
      have : (off.toNat / 2 ^ k1.toNat + count.toNat * s1'.toNat) * 2 ^ k1.toNat ≤
          off.toNat + count.toNat * s1.toNat := by
        rw [Nat.add_mul, hs1_eq]
        have := Nat.div_mul_le_self off.toNat (2 ^ k1.toNat)
        have hm : count.toNat * s1'.toNat * 2 ^ k1.toNat = count.toNat * (2 ^ k1.toNat * s1'.toNat) := by
          rw [Nat.mul_assoc, Nat.mul_comm s1'.toNat]
        omega
      have h263 : 2 ^ 63 ≤ 2 ^ 63 * 2 ^ k1.toNat := Nat.le_mul_of_pos_right _ hpos
      exact Nat.lt_of_mul_lt_mul_right (a := 2 ^ k1.toNat) (by omega)
    have hb_bound : (base / pow2 k2).toNat + count.toNat < 2 ^ 63 := by
      rw [UInt64.toNat_div, hp2]
      have hpos : 0 < 2 ^ k2.toNat := Nat.two_pow_pos _
      have : (base.toNat / 2 ^ k2.toNat + count.toNat) * 2 ^ k2.toNat ≤
          base.toNat + count.toNat * s2.toNat := by
        rw [Nat.add_mul, hs2_eq]
        have := Nat.div_mul_le_self base.toNat (2 ^ k2.toNat)
        omega
      have h263 : 2 ^ 63 ≤ 2 ^ 63 * 2 ^ k2.toNat := Nat.le_mul_of_pos_right _ hpos
      exact Nat.lt_of_mul_lt_mul_right (a := 2 ^ k2.toNat) (by omega)
    change ((mono0 (H := Model env) z zw wd (off % pow2 (min wd k1)) : E) *
        (eqIdx0 (H := Model env) hb (min k2 hn) (base % pow2 k2) : E)) *
        (dyadicRun (H := Model env) z zw wd k1 s1' (hb + k2) (sub0 hn k2)
          (off / pow2 k1) (base / pow2 k2) count zero : E) = _
    rw [mono0_eq, UInt64.toNat_mod, hp_min, mono_mod_min_eq,
      eqIdx0_eq, UInt64.toNat_mod, hp2, ← pv_take_min,
      dyadicRun_compiled_eq z zw wd k1 s1' (hb + k2) (sub0 hn k2) hs1'_le17 hwd hk1_props.1
        (by rw [sub0_toNat]; omega) (off / pow2 k1) (base / pow2 k2) count zero ha_bound hb_bound,
      zero_def, UInt64.toNat_div off (pow2 k1), hp1, UInt64.toNat_div base (pow2 k2), hp2,
      ← pv_drop_k hb hn k2 (by omega) (by omega)]
    rw [show (0 : E) + sumMap (List.range count.toNat) (fun i =>
          KeyWeight.mono ((pv env.x z zw zw).drop k1.toNat) (wd.toNat - k1.toNat)
            (off.toNat / 2 ^ k1.toNat + i * s1'.toNat) *
          KeyWeight.eqIdx ((pv env.x hb hn hn).drop k2.toNat) (base.toNat / 2 ^ k2.toNat + i)) =
        sumMap (List.range count.toNat) (fun i =>
          KeyWeight.mono ((pv env.x z zw zw).drop k1.toNat) (wd.toNat - k1.toNat)
            (off.toNat / 2 ^ k1.toNat + i * s1'.toNat) *
          KeyWeight.eqIdx ((pv env.x hb hn hn).drop k2.toNat) (base.toNat / 2 ^ k2.toNat + i)) by grind,
      ← KeyWeightFast.sumMap_mul_left]
    apply sumMap_congr
    intro i _
    have hoff_i : off.toNat + i * s1.toNat =
        off.toNat % 2 ^ k1.toNat + 2 ^ k1.toNat * (off.toNat / 2 ^ k1.toNat + i * s1'.toNat) := by
      have hd := Nat.div_add_mod off.toNat (2 ^ k1.toNat)
      have he : i * s1.toNat = 2 ^ k1.toNat * (i * s1'.toNat) := by
        conv => lhs; rw [hs1_eq]
        exact Nat.mul_left_comm ..
      rw [he, Nat.mul_add]; omega
    have hbase_i : base.toNat + i * s2.toNat =
        base.toNat % 2 ^ k2.toNat + 2 ^ k2.toNat * (base.toNat / 2 ^ k2.toNat + i) := by
      have hd := Nat.div_add_mod base.toNat (2 ^ k2.toNat)
      rw [hs2_eq, Nat.mul_add, Nat.mul_comm i]; omega
    conv => rhs; rw [hoff_i, hbase_i, KeyWeightFast.mono_split_pow2 k1.toNat _ wd.toNat off.toNat,
      KeyWeightFast.eqIdx_split_pow2 k2.toNat _ base.toNat]
    grind
  · rw [ite_eq_right hfast, sum_eq]
    apply sumMap_congr
    intro i hi
    have hi' := List.mem_range.1 hi
    have hio : (UInt64.ofNat i).toNat = i := ofNat_toNat_lt' hi'
    have ho_i : (off + UInt64.ofNat i * s1).toNat = off.toNat + i * s1.toNat := by
      have hm : i * s1.toNat ≤ count.toNat * s1.toNat := Nat.mul_le_mul_right _ (Nat.le_of_lt hi')
      rw [add_toNat (by rw [mul_toNat (by rw [hio]; omega), hio]; omega),
        mul_toNat (by rw [hio]; omega), hio]
    have hb_i : (base + UInt64.ofNat i * s2).toNat = base.toNat + i * s2.toNat := by
      have hm : i * s2.toNat ≤ count.toNat * s2.toNat := Nat.mul_le_mul_right _ (Nat.le_of_lt hi')
      rw [add_toNat (by rw [mul_toNat (by rw [hio]; omega), hio]; omega),
        mul_toNat (by rw [hio]; omega), hio]
    rw [mul_def, mono0_eq, eqIdx0_eq, ho_i, hb_i]

theorem monoEqAp_compiled_eq (z zw wd hb hn off s1 base s2 count : UInt64)
    (hwd : wd.toNat ≤ 64) (hhn : hn.toNat < 64)
    (h1 : off.toNat + count.toNat * s1.toNat < 2 ^ 63)
    (h2 : base.toNat + count.toNat * s2.toNat < 2 ^ 63)
    (hcnt : count.toNat < 2 ^ 62) :
    (monoEqAp (H := Model env) z zw wd hb hn off s1 base s2 count : E) =
      sumMap (List.range count.toNat) fun i =>
        KeyWeight.mono (pv env.x z zw zw) wd.toNat (off.toNat + i * s1.toNat) *
          KeyWeight.eqIdx (pv env.x hb hn hn) (base.toNat + i * s2.toNat) := by
  unfold monoEqAp
  by_cases hc0 : count.toNat = 0
  · have : count = 0 := UInt64.toNat_inj.1 hc0
    simp [this, KeyWeight.sumMap]
  have hc0b : (count == 0) = false := by rw [beq_toNat]; simpa using hc0
  rw [hc0b]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hc1 : count.toNat = 1
  · have : count = 1 := UInt64.toNat_inj.1 hc1
    subst this
    have hr1 : List.range (1 : UInt64).toNat = [0] := rfl
    simp only [beq_self_eq_true, ↓reduceIte, mul_def, mono0_eq, eqIdx0_eq, hr1,
      KeyWeightFast.sumMap_cons, KeyWeightFast.sumMap_nil, Nat.zero_mul, Nat.add_zero]
    grind
  have hc1b : (count == 1) = false := by rw [beq_toNat]; simpa using hc1
  rw [hc1b]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hs12 : s1 = 0 ∧ s2 = 0
  · obtain ⟨rfl, rfl⟩ := hs12
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
    have hmod2 : (count % 2 == 1) = (count.toNat % 2 == 1) := by
      rw [beq_toNat, UInt64.toNat_mod]; rfl
    rw [hmod2, KeyWeightFast.sumMap_const_char2, mul_def, mono0_eq, eqIdx0_eq, zero_def]
  have hs12b : (s1 == 0 && s2 == 0) = false := by
    by_cases hs1z : s1 = 0
    · have hs2nz : s2 ≠ 0 := fun h => hs12 ⟨hs1z, h⟩
      simp [hs1z, beq_eq_false_iff_ne.2 hs2nz]
    · simp [beq_eq_false_iff_ne.2 hs1z]
  rw [hs12b]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hs1z : s1 = 0
  · subst hs1z
    simp only [beq_self_eq_true, ↓reduceIte, mul_def, mono0_eq, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
    rw [monoEqApCore_compiled_eq z zw 0 hb hn 0 1 base s2 count (by simp) hhn
      (by simp; omega) h2, ← KeyWeightFast.sumMap_mul_left]
    apply sumMap_congr
    intro i _
    simp only [UInt64.toNat_zero, KeyWeightFast.mono_zero_width]; grind
  have hs1zb : (s1 == 0) = false := beq_eq_false_iff_ne.2 hs1z
  rw [hs1zb]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hs2z : s2 = 0
  · subst hs2z
    simp only [beq_self_eq_true, ↓reduceIte, mul_def, eqIdx0_eq, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]
    rw [monoEqApCore_compiled_eq z zw wd hb 0 off s1 0 1 count hwd (by simp)
      h1 (by simp; omega), ← KeyWeightFast.sumMap_mul_left]
    apply sumMap_congr
    intro i _
    rw [show pv env.x hb 0 0 = [] from rfl, KeyWeightFast.eqIdx_nil]; grind
  have hs2zb : (s2 == 0) = false := beq_eq_false_iff_ne.2 hs2z
  rw [hs2zb]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact monoEqApCore_compiled_eq z zw wd hb hn off s1 base s2 count hwd hhn h1 h2

private theorem bitsOf_le64 (u : UInt64) : (bitsOf u).toNat ≤ 64 := by
  rw [bitsOf_eq]
  unfold KeyWeight.bitsOf
  split
  · simp
  · rename_i hn0
    have := (Nat.log2_lt hn0).2 u.toNat_lt
    omega

private theorem trLiftWidth_le64 : (trLiftWidth (Model env)).toNat ≤ 64 := bitsOf_le64 _
private theorem sqLiftWidth_le64 : (sqLiftWidth (Model env)).toNat ≤ 64 := bitsOf_le64 _

theorem monoEqAp_to_spec (z zw wd hb hn off s1 base s2 count : UInt64)
    (hwd : wd.toNat ≤ 64) (hhn : hn.toNat < 64)
    (h1 : off.toNat + count.toNat * s1.toNat < 2 ^ 63)
    (h2 : base.toNat + count.toNat * s2.toNat < 2 ^ 63)
    (hcnt : count.toNat < 2 ^ 62) :
    (monoEqAp (H := Model env) z zw wd hb hn off s1 base s2 count : E) =
      KeyWeight.monoEqAp (pv env.x z zw zw) wd.toNat (pv env.x hb hn hn)
        off.toNat s1.toNat base.toNat s2.toNat count.toNat :=
  (monoEqAp_compiled_eq z zw wd hb hn off s1 base s2 count hwd hhn h1 h2 hcnt).trans
    (KeyWeightFast.monoEqAp_eq_sum (pv env.x z zw zw) wd.toNat (pv env.x hb hn hn)
      off.toNat s1.toNat base.toNat s2.toNat count.toNat).symm

attribute [local irreducible] Dsig.Sheetpan.KeyWeightC.monoEqAp KeyWeight.monoEqAp

theorem trTarget_eq (z zw : UInt64) (eta : Model env) (hs : TrSmall env.w) :
    (trTarget (H := Model env) z zw eta : E) =
      KeyWeight.trTarget env.c (decTranscript env.w) (pv env.x z zw zw) eta := by
  rw [← KeyWeightFast.trTargetFast_eq]
  have hw64 := trLiftWidth_le64 (env := env)
  have htc := hs.tCalls
  unfold trTarget KeyWeight.trTargetFast KeyWeight.monoAp
  dsimp only
  simp only [rd_eq, mono_eq, add_def, mul_def, gf_def]
  congr 2
  · rw [trLiftWidth_eq hs, sum_eq]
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
    rw [monoEqAp_to_spec _ _ _ _ _ _ _ _ _ _ hw64 (by decide)
      (by simp; show (env.w 24).toNat * 16 < _; omega) (by simp; omega) (by omega),
      trLiftWidth_eq hs]
    rfl
  · rw [sum_eq]
    simp only [decTranscript]
    rw [sumMap_recs']
    apply sumMap_congr
    intro k hk
    have hk := List.mem_range.1 hk
    obtain ⟨h1, h2, h3, h4⟩ := hs.pads _ (by simp only [decTranscript]; exact mem_recs.2 ⟨k, hk, rfl⟩)
    simp only [decPadRun] at h1 h2 h3 h4 ⊢
    have m := lt28_mul h3 h2
    have m16 := Nat.mul_assoc (env.w (env.w 26 + 4 * UInt64.ofNat k + 2)).toNat
      (env.w (env.w 26 + 4 * UInt64.ofNat k + 1)).toNat 16
    have ep0 : (env.w (env.w 26 + 4 * UInt64.ofNat k) * 16).toNat =
        (env.w (env.w 26 + 4 * UInt64.ofNat k)).toNat * 16 :=
      mul_toNat (by show _ * 16 < _; omega)
    have ep1 : (env.w (env.w 26 + 4 * UInt64.ofNat k + 1) * 16).toNat =
        (env.w (env.w 26 + 4 * UInt64.ofNat k + 1)).toNat * 16 :=
      mul_toNat (by show _ * 16 < _; omega)
    by_cases h16 : (env.w (env.w 26 + 4 * UInt64.ofNat k + 3)).toNat = 16
    · have h16u : env.w (env.w 26 + 4 * UInt64.ofNat k + 3) = 16 := UInt64.toNat_inj.1 h16
      simp only [h16u, h16, beq_self_eq_true, ↓reduceIte, mul_def]
      congr 1
      rw [monoEqAp_to_spec _ _ _ _ _ _ _ _ _ _ hw64 (by decide)
        (by rw [ep0, ep1]; omega) (by simp; omega) (by omega),
        trLiftWidth_eq hs, ep0, ep1]
      rfl
    · have h16b : (env.w (env.w 26 + 4 * UInt64.ofNat k + 3) == 16) = false := by
        rw [beq_toNat]; simpa using h16
      have epk : (env.w (env.w 26 + 4 * UInt64.ofNat k) * 16 + env.w (env.w 26 + 4 * UInt64.ofNat k + 3)).toNat =
          (env.w (env.w 26 + 4 * UInt64.ofNat k)).toNat * 16 + (env.w (env.w 26 + 4 * UInt64.ofNat k + 3)).toNat :=
        by rw [add_toNat (by rw [ep0]; omega), ep0]
      simp only [h16b, h16, Bool.false_eq_true, ↓reduceIte]
      rw [monoEqAp_to_spec _ _ _ _ _ _ _ _ _ _ hw64 (by decide)
        (by rw [epk, ep1]; omega) (by simp; omega) (by omega),
        trLiftWidth_eq hs, epk, ep1]
      rfl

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
  have hw64 := trLiftWidth_le64 (env := env)
  have h6 : (pv env.x hb hn hn).drop 6 = pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6) :=
    pv_drop_k (k := 6) _ _ (by omega) (by decide)
  have h11' : (pv env.x hb hn hn).drop 11 = pv env.x (hb + 11) (sub0 hn 11) (sub0 hn 11) :=
    pv_drop_k (k := 11) _ _ (by omega) (by decide)
  have e5 : (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6)).take 5 =
      pv env.x (hb + 6) (min 5 (sub0 hn 6)) (min 5 (sub0 hn 6)) := pv_take_min (k := 5) _ _
  rw [← KeyWeightFast.trWeightFast_eq]
  unfold trWeight restartSum KeyWeight.trWeightFast
  dsimp only
  simp only [rd_eq, add_def, mul_def, zero_def, one_def, eqIdx_def]
  rw [tildeGf_eq _ _ _ (by omega), h6, h11', e5]
  congr 2
  congr 1
  · -- the chain
    by_cases h24 : (env.w 24).toNat = 0
    · have : env.w 24 = 0 := UInt64.toNat_inj.1 h24
      simp [this, decTranscript]
    have h24' : (env.w 24 == 0) = false := by simp [beq_toNat, h24]
    have h24'' : ¬ (decTranscript env.w).tCalls = 0 := h24
    simp only [h24', h24'', Bool.false_eq_true, ↓reduceIte, add_def, mul_def]
    congr 1
    · rw [vat_getD' hb hn 10 10 rfl, prod_eq]
      congr 2
      apply prodMap_congr
      intro i hi
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have hi := List.mem_range.1 hi
      have hi' : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
      rw [vat_getD' hb hn (6 + UInt64.ofNat i) (6 + i) (by rw [add_toNat (by rw [hi']; show 6 + _ < _; omega), hi']; rfl),
        vat_getD' z zw (UInt64.ofNat i) i hi']
    · have ht := hs.tCalls
      have hoff := segOffset_lt hl (env.w 23)
      have hvar := segVars_lt hl (env.w 23)
      have hfirst : (segOffset (Model env) (env.w 23) / pow2 11).toNat =
          ((decLayout env.w).seg (decTranscript env.w).keccakSeg).offset / 2 ^ 11 := by
        rw [UInt64.toNat_div, pow2_toNat _ (by decide), segOffset_toNat]; rfl
      have hhalf : (pow2 (sub0 (segVars (Model env) (env.w 23)) 12)).toNat =
          2 ^ (((decLayout env.w).seg (decTranscript env.w).keccakSeg).vars - 12) := by
        rw [pow2_toNat _ (by rw [sub0_toNat]; omega), sub0_toNat, segVars_toNat]; rfl
      have hfl : ((decLayout env.w).seg (decTranscript env.w).keccakSeg).offset / 2 ^ 11 < 2 ^ 17 := by
        rw [← hfirst, UInt64.toNat_div, pow2_toNat _ (by decide)]; show _ / 2048 < _; omega
      have n12 : (12 : UInt64).toNat = 12 := rfl
      have hhl : 2 ^ (((decLayout env.w).seg (decTranscript env.w).keccakSeg).vars - 12) ≤ 2 ^ 52 := by
        rw [← hhalf, pow2_toNat _ (by rw [sub0_toNat]; omega)]
        exact Nat.pow_le_pow_right (by decide) (by rw [sub0_toNat]; omega)
      congr 1
      · rw [monoEqAp_to_spec _ _ _ _ _ _ _ _ _ _ hw64 (by rw [sub0_toNat]; omega)
          (by simp; show (env.w 24).toNat * 16 < _; omega)
          (by rw [hfirst]; show _ + (env.w 24).toNat * 1 < _; omega) (by omega),
          trLiftWidth_eq hs, hfirst]
        rfl
      · by_cases htc1 : (env.w 24).toNat ≤ 1
        · have htc1u : env.w 24 ≤ 1 := UInt64.le_iff_toNat_le.2 htc1
          have htc1d : (decTranscript env.w).tCalls ≤ 1 := htc1
          simp [htc1u, htc1d, zero_def]
        · have htc1u : ¬ env.w 24 ≤ 1 := fun h => htc1 (UInt64.le_iff_toNat_le.1 h)
          have htc1d : ¬ (decTranscript env.w).tCalls ≤ 1 := htc1
          simp only [htc1u, htc1d, ↓reduceIte, add_def]
          have hfh : (segOffset (Model env) (env.w 23) / pow2 11 + pow2 (sub0 (segVars (Model env) (env.w 23)) 12)).toNat =
              ((decLayout env.w).seg (decTranscript env.w).keccakSeg).offset / 2 ^ 11 +
                2 ^ (((decLayout env.w).seg (decTranscript env.w).keccakSeg).vars - 12) := by
            rw [add_toNat (by rw [hfirst, hhalf]; omega), hfirst, hhalf]
          have htc_sub : (env.w 24 - 1).toNat = (decTranscript env.w).tCalls - 1 := by
            rw [sub_toNat (by show 1 ≤ (env.w 24).toNat; omega)]; rfl
          congr 1
          · rw [monoEqAp_to_spec _ _ _ _ _ _ _ _ _ _ hw64 (by rw [sub0_toNat]; omega)
              (by rw [htc_sub]; show 16 + ((decTranscript env.w).tCalls - 1) * 16 < _; have : (decTranscript env.w).tCalls = (env.w 24).toNat := rfl; omega)
              (by rw [hfh, htc_sub, UInt64.toNat_one, Nat.mul_one]; have : (decTranscript env.w).tCalls = (env.w 24).toNat := rfl; omega)
              (by rw [htc_sub]; have : (decTranscript env.w).tCalls = (env.w 24).toNat := rfl; omega),
              trLiftWidth_eq hs, hfh, htc_sub]
            rfl
          · rw [sumIf_eq, ← trLiftWidth_eq hs]
            simp only [decTranscript]
            have hzip : ∀ (n : Nat) (f : Nat → Nat) (G : Nat × Nat → E),
                sumMap ((List.range n).map f).zipIdx G =
                  sumMap (List.range n) (fun j => G (f j, j)) := by
              intro n f G
              have haux : ∀ (xs : List Nat) (k : Nat),
                  ((xs.map f).zipIdx k) = (xs.zipIdx k).map (fun (x, j) => (f x, j)) := by
                intro xs; induction xs with
                | nil => intro _; rfl
                | cons _ xs ih => intro k; simp only [List.map_cons, List.zipIdx_cons, ih (k + 1)]
              change sumMap (((List.range n).map f).zipIdx 0) _ = _
              rw [haux, sumMap_map]
              have hrange_zip : ∀ (m k : Nat), (List.range m).zipIdx k = (List.range m).map (fun i => (i, k + i)) := by
                intro m; induction m with
                | zero => intro _; rfl
                | succ m ih =>
                  intro k
                  rw [List.range_succ, List.zipIdx_append, List.map_append, ih k]
                  simp [Nat.add_comm]
              rw [hrange_zip n 0, sumMap_map]
              apply sumMap_congr
              intro j _; simp
            unfold recs
            rw [hzip]
            apply sumMap_congr
            intro j hj
            have hj' := List.mem_range.1 hj
            simp only [one_mul_u]
            generalize env.w (env.w 37 + UInt64.ofNat j) = pj
            have hall_take : (all (UInt64.ofNat j) (fun j2 => env.w (env.w 37 + j2) != pj)) =
                (((List.range (env.w 36).toNat).map (fun i => (env.w (env.w 37 + UInt64.ofNat i)).toNat)).take j).all (· != pj.toNat) := by
              rw [all_eq, ofNat_toNat_lt' hj', ← List.map_take, List.take_range,
                Nat.min_eq_left (Nat.le_of_lt hj'), List.all_map]
              refine congrArg _ (funext fun k => ?_)
              simp only [Function.comp_def]
              by_cases he : env.w (env.w 37 + UInt64.ofNat k) = pj
              · rw [he, bne_self_eq_false, bne_self_eq_false]
              · rw [bne_iff_ne.2 he, bne_iff_ne.2 fun h => he (UInt64.toNat_inj.1 h)]
            have hcond : (0 < pj && pj < env.w 24 && all (UInt64.ofNat j) (fun j2 => env.w (env.w 37 + j2) != pj)) =
                decide (0 < pj.toNat ∧ pj.toNat < (env.w 24).toNat ∧
                  (((List.range (env.w 36).toNat).map (fun i => (env.w (env.w 37 + UInt64.ofNat i)).toNat)).take j).all (· != pj.toNat) = true) := by
              rw [hall_take, Bool.eq_iff_iff]
              simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_zero, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
            rw [hcond]
            by_cases hok : 0 < pj.toNat ∧ pj.toNat < (env.w 24).toNat ∧
                (((List.range (env.w 36).toNat).map (fun i => (env.w (env.w 37 + UInt64.ofNat i)).toNat)).take j).all (· != pj.toNat) = true
            · simp only [hok, decide_true, ↓reduceIte, and_self, mul_def, mono_eq, eqIdx_def]
              have e16 : (16 * pj).toNat = 16 * pj.toNat := mul_toNat (by show 16 * _ < _; omega)
              have e_ln : (segOffset (Model env) (env.w 23) / pow2 11 + pow2 (sub0 (segVars (Model env) (env.w 23)) 12) + pj - 1).toNat =
                  ((decLayout env.w).seg (env.w 23).toNat).offset / 2 ^ 11 +
                    2 ^ (((decLayout env.w).seg (env.w 23).toNat).vars - 12) + pj.toNat - 1 := by
                have ea : (segOffset (Model env) (env.w 23) / pow2 11 + pow2 (sub0 (segVars (Model env) (env.w 23)) 12) + pj).toNat =
                    ((decLayout env.w).seg (env.w 23).toNat).offset / 2 ^ 11 +
                      2 ^ (((decLayout env.w).seg (env.w 23).toNat).vars - 12) + pj.toNat := by
                  rw [add_toNat (by rw [hfh]; have : (decTranscript env.w).keccakSeg = (env.w 23).toNat := rfl; omega), hfh]
                  rfl
                rw [sub_toNat (by rw [UInt64.toNat_one, ea]; exact Nat.le_trans hok.1 (Nat.le_add_left _ _)), ea]
                rfl
              rw [e16, e_ln]
            · simp only [hok, decide_false, Bool.false_eq_true, ↓reduceIte]
  · -- the witness spans
    rw [sum_eq]
    simp only [decTranscript]
    rw [sumMap_recs']
    apply sumMap_congr
    intro j hj
    have hj := List.mem_range.1 hj
    obtain ⟨h1, h2, h3, h4, h5, h7⟩ := hs.spans _ (by simp only [decTranscript]; exact mem_recs.2 ⟨j, hj, rfl⟩)
    simp only [decSpan] at h1 h2 h3 h4 h5 h7 ⊢
    generalize env.w 35 + 8 * UInt64.ofNat j = sPtr at h1 h2 h3 h4 h5 h7 ⊢
    have hws := wordStart_lt (env := env) (env.w (sPtr + 1)) (fun s h => (hseg s h).2)
    have hw0 : (wordStart (Model env) (env.w (sPtr + 1)) + env.w (sPtr + 2)).toNat =
        (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat := by
      rw [add_toNat (by rw [wordStart_toNat]; omega), wordStart_toNat]
    have m_cnt_sst := lt28_mul h4 h5
    have m_cnt_st := lt28_mul h4 h3
    have m_cnt_el := lt28_mul h4 h7
    let sp := decSpan env.w sPtr
    have hrhs_unroll : (
        let w0 := (decLayout env.w).wordStart sp.seg + sp.base
        if !sp.slots then
          if 1 < sp.count && sp.streamStride == sp.elems && sp.stride == sp.elems then
            KeyWeight.monoEqAp (pv env.x z zw zw) (decTranscript env.w).liftWidth (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
              sp.offset 1 w0 1 (sp.count * sp.elems)
          else if KeyWeight.canFastNat sp.streamStride sp.stride && sp.elems ≤ sp.count then
            sumMap (List.range sp.elems) fun k =>
              KeyWeight.monoEqAp (pv env.x z zw zw) (decTranscript env.w).liftWidth (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                (sp.offset + k) sp.streamStride (w0 + k) sp.stride sp.count
          else
            sumMap (List.range sp.count) fun i =>
              KeyWeight.monoEqAp (pv env.x z zw zw) (decTranscript env.w).liftWidth (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                (sp.offset + i * sp.streamStride) 1 (w0 + i * sp.stride) 1 sp.elems
        else
          if 1 < sp.count && sp.streamStride == 5 * sp.elems && sp.stride == 8 * sp.elems then
            sumMap (List.range 5) fun limb =>
              KeyWeight.monoEqAp (pv env.x z zw zw) (decTranscript env.w).liftWidth (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                (sp.offset + limb) 5 (w0 + limb) 8 (sp.count * sp.elems)
          else if KeyWeight.canFastNat sp.streamStride sp.stride && sp.elems ≤ sp.count then
            sumMap (List.range sp.elems) fun e =>
              sumMap (List.range 5) fun limb =>
                KeyWeight.monoEqAp (pv env.x z zw zw) (decTranscript env.w).liftWidth (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                  (sp.offset + 5 * e + limb) sp.streamStride (w0 + 8 * e + limb) sp.stride sp.count
          else
            sumMap (List.range sp.count) fun i =>
              sumMap (List.range 5) fun limb =>
                KeyWeight.monoEqAp (pv env.x z zw zw) (decTranscript env.w).liftWidth (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                  (sp.offset + i * sp.streamStride + limb) 5 (w0 + i * sp.stride + limb) 8 sp.elems) =
      sumMap (List.range sp.count) fun i =>
        let word := (decLayout env.w).wordStart sp.seg + sp.base + i * sp.stride
        let off := sp.offset + i * sp.streamStride
        sumMap (List.range sp.words) fun k =>
          let address := if sp.slots then word + k / 5 * 8 + k % 5 else word + k
          KeyWeight.mono (pv env.x z zw zw) (decTranscript env.w).liftWidth (off + k) *
            KeyWeight.eqIdx (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6)) address := by
      dsimp only
      cases hsl : sp.slots with
      | false =>
        have hspw : sp.words = sp.elems := by simp [KeyWeight.WitnessSpan.words, hsl]
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, hspw]
        split
        · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rw [KeyWeightFast.monoEqAp_eq_sum, KeyWeightFast.sumMap_range_mul]
          apply sumMap_congr; intro i _; apply sumMap_congr; intro k _
          rw [hc.1.2, hc.2]; simp only [Nat.mul_one, ← Nat.add_assoc]
        · split
          · rw [sumMap_congr _ _ _ (fun _ _ => KeyWeightFast.monoEqAp_eq_sum ..), KeyWeightFast.sumMap_swap]
            apply sumMap_congr; intro i _; apply sumMap_congr; intro k _
            have a1 : sp.offset + k + i * sp.streamStride = sp.offset + i * sp.streamStride + k := by omega
            have a2 : (decLayout env.w).wordStart sp.seg + sp.base + k + i * sp.stride =
                (decLayout env.w).wordStart sp.seg + sp.base + i * sp.stride + k := by omega
            rw [a1, a2]
          · apply sumMap_congr; intro i _; rw [KeyWeightFast.monoEqAp_eq_sum]
            apply sumMap_congr; intro k _; simp only [Nat.mul_one]
      | true =>
        have hspw : sp.words = 5 * sp.elems := by simp [KeyWeight.WitnessSpan.words, hsl]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hspw]
        have hr : (sumMap (List.range sp.count) fun i =>
            sumMap (List.range (5 * sp.elems)) fun k =>
              KeyWeight.mono (pv env.x z zw zw) (decTranscript env.w).liftWidth (sp.offset + i * sp.streamStride + k) *
                KeyWeight.eqIdx (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                  ((decLayout env.w).wordStart sp.seg + sp.base + i * sp.stride + k / 5 * 8 + k % 5)) =
          (sumMap (List.range sp.count) fun i =>
            sumMap (List.range sp.elems) fun e =>
              sumMap (List.range 5) fun limb =>
                KeyWeight.mono (pv env.x z zw zw) (decTranscript env.w).liftWidth (sp.offset + i * sp.streamStride + (5 * e + limb)) *
                  KeyWeight.eqIdx (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                    ((decLayout env.w).wordStart sp.seg + sp.base + i * sp.stride + 8 * e + limb)) := by
          apply sumMap_congr; intro i _; rw [KeyWeightFast.sumMap_five_mul]
          apply sumMap_congr; intro e _; apply sumMap_congr; intro limb hlimb
          have := List.mem_range.1 hlimb
          have ha : (decLayout env.w).wordStart sp.seg + sp.base + i * sp.stride + (5 * e + limb) / 5 * 8 + (5 * e + limb) % 5 =
              (decLayout env.w).wordStart sp.seg + sp.base + i * sp.stride + 8 * e + limb := by omega
          rw [ha]
        rw [hr]
        split
        · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rw [sumMap_congr _ _ _ (fun _ _ => KeyWeightFast.monoEqAp_eq_sum ..),
            KeyWeightFast.sumMap_swap 5 (sp.count * sp.elems), KeyWeightFast.sumMap_range_mul]
          apply sumMap_congr; intro i _
          apply sumMap_congr; intro e _; apply sumMap_congr; intro limb _
          rw [hc.1.2, hc.2]
          have a1 : sp.offset + limb + (i * sp.elems + e) * 5 = sp.offset + i * (5 * sp.elems) + (5 * e + limb) := by
            rw [Nat.add_mul, Nat.mul_left_comm i 5]; omega
          have a2 : (decLayout env.w).wordStart sp.seg + sp.base + limb + (i * sp.elems + e) * 8 =
              (decLayout env.w).wordStart sp.seg + sp.base + i * (8 * sp.elems) + 8 * e + limb := by
            rw [Nat.add_mul, Nat.mul_left_comm i 8]; omega
          rw [a1, a2]
        · split
          · have hrew : (sumMap (List.range sp.elems) fun e =>
                sumMap (List.range 5) fun limb =>
                  KeyWeight.monoEqAp (pv env.x z zw zw) (decTranscript env.w).liftWidth (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                    (sp.offset + 5 * e + limb) sp.streamStride ((decLayout env.w).wordStart sp.seg + sp.base + 8 * e + limb) sp.stride sp.count) =
              (sumMap (List.range sp.elems) fun e =>
                sumMap (List.range sp.count) fun i =>
                  sumMap (List.range 5) fun limb =>
                    KeyWeight.mono (pv env.x z zw zw) (decTranscript env.w).liftWidth (sp.offset + 5 * e + limb + i * sp.streamStride) *
                      KeyWeight.eqIdx (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                        ((decLayout env.w).wordStart sp.seg + sp.base + 8 * e + limb + i * sp.stride)) := by
              apply sumMap_congr; intro e _
              rw [sumMap_congr _ _ _ (fun _ _ => KeyWeightFast.monoEqAp_eq_sum ..), KeyWeightFast.sumMap_swap]
            rw [hrew, KeyWeightFast.sumMap_swap]
            apply sumMap_congr; intro i _; apply sumMap_congr; intro e _; apply sumMap_congr; intro limb _
            have a1 : sp.offset + 5 * e + limb + i * sp.streamStride = sp.offset + i * sp.streamStride + (5 * e + limb) := by omega
            have a2 : (decLayout env.w).wordStart sp.seg + sp.base + 8 * e + limb + i * sp.stride =
                (decLayout env.w).wordStart sp.seg + sp.base + i * sp.stride + 8 * e + limb := by omega
            rw [a1, a2]
          · apply sumMap_congr; intro i _
            rw [sumMap_congr _ _ _ (fun _ _ => KeyWeightFast.monoEqAp_eq_sum ..), KeyWeightFast.sumMap_swap]
            apply sumMap_congr; intro e _; apply sumMap_congr; intro limb _
            have a1 : sp.offset + i * sp.streamStride + limb + e * 5 = sp.offset + i * sp.streamStride + (5 * e + limb) := by omega
            have a2 : (decLayout env.w).wordStart sp.seg + sp.base + i * sp.stride + limb + e * 8 =
                (decLayout env.w).wordStart sp.seg + sp.base + i * sp.stride + 8 * e + limb := by omega
            rw [a1, a2]
    refine Eq.trans ?_ hrhs_unroll.symm
    dsimp only
    have hhn6 : (sub0 hn 6).toNat < 64 := by rw [sub0_toNat]; omega
    by_cases hz : env.w (sPtr + 6) = 0
    · have hz' : (env.w (sPtr + 6) != 0) = false := by simp [hz]
      have hsl : sp.slots = false := by simp [sp, decSpan, hz]
      have hspw : sp.words = (env.w (sPtr + 7)).toNat := by rw [KeyWeight.WitnessSpan.words, hsl]; rfl
      simp only [hz', Bool.not_false, ↓reduceIte, hsl, Bool.false_eq_true, hspw]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, beq_iff_eq] at hc
        have hce : (env.w (sPtr + 4) * env.w (sPtr + 7)).toNat = (env.w (sPtr + 4)).toNat * (env.w (sPtr + 7)).toNat :=
          mul_toNat (by omega)
        rw [monoEqAp_compiled_eq _ _ _ _ _ _ _ _ _ _ hw64 hhn6
          (by rw [hce]; show (env.w sPtr).toNat + _ * 1 < _; omega)
          (by rw [hw0, hce]; show _ + _ * 1 < _; omega)
          (by rw [hce]; omega),
          trLiftWidth_eq hs, hce, hw0, KeyWeightFast.sumMap_range_mul]
        apply sumMap_congr; intro i _; apply sumMap_congr; intro k _
        have hsst_eq : sp.streamStride = (env.w (sPtr + 7)).toNat := by
          have := congrArg UInt64.toNat hc.1.2; simpa [sp, decSpan] using this
        have hst_eq : sp.stride = (env.w (sPtr + 7)).toNat := by
          have := congrArg UInt64.toNat hc.2; simpa [sp, decSpan] using this
        simp only [sp, decSpan] at hsst_eq hst_eq ⊢
        rw [hsst_eq, hst_eq]; simp only [UInt64.toNat_one, Nat.mul_one, ← Nat.add_assoc]
      · split
        · rw [sum_eq]
          have hrew : (sumMap (List.range (env.w (sPtr + 7)).toNat) fun k =>
              (monoEqAp (H := Model env) z zw (trLiftWidth (Model env)) (hb + 6) (sub0 hn 6)
                (env.w sPtr + UInt64.ofNat k) (env.w (sPtr + 5))
                (wordStart (Model env) (env.w (sPtr + 1)) + env.w (sPtr + 2) + UInt64.ofNat k)
                (env.w (sPtr + 3)) (env.w (sPtr + 4)) : E)) =
            (sumMap (List.range (env.w (sPtr + 7)).toNat) fun k =>
              sumMap (List.range (env.w (sPtr + 4)).toNat) fun i =>
                KeyWeight.mono (pv env.x z zw zw) (decTranscript env.w).liftWidth
                  ((env.w sPtr).toNat + k + i * (env.w (sPtr + 5)).toNat) *
                KeyWeight.eqIdx (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                  ((decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat + k +
                    i * (env.w (sPtr + 3)).toNat)) := by
            apply sumMap_congr; intro k hk
            have hk' := List.mem_range.1 hk
            have hko : (UInt64.ofNat k).toNat = k := ofNat_toNat_lt' hk'
            have ho_k : (env.w sPtr + UInt64.ofNat k).toNat = (env.w sPtr).toNat + k :=
              add_known hko (by omega)
            have hw_k : (wordStart (Model env) (env.w (sPtr + 1)) + env.w (sPtr + 2) + UInt64.ofNat k).toNat =
                (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat + k := by
              rw [add_toNat (by rw [hw0, hko]; omega), hw0, hko]
            rw [monoEqAp_compiled_eq _ _ _ _ _ _ _ _ _ _ hw64 hhn6
              (by rw [ho_k]; omega) (by rw [hw_k]; omega) (by omega),
              trLiftWidth_eq hs, ho_k, hw_k]
          rw [hrew, KeyWeightFast.sumMap_swap]
          apply sumMap_congr; intro i _; apply sumMap_congr; intro k _
          dsimp only [sp, decSpan]
          have a1 : (env.w sPtr).toNat + k + i * (env.w (sPtr + 5)).toNat =
              (env.w sPtr).toNat + i * (env.w (sPtr + 5)).toNat + k := by omega
          have a2 : (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat + k +
              i * (env.w (sPtr + 3)).toNat =
            (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
              i * (env.w (sPtr + 3)).toNat + k := by omega
          rw [a1, a2]
        · rw [sum_eq]
          apply sumMap_congr; intro i hi
          have hi' := List.mem_range.1 hi
          have hio : (UInt64.ofNat i).toNat = i := ofNat_toNat_lt' hi'
          have m_i_sst := lt28_mul (a := i) (by omega) h5
          have m_i_st := lt28_mul (a := i) (by omega) h3
          have ho_i : (env.w sPtr + UInt64.ofNat i * env.w (sPtr + 5)).toNat =
              (env.w sPtr).toNat + i * (env.w (sPtr + 5)).toNat := by
            rw [lin2 _ _ _ (by omega) (by rw [hio]; omega) h5, hio]
          have hw_i : (wordStart (Model env) (env.w (sPtr + 1)) + env.w (sPtr + 2) +
              UInt64.ofNat i * env.w (sPtr + 3)).toNat =
            (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
              i * (env.w (sPtr + 3)).toNat := by
            rw [lin2 _ _ _ (by rw [hw0]; omega) (by rw [hio]; omega) h3, hw0, hio]
          rw [monoEqAp_compiled_eq _ _ _ _ _ _ _ _ _ _ hw64 hhn6
            (by rw [ho_i]; show _ + _ * 1 < _; omega)
            (by rw [hw_i]; show _ + _ * 1 < _; omega)
            (by omega),
            trLiftWidth_eq hs, ho_i, hw_i]
          apply sumMap_congr; intro k _; simp only [sp, decSpan, UInt64.toNat_one, Nat.mul_one]
    · have hz' : (env.w (sPtr + 6) != 0) = true := by simp [hz]
      have hsl : sp.slots = true := by simp [sp, decSpan, hz]
      have hspw : sp.words = 5 * (env.w (sPtr + 7)).toNat := by rw [KeyWeight.WitnessSpan.words, hsl]; rfl
      simp only [hz', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsl, hspw]
      have hr : (sumMap (List.range sp.count) fun i =>
          sumMap (List.range (5 * (env.w (sPtr + 7)).toNat)) fun k =>
            KeyWeight.mono (pv env.x z zw zw) (decTranscript env.w).liftWidth
              ((sp.offset + i * sp.streamStride) + k) *
            KeyWeight.eqIdx (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
              (((decLayout env.w).wordStart sp.seg + sp.base + i * sp.stride) + k / 5 * 8 + k % 5)) =
        (sumMap (List.range (env.w (sPtr + 4)).toNat) fun i =>
          sumMap (List.range (env.w (sPtr + 7)).toNat) fun e =>
            sumMap (List.range 5) fun limb =>
              KeyWeight.mono (pv env.x z zw zw) (decTranscript env.w).liftWidth
                ((env.w sPtr).toNat + i * (env.w (sPtr + 5)).toNat + (5 * e + limb)) *
              KeyWeight.eqIdx (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                ((decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
                  i * (env.w (sPtr + 3)).toNat + 8 * e + limb)) := by
        dsimp only [sp, decSpan]
        apply sumMap_congr; intro i _; rw [KeyWeightFast.sumMap_five_mul]
        apply sumMap_congr; intro e _; apply sumMap_congr; intro limb hlimb
        have := List.mem_range.1 hlimb
        have ha : (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
            i * (env.w (sPtr + 3)).toNat + (5 * e + limb) / 5 * 8 + (5 * e + limb) % 5 =
          (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
            i * (env.w (sPtr + 3)).toNat + 8 * e + limb := by omega
        rw [ha]
      rw [hr]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, beq_iff_eq] at hc
        have hce : (env.w (sPtr + 4) * env.w (sPtr + 7)).toNat = (env.w (sPtr + 4)).toNat * (env.w (sPtr + 7)).toNat :=
          mul_toNat (by omega)
        have h5el : (5 * env.w (sPtr + 7)).toNat = 5 * (env.w (sPtr + 7)).toNat := mul_toNat (by show 5 * _ < _; omega)
        have h8el : (8 * env.w (sPtr + 7)).toNat = 8 * (env.w (sPtr + 7)).toNat := mul_toNat (by show 8 * _ < _; omega)
        have hsst_eq : (env.w (sPtr + 5)).toNat = 5 * (env.w (sPtr + 7)).toNat := by
          rw [← h5el]; exact congrArg UInt64.toNat hc.1.2
        have hst_eq : (env.w (sPtr + 3)).toNat = 8 * (env.w (sPtr + 7)).toNat := by
          rw [← h8el]; exact congrArg UInt64.toNat hc.2
        rw [sum_eq, show (5 : UInt64).toNat = 5 from rfl]
        have hrew : (sumMap (List.range 5) fun limb =>
            (monoEqAp (H := Model env) z zw (trLiftWidth (Model env)) (hb + 6) (sub0 hn 6)
              (env.w sPtr + UInt64.ofNat limb) 5
              (wordStart (Model env) (env.w (sPtr + 1)) + env.w (sPtr + 2) + UInt64.ofNat limb)
              8 (env.w (sPtr + 4) * env.w (sPtr + 7)) : E)) =
          (sumMap (List.range 5) fun limb =>
            sumMap (List.range ((env.w (sPtr + 4)).toNat * (env.w (sPtr + 7)).toNat)) fun idx =>
              KeyWeight.mono (pv env.x z zw zw) (decTranscript env.w).liftWidth
                ((env.w sPtr).toNat + limb + idx * 5) *
              KeyWeight.eqIdx (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                ((decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat + limb + idx * 8)) := by
          apply sumMap_congr; intro limb hlimb
          have hl5 := List.mem_range.1 hlimb
          have hlo : (UInt64.ofNat limb).toNat = limb := ofNat_toNat (by omega)
          have ho_l : (env.w sPtr + UInt64.ofNat limb).toNat = (env.w sPtr).toNat + limb :=
            add_known hlo (by omega)
          have hw_l : (wordStart (Model env) (env.w (sPtr + 1)) + env.w (sPtr + 2) + UInt64.ofNat limb).toNat =
              (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat + limb := by
            rw [add_toNat (by rw [hw0, hlo]; omega), hw0, hlo]
          rw [monoEqAp_compiled_eq _ _ _ _ _ _ _ _ _ _ hw64 hhn6
            (by rw [ho_l, hce]; show _ + _ * 5 < _; omega)
            (by rw [hw_l, hce]; show _ + _ * 8 < _; omega)
            (by rw [hce]; omega),
            trLiftWidth_eq hs, ho_l, hw_l, hce]
          rfl
        rw [hrew, KeyWeightFast.sumMap_swap 5, KeyWeightFast.sumMap_range_mul]
        apply sumMap_congr; intro i _
        apply sumMap_congr; intro e _; apply sumMap_congr; intro limb _
        rw [hsst_eq, hst_eq]
        have a1 : (env.w sPtr).toNat + limb + (i * (env.w (sPtr + 7)).toNat + e) * 5 =
            (env.w sPtr).toNat + i * (5 * (env.w (sPtr + 7)).toNat) + (5 * e + limb) := by
          rw [Nat.add_mul, Nat.mul_left_comm i 5]; omega
        have a2 : (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat + limb +
            (i * (env.w (sPtr + 7)).toNat + e) * 8 =
          (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
            i * (8 * (env.w (sPtr + 7)).toNat) + 8 * e + limb := by
          rw [Nat.add_mul, Nat.mul_left_comm i 8]; omega
        rw [a1, a2]
      · split
        · rw [sum_eq]
          have hrew : (sumMap (List.range (env.w (sPtr + 7)).toNat) fun e =>
              (sum (H := Model env) 5 fun limb =>
                monoEqAp z zw (trLiftWidth (Model env)) (hb + 6) (sub0 hn 6)
                  (env.w sPtr + 5 * UInt64.ofNat e + limb) (env.w (sPtr + 5))
                  (wordStart (Model env) (env.w (sPtr + 1)) + env.w (sPtr + 2) + 8 * UInt64.ofNat e + limb)
                  (env.w (sPtr + 3)) (env.w (sPtr + 4)) : E)) =
            (sumMap (List.range (env.w (sPtr + 7)).toNat) fun e =>
              sumMap (List.range (env.w (sPtr + 4)).toNat) fun i =>
                sumMap (List.range 5) fun limb =>
                  KeyWeight.mono (pv env.x z zw zw) (decTranscript env.w).liftWidth
                    ((env.w sPtr).toNat + 5 * e + limb + i * (env.w (sPtr + 5)).toNat) *
                  KeyWeight.eqIdx (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                    ((decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
                      8 * e + limb + i * (env.w (sPtr + 3)).toNat)) := by
            apply sumMap_congr; intro e he
            have he' := List.mem_range.1 he
            have heo : (UInt64.ofNat e).toNat = e := ofNat_toNat_lt' he'
            rw [sum_eq, show (5 : UInt64).toNat = 5 from rfl]
            have hinner : (sumMap (List.range 5) fun limb =>
                (monoEqAp (H := Model env) z zw (trLiftWidth (Model env)) (hb + 6) (sub0 hn 6)
                  (env.w sPtr + 5 * UInt64.ofNat e + UInt64.ofNat limb) (env.w (sPtr + 5))
                  (wordStart (Model env) (env.w (sPtr + 1)) + env.w (sPtr + 2) + 8 * UInt64.ofNat e + UInt64.ofNat limb)
                  (env.w (sPtr + 3)) (env.w (sPtr + 4)) : E)) =
              (sumMap (List.range 5) fun limb =>
                sumMap (List.range (env.w (sPtr + 4)).toNat) fun i =>
                  KeyWeight.mono (pv env.x z zw zw) (decTranscript env.w).liftWidth
                    ((env.w sPtr).toNat + 5 * e + limb + i * (env.w (sPtr + 5)).toNat) *
                  KeyWeight.eqIdx (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                    ((decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
                      8 * e + limb + i * (env.w (sPtr + 3)).toNat)) := by
              apply sumMap_congr; intro limb hlimb
              have hl5 := List.mem_range.1 hlimb
              have hlo : (UInt64.ofNat limb).toNat = limb := ofNat_toNat (by omega)
              have h5e : (5 * UInt64.ofNat e).toNat = 5 * e := by
                rw [mul_toNat (by rw [heo]; show 5 * _ < _; omega), heo]; rfl
              have h8e : (8 * UInt64.ofNat e).toNat = 8 * e := by
                rw [mul_toNat (by rw [heo]; show 8 * _ < _; omega), heo]; rfl
              have ho_el : (env.w sPtr + 5 * UInt64.ofNat e + UInt64.ofNat limb).toNat =
                  (env.w sPtr).toNat + 5 * e + limb := by
                rw [add_toNat (by rw [add_toNat (by rw [h5e]; omega), h5e, hlo]; omega),
                  add_toNat (by rw [h5e]; omega), h5e, hlo]
              have hw_el : (wordStart (Model env) (env.w (sPtr + 1)) + env.w (sPtr + 2) +
                  8 * UInt64.ofNat e + UInt64.ofNat limb).toNat =
                (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
                  8 * e + limb := by
                rw [add_toNat (by rw [add_toNat (by rw [hw0, h8e]; omega), hw0, h8e, hlo]; omega),
                  add_toNat (by rw [hw0, h8e]; omega), hw0, h8e, hlo]
              rw [monoEqAp_compiled_eq _ _ _ _ _ _ _ _ _ _ hw64 hhn6
                (by rw [ho_el]; omega) (by rw [hw_el]; omega) (by omega),
                trLiftWidth_eq hs, ho_el, hw_el]
            rw [hinner, KeyWeightFast.sumMap_swap]
          rw [hrew, KeyWeightFast.sumMap_swap]
          apply sumMap_congr; intro i _; apply sumMap_congr; intro e _; apply sumMap_congr; intro limb _
          have a1 : (env.w sPtr).toNat + 5 * e + limb + i * (env.w (sPtr + 5)).toNat =
              (env.w sPtr).toNat + i * (env.w (sPtr + 5)).toNat + (5 * e + limb) := by omega
          have a2 : (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
              8 * e + limb + i * (env.w (sPtr + 3)).toNat =
            (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
              i * (env.w (sPtr + 3)).toNat + 8 * e + limb := by omega
          rw [a1, a2]
        · rw [sum_eq]
          apply sumMap_congr; intro i hi
          have hi' := List.mem_range.1 hi
          have hio : (UInt64.ofNat i).toNat = i := ofNat_toNat_lt' hi'
          have m_i_sst := lt28_mul (a := i) (by omega) h5
          have m_i_st := lt28_mul (a := i) (by omega) h3
          rw [sum_eq, show (5 : UInt64).toNat = 5 from rfl]
          have hinner : (sumMap (List.range 5) fun limb =>
              (monoEqAp (H := Model env) z zw (trLiftWidth (Model env)) (hb + 6) (sub0 hn 6)
                (env.w sPtr + UInt64.ofNat i * env.w (sPtr + 5) + UInt64.ofNat limb) 5
                (wordStart (Model env) (env.w (sPtr + 1)) + env.w (sPtr + 2) +
                  UInt64.ofNat i * env.w (sPtr + 3) + UInt64.ofNat limb)
                8 (env.w (sPtr + 7)) : E)) =
            (sumMap (List.range 5) fun limb =>
              sumMap (List.range (env.w (sPtr + 7)).toNat) fun e =>
                KeyWeight.mono (pv env.x z zw zw) (decTranscript env.w).liftWidth
                  ((env.w sPtr).toNat + i * (env.w (sPtr + 5)).toNat + limb + e * 5) *
                KeyWeight.eqIdx (pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6))
                  ((decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
                    i * (env.w (sPtr + 3)).toNat + limb + e * 8)) := by
            apply sumMap_congr; intro limb hlimb
            have hl5 := List.mem_range.1 hlimb
            have hlo : (UInt64.ofNat limb).toNat = limb := ofNat_toNat (by omega)
            have ho_i : (env.w sPtr + UInt64.ofNat i * env.w (sPtr + 5)).toNat =
                (env.w sPtr).toNat + i * (env.w (sPtr + 5)).toNat := by
              rw [lin2 _ _ _ (by omega) (by rw [hio]; omega) h5, hio]
            have hw_i : (wordStart (Model env) (env.w (sPtr + 1)) + env.w (sPtr + 2) +
                UInt64.ofNat i * env.w (sPtr + 3)).toNat =
              (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
                i * (env.w (sPtr + 3)).toNat := by
              rw [lin2 _ _ _ (by rw [hw0]; omega) (by rw [hio]; omega) h3, hw0, hio]
            have ho_il : (env.w sPtr + UInt64.ofNat i * env.w (sPtr + 5) + UInt64.ofNat limb).toNat =
                (env.w sPtr).toNat + i * (env.w (sPtr + 5)).toNat + limb := by
              rw [add_toNat (by rw [ho_i, hlo]; omega), ho_i, hlo]
            have hw_il : (wordStart (Model env) (env.w (sPtr + 1)) + env.w (sPtr + 2) +
                UInt64.ofNat i * env.w (sPtr + 3) + UInt64.ofNat limb).toNat =
              (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
                i * (env.w (sPtr + 3)).toNat + limb := by
              rw [add_toNat (by rw [hw_i, hlo]; omega), hw_i, hlo]
            rw [monoEqAp_compiled_eq _ _ _ _ _ _ _ _ _ _ hw64 hhn6
              (by rw [ho_il]; show _ + _ * 5 < _; omega)
              (by rw [hw_il]; show _ + _ * 8 < _; omega)
              (by omega),
              trLiftWidth_eq hs, ho_il, hw_il]
            rfl
          rw [hinner, KeyWeightFast.sumMap_swap]
          apply sumMap_congr; intro e _; apply sumMap_congr; intro limb _
          have a1 : (env.w sPtr).toNat + i * (env.w (sPtr + 5)).toNat + limb + e * 5 =
              (env.w sPtr).toNat + i * (env.w (sPtr + 5)).toNat + (5 * e + limb) := by omega
          have a2 : (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
              i * (env.w (sPtr + 3)).toNat + limb + e * 8 =
            (decLayout env.w).wordStart (env.w (sPtr + 1)).toNat + (env.w (sPtr + 2)).toNat +
              i * (env.w (sPtr + 3)).toNat + 8 * e + limb := by omega
          rw [a1, a2]
  · -- the constant table
    by_cases h29 : env.w 29 = 0
    · simp [h29, decTranscript]
    have h29' : (env.w 29 == 0) = false := by simp [h29]
    simp only [h29', Bool.false_eq_true, ↓reduceIte, decTranscript, KeyWeight.monoAp]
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
      have m := lt28_mul o3 o2
      have e_ok : (env.w (env.w (env.w 33 + 4 * UInt64.ofNat j + 3) + 3 * UInt64.ofNat o) + UInt64.ofNat k).toNat =
          (env.w (env.w (env.w 33 + 4 * UInt64.ofNat j + 3) + 3 * UInt64.ofNat o)).toNat + k :=
        add_known hk' (by omega)
      rw [monoEqAp_to_spec _ _ _ _ _ _ _ _ _ _ hw64 (by decide)
        (by rw [e_ok]; omega) (by simp; omega) (by omega),
        trLiftWidth_eq hs, e_ok]
      simp only [decTranscript, h29', Bool.false_eq_true, ↓reduceIte]
      rfl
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
  have hw64 := sqLiftWidth_le64 (env := env)
  have hhn6 : (sub0 hn 6).toNat < 64 := by rw [sub0_toNat]; omega
  rw [← KeyWeightFast.sqWeightFast_eq]
  unfold sqWeight KeyWeight.sqWeightFast
  dsimp only
  simp only [rd_eq, add_def, mul_def]
  rw [tildeGf_eq _ _ _ (by omega)]
  have h6 : (pv env.x hb hn hn).drop 6 = pv env.x (hb + 6) (sub0 hn 6) (sub0 hn 6) :=
    pv_drop_k (k := 6) _ _ (by omega) (by decide)
  rw [h6]
  have hoff := segOffset_lt hl (env.w 38)
  have hvar := segVars_lt hl (env.w 38)
  have eout : (segOffset (Model env) (env.w 38) / 64 + pow2 (segVars (Model env) (env.w 38)) / 64 / 2).toNat =
      ((decLayout env.w).seg (decSqueeze env.w).keccakSeg).offset / 64 +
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
    generalize env.w 40 + 5 * UInt64.ofNat j = rPtr at h1 h2 h3 h4 h5 ⊢
    have m1 := lt28_mul h3 h2
    have m2 := lt28_mul h3 h4
    have m32 := Nat.mul_left_comm (env.w (rPtr + 2)).toNat 32 (env.w (rPtr + 1)).toNat
    have e32p0 : (32 * env.w rPtr).toNat = 32 * (env.w rPtr).toNat := mul_toNat (by show 32 * _ < _; omega)
    have e32p1 : (32 * env.w (rPtr + 1)).toNat = 32 * (env.w (rPtr + 1)).toNat := mul_toNat (by show 32 * _ < _; omega)
    have ew0 : (segOffset (Model env) (env.w 38) / 64 + pow2 (segVars (Model env) (env.w 38)) / 64 / 2 +
        32 * env.w rPtr).toNat =
      ((decLayout env.w).seg (decSqueeze env.w).keccakSeg).offset / 64 +
        2 ^ ((decLayout env.w).seg (decSqueeze env.w).keccakSeg).vars / 64 / 2 + 32 * (env.w rPtr).toNat := by
      rw [add_toNat (by rw [e32p0]; omega), eout, e32p0]
    rw [sum_eq]
    apply sumMap_congr
    intro k hk
    have hk := List.mem_range.1 hk
    have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat_lt' hk
    have eo_k : (env.w (rPtr + 4) + UInt64.ofNat k).toNat = (env.w (rPtr + 4)).toNat + k :=
      add_known hk' (by omega)
    have ew_k : (segOffset (Model env) (env.w 38) / 64 + pow2 (segVars (Model env) (env.w 38)) / 64 / 2 +
        32 * env.w rPtr + UInt64.ofNat k).toNat =
      ((decLayout env.w).seg (decSqueeze env.w).keccakSeg).offset / 64 +
        2 ^ ((decLayout env.w).seg (decSqueeze env.w).keccakSeg).vars / 64 / 2 +
          32 * (env.w rPtr).toNat + k := by
      rw [add_toNat (by rw [ew0, hk']; have : (decSqueeze env.w).keccakSeg = (env.w 38).toNat := rfl; rw [← eout]; omega),
        ew0, hk']
    rw [monoEqAp_to_spec _ _ _ _ _ _ _ _ _ _ hw64 hhn6
      (by rw [eo_k]; omega)
      (by rw [ew_k, e32p1, ← eout]; omega)
      (by omega),
      sqLiftWidth_eq hs, eo_k, ew_k, e32p1]
    rfl
  · rw [sum_eq]
    simp only [decSqueeze]
    rw [sumMap_recs']
    apply sumMap_congr
    intro j hj
    have hj := List.mem_range.1 hj
    obtain ⟨h1, h2, h3, h4, h5, h6'⟩ := hs.dsts _ (by simp only [decSqueeze]; exact mem_recs.2 ⟨j, hj, rfl⟩)
    simp only [decDstSpan] at h1 h2 h3 h4 h5 h6' ⊢
    generalize env.w 42 + 7 * UInt64.ofNat j = dPtr at h1 h2 h3 h4 h5 h6' ⊢
    have hws := wordStart_lt (env := env) (env.w (dPtr + 2)) (fun s h => (hseg s h).2)
    have m1 := lt28_mul h5 h4
    have m2 := lt28_mul h5 h2
    have ew0 : (wordStart (Model env) (env.w (dPtr + 2)) + env.w (dPtr + 3)).toNat =
        (decLayout env.w).wordStart (env.w (dPtr + 2)).toNat + (env.w (dPtr + 3)).toNat := by
      rw [add_toNat (by rw [wordStart_toNat]; omega), wordStart_toNat]
    rw [sum_eq]
    apply sumMap_congr
    intro k hk
    have hk := List.mem_range.1 hk
    have hk' : (UInt64.ofNat k).toNat = k := ofNat_toNat_lt' hk
    have eo_k : (env.w dPtr + UInt64.ofNat k).toNat = (env.w dPtr).toNat + k :=
      add_known hk' (by omega)
    have ew_k : (wordStart (Model env) (env.w (dPtr + 2)) + env.w (dPtr + 3) + UInt64.ofNat k).toNat =
        (decLayout env.w).wordStart (env.w (dPtr + 2)).toNat + (env.w (dPtr + 3)).toNat + k := by
      rw [add_toNat (by rw [ew0, hk']; omega), ew0, hk']
    rw [monoEqAp_to_spec _ _ _ _ _ _ _ _ _ _ hw64 hhn6
      (by rw [eo_k]; omega)
      (by rw [ew_k]; omega)
      (by omega),
      sqLiftWidth_eq hs, eo_k, ew_k]
    rfl

end weights

end PanZk.Zkvm.KeyWeightCSound

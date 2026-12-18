import Dsig.Verifier.UnifiedCSound
import Dsig.Verifier.WiringCSound

/-! # The compiled `dynK` is `UnifiedDyn.dyn` at the model

`Dsig.Verifier.UnifiedC.dynK` is the proof-dependent part of
`UnifiedStepCo::verify_with` as scalar code. At the model instance of
`Dsig.Verifier.UnifiedCSound` (the field's own operations, the prover's values
a stream `rs`, the challenges a stream `ch`, the static values functions
`corr` and `wt` of the coordinates they are read at), run from the scratch
list holding the prior claims, it accepts exactly when
`Dsig.Verifier.UnifiedDyn.dyn` accepts the proof the stream holds (`pfOf`, in
`UnifiedStepProof::to_fields`'s order) for the shape the statement's words
hold (`decode`), at the static values read at the coordinates it pushed; and
then those coordinates are `dyn`'s `Out.coords` and its last entry is the
table value (`dynK_eq`).

The phases:

* `draws_eq`, `recvs_eq`, `gather_eq`, `gatherRev_eq`: the scratch moves.
* `powK_eq`, `sumK_eq`, `prodK_eq`, `eqAtK_eq`, `suffixK_eq`: the loops of
  field values.
* `outerK_eq`: the outer sum-check and its terminal check.
* `fftLayer_eq`, `fftK_eq`: the FFT-GKR verifier against
  `Radix4FftGkr.verify`.
* `quadRounds_add`: the inner rounds' claim is affine in the starting
  claim, so `dynK` adds the public target after the rounds.
-/

namespace Dsig.Verifier.UnifiedCDyn

open Dsig.Verifier.UnifiedC Dsig.Verifier.UnifiedCSound Lean.Grind Dsig.Spine
open Dsig.Verifier.UnifiedDyn (Shape Proof Out)

set_option autoImplicit false

variable {F : Type} [CommRing F] [DecidableEq F] (env : Env F)

/-! ## Reading the scratch list -/

/-- `x` is the position `n`: its value does not wrap. A name `omega` does not unfold, so that
    facts about positions do not enter its arithmetic. -/
def At (x : UInt64) (n : Nat) : Prop := x.toNat = n

theorem At.eq {x : UInt64} {n : Nat} (h : At x n) : x.toNat = n := h

/-- A read of the model's scratch list. -/
theorem get_eq (t : Tok env) (k : UInt64) (n : Nat) (h : k.toNat = n) :
    Ops.get (H := Model env) t k = t.s.getD n 0 := by subst h; rfl

/-- `assertZero` at the model conjoins its check. -/
theorem assertZero_eq (s : List F) (i j : Nat) (ok : Bool) (h : F) :
    Ops.assertZero (H := Model env) (⟨s, i, j, ok⟩ : Tok env) h = ⟨s, i, j, ok && decide (h = 0)⟩ := rfl

omit [DecidableEq F] in
theorem getD_pre {p l : List F} {k : Nat} (h : k < p.length) : (p ++ l).getD k 0 = p.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit [DecidableEq F] in
/-- `vec` of a list's own entries is a slice of it. -/
theorem vec_slice (l : List F) (a n : Nat) (h : a + n ≤ l.length) : vec l a n = (l.drop a).take n := by
  apply List.ext_getElem
  · simp only [vec, List.length_map, List.length_range, List.length_take, List.length_drop]; omega
  · intro k h1 h2
    have h1' : k < n := by simpa [vec] using h1
    simp only [vec, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl

omit [DecidableEq F] in
theorem vec_app (A B : List F) (n : Nat) (h : n ≤ B.length) : vec (A ++ B) A.length n = B.take n := by
  rw [vec_slice _ _ _ (by simp; omega), List.drop_left]

omit [DecidableEq F] in
theorem map_vec (s : List F) (b n : Nat) : (List.range n).map (fun k => s.getD (b + 1 * k) 0) = vec s b n := by
  simp [vec]

theorem vec_mid (p l : List F) (a n : Nat) : vec (p ++ l) (p.length + a) n = vec l a n := by
  simp only [vec]
  congr 1; funext k; rw [Nat.add_assoc, getD_mid]

omit [DecidableEq F] in
theorem vec_pre (l x : List F) (a n : Nat) (h : a + n ≤ l.length) : vec (l ++ x) a n = vec l a n := by
  apply List.map_congr_left
  intro k hk
  rw [getD_pre (by have := List.mem_range.1 hk; omega)]

theorem u_lt {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := u_ofNat h

/-! ## Moving entries -/

theorem draws_eq (s : List F) (i j : Nat) (ok : Bool) (n : UInt64) :
    draws (H := Model env) (⟨s, i, j, ok⟩ : Tok env) n =
      ⟨s ++ (List.range n.toNat).map (fun k => env.ch (j + k)), i, j + n.toNat, ok⟩ := by
  unfold draws
  rw [loop_iter]
  generalize n.toNat = m
  induction m generalizing s j with
  | zero => simp [iter]
  | succ m ih =>
    rw [iter]
    show iter _ m (⟨s ++ [env.ch j], i, j + 1, ok⟩ : Tok env) = _
    rw [ih]
    have e : (List.range (m + 1)).map (fun k => env.ch (j + k)) =
        env.ch j :: (List.range m).map (fun k => env.ch (j + 1 + k)) := by
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      exact List.map_congr_left fun k _ => by simp only [Function.comp_apply]; congr 1; omega
    rw [e]
    simp only [List.append_assoc, List.singleton_append, St.mk.injEq, true_and, and_true]
    omega

theorem recvs_eq (s : List F) (i j : Nat) (ok : Bool) (n : UInt64) :
    recvs (H := Model env) (⟨s, i, j, ok⟩ : Tok env) n =
      ⟨s ++ (List.range n.toNat).map (fun k => env.rs (i + k)), i + n.toNat, j, ok⟩ := by
  unfold recvs
  rw [loop_iter]
  generalize n.toNat = m
  induction m generalizing s i with
  | zero => simp [iter]
  | succ m ih =>
    rw [iter]
    show iter _ m (⟨s ++ [env.rs i], i + 1, j, ok⟩ : Tok env) = _
    rw [ih]
    have e : (List.range (m + 1)).map (fun k => env.rs (i + k)) =
        env.rs i :: (List.range m).map (fun k => env.rs (i + 1 + k)) := by
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      exact List.map_congr_left fun k _ => by simp only [Function.comp_apply]; congr 1; omega
    rw [e]
    simp only [List.append_assoc, List.singleton_append, St.mk.injEq, true_and, and_true]
    omega

/-- The loop body of `gather`, run over indices `0 .. m - 1`. -/
theorem gather_fold (s : List F) (i j : Nat) (ok : Bool) (b st : UInt64) (m : Nat)
    (hb : ∀ k, k < m → b.toNat + st.toNat * k < s.length) (hs : s.length + m < 2 ^ 64) :
    (List.range m).foldl (fun (t' : Tok env) k => Ops.push t' (Ops.get t' (b + st * UInt64.ofNat k) : Model env))
        (⟨s, i, j, ok⟩ : Tok env) =
      ⟨s ++ (List.range m).map (fun k => s.getD (b.toNat + st.toNat * k) 0), i, j, ok⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih (fun k hk => hb k (by omega)) (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, Ops.push, Ops.get, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc]
    have hk := hb m (by omega)
    have hm : m < 2 ^ 64 := by omega
    have e : (b + st * UInt64.ofNat m).toNat = b.toNat + st.toNat * m := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, u_lt hm]
      have : st.toNat * m < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
    rw [e, getD_pre hk]

/-- **`gather` copies entries.** For every state and every `n` positions `b + st k` inside its
    scratch list, `gather` pushes the entries there. -/
theorem gather_eq (s : List F) (i j : Nat) (ok : Bool) (b st n : UInt64)
    (hb : ∀ k, k < n.toNat → b.toNat + st.toNat * k < s.length) (hs : s.length + n.toNat < 2 ^ 64) :
    gather (H := Model env) (⟨s, i, j, ok⟩ : Tok env) b st n =
      ⟨s ++ (List.range n.toNat).map (fun k => s.getD (b.toNat + st.toNat * k) 0), i, j, ok⟩ := by
  unfold gather
  rw [loop_eq]
  exact gather_fold env s i j ok b st n.toNat hb hs

/-- **`gatherRev` copies entries backwards.** -/
theorem gatherRev_eq (s : List F) (i j : Nat) (ok : Bool) (b n : UInt64)
    (hb : b.toNat < s.length) (hn : n.toNat ≤ b.toNat + 1) (hs : s.length + n.toNat < 2 ^ 64) :
    gatherRev (H := Model env) (⟨s, i, j, ok⟩ : Tok env) b n =
      ⟨s ++ (List.range n.toNat).map (fun k => s.getD (b.toNat - k) 0), i, j, ok⟩ := by
  unfold gatherRev
  rw [loop_eq]
  generalize hm : n.toNat = m at hn hs ⊢
  clear hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega) (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, Ops.push, Ops.get, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc]
    have e : (b - UInt64.ofNat m).toNat = b.toNat - m := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [u_lt (by omega)]; omega)), u_lt (by omega)]
    rw [e, getD_pre (by omega)]

/-! ## Loops of field values -/

omit [DecidableEq F] in
theorem iter_mul (x : F) : ∀ (n : Nat) (a : F), iter (fun a => a * x) n a = a * UnifiedDyn.pow x n
  | 0, a => by simp [iter, UnifiedDyn.pow, Semiring.mul_one]
  | n + 1, a => by
    rw [iter, iter_mul x n, UnifiedDyn.pow]
    rw [Semiring.mul_assoc, CommSemiring.mul_comm x]

/-- **`powK` is `UnifiedDyn.pow`.** -/
theorem powK_eq (x : F) (n : UInt64) : powK (H := Model env) x n = UnifiedDyn.pow x n.toNat := by
  unfold powK
  rw [loop_iter]
  show iter (fun a => a * x) n.toNat 1 = _
  rw [iter_mul, Semiring.one_mul]

omit [DecidableEq F] in
theorem foldl_add (f : Nat → F) : ∀ (l : List Nat) (a : F),
    l.foldl (fun acc k => acc + f k) a = a + l.foldl (fun acc k => acc + f k) 0
  | [], a => by simp [Semiring.add_zero]
  | x :: l, a => by
    simp only [List.foldl_cons]
    rw [foldl_add f l (a + f x), foldl_add f l (0 + f x)]
    grind

omit [DecidableEq F] in
/-- A left-folded sum over `0 .. n - 1` is `UnifiedDyn.sumIdx` of a list of that length. -/
theorem foldl_sumIdx {α : Type} (g : Nat → α → F) (d : α) : ∀ (xs : List α) (i : Nat),
    (List.range xs.length).foldl (fun acc k => acc + g (i + k) (xs.getD k d)) 0 = UnifiedDyn.sumIdx g i xs
  | [], _ => rfl
  | x :: xs, i => by
    rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, UnifiedDyn.sumIdx,
      foldl_add, Nat.add_zero, List.getD_cons_zero, ← foldl_sumIdx g d xs (i + 1)]
    have e : (fun acc k => acc + g (i + Nat.succ k) ((x :: xs).getD (Nat.succ k) d)) =
        (fun acc k => acc + g (i + 1 + k) (xs.getD k d)) := by
      funext acc k
      rw [List.getD_cons_succ, show i + Nat.succ k = i + 1 + k by omega]
    rw [e, AddCommMonoid.zero_add]

/-- **`sumK` is a left-folded sum.** -/
theorem sumK_eq (n : UInt64) (f : UInt64 → F) :
    sumK (H := Model env) n f = (List.range n.toNat).foldl (fun acc k => acc + f (UInt64.ofNat k)) 0 := by
  unfold sumK; rw [loop_eq]; rfl

omit [DecidableEq F] in
theorem foldl_mul (f : Nat → F) : ∀ (l : List Nat) (c : F),
    l.foldl (fun a k => a * f k) c = c * (l.map f).foldr (· * ·) 1
  | [], c => by simp [Semiring.mul_one]
  | x :: l, c => by
    simp only [List.foldl_cons, List.map_cons, List.foldr_cons]
    rw [foldl_mul f l (c * f x)]
    grind

/-- **`prodK` is the product of the entries it reads.** -/
theorem prodK_eq (t : Tok env) (b n : UInt64) (hb : b.toNat + n.toNat < 2 ^ 64) :
    prodK (H := Model env) t b n = (List.range n.toNat).foldl (fun a k => a * t.s.getD (b.toNat + k) 0) 1 := by
  unfold prodK; rw [loop_eq]
  refine foldl_mem_congr _ _ _ _ fun a k hk => ?_
  have hk' := List.mem_range.1 hk
  show a * t.s.getD (b + UInt64.ofNat k).toNat 0 = _
  rw [u_add (by rw [u_lt (by omega)]; omega), u_lt (by omega)]

omit [DecidableEq F] in
/-- The degree-two rounds' claim is affine in the starting claim: from `a + b` it is the claim
    from `a` plus `b` times the product of the challenges. -/
theorem quadRounds_add (ch : Nat → F) : ∀ (msgs : List (F × F)) (pos : Nat) (a b : F),
    Sumcheck.quadRounds ch pos (a + b) msgs =
      Sumcheck.quadRounds ch pos a msgs + b * (List.range msgs.length).foldl (fun x k => x * ch (pos + k)) 1
  | [], _, a, b => by simp [Sumcheck.quadRounds, Semiring.mul_one]
  | (c0, c2) :: rest, pos, a, b => by
    simp only [Sumcheck.quadRounds]
    have e : Dsig.Crypto.HiddenAlgebra.quadNext (a + b) c0 c2 (ch pos) =
        Dsig.Crypto.HiddenAlgebra.quadNext a c0 c2 (ch pos) + b * ch pos := by
      unfold Dsig.Crypto.HiddenAlgebra.quadNext; grind
    rw [e, quadRounds_add ch rest (pos + 1), List.length_cons, List.range_succ_eq_map, List.foldl_cons,
      List.foldl_map, foldl_mul, foldl_mul]
    have e2 : (fun k => ch (pos + Nat.succ k)) = (fun k => ch (pos + 1 + k)) := by
      funext k; rw [show pos + Nat.succ k = pos + 1 + k by omega]
    rw [e2, Nat.add_zero]
    grind

/-- `bit` is `Nat.testBit`. -/
theorem bit_eq (x : UInt64) (k : Nat) (hk : k < 2 ^ 64) : bit x (UInt64.ofNat k) = x.toNat.testBit k := by
  by_cases h : k < 64
  · exact WiringCSound.bit_eq x k h
  · have hlt : ¬ (UInt64.ofNat k < 64) := fun h' => h (by
      have := UInt64.lt_iff_toNat_lt.1 h'; rw [u_lt hk] at this; simpa using this)
    rw [bit, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [hlt]

/-- **`eqAtK` is `poly::eq_table`'s entry.** -/
theorem eqAtK_eq (t : Tok env) (b n idx : UInt64) (hb : b.toNat + n.toNat < 2 ^ 64) :
    eqAtK (H := Model env) t b n idx = Sumcheck.eqAt (vec t.s b.toNat n.toNat) idx.toNat := by
  unfold eqAtK Sumcheck.eqAt
  rw [loop_eq]
  have hn : n.toNat < 2 ^ 64 := by omega
  generalize n.toNat = m at hb hn
  induction m with
  | zero => rfl
  | succ m ih =>
    have hv : vec t.s b.toNat (m + 1) = vec t.s b.toNat m ++ [t.s.getD (b.toNat + m) 0] := by
      simp [vec, List.range_succ]
    rw [List.range_succ, List.foldl_append, ih (by omega) (by omega), hv, List.zipIdx_append,
      List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add]
    have hl : (vec t.s b.toNat m).length = m := by simp [vec]
    rw [hl, bit_eq idx m (by omega)]
    have e : (b + UInt64.ofNat m).toNat = b.toNat + m := by rw [u_add (by rw [u_lt (by omega)]; omega), u_lt (by omega)]
    simp only [Ops.mul, Ops.get, Ops.sub, Ops.one, UnifiedC.one, e]

omit [DecidableEq F] in
/-- The entries of `vec` from `v` on. -/
theorem vec_drop (s : List F) (b n v : Nat) : (vec s b n).drop v = vec s (b + v) (n - v) := by
  apply List.ext_getElem
  · simp [vec]
  · intro i h1 h2
    simp only [vec, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [Nat.add_assoc]

/-- **`suffixK` is `suf_1_r[v]`.** -/
theorem suffixK_eq (t : Tok env) (rb v m : UInt64) (hb : rb.toNat + m.toNat < 2 ^ 64) :
    suffixK (H := Model env) t rb v m = UnifiedDyn.suffix (vec t.s rb.toNat m.toNat) v.toNat := by
  unfold suffixK UnifiedDyn.suffix
  rw [vec_drop]
  split
  · rename_i hv
    have hv' := UInt64.le_iff_toNat_le.1 hv
    rw [loop_eq, UInt64.toNat_sub_of_le _ _ hv,
      foldl_mem_congr _ (fun a k => a * (1 - t.s.getD (rb.toNat + v.toNat + k) 0)) _ _ fun a k hk => by
        have hk' := List.mem_range.1 hk
        show a * (1 - t.s.getD (rb + v + UInt64.ofNat k).toNat 0) = _
        rw [u_add (by rw [u_add (by omega), u_lt (by omega)]; omega), u_add (by omega), u_lt (by omega)],
      foldl_mul]
    show (1 : F) * _ = _
    rw [Semiring.one_mul]
    simp only [vec, List.map_map]
    rfl
  · rename_i hv
    have hv' : m.toNat < v.toNat := by
      have := mt UInt64.le_iff_toNat_le.2 hv; omega
    simp [vec, show m.toNat - v.toNat = 0 by omega]
    rfl

/-! ## The round tails -/

omit [DecidableEq F] in
theorem quartTail_length : ∀ (m i j : Nat) (c : F), (quartTail env i j c m).length = 6 * m
  | 0, _, _, _ => rfl
  | m + 1, i, j, c => by simp [quartTail, quartTail_length m]; omega

omit [DecidableEq F] in
theorem quartTail_getD : ∀ (m i j : Nat) (c : F) (k : Nat), k < m →
    (quartTail env i j c m).getD (6 * k + 4) 0 = env.ch (j + k)
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, j, c, 0, _ => by simp [quartTail]
  | m + 1, i, j, c, k + 1, h => by
    simp only [quartTail]
    rw [show 6 * (k + 1) + 4 = 6 + (6 * k + 4) by omega]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.getD_eq_getElem?_getD.symm]
    simp only [List.length_cons, List.length_nil]
    rw [show 6 + (6 * k + 4) - 6 = 6 * k + 4 by omega, quartTail_getD m _ _ _ k (by omega)]
    congr 1; omega

omit [DecidableEq F] in
theorem cubicTail_length : ∀ (m i j : Nat) (c : F), (cubicTail env i j c m).length = 5 * m
  | 0, _, _, _ => rfl
  | m + 1, i, j, c => by simp [cubicTail, cubicTail_length m]; omega

omit [DecidableEq F] in
theorem cubicTail_getD : ∀ (m i j : Nat) (c : F) (k : Nat), k < m →
    (cubicTail env i j c m).getD (5 * k + 3) 0 = env.ch (j + k)
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, j, c, 0, _ => by simp [cubicTail]
  | m + 1, i, j, c, k + 1, h => by
    simp only [cubicTail]
    rw [show 5 * (k + 1) + 3 = 5 + (5 * k + 3) by omega]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.getD_eq_getElem?_getD.symm]
    simp only [List.length_cons, List.length_nil]
    rw [show 5 + (5 * k + 3) - 5 = 5 * k + 3 by omega, cubicTail_getD m _ _ _ k (by omega)]
    congr 1; omega

omit [DecidableEq F] in
theorem quadTail_length : ∀ (m i j : Nat) (c : F), (quadTail env i j c m).length = 4 * m
  | 0, _, _, _ => rfl
  | m + 1, i, j, c => by simp [quadTail, quadTail_length m]; omega

omit [DecidableEq F] in
theorem quadTail_getD : ∀ (m i j : Nat) (c : F) (k : Nat), k < m →
    (quadTail env i j c m).getD (4 * k + 2) 0 = env.ch (j + k)
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, j, c, 0, _ => by simp [quadTail]
  | m + 1, i, j, c, k + 1, h => by
    simp only [quadTail]
    rw [show 4 * (k + 1) + 2 = 4 + (4 * k + 2) by omega]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.getD_eq_getElem?_getD.symm]
    simp only [List.length_cons, List.length_nil]
    rw [show 4 + (4 * k + 2) - 4 = 4 * k + 2 by omega, quadTail_getD m _ _ _ k (by omega)]
    congr 1; omega

/-! ## The FFT-GKR verifier -/

/-- The state of the FFT-GKR verifier between layers: the point, the claim, the stream
    positions and the verdict. -/
structure LSt (F : Type) where
  r : List F
  v : F
  i : Nat
  j : Nat
  ok : Bool

/-- Four values received from position `i`. -/
def fin4 (i : Nat) : F × F × F × F := (env.rs i, env.rs (i + 1), env.rs (i + 2), env.rs (i + 3))

/-- Layer `l` of `Radix4FftGkr.verifyLayers` with the messages and challenges read from the
    streams, the check conjoined to the verdict instead of stopping. -/
def lstep (s : Radix4FftGkr.Spec) (st : LSt F) (l : Nat) : LSt F :=
  let q := s.q l
  let rho := (List.range q).map fun k => env.ch (st.j + k)
  let fin := fin4 env (st.i + 4 * q)
  let claim := Radix4FftGkr.chain st.v (quartMsgs env st.i q) rho
  let rhs := Radix4FftGkr.layerRhs env.emb s.subs (s.totalFolds + 2 * l) (st.r.getD 0 0) (st.r.getD 1 0)
    ((st.r.drop 2).take q) rho fin
  let b0 := env.ch (st.j + q)
  let b1 := env.ch (st.j + q + 1)
  { r := rho ++ [b0, b1] ++ st.r.drop (2 + q), v := Radix4FftGkr.foldFinals b0 b1 fin,
    i := st.i + 4 * q + 4, j := st.j + q + 2, ok := st.ok && decide (claim + rhs = 0) }

theorem fftLayer_eq (s : Radix4FftGkr.Spec) (d d0 nsub tf l : UInt64) (hd : d.toNat = s.d)
    (hd0 : d0.toNat = s.d0) (hn : nsub.toNat = s.totalFolds + s.finalVars) (htf : tf.toNat = s.totalFolds)
    (hl : 2 * l.toNat + 2 ≤ s.d) (hstep : s.totalFolds + s.d < 2 ^ 63) (p : List F) (st : LSt F)
    (hr : st.r.length = s.d)
    (hlen : (p ++ st.r ++ [st.v]).length + 8 * s.d + 8 < 2 ^ 64) :
    ∃ p', fftLayer (H := Model env) d d0 nsub tf (⟨p ++ st.r ++ [st.v], st.i, st.j, st.ok⟩ : Tok env) l =
      ⟨p' ++ (lstep env s st l.toNat).r ++ [(lstep env s st l.toNat).v], (lstep env s st l.toNat).i,
        (lstep env s st l.toNat).j, (lstep env s st l.toNat).ok⟩ ∧
      p'.length = (p ++ st.r ++ [st.v]).length + 7 * s.q l.toNat + 7 := by
  obtain ⟨r, v, i, j, ok⟩ := st
  simp only at hr hlen ⊢
  have hS : (p ++ r ++ [v]).length = p.length + s.d + 1 := by simp [hr]; omega
  rw [hS] at hlen ⊢
  obtain ⟨q, hq'⟩ : ∃ q, s.q l.toNat = q := ⟨_, rfl⟩
  have hqd : q + 2 ≤ s.d := by rw [← hq']; simp only [Radix4FftGkr.Spec.q]; omega
  have hql : q = s.d - 2 * l.toNat - 2 := by rw [← hq']; rfl
  unfold fftLayer
  dsimp only
  have hLn : (Ops.len (H := Model env) (⟨p ++ r ++ [v], i, j, ok⟩ : Tok env)).toNat = p.length + s.d + 1 := by
    show (UInt64.ofNat (p ++ r ++ [v]).length).toNat = _; rw [hS, u_lt (by omega)]
  rw [top_eq env (p ++ r) v i j ok (by simp; omega)]
  generalize Ops.len (H := Model env) (⟨p ++ r ++ [v], i, j, ok⟩ : Tok env) = L at hLn ⊢
  have hq : (d - 2 * l - 2).toNat = q := by
    rw [hql]; simp only [UInt64.toNat_sub, UInt64.toNat_mul, UInt64.reduceToNat, hd]; omega
  generalize d - 2 * l - 2 = Q at hq ⊢
  -- the positions the layer reads and writes
  have u0 : At (L - d - 1) (p.length) := by
    unfold At; simp only [UInt64.toNat_sub, UInt64.reduceToNat, hLn, hd]; omega
  have u1 : At (L - d - 1 + 1) (p.length + 1) := by
    unfold At; simp only [UInt64.toNat_add, UInt64.reduceToNat, u0.eq]; omega
  have u5 : At (L + 5) (p.length + s.d + 1 + 5) := by
    unfold At; simp only [UInt64.toNat_add, UInt64.reduceToNat, hLn]; omega
  have uF : ∀ k : UInt64, k.toNat < 6 → At (L + 1 + 6 * Q + Q + k) (p.length + s.d + 2 + 6 * q + q + k.toNat) := by
    intro k hk; unfold At; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hLn, hq]; omega
  have u2 : At (L - d - 1 + 2) (p.length + 2) := by
    unfold At; simp only [UInt64.toNat_add, UInt64.reduceToNat, u0.eq]; omega
  have uR : At (L + 1 + 6 * Q) (p.length + s.d + 2 + 6 * q) := by
    unfold At;
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hLn, hq]; omega
  have uS : At (tf + 2 * l) (s.totalFolds + 2 * l.toNat) := by
    unfold At;
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, htf]; omega
  have ud : At (L - d - 1 + 2 + Q) (p.length + 2 + q) := by
    unfold At;
    simp only [UInt64.toNat_add, UInt64.reduceToNat, u0.eq, hq]; omega
  have un : At (d - 2 - Q) (s.d - 2 - q) := by
    unfold At; simp only [UInt64.toNat_sub, UInt64.reduceToNat, hd, hq]; omega
  have uF0 := uF 0 (by decide)
  have uF1 := uF 1 (by decide)
  have uF2 := uF 2 (by decide)
  have uF3 := uF 3 (by decide)
  have uF4 := uF 4 (by decide)
  have uF5 := uF 5 (by decide)
  simp only [UInt64.reduceToNat, Nat.add_zero, UInt64.add_zero] at uF0 uF1 uF2 uF3 uF4 uF5
  -- the lists
  have hQT := quartTail_length env q i j v
  obtain ⟨rho, hrho⟩ : ∃ rho, (List.range q).map (fun k => env.ch (j + k)) = rho := ⟨_, rfl⟩
  have hrl : rho.length = q := by rw [← hrho]; simp
  obtain ⟨fins, hfin⟩ : ∃ fins, [env.rs (i + 4 * q), env.rs (i + 4 * q + 1), env.rs (i + 4 * q + 2),
      env.rs (i + 4 * q + 3)] = fins := ⟨_, rfl⟩
  have hfl : fins.length = 4 := by rw [← hfin]; rfl
  obtain ⟨B, hB⟩ : ∃ B, [env.ch (j + q), env.ch (j + q + 1)] = B := ⟨_, rfl⟩
  have hBl : B.length = 2 := by rw [← hB]; rfl
  obtain ⟨S3, hS3⟩ : ∃ S3, p ++ (r ++ v :: v :: (quartTail env i j v q ++ (rho ++ fins))) = S3 := ⟨_, rfl⟩
  have hS3l : S3.length = p.length + s.d + 2 + 6 * q + q + 4 := by rw [← hS3]; simp [hr, hQT, hrl, hfl]; omega
  have hS5 : (S3 ++ B).length = p.length + s.d + 2 + 6 * q + q + 6 := by
    simp only [List.length_append, hS3l, hBl]
  have hS6 : (S3 ++ B ++ rho).length = p.length + s.d + 2 + 6 * q + q + 6 + q := by
    simp only [List.length_append, hS3l, hBl, hrl]
  -- the reads
  have hr0 : 0 < r.length := by omega
  have hr1 : 1 < r.length := by omega
  have g0 : S3.getD p.length 0 = r.getD 0 0 := by
    have := getD_mid p (r ++ v :: v :: (quartTail env i j v q ++ (rho ++ fins))) 0
    rw [Nat.add_zero, getD_pre hr0] at this
    rw [← hS3, this]
  have g1 : S3.getD (p.length + 1) 0 = r.getD 1 0 := by rw [← hS3, getD_mid, getD_pre hr1]
  have hF : ∀ k, k < 4 → S3.getD (p.length + s.d + 2 + 6 * q + q + k) 0 = fins.getD k 0 := by
    intro k hk
    rw [← hS3, show p.length + s.d + 2 + 6 * q + q + k = p.length + (r.length + ((6 * q + (q + k)) + 1 + 1)) by omega,
      getD_mid, getD_mid, List.getD_cons_succ, List.getD_cons_succ, ← hQT, getD_mid, ← hrl, getD_mid]
  have hF0 := hF 0 (by decide)
  simp only [Nat.add_zero] at hF0
  have hv1 : vec S3 (p.length + 2) q = (r.drop 2).take q := by
    rw [← hS3, vec_mid, vec_pre _ _ _ _ (by omega), vec_slice _ _ _ (by omega)]
  have hv2 : vec S3 (p.length + s.d + 2 + 6 * q) q = rho := by
    rw [show S3 = (p ++ r ++ [v, v] ++ quartTail env i j v q) ++ (rho ++ fins) by rw [← hS3]; simp,
      show p.length + s.d + 2 + 6 * q = (p ++ r ++ [v, v] ++ quartTail env i j v q).length by simp [hr, hQT]; omega,
      vec_app _ _ _ (by simp; omega), List.take_append_of_le_length (by omega), ← hrl, List.take_length]
  have hv2' : vec (S3 ++ B) (p.length + s.d + 2 + 6 * q) q = rho := by
    rw [vec_pre _ _ _ _ (by omega), hv2]
  have hvB : vec (S3 ++ B ++ rho) S3.length 2 = B := by
    rw [vec_pre _ _ _ _ (by simp only [List.length_append, hBl]; omega), vec_app _ _ _ (by omega),
      List.take_of_length_le (by omega)]
  have hv3 : vec (S3 ++ B ++ rho ++ B) (p.length + 2 + q) (s.d - 2 - q) = r.drop (2 + q) := by
    rw [vec_pre _ _ _ _ (by simp only [List.length_append, hS6]; omega),
      vec_pre _ _ _ _ (by simp only [List.length_append, hS5]; omega),
      vec_pre _ _ _ _ (by omega), ← hS3, show p.length + 2 + q = p.length + (2 + q) by omega, vec_mid,
      vec_pre _ _ _ _ (by omega), vec_slice _ _ _ (by omega), List.take_of_length_le (by simp; omega)]
  have hb0 : (S3 ++ B).getD S3.length 0 = env.ch (j + q) := by
    rw [← Nat.add_zero S3.length, getD_mid, ← hB]; rfl
  have hb1 : (S3 ++ B).getD (S3.length + 1) 0 = env.ch (j + q + 1) := by rw [getD_mid, ← hB]; rfl
  have n1 : p.length + s.d + 2 + 6 * q + q ≤ (S3 ++ B).length ∧ (S3 ++ B).length + q < 2 ^ 64 := by
    rw [hS5]; omega
  have n2 : S3.length + 2 ≤ (S3 ++ B ++ rho).length ∧ (S3 ++ B ++ rho).length + 2 < 2 ^ 64 := by
    rw [hS6, hS3l]; omega
  have n3 : p.length + 2 + q + (s.d - 2 - q) ≤ (S3 ++ B ++ rho ++ B).length ∧
      (S3 ++ B ++ rho ++ B).length + (s.d - 2 - q) < 2 ^ 64 := by
    simp only [List.length_append, hS6, hBl] at *; omega
  have n4 : p.length + 2 + q < 2 ^ 64 ∧ p.length + s.d + 2 + 6 * q + q < 2 ^ 64 ∧ q + 1 < 2 ^ 64 ∧
      s.totalFolds + 2 * l.toNat + 1 < 2 ^ 64 := by omega
  have n5 : ∀ k, k < q → p.length + s.d + 1 + 5 + 6 * k < (p ++ r ++ [v] ++ v :: quartTail env i j v q).length := by
    intro k hk; simp [hQT, hr]; omega
  have n6 : (p ++ r ++ [v] ++ v :: quartTail env i j v q).length + q < 2 ^ 64 := by simp [hQT, hr]; omega
  have u4 : At (L + 1 + 6 * Q + Q + 4) S3.length := by rw [hS3l]; exact uF4
  -- the gathers
  have hg1 : gather (H := Model env) (⟨p ++ r ++ [v] ++ v :: quartTail env i j v q, i + 4 * q, j + q, ok⟩ : Tok env)
      (L + 5) 6 Q = ⟨p ++ r ++ [v] ++ v :: quartTail env i j v q ++ rho, i + 4 * q, j + q, ok⟩ := by
    rw [gather_eq env _ _ _ _ _ _ _ (by intro k hk; rw [u5.eq]; rw [hq] at hk; exact n5 k hk) (by rw [hq]; exact n6),
      ← hrho]
    simp only [hq, u5.eq, UInt64.reduceToNat, St.mk.injEq, and_true, List.append_cancel_left_eq]
    apply List.map_congr_left
    intro k hk
    have hk' := List.mem_range.1 hk
    rw [show p.length + s.d + 1 + 5 + 6 * k = (p ++ r ++ [v]).length + 1 + (6 * k + 4) by simp [hr]; omega,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    rw [show (p ++ r ++ [v]).length + 1 + (6 * k + 4) - (p ++ r ++ [v]).length = (6 * k + 4) + 1 by omega,
      List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD, quartTail_getD env q i j v k hk']
  have ga : ∀ (X : List F) (i' j' : Nat) (o : Bool) (b n : UInt64) (bn nn : Nat), b.toNat = bn → n.toNat = nn →
      bn + nn ≤ X.length → X.length + nn < 2 ^ 64 →
      gather (H := Model env) (⟨X, i', j', o⟩ : Tok env) b 1 n = ⟨X ++ vec X bn nn, i', j', o⟩ := by
    intro X i' j' o b n bn nn hb hn h1 h2
    rw [gather_eq env _ _ _ _ _ _ _ (by intro k hk; simp only [UInt64.reduceToNat]; omega) (by omega)]
    simp only [UInt64.reduceToNat, hb, hn, map_vec]
  have hga1 := ga (S3 ++ B) (i + 4 * q + 4) (j + q + 2) (ok && decide (Radix4FftGkr.chain v (quartMsgs env i q) rho +
      Radix4FftGkr.layerRhs env.emb s.subs (s.totalFolds + 2 * l.toNat) (r.getD 0 0) (r.getD 1 0) ((r.drop 2).take q)
        rho (fins.getD 0 0, fins.getD 1 0, fins.getD 2 0, fins.getD 3 0) = 0))
      (L + 1 + 6 * Q) Q _ _ uR hq n1.1 n1.2
  rw [hv2'] at hga1
  have hga2 := ga (S3 ++ B ++ rho) (i + 4 * q + 4) (j + q + 2) (ok && decide (Radix4FftGkr.chain v (quartMsgs env i q) rho +
      Radix4FftGkr.layerRhs env.emb s.subs (s.totalFolds + 2 * l.toNat) (r.getD 0 0) (r.getD 1 0) ((r.drop 2).take q)
        rho (fins.getD 0 0, fins.getD 1 0, fins.getD 2 0, fins.getD 3 0) = 0))
      (L + 1 + 6 * Q + Q + 4) 2 S3.length 2 u4 rfl n2.1 n2.2
  rw [hvB] at hga2
  have hga3 := ga (S3 ++ B ++ rho ++ B) (i + 4 * q + 4) (j + q + 2) (ok && decide (Radix4FftGkr.chain v
      (quartMsgs env i q) rho + Radix4FftGkr.layerRhs env.emb s.subs (s.totalFolds + 2 * l.toNat) (r.getD 0 0)
        (r.getD 1 0) ((r.drop 2).take q) rho (fins.getD 0 0, fins.getD 1 0, fins.getD 2 0, fins.getD 3 0) = 0))
      (L - d - 1 + 2 + Q) (d - 2 - Q) _ _ ud un n3.1 n3.2
  rw [hv3] at hga3
  have hrhs := layerRhsK_eq env (⟨S3, i + 4 * q + 4, j + q, ok⟩ : Tok env) (L - d - 1 + 2) (L + 1 + 6 * Q) Q d0 nsub
    (tf + 2 * l) (r.getD 0 0) (r.getD 1 0) (fins.getD 0 0) (fins.getD 1 0) (fins.getD 2 0) (fins.getD 3 0)
    (by rw [u2.eq, hq]; exact n4.1) (by rw [uR.eq, hq]; exact n4.2.1) (by rw [hq]; exact n4.2.2.1)
    (by rw [uS.eq]; exact n4.2.2.2)
  simp only [u2.eq, uR.eq, hq, uS.eq, hd0, hn, hv1, hv2] at hrhs
  have e4 : (List.range (4 : UInt64).toNat).map (fun k => env.rs (i + 4 * q + k)) = fins := by
    rw [← hfin]; simp [List.range_succ]
  have e2 : (List.range (2 : UInt64).toNat).map (fun k => env.ch (j + q + k)) = B := by
    rw [← hB]; simp [List.range_succ]

  sorry

end Dsig.Verifier.UnifiedCDyn

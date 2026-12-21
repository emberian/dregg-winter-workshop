-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Verifier.UnifiedCDynFft

/-! # What `dynK` reads, and its outer sum-check

* `decode`, `pinsOf`: the shape and the pinned words the statement's words
  hold. `wordsOk_lt`: the bounds `wordsOkK` checks. `maxOuterK_eq`.
* `pfOf`: the proof the prover's stream holds, for a shape. `toFields_pfOf`:
  its fields in `UnifiedStepProof::to_fields`'s order are the stream's first
  `sends` values.
* `flat`: the scratch list of the prior claims.
* `outerK_eq`: `outerK` pushes the finals received and the outer point, and
  conjoins the terminal check `UnifiedDyn.outerExpected = 0` at the claim
  `Sumcheck.verifyRounds` returns. `outerPhase_eq`: with the case of no
  region, its verdict is `UnifiedDyn.outer`'s.
* `fftPhase_eq`: the FFT-GKR phase, run or skipped, is `UnifiedDyn.fftVerify`.
-/

namespace Dsig.Verifier.UnifiedCDyn

open Dsig.Verifier.UnifiedC Dsig.Verifier.UnifiedCSound Lean.Grind Dsig.Spine
open Dsig.Verifier.UnifiedDyn (Shape Proof Out)

set_option autoImplicit false

variable {F : Type} [CommRing F] [DecidableEq F] (env : Env F)

/-! ## Reading a segment -/

/-- An entry of the segment `B` of `A ++ (B ++ C)`. -/
theorem seg_get (S A B C : List F) (n k : Nat) (hS : A ++ (B ++ C) = S) (hn : n = A.length + k) (hk : k < B.length) :
    S.getD n 0 = B.getD k 0 := by
  rw [← hS, hn, getD_mid, getD_pre hk]

omit [DecidableEq F] in
/-- The segment `B` of `A ++ (B ++ C)`. -/
theorem seg_vec (S A B C : List F) (b n : Nat) (hS : A ++ (B ++ C) = S) (hb : b = A.length) (hn : n = B.length) :
    vec S b n = B := by
  rw [← hS, hb, hn, vec_app _ _ _ (by simp), List.take_left]

omit [CommRing F] [DecidableEq F] in
theorem getD_map_range {α : Type} (f : Nat → α) (d : α) {n k : Nat} (h : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, h]

/-- **`sumK` is `UnifiedDyn.sumIdx`** of a list whose entries its body reads. -/
theorem sumK_idx {α : Type} (n : UInt64) (f : UInt64 → F) (g : Nat → α → F) (d : α) (xs : List α)
    (hl : xs.length = n.toNat) (h : ∀ k, k < n.toNat → f (UInt64.ofNat k) = g k (xs.getD k d)) :
    sumK (H := Model env) n f = UnifiedDyn.sumIdx g 0 xs := by
  rw [sumK_eq, ← foldl_sumIdx g d xs 0, hl]
  exact foldl_mem_congr _ _ _ _ fun a k hk => by rw [h k (List.mem_range.1 hk), Nat.zero_add]

/-! ## The outer sum-check -/

/-- The `k` triples of finals the stream holds from position `i`. -/
def trips (i k : Nat) : List (F × F × F) :=
  (List.range k).map fun j => (env.rs (i + 3 * j), env.rs (i + 3 * j + 1), env.rs (i + 3 * j + 2))

omit [CommRing F] [DecidableEq F] in
theorem zip_getD {α β : Type} (a : List α) (b : List β) (da : α) (db : β) (k : Nat) (ha : k < a.length) (hb : k < b.length) :
    (a.zip b).getD k (da, db) = (a.getD k da, b.getD k db) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_zip]; omega), List.getElem_zip]
  simp [List.getD_eq_getElem?_getD, ha, hb]

theorem outerK_eq (p : List F) (ok : Bool) (k m vb : UInt64) (vars : List Nat) (hvl : vars.length = k.toNat)
    (hv : ∀ j, j < k.toNat → vars.getD j 0 = (env.w (vb + UInt64.ofNat j)).toNat)
    (hk : k.toNat < 2 ^ 32) (hm : m.toNat < 2 ^ 32) (hp : p.length < 2 ^ 40) :
    ∃ x f, outerK (H := Model env) (⟨p, 0, 0, ok⟩ : Tok env) k m vb =
        ⟨p ++ x ++ (List.range (3 * k.toNat)).map (fun j => env.rs (3 * m.toNat + j)) ++
            (List.range m.toNat).map (fun j => env.ch (m.toNat + 1 + j)),
          3 * m.toNat + 3 * k.toNat, 2 * m.toNat + 1,
          ok && decide (UnifiedDyn.outerExpected vars (trips env (3 * m.toNat) k.toNat) ((List.range m.toNat).map env.ch)
            ((List.range m.toNat).map (fun j => env.ch (m.toNat + 1 + j))) (env.ch m.toNat) f = 0)⟩ ∧
      x.length = 6 * m.toNat + 2 ∧
      Sumcheck.verifyRounds env.node env.inv 0 (cubicMsgs env 0 m.toNat) m.toNat 3 env.ch (m.toNat + 1) =
        some ((List.range m.toNat).map (fun j => env.ch (m.toNat + 1 + j)), f) := by
  have hL : (Ops.len (H := Model env) (⟨p, 0, 0, ok⟩ : Tok env)).toNat = p.length := u_lt (by show p.length < _; omega)
  unfold outerK
  dsimp only
  generalize Ops.len (H := Model env) (⟨p, 0, 0, ok⟩ : Tok env) = L at hL ⊢
  have hm1 : (m + 1).toNat = m.toNat + 1 := by simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
  have hk3 : (3 * k).toNat = 3 * k.toNat := by simp only [UInt64.toNat_mul, UInt64.reduceToNat]; omega
  have hz : (zero : Model env) = (0 : F) := rfl
  rw [draws_eq, hm1, hz]
  simp only [Nat.zero_add]
  obtain ⟨D, hD⟩ : ∃ D, (List.range (m.toNat + 1)).map env.ch = D := ⟨_, rfl⟩
  have hDl : D.length = m.toNat + 1 := by rw [← hD]; simp
  have hbd : (p ++ D).length + 1 + 5 * m.toNat < 2 ^ 64 := by rw [List.length_append, hDl]; omega
  rw [show (List.range (m.toNat + 1)).map (fun k => env.ch k) = D from hD]
  have hver := cubicRounds_verify env (⟨p ++ D, 0, m.toNat + 1, ok⟩ : Tok env) 0 m hbd
  obtain ⟨f, hf⟩ : ∃ f, top (H := Model env) (cubicRounds (H := Model env)
    (⟨p ++ D, 0, m.toNat + 1, ok⟩ : Tok env) (0 : F) m) = f := ⟨_, rfl⟩
  rw [hf] at hver ⊢
  rw [cubicRounds_eq env _ _ _ hbd]
  simp only [Nat.zero_add]
  have hTl := cubicTail_length env m.toNat 0 (m.toNat + 1) 0
  have hTg := cubicTail_getD env m.toNat 0 (m.toNat + 1) 0
  generalize cubicTail env 0 (m.toNat + 1) 0 m.toNat = T at hTl hTg ⊢
  rw [recvs_eq, hk3]
  obtain ⟨R, hR⟩ : ∃ R, (List.range (3 * k.toNat)).map (fun j => env.rs (3 * m.toNat + j)) = R := ⟨_, rfl⟩
  have hRl : R.length = 3 * k.toNat := by rw [← hR]; simp
  obtain ⟨O, hO⟩ : ∃ O, (List.range m.toNat).map (fun j => env.ch (m.toNat + 1 + j)) = O := ⟨_, rfl⟩
  have hOl : O.length = m.toNat := by rw [← hO]; simp
  rw [hR, hO]
  have hb5 : (L + m + 5).toNat = p.length + m.toNat + 5 := by
    simp only [UInt64.toNat_add, UInt64.reduceToNat, hL]; omega
  have hSl : (p ++ D ++ 0 :: T ++ R).length = p.length + 6 * m.toNat + 2 + 3 * k.toNat := by
    simp only [List.length_append, List.length_cons, hDl, hTl, hRl]; omega
  rw [gather_eq env _ _ _ _ _ _ _ (by intro k hk; simp only [UInt64.reduceToNat, hb5, hSl]; omega) (by rw [hSl]; omega)]
  have hG : (List.range m.toNat).map (fun k => (p ++ D ++ 0 :: T ++ R).getD ((L + m + 5).toNat + (5 : UInt64).toNat * k) 0) = O := by
    rw [← hO]
    refine List.map_congr_left fun q hq => ?_
    have hq' := List.mem_range.1 hq
    rw [hb5, seg_get _ (p ++ D ++ [0]) T R _ (5 * q + 3) (by simp)
      (by simp only [List.length_append, List.length_singleton, hDl, UInt64.reduceToNat]; omega) (by omega), hTg q hq']
  rw [hG]
  obtain ⟨S, hS⟩ : ∃ S, p ++ D ++ 0 :: T ++ R ++ O = S := ⟨_, rfl⟩
  rw [hS]
  refine ⟨D ++ 0 :: T, f, ?_, by simp only [List.length_append, List.length_cons, hDl, hTl]; omega, by rw [← hO]; exact hver⟩
  rw [show p ++ (D ++ 0 :: T) ++ R ++ O = S by rw [← hS]; simp]
  have hfb : (L + m + 2 + 5 * m).toNat = p.length + 6 * m.toNat + 2 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hL]; omega
  generalize L + m + 2 + 5 * m = fb at hfb ⊢
  have hrb : (fb + 3 * k).toNat = p.length + 6 * m.toNat + 2 + 3 * k.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hfb]; omega
  generalize fb + 3 * k = rb at hrb ⊢
  have hal : Ops.get (H := Model env) (⟨S, 3 * m.toNat + 3 * k.toNat, m.toNat + 1 + m.toNat, ok⟩ : Tok env) (L + m) =
      env.ch m.toNat := by
    rw [get_eq env _ _ (p.length + m.toNat) (by simp only [UInt64.toNat_add, hL]; omega)]
    rw [seg_get S p D (0 :: T ++ R ++ O) _ m.toNat (by rw [← hS]; simp) rfl (by omega), ← hD,
      getD_map_range _ _ (by omega)]
  have htau : vec S p.length m.toNat = (List.range m.toNat).map env.ch := by
    refine seg_vec S p _ ([env.ch m.toNat] ++ 0 :: T ++ R ++ O) _ _ ?_ rfl (by simp)
    rw [← hS, ← hD, List.range_succ]; simp
  have hrO : vec S (p.length + 6 * m.toNat + 2 + 3 * k.toNat) m.toNat = O :=
    seg_vec S (p ++ D ++ 0 :: T ++ R) O [] _ _ (by rw [← hS]; simp) hSl.symm hOl.symm
  have hfin : ∀ q, q < 3 * k.toNat → S.getD (p.length + 6 * m.toNat + 2 + q) 0 = env.rs (3 * m.toNat + q) := by
    intro q hq
    rw [seg_get S (p ++ D ++ 0 :: T) R O _ q (by rw [← hS]; simp)
      (by simp only [List.length_append, List.length_cons, hDl, hTl]; omega) (by omega), ← hR, getD_map_range _ _ hq]
  rw [hal, eqVec_eq env _ _ _ _ (by rw [hL]; omega) (by rw [hrb]; omega), hL, hrb, htau, hrO, assertZero_eq]
  have hsum : (sumK (H := Model env) k fun j => Ops.mul (Ops.add (Ops.mul
        (Ops.get (⟨S, 3 * m.toNat + 3 * k.toNat, m.toNat + 1 + m.toNat, ok⟩ : Tok env) (fb + 3 * j))
        (Ops.get (⟨S, 3 * m.toNat + 3 * k.toNat, m.toNat + 1 + m.toNat, ok⟩ : Tok env) (fb + 3 * j + 1)))
        (Ops.get (⟨S, 3 * m.toNat + 3 * k.toNat, m.toNat + 1 + m.toNat, ok⟩ : Tok env) (fb + 3 * j + 2)))
        (Ops.mul (Ops.mul (powK (H := Model env) (env.ch m.toNat) j)
            (Sumcheck.eqEval ((List.range m.toNat).map env.ch) O : F))
          (suffixK (⟨S, 3 * m.toNat + 3 * k.toNat, m.toNat + 1 + m.toNat, ok⟩ : Tok env) rb
            (Ops.word (H := Model env) (vb + j)) m))) =
      UnifiedDyn.sumIdx (fun q (z : Nat × (F × F × F)) =>
        (z.2.1 * z.2.2.1 + z.2.2.2) * (UnifiedDyn.pow (env.ch m.toNat) q *
          Sumcheck.eqEval ((List.range m.toNat).map env.ch) O * UnifiedDyn.suffix O z.1)) 0
        (vars.zip (trips env (3 * m.toNat) k.toNat)) := by
    refine sumK_idx env k _ _ (0, (0, 0, 0)) _ (by simp [trips, hvl]) fun q hq => ?_
    have hq0 : (UInt64.ofNat q).toNat = q := u_lt (by omega)
    have hq1 : (fb + 3 * UInt64.ofNat q).toNat = p.length + 6 * m.toNat + 2 + 3 * q := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hfb, hq0]; omega
    have hq2 : (fb + 3 * UInt64.ofNat q + 1).toNat = p.length + 6 * m.toNat + 2 + (3 * q + 1) := by
      rw [UInt64.toNat_add, hq1]; simp only [UInt64.reduceToNat]; omega
    have hq3 : (fb + 3 * UInt64.ofNat q + 2).toNat = p.length + 6 * m.toNat + 2 + (3 * q + 2) := by
      rw [UInt64.toNat_add, hq1]; simp only [UInt64.reduceToNat]; omega
    rw [get_eq env _ _ _ hq1, get_eq env _ _ _ hq2, get_eq env _ _ _ hq3, powK_eq, hq0,
      suffixK_eq env _ _ _ _ (by rw [hrb]; omega), hrb]
    simp only [hrO]
    rw [hfin _ (by omega), hfin _ (by omega), hfin _ (by omega), zip_getD _ _ _ _ _ (by omega) (by simp [trips]; omega),
      hv q hq, trips, getD_map_range _ _ hq]
    rfl
  rw [hsum]
  simp only [St.mk.injEq, true_and]
  exact ⟨by omega, rfl⟩

/-! ## The statement's words -/

/-- Word `n` of the statement, as a number. -/
def wn (w : UInt64 → UInt64) (n : Nat) : Nat := (w (UInt64.ofNat n)).toNat

/-- The shape the statement's words hold (the table in `Dsig.Verifier.UnifiedC`). -/
def decode (w : UInt64 → UInt64) : Shape where
  words := (List.range (wn w 0)).map fun j => wn w (17 + j)
  exts := (List.range (wn w 1)).map fun j => wn w (17 + (wn w 0 + j))
  fft := if wn w 16 = 0 then none else
    some { d0 := wn w 7, totalFolds := wn w 8, finalVars := wn w 9, logInvRate := wn w 10, batchVars := wn w 11 }
  bitVars := wn w 2
  tails := wn w 3
  linkR := wn w 4
  linkL := wn w 5
  linkP := wn w 6
  transcript := wn w 14 == 1
  squeeze := wn w 15 == 1

/-- The pinned words the statement holds after the regions' variables. -/
def pinsOf (w : UInt64 → UInt64) : List Dsig.BinField.GF2_64 :=
  (List.range (wn w 13)).map fun i =>
    ⟨(w (UInt64.ofNat (17 + (wn w 0 + wn w 1) + i))).toNat, (w (UInt64.ofNat (17 + (wn w 0 + wn w 1) + i))).toNat_lt⟩

theorem foldl_and (P : Nat → Bool) : ∀ (n : Nat) (b : Bool),
    (List.range n).foldl (fun ok k => ok && P k) b = true ↔ b = true ∧ ∀ k, k < n → P k = true
  | 0, b => by simp
  | n + 1, b => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Bool.and_eq_true, foldl_and P n b]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun k hk => ?_⟩
      by_cases h : k = n
      · exact h ▸ h3
      · exact h2 k (by omega)
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun k hk => h2 k (by omega)⟩, h2 n (by omega)⟩

/-- **What `wordsOkK` checks**: the counts and every region's variables are below `2 ^ 16`, and
    the three part words are 0 or 1. -/
theorem wordsOk_lt (h : wordsOkK (Model env) = true) :
    (∀ n, n < 17 → wn env.w n < 65536) ∧ (∀ j, j < wn env.w 0 + wn env.w 1 → wn env.w (17 + j) < 65536) ∧
      wn env.w 14 < 2 ∧ wn env.w 15 < 2 ∧ wn env.w 16 < 2 := by
  unfold wordsOkK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, loop_eq, loop_eq] at h
  obtain ⟨⟨⟨h, h14⟩, h15⟩, h16⟩ := h
  have h1 := ((foldl_and (fun k => decide (wd (Model env) (UInt64.ofNat k) < 65536)) _ _).1 h.1).2
  have h2 := ((foldl_and (fun k => decide (wd (Model env) (17 + UInt64.ofNat k) < 65536)) _ _).1 h.2).2
  have h1' : ∀ n, n < 17 → wn env.w n < 65536 := fun n hn => by
    have := UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true (h1 n hn)); exact this
  refine ⟨h1', fun j hj => ?_, UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true h14),
    UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true h15), UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true h16)⟩
  have e : (wd (Model env) 0 + wd (Model env) 1).toNat = wn env.w 0 + wn env.w 1 :=
    u_add (by have := h1' 0 (by decide); have := h1' 1 (by decide); show wn env.w 0 + wn env.w 1 < _; omega)
  have := UInt64.lt_iff_toNat_lt.1 (of_decide_eq_true (h2 j (by rw [e]; exact hj)))
  rw [wn, UInt64.ofNat_add]; exact this

theorem foldr_max_snoc : ∀ (l : List Nat) (x : Nat), (l ++ [x]).foldr max 0 = max (l.foldr max 0) x
  | [], x => by simp
  | y :: l, x => by simp only [List.cons_append, List.foldr_cons, foldr_max_snoc l x, Nat.max_assoc]

theorem foldr_max_lt (B : Nat) (hB : 0 < B) : ∀ (l : List Nat), (∀ x ∈ l, x < B) → l.foldr max 0 < B
  | [], _ => hB
  | y :: l, h => by
    have := foldr_max_lt B hB l fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h y (List.mem_cons_self ..)
    simp only [List.foldr_cons]; omega

omit [CommRing F] [DecidableEq F] in
theorem decode_vars : (decode env.w).words ++ (decode env.w).exts =
    (List.range (wn env.w 0 + wn env.w 1)).map fun j => wn env.w (17 + j) := by
  simp only [decode, List.range_add, List.map_append, List.map_map, Function.comp_def]

theorem maxOuterK_eq (k : UInt64) (hk : k.toNat = wn env.w 0 + wn env.w 1) :
    (maxOuterK (Model env) k).toNat = (decode env.w).maxOuter := by
  unfold maxOuterK UnifiedDyn.Shape.maxOuter
  rw [decode_vars, loop_eq, hk]
  generalize wn env.w 0 + wn env.w 1 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.map_append, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
      foldr_max_snoc, ← ih]
    have e : wn env.w (17 + n) = (wd (Model env) (17 + UInt64.ofNat n)).toNat := by rw [wn, UInt64.ofNat_add]; rfl
    rw [e]
    split
    · rename_i h; have := UInt64.lt_iff_toNat_lt.1 h; omega
    · rename_i h; have := mt UInt64.lt_iff_toNat_lt.2 h; omega

/-! ## The proof the stream holds -/

/-- The values the FFT-GKR proof of a shape holds: none without that part. -/
def fftSendsOf (sh : Shape) : Nat :=
  match sh.fft with
  | none => 0
  | some s => fftSends s

/-- The proof whose `UnifiedStepProof::to_fields` is the prover's stream: the outer rounds, the
    finals of the word and of the extension regions, the FFT-GKR proof, the inner rounds and the
    table value (`UnifiedStepSpec::proof_from_fields`). -/
def pfOf (sh : Shape) : Proof F :=
  let m := sh.maxOuter
  let i := 3 * m + 3 * sh.regions
  { outer := cubicMsgs env 0 m
    wordFinals := trips env (3 * m) sh.words.length
    extFinals := trips env (3 * m + 3 * sh.words.length) sh.exts.length
    fft := sh.fft.map fun s => fftOf env s i
    inner := quadMsgs env (i + fftSendsOf sh) sh.bitVars
    tableVal := env.rs (i + fftSendsOf sh + 2 * sh.bitVars) }

/-- `hidden_shape().sends`: the values a proof of this shape holds. -/
def sends (sh : Shape) : Nat := 3 * sh.maxOuter + 3 * sh.regions + fftSendsOf sh + 2 * sh.bitVars + 1

/-- `UnifiedStepProof::to_fields`. -/
def toFields (pf : Proof F) : List F :=
  pf.outer.flatten ++ (pf.wordFinals ++ pf.extFinals).flatMap (fun v => [v.1, v.2.1, v.2.2]) ++
    (match pf.fft with
      | none => []
      | some f => f.cwVal :: f.layers.flatMap (fun l => l.rounds.flatMap (fun r => [r.1, r.2.1, r.2.2.1, r.2.2.2]) ++
          [l.finals.1, l.finals.2.1, l.finals.2.2.1, l.finals.2.2.2])) ++
    pf.inner.flatMap (fun r => [r.1, r.2]) ++ [pf.tableVal]

/-- The `n` values from position `i`. -/
def rd (i n : Nat) : List F := (List.range n).map fun k => env.rs (i + k)

omit [CommRing F] [DecidableEq F] in
theorem rd_add (i a b : Nat) : rd env i (a + b) = rd env i a ++ rd env (i + a) b := by
  simp only [rd, List.range_add, List.map_append, List.map_map, Function.comp_def, Nat.add_assoc]

omit [CommRing F] [DecidableEq F] in
theorem rd_chunks (c i : Nat) : ∀ n, ((List.range n).flatMap fun k => rd env (i + c * k) c) = rd env i (c * n)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, rd_chunks c i n, Nat.mul_succ, rd_add]; simp

omit [CommRing F] [DecidableEq F] in
theorem trips_add (i a b : Nat) : trips env i (a + b) = trips env i a ++ trips env (i + 3 * a) b := by
  simp only [trips, List.range_add, List.map_append, List.map_map, Function.comp_def, Nat.mul_add, Nat.add_assoc]

omit [CommRing F] [DecidableEq F] in
theorem layers_fields (s : Radix4FftGkr.Spec) : ∀ n l i,
    (layersOf env s n l i).flatMap (fun l => l.rounds.flatMap (fun r => [r.1, r.2.1, r.2.2.1, r.2.2.2]) ++
      [l.finals.1, l.finals.2.1, l.finals.2.2.1, l.finals.2.2.2]) =
      rd env i ((List.range' l n).map fun l => 4 * s.q l + 4).sum
  | 0, _, _ => rfl
  | n + 1, l, i => by
    rw [layersOf, List.flatMap_cons, layers_fields s n, List.range'_succ, List.map_cons, List.sum_cons, rd_add, rd_add,
      ← rd_chunks env 4 i (s.q l), Nat.add_assoc i]
    congr 1
    simp only [quartMsgs, List.flatMap_map]
    rfl

omit [CommRing F] [DecidableEq F] in
/-- **`pfOf` is the proof the stream holds**: its fields, in `UnifiedStepProof::to_fields`'s order, are
    the stream's first `sends` values. -/
theorem toFields_pfOf (sh : Shape) : toFields (pfOf env sh) = (List.range (sends sh)).map env.rs := by
  have h : (List.range (sends sh)).map env.rs = rd env 0 (sends sh) := by simp only [rd, Nat.zero_add]
  have ho : (cubicMsgs env 0 sh.maxOuter).flatten = rd env 0 (3 * sh.maxOuter) := by
    rw [← rd_chunks, List.flatMap_def]; rfl
  have ht : ∀ i n, (trips env i n).flatMap (fun v => [v.1, v.2.1, v.2.2]) = rd env i (3 * n) := by
    intro i n; rw [← rd_chunks, trips, List.flatMap_map]; rfl
  have hi : ∀ i n, (quadMsgs env i n).flatMap (fun v => [v.1, v.2]) = rd env i (2 * n) := by
    intro i n; rw [← rd_chunks, quadMsgs, List.flatMap_map]; rfl
  rw [h]
  have hf : ∀ i, (match (sh.fft.map fun s => fftOf env s i) with
      | none => []
      | some f => f.cwVal :: f.layers.flatMap (fun l => l.rounds.flatMap (fun r => [r.1, r.2.1, r.2.2.1, r.2.2.2]) ++
          [l.finals.1, l.finals.2.1, l.finals.2.2.1, l.finals.2.2.2])) = rd env i (fftSendsOf sh) := by
    intro i
    unfold fftSendsOf
    cases sh.fft with
    | none => rfl
    | some s =>
      simp only [Option.map_some, fftOf, layers_fields, fftSends, List.range_eq_range']
      rw [rd_add]; rfl
  simp only [toFields, pfOf, ho, ← trips_add, ht, hi, hf, sends, UnifiedDyn.Shape.regions]
  rw [rd_add, rd_add, rd_add, rd_add]
  simp only [Nat.zero_add, List.append_assoc, Nat.add_assoc]
  rfl

/-! ## The prior claims -/

/-- The scratch list `dynK` starts from: per prior claim its point, then its value. -/
def flat (priors : List (List F × F)) : List F := priors.flatMap fun z => z.1 ++ [z.2]

omit [DecidableEq F] in
theorem flat_split (n : Nat) : ∀ (priors : List (List F × F)), (∀ z ∈ priors, z.1.length = n) → ∀ q, q < priors.length →
    ∃ B C, B ++ ((priors.getD q ([], 0)).1 ++ (priors.getD q ([], 0)).2 :: C) = flat priors ∧
      B.length = q * (n + 1) ∧ (priors.getD q ([], 0)).1.length = n
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | z :: zs, hz, 0, _ => ⟨[], flat zs, by simp [flat], by simp, hz z (List.mem_cons_self ..)⟩
  | z :: zs, hz, q + 1, h => by
    obtain ⟨B, C, h1, h2, h3⟩ := flat_split n zs (fun z hz' => hz z (List.mem_cons_of_mem _ hz')) q (by simpa using h)
    refine ⟨z.1 ++ [z.2] ++ B, C, ?_, ?_, ?_⟩
    · rw [List.getD_cons_succ, List.append_assoc, h1]; simp [flat]
    · simp only [List.length_append, List.length_singleton, h2, hz z (List.mem_cons_self ..), Nat.succ_mul]; omega
    · rw [List.getD_cons_succ]; exact h3

omit [CommRing F] [DecidableEq F] in
theorem flat_length (n : Nat) : ∀ (priors : List (List F × F)), (∀ z ∈ priors, z.1.length = n) →
    (flat priors).length = priors.length * (n + 1)
  | [], _ => by simp [flat]
  | z :: zs, hz => by
    have := flat_length n zs fun z hz' => hz z (List.mem_cons_of_mem _ hz')
    simp only [flat, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at this ⊢
    rw [this, hz z (List.mem_cons_self ..), Nat.succ_mul]; omega

/-- Prior `q`'s point and value, read from a list that starts with the priors. -/
theorem flat_read (n : Nat) (priors : List (List F × F)) (hz : ∀ z ∈ priors, z.1.length = n) (S Y : List F)
    (hS : S = flat priors ++ Y) (q : Nat) (hq : q < priors.length) :
    q * (n + 1) + n ≤ S.length ∧ vec S (q * (n + 1)) n = (priors.getD q ([], 0)).1 ∧
      S.getD (q * (n + 1) + n) 0 = (priors.getD q ([], 0)).2 := by
  obtain ⟨B, C, h1, h2, h3⟩ := flat_split n priors hz q hq
  have e : S = B ++ ((priors.getD q ([], 0)).1 ++ ((priors.getD q ([], 0)).2 :: C ++ Y)) := by rw [hS, ← h1]; simp
  refine ⟨?_, seg_vec S B _ _ _ _ e.symm h2.symm h3.symm, ?_⟩
  · rw [e]; simp only [List.length_append]; omega
  · rw [seg_get S (B ++ (priors.getD q ([], 0)).1) ((priors.getD q ([], 0)).2 :: C ++ Y) [] _ 0 (by rw [e]; simp)
      (by rw [List.length_append]; omega) (by simp)]
    rfl

/-! ## The outer phase -/

/-- **The outer phase is `UnifiedDyn.outer`**, run or skipped: it leaves the finals received and the
    outer point last, and its verdict is `outer`'s on the proof the stream holds. -/
theorem outerPhase_eq (hw : wordsOkK (Model env) = true) (p : List F) (hp : p.length < 2 ^ 40) (k m : UInt64)
    (hk : k.toNat = wn env.w 0 + wn env.w 1) (hm : m.toNat = (decode env.w).maxOuter) :
    ∃ x tau alpha rO ok, (if k == 0 then (⟨p, 0, 0, true⟩ : Tok env) else
        outerK (H := Model env) (⟨p, 0, 0, true⟩ : Tok env) k m 17) =
        ⟨p ++ x ++ (List.range (3 * k.toNat)).map (fun j => env.rs (3 * m.toNat + j)) ++ rO,
          3 * m.toNat + 3 * k.toNat, (UnifiedDyn.schedule (decode env.w)).fft, ok⟩ ∧
      x.length ≤ 6 * m.toNat + 2 ∧ rO.length = m.toNat ∧ m.toNat < 65536 ∧
      UnifiedDyn.outer env.node env.inv (decode env.w) (pfOf env (decode env.w)) env.ch =
        if ok then some (tau, alpha, rO) else none := by
  obtain ⟨hw1, hw2, -, -, -⟩ := wordsOk_lt env hw
  have w0 := hw1 0 (by decide)
  have w1 := hw1 1 (by decide)
  have l0 : (decode env.w).words.length = wn env.w 0 := by simp [decode]
  have l1 : (decode env.w).exts.length = wn env.w 1 := by simp [decode]
  have lf0 : (pfOf env (decode env.w)).wordFinals.length = wn env.w 0 := by simp [pfOf, trips, l0]
  have lf1 : (pfOf env (decode env.w)).extFinals.length = wn env.w 1 := by simp [pfOf, trips, l1]
  have hreg : (decode env.w).regions = k.toNat := by rw [hk, UnifiedDyn.Shape.regions, l0, l1]
  have hmlt : m.toNat < 65536 := by
    rw [hm, UnifiedDyn.Shape.maxOuter, decode_vars]
    refine foldr_max_lt _ (by decide) _ fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact hw2 j (List.mem_range.1 hj)
  unfold UnifiedDyn.outer UnifiedDyn.schedule
  dsimp only
  simp only [lf0, lf1, l0, l1, hreg, ne_eq, not_true_eq_false, or_self, ite_false, ← hm]
  by_cases h : k = 0
  · subst h
    have hm0 : m.toNat = 0 := by
      have h0 : wn env.w 0 + wn env.w 1 = 0 := hk.symm
      rw [hm, UnifiedDyn.Shape.maxOuter, decode_vars, h0]; rfl
    refine ⟨[], [], 0, [], true, ?_, by simp, by simp [hm0], hmlt, ?_⟩
    · simp [hm0]
    · simp [pfOf, ← hm, hm0, cubicMsgs]
  · have hk0 : k.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.1 h')
    obtain ⟨x, f, h1, h2, h3⟩ := outerK_eq env p true k m 17 ((decode env.w).words ++ (decode env.w).exts)
      (by rw [List.length_append, l0, l1, hk])
      (fun j hj => by rw [decode_vars, getD_map_range _ _ (by omega), wn, UInt64.ofNat_add]; rfl)
      (by omega) (by omega) hp
    have hb : (k == 0) = false := by simp [h]
    obtain ⟨o, ho⟩ : ∃ o, (true && decide (UnifiedDyn.outerExpected ((decode env.w).words ++ (decode env.w).exts)
        (trips env (3 * m.toNat) k.toNat) ((List.range m.toNat).map env.ch)
        ((List.range m.toNat).map (fun j => env.ch (m.toNat + 1 + j))) (env.ch m.toNat) f = 0)) = o := ⟨_, rfl⟩
    rw [ho] at h1
    refine ⟨x, (List.range m.toNat).map env.ch, env.ch m.toNat, (List.range m.toNat).map (fun j => env.ch (m.toNat + 1 + j)),
      o, ?_, by omega, by simp, hmlt, ?_⟩
    · rw [hb]; simp only [Bool.false_eq_true, ite_false, hk0]; exact h1
    · simp only [hk0, ite_false]
      have hpo : (pfOf env (decode env.w)).outer = cubicMsgs env 0 m.toNat := by rw [hm]; rfl
      have hf : (pfOf env (decode env.w)).wordFinals ++ (pfOf env (decode env.w)).extFinals =
          trips env (3 * m.toNat) k.toNat := by
        rw [hk, trips_add, hm]; simp only [pfOf, l0, l1]
      rw [hpo, hf, h3, ← ho]
      simp only [Bool.true_and, decide_eq_true_eq]

/-! ## The FFT-GKR phase -/

/-- **The FFT-GKR phase is `UnifiedDyn.fftVerify`**, run or skipped. From any token it appends a list
    `W` in which the points of the obligation `ob` (none when the spec has no such part) and its two
    claims are where `dynK` reads them, reads and draws what the shape says, and its verdict is
    `fftVerify`'s on the proof the stream holds. -/
theorem fftPhase_eq (hw : wordsOkK (Model env) = true) (S : List F) (hS : S.length < 2 ^ 40) (i j : Nat) (ok : Bool)
    (d bb fv : UInt64) (hfv : fv = fftW (Model env) 9) (hbb : bb = fftW (Model env) 11)
    (hd : d = fv + fftW (Model env) 10) :
    ∃ W ob ok2, (if wd (Model env) 16 == 0 then (⟨S, i, j, ok⟩ : Tok env) else
        fftK (H := Model env) (⟨S, i, j, ok⟩ : Tok env) d bb (wd (Model env) 7) (wd (Model env) 8 + fv) (wd (Model env) 8)
          (fv / 2)) = ⟨S ++ W, i + fftSendsOf (decode env.w), j + (decode env.w).fftDraws, ok2⟩ ∧
      W.length < 2 ^ 40 ∧ d.toNat < 2 ^ 17 ∧ bb.toNat < 65536 ∧ fv.toNat < 65536 ∧
      d.toNat + bb.toNat + fv.toNat = (decode env.w).fftCoords ∧ d.toNat + bb.toNat ≤ W.length ∧
      (∀ k, k < fv.toNat → fv.toNat + 2 ≤ W.length) ∧
      UnifiedDyn.fftPoints ob = vec (S ++ W) S.length (d.toNat + bb.toNat) ++
        (List.range fv.toNat).map (fun k => (S ++ W).getD ((S ++ W).length - 2 - k) 0) ∧
      ((wd (Model env) 16 == 0) = true → ob = none) ∧
      ((wd (Model env) 16 == 0) = false → ∃ o, ob = some o ∧ d.toNat + bb.toNat + 1 ≤ W.length ∧
        (S ++ W).getD (S.length + d.toNat + bb.toNat) 0 = o.cwVal ∧ (S ++ W).getD ((S ++ W).length - 1) 0 = o.coeffsVal) ∧
      (if ok then UnifiedDyn.fftVerify env.emb (decode env.w).fft (fun k => env.ch (j + k))
          ((decode env.w).fft.map fun s => fftOf env s i) else none) = if ok2 then some ob else none := by
  obtain ⟨hw1, -, -, -, -⟩ := wordsOk_lt env hw
  have w8 := hw1 8 (by decide)
  have w9 := hw1 9 (by decide)
  have w10 := hw1 10 (by decide)
  have w11 := hw1 11 (by decide)
  clear hw1 hw
  by_cases h : wd (Model env) 16 = 0
  · have hb : (wd (Model env) 16 == 0) = true := by simp [h]
    have h0 : wn env.w 16 = 0 := congrArg UInt64.toNat h
    have hf : ∀ n, fftW (Model env) n = 0 := fun n => by rw [fftW, hb]; rfl
    rw [hf] at hfv hbb hd
    subst hfv hbb
    have hd0 : d.toNat = 0 := by rw [hd]; rfl
    have hsh : (decode env.w).fft = none := by simp [decode, h0]
    simp only [hb, hsh, fftSendsOf, UnifiedDyn.Shape.fftDraws, UnifiedDyn.Shape.fftCoords, ite_true]
    refine ⟨[], none, ok, by simp, by simp, by omega, by decide, by decide, by simp [hd0], by simp [hd0], by simp,
      by simp [hd0, vec, UnifiedDyn.fftPoints], fun _ => rfl, by simp, ?_⟩
    simp [UnifiedDyn.fftVerify]
  · have hb : (wd (Model env) 16 == 0) = false := by simp [h]
    have h0 : wn env.w 16 ≠ 0 := fun h' => h (UInt64.toNat_inj.1 h')
    have hf : ∀ n, fftW (Model env) n = wd (Model env) n := fun n => by rw [fftW, hb]; rfl
    rw [hf] at hfv hbb hd
    obtain ⟨s, hs⟩ : ∃ s : Radix4FftGkr.Spec,
      (⟨wn env.w 7, wn env.w 8, wn env.w 9, wn env.w 10, wn env.w 11⟩ : Radix4FftGkr.Spec) = s := ⟨_, rfl⟩
    have hsh : (decode env.w).fft = some s := by simp [decode, h0, hs]
    have s1 : s.finalVars = wn env.w 9 := by rw [← hs]
    have s2 : s.batchVars = wn env.w 11 := by rw [← hs]
    have s3 : s.totalFolds = wn env.w 8 := by rw [← hs]
    have s4 : s.d = wn env.w 9 + wn env.w 10 := by rw [← hs]; rfl
    have s5 : s.layers = wn env.w 9 / 2 := by rw [← hs]; rfl
    have s6 : s.d0 = wn env.w 7 := by rw [← hs]
    have ef : fv.toNat = wn env.w 9 := by rw [hfv]; rfl
    have eb : bb.toNat = wn env.w 11 := by rw [hbb]; rfl
    have e10 : (wd (Model env) 10).toNat = wn env.w 10 := rfl
    have e8 : (wd (Model env) 8).toNat = wn env.w 8 := rfl
    have ed : d.toNat = s.d := by rw [hd, u_add (by omega), ef, e10, s4]
    clear hs h h0 hf hfv hbb hd
    have hlb : (s.layers + 1) * (8 * s.d + 9) ≤ 65536 * 1048577 := Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨y, h2, hyl⟩ := fftK_eq env s d bb (wd (Model env) 7) (wd (Model env) 8 + fv) (wd (Model env) 8) (fv / 2) ed
      (by omega) (by rw [s6]; rfl) (by rw [u_add (by omega)]; omega) (by omega)
      (by rw [UInt64.toNat_div, ef, s5]; rfl) (by omega) S i j ok (by omega)
    have hver := fft_verify env s i j ok
    obtain ⟨hpi, hpj⟩ := fftSt_pos env s i j ok
    have hrl : (fftSt env s i j ok).r.length = s.d := lsteps_length env _ _ (by simp) _ (by omega)
    have hcv : (fftOb env s i j ok).coeffsVal = (fftSt env s i j ok).v := rfl
    have hcc : (fftOb env s i j ok).cwVal = env.rs i := rfl
    have hr0 : (fftOb env s i j ok).r0.length = s.d := by simp [fftOb]
    have hrB : (fftOb env s i j ok).rBatch.length = s.batchVars := by simp [fftOb]
    have hrC : (List.range s.finalVars).map (fun k => (fftSt env s i j ok).r.getD (s.d - 1 - k) 0) =
        (fftOb env s i j ok).rCoeffs := rfl
    rw [← hcv, ← hcc, hpi, hpj] at h2
    generalize fftOb env s i j ok = ob at h2 hver hcv hcc hr0 hrB hrC
    generalize (fftSt env s i j ok).r = r at h2 hrl hrC
    generalize (fftSt env s i j ok).ok = ok2 at h2 hver
    clear hcv hcc hpi hpj
    have hyl' : y.length ≤ 65536 * 1048577 := by rw [Nat.succ_mul] at hlb; omega
    clear hyl hlb
    obtain ⟨W, hW⟩ : ∃ W, ob.r0 ++ ob.rBatch ++ [ob.cwVal] ++ y ++ r ++ [ob.coeffsVal] = W := ⟨_, rfl⟩
    have hWl : W.length = s.d + s.batchVars + 1 + y.length + s.d + 1 := by
      rw [← hW]; simp only [List.length_append, List.length_singleton, hr0, hrB, hrl]
    have hSW : S ++ ob.r0 ++ ob.rBatch ++ [ob.cwVal] ++ y ++ r ++ [ob.coeffsVal] = S ++ W := by rw [← hW]; simp
    have hSWl : (S ++ W).length = S.length + W.length := List.length_append
    rw [hSW] at h2
    simp only [hb, hsh, fftSendsOf, UnifiedDyn.Shape.fftDraws, UnifiedDyn.Shape.fftCoords, Bool.false_eq_true, ite_false]
    refine ⟨W, some ob, ok2, h2, by omega, by omega, by omega, by omega, by omega, by omega, fun _ _ => by omega, ?_,
      by simp, fun _ => ⟨ob, rfl, by omega, ?_, ?_⟩, ?_⟩
    · have v1 : vec (S ++ W) S.length (d.toNat + bb.toNat) = ob.r0 ++ ob.rBatch :=
        seg_vec _ S (ob.r0 ++ ob.rBatch) ([ob.cwVal] ++ y ++ r ++ [ob.coeffsVal]) _ _ (by rw [← hW]; simp) rfl
          (by rw [List.length_append]; omega)
      rw [v1, UnifiedDyn.fftPoints, ← hrC, ef, ← s1]
      congr 1
      refine List.map_congr_left fun q hq => ?_
      have hq' := List.mem_range.1 hq
      rw [seg_get (S ++ W) (S ++ ob.r0 ++ ob.rBatch ++ [ob.cwVal] ++ y) r [ob.coeffsVal] _ (s.d - 1 - q)
        (by rw [← hW]; simp)
        (by rw [hSWl, hWl]; simp only [List.length_append, List.length_singleton, hr0, hrB]; omega) (by omega)]
    · rw [seg_get (S ++ W) (S ++ ob.r0 ++ ob.rBatch) [ob.cwVal] (y ++ r ++ [ob.coeffsVal]) _ 0
        (by rw [← hW]; simp) (by simp only [List.length_append]; omega) (by simp)]
      rfl
    · rw [seg_get (S ++ W) (S ++ ob.r0 ++ ob.rBatch ++ [ob.cwVal] ++ y ++ r) [ob.coeffsVal] [] _ 0
        (by rw [← hW]; simp)
        (by rw [hSWl, hWl]; simp only [List.length_append, List.length_singleton, hr0, hrB, hrl]; omega) (by simp)]
      rfl
    · simp only [UnifiedDyn.fftVerify, Option.map_some]
      cases ok
      · simp only [Bool.false_eq_true, ite_false] at hver ⊢
        cases ok2
        · rfl
        · simp at hver
      · simp only [ite_true] at hver ⊢
        rw [hver]
        cases ok2 <;> rfl

#assert_std_axioms seg_get seg_vec sumK_idx outerK_eq wordsOk_lt maxOuterK_eq toFields_pfOf flat_length flat_read
  outerPhase_eq fftPhase_eq

end Dsig.Verifier.UnifiedCDyn

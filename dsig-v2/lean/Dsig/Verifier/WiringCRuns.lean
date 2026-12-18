import Dsig.Verifier.WiringCWords

/-! # Runs of records in closed form

`WiringC.sumRuns` sums the word and subword copy lists (items 2 and 4) of a slab key's wiring at
a block's point without visiting each record's runs one by one: records come in *stretches*,
consecutive records inside one group of 64 indices whose positions step by one unit of 32 or 64
bits on each side with one run length, and a stretch's side is its run's bit weight (from the run
table) times a band of diagonal prefix sums (from `WiringC.diagTable`). This module proves, at the
model instance `WiringCSound.instModel`:

* `runTable_eq`, `diagTable_eq`: the tables `WiringC.evalAt` pushes;
* `runAt_eq`: one run from the run table;
* `band_eq`: `Σ_j eq(K, ok + j) · eq(X, x + j)` from a diagonal table, in characteristic two (the
  difference of two prefix sums is their sum);
* `sideAt_eq`: one side of a stretch is its records' runs (`runSum_unit64`, `runSum_unit32`);
* `stretchN_spec`, `stretch_facts`: what the code's stretch count guarantees of the records it
  covers, read from the words;
* `grp_eq`, `sumRuns_eq`: the whole list is `Σ_k eq(rk, k) · (run of side 0 + run of side 1)`.

Every theorem is about the definitions `dsig-slab` runs (`WiringC.grp`, `WiringC.sumRuns`, ...),
at the model instance for every zero test (`Env.isZ`). `WiringCEval.listAt_w23` and `listAt_w45`
turn `sumRuns_eq` into the decoded wiring's `contrib`. -/

namespace Dsig.Verifier.WiringCRuns

open Dsig.Verifier.WiringC Dsig.Verifier.WiringCSound Dsig.Verifier.WiringSpec
open Dsig.Verifier.WiringCWords
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Compiler.UniformRowBlockSound (eqVec eqVec_add_pow sumTo_mul_right_local)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {F : Type} [LawfulCommRing F]

section sumEq

variable {env : Env F}

/-- The fused sum `sumEq` is `Σ_k g k · eq(bV .. bV + kV, k)`. -/
theorem sumEq_eq (n bV kV : UInt64) (g : UInt64 → Model env) :
    (sumEq n bV kV g : Model env) =
      sumTo (fun k => mul (g (UInt64.ofNat k) : F) (eqVec (vec env.x bV kV) (UInt64.ofNat k).toNat)) n.toNat := by
  unfold sumEq
  rw [loop_eq]
  suffices h : ∀ m, (List.range m).foldl (fun a k => (Ops.addEqMul a (g (UInt64.ofNat k)) bV kV (UInt64.ofNat k) :
      Model env)) (WiringC.zero : Model env) =
      sumTo (fun k => mul (g (UInt64.ofNat k) : F) (eqVec (vec env.x bV kV) (UInt64.ofNat k).toNat)) m from h _
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih]
    rfl


end sumEq

/-! ## The run table -/

/-- Entry `A` of the run table at offset `off` and bit `b`: the part of the run `0 .. b` from
`off` inside its word. -/
def tabA (r6 p6 : List F) (off b : Nat) : F :=
  sumTo (fun b' => if off + b' < 64 then mul (eqVec r6 b') (eqVec p6 (off + b')) else zero) (b + 1)

/-- Entry `C`: the part of the run past its word. -/
def tabC (r6 p6 : List F) (off b : Nat) : F :=
  sumTo (fun b' => if off + b' < 64 then zero else mul (eqVec r6 b') (eqVec p6 (off + b'))) (b + 1)

def tableList (r6 p6 : List F) (k : Nat) : List F :=
  (List.range k).flatMap fun i => [tabA r6 p6 (i / 64) (i % 64), tabC r6 p6 (i / 64) (i % 64)]

theorem tableList_succ (r6 p6 : List F) (k : Nat) :
    tableList r6 p6 (k + 1) = tableList r6 p6 k ++ [tabA r6 p6 (k / 64) (k % 64), tabC r6 p6 (k / 64) (k % 64)] := by
  simp [tableList, List.range_succ]

theorem tableList_length (r6 p6 : List F) (k : Nat) : (tableList r6 p6 k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tableList_succ, List.length_append, ih]; simp; omega

theorem tableList_get (r6 p6 : List F) (k m : Nat) (hm : m < k) :
    (tableList r6 p6 k).getD (2 * m) zero = tabA r6 p6 (m / 64) (m % 64) ∧
      (tableList r6 p6 k).getD (2 * m + 1) zero = tabC r6 p6 (m / 64) (m % 64) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [tableList_succ]
    by_cases h : m < k
    · rw [getD_append_left _ _ _ (by rw [tableList_length]; omega),
        getD_append_left _ _ _ (by rw [tableList_length]; omega)]
      exact ih h
    · have : m = k := by omega
      subst this
      have e1 := getD_append_right (tableList r6 p6 m) [tabA r6 p6 (m / 64) (m % 64), tabC r6 p6 (m / 64) (m % 64)] 0
      have e2 := getD_append_right (tableList r6 p6 m) [tabA r6 p6 (m / 64) (m % 64), tabC r6 p6 (m / 64) (m % 64)] 1
      rw [tableList_length] at e1 e2
      rw [show 2 * m = 2 * m + 0 from rfl, e1, e2]
      exact ⟨rfl, rfl⟩

/-- A run of `len` bits from `p`, split at its word: the table's `A` and `C` at `len - 1` times
`eq(ρ_≥6, ·)` of the word and the next. -/
theorem runSum_split (rb ρ : List F) (p len : Nat) (h6 : 6 ≤ ρ.length) (hl1 : 1 ≤ len) (hl : len ≤ 64) :
    runSum rb ρ p len = add (mul (tabA rb (ρ.take 6) (p % 64) (len - 1)) (eqVec (ρ.drop 6) (p / 64)))
      (mul (tabC rb (ρ.take 6) (p % 64) (len - 1)) (eqVec (ρ.drop 6) (p / 64 + 1))) := by
  unfold runSum tabA tabC
  rw [Nat.sub_add_cancel hl1, ← sumTo_mul_right_local, ← sumTo_mul_right_local, ← sumTo_add]
  apply sumTo_congr
  intro b hb
  have hl6 : (ρ.take 6).length = 6 := by simp only [List.length_take]; omega
  have hsplit := WiringSumsSplit.eqVec_split ρ 6 (p + b) h6
  have hlow : eqVec (ρ.take 6) (p + b) = eqVec (ρ.take 6) (p % 64 + b) := by
    have := eqVec_add_pow (ρ.take 6) (p % 64 + b) (p / 64)
    rw [hl6] at this
    rw [← this]; congr 1; rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega
  rw [hsplit, hlow, show (2 : Nat) ^ 6 = 64 from rfl]
  by_cases hc : p % 64 + b < 64
  · rw [ite_eq_left_of hc, ite_eq_left_of hc, zero_mul, add_zero, show (p + b) / 64 = p / 64 by omega,
      mul_assoc]
  · rw [ite_eq_right_of_not hc, ite_eq_right_of_not hc, zero_mul, zero_add,
      show (p + b) / 64 = p / 64 + 1 by omega, mul_assoc]

theorem tabC_zero (r6 p6 : List F) (off b : Nat) (h : off + b < 64) : tabC r6 p6 off b = (zero : F) := by
  unfold tabC
  exact sumTo_eq_zero _ (fun b' hb' => ite_eq_left_of (by omega))

theorem tab_step (r6 p6 : List F) (off b : Nat) (term : F)
    (hterm : term = mul (eqVec r6 b) (eqVec p6 (off + b))) :
    tabA r6 p6 off b = add (if b = 0 then (zero : F) else tabA r6 p6 off (b - 1))
        (if off + b < 64 then term else (zero : F)) ∧
      tabC r6 p6 off b = add (if b = 0 then (zero : F) else tabC r6 p6 off (b - 1))
        (if off + b < 64 then (zero : F) else term) := by
  subst hterm
  unfold tabA tabC
  constructor
  · show add (sumTo _ b) _ = _
    by_cases h : b = 0
    · subst h; rfl
    · rw [ite_eq_right_of_not h, Nat.sub_add_cancel (by omega)]
  · show add (sumTo _ b) _ = _
    by_cases h : b = 0
    · subst h; rfl
    · rw [ite_eq_right_of_not h, Nat.sub_add_cancel (by omega)]

section table

variable {env : Env F}

theorem and63 (x : UInt64) : (x &&& 63).toNat = x.toNat % 64 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6

theorem eqVec6 (p6 : List F) (h : p6.length = 6) (x : Nat) : eqVec p6 (x % 64) = eqVec p6 x := by
  have := eqVec_add_pow p6 (x % 64) (x / 64)
  rw [h, show (2 : Nat) ^ 6 = 64 from rfl, Nat.mod_add_div] at this
  exact this.symm

/-- **The run table.** `runTable` appends the `A` and `C` entries of every offset and bit. -/
theorem runTable_eq (t : List F) (wb : UInt64) (ht : t.length + 8192 < 2 ^ 64) :
    runTable (H := Model env) t wb = t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 := by
  unfold runTable
  dsimp only
  refine loop_inv (4096 : UInt64) _ t (fun k a => k ≤ 4096 → a = t ++ tableList (vec env.x 0 6) (vec env.x wb 6) k)
    (fun _ => by simp [tableList]) (fun k a hk ih => fun _ => by
      have hk' : k < 4096 := by simpa using hk
      rw [ih (by omega)]
      have hi : (UInt64.ofNat k).toNat = k := u_ofNat (by omega)
      have hoff : (UInt64.ofNat k >>> 6).toNat = k / 64 := by
        rw [u_shr _ _ (by decide), hi]; rfl
      have hb : (UInt64.ofNat k &&& 63).toNat = k % 64 := by rw [and63, hi]
      have hob : (UInt64.ofNat k >>> 6 + (UInt64.ofNat k &&& 63)).toNat = k / 64 + k % 64 := by
        rw [u_add (by rw [hoff, hb]; omega), hoff, hb]
      have hlt : (UInt64.ofNat k >>> 6 + (UInt64.ofNat k &&& 63) < 64) ↔ k / 64 + k % 64 < 64 := by
        rw [UInt64.lt_iff_toNat_lt, hob]; rfl
      have hb0 : (UInt64.ofNat k &&& 63 == 0) = decide (k % 64 = 0) := by
        rw [beq_zero_toNat, hb]; cases h : decide (k % 64 = 0) <;> simp_all
      have hterm : (Ops.mul (Ops.eq 0 6 (UInt64.ofNat k &&& 63))
          (Ops.eq wb 6 ((UInt64.ofNat k >>> 6 + (UInt64.ofNat k &&& 63)) &&& 63)) : Model env) =
          mul (eqVec (vec env.x 0 6) (k % 64)) (eqVec (vec env.x wb 6) (k / 64 + k % 64)) := by
        rw [mul_def, eq_def, eq_def, hb, and63, hob, eqVec6 (vec env.x wb 6) (by rw [vec_length]; rfl)]
      obtain ⟨tA, tC⟩ := tab_step (vec env.x 0 6) (vec env.x wb 6) (k / 64) (k % 64) _ rfl
      have hlen := tableList_length (vec env.x 0 6) (vec env.x wb 6) k
      -- the previous entries
      have hprev : k % 64 ≠ 0 →
          (Ops.get (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) k)
            (Ops.len (H := Model env) t + 2 * (UInt64.ofNat k - 1)) : Model env) =
            tabA (vec env.x 0 6) (vec env.x wb 6) (k / 64) (k % 64 - 1) ∧
          (Ops.get (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) k)
            (Ops.len (H := Model env) t + 2 * (UInt64.ofNat k - 1) + 1) : Model env) =
            tabC (vec env.x 0 6) (vec env.x wb 6) (k / 64) (k % 64 - 1) := by
        intro h0
        have hk1 : (UInt64.ofNat k - 1).toNat = k - 1 := by rw [u_sub (by rw [hi]; simp only [UInt64.reduceToNat]; omega), hi]; rfl
        have hidx : (Ops.len (H := Model env) t + 2 * (UInt64.ofNat k - 1)).toNat = t.length + 2 * (k - 1) := by
          rw [len_def, u_add (by rw [u_mul (by rw [hk1]; simp only [UInt64.reduceToNat]; omega), hk1,
            u_ofNat (by omega)]; simp only [UInt64.reduceToNat]; omega), u_mul (by rw [hk1]; simp only [UInt64.reduceToNat]; omega),
            hk1, u_ofNat (by omega)]; rfl
        have hidx1 : (Ops.len (H := Model env) t + 2 * (UInt64.ofNat k - 1) + 1).toNat = t.length + (2 * (k - 1) + 1) := by
          rw [u_add (by rw [hidx]; simp only [UInt64.reduceToNat]; omega), hidx]; simp only [UInt64.reduceToNat]; omega
        obtain ⟨g1, g2⟩ := tableList_get (vec env.x 0 6) (vec env.x wb 6) k (k - 1) (by omega)
        rw [show (k - 1) / 64 = k / 64 by omega, show (k - 1) % 64 = k % 64 - 1 by omega] at g1 g2
        rw [get_def, get_def, hidx, hidx1, getD_append_right, getD_append_right]
        exact ⟨g1, g2⟩
      rw [tableList_succ]
      simp only [push_def, List.append_assoc, List.cons_append, List.nil_append]
      congr 3
      · rw [tA, hb0]
        by_cases h0 : k % 64 = 0
        · rw [ite_eq_left_of (decide_eq_true h0), ite_eq_left_of h0]
          by_cases hc : k / 64 + k % 64 < 64
          · rw [ite_eq_left_of (hlt.2 hc), ite_eq_left_of hc, hterm, add_def, zero_def]
          · rw [ite_eq_right_of_not (fun h => hc (hlt.1 h)), ite_eq_right_of_not hc, zero_def, add_zero]
        · rw [ite_eq_right_of_not (show ¬ (decide (k % 64 = 0) = true) by simpa using h0), ite_eq_right_of_not h0, (hprev h0).1]
          by_cases hc : k / 64 + k % 64 < 64
          · rw [ite_eq_left_of (hlt.2 hc), ite_eq_left_of hc, hterm, add_def]
          · rw [ite_eq_right_of_not (fun h => hc (hlt.1 h)), ite_eq_right_of_not hc, add_zero]
      · rw [tC, hb0]
        by_cases h0 : k % 64 = 0
        · rw [ite_eq_left_of (decide_eq_true h0), ite_eq_left_of h0]
          by_cases hc : k / 64 + k % 64 < 64
          · rw [ite_eq_left_of (hlt.2 hc), ite_eq_left_of hc, zero_def, add_zero]
          · rw [ite_eq_right_of_not (fun h => hc (hlt.1 h)), ite_eq_right_of_not hc, hterm, add_def, zero_def]
        · rw [ite_eq_right_of_not (show ¬ (decide (k % 64 = 0) = true) by simpa using h0), ite_eq_right_of_not h0, (hprev h0).2]
          by_cases hc : k / 64 + k % 64 < 64
          · rw [ite_eq_left_of (hlt.2 hc), ite_eq_left_of hc, add_zero]
          · rw [ite_eq_right_of_not (fun h => hc (hlt.1 h)), ite_eq_right_of_not hc, hterm, add_def]) (by decide)

end table

section runs

variable {env : Env F}

theorem rho_take (wb n : UInt64) (hn : 6 ≤ n.toNat) : (vec env.x wb n).take 6 = vec env.x wb 6 :=
  vec_take env.x wb n 6 hn

theorem rho_drop (wb n : UInt64) (hn : 6 ≤ n.toNat) : (vec env.x wb n).drop 6 = vec env.x (wb + 6) (n - 6) :=
  vec_drop env.x wb n 6 hn

/-- **A run from the table.** With the run table at `tb`, `runAt acc` is `acc` plus the run's sum. -/
theorem runAt_eq (acc : Model env) (t pre : List F) (tb wb n p len : UInt64) (htb : tb.toNat = t.length)
    (hlen : t.length + 8192 + pre.length < 2 ^ 64) (hn : 6 ≤ n.toNat) (hl1 : 1 ≤ len.toNat)
    (hl : len.toNat ≤ 64) :
    (runAt (H := Model env) acc (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre) tb wb n p len : F) =
      add (acc : F) (runSum (vec env.x 0 6) (vec env.x wb n) p.toNat len.toNat) := by
  have hρ : 6 ≤ (vec env.x wb n).length := by rw [vec_length]; exact hn
  rw [runSum_split _ _ _ _ hρ hl1 hl, rho_take wb n hn, rho_drop wb n hn]
  unfold runAt
  dsimp only
  have hoff := and63 p
  have hm : (64 * (p &&& 63) + (len - 1)).toNat = 64 * (p.toNat % 64) + (len.toNat - 1) := by
    have h1 : (len - 1).toNat = len.toNat - 1 := u_sub (by simp only [UInt64.reduceToNat]; omega)
    have h2 : (64 * (p &&& 63)).toNat = 64 * (p.toNat % 64) := by
      rw [u_mul (by rw [hoff]; simp only [UInt64.reduceToNat]; omega), hoff]; rfl
    rw [u_add (by rw [h1, h2]; omega), h1, h2]
  have hmlt : 64 * (p.toNat % 64) + (len.toNat - 1) < 4096 := by omega
  have h2m : (2 * (64 * (p &&& 63) + (len - 1))).toNat = 2 * (64 * (p.toNat % 64) + (len.toNat - 1)) := by
    rw [u_mul (by rw [hm]; simp only [UInt64.reduceToNat]; omega), hm]; rfl
  have hi : (tb + 2 * (64 * (p &&& 63) + (len - 1))).toNat = t.length + 2 * (64 * (p.toNat % 64) + (len.toNat - 1)) := by
    rw [u_add (by rw [h2m, htb]; omega), h2m, htb]
  have hi1 : (tb + 2 * (64 * (p &&& 63) + (len - 1)) + 1).toNat =
      t.length + (2 * (64 * (p.toNat % 64) + (len.toNat - 1)) + 1) := by
    rw [u_add (by rw [hi]; simp only [UInt64.reduceToNat]; omega), hi]; rfl
  obtain ⟨g1, g2⟩ := tableList_get (vec env.x 0 6) (vec env.x wb 6) 4096 _ hmlt
  rw [show (64 * (p.toNat % 64) + (len.toNat - 1)) / 64 = p.toNat % 64 by omega,
    show (64 * (p.toNat % 64) + (len.toNat - 1)) % 64 = len.toNat - 1 by omega] at g1 g2
  have hA : (Ops.get (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre)
      (tb + 2 * (64 * (p &&& 63) + (len - 1))) : Model env) =
      tabA (vec env.x 0 6) (vec env.x wb 6) (p.toNat % 64) (len.toNat - 1) := by
    rw [get_def, hi, List.append_assoc, getD_append_right,
      getD_append_left _ _ _ (by rw [tableList_length]; omega), g1]
  have hC : (Ops.get (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ pre)
      (tb + 2 * (64 * (p &&& 63) + (len - 1)) + 1) : Model env) =
      tabC (vec env.x 0 6) (vec env.x wb 6) (p.toNat % 64) (len.toNat - 1) := by
    rw [get_def, hi1, List.append_assoc, getD_append_right,
      getD_append_left _ _ _ (by rw [tableList_length]; omega), g2]
  have hw0 : eqVec (vec env.x (wb + 6) (n - 6)) (p >>> 6).toNat = eqVec (vec env.x (wb + 6) (n - 6)) (p.toNat / 64) := by
    rw [u_shr _ _ (by decide)]; rfl
  have hw1 : eqVec (vec env.x (wb + 6) (n - 6)) (p >>> 6 + 1).toNat =
      eqVec (vec env.x (wb + 6) (n - 6)) (p.toNat / 64 + 1) := by
    rw [u_add (by rw [u_shr _ _ (by decide)]; have := p.toNat_lt; simp only [UInt64.reduceToNat]; omega),
      u_shr _ _ (by decide)]; rfl
  by_cases hc : (p &&& 63) + len ≤ 64
  · have hc' : p.toNat % 64 + len.toNat ≤ 64 := by
      have := UInt64.le_iff_toNat_le.1 hc; rw [u_add (by rw [hoff]; omega), hoff] at this; exact this
    rw [ite_eq_left_of hc, addEqMul_def, hA, hw0, tabC_zero _ _ _ _ (by omega), zero_mul, add_zero]
  · have hc' : ¬ p.toNat % 64 + len.toNat ≤ 64 := fun h => hc (UInt64.le_iff_toNat_le.2 (by
      rw [u_add (by rw [hoff]; omega), hoff]; exact h))
    rw [ite_eq_right_of_not hc, addEqMul_def, addEqMul_def, hA, hC, hw0, hw1, add_assoc]

end runs

/-! ## The diagonal tables -/

/-- Entry `65 d + m` of a diagonal table: `Σ_{y < m} eq(r6, y) · eq(x6, (y + d) mod 64)`. -/
def diag (r6 x6 : List F) (d m : Nat) : F :=
  sumTo (fun y => mul (eqVec r6 y) (eqVec x6 ((y + d) % 64))) m

/-- The first `k` entries of a diagonal table. -/
def diagList (r6 x6 : List F) (k : Nat) : List F :=
  (List.range k).map fun i => diag r6 x6 (i / 65) (i % 65)

theorem diagList_succ (r6 x6 : List F) (k : Nat) :
    diagList r6 x6 (k + 1) = diagList r6 x6 k ++ [diag r6 x6 (k / 65) (k % 65)] := by
  simp [diagList, List.range_succ]

theorem diagList_length (r6 x6 : List F) (k : Nat) : (diagList r6 x6 k).length = k := by
  simp [diagList]

theorem diagList_get (r6 x6 : List F) (k i : Nat) (hi : i < k) :
    (diagList r6 x6 k).getD i zero = diag r6 x6 (i / 65) (i % 65) := by
  unfold diagList; exact getD_range_map _ _ _ hi

section diagTable

variable {env : Env F}

/-- **The diagonal table.** `diagTable` appends the 4,160 entries of the table of the six
coordinates from `rb` against the six from `xb`. -/
theorem diagTable_eq (t : List F) (rb xb : UInt64) (ht : t.length + 4160 < 2 ^ 64) :
    diagTable (H := Model env) t rb xb = t ++ diagList (vec env.x rb 6) (vec env.x xb 6) 4160 := by
  unfold diagTable
  refine loop_inv (4160 : UInt64) _ t
    (fun k a => k ≤ 4160 → a = t ++ diagList (vec env.x rb 6) (vec env.x xb 6) k)
    (fun _ => by simp [diagList]) (fun k a hk ih => fun _ => ?_) (by decide)
  have hk' : k < 4160 := by simpa using hk
  rw [ih (by omega), diagList_succ]
  have hi : (UInt64.ofNat k).toNat = k := u_ofNat (by omega)
  have hm : (UInt64.ofNat k % 65).toNat = k % 65 := by rw [UInt64.toNat_mod, hi]; rfl
  have hd : (UInt64.ofNat k / 65).toNat = k / 65 := by rw [UInt64.toNat_div, hi]; rfl
  simp only [push_def, List.append_assoc, List.cons_append, List.nil_append]
  congr 3
  by_cases h0 : k % 65 = 0
  · have hb : (UInt64.ofNat k % 65 == 0) = true := by rw [beq_zero_toNat, hm, h0]; rfl
    simp only [hb, ite_true, zero_def]
    rw [h0]; rfl
  · have hb : (UInt64.ofNat k % 65 == 0) = false := by
      rw [beq_zero_toNat, hm]; simpa using h0
    simp only [hb, Bool.false_eq_true, ite_false, add_def, mul_def, eq_def]
    have hm1 : (UInt64.ofNat k % 65 - 1).toNat = k % 65 - 1 := by
      rw [u_sub (by rw [hm]; simp only [UInt64.reduceToNat]; omega), hm]; rfl
    have hx : ((UInt64.ofNat k % 65 - 1 + UInt64.ofNat k / 65) &&& 63).toNat = (k % 65 - 1 + k / 65) % 64 := by
      rw [and63, u_add (by rw [hm1, hd]; omega), hm1, hd]
    have hlen := diagList_length (vec env.x rb 6) (vec env.x xb 6) k
    have htop : (top (H := Model env) (t ++ diagList (vec env.x rb 6) (vec env.x xb 6) k) : F) =
        diag (vec env.x rb 6) (vec env.x xb 6) (k / 65) (k % 65 - 1) := by
      simp only [top, get_def, len_def, List.length_append, hlen]
      have h1 : (UInt64.ofNat (t.length + k) - 1).toNat = t.length + (k - 1) := by
        rw [u_sub (by rw [u_ofNat (by omega)]; simp only [UInt64.reduceToNat]; omega), u_ofNat (by omega)]
        simp only [UInt64.reduceToNat]; omega
      rw [h1, getD_append_right, diagList_get _ _ _ _ (by omega),
        show (k - 1) / 65 = k / 65 by omega, show (k - 1) % 65 = k % 65 - 1 by omega]
    rw [htop, hm1, hx]
    unfold diag
    rw [show k % 65 = (k % 65 - 1) + 1 by omega]
    simp only [Nat.add_sub_cancel]
    rfl

end diagTable

/-! ## A band of diagonal sums -/

/-- In characteristic two the sum of the prefix sums to `a + s` and to `a` is the sum over
`a .. a + s`. -/
theorem prefix_add_prefix (h2 : Char2 F) (f : Nat → F) (a s : Nat) :
    add (sumTo f (a + s)) (sumTo f a) = sumTo (fun l => f (a + l)) s := by
  rw [sumTo_add_len, add_comm (sumTo f a), add_assoc, add_self_char2 h2, add_zero]

/-- **One segment of a band.** For a run of `s` units from `x` inside one group of 64 units, and
`d` with `ok + d ≡ x` modulo 64, the two diagonal entries at `ok + s` and `ok` times the `eq` of
the group's high coordinates are `Σ_{l < s} eq(r6, ok + l) · eq(X, x + l)`. -/
theorem band_seg (h2 : Char2 F) (r6 X : List F) (hX : 6 ≤ X.length) (ok x s d : Nat)
    (hs : x % 64 + s ≤ 64) (hd : (ok + d) % 64 = x % 64) :
    mul (add (diag r6 (X.take 6) d (ok + s)) (diag r6 (X.take 6) d ok)) (eqVec (X.drop 6) (x / 64)) =
      sumTo (fun l => mul (eqVec r6 (ok + l)) (eqVec X (x + l))) s := by
  unfold diag
  rw [prefix_add_prefix h2, ← sumTo_mul_right_local]
  apply sumTo_congr
  intro l hl
  have h6 : (X.take 6).length = 6 := by simp only [List.length_take]; omega
  rw [WiringSumsSplit.eqVec_split X 6 (x + l) hX, ← eqVec6 (X.take 6) h6 (x + l),
    show (ok + l + d) % 64 = (x + l) % 64 by omega, show (x + l) / 2 ^ 6 = x / 64 by
      rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega]
  field_alg

section band

variable {env : Env F}

/-- **A band from a diagonal table.** With the diagonal table of `rb .. rb + 6` against
`xb .. xb + 6` at `td` (`hT`, which `diagTable_eq` gives), `band` adds
`Σ_{j < m} eq(rb .. rb + 6, ok + j) · eq(xb .. xb + nx, x + j)` to `acc`, for `ok + m ≤ 64` and
`6 ≤ nx`. In characteristic two (`h2`; the field is `GF(2^320)`). -/
theorem band_eq (h2 : Char2 F) (L : List F) (td xb nx rb : UInt64)
    (hT : ∀ i, i < 4160 → L.getD (td.toNat + i) zero = diag (vec env.x rb 6) (vec env.x xb 6) (i / 65) (i % 65))
    (htd : td.toNat + 4160 < 2 ^ 64) (hnx : 6 ≤ nx.toNat) :
    ∀ (m ok x : UInt64) (acc : Model env), ok.toNat + m.toNat ≤ 64 → x.toNat + m.toNat < 2 ^ 63 →
      (band (H := Model env) L td xb nx ok x m acc : F) =
        add (acc : F) (sumTo (fun j => mul (eqVec (vec env.x rb 6) (ok.toNat + j))
          (eqVec (vec env.x xb nx) (x.toNat + j))) m.toNat) := by
  suffices H : ∀ M (m ok x : UInt64) (acc : Model env), m.toNat = M → ok.toNat + m.toNat ≤ 64 →
      x.toNat + m.toNat < 2 ^ 63 →
      (band (H := Model env) L td xb nx ok x m acc : F) =
        add (acc : F) (sumTo (fun j => mul (eqVec (vec env.x rb 6) (ok.toNat + j))
          (eqVec (vec env.x xb nx) (x.toNat + j))) m.toNat) from
    fun m ok x acc => H _ m ok x acc rfl
  intro M
  induction M using Nat.strongRecOn with
  | _ M ih =>
  intro m ok x acc hM hok hx
  rw [band]
  by_cases h0 : 0 < m
  · rw [dite_eq_left h0]
    dsimp only
    have hm0 : 0 < m.toNat := UInt64.lt_iff_toNat_lt.1 h0
    have hox : (x &&& 63).toNat = x.toNat % 64 := and63 x
    have h64 : ((64 : UInt64) - (x &&& 63)).toNat = 64 - x.toNat % 64 := by
      rw [u_sub (by rw [hox]; simp only [UInt64.reduceToNat]; omega), hox]; rfl
    generalize hs : (if m ≤ 64 - (x &&& 63) then m else 64 - (x &&& 63)) = s
    have hsN : s.toNat = min m.toNat (64 - x.toNat % 64) := by
      rw [← hs]
      by_cases hc : m ≤ 64 - (x &&& 63)
      · rw [ite_eq_left hc]; have := UInt64.le_iff_toNat_le.1 hc; rw [h64] at this; omega
      · rw [ite_eq_right hc]; have := mt UInt64.le_iff_toNat_le.2 hc; rw [h64] at this ⊢; omega
    have hs1 : 1 ≤ s ∧ s ≤ m := ⟨UInt64.le_iff_toNat_le.2 (by simp only [UInt64.reduceToNat]; omega),
      UInt64.le_iff_toNat_le.2 (by omega)⟩
    rw [dite_eq_left hs1]
    have hms : (m - s).toNat = m.toNat - s.toNat := u_sub (by omega)
    have hoks : (ok + s).toNat = ok.toNat + s.toNat := u_add (by omega)
    have hxs : (x + s).toNat = x.toNat + s.toNat := u_add (by omega)
    rw [ih (m - s).toNat (by omega) (m - s) (ok + s) (x + s) _ rfl (by omega) (by omega)]
    -- the segment's value
    have hX : 6 ≤ (vec env.x xb nx).length := by rw [vec_length]; exact hnx
    have hd : ((x &&& 63) - ok &&& 63).toNat = (2 ^ 64 - ok.toNat + x.toNat % 64) % 2 ^ 64 % 64 := by
      rw [and63, UInt64.toNat_sub, hox]
    generalize hdN : (2 ^ 64 - ok.toNat + x.toNat % 64) % 2 ^ 64 % 64 = dN at hd
    have hdN' : (ok.toNat + dN) % 64 = x.toNat % 64 := by omega
    have hdl : dN < 64 := by omega
    have hidx : ∀ e : Nat, ok.toNat + e ≤ 64 → ∀ ue : UInt64, ue.toNat = e →
        (Ops.get L (td + 65 * ((x &&& 63) - ok &&& 63) + ok + ue) : Model env) =
          diag (vec env.x rb 6) (vec env.x xb 6) dN (ok.toNat + e) := by
      intro e he ue hue
      have h65 : (65 * ((x &&& 63) - ok &&& 63)).toNat = 65 * dN := by
        rw [u_mul (by rw [hd]; simp only [UInt64.reduceToNat]; omega), hd]; rfl
      have hi1 : (td + 65 * ((x &&& 63) - ok &&& 63)).toNat = td.toNat + 65 * dN := by
        rw [u_add (by rw [h65]; omega), h65]
      have hi2 : (td + 65 * ((x &&& 63) - ok &&& 63) + ok).toNat = td.toNat + 65 * dN + ok.toNat := by
        rw [u_add (by rw [hi1]; omega), hi1]
      have hi : (td + 65 * ((x &&& 63) - ok &&& 63) + ok + ue).toNat = td.toNat + (65 * dN + (ok.toNat + e)) := by
        rw [u_add (by rw [hi2, hue]; omega), hi2, hue]; omega
      rw [get_def, hi, hT _ (by omega)]
      congr 1 <;> omega
    have hseg := band_seg h2 (vec env.x rb 6) (vec env.x xb nx) hX ok.toNat x.toNat s.toNat dN
      (by omega) hdN'
    rw [rho_take (env := env) xb nx hnx, rho_drop (env := env) xb nx hnx] at hseg
    have hacc : ((if Ops.isZero (Ops.eq (xb + 6) (nx - 6) (x >>> 6) : Model env) then acc
        else Ops.add acc (Ops.mul (Ops.add (Ops.get L (td + 65 * ((x &&& 63) - ok &&& 63) + ok + s))
          (Ops.get L (td + 65 * ((x &&& 63) - ok &&& 63) + ok))) (Ops.eq (xb + 6) (nx - 6) (x >>> 6))) : Model env) : F) =
        add (acc : F) (sumTo (fun l => mul (eqVec (vec env.x rb 6) (ok.toNat + l))
          (eqVec (vec env.x xb nx) (x.toNat + l))) s.toNat) := by
      have hget0 : (Ops.get L (td + 65 * ((x &&& 63) - ok &&& 63) + ok) : Model env) =
          diag (vec env.x rb 6) (vec env.x xb 6) dN ok.toNat := by
        have := hidx 0 (by omega) 0 rfl
        rw [show td + 65 * ((x &&& 63) - ok &&& 63) + ok + 0 = td + 65 * ((x &&& 63) - ok &&& 63) + ok from
          UInt64.add_zero _] at this
        exact this
      have hval : (Ops.add acc (Ops.mul (Ops.add (Ops.get L (td + 65 * ((x &&& 63) - ok &&& 63) + ok + s))
          (Ops.get L (td + 65 * ((x &&& 63) - ok &&& 63) + ok))) (Ops.eq (xb + 6) (nx - 6) (x >>> 6))) : Model env) =
          add (acc : F) (sumTo (fun l => mul (eqVec (vec env.x rb 6) (ok.toNat + l))
            (eqVec (vec env.x xb nx) (x.toNat + l))) s.toNat) := by
        rw [add_def, mul_def, add_def, hidx s.toNat (by omega) s rfl, hget0, eq_def,
          u_shr _ _ (by decide), ← hseg]
        rfl
      split
      · next hz =>
        have e0 := env.isZ_ok _ (by rwa [isZero_def] at hz)
        rw [← hval, add_def, mul_def, e0, mul_zero, add_zero]
      · exact hval
    rw [hacc, add_assoc]
    congr 1
    have hsplit := sumTo_add_len (fun j => mul (eqVec (vec env.x rb 6) (ok.toNat + j))
      (eqVec (vec env.x xb nx) (x.toNat + j))) s.toNat (m.toNat - s.toNat)
    rw [show s.toNat + (m.toNat - s.toNat) = m.toNat by omega] at hsplit
    rw [hsplit, hms, hoks, hxs]
    congr 1
    apply sumTo_congr
    intro l _
    rw [Nat.add_assoc, Nat.add_assoc]
  · rw [dite_eq_right h0]
    have : m.toNat = 0 := by
      have := mt UInt64.lt_iff_toNat_lt.2 h0; simp only [UInt64.reduceToNat] at this; omega
    rw [this]
    exact (add_zero _).symm

end band

/-! ## A run inside its unit -/

/-- A run of `len` bits inside its 64-bit word: the run table's `A` entry times the word's `eq`. -/
theorem runSum_unit64 (rb ρ : List F) (p len : Nat) (h6 : 6 ≤ ρ.length) (hl1 : 1 ≤ len)
    (hu : p % 64 + len ≤ 64) :
    runSum rb ρ p len = mul (tabA rb (ρ.take 6) (p % 64) (len - 1)) (eqVec (ρ.drop 6) (p / 64)) := by
  rw [runSum_split rb ρ p len h6 hl1 (by omega), tabC_zero _ _ _ _ (by omega), zero_mul, add_zero]

/-- `A (1 + z) + A z = A` in characteristic two. -/
theorem char2_split (h2 : Char2 F) (A z : F) : add (mul A (add one z)) (mul A z) = A := by
  rw [← left_distrib, add_assoc, add_self_char2 h2, add_zero, mul_one]

/-- A run of `len` bits inside its 32-bit unit: the run table's `A` entries at the run's offset in
its word's two halves, summed (the sixth bit's two weights add to one in characteristic two),
times the unit's `eq`. -/
theorem runSum_unit32 (h2 : Char2 F) (rb ρ : List F) (p len : Nat) (h6 : 6 ≤ ρ.length)
    (hl1 : 1 ≤ len) (hu : p % 32 + len ≤ 32) :
    runSum rb ρ p len = mul (add (tabA rb (ρ.take 6) (p % 32) (len - 1))
      (tabA rb (ρ.take 6) (p % 32 + 32) (len - 1))) (eqVec (ρ.drop 5) (p / 32)) := by
  have hl : ((ρ.take 6).drop 5).length = 1 := by simp only [List.length_drop, List.length_take]; omega
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hl
  have h5 : 5 ≤ (ρ.take 6).length := by simp only [List.length_take]; omega
  have ht5 : (ρ.take 6).take 5 = ρ.take 5 := by rw [List.take_take]; rfl
  have hl5 : (ρ.take 5).length = 5 := by simp only [List.length_take]; omega
  have key : ∀ b, b < 32 → eqVec (ρ.take 6) b = mul (eqVec (ρ.take 5) b) (add one z) ∧
      eqVec (ρ.take 6) (b + 32) = mul (eqVec (ρ.take 5) b) z := by
    intro b hb
    have e1 := WiringSumsSplit.eqVec_split (ρ.take 6) 5 b h5
    have e2 := WiringSumsSplit.eqVec_split (ρ.take 6) 5 (b + 32) h5
    rw [ht5, hz] at e1 e2
    have e3 : eqVec (ρ.take 5) (b + 32) = eqVec (ρ.take 5) b := by
      have := eqVec_add_pow (ρ.take 5) b 1; rw [hl5] at this; simpa using this
    rw [e3] at e2
    rw [show b / 2 ^ 5 = 0 by rw [show (2 : Nat) ^ 5 = 32 from rfl]; omega] at e1
    rw [show (b + 32) / 2 ^ 5 = 1 by rw [show (2 : Nat) ^ 5 = 32 from rfl]; omega] at e2
    refine ⟨e1.trans ?_, e2.trans ?_⟩ <;> simp [eqVec, mul_one]
  unfold runSum tabA
  rw [Nat.sub_add_cancel hl1, ← sumTo_add, ← sumTo_mul_right_local]
  apply sumTo_congr
  intro b hb
  obtain ⟨k1, k2⟩ := key (p % 32 + b) (by omega)
  rw [ite_eq_left_of (by omega), ite_eq_left_of (by omega), k1,
    show p % 32 + 32 + b = p % 32 + b + 32 by omega, k2,
    WiringSumsSplit.eqVec_split ρ 5 (p + b) (by omega),
    show (p + b) / 2 ^ 5 = p / 32 by rw [show (2 : Nat) ^ 5 = 32 from rfl]; omega]
  have e5 : eqVec (ρ.take 5) (p + b) = eqVec (ρ.take 5) (p % 32 + b) := by
    have := eqVec_add_pow (ρ.take 5) (p % 32 + b) (p / 32)
    rw [hl5, show p % 32 + b + 2 ^ 5 * (p / 32) = p + b by rw [show (2 : Nat) ^ 5 = 32 from rfl]; omega] at this
    exact this
  rw [e5]
  have hc := char2_split h2 (mul (eqVec rb b) (eqVec (ρ.take 5) (p % 32 + b))) z
  calc mul (eqVec rb b) (mul (eqVec (ρ.take 5) (p % 32 + b)) (eqVec (ρ.drop 5) (p / 32)))
      = mul (add (mul (mul (eqVec rb b) (eqVec (ρ.take 5) (p % 32 + b))) (add one z))
          (mul (mul (eqVec rb b) (eqVec (ρ.take 5) (p % 32 + b))) z)) (eqVec (ρ.drop 5) (p / 32)) := by
        rw [hc]; field_alg
    _ = _ := by field_alg

/-! ## The tables of a weight evaluation -/

/-- The scratch list holds the run table at `tb`, then the diagonal tables of the index bits
`6 .. 12` of the point against `ρ`'s bits `6 .. 12` and `5 .. 11`, `ρ` from coordinate `wb`
(what `WiringC.evalAt` pushes when the table point has 12 coordinates or more). -/
def Tabs (env : Env F) (L : List F) (tb wb : UInt64) : Prop :=
  ∃ t pre : List F, tb.toNat = t.length ∧ L.length < 2 ^ 61 ∧
    L = t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++
      (diagList (vec env.x 6 6) (vec env.x (wb + 6) 6) 4160 ++
        diagList (vec env.x 6 6) (vec env.x (wb + 5) 6) 4160 ++ pre)

section tabs

variable {env : Env F}

theorem Tabs.runAt {L : List F} {tb wb : UInt64} (hT : Tabs env L tb wb) (acc : Model env) (n p len : UInt64)
    (hn : 6 ≤ n.toNat) (hl1 : 1 ≤ len.toNat) (hl : len.toNat ≤ 64) :
    (runAt (H := Model env) acc L tb wb n p len : F) =
      add (acc : F) (runSum (vec env.x 0 6) (vec env.x wb n) p.toNat len.toNat) := by
  obtain ⟨t, pre, htb, hL, rfl⟩ := hT
  simp only [List.length_append, tableList_length, diagList_length] at hL
  exact runAt_eq acc t _ tb wb n p len htb (by simp only [List.length_append, diagList_length]; omega) hn hl1 hl

theorem Tabs.tab {L : List F} {tb wb : UInt64} (hT : Tabs env L tb wb) (off b : UInt64)
    (hoff : off.toNat < 64) (hb : b.toNat < 64) :
    (Ops.get L (tb + 2 * (64 * off + b)) : Model env) =
      tabA (vec env.x 0 6) (vec env.x wb 6) off.toNat b.toNat := by
  obtain ⟨t, pre, htb, hL, rfl⟩ := hT
  simp only [List.length_append, tableList_length, diagList_length] at hL
  have hm : (64 * off + b).toNat = 64 * off.toNat + b.toNat := by
    rw [u_add (by rw [u_mul (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega),
      u_mul (by simp only [UInt64.reduceToNat]; omega)]; rfl
  have hi : (tb + 2 * (64 * off + b)).toNat = t.length + 2 * (64 * off.toNat + b.toNat) := by
    rw [u_add (by rw [u_mul (by rw [hm]; simp only [UInt64.reduceToNat]; omega), hm, htb]; simp only [UInt64.reduceToNat]; omega),
      u_mul (by rw [hm]; simp only [UInt64.reduceToNat]; omega), hm, htb]; rfl
  obtain ⟨g1, -⟩ := tableList_get (vec env.x 0 6) (vec env.x wb 6) 4096 (64 * off.toNat + b.toNat) (by omega)
  rw [show (64 * off.toNat + b.toNat) / 64 = off.toNat by omega,
    show (64 * off.toNat + b.toNat) % 64 = b.toNat by omega] at g1
  rw [get_def, hi, List.append_assoc, getD_append_right,
    getD_append_left _ _ _ (by rw [tableList_length]; omega), g1]

theorem Tabs.diag1 {L : List F} {tb wb : UInt64} (hT : Tabs env L tb wb) (i : Nat) (hi : i < 4160) :
    L.getD ((tb + 8192).toNat + i) zero = diag (vec env.x 6 6) (vec env.x (wb + 6) 6) (i / 65) (i % 65) := by
  obtain ⟨t, pre, htb, hL, rfl⟩ := hT
  simp only [List.length_append, tableList_length, diagList_length] at hL
  have h8 : (8192 : UInt64).toNat = 8192 := rfl
  rw [u_add (by rw [htb, h8]; omega), htb, h8]
  rw [show t.length + 8192 + i = (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096).length + i by
      simp only [List.length_append, tableList_length],
    getD_append_right, List.append_assoc, getD_append_left _ _ _ (by rw [diagList_length]; omega),
    diagList_get _ _ _ _ hi]

theorem Tabs.diag2 {L : List F} {tb wb : UInt64} (hT : Tabs env L tb wb) (i : Nat) (hi : i < 4160) :
    L.getD ((tb + 12352).toNat + i) zero = diag (vec env.x 6 6) (vec env.x (wb + 5) 6) (i / 65) (i % 65) := by
  obtain ⟨t, pre, htb, hL, rfl⟩ := hT
  simp only [List.length_append, tableList_length, diagList_length] at hL
  have h8 : (12352 : UInt64).toNat = 12352 := rfl
  rw [u_add (by rw [htb, h8]; omega), htb, h8]
  have hre : t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++
      (diagList (vec env.x 6 6) (vec env.x (wb + 6) 6) 4160 ++ diagList (vec env.x 6 6) (vec env.x (wb + 5) 6) 4160 ++ pre) =
      (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++ diagList (vec env.x 6 6) (vec env.x (wb + 6) 6) 4160) ++
        (diagList (vec env.x 6 6) (vec env.x (wb + 5) 6) 4160 ++ pre) := by simp only [List.append_assoc]
  rw [hre, show t.length + 12352 + i =
      (t ++ tableList (vec env.x 0 6) (vec env.x wb 6) 4096 ++
        diagList (vec env.x 6 6) (vec env.x (wb + 6) 6) 4160).length + i by
      simp only [List.length_append, tableList_length, diagList_length],
    getD_append_right, getD_append_left _ _ _ (by rw [diagList_length]; omega),
    diagList_get _ _ _ _ hi]

end tabs

/-! ## One side of a stretch -/

theorem and31 (x : UInt64) : (x &&& 31).toNat = x.toNat % 32 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5

section side

variable {env : Env F}

/-- **One side of a stretch.** For a unit `d` of 32 or 64 bits holding the run of `len` bits from
`p` (`unitOk`, which the code checks), `1 ≤ len ≤ 64` and `ok + m ≤ 64`, `sideAt` is
`Σ_{j < m} eq(r_{6..12}, ok + j) · runSum(p + j d, len)`: the run's bit weight from the run table
times the band of the units `p / d + j`. In characteristic two, with the tables at `tb` (`hT`)
and a table point of at least 12 coordinates. -/
theorem sideAt_eq (h2 : Char2 F) {L : List F} {tb wb : UInt64} (hT : Tabs env L tb wb) (n d p len ok m : UInt64)
    (hn : 12 ≤ n.toNat) (hu : unitOk d p len = true) (hl1 : 1 ≤ len.toNat) (hl64 : len.toNat ≤ 64)
    (hp : p.toNat < 2 ^ 62) (hm : ok.toNat + m.toNat ≤ 64) :
    (sideAt (H := Model env) L tb wb n d p len ok m : F) =
      sumTo (fun j => mul (eqVec (vec env.x 6 6) (ok.toNat + j))
        (runSum (vec env.x 0 6) (vec env.x wb n) (p.toNat + j * d.toNat) len.toNat)) m.toNat := by
  obtain ⟨t, pre, htb, hL, hLe⟩ := id hT
  have hLl : L.length < 2 ^ 61 := hL
  have htb' : tb.toNat < 2 ^ 61 := by
    rw [htb]; rw [hLe] at hLl; simp only [List.length_append] at hLl; omega
  unfold unitOk at hu
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hu
  obtain ⟨hd, hfit⟩ := hu
  have hρ : 6 ≤ (vec env.x wb n).length := by rw [vec_length]; omega
  have hm64 : m.toNat ≤ 64 := by omega
  have hl1' : (len - 1).toNat = len.toNat - 1 := u_sub (by simp only [UInt64.reduceToNat]; omega)
  rcases hd with rfl | rfl
  · have hfit' : p.toNat % 64 + len.toNat ≤ 64 := by
      have := UInt64.le_iff_toNat_le.1 hfit
      rw [show (64 : UInt64) - 1 = 63 from rfl, u_add (by rw [and63]; omega), and63] at this; exact this
    unfold sideAt
    simp only [show ((64 : UInt64) == 64) = true from rfl, ite_true, mulz_def]
    have hnx : 6 ≤ (n - 6).toNat := by rw [u_sub (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega
    rw [band_eq h2 L (tb + 8192) (wb + 6) (n - 6) 6 hT.diag1
        (by rw [u_add (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega) hnx m ok
        (p >>> 6) WiringC.zero hm (by rw [u_shr _ _ (by decide)]; simp only [UInt64.reduceToNat]; omega),
      hT.tab (p &&& 63) (len - 1) (by rw [and63]; omega) (by rw [hl1']; omega), and63, hl1',
      u_shr _ _ (by decide), zero_def, zero_add, ← sumTo_mul_right_local]
    apply sumTo_congr
    intro j hj
    simp only [UInt64.reduceToNat, Nat.reducePow]
    rw [runSum_unit64 _ _ _ _ hρ hl1 (by omega), rho_take wb n (by omega), rho_drop wb n (by omega),
      show (p.toNat + j * 64) % 64 = p.toNat % 64 by omega,
      show (p.toNat + j * 64) / 64 = p.toNat / 64 + j by omega]
    field_alg
  · have hfit' : p.toNat % 32 + len.toNat ≤ 32 := by
      have := UInt64.le_iff_toNat_le.1 hfit
      rw [show (32 : UInt64) - 1 = 31 from rfl, u_add (by rw [and31]; omega), and31] at this; exact this
    unfold sideAt
    simp only [show ((32 : UInt64) == 64) = false from rfl, Bool.false_eq_true, ite_false, mulz_def, add_def]
    have hnx : 6 ≤ (n - 5).toNat := by rw [u_sub (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega
    have h31 : ((p &&& 31) + 32).toNat = p.toNat % 32 + 32 := by rw [u_add (by rw [and31]; simp only [UInt64.reduceToNat]; omega), and31]; rfl
    rw [band_eq h2 L (tb + 12352) (wb + 5) (n - 5) 6 hT.diag2
        (by rw [u_add (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega) hnx m ok
        (p >>> 5) WiringC.zero hm (by rw [u_shr _ _ (by decide)]; simp only [UInt64.reduceToNat]; omega),
      hT.tab (p &&& 31) (len - 1) (by rw [and31]; omega) (by rw [hl1']; omega),
      hT.tab ((p &&& 31) + 32) (len - 1) (by rw [h31]; omega) (by rw [hl1']; omega), and31, h31, hl1',
      u_shr _ _ (by decide), zero_def, zero_add, ← sumTo_mul_right_local]
    apply sumTo_congr
    intro j hj
    have hd5 : (vec env.x wb n).drop 5 = vec env.x (wb + 5) (n - 5) :=
      vec_drop env.x wb n 5 (by simp only [UInt64.reduceToNat]; omega)
    simp only [UInt64.reduceToNat, Nat.reducePow]
    rw [runSum_unit32 h2 _ _ _ _ hρ hl1 (by omega), rho_take wb n (by omega), hd5,
      show (p.toNat + j * 32) % 32 = p.toNat % 32 by omega,
      show (p.toNat + j * 32) / 32 = p.toNat / 32 + j by omega]
    field_alg

end side

/-! ## Stretches -/

theorem u_add_sub (p r : UInt64) : p + (r - p) = r := by
  apply UInt64.toNat_inj.mp
  have := p.toNat_lt; have := r.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_sub]; omega

section stretch

variable {H T : Type} [Ops H T]

/-- **What the stretch count guarantees.** From record `k`, the `j`-th of a stretch, `stretchN`
returns `m` with `j ≤ m ≤ j + (kend - k)`, and every record `k + (i - j)` for `j ≤ i < m` has
positions `p0 + i dp`, `q0 + i dq` and length `len`, as `UInt64` words. A statement about the
definition the code runs, for any instance (it reads only the words). -/
theorem stretchN_spec (o rs kend p0 q0 len dp dq : UInt64) :
    ∀ (D : Nat) (k j : UInt64), kend.toNat - k.toNat = D → k ≤ kend → j.toNat + D < 2 ^ 64 →
      j.toNat ≤ (stretchN H o rs kend p0 q0 len dp dq k j).toNat ∧
      (stretchN H o rs kend p0 q0 len dp dq k j).toNat ≤ j.toNat + D ∧
      ∀ i, j.toNat ≤ i → i < (stretchN H o rs kend p0 q0 len dp dq k j).toNat →
        recPos H o rs (UInt64.ofNat (k.toNat + (i - j.toNat))) 0 = p0 + UInt64.ofNat i * dp ∧
        recPos H o rs (UInt64.ofNat (k.toNat + (i - j.toNat))) 1 = q0 + UInt64.ofNat i * dq ∧
        recLen H o rs (UInt64.ofNat (k.toNat + (i - j.toNat))) = len := by
  intro D
  induction D with
  | zero =>
    intro k j hD hk hj
    rw [stretchN, dite_eq_right (fun h => by have := UInt64.lt_iff_toNat_lt.1 h; omega)]
    exact ⟨Nat.le_refl _, by omega, fun i h1 h2 => absurd h2 (by omega)⟩
  | succ D ih =>
    intro k j hD hk hj
    have hlt : k < kend := UInt64.lt_iff_toNat_lt.2 (by omega)
    rw [stretchN, dite_eq_left hlt]
    split
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨c0, c1⟩, c2⟩ := hc
      have hk1 : (k + 1).toNat = k.toNat + 1 := u_add (by have := kend.toNat_lt; simp only [UInt64.reduceToNat]; omega)
      have hj1 : (j + 1).toNat = j.toNat + 1 := u_add (by simp only [UInt64.reduceToNat]; omega)
      obtain ⟨a1, a2, a3⟩ := ih (k + 1) (j + 1) (by omega) (UInt64.le_iff_toNat_le.2 (by omega)) (by omega)
      rw [hj1] at a1 a2 a3
      refine ⟨by omega, by omega, fun i h1 h2 => ?_⟩
      by_cases hi : i = j.toNat
      · subst hi
        rw [Nat.sub_self, Nat.add_zero, UInt64.ofNat_toNat, UInt64.ofNat_toNat]
        exact ⟨c0, c1, c2⟩
      · have := a3 i (by omega) h2
        rw [hk1, show k.toNat + 1 + (i - (j.toNat + 1)) = k.toNat + (i - j.toNat) by omega] at this
        exact this
    · exact ⟨Nat.le_refl _, by omega, fun i h1 h2 => absurd h2 (by omega)⟩

/-- **A stretch as `grp` takes it.** From record `k < kend`: the steps read off record `k + 1`
when it continues with the same length (`more`), the count `m` (one without `more`, else
`stretchN` from record `k + 2`), and then `1 ≤ m ≤ kend - k` and every record `k + i`, `i < m`,
has positions `p + i dp`, `q + i dq` and length `len`. -/
theorem stretch_facts (o rs kend k : UInt64) (hk : k < kend) (hke : kend.toNat < 2 ^ 62)
    (p q len dp dq m : UInt64) (more : Bool)
    (hp : p = recPos H o rs k 0) (hq : q = recPos H o rs k 1) (hlen : len = recLen H o rs k)
    (hmore : more = (decide (k + 1 < kend) && recLen H o rs (k + 1) == len))
    (hdp : dp = if more = true then recPos H o rs (k + 1) 0 - p else 64)
    (hdq : dq = if more = true then recPos H o rs (k + 1) 1 - q else 64)
    (hm : m = if more = true then stretchN H o rs kend p q len dp dq (k + 2) 2 else 1) :
    1 ≤ m.toNat ∧ m.toNat ≤ kend.toNat - k.toNat ∧ ∀ i, i < m.toNat →
      recPos H o rs (UInt64.ofNat (k.toNat + i)) 0 = p + UInt64.ofNat i * dp ∧
      recPos H o rs (UInt64.ofNat (k.toNat + i)) 1 = q + UInt64.ofNat i * dq ∧
      recLen H o rs (UInt64.ofNat (k.toNat + i)) = len := by
  have hkN : k.toNat < kend.toNat := UInt64.lt_iff_toNat_lt.1 hk
  have h0 : recPos H o rs (UInt64.ofNat (k.toNat + 0)) 0 = p + UInt64.ofNat 0 * dp ∧
      recPos H o rs (UInt64.ofNat (k.toNat + 0)) 1 = q + UInt64.ofNat 0 * dq ∧
      recLen H o rs (UInt64.ofNat (k.toNat + 0)) = len := by
    rw [Nat.add_zero, UInt64.ofNat_toNat, show UInt64.ofNat 0 = 0 from rfl, UInt64.zero_mul, UInt64.zero_mul,
      UInt64.add_zero, UInt64.add_zero, hp, hq, hlen]
    exact ⟨rfl, rfl, rfl⟩
  cases more
  · rw [hm]
    simp only [Bool.false_eq_true, ite_false, UInt64.reduceToNat]
    refine ⟨Nat.le_refl _, by omega, fun i hi => ?_⟩
    rw [show i = 0 by omega]; exact h0
  · have hmore' := hmore.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmore'
    obtain ⟨hk1, hl1⟩ := hmore'
    have hk1N : (k + 1).toNat = k.toNat + 1 := u_add (by simp only [UInt64.reduceToNat]; omega)
    have hk1' : k.toNat + 1 < kend.toNat := by have := UInt64.lt_iff_toNat_lt.1 hk1; omega
    have hk2N : (k + 2).toNat = k.toNat + 2 := u_add (by simp only [UInt64.reduceToNat]; omega)
    simp only [ite_true] at hdp hdq hm
    obtain ⟨a1, a2, a3⟩ := stretchN_spec (H := H) o rs kend p q len dp dq (kend.toNat - (k + 2).toNat) (k + 2) 2 rfl
      (UInt64.le_iff_toNat_le.2 (by omega)) (by simp only [UInt64.reduceToNat]; omega)
    rw [← hm] at a1 a2 a3
    simp only [UInt64.reduceToNat] at a1 a2 a3
    refine ⟨by omega, by omega, fun i hi => ?_⟩
    by_cases i0 : i = 0
    · rw [i0]; exact h0
    by_cases i1 : i = 1
    · have e1 : UInt64.ofNat (k.toNat + 1) = k + 1 := by
        apply UInt64.toNat_inj.mp; rw [hk1N, u_ofNat (by omega)]
      rw [i1, e1, show UInt64.ofNat 1 = 1 from rfl, UInt64.one_mul, UInt64.one_mul, hdp, hdq, u_add_sub, u_add_sub]
      exact ⟨rfl, rfl, hl1⟩
    · have := a3 i (by omega) hi
      rw [hk2N, show k.toNat + 2 + (i - 2) = k.toNat + i by omega] at this
      exact this

end stretch

/-! ## A group of 64 records -/

/-- Side `e` of record `k`'s run at `ρ`, as the words give it. -/
noncomputable def recRun (env : Env F) (rb ρ : List F) (o rs e : UInt64) (k : Nat) : F :=
  runSum rb ρ (recPos (Model env) o rs (UInt64.ofNat k) e).toNat (recLen (Model env) o rs (UInt64.ofNat k)).toNat

/-- Record `k`'s two runs at `ρ`. -/
noncomputable def recSum (env : Env F) (rb ρ : List F) (o rs : UInt64) (k : Nat) : F :=
  add (recRun env rb ρ o rs 0 k) (recRun env rb ρ o rs 1 k)

section grp

variable {env : Env F}

/-- An addition the code skips for a zero summand is the addition. -/
theorem skip_add (a v : Model env) :
    ((if Ops.isZero v then a else Ops.add a v : Model env) : F) = add (a : F) v := by
  split
  · next h => rw [env.isZ_ok v (by rwa [isZero_def] at h)]; exact (add_zero _).symm
  · rfl

/-- **One group of records.** For records `k ≤ k' < kend` inside one group of 64 indices, `grp`
adds `Σ_{k'} eq(r_{6..12}, k' mod 64) · (record k''s two runs at ρ)` to `acc`. Hypotheses: the
tables at `tb` (`hT`; `WiringC.evalAt` pushes them), a table point of 12 to 64 coordinates, and
every record's length between 1 and 64 (`hrec`; the decoded wiring's `ok` for subword copies, and
64 for word copies). In characteristic two. -/
theorem grp_eq (h2 : Char2 F) {L : List F} {tb wb : UInt64} (hT : Tabs env L tb wb) (n o rs kend : UInt64)
    (hn : 12 ≤ n.toNat) (hke : kend.toNat < 2 ^ 62)
    (hrec : ∀ k', k' < kend.toNat → 1 ≤ (recLen (Model env) o rs (UInt64.ofNat k')).toNat ∧
      (recLen (Model env) o rs (UInt64.ofNat k')).toNat ≤ 64) :
    ∀ (k : UInt64) (acc : Model env), k ≤ kend → kend.toNat ≤ k.toNat / 64 * 64 + 64 →
      (grp (H := Model env) L tb wb n o rs k kend acc : F) =
        add (acc : F) (sumTo (fun i => mul (eqVec (vec env.x 6 6) ((k.toNat + i) % 64))
          (recSum env (vec env.x 0 6) (vec env.x wb n) o rs (k.toNat + i))) (kend.toNat - k.toNat)) := by
  suffices H : ∀ D (k : UInt64) (acc : Model env), kend.toNat - k.toNat = D → k ≤ kend →
      kend.toNat ≤ k.toNat / 64 * 64 + 64 →
      (grp (H := Model env) L tb wb n o rs k kend acc : F) =
        add (acc : F) (sumTo (fun i => mul (eqVec (vec env.x 6 6) ((k.toNat + i) % 64))
          (recSum env (vec env.x 0 6) (vec env.x wb n) o rs (k.toNat + i))) (kend.toNat - k.toNat)) from
    fun k acc => H _ k acc rfl
  intro D
  induction D using Nat.strongRecOn with
  | _ D ih =>
  intro k acc hD hk hg
  rw [grp]
  by_cases h : k < kend
  · rw [dite_eq_left h]
    have hkN : k.toNat < kend.toNat := UInt64.lt_iff_toNat_lt.1 h
    obtain ⟨hl1, hl64⟩ := hrec k.toNat hkN
    rw [UInt64.ofNat_toNat] at hl1 hl64
    have hok : (k &&& 63).toNat = k.toNat % 64 := and63 k
    have hk1 : (k + 1).toNat = k.toNat + 1 := u_add (by simp only [UInt64.reduceToNat]; omega)
    dsimp only
    generalize hp : recPos (Model env) o rs k 0 = p
    generalize hq : recPos (Model env) o rs k 1 = q
    generalize hlen : recLen (Model env) o rs k = len at hl1 hl64 ⊢
    generalize hmore : (decide (k + 1 < kend) && recLen (Model env) o rs (k + 1) == len) = more
    generalize hdp : (if more = true then recPos (Model env) o rs (k + 1) 0 - p else 64) = dp
    generalize hdq : (if more = true then recPos (Model env) o rs (k + 1) 1 - q else 64) = dq
    generalize hm : (if more = true then stretchN (Model env) o rs kend p q len dp dq (k + 2) 2 else 1) = m
    obtain ⟨m1, mle, mf⟩ := stretch_facts (H := Model env) o rs kend k h hke p q len dp dq m more
      hp.symm hq.symm hlen.symm hmore.symm hdp.symm hdq.symm hm.symm
    by_cases hC : (decide (1 ≤ len) && decide (p < pow2 62) && decide (q < pow2 62) && unitOk dp p len &&
        unitOk dq q len) = true
    · rw [ite_eq_left hC]
      have hC' := hC
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hC'
      obtain ⟨⟨⟨⟨-, hp62⟩, hq62⟩, hu1⟩, hu2⟩ := hC'
      have hpN : p.toNat < 2 ^ 62 := by
        have := UInt64.lt_iff_toNat_lt.1 hp62; rwa [pow2_toNat 62 (by decide)] at this
      have hqN : q.toNat < 2 ^ 62 := by
        have := UInt64.lt_iff_toNat_lt.1 hq62; rwa [pow2_toNat 62 (by decide)] at this
      have hd64 : ∀ d x l : UInt64, unitOk d x l = true → d.toNat ≤ 64 := by
        intro d x l hu
        unfold unitOk at hu
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hu
        rcases hu.1 with rfl | rfl <;> decide
      have hdp64 := hd64 _ _ _ hu1
      have hdq64 := hd64 _ _ _ hu2
      have hmc : 1 ≤ m ∧ m ≤ kend - k :=
        ⟨UInt64.le_iff_toNat_le.2 (by simp only [UInt64.reduceToNat]; omega),
          UInt64.le_iff_toNat_le.2 (by rw [u_sub (UInt64.le_iff_toNat_le.1 hk)]; omega)⟩
      rw [dite_eq_left hmc]
      have hkm : (k + m).toNat = k.toNat + m.toNat := u_add (by omega)
      rw [ih (kend.toNat - (k + m).toNat) (by omega) (k + m) _ rfl
        (UInt64.le_iff_toNat_le.2 (by omega)) (by omega)]
      rw [skip_add, skip_add,
        sideAt_eq h2 hT n dp p len (k &&& 63) m hn hu1 hl1 hl64 hpN (by rw [hok]; omega),
        sideAt_eq h2 hT n dq q len (k &&& 63) m hn hu2 hl1 hl64 hqN (by rw [hok]; omega), hok, hkm,
        add_assoc, add_assoc]
      congr 1
      have hsplit := sumTo_add_len (fun i => mul (eqVec (vec env.x 6 6) ((k.toNat + i) % 64))
        (recSum env (vec env.x 0 6) (vec env.x wb n) o rs (k.toNat + i))) m.toNat (kend.toNat - k.toNat - m.toNat)
      rw [show m.toNat + (kend.toNat - k.toNat - m.toNat) = kend.toNat - k.toNat by omega] at hsplit
      rw [← add_assoc, ← sumTo_add, hsplit,
        show kend.toNat - (k.toNat + m.toNat) = kend.toNat - k.toNat - m.toNat by omega]
      congr 1
      · apply sumTo_congr
        intro i hi
        obtain ⟨f0, f1, fl⟩ := mf i hi
        have hmul : ∀ (x d : UInt64), x.toNat < 2 ^ 62 → d.toNat ≤ 64 →
            (x + UInt64.ofNat i * d).toNat = x.toNat + i * d.toNat := by
          intro x d hx hd
          have hid : (UInt64.ofNat i * d).toNat = i * d.toNat := by
            rw [u_mul (by rw [u_ofNat (by omega)]; have := Nat.mul_le_mul_left i hd; omega), u_ofNat (by omega)]
          rw [u_add (by rw [hid]; have := Nat.mul_le_mul_left i hd; omega), hid]
        unfold recSum recRun
        rw [f0, f1, fl, hmul p dp hpN hdp64, hmul q dq hqN hdq64, show (k.toNat + i) % 64 = k.toNat % 64 + i by omega]
        exact (left_distrib _ _ _).symm
      · apply sumTo_congr
        intro i _
        rw [Nat.add_assoc]
    · rw [ite_eq_right hC]
      rw [ih (kend.toNat - (k + 1).toNat) (by omega) (k + 1) _ rfl
        (UInt64.le_iff_toNat_le.2 (by omega)) (by omega)]
      rw [addEqMul_def, Tabs.runAt hT _ n _ _ (by omega) hl1 hl64, Tabs.runAt hT _ n _ _ (by omega) hl1 hl64,
        zero_def, zero_add, hok, hk1, add_assoc]
      congr 1
      have hsplit := sumTo_add_len (fun i => mul (eqVec (vec env.x 6 6) ((k.toNat + i) % 64))
        (recSum env (vec env.x 0 6) (vec env.x wb n) o rs (k.toNat + i))) 1 (kend.toNat - k.toNat - 1)
      rw [show 1 + (kend.toNat - k.toNat - 1) = kend.toNat - k.toNat by omega] at hsplit
      rw [hsplit, show kend.toNat - (k.toNat + 1) = kend.toNat - k.toNat - 1 by omega]
      congr 1
      · show _ = add (CommRingOps.zero : F) _
        rw [zero_add]
        unfold recSum recRun
        dsimp only
        rw [Nat.add_zero, UInt64.ofNat_toNat, hp, hq, hlen]
        exact mul_comm _ _
      · apply sumTo_congr
        intro i _
        rw [show k.toNat + 1 + i = k.toNat + (1 + i) by omega]
  · rw [dite_eq_right h]
    have : kend.toNat - k.toNat = 0 := by
      have := mt UInt64.lt_iff_toNat_lt.2 h; omega
    rw [this]
    exact (add_zero _).symm

end grp

/-! ## A whole list -/

section sumRuns

variable {env : Env F}

/-- **A list of copy records in closed form.** For the `c` records at `o` (records of `rs` words:
2 for word copies, 3 for subword copies), `sumRuns` is `Σ_{k < c} eq(r_{6..6+kV}, k) · (record k's
two runs at ρ)`, for `kV ≥ 6` instance coordinates. Hypotheses: the tables at `tb` (`hT`), a table
point of at least 12 coordinates, `c < 2^32` (`WordsOk`), every record's length between 1 and 64
(`hrec`), characteristic two. -/
theorem sumRuns_eq (h2 : Char2 F) {L : List F} {tb wb : UInt64} (hT : Tabs env L tb wb) (n o rs c kV : UInt64)
    (hn : 12 ≤ n.toNat) (hkV : 6 ≤ kV.toNat) (hc : c.toNat < 2 ^ 32)
    (hrec : ∀ k', k' < c.toNat → 1 ≤ (recLen (Model env) o rs (UInt64.ofNat k')).toNat ∧
      (recLen (Model env) o rs (UInt64.ofNat k')).toNat ≤ 64) :
    (sumRuns (H := Model env) L tb wb n o rs c kV : F) =
      sumTo (fun k => mul (eqVec (vec env.x 6 kV) k) (recSum env (vec env.x 0 6) (vec env.x wb n) o rs k))
        c.toNat := by
  unfold sumRuns
  rw [sumEq_eq]
  have hG : ((c + 63) >>> 6).toNat = (c.toNat + 63) / 64 := by
    rw [u_shr _ _ (by decide), u_add (by simp only [UInt64.reduceToNat]; omega)]; rfl
  rw [hG]
  have hrk : 6 ≤ (vec env.x 6 kV).length := by rw [vec_length]; exact hkV
  have hK6 : (vec env.x 6 kV).take 6 = vec env.x 6 6 := vec_take env.x 6 kV 6 hkV
  have hKhi : (vec env.x 6 kV).drop 6 = vec env.x 12 (kV - 6) := vec_drop env.x 6 kV 6 hkV
  let f : Nat → F := fun k => if k < c.toNat then
    mul (eqVec (vec env.x 6 kV) k) (recSum env (vec env.x 0 6) (vec env.x wb n) o rs k) else zero
  have hcG : c.toNat ≤ 64 * ((c.toNat + 63) / 64) := by omega
  have e1 : sumTo (fun k => mul (eqVec (vec env.x 6 kV) k) (recSum env (vec env.x 0 6) (vec env.x wb n) o rs k))
      c.toNat = sumTo f (64 * ((c.toNat + 63) / 64)) := by
    rw [show 64 * ((c.toNat + 63) / 64) = c.toNat + (64 * ((c.toNat + 63) / 64) - c.toNat) by omega,
      sumTo_extend c.toNat (fun i hi => by simp only [f]; rw [ite_eq_right (by omega)])]
    exact sumTo_congr _ (fun k hk => by simp only [f]; rw [ite_eq_left hk])
  rw [e1, sumTo_mul_split]
  apply sumTo_congr
  intro g hg
  dsimp only
  have hg64 : 64 * g < c.toNat := by omega
  have hgN : (UInt64.ofNat g).toNat = g := u_ofNat (by omega)
  have hk : (UInt64.ofNat g <<< 6).toNat = g * 64 := by
    rw [UInt64.toNat_shiftLeft, hgN]
    have h6 : (6 : UInt64).toNat % 64 = 6 := rfl
    rw [h6, Nat.shiftLeft_eq, show (2 : Nat) ^ 6 = 64 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  generalize hkd : (UInt64.ofNat g <<< 6) = k at hk ⊢
  have hcend : (if c - k < 64 then c else k + 64).toNat = min c.toNat (g * 64 + 64) := by
    have hck : (c - k).toNat = c.toNat - g * 64 := by rw [u_sub (by omega), hk]
    by_cases h64 : c - k < 64
    · rw [ite_eq_left h64]; have := UInt64.lt_iff_toNat_lt.1 h64; rw [hck] at this
      simp only [UInt64.reduceToNat] at this; omega
    · have h64n : (64 : UInt64).toNat = 64 := rfl
      rw [ite_eq_right h64, u_add (by rw [hk, h64n]; omega), hk, h64n]
      have := mt UInt64.lt_iff_toNat_lt.2 h64; rw [hck, h64n] at this; omega
  generalize hke : (if c - k < 64 then c else k + 64) = kend at hcend ⊢
  rw [grp_eq h2 hT n o rs kend hn (by omega) (fun k' hk' => hrec k' (by omega)) k WiringC.zero
      (UInt64.le_iff_toNat_le.2 (by omega)) (by rw [hk]; omega),
    zero_def, zero_add, hk, hcend, hgN, ← sumTo_mul_right_local]
  have e2 : sumTo (fun lo => f (lo + 64 * g)) 64 = sumTo (fun lo => f (lo + 64 * g)) (min c.toNat (g * 64 + 64) - g * 64) := by
    by_cases hcg : c.toNat ≤ g * 64 + 64
    · have := sumTo_extend (f := fun lo => f (lo + 64 * g)) (c.toNat - g * 64)
        (fun i hi => by simp only [f]; rw [ite_eq_right (by omega)]) (64 - (c.toNat - g * 64))
      rw [show c.toNat - g * 64 + (64 - (c.toNat - g * 64)) = 64 by omega] at this
      rw [this, show min c.toNat (g * 64 + 64) - g * 64 = c.toNat - g * 64 by omega]
    · rw [show min c.toNat (g * 64 + 64) - g * 64 = 64 by omega]
  rw [e2]
  apply sumTo_congr
  intro i hi
  simp only [f]
  rw [ite_eq_left (by omega), WiringSumsSplit.eqVec_split _ 6 _ hrk, hK6, hKhi,
    ← eqVec6 (vec env.x 6 6) (by rw [vec_length]; rfl) (i + 64 * g),
    show (i + 64 * g) % 64 = i by omega, show (i + 64 * g) / 2 ^ 6 = g by rw [show (2 : Nat) ^ 6 = 64 from rfl]; omega,
    show (g * 64 + i) % 64 = i by omega, show g * 64 + i = i + 64 * g by omega]
  field_alg

end sumRuns

#assert_std_axioms runTable_eq runAt_eq diagTable_eq band_eq runSum_unit64 runSum_unit32 sideAt_eq stretchN_spec
  stretch_facts grp_eq sumRuns_eq

end Dsig.Verifier.WiringCRuns

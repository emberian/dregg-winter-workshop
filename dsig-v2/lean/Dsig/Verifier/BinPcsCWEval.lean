import Dsig.Verifier.BinPcsCFrob

/-! # The compiled `W~(r')` is `BinPcsVerify.wEvalOf`

At the model instance (`BinPcsCModel.instModel`):

* `frobEval_eq`: `RingFrobCoeffs::eval` (`frobEval`) is the sum `frobSum` the compiled code forms,
  also at a zero weight, where every product is zero;
* `prod_model`, `sqRun_model`, `frobGo_model`: the compiled `RingFrobCoeffs::eval` pushes,
  last, `frobSum` of the coefficients and the coordinates on the scratch list;
* `pushPt_model`, `pushOnePlus_model`, `claimsW_model`: the compiled loop over the claims pushes,
  last, the sum of their `frobEval`s at the weights `eta^i`;
* `wEvalC_model`: `wEvalC` pushes, last, `wEvalOf claims eta alpha r'` for the coins' first
  coordinates `r'` the scratch list holds. -/

namespace Dsig.Verifier.BinPcsCWEval

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCoins (map_range_getD)
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add ofNat_mul)
open Dsig.Verifier.BinPcsCSigma (ofNat_add_one)
open Dsig.Verifier.BinPcsCFinal (getD_block getD_prefix gd_lt)
open Dsig.Verifier.BinPcsCFrob (frobCoeffsC_model)
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Emit.Duplex (Permutation)

/-- `acc` plus `C[i + k] (frobProds o n w z)[k]` over `k < n`: the sum `frobGo` forms. -/
def frobSum (C o : List E) (i n : Nat) (w : E) (z : List E) (acc : E) : E :=
  (((List.range' i n).zip (frobProds o n w z)).map fun (i, p) => mul (C.getD i zero) p).foldl add acc

theorem frobSum_zero_n (C o : List E) (i : Nat) (w : E) (z : List E) (acc : E) : frobSum C o i 0 w z acc = acc := by
  simp [frobSum, frobProds]

theorem frobSum_succ (C o : List E) (i n : Nat) (w : E) (z : List E) (acc : E) :
    frobSum C o i (n + 1) w z acc = frobSum C o (i + 1) n (mul w w) (z.map fun x => mul x x)
      (add acc (mul (C.getD i zero) ((o.zip z).foldl (fun p (o, zc) => mul p (add o zc)) w))) := by
  simp only [frobSum, frobProds, List.range'_succ, List.zip_cons_cons, List.map_cons, List.foldl_cons]

theorem foldl_prod_zero : ∀ L : List (E × E), L.foldl (fun p (o, zc) => mul p (add o zc)) zero = zero
  | [] => rfl
  | ⟨a, b⟩ :: L => by
    rw [List.foldl_cons]
    show L.foldl _ (mul zero (add a b)) = zero
    rw [LawfulCommRing.zero_mul]
    exact foldl_prod_zero L

/-- At a zero weight every product is zero. -/
theorem frobSum_zero_w (C o : List E) : ∀ (n i : Nat) (z : List E) (acc : E), frobSum C o i n zero z acc = acc
  | 0, i, z, acc => frobSum_zero_n C o i zero z acc
  | n + 1, i, z, acc => by
    rw [frobSum_succ, foldl_prod_zero]
    simp only [LawfulCommRing.mul_zero, LawfulCommRing.add_zero]
    exact frobSum_zero_w C o n (i + 1) _ acc

theorem array_getD (a : Array E) (i : Nat) : a.getD i zero = a.toList.getD i zero := by
  cases a with
  | mk l =>
    simp only [Array.getD, List.getD_eq_getElem?_getD, List.size_toArray]
    split
    · rename_i h; rw [List.getElem?_eq_getElem h]; rfl
    · rename_i h; rw [List.getElem?_eq_none (by omega)]; rfl

/-- **`RingFrobCoeffs::eval` is the compiled sum**, its zero test included: at a zero weight both
are zero. -/
theorem frobEval_eq (coeffs : Array E) (rp z : List E) (w : E) :
    frobEval coeffs rp z w = frobSum coeffs.toList (rp.map (add one ·)) 0 320 w z zero := by
  unfold frobEval
  split
  · rename_i h; subst h; exact (frobSum_zero_w _ _ 320 0 z zero).symm
  · unfold frobSum esum
    dsimp only
    rw [List.range_eq_range']
    congr 1
    apply List.map_congr_left
    intro x _
    obtain ⟨i, p⟩ := x
    show mul (coeffs.getD i zero) p = mul (coeffs.toList.getD i zero) p
    rw [array_getD]

theorem zip_eq_map (o z : List E) (m : Nat) (ho : o.length = m) (hz : z.length = m) :
    o.zip z = (List.range m).map fun j => (o.getD j zero, z.getD j zero) := by
  apply List.ext_getElem
  · simp [ho, hz]
  intro j h1 h2
  have hj : j < m := by simpa [ho, hz] using h1
  simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
  rw [gd_lt o j (by omega), gd_lt z j (by omega)]

theorem map_getD_drop (l : List E) (m : Nat) (hl : l.length = 6 + m) :
    (List.range m).map (fun j => l.getD (6 + j) zero) = l.drop 6 := by
  apply List.ext_getElem (by simp [hl])
  intro j h1 _
  simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
  rw [gd_lt l _ (by simp at h1; omega)]

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

/-- The last value pushed, read back at `len - 1`. -/
theorem get_last (tk : Tok) (L : List E) (x : E) (h : L.length + 1 < 2 ^ 64) :
    Ops.get (H := W) ({ tk with s := L ++ [x] } : Tok) (Ops.len (H := W) ({ tk with s := L ++ [x] } : Tok) - 1) = x := by
  rw [m_get, m_len]
  show (L ++ [x]).getD (UInt64.ofNat (L ++ [x]).length - 1).toNat zero = x
  rw [List.length_append, List.length_singleton, (toNat_ofNat_succ_pred (n := L.length) h).2, toNat_small (by omega),
    show L.length = L.length + 0 from rfl, getD_block]
  rfl

/-- **The compiled product** `p prod_j (o_j + z_j)`, `o` at `ob` and `z` at `zb` of `t0.s`. -/
theorem prod_model (t0 : Tok) (ob zb : Nat) (o z : List E) (m : Nat) (ho : o.length = m) (hz : z.length = m)
    (hob : ∀ j < m, t0.s.getD (ob + j) zero = o.getD j zero) (hzb : ∀ j < m, t0.s.getD (zb + j) zero = z.getD j zero)
    (hb : ob + m < 2 ^ 63) (hb' : zb + m < 2 ^ 63) (p : W) :
    (Ops.prod (H := W) t0 (UInt64.ofNat ob) (UInt64.ofNat zb) (UInt64.ofNat m) p : E) =
      ((o.zip z).foldl (fun (p : E) (o, zc) => mul p (add o zc)) p : E) := by
  have hF : ∀ j n (p : E), prodM t0 (UInt64.ofNat ob) (UInt64.ofNat zb) j n p =
      if 0 < n then prodM t0 (UInt64.ofNat ob) (UInt64.ofNat zb) (j + 1) (n - 1)
        (mul p (add (t0.s.getD (UInt64.ofNat ob + j).toNat zero) (t0.s.getD (UInt64.ofNat zb + j).toNat zero)))
      else p := by
    intro j n p; rw [prodM]; rfl
  have hl := acc_loop (α := E) (fun j n p => prodM t0 (UInt64.ofNat ob) (UInt64.ofNat zb) j n p)
    (fun j p => mul p (add (t0.s.getD (UInt64.ofNat ob + j).toNat zero) (t0.s.getD (UInt64.ofNat zb + j).toNat zero)))
    hF m 0 p (by simp; omega)
  show prodM t0 (UInt64.ofNat ob) (UInt64.ofNat zb) 0 (UInt64.ofNat m) p = _
  rw [hl, UInt64.toNat_zero, ← List.range_eq_range', zip_eq_map o z m ho hz]
  erw [List.foldl_map]
  apply BinPcsCFrob.foldl_congr_mem
  intro j hj a
  rw [List.mem_range] at hj
  show mul a (add (t0.s.getD (UInt64.ofNat ob + UInt64.ofNat j).toNat zero)
    (t0.s.getD (UInt64.ofNat zb + UInt64.ofNat j).toNat zero)) = _
  rw [ofNat_add, ofNat_add, toNat_small (by omega), toNat_small (by omega), hob j hj, hzb j hj]

/-- **The compiled squares** of the `m` values `z` at `zb` of `t0.s`, pushed. -/
theorem sqRun_model (t0 : Tok) (zb : Nat) (z : List E) (m : Nat) (hz : z.length = m)
    (hzb : ∀ j < m, t0.s.getD (zb + j) zero = z.getD j zero) (hb : zb + m < 2 ^ 63) :
    Ops.sqRun (H := W) t0 (UInt64.ofNat zb) (UInt64.ofNat m) = { t0 with s := t0.s ++ z.map fun x => mul x x } := by
  have hF : ∀ j n (t : Tok), sqRunM t0 (UInt64.ofNat zb) j n t =
      if 0 < n then sqRunM t0 (UInt64.ofNat zb) (j + 1) (n - 1)
        { t with s := t.s ++ [show E from (Ops.mul (Ops.get (H := W) t0 (UInt64.ofNat zb + j))
          (Ops.get (H := W) t0 (UInt64.ofNat zb + j)) : W)] } else t := by
    intro j n t; rw [sqRunM]; rfl
  show sqRunM t0 (UInt64.ofNat zb) 0 (UInt64.ofNat m) t0 = _
  rw [acc_loop (fun j n t => sqRunM t0 (UInt64.ofNat zb) j n t) _ hF m 0 t0 (by simp; omega), foldl_push,
    UInt64.toNat_zero, ← List.range_eq_range']
  apply congrArg (fun L => ({ t0 with s := t0.s ++ L } : Tok))
  conv => rhs; rw [← map_range_getD z zero]
  rw [hz, List.map_map]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  show mul (t0.s.getD (UInt64.ofNat zb + UInt64.ofNat j).toNat zero) (t0.s.getD (UInt64.ofNat zb + UInt64.ofNat j).toNat zero) = _
  rw [ofNat_add, toNat_small (by omega), hzb j hj]
  rfl

/-- **The compiled `RingFrobCoeffs::eval`** without its zero test, from term `i` (`n` terms): with
the coefficients `C` at `cb` and `1 + r'` (`o`) at `ob` of the scratch list before, and the `m`
coordinates `z` the last pushed, `frobGo` pushes `frobSum`, last, after at most `64 n` values. -/
theorem frobGo_model (C o : List E) (cb ob m : Nat) (ho : o.length = m) (hm : m ≤ 64) :
    ∀ (n i : Nat) (w : W) (pre z : List E) (acc : W) (tk : Tok), tk.s = pre ++ z → z.length = m →
      cb + 320 ≤ pre.length → (∀ i' < 320, pre.getD (cb + i') zero = C.getD i' zero) →
      ob + m ≤ pre.length → (∀ j < m, pre.getD (ob + j) zero = o.getD j zero) →
      pre.length + 65 * (n + 1) < 2 ^ 40 → i + n ≤ 320 →
      ∃ mid, mid.length ≤ 64 * n ∧ frobGo (H := W) (UInt64.ofNat cb) (UInt64.ofNat ob) (UInt64.ofNat m) (UInt64.ofNat i)
          (UInt64.ofNat n) w (UInt64.ofNat pre.length) acc tk =
        { tk with s := tk.s ++ mid ++ [frobSum C o i n w z acc] }
  | 0, i, w, pre, z, acc, tk, _, _, _, _, _, _, _, _ => by
    refine ⟨[], Nat.zero_le _, ?_⟩
    rw [frobGo]
    simp only [not_lt_zero', ↓reduceDIte]
    rw [m_push]
    simp [frobSum, frobProds]
    rfl
  | n + 1, i, w, pre, z, acc, tk, hs, hz, hcb, hC, hob, ho', hb, hin => by
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [frobGo]
    simp only [hp, ↓reduceDIte]
    rw [hsub, ofNat_add_one]
    have hzb : ∀ j < m, tk.s.getD (pre.length + j) zero = z.getD j zero := fun j _ => by rw [hs, getD_block]
    have hob' : ∀ j < m, tk.s.getD (ob + j) zero = o.getD j zero := fun j hj => by
      rw [hs, getD_prefix _ _ _ (by omega), ho' j hj]
    have hprod := prod_model words pf claims tk ob pre.length o z m ho hz hob' hzb (by omega) (by omega) w
    have hc : Ops.get (H := W) tk (UInt64.ofNat cb + UInt64.ofNat i) = (C.getD i zero : E) := by
      rw [m_get, ofNat_add, toNat_small (by omega), hs, getD_prefix _ _ _ (by omega), hC i (by omega)]
    have hsq := sqRun_model words pf claims tk pre.length z m hz hzb (by omega)
    have hlen : Ops.len (H := W) tk = UInt64.ofNat (pre ++ z).length := by rw [m_len, hs]
    rw [hsq, hlen]
    obtain ⟨mid, hml, hmid⟩ := frobGo_model C o cb ob m ho hm n (i + 1) (Ops.sq w) (pre ++ z) (z.map fun x => mul x x)
      (Ops.add acc (Ops.mul (Ops.get (H := W) tk (UInt64.ofNat cb + UInt64.ofNat i))
        (Ops.prod (H := W) tk (UInt64.ofNat ob) (UInt64.ofNat pre.length) (UInt64.ofNat m) w)))
      { tk with s := tk.s ++ z.map fun x => mul x x } (by rw [hs]) (by simp [hz]) (by simp; omega)
      (fun i' hi' => by rw [getD_prefix _ _ _ (by omega), hC i' hi'])
      (by simp; omega) (fun j hj => by rw [getD_prefix _ _ _ (by omega), ho' j hj]) (by simp [hz]; omega) (by omega)
    refine ⟨(z.map fun x => mul x x) ++ mid, by simp [hz]; omega, hmid.trans ?_⟩
    erw [frobSum_succ]
    simp only [List.append_assoc]
    erw [hc]
    erw [hprod]
    rfl

/-- **The compiled point coordinates** `6, …, 5 + m` of claim `i`, pushed. -/
theorem pushPt_model (i : Nat) (hi : i < 2 ^ 32) (m : Nat) (hm : m < 2 ^ 32) (tk : Tok) :
    pushPt (H := W) (UInt64.ofNat i) 6 (UInt64.ofNat m) tk =
      { tk with s := tk.s ++ (List.range m).map fun j => (claims.getD i ([], zero)).1.getD (6 + j) zero } := by
  have hF : ∀ j n (t : Tok), pushPt (H := W) (UInt64.ofNat i) j n t =
      if 0 < n then pushPt (H := W) (UInt64.ofNat i) (j + 1) (n - 1)
        { t with s := t.s ++ [show E from Ops.cpt (H := W) (UInt64.ofNat i) j] } else t := by
    intro j n t; rw [pushPt]; rfl
  rw [show (6 : UInt64) = UInt64.ofNat 6 from rfl, acc_loop (fun j n t => pushPt (H := W) (UInt64.ofNat i) j n t) _ hF m
    (UInt64.ofNat 6) tk (by rw [toNat_small (by omega)]; omega), foldl_push, toNat_small (by omega)]
  apply congrArg (fun L => ({ tk with s := tk.s ++ L } : Tok))
  rw [List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  show ((claims.getD (UInt64.ofNat i).toNat ([], zero)).1.getD (UInt64.ofNat (6 + j)).toNat zero : E) = _
  rw [toNat_small (by omega), toNat_small (by omega)]

/-- **The compiled `1 + r'_j`** for the coins' first coordinates at `rb + 2 j` of `t0.s`, pushed. -/
theorem pushOnePlus_model (t0 : Tok) (rb m : Nat) (hm : m < 2 ^ 62) (hb : ∀ j < m, rb + 2 * j < 2 ^ 62) (tk : Tok) :
    pushOnePlus (H := W) t0 (UInt64.ofNat rb) 0 (UInt64.ofNat m) tk =
      { tk with s := tk.s ++ (List.range m).map fun j => add one (t0.s.getD (rb + 2 * j) zero) } := by
  have hF : ∀ j n (t : Tok), pushOnePlus (H := W) t0 (UInt64.ofNat rb) j n t =
      if 0 < n then pushOnePlus (H := W) t0 (UInt64.ofNat rb) (j + 1) (n - 1)
        { t with s := t.s ++ [show E from (Ops.add Ops.one (Ops.get (H := W) t0 (UInt64.ofNat rb + 2 * j)) : W)] }
      else t := by
    intro j n t; rw [pushOnePlus]; rfl
  rw [acc_loop (fun j n t => pushOnePlus (H := W) t0 (UInt64.ofNat rb) j n t) _ hF m 0 tk (by simp; omega), foldl_push,
    UInt64.toNat_zero, ← List.range_eq_range']
  apply congrArg (fun L => ({ tk with s := tk.s ++ L } : Tok))
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  show add one (t0.s.getD (UInt64.ofNat rb + 2 * UInt64.ofNat j).toNat zero) = _
  rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_mul, ofNat_add, toNat_small (by have := hb j hj; omega)]

/-- The sum and the weight `claimsW` carries after the claims `i, …, i + n - 1`. -/
def wAcc (claims : List (List E × E)) (C o : List E) (eta : E) (i n : Nat) (ae : E × E) : E × E :=
  (List.range' i n).foldl (fun (ae : E × E) j =>
    (add ae.1 (frobSum C o 0 320 ae.2 ((claims.getD j ([], zero)).1.drop 6) zero), mul ae.2 eta)) ae

/-- **The compiled loop over the claims** from claim `i` (`n` claims): with the coefficients `C`
at `cb` and `1 + r'` (`o`) at `ob`, `claimsW` pushes, last, the sum `wAcc` carries. -/
theorem claimsW_model (C o : List E) (cb ob m : Nat) (ho : o.length = m) (hm : m ≤ 64) (eta : W)
    (hcl : ∀ cl ∈ claims, cl.1.length = 6 + m) :
    ∀ (n i : Nat) (ep acc : W) (tk : Tok), cb + 320 ≤ tk.s.length → (∀ i' < 320, tk.s.getD (cb + i') zero = C.getD i' zero) →
      ob + m ≤ tk.s.length → (∀ j < m, tk.s.getD (ob + j) zero = o.getD j zero) →
      i + n ≤ claims.length → claims.length ≤ 1024 → tk.s.length + 30000 * (n + 1) < 2 ^ 32 →
      ∃ mid, mid.length ≤ 30000 * n ∧ claimsW (H := W) (UInt64.ofNat cb) (UInt64.ofNat ob) (UInt64.ofNat m) eta (UInt64.ofNat i)
          (UInt64.ofNat n) ep acc tk =
        { tk with s := tk.s ++ mid ++ [(wAcc claims C o eta i n (acc, ep)).1] }
  | 0, i, ep, acc, tk, _, _, _, _, _, _, _ => by
    refine ⟨[], Nat.zero_le _, ?_⟩
    rw [claimsW]
    simp only [not_lt_zero', ↓reduceDIte]
    rw [m_push]
    simp [wAcc]
  | n + 1, i, ep, acc, tk, hcb, hC, hob, ho', hin, hK, hb => by
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    rw [claimsW]
    simp only [hp, ↓reduceDIte]
    rw [hsub, ofNat_add_one, m_len, pushPt_model words pf claims i (by omega) m (by omega)]
    clear hp hsub
    have hi : i < claims.length := by omega
    have hP : (List.range m).map (fun j => (claims.getD i ([], zero)).1.getD (6 + j) zero) =
        (claims.getD i ([], zero)).1.drop 6 := by
      apply map_getD_drop
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hcl _ (List.getElem_mem hi)
    rw [hP]
    have hPl : ((claims.getD i ([], zero)).1.drop 6).length = m := by
      rw [List.length_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simp only [Option.getD_some]
      rw [hcl _ (List.getElem_mem hi)]; omega
    obtain ⟨mf, hmfl, hmf⟩ := frobGo_model words pf claims C o cb ob m ho hm 320 0 ep tk.s ((claims.getD i ([], zero)).1.drop 6)
      Ops.zero { tk with s := tk.s ++ (claims.getD i ([], zero)).1.drop 6 } rfl hPl hcb hC hob ho'
      (by have h2 : tk.s.length < 2 ^ 32 := by omega
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right h2 _) (by decide))
      (Nat.le_refl _)
    have hmfl' : mf.length ≤ 20480 := by simpa using hmfl
    clear hmfl
    rw [show (UInt64.ofNat 320 : UInt64) = 320 from rfl, show (UInt64.ofNat 0 : UInt64) = 0 from rfl] at hmf
    rw [hmf]
    simp only []
    rw [get_last words pf claims _ _ _ (by rw [List.length_append, List.length_append, hPl]; omega)]
    generalize hfs : frobSum C o 0 320 ep ((claims.getD i ([], zero)).1.drop 6) (Ops.zero : W) = fs
    obtain ⟨mid, hmidl, hmid⟩ := claimsW_model C o cb ob m ho hm eta hcl n (i + 1) (Ops.mul ep eta) (Ops.add acc fs)
      { tk with s := tk.s ++ (claims.getD i ([], zero)).1.drop 6 ++ mf ++ [fs] }
      (by simp; omega)
      (fun i' hi' => by
        show (tk.s ++ _ ++ mf ++ [fs]).getD _ zero = _
        rw [List.append_assoc, List.append_assoc, getD_prefix _ _ _ (by omega), hC i' hi'])
      (by simp; omega)
      (fun j hj => by
        show (tk.s ++ _ ++ mf ++ [fs]).getD _ zero = _
        rw [List.append_assoc, List.append_assoc, getD_prefix _ _ _ (by omega), ho' j hj])
      (by omega) hK (by
        simp only [List.length_append, List.length_singleton, hPl]
        have e : 30000 * (n + 1 + 1) = 30000 * (n + 1) + 30000 := Nat.mul_succ _ _
        rw [e] at hb
        generalize 30000 * (n + 1) = X at hb ⊢
        generalize (2 : Nat) ^ 32 = B at hb ⊢
        omega)
    refine ⟨(claims.getD i ([], zero)).1.drop 6 ++ mf ++ [fs] ++ mid, ?_, hmid.trans ?_⟩
    · simp only [List.length_append, List.length_singleton, hPl]
      have e : 30000 * (n + 1) = 30000 * n + 30000 := Nat.mul_succ _ _
      rw [e]
      generalize 30000 * n = X at hmidl ⊢
      omega
    simp only [List.append_assoc, wAcc, List.range'_succ, List.foldl_cons]
    rw [← hfs]
    rfl

/-- **The compiled `W~(r')`** (`wEvalOf claims eta alpha r'`): from a scratch list holding the
coins' first coordinates `r'` at `rb + 2 j`, `wEvalC` pushes it, last (after at most
`709 + m + 30000 K` other values), and appends to the word list.
The claims are those the code takes (`claimsBad` false: one to 1,024, each at a point of
`6 + m` coordinates). -/
theorem wEvalC_model (eta alpha : W) (rb m : Nat) (hm : m ≤ 64) (rp : List E) (hrp : rp.length = m)
    (hcl : ∀ cl ∈ claims, cl.1.length = 6 + m) (hK : claims.length ≤ 1024) (tk : Tok)
    (hrc : ∀ j < m, rb + 2 * j < tk.s.length ∧ tk.s.getD (rb + 2 * j) zero = rp.getD j zero)
    (hl : tk.s.length < 2 ^ 30) (hw : tk.ws.length < 2 ^ 30) :
    ∃ mid wsx, mid.length ≤ 709 + m + 30000 * claims.length ∧ wsx.length = 4160 ∧
      wEvalC (H := W) eta alpha (UInt64.ofNat rb) (UInt64.ofNat m) tk =
      { tk with s := tk.s ++ mid ++ [wEvalOf claims eta alpha rp], ws := tk.ws ++ wsx } := by
  obtain ⟨m1, wsx, hm1, hwx, h1⟩ := frobCoeffsC_model words pf claims alpha tk hl hw
  generalize hFC : frobCoeffs (powersAlpha (show E from alpha)) = fc at h1
  have hfcl : fc.toList.length = 320 := by rw [← hFC]; simp [frobCoeffs]
  generalize hs1 : tk.s ++ m1 ++ fc.toList = s1 at h1
  have hs1l : s1.length = tk.s.length + 389 + 320 := by rw [← hs1]; simp [hm1, hfcl]
  unfold wEvalC
  dsimp only
  rw [h1, m_len, hs1l]
  rw [show UInt64.ofNat (tk.s.length + 389 + 320) - 320 = UInt64.ofNat (tk.s.length + 389) by
    rw [← ofNat_add (tk.s.length + 389) 320]; simp]
  rw [pushOnePlus_model words pf claims _ rb m (by omega) (fun j hj => by have := (hrc j hj).1; omega)]
  have ho : (List.range m).map (fun j => add one (s1.getD (rb + 2 * j) zero)) = rp.map (add one ·) := by
    conv => rhs; rw [← map_range_getD rp zero, hrp, List.map_map]
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    show add one (s1.getD (rb + 2 * j) zero) = add one (rp.getD j zero)
    rw [← hs1, List.append_assoc, getD_prefix _ _ _ (hrc j hj).1, (hrc j hj).2]
  rw [ho]
  have hK' : Ops.claim W 0 0 = UInt64.ofNat claims.length := rfl
  rw [hK', ← hs1l]
  obtain ⟨mid, hmidl, hmid⟩ := claimsW_model words pf claims fc.toList (rp.map (add one ·)) (tk.s.length + 389) s1.length m
    (by simp [hrp]) hm eta hcl claims.length 0 Ops.one Ops.zero
    { tk with s := s1 ++ rp.map (add one ·), ws := tk.ws ++ wsx }
    (by simp; omega)
    (fun i' hi' => by
      show (s1 ++ _).getD _ zero = _
      rw [getD_prefix _ _ _ (by omega), ← hs1, show tk.s.length + 389 + i' = (tk.s ++ m1).length + i' by simp [hm1],
        getD_block])
    (by simp [hrp])
    (fun j hj => by show (s1 ++ _).getD _ zero = _; rw [getD_block])
    (by omega) hK (by simp [hrp]; omega)
  rw [show (UInt64.ofNat 0 : UInt64) = 0 from rfl] at hmid
  rw [hmid]
  refine ⟨m1 ++ fc.toList ++ rp.map (add one ·) ++ mid, wsx, ?_, hwx, ?_⟩
  · simp only [List.length_append, List.length_map, hm1, hfcl, hrp]
    generalize 30000 * claims.length = X at hmidl ⊢
    omega
  simp only [List.append_assoc]
  rw [← hs1]
  simp only [List.append_assoc]
  congr 4
  -- the sums
  unfold wEvalOf
  rw [hFC]
  dsimp only
  conv => rhs; rw [← map_range_getD claims ([], zero)]
  rw [List.foldl_map, List.range_eq_range']
  unfold wAcc
  suffices h : ∀ (L : List Nat) (ae : E × E), L.foldl (fun (ae : E × E) j =>
      (add ae.1 (frobSum fc.toList (rp.map (add one ·)) 0 320 ae.2 ((claims.getD j ([], zero)).1.drop 6) zero),
        mul ae.2 eta)) ae =
      L.foldl (fun (x : E × E) (j : Nat) => match x, claims.getD j ([], zero) with
        | (acc, ep), cl => (add acc (frobEval fc rp (cl.1.drop 6) ep), mul ep eta)) ae by
    rw [h]; rfl
  intro L
  induction L with
  | nil => intro _; simp only [List.foldl_nil]
  | cons j L ih =>
    intro ae
    obtain ⟨a, e⟩ := ae
    rw [List.foldl_cons, List.foldl_cons, ih]
    show L.foldl _ (add a (frobSum fc.toList (rp.map (add one ·)) 0 320 e ((claims.getD j ([], zero)).1.drop 6) zero),
        mul e eta) = L.foldl _ (add a (frobEval fc rp ((claims.getD j ([], zero)).1.drop 6) e), mul e eta)
    rw [frobEval_eq]

#assert_std_axioms frobSum_zero_w frobEval_eq prod_model sqRun_model frobGo_model pushPt_model pushOnePlus_model
  claimsW_model wEvalC_model

end Dsig.Verifier.BinPcsCWEval

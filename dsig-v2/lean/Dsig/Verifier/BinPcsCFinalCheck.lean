import Dsig.Verifier.BinPcsCQuery
import Dsig.Verifier.BinPcsCFinalAt

/-! # The compiled final codeword's check, point form

At the model instance (`instModel`, any `Permutation`):

* `pushExts_model`, `halve_model`: what the proof's values and the kernel `halve` (model `halveM`)
  push;
* `fcSteps_model`: the compiled steps of `final_codeword_at` from a coefficient block push, last,
  the point form `BinPcsCFinalAt.fcAtF` of the block;
* **`finalGo_model`**: the compiled point-form check at the last stage's positions keeps `ok`
  exactly when every fold equals the point form at its position (`fcAtP`), which
  `BinPcsCFinalAt.fcAt_eq` equates with `finalCodeword`'s entry. -/

namespace Dsig.Verifier.BinPcsCFinalCheck

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add ofNat_mul)
open Dsig.Verifier.BinPcsCTwiddle (rowWords gw gw_toNat)
open Dsig.Verifier.BinPcsCFrob (ofNat_val)
open Dsig.Verifier.BinPcsCFinalAt (fcAtF fcAtF_succ)
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.ConcreteSecurity.BinPcsPlan (Row)
open Dsig.Emit.Duplex (Permutation)

/-- The model's final check on the last stage's positions `lq` and folds `lf` against the codeword
`fcw` (`queryPhase`'s last test). -/
abbrev finOf (fcw : Array E) : List Nat → List E → Bool :=
  fun lq lf => (lq.zip lf).all fun x => fcw.getD x.1 zero == x.2

theorem zip_all_range {α β : Type} (p : α × β → Bool) (da : α) (db : β) :
    ∀ (la : List α) (lb : List β), lb.length = la.length →
      (la.zip lb).all p = (List.range' 0 la.length).all fun j => p (la.getD j da, lb.getD j db)
  | [], _, _ => by simp
  | a :: la, [], h => by simp at h
  | a :: la, b :: lb, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.zip_cons_cons, List.all_cons, zip_all_range p da db la lb h, List.length_cons, List.range'_succ,
      List.all_cons, List.range'_eq_map_range, List.range'_eq_map_range, List.all_map, List.all_map]
    simp only [Function.comp_def]
    congr 1
    apply BinPcsCCols.all_congr_mem
    intro x _
    simp [Nat.add_comm 1 x]

/-- The point form at position `pos` (`final_codeword_at`): the low coefficients paired from
round `totalFolds`, plus the high one times the point at round `wordVars`. -/
abbrev fcAtP (tws : Subspaces) (r : Row) (fc : List E) (pos : Nat) : E :=
  add (fcAtF tws (totalFolds r) r.finalVars pos (fun k => fc.getD k zero))
    (mulG (fc.getD (2 ^ r.finalVars) zero) (point tws (totalFolds r + r.finalVars) (pos / 2 ^ r.finalVars)))

section words

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

/-- `pushExts k 0 n` pushes the proof's values `pext k 0, …, pext k (n - 1)`. -/
theorem pushExts_model (k : UInt64) (n : Nat) (tk : Tok) (hn : n < 2 ^ 64) :
    pushExts (H := W) k 0 (UInt64.ofNat n) tk =
      { tk with s := tk.s ++ (List.range n).map fun j => pextM pf k (UInt64.ofNat j) } := by
  rw [acc_loop (fun i n a => pushExts (H := W) k i n a) (fun i a => Ops.push a (Ops.pext (H := W) k i))
    (fun i n a => by rw [pushExts]; rfl) n 0 tk (by simpa using hn)]
  rw [show (0 : UInt64).toNat = 0 from rfl, ← List.range_eq_range']
  exact foldl_push (fun j => pextM pf k (UInt64.ofNat j)) (List.range n) tk

theorem idx2 (src j : Nat) (h : src + 2 * j + 1 < 2 ^ 64) :
    (UInt64.ofNat src + 2 * UInt64.ofNat j).toNat = src + 2 * j ∧
      (UInt64.ofNat src + 2 * UInt64.ofNat j + 1).toNat = src + 2 * j + 1 := by
  rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ofNat_mul, ofNat_add, BinPcsCClimb.ofNat_p1,
    toNat_small (by omega), toNat_small h]
  exact ⟨rfl, rfl⟩

/-- One step of `final_codeword_at` on the entries of `S` from `src`: `m` pairs at the point `g`. -/
abbrev halveL (S : List E) (src m : Nat) (g : GF2_64) : List E :=
  (List.range m).map fun j => add (S.getD (src + 2 * j) zero) (mulG (S.getD (src + 2 * j + 1) zero) g)

/-- **The kernel `halve`** at the point `g`: entries `src + 2j + (0, 1)` paired, `m` of them. -/
theorem halve_model (t : Tok) (src m : Nat) (g : GF2_64) (hb : src + 2 * m < 2 ^ 64) :
    Ops.halve (H := W) t (UInt64.ofNat src) (gw g) (UInt64.ofNat m) =
      { t with s := t.s ++ halveL t.s src m g } := by
  unfold halveL
  show halveM t (UInt64.ofNat src) (gw g) 0 (UInt64.ofNat m) t = _
  rw [acc_loop (fun i n a => halveM t (UInt64.ofNat src) (gw g) i n a)
    (fun i a => { a with s := a.s ++ [add (t.s.getD (UInt64.ofNat src + 2 * i).toNat zero)
      (mulG (t.s.getD (UInt64.ofNat src + 2 * i + 1).toNat zero) (GF2_64.ofNat (gw g).toNat))] })
    (fun i n a => by rw [halveM]; rfl) m 0 t (by simp; omega)]
  rw [show (0 : UInt64).toNat = 0 from rfl, ← List.range_eq_range']
  rw [foldl_push (fun j => add (t.s.getD (UInt64.ofNat src + 2 * UInt64.ofNat j).toNat zero)
      (mulG (t.s.getD (UInt64.ofNat src + 2 * UInt64.ofNat j + 1).toNat zero) (GF2_64.ofNat (gw g).toNat)))]
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  obtain ⟨e1, e2⟩ := idx2 src j (by omega)
  rw [e1, e2, gw_toNat, ofNat_val]

/-- **The compiled steps of `final_codeword_at`** (`fcSteps`): from `2^n` coefficients `v` at
`src`, the steps from round `step` at position `pos` push, last, the point form `fcAtF`. -/
theorem fcSteps_model (d : Nat) (hd : d < 2 ^ 20) (L : List (GF2_64 × List GF2_64)) (hL : ∀ p ∈ L, p.2.length ≤ d)
    (hLn : L.length < 2 ^ 20) (pre X : List UInt64) (hb : pre.length < 2 ^ 40) :
    ∀ (n step pos src : Nat) (t : Tok) (v : Nat → E), t.ws = pre ++ rowWords d L ++ X →
      (∀ k < 2 ^ n, t.s.getD (src + k) zero = v k) → src + 2 ^ n ≤ t.s.length → t.s.length + 2 ^ (n + 1) < 2 ^ 62 →
      step + n < 2 ^ 20 → pos < 2 ^ 64 →
      ∃ mid : List E, mid.length < 2 ^ (n + 1) ∧
        fcSteps (H := W) (UInt64.ofNat pre.length) (UInt64.ofNat d) (UInt64.ofNat L.length) (UInt64.ofNat step)
          (UInt64.ofNat n) (UInt64.ofNat pos) (UInt64.ofNat src) (UInt64.ofNat (2 ^ n)) t =
        { t with s := t.s ++ mid ++ [fcAtF L.toArray step n pos v] }
  | 0, step, pos, src, t, v, _, hv, hsrc, _, _, _ => by
    refine ⟨[], by simp, ?_⟩
    rw [fcSteps]
    simp only [not_lt_zero', ↓reduceDIte]
    rw [m_push, m_get, toNat_small (by omega)]
    have := hv 0 (by decide)
    rw [Nat.add_zero] at this
    show { t with s := t.s ++ [t.s.getD src zero] } = _
    rw [this, List.append_nil]
    rfl
  | n + 1, step, pos, src, t, v, hws, hv, hsrc, hroom, hstep, hpos => by
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    have hn2 : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
    rw [fcSteps]
    simp only [hp, ↓reduceDIte]
    rw [hs, BinPcsCTwiddle.pointC_model words pf claims t d hd L hL hLn pre X hws hb step (by omega) (UInt64.ofNat pos), toNat_small hpos,
      m_len, BinPcsCClimb.shr_ofNat (n := 2 ^ (n + 1)) (by omega), show 2 ^ (n + 1) / 2 = 2 ^ n by omega,
      BinPcsCClimb.shr_ofNat (n := pos) hpos,
      BinPcsCClimb.ofNat_p1, halve_model words pf claims t src (2 ^ n) _ (by omega)]
    generalize hx : point L.toArray step pos = x
    have hw : ∀ k < 2 ^ n, (t.s ++ halveL t.s src (2 ^ n) x).getD (t.s.length + k) zero =
        add (v (2 * k)) (mulG (v (2 * k + 1)) x) := by
      intro k hk
      unfold halveL
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_range hk]
      simp only [Option.map_some, Option.getD_some]
      rw [hv (2 * k) (by omega), show src + 2 * k + 1 = src + (2 * k + 1) by omega, hv (2 * k + 1) (by omega)]
    obtain ⟨mid, hml, hm⟩ := fcSteps_model d hd L hL hLn pre X hb n (step + 1) (pos / 2) t.s.length
      { t with s := t.s ++ halveL t.s src (2 ^ n) x }
      (fun k => add (v (2 * k)) (mulG (v (2 * k + 1)) x)) hws hw (by simp)
      (by simp only [halveL, List.length_append, List.length_map, List.length_range]; omega) (by omega) (by omega)
    rw [hm, fcAtF_succ, hx]
    refine ⟨halveL t.s src (2 ^ n) x ++ mid,
      by simp only [halveL, List.length_append, List.length_map, List.length_range]; omega, ?_⟩
    simp only [List.append_assoc]

end words

section row

variable [Permutation] (ms : MerkleSuite) (r : Row) (pf : Proof) (claims : List (List E × E))

local notation "W" => V (descriptorWords ms r) pf claims

theorem consts_eq (hr : RowOk r) :
    BinPcsC.finalVars W = UInt64.ofNat r.finalVars ∧ BinPcsC.totalFolds W = UInt64.ofNat (totalFolds r) ∧
      BinPcsC.d0 W = UInt64.ofNat (d0 r) ∧ BinPcsC.wordVars W = UInt64.ofNat (totalFolds r + r.finalVars) ∧
      logInvRate W = UInt64.ofNat r.logInvRate := by
  have := hr.bv70; have := hr.fv; have := hr.d0; have := hr.lir
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt64.toNat_inj.1
  · rw [finalVars_model ms r pf claims hr, toNat_small (by omega)]
  · rw [totalFolds_model ms r pf claims hr, toNat_small (by show r.bitVars - 6 - r.finalVars < _; omega)]; rfl
  · rw [d0_model ms r pf claims hr, toNat_small (show d0 r < 2 ^ 64 by show r.bitVars - 6 + r.logInvRate < _; omega)]; rfl
  · rw [wordVars_model ms r pf claims hr, toNat_small (by show r.bitVars - 6 - r.finalVars + r.finalVars < _; omega)]
    show r.bitVars - 6 = r.bitVars - 6 - r.finalVars + r.finalVars; omega
  · rw [logInvRate_model ms r pf claims hr, toNat_small (by omega)]

/-- **The compiled point-form check** (`finalGo`) at the last stage's positions `i, …, i + n - 1`
(words from `pq`) against their folds (scratch indices from `pfi`), the final polynomial's low
coefficients at `cb`: it only pushes, and conjoins with `ok` that every fold equals the point form
`fcAtP` at its position. -/
theorem finalGo_model (hr : RowOk r) (L : List (GF2_64 × List GF2_64)) (hL : ∀ p ∈ L, p.2.length ≤ d0 r)
    (hLn : L.length < 2 ^ 20) (pre X : List UInt64) (hb : pre.length < 2 ^ 40) (cb pq pfi : Nat) (lq : List Nat) (lf : List E) :
    ∀ (n i : Nat) (t : Tok), i + n = lq.length → lq.length < 2 ^ 24 → t.ws = pre ++ rowWords (d0 r) L ++ X →
      (∀ k < 2 ^ r.finalVars, t.s.getD (cb + k) zero = pf.final.getD k zero) → cb + 2 ^ r.finalVars ≤ t.s.length →
      (∀ j < lq.length, t.ws.getD (pq + j) 0 = UInt64.ofNat (lq.getD j 0)) → (∀ x ∈ lq, x < 2 ^ 64) →
      pq + lq.length ≤ t.ws.length →
      (∀ j < lq.length, (t.ws.getD (pfi + j) 0).toNat < t.s.length) →
      (∀ j < lq.length, t.s.getD (t.ws.getD (pfi + j) 0).toNat zero = lf.getD j zero) → pfi + lq.length ≤ t.ws.length →
      t.ws.length < 2 ^ 55 → t.s.length + n * 2 ^ 18 < 2 ^ 62 →
      ∃ s', finalGo (H := W) (UInt64.ofNat pre.length) (UInt64.ofNat L.length) (UInt64.ofNat cb) (UInt64.ofNat pq)
          (UInt64.ofNat pfi) (UInt64.ofNat i) (UInt64.ofNat n) t =
        { t with s := t.s ++ s', ok := t.ok && (List.range' i n).all fun j =>
            decide (fcAtP L.toArray r pf.final (lq.getD j 0) = lf.getD j zero) }
  | 0, i, t, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    refine ⟨[], ?_⟩
    rw [finalGo]
    simp only [not_lt_zero', ↓reduceDIte]
    simp
  | n + 1, i, t, hin, hq24, hws, hcb, hcbl, hpq, hp64, hpql, hfi, hfo, hpfil, hwl, hroom => by
    have hfv16 := hr.fv16; have hd064 := hr.d0; have hbv := hr.bv70; have hfvw := hr.fv
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    obtain ⟨efv, etf, ed0, ewv, -⟩ := consts_eq ms r pf claims hr
    have hi : i < lq.length := by omega
    have hpos : Ops.getW (H := W) t (UInt64.ofNat pq + UInt64.ofNat i) = UInt64.ofNat (lq.getD i 0) := by
      rw [ofNat_add, m_getW, toNat_small (by omega)]; exact hpq i hi
    have hposlt : lq.getD i 0 < 2 ^ 64 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hp64 _ (List.getElem_mem hi)
    rw [finalGo]
    simp only [hp, ↓reduceDIte]
    rw [hs, hpos, efv, etf, ed0, ewv, BinPcsCClimb.shl_ofNat (by omega)]
    have hd0 : d0 r < 2 ^ 20 := by show r.bitVars - 6 + r.logInvRate < _; omega
    obtain ⟨mid, hml, hm⟩ := fcSteps_model (descriptorWords ms r) pf claims (d0 r) hd0 L hL hLn pre X hb r.finalVars
      (totalFolds r) (lq.getD i 0) cb t (fun k => pf.final.getD k zero) hws hcb hcbl
      (by have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show r.finalVars + 1 ≤ 17 by omega); omega)
      (by show r.bitVars - 6 - r.finalVars + r.finalVars < _; omega) hposlt
    rw [hm]
    generalize hF : fcAtF L.toArray (totalFolds r) r.finalVars (lq.getD i 0) (fun k => pf.final.getD k zero) = F at *
    have hlast := BinPcsCAlgebra.get_last' ms r pf claims { t with s := t.s ++ mid ++ [F] } (t.s ++ mid) F rfl
      (by simp only [List.length_append]; have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show r.finalVars + 1 ≤ 17 by omega); omega)
    rw [hlast]
    have hhi : pextM pf 3 (UInt64.ofNat (2 ^ r.finalVars)) = pf.final.getD (2 ^ r.finalVars) zero := by
      simp [pextM, toNat_small (show 2 ^ r.finalVars < 2 ^ 64 from Nat.pow_lt_pow_right (by decide) (by omega))]
    have hpt := BinPcsCTwiddle.pointC_model (descriptorWords ms r) pf claims ({ t with s := t.s ++ mid ++ [F] } : Tok)
      (d0 r) hd0 L hL hLn pre X hws hb (totalFolds r + r.finalVars)
      (by show r.bitVars - 6 - r.finalVars + r.finalVars < _; omega) (UInt64.ofNat (lq.getD i 0) >>> UInt64.ofNat r.finalVars)
    have hshr : (UInt64.ofNat (lq.getD i 0) >>> UInt64.ofNat r.finalVars).toNat = lq.getD i 0 / 2 ^ r.finalVars := by
      rw [UInt64.toNat_shiftRight, toNat_small hposlt, toNat_small (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.shiftRight_eq_div_pow]
    rw [hshr] at hpt
    rw [hpt]
    have hfold : Ops.get (H := W) ({ t with s := t.s ++ mid ++ [F] } : Tok)
        (Ops.getW (H := W) ({ t with s := t.s ++ mid ++ [F] } : Tok) (UInt64.ofNat pfi + UInt64.ofNat i)) = (lf.getD i zero : E) := by
      rw [m_get, m_getW, ofNat_add, toNat_small (by omega)]
      show (t.s ++ mid ++ [F]).getD _ zero = _
      rw [List.append_assoc, BinPcsCClimb.getD_append_left _ _ _ _ (hfi i hi), hfo i hi]
    rw [hfold, BinPcsCClimb.ofNat_p1]
    have hA : ∀ T : Tok, T = { t with s := t.s ++ mid ++ [F] } →
        Ops.assertZero (H := W) T (Ops.add (H := W) (Ops.add (H := W) F (Ops.mulG (Ops.pext (H := W) 3 (UInt64.ofNat (2 ^ r.finalVars)))
          (gw (point L.toArray (totalFolds r + r.finalVars) (lq.getD i 0 / 2 ^ r.finalVars))))) (lf.getD i zero : E)) =
        { t with s := t.s ++ mid ++ [F], ok := t.ok && decide (fcAtP L.toArray r pf.final (lq.getD i 0) = lf.getD i zero) } := by
      intro T hT
      subst hT
      show { t with s := t.s ++ mid ++ [F], ok := t.ok && decide ((add (add F (mulG (pextM pf 3 (UInt64.ofNat (2 ^ r.finalVars)))
        (GF2_64.ofNat (gw (point L.toArray (totalFolds r + r.finalVars) (lq.getD i 0 / 2 ^ r.finalVars))).toNat))) (lf.getD i zero) : E) = zero) } = _
      rw [hhi, gw_toNat, ofNat_val, decide_add_eq_zero, ← hF]
    rw [hA _ rfl]
    obtain ⟨s'', he⟩ := finalGo_model hr L hL hLn pre X hb cb pq pfi lq lf n (i + 1)
      { t with s := t.s ++ mid ++ [F], ok := t.ok && decide (fcAtP L.toArray r pf.final (lq.getD i 0) = lf.getD i zero) }
      (by omega) hq24 hws
      (fun k hk => by
        show (t.s ++ mid ++ [F]).getD _ zero = _
        rw [List.append_assoc, BinPcsCClimb.getD_append_left _ _ _ _ (by omega), hcb k hk])
      (by show _ ≤ (t.s ++ mid ++ [F]).length; simp; omega) hpq hp64 hpql
      (fun j hj => by
        show _ < (t.s ++ mid ++ [F]).length; have := hfi j hj; simp only [List.length_append, List.length_singleton]; omega)
      (fun j hj => by
        show (t.s ++ mid ++ [F]).getD _ zero = _
        rw [List.append_assoc, BinPcsCClimb.getD_append_left _ _ _ _ (hfi j hj), hfo j hj])
      hpfil hwl
      (by
        show (t.s ++ mid ++ [F]).length + _ < _
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show r.finalVars + 1 ≤ 17 by omega)
        simp only [List.length_append, List.length_singleton]
        have h18 : (n + 1) * 2 ^ 18 = n * 2 ^ 18 + 2 ^ 18 := Nat.succ_mul _ _
        omega)
    refine ⟨mid ++ [F] ++ s'', he.trans ?_⟩
    simp only [List.append_assoc, List.range'_succ, List.all_cons, Bool.and_assoc]

/-- The final check's statement on its whole-codeword branch (`fcWhole`: many positions), which
`fcTable_model` and the check of `finalAtGo` discharge (not proved yet). -/
def WholeSpec (pre : List UInt64) : Prop :=
  ∀ (t : Tok) (X : List UInt64) (pq pfi : Nat) (lq : List Nat) (lf : List E),
    t.ws = pre ++ rowWords (d0 r) (twBases (d0 r) (wordVars r + 1)).toList ++ X →
    (∀ i < lq.length, t.ws.getD (pq + i) 0 = UInt64.ofNat (lq.getD i 0)) → (∀ x ∈ lq, x < 2 ^ 64) →
    (∀ x ∈ lq, x < 2 ^ (r.finalVars + r.logInvRate)) → pq + lq.length ≤ t.ws.length →
    (∀ i < lq.length, (t.ws.getD (pfi + i) 0).toNat < t.s.length) →
    (∀ i < lq.length, t.s.getD (t.ws.getD (pfi + i) 0).toNat zero = lf.getD i zero) →
    pfi + lq.length ≤ t.ws.length → lf.length = lq.length → lq.length < 2 ^ 24 →
    t.s.length < 2 ^ 40 → t.ws.length < 2 ^ 55 → fcWhole W (UInt64.ofNat lq.length) = true →
    (finalCheck (H := W) (UInt64.ofNat pre.length) (UInt64.ofNat (twBases (d0 r) (wordVars r + 1)).toList.length)
      (UInt64.ofNat pq) (UInt64.ofNat lq.length) (UInt64.ofNat pfi) t).ok =
      (t.ok && finOf (finalCodeword r (twBases (d0 r) (wordVars r + 1)) pf.final) lq lf)

/-- **The compiled final codeword's check decides as `queryPhase`'s last test** on its point-form
branch, the whole-codeword branch taken as `WholeSpec`: `FinalCheckSpec` at the model's check
against `finalCodeword`, for every row with `RowOk` and every final polynomial of the row's
length (`shapeBad` false). -/
theorem finalCheck_model (hr : RowOk r) (hfin : pf.final.length = 2 ^ r.finalVars + 1) (pre : List UInt64)
    (hpre : pre.length < 2 ^ 40) (hwhole : WholeSpec ms r pf claims pre) :
    BinPcsCQuery.FinalCheckSpec ms r pf claims pre (d0 r) (twBases (d0 r) (wordVars r + 1)).toList
      (finOf (finalCodeword r (twBases (d0 r) (wordVars r + 1)) pf.final)) := by
  intro t X pq pfi lq lf hws hpv hp64 hpd hpq hfi hfo hpfi hfl hq24 hs hw
  by_cases hwh : fcWhole W (UInt64.ofNat lq.length) = true
  · exact hwhole t X pq pfi lq lf hws hpv hp64 hpd hpq hfi hfo hpfi hfl hq24 hs hw hwh
  · obtain ⟨hLl, hL⟩ := BinPcsCFinalAt.twBases_facts r
    generalize hLd : (twBases (d0 r) (wordVars r + 1)).toList = L at *
    have hLa : twBases (d0 r) (wordVars r + 1) = L.toArray := by rw [← hLd, Array.toArray_toList]
    rw [hLa]
    have hfv16 := hr.fv16; have hbv := hr.bv70; have hfvw := hr.fv
    have hwve : wordVars r = r.bitVars - 6 := rfl
    obtain ⟨efv, -, -, -, -⟩ := consts_eq ms r pf claims hr
    unfold finalCheck
    simp only [Bool.not_eq_true] at hwh
    simp only [hwh, Bool.false_eq_true, ↓reduceIte, m_pushW, m_len]
    rw [efv, BinPcsCClimb.shl_ofNat (by omega), pushExts_model (descriptorWords ms r) pf claims 3 (2 ^ r.finalVars) t
      (Nat.pow_lt_pow_right (by decide) (by omega))]
    have hp16 : 2 ^ r.finalVars ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hfv16
    obtain ⟨s', he⟩ := finalGo_model ms r pf claims hr L hL (by omega) pre X hpre t.s.length pq pfi lq lf lq.length 0
      { t with s := t.s ++ (List.range (2 ^ r.finalVars)).map fun j => pextM pf 3 (UInt64.ofNat j) } (by omega) hq24 hws
      (fun k hk => by
        show (t.s ++ _).getD _ zero = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_map, List.getElem?_range hk]
        simp [pextM, Nat.mod_eq_of_lt (show k < 18446744073709551616 by omega)])
      (by simp) hpv hp64 hpq
      (fun j hj => by have := hfi j hj; show _ < (t.s ++ _).length; simp only [List.length_append]; omega)
      (fun j hj => by
        show (t.s ++ _).getD _ zero = _
        rw [BinPcsCClimb.getD_append_left _ _ _ _ (hfi j hj), hfo j hj]) hpfi hw
      (by
        simp only [List.length_append, List.length_map, List.length_range]
        have : lq.length * 2 ^ 18 < 2 ^ 42 := by have := Nat.mul_lt_mul_of_pos_right hq24 (show 0 < 2 ^ 18 by decide); omega
        omega)
    rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl] at he
    rw [he]
    show (t.ok && _) = _
    congr 1
    unfold finOf
    rw [zip_all_range _ 0 zero lq lf hfl]
    apply BinPcsCCols.all_congr_mem
    intro j hj
    rw [List.mem_range'_1] at hj
    have hpj : lq.getD j 0 < 2 ^ (r.finalVars + r.logInvRate) := by
      apply hpd; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    rw [BinPcsCFinalAt.fcAt_eq r hr.lir1 L.toArray pf.final (by omega) _ hpj]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]

end row

#assert_std_axioms zip_all_range pushExts_model idx2 halve_model fcSteps_model consts_eq finalGo_model finalCheck_model

end Dsig.Verifier.BinPcsCFinalCheck

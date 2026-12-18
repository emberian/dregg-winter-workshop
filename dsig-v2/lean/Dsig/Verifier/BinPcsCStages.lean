import Dsig.Verifier.BinPcsCFold

/-! # The compiled folds of a stage's opened fibers are `BinPcsVerify.foldFiber`'s

At the model instance (`BinPcsCModel.instModel`), with the twiddle table `rowWords d L` on the
word list (`BinPcsCTwiddle.twTable_model`):

* `foldsGo_model`: the compiled folds of a stage (`foldsGo`: per fiber its fold, `foldFiberC`,
  then the fold's scratch index pushed on the word list), for fibers `i, …, i + n - 1` whose
  indices `Q` lie on the word list from `qb` and whose symbols `F j` (`2^k` each) lie on the
  scratch list from `fb`, push one word per fiber, the scratch index of
  `foldFiber L.toArray fc Q[j] k step (F j)` (`foldFiberC_model` per fiber). -/

namespace Dsig.Verifier.BinPcsCStages

set_option autoImplicit false

open Dsig.Verifier.BinPcsC
open Dsig.Verifier.BinPcsCModel
open Dsig.Verifier.BinPcsCLoops
open Dsig.Verifier.BinPcsCCols (toNat_small ofNat_add ofNat_mul)
open Dsig.Verifier.BinPcsCTwiddle (rowWords)
open Dsig.Verifier.BinPcsCClimb (getD_append_left)
open Dsig.Spine.BinPcsVerify
open Dsig.BinField Dsig.Piop CommRingOps
open Dsig.Emit.Duplex (Permutation)

theorem mul_succ_le {j m p : Nat} (h : j < m) : j * p + p ≤ m * p := by
  have := Nat.mul_le_mul_right p (show j + 1 ≤ m by omega)
  rw [Nat.succ_mul] at this
  exact this

section model

variable [Permutation] (words : List Nat) (pf : Proof) (claims : List (List E × E))

local notation "W" => V words pf claims

/-- **The compiled folds of a stage's fibers are `foldFiber`'s.** Fibers `i, …, i + n - 1`
(`i + n = |Q|`): fiber `j`'s index is word `qb + j` (`Q[j]`), its `2^k` symbols `F j` are scratch
entries `fb + j 2^k, …`, the fold challenges of the rounds `step, …, step + k - 1` lie at
`c0 + 2 + 2 r`, `c0 + 3 + 2 r`, and the twiddle table `rowWords d L` on the word list. `foldsGo`
pushes at most `2^(k + 1)` entries and one word a fiber; the word of fiber `i + j` is the scratch
index of `foldFiber L.toArray fc Q[i + j] k step (F (i + j))`. The bounds are the code's own
(`k ≤ 16`, `q 2^k < 2^64`) and list lengths below `2^40`; the caller (`stagesC`, `queryStages`)
discharges them from `wordsOk` and `decodeProof`'s bounds. -/
theorem foldsGo_model (d : Nat) (hd : d < 2 ^ 20) (L : List (GF2_64 × List GF2_64))
    (hL : ∀ p ∈ L, p.2.length ≤ d) (hLn : L.length < 2 ^ 20) (pre : List UInt64) (hb : pre.length < 2 ^ 40)
    (c0 k step : Nat) (fc : Array (E × E)) (hk : k ≤ 16)
    (hstep : step + k + 1 < 2 ^ 20) (hc0 : c0 + 3 + 2 * (step + k) < 2 ^ 40)
    (qb fb : Nat) (Q : List Nat) (F : Nat → List E) (hQ : ∀ q ∈ Q, q * 2 ^ k < 2 ^ 64)
    (hF : ∀ j < Q.length, (F j).length = 2 ^ k) (hqb : qb + Q.length < 2 ^ 40)
    (hfb : fb + Q.length * 2 ^ k < 2 ^ 40) :
    ∀ (n i : Nat) (t : Tok) (X : List UInt64), i + n = Q.length →
      t.ws = pre ++ rowWords d L ++ X → qb + Q.length ≤ t.ws.length →
      (∀ j < Q.length, t.ws.getD (qb + j) 0 = UInt64.ofNat (Q.getD j 0)) →
      (∀ j < Q.length, ∀ x < 2 ^ k, t.s.getD (fb + j * 2 ^ k + x) zero = (F j).getD x zero) →
      fb + Q.length * 2 ^ k ≤ t.s.length →
      (∀ r, step ≤ r → r < step + k → c0 + 3 + 2 * r < t.s.length ∧
        t.s.getD (c0 + 2 + 2 * r) zero = (fc.getD r (zero, zero)).1 ∧
        t.s.getD (c0 + 3 + 2 * r) zero = (fc.getD r (zero, zero)).2) →
      t.s.length + n * 2 ^ (k + 1) + 2 ^ (k + 1) < 2 ^ 40 → t.ws.length + n < 2 ^ 40 →
      ∃ s' ws', ws'.length = n ∧ s'.length ≤ n * 2 ^ (k + 1) ∧
        foldsGo (H := W) (UInt64.ofNat c0) (UInt64.ofNat pre.length) (UInt64.ofNat d) (UInt64.ofNat L.length)
          (UInt64.ofNat k) (UInt64.ofNat step) (UInt64.ofNat qb) (UInt64.ofNat fb) (UInt64.ofNat i)
          (UInt64.ofNat n) t = { t with s := t.s ++ s', ws := t.ws ++ ws' } ∧
        ∀ j < n, (t.s ++ s').getD (ws'.getD j 0).toNat zero =
          foldFiber L.toArray fc (Q.getD (i + j) 0) k step (F (i + j)) := by
  intro n
  induction n with
  | zero =>
    intro i t X _ _ _ _ _ _ _ _ _
    refine ⟨[], [], rfl, by simp, ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    rw [foldsGo]
    simp only [not_lt_zero', ↓reduceDIte]
    simp
  | succ n ih =>
    intro i t X hin hws hwq hQw hS hsrc hfc hroom hwl
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    have hi : i < Q.length := by omega
    have hqi : Q.getD i 0 * 2 ^ k < 2 ^ 64 := by
      apply hQ
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    have hik : i * 2 ^ k + 2 ^ k ≤ Q.length * 2 ^ k := mul_succ_le hi
    have hk2 : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hk
    have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
    have hn1 : (n + 1) * 2 ^ (k + 1) = n * 2 ^ (k + 1) + 2 ^ (k + 1) := Nat.succ_mul _ _
    rw [foldsGo]
    simp only [hp, ↓reduceDIte]
    rw [hs]
    have hq : Ops.getW (H := W) t (UInt64.ofNat qb + UInt64.ofNat i) = UInt64.ofNat (Q.getD i 0) := by
      rw [ofNat_add, m_getW, toNat_small (by omega)]
      exact hQw i hi
    have hsrcW : UInt64.ofNat fb + (UInt64.ofNat i <<< UInt64.ofNat k) = UInt64.ofNat (fb + i * 2 ^ k) := by
      rw [BinPcsCMerkle.shl_ofNat' (by omega) (by omega), ofNat_add]
    rw [hq, hsrcW]
    obtain ⟨mid, hml, hmid⟩ := BinPcsCFold.foldFiberC_model words pf claims d hd L hL hLn pre X hb c0 (Q.getD i 0) k
      step fc hk hqi hstep hc0 (fb + i * 2 ^ k) (F i) t hws (hF i hi) (hS i hi) (by omega) (by omega) hfc
    rw [hmid]
    generalize hf : foldFiber L.toArray fc (Q.getD i 0) k step (F i) = f at *
    have hlen1 : Ops.len (H := W) ({ t with s := t.s ++ mid ++ [f] } : Tok) - 1 = UInt64.ofNat (t.s.length + mid.length) := by
      show UInt64.ofNat (t.s ++ mid ++ [f]).length - 1 = _
      rw [show (t.s ++ mid ++ [f]).length = t.s.length + mid.length + 1 by simp; omega]
      exact (toNat_ofNat_succ_pred (by omega)).2
    rw [hlen1, m_pushW, BinPcsCClimb.ofNat_p1 i]
    generalize hw : UInt64.ofNat (t.s.length + mid.length) = w
    have hwN : w.toNat = t.s.length + mid.length := by rw [← hw, toNat_small (by omega)]
    obtain ⟨s', ws', hl1, hl2, heq, hval⟩ := ih (i + 1)
      { ({ t with s := t.s ++ mid ++ [f] } : Tok) with ws := t.ws ++ [w] } (X ++ [w]) (by omega)
      (by show t.ws ++ [w] = _; rw [hws]; simp)
      (by show _ ≤ (t.ws ++ [w]).length; simp; omega)
      (fun j hj => by show (t.ws ++ [w]).getD _ _ = _; rw [getD_append_left _ _ _ _ (by omega), hQw j hj])
      (fun j hj x hx => by
        have := mul_succ_le (p := 2 ^ k) hj
        show (t.s ++ mid ++ [f]).getD _ _ = _
        rw [List.append_assoc, getD_append_left _ _ _ _ (by omega), hS j hj x hx])
      (by show _ ≤ (t.s ++ mid ++ [f]).length; simp; omega)
      (fun r h1 h2 => by
        obtain ⟨h0, ha, hb'⟩ := hfc r h1 h2
        refine ⟨by show _ < (t.s ++ mid ++ [f]).length; simp; omega, ?_, ?_⟩
        · show (t.s ++ mid ++ [f]).getD _ _ = _
          rw [List.append_assoc, getD_append_left _ _ _ _ (by omega), ha]
        · show (t.s ++ mid ++ [f]).getD _ _ = _
          rw [List.append_assoc, getD_append_left _ _ _ _ (by omega), hb'])
      (by show (t.s ++ mid ++ [f]).length + _ + _ < _; simp; omega)
      (by show (t.ws ++ [w]).length + _ < _; simp; omega)
    rw [heq]
    refine ⟨mid ++ [f] ++ s', w :: ws', by simp [hl1], by simp; omega, by simp [List.append_assoc], ?_⟩
    intro j hj
    rcases j with _ | j
    · show (t.s ++ (mid ++ [f] ++ s')).getD w.toNat zero = _
      rw [hwN, Nat.add_zero, ← hf, ← List.append_assoc, ← List.append_assoc, getD_append_left _ _ _ _ (by simp)]
      simp
    · have := hval j (by omega)
      show (t.s ++ (mid ++ [f] ++ s')).getD (ws'.getD j 0).toNat zero = _
      rw [show i + (j + 1) = i + 1 + j by omega, ← this]
      simp [List.append_assoc]

/-- **The next stage's fiber indices** (`rebuildGo`'s `dedupSorted (prev.map (· >>> k))`): with the
previous stage's indices `P` on the word list of `t0` from `pre.length`, the compiled `nextQGo` from
index `i` pushes the shifted indices of `P.drop i` without adjacent repeats. -/
theorem nextQGo_model (t0 : Tok) (pre P X : List UInt64) (hws : t0.ws = pre ++ P ++ X) (k : Nat) (hk : k < 64)
    (hl : pre.length + P.length < 2 ^ 40) :
    ∀ (n i : Nat) (tk : Tok), i + n = P.length →
      nextQGo (H := W) t0 (UInt64.ofNat pre.length) (UInt64.ofNat P.length) (UInt64.ofNat k) (UInt64.ofNat i)
          (UInt64.ofNat n) tk =
        { tk with ws := tk.ws ++ (dedupSorted ((P.drop i).map fun p => p.toNat >>> k)).map UInt64.ofNat } := by
  have hget : ∀ j (hj : j < P.length), Ops.getW (H := W) t0 (UInt64.ofNat pre.length + UInt64.ofNat j) = P[j] := by
    intro j hj
    rw [ofNat_add, m_getW, toNat_small (by omega), hws, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hj,
      List.getElem?_eq_getElem hj]
    rfl
  have hshr : ∀ x : UInt64, x >>> UInt64.ofNat k = UInt64.ofNat (x.toNat >>> k) := by
    intro x
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_shiftRight, toNat_small (by omega), Nat.mod_eq_of_lt hk,
      toNat_small (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.toNat_lt)]
  have hsmall : ∀ x : UInt64, x.toNat >>> k < 2 ^ 64 := fun x => Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.toNat_lt
  intro n
  induction n with
  | zero =>
    intro i tk hin
    rw [nextQGo]
    simp only [not_lt_zero', ↓reduceDIte]
    rw [show i = P.length by omega, List.drop_length]
    simp [dedupSorted]
  | succ n ih =>
    intro i tk hin
    obtain ⟨hp, hs⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    have hi : i < P.length := by omega
    rw [nextQGo]
    simp only [hp, ↓reduceDIte]
    rw [hs, BinPcsCClimb.ofNat_p1 i, hget i hi, hshr, List.drop_eq_getElem_cons hi, List.map_cons]
    by_cases hlast : i + 1 < P.length
    · have hc : (UInt64.ofNat (i + 1) < UInt64.ofNat P.length) = True := by
        apply propext; rw [UInt64.lt_iff_toNat_lt, toNat_small (by omega), toNat_small (by omega)]; simp [hlast]
      rw [show UInt64.ofNat pre.length + UInt64.ofNat i + 1 = UInt64.ofNat pre.length + UInt64.ofNat (i + 1) by
        rw [ofNat_add, ofNat_add, BinPcsCClimb.ofNat_p1, Nat.add_assoc], hget (i + 1) hlast, hshr,
        List.drop_eq_getElem_cons hlast, List.map_cons]
      rw [ih (i + 1) _ (by omega), List.drop_eq_getElem_cons hlast, List.map_cons]
      simp only [hc, decide_true, Bool.true_and, dedupSorted]
      by_cases he : P[i + 1].toNat >>> k = P[i].toNat >>> k
      · have hbe : (UInt64.ofNat (P[i + 1].toNat >>> k) == UInt64.ofNat (P[i].toNat >>> k)) = true := by
          rw [he]; exact beq_self_eq_true _
        have hbe' : (P[i].toNat >>> k == P[i + 1].toNat >>> k) = true := by rw [he]; exact beq_self_eq_true _
        simp only [hbe, ↓reduceIte, hbe']
      · have hbe : (UInt64.ofNat (P[i + 1].toNat >>> k) == UInt64.ofNat (P[i].toNat >>> k)) = false := by
          rw [beq_eq_false_iff_ne]
          intro h
          apply he
          have := congrArg UInt64.toNat h
          rwa [toNat_small (hsmall _), toNat_small (hsmall _)] at this
        have hbe' : (P[i].toNat >>> k == P[i + 1].toNat >>> k) = false := by
          rw [beq_eq_false_iff_ne]; exact fun h => he h.symm
        simp only [hbe, Bool.false_eq_true, ↓reduceIte, hbe', m_pushW]
        simp [List.append_assoc]
    · have hn : n = 0 := by omega
      subst hn
      have hc : (UInt64.ofNat (i + 1) < UInt64.ofNat P.length) = False := by
        apply propext; rw [UInt64.lt_iff_toNat_lt, toNat_small (by omega), toNat_small (by omega)]; simp; omega
      rw [ih (i + 1) _ (by omega), show i + 1 = P.length by omega, List.drop_length]
      simp only [decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, m_pushW, List.map_nil, dedupSorted]
      simp [hshr]

end model

#assert_std_axioms mul_succ_le foldsGo_model nextQGo_model

end Dsig.Verifier.BinPcsCStages

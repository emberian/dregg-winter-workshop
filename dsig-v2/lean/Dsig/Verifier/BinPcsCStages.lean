import Dsig.Verifier.BinPcsCFold

/-! # The compiled folds of a stage's opened fibers are `BinPcsVerify.foldFiber`'s

At the model instance (`BinPcsCModel.instModel`), with the twiddle table `rowWords d L` on the
word list (`BinPcsCTwiddle.twTable_model`):

* `foldsGo_model`: the compiled folds of a stage (`foldsGo`: per fiber its fold, `foldFiberC`,
  then the fold's scratch index pushed on the word list), for fibers `i, …, i + n - 1` whose
  indices `Q` lie on the word list from `qb` and whose symbols `F j` (`2^k` each) lie on the
  scratch list from `fb`, push one word per fiber, the scratch index of
  `foldFiber L.toArray fc Q[j] k step (F j)` (`foldFiberC_model` per fiber).
* `nextQGo_model`: the next stage's fiber indices are `dedupSorted (prev.map (· >>> k))`.
* `skipLt_model`: the cursor into the previous stage's positions is `dropWhile (· < p)`'s.
* `fillGo_model`: a stage's symbols (`fillGo`) are `fill` of its flat positions (`flatPos`), the
  previous stage's positions with their folds, and the opening's extension symbols. -/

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

/-! ## A stage's flat positions and `fill` -/

/-- The flat positions of the fibers `Q` (`2^k` each), as `rebuildGo` lists them. -/
def flatPos (Q : List Nat) (k : Nat) : List Nat := Q.flatMap fun q => (List.range (2 ^ k)).map (q * 2 ^ k + ·)

theorem flatPos_cons (q : Nat) (Q : List Nat) (k : Nat) :
    flatPos (q :: Q) k = (List.range (2 ^ k)).map (q * 2 ^ k + ·) ++ flatPos Q k := by
  simp [flatPos]

theorem flatPos_length (k : Nat) : ∀ Q : List Nat, (flatPos Q k).length = Q.length * 2 ^ k
  | [] => by simp [flatPos]
  | q :: Q => by
    rw [flatPos_cons, List.length_append, flatPos_length k Q, List.length_map, List.length_range,
      List.length_cons, Nat.succ_mul]
    omega

theorem flatPos_getD (k : Nat) : ∀ (Q : List Nat) (x : Nat), x < Q.length * 2 ^ k →
    (flatPos Q k).getD x 0 = Q.getD (x / 2 ^ k) 0 * 2 ^ k + x % 2 ^ k
  | [], x, h => by simp at h
  | q :: Q, x, h => by
    have hk := Nat.two_pow_pos k
    rw [flatPos_cons, List.getD_eq_getElem?_getD]
    by_cases hx : x < 2 ^ k
    · rw [List.getElem?_append_left (by simpa using hx)]
      simp [Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, hx]
    · obtain ⟨y, rfl⟩ : ∃ y, x = y + 2 ^ k := ⟨x - 2 ^ k, by omega⟩
      rw [List.getElem?_append_right (by simp), ← List.getD_eq_getElem?_getD]
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
      simp only [List.length_cons, Nat.succ_mul] at h
      rw [flatPos_getD k Q y (by omega), Nat.add_div_right _ hk, Nat.add_mod_right]
      simp

/-- `fill`'s step at a position the previous stage folded. -/
theorem fill_hit (p : Nat) (ps : List Nat) (known r : List (Nat × E)) (sent : List E) (f : E)
    (h : known.dropWhile (fun e => decide (e.1 < p)) = (p, f) :: r) :
    fill (p :: ps) known sent = f :: fill ps ((p, f) :: r) sent := by
  rw [fill]; simp only [h, beq_self_eq_true, ↓reduceIte]

/-- `fill`'s step at a position the previous stage did not fold. -/
theorem fill_miss (p : Nat) (ps : List Nat) (known : List (Nat × E)) (sent : List E)
    (h : ∀ q f r, known.dropWhile (fun e => decide (e.1 < p)) = (q, f) :: r → q ≠ p) :
    fill (p :: ps) known sent =
      sent.headD zero :: fill ps (known.dropWhile (fun e => decide (e.1 < p))) sent.tail := by
  rw [fill]
  cases hk : known.dropWhile (fun e => decide (e.1 < p)) with
  | nil => rfl
  | cons e r =>
    have hne := h e.1 e.2 r hk
    simp only [hk] at hne ⊢
    have : (e.1 == p) = false := by rw [beq_eq_false_iff_ne]; exact hne
    simp only [this, Bool.false_eq_true, ↓reduceIte]

theorem shr_ofNat_k {x k : Nat} (hx : x < 2 ^ 64) (hk : k < 64) :
    UInt64.ofNat x >>> UInt64.ofNat k = UInt64.ofNat (x / 2 ^ k) := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_shiftRight, toNat_small hx, toNat_small (by omega), Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow, toNat_small (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]

theorem and_mask_ofNat {x k : Nat} (hx : x < 2 ^ 64) (hk : k < 64) :
    UInt64.ofNat x &&& UInt64.ofNat (2 ^ k - 1) = UInt64.ofNat (x % 2 ^ k) := by
  have h2 : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_and, toNat_small hx, toNat_small (by omega), Nat.and_two_pow_sub_one_eq_mod,
    toNat_small (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) h2)]

theorem getD_at {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem headD_drop {α : Type} (l : List α) (j : Nat) (d : α) : (l.drop j).headD d = l.getD j d := by
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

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
    (hF : ∀ j < Q.length, (F j).length = 2 ^ k) (hqb : qb + Q.length < 2 ^ 56)
    (hfb : fb + Q.length * 2 ^ k < 2 ^ 40) :
    ∀ (n i : Nat) (t : Tok) (X : List UInt64), i + n = Q.length →
      t.ws = pre ++ rowWords d L ++ X → qb + Q.length ≤ t.ws.length →
      (∀ j < Q.length, t.ws.getD (qb + j) 0 = UInt64.ofNat (Q.getD j 0)) →
      (∀ j < Q.length, ∀ x < 2 ^ k, t.s.getD (fb + j * 2 ^ k + x) zero = (F j).getD x zero) →
      fb + Q.length * 2 ^ k ≤ t.s.length →
      (∀ r, step ≤ r → r < step + k → c0 + 3 + 2 * r < t.s.length ∧
        t.s.getD (c0 + 2 + 2 * r) zero = (fc.getD r (zero, zero)).1 ∧
        t.s.getD (c0 + 3 + 2 * r) zero = (fc.getD r (zero, zero)).2) →
      t.s.length + n * 2 ^ (k + 1) + 2 ^ (k + 1) < 2 ^ 40 → t.ws.length + n < 2 ^ 56 →
      ∃ s' ws', ws'.length = n ∧ s'.length ≤ n * 2 ^ (k + 1) ∧
        foldsGo (H := W) (UInt64.ofNat c0) (UInt64.ofNat pre.length) (UInt64.ofNat d) (UInt64.ofNat L.length)
          (UInt64.ofNat k) (UInt64.ofNat step) (UInt64.ofNat qb) (UInt64.ofNat fb) (UInt64.ofNat i)
          (UInt64.ofNat n) t = { t with s := t.s ++ s', ws := t.ws ++ ws' } ∧
        ∀ j < n, (ws'.getD j 0).toNat < t.s.length + s'.length ∧ (t.s ++ s').getD (ws'.getD j 0).toNat zero =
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
    · refine ⟨by show w.toNat < _; rw [hwN]; simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      show (t.s ++ (mid ++ [f] ++ s')).getD w.toNat zero = _
      rw [hwN, Nat.add_zero, ← hf, ← List.append_assoc, ← List.append_assoc, getD_append_left _ _ _ _ (by simp)]
      simp
    · obtain ⟨hlt, this⟩ := hval j (by omega)
      refine ⟨by show (ws'.getD j 0).toNat < _; simp at hlt ⊢; omega, ?_⟩
      show (t.s ++ (mid ++ [f] ++ s')).getD (ws'.getD j 0).toNat zero = _
      rw [show i + (j + 1) = i + 1 + j by omega, ← this]
      simp [List.append_assoc]

/-- **The next stage's fiber indices** (`rebuildGo`'s `dedupSorted (prev.map (· >>> k))`): with the
previous stage's indices `P` on the word list of `t0` from `pre.length`, the compiled `nextQGo` from
index `i` pushes the shifted indices of `P.drop i` without adjacent repeats. -/
theorem nextQGo_model (t0 : Tok) (pre P X : List UInt64) (hws : t0.ws = pre ++ P ++ X) (k : Nat) (hk : k < 64)
    (hl : pre.length + P.length < 2 ^ 56) :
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

theorem m_pext_ext (s j : Nat) (hs : 1 ≤ s) (hs64 : s + 4 < 2 ^ 64) (hj : j < 2 ^ 64) :
    Ops.pext (H := W) (4 + UInt64.ofNat s) (UInt64.ofNat j) = (pf.openings.getD s default).ext.getD j zero := by
  have h4 : (4 : UInt64) + UInt64.ofNat s = UInt64.ofNat (s + 4) := by
    rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, ofNat_add, Nat.add_comm]
  have hn : ∀ m : Nat, m ≤ 4 → UInt64.ofNat (s + 4) ≠ UInt64.ofNat m := by
    intro m hm e
    have := congrArg UInt64.toNat e
    rw [toNat_small hs64, toNat_small (by omega)] at this
    omega
  rw [h4]
  show pextM pf _ _ = _
  unfold pextM
  have h0 : UInt64.ofNat (s + 4) ≠ 0 := hn 0 (by decide)
  have h1 : UInt64.ofNat (s + 4) ≠ 1 := hn 1 (by decide)
  have h2 : UInt64.ofNat (s + 4) ≠ 2 := hn 2 (by decide)
  have h3 : UInt64.ofNat (s + 4) ≠ 3 := hn 3 (by decide)
  have h4' : UInt64.ofNat (s + 4) ≠ 4 := hn 4 (by decide)
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4', toNat_small hs64, toNat_small hj, Nat.add_sub_cancel]

/-- **The cursor into the previous stage's positions** (`skipLt`) is `dropWhile (· < p)`'s: from
cursor `c` it stops at `c'`, and the known pairs from `c` with those below `p` dropped are the
known pairs from `c'`. -/
theorem skipLt_model (t0 : Tok) (pq : Nat) (prev : List Nat) (folds : List E)
    (hprev : ∀ i < prev.length, t0.ws.getD (pq + i) 0 = UInt64.ofNat (prev.getD i 0))
    (hpv : ∀ x ∈ prev, x < 2 ^ 64) (hb : pq + prev.length < 2 ^ 64) (hlen : folds.length = prev.length)
    (p : Nat) (hp : p < 2 ^ 64) :
    ∀ (m c : Nat), c + m = prev.length →
      ∃ c', c ≤ c' ∧ c' ≤ prev.length ∧
        skipLt (H := W) t0 (UInt64.ofNat pq) (UInt64.ofNat prev.length) (UInt64.ofNat p) (UInt64.ofNat c) =
          UInt64.ofNat c' ∧
        ((prev.zip folds).drop c).dropWhile (fun e => decide (e.1 < p)) = (prev.zip folds).drop c'
  | 0, c, h => by
    refine ⟨c, Nat.le_refl _, by omega, ?_, ?_⟩
    · have : ¬ UInt64.ofNat c < UInt64.ofNat prev.length := by
        rw [BinPcsCClimb.lt_ofNat (by omega) (by omega)]; omega
      rw [skipLt]; simp only [this, ↓reduceDIte]
    · rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | m + 1, c, h => by
    have hc : c < prev.length := by omega
    have hz : c < (prev.zip folds).length := by simp; omega
    have hlt : UInt64.ofNat c < UInt64.ofNat prev.length := (BinPcsCClimb.lt_ofNat (by omega) (by omega)).2 hc
    have hpc : prev.getD c 0 < 2 ^ 64 := hpv _ (by rw [getD_at _ _ _ hc]; exact List.getElem_mem hc)
    have hget : Ops.getW (H := W) t0 (UInt64.ofNat pq + UInt64.ofNat c) = UInt64.ofNat (prev.getD c 0) := by
      rw [ofNat_add, m_getW, toNat_small (by omega)]; exact hprev c hc
    have hfst : ((prev.zip folds)[c]'hz).1 = prev.getD c 0 := by
      rw [List.getElem_zip, getD_at _ _ _ hc]
    rw [skipLt]
    simp only [hlt, ↓reduceDIte, hget]
    by_cases hlp : prev.getD c 0 < p
    · obtain ⟨c', h1, h2, h3, h4⟩ := skipLt_model t0 pq prev folds hprev hpv hb hlen p hp m (c + 1) (by omega)
      have : UInt64.ofNat (prev.getD c 0) < UInt64.ofNat p := (BinPcsCClimb.lt_ofNat hpc hp).2 hlp
      simp only [this, ↓reduceIte]
      rw [BinPcsCClimb.ofNat_p1, h3]
      refine ⟨c', by omega, h2, rfl, ?_⟩
      rw [List.drop_eq_getElem_cons hz, List.dropWhile_cons_of_pos (by rw [hfst]; simpa using hlp), h4]
    · have : ¬ UInt64.ofNat (prev.getD c 0) < UInt64.ofNat p := fun h' => hlp ((BinPcsCClimb.lt_ofNat hpc hp).1 h')
      simp only [this, ↓reduceIte]
      refine ⟨c, Nat.le_refl _, by omega, rfl, ?_⟩
      rw [List.drop_eq_getElem_cons hz, List.dropWhile_cons_of_neg (by rw [hfst]; simpa using hlp)]

/-- **A stage's symbols** (`fillGo`) are `fill`'s, from flat position `x`, known-pair cursor `c` and
sent-symbol cursor `j`: fiber indices `Q` on the word list from `qb`, the previous stage's positions
`prev` from `pq`, their folds `folds` at the scratch indices from `pfi`; the bounds are the code's
own (`k < 64`, positions below `2^64`), discharged by the caller (`stagesC`) from `wordsOk` and
`decodeProof`'s bounds. -/
theorem fillGo_go (t0 : Tok) (s k qb pq pfi : Nat) (Q prev : List Nat) (folds : List E)
    (hs : 1 ≤ s) (hs64 : s + 4 < 2 ^ 64) (hk : k < 64)
    (hQ : ∀ i < Q.length, t0.ws.getD (qb + i) 0 = UInt64.ofNat (Q.getD i 0))
    (hQb : ∀ q ∈ Q, (q + 1) * 2 ^ k ≤ 2 ^ 64) (hqb : qb + Q.length < 2 ^ 64) (hn : Q.length * 2 ^ k < 2 ^ 64)
    (hprev : ∀ i < prev.length, t0.ws.getD (pq + i) 0 = UInt64.ofNat (prev.getD i 0))
    (hpv : ∀ x ∈ prev, x < 2 ^ 64) (hpq : pq + prev.length < 2 ^ 64)
    (hfi : ∀ i < prev.length, t0.s.getD (t0.ws.getD (pfi + i) 0).toNat zero = folds.getD i zero)
    (hpfi : pfi + prev.length < 2 ^ 64) (hlen : folds.length = prev.length) :
    ∀ (n x c j : Nat) (tk : Tok), x + n = Q.length * 2 ^ k → c ≤ prev.length → j ≤ x →
      fillGo (H := W) t0 (UInt64.ofNat s) (UInt64.ofNat qb) (UInt64.ofNat k) (UInt64.ofNat pq)
          (UInt64.ofNat prev.length) (UInt64.ofNat pfi) (UInt64.ofNat x) (UInt64.ofNat n) (UInt64.ofNat c)
          (UInt64.ofNat j) tk =
        { tk with s := tk.s ++ fill ((flatPos Q k).drop x) ((prev.zip folds).drop c) ((pf.openings.getD s default).ext.drop j) } := by
  intro n
  induction n with
  | zero =>
    intro x c j tk hx _ _
    rw [fillGo]
    simp only [not_lt_zero', ↓reduceDIte]
    rw [List.drop_eq_nil_of_le (by rw [flatPos_length]; omega)]
    simp [fill]
  | succ n ih =>
    intro x c j tk hx hc hj
    obtain ⟨hp, hsub⟩ := toNat_ofNat_succ_pred (n := n) (by omega)
    have hk2 := Nat.two_pow_pos k
    have hxP : x < (flatPos Q k).length := by rw [flatPos_length]; omega
    have hxq : x / 2 ^ k < Q.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hqmem : Q.getD (x / 2 ^ k) 0 ∈ Q := by rw [getD_at _ _ _ hxq]; exact List.getElem_mem hxq
    have hqk := hQb _ hqmem
    rw [Nat.add_mul, Nat.one_mul] at hqk
    have hpos := flatPos_getD k Q x (by omega)
    have hmod := Nat.mod_lt x hk2
    have hpx : (flatPos Q k).getD x 0 < 2 ^ 64 := by rw [hpos]; omega
    have hP : (Ops.getW (H := W) t0 (UInt64.ofNat qb + (UInt64.ofNat x >>> UInt64.ofNat k)) <<< UInt64.ofNat k) +
        (UInt64.ofNat x &&& (((1 : UInt64) <<< UInt64.ofNat k) - 1)) = UInt64.ofNat ((flatPos Q k).getD x 0) := by
      rw [shr_ofNat_k (by omega) hk, ofNat_add, m_getW, toNat_small (by omega), hQ _ hxq,
        BinPcsCMerkle.shl_ofNat' hk (by omega), BinPcsCClimb.shl_ofNat hk,
        BinPcsCFold.sub1_ofNat Nat.one_le_two_pow (Nat.pow_lt_pow_right (by decide) hk),
        and_mask_ofNat (by omega) hk, ofNat_add, hpos]
    rw [fillGo]
    simp only [hp, ↓reduceDIte]
    rw [hP]
    obtain ⟨c', hc1, hc2, hsk, hdw⟩ := skipLt_model words pf claims t0 pq prev folds hprev hpv hpq hlen _ hpx
      (prev.length - c) c (by omega)
    rw [hsk, hsub, BinPcsCClimb.ofNat_p1 x]
    rw [List.drop_eq_getElem_cons hxP, ← getD_at _ _ 0 hxP]
    by_cases hlt : c' < prev.length
    · have hz : c' < (prev.zip folds).length := by simp; omega
      have hlt' : UInt64.ofNat c' < UInt64.ofNat prev.length := (BinPcsCClimb.lt_ofNat (by omega) (by omega)).2 hlt
      have hpc : prev.getD c' 0 < 2 ^ 64 := hpv _ (by rw [getD_at _ _ _ hlt]; exact List.getElem_mem hlt)
      have hgw : Ops.getW (H := W) t0 (UInt64.ofNat pq + UInt64.ofNat c') = UInt64.ofNat (prev.getD c' 0) := by
        rw [ofNat_add, m_getW, toNat_small (by omega)]; exact hprev c' hlt
      have hcons : (prev.zip folds).drop c' = (prev.getD c' 0, folds.getD c' zero) :: (prev.zip folds).drop (c' + 1) := by
        rw [List.drop_eq_getElem_cons hz, List.getElem_zip, getD_at _ _ _ hlt,
          getD_at _ _ _ (by omega)]
      rw [hgw, BinPcsCClimb.beq_ofNat hpc hpx]
      simp only [hlt', decide_true, Bool.true_and]
      by_cases heq : prev.getD c' 0 = (flatPos Q k).getD x 0
      · simp only [heq, beq_self_eq_true, ↓reduceIte]
        rw [m_push, m_getW, m_get, ofNat_add, toNat_small (by omega), hfi c' hlt,
          ih (x + 1) c' j _ (by omega) hc2 (by omega),
          fill_hit _ _ _ _ _ _ (by rw [hdw, hcons, heq])]
        rw [← heq, ← hcons]
        simp
      · have hne : ((prev.getD c' 0) == (flatPos Q k).getD x 0) = false := by rw [beq_eq_false_iff_ne]; exact heq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [m_push, m_pext_ext words pf claims s j hs hs64 (by omega), BinPcsCClimb.ofNat_p1 j, ih (x + 1) c' (j + 1) _ (by omega) hc2 (by omega),
          fill_miss _ _ _ _ (fun q f r h => by rw [hdw, hcons] at h; injection h with h1; injection h1 with h1; rw [← h1]; exact heq),
          hdw, headD_drop, List.tail_drop]
        simp
    · have hce : c' = prev.length := by omega
      have hlt' : ¬ UInt64.ofNat c' < UInt64.ofNat prev.length := by
        rw [BinPcsCClimb.lt_ofNat (by omega) (by omega)]; omega
      have hnil : (prev.zip folds).drop c' = [] := List.drop_eq_nil_of_le (by simp; omega)
      simp only [hlt', decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [m_push, m_pext_ext words pf claims s j hs hs64 (by omega), BinPcsCClimb.ofNat_p1 j, ih (x + 1) c' (j + 1) _ (by omega) hc2 (by omega),
        fill_miss _ _ _ _ (fun q f r h => by rw [hdw, hnil] at h; cases h),
        hdw, headD_drop, List.tail_drop]
      simp

/-- **A stage's symbols are `fill`'s** (`rebuildGo`'s `fibers`): from the first flat position with
both cursors at `0`, `fillGo` pushes `fill` of the fibers' flat positions, the previous stage's
positions paired with their folds, and opening `s`'s extension symbols. Hypotheses as in
`fillGo_go`. -/
theorem fillGo_model (t0 : Tok) (s k qb pq pfi : Nat) (Q prev : List Nat) (folds : List E)
    (hs : 1 ≤ s) (hs64 : s + 4 < 2 ^ 64) (hk : k < 64)
    (hQ : ∀ i < Q.length, t0.ws.getD (qb + i) 0 = UInt64.ofNat (Q.getD i 0))
    (hQb : ∀ q ∈ Q, (q + 1) * 2 ^ k ≤ 2 ^ 64) (hqb : qb + Q.length < 2 ^ 64) (hn : Q.length * 2 ^ k < 2 ^ 64)
    (hprev : ∀ i < prev.length, t0.ws.getD (pq + i) 0 = UInt64.ofNat (prev.getD i 0))
    (hpv : ∀ x ∈ prev, x < 2 ^ 64) (hpq : pq + prev.length < 2 ^ 64)
    (hfi : ∀ i < prev.length, t0.s.getD (t0.ws.getD (pfi + i) 0).toNat zero = folds.getD i zero)
    (hpfi : pfi + prev.length < 2 ^ 64) (hlen : folds.length = prev.length) (tk : Tok) :
    fillGo (H := W) t0 (UInt64.ofNat s) (UInt64.ofNat qb) (UInt64.ofNat k) (UInt64.ofNat pq)
        (UInt64.ofNat prev.length) (UInt64.ofNat pfi) 0 (UInt64.ofNat (Q.length * 2 ^ k)) 0 0 tk =
      { tk with s := tk.s ++ fill (Q.flatMap fun q => (List.range (2 ^ k)).map (q * 2 ^ k + ·)) (prev.zip folds) (pf.openings.getD s default).ext } := by
  rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl,
    fillGo_go words pf claims t0 s k qb pq pfi Q prev folds hs hs64 hk hQ hQb hqb hn hprev hpv hpq hfi hpfi hlen
      (Q.length * 2 ^ k) 0 0 0 tk (by omega) (Nat.zero_le _) (Nat.le_refl 0)]
  simp [flatPos]

end model

#assert_std_axioms mul_succ_le foldsGo_model nextQGo_model flatPos_getD fill_hit fill_miss skipLt_model fillGo_go fillGo_model

end Dsig.Verifier.BinPcsCStages

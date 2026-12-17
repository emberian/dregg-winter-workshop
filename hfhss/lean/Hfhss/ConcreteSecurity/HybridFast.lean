import Hfhss.ConcreteSecurity.Hybrid
import Hfhss.ConcreteSecurity.Log2Table

/-!
# An evaluation order for the hybrid check (`ConcreteSecurity/HybridFast.lean`)

The kernel evaluates `hybridOK` by substitution, so a shared subterm (the logarithms of the
parameters, `ivW β`, the band bounds `rhoLo`) is recomputed at every use. `hybridOKFast` computes the
same Boolean with those values forced to literals once: `forceNat n k` is `k n` (`forceNat_eq`), but
its evaluation reduces `n` first. `hybridOKFast_eq` proves `hybridOKFast = hybridOK`, so
`hybrid_cost_ge_fast` has the same conclusion as `hybrid_cost_ge`. The scans over block sizes read
`Iv.log2 β` from `log2LoTab` (`ivLog2Range`), so a declaration evaluates no logarithm of a block size.
-/

namespace Hfhss.ConcreteSecurity

/-- `k n`, evaluating `n` to a literal first. -/
def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

def forceInt {α : Type} (z : Int) (k : Int → α) : α :=
  match z with
  | .ofNat n => forceNat n fun n' => k (.ofNat n')
  | .negSucc n => forceNat n fun n' => k (.negSucc n')

theorem forceInt_eq {α : Type} (z : Int) (k : Int → α) : forceInt z k = k z := by
  cases z <;> simp [forceInt, forceNat_eq]

def forceIv {α : Type} (i : Iv) (k : Iv → α) : α :=
  forceInt i.lo fun lo => forceInt i.hi fun hi => k ⟨lo, hi⟩

theorem forceIv_eq {α : Type} (i : Iv) (k : Iv → α) : forceIv i k = k i := by
  simp [forceIv, forceInt_eq]

def forceIvList {α : Type} : List Iv → (List Iv → α) → α
  | [], k => k []
  | i :: l, k => forceIv i fun i' => forceIvList l fun l' => k (i' :: l')

theorem forceIvList_eq {α : Type} : ∀ (l : List Iv) (k : List Iv → α), forceIvList l k = k l
  | [], _ => rfl
  | i :: l, k => by simp [forceIvList, forceIv_eq, forceIvList_eq l]

def forcePairs {α : Type} : List (Nat × Int) → (List (Nat × Int) → α) → α
  | [], k => k []
  | (n, z) :: l, k => forceInt z fun z' => forcePairs l fun l' => k ((n, z') :: l')

theorem forcePairs_eq {α : Type} : ∀ (l : List (Nat × Int)) (k : List (Nat × Int) → α), forcePairs l k = k l
  | [], _ => rfl
  | (n, z) :: l, k => by simp [forcePairs, forceInt_eq, forcePairs_eq l]

/-- The parameter logarithms a block-size check reads. -/
structure Atoms where
  lq : Iv
  ls : Iv
  lE : Iv
  eLo : Int

def atomsOf (P : LweParams) : Atoms := ⟨ivLogQ P, ivLogVarS P, ivLogVarE P, ivLogE.lo⟩

def forceAtoms {α : Type} (a : Atoms) (k : Atoms → α) : α :=
  forceIv a.lq fun lq => forceIv a.ls fun ls => forceIv a.lE fun lE => forceInt a.eLo fun e =>
    k ⟨lq, ls, lE, e⟩

theorem forceAtoms_eq {α : Type} (a : Atoms) (k : Atoms → α) : forceAtoms a k = k a := by
  simp [forceAtoms, forceIv_eq, forceInt_eq]

/-- `ivW s, ivW (s+1), …` (`k` entries). -/
def wTable : Nat → Nat → List Iv
  | _, 0 => []
  | s, k + 1 => ivW s :: wTable (s + 1) k

def allTab (f : Nat → Iv → Bool) : Nat → List Iv → Bool
  | _, [] => true
  | s, i :: l => forceNat s fun s' => f s' i && allTab f (s' + 1) l

theorem allTab_wTable (f : Nat → Iv → Bool) : ∀ (k s : Nat),
    allTab f s (wTable s k) = allFrom (fun β => f β (ivW β)) s k
  | 0, _ => rfl
  | k + 1, s => by simp [wTable, allTab, allFrom, forceNat_eq, allTab_wTable f k (s + 1)]

/-- `advLo` from forced inputs, with its intermediate values forced. -/
def advLoA (C : CostModel) (nr β : Nat) (a : Atoms) (w : Iv) : Int :=
  let b2 := ((((a.lq).smul 2).add a.ls).sub a.lE).smul nr
  if 0 < w.lo ∧ 0 < b2.lo ∧ 0 < a.eLo then
    let D2 : Nat := 2 * β * (β - 1)
    forceNat (isqrt ((b2.lo.toNat * w.lo.toNat) / (2 * D2))) fun rs =>
    forceInt ((2 * (2 * D2 * rs - C.zeta * w.hi + (β * (β - 1) : Nat) * a.lE.lo - D2 * a.lq.hi)) / (D2 : Int))
      fun ys =>
    forceNat (expLoNum ys) fun en =>
    forceNat (expLoDen ys) fun ed =>
    let num : Nat := 4 * piLoNum * piLoNum * a.eLo.toNat * en
    let den : Nat := 1000000000000000 * 1000000000000000 * ed
    max ((num / den : Nat) - 2 * C.epsConst * scale : Int) 0
  else 0

theorem advLoA_eq (P : LweParams) (C : CostModel) (nr β : Nat) :
    advLoA C nr β (atomsOf P) (ivW β) = advLo P C nr β := by
  simp only [advLoA, forceNat_eq, forceInt_eq]
  rfl

def bandsOKρ (C : CostModel) (credit : Int) (Tnum Tden : Nat) (adv : Int) (β : Nat) : Nat → List (Nat × Int) → Bool
  | νprev, [] => bandOK C credit Tnum Tden adv νprev 0 β
  | νprev, (ν, ρ) :: rest => bandOK C credit Tnum Tden adv νprev ρ β && bandsOKρ C credit Tnum Tden adv β ν rest

theorem bandsOKρ_eq (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat) (ga : Nat) (adv : Int) (β : Nat) :
    ∀ (bands : List (Nat × Nat)) (νprev : Nat),
      bandsOKρ C credit Tnum Tden adv β νprev (bands.map fun b => (b.1, rhoLo w ga b.1 b.2))
        = bandsOK C credit Tnum Tden w ga adv β νprev bands
  | [], _ => rfl
  | (ν, Λ) :: rest, νprev => by
    simp [bandsOKρ, bandsOK, bandsOKρ_eq C credit Tnum Tden w ga adv β rest ν]

/-- `ivW β` from forced `log2 π`, `log2 e` and an enclosure `lb` of `log2 β`. -/
def ivWL (lpi le : Iv) (β : Nat) (lb : Iv) : Iv :=
  (lpi.add lb).add ((((lb.sub (Iv.const 1)).sub lpi).sub le).smul β)

/-- `primalA2` from forced parameter logarithms. -/
def primalA2A (a : Atoms) (n : Nat) (kannan : Bool) : Iv :=
  let r := ((a.lq).smul (2 * (n + 1))).sub (((a.lE).sub a.ls).smul n)
  if kannan then r.sub a.lE else r

theorem primalA2A_eq (P : LweParams) (kannan : Bool) :
    primalA2A (atomsOf P) P.n kannan = primalA2 P kannan := rfl

/-- `primalExcluded` at `β` from an enclosure `lb` of `log2 β`. -/
def primalExcludedOneL (a : Atoms) (lpi le a2 : Iv) (β : Nat) (lb : Iv) : Bool :=
  forceIv lb fun lb =>
  forceIv (ivWL lpi le β lb) fun wβ =>
  forceIv ((wβ.smul 2).add (((((a.lq).smul 2).sub a.lE).sub lb).smul (β - 1))) fun yβ =>
    decide (0 < wβ.lo) && decide (0 < a2.lo) &&
      (decide (yβ.hi ≤ 0) ||
        decide ((β : Int) * yβ.hi * yβ.hi < 4 * ((β : Int) - 1) * a2.lo * wβ.lo))

theorem primalExcludedOneL_eq (P : LweParams) (kannan : Bool) (β : Nat) :
    primalExcludedOneL (atomsOf P) ivLogPi ivLogE (primalA2 P kannan) β (Iv.log2 β) = primalExcluded P kannan β := by
  simp only [primalExcludedOneL, forceIv_eq]; rfl

theorem allTab_log2 (f : Nat → Iv → Bool) : ∀ (k s : Nat),
    allTab f s ((List.range' s k).map Iv.log2) = allFrom (fun β => f β (Iv.log2 β)) s k
  | 0, _ => rfl
  | k + 1, s => by simp [List.range'_succ, allTab, allFrom, forceNat_eq, allTab_log2 f k (s + 1)]

/-- `allFrom (primalExcluded P kannan) s k` with parameter and constant logarithms forced once and
    `log2 β` read from `log2LoTab`. -/
def primalScanFast (P : LweParams) (kannan : Bool) (s k : Nat) : Bool :=
  forceAtoms (atomsOf P) fun a => forceIv ivLogPi fun lpi => forceIv ivLogE fun le =>
    forceIv (primalA2A a P.n kannan) fun a2 =>
      allTab (primalExcludedOneL a lpi le a2) s (ivLog2Range s k)

theorem allFrom_congr {f g : Nat → Bool} (h : ∀ x, f x = g x) : ∀ (s k : Nat), allFrom f s k = allFrom g s k
  | _, 0 => rfl
  | s, k + 1 => by rw [allFrom, allFrom, h s, allFrom_congr h (s + 1) k]

theorem primalScanFast_eq (P : LweParams) (kannan : Bool) (s k : Nat) :
    primalScanFast P kannan s k = allFrom (primalExcluded P kannan) s k := by
  simp only [primalScanFast, forceAtoms_eq, forceIv_eq, primalA2A_eq, ivLog2Range_eq, allTab_log2]
  exact allFrom_congr (primalExcludedOneL_eq P kannan) s k

/-- `ivWL` along enclosures of `log2 s, log2 (s + 1), …`. -/
def wOfLogs (lpi le : Iv) : Nat → List Iv → List Iv
  | _, [] => []
  | s, lb :: l => forceNat s fun s' => forceIv lb fun lb' => ivWL lpi le s' lb' :: wOfLogs lpi le (s' + 1) l

/-- `ivW s, …, ivW (s + k - 1)` with `log2 β` read from `log2LoTab`. -/
def wTableA (lpi le : Iv) (s k : Nat) : List Iv := wOfLogs lpi le s (ivLog2Range s k)

theorem wOfLogs_range : ∀ (k s : Nat),
    wOfLogs ivLogPi ivLogE s ((List.range' s k).map Iv.log2) = wTable s k
  | 0, _ => rfl
  | k + 1, s => by
    rw [List.range'_succ, List.map_cons]
    simp only [wOfLogs, forceNat_eq, forceIv_eq]
    rw [wOfLogs_range k (s + 1)]
    rfl

theorem wTableA_eq (k s : Nat) : wTableA ivLogPi ivLogE s k = wTable s k := by
  unfold wTableA
  rw [ivLog2Range_eq]
  exact wOfLogs_range k s

/-- `dualOK` from a precomputed advantage bound. -/
def dualOKA (C : CostModel) (Tnum Tden β : Nat) (adv : Int) : Bool :=
  decide (2000 * Tnum ≤ C.sieveNum * β * Tden) ||
    decide ((2000 * Tnum * scale : Int)
      ≤ ((C.sieveNum : Int) - C.vecNum) * β * scale * Tden + 2000 * adv * Tden)

theorem dualOKA_eq (P : LweParams) (C : CostModel) (nr Tnum Tden β : Nat) :
    dualOKA C Tnum Tden β (advLo P C nr β) = dualOK P C nr Tnum Tden β := rfl

/-! ## The block-size loop in natural numbers

The kernel computes `Nat` arithmetic on literals with GMP, but an `Int` operation reduces through
constructor matches, about fifteen times the cost of the `Nat` one. The dual advantage bound and the
band checks run once per block and block size, so `advLoN`, `bandsOKN` and `dualOKN` compute them in
natural numbers: a signed quantity enters through its positive and negative parts
(`Int.toNat_sub_toNat_neg`), and the one division of a signed value is taken by cases on its sign
(`expPartsN_eq`). `advLoN_eq`, `bandsOKN_eq` and `dualOKN_eq` prove they agree with `advLoA`,
`bandsOKρ` and `dualOKA`. -/

theorem ys_of_le {D2 Pt Nt : Nat} (h : Nt ≤ Pt) :
    (2 * ((Pt : Int) - Nt)) / (D2 : Int) = Int.ofNat ((2 * (Pt - Nt)) / D2) := by
  rw [← Int.ofNat_sub h] <;> rfl

theorem ys_of_lt {D2 Pt Nt : Nat} (h : Pt < Nt) (hD : 0 < D2) :
    (2 * ((Pt : Int) - Nt)) / (D2 : Int) = Int.negSucc ((2 * (Nt - Pt) - 1) / D2) := by
  have e : 2 * ((Pt : Int) - Nt) = Int.negSucc (2 * (Nt - Pt) - 1) := by
    rw [Int.negSucc_eq]; omega
  rw [e, Int.negSucc_ediv _ (by omega), Int.negSucc_eq] <;> rfl

theorem scale_int_pos : (0 : Int) < (scale : Int) := by decide

theorem toNat_neg_natCast (q : Nat) : (-(q : Int)).toNat = 0 := by omega
theorem toNat_neg_succ (q : Nat) : (-((q : Int) + 1)).toNat = 0 := by omega
theorem toNat_neg_neg_succ (q : Nat) : (-(-((q : Int) + 1))).toNat = q + 1 := by omega
theorem toNat_sub_one_sub {S r : Nat} (h : r < S) : ((S : Int) - 1 - (r : Int)).toNat = S - 1 - r := by omega

theorem expLo_ofNat (y : Nat) :
    expLoNum (Int.ofNat y) = expMant (y % scale) * 2 ^ (y / scale) ∧
      expLoDen (Int.ofNat y) = 2 ^ expBits * 2 ^ 0 := by
  refine ⟨rfl, ?_⟩
  unfold expLoDen
  have h : Int.ofNat y / (scale : Int) = ((y / scale : Nat) : Int) := rfl
  rw [h, toNat_neg_natCast]

theorem expLo_negSucc (k : Nat) :
    expLoNum (Int.negSucc k) = expMant (scale - 1 - k % scale) * 2 ^ 0 ∧
      expLoDen (Int.negSucc k) = 2 ^ expBits * 2 ^ (k / scale + 1) := by
  have hm : k % scale < scale := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hq : Int.negSucc k / (scale : Int) = -(((k / scale : Nat) : Int) + 1) := by
    rw [Int.negSucc_ediv _ scale_int_pos] <;> rfl
  have hr : Int.negSucc k % (scale : Int) = (scale : Int) - 1 - ((k % scale : Nat) : Int) := by
    rw [Int.negSucc_emod _ scale_int_pos] <;> rfl
  unfold expLoNum expLoDen
  rw [hq, hr, toNat_sub_one_sub hm, toNat_neg_succ, toNat_neg_neg_succ]
  exact ⟨rfl, rfl⟩

/-- `(expLoNum ys, expLoDen ys)` for `ys = 2 (Pt - Nt) / D2`, in natural numbers (`expPartsN_eq`). -/
def expPartsN (D2 Pt Nt : Nat) : Nat × Nat :=
  cond (Nat.ble Nt Pt)
    ((fun y => (expMant (y % scale) * 2 ^ (y / scale), 2 ^ expBits * 2 ^ 0)) ((2 * (Pt - Nt)) / D2))
    (cond (Nat.beq D2 0) (expMant 0 * 2 ^ 0, 2 ^ expBits * 2 ^ 0)
      ((fun k => (expMant (scale - 1 - k % scale) * 2 ^ 0, 2 ^ expBits * 2 ^ (k / scale + 1)))
        ((2 * (Nt - Pt) - 1) / D2)))

theorem expPartsN_eq (D2 Pt Nt : Nat) :
    expPartsN D2 Pt Nt
      = (expLoNum ((2 * ((Pt : Int) - Nt)) / (D2 : Int)), expLoDen ((2 * ((Pt : Int) - Nt)) / (D2 : Int))) := by
  unfold expPartsN
  cases h : Nat.ble Nt Pt
  · have hlt : Pt < Nt := Nat.gt_of_not_le (Nat.not_le_of_not_ble_eq_true (by rw [h]; decide))
    rw [Bool.cond_false]
    cases hD : Nat.beq D2 0
    · have hD' : 0 < D2 := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hD; exact absurd hD (by decide)
      rw [Bool.cond_false, ys_of_lt hlt hD', (expLo_negSucc _).1, (expLo_negSucc _).2]
    · have h0 : D2 = 0 := Nat.eq_of_beq_eq_true hD
      subst h0
      have hz : (2 * ((Pt : Int) - Nt)) / ((0 : Nat) : Int) = 0 := Int.ediv_zero _
      rw [Bool.cond_true, hz] <;> rfl
  · rw [Bool.cond_true, ys_of_le (Nat.le_of_ble_eq_true h), (expLo_ofNat _).1, (expLo_ofNat _).2]

/-- The atoms the advantage bound reads, as naturals: the parts of `lq.hi` and `lE.lo`, and `eLo⁺`. -/
structure AtomsN where
  lqp : Nat
  lqn : Nat
  lEp : Nat
  lEn : Nat
  eL : Nat

def atomsN (a : Atoms) : AtomsN :=
  ⟨a.lq.hi.toNat, (-a.lq.hi).toNat, a.lE.lo.toNat, (-a.lE.lo).toNat, a.eLo.toNat⟩

def forceAtomsN {α : Type} (n : AtomsN) (k : AtomsN → α) : α :=
  forceNat n.lqp fun a => forceNat n.lqn fun b => forceNat n.lEp fun c => forceNat n.lEn fun d =>
    forceNat n.eL fun e => k ⟨a, b, c, d, e⟩

theorem forceAtomsN_eq {α : Type} (n : AtomsN) (k : AtomsN → α) : forceAtomsN n k = k n := by
  cases n; simp [forceAtomsN, forceNat_eq]

/-- The lower end of `2 B` on `nr` coordinates (the `b2` of `advLoA`). -/
def b2Lo (a : Atoms) (nr : Nat) : Int := (((((a.lq).smul 2).add a.ls).sub a.lE).smul nr).lo

/-- `advLoA` in natural numbers (`advLoN_eq`); `w` enters through `w.lo⁺` and the parts of `w.hi`. -/
def advLoN (C : CostModel) (n : AtomsN) (b2 β : Nat) (w : Iv) : Nat :=
  forceNat w.lo.toNat fun wlo => forceNat w.hi.toNat fun whp => forceNat (-w.hi).toNat fun whn =>
  cond (Nat.blt 0 wlo && Nat.blt 0 b2 && Nat.blt 0 n.eL)
    (forceNat (2 * β * (β - 1)) fun D2 =>
     forceNat (isqrt ((b2 * wlo) / (2 * D2))) fun rs =>
     forceNat (β * (β - 1)) fun bb =>
     (fun p => 4 * piLoNum * piLoNum * n.eL * p.1 / (1000000000000000 * 1000000000000000 * p.2)
        - 2 * C.epsConst * scale)
       (expPartsN D2 (2 * D2 * rs + C.zeta * whn + bb * n.lEp + D2 * n.lqn)
         (C.zeta * whp + bb * n.lEn + D2 * n.lqp)))
    0

theorem max_natCast_sub (x y : Nat) : max ((x : Int) - (y : Int)) 0 = ((x - y : Nat) : Int) := by
  rw [Int.max_def]; split <;> omega

theorem advLoN_core (K M eps sc D2 rs bb zeta : Nat) (whi lEl lqh : Int) :
    ((K * (expPartsN D2 (2 * D2 * rs + zeta * (-whi).toNat + bb * lEl.toNat + D2 * (-lqh).toNat)
        (zeta * whi.toNat + bb * (-lEl).toNat + D2 * lqh.toNat)).1
      / (M * (expPartsN D2 (2 * D2 * rs + zeta * (-whi).toNat + bb * lEl.toNat + D2 * (-lqh).toNat)
        (zeta * whi.toNat + bb * (-lEl).toNat + D2 * lqh.toNat)).2) - 2 * eps * sc : Nat) : Int)
      = max (((K * expLoNum ((2 * (2 * (D2 : Int) * rs - zeta * whi + (bb : Int) * lEl - (D2 : Int) * lqh))
            / (D2 : Int))
          / (M * expLoDen ((2 * (2 * (D2 : Int) * rs - zeta * whi + (bb : Int) * lEl - (D2 : Int) * lqh))
            / (D2 : Int))) : Nat) : Int) - 2 * eps * sc) 0 := by
  have split (c : Nat) (z : Int) : (c : Int) * z = (c : Int) * z.toNat - (c : Int) * (-z).toNat := by
    rw [← Int.mul_sub, Int.toNat_sub_toNat_neg]
  have hys : (2 * (((2 * D2 * rs + zeta * (-whi).toNat + bb * lEl.toNat + D2 * (-lqh).toNat : Nat) : Int)
        - ((zeta * whi.toNat + bb * (-lEl).toNat + D2 * lqh.toNat : Nat) : Int)))
      = 2 * (2 * (D2 : Int) * rs - zeta * whi + (bb : Int) * lEl - (D2 : Int) * lqh) := by
    rw [split zeta whi, split bb lEl, split D2 lqh]
    simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int]
    omega
  rw [expPartsN_eq, hys, ← max_natCast_sub]
  simp only [Int.natCast_mul, Int.cast_ofNat_Int]

theorem advLoN_eq (C : CostModel) (a : Atoms) (nr β : Nat) (w : Iv) :
    ((advLoN C (atomsN a) (b2Lo a nr).toNat β w : Nat) : Int) = advLoA C nr β a w := by
  unfold advLoN advLoA
  simp only [forceNat_eq, forceInt_eq]
  by_cases hc : 0 < w.lo ∧ 0 < b2Lo a nr ∧ 0 < a.eLo
  · have hb : (Nat.blt 0 w.lo.toNat && Nat.blt 0 (b2Lo a nr).toNat && Nat.blt 0 (atomsN a).eL) = true := by
      simp only [atomsN, Bool.and_eq_true, Nat.blt_eq]; omega
    unfold b2Lo at hc
    rw [hb, Bool.cond_true, ite_eq_left hc]
    exact advLoN_core (4 * piLoNum * piLoNum * a.eLo.toNat) (1000000000000000 * 1000000000000000)
      C.epsConst scale (2 * β * (β - 1)) _ (β * (β - 1)) C.zeta w.hi a.lE.lo a.lq.hi
  · have hb : (Nat.blt 0 w.lo.toNat && Nat.blt 0 (b2Lo a nr).toNat && Nat.blt 0 (atomsN a).eL) = false := by
      cases h : (Nat.blt 0 w.lo.toNat && Nat.blt 0 (b2Lo a nr).toNat && Nat.blt 0 (atomsN a).eL)
      · rfl
      · simp only [atomsN, Bool.and_eq_true, Nat.blt_eq] at h
        exact absurd (by omega) hc
    unfold b2Lo at hc
    rw [hb, Bool.cond_false, ite_eq_right hc]
    rfl

/-- `bandOK` in natural numbers (`bandOKN_eq`): `cp`, `cn` are the parts of the credit and `ρ` is
    `max rho 0`. -/
def bandOKN (C : CostModel) (cp cn Tnum Tden adv νprev ρ β : Nat) : Bool :=
  Nat.ble (2000 * Tnum * scale) (C.sieveNum * β * scale * Tden + 2000 * ρ * Tden) ||
  Nat.ble (2000 * Tnum * scale + C.vecNum * β * scale * Tden)
    (C.sieveNum * β * scale * Tden + 2000 * (adv + ρ) * Tden) ||
  cond C.grover
    (Nat.ble (2 * Tnum * scale + 2 * cp * Tden) ((νprev * scale + 2 * cn + 2 * adv + 2 * ρ) * Tden))
    (Nat.ble (Tnum * scale + cp * Tden) ((νprev * scale + cn + adv + ρ) * Tden))

theorem bandOKN_eq (C : CostModel) (credit : Int) (Tnum Tden adv νprev : Nat) (rho : Int) (β : Nat) :
    bandOKN C credit.toNat (-credit).toNat Tnum Tden adv νprev rho.toNat β
      = bandOK C credit Tnum Tden (adv : Int) νprev rho β := by
  have hct : credit * (Tden : Int) = (credit.toNat : Int) * Tden - ((-credit).toNat : Int) * Tden := by
    rw [← Int.sub_mul, Int.toNat_sub_toNat_neg]
  have hr : max rho 0 = (rho.toNat : Int) := (Int.toNat_eq_max rho).symm
  unfold bandOKN bandOK
  rw [hr]
  have e1 : Nat.ble (2000 * Tnum * scale) (C.sieveNum * β * scale * Tden + 2000 * rho.toNat * Tden)
      = decide ((2000 * Tnum * scale : Int) ≤ C.sieveNum * β * scale * Tden + 2000 * (rho.toNat : Int) * Tden) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff, ← Int.ofNat_le]
    simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int]
  have e2 : Nat.ble (2000 * Tnum * scale + C.vecNum * β * scale * Tden)
        (C.sieveNum * β * scale * Tden + 2000 * (adv + rho.toNat) * Tden)
      = decide ((2000 * Tnum * scale : Int)
          ≤ ((C.sieveNum : Int) - C.vecNum) * β * scale * Tden + 2000 * ((adv : Int) + (rho.toNat : Int)) * Tden) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff, ← Int.ofNat_le]
    simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, Int.sub_mul]
    omega
  have e3 : Nat.ble (Tnum * scale + credit.toNat * Tden) ((νprev * scale + (-credit).toNat + adv + rho.toNat) * Tden)
      = decide ((Tnum * scale : Int) ≤ (νprev * scale - credit + adv + (rho.toNat : Int)) * Tden) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff, ← Int.ofNat_le]
    simp only [Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.sub_mul, hct]
    omega
  have e4 : Nat.ble (2 * Tnum * scale + 2 * credit.toNat * Tden)
        ((νprev * scale + 2 * (-credit).toNat + 2 * adv + 2 * rho.toNat) * Tden)
      = decide ((2 * Tnum * scale : Int) ≤ (νprev * scale - 2 * credit + 2 * adv + 2 * (rho.toNat : Int)) * Tden) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff, ← Int.ofNat_le]
    simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, Int.add_mul, Int.sub_mul, Int.mul_assoc, hct]
    omega
  rw [e1, e2]
  cases C.grover
  · rw [Bool.cond_false, ite_eq_right (by decide), e3]
  · rw [Bool.cond_true, ite_eq_left rfl, e4]

def bandsOKN (C : CostModel) (cp cn Tnum Tden adv β : Nat) : Nat → List (Nat × Nat) → Bool
  | νprev, [] => bandOKN C cp cn Tnum Tden adv νprev 0 β
  | νprev, (ν, ρ) :: rest => bandOKN C cp cn Tnum Tden adv νprev ρ β && bandsOKN C cp cn Tnum Tden adv β ν rest

theorem bandsOKN_eq (C : CostModel) (credit : Int) (Tnum Tden adv β : Nat) :
    ∀ (ρs : List (Nat × Int)) (νprev : Nat),
      bandsOKN C credit.toNat (-credit).toNat Tnum Tden adv β νprev (ρs.map fun x => (x.1, x.2.toNat))
        = bandsOKρ C credit Tnum Tden (adv : Int) β νprev ρs
  | [], νprev => bandOKN_eq C credit Tnum Tden adv νprev 0 β
  | (ν, ρ) :: rest, νprev => by
    simp only [List.map_cons, bandsOKN, bandsOKρ, bandOKN_eq, bandsOKN_eq C credit Tnum Tden adv β rest ν]

/-- `dualOKA` in natural numbers (`dualOKN_eq`). -/
def dualOKN (C : CostModel) (Tnum Tden β adv : Nat) : Bool :=
  Nat.ble (2000 * Tnum) (C.sieveNum * β * Tden) ||
    Nat.ble (2000 * Tnum * scale + C.vecNum * β * scale * Tden) (C.sieveNum * β * scale * Tden + 2000 * adv * Tden)

theorem dualOKN_eq (C : CostModel) (Tnum Tden β adv : Nat) :
    dualOKN C Tnum Tden β adv = dualOKA C Tnum Tden β (adv : Int) := by
  unfold dualOKN dualOKA
  have e2 : Nat.ble (2000 * Tnum * scale + C.vecNum * β * scale * Tden) (C.sieveNum * β * scale * Tden + 2000 * adv * Tden)
      = decide ((2000 * Tnum * scale : Int) ≤ ((C.sieveNum : Int) - C.vecNum) * β * scale * Tden + 2000 * (adv : Int) * Tden) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff, ← Int.ofNat_le]
    simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, Int.sub_mul]
    omega
  have e1 : Nat.ble (2000 * Tnum) (C.sieveNum * β * Tden) = decide (2000 * Tnum ≤ C.sieveNum * β * Tden) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
  rw [e1, e2]

def forcePairsN {α : Type} : List (Nat × Nat) → (List (Nat × Nat) → α) → α
  | [], k => k []
  | (n, z) :: l, k => forceNat z fun z' => forcePairsN l fun l' => k ((n, z') :: l')

theorem forcePairsN_eq {α : Type} : ∀ (l : List (Nat × Nat)) (k : List (Nat × Nat) → α), forcePairsN l k = k l
  | [], _ => rfl
  | (n, z) :: l, k => by simp [forcePairsN, forceNat_eq, forcePairsN_eq l]

/-- One block size of one block, in natural numbers: below `βlo`, or every band passes. -/
def blockBodyN (C : CostModel) (cp cn Tnum Tden : Nat) (n : AtomsN) (b2 βlo : Nat) (ρN : List (Nat × Nat))
    (β : Nat) (wβ : Iv) : Bool :=
  decide (β < βlo) || forceNat (advLoN C n b2 β wβ) fun adv => bandsOKN C cp cn Tnum Tden adv β 0 ρN

theorem blockBodyN_eq (C : CostModel) (credit : Int) (Tnum Tden : Nat) (a : Atoms) (nr βlo : Nat)
    (ρs : List (Nat × Int)) :
    blockBodyN C credit.toNat (-credit).toNat Tnum Tden (atomsN a) (b2Lo a nr).toNat βlo
        (ρs.map fun x => (x.1, x.2.toNat))
      = fun β wβ => decide (β < βlo) ||
          forceInt (advLoA C nr β a wβ) fun adv => bandsOKρ C credit Tnum Tden adv β 0 ρs := by
  funext β wβ
  simp only [blockBodyN, forceNat_eq, forceInt_eq, bandsOKN_eq, advLoN_eq]

/-- One block size of the dual bound, in natural numbers. -/
def dualBodyN (C : CostModel) (Tnum Tden : Nat) (n : AtomsN) (b2 β : Nat) (wβ : Iv) : Bool :=
  forceNat (advLoN C n b2 β wβ) fun adv => dualOKN C Tnum Tden β adv

theorem dualBodyN_apply (C : CostModel) (Tnum Tden : Nat) (a : Atoms) (nr β : Nat) (wβ : Iv) :
    dualBodyN C Tnum Tden (atomsN a) (b2Lo a nr).toNat β wβ
      = forceInt (advLoA C nr β a wβ) fun adv => dualOKA C Tnum Tden β adv := by
  simp only [dualBodyN, forceNat_eq, forceInt_eq, dualOKN_eq, advLoN_eq]

theorem dualBodyN_eq (C : CostModel) (Tnum Tden : Nat) (a : Atoms) (nr : Nat) :
    dualBodyN C Tnum Tden (atomsN a) (b2Lo a nr).toNat
      = fun β wβ => forceInt (advLoA C nr β a wβ) fun adv => dualOKA C Tnum Tden β adv := by
  funext β wβ
  simp only [dualBodyN, forceNat_eq, forceInt_eq, dualOKN_eq, advLoN_eq]

/-- `allFrom (dualOK P C nr Tnum Tden) s k` with shared logarithms forced once. -/
def dualScanFast (P : LweParams) (C : CostModel) (nr Tnum Tden s k : Nat) : Bool :=
  forceAtoms (atomsOf P) fun a => forceIv ivLogPi fun lpi => forceIv ivLogE fun le =>
    forceAtomsN (atomsN a) fun an => forceNat (b2Lo a nr).toNat fun b2 =>
      allTab (dualBodyN C Tnum Tden an b2) s (wTableA lpi le s k)

theorem dualScanFast_eq (P : LweParams) (C : CostModel) (nr Tnum Tden s k : Nat) :
    dualScanFast P C nr Tnum Tden s k = allFrom (dualOK P C nr Tnum Tden) s k := by
  simp only [dualScanFast, forceAtoms_eq, forceIv_eq, forceAtomsN_eq, forceNat_eq, dualBodyN_eq, wTableA_eq,
    allTab_wTable, forceInt_eq, advLoA_eq, dualOKA_eq]

def blockOKFast (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat) (nr0 β0 : Nat) (a : Atoms)
    (wtab : List Iv) (b : Block) : Bool :=
  (decide (b.βlo ≤ 50) || (decide (nr0 ≤ b.nrmin) && decide (b.βlo ≤ β0))) &&
    forcePairs (b.bands.map fun x => (x.1, rhoLo w b.ga x.1 x.2)) fun ρs =>
      forceNat credit.toNat fun cp => forceNat (-credit).toNat fun cn => forceAtomsN (atomsN a) fun an =>
      forceNat (b2Lo a b.nrmin).toNat fun b2 => forcePairsN (ρs.map fun x => (x.1, x.2.toNat)) fun ρN =>
        allTab (blockBodyN C cp cn Tnum Tden an b2 b.βlo ρN) 50 wtab

theorem blockOKFast_eq (P : LweParams) (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat) (βT nr0 β0 : Nat)
    (b : Block) :
    blockOKFast C credit Tnum Tden w nr0 β0 (atomsOf P) (wTable 50 (βT - 50)) b
      = blockOK P C credit Tnum Tden w βT nr0 β0 b := by
  simp only [blockOKFast, forcePairs_eq, forceNat_eq, forceAtomsN_eq, forcePairsN_eq, blockBodyN_eq, forceInt_eq,
    allTab_wTable, advLoA_eq, bandsOKρ_eq]
  rfl

def blocksOKFast (n : Nat) (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat) (nr0 β0 : Nat) (a : Atoms)
    (wtab : List Iv) : List Block → Bool
  | [] => false
  | [b] => decide (b.nrmin = 0) && blockOKFast C credit Tnum Tden w nr0 β0 a wtab b
  | b :: b' :: rest =>
    decide (b.nrmin + b'.ga ≤ n + 1) && blockOKFast C credit Tnum Tden w nr0 β0 a wtab b
      && blocksOKFast n C credit Tnum Tden w nr0 β0 a wtab (b' :: rest)

theorem blocksOKFast_eq (P : LweParams) (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat) (βT nr0 β0 : Nat) :
    ∀ blocks : List Block,
      blocksOKFast P.n C credit Tnum Tden w nr0 β0 (atomsOf P) (wTable 50 (βT - 50)) blocks
        = blocksOK P C credit Tnum Tden w βT nr0 β0 blocks
  | [] => rfl
  | [b] => by simp [blocksOKFast, blocksOK, blockOKFast_eq]
  | b :: b' :: rest => by
    simp [blocksOKFast, blocksOK, blockOKFast_eq, blocksOKFast_eq P C credit Tnum Tden w βT nr0 β0 (b' :: rest)]

/-- `hybridOK` with shared values forced once. -/
def hybridOKFast (P : LweParams) (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat) (βT nr0 β0 : Nat)
    (blocks : List Block) : Bool :=
  decide (0 < Tden) && decide (2000 * Tnum ≤ C.sieveNum * βT * Tden) && decide (0 < w.sum)
    && decide ((Guess.sq w).sum ≤ w.sum * w.sum)
    && (match blocks with | b :: _ => decide (b.ga = 0) | [] => false)
    && forceInt credit fun credit => forceAtoms (atomsOf P) fun a => forceIv ivLogPi fun lpi =>
      forceIv ivLogE fun le => forceIvList (wTableA lpi le 50 (βT - 50)) fun wtab =>
        forceAtomsN (atomsN a) fun an => forceNat (b2Lo a nr0).toNat fun b2 =>
          allTab (fun β wβ => decide (β0 ≤ β) || dualBodyN C Tnum Tden an b2 β wβ) 50 wtab
        && blocksOKFast P.n C credit Tnum Tden w nr0 β0 a wtab blocks

theorem hybridOKFast_eq (P : LweParams) (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat) (βT nr0 β0 : Nat)
    (blocks : List Block) :
    hybridOKFast P C credit Tnum Tden w βT nr0 β0 blocks = hybridOK P C credit Tnum Tden w βT nr0 β0 blocks := by
  simp only [hybridOKFast, hybridOK, forceAtoms_eq, forceIv_eq, forceIvList_eq, forceInt_eq, wTableA_eq,
    forceAtomsN_eq, forceNat_eq, dualBodyN_apply, allTab_wTable, advLoA_eq, dualOKA_eq, blocksOKFast_eq,
    Bool.and_assoc]
  cases blocks <;> rfl

/-! ## The hybrid check in pieces

`hybridOKFast` is one Boolean, so a row's kernel evaluation is one declaration whose memory grows with
the number of blocks. `hybridPreOK` (the scalar conditions, the prefilter scan and the adjacency of
consecutive blocks) and `hybridChunkOK` (the per-block checks of a sublist) split it:
`hybridOK_of_parts` recovers `hybridOK` from the two, and `hybridChunkOK_append` joins chunks, so a
row checks its blocks in several declarations of bounded size. -/

/-- Consecutive blocks leave `nrmin ≤ n - g` on the earlier one, and the last has `nrmin = 0`. -/
def blocksAdj (n : Nat) : List Block → Bool
  | [] => false
  | [b] => decide (b.nrmin = 0)
  | b :: b' :: rest => decide (b.nrmin + b'.ga ≤ n + 1) && blocksAdj n (b' :: rest)

theorem blocksOK_eq_adj (P : LweParams) (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat)
    (βT nr0 β0 : Nat) : ∀ blocks : List Block,
      blocksOK P C credit Tnum Tden w βT nr0 β0 blocks
        = (blocksAdj P.n blocks && blocks.all (blockOK P C credit Tnum Tden w βT nr0 β0))
  | [] => rfl
  | [b] => by simp only [blocksOK, blocksAdj, List.all_cons, List.all_nil, Bool.and_true]
  | b :: b' :: rest => by
    rw [blocksOK, blocksAdj, blocksOK_eq_adj P C credit Tnum Tden w βT nr0 β0 (b' :: rest)]
    simp only [List.all_cons]
    generalize decide (b.nrmin + b'.ga ≤ P.n + 1) = x
    generalize blockOK P C credit Tnum Tden w βT nr0 β0 b = y
    generalize blockOK P C credit Tnum Tden w βT nr0 β0 b' = y'
    generalize blocksAdj P.n (b' :: rest) = z
    generalize rest.all (blockOK P C credit Tnum Tden w βT nr0 β0) = u
    cases x <;> cases y <;> cases y' <;> cases z <;> cases u <;> rfl

/-- The per-block checks of the sublist `bs`, with the shared values forced once. -/
def hybridChunkOK (P : LweParams) (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat)
    (βT nr0 β0 : Nat) (bs : List Block) : Bool :=
  forceInt credit fun credit => forceAtoms (atomsOf P) fun a => forceIv ivLogPi fun lpi =>
    forceIv ivLogE fun le => forceIvList (wTableA lpi le 50 (βT - 50)) fun wtab =>
      bs.all (blockOKFast C credit Tnum Tden w nr0 β0 a wtab)

theorem hybridChunkOK_eq (P : LweParams) (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat)
    (βT nr0 β0 : Nat) (bs : List Block) :
    hybridChunkOK P C credit Tnum Tden w βT nr0 β0 bs = bs.all (blockOK P C credit Tnum Tden w βT nr0 β0) := by
  simp only [hybridChunkOK, forceInt_eq, forceAtoms_eq, forceIv_eq, forceIvList_eq, wTableA_eq]
  congr 1
  funext b
  exact blockOKFast_eq P C credit Tnum Tden w βT nr0 β0 b

theorem hybridChunkOK_append {P : LweParams} {C : CostModel} {credit : Int} {Tnum Tden : Nat} {w : List Nat}
    {βT nr0 β0 : Nat} {a b : List Block} (ha : hybridChunkOK P C credit Tnum Tden w βT nr0 β0 a = true)
    (hb : hybridChunkOK P C credit Tnum Tden w βT nr0 β0 b = true) :
    hybridChunkOK P C credit Tnum Tden w βT nr0 β0 (a ++ b) = true := by
  rw [hybridChunkOK_eq] at ha hb ⊢
  rw [List.all_append, ha, hb]; rfl

/-- The scalar conditions, the prefilter scan and `blocksAdj`. -/
def hybridPreOK (P : LweParams) (C : CostModel) (Tnum Tden : Nat) (w : List Nat) (βT nr0 β0 : Nat)
    (blocks : List Block) : Bool :=
  decide (0 < Tden) && decide (2000 * Tnum ≤ C.sieveNum * βT * Tden) && decide (0 < w.sum)
    && decide ((Guess.sq w).sum ≤ w.sum * w.sum)
    && (match blocks with | b :: _ => decide (b.ga = 0) | [] => false)
    && blocksAdj P.n blocks
    && forceAtoms (atomsOf P) fun a => forceIv ivLogPi fun lpi =>
      forceIv ivLogE fun le => forceIvList (wTableA lpi le 50 (βT - 50)) fun wtab =>
        forceAtomsN (atomsN a) fun an => forceNat (b2Lo a nr0).toNat fun b2 =>
          allTab (fun β wβ => decide (β0 ≤ β) || dualBodyN C Tnum Tden an b2 β wβ) 50 wtab

theorem hybridOK_of_parts {P : LweParams} {C : CostModel} {credit : Int} {Tnum Tden : Nat} {w : List Nat}
    {βT nr0 β0 : Nat} {blocks : List Block} (hpre : hybridPreOK P C Tnum Tden w βT nr0 β0 blocks = true)
    (hch : hybridChunkOK P C credit Tnum Tden w βT nr0 β0 blocks = true) :
    hybridOK P C credit Tnum Tden w βT nr0 β0 blocks = true := by
  simp only [hybridPreOK, forceAtoms_eq, forceIv_eq, forceIvList_eq, forceInt_eq, wTableA_eq, forceAtomsN_eq,
    forceNat_eq, dualBodyN_apply, allTab_wTable, advLoA_eq, dualOKA_eq] at hpre
  rw [hybridChunkOK_eq] at hch
  unfold hybridOK
  rw [blocksOK_eq_adj]
  simp only [Bool.and_eq_true] at hpre ⊢
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hpre
  exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩, h6, hch⟩

/-! ### One block in slices of block sizes

`hybridChunkOK` can split a certificate between blocks but not inside one, and the last block (every
larger guess count, `nrmin = 0`, scanned from `β = 50` with many bands) can be the heaviest
evaluation of a row by itself. `blockSliceOK b s k` is the scan of `blockOK` over `[s, s + k)` alone;
`blockSliceOK_join` joins adjacent slices and `blockOK_of_slice` turns the full range into `blockOK`. -/

theorem allFrom_append {f : Nat → Bool} : ∀ {s k₁ k₂ : Nat}, allFrom f s k₁ = true →
    allFrom f (s + k₁) k₂ = true → allFrom f s (k₁ + k₂) = true
  | s, 0, k₂, _, h₂ => by simpa using h₂
  | s, k₁ + 1, k₂, h₁, h₂ => by
    simp only [allFrom, Bool.and_eq_true] at h₁
    rw [Nat.add_right_comm, allFrom, Bool.and_eq_true]
    exact ⟨h₁.1, allFrom_append h₁.2 (by rw [Nat.add_assoc, Nat.add_comm 1 k₁]; exact h₂)⟩

/-- The scan of one block over block sizes `[s, s + k)`, shared values forced once. -/
def blockSliceOK (P : LweParams) (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat) (b : Block)
    (s k : Nat) : Bool :=
  forceInt credit fun credit => forceAtoms (atomsOf P) fun a => forceIv ivLogPi fun lpi =>
    forceIv ivLogE fun le =>
      forcePairs (b.bands.map fun x => (x.1, rhoLo w b.ga x.1 x.2)) fun ρs =>
        forceIvList (wTableA lpi le s k) fun wtab =>
          forceNat credit.toNat fun cp => forceNat (-credit).toNat fun cn => forceAtomsN (atomsN a) fun an =>
          forceNat (b2Lo a b.nrmin).toNat fun b2 => forcePairsN (ρs.map fun x => (x.1, x.2.toNat)) fun ρN =>
            allTab (blockBodyN C cp cn Tnum Tden an b2 b.βlo ρN) s wtab

theorem blockSliceOK_eq (P : LweParams) (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat)
    (b : Block) (s k : Nat) :
    blockSliceOK P C credit Tnum Tden w b s k
      = allFrom (fun β => decide (β < b.βlo) || bandsOK C credit Tnum Tden w b.ga (advLo P C b.nrmin β) β 0 b.bands)
          s k := by
  simp only [blockSliceOK, forceInt_eq, forceAtoms_eq, forceIv_eq, forcePairs_eq, forceIvList_eq, wTableA_eq,
    forceNat_eq, forceAtomsN_eq, forcePairsN_eq, blockBodyN_eq, allTab_wTable, advLoA_eq, bandsOKρ_eq]

theorem blockSliceOK_join {P : LweParams} {C : CostModel} {credit : Int} {Tnum Tden : Nat} {w : List Nat}
    {b : Block} {s k₁ s' k₂ k : Nat} (h₁ : blockSliceOK P C credit Tnum Tden w b s k₁ = true)
    (h₂ : blockSliceOK P C credit Tnum Tden w b s' k₂ = true) (hs : s + k₁ = s') (hk : k₁ + k₂ = k) :
    blockSliceOK P C credit Tnum Tden w b s k = true := by
  subst hs hk
  rw [blockSliceOK_eq] at h₁ h₂ ⊢
  exact allFrom_append h₁ h₂

theorem blockOK_of_slice {P : LweParams} {C : CostModel} {credit : Int} {Tnum Tden : Nat} {w : List Nat}
    {βT nr0 β0 : Nat} {b : Block}
    (hpre : (decide (b.βlo ≤ 50) || (decide (nr0 ≤ b.nrmin) && decide (b.βlo ≤ β0))) = true)
    (h : blockSliceOK P C credit Tnum Tden w b 50 (βT - 50) = true) :
    blockOK P C credit Tnum Tden w βT nr0 β0 b = true := by
  rw [blockSliceOK_eq] at h
  unfold blockOK
  rw [hpre, h]; rfl

theorem hybridChunkOK_singleton {P : LweParams} {C : CostModel} {credit : Int} {Tnum Tden : Nat}
    {w : List Nat} {βT nr0 β0 : Nat} {b : Block} (h : blockOK P C credit Tnum Tden w βT nr0 β0 b = true) :
    hybridChunkOK P C credit Tnum Tden w βT nr0 β0 [b] = true := by
  rw [hybridChunkOK_eq, List.all_cons, List.all_nil, h]; rfl

theorem allFrom_true_of_lt (g : Nat → Bool) (lim : Nat) : ∀ (st k : Nat), st + k ≤ lim →
    allFrom (fun β => decide (β < lim) || g β) st k = true
  | _, 0, _ => rfl
  | st, k + 1, h => by
    have hlt : decide (st < lim) = true := decide_eq_true (by omega)
    simp [allFrom, hlt, allFrom_true_of_lt g lim (st + 1) k (by omega)]

def blockOKFromFast (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat) (nr0 β0 s : Nat)
    (a : Atoms) (wtab : List Iv) (b : Block) : Bool :=
  decide (s ≤ b.βlo) &&
    (decide (b.βlo ≤ 50) || (decide (nr0 ≤ b.nrmin) && decide (b.βlo ≤ β0))) &&
    forcePairs (b.bands.map fun x => (x.1, rhoLo w b.ga x.1 x.2)) fun ρs =>
      forceNat credit.toNat fun cp => forceNat (-credit).toNat fun cn => forceAtomsN (atomsN a) fun an =>
      forceNat (b2Lo a b.nrmin).toNat fun b2 => forcePairsN (ρs.map fun x => (x.1, x.2.toNat)) fun ρN =>
        allTab (blockBodyN C cp cn Tnum Tden an b2 b.βlo ρN) s wtab

/-- `hybridChunkOK` evaluating `wTableA` only on `[s, βT)` when every block in `bs` has `s ≤ b.βlo`. -/
def hybridChunkFromOK (P : LweParams) (C : CostModel) (credit : Int) (Tnum Tden : Nat) (w : List Nat)
    (βT nr0 β0 s : Nat) (bs : List Block) : Bool :=
  decide (50 ≤ s) && decide (s ≤ βT) &&
    forceInt credit fun credit => forceAtoms (atomsOf P) fun a => forceIv ivLogPi fun lpi =>
      forceIv ivLogE fun le => forceIvList (wTableA lpi le s (βT - s)) fun wtab =>
        bs.all (blockOKFromFast C credit Tnum Tden w nr0 β0 s a wtab)

theorem hybridChunkOK_of_from {P : LweParams} {C : CostModel} {credit : Int} {Tnum Tden : Nat} {w : List Nat}
    {βT nr0 β0 s : Nat} {bs : List Block}
    (h : hybridChunkFromOK P C credit Tnum Tden w βT nr0 β0 s bs = true) :
    hybridChunkOK P C credit Tnum Tden w βT nr0 β0 bs = true := by
  simp only [hybridChunkFromOK, forceInt_eq, forceAtoms_eq, forceIv_eq, forceIvList_eq, wTableA_eq,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hs50, hsT⟩, hall⟩ := h
  rw [hybridChunkOK_eq, List.all_eq_true]
  intro b hb
  have hb' := List.all_eq_true.mp hall b hb
  simp only [blockOKFromFast, forcePairs_eq, forceNat_eq, forceAtomsN_eq, forcePairsN_eq, blockBodyN_eq,
    allTab_wTable, forceInt_eq, advLoA_eq, bandsOKρ_eq, Bool.and_eq_true] at hb'
  obtain ⟨⟨hsb, hpre⟩, htail⟩ := hb'
  have hsb' : s ≤ b.βlo := of_decide_eq_true hsb
  have hhead : allFrom (fun β => decide (β < b.βlo) ||
      bandsOK C credit Tnum Tden w b.ga (advLo P C b.nrmin β) β 0 b.bands) 50 (s - 50) = true :=
    allFrom_true_of_lt _ b.βlo 50 (s - 50) (by omega)
  have h50s : 50 + (s - 50) = s := by omega
  have hlen : (s - 50) + (βT - s) = βT - 50 := by omega
  have hfull := allFrom_append hhead (by rwa [h50s])
  rw [hlen] at hfull
  unfold blockOK
  rw [hpre, hfull]; rfl

/-! Rejection by a piece: a chunk the per-block check rejects, or a block list whose adjacency fails,
makes `hybridOK` itself false. Controls use these to evaluate only the piece that fails. -/

theorem hybridOK_all {P : LweParams} {C : CostModel} {credit : Int} {Tnum Tden : Nat} {w : List Nat}
    {βT nr0 β0 : Nat} {blocks : List Block} (h : hybridOK P C credit Tnum Tden w βT nr0 β0 blocks = true) :
    blocksAdj P.n blocks = true ∧ blocks.all (blockOK P C credit Tnum Tden w βT nr0 β0) = true := by
  unfold hybridOK at h
  rw [blocksOK_eq_adj] at h
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem hybridOK_false_of_chunk {P : LweParams} {C : CostModel} {credit : Int} {Tnum Tden : Nat} {w : List Nat}
    {βT nr0 β0 : Nat} {blocks a c b : List Block} (hb : blocks = a ++ (c ++ b))
    (hc : hybridChunkOK P C credit Tnum Tden w βT nr0 β0 c = false) :
    hybridOK P C credit Tnum Tden w βT nr0 β0 blocks = false := by
  cases h : hybridOK P C credit Tnum Tden w βT nr0 β0 blocks with
  | false => rfl
  | true =>
    have hall := (hybridOK_all h).2
    rw [hb, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true] at hall
    rw [hybridChunkOK_eq, hall.2.1] at hc
    exact Bool.noConfusion hc

theorem hybridOK_false_of_adj {P : LweParams} {C : CostModel} {credit : Int} {Tnum Tden : Nat} {w : List Nat}
    {βT nr0 β0 : Nat} {blocks : List Block} (ha : blocksAdj P.n blocks = false) :
    hybridOK P C credit Tnum Tden w βT nr0 β0 blocks = false := by
  cases h : hybridOK P C credit Tnum Tden w βT nr0 β0 blocks with
  | false => rfl
  | true => rw [(hybridOK_all h).1] at ha; exact Bool.noConfusion ha

section Field

open Lean.Grind Std

attribute [local instance] Semiring.natCast Ring.intCast

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- `hybrid_cost_ge` from the forced evaluation. -/
theorem hybrid_cost_ge_fast (R : RealLog K) {P : LweParams} (C : CostModel) (hP : P.WF) {w : List Nat}
    {Tnum Tden βT nr0 β0 : Nat} {blocks : List Block}
    (h : hybridOKFast P C 0 Tnum Tden w βT nr0 β0 blocks = true)
    (g d β N : Nat) (mass : K) (hd : 0 < d) (hβ : 50 ≤ β) (hG : GuessList w g N mass) :
    (Tnum : K) / (Tden : K) ≤ Lattice.hybridCost R P C g d β N mass :=
  hybrid_cost_ge R C hP (by rw [← hybridOKFast_eq]; exact h) g d β N mass hd hβ hG

/-- `hybrid_cost_aut_ge` from the forced evaluation. -/
theorem hybrid_cost_aut_ge_fast (R : RealLog K) {P : LweParams} (C : CostModel) (hP : P.WF) {w : List Nat}
    {aut Tnum Tden βT nr0 β0 : Nat} {blocks : List Block} (haut : 0 < aut)
    (h : hybridOKFast P C (log2Hi aut) Tnum Tden w βT nr0 β0 blocks = true)
    (g d β N : Nat) (mass : K) (hd : 0 < d) (hβ : 50 ≤ β) (hG : GuessList w g N mass) :
    (Tnum : K) / (Tden : K) ≤ Lattice.hybridCostAut R P C aut g d β N mass :=
  hybrid_cost_aut_ge R C hP haut (by rw [← hybridOKFast_eq]; exact h) g d β N mass hd hβ hG

end Field

end Hfhss.ConcreteSecurity

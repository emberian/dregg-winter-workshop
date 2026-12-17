import Dsig.Verifier.IntMulCRun

/-! # The compiled batched tree reduction runs `batchTreeRed`

`Dsig.Verifier.IntMulC.layer` is layer `l` of a batched tree GKR over the token: `β` and its
powers, the batched claim, the cubic rounds, the children, the check `c' = eq(p, y*) Σ β^t a_t b_t`,
the line challenge `λ`, and the next state. `Dsig.Spine.IntMulSound.Trees.layer` is the same layer
as a composition of reductions.

* `layer_run`: on the challenges `β :: rs ++ [λ]` the reduction `Trees.layer` runs the children's
  check on the rounds' last claim and then the next state (`Trees.check`, `Trees.next`).
* `layer_spec`: the compiled layer at the model, from a token whose last entries are a batch's
  state at layer `l`, draws `β`, the rounds and `λ`, conjoins the children's check to its
  verdict, and ends its scratch list in the next state (point, claims, leaf points).
* `encBT`: a batch's state at layer `l` as the tail of the scratch list; `layer_sim`: the
  compiled layer runs `Trees.layer` from `encBT l` to `encBT (l + 1)` (`Sim`), `layer_mono`: it
  never turns a failed evaluation into one that holds.
* `sumW_ofNat`, `active_eq`, `rank_eq`: the compiled word sums, the active test and a tree's rank
  among the active ones are the numbers `Trees.rank` counts, given the depths (`rankN`).
-/

namespace Dsig.Verifier.IntMulCTreeRun

open Dsig.Spine.IntMulSound Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCRun
open Dsig.BinField (npow)
open Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- **A layer of the batch, on its challenges**: `β`, the rounds `rs` and `λ`. -/
theorem layer_run (Tr : Trees F) (tagR tagC l : Nat) (P : Strat F) (x : BT F) (β lam : F) (rs : List F)
    (h : rs.length = Tr.n + l) :
    (Tr.layer tagR tagC l).run P x (β :: rs ++ [lam]) =
      (Tr.check l ((x, β), rs,
          scRunC (fun p => P (β :: p) tagR) 3 [] (Tr.target l x β) rs) (P (β :: rs) tagC)).bind
        (fun o => Tr.next l (o.1, lam, vlineAt o.2.1 o.2.2 lam) []) := by
  have e1 : List.take (1 + (Tr.n + l)) (β :: (rs ++ [lam])) = β :: rs := by
    rw [Nat.add_comm, List.take_succ_cons, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e2 : List.drop (1 + (Tr.n + l)) (β :: (rs ++ [lam])) = [lam] := by
    rw [Nat.add_comm, List.drop_succ_cons, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; rfl
  simp only [Trees.layer, Red.comp, powRed, Red.step, scRedC, vlineRed]
  have e3 : List.take (1 + (Tr.n + l)) (β :: rs) = β :: rs := List.take_of_length_le (by simp; omega)
  simp [e1, e2, e3]
  cases Tr.check l ((x, β), rs, scRunC (fun p => P (β :: p) tagR) 3 [] (Tr.target l x β) rs) (P (β :: rs) tagC) <;> rfl

/-! ## The compiled layer's counts -/

section Counts

variable {env : Env F}

theorem sumW_ofNat (k : Nat) (f : UInt64 → UInt64) (hk : k < 2 ^ 64) :
    IntMulC.sumW (UInt64.ofNat k) f = UInt64.ofNat (((List.range k).map fun i => (f (UInt64.ofNat i)).toNat).sum) := by
  unfold IntMulC.sumW
  rw [loop_eq, u_ofNat hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, List.map_append, List.sum_append]
    simp [UInt64.ofNat_add, UInt64.ofNat_toNat]

/-- The trees of a batch active at layer `l` among the first `k`. -/
def rankN (dep : Nat → Nat) (l k : Nat) : Nat := ((List.range k).filter fun k' => decide (l < dep k')).length

theorem active_eq (second : Bool) (dep : Nat → Nat) (l k : Nat) (hl : l < 2 ^ 64)
    (hd : (IntMulC.depthOf (Model env) second (UInt64.ofNat k)).toNat = dep k) :
    IntMulC.active (H := Model env) second (UInt64.ofNat l) (UInt64.ofNat k) = decide (l < dep k) := by
  unfold IntMulC.active
  rw [← hd, decide_eq_decide.mpr (UInt64.ofNat_lt_iff hl)]

theorem rankN_succ (dep : Nat → Nat) (l k : Nat) :
    rankN dep l (k + 1) = rankN dep l k + (if l < dep k then 1 else 0) := by
  unfold rankN
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : l < dep k <;> simp [h]

theorem rank_eq (second : Bool) (dep : Nat → Nat) (l k : Nat) (hl : l < 2 ^ 64) (hk : k < 2 ^ 64)
    (hd : ∀ k', k' < k → (IntMulC.depthOf (Model env) second (UInt64.ofNat k')).toNat = dep k') :
    IntMulC.rank (H := Model env) second (UInt64.ofNat l) (UInt64.ofNat k) = UInt64.ofNat (rankN dep l k) := by
  unfold IntMulC.rank
  rw [sumW_ofNat k _ hk]
  congr 1
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (fun k' hk' => hd k' (by omega)), rankN_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [show (UInt64.ofNat k) = UInt64.ofNat k from rfl, active_eq second dep l k hl (hd k (by omega))]
    by_cases h : l < dep k <;> simp [h]

end Counts

/-! ## The compiled layer at the model -/

section Layer

variable {env : Env F}

theorem rankN_mono (dep : Nat → Nat) (l : Nat) : ∀ {a b : Nat}, a ≤ b → rankN dep l a ≤ rankN dep l b := by
  intro a b h
  induction b with
  | zero => rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · exact Nat.le_trans (ih (by omega)) (by rw [rankN_succ]; omega)
    · rw [show a = b + 1 by omega]; exact Nat.le_refl _

theorem rankN_lt (dep : Nat → Nat) (l k nt : Nat) (hk : k < nt) (ha : l < dep k) :
    rankN dep l k + 1 ≤ rankN dep l nt := by
  have := rankN_mono dep l (show k + 1 ≤ nt by omega)
  simp only [rankN_succ, ha, ite_true] at this; exact this

theorem getD_app3 (A B C : List F) (i : Nat) (h : i < B.length) :
    (A ++ B ++ C).getD (A.length + i) zero = B.getD i zero := by
  rw [List.append_assoc, getD_mid, getD_left _ _ _ h]

theorem tagNat (second : Bool) (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if second = true then UInt64.ofNat a else UInt64.ofNat b).toNat = if second = true then a else b := by
  cases second <;> simp [u_ofNat ha, u_ofNat hb]

/-- **The compiled layer at the model**: from a token whose last `stateSize` entries are a
batch's state at layer `l` (`sb` its first entry), layer `l` draws `β`, the `n + l` rounds and `λ`,
its verdict conjoins the children's check `c' = eq(p, y*) Σ β^t a_t b_t`, and its scratch list
ends in the next state: the point `y* ++ [λ]`, the line values of the trees that ran (the old
claims of the others), and the leaf points (the new point for the trees whose last layer this
was, the old ones else). -/
theorem layer_spec (t : Tok env) (second : Bool) (dep : Nat → Nat) (n nt D l : Nat)
    (hd : ∀ k, k < nt → (IntMulC.depthOf (Model env) second (UInt64.ofNat k)).toNat = dep k)
    (hSS : (n + l) + nt + nt * (n + D) ≤ t.s.length)
    (hL : t.s.length < 2 ^ 40) (hnD : n + D < 2 ^ 12) (hlD : l < D) (hnt : nt < 2 ^ 20)
    (hch : t.d + (n + l) + 2 ≤ env.ch.length)
    (sb : Nat) (hsb : t.s.length - ((n + l) + nt + nt * (n + D)) = sb)
    (β : F) (hβ : env.ch.getD t.d zero = β)
    (yv : F) (hyv : sumTo (fun k => if l < dep k then mul (npow β k) (t.s.getD (sb + n + l + k) zero) else zero) nt = yv)
    (rs : List F) (hrs : (env.ch.drop (t.d + 1)).take (n + l) = rs)
    (tagR : Nat) (htR : ((if second = true then 12 else 10 : UInt64)).toNat = tagR)
    (tagC : Nat) (htC : ((if second = true then 13 else 11 : UInt64)).toNat = tagC)
    (msg : List F) (hmsg : env.P (env.ch.take (t.d + 1 + (n + l))) tagC = msg)
    (sv : F) (hsvd : sumTo (fun k => if l < dep k then mul (npow β k)
      (mul (msg.getD (2 * rankN dep l k) zero) (msg.getD (2 * rankN dep l k + 1) zero)) else zero) nt = sv)
    (lam : F) (hlam : env.ch.getD (t.d + 1 + (n + l)) zero = lam) :
    let t' := IntMulC.layer (H := Model env) t second (UInt64.ofNat n) (UInt64.ofNat nt) (UInt64.ofNat D) (UInt64.ofNat l)
    t'.d = t.d + (n + l) + 2 ∧
    t'.ok = (t.ok && decide (scRunC (fun p => stratAt env (t.d + 1) p tagR) 3 [] yv rs
      = mul (eqPoints (vec t.s sb (n + l)) rs) sv)) ∧
    ∃ mid : List F, mid.length = 3 + nt + 6 * (n + l) + 2 * rankN dep l nt ∧ t'.s = t.s ++ mid ++ ((rs ++ [lam]) ++ (List.range nt).map (fun k =>
      if l < dep k then add (msg.getD (2 * rankN dep l k) zero)
        (mul lam (sub (msg.getD (2 * rankN dep l k + 1) zero) (msg.getD (2 * rankN dep l k) zero)))
      else t.s.getD (sb + n + l + k) zero) ++ (List.range nt).flatMap (fun k => (List.range (n + D)).map (fun q =>
        if dep k = l + 1 then (if q < n + l + 1 then (rs ++ [lam]).getD q zero else zero)
        else t.s.getD (sb + n + l + nt + k * (n + D) + q) zero))) := by
  intro t'
  show (IntMulC.layer (H := Model env) t second _ _ _ _).d = _ ∧ (IntMulC.layer (H := Model env) t second _ _ _ _).ok = _ ∧ _
  generalize hQ : (fun p => stratAt env (t.d + 1) p tagR) = Q
  delta IntMulC.layer
  extract_lets s0 yB lpB t1 bH pwB t2 y rB t3 nA cB t4 ysB t5 e s t6 t7 lH npB t8 t9
  have hnl : n + l < D + n := by omega
  have hSSb : nt * (n + D) < 2 ^ 33 := by
    have := Nat.mul_le_mul (Nat.le_of_lt hnt) (Nat.le_of_lt hnD); omega
  have hs0 : s0 = UInt64.ofNat sb := by
    simp only [s0, len_def, IntMulC.stateSize]
    rw [← hsb, UInt64.ofNat_sub hSS]
    simp only [UInt64.ofNat_add, UInt64.ofNat_mul]
  have hyB : yB = UInt64.ofNat (sb + n + l) := by simp only [yB, hs0, UInt64.ofNat_add]
  have hlpB : lpB = UInt64.ofNat (sb + n + l + nt) := by simp only [lpB, hyB, UInt64.ofNat_add]
  have ht1 : t1 = ({ s := t.s ++ [β], d := t.d + 1, ok := t.ok } : St F) := by
    simp only [t1, draw_def, hβ]
  have hbH : bH = UInt64.ofNat t.s.length := by
    simp only [bH, ht1, len_def, List.length_append, List.length_singleton]
    rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_sub (by omega)]; rfl
  have hpwB : pwB = UInt64.ofNat (t.s.length + 1) := by
    simp only [pwB, ht1, len_def, List.length_append, List.length_singleton]
  have ht2 : t2 = ({ s := t.s ++ [β] ++ (List.range nt).map (npow β), d := t.d + 1, ok := t.ok } : St F) := by
    simp only [t2]
    rw [ht1]
    refine (pushAll_eq _ _ _ (npow β) ?_).trans (by rw [u_ofNat (by omega)])
    intro k hk
    rw [u_ofNat (by omega)] at hk
    rw [u_beq0 k (by omega)]
    rcases k with _ | k
    · rfl
    · simp only [Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ite_false, get_def, mul_def, hbH, hpwB]
      have e1 : (UInt64.ofNat (t.s.length + 1) + UInt64.ofNat (k + 1) - 1).toNat = t.s.length + 1 + k := by
        rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, ← UInt64.ofNat_sub (by omega),
          u_ofNat (by omega)]; omega
      rw [e1, u_ofNat (by omega)]
      have g1 : (t.s ++ [β] ++ (List.range (k + 1)).map (npow β)).getD t.s.length zero = β := by
        rw [List.append_assoc, show t.s.length = t.s.length + 0 from rfl, getD_mid]
        rfl
      have g2 : (t.s ++ [β] ++ (List.range (k + 1)).map (npow β)).getD (t.s.length + 1 + k) zero = npow β k := by
        rw [show t.s.length + 1 + k = (t.s ++ [β]).length + k by simp, getD_mid, getD_range_map _ _ _ (by omega)]
      rw [g1, g2]
      rfl
  have hsbL : sb + n + l + nt + nt * (n + D) = t.s.length := by omega
  have hy : (y : F) = sumTo (fun k => if l < dep k then mul (npow β k) (t.s.getD (sb + n + l + k) zero) else zero) nt := by
    simp only [y]
    rw [sum_eq, u_ofNat (by omega)]
    apply sumTo_congr
    intro k hk
    rw [active_eq second dep l k (by omega) (hd k hk)]
    by_cases h : l < dep k
    · simp only [h, decide_true, ite_true, mul_def, get_def, ht2, hpwB, hyB]
      rw [← UInt64.ofNat_add, ← UInt64.ofNat_add, u_ofNat (by omega), u_ofNat (by omega),
        show t.s.length + 1 + k = (t.s ++ [β]).length + k by simp, getD_mid, getD_range_map _ _ _ hk,
        List.append_assoc, getD_left _ _ _ (by omega)]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, zero_def]
  rw [hyv] at hy
  have hrsl : rs.length = n + l := by rw [← hrs]; simp only [List.length_take, List.length_drop]; omega
  have ht3 : t3 = (⟨t.s ++ [β] ++ (List.range nt).map (npow β) ++ (yv :: rBlock Q 3 [] yv rs),
      t.d + 1 + (n + l), t.ok⟩ : St F) := by
    simp only [t3]
    rw [show UInt64.ofNat n + UInt64.ofNat l = UInt64.ofNat (n + l) from (UInt64.ofNat_add n l).symm, ht2]
    rw [show (y : Model env) = yv from hy]
    rw [cubicRounds_eq _ _ _ _ (by simp only; omega) (by simp; omega)]
    simp only [roundsSt, List.take_take, Nat.min_self, hrs, htR, hQ]
    rw [List.take_of_length_le (by omega)]
  have hrk : rankN dep l nt ≤ nt := by
    unfold rankN; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hnA : nA = UInt64.ofNat (rankN dep l nt) :=
    rank_eq second dep l nt (by omega) (by omega) hd
  have hS3 : (t.s ++ [β] ++ (List.range nt).map (npow β) ++ (yv :: rBlock Q 3 [] yv rs)).length
      = t.s.length + 1 + nt + 1 + 5 * (n + l) := by
    simp [rBlock_length, hrsl]; omega
  generalize hS3d : t.s ++ [β] ++ (List.range nt).map (npow β) ++ (yv :: rBlock Q 3 [] yv rs) = S3 at ht3 hS3
  have hcB : cB = UInt64.ofNat S3.length := by simp only [cB, ht3, len_def]
  have ht4 : t4 = (⟨S3 ++ (List.range (2 * rankN dep l nt)).map (fun i => msg.getD i zero),
      t.d + 1 + (n + l), t.ok⟩ : St F) := by
    simp only [t4, ht3, recv_def, htC, hmsg, hnA]
    rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ← UInt64.ofNat_mul, u_ofNat (by omega)]
  generalize hmsgs : (List.range (2 * rankN dep l nt)).map (fun i => msg.getD i zero) = msgs at ht4
  have hmsgsl : msgs.length = 2 * rankN dep l nt := by rw [← hmsgs]; simp
  have hysB : ysB = UInt64.ofNat (S3.length + msgs.length) := by simp only [ysB, ht4, len_def, List.length_append]
  have ht5 : t5 = (⟨S3 ++ msgs ++ rs, t.d + 1 + (n + l), t.ok⟩ : St F) := by
    simp only [t5, ht4]
    have hrB : rB = UInt64.ofNat (t.s ++ [β] ++ (List.range nt).map (npow β)).length := by
      simp only [rB, ht2, len_def]
    rw [hrB, show (5 : UInt64) = UInt64.ofNat (3 + 2) from rfl,
      show UInt64.ofNat n + UInt64.ofNat l = UInt64.ofNat rs.length by rw [hrsl, UInt64.ofNat_add]]
    rw [pointOf_rounds (env := env) ⟨S3 ++ msgs, t.d + 1 + (n + l), t.ok⟩ (t.s ++ [β] ++ (List.range nt).map (npow β))
      msgs Q 3 [] yv rs (by rw [← hS3d]; try simp) (by simp [hS3, hmsgsl, hrsl]; try omega)]
  have he : (e : F) = eqPoints (vec t.s sb (n + l)) rs := by
    simp only [e, ht5, hs0, hysB]
    rw [show UInt64.ofNat n + UInt64.ofNat l = UInt64.ofNat (n + l) from (UInt64.ofNat_add n l).symm,
      eqPts_eq _ _ _ _ (by rw [u_ofNat (by omega), u_ofNat (by omega)]; omega)
        (by rw [u_ofNat (by simp [hS3, hmsgsl]; omega), u_ofNat (by omega)]; simp [hS3, hmsgsl]; omega)]
    simp only
    rw [u_ofNat (by omega), u_ofNat (by simp [hS3, hmsgsl]; omega), u_ofNat (by omega),
      show (S3.length + msgs.length) = (S3 ++ msgs).length + 0 by simp, vec_mid, vec_left _ _ _ _ (by simp [hS3]; omega),
      vec_left _ _ _ _ (by simp [hS3]; omega)]
    rw [← hS3d]
    simp only [List.append_assoc]
    rw [vec_left _ _ _ _ (by omega)]
    congr 1
    rw [← hrsl]
    have := vec_range_map (fun j => rs.getD j zero) rs.length
    rw [map_getD_range] at this
    exact this
  have hsv : (s : F) = sumTo (fun k => if l < dep k then mul (npow β k)
      (mul (msg.getD (2 * rankN dep l k) zero) (msg.getD (2 * rankN dep l k + 1) zero)) else zero) nt := by
    simp only [s]
    rw [sum_eq, u_ofNat (by omega)]
    apply sumTo_congr
    intro k hk
    rw [active_eq second dep l k (by omega) (hd k hk)]
    by_cases h : l < dep k
    · have hr := rankN_lt dep l k nt hk h
      have hrk' : rankN dep l k ≤ k := by
        unfold rankN; exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (List.length_range))
      simp only [h, decide_true, ite_true, mul_def, get_def, ht5, hpwB, hcB]
      rw [rank_eq second dep l k (by omega) (by omega) (fun k' hk' => hd k' (by omega))]
      rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ← UInt64.ofNat_mul, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
        show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add,
        u_ofNat (by omega), u_ofNat (by omega), u_ofNat (by omega)]
      have g1 : (S3 ++ msgs ++ rs).getD (t.s.length + 1 + k) zero = npow β k := by
        rw [List.append_assoc, getD_left _ _ _ (by omega), ← hS3d,
          getD_left _ _ _ (by simp; omega),
          show t.s.length + 1 + k = (t.s ++ [β]).length + k by simp, getD_mid, getD_range_map _ _ _ hk]
      have g2 : ∀ i, i < 2 * rankN dep l nt → (S3 ++ msgs ++ rs).getD (S3.length + i) zero = msg.getD i zero := by
        intro i hi
        rw [List.append_assoc, getD_mid, getD_left _ _ _ (by omega), ← hmsgs, getD_range_map _ _ _ hi]
      rw [g1, g2 _ (by omega), Nat.add_assoc, g2 _ (by omega)]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, zero_def]
  have htop : (IntMulC.top (H := Model env) t3 : F) = scRunC Q 3 [] yv rs := by
    unfold IntMulC.top
    rw [ht3, show (1 : UInt64) = UInt64.ofNat 1 from rfl, get_back _ 1 (by simp; omega) (by simp; omega)]
    simp only
    rw [← hS3d, show (t.s ++ [β] ++ (List.range nt).map (npow β) ++ (yv :: rBlock Q 3 [] yv rs)).length - 1
      = (t.s ++ [β] ++ (List.range nt).map (npow β)).length + (3 + 2) * rs.length by
        simp [rBlock_length]; omega, getD_mid, rBlock_claim]
  rw [hsvd] at hsv
  have ht6 : t6 = (⟨S3 ++ msgs ++ rs, t.d + 1 + (n + l),
      t.ok && decide (scRunC Q 3 [] yv rs = mul (eqPoints (vec t.s sb (n + l)) rs) sv)⟩ : St F) := by
    simp only [t6, ht5, assertZero_def, sub_def, mul_def, htop, he, hsv]
    congr 2
    simp only [LawfulIntegralDomain.sub_eq_zero_iff]
  generalize hok : (t.ok && decide (scRunC Q 3 [] yv rs = mul (eqPoints (vec t.s sb (n + l)) rs) sv)) = ok' at ht6
  have ht7 : t7 = (⟨S3 ++ msgs ++ rs ++ [lam], t.d + (n + l) + 2, ok'⟩ : St F) := by
    simp only [t7, ht6, draw_def, hlam]
    congr 1; omega
  have hS5 : (S3 ++ msgs ++ rs).length = S3.length + msgs.length + (n + l) := by simp [hrsl]; omega
  have hlH : lH = UInt64.ofNat (S3 ++ msgs ++ rs).length := by
    simp only [lH, ht7, len_def, List.length_append, List.length_singleton]
    rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_sub (by omega)]; rfl
  have hnpB : npB = UInt64.ofNat ((S3 ++ msgs ++ rs).length + 1) := by
    simp only [npB, ht7, len_def, List.length_append, List.length_singleton]
  generalize hS5d : S3 ++ msgs ++ rs = S5 at ht7 hS5 hlH hnpB
  have hS5r : ∀ j, j < n + l → S5.getD (S3.length + msgs.length + j) zero = rs.getD j zero := by
    intro j hj; rw [← hS5d, show S3.length + msgs.length + j = (S3 ++ msgs).length + j by simp, getD_mid]
  have ht8 : t8 = (⟨S5 ++ [lam] ++ (rs ++ [lam]), t.d + (n + l) + 2, ok'⟩ : St F) := by
    simp only [t8, ht7]
    rw [show UInt64.ofNat n + UInt64.ofNat l + 1 = UInt64.ofNat (rs ++ [lam]).length by
      simp [hrsl, UInt64.ofNat_add]]
    refine (pushAll_eq _ _ _ (fun j => (rs ++ [lam]).getD j zero) ?_).trans (by
      rw [u_ofNat (by simp; omega), map_getD_range])
    intro j hj
    rw [u_ofNat (by simp; omega)] at hj
    simp only [List.length_append, List.length_singleton, hrsl] at hj
    simp only [get_def]
    have hlt : ∀ a b : Nat, a < 2 ^ 40 → b < 2 ^ 40 → (UInt64.ofNat a < UInt64.ofNat b ↔ a < b) := by
      intro a b ha hb
      exact UInt64.ofNat_lt_iff_lt (by unfold UInt64.size; omega) (by unfold UInt64.size; omega)
    have hlen8 : (S5 ++ [lam]).length = S5.length + 1 := by simp
    by_cases hjl : j < n + l
    · rw [← UInt64.ofNat_add, if_pos ((hlt _ _ (by omega) (by omega)).2 hjl), hysB, ← UInt64.ofNat_add,
        u_ofNat (by omega), getD_left _ _ _ (by rw [hlen8]; omega), getD_left _ _ _ (by omega),
        hS5r j hjl, getD_left _ _ _ (by omega)]
    · rw [← UInt64.ofNat_add, if_neg (fun h => hjl ((hlt _ _ (by omega) (by omega)).1 h)), hlH,
        u_ofNat (by omega), getD_left _ _ _ (by rw [hlen8]; omega), show S5.length = S5.length + 0 from rfl,
        getD_mid, show j = rs.length + 0 by omega, getD_mid]
  have hS5m : ∀ i, i < 2 * rankN dep l nt → S5.getD (S3.length + i) zero = msg.getD i zero := by
    intro i hi
    rw [← hS5d, List.append_assoc, getD_mid, getD_left _ _ _ (by omega), ← hmsgs, getD_range_map _ _ _ hi]
  have hS5t : ∀ i, i < t.s.length → S5.getD i zero = t.s.getD i zero := by
    intro i hi
    rw [← hS5d, ← hS3d]
    simp only [List.append_assoc]
    rw [getD_left _ _ _ hi]
  have hlen9 : (S5 ++ [lam] ++ (rs ++ [lam])).length = S5.length + 1 + (n + l + 1) := by simp [hrsl]; omega
  have ht9 : t9 = (⟨S5 ++ [lam] ++ (rs ++ [lam]) ++ (List.range nt).map (fun k =>
      if l < dep k then add (msg.getD (2 * rankN dep l k) zero)
        (mul lam (sub (msg.getD (2 * rankN dep l k + 1) zero) (msg.getD (2 * rankN dep l k) zero)))
      else t.s.getD (sb + n + l + k) zero), t.d + (n + l) + 2, ok'⟩ : St F) := by
    simp only [t9, ht8]
    refine (pushAll_eq _ _ _ _ ?_).trans (by rw [u_ofNat (by omega)])
    intro k hk
    rw [u_ofNat (by omega)] at hk
    rw [active_eq second dep l k (by omega) (hd k hk)]
    have bigS5 : ∀ (R : List F) i, i < S5.length → (S5 ++ [lam] ++ (rs ++ [lam]) ++ R).getD i zero = S5.getD i zero := by
      intro R i hi
      rw [getD_left _ _ _ (by rw [hlen9]; omega), List.append_assoc, getD_left _ _ _ hi]
    have bigLam : ∀ (R : List F), (S5 ++ [lam] ++ (rs ++ [lam]) ++ R).getD S5.length zero = lam := by
      intro R
      rw [getD_left _ _ _ (by rw [hlen9]; omega), List.append_assoc, show S5.length = S5.length + 0 from rfl, getD_mid]
      rfl
    by_cases h : l < dep k
    · have hr := rankN_lt dep l k nt hk h
      simp only [h, decide_true, ite_true, get_def, add_def, mul_def, sub_def, hcB, hlH]
      rw [rank_eq second dep l k (by omega) (by omega) (fun k' hk' => hd k' (by omega))]
      rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, ← UInt64.ofNat_mul, ← UInt64.ofNat_add,
        show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add,
        u_ofNat (by omega), u_ofNat (by omega), u_ofNat (by omega),
        bigLam, bigS5 _ (S3.length + 2 * rankN dep l k) (by omega), bigS5 _ (S3.length + 2 * rankN dep l k + 1) (by omega),
        hS5m _ (by omega), Nat.add_assoc, hS5m _ (by omega)]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, get_def, hyB]
      rw [← UInt64.ofNat_add, u_ofNat (by omega), bigS5 _ _ (by omega), hS5t _ (by omega)]
  have hlen9' : (S5 ++ [lam] ++ (rs ++ [lam]) ++ (List.range nt).map (fun k =>
      if l < dep k then add (msg.getD (2 * rankN dep l k) zero)
        (mul lam (sub (msg.getD (2 * rankN dep l k + 1) zero) (msg.getD (2 * rankN dep l k) zero)))
      else t.s.getD (sb + n + l + k) zero)).length = S5.length + 1 + (n + l + 1) + nt := by simp [hrsl]; omega
  generalize hS9 : S5 ++ [lam] ++ (rs ++ [lam]) ++ (List.range nt).map (fun k =>
      if l < dep k then add (msg.getD (2 * rankN dep l k) zero)
        (mul lam (sub (msg.getD (2 * rankN dep l k + 1) zero) (msg.getD (2 * rankN dep l k) zero)))
      else t.s.getD (sb + n + l + k) zero) = S9 at ht9 hlen9'
  have hmid : S9 = t.s ++ ([β] ++ (List.range nt).map (npow β) ++ (yv :: rBlock Q 3 [] yv rs) ++ msgs ++ rs ++ [lam])
      ++ ((rs ++ [lam]) ++ (List.range nt).map (fun k =>
      if l < dep k then add (msg.getD (2 * rankN dep l k) zero)
        (mul lam (sub (msg.getD (2 * rankN dep l k + 1) zero) (msg.getD (2 * rankN dep l k) zero)))
      else t.s.getD (sb + n + l + k) zero)) := by
    rw [← hS9, ← hS5d, ← hS3d]; simp [List.append_assoc]
  have hS9r : ∀ q, q < n + l + 1 → S9.getD (S5.length + 1 + q) zero = (rs ++ [lam]).getD q zero := by
    intro q hq
    rw [← hS9, getD_left (S5 ++ [lam] ++ (rs ++ [lam])) _ _ (by simp only [List.length_append, List.length_singleton, hrsl]; omega),
      show S5.length + 1 + q = (S5 ++ [lam]).length + q by simp, getD_mid]
  have hS9t : ∀ i, i < t.s.length → S9.getD i zero = t.s.getD i zero := by
    intro i hi
    rw [hmid, List.append_assoc, getD_left _ _ _ hi]
  have hbeq : ∀ k, k < nt → (IntMulC.depthOf (Model env) second (UInt64.ofNat k) == UInt64.ofNat l + 1)
      = decide (dep k = l + 1) := by
    intro k hk
    have hdk : IntMulC.depthOf (Model env) second (UInt64.ofNat k) = UInt64.ofNat (dep k) := by
      rw [← hd k hk, UInt64.ofNat_toNat]
    rw [hdk, show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add]
    have hdl : dep k < 2 ^ 64 := by rw [← hd k hk]; exact UInt64.toNat_lt _
    by_cases h : dep k = l + 1
    · simp [h]
    · simp only [h, decide_false]
      rw [beq_eq_false_iff_ne]
      intro he
      apply h
      have := congrArg UInt64.toNat he
      rwa [u_ofNat hdl, u_ofNat (by omega)] at this
  have hfin : IntMulC.loop (UInt64.ofNat nt) (fun (t' : Tok env) (k : UInt64) =>
      IntMulC.pushAll (H := Model env) t' (UInt64.ofNat n + UInt64.ofNat D) fun (t'' : Tok env) (q : UInt64) =>
        if (IntMulC.depthOf (Model env) second k == UInt64.ofNat l + 1) = true then
          (if q < UInt64.ofNat n + UInt64.ofNat l + 1 then IntMulC.Ops.get t'' (npB + q) else IntMulC.zero)
        else IntMulC.Ops.get t'' (lpB + k * (UInt64.ofNat n + UInt64.ofNat D) + q)) 0 t9
      = (⟨S9 ++ (List.range nt).flatMap (fun k => (List.range (n + D)).map (fun q =>
        if dep k = l + 1 then (if q < n + l + 1 then (rs ++ [lam]).getD q zero else zero)
        else t.s.getD (sb + n + l + nt + k * (n + D) + q) zero)), t.d + (n + l) + 2, ok'⟩ : St F) := by
    rw [ht9]
    refine (loop_blocks _ _ _ _ ?_).trans (by rw [u_ofNat (by omega)])
    intro k hk
    rw [u_ofNat (by omega)] at hk
    simp only []
    rw [show UInt64.ofNat n + UInt64.ofNat D = UInt64.ofNat (n + D) from (UInt64.ofNat_add n D).symm]
    refine (pushAll_eq _ _ _ (fun q => if dep k = l + 1 then (if q < n + l + 1 then (rs ++ [lam]).getD q zero else zero)
          else t.s.getD (sb + n + l + nt + k * (n + D) + q) zero) ?_).trans ?_
    · intro q hq
      rw [u_ofNat (by omega)] at hq
      have hkq : k * (n + D) + q < nt * (n + D) := by
        have := Nat.mul_le_mul_right (n + D) (show k + 1 ≤ nt by omega)
        rw [Nat.succ_mul] at this; omega
      have hcmp : ∀ a b : Nat, a < 2 ^ 40 → b < 2 ^ 40 → (UInt64.ofNat a < UInt64.ofNat b ↔ a < b) := fun a b ha hb =>
        UInt64.ofNat_lt_iff_lt (by unfold UInt64.size; omega) (by unfold UInt64.size; omega)
      have hq1e : (UInt64.ofNat q < UInt64.ofNat n + UInt64.ofNat l + 1) = (UInt64.ofNat q < UInt64.ofNat (n + l + 1)) := by
        rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, ← UInt64.ofNat_add]
      rw [hbeq k hk]
      by_cases hk1 : dep k = l + 1
      · simp only [hk1, decide_true, ite_true]
        by_cases hq1 : q < n + l + 1
        · rw [if_pos (by rw [hq1e]; exact (hcmp _ _ (by omega) (by omega)).2 hq1), if_pos hq1, get_def, hnpB]
          dsimp only
          rw [← UInt64.ofNat_add, u_ofNat (by omega), List.append_assoc, getD_left S9 _ _ (by omega), hS9r _ hq1]
        · rw [if_neg (by rw [hq1e]; exact fun h => hq1 ((hcmp _ _ (by omega) (by omega)).1 h)), if_neg hq1]; rfl
      · simp only [hk1, decide_false, Bool.false_eq_true, ite_false, get_def, hlpB]
        rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
          u_ofNat (by omega), List.append_assoc, getD_left S9 _ _ (by omega), hS9t _ (by omega)]
    · rw [u_ofNat (by omega), List.range_succ, List.flatMap_append]
      simp [List.append_assoc]
  refine ⟨by rw [hfin], by rw [hfin], [β] ++ (List.range nt).map (npow β) ++ (yv :: rBlock Q 3 [] yv rs) ++ msgs ++ rs ++ [lam],
    by simp [rBlock_length, hrsl, hmsgsl]; omega, ?_⟩
  show (IntMulC.loop _ _ 0 t9).s = _
  rw [hfin, hmid]
  simp [List.append_assoc]
end Layer

/-! ## The layer as a phase -/

section LayerSim

variable {env : Env F}

theorem layer_mono (second : Bool) (n nt D l : UInt64) :
    Mono env (fun t => IntMulC.layer (H := Model env) t second n nt D l) := by
  intro t h
  change (IntMulC.layer (H := Model env) t second n nt D l).ok = true at h
  revert h
  delta IntMulC.layer
  extract_lets s0 yB lpB t1 bH pwB t2 y rB t3 nA cB t4 ysB t5 e s t6 t7 lH npB t8 t9
  intro h
  rw [loop_ok_eq _ _ St.ok (fun a i => pushAll_ok _ _ _) 0 t9] at h
  simp only [t9, t8, t7, t6, t5, t4, t3, t2, t1, pushAll_ok, draw_def, assertZero_ok, pointOf_ok, recv_def,
    cubicRounds_ok, Bool.and_eq_true] at h
  exact h.1

theorem take_split (l : List F) (d N : Nat) (h : d + N + 2 ≤ l.length) :
    (l.drop d).take (N + 2) = l.getD d zero :: ((l.drop (d + 1)).take N ++ [l.getD (d + 1 + N) zero]) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_take, List.length_drop] at h1
    rcases i with _ | i
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show d < l.length by omega)]
    · simp only [List.getElem_take, List.getElem_drop, List.getElem_cons_succ]
      by_cases hi : i < N
      · rw [List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
      · rw [List.getElem_append_right (by simp; omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show d + 1 + N < l.length by omega)]
        congr 1; simp at hi ⊢; omega

theorem ext_getD (A B : List F) (hl : A.length = B.length)
    (h : ∀ i, i < A.length → A.getD i zero = B.getD i zero) : A = B := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this

theorem vec_self (A : List F) : vec A 0 A.length = A := by
  have := vec_range_map (fun j => A.getD j zero) A.length
  rwa [map_getD_range] at this

/-- What one layer can add to the scratch list. -/
def growth (n nt D : Nat) : Nat := 4 + 4 * nt + 7 * (n + D) + nt * (n + D)

/-- **A batch's state at layer `l` in the scratch list**: its last `stateSize` entries are the
point (`n + l` entries), the claims of the trees still running (by index) and the leaf claims of
the trees done (the claim in the claims block, the point in the tree's block), and the list has
room for the remaining layers below `cap`. -/
def encBT (cap : Nat) (dep : Nat → Nat) (n nt D l : Nat) (t : Tok env) (x : BT F) : Prop :=
  (n + l) + nt + nt * (n + D) ≤ t.s.length ∧ t.s.length + (D - l) * growth n nt D < cap ∧
  x.1 = vec t.s (t.s.length - ((n + l) + nt + nt * (n + D))) (n + l) ∧
  (∀ k, k < nt → l < dep k →
    x.2.1 k = t.s.getD (t.s.length - ((n + l) + nt + nt * (n + D)) + n + l + k) zero) ∧
  (∀ k, k < nt → dep k ≤ l →
    (x.2.2 k).2 = t.s.getD (t.s.length - ((n + l) + nt + nt * (n + D)) + n + l + k) zero ∧
    (x.2.2 k).1 = vec t.s (t.s.length - ((n + l) + nt + nt * (n + D)) + n + l + nt + k * (n + D)) (n + dep k))

theorem stratAt_cons (d : Nat) (β : F) (p : List F) (h : d < env.ch.length) (hβ : env.ch.getD d zero = β) :
    stratAt env d (β :: p) = stratAt env (d + 1) p := by
  unfold stratAt
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] at hβ
  rw [hβ]; simp

theorem layer_N (Tr : Trees F) (tagR tagC l : Nat) : (Tr.layer tagR tagC l).N = Tr.n + l + 2 := by
  simp only [Trees.layer, Red.comp_N]; show 1 + 0 + (Tr.n + l) + 0 + (1 + 0) = _; omega

/-- **The compiled layer runs `Trees.layer`** from the batch state at layer `l` to the one at
layer `l + 1`. -/
theorem layer_sim (cap : Nat) (hcap : cap ≤ 2 ^ 40) (Tr : Trees F) (second : Bool) (n nt D l tagR tagC : Nat) (hTn : Tr.n = n) (hTT : Tr.T = nt)
    (hd : ∀ k, k < nt → (IntMulC.depthOf (Model env) second (UInt64.ofNat k)).toNat = Tr.d k)
    (hnD : n + D < 2 ^ 12) (hlD : l < D) (hnt : nt < 2 ^ 20)
    (htR : ((if second = true then 12 else 10 : UInt64)).toNat = tagR)
    (htC : ((if second = true then 13 else 11 : UInt64)).toNat = tagC) :
    Sim env (Tr.layer tagR tagC l) (encBT cap Tr.d n nt D l) (encBT cap Tr.d n nt D (l + 1))
      (fun t => IntMulC.layer (H := Model env) t second (UInt64.ofNat n) (UInt64.ofNat nt) (UInt64.ofNat D)
        (UInt64.ofNat l)) := by
  refine ⟨layer_mono _ _ _ _ _, ?_⟩
  intro t x hx hN
  obtain ⟨hSS, hfit, hx1, hx2, hx3⟩ := hx
  rw [layer_N, hTn] at hN ⊢
  have hG : growth n nt D ≤ (D - l) * growth n nt D := Nat.le_mul_of_pos_left _ (by omega)
  generalize hsb : t.s.length - ((n + l) + nt + nt * (n + D)) = sb at hx1 hx2 hx3
  generalize hβ : env.ch.getD t.d zero = β
  generalize hrs : (env.ch.drop (t.d + 1)).take (n + l) = rs
  generalize hlam : env.ch.getD (t.d + 1 + (n + l)) zero = lam
  generalize hmsg : env.P (env.ch.take (t.d + 1 + (n + l))) tagC = msg
  have hrsl : rs.length = n + l := by rw [← hrs]; simp only [List.length_take, List.length_drop]; omega
  obtain ⟨hd', hok, mid, hmidl, hs⟩ := layer_spec t second Tr.d n nt D l hd hSS (by omega) hnD hlD hnt (by omega) sb hsb
    β hβ _ rfl rs hrs tagR htR tagC htC msg hmsg _ rfl lam hlam
  rw [take_split _ _ _ (by omega), hβ, hrs, hlam]
  have hQ : (fun p => stratAt env t.d (β :: p) tagR) = fun p => stratAt env (t.d + 1) p tagR := by
    funext p; rw [stratAt_cons t.d β p (by omega) hβ]
  have hM : stratAt env t.d (β :: rs) tagC = msg := by
    rw [stratAt_cons t.d β rs (by omega) hβ, ← hmsg, ← hrs]; unfold stratAt; rw [← List.take_add]
  have htarget : Tr.target l x β = sumTo (fun k => if l < Tr.d k then mul (npow β k)
      (t.s.getD (sb + n + l + k) zero) else zero) nt := by
    unfold Trees.target; rw [hTT]
    apply sumTo_congr; intro k hk
    by_cases h : l < Tr.d k
    · simp only [h, ite_true, hx2 k hk h]
    · simp only [h, ite_false]
  rw [← List.cons_append, layer_run Tr tagR tagC l _ x β lam rs (by rw [hrsl, hTn]), hQ, hM, htarget]
  generalize hc' : scRunC (fun p => stratAt env (t.d + 1) p tagR) 3 []
    (sumTo (fun k => if l < Tr.d k then mul (npow β k) (t.s.getD (sb + n + l + k) zero) else zero) nt) rs = c' at hok
  have hx1l : x.1.length = n + l := by rw [hx1, vec_length]
  rw [← hx1] at hok
  have hrk : ∀ k, Tr.rank l k = rankN Tr.d l k := fun _ => rfl
  simp only [Trees.check, Trees.next, hrsl, hTn, hTT, true_and, hrk, hx1l] at ⊢
  by_cases hc : c' = mul (eqPoints x.1 rs) (sumTo (fun t => if l < Tr.d t then mul (npow β t)
      (mul (msg.getD (2 * rankN Tr.d l t) zero) (msg.getD (2 * rankN Tr.d l t + 1) zero)) else zero) nt)
  · rw [if_pos hc]
    simp only [Option.bind_some]
    rw [if_pos hx1l]
    simp only [Option.isSome_some, Bool.and_true]
    refine ⟨by rw [hok, decide_eq_true hc, Bool.and_true], ?_⟩
    intro b hb
    cases hb
    refine ⟨by rw [hd']; omega, ?_⟩
    have hrk : rankN Tr.d l nt ≤ nt := by
      unfold rankN; exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
    generalize hB : (fun k => (List.range (n + D)).map (fun q =>
        if Tr.d k = l + 1 then (if q < n + l + 1 then (rs ++ [lam]).getD q zero else zero)
        else t.s.getD (sb + n + l + nt + k * (n + D) + q) zero)) = B at hs
    have hBl : ∀ k, (B k).length = n + D := by intro k; rw [← hB]; simp
    generalize hC : (List.range nt).map (fun k =>
      if l < Tr.d k then add (msg.getD (2 * rankN Tr.d l k) zero)
        (mul lam (sub (msg.getD (2 * rankN Tr.d l k + 1) zero) (msg.getD (2 * rankN Tr.d l k) zero)))
      else t.s.getD (sb + n + l + k) zero) = C at hs
    have hCl : C.length = nt := by rw [← hC]; simp
    generalize hT : IntMulC.layer (H := Model env) t second (UInt64.ofNat n) (UInt64.ofNat nt) (UInt64.ofNat D)
      (UInt64.ofNat l) = T at hs hd'
    have hTL : (rs ++ [lam] ++ C ++ (List.range nt).flatMap B).length = (n + (l + 1)) + nt + nt * (n + D) := by
      simp only [List.length_append, List.length_singleton, hrsl, hCl, flatMap_length B (n + D) hBl]; omega
    have hlenT : T.s.length = t.s.length + mid.length + ((n + (l + 1)) + nt + nt * (n + D)) := by
      rw [hs, List.length_append, List.length_append, hTL]
    have hsb' : T.s.length - ((n + (l + 1)) + nt + nt * (n + D)) = (t.s ++ mid).length := by
      rw [hlenT, List.length_append]; omega
    have hTs : T.s = (t.s ++ mid) ++ (rs ++ [lam] ++ C ++ (List.range nt).flatMap B) := by
      rw [hs]; try simp only [List.append_assoc]
    unfold encBT
    rw [hsb']
    have hgrow : mid.length + ((n + (l + 1)) + nt + nt * (n + D)) ≤ growth n nt D := by
      unfold growth; rw [hmidl]; omega
    have hDl : D - l = (D - (l + 1)) + 1 := by omega
    rw [hDl, Nat.succ_mul] at hfit
    refine ⟨by rw [hlenT]; omega, by rw [hlenT]; omega, ?_, ?_, ?_⟩
    · have hrl1 : (rs ++ [lam]).length = n + (l + 1) := by simp [hrsl]; omega
      rw [hTs, show (t.s ++ mid).length = (t.s ++ mid).length + 0 from rfl, vec_mid, ← hrl1, List.append_assoc,
        vec_left _ _ _ _ (by omega), vec_self]
    · intro k hk hlk
      rw [hTs, show (t.s ++ mid).length + n + (l + 1) + k = (t.s ++ mid).length + ((rs ++ [lam]).length + k) by
        simp [hrsl]; omega, getD_mid, List.append_assoc, getD_mid, getD_left _ _ _ (by omega), ← hC,
        getD_range_map _ _ _ hk, if_pos (by omega)]
      rfl
    · intro k hk hlk
      have hpos : (t.s ++ mid).length + n + (l + 1) + nt + k * (n + D)
          = (t.s ++ mid).length + ((rs ++ [lam] ++ C).length + (k * (n + D) + 0)) := by
        simp [hrsl, hCl]; omega
      by_cases hk1 : Tr.d k = l + 1
      · simp only [hk1, ite_true]
        refine ⟨?_, ?_⟩
        · rw [hTs, show (t.s ++ mid).length + n + (l + 1) + k = (t.s ++ mid).length + ((rs ++ [lam]).length + k) by
            simp [hrsl]; omega, getD_mid, List.append_assoc, getD_mid, getD_left _ _ _ (by omega), ← hC,
            getD_range_map _ _ _ hk, if_pos (by omega)]
          rfl
        · apply ext_getD _ _ (by simp [vec_length, hrsl]; omega)
          intro q h1
          simp only [List.length_append, List.length_singleton, hrsl] at h1
          rw [vec_getD _ _ _ _ (by omega),
            hTs, hpos, Nat.add_assoc, getD_mid, show (rs ++ [lam] ++ C).length + (k * (n + D) + 0) + q
              = (rs ++ [lam] ++ C).length + (k * (n + D) + q) by omega, getD_mid,
            flatMap_getD B (n + D) hBl nt k q hk (by omega), ← hB]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show q < n + D by omega),
            Option.map_some, Option.getD_some, hk1, ite_true, if_pos (show q < n + l + 1 by omega)]
      · simp only [hk1, ite_false]
        have hle : Tr.d k ≤ l := by omega
        obtain ⟨hc1, hc2⟩ := hx3 k hk hle
        refine ⟨?_, ?_⟩
        · rw [hc1, hTs, show (t.s ++ mid).length + n + (l + 1) + k = (t.s ++ mid).length + ((rs ++ [lam]).length + k) by
            simp [hrsl]; omega, getD_mid, List.append_assoc, getD_mid, getD_left _ _ _ (by omega), ← hC,
            getD_range_map _ _ _ hk, if_neg (by omega)]
        · rw [hc2]
          apply ext_getD _ _ (by simp [vec_length])
          intro q h1
          simp only [vec_length] at h1
          rw [vec_getD _ _ _ _ h1, vec_getD _ _ _ _ h1, hTs, show (t.s ++ mid).length + n + (l + 1) + nt + k * (n + D) + q
              = (t.s ++ mid).length + ((rs ++ [lam] ++ C).length + (k * (n + D) + q)) by simp [hrsl, hCl]; omega,
            getD_mid, getD_mid,
            flatMap_getD B (n + D) hBl nt k q hk (by omega), ← hB]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show q < n + D by omega),
            Option.map_some, Option.getD_some, hk1, ite_false]
  · rw [if_neg hc]
    simp only [Option.bind_none, Option.isSome_none, Bool.and_false]
    refine ⟨by rw [hok, decide_eq_false hc, Bool.and_false], fun b hb => by cases hb⟩
end LayerSim

end Dsig.Verifier.IntMulCTreeRun

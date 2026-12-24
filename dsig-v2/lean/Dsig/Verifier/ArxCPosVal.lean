import Dsig.Verifier.ArxCPosTail

/-! # What the compiled receiver of `ArxCo` pushes and checks

`receive_val`: `Dsig.Verifier.ArxC.receive` at the model instance of `Dsig.Verifier.ArxCSound`
over `E`, for statement words the compiled `ArxC.wordsOk` accepts, accepts exactly when the outer
phase does and the positions check's value is `ArxCPosModel.posValS` (the specification's terms on
the challenges), zero; its scratch list ends with the row point, the positions point and the
values.
-/

namespace Dsig.Verifier.ArxCPosVal

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.ArxCSound Dsig.Verifier.ArxCRun Dsig.Verifier.ArxCModel Dsig.Verifier.ArxCSlots
  Dsig.Verifier.ArxCSlotsRun Dsig.Verifier.ArxCPosRun Dsig.Verifier.ArxCPosModel Dsig.Verifier.ArxCPosTail
variable {CF : Dsig.BinField.ChallengeField}
-- `E`: the challenge field's elements.
set_option hygiene false in
local notation "E" => Dsig.BinField.ChallengeField.E CF
variable {pins : Dsig.Compiler.ArxPinned.Pinned CF}
open Dsig.Verifier.ArxCLag (getD_cur getD_old lagList lagList_length lagList_bw)
open Dsig.BinField (npow)

set_option autoImplicit false

section recv

variable (env : Env E) (A B : Nat → Nat → Bool)

/-- **The key part at the row point** (`ArxC.keyCst`): on a state `t` whose list holds the
Lagrange bit weights at `bw`, `γ` at `g` and the row point at `sB`, the key part pushes the side
tables at the zero slot (`10 w` entries) and then the constant `ArxCPos.cstC`, `f(0)` of the
decoded program, leaving the rest of the state as it was. About `ArxC.keyCst`, the definition the
native receiver runs, at the model instance. Hypotheses: `hok` the compiled `wordsOk`; `hs` the
kernel contract of `ax_skip_pt`; the rest are discharged by `receive_val` from `outer`'s list
(`outerList_facts`). -/
theorem key_cst (hok : ArxC.wordsOk (Wd env.w) = true) (hs : env.skipPt = (Dsig.Compiler.ArxSkipSound.skipPt CF))
    (hlen : nOuter env.w ≤ env.ch.length) (t : Tok env) (bw g sB : UInt64)
    (hbwU : bw.toNat = nV env.w + 908) (hsBU : sB.toNat = 6 * nV env.w + 1165)
    (hgU : g.toNat < t.s.length) (hsB : 7 * nV env.w + 1165 ≤ t.s.length) (hsmall : t.s.length < 2 ^ 20)
    (hg : t.s.getD g.toNat zero = gamL env)
    (hbw : ∀ j, j < 128 → t.s.getD (bw.toNat + j) zero = bwOf env (foL pins env A B).c.lam j)
    (hpts : ∀ k, k < nV env.w → t.s.getD (sB.toNat + k) zero = chAt env (nV env.w - min (nV env.w) 8 + 2 + k)) :
    ∃ mid : List E, mid.length = 10 * wdOf env.w ∧ ArxC.keyCst (H := Model env) t bw g sB =
      ({ t with s := t.s ++ mid ++ [ArxCPos.cstC (cfgOf pins env.w A B) (foL pins env A B).c.lam (gamL env)
        ((foL pins env A B).r.take (cfgOf pins env.w A B).kv1)] } : St E) := by
  obtain ⟨hM1, hM64, hV104, hvm, hv0⟩ := words_facts env.w hok
  have wf := Dsig.Verifier.ArxCPosModel.cfg_wf pins env.w hok A B
  have hW := wdOf_pos env.w hok
  have hwv : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
  have hWW : W env = wdOf env.w := rfl
  have hkvu : (ArxC.kvOf (Model env) - 1).toNat = (cfgOf pins env.w A B).kv1 := rfl
  have hkv1 : (cfgOf pins env.w A B).kv1 ≤ nV env.w := by
    have := wf.hkv 0 (by simp [cfgOf, vsOf_length]; omega)
    rwa [show Dsig.Compiler.ArxSkipSound.rv (cfgOf pins env.w A B).vs 0 = nV env.w from by
      show Dsig.Compiler.ArxSkipSound.rv (vsOf env.w) 0 = _; rw [rv_vsOf env.w 0 (by omega), hv0]] at this
  obtain ⟨hFr, -, -, -⟩ := foL_facts env A B hlen
  unfold ArxC.keyCst
  simp only [len_def]
  generalize hst : ArxC.sideTabs (H := Model env) t bw g 0 0 = ts
  generalize hcs : ArxC.cstSum (H := Model env) ts (UInt64.ofNat t.s.length + 2 * ArxC.wOf (Model env)) sB
    (ArxC.kvOf (Model env) - 1) = cs
  have es := (sideTabs_eq env hok t bw g 0 0 (by omega) (by rw [hbwU]; omega) hgU (by simp)).symm.trans hst
  rw [hg, hbwU, show (0 : UInt64).toNat = 0 from rfl] at es
  have hcs2 : (cs : E) = ArxCPos.cstC (cfgOf pins env.w A B) (foL pins env A B).c.lam (gamL env)
      ((foL pins env A B).r.take (cfgOf pins env.w A B).kv1) := by
    rw [← hcs, ← es, Dsig.Verifier.ArxCPosModel.cstOk env.w hok env rfl _ _ _ _
      (fun jj b => baseV env t.s (nV env.w + 908) 0 0 (jj * wdOf env.w + b)) (gamL env)
      (by simp [hWW]; omega) (by simp [hwv, hWW]; omega)
      (fun i jj b hi hjj hb => by
        have := side_entry env hok t.s (nV env.w + 908) 0 0 (gamL env) [] i jj b hi hjj hb
        rw [List.append_nil] at this
        have hidx : (UInt64.ofNat t.s.length + 2 * ArxC.wOf (Model env)).toNat = t.s.length + 2 * wdOf env.w := by
          rw [UInt64.toNat_add, UInt64.toNat_mul, hwv, u_ofNat (by omega)]
          simp only [UInt64.reduceToNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hidx]; exact this)
      (by rw [hsBU, hkvu]; simp [hWW]; omega)]
    rw [hsBU, hkvu]
    have hv : vec (t.s ++ (List.range (2 * W env)).map (baseV env t.s (nV env.w + 908) 0 0) ++
        (List.range (8 * W env)).map (fun i => mul (sideC (gamL env) (i / (2 * W env))) (baseV env
          t.s (nV env.w + 908) 0 0 (i % (2 * W env)))))
        (6 * nV env.w + 1165) (cfgOf pins env.w A B).kv1 = (foL pins env A B).r.take (cfgOf pins env.w A B).kv1 := by
      rw [hFr]
      refine vec_eq _ _ _ _ (by simp [ptsL]; omega) fun k hk => ?_
      rw [getD_left _ _ _ (by simp [hWW]; omega), getD_left _ _ _ (by omega), ← hsBU, hpts k (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_take]
      simp [ptsL, show k < nV env.w by omega, chAt, hk]
    have hbw' : ∀ j, j < 128 → t.s.getD (nV env.w + 908 + j) zero = bwOf env (foL pins env A B).c.lam j :=
      fun j hj => by rw [← hbwU]; exact hbw j hj
    have hb0 : ∀ jj b, jj < 2 → b < wdOf env.w →
        baseV env t.s (nV env.w + 908) 0 0 (jj * wdOf env.w + b) =
          ArxCPos.baseAt (cfgOf pins env.w A B) (foL pins env A B).c.lam [] jj b := fun jj b hjj hb => by
      rw [baseV_at env A B hok hs _ _ _ _ _ hbw' jj b hjj hb]
      rfl
    rw [fOf_congr_base _ _ _ _ hb0]
    dsimp only
    rw [hv]
    unfold ArxCPos.cstC
    refine (ArxCPos.fOf_lin (cfgOf pins env.w A B) (fun h => eqTab [] h) (fun h => ArxCPos.baseH (cfgOf pins env.w A B).w
      (foL pins env A B).c.lam h) (gamL env) _ (fun _ => false) _).trans ?_
    exact sumTo_congr _ fun h _ => one_mul _
  rw [← es, push_def, hcs2]
  exact ⟨(List.range (2 * W env)).map (baseV env t.s (nV env.w + 908) 0 0) ++
    (List.range (8 * W env)).map (fun i => mul (sideC (gamL env) (i / (2 * W env)))
      (baseV env t.s (nV env.w + 908) 0 0 (i % (2 * W env)))), by simp [hWW]; omega, by simp only [List.append_assoc]⟩

theorem receive_val (hok : ArxC.wordsOk (Wd env.w) = true) (hs : env.skipPt = (Dsig.Compiler.ArxSkipSound.skipPt CF))
    (hlen : nOuter env.w + 1 + PP env.w ≤ env.ch.length) :
    (ArxC.receive (H := Model env) ⟨[], 0, 0, true⟩).ok =
        ((ArxC.outer (H := Model env) ⟨[], 0, 0, true⟩).ok &&
          @decide (posValS pins env A B = zero) (Classical.propDecidable _)) ∧
      (ArxC.receive (H := Model env) ⟨[], 0, 0, true⟩).d = nOuter env.w + 1 + PP env.w ∧
      ∃ pre : List E, (ArxC.receive (H := Model env) ⟨[], 0, 0, true⟩).s =
        pre ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env ++ valsL pins env A B := by
  have hok' : ArxC.wordsOk (Model env) = true := hok
  obtain ⟨hM1, hM64, hV104, hvm, hv0⟩ := words_facts env.w hok
  have wf := Dsig.Verifier.ArxCPosModel.cfg_wf pins env.w hok A B
  have hWp := wdOf_pos env.w hok
  have hok2 := hok
  simp only [ArxC.wordsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hok2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsa40, -⟩ := hok2
  have hsa : (ArxC.saOf (Wd env.w)).toNat ≤ 40 := by simpa using UInt64.le_iff_toNat_le.1 hsa40
  have hhv : (ArxC.hvOf (Wd env.w)).toNat ≤ 1 := by unfold ArxC.hvOf; split <;> simp
  have hdV : min (nV env.w) 8 ≤ nV env.w := by omega
  obtain ⟨hXl, hXden, hXbw, hXpts, hXfin⟩ := outerList_facts (env := env) (nV env.w) (min (nV env.w) 8) (nM env.w) hdV
  have ho := outer_eq (env := env) ⟨[], 0, 0, true⟩ ⟨rfl, rfl⟩ hok' (by simp)
  simp only [List.nil_append, Bool.true_and] at ho
  generalize hX10 : outerList env (nV env.w) (min (nV env.w) 8) (nM env.w) = X10 at ho hXl hXden hXbw hXpts hXfin
  have hN1 : nV env.w - min (nV env.w) 8 + 2 + nV env.w = nOuter env.w := by unfold nOuter; omega
  rw [hN1] at ho
  rw [receive_tail]
  simp only []
  rw [ho]
  generalize hok1 : @decide (outerVal env (nV env.w) (min (nV env.w) 8) (nM env.w) (vmOf env.w) = zero)
    (Classical.propDecidable _) = ok1
  simp only [len_def, List.length_nil, draw_def]
  have hγ : (ArxC.Ops.get (H := Model env) (⟨X10 ++ [env.ch.getD (nOuter env.w) zero], nOuter env.w + 1,
      1 + nV env.w + nM env.w, ok1⟩ : St E) (UInt64.ofNat X10.length) : E) = gamL env := by
    rw [get_def, u_ofNat (by omega)]
    show (X10 ++ [env.ch.getD (nOuter env.w) zero]).getD (X10.length + 0) zero = _
    rw [getD_mid]; rfl
  rw [hγ]
  have hVu : (ArxC.rowVars (H := Model env)).toNat = nV env.w := rfl
  have hbwN : (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130 + 7 + ArxC.lagBW).toNat = nV env.w + 908 := by
    unfold ArxC.lagBW; simp only [UInt64.toNat_add, UInt64.toNat_ofNat', hVu, UInt64.reduceToNat]; omega
  have hsBN : (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130 + 7 + 1027 + 1 + 5 * ArxC.rowVars (H := Model env)).toNat
      = 6 * nV env.w + 1165 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', hVu, UInt64.reduceToNat]; omega
  have hdnN : (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130).toNat = nV env.w + 130 := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat', hVu, UInt64.reduceToNat]; omega
  generalize ht12 : ArxC.keyCst (H := Model env) (⟨X10 ++ [env.ch.getD (nOuter env.w) zero], nOuter env.w + 1,
      1 + nV env.w + nM env.w, ok1⟩ : St E) (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130 + 7 + ArxC.lagBW)
      (UInt64.ofNat X10.length) (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130 + 7 + 1027 + 1 +
        5 * ArxC.rowVars (H := Model env)) = t12
  generalize hcst : ArxC.top (H := Model env) t12 = cst
  generalize htg : ArxC.Ops.add (H := Model env) (ArxC.sum (H := Model env) (ArxC.parts (Model env)) fun m =>
      ArxC.Ops.mul (H := Model env) (ArxC.pow (H := Model env) (ArxC.Ops.mul (H := Model env)
        (ArxC.Ops.mul (H := Model env) (gamL env) (gamL env)) (gamL env)) m) cst)
    (ArxC.sum (H := Model env) (ArxC.parts (Model env)) fun m =>
      ArxC.Ops.mul (H := Model env) (ArxC.Ops.add (H := Model env) (ArxC.Ops.add (H := Model env)
          (ArxC.Ops.get (H := Model env) t12 (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130 + 7 + 1027 + 1 +
            5 * ArxC.rowVars (H := Model env) + ArxC.rowVars (H := Model env) + 3 * m))
          (ArxC.Ops.mul (H := Model env) (ArxC.Ops.get (H := Model env) t12 (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) +
            130 + 7 + 1027 + 1 + 5 * ArxC.rowVars (H := Model env) + ArxC.rowVars (H := Model env) + 3 * m + 1)) (gamL env)))
        (ArxC.Ops.mul (H := Model env) (ArxC.Ops.get (H := Model env) t12 (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) +
            130 + 7 + 1027 + 1 + 5 * ArxC.rowVars (H := Model env) + ArxC.rowVars (H := Model env) + 3 * m + 2))
          (ArxC.Ops.mul (H := Model env) (gamL env) (gamL env))))
      (ArxC.pow (H := Model env) (ArxC.Ops.mul (H := Model env) (ArxC.Ops.mul (H := Model env) (gamL env) (gamL env))
        (gamL env)) m)) = tgt
  generalize ht13 : ArxC.quadRounds (H := Model env) t12 (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130) tgt
    (ArxC.saOf (Model env) + ArxC.hvOf (Model env)) 3 = t13
  generalize ht14 : ArxC.pointOf (H := Model env) t13 (UInt64.ofNat t12.s.length) 4
    (ArxC.saOf (Model env) + ArxC.hvOf (Model env)) = t14
  generalize ht15 : ArxC.Ops.recv (H := Model env) t14 4
    ((if ArxC.split (Model env) = true then 2 else 1) * ArxC.parts (Model env)) = t15
  have hW := wdOf_pos env.w hok
  have hwv : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
  have hPu : (ArxC.saOf (Model env) + ArxC.hvOf (Model env)).toNat = PP env.w :=
    u_add (by change (ArxC.saOf (Wd env.w)).toNat + (ArxC.hvOf (Wd env.w)).toNat < _; omega)
  have hsb : (ArxC.sbOf (Wd env.w)).toNat ≤ (ArxC.saOf (Wd env.w)).toNat := wf.hsb
  have hkv1 : (cfgOf pins env.w A B).kv1 ≤ nV env.w := by
    have := wf.hkv 0 (by simp [cfgOf, vsOf_length]; omega)
    rwa [show Dsig.Compiler.ArxSkipSound.rv (cfgOf pins env.w A B).vs 0 = nV env.w from by
      show Dsig.Compiler.ArxSkipSound.rv (vsOf env.w) 0 = _; rw [rv_vsOf env.w 0 (by omega), hv0]] at this
  have hkvu : (ArxC.kvOf (Model env) - 1).toNat = (cfgOf pins env.w A B).kv1 := rfl
  obtain ⟨hFr, hFlam, -, hFfin⟩ := foL_facts env A B (by omega)
  -- the key part at the row point
  have hγ12 : (X10 ++ [env.ch.getD (nOuter env.w) zero]).getD (UInt64.ofNat X10.length).toNat zero = gamL env := by
    rw [u_ofNat (by omega), show X10.length = X10.length + 0 from rfl, getD_mid]; rfl
  have hWW : W env = wdOf env.w := rfl
  have hX1 : (X10 ++ [env.ch.getD (nOuter env.w) zero]).length = X10.length + 1 := by simp
  have hbw11 : ∀ j, j < 128 → (X10 ++ [env.ch.getD (nOuter env.w) zero]).getD (nV env.w + 908 + j) zero =
      bwOf env (chAt env (nV env.w - min (nV env.w) 8 + 1)) j := fun j hj => by
    rw [getD_left _ _ _ (by omega)]; exact hXbw j hj
  obtain ⟨mid, hmidl, hk12⟩ := key_cst env A B hok hs (by omega)
    (⟨X10 ++ [env.ch.getD (nOuter env.w) zero], nOuter env.w + 1, 1 + nV env.w + nM env.w, ok1⟩ : St E)
    (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130 + 7 + ArxC.lagBW) (UInt64.ofNat X10.length)
    (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130 + 7 + 1027 + 1 + 5 * ArxC.rowVars (H := Model env))
    hbwN hsBN (by show _ < (X10 ++ _).length; rw [hX1, u_ofNat (by omega)]; omega)
    (by show _ ≤ (X10 ++ _).length; rw [hX1]; omega) (by show (X10 ++ _).length < _; rw [hX1]; omega) hγ12
    (fun j hj => by rw [hbwN, hbw11 j hj, hFlam])
    (fun k hk => by rw [hsBN, getD_left _ _ _ (by omega), hXpts k hk])
  rw [hk12] at ht12
  have hs12 : t12.s = X10 ++ [env.ch.getD (nOuter env.w) zero] ++ mid ++
      [ArxCPos.cstC (cfgOf pins env.w A B) (foL pins env A B).c.lam (gamL env) ((foL pins env A B).r.take (cfgOf pins env.w A B).kv1)] := by
    rw [← ht12]
  have hl12 : t12.s.length = X10.length + 1 + 10 * wdOf env.w + 1 := by
    rw [hs12]; simp only [List.length_append, List.length_singleton, hmidl]
  have hp12 : ∀ i, i < X10.length + 1 → t12.s.getD i zero = (X10 ++ [env.ch.getD (nOuter env.w) zero]).getD i zero :=
    fun i hi => by
      rw [hs12, List.append_assoc, getD_left _ _ _ (by rw [hX1]; exact hi)]
  have hd12 : t12.d = nOuter env.w + 1 := by rw [← ht12]
  have hn12 : t12.n = 1 + nV env.w + nM env.w := by rw [← ht12]
  have hok12 : t12.ok = ok1 := by rw [← ht12]
  have hcst2 : cst = ArxCPos.cstC (cfgOf pins env.w A B) (chAt env (nV env.w - min (nV env.w) 8 + 1)) (gamL env)
      ((foL pins env A B).r.take (cfgOf pins env.w A B).kv1) := by
    rw [← hcst, ← hFlam]
    unfold ArxC.top
    rw [get_def, len_def, UInt64.toNat_sub_of_le _ _ (by
      apply UInt64.le_iff_toNat_le.2; rw [u_ofNat (by omega)]; simp only [UInt64.reduceToNat]; omega),
      u_ofNat (by omega), hl12, hs12]
    rw [show X10.length + 1 + 10 * wdOf env.w + 1 - (1 : UInt64).toNat =
      (X10 ++ [env.ch.getD (nOuter env.w) zero] ++ mid).length + 0 by
        simp only [List.length_append, List.length_singleton, hmidl, UInt64.reduceToNat]; omega, getD_mid]
    rfl
  have hPb : (ArxC.saOf (Model env) + ArxC.hvOf (Model env)).toNat ≤ 41 := by rw [hPu]; unfold PP; omega
  have hPb' : PP env.w ≤ 41 := by unfold PP; omega
  have hMv : (ArxC.parts (Model env)).toNat = (cfgOf pins env.w A B).vs.length := by
    show nM env.w = (vsOf env.w).length; rw [vsOf_length]
  have htg2 : tgt = ArxCPos.tgtC (cfgOf pins env.w A B) (foL pins env A B) (gamL env) := by
    rw [← htg, hcst2]
    unfold ArxCPos.tgtC
    rw [add_def, sum_eq, sum_eq, hMv, ← hFlam]
    refine congr (congrArg add ?_) ?_
    · refine sumTo_congr _ fun m hm => ?_
      rw [mul_def, pow_eq, u_ofNat (by rw [← hMv] at hm; change m < nM env.w at hm; omega)]; rfl
    · refine sumTo_congr _ fun m hm => ?_
      have hm' : m < nM env.w := by rw [← hMv] at hm; exact hm
      have hsB' : (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130 + 7 + 1027 + 1 +
          5 * ArxC.rowVars (H := Model env) + ArxC.rowVars (H := Model env) + 3 * UInt64.ofNat m).toNat =
          7 * nV env.w + 1165 + 3 * m := by
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', hVu, UInt64.reduceToNat]; omega
      have h0 : (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130 + 7 + 1027 + 1 +
          5 * ArxC.rowVars (H := Model env) + ArxC.rowVars (H := Model env) + 3 * UInt64.ofNat m).toNat =
          7 * nV env.w + 1165 + (3 * m + 0) := hsB'
      have h1 : (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130 + 7 + 1027 + 1 +
          5 * ArxC.rowVars (H := Model env) + ArxC.rowVars (H := Model env) + 3 * UInt64.ofNat m + 1).toNat =
          7 * nV env.w + 1165 + (3 * m + 1) := by rw [UInt64.toNat_add, hsB']; simp only [UInt64.reduceToNat]; omega
      have h2 : (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130 + 7 + 1027 + 1 +
          5 * ArxC.rowVars (H := Model env) + ArxC.rowVars (H := Model env) + 3 * UInt64.ofNat m + 2).toNat =
          7 * nV env.w + 1165 + (3 * m + 2) := by rw [UInt64.toNat_add, hsB']; simp only [UInt64.reduceToNat]; omega
      have hg : ∀ i, i < 3 → t12.s.getD (7 * nV env.w + 1165 + (3 * m + i)) zero =
          (stratOf env (nV env.w) (nM env.w) (env.ch.take (nOuter env.w)) 3).getD (3 * m + i) zero := fun i hi => by
        rw [hp12 _ (by omega), getD_left _ _ _ (by omega), hXfin m i hm' hi, hFfin m i hm' hi]
      simp only [mul_def, add_def, get_def, pow_eq, h0, h1, h2, hg 0 (by omega), hg 1 (by omega), hg 2 (by omega),
        u_ofNat (show m < 2 ^ 64 by omega)]
      rfl
  -- the positions rounds
  have e13 := (quadRounds_eq (env := env) t12 (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130) tgt
    (ArxC.saOf (Model env) + ArxC.hvOf (Model env)) 3 (by rw [hdnN, hl12]; omega)
    (fun i hi => by rw [hdnN, hp12 _ (by omega), getD_left _ _ _ (by omega), hXden i hi])
    (by rw [hl12, hPu]; omega)).symm.trans ht13
  rw [hd12, hn12, hPu, hok12] at e13
  have hs13 : t13.s = t12.s ++ tgt :: (List.range (PP env.w)).flatMap
      (blk env 2 (nOuter env.w + 1) (1 + nV env.w + nM env.w) tgt) := by rw [← e13]
  have hfl13 := flatMap_length (blk env 2 (nOuter env.w + 1) (1 + nV env.w + nM env.w) tgt) 4
    (fun j => blk_length 2 _ _ _ j) (PP env.w)
  have hl13 : t13.s.length = t12.s.length + 1 + 4 * PP env.w := by rw [hs13]; simp [hfl13]; omega
  have htop : (ArxC.top (H := Model env) t13 : E) =
      cl env 2 (nOuter env.w + 1) (1 + nV env.w + nM env.w) tgt (PP env.w) := by
    rw [← e13]; exact top_quad _ _ _ _ _ _ _ _ (by omega)
  -- the positions point
  have e14 := (pointOf_eq (env := env) t13 (UInt64.ofNat t12.s.length) 4 (ArxC.saOf (Model env) + ArxC.hvOf (Model env))
    (by rw [u_ofNat (by omega), hPu, hl13]; simp) (by decide) (by rw [hPu, hl13]; omega)).symm.trans ht14
  have hs14 : t14.s = t13.s ++ rhoL env := by
    rw [← e14]; dsimp only; refine congrArg (fun L => t13.s ++ L) ?_
    unfold rhoL; rw [hPu]
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.1 hj
    rw [u_ofNat (by omega), hs13, show (4 : UInt64).toNat = 4 from rfl,
      show t12.s ++ tgt :: (List.range (PP env.w)).flatMap (blk env 2 (nOuter env.w + 1) (1 + nV env.w + nM env.w) tgt)
        = t12.s ++ tgt :: (List.range (PP env.w)).flatMap (blk env 2 (nOuter env.w + 1) (1 + nV env.w + nM env.w) tgt) ++ []
        by simp, quad_chal _ _ _ _ _ _ j hj', Nat.add_assoc]
  have hd14 : t14.d = nOuter env.w + 1 + PP env.w := by rw [← e14, ← e13]
  have hn14 : t14.n = 1 + nV env.w + nM env.w + PP env.w := by rw [← e14, ← e13]
  have hok14 : t14.ok = ok1 := by rw [← e14, ← e13]
  have hrhoL : (rhoL env).length = PP env.w := by simp [rhoL]
  -- the values
  have hperu : ((if ArxC.split (Model env) = true then 2 else 1) * ArxC.parts (Model env)).toNat =
      ArxCPos.per (cfgOf pins env.w A B) * nM env.w := by
    unfold ArxCPos.per; show _ = (if ArxC.split (Wd env.w) = true then 2 else 1) * nM env.w
    have hsw : ArxC.split (Model env) = ArxC.split (Wd env.w) := rfl
    rw [hsw, UInt64.toNat_mul]
    by_cases h : ArxC.split (Wd env.w) = true
    · simp only [h, ite_true, UInt64.reduceToNat]; change (2 * nM env.w) % _ = _; omega
    · simp only [h, Bool.false_eq_true, ite_false, UInt64.reduceToNat]; change (1 * nM env.w) % _ = _; omega
  rw [recv_def, hd14, hn14, hperu] at ht15
  have hs15 : t15.s = t14.s ++ valsL pins env A B := by
    rw [← ht15]; rfl
  have hok15 : t15.ok = ok1 := by rw [← ht15]; exact hok14
  have hd15 : t15.d = nOuter env.w + 1 + PP env.w := by rw [← ht15]
  have hvl : (valsL pins env A B).length = ArxCPos.per (cfgOf pins env.w A B) * nM env.w := by simp [valsL]
  have hperM : ArxCPos.per (cfgOf pins env.w A B) * nM env.w ≤ 128 := by
    unfold ArxCPos.per; split <;> omega
  have hl14 : t14.s.length = t13.s.length + PP env.w := by rw [hs14, List.length_append, hrhoL]
  have hl15 : t15.s.length = t14.s.length + ArxCPos.per (cfgOf pins env.w A B) * nM env.w := by
    rw [hs15, List.length_append, hvl]
  clear hX10 ho hXden hXfin hok1 hγ hdnN ht12 hcst2 hcst htg ht13 ht14 ht15 hFfin hγ12 hk12 hs12 hd12 hn12 hok12 hPb hMv e13
    hfl13 e14 hd14 hn14 hok14 hperu hvm hsa40 hok' wf hkvu hkv1 hsb hPu hVu hFr hWp
  have hX15 : ∀ i, i < X10.length + 1 →
      t15.s.getD i zero = (X10 ++ [env.ch.getD (nOuter env.w) zero]).getD i zero := fun i hi => by
    rw [hs15, getD_left _ _ _ (by omega), hs14, getD_left _ _ _ (by omega), hs13, getD_left _ _ _ (by omega),
      hp12 i hi]
  have h13 : (UInt64.ofNat t13.s.length).toNat = t13.s.length := u_ofNat (by omega)
  have h14 : (UInt64.ofNat t14.s.length).toNat = t14.s.length := u_ofNat (by omega)
  have hX : (UInt64.ofNat X10.length).toNat = X10.length := u_ofNat (by omega)
  have hT := pos_tail env A B hok hs hlen t15 (ArxC.top (H := Model env) t13) _ (UInt64.ofNat X10.length)
    (UInt64.ofNat t13.s.length) (UInt64.ofNat t14.s.length) _ hbwN hsBN (by rw [h13]; omega) (by rw [hX, h13]; omega)
    (by rw [h14, h13]; exact hl14) (by rw [h14]; exact hl15) (by omega)
    (by rw [hX, hX15 _ (by omega), show X10.length = X10.length + 0 from rfl, getD_mid]; rfl)
    (fun j hj => by rw [hbwN, hX15 _ (by omega), hbw11 j hj, hFlam])
    (fun k hk => by rw [hsBN, hX15 _ (by omega), getD_left _ _ _ (by omega), hXpts k hk])
    (fun k hk => by rw [h13, hs15, getD_left _ _ _ (by omega), hs14, getD_mid])
    (fun k => by rw [h14, hs15, getD_mid])
    (by rw [htop, htg2])
  rw [hok15, hd15] at hT
  exact hT

end recv

#assert_std_axioms key_cst receive_val

end Dsig.Verifier.ArxCPosVal

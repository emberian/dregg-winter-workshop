import Dsig.Verifier.ArxCPosModel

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
  Dsig.Verifier.ArxCSlotsRun Dsig.Verifier.ArxCPosRun Dsig.Verifier.ArxCPosModel
open Dsig.Compiler.ArxSkipSound (E)
open Dsig.Verifier.ArxCLag (getD_cur getD_old lagList lagList_length lagList_bw)
open Dsig.BinField (npow)

set_option autoImplicit false

section recv

variable (env : Env E) (A B : Nat → Nat → Bool)

theorem getD_take (l : List E) (n k : Nat) (hk : k < n) : (l.take n).getD k zero = l.getD k zero := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem getD_drop (l : List E) (a k : Nat) : (l.drop a).getD k zero = l.getD (a + k) zero := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- `vec` reads only the entries it covers. -/
theorem vec_pre (s s' : List E) (b n : Nat) (hn : b + n ≤ s'.length)
    (h : ∀ i, i < s'.length → s.getD i zero = s'.getD i zero) : vec s b n = vec s' b n :=
  List.map_congr_left fun k hk => h _ (by have := List.mem_range.1 hk; omega)

/-- **The three loops of pushes that end the receiver**: on a list `s` that holds `v1`, `v2`
and `v3` from `sB`, `rho` and `vB`, they push those values. -/
theorem tail_eq (t : Tok env) (s : List E) (hs : t.s = s) (V P Q sB rho vB : UInt64) (v1 v2 v3 : Nat → E)
    (hl : s.length < 2 ^ 62) (hV : sB.toNat + V.toNat ≤ s.length) (hP : rho.toNat + P.toNat ≤ s.length)
    (hQ : vB.toNat + Q.toNat ≤ s.length)
    (h1 : ∀ k, k < V.toNat → s.getD (sB.toNat + k) zero = v1 k)
    (h2 : ∀ k, k < P.toNat → s.getD (rho.toNat + k) zero = v2 k)
    (h3 : ∀ k, k < Q.toNat → s.getD (vB.toNat + k) zero = v3 k) :
    ArxC.pushAll (ArxC.pushAll (ArxC.pushAll t V fun t' i => ArxC.Ops.get (H := Model env) t' (sB + i)) P
        (fun t' i => ArxC.Ops.get (H := Model env) t' (rho + i))) Q
        (fun t' i => ArxC.Ops.get (H := Model env) t' (vB + i)) =
      ({ t with s := s ++ (List.range V.toNat).map v1 ++ (List.range P.toNat).map v2 ++
        (List.range Q.toNat).map v3 } : St E) := by
  have hk : ∀ (b : UInt64) (k n : Nat), b.toNat + n ≤ s.length → k < n →
      (b + UInt64.ofNat k).toNat = b.toNat + k := fun b k n hb hk => by
    rw [u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega)]
  rw [pushAll_eq t V _ v1 fun k hkV => ?a]
  case a =>
    rw [get_def, hk sB k V.toNat hV hkV]; dsimp only
    rw [hs, getD_left _ _ _ (by omega), h1 k hkV]
  rw [pushAll_eq _ P _ v2 fun k hkP => ?b]
  case b =>
    rw [get_def, hk rho k P.toNat hP hkP]; dsimp only
    rw [hs, getD_left _ _ _ (by simp; omega), getD_left _ _ _ (by omega), h2 k hkP]
  rw [pushAll_eq _ Q _ v3 fun k hkQ => ?c]
  case c =>
    rw [get_def, hk vB k Q.toNat hQ hkQ]; dsimp only
    rw [hs, getD_left _ _ _ (by simp; omega), getD_left _ _ _ (by simp; omega), getD_left _ _ _ (by omega),
      h3 k hkQ]
  dsimp only
  rw [hs]

/-- What `ArxC.receive` runs after the values arrive, from the state `t15`: the weights of the
two sub-slots at `ρ`, the positions check (`red` the rounds' last claim, `gam` = `γ`) and the
pushes of the result. `bw`, `g`, `rho`, `vB`, `sB` are the receiver's indices of the bit weights,
`γ`, `ρ`, the values and the row point. -/
noncomputable def tailT (t15 : Tok env) (red gam : Model env) (bw g rho vB sB : UInt64) : Tok env :=
  let w := ArxC.wOf (Model env)
  let M := ArxC.parts (Model env)
  let hv := ArxC.hvOf (Model env)
  let kv1 := ArxC.kvOf (Model env) - 1
  let V := ArxC.rowVars (H := Model env)
  let sa := ArxC.saOf (Model env)
  let sbv := ArxC.sbOf (Model env)
  let sp := ArxC.split (Model env)
  let per : UInt64 := if sp then 2 else 1
  let P := sa + hv
  let g3 := ArxC.Ops.mul (H := Model env) (ArxC.Ops.mul (H := Model env) gam gam) gam
  let ca := ArxC.Ops.len (H := Model env) t15
  let t16 := ArxC.sideTabs (H := Model env) t15 bw g (rho + sa) hv
  let ra := ArxC.Ops.len (H := Model env) t16
  let t17 := ArxC.regsFrom (H := Model env) t16 rho 0 sa ra 0 0
  let wA := ArxC.runSum (H := Model env) t17 rho 0 sa ra (ca + 2 * w) sB kv1
  let cb := ArxC.Ops.len (H := Model env) t17
  let t18 := if sp then ArxC.sideTabs (H := Model env) t17 bw g (rho + sbv) hv else t17
  let rb := ArxC.Ops.len (H := Model env) t18
  let t19 := if sp then ArxC.regsFrom (H := Model env) t18 rho (1 <<< sa) sbv rb 0 0 else t18
  let z : Model env := ArxC.onePlus (H := Model env) t19 rho (sbv + hv) P
  let wB : Model env := if sp then ArxC.Ops.mul (H := Model env) (ArxC.Ops.mul (H := Model env) z z)
    (ArxC.runSum (H := Model env) t19 rho (1 <<< sa) sbv rb (cb + 2 * w) sB kv1) else ArxC.zero
  let t20 := ArxC.Ops.assertZero t19 (ArxC.Ops.add (H := Model env) red (ArxC.sum (H := Model env) M fun m =>
    ArxC.Ops.add (H := Model env) (ArxC.Ops.mul (H := Model env) (ArxC.Ops.get t19 (vB + per * m))
        (ArxC.Ops.mul (H := Model env) wA (ArxC.pow (H := Model env) g3 m)))
      (if sp then ArxC.Ops.mul (H := Model env) (ArxC.Ops.get t19 (vB + per * m + 1))
        (ArxC.Ops.mul (H := Model env) wB (ArxC.pow (H := Model env) g3 m)) else ArxC.zero)))
  let t21 := ArxC.pushAll (H := Model env) t20 V fun t' i => ArxC.Ops.get t' (sB + i)
  let t22 := ArxC.pushAll (H := Model env) t21 P fun t' i => ArxC.Ops.get t' (rho + i)
  ArxC.pushAll (H := Model env) t22 (per * M) fun t' i => ArxC.Ops.get t' (vB + i)

/-- **The positions phase after the values**: on a state `t15` whose list holds the Lagrange bit
weights at `bw`, `γ` at `g`, the row point at `sB`, the positions point `ρ` at `rho` and the
values at `vB = rho + sa + hv` (its end), and with `red` the positions rounds' last claim,
`tailT` accepts exactly when `t15` did and `posValS` is zero, and its list ends with the row
point, `ρ` and the values. Every hypothesis is discharged by `receive_val` from the compiled
code's earlier steps. -/
theorem pos_tail (hok : ArxC.wordsOk (Wd env.w) = true) (hs : env.skipPt = Dsig.Compiler.ArxSkip.skipPoint)
    (hlen : nOuter env.w + 1 + PP env.w ≤ env.ch.length)
    (t15 : Tok env) (red : Model env) (bw g rho vB sB : UInt64)
    (hbwU : bw.toNat = nV env.w + 908) (hsBU : sB.toNat = 6 * nV env.w + 1165)
    (hrho0 : 7 * nV env.w + 1165 ≤ rho.toNat) (hgU : g.toNat < rho.toNat)
    (hvBU : vB.toNat = rho.toNat + PP env.w)
    (hl15 : t15.s.length = vB.toNat + ArxCPos.per (cfgOf env.w A B) * nM env.w) (hsmall : t15.s.length < 2 ^ 20)
    (hg : t15.s.getD g.toNat zero = gamL env)
    (hbw : ∀ j, j < 128 → t15.s.getD (bw.toNat + j) zero = bwOf env (foL env A B).c.lam j)
    (hpts : ∀ k, k < nV env.w → t15.s.getD (sB.toNat + k) zero = chAt env (nV env.w - min (nV env.w) 8 + 2 + k))
    (hrho : ∀ k, k < PP env.w → t15.s.getD (rho.toNat + k) zero = (rhoL env).getD k zero)
    (hval : ∀ k, t15.s.getD (vB.toNat + k) zero = (valsL env A B).getD k zero)
    (hred : (red : E) = cl env 2 (nOuter env.w + 1) (1 + nV env.w + nM env.w)
      (ArxCPos.tgtC (cfgOf env.w A B) (foL env A B) (gamL env)) (PP env.w)) :
    (tailT env t15 red (gamL env) bw g rho vB sB).ok =
        (t15.ok && @decide (posValS env A B = zero) (Classical.propDecidable _)) ∧
      ∃ pre : List E, (tailT env t15 red (gamL env) bw g rho vB sB).s =
        pre ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env ++ valsL env A B := by
  obtain ⟨hM1, hM64, hV104, -, hv0⟩ := words_facts env.w hok
  have wf := Dsig.Verifier.ArxCPosModel.cfg_wf env.w hok A B
  have hW := wdOf_pos env.w hok
  have hok2 := hok
  simp only [ArxC.wordsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hok2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsa40, -⟩ := hok2
  have hsaM : (ArxC.saOf (Model env)).toNat ≤ 40 := by
    show (ArxC.saOf (Wd env.w)).toNat ≤ 40; simpa using UInt64.le_iff_toNat_le.1 hsa40
  have hhvM : (ArxC.hvOf (Model env)).toNat ≤ 1 := by
    show (ArxC.hvOf (Wd env.w)).toNat ≤ 1; unfold ArxC.hvOf; split <;> simp
  have hsbM : (ArxC.sbOf (Model env)).toNat ≤ (ArxC.saOf (Model env)).toNat := wf.hsb
  have hsaN : (ArxC.saOf (Model env)).toNat = (cfgOf env.w A B).sa := rfl
  have hhvN : (ArxC.hvOf (Model env)).toNat = (cfgOf env.w A B).hv := rfl
  have hsbN : (ArxC.sbOf (Model env)).toNat = (cfgOf env.w A B).sbv := rfl
  have hPc : PP env.w = (cfgOf env.w A B).sa + (cfgOf env.w A B).hv := rfl
  have hwv : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
  have hWW : W env = wdOf env.w := rfl
  have hkvu : (ArxC.kvOf (Model env) - 1).toNat = (cfgOf env.w A B).kv1 := rfl
  have hkv1 : (cfgOf env.w A B).kv1 ≤ nV env.w := by
    have := wf.hkv 0 (by simp [cfgOf, vsOf_length]; omega)
    rwa [show Dsig.Compiler.ArxSkipSound.rv (cfgOf env.w A B).vs 0 = nV env.w from by
      show Dsig.Compiler.ArxSkipSound.rv (vsOf env.w) 0 = _; rw [rv_vsOf env.w 0 (by omega), hv0]] at this
  have hrhoL : (rhoL env).length = PP env.w := by simp [rhoL]
  have hperM : ArxCPos.per (cfgOf env.w A B) * nM env.w ≤ 128 := by
    unfold ArxCPos.per; split <;> omega
  have hNW : (ArxC.nOps (Wd env.w)).toNat * wdOf env.w ≤ 2 ^ 24 * 64 :=
    Nat.mul_le_mul (Nat.le_of_lt (wfacts env.w hok).2.1) hW.2
  obtain ⟨hFr, -, -, -⟩ := foL_facts env A B (by omega)
  -- the entries of `t15` the rest reads
  have hrhoA : ∀ a n, a + n ≤ PP env.w → vec t15.s (rho.toNat + a) n = ((rhoL env).drop a).take n :=
    fun a n han => vec_eq _ _ _ _ (by simp [hrhoL]; omega) fun k hk => by
      rw [getD_take _ _ _ hk, getD_drop, Nat.add_assoc, hrho _ (by omega)]
  have hrho0' : ∀ n, n ≤ PP env.w → vec t15.s rho.toNat n = (rhoL env).take n := fun n hn => by
    have := hrhoA 0 n (by omega); rwa [Nat.add_zero, List.drop_zero] at this
  have hptsv : vec t15.s sB.toNat (cfgOf env.w A B).kv1 = (foL env A B).r.take (cfgOf env.w A B).kv1 := by
    rw [hFr]
    refine vec_eq _ _ _ _ (by simp [ptsL]; omega) fun k hk => ?_
    rw [hpts k (by omega), getD_take _ _ _ hk]
    simp [ptsL, show k < nV env.w by omega, chAt]
  unfold tailT
  simp only [len_def]
  generalize ht16 : ArxC.sideTabs (H := Model env) t15 bw g (rho + ArxC.saOf (Model env)) (ArxC.hvOf (Model env)) = t16
  generalize hwA : ArxC.runSum (H := Model env) (ArxC.regsFrom (H := Model env) t16 rho 0 (ArxC.saOf (Model env))
      (UInt64.ofNat t16.s.length) 0 0) rho 0 (ArxC.saOf (Model env)) (UInt64.ofNat t16.s.length)
    (UInt64.ofNat t15.s.length + 2 * ArxC.wOf (Model env)) sB (ArxC.kvOf (Model env) - 1) = wA
  generalize ht17 : ArxC.regsFrom (H := Model env) t16 rho 0 (ArxC.saOf (Model env)) (UInt64.ofNat t16.s.length) 0 0 = t17
  generalize ht18 : (if ArxC.split (Model env) = true then ArxC.sideTabs (H := Model env) t17 bw g
      (rho + ArxC.sbOf (Model env)) (ArxC.hvOf (Model env)) else t17) = t18
  generalize ht19 : (if ArxC.split (Model env) = true then ArxC.regsFrom (H := Model env) t18 rho
      (1 <<< ArxC.saOf (Model env)) (ArxC.sbOf (Model env)) (UInt64.ofNat t18.s.length) 0 0 else t18) = t19
  generalize hz : ArxC.onePlus (H := Model env) t19 rho (ArxC.sbOf (Model env) + ArxC.hvOf (Model env))
    (ArxC.saOf (Model env) + ArxC.hvOf (Model env)) = z
  generalize hwB : (if ArxC.split (Model env) = true then ArxC.Ops.mul (H := Model env) (ArxC.Ops.mul (H := Model env) z z)
      (ArxC.runSum (H := Model env) t19 rho (1 <<< ArxC.saOf (Model env)) (ArxC.sbOf (Model env))
        (UInt64.ofNat t18.s.length) (UInt64.ofNat t17.s.length + 2 * ArxC.wOf (Model env)) sB
        (ArxC.kvOf (Model env) - 1)) else ArxC.zero) = wB
  -- sub-slot A
  have heb16 : (rho + ArxC.saOf (Model env)).toNat = rho.toNat + (cfgOf env.w A B).sa := by
    rw [u_add (by omega), hsaN]
  have e16 := (sideTabs_eq env hok t15 bw g (rho + ArxC.saOf (Model env)) (ArxC.hvOf (Model env))
    (by omega) (by omega) (by omega) (by rw [heb16, hhvN]; omega)).symm.trans ht16
  rw [hbwU, heb16, hhvN, hg] at e16
  have hl16 : t16.s.length = t15.s.length + 10 * wdOf env.w := by rw [← e16]; simp [hWW]; omega
  have hpre16 : ∀ i, i < t15.s.length → t16.s.getD i zero = t15.s.getD i zero := fun i hi => by
    rw [← e16]; dsimp only; rw [List.append_assoc, getD_left _ _ _ hi]
  have hok16 : t16.ok = t15.ok := by rw [← e16]
  have hcw : ∀ n : Nat, n < 2 ^ 32 → (UInt64.ofNat n + 2 * ArxC.wOf (Model env)).toNat = n + 2 * wdOf env.w :=
    fun n hn => by
      rw [UInt64.toNat_add, UInt64.toNat_mul, hwv, u_ofNat (by omega)]
      simp only [UInt64.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hb16 : ∀ jj b, jj < 2 → b < wdOf env.w →
      baseV env t15.s (nV env.w + 908) (rho.toNat + (cfgOf env.w A B).sa) (cfgOf env.w A B).hv
          (jj * wdOf env.w + b) =
        ArxCPos.baseAt (cfgOf env.w A B) (foL env A B).c.lam
          (((rhoL env).drop (cfgOf env.w A B).sa).take (cfgOf env.w A B).hv) jj b := fun jj b hjj hb => by
    rw [baseV_at env A B hok hs _ _ _ _ _ (fun j hj => by rw [← hbwU]; exact hbw j hj) jj b hjj hb,
      hrhoA _ _ (by omega)]
  have htw16 : ∀ i jj b, i < 4 → jj < 2 → b < wdOf env.w →
      t16.s.getD ((UInt64.ofNat t15.s.length + 2 * ArxC.wOf (Model env)).toNat + (2 * i + jj) * wdOf env.w + b) zero =
        mul (sideC (gamL env) i) ((fun jj b => baseV env t15.s (nV env.w + 908)
          (rho.toNat + (cfgOf env.w A B).sa) (cfgOf env.w A B).hv (jj * wdOf env.w + b)) jj b) :=
    fun i jj b hi hjj hb => by
      have := side_entry env hok t15.s (nV env.w + 908) (rho.toNat + (cfgOf env.w A B).sa) (cfgOf env.w A B).hv
        (gamL env) [] i jj b hi hjj hb
      rw [List.append_nil] at this
      rw [hcw _ (by omega), ← e16]; exact this
  have hrA := runSum_eq env hok t16 rho 0 (ArxC.saOf (Model env)) (UInt64.ofNat t16.s.length)
    (UInt64.ofNat t15.s.length + 2 * ArxC.wOf (Model env)) (u_ofNat (by omega)) (by omega) (by omega) (by omega)
    _ (gamL env) (by rw [hcw _ (by omega)]; omega) htw16 sB (ArxC.kvOf (Model env) - 1)
    (by rw [hsBU, hkvu]; omega)
  rw [hwA] at hrA
  have hwA' : (wA : E) = ArxCPos.wAS (cfgOf env.w A B) (foL env A B).c.lam (gamL env)
      ((foL env A B).r.take (cfgOf env.w A B).kv1) (rhoL env) := by
    rw [hrA, hsaN, hkvu, show (0 : UInt64).toNat = 0 from rfl,
      vec_pre t16.s t15.s _ _ (by omega) hpre16, vec_pre t16.s t15.s _ _ (by omega) hpre16, hrho0' _ (by omega),
      hptsv]
    unfold ArxCPos.wAS
    refine sumTo_congr _ fun P _ => ?_
    rw [Nat.zero_add, Wt_congr_base _ _ _ _ hb16]
    rfl
  -- the register table of sub-slot A
  have e17 := (regsFrom_eq env hok t16 rho 0 (ArxC.saOf (Model env)) (UInt64.ofNat t16.s.length)
    (u_ofNat (by omega)) (by omega) (by omega) (by omega)).symm.trans ht17
  have hl17 : t17.s.length = t16.s.length + (ArxC.nOps (Wd env.w)).toNat * wdOf env.w := by rw [← e17]; simp
  have hpre17 : ∀ i, i < t16.s.length → t17.s.getD i zero = t16.s.getD i zero := fun i hi => by
    rw [← e17]; dsimp only; rw [getD_left _ _ _ hi]
  have hok17 : t17.ok = t15.ok := by rw [← e17]; exact hok16
  have hpre17' : ∀ i, i < t15.s.length → t17.s.getD i zero = t15.s.getD i zero := fun i hi => by
    rw [hpre17 _ (by omega), hpre16 _ hi]
  -- sub-slot B, the zero extension, `wB`
  have h19 : (∀ i, i < t15.s.length → t19.s.getD i zero = t15.s.getD i zero) ∧ t19.ok = t15.ok ∧
      (t15.s.length ≤ t19.s.length ∧ t19.s.length < 2 ^ 40) ∧ ((wB : E) = if (cfgOf env.w A B).sp then mul (mul (ArxCPos.zS (cfgOf env.w A B) (rhoL env))
        (ArxCPos.zS (cfgOf env.w A B) (rhoL env))) (ArxCPos.wBS (cfgOf env.w A B) (foL env A B).c.lam (gamL env)
          ((foL env A B).r.take (cfgOf env.w A B).kv1) (rhoL env)) else zero) := by
    cases hsp : ArxC.split (Wd env.w)
    · have hspM : ArxC.split (Model env) = false := hsp
      have hspc : (cfgOf env.w A B).sp = false := hsp
      simp only [hspM, Bool.false_eq_true, ite_false] at ht18 ht19 hwB
      subst ht18 ht19
      refine ⟨hpre17', hok17, ⟨by omega, by omega⟩, ?_⟩
      rw [← hwB, hspc]; rfl
    · have hspM : ArxC.split (Model env) = true := hsp
      have hspc : (cfgOf env.w A B).sp = true := hsp
      simp only [hspM, ite_true] at ht18 ht19 hwB
      have heb18 : (rho + ArxC.sbOf (Model env)).toNat = rho.toNat + (cfgOf env.w A B).sbv := by
        rw [u_add (by omega), hsbN]
      have hg17 : t17.s.getD g.toNat zero = gamL env := by rw [hpre17' _ (by omega), hg]
      have hbw17 : ∀ j, j < 128 → t17.s.getD (nV env.w + 908 + j) zero = bwOf env (foL env A B).c.lam j :=
        fun j hj => by rw [hpre17' _ (by omega), ← hbwU, hbw j hj]
      have e18 := (sideTabs_eq env hok t17 bw g (rho + ArxC.sbOf (Model env)) (ArxC.hvOf (Model env))
        (by omega) (by omega) (by omega) (by rw [heb18, hhvN]; omega)).symm.trans ht18
      rw [hbwU, heb18, hhvN, hg17] at e18
      have hl18 : t18.s.length = t17.s.length + 10 * wdOf env.w := by rw [← e18]; simp [hWW]; omega
      have hpre18 : ∀ i, i < t17.s.length → t18.s.getD i zero = t17.s.getD i zero := fun i hi => by
        rw [← e18]; dsimp only; rw [List.append_assoc, getD_left _ _ _ hi]
      have hok18 : t18.ok = t15.ok := by rw [← e18]; exact hok17
      have hb18 : ∀ jj b, jj < 2 → b < wdOf env.w →
          baseV env t17.s (nV env.w + 908) (rho.toNat + (cfgOf env.w A B).sbv) (cfgOf env.w A B).hv
              (jj * wdOf env.w + b) =
            ArxCPos.baseAt (cfgOf env.w A B) (foL env A B).c.lam
              (((rhoL env).drop (cfgOf env.w A B).sbv).take (cfgOf env.w A B).hv) jj b := fun jj b hjj hb => by
        rw [baseV_at env A B hok hs _ _ _ _ _ hbw17 jj b hjj hb, vec_pre t17.s t15.s _ _ (by omega) hpre17',
          hrhoA _ _ (by omega)]
      have htw18 : ∀ i jj b, i < 4 → jj < 2 → b < wdOf env.w →
          t18.s.getD ((UInt64.ofNat t17.s.length + 2 * ArxC.wOf (Model env)).toNat + (2 * i + jj) * wdOf env.w + b)
            zero = mul (sideC (gamL env) i) ((fun jj b => baseV env t17.s (nV env.w + 908)
              (rho.toNat + (cfgOf env.w A B).sbv) (cfgOf env.w A B).hv (jj * wdOf env.w + b)) jj b) :=
        fun i jj b hi hjj hb => by
          have := side_entry env hok t17.s (nV env.w + 908) (rho.toNat + (cfgOf env.w A B).sbv)
            (cfgOf env.w A B).hv (gamL env) [] i jj b hi hjj hb
          rw [List.append_nil] at this
          rw [hcw _ (by omega), ← e18]; exact this
      have e19 := (regsFrom_eq env hok t18 rho (1 <<< ArxC.saOf (Model env)) (ArxC.sbOf (Model env))
        (UInt64.ofNat t18.s.length) (u_ofNat (by omega)) (by omega) (by omega) (by omega)).symm.trans ht19
      have hl19 : t19.s.length = t18.s.length + (ArxC.nOps (Wd env.w)).toNat * wdOf env.w := by rw [← e19]; simp
      have hpre19 : ∀ i, i < t18.s.length → t19.s.getD i zero = t18.s.getD i zero := fun i hi => by
        rw [← e19]; dsimp only; rw [getD_left _ _ _ hi]
      have hpre19' : ∀ i, i < t15.s.length → t19.s.getD i zero = t15.s.getD i zero := fun i hi => by
        rw [hpre19 _ (by omega), hpre18 _ (by omega), hpre17' _ hi]
      refine ⟨hpre19', by rw [← e19]; exact hok18, ⟨by omega, by omega⟩, ?_⟩
      rw [hspc, if_pos rfl, ← hwB, mul_def, mul_def]
      -- `z`
      have hle : ArxC.sbOf (Model env) + ArxC.hvOf (Model env) ≤ ArxC.saOf (Model env) + ArxC.hvOf (Model env) := by
        apply UInt64.le_iff_toNat_le.2; rw [u_add (by omega), u_add (by omega)]; omega
      have hz' := onePlus_eq t19 rho (ArxC.sbOf (Model env) + ArxC.hvOf (Model env))
        (ArxC.saOf (Model env) + ArxC.hvOf (Model env)) hle (by rw [u_add (by omega)]; omega)
      rw [hz, u_add (show (ArxC.sbOf (Model env)).toNat + (ArxC.hvOf (Model env)).toNat < 2 ^ 64 by omega),
        u_add (show (ArxC.saOf (Model env)).toNat + (ArxC.hvOf (Model env)).toNat < 2 ^ 64 by omega),
        hsaN, hsbN, hhvN] at hz'
      have hzS : (z : E) = ArxCPos.zS (cfgOf env.w A B) (rhoL env) := by
        rw [hz']
        unfold ArxCPos.zS
        rw [eqTab_zero_pre, List.length_drop, hrhoL,
          show (cfgOf env.w A B).sa + (cfgOf env.w A B).hv - ((cfgOf env.w A B).sbv + (cfgOf env.w A B).hv) =
            PP env.w - ((cfgOf env.w A B).sbv + (cfgOf env.w A B).hv) by rw [hPc]]
        refine Dsig.Verifier.ArxCLag.pre_congr _ fun q hq => ?_
        rw [getD_drop, hpre19' _ (by omega), ← hrho _ (by omega), Nat.add_assoc]
      rw [hzS]
      refine congrArg (mul _) ?_
      -- `W_B~`
      rw [← ht19] at hwB
      have hrB := runSum_eq env hok t18 rho (1 <<< ArxC.saOf (Model env)) (ArxC.sbOf (Model env))
        (UInt64.ofNat t18.s.length) (UInt64.ofNat t17.s.length + 2 * ArxC.wOf (Model env)) (u_ofNat (by omega))
        (by omega) (by omega) (by omega) _ (gamL env) (by rw [hcw _ (by omega)]; omega) htw18 sB
        (ArxC.kvOf (Model env) - 1) (by rw [hsBU, hkvu]; omega)
      have hpre18' : ∀ i, i < t15.s.length → t18.s.getD i zero = t15.s.getD i zero := fun i hi => by
        rw [hpre18 _ (by omega), hpre17' _ hi]
      rw [← ht19, hrB, one_shl _ (by omega), hsaN, hsbN, hkvu, vec_pre t18.s t15.s _ _ (by omega) hpre18',
        vec_pre t18.s t15.s _ _ (by omega) hpre18', hrho0' _ (by omega), hptsv]
      unfold ArxCPos.wBS
      refine sumTo_congr _ fun P _ => ?_
      rw [Wt_congr_base _ _ _ _ hb18]
      rfl
  obtain ⟨hpre19, hok19, ⟨hl19a, hl19b⟩, hwB'⟩ := h19
  -- the result
  have hVu : (ArxC.rowVars (H := Model env)).toNat = nV env.w := rfl
  have hPu : (ArxC.saOf (Model env) + ArxC.hvOf (Model env)).toNat = PP env.w := u_add (by omega)
  have hperu : ((if ArxC.split (Model env) = true then 2 else 1) * ArxC.parts (Model env)).toNat =
      ArxCPos.per (cfgOf env.w A B) * nM env.w := by
    unfold ArxCPos.per; show _ = (if ArxC.split (Wd env.w) = true then 2 else 1) * nM env.w
    have hsw : ArxC.split (Model env) = ArxC.split (Wd env.w) := rfl
    rw [hsw, UInt64.toNat_mul]
    by_cases h : ArxC.split (Wd env.w) = true
    · simp only [h, ite_true, UInt64.reduceToNat]; change (2 * nM env.w) % _ = _; omega
    · simp only [h, Bool.false_eq_true, ite_false, UInt64.reduceToNat]; change (1 * nM env.w) % _ = _; omega
  have htl : ∀ X : Model env, ArxC.pushAll (H := Model env) (ArxC.pushAll (H := Model env)
      (ArxC.pushAll (H := Model env) (ArxC.Ops.assertZero t19 X) (ArxC.rowVars (H := Model env))
        fun t' i => ArxC.Ops.get t' (sB + i)) (ArxC.saOf (Model env) + ArxC.hvOf (Model env))
        (fun t' i => ArxC.Ops.get t' (rho + i))) ((if ArxC.split (Model env) = true then 2 else 1) * ArxC.parts (Model env))
        (fun t' i => ArxC.Ops.get t' (vB + i)) =
      ({ ArxC.Ops.assertZero t19 X with
        s := t19.s ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env ++ valsL env A B } : St E) := fun X => by
    rw [tail_eq env (ArxC.Ops.assertZero t19 X) t19.s rfl _ _ _ sB rho vB
      (fun k => chAt env (nV env.w - min (nV env.w) 8 + 2 + k)) (fun j => chAt env (nOuter env.w + 1 + j))
      (fun i => (env.P (env.ch.take (nOuter env.w + 1 + PP env.w)) (1 + nV env.w + nM env.w + PP env.w)).getD i zero)
      (by omega) (by rw [hsBU, hVu]; omega) (by rw [hPu]; omega) (by rw [hperu]; omega)
      (fun k hk => by rw [hpre19 _ (by omega), hpts k (by rwa [hVu] at hk)])
      (fun k hk => by
        rw [hPu] at hk
        rw [hpre19 _ (by omega), hrho k hk]; unfold rhoL; rw [getD_range_map _ _ _ hk])
      (fun k hk => by
        rw [hperu] at hk
        rw [hpre19 _ (by omega), hval k]; unfold valsL; rw [getD_range_map _ _ _ hk]),
      hVu, hPu, hperu]
    rfl
  rw [htl]
  refine ⟨?_, t19.s, rfl⟩
  show (ArxC.Ops.assertZero (H := Model env) t19 _).ok = _
  rw [assertZero_def]
  dsimp only
  rw [hok19]
  have key : ∀ x : E, x = posValS env A B → (t15.ok && @decide (x = zero) (Classical.propDecidable _)) =
      (t15.ok && @decide (posValS env A B = zero) (Classical.propDecidable _)) := fun x hx => by subst hx; rfl
  refine key _ ?_
  rw [add_def, sum_eq, hred]
  unfold posValS
  refine congrArg (add _) ?_
  rw [show (ArxC.parts (Model env)).toNat = nM env.w from rfl]
  refine sumTo_congr _ fun m hm => ?_
  have hm64 : m < 2 ^ 64 := by omega
  cases hsp : ArxC.split (Wd env.w)
  · have hspM : ArxC.split (Model env) = false := hsp
    have hspc : (cfgOf env.w A B).sp = false := hsp
    have hper : ArxCPos.per (cfgOf env.w A B) = 1 := by unfold ArxCPos.per; rw [hspc]; rfl
    have hpm : ArxCPos.per (cfgOf env.w A B) * nM env.w = 1 * nM env.w := by rw [hper]
    have hi : (vB + 1 * UInt64.ofNat m).toNat = vB.toNat + 1 * m := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
    simp only [hspM, hspc, Bool.false_eq_true, ite_false, hper, add_def, mul_def, get_def, pow_eq, hi,
      u_ofNat hm64, hwA']
    rw [hpre19 _ (by omega), hval]
    rfl
  · have hspM : ArxC.split (Model env) = true := hsp
    have hspc : (cfgOf env.w A B).sp = true := hsp
    have hper : ArxCPos.per (cfgOf env.w A B) = 2 := by unfold ArxCPos.per; rw [hspc]; rfl
    have hpm : ArxCPos.per (cfgOf env.w A B) * nM env.w = 2 * nM env.w := by rw [hper]
    have hi : (vB + 2 * UInt64.ofNat m).toNat = vB.toNat + 2 * m := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
    have hi1 : (vB + 2 * UInt64.ofNat m + 1).toNat = vB.toNat + (2 * m + 1) := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
    rw [hspc, if_pos rfl] at hwB'
    simp only [hspM, hspc, ite_true, hper, add_def, mul_def, get_def, pow_eq, hi, hi1, u_ofNat hm64, hwA', hwB']
    rw [hpre19 _ (by omega), hval, hpre19 _ (by omega), hval]
    rfl

theorem receive_val (hok : ArxC.wordsOk (Wd env.w) = true) (hs : env.skipPt = Dsig.Compiler.ArxSkip.skipPoint)
    (hlen : nOuter env.w + 1 + PP env.w ≤ env.ch.length) :
    (ArxC.receive (H := Model env) ⟨[], 0, 0, true⟩).ok =
        ((ArxC.outer (H := Model env) ⟨[], 0, 0, true⟩).ok &&
          @decide (posValS env A B = zero) (Classical.propDecidable _)) ∧
      ∃ pre : List E, (ArxC.receive (H := Model env) ⟨[], 0, 0, true⟩).s =
        pre ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env ++ valsL env A B := by
  have hok' : ArxC.wordsOk (Model env) = true := hok
  obtain ⟨hM1, hM64, hV104, hvm, hv0⟩ := words_facts env.w hok
  have wf := Dsig.Verifier.ArxCPosModel.cfg_wf env.w hok A B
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
  unfold ArxC.receive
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
  generalize ht12 : ArxC.sideTabs (H := Model env) (⟨X10 ++ [env.ch.getD (nOuter env.w) zero], nOuter env.w + 1,
      1 + nV env.w + nM env.w, ok1⟩ : St E) (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130 + 7 + ArxC.lagBW)
      (UInt64.ofNat X10.length) 0 0 = t12
  generalize hcst : ArxC.cstSum (H := Model env) t12 (UInt64.ofNat (X10 ++ [env.ch.getD (nOuter env.w) zero]).length +
      2 * ArxC.wOf (Model env)) (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130 + 7 + 1027 + 1 + 5 * ArxC.rowVars (H := Model env))
      (ArxC.kvOf (Model env) - 1) = cst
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
  have hkv1 : (cfgOf env.w A B).kv1 ≤ nV env.w := by
    have := wf.hkv 0 (by simp [cfgOf, vsOf_length]; omega)
    rwa [show Dsig.Compiler.ArxSkipSound.rv (cfgOf env.w A B).vs 0 = nV env.w from by
      show Dsig.Compiler.ArxSkipSound.rv (vsOf env.w) 0 = _; rw [rv_vsOf env.w 0 (by omega), hv0]] at this
  have hkvu : (ArxC.kvOf (Model env) - 1).toNat = (cfgOf env.w A B).kv1 := rfl
  obtain ⟨hFr, hFlam, -, hFfin⟩ := foL_facts env A B (by omega)
  -- `γ`'s side tables
  have hγ12 : (X10 ++ [env.ch.getD (nOuter env.w) zero]).getD (UInt64.ofNat X10.length).toNat zero = gamL env := by
    rw [u_ofNat (by omega), show X10.length = X10.length + 0 from rfl, getD_mid]; rfl
  have e12 := (sideTabs_eq env hok ⟨X10 ++ [env.ch.getD (nOuter env.w) zero], nOuter env.w + 1, 1 + nV env.w + nM env.w,
    ok1⟩ (UInt64.ofNat 0 + ArxC.rowVars (H := Model env) + 130 + 7 + ArxC.lagBW) (UInt64.ofNat X10.length) 0 0
    (by simp; omega) (by simp only [List.length_append, List.length_singleton]; rw [hbwN]; omega)
    (by simp only [List.length_append, List.length_singleton]; rw [u_ofNat (by omega)]; omega) (by simp)).symm.trans ht12
  rw [hγ12, hbwN, show (0 : UInt64).toNat = 0 from rfl] at e12
  have hWW : W env = wdOf env.w := rfl
  have hl12 : t12.s.length = X10.length + 1 + 10 * wdOf env.w := by rw [← e12]; simp [hWW]; omega
  have hp12 : ∀ i, i < X10.length + 1 → t12.s.getD i zero = (X10 ++ [env.ch.getD (nOuter env.w) zero]).getD i zero :=
    fun i hi => by
      rw [← e12]; dsimp only
      rw [getD_left _ _ _ (by simp [hWW]; omega), getD_left _ _ _ (by simp; omega)]
  have hd12 : t12.d = nOuter env.w + 1 := by rw [← e12]
  have hn12 : t12.n = 1 + nV env.w + nM env.w := by rw [← e12]
  have hok12 : t12.ok = ok1 := by rw [← e12]
  have hbw11 : ∀ j, j < 128 → (X10 ++ [env.ch.getD (nOuter env.w) zero]).getD (nV env.w + 908 + j) zero =
      bwOf env (chAt env (nV env.w - min (nV env.w) 8 + 1)) j := fun j hj => by
    rw [getD_left _ _ _ (by omega)]; exact hXbw j hj
  have hcst2 : cst = ArxCPos.cstC (cfgOf env.w A B) (chAt env (nV env.w - min (nV env.w) 8 + 1)) (gamL env)
      ((foL env A B).r.take (cfgOf env.w A B).kv1) := by
    rw [← hcst, ← e12, Dsig.Verifier.ArxCPosModel.cstOk env.w hok env rfl _ _ _ _
      (fun jj b => baseV env (X10 ++ [env.ch.getD (nOuter env.w) zero]) (nV env.w + 908) 0 0
        (jj * wdOf env.w + b)) (gamL env) (by simp [hWW]; omega) (by simp [hwv, hWW]; omega)
      (fun i jj b hi hjj hb => by
        have := side_entry env hok (X10 ++ [env.ch.getD (nOuter env.w) zero]) (nV env.w + 908) 0 0 (gamL env) [] i jj b
          hi hjj hb
        rw [List.append_nil] at this
        have hidx : (UInt64.ofNat (X10 ++ [env.ch.getD (nOuter env.w) zero]).length + 2 * ArxC.wOf (Model env)).toNat
            = (X10 ++ [env.ch.getD (nOuter env.w) zero]).length + 2 * wdOf env.w := by
          rw [UInt64.toNat_add, UInt64.toNat_mul, hwv, u_ofNat (by simp; omega)]
          simp only [UInt64.reduceToNat, List.length_append, List.length_singleton]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hidx]; exact this)
      (by rw [hsBN, hkvu]; simp [hWW]; omega)]
    rw [hsBN, hkvu]
    have hv : vec ((X10 ++ [env.ch.getD (nOuter env.w) zero]) ++ (List.range (2 * W env)).map (baseV env
        (X10 ++ [env.ch.getD (nOuter env.w) zero]) (nV env.w + 908) 0 0) ++
        (List.range (8 * W env)).map (fun i => mul (sideC (gamL env) (i / (2 * W env))) (baseV env
          (X10 ++ [env.ch.getD (nOuter env.w) zero]) (nV env.w + 908) 0 0 (i % (2 * W env)))))
        (6 * nV env.w + 1165) (cfgOf env.w A B).kv1 = (foL env A B).r.take (cfgOf env.w A B).kv1 := by
      rw [hFr]
      refine vec_eq _ _ _ _ (by simp [ptsL]; omega) fun k hk => ?_
      rw [getD_left _ _ _ (by simp [hWW]; omega), getD_left _ _ _ (by simp; omega), getD_left _ _ _ (by omega),
        hXpts k (by omega), List.getD_eq_getElem?_getD, List.getElem?_take]
      simp [ptsL, show k < nV env.w by omega, chAt, hk]
    have hb0 : ∀ jj b, jj < 2 → b < wdOf env.w →
        baseV env (X10 ++ [env.ch.getD (nOuter env.w) zero]) (nV env.w + 908) 0 0 (jj * wdOf env.w + b) =
          ArxCPos.baseAt (cfgOf env.w A B) (chAt env (nV env.w - min (nV env.w) 8 + 1)) [] jj b := fun jj b hjj hb => by
      rw [baseV_at env A B hok hs _ _ _ _ _ hbw11 jj b hjj hb]
      rfl
    rw [fOf_congr_base _ _ _ _ hb0]
    dsimp only
    rw [hv]
    unfold ArxCPos.cstC
    refine (ArxCPos.fOf_lin (cfgOf env.w A B) (fun h => eqTab [] h) (fun h => ArxCPos.baseH (cfgOf env.w A B).w
      (chAt env (nV env.w - min (nV env.w) 8 + 1)) h) (gamL env) _ (fun _ => false) _).trans ?_
    exact sumTo_congr _ fun h _ => one_mul _
  have hPb : (ArxC.saOf (Model env) + ArxC.hvOf (Model env)).toNat ≤ 41 := by rw [hPu]; unfold PP; omega
  have hPb' : PP env.w ≤ 41 := by unfold PP; omega
  have hMv : (ArxC.parts (Model env)).toNat = (cfgOf env.w A B).vs.length := by
    show nM env.w = (vsOf env.w).length; rw [vsOf_length]
  have htg2 : tgt = ArxCPos.tgtC (cfgOf env.w A B) (foL env A B) (gamL env) := by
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
      ArxCPos.per (cfgOf env.w A B) * nM env.w := by
    unfold ArxCPos.per; show _ = (if ArxC.split (Wd env.w) = true then 2 else 1) * nM env.w
    have hsw : ArxC.split (Model env) = ArxC.split (Wd env.w) := rfl
    rw [hsw, UInt64.toNat_mul]
    by_cases h : ArxC.split (Wd env.w) = true
    · simp only [h, ite_true, UInt64.reduceToNat]; change (2 * nM env.w) % _ = _; omega
    · simp only [h, Bool.false_eq_true, ite_false, UInt64.reduceToNat]; change (1 * nM env.w) % _ = _; omega
  rw [recv_def, hd14, hn14, hperu] at ht15
  have hs15 : t15.s = t14.s ++ valsL env A B := by
    rw [← ht15]; rfl
  have hok15 : t15.ok = ok1 := by rw [← ht15]; exact hok14
  have hvl : (valsL env A B).length = ArxCPos.per (cfgOf env.w A B) * nM env.w := by simp [valsL]
  have hperM : ArxCPos.per (cfgOf env.w A B) * nM env.w ≤ 128 := by
    unfold ArxCPos.per; split <;> omega
  have hl14 : t14.s.length = t13.s.length + PP env.w := by rw [hs14, List.length_append, hrhoL]
  have hl15 : t15.s.length = t14.s.length + ArxCPos.per (cfgOf env.w A B) * nM env.w := by
    rw [hs15, List.length_append, hvl]
  clear hX10 ho hXden hXfin hok1 hγ hdnN ht12 hcst2 hcst htg ht13 ht14 ht15 hFfin hγ12 e12 hd12 hn12 hok12 hPb hMv e13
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
  rw [hok15] at hT
  exact hT

end recv

#assert_std_axioms getD_take getD_drop vec_pre tail_eq pos_tail receive_val

end Dsig.Verifier.ArxCPosVal

import Dsig.Verifier.ArxCPosModel

/-! # The compiled receiver of `ArxCo` after its values arrive

`key_w`: the key part at the positions point, `ArxC.keyW`, at the model instance of
`Dsig.Verifier.ArxCSound` over `E` (a run of `w` zeros, per sub-slot the side tables, the table of
`eq(ρ, ·)` that `eqPush` lays out, the registers and the run's weight) ends the list with the two
sub-slots' weights `ArxCPos.wAS` and `zS² · ArxCPos.wBS`. `pos_tail`: from the state
`ArxC.receive` reaches once the positions rounds' values arrive, the rest of the compiled receiver
(the key part, the positions check and the pushes of the result) accepts exactly when that state
did and `ArxCPosModel.posValS` is zero. `Dsig.Verifier.ArxCPosVal` discharges their hypotheses
from the compiled code's earlier steps.
-/

namespace Dsig.Verifier.ArxCPosTail

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.ArxCSound Dsig.Verifier.ArxCRun Dsig.Verifier.ArxCModel Dsig.Verifier.ArxCSlots
  Dsig.Verifier.ArxCSlotsRun Dsig.Verifier.ArxCPosRun Dsig.Verifier.ArxCPosModel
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

/-- What `ArxC.receive` runs after the values arrive, from the state `t15`: the key part at the
positions point (`ArxC.keyW`, which pushes the weights `wA`, `wB` of the two sub-slots at `ρ`),
the positions check (`red` the rounds' last claim, `gam` = `γ`) and the pushes of the result.
`bw`, `g`, `rho`, `vB`, `sB` are the receiver's indices of the bit weights, `γ`, `ρ`, the values
and the row point. -/
noncomputable def tailT (t15 : Tok env) (red gam : Model env) (bw g rho vB sB : UInt64) : Tok env :=
  let M := ArxC.parts (Model env)
  let hv := ArxC.hvOf (Model env)
  let V := ArxC.rowVars (H := Model env)
  let sa := ArxC.saOf (Model env)
  let sp := ArxC.split (Model env)
  let per : UInt64 := if sp then 2 else 1
  let P := sa + hv
  let g3 := ArxC.Ops.mul (H := Model env) (ArxC.Ops.mul (H := Model env) gam gam) gam
  let t19 := ArxC.keyW (H := Model env) t15 bw g sB rho
  let n19 := ArxC.Ops.len (H := Model env) t19
  let wA : Model env := ArxC.Ops.get t19 (n19 - 2)
  let wB : Model env := ArxC.Ops.get t19 (n19 - 1)
  let t20 := ArxC.Ops.assertZero t19 (ArxC.Ops.add (H := Model env) red (ArxC.sum (H := Model env) M fun m =>
    ArxC.Ops.add (H := Model env) (ArxC.Ops.mul (H := Model env) (ArxC.Ops.get t19 (vB + per * m))
        (ArxC.Ops.mul (H := Model env) wA (ArxC.pow (H := Model env) g3 m)))
      (if sp then ArxC.Ops.mul (H := Model env) (ArxC.Ops.get t19 (vB + per * m + 1))
        (ArxC.Ops.mul (H := Model env) wB (ArxC.pow (H := Model env) g3 m)) else ArxC.zero)))
  let t21 := ArxC.pushAll (H := Model env) t20 V fun t' i => ArxC.Ops.get t' (sB + i)
  let t22 := ArxC.pushAll (H := Model env) t21 P fun t' i => ArxC.Ops.get t' (rho + i)
  ArxC.pushAll (H := Model env) t22 (per * M) fun t' i => ArxC.Ops.get t' (vB + i)

/-- **`ArxC.receive` is its first phases, then `tailT`**: the definition as it stands, with the
part after the values arrive folded as `tailT` (by `rfl`). `ArxCPosVal.receive_val` rewrites
with it, so that its steps never compare the first phases' tables with the tail's. -/
theorem receive_tail (t0 : Tok env) :
    ArxC.receive (H := Model env) t0 =
      let M := ArxC.parts (Model env)
      let hv := ArxC.hvOf (Model env)
      let V := ArxC.rowVars (H := Model env)
      let sa := ArxC.saOf (Model env)
      let sp := ArxC.split (Model env)
      let per : UInt64 := if sp then 2 else 1
      let P := sa + hv
      let tau := ArxC.Ops.len (H := Model env) t0
      let dn := tau + V + 130
      let lg := dn + 7
      let sB := lg + 1027 + 1 + 5 * V
      let fB := sB + V
      let t10 := ArxC.outer (H := Model env) t0
      let g := ArxC.Ops.len (H := Model env) t10
      let t11 := ArxC.Ops.draw (H := Model env) t10
      let gam : Model env := ArxC.Ops.get t11 g
      let g3 := ArxC.Ops.mul (H := Model env) (ArxC.Ops.mul (H := Model env) gam gam) gam
      let bw := lg + ArxC.lagBW
      let t12 := ArxC.keyCst (H := Model env) t11 bw g sB
      let cst : Model env := ArxC.top (H := Model env) t12
      let target := ArxC.Ops.add (H := Model env)
        (ArxC.sum (H := Model env) M fun m => ArxC.Ops.mul (H := Model env) (ArxC.pow (H := Model env) g3 m) cst)
        (ArxC.sum (H := Model env) M fun m =>
          ArxC.Ops.mul (H := Model env) (ArxC.Ops.add (H := Model env) (ArxC.Ops.add (H := Model env)
              (ArxC.Ops.get t12 (fB + 3 * m)) (ArxC.Ops.mul (H := Model env) (ArxC.Ops.get t12 (fB + 3 * m + 1)) gam))
            (ArxC.Ops.mul (H := Model env) (ArxC.Ops.get t12 (fB + 3 * m + 2)) (ArxC.Ops.mul (H := Model env) gam gam)))
            (ArxC.pow (H := Model env) g3 m))
      let rq := ArxC.Ops.len (H := Model env) t12
      let t13 := ArxC.quadRounds (H := Model env) t12 dn target P 3
      let rho := ArxC.Ops.len (H := Model env) t13
      let t14 := ArxC.pointOf (H := Model env) t13 rq 4 P
      let vB := ArxC.Ops.len (H := Model env) t14
      let t15 := ArxC.Ops.recv (H := Model env) t14 4 (per * M)
      tailT env t15 (ArxC.top (H := Model env) t13) gam bw g rho vB sB := rfl

/-- A list that agrees with `s` below `s`'s length and is no shorter extends `s`. -/
theorem ext_of_getD (s s' : List E) (hl : s.length ≤ s'.length)
    (h : ∀ i, i < s.length → s'.getD i zero = s.getD i zero) : s' = s ++ s'.drop s.length := by
  conv => lhs; rw [← List.take_append_drop s.length s']
  refine congrArg (· ++ _) (List.ext_getElem (by simp; omega) fun i h1 h2 => ?_)
  have := h i h2
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < s'.length),
    List.getElem?_eq_getElem h2] at this
  simpa [List.getElem_take] using this

/-- **The key part at the positions point** (`ArxC.keyW`): on a state `t15` whose list holds the
Lagrange bit weights at `bw`, `γ` at `g`, the row point at `sB` and the positions point `ρ` at
`rho`, the key part keeps the verdict, extends the list and ends it with sub-slot A's weight
`ArxCPos.wAS` and B's zero-extended weight `zS² · ArxCPos.wBS` (zero when the slot is not split).
The two eq tables `eqPush` lays out and the zero run discharge `ArxCSlotsRun.runSum_eq`'s `TabAt`
and `ZeroAt`. About `ArxC.keyW`, the definition the native receiver runs, at the model instance.
Hypotheses: `hok` the compiled `wordsOk`; `hs` the kernel contract of `ax_skip_pt`; the rest are
discharged by `ArxCPosVal.receive_val` from the compiled code's earlier steps (through `pos_tail`). -/
theorem key_w (hok : ArxC.wordsOk (Wd env.w) = true) (hs : env.skipPt = (Dsig.Compiler.ArxSkipSound.skipPt CF))
    (hlen : nOuter env.w + 1 + PP env.w ≤ env.ch.length)
    (t15 : Tok env) (bw g rho sB : UInt64)
    (hbwU : bw.toNat = nV env.w + 908) (hsBU : sB.toNat = 6 * nV env.w + 1165)
    (hrho0 : 7 * nV env.w + 1165 ≤ rho.toNat) (hgU : g.toNat < rho.toNat)
    (hl15 : rho.toNat + PP env.w ≤ t15.s.length) (hsmall : t15.s.length < 2 ^ 20)
    (hg : t15.s.getD g.toNat zero = gamL env)
    (hbw : ∀ j, j < 128 → t15.s.getD (bw.toNat + j) zero = bwOf env (foL pins env A B).c.lam j)
    (hpts : ∀ k, k < nV env.w → t15.s.getD (sB.toNat + k) zero = chAt env (nV env.w - min (nV env.w) 8 + 2 + k))
    (hrho : ∀ k, k < PP env.w → t15.s.getD (rho.toNat + k) zero = (rhoL env).getD k zero) :
    (ArxC.keyW (H := Model env) t15 bw g sB rho).ok = t15.ok ∧ (ArxC.keyW (H := Model env) t15 bw g sB rho).d = t15.d ∧
      (ArxC.keyW (H := Model env) t15 bw g sB rho).s.length < 2 ^ 42 ∧
      ∃ mid : List E, (ArxC.keyW (H := Model env) t15 bw g sB rho).s = t15.s ++ mid ++
        [ArxCPos.wAS (cfgOf pins env.w A B) (foL pins env A B).c.lam (gamL env)
            ((foL pins env A B).r.take (cfgOf pins env.w A B).kv1) (rhoL env),
          if (cfgOf pins env.w A B).sp then mul (mul (ArxCPos.zS (cfgOf pins env.w A B) (rhoL env))
            (ArxCPos.zS (cfgOf pins env.w A B) (rhoL env))) (ArxCPos.wBS (cfgOf pins env.w A B) (foL pins env A B).c.lam (gamL env)
              ((foL pins env A B).r.take (cfgOf pins env.w A B).kv1) (rhoL env)) else zero] := by
  obtain ⟨hM1, hM64, hV104, -, hv0⟩ := words_facts env.w hok
  have wf := Dsig.Verifier.ArxCPosModel.cfg_wf pins env.w hok A B
  have hW := wdOf_pos env.w hok
  have hok2 := hok
  simp only [ArxC.wordsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hok2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsa40, -⟩ := hok2
  have hsaM : (ArxC.saOf (Model env)).toNat ≤ 40 := by
    show (ArxC.saOf (Wd env.w)).toNat ≤ 40; simpa using UInt64.le_iff_toNat_le.1 hsa40
  have hhvM : (ArxC.hvOf (Model env)).toNat ≤ 1 := by
    show (ArxC.hvOf (Wd env.w)).toNat ≤ 1; unfold ArxC.hvOf; split <;> simp
  have hsbM : (ArxC.sbOf (Model env)).toNat ≤ (ArxC.saOf (Model env)).toNat := wf.hsb
  have hsaN : (ArxC.saOf (Model env)).toNat = (cfgOf pins env.w A B).sa := rfl
  have hhvN : (ArxC.hvOf (Model env)).toNat = (cfgOf pins env.w A B).hv := rfl
  have hsbN : (ArxC.sbOf (Model env)).toNat = (cfgOf pins env.w A B).sbv := rfl
  have hPc : PP env.w = (cfgOf pins env.w A B).sa + (cfgOf pins env.w A B).hv := rfl
  have hwv : (ArxC.wOf (Model env)).toNat = wdOf env.w := rfl
  have hWW : W env = wdOf env.w := rfl
  have hkvu : (ArxC.kvOf (Model env) - 1).toNat = (cfgOf pins env.w A B).kv1 := rfl
  have hkv1 : (cfgOf pins env.w A B).kv1 ≤ nV env.w := by
    have := wf.hkv 0 (by simp [cfgOf, vsOf_length]; omega)
    rwa [show Dsig.Compiler.ArxSkipSound.rv (cfgOf pins env.w A B).vs 0 = nV env.w from by
      show Dsig.Compiler.ArxSkipSound.rv (vsOf env.w) 0 = _; rw [rv_vsOf env.w 0 (by omega), hv0]] at this
  have hrhoL : (rhoL env).length = PP env.w := by simp [rhoL]
  have hperM : ArxCPos.per (cfgOf pins env.w A B) * nM env.w ≤ 128 := by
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
  have hptsv : vec t15.s sB.toNat (cfgOf pins env.w A B).kv1 = (foL pins env A B).r.take (cfgOf pins env.w A B).kv1 := by
    rw [hFr]
    refine vec_eq _ _ _ _ (by simp [ptsL]; omega) fun k hk => ?_
    rw [hpts k (by omega), getD_take _ _ _ hk]
    simp [ptsL, show k < nV env.w by omega, chAt]
  have h2sa : 2 ^ (cfgOf pins env.w A B).sa ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by rw [← hsaN]; exact hsaM)
  have h2sb : 2 ^ (cfgOf pins env.w A B).sbv ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by rw [← hsbN]; omega)
  have hZu : (UInt64.ofNat t15.s.length).toNat = t15.s.length := u_ofNat (by omega)
  have h2a : 0 < 2 ^ (cfgOf pins env.w A B).sa := Nat.two_pow_pos _
  have h2b : 0 < 2 ^ (cfgOf pins env.w A B).sbv := Nat.two_pow_pos _
  unfold ArxC.keyW
  simp only [len_def]
  generalize htz : ArxC.pushAll (H := Model env) t15 (ArxC.wOf (Model env)) (fun _ _ => ArxC.zero) = tz
  generalize ht16a : ArxC.sideTabs (H := Model env) tz bw g (rho + ArxC.saOf (Model env)) (ArxC.hvOf (Model env)) = t16a
  generalize ht16 : ArxC.Ops.eqPush (H := Model env) t16a rho (ArxC.saOf (Model env)) = t16
  generalize hwA : ArxC.runSum (H := Model env) (ArxC.regsFrom (H := Model env) t16 (UInt64.ofNat t16a.s.length) 0
      (ArxC.saOf (Model env)) (UInt64.ofNat t16.s.length) (UInt64.ofNat t15.s.length) 0 0) (UInt64.ofNat t16a.s.length) 0
      (ArxC.saOf (Model env)) (UInt64.ofNat t16.s.length) (UInt64.ofNat t15.s.length)
      (UInt64.ofNat tz.s.length + 2 * ArxC.wOf (Model env)) sB (ArxC.kvOf (Model env) - 1) = wA
  generalize ht17 : ArxC.regsFrom (H := Model env) t16 (UInt64.ofNat t16a.s.length) 0 (ArxC.saOf (Model env))
      (UInt64.ofNat t16.s.length) (UInt64.ofNat t15.s.length) 0 0 = t17
  generalize ht18a : (if ArxC.split (Model env) = true then ArxC.sideTabs (H := Model env) t17 bw g
      (rho + ArxC.sbOf (Model env)) (ArxC.hvOf (Model env)) else t17) = t18a
  generalize ht18 : (if ArxC.split (Model env) = true then ArxC.Ops.eqPush (H := Model env) t18a rho (ArxC.sbOf (Model env))
      else t18a) = t18
  generalize ht19 : (if ArxC.split (Model env) = true then ArxC.regsFrom (H := Model env) t18 (UInt64.ofNat t18a.s.length)
      (1 <<< ArxC.saOf (Model env)) (ArxC.sbOf (Model env)) (UInt64.ofNat t18.s.length) (UInt64.ofNat t15.s.length) 0 0
      else t18) = t19
  generalize hz : ArxC.onePlus (H := Model env) t19 rho (ArxC.sbOf (Model env) + ArxC.hvOf (Model env))
    (ArxC.saOf (Model env) + ArxC.hvOf (Model env)) = z
  generalize hwB : (if ArxC.split (Model env) = true then ArxC.Ops.mul (H := Model env) (ArxC.Ops.mul (H := Model env) z z)
      (ArxC.runSum (H := Model env) t19 (UInt64.ofNat t18a.s.length) (1 <<< ArxC.saOf (Model env)) (ArxC.sbOf (Model env))
        (UInt64.ofNat t18.s.length) (UInt64.ofNat t15.s.length) (UInt64.ofNat t17.s.length + 2 * ArxC.wOf (Model env)) sB
        (ArxC.kvOf (Model env) - 1)) else ArxC.zero) = wB
  -- the run of zeros
  have etz : tz = ({ t15 with s := t15.s ++ (List.range (wdOf env.w)).map (fun _ => (zero : E)) } : St E) := by
    rw [← htz]; exact pushAll_eq t15 _ _ _ fun _ _ => rfl
  have hltz : tz.s.length = t15.s.length + wdOf env.w := by rw [etz]; simp
  have hpretz : ∀ i, i < t15.s.length → tz.s.getD i zero = t15.s.getD i zero := fun i hi => by
    rw [etz]; exact getD_left _ _ _ hi
  have hoktz : tz.ok = t15.ok := by rw [etz]
  have hdtz : tz.d = t15.d := by rw [etz]
  -- sub-slot A
  have heb16 : (rho + ArxC.saOf (Model env)).toNat = rho.toNat + (cfgOf pins env.w A B).sa := by
    rw [u_add (by omega), hsaN]
  have e16a := (sideTabs_eq env hok tz bw g (rho + ArxC.saOf (Model env)) (ArxC.hvOf (Model env))
    (by omega) (by omega) (by omega) (by rw [heb16, hhvN]; omega)).symm.trans ht16a
  have hgtz : tz.s.getD g.toNat zero = gamL env := by rw [hpretz _ (by omega), hg]
  rw [hbwU, heb16, hhvN, hgtz] at e16a
  have hl16a : t16a.s.length = tz.s.length + 10 * wdOf env.w := by rw [← e16a]; simp [hWW]; omega
  have hpre16a : ∀ i, i < tz.s.length → t16a.s.getD i zero = tz.s.getD i zero := fun i hi => by
    rw [← e16a]; dsimp only; rw [List.append_assoc, getD_left _ _ _ hi]
  have hok16a : t16a.ok = t15.ok := by rw [← e16a]; exact hoktz
  have hd16a : t16a.d = t15.d := by rw [← e16a]; exact hdtz
  have e16 : t16 = ({ t16a with s := t16a.s ++
        (List.range (2 ^ (cfgOf pins env.w A B).sa)).map (eqTab (vec t16a.s rho.toNat (cfgOf pins env.w A B).sa)) } : St E) := by
    rw [← ht16, eqPush_def, hsaN]
  have hvA : vec t16a.s rho.toNat (cfgOf pins env.w A B).sa = (rhoL env).take (cfgOf pins env.w A B).sa := by
    rw [vec_pre t16a.s t15.s _ _ (by omega) (fun i hi => by rw [hpre16a _ (by omega), hpretz _ hi]),
      hrho0' _ (by omega)]
  have hl16 : t16.s.length = t16a.s.length + 2 ^ (cfgOf pins env.w A B).sa := by rw [e16]; simp
  have hpre16 : ∀ i, i < t16a.s.length → t16.s.getD i zero = t16a.s.getD i zero := fun i hi => by
    rw [e16]; exact getD_left _ _ _ hi
  have hok16 : t16.ok = t15.ok := by rw [e16]; exact hok16a
  have hd16 : t16.d = t15.d := by rw [e16]; exact hd16a
  have hpre16' : ∀ i, i < t15.s.length → t16.s.getD i zero = t15.s.getD i zero := fun i hi => by
    rw [hpre16 _ (by omega), hpre16a _ (by omega), hpretz _ hi]
  have hTA : TabAt t16.s (UInt64.ofNat t16a.s.length) (ArxC.saOf (Model env)) ((rhoL env).take (cfgOf pins env.w A B).sa) :=
    ⟨by rw [List.length_take, hrhoL, hsaN]; omega, by rw [u_ofNat (by omega), hsaN]; omega, fun i hi => by
      rw [hsaN] at hi
      rw [e16, u_ofNat (by omega)]
      show (t16a.s ++ _).getD _ _ = _
      rw [getD_mid, getD_range_map _ _ _ hi, hvA]⟩
  have hZ16 : ZeroAt t16.s (UInt64.ofNat t15.s.length) (wdOf env.w) :=
    ⟨by rw [hZu]; omega, fun i hi => by
      rw [hpre16 _ (by rw [hZu]; omega), hpre16a _ (by rw [hZu]; omega), etz, hZu]
      show (t15.s ++ _).getD _ _ = _
      rw [getD_mid, getD_range_map _ _ _ hi]⟩
  have hcw : ∀ n : Nat, n < 2 ^ 50 → (UInt64.ofNat n + 2 * ArxC.wOf (Model env)).toNat = n + 2 * wdOf env.w :=
    fun n hn => by
      rw [UInt64.toNat_add, UInt64.toNat_mul, hwv, u_ofNat (by omega)]
      simp only [UInt64.reduceToNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hbwtz : ∀ j, j < 128 → tz.s.getD (nV env.w + 908 + j) zero = bwOf env (foL pins env A B).c.lam j := fun j hj => by
    rw [hpretz _ (by omega), ← hbwU]; exact hbw j hj
  have hb16 : ∀ jj b, jj < 2 → b < wdOf env.w →
      baseV env tz.s (nV env.w + 908) (rho.toNat + (cfgOf pins env.w A B).sa) (cfgOf pins env.w A B).hv
          (jj * wdOf env.w + b) =
        ArxCPos.baseAt (cfgOf pins env.w A B) (foL pins env A B).c.lam
          (((rhoL env).drop (cfgOf pins env.w A B).sa).take (cfgOf pins env.w A B).hv) jj b := fun jj b hjj hb => by
    rw [baseV_at env A B hok hs _ _ _ _ _ hbwtz jj b hjj hb, vec_pre tz.s t15.s _ _ (by omega) hpretz,
      hrhoA _ _ (by omega)]
  have h10 : ∀ i jj b, i < 4 → jj < 2 → b < wdOf env.w → (2 * i + jj) * wdOf env.w + b < 8 * wdOf env.w :=
    fun i jj b hi hjj hb => by
      have := Nat.mul_le_mul_right (wdOf env.w) (show 2 * i + jj + 1 ≤ 8 by omega); rw [Nat.add_one_mul] at this; omega
  have htw16 : ∀ i jj b, i < 4 → jj < 2 → b < wdOf env.w →
      t16.s.getD ((UInt64.ofNat tz.s.length + 2 * ArxC.wOf (Model env)).toNat + (2 * i + jj) * wdOf env.w + b) zero =
        mul (sideC (gamL env) i) ((fun jj b => baseV env tz.s (nV env.w + 908)
          (rho.toNat + (cfgOf pins env.w A B).sa) (cfgOf pins env.w A B).hv (jj * wdOf env.w + b)) jj b) :=
    fun i jj b hi hjj hb => by
      have := side_entry env hok tz.s (nV env.w + 908) (rho.toNat + (cfgOf pins env.w A B).sa) (cfgOf pins env.w A B).hv
        (gamL env) [] i jj b hi hjj hb
      rw [List.append_nil] at this
      have := h10 i jj b hi hjj hb
      rw [hcw _ (by omega), hpre16 _ (by omega), ← e16a]; assumption
  have hrA := runSum_eq env hok t16 (UInt64.ofNat t16a.s.length) 0 (ArxC.saOf (Model env)) (UInt64.ofNat t16.s.length)
    (UInt64.ofNat t15.s.length) (UInt64.ofNat tz.s.length + 2 * ArxC.wOf (Model env)) (u_ofNat (by omega)) (by omega)
    _ hTA (by omega) hZ16 (by show 0 < 2 ^ 42; omega) _ (gamL env) (by rw [hcw _ (by omega)]; omega) htw16 sB
    (ArxC.kvOf (Model env) - 1) (by rw [hsBU, hkvu]; omega)
  rw [hwA] at hrA
  have hwA' : (wA : E) = ArxCPos.wAS (cfgOf pins env.w A B) (foL pins env A B).c.lam (gamL env)
      ((foL pins env A B).r.take (cfgOf pins env.w A B).kv1) (rhoL env) := by
    rw [hrA, hsaN, hkvu, show (0 : UInt64).toNat = 0 from rfl, vec_pre t16.s t15.s _ _ (by omega) hpre16', hptsv]
    unfold ArxCPos.wAS
    refine sumTo_congr _ fun P _ => ?_
    rw [Nat.zero_add, Wt_congr_base _ _ _ _ hb16]
    rfl
  -- the register table of sub-slot A
  have e17 := (regsFrom_eq env hok t16 (UInt64.ofNat t16a.s.length) 0 (ArxC.saOf (Model env)) (UInt64.ofNat t16.s.length)
    (UInt64.ofNat t15.s.length) (u_ofNat (by omega)) (by omega) _ hTA hZ16 (by omega) (by show 0 < 2 ^ 42; omega)).symm.trans ht17
  have hl17 : t17.s.length = t16.s.length + (ArxC.nOps (Wd env.w)).toNat * wdOf env.w := by rw [← e17]; simp
  have hpre17 : ∀ i, i < t16.s.length → t17.s.getD i zero = t16.s.getD i zero := fun i hi => by
    rw [← e17]; dsimp only; rw [getD_left _ _ _ hi]
  have hok17 : t17.ok = t15.ok := by rw [← e17]; exact hok16
  have hd17 : t17.d = t15.d := by rw [← e17]; exact hd16
  have hpre17' : ∀ i, i < t15.s.length → t17.s.getD i zero = t15.s.getD i zero := fun i hi => by
    rw [hpre17 _ (by omega), hpre16' _ hi]
  -- sub-slot B, the zero extension, `wB`
  have h19 : (∀ i, i < t15.s.length → t19.s.getD i zero = t15.s.getD i zero) ∧ (t19.ok = t15.ok ∧ t19.d = t15.d) ∧
      (t15.s.length ≤ t19.s.length ∧ t19.s.length + 2 < 2 ^ 42) ∧ ((wB : E) = if (cfgOf pins env.w A B).sp then mul (mul (ArxCPos.zS (cfgOf pins env.w A B) (rhoL env))
        (ArxCPos.zS (cfgOf pins env.w A B) (rhoL env))) (ArxCPos.wBS (cfgOf pins env.w A B) (foL pins env A B).c.lam (gamL env)
          ((foL pins env A B).r.take (cfgOf pins env.w A B).kv1) (rhoL env)) else zero) := by
    cases hsp : ArxC.split (Wd env.w)
    · have hspM : ArxC.split (Model env) = false := hsp
      have hspc : (cfgOf pins env.w A B).sp = false := hsp
      simp only [hspM, Bool.false_eq_true, ite_false] at ht18a ht18 ht19 hwB
      subst ht18a ht18 ht19
      refine ⟨hpre17', ⟨hok17, hd17⟩, ⟨by omega, by omega⟩, ?_⟩
      rw [← hwB, hspc]; rfl
    · have hspM : ArxC.split (Model env) = true := hsp
      have hspc : (cfgOf pins env.w A B).sp = true := hsp
      simp only [hspM, ite_true] at ht18a ht18 ht19 hwB
      have heb18 : (rho + ArxC.sbOf (Model env)).toNat = rho.toNat + (cfgOf pins env.w A B).sbv := by
        rw [u_add (by omega), hsbN]
      have hg17 : t17.s.getD g.toNat zero = gamL env := by rw [hpre17' _ (by omega), hg]
      have hbw17 : ∀ j, j < 128 → t17.s.getD (nV env.w + 908 + j) zero = bwOf env (foL pins env A B).c.lam j :=
        fun j hj => by rw [hpre17' _ (by omega), ← hbwU, hbw j hj]
      have e18a := (sideTabs_eq env hok t17 bw g (rho + ArxC.sbOf (Model env)) (ArxC.hvOf (Model env))
        (by omega) (by omega) (by omega) (by rw [heb18, hhvN]; omega)).symm.trans ht18a
      rw [hbwU, heb18, hhvN, hg17] at e18a
      have hl18a : t18a.s.length = t17.s.length + 10 * wdOf env.w := by rw [← e18a]; simp [hWW]; omega
      have hpre18a : ∀ i, i < t17.s.length → t18a.s.getD i zero = t17.s.getD i zero := fun i hi => by
        rw [← e18a]; dsimp only; rw [List.append_assoc, getD_left _ _ _ hi]
      have hok18a : t18a.ok = t15.ok := by rw [← e18a]; exact hok17
      have hd18a : t18a.d = t15.d := by rw [← e18a]; exact hd17
      have e18 : t18 = ({ t18a with s := t18a.s ++
        (List.range (2 ^ (cfgOf pins env.w A B).sbv)).map (eqTab (vec t18a.s rho.toNat (cfgOf pins env.w A B).sbv)) } : St E) := by
        rw [← ht18, eqPush_def, hsbN]
      have hvB : vec t18a.s rho.toNat (cfgOf pins env.w A B).sbv = (rhoL env).take (cfgOf pins env.w A B).sbv := by
        rw [vec_pre t18a.s t15.s _ _ (by omega) (fun i hi => by rw [hpre18a _ (by omega), hpre17' _ hi]),
          hrho0' _ (by omega)]
      have hl18 : t18.s.length = t18a.s.length + 2 ^ (cfgOf pins env.w A B).sbv := by rw [e18]; simp
      have hpre18 : ∀ i, i < t18a.s.length → t18.s.getD i zero = t18a.s.getD i zero := fun i hi => by
        rw [e18]; exact getD_left _ _ _ hi
      have hok18 : t18.ok = t15.ok := by rw [e18]; exact hok18a
      have hd18 : t18.d = t15.d := by rw [e18]; exact hd18a
      have hpre18' : ∀ i, i < t15.s.length → t18.s.getD i zero = t15.s.getD i zero := fun i hi => by
        rw [hpre18 _ (by omega), hpre18a _ (by omega), hpre17' _ hi]
      have hTB : TabAt t18.s (UInt64.ofNat t18a.s.length) (ArxC.sbOf (Model env)) ((rhoL env).take (cfgOf pins env.w A B).sbv) :=
        ⟨by rw [List.length_take, hrhoL, hsbN]; omega, by rw [u_ofNat (by omega), hsbN]; omega, fun i hi => by
          rw [hsbN] at hi
          rw [e18, u_ofNat (by omega)]
          show (t18a.s ++ _).getD _ _ = _
          rw [getD_mid, getD_range_map _ _ _ hi, hvB]⟩
      have hZ18 : ZeroAt t18.s (UInt64.ofNat t15.s.length) (wdOf env.w) :=
        ⟨by rw [hZu]; omega, fun i hi => by
          rw [hpre18 _ (by rw [hZu]; omega), hpre18a _ (by rw [hZu]; omega), hpre17 _ (by rw [hZu]; omega)]
          exact hZ16.get i hi⟩
      have hb18 : ∀ jj b, jj < 2 → b < wdOf env.w →
          baseV env t17.s (nV env.w + 908) (rho.toNat + (cfgOf pins env.w A B).sbv) (cfgOf pins env.w A B).hv
              (jj * wdOf env.w + b) =
            ArxCPos.baseAt (cfgOf pins env.w A B) (foL pins env A B).c.lam
              (((rhoL env).drop (cfgOf pins env.w A B).sbv).take (cfgOf pins env.w A B).hv) jj b := fun jj b hjj hb => by
        rw [baseV_at env A B hok hs _ _ _ _ _ hbw17 jj b hjj hb, vec_pre t17.s t15.s _ _ (by omega) hpre17',
          hrhoA _ _ (by omega)]
      have htw18 : ∀ i jj b, i < 4 → jj < 2 → b < wdOf env.w →
          t18.s.getD ((UInt64.ofNat t17.s.length + 2 * ArxC.wOf (Model env)).toNat + (2 * i + jj) * wdOf env.w + b)
            zero = mul (sideC (gamL env) i) ((fun jj b => baseV env t17.s (nV env.w + 908)
              (rho.toNat + (cfgOf pins env.w A B).sbv) (cfgOf pins env.w A B).hv (jj * wdOf env.w + b)) jj b) :=
        fun i jj b hi hjj hb => by
          have := side_entry env hok t17.s (nV env.w + 908) (rho.toNat + (cfgOf pins env.w A B).sbv)
            (cfgOf pins env.w A B).hv (gamL env) [] i jj b hi hjj hb
          rw [List.append_nil] at this
          have := h10 i jj b hi hjj hb
          rw [hcw _ (by omega), hpre18 _ (by omega), ← e18a]; assumption
      have hlo1 : (1 <<< ArxC.saOf (Model env)).toNat < 2 ^ 42 := by
        rw [one_shl _ (by omega), hsaN]; omega
      have e19 := (regsFrom_eq env hok t18 (UInt64.ofNat t18a.s.length) (1 <<< ArxC.saOf (Model env)) (ArxC.sbOf (Model env))
        (UInt64.ofNat t18.s.length) (UInt64.ofNat t15.s.length) (u_ofNat (by omega)) (by omega) _ hTB hZ18 (by omega)
        hlo1).symm.trans ht19
      have hl19 : t19.s.length = t18.s.length + (ArxC.nOps (Wd env.w)).toNat * wdOf env.w := by rw [← e19]; simp
      have hpre19 : ∀ i, i < t18.s.length → t19.s.getD i zero = t18.s.getD i zero := fun i hi => by
        rw [← e19]; dsimp only; rw [getD_left _ _ _ hi]
      have hpre19' : ∀ i, i < t15.s.length → t19.s.getD i zero = t15.s.getD i zero := fun i hi => by
        rw [hpre19 _ (by omega), hpre18' _ hi]
      refine ⟨hpre19', ⟨by rw [← e19]; exact hok18, by rw [← e19]; exact hd18⟩, ⟨by omega, by omega⟩, ?_⟩
      rw [hspc, if_pos rfl, ← hwB, mul_def, mul_def]
      -- `z`
      have hle : ArxC.sbOf (Model env) + ArxC.hvOf (Model env) ≤ ArxC.saOf (Model env) + ArxC.hvOf (Model env) := by
        apply UInt64.le_iff_toNat_le.2; rw [u_add (by omega), u_add (by omega)]; omega
      have hz' := onePlus_eq t19 rho (ArxC.sbOf (Model env) + ArxC.hvOf (Model env))
        (ArxC.saOf (Model env) + ArxC.hvOf (Model env)) hle (by rw [u_add (by omega)]; omega)
      rw [hz, u_add (show (ArxC.sbOf (Model env)).toNat + (ArxC.hvOf (Model env)).toNat < 2 ^ 64 by omega),
        u_add (show (ArxC.saOf (Model env)).toNat + (ArxC.hvOf (Model env)).toNat < 2 ^ 64 by omega),
        hsaN, hsbN, hhvN] at hz'
      have hzS : (z : E) = ArxCPos.zS (cfgOf pins env.w A B) (rhoL env) := by
        rw [hz']
        unfold ArxCPos.zS
        rw [eqTab_zero_pre, List.length_drop, hrhoL,
          show (cfgOf pins env.w A B).sa + (cfgOf pins env.w A B).hv - ((cfgOf pins env.w A B).sbv + (cfgOf pins env.w A B).hv) =
            PP env.w - ((cfgOf pins env.w A B).sbv + (cfgOf pins env.w A B).hv) by rw [hPc]]
        refine Dsig.Verifier.ArxCLag.pre_congr _ fun q hq => ?_
        rw [getD_drop, hpre19' _ (by omega), ← hrho _ (by omega), Nat.add_assoc]
      rw [hzS]
      refine congrArg (mul _) ?_
      -- `W_B~`
      rw [← ht19] at hwB
      have hrB := runSum_eq env hok t18 (UInt64.ofNat t18a.s.length) (1 <<< ArxC.saOf (Model env)) (ArxC.sbOf (Model env))
        (UInt64.ofNat t18.s.length) (UInt64.ofNat t15.s.length) (UInt64.ofNat t17.s.length + 2 * ArxC.wOf (Model env))
        (u_ofNat (by omega)) (by omega) _ hTB (by omega) hZ18 hlo1 _ (gamL env) (by rw [hcw _ (by omega)]; omega) htw18 sB
        (ArxC.kvOf (Model env) - 1) (by rw [hsBU, hkvu]; omega)
      rw [← ht19, hrB, one_shl _ (by omega), hsaN, hsbN, hkvu, vec_pre t18.s t15.s _ _ (by omega) hpre18', hptsv]
      unfold ArxCPos.wBS
      refine sumTo_congr _ fun P _ => ?_
      rw [Wt_congr_base _ _ _ _ hb18]
      rfl
  obtain ⟨hpre19, ⟨hok19, hd19⟩, ⟨hl19a, hl19b⟩, hwB'⟩ := h19
  obtain ⟨mid, hmid⟩ : ∃ mid, t19.s = t15.s ++ mid := ⟨_, ext_of_getD t15.s t19.s hl19a hpre19⟩
  refine ⟨hok19, hd19, by simp only [push_def, List.length_append, List.length_singleton]; omega, mid, ?_⟩
  simp only [push_def, hmid, List.append_assoc, List.cons_append, List.nil_append]
  rw [← hwA', ← hwB']

/-- **The positions phase after the values**: on a state `t15` whose list holds the Lagrange bit
weights at `bw`, `γ` at `g`, the row point at `sB`, the positions point `ρ` at `rho` and the
values at `vB = rho + sa + hv` (its end), and with `red` the positions rounds' last claim,
`tailT` accepts exactly when `t15` did and `posValS` is zero, draws nothing, and its list ends with the row
point, `ρ` and the values. The key part is `key_w`. Every hypothesis is discharged by
`ArxCPosVal.receive_val` from the compiled code's earlier steps. -/
theorem pos_tail (hok : ArxC.wordsOk (Wd env.w) = true) (hs : env.skipPt = (Dsig.Compiler.ArxSkipSound.skipPt CF))
    (hlen : nOuter env.w + 1 + PP env.w ≤ env.ch.length)
    (t15 : Tok env) (red : Model env) (bw g rho vB sB : UInt64)
    (hbwU : bw.toNat = nV env.w + 908) (hsBU : sB.toNat = 6 * nV env.w + 1165)
    (hrho0 : 7 * nV env.w + 1165 ≤ rho.toNat) (hgU : g.toNat < rho.toNat)
    (hvBU : vB.toNat = rho.toNat + PP env.w)
    (hl15 : t15.s.length = vB.toNat + ArxCPos.per (cfgOf pins env.w A B) * nM env.w) (hsmall : t15.s.length < 2 ^ 20)
    (hg : t15.s.getD g.toNat zero = gamL env)
    (hbw : ∀ j, j < 128 → t15.s.getD (bw.toNat + j) zero = bwOf env (foL pins env A B).c.lam j)
    (hpts : ∀ k, k < nV env.w → t15.s.getD (sB.toNat + k) zero = chAt env (nV env.w - min (nV env.w) 8 + 2 + k))
    (hrho : ∀ k, k < PP env.w → t15.s.getD (rho.toNat + k) zero = (rhoL env).getD k zero)
    (hval : ∀ k, t15.s.getD (vB.toNat + k) zero = (valsL pins env A B).getD k zero)
    (hred : (red : E) = cl env 2 (nOuter env.w + 1) (1 + nV env.w + nM env.w)
      (ArxCPos.tgtC (cfgOf pins env.w A B) (foL pins env A B) (gamL env)) (PP env.w)) :
    (tailT env t15 red (gamL env) bw g rho vB sB).ok =
        (t15.ok && @decide (posValS pins env A B = zero) (Classical.propDecidable _)) ∧
      (tailT env t15 red (gamL env) bw g rho vB sB).d = t15.d ∧
      ∃ pre : List E, (tailT env t15 red (gamL env) bw g rho vB sB).s =
        pre ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env ++ valsL pins env A B := by
  obtain ⟨hM1, hM64, hV104, -, hv0⟩ := words_facts env.w hok
  have hok2 := hok
  simp only [ArxC.wordsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hok2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsa40, -⟩ := hok2
  have hsaM : (ArxC.saOf (Model env)).toNat ≤ 40 := by
    show (ArxC.saOf (Wd env.w)).toNat ≤ 40; simpa using UInt64.le_iff_toNat_le.1 hsa40
  have hhvM : (ArxC.hvOf (Model env)).toNat ≤ 1 := by
    show (ArxC.hvOf (Wd env.w)).toNat ≤ 1; unfold ArxC.hvOf; split <;> simp
  have hperM : ArxCPos.per (cfgOf pins env.w A B) * nM env.w ≤ 128 := by
    unfold ArxCPos.per; split <;> omega
  obtain ⟨hok19, hd19, hl19b, mid, hs19⟩ := key_w env A B hok hs hlen t15 bw g rho sB hbwU hsBU hrho0 hgU (by omega) hsmall
    hg hbw hpts hrho
  unfold tailT
  simp only [len_def]
  generalize ht19 : ArxC.keyW (H := Model env) t15 bw g sB rho = t19 at hok19 hd19 hl19b hs19
  generalize hwA : ArxCPos.wAS (cfgOf pins env.w A B) (foL pins env A B).c.lam (gamL env)
    ((foL pins env A B).r.take (cfgOf pins env.w A B).kv1) (rhoL env) = wa at hs19
  generalize hwB : (if (cfgOf pins env.w A B).sp then mul (mul (ArxCPos.zS (cfgOf pins env.w A B) (rhoL env))
    (ArxCPos.zS (cfgOf pins env.w A B) (rhoL env))) (ArxCPos.wBS (cfgOf pins env.w A B) (foL pins env A B).c.lam (gamL env)
      ((foL pins env A B).r.take (cfgOf pins env.w A B).kv1) (rhoL env)) else zero) = wb at hs19
  have hl19a : t15.s.length + 2 ≤ t19.s.length := by
    rw [hs19]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hpre19 : ∀ i, i < t15.s.length → t19.s.getD i zero = t15.s.getD i zero := fun i hi => by
    rw [hs19, List.append_assoc]; exact getD_left _ _ _ hi
  have hn2 : (UInt64.ofNat t19.s.length - 2).toNat = t19.s.length - 2 := by
    rw [UInt64.toNat_sub_of_le _ _ (by apply UInt64.le_iff_toNat_le.2; rw [u_ofNat (by omega)]; simp; omega),
      u_ofNat (by omega)]; rfl
  have hn1 : (UInt64.ofNat t19.s.length - 1).toNat = t19.s.length - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by apply UInt64.le_iff_toNat_le.2; rw [u_ofNat (by omega)]; simp; omega),
      u_ofNat (by omega)]; rfl
  have hwA' : (ArxC.Ops.get (H := Model env) t19 (UInt64.ofNat t19.s.length - 2) : E) = wa := by
    rw [get_def, hn2, hs19]
    have : (t15.s ++ mid ++ [wa, wb]).length - 2 = (t15.s ++ mid).length + 0 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [this, show t15.s ++ mid ++ [wa, wb] = (t15.s ++ mid) ++ wa :: [wb] from rfl, getD_mid]; rfl
  have hwB' : (ArxC.Ops.get (H := Model env) t19 (UInt64.ofNat t19.s.length - 1) : E) = wb := by
    rw [get_def, hn1, hs19]
    have : (t15.s ++ mid ++ [wa, wb]).length - 1 = (t15.s ++ mid ++ [wa]).length + 0 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [this, show t15.s ++ mid ++ [wa, wb] = (t15.s ++ mid ++ [wa]) ++ wb :: [] by simp, getD_mid]; rfl
  rw [hwA', hwB']
  subst hwA hwB
  -- the result
  have hVu : (ArxC.rowVars (H := Model env)).toNat = nV env.w := rfl
  have hPu : (ArxC.saOf (Model env) + ArxC.hvOf (Model env)).toNat = PP env.w := u_add (by omega)
  have hperu : ((if ArxC.split (Model env) = true then 2 else 1) * ArxC.parts (Model env)).toNat =
      ArxCPos.per (cfgOf pins env.w A B) * nM env.w := by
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
        s := t19.s ++ ptsL env (nV env.w) (min (nV env.w) 8) ++ rhoL env ++ valsL pins env A B } : St E) := fun X => by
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
  refine ⟨?_, hd19, t19.s, rfl⟩
  show (ArxC.Ops.assertZero (H := Model env) t19 _).ok = _
  rw [assertZero_def]
  dsimp only
  rw [hok19]
  have key : ∀ x : E, x = posValS pins env A B → (t15.ok && @decide (x = zero) (Classical.propDecidable _)) =
      (t15.ok && @decide (posValS pins env A B = zero) (Classical.propDecidable _)) := fun x hx => by subst hx; rfl
  refine key _ ?_
  rw [add_def, sum_eq, hred]
  unfold posValS
  refine congrArg (add _) ?_
  rw [show (ArxC.parts (Model env)).toNat = nM env.w from rfl]
  refine sumTo_congr _ fun m hm => ?_
  have hm64 : m < 2 ^ 64 := by omega
  cases hsp : ArxC.split (Wd env.w)
  · have hspM : ArxC.split (Model env) = false := hsp
    have hspc : (cfgOf pins env.w A B).sp = false := hsp
    have hper : ArxCPos.per (cfgOf pins env.w A B) = 1 := by unfold ArxCPos.per; rw [hspc]; rfl
    have hpm : ArxCPos.per (cfgOf pins env.w A B) * nM env.w = 1 * nM env.w := by rw [hper]
    have hi : (vB + 1 * UInt64.ofNat m).toNat = vB.toNat + 1 * m := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
    simp only [hspM, hspc, Bool.false_eq_true, ite_false, hper, add_def, mul_def, get_def, pow_eq, hi,
      u_ofNat hm64]
    rw [hpre19 _ (by omega), hval]
    rfl
  · have hspM : ArxC.split (Model env) = true := hsp
    have hspc : (cfgOf pins env.w A B).sp = true := hsp
    have hper : ArxCPos.per (cfgOf pins env.w A B) = 2 := by unfold ArxCPos.per; rw [hspc]; rfl
    have hpm : ArxCPos.per (cfgOf pins env.w A B) * nM env.w = 2 * nM env.w := by rw [hper]
    have hi : (vB + 2 * UInt64.ofNat m).toNat = vB.toNat + 2 * m := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
    have hi1 : (vB + 2 * UInt64.ofNat m + 1).toNat = vB.toNat + (2 * m + 1) := by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
    simp only [hspM, hspc, ite_true, hper, add_def, mul_def, get_def, pow_eq, hi, hi1, u_ofNat hm64]
    rw [hpre19 _ (by omega), hval, hpre19 _ (by omega), hval]
    rfl

end recv

#assert_std_axioms getD_take getD_drop vec_pre tail_eq receive_tail ext_of_getD key_w pos_tail

end Dsig.Verifier.ArxCPosTail

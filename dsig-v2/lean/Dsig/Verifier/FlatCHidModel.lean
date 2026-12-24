import Dsig.Verifier.FlatCHid
import Dsig.Verifier.FlatCBind
import Dsig.Verifier.SealCModel

/-! # The flat verifier in the hiding mode reduces to the clear run

`Dsig.Verifier.FlatC.verify` with ending `2` is the hiding slab verifier's sequence (`dsig-slab`
`verify_hiding_flat`): every run's receiver in the hiding mode, each run's product check
(`SealC.check`, `se_seal`), the hiding claim batch (`ClaimBatchC.receive` with padded rounds) and
the bank fold (`SealC.fold`, `se_fold`). Here its operations act on `HFlatSt` (`hmodel`): each run
is the compiled receiver of its kind at its hiding instance (`Dsig.Verifier.FlatCHid`), from an
empty scratch list; its product check is `SealC.check` at a hiding instance whose factors are the
environment's carried values; every check of a carried value is a query on the mask bank (`qs`),
and the bank fold states `Σ λ^i q_i = 0` of them as one more query (`fin`), the one the opening
proves as a word claim.

* `HFlatEnv`, `HFlatEnv.clear b`: the hiding environment (each run's wire values with their bank
  slots, the product checks' messages, factors and `e`, the claim batch's, the fold's `λ`), and
  the clear environment under the bank `b` (each received value `v + b(s)`), a
  `FlatCModel.FlatEnv` with the same words.
* `verify_hid_clear`: if the hiding sequence accepts at the model and every query it recorded is
  zero under the bank, the clear run accepts as the transparent batched verifier does
  (`FlatCModel.verify_spec`, ending `1`): every run's receiver at the clear environment, the
  claims' points of the claim view's length, the claim batch on the clear claims.
* `fin_binds`: the fold's query, zero under the bank, leaves every recorded query zero or `λ` a
  root of the nonzero polynomial `Σ q_i X^i` whose coefficients the transcript fixed before `λ`
  (`SealCModel.fold_binds` counts those roots).
* `verify_hid_spec`: the two together: acceptance and the fold's word claim give the clear run's
  acceptance, except on that event of `λ`.

* `verify_hid_absorbs`: the hiding run's log absorbs whatever the caller lays in the binding words,
  at its offset (`FlatCModel.bindLog_slice`).
* `se_check`, `products_bind`: each run's product check, evaluated under the bank, is its run at
  `SealCModel`; so with acceptance and every query zero, each run's padded product wire is the
  product of its factors, or that run's `e` is the one value `SealCModel.check_binds` names.

The model's token carries the bank `b` its zero test reads (`FlatCHid.zeroB`).

What the model does not carry: the products inside the receivers. A hiding receiver's `mul` of two
carried values is, in the Rust, the proof's padded product wire; here it is the product (a `mul`
takes no token). `products_bind` is what says each wire is the product of its factors except at
one value of `e`; that the factors the check reads are the receiver's own is the glue's
(`dsig-slab` `hidden::Recorder::factor`), a clause of `Dsig.Verifier.FlatCHidEnd.RunSound`. That
module takes an evaluation of the Rust to this model's acceptance. -/

namespace Dsig.Verifier.FlatCHidModel

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.FlatFS Dsig.Verifier.FlatCHid
open Dsig.Verifier.FlatCModel (RunOut drawnOf rangeOf pointOf claimOf idx pointsOk reducedOf runs runK
  runRes runApply RunRes batchRun)

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulField F]

/-! ## The product check's hiding instance -/

/-- The handles of the product check's (and the bank fold's) hiding instance: the check's words
`sw` (`base, sends, p`; the fold's `[n]`), the proof's messages by tag, the drawn `e` (the fold's
`λ`), the factors of the run's products as carried values, and the queries recorded (the fold's
`query i`). -/
def SeB (_ : UInt64 → UInt64) (_ : Nat → List F) (_ : F) (_ : Nat → Nat → BH F) (_ : List (BH F))
    (_ : Limbs F) : Type := BH F

noncomputable instance seHid (sw : UInt64 → UInt64) (msg : Nat → List F) (e : F) (fac : Nat → Nat → BH F)
    (qs : List (BH F)) (lim : Limbs F) : SealC.Ops (SeB sw msg e fac qs lim) (Sh (HSt F) F) where
  mul a c := BH.lift2 a c mul
  add a c := BH.lift2 a c add
  word := sw
  get t i := getH t.st.s i.toNat
  recv t tag k :=
    let l := (List.range k.toNat).map fun i => BH.pub ((msg tag.toNat).getD i zero)
    ⟨{ t.st with s := t.st.s ++ l }, t.log ++ absorbVals lim (l.map (·.pubv))⟩
  draw t := ⟨{ t.st with s := t.st.s ++ [BH.pub e], d := t.st.d + 1 }, t.log ++ [.draw e]⟩
  assertZero := hassert
  factor j i := fac j.toNat i.toNat
  slot s := BH.pad zero s.toNat
  query i := getH qs i.toNat

/-! ## The environment and the state -/

/-- Run `k`'s product check: its messages (`0` products, `1` cross terms, `2` opened values), the
drawn `e`, and the factors of its products as carried values. -/
structure SealEnv (F : Type) where
  msg : Nat → List F
  e : F
  fac : Nat → Nat → BH F

/-- The hiding environment: `FlatCModel.FlatEnv`'s runs and claim batch, with each run's wire
values and their bank slots (`Ph k`), each run's product check, the claim batch's wire values and
slots, and the bank fold's `λ`. -/
structure HFlatEnv (F : Type) [LawfulField F] where
  w : UInt64 → UInt64
  lim : Limbs F
  wr : Nat → WordRowsCDyn.Env F
  im : Nat → IntMulCSound.Env F
  ax : Nat → ArxCSound.Env F
  wi : Nat → WiringCDyn.Env F
  Ph : Nat → List F → Nat → List (F × Option Nat)
  se : Nat → SealEnv F
  cbw : UInt64 → UInt64
  cbPh : List F → Nat → List (F × Option Nat)
  cbch : List F
  lam : F

/-- The clear environment under the bank `b`: the same words and challenges, each received value
`v + b(s)`, the zero tests exact. -/
noncomputable def HFlatEnv.clear (E : HFlatEnv F) (b : Nat → F) : FlatCModel.FlatEnv F :=
  ⟨E.w, E.lim, fun k => wrClear (E.wr k) (E.Ph k) b, fun k => imClear (E.im k) (E.Ph k) b,
    fun k => axClear (E.ax k) (E.Ph k) b,
    fun k => wiClear (E.wi k) (E.Ph k) b, E.cbw, zeroB, zeroB_ok,
    clearP b E.cbPh, E.cbch⟩

/-- The claim batch's environment on the claims' points `pts` (its messages are `cbPh`, read by
the hiding instance). -/
def HFlatEnv.cbEnv (E : HFlatEnv F) (pts : List F) : ClaimBatchCDyn.Env F :=
  ⟨E.cbw, fun _ => false, fun _ h => absurd h (by simp), pts, fun _ _ => [], E.cbch⟩

/-- What a hiding run hands on: its log, the verdict of its public checks, its scratch list, the
challenges it drew and its queries. -/
structure HRunOut (F : Type) where
  log : List (TOp F)
  ok : Bool
  s : List (BH F)
  ch : List F
  qs : List (BH F)

/-- **Run `k`** of kind `kind` in the hiding mode: the compiled receiver at its hiding instance
from an empty scratch list. -/
noncomputable def hrunOf (E : HFlatEnv F) (b : Nat → F) (k kind a bb : UInt64) : HRunOut F :=
  if kind = 0 then
    let env := E.wr k.toNat
    let r := WordRowsC.receive (H := WrB env (E.Ph k.toNat) E.lim b) (⟨HSt.init, []⟩ : Sh (HSt F) F)
    ⟨r.log, r.st.ok, r.st.s, drawnOf env.ch r.st.d, r.st.qs⟩
  else if kind = 1 then
    let env := E.im k.toNat
    let r := IntMulC.receive (H := ImB env (E.Ph k.toNat) E.lim) (⟨HSt.init, []⟩ : Sh (HSt F) F)
    ⟨r.log, r.st.ok, r.st.s, drawnOf env.ch r.st.d, r.st.qs⟩
  else if kind = 2 then
    let env := E.ax k.toNat
    let r := ArxC.receive (H := AxB env (E.Ph k.toNat) E.lim) (⟨HSt.init, []⟩ : Sh (HSt F) F)
    ⟨r.log, r.st.ok, r.st.s, drawnOf env.ch r.st.d, r.st.qs⟩
  else if kind = 3 then
    let env := E.wi k.toNat
    let r := WiringC.receive (H := WiB env (E.Ph k.toNat) E.lim b) (⟨HSt.init, []⟩ : Sh (HSt F) F) a bb
    ⟨r.log, r.st.ok, r.st.s, drawnOf env.ch r.st.d, r.st.qs⟩
  else ⟨[], false, [], [], []⟩

/-- The product check's words: `base, sends, p`. -/
def sealWords (base sends prods : UInt64) (i : UInt64) : UInt64 :=
  if i = 0 then base else if i = 1 then sends else if i = 2 then prods else 0

/-- Run `k`'s product check on its words, from an empty scratch list. -/
noncomputable def sealOf (E : HFlatEnv F) (k : Nat) (base sends prods : UInt64) : Sh (HSt F) F :=
  SealC.check (SeB (sealWords base sends prods) (E.se k).msg (E.se k).e (E.se k).fac [] E.lim)
    (⟨HSt.init, []⟩ : Sh (HSt F) F)

/-- A claim in the hiding mode: output `j` of the scratch list (a carried value) at its point. -/
def hclaimOf (s : List (BH F)) (ch : List F) (j b n b' n' sel m : UInt64) : List F × BH F :=
  (pointOf ch b n b' n' sel m, getH s (s.length - 1 - j.toNat))

/-- The state of the hiding evaluation: the log, the verdict of the public checks, the last run's
scratch list and challenges, its index and product words, the claims, the queries, the fold's
query, the reduced claim, and whether the transcript was aligned. -/
structure HFlatSt (F : Type) where
  log : List (TOp F)
  ok : Bool
  s : List (BH F)
  ch : List F
  k : Nat
  base : UInt64
  sends : UInt64
  prods : UInt64
  claims : List (List F × BH F)
  qs : List (BH F)
  fin : List (BH F)
  reduced : Option (List F × BH F)
  aligned : Bool

/-- The start of an evaluation. -/
def HFlatSt.init : HFlatSt F := ⟨[], true, [], [], 0, 0, 0, 0, [], [], [], none, false⟩

/-- The hiding claim batch on the claims `cs` (not deferred, its rounds padded). -/
noncomputable def hbatchRun (E : HFlatEnv F) (b : Nat → F) (cs : List (List F × BH F)) : Sh (HSt F) F :=
  ClaimBatchC.receive (H := CbB (E.cbEnv (cs.flatMap (·.1))) E.cbPh E.lim b)
    (⟨⟨cs.map (·.2), 0, true, [], 0⟩, []⟩ : Sh (HSt F) F) (UInt64.ofNat cs.length) false

/-- The hiding claim batch's effect. -/
noncomputable def hbatchSt (E : HFlatEnv F) (b : Nat → F) (t : HFlatSt F) : HFlatSt F :=
  if t.claims.all (fun c => c.1.length == (E.cbw 1).toNat) then
    let r := hbatchRun E b t.claims
    { t with log := t.log ++ r.log, ok := t.ok && r.st.ok, qs := t.qs ++ r.st.qs,
             reduced := some ((drawnOf E.cbch r.st.d).drop 1, getH r.st.s (r.st.s.length - 1)) }
  else { t with ok := false }

/-- The bank fold on the queries `qs`, from an empty scratch list. -/
noncomputable def foldOf (E : HFlatEnv F) (qs : List (BH F)) : Sh (HSt F) F :=
  SealC.fold (SeB (fun i => if i = 0 then UInt64.ofNat qs.length else 0) (fun _ => []) E.lam
    (fun _ _ => BH.pub zero) qs E.lim) (⟨HSt.init, []⟩ : Sh (HSt F) F)

/-- The tokens of the hiding model at `E`; `b` is the bank its zero test reads. -/
abbrev HTk (_ : HFlatEnv F) (_ : Nat → F) : Type := HFlatSt F

noncomputable instance hmodel (E : HFlatEnv F) (b : Nat → F) : FlatC.Ops (HTk E b) where
  word := E.w
  absorbWord t w := { t with log := t.log ++ [.absorb w] }
  align t := { t with aligned := true }
  run t k kind a bb base sends prods :=
    let r := hrunOf E b k kind a bb
    { t with log := t.log ++ r.log, ok := t.ok && r.ok, s := r.s, ch := r.ch, qs := t.qs ++ r.qs,
             k := k.toNat, base := base, sends := sends, prods := prods }
  sealRun t :=
    let r := sealOf E t.k t.base t.sends t.prods
    { t with log := t.log ++ r.log, ok := t.ok && r.st.ok, qs := t.qs ++ r.st.qs }
  claim t j b n b' n' sel m := { t with claims := t.claims ++ [hclaimOf t.s t.ch j b n b' n' sel m] }
  batch t := { t with ok := false }
  hbatch t _ := hbatchSt E b t
  fold t _ :=
    let r := foldOf E t.qs
    { t with log := t.log ++ r.log, ok := t.ok && r.st.ok, fin := r.st.qs }
  fail t := { t with ok := false }

/-! ## The loops as lists -/

section loops

variable (E : HFlatEnv F) (b : Nat → F)

theorem absorbFrom_eq (o e i : UInt64) (t : HFlatSt F) :
    FlatC.absorbFrom (T := HTk E b) o e i t =
      { t with log := t.log ++ ((idx i e).map fun j => .absorb (E.w (o + j))) } := by
  rw [FlatC.absorbFrom, idx]
  by_cases h : i < e
  · simp only [h, ↓reduceDIte]
    rw [absorbFrom_eq o e (i + 1)]
    simp only [FlatC.rd, FlatC.Ops.word, FlatC.Ops.absorbWord, List.map_cons, List.append_assoc,
      List.cons_append, List.nil_append]
  · simp only [h, ↓reduceDIte, List.map_nil, List.append_nil]
termination_by (e - i).toNat
decreasing_by exact FlatC.sub_succ_lt h

/-- Claim `j` of the descriptors at `o`. -/
def hclaimAt (s : List (BH F)) (ch : List F) (o j : UInt64) : List F × BH F :=
  let q := o + 7 * j
  hclaimOf s ch (E.w q) (E.w (q + 1)) (E.w (q + 2)) (E.w (q + 3)) (E.w (q + 4)) (E.w (q + 5)) (E.w (q + 6))

theorem claimsFrom_eq (o c j : UInt64) (t : HFlatSt F) :
    FlatC.claimsFrom (T := HTk E b) o c j t =
      { t with claims := t.claims ++ (idx j c).map (hclaimAt E t.s t.ch o) } := by
  rw [FlatC.claimsFrom, idx]
  by_cases h : j < c
  · simp only [h, ↓reduceDIte]
    rw [claimsFrom_eq o c (j + 1)]
    simp only [FlatC.rd, FlatC.Ops.word, FlatC.Ops.claim, hclaimAt, List.map_cons, List.append_assoc,
      List.cons_append, List.nil_append]
  · simp only [h, ↓reduceDIte, List.map_nil, List.append_nil]
termination_by (c - j).toNat
decreasing_by exact FlatC.sub_succ_lt h

/-- What run `k`, whose record is at word `o`, does in the hiding mode. -/
structure HRunRes (F : Type) where
  out : HRunOut F
  chk : Sh (HSt F) F
  log : List (TOp F)
  claims : List (List F × BH F)

/-- Run `k`'s result, its record at word `o`. -/
noncomputable def hrunRes (o k : UInt64) : HRunRes F :=
  let h := E.w (o + 6)
  let r := hrunOf E b k (E.w o) (E.w (o + 1)) (E.w (o + 2))
  let se := sealOf E k.toNat (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5))
  let oc := o + 7 + h
  ⟨r, se, (.absorb k :: (idx 0 h).map fun j => .absorb (E.w (o + 7 + j))) ++ r.log ++ se.log,
    (idx 0 (E.w oc)).map (hclaimAt E r.s r.ch (oc + 1))⟩

/-- A hiding run's effect on the state. -/
def hrunApply (rr : HRunRes F) (t : HFlatSt F) : HFlatSt F :=
  { t with
    log := t.log ++ rr.log, ok := (t.ok && rr.out.ok) && rr.chk.st.ok, s := rr.out.s, ch := rr.out.ch,
    qs := (t.qs ++ rr.out.qs) ++ rr.chk.st.qs, claims := t.claims ++ rr.claims }

/-- Agreement of two states on what the runs carry forward (the fields the record does not set). -/
def Same (t u : HFlatSt F) : Prop :=
  t.log = u.log ∧ t.ok = u.ok ∧ t.s = u.s ∧ t.ch = u.ch ∧ t.claims = u.claims ∧ t.qs = u.qs ∧
    t.fin = u.fin ∧ t.reduced = u.reduced ∧ t.aligned = u.aligned

theorem runAt_eq (o k : UInt64) (t : HFlatSt F) :
    Same (FlatC.runAt (T := HTk E b) o k t) (hrunApply (hrunRes E b o k) t) := by
  simp only [FlatC.runAt, FlatC.rd]
  rw [claimsFrom_eq, absorbFrom_eq]
  simp only [FlatC.Ops.word, FlatC.Ops.absorbWord, FlatC.Ops.run, FlatC.Ops.sealRun, hrunApply, hrunRes,
    List.append_assoc, List.cons_append, List.nil_append, Same, and_self]

theorem runsFrom_same (oT n k : UInt64) (t u : HFlatSt F) (hs : Same t u) :
    Same (FlatC.runsFrom (T := HTk E b) oT n k t)
      ((idx k n).foldl (fun t k => hrunApply (hrunRes E b (E.w (oT + k)) k) t) u) := by
  rw [FlatC.runsFrom, idx]
  by_cases h : k < n
  · simp only [h, ↓reduceDIte, List.foldl_cons]
    have hr : FlatC.rd (HTk E b) (oT + k) = E.w (oT + k) := rfl
    rw [hr]
    apply runsFrom_same oT n (k + 1)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := runAt_eq E b (E.w (oT + k)) k t
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hs
    simp only [hrunApply] at h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hrunApply, h1, h2, h3, h4, h5, h6, h7, h8, h9, g1, g2, g5, g6, g7, g8, g9]
  · simp only [h, ↓reduceDIte, List.foldl_nil]; exact hs
termination_by (n - k).toNat
decreasing_by exact FlatC.sub_succ_lt h

theorem fold_hruns (rs : List (HRunRes F)) (t : HFlatSt F) :
    let t' := rs.foldl (fun t rr => hrunApply rr t) t
    t'.claims = t.claims ++ rs.flatMap (·.claims) ∧
      t'.ok = (t.ok && rs.all (fun rr => rr.out.ok && rr.chk.st.ok)) ∧
      t'.qs = t.qs ++ rs.flatMap (fun rr => rr.out.qs ++ rr.chk.st.qs) ∧
      t'.fin = t.fin ∧ t'.reduced = t.reduced := by
  induction rs generalizing t with
  | nil => simp
  | cons rr rs ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (hrunApply rr t)
    simp only [List.foldl_cons] at h1 h2 h3 h4 h5 ⊢
    refine ⟨?_, ?_, ?_, h4, h5⟩
    · rw [h1]; simp only [hrunApply, List.flatMap_cons, List.append_assoc]
    · rw [h2]; simp only [hrunApply, List.all_cons, Bool.and_assoc]
    · rw [h3]; simp only [hrunApply, List.flatMap_cons, List.append_assoc]

end loops

/-! ## Each hiding run, under the bank, is the clear run -/

section runs

variable (E : HFlatEnv F) (b : Nat → F)

/-- A claim under the bank. -/
def evalC (c : List F × BH F) : List F × F := (c.1, c.2.eval b)

theorem init_to : (⟨HSt.init, []⟩ : Sh (HSt F) F) = ⟨HSt.init, []⟩ := rfl

/-- **A hiding run, under the bank, is the clear run of the same kind**: when its public checks
hold and its queries are zero, the clear run accepts; its scratch list evaluates to the clear
one; it drew the same challenges. -/
theorem hrun_clear (k kind a bb : UInt64) :
    let h := hrunOf E b k kind a bb
    let c := FlatCModel.runOf (E.clear b) k kind a bb
    (h.ok && qsOk b h.qs) = true → c.ok = true ∧ c.s = h.s.map (BH.eval b) ∧ c.ch = h.ch := by
  intro h c
  by_cases h0 : kind = 0
  · simp only [h, c, hrunOf, FlatCModel.runOf, eq_true h0, ↓reduceIte]
    have e := wordRows_hid (E.wr k.toNat) (E.Ph k.toNat) E.lim b (⟨HSt.init, []⟩ : Sh (HSt F) F)
    have W := FlatFS.wordRows_st (wrClear (E.wr k.toNat) (E.Ph k.toNat) b) E.lim
      (⟨⟨[], 0, true⟩, []⟩ : Sh (WordRowsCDyn.St F) F)
    exact fun hh => ⟨(congrArg WordRowsCDyn.St.ok W).trans ((congrArg WordRowsCDyn.St.ok e).symm.trans hh),
      (congrArg WordRowsCDyn.St.s W).trans (congrArg WordRowsCDyn.St.s e).symm,
      congrArg (drawnOf (E.wr k.toNat).ch) ((congrArg WordRowsCDyn.St.d W).trans (congrArg WordRowsCDyn.St.d e).symm)⟩
  by_cases h1 : kind = 1
  · simp only [h, c, hrunOf, FlatCModel.runOf, h0, eq_true h1, ↓reduceIte]
    have e := intMul_hid (E.im k.toNat) (E.Ph k.toNat) E.lim b (⟨HSt.init, []⟩ : Sh (HSt F) F)
    have W := FlatFS.intMul_st (imClear (E.im k.toNat) (E.Ph k.toNat) b) E.lim
      (⟨⟨[], 0, true⟩, []⟩ : Sh (IntMulCSound.St F) F)
    exact fun hh => ⟨(congrArg IntMulCSound.St.ok W).trans ((congrArg IntMulCSound.St.ok e).symm.trans hh),
      (congrArg IntMulCSound.St.s W).trans (congrArg IntMulCSound.St.s e).symm,
      congrArg (drawnOf (E.im k.toNat).ch) ((congrArg IntMulCSound.St.d W).trans (congrArg IntMulCSound.St.d e).symm)⟩
  by_cases h2 : kind = 2
  · simp only [h, c, hrunOf, FlatCModel.runOf, h0, h1, eq_true h2, ↓reduceIte]
    have e := arx_hid (E.ax k.toNat) (E.Ph k.toNat) E.lim b (⟨HSt.init, []⟩ : Sh (HSt F) F)
    have W := FlatFS.arx_st (axClear (E.ax k.toNat) (E.Ph k.toNat) b) E.lim
      (⟨⟨[], 0, 0, true⟩, []⟩ : Sh (ArxCSound.St F) F)
    exact fun hh => ⟨(congrArg ArxCSound.St.ok W).trans ((congrArg ArxCSound.St.ok e).symm.trans hh),
      (congrArg ArxCSound.St.s W).trans (congrArg ArxCSound.St.s e).symm,
      congrArg (drawnOf (E.ax k.toNat).ch) ((congrArg ArxCSound.St.d W).trans (congrArg ArxCSound.St.d e).symm)⟩
  by_cases h3 : kind = 3
  · simp only [h, c, hrunOf, FlatCModel.runOf, h0, h1, h2, eq_true h3, ↓reduceIte]
    have e := wiring_hid (E.wi k.toNat) (E.Ph k.toNat) E.lim b (⟨HSt.init, []⟩ : Sh (HSt F) F) a bb
    have W := FlatFS.wiring_st (wiClear (E.wi k.toNat) (E.Ph k.toNat) b) E.lim
      (⟨⟨[], 0, true⟩, []⟩ : Sh (WiringCDyn.St F) F) a bb
    exact fun hh => ⟨(congrArg WiringCDyn.St.ok W).trans ((congrArg WiringCDyn.St.ok e).symm.trans hh),
      (congrArg WiringCDyn.St.s W).trans (congrArg WiringCDyn.St.s e).symm,
      congrArg (drawnOf (E.wi k.toNat).ch) ((congrArg WiringCDyn.St.d W).trans (congrArg WiringCDyn.St.d e).symm)⟩
  · simp only [h, hrunOf, h0, h1, h2, h3, ↓reduceIte]
    intro hh; simp at hh

theorem qsOk_app (l₁ l₂ : List (BH F)) : qsOk b (l₁ ++ l₂) = (qsOk b l₁ && qsOk b l₂) := by
  simp [qsOk, List.all_append]

/-- **A run record in the hiding mode, under the bank, is the clear one**: when the receiver's and
the product check's public checks hold and all their queries are zero, the clear run accepts and
its claims are the hiding claims under the bank. -/
theorem run_rel (o k : UInt64) :
    let hr := hrunRes E b o k
    let cr := runRes (E.clear b) o k
    ((hr.out.ok && hr.chk.st.ok) && qsOk b (hr.out.qs ++ hr.chk.st.qs)) = true →
      cr.out.ok = true ∧ cr.claims = hr.claims.map (evalC b) := by
  intro hr cr hh
  rw [qsOk_app] at hh
  have h1 : (hr.out.ok && qsOk b hr.out.qs) = true := by
    revert hh; cases hr.out.ok <;> cases hr.chk.st.ok <;> cases qsOk b hr.out.qs <;> simp
  obtain ⟨hok, hs, hch⟩ := hrun_clear E b k (E.w o) (E.w (o + 1)) (E.w (o + 2)) h1
  refine ⟨hok, ?_⟩
  show (idx 0 (E.w (o + 7 + E.w (o + 6)))).map (FlatCModel.claimAt (E.clear b) _ _ _) =
    ((idx 0 (E.w (o + 7 + E.w (o + 6)))).map (hclaimAt E _ _ _)).map (evalC b)
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [FlatCModel.claimAt, hclaimAt, Function.comp, evalC, claimOf, hclaimOf]
  have hw' : (E.clear b).w = E.w := rfl
  simp only [hw']
  rw [hch, hs, eval_getH, List.length_map]

/-- Every run's hiding result, in order. -/
noncomputable def hruns : List (HRunRes F) :=
  (idx 0 (E.w 2)).map fun k => hrunRes E b (E.w (3 + E.w 1 + k)) k

theorem runs_rel_list (l : List UInt64) (oT : UInt64) :
    let hs := l.map fun k => hrunRes E b (E.w (oT + k)) k
    let cs := l.map fun k => runRes (E.clear b) ((E.clear b).w (oT + k)) k
    hs.all (fun hr => hr.out.ok && hr.chk.st.ok) = true →
      qsOk b (hs.flatMap fun hr => hr.out.qs ++ hr.chk.st.qs) = true →
      cs.all (·.out.ok) = true ∧ cs.flatMap (·.claims) = (hs.flatMap (·.claims)).map (evalC b) := by
  induction l with
  | nil => intro hs cs _ _; simp [hs, cs]
  | cons k l ih =>
    intro hs cs ha hq
    simp only [hs, cs, List.map_cons, List.all_cons, List.flatMap_cons, Bool.and_eq_true] at ha hq ⊢
    rw [qsOk_app, Bool.and_eq_true] at hq
    obtain ⟨hk, hr⟩ := run_rel E b (E.w (oT + k)) k (by simp only [ha.1.1, ha.1.2, hq.1, Bool.and_self])
    obtain ⟨hl1, hl2⟩ := ih ha.2 hq.2
    refine ⟨⟨hk, hl1⟩, ?_⟩
    rw [List.map_append, ← hr, ← hl2]
    rfl

end runs

/-! ## The ending -/

section ending

variable (E : HFlatEnv F) (b : Nat → F)

/-- The state after binding and running, before the end. -/
noncomputable def hmid : HFlatSt F :=
  (hruns E b).foldl (fun t rr => hrunApply rr t)
    ⟨(idx 0 (E.w 1)).map (fun j => .absorb (E.w (3 + j))), true, [], [], 0, 0, 0, 0, [], [], [], none, false⟩

theorem hmid_spec :
    (hmid E b).claims = (hruns E b).flatMap (·.claims) ∧
      (hmid E b).ok = (hruns E b).all (fun rr => rr.out.ok && rr.chk.st.ok) ∧
      (hmid E b).qs = (hruns E b).flatMap (fun rr => rr.out.qs ++ rr.chk.st.qs) := by
  obtain ⟨h1, h2, h3, -, -⟩ := fold_hruns (hruns E b)
    (⟨(idx 0 (E.w 1)).map (fun j => .absorb (E.w (3 + j))), true, [], [], 0, 0, 0, 0, [], [], [], none, false⟩ :
      HFlatSt F)
  exact ⟨by rw [hmid, h1, List.nil_append], by rw [hmid, h2, Bool.true_and], by rw [hmid, h3, List.nil_append]⟩

theorem same_refl (t : HFlatSt F) : Same t t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The hiding ending: the hiding claim batch, the bank fold, the transcript aligned. -/
noncomputable def hfinish (t : HFlatSt F) : HFlatSt F :=
  FlatC.Ops.align (T := HTk E b) (FlatC.Ops.fold (T := HTk E b) (hbatchSt E b t) 0)

theorem finish_same (t u : HFlatSt F) (h : Same t u) :
    (hfinish E b t).ok = (hfinish E b u).ok ∧ (hfinish E b t).qs = (hfinish E b u).qs ∧
      (hfinish E b t).fin = (hfinish E b u).fin := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only [hfinish, FlatC.Ops.align, FlatC.Ops.fold, hbatchSt, h1, h2, h5, h6]
  refine ⟨?_, ?_, ?_⟩ <;> split <;> rfl

/-- The hiding ending keeps the claims and hands on the claim batch's reduced claim. -/
theorem finish_same_out (t u : HFlatSt F) (h : Same t u) :
    (hfinish E b t).claims = u.claims ∧ (hfinish E b t).reduced = (hfinish E b u).reduced := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only [hfinish, FlatC.Ops.align, FlatC.Ops.fold, hbatchSt, h1, h2, h5, h6, h8]
  refine ⟨?_, ?_⟩ <;> split <;> rfl

/-- **The hiding sequence at the model is its ending on the state the runs leave**, on words it
runs with the hiding ending. -/
theorem verify_hid_state (hw : FlatC.wordsOk (HTk E b) = true) (h2 : E.w 0 = 2) :
    ∃ t, Same t (hmid E b) ∧ FlatC.verify (T := HTk E b) HFlatSt.init = hfinish E b t := by
  have hr : FlatC.verify (T := HTk E b) HFlatSt.init =
      FlatC.Ops.align (T := HTk E b) (FlatC.finish (T := HTk E b) (E.w 0) (3 + E.w 1 + E.w 2)
        (FlatC.runsFrom (T := HTk E b) (3 + E.w 1) (E.w 2) 0
          (FlatC.absorbFrom (T := HTk E b) 3 (E.w 1) 0 HFlatSt.init))) := by
    simp only [FlatC.verify, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, FlatC.rd]
    rfl
  have hf : ∀ t : HFlatSt F, FlatC.Ops.align (T := HTk E b) (FlatC.finish (T := HTk E b) (E.w 0)
      (3 + E.w 1 + E.w 2) t) = hfinish E b t := by
    intro t
    have hb1 : (E.w 0 == 1) = false := by rw [h2]; decide
    have hb2 : (E.w 0 == 2) = true := by rw [h2]; decide
    simp only [FlatC.finish, hb1, hb2, Bool.false_eq_true, ↓reduceIte, hfinish]
    rfl
  rw [hr, hf, absorbFrom_eq]
  let A : HFlatSt F := { (HFlatSt.init : HFlatSt F) with
    log := HFlatSt.init.log ++ ((idx 0 (E.w 1)).map fun j => .absorb (E.w (3 + j))) }
  have hs := runsFrom_same E b (3 + E.w 1) (E.w 2) 0 A A (same_refl A)
  have hm : (idx 0 (E.w 2)).foldl (fun t k => hrunApply (hrunRes E b (E.w (3 + E.w 1 + k)) k) t) A = hmid E b := by
    simp only [hmid, hruns, List.foldl_map, A, HFlatSt.init, List.nil_append]
  rw [hm] at hs
  exact ⟨_, hs, rfl⟩

/-- **The hiding sequence at the model**, on words it runs with the hiding ending: the binding
words, every run with its product check, then the hiding claim batch and the bank fold. -/
theorem verify_hid_eq (hw : FlatC.wordsOk (HTk E b) = true) (h2 : E.w 0 = 2) :
    let r := FlatC.verify (T := HTk E b) HFlatSt.init
    r.ok = (hfinish E b (hmid E b)).ok ∧ r.qs = (hfinish E b (hmid E b)).qs ∧ r.fin = (hfinish E b (hmid E b)).fin := by
  intro r
  obtain ⟨t, hs, hr⟩ := verify_hid_state E b hw h2
  have h := finish_same E b t _ hs
  rw [← hr] at h
  exact h

end ending

/-! ## Hiding acceptance reduces to the clear run -/

section spec

variable (E : HFlatEnv F) (b : Nat → F)

/-- **Hiding acceptance reduces to the clear run.** If the compiled hiding sequence
(`FlatC.verify`, ending `2`) accepts at the hiding model, and every query it recorded (the
receivers' checks of carried values, the product checks' facts, the hiding claim batch's last
check) is zero under the bank `b`, then at the clear environment `E.clear b` (each received value
`v + b(s)`, the same words and challenges) every run's receiver accepts, the claims' points have
the claim view's length, and the claim batch accepts on the clear claims: what the transparent
verifier with the batched ending accepts (`FlatCModel.verify_spec`, ending `1`). Hypotheses:
`hw` is the compiled `wordsOk`, which `verify` checks itself; `h2` the hiding ending; `hq` is
what the bank fold's word claim gives except on one event of `λ` (`fin_binds`), and the bank is
what the opening proves. About the definition that runs, at its hiding model. -/
theorem verify_hid_clear (hw : FlatC.wordsOk (HTk E b) = true) (h2 : E.w 0 = 2)
    (hok : (FlatC.verify (T := HTk E b) HFlatSt.init).ok = true)
    (hq : qsOk b (FlatC.verify (T := HTk E b) HFlatSt.init).qs = true) :
    let E' := E.clear b
    let cs := (runs E').flatMap (·.claims)
    (runs E').all (·.out.ok) = true ∧ pointsOk E' cs = true ∧ (batchRun E' cs).st.ok = true := by
  intro E' cs
  obtain ⟨e1, e2, -⟩ := verify_hid_eq E b hw h2
  obtain ⟨m1, m2, m3⟩ := hmid_spec E b
  rw [e1] at hok
  rw [e2] at hq
  simp only [hfinish, FlatC.Ops.align, FlatC.Ops.fold, hbatchSt] at hok hq
  by_cases hp : (hmid E b).claims.all (fun c => c.1.length == (E.cbw 1).toNat) = true
  · simp only [hp, ↓reduceIte, Bool.and_eq_true] at hok hq
    rw [qsOk_app, Bool.and_eq_true] at hq
    obtain ⟨⟨hmo, hbo⟩, -⟩ := hok
    obtain ⟨hq1, hq2⟩ := hq
    have hrl := runs_rel_list E b (idx 0 (E.w 2)) (3 + E.w 1) (by rw [m2] at hmo; exact hmo)
      (by rw [m3] at hq1; exact hq1)
    have hall : (runs E').all (·.out.ok) = true := hrl.1
    have hcs : cs = (hmid E b).claims.map (evalC b) := by rw [m1]; exact hrl.2
    refine ⟨hall, ?_, ?_⟩
    · rw [hcs]
      simp only [pointsOk, List.all_map]
      exact hp
    · rw [hcs]
      have hpts : ((hmid E b).claims.map (evalC b)).flatMap (·.1) = (hmid E b).claims.flatMap (·.1) := by
        induction (hmid E b).claims with
        | nil => rfl
        | cons c l ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl
      have hvals : ((hmid E b).claims.map (evalC b)).map (·.2) = ((hmid E b).claims.map (·.2)).map (BH.eval b) := by
        simp only [List.map_map]; rfl
      simp only [batchRun]
      rw [hpts, hvals, List.length_map]
      have W := FlatFS.claimBatch_st (E'.cbEnv ((hmid E b).claims.flatMap (·.1))) E.lim
        (⟨⟨((hmid E b).claims.map (·.2)).map (BH.eval b), 0, true⟩, []⟩ : Sh (ClaimBatchCDyn.St F) F)
        (UInt64.ofNat (hmid E b).claims.length) false
      have e := claimBatch_hid (E.cbEnv ((hmid E b).claims.flatMap (·.1))) E.cbPh E.lim b
        (⟨⟨(hmid E b).claims.map (·.2), 0, true, [], 0⟩, []⟩ : Sh (HSt F) F) (UInt64.ofNat (hmid E b).claims.length) false
      have hb : (toCb b (hbatchRun E b (hmid E b).claims)).ok = true := by
        show ((hbatchRun E b (hmid E b).claims).st.ok && qsOk b (hbatchRun E b (hmid E b).claims).st.qs) = true
        rw [hbo, hq2]; rfl
      exact (congrArg ClaimBatchCDyn.St.ok W).trans ((congrArg ClaimBatchCDyn.St.ok e).symm.trans hb)
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hok

end spec

/-! ## The bank fold's query -/

section fold

variable (E : HFlatEnv F) (b : Nat → F)

/-- The bank fold's environment at the product check's model (`SealCModel`): the queries' values
under the bank, `λ` drawn. -/
noncomputable def foldEnv (qs : List (BH F)) : SealCModel.Env F :=
  ⟨fun i => if i = 0 then UInt64.ofNat qs.length else 0, fun _ => [], E.lam, fun _ _ => zero, b,
    fun i => (getH qs i).eval b⟩

/-- The bank fold's query on the queries `qs`: `Σ λ^i q_i` as a carried value. -/
noncomputable def foldVal (qs : List (BH F)) : BH F :=
  SealC.foldFrom (SeB (fun i => if i = 0 then UInt64.ofNat qs.length else 0) (fun _ => []) E.lam
    (fun _ _ => BH.pub zero) qs E.lim) (T := Sh (HSt F) F) (UInt64.ofNat qs.length) (BH.pub E.lam) 1
    (getH qs 0) (BH.pub E.lam)

theorem foldFrom_eval (qs : List (BH F)) (n i : UInt64)
    (lam acc pw : SeB (fun i => if i = 0 then UInt64.ofNat qs.length else 0) (fun _ => []) E.lam
      (fun _ _ => BH.pub zero) qs E.lim) :
    BH.eval b (SealC.foldFrom (SeB (fun i => if i = 0 then UInt64.ofNat qs.length else 0) (fun _ => []) E.lam
      (fun _ _ => BH.pub zero) qs E.lim) (T := Sh (HSt F) F) n lam i acc pw) =
    SealC.foldFrom (SealCModel.Model (foldEnv E b qs)) (T := SealCModel.Tok (foldEnv E b qs)) n (BH.eval b lam) i
      (BH.eval b acc) (BH.eval b pw) := by
  conv => lhs; rw [SealC.foldFrom]
  conv => rhs; rw [SealC.foldFrom]
  by_cases h : i < n
  · simp only [h, ↓reduceDIte]
    rw [foldFrom_eval qs n (i + 1)]
    have e1 := eval_lift2 b (acc : BH F) (BH.lift2 (pw : BH F) (getH qs i.toNat) mul) add
    have e2 := eval_lift2 b (pw : BH F) (getH qs i.toNat) mul
    have e3 := eval_lift2 b (pw : BH F) (lam : BH F) mul
    rw [e2] at e1
    have e1' : BH.eval b (SealC.Ops.add (H := SeB (fun i => if i = 0 then UInt64.ofNat qs.length else 0) (fun _ => []) E.lam (fun _ _ => BH.pub zero) qs E.lim) acc (SealC.Ops.mul (H := SeB (fun i => if i = 0 then UInt64.ofNat qs.length else 0) (fun _ => []) E.lam (fun _ _ => BH.pub zero) qs E.lim) pw
        (SealC.Ops.query (H := SeB (fun i => if i = 0 then UInt64.ofNat qs.length else 0) (fun _ => []) E.lam (fun _ _ => BH.pub zero) qs E.lim) i))) =
        add (BH.eval b (acc : BH F)) (mul (BH.eval b (pw : BH F)) ((foldEnv E b qs).q i.toNat)) := e1
    have e3' : BH.eval b (SealC.Ops.mul (H := SeB (fun i => if i = 0 then UInt64.ofNat qs.length else 0) (fun _ => []) E.lam (fun _ _ => BH.pub zero) qs E.lim) pw lam) =
        mul (BH.eval b (pw : BH F)) (BH.eval b (lam : BH F)) := e3
    rw [e1', e3']
    rfl
  · simp only [h, ↓reduceDIte]
termination_by (n - i).toNat
decreasing_by exact SealC.sub_succ_lt h

/-- **The fold's query is the fold's sum.** When the bank fold on the queries `qs` accepts its
public part and its query is zero under the bank, `Σ_{i < n} λ^i q_i = 0` with `q_i` query `i`'s
value under the bank. -/
theorem foldOf_zero (qs : List (BH F)) (hlen : qs.length < 2 ^ 64) (hok : (foldOf E qs).st.ok = true)
    (hf : qsOk b (foldOf E qs).st.qs = true) :
    SealCModel.psum (fun i => (getH qs i).eval b) E.lam qs.length = zero := by
  by_cases h0 : qs.length = 0
  · rw [h0]; rfl
  have hn : (UInt64.ofNat qs.length == 0) = false := by
    have : (UInt64.ofNat qs.length).toNat = qs.length := by simp [Nat.mod_eq_of_lt hlen]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro hz; rw [hz] at this; simp at this; omega
  have hz := assert_ok b
    (⟨{ HSt.init with s := [BH.pub E.lam], d := 1 }, [.draw E.lam]⟩ : Sh (HSt F) F) (foldVal E qs)
  have hfo : foldOf E qs = hassert
      (⟨{ HSt.init with s := [BH.pub E.lam], d := 1 }, [.draw E.lam]⟩ : Sh (HSt F) F) (foldVal E qs) := by
    simp only [foldOf, SealC.fold, SealC.Ops.word, ↓reduceIte, hn, Bool.false_eq_true]
    rfl
  rw [← hfo, hok, hf] at hz
  have hd : @decide (BH.eval b (foldVal E qs) = zero) (Classical.propDecidable _) = true := by
    have h' := hz.symm
    dsimp only [HSt.init] at h'
    simp only [qsOk, List.all_nil, Bool.true_and, Bool.and_true] at h'
    exact h'
  have hv := @of_decide_eq_true _ (Classical.propDecidable _) hd
  unfold foldVal at hv
  rw [foldFrom_eval E b qs (UInt64.ofNat qs.length) 1 (BH.pub E.lam) (getH qs 0) (BH.pub E.lam)] at hv
  have h1 : (1 : UInt64) ≤ UInt64.ofNat qs.length := by
    apply UInt64.le_iff_toNat_le.2
    simp [Nat.mod_eq_of_lt hlen]; omega
  have e := SealCModel.foldFrom_eq (env := foldEnv E b qs) (UInt64.ofNat qs.length) 1 h1
  have hq0 : ((getH qs 0).eval b : F) = SealCModel.psum (foldEnv E b qs).q E.lam (1 : UInt64).toNat := by
    show _ = add zero (mul one ((getH qs 0).eval b))
    rw [zero_add, one_mul]
  have hl : (E.lam : F) = SealCModel.pw E.lam (1 : UInt64).toNat := by
    show E.lam = mul one E.lam
    rw [one_mul]
  have hlt : (UInt64.ofNat qs.length).toNat = qs.length := by simp [Nat.mod_eq_of_lt hlen]
  simp only [eval_pub] at hv
  rw [hq0] at hv
  have hpw := congrArg (SealC.foldFrom (SealCModel.Model (foldEnv E b qs)) (T := SealCModel.Tok (foldEnv E b qs))
    (UInt64.ofNat qs.length) E.lam 1 (SealCModel.psum (foldEnv E b qs).q E.lam (1 : UInt64).toNat)) hl
  rw [hpw] at hv
  have e' : SealC.foldFrom (SealCModel.Model (foldEnv E b qs)) (T := SealCModel.Tok (foldEnv E b qs))
      (UInt64.ofNat qs.length) E.lam 1 (SealCModel.psum (foldEnv E b qs).q E.lam (1 : UInt64).toNat)
      (SealCModel.pw E.lam (1 : UInt64).toNat) = SealCModel.psum (foldEnv E b qs).q E.lam qs.length := by
    have e2 := e; rw [hlt] at e2; exact e2
  rw [e'] at hv
  exact hv

end fold

/-! ## The theorem -/

section final

variable (E : HFlatEnv F) (b : Nat → F)

theorem qsOk_of_all (qs : List (BH F)) (h : ∀ i < qs.length, (getH qs i).eval b = zero) : qsOk b qs = true := by
  unfold qsOk
  rw [List.all_eq_true]
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  have := h i hi
  simp only [getH, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
  exact @decide_eq_true _ (Classical.propDecidable _) this

/-- **The flat hiding verifier reduces to the clear run.** If the compiled hiding sequence
(`FlatC.verify` with the hiding ending, what `fl_verify` runs in `verify_hiding_flat`) accepts at
its hiding model and the bank fold's query is zero under the bank `b` (what the opening proves of
the fold's word claim), then either the clear run accepts at `E.clear b` as the transparent
batched verifier does (`verify_hid_clear`), or some recorded query is not zero under the bank and
`λ` is a root of the polynomial `Σ_{i < n} q_i X^i` (`SealCModel.psum_eq_eval`), whose
coefficients the transcript fixed before drawing `λ`: at most `n - 1` values
(`schwartzZippel_roots_le_deg`, as `SealCModel.fold_binds` counts them). Hypotheses: `hw` the
compiled `wordsOk`, which `verify` checks itself; `h2` the hiding ending; `hlen` that the number
of queries fits a word, which every run's arena bounds. About the definition that runs, at its
hiding model; the products' wires are bound by `SealCModel.check_binds` (module doc). -/
theorem verify_hid_spec (hw : FlatC.wordsOk (HTk E b) = true) (h2 : E.w 0 = 2)
    (hok : (FlatC.verify (T := HTk E b) HFlatSt.init).ok = true)
    (hfin : qsOk b (FlatC.verify (T := HTk E b) HFlatSt.init).fin = true)
    (hlen : (FlatC.verify (T := HTk E b) HFlatSt.init).qs.length < 2 ^ 64) :
    let qs := (FlatC.verify (T := HTk E b) HFlatSt.init).qs
    let E' := E.clear b
    let cs := (runs E').flatMap (·.claims)
    ((runs E').all (·.out.ok) = true ∧ pointsOk E' cs = true ∧ (batchRun E' cs).st.ok = true) ∨
      ((∃ i < qs.length, (getH qs i).eval b ≠ zero) ∧
        SealCModel.psum (fun i => (getH qs i).eval b) E.lam qs.length = zero) := by
  intro qs E' cs
  by_cases hall : ∀ i < qs.length, (getH qs i).eval b = zero
  · exact Or.inl (verify_hid_clear E b hw h2 hok (qsOk_of_all b qs hall))
  · refine Or.inr ⟨by simpa using hall, ?_⟩
    obtain ⟨e1, e2, e3⟩ := verify_hid_eq E b hw h2
    rw [e1] at hok
    rw [e3] at hfin
    rw [e2] at hlen
    show SealCModel.psum (fun i => (getH (FlatC.verify (T := HTk E b) HFlatSt.init).qs i).eval b) E.lam
      (FlatC.verify (T := HTk E b) HFlatSt.init).qs.length = zero
    rw [e2]
    simp only [hfinish, FlatC.Ops.align, FlatC.Ops.fold, Bool.and_eq_true] at hok hfin hlen ⊢
    exact foldOf_zero E b _ hlen hok.2 hfin

end final

/-! ## The product checks bind the products -/

section products

variable (E : HFlatEnv F) (b : Nat → F)

/-- Run `k`'s product check under the bank: `SealCModel`'s environment on its words, with the
factors' values under the bank and the bank itself. -/
noncomputable def sealEnvAt (k : Nat) (base sends prods : UInt64) : SealCModel.Env F :=
  ⟨sealWords base sends prods, (E.se k).msg, (E.se k).e, fun j i => ((E.se k).fac j i).eval b, b, fun _ => zero⟩

/-- The product check's state under the bank. -/
noncomputable def toSe (t : Sh (HSt F) F) : SealCModel.St F := ⟨t.st.s.map (BH.eval b), t.st.ok && qsOk b t.st.qs⟩

section check

variable (k : Nat) (base sends prods : UInt64)


theorem se_get (t : Sh (HSt F) F) (i : UInt64) :
    BH.eval b (SealC.Ops.get (H := (SeB (sealWords base sends prods) (E.se k).msg (E.se k).e (E.se k).fac [] E.lim)) t i) = SealC.Ops.get (H := (SealCModel.Model (sealEnvAt E b k base sends prods))) (toSe b t) i := eval_getH b _ _

theorem se_assert (t : Sh (HSt F) F) (h : BH F) :
    toSe b (SealC.Ops.assertZero (H := (SeB (sealWords base sends prods) (E.se k).msg (E.se k).e (E.se k).fac [] E.lim)) t h) = SealC.Ops.assertZero (H := (SealCModel.Model (sealEnvAt E b k base sends prods))) (toSe b t) (h.eval b) := by
  show toSe b (hassert t h) = _
  unfold toSe; rw [assert_s, assert_ok]; rfl

theorem se_recv (t : Sh (HSt F) F) (tag n : UInt64) :
    toSe b (SealC.Ops.recv (H := (SeB (sealWords base sends prods) (E.se k).msg (E.se k).e (E.se k).fac [] E.lim)) t tag n) = SealC.Ops.recv (H := (SealCModel.Model (sealEnvAt E b k base sends prods))) (toSe b t) tag n := by
  simp only [toSe, SealC.Ops.recv, List.map_append, List.map_map]
  rfl

theorem se_draw (t : Sh (HSt F) F) :
    toSe b (SealC.Ops.draw (H := (SeB (sealWords base sends prods) (E.se k).msg (E.se k).e (E.se k).fac [] E.lim)) t) = SealC.Ops.draw (H := (SealCModel.Model (sealEnvAt E b k base sends prods))) (toSe b t) := by
  simp only [toSe, SealC.Ops.draw, List.map_append]
  rfl

theorem se_slot (s : UInt64) : BH.eval b (SealC.Ops.slot (H := (SeB (sealWords base sends prods) (E.se k).msg (E.se k).e (E.se k).fac [] E.lim)) (T := Sh (HSt F) F) s) =
    SealC.Ops.slot (H := (SealCModel.Model (sealEnvAt E b k base sends prods))) (T := SealCModel.Tok (sealEnvAt E b k base sends prods)) s := by
  show add zero (b s.toNat) = b s.toNat
  rw [zero_add]

theorem se_checkFrom (o p j : UInt64) (t : Sh (HSt F) F) :
    toSe b (SealC.checkFrom (SeB (sealWords base sends prods) (E.se k).msg (E.se k).e (E.se k).fac [] E.lim) o p j t) = SealC.checkFrom (SealCModel.Model (sealEnvAt E b k base sends prods)) o p j (toSe b t) := by
  conv => lhs; rw [SealC.checkFrom]
  conv => rhs; rw [SealC.checkFrom]
  by_cases h : j < p
  · simp only [h, ↓reduceDIte]
    have ho : BH.eval b (SealC.opens (H := (SeB (sealWords base sends prods) (E.se k).msg (E.se k).e (E.se k).fac [] E.lim)) (T := Sh (HSt F) F) (o + 3 * j) (SealC.Ops.get t (2 * p))
        (SealC.Ops.get t (2 * p + 1 + j)) j) =
        SealC.opens (H := (SealCModel.Model (sealEnvAt E b k base sends prods))) (T := (SealCModel.Tok (sealEnvAt E b k base sends prods))) (o + 3 * j)
          (SealC.Ops.get (toSe b t) (2 * p)) (SealC.Ops.get (toSe b t) (2 * p + 1 + j)) j := by
      unfold SealC.opens
      simp only [SealC.Ops.add, SealC.Ops.mul, SealC.Ops.factor, SealC.Ops.slot, SealC.Ops.get]
      simp only [eval_lift2, eval_pad, eval_getH, zero_add]
      rfl
    have ht : BH.eval b (SealC.ties (H := (SeB (sealWords base sends prods) (E.se k).msg (E.se k).e (E.se k).fac [] E.lim)) (T := Sh (HSt F) F) (o + 3 * j) (SealC.Ops.get t (2 * p))
          (SealC.Ops.get t (2 * p + 1 + j)) (SealC.Ops.get t j) (SealC.Ops.get t (p + j)) j) =
        SealC.ties (H := (SealCModel.Model (sealEnvAt E b k base sends prods))) (T := (SealCModel.Tok (sealEnvAt E b k base sends prods))) (o + 3 * j)
          (SealC.Ops.get (toSe b t) (2 * p)) (SealC.Ops.get (toSe b t) (2 * p + 1 + j))
          (SealC.Ops.get (toSe b t) j) (SealC.Ops.get (toSe b t) (p + j)) j := by
      unfold SealC.ties
      simp only [SealC.Ops.add, SealC.Ops.mul, SealC.Ops.factor, SealC.Ops.slot, SealC.Ops.get]
      simp only [eval_lift2, eval_pad, eval_getH, zero_add]
      rfl
    rw [se_checkFrom o p (j + 1)]
    refine congrArg _ ((se_assert E b k base sends prods _ _).trans ?_)
    rw [ht]
    exact congrArg (fun z => SealC.Ops.assertZero (H := (SealCModel.Model (sealEnvAt E b k base sends prods))) z _)
      ((se_assert E b k base sends prods _ _).trans (by rw [ho]))
  · simp only [h, ↓reduceDIte]
termination_by (p - j).toNat
decreasing_by exact SealC.sub_succ_lt h

/-- **The product check's hiding run, under the bank, is its run at `SealCModel`.** -/
theorem se_check (t : Sh (HSt F) F) :
    toSe b (SealC.check (SeB (sealWords base sends prods) (E.se k).msg (E.se k).e (E.se k).fac [] E.lim) t) = SealC.check (SealCModel.Model (sealEnvAt E b k base sends prods)) (toSe b t) := by
  unfold SealC.check
  show toSe b (if SealC.Ops.word (SeB (sealWords base sends prods) (E.se k).msg (E.se k).e (E.se k).fac [] E.lim) 2 == 0 then t else _) = (if SealC.Ops.word (SealCModel.Model (sealEnvAt E b k base sends prods)) 2 == 0 then _ else _)
  by_cases h0 : (sealWords base sends prods 2 == 0) = true
  · have h0' : (SealC.Ops.word (SeB (sealWords base sends prods) (E.se k).msg (E.se k).e (E.se k).fac [] E.lim) 2 == 0) = true := h0
    have h0'' : (SealC.Ops.word (SealCModel.Model (sealEnvAt E b k base sends prods)) 2 == 0) = true := h0
    simp only [h0', h0'', ↓reduceIte]
  · have h0' : ¬(SealC.Ops.word (SeB (sealWords base sends prods) (E.se k).msg (E.se k).e (E.se k).fac [] E.lim) 2 == 0) = true := h0
    have h0'' : ¬(SealC.Ops.word (SealCModel.Model (sealEnvAt E b k base sends prods)) 2 == 0) = true := h0
    simp only [h0', h0'', Bool.false_eq_true, ↓reduceIte]
    rw [se_checkFrom, se_recv E b k base sends prods, se_draw E b k base sends prods,
      se_recv E b k base sends prods, se_recv E b k base sends prods]
    rfl

end check

/-- **The product checks bind the products.** If the compiled hiding sequence accepts at its hiding
model and every query it recorded is zero under the bank `b`, then for every run `k` and every
product `j` of it (its record at `o`, slots from `s = base + sends + 3 j`) the padded product
wire's value under the bank is the product of the factors' values, or that run's `e` is the one
value `SealCModel.check_binds` names, fixed before `e` is drawn. Hypotheses: `hw`, `h2` as in
`verify_hid_clear`; `hws` that run `k`'s slot arithmetic does not wrap (the caller's shape: the
slots are bank slots). About the definition that runs, at its hiding model; that the factors are
the receiver's own is the glue's (`hidden::Recorder::factor`). -/
theorem products_bind (hw : FlatC.wordsOk (HTk E b) = true) (h2 : E.w 0 = 2)
    (hok : (FlatC.verify (T := HTk E b) HFlatSt.init).ok = true)
    (hq : qsOk b (FlatC.verify (T := HTk E b) HFlatSt.init).qs = true)
    (k : UInt64) (hk : k ∈ idx 0 (E.w 2)) :
    let o := E.w (3 + E.w 1 + k)
    let env := sealEnvAt E b k.toNat (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5))
    SealCModel.WordsOk env → ∀ j < (env.w 2).toNat,
      let s := (env.w 0).toNat + (env.w 1).toNat + 3 * j
      let W := add (SealCModel.m env 0 j) (env.bank s)
      let ab := mul (env.fac j 0) (env.fac j 1)
      W = ab ∨ env.e = mul (sub (mul (env.fac j 1) (env.bank (s + 1)))
        (add (SealCModel.m env 1 j) (env.bank (s + 2)))) (LawfulField.inv (sub W ab)) := by
  intro o env hws j hj
  obtain ⟨e1, e2, -⟩ := verify_hid_eq E b hw h2
  obtain ⟨-, m2, m3⟩ := hmid_spec E b
  rw [e1] at hok
  rw [e2] at hq
  simp only [hfinish, FlatC.Ops.align, FlatC.Ops.fold, hbatchSt] at hok hq
  have hmo : (hmid E b).ok = true ∧ qsOk b (hmid E b).qs = true := by
    by_cases hp : (hmid E b).claims.all (fun c => c.1.length == (E.cbw 1).toNat) = true
    · simp only [hp, ↓reduceIte, Bool.and_eq_true] at hok hq
      rw [qsOk_app, Bool.and_eq_true] at hq
      exact ⟨hok.1.1, hq.1⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hok
  rw [m2, List.all_eq_true] at hmo
  obtain ⟨hall, hqs⟩ := hmo
  have hrr : hrunRes E b o k ∈ hruns E b := List.mem_map.2 ⟨k, hk, rfl⟩
  have hck := hall _ hrr
  rw [Bool.and_eq_true] at hck
  have hqk : qsOk b (hrunRes E b o k).chk.st.qs = true := by
    rw [m3] at hqs
    unfold qsOk at hqs ⊢
    rw [List.all_eq_true] at hqs ⊢
    intro q hqm
    exact hqs q (List.mem_flatMap.2 ⟨_, hrr, List.mem_append_right _ hqm⟩)
  have hse := se_check E b k.toNat (E.w (o + 3)) (E.w (o + 4)) (E.w (o + 5)) (⟨HSt.init, []⟩ : Sh (HSt F) F)
  have hok' : (SealC.check (SealCModel.Model env) (⟨[], true⟩ : SealCModel.Tok env)).ok = true := by
    have hc : ((hrunRes E b o k).chk.st.ok && qsOk b (hrunRes E b o k).chk.st.qs) = true := by
      rw [hck.2, hqk]; rfl
    exact (congrArg SealCModel.St.ok hse).symm.trans hc
  exact SealCModel.check_binds env hws hok' j hj

end products

/-! ## The hiding run's transcript absorbs the binding -/

section hidlog

variable (E : HFlatEnv F) (b : Nat → F)

theorem fold_hruns_log (rs : List (HRunRes F)) (t : HFlatSt F) :
    (rs.foldl (fun t rr => hrunApply rr t) t).log = t.log ++ rs.flatMap (·.log) := by
  induction rs generalizing t with
  | nil => simp
  | cons rr rs ih =>
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [ih]
    simp only [hrunApply, List.append_assoc]

theorem hfinish_log (t : HFlatSt F) : ∃ rest, (hfinish E b t).log = t.log ++ rest := by
  simp only [hfinish, FlatC.Ops.align, FlatC.Ops.fold, hbatchSt]
  split
  · exact ⟨(hbatchRun E b t.claims).log ++ (foldOf E (t.qs ++ (hbatchRun E b t.claims).st.qs)).log,
      by simp only [List.append_assoc]⟩
  · exact ⟨_, rfl⟩

theorem finish_same_log (t u : HFlatSt F) (h : Same t u) : (hfinish E b t).log = (hfinish E b u).log := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only [hfinish, FlatC.Ops.align, FlatC.Ops.fold, hbatchSt, h1, h2, h5, h6]
  split <;> rfl

/-- **The hiding run's log starts with the binding words absorbed** (the same words as the clear
environment's `bindLog`: the binding depends on the flat words alone). -/
theorem verify_hid_log_bind (hw : FlatC.wordsOk (HTk E b) = true) (h2 : E.w 0 = 2) :
    ∃ rest, (FlatC.verify (T := HTk E b) HFlatSt.init).log = FlatCModel.bindLog (E.clear b) ++ rest := by
  obtain ⟨t, hs, hr⟩ := verify_hid_state E b hw h2
  rw [hr, finish_same_log E b _ _ hs]
  obtain ⟨rest, hrest⟩ := hfinish_log E b (hmid E b)
  have hfl := fold_hruns_log (hruns E b)
    (⟨(idx 0 (E.w 1)).map (fun j => .absorb (E.w (3 + j))), true, [], [], 0, 0, 0, 0, [], [], [], none, false⟩ :
      HFlatSt F)
  rw [hrest]
  exact ⟨(hruns E b).flatMap (·.log) ++ rest, by rw [hmid, hfl, List.append_assoc]; rfl⟩

/-- **The hiding verifier's transcript absorbs what the caller lays in the binding**: as
`FlatCModel.verify_absorbs`, for the hiding sequence. `h` is the caller's layout of the binding
words (`zk::uniform_statement_words`), a condition on the flat words alone. -/
theorem verify_hid_absorbs (hw : FlatC.wordsOk (HTk E b) = true) (h2 : E.w 0 = 2) (o : Nat) (ws : List UInt64)
    (h : FlatCModel.StmtAt (E.clear b) o ws) :
    ∃ pre post : List (TOp F),
      (FlatC.verify (T := HTk E b) HFlatSt.init).log = pre ++ ws.map TOp.absorb ++ post ∧ pre.length = o := by
  obtain ⟨rest, hr⟩ := verify_hid_log_bind E b hw h2
  obtain ⟨pre, post, he, hp⟩ := FlatCModel.bindLog_slice (E.clear b) o ws h
  exact ⟨pre, post ++ rest, by rw [hr, he]; simp only [List.append_assoc], hp⟩

end hidlog

#assert_std_axioms hrun_clear run_rel runs_rel_list finish_same_out verify_hid_state verify_hid_eq verify_hid_clear foldOf_zero verify_hid_spec
  se_check products_bind verify_hid_log_bind verify_hid_absorbs

end Dsig.Verifier.FlatCHidModel

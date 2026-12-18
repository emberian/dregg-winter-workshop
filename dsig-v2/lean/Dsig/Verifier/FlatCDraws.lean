import Dsig.Verifier.FlatCModel

/-! # The flat verifier's challenges are the transcript's

`FlatCModel.Accepts` says the compiled sequence accepts at the model and every challenge in its log
is the duplex's draw there. Here that is read run by run:

* `wiring_draws`, `wordRows_draws`, `claimBatch_draws`, `intMul_draws`: the challenges a receiver's
  run logs are exactly the challenges its model drew, `drawnOf env.ch d`, in order. The method is
  `LeafInv`'s: an instance on the tokens that carry this invariant, whose projection to the
  logging instance is a map of instances by `rfl`, so the receiver's own `receive_hom` carries the
  invariant through the run.
* `runOf_draws`, `runOf_model`: for a run of word rows, the multiplier or the wiring, its logged
  challenges are its drawn ones and its verdict and scratch list are the receiver's model run.
* `accepts_runs`: if the flat verifier accepts, every run accepts at the model and its challenges
  are `dec` of the words the duplex draws at their places, from the transcript that absorbed the
  binding words and every earlier run (`fsDraws`): the Fiat–Shamir run of each receiver. -/

namespace Dsig.Verifier.FlatCDraws

open Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.FlatFS Dsig.Verifier.FlatCModel
open Dsig.Emit.Duplex (Duplex Permutation)

set_option autoImplicit false

/-- The challenges a log records, in order. -/
def drawsOf {F : Type} : List (TOp F) → List F
  | [] => []
  | .absorb _ :: l => drawsOf l
  | .draw v :: l => v :: drawsOf l

theorem drawsOf_append {F : Type} (a b : List (TOp F)) : drawsOf (a ++ b) = drawsOf a ++ drawsOf b := by
  induction a with
  | nil => rfl
  | cons e a ih => cases e <;> simp [drawsOf, ih]

theorem drawsOf_absorbVals {F : Type} (lim : Limbs F) (vs : List F) : drawsOf (absorbVals lim vs) = [] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [absorbVals, List.flatMap_cons, drawsOf_append] at ih ⊢
    rw [ih, List.append_nil]
    induction (lim.enc v) with
    | nil => rfl
    | cons w ws ihw => simpa [drawsOf] using ihw

theorem drawsOf_map_absorb {F α : Type} (l : List α) (f : α → UInt64) :
    drawsOf (l.map fun x => (TOp.absorb (F := F) (f x))) = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [drawsOf] using ih

section

variable {F : Type} [LawfulField F]

theorem drawnOf_succ (ch : List F) (d : Nat) : drawnOf ch (d + 1) = drawnOf ch d ++ [ch.getD d zero] := by
  simp [drawnOf, List.range_succ]

/-- The invariant: the log's challenges are the first `d` the model drew. -/
def Good {S : Type} (ch : List F) (d : S → Nat) (t : Sh S F) : Prop := drawsOf t.log = drawnOf ch (d t.st)

end

/-! ## Wiring -/

section wiring

variable {F : Type} [LawfulField F]

open Dsig.Verifier.WiringC (RecvOps)

def WiG (_ : WiringCDyn.Env F) (_ : Limbs F) : Type := F

abbrev WiT (env : WiringCDyn.Env F) : Type := {t : Sh (WiringCDyn.St F) F // Good env.ch WiringCDyn.St.d t}

noncomputable instance wiGood (env : WiringCDyn.Env F) (lim : Limbs F) : RecvOps (WiG env lim) (WiT env) where
  mul := (wiShadow env lim).mul
  add := (wiShadow env lim).add
  zero := (wiShadow env lim).zero
  one := (wiShadow env lim).one
  coord := (wiShadow env lim).coord
  eq := (wiShadow env lim).eq
  word := (wiShadow env lim).word
  push t h := ⟨(wiShadow env lim).push t.1 h, t.2⟩
  get t i := (wiShadow env lim).get t.1 i
  len t := (wiShadow env lim).len t.1
  isZero := (wiShadow env lim).isZero
  addEqMul := (wiShadow env lim).addEqMul
  recv t tag k := ⟨(wiShadow env lim).recv t.1 tag k, by
    show drawsOf (t.1.log ++ absorbVals lim _) = _
    rw [drawsOf_append, drawsOf_absorbVals, List.append_nil]; exact t.2⟩
  draw t := ⟨(wiShadow env lim).draw t.1, by
    show drawsOf (t.1.log ++ [.draw _]) = drawnOf env.ch (t.1.st.d + 1)
    rw [drawsOf_append, drawnOf_succ, t.2]; rfl⟩
  assertZero t h := ⟨(wiShadow env lim).assertZero t.1 h, t.2⟩

theorem wiringGoodHom (env : WiringCDyn.Env F) (lim : Limbs F) :
    WiringCRecv.RHom (H₁ := WiG env lim) (H₂ := WiH env lim) (fun x => x) (Subtype.val (p := Good env.ch WiringCDyn.St.d)) :=
  { mul := fun _ _ => rfl, add := fun _ _ => rfl, zero := rfl, one := rfl, coord := fun _ => rfl,
    eq := fun _ _ _ => rfl, word := fun _ => rfl, push := fun _ _ => rfl, get := fun _ _ => rfl,
    len := fun _ => rfl, isZero := fun _ => rfl, addEqMul := fun _ _ _ _ _ => rfl,
    recv := fun _ _ _ => rfl, draw := fun _ => rfl, assertZero := fun _ _ => rfl }

/-- **The wiring's logged challenges are its model's**, from an empty log at no challenges. -/
theorem wiring_draws (env : WiringCDyn.Env F) (lim : Limbs F) (s : List F) (ok : Bool) (bw nB : UInt64) :
    let r := WiringC.receive (H := WiH env lim) (⟨⟨s, 0, ok⟩, []⟩ : Sh (WiringCDyn.St F) F) bw nB
    drawsOf r.log = drawnOf env.ch r.st.d := by
  intro r
  have h := WiringCRecv.receive_hom (wiringGoodHom env lim) ⟨⟨⟨s, 0, ok⟩, []⟩, rfl⟩ bw nB
  simp only at h
  have hr : r = (WiringC.receive (H := WiG env lim) (⟨⟨⟨s, 0, ok⟩, []⟩, rfl⟩ : WiT env) bw nB).1 := h.symm
  rw [hr]; exact (WiringC.receive (H := WiG env lim) (⟨⟨⟨s, 0, ok⟩, []⟩, rfl⟩ : WiT env) bw nB).2

end wiring

/-! ## Word rows -/

section wordRows

variable {F : Type} [LawfulField F]

open Dsig.Verifier.WordRowsC (RecvOps)

def WrG (_ : WordRowsCDyn.Env F) (_ : Limbs F) : Type := F

abbrev WrT (env : WordRowsCDyn.Env F) : Type := {t : Sh (WordRowsCDyn.St F) F // Good env.ch WordRowsCDyn.St.d t}

noncomputable instance wrGood (env : WordRowsCDyn.Env F) (lim : Limbs F) : RecvOps (WrG env lim) (WrT env) where
  mul := (wrShadow env lim).mul
  add := (wrShadow env lim).add
  zero := (wrShadow env lim).zero
  one := (wrShadow env lim).one
  coord := (wrShadow env lim).coord
  eq := (wrShadow env lim).eq
  word := (wrShadow env lim).word
  push t h := ⟨(wrShadow env lim).push t.1 h, t.2⟩
  get t i := (wrShadow env lim).get t.1 i
  len t := (wrShadow env lim).len t.1
  isZero := (wrShadow env lim).isZero
  addEqMul := (wrShadow env lim).addEqMul
  strideSum t zb K wb n base stride count := ⟨(wrShadow env lim).strideSum t.1 zb K wb n base stride count, t.2⟩
  recv t tag k := ⟨(wrShadow env lim).recv t.1 tag k, by
    show drawsOf (t.1.log ++ absorbVals lim _) = _
    rw [drawsOf_append, drawsOf_absorbVals, List.append_nil]; exact t.2⟩
  draw t := ⟨(wrShadow env lim).draw t.1, by
    show drawsOf (t.1.log ++ [.draw _]) = drawnOf env.ch (t.1.st.d + 1)
    rw [drawsOf_append, drawnOf_succ, t.2]; rfl⟩
  assertZero t h := ⟨(wrShadow env lim).assertZero t.1 h, t.2⟩
  node := (wrShadow env lim).node
  inv := (wrShadow env lim).inv

theorem wordRowsGoodHom (env : WordRowsCDyn.Env F) (lim : Limbs F) :
    WordRowsCRecv.RHom (H₁ := WrG env lim) (H₂ := WrH env lim) (fun x => x) (Subtype.val (p := Good env.ch WordRowsCDyn.St.d)) :=
  { mul := fun _ _ => rfl, add := fun _ _ => rfl, zero := rfl, one := rfl, coord := fun _ => rfl,
    eq := fun _ _ _ => rfl, word := fun _ => rfl, push := fun _ _ => rfl, get := fun _ _ => rfl,
    len := fun _ => rfl, isZero := fun _ => rfl, addEqMul := fun _ _ _ _ _ => rfl,
    strideSum := fun _ _ _ _ _ _ _ _ => rfl, recv := fun _ _ _ => rfl, draw := fun _ => rfl,
    assertZero := fun _ _ => rfl, node := fun _ => rfl, inv := rfl }

/-- **The word rows' logged challenges are their model's.** -/
theorem wordRows_draws (env : WordRowsCDyn.Env F) (lim : Limbs F) :
    let r := WordRowsC.receive (H := WrH env lim) (⟨⟨[], 0, true⟩, []⟩ : Sh (WordRowsCDyn.St F) F)
    drawsOf r.log = drawnOf env.ch r.st.d := by
  intro r
  have h := WordRowsCRecv.receive_hom (wordRowsGoodHom env lim)
    (WordRowsCRun.recvOk_words (H₁ := WrG env lim) (H₂ := WrH env lim) fun _ => rfl) ⟨⟨⟨[], 0, true⟩, []⟩, rfl⟩
  have hr : r = (WordRowsC.receive (H := WrG env lim) (⟨⟨⟨[], 0, true⟩, []⟩, rfl⟩ : WrT env)).1 := h.symm
  rw [hr]; exact (WordRowsC.receive (H := WrG env lim) (⟨⟨⟨[], 0, true⟩, []⟩, rfl⟩ : WrT env)).2

end wordRows

/-! ## The claim batch -/

section claimBatch

variable {F : Type} [LawfulField F]

open Dsig.Verifier.ClaimBatchC (RecvOps)

def CbG (_ : ClaimBatchCDyn.Env F) (_ : Limbs F) : Type := F

abbrev CbT (env : ClaimBatchCDyn.Env F) : Type := {t : Sh (ClaimBatchCDyn.St F) F // Good env.ch ClaimBatchCDyn.St.d t}

noncomputable instance cbGood (env : ClaimBatchCDyn.Env F) (lim : Limbs F) : RecvOps (CbG env lim) (CbT env) where
  mul := (cbShadow env lim).mul
  add := (cbShadow env lim).add
  zero := (cbShadow env lim).zero
  one := (cbShadow env lim).one
  coord := (cbShadow env lim).coord
  eq := (cbShadow env lim).eq
  word := (cbShadow env lim).word
  push t h := ⟨(cbShadow env lim).push t.1 h, t.2⟩
  get t i := (cbShadow env lim).get t.1 i
  len t := (cbShadow env lim).len t.1
  isZero := (cbShadow env lim).isZero
  recv t tag k := ⟨(cbShadow env lim).recv t.1 tag k, by
    show drawsOf (t.1.log ++ absorbVals lim _) = _
    rw [drawsOf_append, drawsOf_absorbVals, List.append_nil]; exact t.2⟩
  draw t := ⟨(cbShadow env lim).draw t.1, by
    show drawsOf (t.1.log ++ [.draw _]) = drawnOf env.ch (t.1.st.d + 1)
    rw [drawsOf_append, drawnOf_succ, t.2]; rfl⟩
  assertZero t h := ⟨(cbShadow env lim).assertZero t.1 h, t.2⟩
  absorb t tag h := ⟨(cbShadow env lim).absorb t.1 tag h, by
    show drawsOf (t.1.log ++ absorbVals lim _) = _
    rw [drawsOf_append, drawsOf_absorbVals, List.append_nil]; exact t.2⟩
  absorbWord t tag w := ⟨(cbShadow env lim).absorbWord t.1 tag w, by
    show drawsOf (t.1.log ++ [.absorb w]) = drawnOf env.ch t.1.st.d
    rw [drawsOf_append]; show drawsOf t.1.log ++ [] = _; rw [List.append_nil]; exact t.2⟩

theorem claimBatchGoodHom (env : ClaimBatchCDyn.Env F) (lim : Limbs F) :
    ClaimBatchCRecv.RHom (H₁ := CbG env lim) (H₂ := CbH env lim) (fun x => x) (Subtype.val (p := Good env.ch ClaimBatchCDyn.St.d)) :=
  { mul := fun _ _ => rfl, add := fun _ _ => rfl, zero := rfl, one := rfl, coord := fun _ => rfl,
    eq := fun _ _ _ => rfl, word := fun _ => rfl, push := fun _ _ => rfl, get := fun _ _ => rfl,
    len := fun _ => rfl, isZero := fun _ => rfl, recv := fun _ _ _ => rfl, draw := fun _ => rfl,
    assertZero := fun _ _ => rfl, absorb := fun _ _ _ => rfl, absorbWord := fun _ _ _ => rfl }

/-- **The claim batch's logged challenges are its model's.** -/
theorem claimBatch_draws (env : ClaimBatchCDyn.Env F) (lim : Limbs F) (s : List F) (K : UInt64) (defer : Bool) :
    let r := ClaimBatchC.receive (H := CbH env lim) (⟨⟨s, 0, true⟩, []⟩ : Sh (ClaimBatchCDyn.St F) F) K defer
    drawsOf r.log = drawnOf env.ch r.st.d := by
  intro r
  have h := ClaimBatchCRecv.receive_hom (claimBatchGoodHom env lim) ⟨⟨⟨s, 0, true⟩, []⟩, rfl⟩ K defer
  have hr : r = (ClaimBatchC.receive (H := CbG env lim) (⟨⟨⟨s, 0, true⟩, []⟩, rfl⟩ : CbT env) K defer).1 := h.symm
  rw [hr]; exact (ClaimBatchC.receive (H := CbG env lim) (⟨⟨⟨s, 0, true⟩, []⟩, rfl⟩ : CbT env) K defer).2

end claimBatch

/-! ## The multiplier -/

section intMul

variable {F : Type} [LawfulField F]

def ImG (_ : IntMulCSound.Env F) (_ : Limbs F) : Type := F

abbrev ImT (env : IntMulCSound.Env F) : Type := {t : Sh (IntMulCSound.St F) F // Good env.ch IntMulCSound.St.d t}

noncomputable instance imGood (env : IntMulCSound.Env F) (lim : Limbs F) : IntMulC.Ops (ImG env lim) (ImT env) where
  mul := (imShadow env lim).mul
  add := (imShadow env lim).add
  sub := (imShadow env lim).sub
  zero := (imShadow env lim).zero
  one := (imShadow env lim).one
  isZero := (imShadow env lim).isZero
  frob := (imShadow env lim).frob
  gpow := (imShadow env lim).gpow
  basis := (imShadow env lim).basis
  eqIdx t := (imShadow env lim).eqIdx t.1
  word := (imShadow env lim).word
  push t h := ⟨(imShadow env lim).push t.1 h, t.2⟩
  get t i := (imShadow env lim).get t.1 i
  len t := (imShadow env lim).len t.1
  recv t tag k := ⟨(imShadow env lim).recv t.1 tag k, by
    show drawsOf (t.1.log ++ absorbVals lim _) = _
    rw [drawsOf_append, drawsOf_absorbVals, List.append_nil]; exact t.2⟩
  draw t := ⟨(imShadow env lim).draw t.1, by
    show drawsOf (t.1.log ++ [.draw _]) = drawnOf env.ch (t.1.st.d + 1)
    rw [drawsOf_append, drawnOf_succ, t.2]; rfl⟩
  assertZero t h := ⟨(imShadow env lim).assertZero t.1 h, t.2⟩

theorem intMulGoodHom (env : IntMulCSound.Env F) (lim : Limbs F) :
    IntMulCRecord.Hom (H₁ := ImG env lim) (H₂ := ImH env lim) (fun x => x) (Subtype.val (p := Good env.ch IntMulCSound.St.d)) :=
  { mul := fun _ _ => rfl, add := fun _ _ => rfl, sub := fun _ _ => rfl, zero := rfl, one := rfl,
    frob := fun _ _ => rfl, gpow := fun _ => rfl, basis := fun _ _ => rfl,
    eqIdx := fun _ _ _ _ => rfl, word := fun _ => rfl, push := fun _ _ => rfl,
    get := fun _ _ => rfl, len := fun _ => rfl, recv := fun _ _ _ => rfl, draw := fun _ => rfl,
    assertZero := fun _ _ => rfl }

/-- **The multiplier's logged challenges are its model's.** -/
theorem intMul_draws (env : IntMulCSound.Env F) (lim : Limbs F) :
    let r := IntMulC.receive (H := ImH env lim) (⟨⟨[], 0, true⟩, []⟩ : Sh (IntMulCSound.St F) F)
    drawsOf r.log = drawnOf env.ch r.st.d := by
  intro r
  have h := IntMulCRecord.receive_hom (intMulGoodHom env lim) ⟨⟨⟨[], 0, true⟩, []⟩, rfl⟩
  have hr : r = (IntMulC.receive (H := ImG env lim) (⟨⟨⟨[], 0, true⟩, []⟩, rfl⟩ : ImT env)).1 := h.symm
  rw [hr]; exact (IntMulC.receive (H := ImG env lim) (⟨⟨⟨[], 0, true⟩, []⟩, rfl⟩ : ImT env)).2

end intMul

/-! ## The runs of the flat verifier -/

section runs

variable {F : Type} [LawfulField F] (E : FlatEnv F)

/-- **A run's logged challenges are the ones it drew**, for word rows, the multiplier and the
wiring (the hash prover's waits on `ArxC`'s `receive_hom`). -/
theorem runOf_draws (k kind a b : UInt64) (hk : kind ≠ 2) :
    drawsOf (runOf E k kind a b).log = (runOf E k kind a b).ch := by
  unfold runOf
  by_cases h0 : kind = 0
  · simp only [h0, ↓reduceIte]; exact wordRows_draws _ _
  by_cases h1 : kind = 1
  · simp only [h1, ↓reduceIte]; exact intMul_draws _ _
  by_cases h3 : kind = 3
  · simp only [h3, ↓reduceIte]; exact wiring_draws _ _ _ _ _ _
  · simp [h0, h1, hk, h3, drawsOf]

/-- **A run's verdict and scratch list are the receiver's model run** at its environment. -/
theorem runOf_model (k kind a b : UInt64) :
    (kind = 0 → (runOf E k kind a b).ok = (WordRowsC.receive (H := WordRowsCDyn.Model (E.wr k.toNat))
        (⟨[], 0, true⟩ : WordRowsCDyn.St F)).ok ∧
      (runOf E k kind a b).s = (WordRowsC.receive (H := WordRowsCDyn.Model (E.wr k.toNat))
        (⟨[], 0, true⟩ : WordRowsCDyn.St F)).s) ∧
    (kind = 1 → (runOf E k kind a b).ok = (IntMulC.receive (H := IntMulCSound.Model (E.im k.toNat))
        (⟨[], 0, true⟩ : IntMulCSound.St F)).ok ∧
      (runOf E k kind a b).s = (IntMulC.receive (H := IntMulCSound.Model (E.im k.toNat))
        (⟨[], 0, true⟩ : IntMulCSound.St F)).s) ∧
    (kind = 3 → (runOf E k kind a b).ok = (WiringC.receive (H := WiringCDyn.Model (E.wi k.toNat))
        (⟨[], 0, true⟩ : WiringCDyn.St F) a b).ok ∧
      (runOf E k kind a b).s = (WiringC.receive (H := WiringCDyn.Model (E.wi k.toNat))
        (⟨[], 0, true⟩ : WiringCDyn.St F) a b).s) := by
  have h10 : (1 : UInt64) ≠ 0 := by decide
  have h30 : (3 : UInt64) ≠ 0 := by decide
  have h31 : (3 : UInt64) ≠ 1 := by decide
  have h32 : (3 : UInt64) ≠ 2 := by decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;>
    simp only [runOf, h10, h30, h31, h32, ↓reduceIte, wordRows_st, intMul_st, wiring_st] <;>
    (try exact ⟨trivial, trivial⟩)

end runs

/-! ## Acceptance, run by run -/

section accepts

variable {F : Type} [Permutation]

/-- The challenges the duplex draws at the log's draw entries, decoded, replaying from `d`. -/
def fsDraws (lim : Limbs F) : List (TOp F) → Duplex → List F
  | [], _ => []
  | .absorb w :: l, d => fsDraws lim l (Dsig.Emit.Duplex.absorb d w)
  | .draw _ :: l, d => lim.dec (drawN lim.width d).1 :: fsDraws lim l (drawN lim.width d).2

/-- Under `FsHolds`, the log's challenges are the duplex's draws. -/
theorem drawsOf_fs (lim : Limbs F) (log : List (TOp F)) (d : Duplex) (h : FsHolds lim log d) :
    drawsOf log = fsDraws lim log d := by
  induction log generalizing d with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | absorb w => exact ih _ h
    | draw v => simp only [drawsOf, fsDraws, ih _ h.2, h.1]

variable [LawfulField F] (E : FlatEnv F)

/-- The transcript before run `k`: the fresh transcript `d0` after the binding words and the runs
before `k`. -/
noncomputable def before (d0 : Duplex) (k : Nat) : Duplex :=
  fsState E.lim (bindLog E ++ ((runs E).take k).flatMap (·.log)) d0

/-- **If the flat verifier accepts, every run accepts and its challenges are the transcript's.**
For each run `k`: its receiver accepts at the model; the transcript after its counter and header
words, replayed from `before E d0 k`, draws its challenges; and (word rows, multiplier, wiring)
those are exactly the challenges its receiver's model run drew. Hypotheses: `hw`, the flat words
are ones the compiled `wordsOk` accepts (the compiled code checks it and fails otherwise); `hA`, the
flat verifier accepts. -/
theorem accepts_runs (d0 : Duplex) (hw : FlatC.wordsOk (MTk E) = true) (hA : Accepts E d0) :
    ∀ k (hk : k < (runs E).length),
      ((runs E)[k]).out.ok = true ∧
      FsHolds E.lim ((runs E)[k]).log (before E d0 k) ∧
      ∃ k' kind a b, ((runs E)[k]).out = runOf E k' kind a b ∧
        (kind ≠ 2 → ((runs E)[k]).out.ch = fsDraws E.lim ((runs E)[k]).log (before E d0 k)) := by
  intro k hk
  obtain ⟨hok, hfs⟩ := hA
  obtain ⟨-, -, h0, h1⟩ := verify_spec E hw
  -- the log before the end is the binding words and every run's log
  have hlog : ∃ tail, (FlatC.verify (T := MTk E) FlatSt.init).log =
      bindLog E ++ (runs E).flatMap (·.log) ++ tail := by
    by_cases hm : E.w 0 = 1
    · by_cases hp : pointsOk E ((runs E).flatMap (·.claims)) = true
      · exact ⟨_, (h1 hm).2 hp |>.1⟩
      · have := (h1 hm).1
        rw [this] at hok
        simp [hp] at hok
    · exact ⟨[], by rw [(h0 hm).1, List.append_nil]⟩
  have hallok : ∀ rr ∈ runs E, rr.out.ok = true := by
    by_cases hm : E.w 0 = 1
    · rw [(h1 hm).1] at hok
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      exact hok.1.1
    · rw [(h0 hm).2.1] at hok
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      exact hok.1
  obtain ⟨tail, ht⟩ := hlog
  rw [ht] at hfs
  have hsplit : (runs E).flatMap (·.log) =
      ((runs E).take k).flatMap (·.log) ++ ((runs E)[k]).log ++ ((runs E).drop (k + 1)).flatMap (·.log) := by
    conv => lhs; rw [← List.take_append_drop k (runs E)]
    rw [List.flatMap_append, List.drop_eq_getElem_cons hk, List.flatMap_cons, List.append_assoc]
  rw [hsplit] at hfs
  have hfs' : FsHolds E.lim ((runs E)[k]).log (before E d0 k) := by
    have e : bindLog E ++ (((runs E).take k).flatMap (·.log) ++ ((runs E)[k]).log ++
          ((runs E).drop (k + 1)).flatMap (·.log)) ++ tail =
        (bindLog E ++ ((runs E).take k).flatMap (·.log)) ++
          (((runs E)[k]).log ++ (((runs E).drop (k + 1)).flatMap (·.log) ++ tail)) := by
      simp only [List.append_assoc]
    rw [e, fsHolds_append] at hfs
    exact ((fsHolds_append _ _ _ _).1 hfs.2).1
  refine ⟨hallok _ (List.getElem_mem hk), hfs', ?_⟩
  simp only [runs, List.getElem_map, runK, runRes] at hfs' ⊢
  refine ⟨_, _, _, _, rfl, fun h2 => ?_⟩
  rw [← runOf_draws E _ _ _ _ h2, ← drawsOf_fs _ _ _ hfs']
  simp only [List.cons_append, drawsOf, drawsOf_append, drawsOf_map_absorb, List.nil_append]

end accepts

#assert_std_axioms drawsOf_append drawsOf_absorbVals drawsOf_map_absorb drawnOf_succ wiring_draws
  wordRows_draws claimBatch_draws intMul_draws runOf_draws runOf_model drawsOf_fs accepts_runs

end Dsig.Verifier.FlatCDraws

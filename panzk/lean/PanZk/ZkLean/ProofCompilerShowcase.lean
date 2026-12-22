import PanZk.ZkLean.ProofCompiler

/-! # `PanZk.ZkLean.ProofCompilerShowcase` — the proof compiler run on one derivation

The constructive showcase of `PanZk.ZkLean.ProofCompiler`: a Peano-addition reflection cut table
and an 812-step four-branch derivation compiled with and without it. Its theorems evaluate the
compiler on that derivation in the kernel, so they sit in this leaf module and the compiler's
own module does not wait for them. -/

namespace PanZk.ZkLean.ProofCompiler

open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl

set_option autoImplicit false

/-! ## 6. Constructive Showcase: Object-Level `Nat.rec` Reflection Cut + `>= 10x` Multi-Branch Shrink! -/

section Showcase

private def u0 : Level := .param 0
private def propS : Expr := .sort .zero
private def typeS : Expr := .sort (.succ .zero)
private def natC : Expr := .const 1 []
private def zeroC : Expr := .const 2 []
private def succC : Expr := .const 3 []

/-- `inductive Nat : Type | zero | succ (n : Nat)` (`Nat = 1, zero = 2, succ = 3, Nat.rec = 4`). -/
private def scNatBlk : IndBlock :=
  ⟨[], 0, [⟨1, typeS, [(2, natC), (3, .forallE natC natC)], 4⟩]⟩

/-- `inductive Eq.{u} (α : Sort u) (a : α) : α → Prop | refl : Eq α a a`
(`Eq = 10, Eq.refl = 11, Eq.rec = 12`). -/
private def scEqBlk : IndBlock :=
  ⟨[0], 2, [⟨10, .forallE (.sort u0) (.forallE (.bvar 0) (.forallE (.bvar 1) propS)),
    [(11, .forallE (.sort u0) (.forallE (.bvar 0)
      (Expr.mkApps (.const 10 [u0]) [.bvar 1, .bvar 0, .bvar 0])))], 12⟩]⟩

/-- `inductive And (A B : Prop) : Prop | intro (a : A) (b : B) : And A B`
(`And = 20, And.intro = 21, And.rec = 22`). -/
private def scAndBlk : IndBlock :=
  ⟨[], 2, [⟨20, .forallE propS (.forallE propS propS),
    [(21, .forallE propS (.forallE propS (.forallE (.bvar 1) (.forallE (.bvar 1)
      (Expr.mkApps (.const 20 []) [.bvar 3, .bvar 2])))))], 22⟩]⟩

/-- `def peanoAdd (a b : Nat) : Nat := Nat.rec (fun _ => Nat) a (fun _ r => Nat.succ r) b` (`id = 30`). -/
private def peanoAddTy : Expr := .forallE natC (.forallE natC natC)
private def peanoStepFn : Expr := .lam natC (.lam natC (.app succC (.bvar 0)))
private def peanoMotive : Expr := .lam natC natC
private def peanoAddVal : Expr :=
  .lam natC (.lam natC
    (Expr.mkApps (.const 4 [.succ .zero]) [peanoMotive, .bvar 1, peanoStepFn, .bvar 0]))

private def addIndChecked (env : Env) (b : IndBlock) : Env :=
  match Prover.indC env 40 b (Prover.noSteps b) with
  | some c => (checkDecl env (.induct b) (.ind c)).getD env
  | none => env

private def addDefChecked (env : Env) (n : Nat) (ty v : Expr) : Env :=
  match Prover.valueC env [] 40 ty v with
  | some c => (checkDecl env (.defn n [] ty v) (.val c)).getD env
  | none => env

/-- Verified kernel environment containing `Nat`, `Eq`, `And`, and `peanoAdd`, admitted strictly
through `checkDecl` (zero postulates!). -/
def showcaseEnv : Env :=
  let e1 := addIndChecked Env.empty scNatBlk
  let e2 := addIndChecked e1 scEqBlk
  let e3 := addIndChecked e2 scAndBlk
  addDefChecked e3 30 peanoAddTy peanoAddVal

def showcaseTCtx : TCtx := ⟨showcaseEnv, []⟩

/-- Encode `n : Nat` as `Nat.succ^n Nat.zero`. -/
def peanoTerm : Nat → Expr
  | 0 => zeroC
  | n + 1 => .app succC (peanoTerm n)

/-- Decode a closed Peano constructor term `Nat.succ^n Nat.zero` back to `Nat`. -/
def decodePeano? : Expr → Option Nat
  | .const c us => if c = 2 ∧ us = [] then some 0 else none
  | .app f e =>
    match f with
    | .const c us => if c = 3 ∧ us = [] then (decodePeano? e).map (· + 1) else none
    | _ => none
  | _ => none

theorem decodePeano_sound : ∀ (e : Expr) (n : Nat),
    decodePeano? e = some n → e = peanoTerm n
  | .const c us, n, h => by
    dsimp only [decodePeano?] at h
    split at h
    · rename_i hc; rcases hc with ⟨rfl, rfl⟩
      simp only [Option.some.injEq] at h; subst n; rfl
    · contradiction
  | .app f e, n, h => by
    dsimp only [decodePeano?] at h
    cases f with
    | const c us =>
      dsimp only at h
      split at h
      · rename_i hc; rcases hc with ⟨rfl, rfl⟩
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨m, hm, rfl⟩ := h
        exact congrArg (Expr.app succC) (decodePeano_sound e m hm)
      · contradiction
    | _ => contradiction
  | .bvar _, _, h | .fvar _, _, h | .sort _, _, h | .lam _ _, _, h
  | .forallE _ _, _, h | .letE _ _ _, _, h | .lit _, _, h | .proj _ _ _, _, h => by
    simp [decodePeano?] at h

theorem peanoTerm_bvarRange : ∀ n : Nat, (peanoTerm n).bvarRange = 0
  | 0 => rfl
  | n + 1 => by simp [peanoTerm, succC, Expr.bvarRange, peanoTerm_bvarRange n]

theorem peanoTerm_hasType : ∀ n : Nat, HasType showcaseTCtx [] (peanoTerm n) natC
  | 0 => by
    have hc : checkTy showcaseTCtx [] (.const 2 []) = some (zeroC, natC) := by decide
    exact checkTy_sound showcaseTCtx [] (.const 2 []) zeroC natC hc
  | n + 1 => by
    have hsucc : HasType showcaseTCtx [] succC (.forallE natC natC) := by
      have hc : checkTy showcaseTCtx [] (.const 3 []) = some (succC, .forallE natC natC) := by decide
      exact checkTy_sound showcaseTCtx [] (.const 3 []) succC (.forallE natC natC) hc
    exact HasType.app hsucc (peanoTerm_hasType n)

private def natRecStepTy : Expr :=
  .forallE natC (.forallE (.app (.bvar 2) (.bvar 0))
    (.app (.bvar 3) (.app succC (.bvar 1))))

private def natRecZeroRhs : Expr :=
  .lam (.forallE natC typeS)
    (.lam (.app (.bvar 0) zeroC)
      (.lam natRecStepTy (.bvar 1)))

private def natRecSuccRhs : Expr :=
  .lam (.forallE natC typeS)
    (.lam (.app (.bvar 0) zeroC)
      (.lam natRecStepTy
        (.lam natC
          (.app (.app (.bvar 1) (.bvar 0))
            (Expr.mkApps (.const 4 [.succ .zero]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])))))

/-- Object-level kernel conversion proof that `Nat.rec motive a stepFn (peanoTerm b) ≡ peanoTerm (a + b)`! -/
theorem natRec_peano_defEq (a : Nat) :
    ∀ b : Nat,
      DefEq showcaseTCtx []
        (Expr.mkApps (.const 4 [.succ .zero]) [peanoMotive, peanoTerm a, peanoStepFn, peanoTerm b])
        (peanoTerm (a + b))
  | 0 => by
    have hiota : DefEq showcaseTCtx []
        (Expr.mkApps (.const 4 [.succ .zero]) [peanoMotive, peanoTerm a, peanoStepFn, zeroC])
        (Expr.mkApps natRecZeroRhs [peanoMotive, peanoTerm a, peanoStepFn]) :=
      applyRedStep_sound showcaseTCtx [] .headIota _ _ rfl
    let mid1 := Expr.inst1
      (.lam (.app (.bvar 0) zeroC) (.lam natRecStepTy (.bvar 1)))
      peanoMotive
    have hb1 : DefEq showcaseTCtx []
        (Expr.mkApps natRecZeroRhs [peanoMotive, peanoTerm a, peanoStepFn])
        (.app (.app mid1 (peanoTerm a)) peanoStepFn) :=
      DefEq.congApp (DefEq.congApp DefEq.beta DefEq.refl) DefEq.refl
    have haClosed : Expr.liftLoose 0 1 (peanoTerm a) = peanoTerm a :=
      Expr.liftLoose_of_range_le (peanoTerm a) 0 1 (by rw [peanoTerm_bvarRange]; omega)
    have haInst : Expr.inst1 (peanoTerm a) peanoStepFn = peanoTerm a :=
      Expr.instAt_of_range_le (peanoTerm a) 0 peanoStepFn (by rw [peanoTerm_bvarRange]; omega)
    let mid1Dom := Expr.instAt 0 peanoMotive (.app (.bvar 0) zeroC)
    let mid1Step := Expr.instAt 1 peanoMotive natRecStepTy
    have hmid1 : mid1 = .lam mid1Dom (.lam mid1Step (.bvar 1)) := rfl
    have hb2 : DefEq showcaseTCtx []
        (.app (.app mid1 (peanoTerm a)) peanoStepFn)
        (.app (.lam (Expr.instAt 0 (peanoTerm a) mid1Step) (peanoTerm a)) peanoStepFn) := by
      rw [hmid1]
      have hinst : Expr.inst1 (.lam mid1Step (.bvar 1)) (peanoTerm a) =
          .lam (Expr.instAt 0 (peanoTerm a) mid1Step) (peanoTerm a) := by
        simp [Expr.inst1, Expr.instAt, haClosed]
      rw [← hinst]
      exact DefEq.congApp DefEq.beta DefEq.refl
    have hb3 : DefEq showcaseTCtx []
        (.app (.lam (Expr.instAt 0 (peanoTerm a) mid1Step) (peanoTerm a)) peanoStepFn)
        (peanoTerm a) := by
      have hbeta : DefEq showcaseTCtx []
          (.app (.lam (Expr.instAt 0 (peanoTerm a) mid1Step) (peanoTerm a)) peanoStepFn)
          (Expr.inst1 (peanoTerm a) peanoStepFn) := DefEq.beta
      rwa [haInst] at hbeta
    simpa [peanoTerm] using hiota.trans (hb1.trans (hb2.trans hb3))
  | b + 1 => by
    have hiota : DefEq showcaseTCtx []
        (Expr.mkApps (.const 4 [.succ .zero])
          [peanoMotive, peanoTerm a, peanoStepFn, Expr.mkApps succC [peanoTerm b]])
        (Expr.mkApps natRecSuccRhs [peanoMotive, peanoTerm a, peanoStepFn, peanoTerm b]) :=
      applyRedStep_sound showcaseTCtx [] .headIota _ _ rfl
    have ha2 : Expr.liftLoose 0 2 (peanoTerm a) = peanoTerm a :=
      Expr.liftLoose_of_range_le _ 0 2 (by rw [peanoTerm_bvarRange]; omega)
    have haInst1 : ∀ v, Expr.instAt 1 v (peanoTerm a) = peanoTerm a :=
      fun v => Expr.instAt_of_range_le _ 1 v (by rw [peanoTerm_bvarRange]; omega)
    have haInst0 : ∀ v, Expr.instAt 0 v (peanoTerm a) = peanoTerm a :=
      fun v => Expr.instAt_of_range_le _ 0 v (by rw [peanoTerm_bvarRange]; omega)
    have hb0 : Expr.liftLoose 0 0 (peanoTerm b) = peanoTerm b :=
      Expr.liftLoose_of_range_le _ 0 0 (by rw [peanoTerm_bvarRange]; omega)
    let d1 := Expr.instAt 0 peanoMotive (.app (.bvar 0) zeroC)
    let st1 := Expr.instAt 1 peanoMotive natRecStepTy
    let r1 : Expr := .lam d1 (.lam st1
      (.lam natC (.app (.app (.bvar 1) (.bvar 0))
        (Expr.mkApps (.const 4 [.succ .zero]) [peanoMotive, .bvar 2, .bvar 1, .bvar 0]))))
    have hr1 : Expr.inst1
        (.lam (.app (.bvar 0) zeroC) (.lam natRecStepTy
          (.lam natC (.app (.app (.bvar 1) (.bvar 0))
            (Expr.mkApps (.const 4 [.succ .zero]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])))))
        peanoMotive = r1 := rfl
    let st2 := Expr.instAt 0 (peanoTerm a) st1
    let r2 : Expr := .lam st2
      (.lam natC (.app (.app (.bvar 1) (.bvar 0))
        (Expr.mkApps (.const 4 [.succ .zero]) [peanoMotive, peanoTerm a, .bvar 1, .bvar 0])))
    have hr2 : Expr.inst1
        (.lam st1 (.lam natC (.app (.app (.bvar 1) (.bvar 0))
          (Expr.mkApps (.const 4 [.succ .zero]) [peanoMotive, .bvar 2, .bvar 1, .bvar 0]))))
        (peanoTerm a) = r2 := by
      simp [r2, st2, Expr.inst1, Expr.instAt, Expr.mkApps, natC, peanoMotive, ha2]
    let r3 : Expr := .lam natC (.app (.app peanoStepFn (.bvar 0))
      (Expr.mkApps (.const 4 [.succ .zero]) [peanoMotive, peanoTerm a, peanoStepFn, .bvar 0]))
    have hr3 : Expr.inst1
        (.lam natC (.app (.app (.bvar 1) (.bvar 0))
          (Expr.mkApps (.const 4 [.succ .zero]) [peanoMotive, peanoTerm a, .bvar 1, .bvar 0])))
        peanoStepFn = r3 := by
      simp [r3, Expr.inst1, Expr.instAt, Expr.mkApps, Expr.liftLoose,
        natC, peanoMotive, peanoStepFn, succC, haInst1]
    let recCall := Expr.mkApps (.const 4 [.succ .zero])
      [peanoMotive, peanoTerm a, peanoStepFn, peanoTerm b]
    have hr4 : Expr.inst1
        (.app (.app peanoStepFn (.bvar 0))
          (Expr.mkApps (.const 4 [.succ .zero]) [peanoMotive, peanoTerm a, peanoStepFn, .bvar 0]))
        (peanoTerm b) = .app (.app peanoStepFn (peanoTerm b)) recCall := by
      simp [recCall, Expr.inst1, Expr.instAt, Expr.mkApps,
        natC, peanoMotive, peanoStepFn, succC, haInst0, hb0]
    have s1 : DefEq showcaseTCtx []
        (Expr.mkApps natRecSuccRhs [peanoMotive, peanoTerm a, peanoStepFn, peanoTerm b])
        (.app (.app (.app r1 (peanoTerm a)) peanoStepFn) (peanoTerm b)) := by
      rw [← hr1]
      exact DefEq.congApp (DefEq.congApp (DefEq.congApp DefEq.beta DefEq.refl) DefEq.refl) DefEq.refl
    have s2 : DefEq showcaseTCtx []
        (.app (.app (.app r1 (peanoTerm a)) peanoStepFn) (peanoTerm b))
        (.app (.app r2 peanoStepFn) (peanoTerm b)) := by
      dsimp only [r1]; rw [← hr2]
      exact DefEq.congApp (DefEq.congApp DefEq.beta DefEq.refl) DefEq.refl
    have s3 : DefEq showcaseTCtx []
        (.app (.app r2 peanoStepFn) (peanoTerm b))
        (.app r3 (peanoTerm b)) := by
      dsimp only [r2]; rw [← hr3]
      exact DefEq.congApp DefEq.beta DefEq.refl
    have s4 : DefEq showcaseTCtx []
        (.app r3 (peanoTerm b))
        (.app (.app peanoStepFn (peanoTerm b)) recCall) := by
      dsimp only [r3]; rw [← hr4]
      exact DefEq.beta
    have hstep1 : DefEq showcaseTCtx []
        (.app (.app peanoStepFn (peanoTerm b)) recCall)
        (.app (.lam natC (.app succC (.bvar 0))) recCall) := by
      have hbeta : DefEq showcaseTCtx []
          (.app (.lam natC (.lam natC (.app succC (.bvar 0)))) (peanoTerm b))
          (Expr.inst1 (.lam natC (.app succC (.bvar 0))) (peanoTerm b)) := DefEq.beta
      have hinst : Expr.inst1 (.lam natC (.app succC (.bvar 0))) (peanoTerm b) =
          .lam natC (.app succC (.bvar 0)) := rfl
      rw [hinst] at hbeta
      exact DefEq.congApp hbeta DefEq.refl
    have hrecRange : ∀ e : Expr, e.bvarRange = 0 →
        Expr.inst1 (.app succC (.bvar 0)) e = .app succC e := by
      intro e he
      simp [Expr.inst1, Expr.instAt, succC, Expr.liftLoose_of_range_le e 0 0 (by omega)]
    have hstep2 : DefEq showcaseTCtx []
        (.app (.lam natC (.app succC (.bvar 0))) recCall)
        (.app succC (peanoTerm (a + b))) := by
      have hsub := DefEq.congApp (DefEq.refl (e := .lam natC (.app succC (.bvar 0))))
        (natRec_peano_defEq a b)
      have hb' : DefEq showcaseTCtx []
          (.app (.lam natC (.app succC (.bvar 0))) (peanoTerm (a + b)))
          (.app succC (peanoTerm (a + b))) := by
        rw [← hrecRange (peanoTerm (a + b)) (peanoTerm_bvarRange (a + b))]
        exact DefEq.beta
      exact hsub.trans hb'
    have hGoal : Expr.mkApps (.const 4 [.succ .zero])
        [peanoMotive, peanoTerm a, peanoStepFn, peanoTerm (b + 1)] =
        Expr.mkApps (.const 4 [.succ .zero])
          [peanoMotive, peanoTerm a, peanoStepFn, Expr.mkApps succC [peanoTerm b]] := rfl
    rw [hGoal, show a + (b + 1) = (a + b) + 1 by omega]
    exact hiota.trans (s1.trans (s2.trans (s3.trans (s4.trans (hstep1.trans hstep2)))))

theorem peanoAdd_defEq (a b : Nat) :
    DefEq showcaseTCtx []
      (Expr.mkApps (.const 30 []) [peanoTerm a, peanoTerm b])
      (peanoTerm (a + b)) := by
  have hdelta : DefEq showcaseTCtx [] (.const 30 []) peanoAddVal :=
    applyRedStep_sound showcaseTCtx [] .headDelta _ _ rfl
  have happ0 : DefEq showcaseTCtx []
      (.app (.app (.const 30 []) (peanoTerm a)) (peanoTerm b))
      (.app (.app peanoAddVal (peanoTerm a)) (peanoTerm b)) :=
    DefEq.congApp (DefEq.congApp hdelta DefEq.refl) DefEq.refl
  have ha1 : Expr.liftLoose 0 1 (peanoTerm a) = peanoTerm a :=
    Expr.liftLoose_of_range_le _ 0 1 (by rw [peanoTerm_bvarRange]; omega)
  have ha0 : Expr.instAt 0 (peanoTerm b) (peanoTerm a) = peanoTerm a :=
    Expr.instAt_of_range_le _ 0 _ (by rw [peanoTerm_bvarRange]; omega)
  have hb0 : Expr.liftLoose 0 0 (peanoTerm b) = peanoTerm b :=
    Expr.liftLoose_of_range_le _ 0 0 (by rw [peanoTerm_bvarRange]; omega)
  have hbeta1 : DefEq showcaseTCtx []
      (.app (.app peanoAddVal (peanoTerm a)) (peanoTerm b))
      (.app (.lam natC (Expr.mkApps (.const 4 [.succ .zero])
        [peanoMotive, peanoTerm a, peanoStepFn, .bvar 0])) (peanoTerm b)) := by
    have hinst : Expr.inst1
        (.lam natC (Expr.mkApps (.const 4 [.succ .zero])
          [peanoMotive, .bvar 1, peanoStepFn, .bvar 0])) (peanoTerm a) =
        .lam natC (Expr.mkApps (.const 4 [.succ .zero])
          [peanoMotive, peanoTerm a, peanoStepFn, .bvar 0]) := by
      simp [Expr.inst1, Expr.instAt, Expr.mkApps, natC, peanoMotive, peanoStepFn, succC, ha1]
    rw [← hinst]
    exact DefEq.congApp DefEq.beta DefEq.refl
  have hbeta2 : DefEq showcaseTCtx []
      (.app (.lam natC (Expr.mkApps (.const 4 [.succ .zero])
        [peanoMotive, peanoTerm a, peanoStepFn, .bvar 0])) (peanoTerm b))
      (Expr.mkApps (.const 4 [.succ .zero])
        [peanoMotive, peanoTerm a, peanoStepFn, peanoTerm b]) := by
    have hinst : Expr.inst1
        (Expr.mkApps (.const 4 [.succ .zero])
          [peanoMotive, peanoTerm a, peanoStepFn, .bvar 0]) (peanoTerm b) =
        Expr.mkApps (.const 4 [.succ .zero])
          [peanoMotive, peanoTerm a, peanoStepFn, peanoTerm b] := by
      simp [Expr.inst1, Expr.instAt, Expr.mkApps, natC, peanoMotive, peanoStepFn, succC, ha0, hb0]
    rw [← hinst]
    exact DefEq.beta
  exact happ0.trans (hbeta1.trans (hbeta2.trans (natRec_peano_defEq a b)))

/-- Fast boolean checker for `Eq Nat (peanoAdd (peanoTerm a) (peanoTerm b)) (peanoTerm c)`. -/
def parsePeanoAddEq? : Expr → Option (Nat × Nat × Nat)
  | .app (.app (.app (.const 10 [.succ .zero]) (.const 1 []))
      (.app (.app (.const 30 []) ea) eb)) ec => do
    let a ← decodePeano? ea
    let b ← decodePeano? eb
    let c ← decodePeano? ec
    pure (a, b, c)
  | _ => none

def peanoAddFastCheck (Q : Expr) (cert : Nat) : Bool :=
  match parsePeanoAddEq? Q with
  | some (a, b, c) => decide (cert = c ∧ a + b = c)
  | none => false

def peanoAddExtractCert? (Q : Expr) : Option Nat :=
  match parsePeanoAddEq? Q with
  | some (a, b, c) => if a + b = c then some c else none
  | none => none

/-- **Constructive Object-Level Reflection Theorem (`peanoAdd_reflectionCutTable`):**
Proves with zero extra postulates that every `Q` passing `peanoAddFastCheck Q cert = true` has a
genuine `PanZk.ZkLean.HasType` proof in `showcaseTCtx`! -/
def peanoAdd_reflectionCutTable : ReflectionCutTable showcaseTCtx where
  fastCheck := peanoAddFastCheck
  extractCert? := peanoAddExtractCert?
  hSound Q cert h := by
    unfold peanoAddFastCheck at h
    cases hp : parsePeanoAddEq? Q with
    | none => rw [hp] at h; contradiction
    | some abc =>
      rw [hp] at h
      rcases abc with ⟨a, b, c⟩
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
      unfold parsePeanoAddEq? at hp
      split at hp <;> (try contradiction)
      rename_i ea eb ec
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Pure.pure,
        Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨a', ha', b', hb', c', hc', rfl, rfl, heqc⟩ := hp
      have haEq := decodePeano_sound ea a' ha'
      have hbEq := decodePeano_sound eb b' hb'
      have hcEq := decodePeano_sound ec c' hc'
      subst haEq hbEq hcEq heqc
      -- Build `@Eq.refl.{1} Nat (peanoTerm (a' + b')) : Eq.{1} Nat (peanoTerm (a' + b')) (peanoTerm (a' + b'))`
      have hreflConst : HasType showcaseTCtx [] (.const 11 [.succ .zero])
          (.forallE typeS (.forallE (.bvar 0)
            (Expr.mkApps (.const 10 [.succ .zero]) [.bvar 1, .bvar 0, .bvar 0]))) := by
        have hc : checkTy showcaseTCtx [] (.const 11 [.succ .zero]) =
            some (.const 11 [.succ .zero],
              .forallE typeS (.forallE (.bvar 0)
                (Expr.mkApps (.const 10 [.succ .zero]) [.bvar 1, .bvar 0, .bvar 0]))) := by decide
        exact checkTy_sound showcaseTCtx [] _ _ _ hc
      have hNatTy : HasType showcaseTCtx [] natC typeS := by
        have hc : checkTy showcaseTCtx [] (.const 1 []) = some (natC, typeS) := by decide
        exact checkTy_sound showcaseTCtx [] _ _ _ hc
      have h1 := HasType.app hreflConst hNatTy
      have h1' : HasType showcaseTCtx [] (.app (.const 11 [.succ .zero]) natC)
          (.forallE natC (Expr.mkApps (.const 10 [.succ .zero]) [natC, .bvar 0, .bvar 0])) := by
        simpa [Expr.inst1, Expr.instAt, Expr.mkApps, Expr.liftLoose, natC] using h1
      have h2 := HasType.app h1' (peanoTerm_hasType (a' + b'))
      have hcRange : Expr.liftLoose 0 0 (peanoTerm (a' + b')) = peanoTerm (a' + b') :=
        Expr.liftLoose_of_range_le _ 0 0 (by rw [peanoTerm_bvarRange]; omega)
      have h2' : HasType showcaseTCtx []
          (Expr.mkApps (.const 11 [.succ .zero]) [natC, peanoTerm (a' + b')])
          (Expr.mkApps (.const 10 [.succ .zero])
            [natC, peanoTerm (a' + b'), peanoTerm (a' + b')]) := by
        simpa [Expr.inst1, Expr.instAt, Expr.mkApps, natC, hcRange] using h2
      have hEqConv : DefEq showcaseTCtx []
          (Expr.mkApps (.const 10 [.succ .zero])
            [natC, peanoTerm (a' + b'), peanoTerm (a' + b')])
          (Expr.mkApps (.const 10 [.succ .zero])
            [natC, Expr.mkApps (.const 30 []) [peanoTerm a', peanoTerm b'],
             peanoTerm (a' + b')]) :=
        DefEq.congApp (DefEq.congApp DefEq.refl (DefEq.symm (peanoAdd_defEq a' b'))) DefEq.refl
      exact ⟨Expr.mkApps (.const 11 [.succ .zero]) [natC, peanoTerm (a' + b')],
        HasType.conv h2' hEqConv⟩

/-- Showcase arithmetic proposition `Q := (peanoAdd 5 5 = 10)` (`HasType showcaseTCtx [] Q Prop`). -/
def showcaseArithProp : Expr :=
  Expr.mkApps (.const 10 [.succ .zero])
    [natC, Expr.mkApps (.const 30 []) [peanoTerm 5, peanoTerm 5], peanoTerm 10]

def mkAndProp (A B : Expr) : Expr := Expr.mkApps (.const 20 []) [A, B]
def mkAndIntro (A B pa pb : Expr) : Expr := Expr.mkApps (.const 21 []) [A, B, pa, pb]

/-- 4-branch conjunction goal `And (And Q Q) (And Q Q)` (`Q := peanoAdd 5 5 = 10`). -/
def showcaseMultiBranchGoal : Expr :=
  mkAndProp (mkAndProp showcaseArithProp showcaseArithProp)
    (mkAndProp showcaseArithProp showcaseArithProp)

/-- Realistic elaborator-generated proof of `showcaseMultiBranchGoal` containing:
- dead and linear `let`-bindings,
- identity `β`-redex wrappers `(fun h : Q => h)`,
- curried polymorphic `And.intro` & `Eq.refl` spines with explicit `Prop` / `Type` parameters,
- 4 duplicated multi-step Peano `Nat.rec` derivations of `Q : Prop` across the 4 branches! -/
def showcaseRawProof : Expr :=
  let rawRefl : Expr := Expr.mkApps (.const 11 [.succ .zero]) [natC, peanoTerm 10]
  let idWrap (e : Expr) : Expr := .app (.lam showcaseArithProp (.bvar 0)) e
  let branch1 : Expr :=
    .letE showcaseArithProp rawRefl (idWrap (.bvar 0))
  let branch2 : Expr := idWrap (idWrap rawRefl)
  let branch3 : Expr :=
    .letE natC (peanoTerm 5) rawRefl -- dead elaborator `let`
  let branch4 : Expr := idWrap rawRefl
  let leftPair  : Expr := mkAndIntro showcaseArithProp showcaseArithProp branch1 branch2
  let rightPair : Expr := mkAndIntro showcaseArithProp showcaseArithProp branch3 branch4
  mkAndIntro (mkAndProp showcaseArithProp showcaseArithProp)
    (mkAndProp showcaseArithProp showcaseArithProp) leftPair rightPair

def showcaseRawCert : TyCert :=
  match Prover.inferL showcaseEnv [] false 50 [] showcaseRawProof with
  | some cval =>
    match checkTy showcaseTCtx [] cval with
    | some (_, V) =>
      match Prover.defeqC showcaseEnv 50 [] V showcaseMultiBranchGoal with
      | some cc => .conv cval (.trans (.refl V) cc)
      | none => cval
    | none => cval
  | none => .lit 0

-- Quotation supplies only data. The two equality proofs check inference
-- and scaffolding elimination once each, then replay and lowering can use
-- shared constructor terms. Keep the large reductions sequential.
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 350000

deriving instance Lean.ToExpr for Level
deriving instance Lean.ToExpr for Lit
deriving instance Lean.ToExpr for Expr
deriving instance Lean.ToExpr for ConvCert, TyCert

private def rawLiteral : TyCert := by_elab return Lean.toExpr showcaseRawCert
private def trimmedLiteral : TyCert := by_elab
  return Lean.toExpr (elimScaffolding showcaseTCtx [] showcaseRawCert)

-- Feed a closed reflexivity proof to the kernel once, without first
-- normalizing both terms in the elaborator as well.
local elab "check_cert" : tactic =>
  Lean.Elab.Tactic.closeMainGoalUsing `check_cert fun target _ => do
    let some (_, _, rhs) := target.eq? | throwError "expected equality"
    let proof ← Lean.Meta.mkEqRefl rhs
    return Lean.mkConst (← Lean.Meta.mkAuxLemma [] target proof)

private theorem raw_eq_literal : showcaseRawCert = rawLiteral := by check_cert
private theorem elim_eq_literal : elimScaffolding showcaseTCtx [] rawLiteral = trimmedLiteral := by
  check_cert

theorem showcase_raw_valid :
    checkTy showcaseTCtx [] showcaseRawCert = some (showcaseRawProof, showcaseMultiBranchGoal) := by
  simp only [raw_eq_literal]
  decide +kernel

/-- Pure CIC 3-pass compiled certificate (Passes 1 + 2 + 3 ONLY, `ReflectionCutTable.empty`). -/
def showcaseCompiledPureCic : CompiledCert :=
  compileTyCert showcaseTCtx showcaseRawCert showcaseMultiBranchGoal

/-- Full 4-pass compiled certificate (Passes 1 + 2 + 3 + Pass 4 `peanoAdd_reflectionCutTable`). -/
def showcaseCompiledFull4Pass : CompiledCert :=
  compileTyCertWith showcaseTCtx peanoAdd_reflectionCutTable showcaseRawCert showcaseMultiBranchGoal

private def tally (ns : List CompiledNode) :=
  ns.foldl (fun acc n => acc + compiledNodeCost n) 0

private theorem tally_add (ns : List CompiledNode) (n : CompiledNode) :
    tally (ns ++ [n]) = tally ns + n.rule.cost := by
  unfold tally; rw [List.foldl_append]; rfl

-- Each application in the baseline pays for its explicit spine argument
-- as well as the source rule and its conversions. In particular the
-- structural certificate cost is a lower bound, even with a nonempty DAG.
private theorem lowerBound (env : TCtx) (c : TyCert) :
    ∀ (Γ : LCtx) (acc : List CompiledNode) (result : List CompiledNode × Nat),
      lowerBaselineDag env Γ c acc = some result →
      tally acc + tyCertCost c ≤ tally result.1 := by
  induction c using TyCert.rec (motive_1 := fun _ => True) <;> try trivial
  all_goals
    intro Γ acc res h
    simp only [lowerBaselineDag, Option.bind_eq_bind, Option.bind] at h
    repeat' first | contradiction | (split at h <;> try dsimp only at h)
    obtain rfl := Option.some.inj h
    simp only [tally_add, tyCertCost, CompiledRule.cost, SpineCert.cost, SortJoinCert.cost,
      SpineArg.cost, GuidedJoinCert.cost, List.foldl_cons, List.foldl_nil, List.isEmpty,
      Bool.and_self, ↓reduceIte]
    grind only

private theorem rawBound (env : TCtx) (c : TyCert) (pf T : Expr)
    (hc : checkTy env [] c = some (pf, T)) :
    tyCertCost c ≤ compiledCertCost (rawBaselineCert env c) := by
  obtain ⟨steps, i, _, hl, _⟩ := lowerBaselineDag_complete env (.empty env) c [] pf T [] [] hc rfl
  unfold rawBaselineCert
  rw [hl]
  change tyCertCost c ≤ tally steps
  simpa only [show tally [] = 0 from rfl, Nat.zero_add] using lowerBound env c [] [] _ hl

-- Test just the proposed optimized DAG. Neither baseline needs to be
-- materialized: every baseline node pays at least its source cost.
private def candidateOK (env : TCtx) (cuts : ReflectionCutTable env) (c : TyCert)
    (T : Expr) (factor limit : Nat) : Bool :=
  match lowerOptimizedDag env cuts (tyCertCost c + 4) [] c [] with
  | none => false
  | some (steps, root) =>
    let D := quotientPropDagWith env cuts [] ⟨steps, root⟩ T
    ChecksCompiledCertWith env cuts [] D T && decide (D.steps.length ≤ limit) &&
      decide (factor * compiledCertCost D ≤ tyCertCost c)

-- The optimizer compares its candidate against either the original or
-- the trimmed baseline. Both dominate the trimmed certificate cost.
-- Name the output explicitly so applying the lemma never compares two
-- concrete compiler calls underneath Nat multiplication.
private theorem compile_bounds (env : TCtx) (cuts : ReflectionCutTable env)
    (c : TyCert) (pf T : Expr) (out : CompiledCert)
    (hout : out = compileTyCertWith env cuts c T)
    (factor limit : Nat) (hf : 1 ≤ factor)
    (hc : checkTy env [] c = some (pf, T))
    (ok : candidateOK env cuts (elimScaffolding env [] c) T factor limit = true) :
    ChecksCompiledCertWith env cuts [] out T = true ∧ out.steps.length ≤ limit ∧
    factor * compiledCertCost out ≤ compiledCertCost (rawBaselineCert env c) := by
  subst out
  refine ⟨compileTyCertWith_complete env cuts c pf T hc, ?_⟩
  let c' := elimScaffolding env [] c
  obtain ⟨pf', hc', _⟩ := elimScaffolding_preserves_typing env [] c pf T hc
  have hraw : tyCertCost c' ≤ compiledCertCost (rawBaselineCert env c) :=
    Nat.le_trans (elimScaffolding_cost_nonincreasing env [] c) (rawBound env c pf T hc)
  have helim := rawBound env c' pf' T hc'
  let best := if compiledCertCost (rawBaselineCert env c') ≤ compiledCertCost (rawBaselineCert env c) &&
      ChecksCompiledCertWith env cuts [] (rawBaselineCert env c') T then rawBaselineCert env c'
    else rawBaselineCert env c
  have hbest : tyCertCost c' ≤ compiledCertCost best := by unfold best; split <;> assumption
  unfold candidateOK at ok
  split at ok
  · contradiction
  · rename_i steps root hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    let D := quotientPropDagWith env cuts [] ⟨steps, root⟩ T
    have hle : compiledCertCost D ≤ compiledCertCost best :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ hf) (Nat.le_trans ok.2 hbest)
    have heq : compileBeforeExact env cuts c T = D := by
      unfold compileBeforeExact
      dsimp only
      rw [hl]
      apply ite_eq_left
      rw [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hle, ok.1.1⟩
    unfold compileTyCertWith
    rw [heq]
    have hb := shareExact_bounds env cuts D
    exact ⟨Nat.le_trans hb.2 ok.1.2,
      Nat.le_trans (Nat.mul_le_mul_left factor hb.1) (Nat.le_trans ok.2 hraw)⟩

private theorem pureOk : candidateOK showcaseTCtx (.empty showcaseTCtx)
    trimmedLiteral showcaseMultiBranchGoal 4 (tyCertCost trimmedLiteral) = true := by
  decide +kernel

private theorem fullOk : candidateOK showcaseTCtx peanoAdd_reflectionCutTable
    trimmedLiteral showcaseMultiBranchGoal 10 6 = true := by decide +kernel

/-- **Constructive Showcase Theorem #1 (`showcase_pure_cic_shrink_ge_4x`):**
Even WITHOUT `CertCut` reflection (`ReflectionCutTable.empty`), Passes 1 + 2 + 3 (`elimScaffolding` +
`quotientPropDag` + Necula `LF_i` `SpineCert` + `GuidedJoinCert`) shrink the 812-step (`cost = 2897`)
multi-branch derivation by at least a factor of four and
pass `ChecksCompiledCert`! -/
theorem showcase_pure_cic_shrink_ge_4x :
    ChecksCompiledCert showcaseTCtx [] showcaseCompiledPureCic showcaseMultiBranchGoal = true ∧
    4 * compiledCertCost showcaseCompiledPureCic ≤
      compiledCertCost (rawBaselineCert showcaseTCtx showcaseRawCert) := by
  have ok : candidateOK showcaseTCtx (.empty showcaseTCtx)
      (elimScaffolding showcaseTCtx [] showcaseRawCert) showcaseMultiBranchGoal
      4 (tyCertCost trimmedLiteral) = true := by
    simp only [raw_eq_literal, elim_eq_literal]
    exact pureOk
  have h := compile_bounds showcaseTCtx (.empty showcaseTCtx) showcaseRawCert
    showcaseRawProof showcaseMultiBranchGoal showcaseCompiledPureCic rfl
    4 (tyCertCost trimmedLiteral) (by decide) showcase_raw_valid ok
  exact ⟨h.1, h.2.2⟩

/-- With the Peano reflection cut the compiler checks the four-branch
derivation and returns at most six steps, with at least tenfold savings
relative to the unoptimized DAG. -/
theorem showcase_full_4pass_shrink_ge_10x :
    ChecksCompiledCertWith showcaseTCtx peanoAdd_reflectionCutTable []
      showcaseCompiledFull4Pass showcaseMultiBranchGoal = true ∧
    showcaseCompiledFull4Pass.steps.length ≤ 6 ∧
    10 * compiledCertCost showcaseCompiledFull4Pass ≤
      compiledCertCost (rawBaselineCert showcaseTCtx showcaseRawCert) := by
  refine compile_bounds showcaseTCtx peanoAdd_reflectionCutTable showcaseRawCert
    showcaseRawProof showcaseMultiBranchGoal showcaseCompiledFull4Pass rfl
    10 6 (by decide) showcase_raw_valid ?_
  simp only [raw_eq_literal, elim_eq_literal]
  exact fullOk

end Showcase

end PanZk.ZkLean.ProofCompiler

#assert_std_axioms
  PanZk.ZkLean.ProofCompiler.peanoAdd_reflectionCutTable
  PanZk.ZkLean.ProofCompiler.showcase_raw_valid
  PanZk.ZkLean.ProofCompiler.showcase_pure_cic_shrink_ge_4x
  PanZk.ZkLean.ProofCompiler.showcase_full_4pass_shrink_ge_10x

import PanZk.ZkLean.ProofCompiler

/-! # `PanZk.ZkLean.ProofCompilerShowcase` — the proof compiler run on one derivation

A reflection cut table for sums of Peano numerals (`peanoAdd_reflectionCutTable`: every equation
its arithmetic check accepts has a proof in the kernel judgement), and a proof with four branches
compiled with and without it. The theorems evaluate the compiler in the kernel, so they sit in this
leaf module. -/

namespace PanZk.ZkLean.ProofCompiler

open PanZk.ZkLean

set_option autoImplicit false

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

/-- `Nat`, `Eq`, `And` and `peanoAdd`, each admitted by `checkDecl`. -/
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
    have hc : checkTy showcaseTCtx [] (.const 2 []) = some (zeroC, natC) := by decide +kernel
    exact checkTy_sound showcaseTCtx [] (.const 2 []) zeroC natC hc
  | n + 1 => by
    have hsucc : HasType showcaseTCtx [] succC (.forallE natC natC) := by
      have hc : checkTy showcaseTCtx [] (.const 3 []) = some (succC, .forallE natC natC) := by decide +kernel
      exact checkTy_sound showcaseTCtx [] (.const 3 []) succC (.forallE natC natC) hc
    exact HasType.app hsucc (peanoTerm_hasType n)

/-! ## Peano addition in the kernel judgement -/

/-- Equal functions are equal at an argument. -/
private theorem defEq_at {A b b' B a : Expr}
    (h : DefEq showcaseTCtx [] (.lam A b) (.lam A b') (.forallE A B))
    (ha : HasType showcaseTCtx [] a A) :
    DefEq showcaseTCtx [] (Expr.inst1 b a) (Expr.inst1 b' a) (Expr.inst1 B a) :=
  .trans (.symm (.beta h.left ha)) (.trans (.congApp h (.refl ha)) (.beta h.right ha))

/-- `Nat.rec (fun _ => Nat) a (fun _ r => succ r) b`. -/
private def recAdd (a b : Expr) : Expr :=
  Expr.mkApps (.const 4 [.succ .zero]) [peanoMotive, a, peanoStepFn, b]

/-- The checker accepts the equation `a ≡ b : A` with the certificates search finds. -/
private def equated (a b A : Expr) : Bool :=
  ((do
    let c ← Prover.equate showcaseEnv [] 40 [] a b
    let (_, _, A') ← checkConv showcaseTCtx [] c
    let cA ← Prover.equate showcaseEnv [] 40 [] A' A
    checkConv showcaseTCtx [] (.convType c cA)) : Option _) == some (a, b, A)

private theorem equated_sound {a b A : Expr} (h : equated a b A = true) :
    DefEq showcaseTCtx [] a b A := by
  simp only [equated, beq_iff_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, hc⟩ := h
  exact checkConv_sound _ _ _ _ _ _ hc

private theorem recAdd_zero_open :
    DefEq showcaseTCtx [] (.lam natC (recAdd (.bvar 0) zeroC)) (.lam natC (.bvar 0))
      (.forallE natC natC) := equated_sound (by decide +kernel)

private theorem recAdd_succ_open :
    DefEq showcaseTCtx [] (.lam natC (.lam natC (recAdd (.bvar 1) (.app succC (.bvar 0)))))
      (.lam natC (.lam natC (.app succC (recAdd (.bvar 1) (.bvar 0)))))
      (.forallE natC (.forallE natC natC)) := equated_sound (by decide +kernel)

private theorem peanoAdd_open :
    DefEq showcaseTCtx [] (.lam natC (.lam natC (Expr.mkApps (.const 30 []) [.bvar 1, .bvar 0])))
      (.lam natC (.lam natC (recAdd (.bvar 1) (.bvar 0))))
      (.forallE natC (.forallE natC natC)) := equated_sound (by decide +kernel)

private theorem succ_hasType : HasType showcaseTCtx [] succC (.forallE natC natC) :=
  checkTy_sound _ _ (.const 3 []) _ _ (by decide +kernel)

private theorem liftLoose_peano (c d n : Nat) : Expr.liftLoose c d (peanoTerm n) = peanoTerm n :=
  Expr.liftLoose_of_range_le _ c d (by rw [peanoTerm_bvarRange]; omega)

private theorem instAt_peano (d n : Nat) (v : Expr) : Expr.instAt d v (peanoTerm n) = peanoTerm n :=
  Expr.instAt_of_range_le _ d v (by rw [peanoTerm_bvarRange]; omega)

/-- `Nat.rec _ a _ b` computes to `a + b`. -/
theorem natRec_peano_defEq (a : Nat) : ∀ b : Nat,
    DefEq showcaseTCtx []
      (Expr.mkApps (.const 4 [.succ .zero]) [peanoMotive, peanoTerm a, peanoStepFn, peanoTerm b])
      (peanoTerm (a + b)) natC
  | 0 => by
    have h := defEq_at recAdd_zero_open (peanoTerm_hasType a)
    simpa [Expr.inst1, Expr.instAt, Expr.mkApps, Expr.liftLoose, recAdd, natC, zeroC, succC,
      peanoMotive, peanoStepFn, peanoTerm, liftLoose_peano] using h
  | b + 1 => by
    have h := defEq_at (defEq_at recAdd_succ_open (peanoTerm_hasType a)) (peanoTerm_hasType b)
    have h' := DefEq.congApp (.refl succ_hasType) (natRec_peano_defEq a b)
    refine DefEq.trans (b := .app succC (recAdd (peanoTerm a) (peanoTerm b))) ?_ h'
    simpa [Expr.inst1, Expr.instAt, Expr.mkApps, Expr.liftLoose, recAdd, natC, zeroC, succC,
      peanoMotive, peanoStepFn, peanoTerm, liftLoose_peano, instAt_peano] using h

theorem peanoAdd_defEq (a b : Nat) :
    DefEq showcaseTCtx [] (Expr.mkApps (.const 30 []) [peanoTerm a, peanoTerm b])
      (peanoTerm (a + b)) natC := by
  have h := defEq_at (defEq_at peanoAdd_open (peanoTerm_hasType a)) (peanoTerm_hasType b)
  refine DefEq.trans ?_ (natRec_peano_defEq a b)
  simpa [Expr.inst1, Expr.instAt, Expr.mkApps, Expr.liftLoose, recAdd, natC, succC,
    peanoMotive, peanoStepFn, liftLoose_peano, instAt_peano] using h

private def eqNat (a b : Expr) : Expr := Expr.mkApps (.const 10 [.succ .zero]) [natC, a, b]

private theorem eqNat_hasType : HasType showcaseTCtx [] (.app (.const 10 [.succ .zero]) natC)
    (.forallE natC (.forallE natC propS)) :=
  checkTy_sound _ _ (.app (.const 10 [.succ .zero]) (.const 1 [])) _ _ (by decide +kernel)

private theorem reflNat_hasType : HasType showcaseTCtx [] (.app (.const 11 [.succ .zero]) natC)
    (.forallE natC (eqNat (.bvar 0) (.bvar 0))) :=
  checkTy_sound _ _ (.app (.const 11 [.succ .zero]) (.const 1 [])) _ _ (by decide +kernel)

/-- `Eq.refl (a + b)` proves `peanoAdd a b = a + b`. -/
theorem peanoAdd_eq_hasType (a b : Nat) :
    HasType showcaseTCtx [] (Expr.mkApps (.const 11 [.succ .zero]) [natC, peanoTerm (a + b)])
      (eqNat (Expr.mkApps (.const 30 []) [peanoTerm a, peanoTerm b]) (peanoTerm (a + b))) := by
  have hn := peanoTerm_hasType (a + b)
  have h : HasType showcaseTCtx [] (.app (.app (.const 11 [.succ .zero]) natC) (peanoTerm (a + b)))
      (eqNat (peanoTerm (a + b)) (peanoTerm (a + b))) := by
    simpa [Expr.inst1, Expr.instAt, Expr.mkApps, eqNat, natC, liftLoose_peano] using
      HasType.app reflNat_hasType hn
  exact .conv h (.congApp (.congApp (.refl eqNat_hasType) (.symm (peanoAdd_defEq a b))) (.refl hn))

/-! ## The cut table -/

/-- Read `peanoAdd a b = c` at `Nat`. -/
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

/-- `peanoAdd a b = c` is cut when `a + b = c`. -/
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
      exact ⟨_, peanoAdd_eq_hasType a' b'⟩

/-- `peanoAdd 1 1 = 2`. -/
def showcaseArithProp : Expr :=
  Expr.mkApps (.const 10 [.succ .zero])
    [natC, Expr.mkApps (.const 30 []) [peanoTerm 1, peanoTerm 1], peanoTerm 2]

def mkAndProp (A B : Expr) : Expr := Expr.mkApps (.const 20 []) [A, B]
def mkAndIntro (A B pa pb : Expr) : Expr := Expr.mkApps (.const 21 []) [A, B, pa, pb]

/-- `(Q ∧ Q) ∧ (Q ∧ Q)` for `Q := peanoAdd 1 1 = 2`. -/
def showcaseMultiBranchGoal : Expr :=
  mkAndProp (mkAndProp showcaseArithProp showcaseArithProp)
    (mkAndProp showcaseArithProp showcaseArithProp)

/-- A proof as an elaborator leaves it: four copies of the proof of `Q`, under an aliasing `let`, two
nested identities, a dead `let` and one identity. -/
def showcaseRawProof : Expr :=
  let rawRefl : Expr := Expr.mkApps (.const 11 [.succ .zero]) [natC, peanoTerm 2]
  let idWrap (e : Expr) : Expr := .app (.lam showcaseArithProp (.bvar 0)) e
  let branch1 : Expr :=
    .letE showcaseArithProp rawRefl (idWrap (.bvar 0))
  let branch2 : Expr := idWrap (idWrap rawRefl)
  let branch3 : Expr :=
    .letE natC (peanoTerm 1) rawRefl -- dead elaborator `let`
  let branch4 : Expr := idWrap rawRefl
  let leftPair  : Expr := mkAndIntro showcaseArithProp showcaseArithProp branch1 branch2
  let rightPair : Expr := mkAndIntro showcaseArithProp showcaseArithProp branch3 branch4
  mkAndIntro (mkAndProp showcaseArithProp showcaseArithProp)
    (mkAndProp showcaseArithProp showcaseArithProp) leftPair rightPair

def showcaseRawCert : TyCert :=
  (Prover.proveL showcaseEnv [] false 20 [] showcaseRawProof showcaseMultiBranchGoal).getD (.lit 0)

theorem showcase_raw_valid :
    checkTy showcaseTCtx [] showcaseRawCert = some (showcaseRawProof, showcaseMultiBranchGoal) := by
  decide +kernel

/-- Compiled without cuts. -/
def showcaseCompiledPureCic : CompiledCert :=
  compileTyCert showcaseTCtx showcaseRawCert showcaseMultiBranchGoal

/-- Compiled with the Peano cut table. -/
def showcaseCompiledFull4Pass : CompiledCert :=
  compileTyCertWith showcaseTCtx peanoAdd_reflectionCutTable showcaseRawCert showcaseMultiBranchGoal

theorem showcase_pure_cic_accepted :
    ChecksCompiledCert showcaseTCtx [] showcaseCompiledPureCic showcaseMultiBranchGoal = true ∧
      compiledCertCost showcaseCompiledPureCic ≤ tyCertCost showcaseRawCert :=
  ⟨compileTyCertWith_complete showcaseTCtx (.empty showcaseTCtx) showcaseRawCert showcaseRawProof
      showcaseMultiBranchGoal showcase_raw_valid,
    compileTyCertWith_cost_le showcaseTCtx (.empty showcaseTCtx) showcaseRawCert showcaseRawProof
      showcaseMultiBranchGoal showcase_raw_valid⟩

theorem showcase_full_4pass_accepted :
    ChecksCompiledCertWith showcaseTCtx peanoAdd_reflectionCutTable []
      showcaseCompiledFull4Pass showcaseMultiBranchGoal = true :=
  compileTyCertWith_complete showcaseTCtx peanoAdd_reflectionCutTable showcaseRawCert showcaseRawProof
    showcaseMultiBranchGoal showcase_raw_valid

/-- `And.intro`, one cut for `Q`, and two spines that recover both propositions from the goal. -/
def showcaseCutTable : CompiledCert :=
  ⟨[⟨[], .forallE propS (.forallE propS (.forallE (.bvar 1) (.forallE (.bvar 1)
        (Expr.mkApps (.const 20 []) [.bvar 3, .bvar 2])))), .const 21 []⟩,
    ⟨[], showcaseArithProp, .certCut 2⟩,
    ⟨[], mkAndProp showcaseArithProp showcaseArithProp,
      .spine ⟨0, [.erased, .erased, .explicit 1, .explicit 1]⟩⟩,
    ⟨[], showcaseMultiBranchGoal, .spine ⟨0, [.erased, .erased, .explicit 2, .explicit 2]⟩⟩], 3⟩

theorem showcase_cut_table_accepted :
    ChecksCompiledCertWith showcaseTCtx peanoAdd_reflectionCutTable [] showcaseCutTable
      showcaseMultiBranchGoal = true ∧ compiledCertCost showcaseCutTable = 6 := by
  decide +kernel

/-- What the compiler produces, by evaluation: with cuts the table above; without, a fortieth of the
certificate tree and less than the baseline table. -/
def showcaseShrinks : Bool :=
  let pure_ := compiledCertCost showcaseCompiledPureCic
  showcaseCompiledFull4Pass.steps.map (·.rule) == showcaseCutTable.steps.map (·.rule) &&
    40 * pure_ ≤ tyCertCost showcaseRawCert &&
    pure_ < compiledCertCost (rawBaselineCert showcaseTCtx showcaseRawCert)

#guard showcaseShrinks

end Showcase

end PanZk.ZkLean.ProofCompiler

#assert_std_axioms
  PanZk.ZkLean.ProofCompiler.peanoAdd_reflectionCutTable
  PanZk.ZkLean.ProofCompiler.showcase_raw_valid
  PanZk.ZkLean.ProofCompiler.showcase_pure_cic_accepted
  PanZk.ZkLean.ProofCompiler.showcase_full_4pass_accepted
  PanZk.ZkLean.ProofCompiler.showcase_cut_table_accepted

/-
# `PanZk.ZkLean.SemVmBook` — Holographic 48-Byte `EnvRoot`, Narrow Ragged `ZkLean` & Rule-Hiding `ZkHol` on `sem_vm`, and `.zolean` Linking

Single-source Lean 4 specification, `SemBook` region programs (`SVB6`), and soundness theorems for
proof-carrying `.zolean` theorem certificates native inside `sem_vm`:

1. **Holographic 48-Byte `EnvRoot` & Standard Axioms (`StdAxiomKind`):**
   Replaces the $O(|\text{env}| \cdot 2^{|\text{lparams}|})$ public `pubIo` prefix of `SlabEmit.lean`
   with a 48-byte `TurboShake12` commitment `EnvRoot` over a Merkle-consed declaration & `exprHash`
   DAG. Supports checked `PanZk.ZkLean.Env` declarations, lazy closed `EnvSubterm` handles ($O(1)$
   `Refl` / `OpKeep` on uninspected subterms), and an explicit 3-constructor whitelist for Lean's
   standard axioms (`propext`, `Classical.choice`, `Quot.sound`) while proving `sorryAx` is refused
   (`tooth_sorryAx_refused`).
2. **Strict Rank Well-Foundedness & Rule-Owned Regions (Fable `T1` & `T2`):**
   Every certified `Level`, `Expr`, `Fact`, `HolNode`, `HolMemo`, and `HolStep` lives in a
   rule-checked `SemRegion` (or an in-VM Merkle table built bottom-up from rule-checked regions,
   never unconstrained `initial_arena` cells) and enforces strict `< me` rank (`child_rank < my_rank`,
   `premise_rank < my_rank`). Cyclic derivations (`A :- B, B :- A`) are provably unsatisfiable
   (`tooth_cyclic_derivation_unsat`, `tooth_self_loop_unsat`).
3. **Closed Constructor Normal-Form Code Reflection (Fable `T3` & `T4`):**
   `isCtorNF` checks that reflected runtime `CodeTerm`s are closed constructor normal forms (constants
   authenticated in `EnvRoot` as `ConstKind.ctor` and applications thereof), rejecting unreduced
   `β`/`δ`-redexes (`tooth_unnormalized_code_reflect_rejected`, `tooth_defn_const_code_reflect_rejected`),
   with zero `native_decide` trust extension and strict `status = 0` (`SemOutcome.Ok`) gating.
4. **Multi-ZKP Bus-Port Theorem Linking (`ModusPonens` over `DRGLINK/BUS/v1`):**
   Links private proof witnesses across separate `.zolean` ZKPs via salted 48-byte
   `TurboShake12("DRGLINK/BUS/v1" || ...)` commitments (`modusPonens_busLink48_sound_on`,
   non-vacuous trace-scoped `SpongeInjOn` / `CollisionAmong` security).
5. **Narrow Ragged `zkLeanSemBook` (24 Regions) & Universal Rule-Hiding `zkHolSemBook` (12 Regions):**
   Compiled directly by `SemVmRegionsEmit.SemReg.compile` into canonical `SVB6` `.sembook` artifacts
   with narrow specialized lanes (`R_eq_struct` = `27` words vs `284` words/fact in `SlabEmit.lean`
   — `10.5×` shrink!, and universal `zkhol_semvm.sembook` vs `7.97 MB` unrolled `zkhol_upgrade.slbc`).
-/
import PanZk.ZkLean.TypeCheckCert
import PanZk.ZkLean.UpgradeFloor
import PanZk.ZkLean.InductiveKernelCheck
import PanZk.ZkHol.Soundness
import PanZk.Zkvm.SemVmRegionsEmit
import PanZk.Zkvm.SemVmBookDigest
import Dsig.Tactics.StdAxioms

namespace PanZk.ZkLean.SemVmBook

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit

set_option autoImplicit false

/-! ## 1. Cryptographic Domain Constants & Sponge Model -/

/-- 256-bit (4 × `u64`) internal `TurboShake12` sponge digest. -/
abbrev Hash256 := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

/-- 384-bit (6 × `u64` = 48-byte `BinDigest`) external `.zolean` digest. -/
structure Digest48 where
  lo : Hash256
  w4 : BitVec 64
  w5 : BitVec 64
  deriving DecidableEq, Repr, Inhabited

/-- 64-byte (8 × `u64`) 1-block sponge input. -/
abbrev Block64 :=
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

/-- Abstract 1-block 64-byte -> 32-byte `TurboShake12` compression function (`SP.hash64`). -/
abbrev Sponge64 := Block64 → Hash256

/-- Deprecated global injectivity predicate (uninhabited by pigeonhole `512 → 256` bits).
New theorems MUST use trace-scoped `SpongeInjOn H Q` / `CollisionAmong H Q` below (`REVIEW_06 H-1`). -/
def SpongeCollisionFree (H : Sponge64) : Prop :=
  ∀ b₁ b₂ : Block64, H b₁ = H b₂ → b₁ = b₂

/-- `H` is injective on the finite query set `Q` (non-vacuous trace-scoped security assumption). -/
def SpongeInjOn (H : Sponge64) (Q : Block64 → Prop) : Prop :=
  ∀ b₁ b₂ : Block64, Q b₁ → Q b₂ → H b₁ = H b₂ → b₁ = b₂

/-- Two distinct blocks, both in `Q`, collide under `H`. With `Q` the finite blocks queried by
a run and its statement, this is an explicit witnessable collision, never counting-vacuous. -/
def CollisionAmong (H : Sponge64) (Q : Block64 → Prop) : Prop :=
  ∃ b₁ b₂ : Block64, Q b₁ ∧ Q b₂ ∧ b₁ ≠ b₂ ∧ H b₁ = H b₂

theorem collisionAmong_or_injOn (H : Sponge64) (Q : Block64 → Prop) :
    CollisionAmong H Q ∨ SpongeInjOn H Q := by
  by_cases h : SpongeInjOn H Q
  · exact Or.inr h
  · refine Or.inl ?_
    unfold SpongeInjOn at h
    have ⟨b₁, hb₁⟩ := Classical.not_forall.mp h
    have ⟨b₂, hb₂⟩ := Classical.not_forall.mp hb₁
    have ⟨hq₁, h₁⟩ := Classical.not_imp.mp hb₂
    have ⟨hq₂, h₂⟩ := Classical.not_imp.mp h₁
    have ⟨heq, hne⟩ := Classical.not_imp.mp h₂
    exact ⟨b₁, b₂, hq₁, hq₂, hne, heq⟩

/-- Monotonicity: a collision among a smaller set is one among any larger set. -/
theorem CollisionAmong.mono {H : Sponge64} {Q Q' : Block64 → Prop}
    (hQ : ∀ b, Q b → Q' b) (h : CollisionAmong H Q) : CollisionAmong H Q' :=
  let ⟨b₁, b₂, h₁, h₂, hne, heq⟩ := h
  ⟨b₁, b₂, hQ _ h₁, hQ _ h₂, hne, heq⟩

/-- The 64-byte input block hashed by `hashPair H a b`. -/
def hashPairBlock (a b : Hash256) : Block64 :=
  (a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2)

/-- Non-vacuous pair-hash injectivity under finite-set `SpongeInjOn H Q`. -/
theorem SpongeInjOn.hashPair_inj {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q)
    {a₁ b₁ a₂ b₂ : Hash256} (h₁ : Q (hashPairBlock a₁ b₁)) (h₂ : Q (hashPairBlock a₂ b₂))
    (h : H (hashPairBlock a₁ b₁) = H (hashPairBlock a₂ b₂)) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hb := hH _ _ h₁ h₂ h
  rcases a₁ with ⟨a0, a1, a2, a3⟩; rcases b₁ with ⟨b0, b1, b2, b3⟩
  rcases a₂ with ⟨c0, c1, c2, c3⟩; rcases b₂ with ⟨d0, d1, d2, d3⟩
  simp only [hashPairBlock, Prod.mk.injEq] at hb
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hb
  subst h0 h1 h2 h3 h4 h5 h6 h7
  exact ⟨rfl, rfl⟩

def zeroHash256 : Hash256 := (0#64, 0#64, 0#64, 0#64)

def domDrgLinkA   : BitVec 64 := 0x2F4B4E494C475244#64 -- "DRGLINK/"
def domDrgLinkB   : BitVec 64 := 0x000031762F535542#64 -- "BUS/v1\0\0"
def domZoleanPre  : BitVec 64 := 0x5A4F4C4E50524531#64 -- "ZOLNPRE1"
def domZoleanGoal : BitVec 64 := 0x5A4F4C4E474F414C#64 -- "ZOLNGOAL"
def domEnvRoot    : BitVec 64 := 0x5A4C454E56525431#64 -- "ZLENVRT1"
def domEnvLeaf    : BitVec 64 := 0x5A4C454E564C4631#64 -- "ZLENVLF1"
def domLvlNode    : BitVec 64 := 0x5A4C4C564C4E4431#64 -- "ZLLVLND1"
def domLvlCert    : BitVec 64 := 0x5A4C4C564C435431#64 -- "ZLLVLCT1"
def domExprNode   : BitVec 64 := 0x5A4C4558504E4431#64 -- "ZLEXPND1"
def domExprCert   : BitVec 64 := 0x5A4C455850435431#64 -- "ZLEXPCT1"
def domFactCut    : BitVec 64 := 0x5A4C464354435431#64 -- "ZLFCTCT1"
def domHolRoot    : BitVec 64 := 0x5A484F4C524F4F54#64 -- "ZHOLROOT"
def domHolLeaf    : BitVec 64 := 0x5A484F4C4C454146#64 -- "ZHOLLEAF"
def domHolNode    : BitVec 64 := 0x5A484F4C4E4F4445#64 -- "ZHOLNODE"
def domHolSem     : BitVec 64 := 0x5A484F4C53454D31#64 -- "ZHOLSEM1"
def domHolMemo    : BitVec 64 := 0x5A484F4C4D454D4F#64 -- "ZHOLMEMO"
def domHolStep    : BitVec 64 := 0x5A484F4C53544550#64 -- "ZHOLSTEP"
def domHolEnv     : BitVec 64 := 0x5A484F4C454E5631#64 -- "ZHOLENV1"

/-- Empty local-context sentinel in 32-bit `ctxId` fields (`0xFFFF_FFFF`). -/
def emptyCtxSentinel : BitVec 64 := 0xFFFFFFFF#64

/-- The hypothesis imported at bus port `slot` is the free variable `importFVarBase + slot`.
`CtxDecl` declares only variables below `importFVarBase`, so no local variable is one of them. -/
def importFVarBase : BitVec 64 := 0x80000000#64

/-- Combine two 256-bit digests with one `TurboShake12` compression. -/
def hashPair (H : Sponge64) (a b : Hash256) : Hash256 :=
  H (a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2)

theorem block64_eq {a b : Block64} (h : a = b) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2.1 = b.2.2.2.1 ∧
    a.2.2.2.2.1 = b.2.2.2.2.1 ∧ a.2.2.2.2.2.1 = b.2.2.2.2.2.1 ∧
    a.2.2.2.2.2.2.1 = b.2.2.2.2.2.2.1 ∧ a.2.2.2.2.2.2.2 = b.2.2.2.2.2.2.2 := by
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Legacy compatibility shim under the uninhabited `SpongeCollisionFree H` predicate.
Do NOT cite as security evidence; use `SpongeInjOn.hashPair_inj` instead. -/
theorem hashPair_inj {H : Sponge64} (hH : SpongeCollisionFree H) {a₁ b₁ a₂ b₂ : Hash256}
    (heq : hashPair H a₁ b₁ = hashPair H a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := block64_eq (hH _ _ heq)
  rcases a₁ with ⟨a10, a11, a12, a13⟩; rcases b₁ with ⟨b10, b11, b12, b13⟩
  rcases a₂ with ⟨a20, a21, a22, a23⟩; rcases b₂ with ⟨b20, b21, b22, b23⟩
  subst h0 h1 h2 h3 h4 h5 h6 h7
  exact ⟨rfl, rfl⟩

/-! ## 2. Standard Axiom Whitelist (`propext`, `Classical.choice`, `Quot.sound`) & Anti-`sorryAx` -/

section ZkLeanSpec

open PanZk.ZkLean

/-- Explicit 3-constructor whitelist of Lean 4's standard axioms.
Arbitrary postulates (`sorryAx : ∀ α : Sort u, α`) have no constructor and cannot be admitted. -/
inductive StdAxiomKind where
  | propext (iffId eqId : Nat)
  | choice (nonemptyId : Nat)
  | quotSound (quotId quotMkId eqId : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Canonical closed kernel type of each whitelisted standard axiom. -/
def stdAxiomSpec : StdAxiomKind → List Nat × Expr
  | .propext iffId eqId =>
    let prop := Expr.sort .zero
    let a := Expr.bvar 1
    let b := Expr.bvar 0
    let iffAB := Expr.app (Expr.app (.const iffId []) a) b
    let eqAB := Expr.app (Expr.app (Expr.app (.const eqId [.succ .zero]) prop) (Expr.bvar 2)) (Expr.bvar 1)
    ([], .forallE prop (.forallE prop (.forallE iffAB eqAB)))
  | .choice nonemptyId =>
    let u := Level.param 0
    let alpha := Expr.bvar 0
    let neAlpha := Expr.app (.const nonemptyId [u]) alpha
    ([0], .forallE (.sort u) (.forallE neAlpha (Expr.bvar 1)))
  | .quotSound quotId quotMkId eqId =>
    let u := Level.param 0
    let prop := Expr.sort .zero
    let relTy := Expr.forallE (.bvar 0) (.forallE (.bvar 1) prop)
    let rab := Expr.app (Expr.app (.bvar 2) (.bvar 1)) (.bvar 0)
    let qTy := Expr.app (Expr.app (.const quotId [u]) (.bvar 4)) (.bvar 3)
    let qA := Expr.app (Expr.app (Expr.app (.const quotMkId [u]) (.bvar 4)) (.bvar 3)) (.bvar 2)
    let qB := Expr.app (Expr.app (Expr.app (.const quotMkId [u]) (.bvar 4)) (.bvar 3)) (.bvar 1)
    let eqQ := Expr.app (Expr.app (Expr.app (.const eqId [u]) qTy) qA) qB
    ([0], .forallE (.sort u) (.forallE relTy (.forallE (.bvar 1) (.forallE (.bvar 2) (.forallE rab eqQ)))))

/-- Every whitelisted standard axiom has a closed kernel type (`bvarRange = 0 ∧ hasFVar = false`). -/
theorem stdAxiomSpec_closed (ax : StdAxiomKind) :
    closedTerm (stdAxiomSpec ax).2 = true := by
  cases ax <;> rfl

/-- The `sorryAx` type `∀ (α : Sort u), α` (`forallE (sort u) (bvar 0)`). -/
def sorryAxType (u : Level) : Expr := .forallE (.sort u) (.bvar 0)

/-- **Anti-`sorryAx` tooth:** `sorryAxType u` has `piArity = 1`, whereas every whitelisted
standard axiom has `piArity ≥ 2`, so `sorryAx` can never match any `StdAxiomKind`. -/
theorem tooth_sorryAx_refused (ax : StdAxiomKind) (u : Level) :
    (stdAxiomSpec ax).2 ≠ sorryAxType u := by
  intro h
  have ha : (sorryAxType u).piArity = 1 := rfl
  have hb : 2 ≤ (stdAxiomSpec ax).2.piArity := by
    cases ax <;> simp [stdAxiomSpec, Expr.piArity]
  rw [h, ha] at hb
  omega

/-- Admit a whitelisted standard axiom into `env` when `name` is fresh. -/
def admitStdAxiom (env : Env) (name : Nat) (ax : StdAxiomKind) : Option Env :=
  if env.contains name then none
  else
    let (lps, ty) := stdAxiomSpec ax
    some { env with consts := ⟨name, lps, ty, .thm (.bvar 0)⟩ :: env.consts }

theorem admitStdAxiom_hasType (env env' : Env) (name : Nat) (ax : StdAxiomKind)
    (us : List Level) (lps : List Nat)
    (hadm : admitStdAxiom env name ax = some env')
    (hlen : us.length = (stdAxiomSpec ax).1.length)
    (hpar : us.all (Level.paramsIn lps) = true) :
    HasType ⟨env', lps⟩ [] (.const name us) ((stdAxiomSpec ax).2.instLevels (stdAxiomSpec ax).1 us) := by
  unfold admitStdAxiom at hadm
  split at hadm
  · contradiction
  · simp only [Option.some.injEq] at hadm
    subst hadm
    let env1 : Env := { env with consts := ⟨name, (stdAxiomSpec ax).1, (stdAxiomSpec ax).2, .thm (.bvar 0)⟩ :: env.consts }
    have hfind : env1.find? name =
        some ⟨name, (stdAxiomSpec ax).1, (stdAxiomSpec ax).2, .thm (.bvar 0)⟩ := by
      simp [env1, Env.find?]
    exact HasType.const (T := ⟨env1, lps⟩) hfind hlen hpar

/-! ## 3. Closed Constructor Normal Form (`isCtorNF`, Fable `T3`) & Canonical Merkle-Consed `exprHash` -/

/-- Whether constant `c` in `env` is a genuine inductive constructor (`ConstKind.ctor`). -/
def isCtorConst (env : Env) (c : Nat) : Bool :=
  match env.find? c with
  | some ⟨_, _, _, .ctor _ _ _ _⟩ => true
  | _ => false

/-- **Closed Constructor Normal Form (`isCtorNF`, Fable `T3`):**
True iff `e` is built exclusively from monomorphic inductive constructor constants (`ConstKind.ctor`
at universe list `[]`) and applications `.app f a` thereof. -/
def isCtorNF (env : Env) : Expr → Bool
  | .const c [] => isCtorConst env c
  | .app f a => isCtorNF env f && isCtorNF env a
  | _ => false

theorem isCtorNF_closed (env : Env) : ∀ e : Expr, isCtorNF env e = true →
    e.bvarRange = 0 ∧ e.hasFVar = false ∧ (e.levels.all fun l => l.params.isEmpty) = true
  | .const _ [], _ => ⟨rfl, rfl, rfl⟩
  | .const _ (_ :: _), h => by simp [isCtorNF] at h
  | .app f a, h => by
    simp only [isCtorNF, Bool.and_eq_true] at h
    obtain ⟨hf1, hf2, hf3⟩ := isCtorNF_closed env f h.1
    obtain ⟨ha1, ha2, ha3⟩ := isCtorNF_closed env a h.2
    simp [Expr.bvarRange, Expr.hasFVar, Expr.levels, hf1, hf2, hf3, ha1, ha2, ha3]
  | .bvar _, h | .fvar _, h | .sort _, h | .lam _ _, h | .forallE _ _, h
  | .letE _ _ _, h | .lit _, h | .proj _ _ _, h => by simp [isCtorNF] at h

/-- **Fable `T3` negative tooth 1:** A `β`-redex `(fun x => x) e` is rejected by `isCtorNF`. -/
theorem tooth_unnormalized_code_reflect_rejected (env : Env) (ty e : Expr) :
    isCtorNF env (.app (.lam ty (.bvar 0)) e) = false := rfl

/-- **Fable `T3` negative tooth 2:** A definition constant `c` (`ConstKind.defn val`) is rejected
by `isCtorNF`, even when `val` itself is a closed constructor normal form. -/
theorem tooth_defn_const_code_reflect_rejected (env : Env) (c : Nat) (lps : List Nat) (ty val : Expr)
    (hfind : env.find? c = some ⟨c, lps, ty, .defn val⟩) :
    isCtorNF env (.const c []) = false := by
  simp [isCtorNF, isCtorConst, hfind]

/-- Canonical Merkle-consed `TurboShake12` hash of a universe `Level`. -/
def lvlHash (H : Sponge64) : Level → Hash256
  | .zero => H (domLvlNode, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64)
  | .succ u =>
    let hu := lvlHash H u
    H (domLvlNode, 1#64, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, 0#64, 0#64)
  | .max a b =>
    let hab := hashPair H (lvlHash H a) (lvlHash H b)
    H (domLvlNode, 2#64, hab.1, hab.2.1, hab.2.2.1, hab.2.2.2, 0#64, 0#64)
  | .imax a b =>
    let hab := hashPair H (lvlHash H a) (lvlHash H b)
    H (domLvlNode, 3#64, hab.1, hab.2.1, hab.2.2.1, hab.2.2.2, 0#64, 0#64)
  | .param p =>
    H (domLvlNode, 4#64, BitVec.ofNat 64 p, 0#64, 0#64, 0#64, 0#64, 0#64)

/-- Canonical Merkle-consed `TurboShake12` hash of `List Level` (unbounded arity). -/
def lvlListHash (H : Sponge64) : List Level → Hash256
  | [] => H (domLvlNode, 5#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64)
  | u :: us =>
    let hp := hashPair H (lvlHash H u) (lvlListHash H us)
    H (domLvlNode, 6#64, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, 0#64, 0#64)

def levelBounded64 : Level → Prop
  | .zero => True
  | .succ u => levelBounded64 u
  | .max a b | .imax a b => levelBounded64 a ∧ levelBounded64 b
  | .param p => p < 2 ^ 64

private theorem hash256_ext {x y : Hash256}
    (h0 : x.1 = y.1) (h1 : x.2.1 = y.2.1) (h2 : x.2.2.1 = y.2.2.1) (h3 : x.2.2.2 = y.2.2.2) :
    x = y := by
  rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
  simp only at h0 h1 h2 h3
  subst h0 h1 h2 h3; rfl

private theorem lvlHash_inj {H : Sponge64} (hH : SpongeCollisionFree H) :
    ∀ {l₁ l₂ : Level}, levelBounded64 l₁ → levelBounded64 l₂ → lvlHash H l₁ = lvlHash H l₂ → l₁ = l₂
  | .zero, .zero, _, _, _ => rfl
  | .succ u₁, .succ u₂, hb1, hb2, heq => by
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq (hH _ _ heq)
    exact congrArg Level.succ (lvlHash_inj hH hb1 hb2 (hash256_ext h2 h3 h4 h5))
  | .max a₁ b₁, .max a₂ b₂, hb1, hb2, heq => by
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq (hH _ _ heq)
    obtain ⟨ha, hb⟩ := hashPair_inj hH (hash256_ext h2 h3 h4 h5)
    rw [lvlHash_inj hH hb1.1 hb2.1 ha, lvlHash_inj hH hb1.2 hb2.2 hb]
  | .imax a₁ b₁, .imax a₂ b₂, hb1, hb2, heq => by
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq (hH _ _ heq)
    obtain ⟨ha, hb⟩ := hashPair_inj hH (hash256_ext h2 h3 h4 h5)
    rw [lvlHash_inj hH hb1.1 hb2.1 ha, lvlHash_inj hH hb1.2 hb2.2 hb]
  | .param p₁, .param p₂, hb1, hb2, heq => by
    obtain ⟨_, _, h2, _, _, _, _, _⟩ := block64_eq (hH _ _ heq)
    have hp := congrArg BitVec.toNat h2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hp
    exact congrArg Level.param hp
  | .zero, .succ _, _, _, heq | .zero, .max _ _, _, _, heq | .zero, .imax _ _, _, _, heq | .zero, .param _, _, _, heq
  | .succ _, .zero, _, _, heq | .succ _, .max _ _, _, _, heq | .succ _, .imax _ _, _, _, heq | .succ _, .param _, _, _, heq
  | .max _ _, .zero, _, _, heq | .max _ _, .succ _, _, _, heq | .max _ _, .imax _ _, _, _, heq | .max _ _, .param _, _, _, heq
  | .imax _ _, .zero, _, _, heq | .imax _ _, .succ _, _, _, heq | .imax _ _, .max _ _, _, _, heq | .imax _ _, .param _, _, _, heq
  | .param _, .zero, _, _, heq | .param _, .succ _, _, _, heq | .param _, .max _ _, _, _, heq | .param _, .imax _ _, _, _, heq => by
    dsimp only [lvlHash] at heq
    obtain ⟨_, h1, _, _, _, _, _, _⟩ := block64_eq (hH _ _ heq)
    dsimp only at h1
    exact absurd h1 (by decide)

private theorem lvlListHash_inj {H : Sponge64} (hH : SpongeCollisionFree H) :
    ∀ {us₁ us₂ : List Level}, (∀ u ∈ us₁, levelBounded64 u) → (∀ u ∈ us₂, levelBounded64 u) →
      lvlListHash H us₁ = lvlListHash H us₂ → us₁ = us₂
  | [], [], _, _, _ => rfl
  | u₁ :: us₁, u₂ :: us₂, hb1, hb2, heq => by
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq (hH _ _ heq)
    obtain ⟨hu, hus⟩ := hashPair_inj hH (hash256_ext h2 h3 h4 h5)
    rw [lvlHash_inj hH (hb1 _ List.mem_cons_self) (hb2 _ List.mem_cons_self) hu,
        lvlListHash_inj hH (fun u h => hb1 u (List.mem_cons_of_mem _ h))
          (fun u h => hb2 u (List.mem_cons_of_mem _ h)) hus]
  | [], _ :: _, _, _, heq | _ :: _, [], _, _, heq => by
    dsimp only [lvlListHash] at heq
    obtain ⟨_, h1, _, _, _, _, _, _⟩ := block64_eq (hH _ _ heq)
    dsimp only at h1
    exact absurd h1 (by decide)

def exprTag : Expr → Nat
  | .bvar _ => 0
  | .fvar _ => 1
  | .sort _ => 2
  | .const _ _ => 3
  | .app _ _ => 4
  | .lam _ _ => 5
  | .forallE _ _ => 6
  | .letE _ _ _ => 7
  | .lit _ => 8
  | .proj _ _ _ => 9

def exprSummaryWord (env : Env) (e : Expr) : BitVec 64 :=
  let fv : Nat := if e.hasFVar then 1 else 0
  let lp : Nat := if e.levels.any (fun l => !l.params.isEmpty) then 1 else 0
  let nf : Nat := if isCtorNF env e then 1 else 0
  BitVec.ofNat 64 (exprTag e + 256 * fv + 512 * lp + 1024 * nf + 65536 * (e.bvarRange % 65536))

theorem exprSummaryWord_tag_mod (env : Env) (e : Expr) :
    (exprSummaryWord env e).toNat % 256 = exprTag e := by
  have ht : exprTag e < 256 := by cases e <;> simp [exprTag]
  simp only [exprSummaryWord, BitVec.toNat_ofNat]
  omega

/-- Canonical Merkle-consed `TurboShake12` `exprHash` of a `PanZk.ZkLean.Expr`. -/
def exprHash (H : Sponge64) (env : Env) : Expr → Hash256
  | e@(.bvar i) =>
    H (domExprNode, exprSummaryWord env e, BitVec.ofNat 64 i, 0#64, 0#64, 0#64, 0#64, 0#64)
  | e@(.fvar x) =>
    H (domExprNode, exprSummaryWord env e, BitVec.ofNat 64 x, 0#64, 0#64, 0#64, 0#64, 0#64)
  | e@(.sort u) =>
    let hu := lvlHash H u
    H (domExprNode, exprSummaryWord env e, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, 0#64, 0#64)
  | e@(.const c us) =>
    let hus := lvlListHash H us
    H (domExprNode, exprSummaryWord env e, BitVec.ofNat 64 c, BitVec.ofNat 64 us.length,
       hus.1, hus.2.1, hus.2.2.1, hus.2.2.2)
  | e@(.app f a) =>
    let hp := hashPair H (exprHash H env f) (exprHash H env a)
    H (domExprNode, exprSummaryWord env e, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, 0#64, 0#64)
  | e@(.lam ty b) =>
    let hp := hashPair H (exprHash H env ty) (exprHash H env b)
    H (domExprNode, exprSummaryWord env e, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, 0#64, 0#64)
  | e@(.forallE ty b) =>
    let hp := hashPair H (exprHash H env ty) (exprHash H env b)
    H (domExprNode, exprSummaryWord env e, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, 0#64, 0#64)
  | e@(.letE ty v b) =>
    let htv := hashPair H (exprHash H env ty) (exprHash H env v)
    let hp := hashPair H htv (exprHash H env b)
    H (domExprNode, exprSummaryWord env e, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, 0#64, 0#64)
  | e@(.lit (.natVal n)) =>
    H (domExprNode, exprSummaryWord env e, BitVec.ofNat 64 n, 0#64, 0#64, 0#64, 0#64, 0#64)
  | e@(.proj s idx x) =>
    let hx := exprHash H env x
    H (domExprNode, exprSummaryWord env e, BitVec.ofNat 64 s, BitVec.ofNat 64 idx,
       hx.1, hx.2.1, hx.2.2.1, hx.2.2.2)

def exprBounded64 : Expr → Prop
  | .bvar i => i < 2 ^ 64
  | .fvar x => x < 2 ^ 64
  | .sort u => levelBounded64 u
  | .const c us => c < 2 ^ 64 ∧ ∀ u ∈ us, levelBounded64 u
  | .app f a | .lam f a | .forallE f a => exprBounded64 f ∧ exprBounded64 a
  | .letE t v b => exprBounded64 t ∧ exprBounded64 v ∧ exprBounded64 b
  | .lit (.natVal n) => n < 2 ^ 64
  | .proj s idx x => s < 2 ^ 64 ∧ idx < 2 ^ 64 ∧ exprBounded64 x

private theorem exprHash_tag_eq {H : Sponge64} (hH : SpongeCollisionFree H) (env : Env)
    {e₁ e₂ : Expr} (heq : exprHash H env e₁ = exprHash H env e₂) : exprTag e₁ = exprTag e₂ := by
  have hw : exprSummaryWord env e₁ = exprSummaryWord env e₂ := by
    cases e₁ <;> cases e₂ <;> exact (block64_eq (hH _ _ heq)).2.1
  have := congrArg (fun w : BitVec 64 => w.toNat % 256) hw
  simpa only [exprSummaryWord_tag_mod] using this

/-- Legacy compatibility shim under the uninhabited `SpongeCollisionFree H` predicate.
Do NOT cite as security evidence; use `SemVmBookSound.exprHash_inj_on` instead. -/
theorem exprHash_inj {H : Sponge64} (hH : SpongeCollisionFree H) (env : Env) :
    ∀ {e₁ e₂ : Expr}, exprBounded64 e₁ → exprBounded64 e₂ → exprHash H env e₁ = exprHash H env e₂ → e₁ = e₂
  | .bvar i₁, .bvar i₂, hb1, hb2, heq => by
    have h := (block64_eq (hH _ _ heq)).2.2.1
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hn
    exact congrArg Expr.bvar hn
  | .fvar x₁, .fvar x₂, hb1, hb2, heq => by
    have h := (block64_eq (hH _ _ heq)).2.2.1
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hn
    exact congrArg Expr.fvar hn
  | .sort u₁, .sort u₂, hb1, hb2, heq => by
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq (hH _ _ heq)
    exact congrArg Expr.sort (lvlHash_inj hH hb1 hb2 (hash256_ext h2 h3 h4 h5))
  | .const c₁ us₁, .const c₂ us₂, hb1, hb2, heq => by
    obtain ⟨_, _, h2, _, h4, h5, h6, h7⟩ := block64_eq (hH _ _ heq)
    have hc := congrArg BitVec.toNat h2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1.1, Nat.mod_eq_of_lt hb2.1] at hc
    rw [hc, lvlListHash_inj hH hb1.2 hb2.2 (hash256_ext h4 h5 h6 h7)]
  | .app f₁ a₁, .app f₂ a₂, hb1, hb2, heq => by
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq (hH _ _ heq)
    obtain ⟨hf, ha⟩ := hashPair_inj hH (hash256_ext h2 h3 h4 h5)
    rw [exprHash_inj hH env hb1.1 hb2.1 hf, exprHash_inj hH env hb1.2 hb2.2 ha]
  | .lam t₁ b₁, .lam t₂ b₂, hb1, hb2, heq => by
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq (hH _ _ heq)
    obtain ⟨ht, hb⟩ := hashPair_inj hH (hash256_ext h2 h3 h4 h5)
    rw [exprHash_inj hH env hb1.1 hb2.1 ht, exprHash_inj hH env hb1.2 hb2.2 hb]
  | .forallE t₁ b₁, .forallE t₂ b₂, hb1, hb2, heq => by
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq (hH _ _ heq)
    obtain ⟨ht, hb⟩ := hashPair_inj hH (hash256_ext h2 h3 h4 h5)
    rw [exprHash_inj hH env hb1.1 hb2.1 ht, exprHash_inj hH env hb1.2 hb2.2 hb]
  | .letE t₁ v₁ b₁, .letE t₂ v₂ b₂, hb1, hb2, heq => by
    obtain ⟨_, _, h2, h3, h4, h5, _, _⟩ := block64_eq (hH _ _ heq)
    obtain ⟨htv, hb⟩ := hashPair_inj hH (hash256_ext h2 h3 h4 h5)
    obtain ⟨ht, hv⟩ := hashPair_inj hH htv
    rw [exprHash_inj hH env hb1.1 hb2.1 ht, exprHash_inj hH env hb1.2.1 hb2.2.1 hv,
        exprHash_inj hH env hb1.2.2 hb2.2.2 hb]
  | .lit (.natVal n₁), .lit (.natVal n₂), hb1, hb2, heq => by
    have h := (block64_eq (hH _ _ heq)).2.2.1
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hn
    exact congrArg (fun k => Expr.lit (.natVal k)) hn
  | .proj s₁ i₁ x₁, .proj s₂ i₂ x₂, hb1, hb2, heq => by
    obtain ⟨_, _, h2, h3, h4, h5, h6, h7⟩ := block64_eq (hH _ _ heq)
    have hs := congrArg BitVec.toNat h2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1.1, Nat.mod_eq_of_lt hb2.1] at hs
    have hi := congrArg BitVec.toNat h3
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1.2.1, Nat.mod_eq_of_lt hb2.2.1] at hi
    rw [hs, hi, exprHash_inj hH env hb1.2.2 hb2.2.2 (hash256_ext h4 h5 h6 h7)]
  | .bvar _, .fvar _, _, _, heq | .bvar _, .sort _, _, _, heq | .bvar _, .const _ _, _, _, heq
  | .bvar _, .app _ _, _, _, heq | .bvar _, .lam _ _, _, _, heq | .bvar _, .forallE _ _, _, _, heq
  | .bvar _, .letE _ _ _, _, _, heq | .bvar _, .lit _, _, _, heq | .bvar _, .proj _ _ _, _, _, heq
  | .fvar _, .bvar _, _, _, heq | .fvar _, .sort _, _, _, heq | .fvar _, .const _ _, _, _, heq
  | .fvar _, .app _ _, _, _, heq | .fvar _, .lam _ _, _, _, heq | .fvar _, .forallE _ _, _, _, heq
  | .fvar _, .letE _ _ _, _, _, heq | .fvar _, .lit _, _, _, heq | .fvar _, .proj _ _ _, _, _, heq
  | .sort _, .bvar _, _, _, heq | .sort _, .fvar _, _, _, heq | .sort _, .const _ _, _, _, heq
  | .sort _, .app _ _, _, _, heq | .sort _, .lam _ _, _, _, heq | .sort _, .forallE _ _, _, _, heq
  | .sort _, .letE _ _ _, _, _, heq | .sort _, .lit _, _, _, heq | .sort _, .proj _ _ _, _, _, heq
  | .const _ _, .bvar _, _, _, heq | .const _ _, .fvar _, _, _, heq | .const _ _, .sort _, _, _, heq
  | .const _ _, .app _ _, _, _, heq | .const _ _, .lam _ _, _, _, heq | .const _ _, .forallE _ _, _, _, heq
  | .const _ _, .letE _ _ _, _, _, heq | .const _ _, .lit _, _, _, heq | .const _ _, .proj _ _ _, _, _, heq
  | .app _ _, .bvar _, _, _, heq | .app _ _, .fvar _, _, _, heq | .app _ _, .sort _, _, _, heq
  | .app _ _, .const _ _, _, _, heq | .app _ _, .lam _ _, _, _, heq | .app _ _, .forallE _ _, _, _, heq
  | .app _ _, .letE _ _ _, _, _, heq | .app _ _, .lit _, _, _, heq | .app _ _, .proj _ _ _, _, _, heq
  | .lam _ _, .bvar _, _, _, heq | .lam _ _, .fvar _, _, _, heq | .lam _ _, .sort _, _, _, heq
  | .lam _ _, .const _ _, _, _, heq | .lam _ _, .app _ _, _, _, heq | .lam _ _, .forallE _ _, _, _, heq
  | .lam _ _, .letE _ _ _, _, _, heq | .lam _ _, .lit _, _, _, heq | .lam _ _, .proj _ _ _, _, _, heq
  | .forallE _ _, .bvar _, _, _, heq | .forallE _ _, .fvar _, _, _, heq | .forallE _ _, .sort _, _, _, heq
  | .forallE _ _, .const _ _, _, _, heq | .forallE _ _, .app _ _, _, _, heq | .forallE _ _, .lam _ _, _, _, heq
  | .forallE _ _, .letE _ _ _, _, _, heq | .forallE _ _, .lit _, _, _, heq | .forallE _ _, .proj _ _ _, _, _, heq
  | .letE _ _ _, .bvar _, _, _, heq | .letE _ _ _, .fvar _, _, _, heq | .letE _ _ _, .sort _, _, _, heq
  | .letE _ _ _, .const _ _, _, _, heq | .letE _ _ _, .app _ _, _, _, heq | .letE _ _ _, .lam _ _, _, _, heq
  | .letE _ _ _, .forallE _ _, _, _, heq | .letE _ _ _, .lit _, _, _, heq | .letE _ _ _, .proj _ _ _, _, _, heq
  | .lit _, .bvar _, _, _, heq | .lit _, .fvar _, _, _, heq | .lit _, .sort _, _, _, heq
  | .lit _, .const _ _, _, _, heq | .lit _, .app _ _, _, _, heq | .lit _, .lam _ _, _, _, heq
  | .lit _, .forallE _ _, _, _, heq | .lit _, .letE _ _ _, _, _, heq | .lit _, .proj _ _ _, _, _, heq
  | .proj _ _ _, .bvar _, _, _, heq | .proj _ _ _, .fvar _, _, _, heq | .proj _ _ _, .sort _, _, _, heq
  | .proj _ _ _, .const _ _, _, _, heq | .proj _ _ _, .app _ _, _, _, heq | .proj _ _ _, .lam _ _, _, _, heq
  | .proj _ _ _, .forallE _ _, _, _, heq | .proj _ _ _, .letE _ _ _, _, _, heq | .proj _ _ _, .lit _, _, _, heq => by
    have ht := exprHash_tag_eq hH env heq
    simp [exprTag] at ht

/-! ## 4. Binary Merkle Trees (`EnvRoot`, `lvlRoot`, `exprRoot`, `cutRoot`, `portRoot`) -/

/-- Binary Merkle tree of depth `d` covering `2^d` leaves (`left` covers `0 .. 2^(d-1)-1`,
`right` covers `2^(d-1) .. 2^d-1`, matching `R_4: build_table_tree`). -/
inductive MerkleTree (H : Sponge64) : Nat → Type where
  | leaf (h : Hash256) : MerkleTree H 0
  | branch {d : Nat} (l r : MerkleTree H d) : MerkleTree H (d + 1)

def MerkleTree.root {H : Sponge64} : {d : Nat} → MerkleTree H d → Hash256
  | 0, .leaf h => h
  | _ + 1, .branch l r => hashPair H l.root r.root

def MerkleTree.getLeaf {H : Sponge64} : {d : Nat} → MerkleTree H d → Nat → Hash256
  | 0, .leaf h, _ => h
  | d + 1, .branch l r, idx =>
    if idx < 2 ^ d then l.getLeaf idx else r.getLeaf (idx - 2 ^ d)

/-- Bottom-up Merkle path climb (`R_1: merkle_climb`), shifting `idx` right by 1 bit per level. -/
def merkleClimb (H : Sponge64) : Hash256 → Nat → List Hash256 → Hash256
  | cur, _, [] => cur
  | cur, idx, sib :: rest =>
    let parent := if idx % 2 = 0 then hashPair H cur sib else hashPair H sib cur
    merkleClimb H parent (idx / 2) rest

theorem merkleClimb_append (H : Sponge64) :
    ∀ (p₁ p₂ : List Hash256) (cur : Hash256) (idx : Nat),
      merkleClimb H cur idx (p₁ ++ p₂) =
        merkleClimb H (merkleClimb H cur idx p₁) (idx / 2 ^ p₁.length) p₂
  | [], p₂, cur, idx => by simp [merkleClimb]
  | sib :: rest, p₂, cur, idx => by
    simp only [List.cons_append, merkleClimb, List.length_cons]
    rw [merkleClimb_append H rest p₂ _ (idx / 2)]
    congr 1
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ rest.length), ← Nat.pow_succ]

theorem merkleClimb_mask_high (H : Sponge64) :
    ∀ (path : List Hash256) (cur : Hash256) (idx : Nat),
      idx ≥ 2 ^ path.length → idx < 2 ^ (path.length + 1) →
      merkleClimb H cur (idx - 2 ^ path.length) path = merkleClimb H cur idx path
  | [], cur, _, _, _ => rfl
  | sib :: rest, cur, idx, hge, hlt => by
    simp only [List.length_cons] at hge hlt ⊢
    have hpow : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (rest.length + 1 + 1) = 2 * (2 * 2 ^ rest.length) := by
      rw [Nat.pow_succ, hpow, Nat.mul_comm]
    let k := 2 ^ rest.length
    have hge' : idx ≥ 2 * k := by simpa only [k, hpow] using hge
    have hlt' : idx < 2 * (2 * k) := by simpa only [k, hpow2] using hlt
    have hmod : (idx - 2 ^ (rest.length + 1)) % 2 = idx % 2 := by
      rw [hpow]; change (idx - 2 * k) % 2 = idx % 2; omega
    have hdiv : (idx - 2 ^ (rest.length + 1)) / 2 = idx / 2 - 2 ^ rest.length := by
      rw [hpow]; change (idx - 2 * k) / 2 = idx / 2 - k; omega
    have hge_half : idx / 2 ≥ 2 ^ rest.length := by
      change idx / 2 ≥ k; omega
    have hlt_half : idx / 2 < 2 ^ (rest.length + 1) := by
      rw [hpow]; change idx / 2 < 2 * k; omega
    simp only [merkleClimb, hmod, hdiv]
    exact merkleClimb_mask_high H rest _ (idx / 2) hge_half hlt_half

-- Note: Soundness of `merkleClimb` (`R_1` / `R_2`) is proved non-vacuously under finite-query
-- `SpongeInjOn H Q` in `PanZk.ZkLean.SemVmBookSound.merkleClimb_sound_on` (never global
-- `SpongeCollisionFree H`).

/-! ## 5. Strict Rank Well-Foundedness (Fable `T1` & `T2`), Salted Bus-Port `ModusPonens`, and `ReflectsCode` -/

/-- A ranked derivation step in `ZkLeanSemVm`: each step `s` carries an explicit natural rank
`s.rank`, asserts a valid kernel judgement once all its premises hold, and enforces strict
`p.rank < s.rank` on every premise `p` (`R_13: get_premise`). -/
structure RankedStep (Judgement : Type) where
  rank : Nat
  claim : Judgement
  premises : List Nat
  deriving Repr

/-- Local validity of a table `steps` of `RankedStep`s:
1. **Strict `< me` rank (`Fable T1`):** Every premise index `p ∈ s.premises` points to a real
   step in `steps` (never unconstrained `initial_arena`, **`Fable T2`**) with `steps[p].rank < s.rank`.
2. **Local rule soundness:** Whenever every premise `p ∈ s.premises` satisfies `Valid`, `s.claim`
   satisfies `Valid`. -/
def RankedTableOk {J : Type} (Valid : J → Prop) (steps : Array (RankedStep J)) : Prop :=
  ∀ i (hi : i < steps.size),
    (∀ p ∈ steps[i].premises, ∃ hp : p < steps.size, steps[p].rank < steps[i].rank) ∧
    ((∀ p ∈ steps[i].premises, ∀ hp : p < steps.size, Valid steps[p].claim) → Valid steps[i].claim)

/-- **Fable `T1`/`T2` Well-Founded Derivation Soundness (`rankedTable_sound`):**
Strict `< me` rank on rule-owned step rows implies every step's judgement holds, regardless of
physical array order or DAG sharing. -/
theorem rankedTable_sound {J : Type} {Valid : J → Prop} {steps : Array (RankedStep J)}
    (hok : RankedTableOk Valid steps) :
    ∀ i (hi : i < steps.size), Valid steps[i].claim := by
  suffices H : ∀ r i (hi : i < steps.size), steps[i].rank = r → Valid steps[i].claim from
    fun i hi => H steps[i].rank i hi rfl
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro i hi hr
    obtain ⟨hlt, hrule⟩ := hok i hi
    apply hrule
    intro p hp hpBounds
    obtain ⟨_, hpr⟩ := hlt p hp
    rw [hr] at hpr
    exact ih steps[p].rank hpr p hpBounds rfl

/-- **Adversarial Negative Theorem (`tooth_cyclic_derivation_unsat`, Fable `T1`):**
A 2-cycle derivation `A :- B, B :- A` (step `i` citing premise `j` and step `j` citing premise `i`)
can NEVER satisfy `RankedTableOk`, even if `A → B` and `B → A` hold locally (e.g. `False :- False`). -/
theorem tooth_cyclic_derivation_unsat {J : Type} (Valid : J → Prop) (steps : Array (RankedStep J))
    (i j : Nat) (hi : i < steps.size) (hj : j < steps.size)
    (hij : j ∈ steps[i].premises) (hji : i ∈ steps[j].premises) :
    ¬ RankedTableOk Valid steps := by
  intro hok
  obtain ⟨_, hlt1⟩ := (hok i hi).1 j hij
  obtain ⟨_, hlt2⟩ := (hok j hj).1 i hji
  omega

/-- **Adversarial Negative Theorem 2 (`tooth_self_loop_unsat`, Fable `T1`):**
A self-referential step `A :- A` (`i ∈ steps[i].premises`) is unconditionally rejected. -/
theorem tooth_self_loop_unsat {J : Type} (Valid : J → Prop) (steps : Array (RankedStep J))
    (i : Nat) (hi : i < steps.size) (hii : i ∈ steps[i].premises) :
    ¬ RankedTableOk Valid steps :=
  tooth_cyclic_derivation_unsat Valid steps i i hi hi hii hii

/-- Salted 256-bit `DRGLINK/BUS/v1` commitment (`R_3: bus_port_chain` prefix):
`sh = H("DRGLINK/", "BUS/v1\0\0", schema, salt0, salt1, salt2, salt3, 4)`
`commit = H(sh0, sh1, sh2, sh3, w0, w1, w2, w3)`. -/
def busPortCommit256 (H : Sponge64) (schema : BitVec 64) (witness salt : Hash256) : Hash256 :=
  let sh := H (domDrgLinkA, domDrgLinkB, schema, salt.1, salt.2.1, salt.2.2.1, salt.2.2.2, 4#64)
  hashPair H sh witness

private theorem busPortCommit256_inj {H : Sponge64} (hH : SpongeCollisionFree H)
    {schema₁ schema₂ : BitVec 64} {w₁ s₁ w₂ s₂ : Hash256}
    (heq : busPortCommit256 H schema₁ w₁ s₁ = busPortCommit256 H schema₂ w₂ s₂) :
    schema₁ = schema₂ ∧ w₁ = w₂ ∧ s₁ = s₂ := by
  obtain ⟨hsh, hw⟩ := hashPair_inj hH heq
  obtain ⟨_, _, hsc, hs0, hs1, hs2, hs3, _⟩ := block64_eq (hH _ _ hsh)
  exact ⟨hsc, hw, hash256_ext hs0 hs1 hs2 hs3⟩

/-- Legacy compatibility shim under the uninhabited `SpongeCollisionFree H` predicate.
Do NOT cite as security evidence; use `modusPonens_busLink48_sound_on` below instead. -/
theorem modusPonens_busLink_sound {H : Sponge64} (hH : SpongeCollisionFree H)
    (env : Env) (schema : BitVec 64) (P₁ P₂ Q pfImp pfHyp : Expr) (salt₁ salt₂ : Hash256)
    (hb1 : exprBounded64 P₁) (hb2 : exprBounded64 P₂)
    (hClosedQ : Q.bvarRange = 0)
    (hCert1 : HasType ⟨env, []⟩ [] pfImp (.forallE P₁ Q))
    (hCert2 : HasType ⟨env, []⟩ [] pfHyp P₂)
    (hLink : busPortCommit256 H schema (exprHash H env P₁) salt₁ =
             busPortCommit256 H schema (exprHash H env P₂) salt₂) :
    P₁ = P₂ ∧ HasType ⟨env, []⟩ [] (.app pfImp pfHyp) Q := by
  obtain ⟨_, hwh, _⟩ := busPortCommit256_inj hH hLink
  have hP : P₁ = P₂ := exprHash_inj hH env hb1 hb2 hwh
  subst hP
  have happ := HasType.app hCert1 hCert2
  have hinst : Expr.inst1 Q pfHyp = Q := Expr.instAt_of_range_le Q 0 pfHyp (by omega)
  rw [hinst] at happ
  exact ⟨rfl, happ⟩

/-- Salted 48-byte (`384`-bit, tagged `6#64`) `DRGLINK/BUS/v1` commitment computed by
`R_3: bus_port_chain` (`SemVmBook.lean:979-985`, `panzk-zkvm/src/lib.rs:116-152`). -/
def drglinkBusCommit48 (H : Sponge64) (schema : BitVec 64) (witness salt : Hash256) : Digest48 :=
  let sh := H (domDrgLinkA, domDrgLinkB, schema, salt.1, salt.2.1, salt.2.2.1, salt.2.2.2, 6#64)
  let cLo := hashPair H sh witness
  let cHi := H (domDrgLinkA ^^^ 1#64, schema,
    witness.1 ^^^ salt.1, witness.2.1 ^^^ salt.2.1,
    witness.2.2.1 ^^^ salt.2.2.1, witness.2.2.2 ^^^ salt.2.2.2,
    cLo.1, cLo.2.1)
  ⟨cLo, cHi.1, cHi.2.1⟩

/-- The two finite 64-byte sponge blocks needed to authenticate `drglinkBusCommit48` (`sh`, `cLo`). -/
def drglinkBusCommit48Blocks (H : Sponge64) (schema : BitVec 64) (witness salt : Hash256) : List Block64 :=
  let bSh : Block64 := (domDrgLinkA, domDrgLinkB, schema, salt.1, salt.2.1, salt.2.2.1, salt.2.2.2, 6#64)
  [bSh, hashPairBlock (H bSh) witness]

/-- Non-vacuous finite-`Q` injectivity of the shipped 48-byte `drglinkBusCommit48` (`REVIEW_06 H-1`). -/
theorem drglinkBusCommit48_inj_on {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q)
    {schema₁ schema₂ : BitVec 64} {w₁ s₁ w₂ s₂ : Hash256}
    (hQ1 : ∀ b ∈ drglinkBusCommit48Blocks H schema₁ w₁ s₁, Q b)
    (hQ2 : ∀ b ∈ drglinkBusCommit48Blocks H schema₂ w₂ s₂, Q b)
    (heq : drglinkBusCommit48 H schema₁ w₁ s₁ = drglinkBusCommit48 H schema₂ w₂ s₂) :
    schema₁ = schema₂ ∧ w₁ = w₂ ∧ s₁ = s₂ := by
  unfold drglinkBusCommit48 at heq
  have hlo : hashPair H (H (domDrgLinkA, domDrgLinkB, schema₁, s₁.1, s₁.2.1, s₁.2.2.1, s₁.2.2.2, 6#64)) w₁ =
      hashPair H (H (domDrgLinkA, domDrgLinkB, schema₂, s₂.1, s₂.2.1, s₂.2.2.1, s₂.2.2.2, 6#64)) w₂ :=
    congrArg Digest48.lo heq
  obtain ⟨hsh, hw⟩ := hH.hashPair_inj
    (hQ1 _ (by simp [drglinkBusCommit48Blocks]))
    (hQ2 _ (by simp [drglinkBusCommit48Blocks])) hlo
  have hB := hH _ _ (hQ1 _ (by simp [drglinkBusCommit48Blocks])) (hQ2 _ (by simp [drglinkBusCommit48Blocks])) hsh
  obtain ⟨_, _, hsc, hs0, hs1, hs2, hs3, _⟩ := block64_eq hB
  exact ⟨hsc, hw, hash256_ext hs0 hs1 hs2 hs3⟩

/-- **Non-Vacuous 48-Byte `DRGLINK/BUS/v1` Collision-or-Injectivity Theorem (`REVIEW_06 H-1`).** -/
theorem drglinkBusCommit48_or_collision (H : Sponge64)
    (schema₁ schema₂ : BitVec 64) (w₁ s₁ w₂ s₂ : Hash256)
    (heq : drglinkBusCommit48 H schema₁ w₁ s₁ = drglinkBusCommit48 H schema₂ w₂ s₂) :
    CollisionAmong H (fun b => b ∈ drglinkBusCommit48Blocks H schema₁ w₁ s₁ ∨
                               b ∈ drglinkBusCommit48Blocks H schema₂ w₂ s₂) ∨
    (schema₁ = schema₂ ∧ w₁ = w₂ ∧ s₁ = s₂) := by
  rcases collisionAmong_or_injOn H (fun b => b ∈ drglinkBusCommit48Blocks H schema₁ w₁ s₁ ∨
      b ∈ drglinkBusCommit48Blocks H schema₂ w₂ s₂) with hCol | hInj
  · exact Or.inl hCol
  · exact Or.inr (drglinkBusCommit48_inj_on hInj (fun _ hb => Or.inl hb) (fun _ hb => Or.inr hb) heq)

/-- **Non-Vacuous Multi-ZKP 48-Byte Bus-Port Linking (`modusPonens_busLink48_sound_on`, `REVIEW_06 H-1`):**
Over the shipped 48-byte `drglinkBusCommit48` (`R_3`) and any finite query set `Q` on which `exprHash`
is collision-free (supplied by `SemVmBookSound.exprHash_inj_on`), either a finite `CollisionAmong H Q`
occurs or `P₁ = P₂` and `QGoal` has a closed inhabitant `HasType ⟨env, []⟩ [] (.app pfImp pfHyp) QGoal`. -/
theorem modusPonens_busLink48_sound_on {H : Sponge64} {Q : Block64 → Prop}
    (env : Env) (schema : BitVec 64) (P₁ P₂ QGoal pfImp pfHyp : Expr) (salt₁ salt₂ : Hash256)
    (hQ1 : ∀ b ∈ drglinkBusCommit48Blocks H schema (exprHash H env P₁) salt₁, Q b)
    (hQ2 : ∀ b ∈ drglinkBusCommit48Blocks H schema (exprHash H env P₂) salt₂, Q b)
    (hExprInj : SpongeInjOn H Q → exprHash H env P₁ = exprHash H env P₂ → P₁ = P₂)
    (hClosedQ : QGoal.bvarRange = 0)
    (hCert1 : HasType ⟨env, []⟩ [] pfImp (.forallE P₁ QGoal))
    (hCert2 : HasType ⟨env, []⟩ [] pfHyp P₂)
    (hLink : drglinkBusCommit48 H schema (exprHash H env P₁) salt₁ =
             drglinkBusCommit48 H schema (exprHash H env P₂) salt₂) :
    CollisionAmong H Q ∨ (P₁ = P₂ ∧ HasType ⟨env, []⟩ [] (.app pfImp pfHyp) QGoal) := by
  rcases collisionAmong_or_injOn H Q with hCol | hInj
  · exact Or.inl hCol
  · refine Or.inr ?_
    obtain ⟨_, hwh, _⟩ := drglinkBusCommit48_inj_on hInj hQ1 hQ2 hLink
    have hP : P₁ = P₂ := hExprInj hInj hwh
    subst hP
    have happ := HasType.app hCert1 hCert2
    have hinst : Expr.inst1 QGoal pfHyp = QGoal := Expr.instAt_of_range_le QGoal 0 pfHyp (by omega)
    rw [hinst] at happ
    exact ⟨rfl, happ⟩

/-- **Non-Vacuous Code-Reflection Soundness (`reflectsCode_upgradeFloor_sound_on`, `REVIEW_06 H-1`):**
Trace-scoped `CollisionAmong H Q ∨ ...` replacement with zero `SpongeCollisionFree` hypothesis. -/
theorem reflectsCode_upgradeFloor_sound_on {H : Sponge64} {Q : Block64 → Prop}
    (env : Env) (floorHead : Nat) (code goal pf : Expr)
    (hExprInj : SpongeInjOn H Q →
      exprHash H env goal = exprHash H env (.app (.const floorHead []) code) →
      goal = .app (.const floorHead []) code)
    (hNF : isCtorNF env code = true)
    (hGoalHash : exprHash H env goal = exprHash H env (.app (.const floorHead []) code))
    (hTyped : HasType ⟨env, []⟩ [] pf goal) :
    CollisionAmong H Q ∨
      (code.bvarRange = 0 ∧ code.hasFVar = false ∧ isCtorNF env code = true ∧
        HasType ⟨env, []⟩ [] pf (.app (.const floorHead []) code)) := by
  rcases collisionAmong_or_injOn H Q with hCol | hInj
  · exact Or.inl hCol
  · refine Or.inr ?_
    have hEq : goal = .app (.const floorHead []) code := hExprInj hInj hGoalHash
    subst hEq
    obtain ⟨hc1, hc2, _⟩ := isCtorNF_closed env code hNF
    exact ⟨hc1, hc2, hNF, hTyped⟩

end ZkLeanSpec

/-! ## 6. Universal Rule-Hiding `ZkHolSemVm` Sorted-Uniqueness & Derivation Soundness -/

section ZkHolSpec

open PanZk.ZkHol
open PanZk.HolMeta

/-- Strict 128-bit lexicographic order on packed 2-word HOL `Node`s (`R_5: hol_sort`). -/
def packNodeWords (n : Node) : Nat × Nat :=
  (n.tag.toNat + 256 * n.rng.toNat + 4294967296 * n.a.toNat,
   n.b.toNat + 4294967296 * n.c.toNat)

def lexLt128 (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

theorem lexLt128_trans {p q r : Nat × Nat} (h1 : lexLt128 p q) (h2 : lexLt128 q r) :
    lexLt128 p r := by
  unfold lexLt128 at *
  omega

theorem lexLt128_ne {p q : Nat × Nat} (h : lexLt128 p q) : p ≠ q := by
  intro heq; subst heq; unfold lexLt128 at h; omega

theorem packNodeWords_eq_of_view_eq {n₁ n₂ : Node}
    (hok₁ : n₁.view ≠ .bad) (hrng : n₁.rng = n₂.rng)
    (hUnusedZero : (n₁.view = n₂.view) → n₁.a = n₂.a ∧ n₁.b = n₂.b ∧ n₁.c = n₂.c)
    (hv : n₁.view = n₂.view) : packNodeWords n₁ = packNodeWords n₂ := by
  obtain ⟨ha, hb, hc⟩ := hUnusedZero hv
  have viewTag : ∀ r : Node, r.view ≠ .bad →
      r.tag.toNat = match r.view with
        | .tyvar _ => 0 | .tyop0 _ => 1 | .tyop1 _ _ => 2 | .tyop2 _ _ _ => 3
        | .const _ _ => 4 | .fvar _ _ => 5 | .bvar _ _ => 6 | .app _ _ _ => 7
        | .abs _ _ _ => 8 | .hnil => 9 | .hcons _ _ => 10 | .bad => 99 := by
    intro r hr
    unfold Node.view at hr ⊢
    match ht : r.tag.toNat with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
    | _ + 11 => simp [ht] at hr
  have hok₂ : n₂.view ≠ .bad := hv ▸ hok₁
  have htag : n₁.tag.toNat = n₂.tag.toNat := by
    rw [viewTag n₁ hok₁, viewTag n₂ hok₂, hv]
  simp [packNodeWords, htag, hrng, ha, hb, hc]

/-- Pairwise strict 128-bit sortedness of a list of word pairs (`R_5: hol_sort` chain). -/
def StrictlySorted128 : List (Nat × Nat) → Prop
  | [] | [_] => True
  | x :: y :: rest => lexLt128 x y ∧ StrictlySorted128 (y :: rest)

theorem strictlySorted128_head_lt :
    ∀ {x : Nat × Nat} {ys : List (Nat × Nat)}, StrictlySorted128 (x :: ys) → ∀ z ∈ ys, lexLt128 x z
  | _, [], _, _, hz => nomatch hz
  | x, y :: rest, ⟨hxy, hrest⟩, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact hxy
    · exact lexLt128_trans hxy (strictlySorted128_head_lt hrest z hmem)

theorem strictlySorted128_nodup :
    ∀ {xs : List (Nat × Nat)}, StrictlySorted128 xs → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hs =>
    List.nodup_cons.mpr
      ⟨fun hmem => lexLt128_ne (strictlySorted128_head_lt hs x hmem) rfl,
       strictlySorted128_nodup (by cases xs with | nil => trivial | cons _ _ => exact hs.2)⟩

/-- **Soundness of universal rule-hiding `ZkHolSemVm`:**
When `checkDag D = true` (enforced in-circuit across `R_4: hol_node`, `R_5: hol_sort`,
`R_6: hol_memo`, `R_7: hol_step` with private rule selectors and strict `p0 < k, p1 < k`) and step
`target` exports `(hyps, concl)`, the sequent is derivable in HOL (`Deriv (axsOf D)`)! -/
theorem zkHolSemVm_exports_sound (D : Dag) (hyps concl : Nat)
    (hdag : checkDag D = true)
    (hexp : D.steps.any (fun s => s.hyps == hyps && s.concl == concl) = true) :
    Deriv (axsOf D) (decL D.w.ar D.w.tb hyps) (decTm D.w.ar D.w.tb concl) := by
  apply zkHolDag_exports_sound
  unfold exports
  simp [hdag, hexp]

end ZkHolSpec

/-! ## 7. Single-Source `SemBook` Region Programs (`zkLeanSemBook` & `zkHolSemBook`) -/

section Books

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- Type-safe 8-word 1-block 64-byte `TurboShake12` sponge helper (`SP.hash64`). -/
def hash8 (c w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : SP (Nat × Nat × Nat × Nat) :=
  SP.hash64 c [w0, w1, w2, w3, w4, w5, w6, w7]

/-- Trap when mask `okMask` is false (`0`). -/
def requireMask (okMask : Nat) : SP Unit := do
  let bad ← SP.not okMask
  SP.trapIf bad

/-- Trap when `cond` mask is active (`!0`) and `okMask` is false (`0`). -/
def requireWhen (cond okMask : Nat) : SP Unit := do
  let bad ← SP.not okMask
  let trig ← SP.and cond bad
  SP.trapIf trig

/-- Trap unless `a == b`. -/
def requireEq (a b : Nat) : SP Unit := do
  let d ← SP.xor a b
  let bad ← SP.neZero d
  SP.trapIf bad

/-- Trap when `cond` is active unless `a == b`. -/
def requireEqWhen (cond a b : Nat) : SP Unit := do
  let d ← SP.xor a b
  let m ← SP.and cond d
  let bad ← SP.neZero m
  SP.trapIf bad

/-- **Hard Fable `T1` guard:** Trap unless `a < b` (`BitVec.ult`). -/
def requireLt (a b : Nat) : SP Unit := do
  let ok ← SP.ltu a b
  requireMask ok

/-- Conditional `a < b` guard when `cond` mask is active. -/
def requireLtWhen (cond a b : Nat) : SP Unit := do
  let ok ← SP.ltu a b
  requireWhen cond ok

/-- Unsigned `a <= b` mask (`!(b < a)`). -/
def leMask (a b : Nat) : SP Nat := do
  let gt ← SP.ltu b a
  SP.not gt

/-- Unsigned `max a b`. -/
def maxU (a b : Nat) : SP Nat := do
  let lt ← SP.ltu a b
  SP.mux lt b a

/-- Saturating `a - 1` (`0` when `a == 0`). -/
def sub1Sat (a : Nat) : SP Nat := do
  let nz ← SP.neZero a
  let dec ← SP.subK a 1#64
  let z ← SP.const 0#64
  SP.mux nz dec z

/-- Trap unless two 256-bit (`4 × u64`) digests are bit-for-bit equal. -/
def requireHashEq (a b : Nat × Nat × Nat × Nat) : SP Unit := do
  let d0 ← SP.xor a.1 b.1
  let d1 ← SP.xor a.2.1 b.2.1
  let d2 ← SP.xor a.2.2.1 b.2.2.1
  let d3 ← SP.xor a.2.2.2 b.2.2.2
  let o01 ← SP.or d0 d1
  let o23 ← SP.or d2 d3
  let o ← SP.or o01 o23
  let bad ← SP.neZero o
  SP.trapIf bad

/-- Conditional 256-bit digest equality check when `cond` mask is active. -/
def requireHashEqWhen (cond : Nat) (a b : Nat × Nat × Nat × Nat) : SP Unit := do
  let d0 ← SP.xor a.1 b.1
  let d1 ← SP.xor a.2.1 b.2.1
  let d2 ← SP.xor a.2.2.1 b.2.2.1
  let d3 ← SP.xor a.2.2.2 b.2.2.2
  let o01 ← SP.or d0 d1
  let o23 ← SP.or d2 d3
  let o ← SP.or o01 o23
  let bad ← SP.neZero o
  let trig ← SP.and cond bad
  SP.trapIf trig

/-- Low 32 bits and high 32 bits of a 64-bit word. -/
def split32 (w : Nat) : SP (Nat × Nat) := do
  let m32 ← SP.const 0xFFFFFFFF#64
  let lo ← SP.and w m32
  let hi ← SP.shr w 32
  return (lo, hi)

/-- Pack two 32-bit values `(lo, hi)` into `lo | (hi << 32)`. -/
def pack32 (lo hi : Nat) : SP Nat := do
  let m32 ← SP.const 0xFFFFFFFF#64
  let loM ← SP.and lo m32
  let hiS ← SP.shl hi 32
  SP.or loM hiS

/-- 5-bit binary shift cascade computing `1 << (d & 31)` without trapping. -/
def pow2Shift5 (d : Nat) : SP Nat := do
  let one ← SP.const 1#64
  let two ← SP.const 2#64
  let b0 ← SP.bit0 d
  let s0 ← SP.mux b0 two one
  let b1 ← SP.bit0 (← SP.shr d 1)
  let s1 ← SP.mux b1 (← SP.shl s0 2) s0
  let b2 ← SP.bit0 (← SP.shr d 2)
  let s2 ← SP.mux b2 (← SP.shl s1 4) s1
  let b3 ← SP.bit0 (← SP.shr d 3)
  let s3 ← SP.mux b3 (← SP.shl s2 8) s2
  let b4 ← SP.bit0 (← SP.shr d 4)
  SP.mux b4 (← SP.shl s3 16) s3

/-- Compute `1 << d` (`2^d`) for `d < 30`, trapping unless `d < 30`. -/
def pow2Lt30 (d : Nat) : SP Nat := do
  requireLt d (← SP.const 30#64)
  pow2Shift5 d

/-! ### 7a. `zkLeanSemBook` Regions (`R_0 .. R_15`) -/

/-- **`R_1: merkle_climb`** (`cost = 1`): climbs `depth` binary `TurboShake12` Merkle levels from
`curHashPtr` (`arg0`) using `(depth | (idx << 16), pathPtr)` at `arg1`, trapping if `(idx >> depth) ≠ 0`. -/
def zlMerkleClimbSrc : SemSrc := SP.region 1 "merkle_climb" 1 do
  let one ← SP.const 1#64
  let selfId ← SP.const 1#64
  let m16 ← SP.const 0xFFFF#64
  let curPtr ← SP.arg0
  let stPtr ← SP.arg1
  let (depthIdx, pathPtr) ← SP.consRead one stPtr
  let depth ← SP.and depthIdx m16
  let idx ← SP.shr depthIdx 16
  let cont ← SP.neZero depth
  let done ← SP.isZero depth
  let z ← SP.const 0#64
  requireEqWhen done idx z
  let (c0, c1, c2, c3) ← SP.hashRead cont curPtr
  let (sibPtr, nextPath) ← SP.consRead cont pathPtr
  let (s0, s1, s2, s3) ← SP.hashRead cont sibPtr
  let isRight ← SP.bit0 idx
  let l0 ← SP.mux isRight s0 c0
  let r0 ← SP.mux isRight c0 s0
  let l1 ← SP.mux isRight s1 c1
  let r1 ← SP.mux isRight c1 s1
  let l2 ← SP.mux isRight s2 c2
  let r2 ← SP.mux isRight c2 s2
  let l3 ← SP.mux isRight s3 c3
  let r3 ← SP.mux isRight c3 s3
  let (p0, p1, p2, p3) ← hash8 cont l0 l1 l2 l3 r0 r1 r2 r3
  let pPtr ← SP.hashAlloc cont p0 p1 p2 p3
  let dNext ← SP.subK depth 1#64
  let iNext ← SP.shr idx 1
  let iShift ← SP.shl iNext 16
  let nextDI ← SP.or dNext iShift
  let nextSt ← SP.consAlloc cont nextDI nextPath
  let recPtr ← SP.call cont selfId pPtr nextSt
  SP.mux cont recPtr curPtr

/-- **`R_2: merkle_open`** (`cost = 1`): verifies `leafHashPtr` (`arg0`) opens to `expRootPtr`
at `(depth | (idx << 16), pathPtr)` (`arg1`, with `(expRootPtr, _)` at `arg1 ^^^ 1`). -/
def zlMerkleOpenSrc : SemSrc := SP.region 2 "merkle_open" 1 do
  let one ← SP.const 1#64
  let climbId ← SP.const 1#64
  let leafPtr ← SP.arg0
  let reqPtr ← SP.arg1
  let gotPtr ← SP.call one climbId leafPtr reqPtr
  let req1 ← SP.xor reqPtr one
  let (expPtr, _) ← SP.consRead one req1
  let g ← SP.hashRead one gotPtr
  let e ← SP.hashRead one expPtr
  requireHashEq g e
  return one

/-- Shared salted `DRGLINK/BUS/v1` 48-byte (`6`-word, 384-bit) bus-port chain verifier (`cost = 1`):
walks `i = arg0.lo32 .. arg0.hi32 - 1` over `portArrPtr` (`(portArrPtr, accLoPtr, accHiPtr, ghPtr)`
at `arg1`), enforcing `(w0..w3) == (gh0..gh3)` on every `Export` (`dir == 0`) port, recomputing AND
verifying all 6 `u64` words `c0..c5` (`384` bits) of each salted commitment in-circuit, and folding
all 6 words into the 384-bit `(accLoPtr, accHiPtr)` accumulator. Returns final `stPtr`. -/
def mkBusPortChainSrc (regId : Nat) (nm : String) : SemSrc := SP.region regId nm 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const (BitVec.ofNat 64 regId)
  let dA ← SP.const domDrgLinkA
  let dA1 ← SP.const (domDrgLinkA ^^^ 1#64)
  let dB ← SP.const domDrgLinkB
  let six ← SP.const 6#64
  let idxCnt ← SP.arg0
  let stPtr ← SP.arg1
  let (idx, cnt) ← split32 idxCnt
  let (arrPtr, accLoPtr, accHiPtr, ghPtr) ← SP.hashRead one stPtr
  let cont ← SP.ltu idx cnt
  let slotCell ← SP.add arrPtr idx
  let (_, pPtr) ← SP.consRead cont slotCell
  let (dirSlot, schema, c4, c5) ← SP.hashRead cont pPtr
  let slotOf ← SP.shr dirSlot 1
  requireEqWhen cont slotOf idx
  let p2 ← SP.addK pPtr 2#64
  let (w0, w1, w2, w3) ← SP.hashRead cont p2
  let isExport ← SP.and cont (← SP.isZero (← SP.and dirSlot one))
  let gh ← SP.hashRead isExport ghPtr
  requireHashEqWhen isExport (w0, w1, w2, w3) gh
  let p4 ← SP.addK pPtr 4#64
  let (s0, s1, s2, s3) ← SP.hashRead cont p4
  let (sh0, sh1, sh2, sh3) ← hash8 cont dA dB schema s0 s1 s2 s3 six
  let (c0, c1, c2, c3) ← hash8 cont sh0 sh1 sh2 sh3 w0 w1 w2 w3
  let ws0 ← SP.xor w0 s0
  let ws1 ← SP.xor w1 s1
  let ws2 ← SP.xor w2 s2
  let ws3 ← SP.xor w3 s3
  let (ch0, ch1, _, _) ← hash8 cont dA1 schema ws0 ws1 ws2 ws3 c0 c1
  requireEqWhen cont c4 ch0
  requireEqWhen cont c5 ch1
  let (a0, a1, a2, a3) ← SP.hashRead cont accLoPtr
  let (a4, a5, _, _) ← SP.hashRead cont accHiPtr
  let (f0, f1, f2, f3) ← hash8 cont a0 a1 a2 a3 a4 a5 dirSlot schema
  let (n0, n1, n2, n3) ← hash8 cont f0 f1 f2 f3 c0 c1 c2 c3
  let (n4, n5, _, _) ← hash8 cont (← SP.xor f0 dA1) f1 c4 c5 dirSlot schema c0 c2
  let nextAccLo ← SP.hashAlloc cont n0 n1 n2 n3
  let nextAccHi ← SP.hashAlloc cont n4 n5 z z
  let nextSt ← SP.hashAlloc cont arrPtr nextAccLo nextAccHi ghPtr
  let idx1 ← SP.addK idx 1#64
  let nextIC ← pack32 idx1 cnt
  let recPtr ← SP.call cont selfId nextIC nextSt
  SP.mux cont recPtr stPtr

/-- **`R_3: bus_port_chain`** (`cost = 1`): 384-bit (`6`-word) bus-port chain for `zkLeanSemBook`. -/
def zlBusPortChainSrc : SemSrc := mkBusPortChainSrc 3 "bus_port_chain"

/-- **`R_4: build_table_tree`** (`cost = 1`): bottom-up binary Merkle tree builder for all four
in-VM certified tables (`kind = 0` `lvlRoot`, `1` `exprRoot`, `2` `cutRoot`, `3` `portRoot`),
enforcing `depth < 30`, `fullDepth < 30`, `depth <= fullDepth`, and `cnt <= (1 << fullDepth)`.
Eliminates Fable `T2`: no `initial_arena` cell can enter any certified table without passing its
dedicated rule region (`R_5..R_11, R_14`). -/
def zlBuildTableTreeSrc : SemSrc := SP.region 4 "build_table_tree" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const 4#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let m32 ← SP.const 0xFFFFFFFF#64
  let a0 ← SP.arg0
  let bundlePtr ← SP.arg1
  let kind ← SP.and a0 m8
  let dShift ← SP.shr a0 8
  let depth ← SP.and dShift m8
  let bShift ← SP.shr a0 16
  let baseIdx ← SP.and bShift m32
  let isBranch ← SP.neZero depth
  let isLeaf ← SP.isZero depth
  requireLt depth (← SP.const 30#64)
  let k0 ← SP.eq kind z
  let k1 ← SP.eq kind one
  let two ← SP.const 2#64
  let three ← SP.const 3#64
  let k2 ← SP.eq kind two
  let k3 ← SP.eq kind three
  let k01 ← SP.or k0 k1
  let k23 ← SP.or k2 k3
  let kValid ← SP.or k01 k23
  requireMask kValid
  -- Read `depthsWord` and `countsWord` unconditionally and enforce `cnt <= (1 << fullDepth)` (`C-01`):
  let b10 ← SP.addK bundlePtr 10#64
  let (depthsWord, countsWord) ← SP.consRead one b10
  let lvlDepth ← SP.and (← SP.shr depthsWord 8) m8
  let exprDepth ← SP.and (← SP.shr depthsWord 16) m8
  let cutDepth ← SP.and (← SP.shr depthsWord 24) m8
  let portDepth ← SP.and (← SP.shr depthsWord 32) m8
  let nL ← SP.and countsWord m16
  let nE ← SP.and (← SP.shr countsWord 16) m16
  let nCut ← SP.and (← SP.shr countsWord 32) m16
  let nPorts ← SP.shr countsWord 48
  let fullD01 ← SP.mux k1 exprDepth lvlDepth
  let fullD23 ← SP.mux k3 portDepth cutDepth
  let fullDepth ← SP.mux k23 fullD23 fullD01
  let cnt01 ← SP.mux k1 nE nL
  let cnt23 ← SP.mux k3 nPorts nCut
  let cnt ← SP.mux k23 cnt23 cnt01
  let fullCap ← pow2Lt30 fullDepth
  requireMask (← leMask depth fullDepth)
  requireMask (← leMask cnt fullCap)
  -- Branch case (`depth > 0`):
  let d1 ← SP.subK depth 1#64
  let half ← pow2Shift5 d1
  let rightBase ← SP.add baseIdx half
  let d1Sh ← SP.shl d1 8
  let kd ← SP.or kind d1Sh
  let lBaseSh ← SP.shl baseIdx 16
  let rBaseSh ← SP.shl rightBase 16
  let lArg ← SP.or kd lBaseSh
  let rArg ← SP.or kd rBaseSh
  let lPtr ← SP.call isBranch selfId lArg bundlePtr
  -- Non-port tables certify a dense prefix. Each reached left child starts at
  -- its parent's index, but the right child may be entirely out of range.
  -- Port padding contributes to the Merkle root and must still be hashed.
  let needRight ← SP.or k3 (← SP.ltu rightBase cnt)
  let rPtr ← SP.call (← SP.and isBranch needRight) selfId rArg bundlePtr
  let brPort ← SP.and isBranch k3
  let (l0, l1, l2, l3) ← SP.hashRead brPort lPtr
  let (r0, r1, r2, r3) ← SP.hashRead brPort rPtr
  let (bp0, bp1, bp2, bp3) ← hash8 brPort l0 l1 l2 l3 r0 r1 r2 r3
  let brHashPtr ← SP.hashAlloc brPort bp0 bp1 bp2 bp3
  let brOutPtr ← SP.mux k3 brHashPtr one
  -- Leaf case (`depth == 0`):
  let b11 ← SP.addK bundlePtr 11#64
  let (arrsPtr, _) ← SP.consRead isLeaf b11
  let (lvlArr, exprArr) ← SP.consRead isLeaf arrsPtr
  let arrs1 ← SP.addK arrsPtr 1#64
  let (cutArr, portArr) ← SP.consRead isLeaf arrs1
  let arr01 ← SP.mux k1 exprArr lvlArr
  let arr23 ← SP.mux k3 portArr cutArr
  let arr ← SP.mux k23 arr23 arr01
  let inB ← SP.ltu baseIdx cnt
  let act ← SP.and isLeaf inB
  let padPort ← SP.and (← SP.and isLeaf (← SP.not inB)) k3
  let padPtr ← SP.hashAlloc padPort z z z z
  let elemCell ← SP.add arr baseIdx
  let (regId, itemPtr) ← SP.consRead act elemCell
  let act0 ← SP.and act k0
  let act1 ← SP.and act k1
  let act01 ← SP.or act0 act1
  let act2 ← SP.and act k2
  let act3 ← SP.and act k3
  -- Kind 0 (`Level`: `regId == 5`) & Kind 1 (`Expr`: `regId ∈ {6, 7}`):
  -- Certify rule region AND pin `certTableArr[baseIdx]` (8 words at even `tabDPtr`) via `PointerLinkCo` (0 sponge hashes, Fable `T2` closed!):
  requireEqWhen act0 regId (← SP.const 5#64)
  let isR6 ← SP.eq regId (← SP.const 6#64)
  let isR7 ← SP.eq regId (← SP.const 7#64)
  requireWhen act1 (← SP.or isR6 isR7)
  let (itemHdr, _) ← SP.consRead act01 itemPtr
  let itemIdx ← SP.and itemHdr m32
  requireEqWhen act01 itemIdx baseIdx
  let cert01Pair ← SP.call act01 regId itemPtr bundlePtr
  let (dPtr01, hPtr01) ← SP.consRead act01 cert01Pair
  let (lvlCertArr, exprCertArr) ← SP.consRead act01 (← SP.addK bundlePtr 2#64)
  let certArr01 ← SP.mux k1 exprCertArr lvlCertArr
  let (_, tabDPtr) ← SP.consRead act01 (← SP.add certArr01 baseIdx)
  requireEqWhen act01 (← SP.bit0 tabDPtr) z
  requireHashEqWhen act01 (← SP.hashRead act01 dPtr01) (← SP.hashRead act01 tabDPtr)
  requireHashEqWhen act01 (← SP.hashRead act01 hPtr01) (← SP.hashRead act01 (← SP.addK tabDPtr 2#64))
  -- Kind 2 (`FactCut`: `regId ∈ {8, 9, 10, 11, 14}`): pin `cutCertArr[baseIdx]` (4 words at even `tabFPtr`) via `PointerLinkCo`!
  let isR8 ← SP.eq regId (← SP.const 8#64)
  let isR9 ← SP.eq regId (← SP.const 9#64)
  let isR10 ← SP.eq regId (← SP.const 10#64)
  let isR11 ← SP.eq regId (← SP.const 11#64)
  let isR14 ← SP.eq regId (← SP.const 14#64)
  let okFactReg ← SP.or (← SP.or (← SP.or isR8 isR9) (← SP.or isR10 isR11)) isR14
  requireWhen act2 okFactReg
  let factRecPtr ← SP.call act2 regId itemPtr bundlePtr
  let (cutCertArr, _) ← SP.consRead act2 (← SP.addK bundlePtr 3#64)
  let (_, tabFPtr) ← SP.consRead act2 (← SP.add cutCertArr baseIdx)
  requireEqWhen act2 (← SP.bit0 tabFPtr) z
  requireHashEqWhen act2 (← SP.hashRead act2 factRecPtr) (← SP.hashRead act2 tabFPtr)
  -- Kind 3 (`BusPort` Merkle leaf from `portArr`):
  let (dirSlot, schema, _, _) ← SP.hashRead act3 itemPtr
  let slotOf ← SP.shr dirSlot 1
  requireEqWhen act3 slotOf baseIdx
  let ip2 ← SP.addK itemPtr 2#64
  let (pw0, pw1, pw2, pw3) ← SP.hashRead act3 ip2
  let dBus ← SP.const domDrgLinkB
  let (pl0, pl1, pl2, pl3) ← hash8 act3 dBus dirSlot schema pw0 pw1 pw2 pw3 z
  let portLeafPtr ← SP.hashAlloc act3 pl0 pl1 pl2 pl3
  let leafPortOut ← SP.mux inB portLeafPtr padPtr
  let leafOutPtr ← SP.mux k3 leafPortOut one
  SP.mux isBranch brOutPtr leafOutPtr

/-- **`R_12: open_entry`** (`cost = 1`, **0 sponge hashes!**): looks up an already rule-certified
`Expr` (`hiBit == 0` in `exprCertArr`) or `Level` (`hiBit == 1` in `lvlCertArr`) via `PointerLinkCo`,
enforcing `idx < cnt` (`Fable T2` closed by `R_4`, taking authenticated `bundlePtr` directly at `arg1`!).
`arg0 = idx | (isLvl << 32)`, `arg1 = bundlePtr`. Returns even `tabDPtr`. -/
def zlOpenEntrySrc : SemSrc := SP.region 12 "open_entry" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let m16 ← SP.const 0xFFFF#64
  let a0 ← SP.arg0
  let bundlePtr ← SP.arg1
  let (idx, kindFlag) ← split32 a0
  let isLvl ← SP.neZero kindFlag
  let (_, countsWord) ← SP.consRead one (← SP.addK bundlePtr 10#64)
  let nL ← SP.and countsWord m16
  let nE ← SP.and (← SP.shr countsWord 16) m16
  let lim ← SP.mux isLvl nL nE
  requireLt idx lim
  let (lvlCertArr, exprCertArr) ← SP.consRead one (← SP.addK bundlePtr 2#64)
  let certArr ← SP.mux isLvl lvlCertArr exprCertArr
  let (_, tabDPtr) ← SP.consRead one (← SP.add certArr idx)
  requireEq (← SP.bit0 tabDPtr) z
  return tabDPtr

/-- **`R_13: get_premise`** (`cost = 1`, **0 sponge hashes!**): obtains a certified 4-word `FactRec`
`[fw0, fw1, fw2, fw3]` either by direct `SP.call` (`mode == 0`) or from rule-pinned `cutCertArr[target]`
(`mode == 1`, enforcing `target < nCut`), pinning unique `cut_idx` handles on `CTX` (`cls == 2`) and
`IS` (`cls == 6`), and **unconditionally enforcing strict `premRank < myRank` (Fable `T1` + `T2`)**! -/
def zlGetPremiseSrc : SemSrc := SP.region 13 "get_premise" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let m32 ← SP.const 0xFFFFFFFF#64
  let specPtr ← SP.arg0
  let a1 ← SP.arg1
  let (bundlePtr, myRank) ← split32 a1
  let (hdr, subPtr) ← SP.consRead one specPtr
  let mode ← SP.and hdr m8
  let target ← SP.shr hdr 8
  let isDirect ← SP.isZero mode
  let isCut ← SP.eq mode one
  requireMask (← SP.or isDirect isCut)
  let isR8 ← SP.eq target (← SP.const 8#64)
  let isR9 ← SP.eq target (← SP.const 9#64)
  let isR10 ← SP.eq target (← SP.const 10#64)
  let isR11 ← SP.eq target (← SP.const 11#64)
  let isR14 ← SP.eq target (← SP.const 14#64)
  let okDir ← SP.or (← SP.or (← SP.or isR8 isR9) (← SP.or isR10 isR11)) isR14
  requireWhen isDirect okDir
  let dirFactPtr ← SP.call isDirect target subPtr bundlePtr
  -- Cut citation (`mode == 1`): look up `cutCertArr[target]` (`0` sponge hashes, pinned by `R_4`!):
  let (_, countsWord) ← SP.consRead isCut (← SP.addK bundlePtr 10#64)
  let nCut ← SP.and (← SP.shr countsWord 32) m16
  requireLtWhen isCut target nCut
  let (cutCertArr, _) ← SP.consRead isCut (← SP.addK bundlePtr 3#64)
  let (_, cutFactPtr) ← SP.consRead isCut (← SP.add cutCertArr target)
  requireEqWhen isCut (← SP.bit0 cutFactPtr) z
  let outPtr ← SP.mux isCut cutFactPtr dirFactPtr
  -- HARD FABLE `T1` + unforgeable `CTX` (`cls = 2`) & `IS` (`cls = 6`) cut-handle checks:
  let (fw0, fw1, _, _) ← SP.hashRead one outPtr
  let premCls ← SP.and fw0 m8
  let premIsCtx ← SP.eq premCls (← SP.const 2#64)
  requireWhen premIsCtx isCut
  requireEqWhen premIsCtx (← SP.shr fw1 32) target
  let premIsIs ← SP.eq premCls (← SP.const 6#64)
  requireWhen premIsIs isCut
  requireEqWhen premIsIs (← SP.and fw1 m32) target
  let premRank ← SP.shr fw0 32
  requireLt premRank myRank
  return outPtr

/-- **`R_16: check_lvl_list_eq`** (`cost = 1`, **0 sponge hashes!**): elementwise universe-list
equivalence checker across `ListNil` (`ltag = 5`) and `ListCons` (`ltag = 6`) for `ConstLevels`
(`C-05`), rejecting equal-length universe lists with unequal level elements. -/
def zlCheckLvlListEqSrc : SemSrc := SP.region 16 "check_lvl_list_eq" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openEntId ← SP.const 12#64
  let selfId ← SP.const 16#64
  let m8 ← SP.const 0xFF#64
  let lvlFlag ← SP.const 0x100000000#64
  let a0 ← SP.arg0
  let bundlePtr ← SP.arg1
  let (uL, uR) ← split32 a0
  let diff ← SP.not (← SP.eq uL uR)
  let pL ← SP.call diff openEntId (← SP.or uL lvlFlag) bundlePtr
  let pR ← SP.call diff openEntId (← SP.or uR lvlFlag) bundlePtr
  let (mL, _, kidsL, _) ← SP.hashRead diff pL
  let (mR, _, kidsR, _) ← SP.hashRead diff pR
  let tgL ← SP.and mL m8
  let tgR ← SP.and mR m8
  requireEqWhen diff tgL tgR
  let isNil ← SP.eq tgL (← SP.const 5#64)
  let isCons ← SP.eq tgL (← SP.const 6#64)
  requireWhen diff (← SP.or isNil isCons)
  let doCons ← SP.and diff isCons
  let (hdL, tlL) ← split32 kidsL
  let (hdR, tlR) ← split32 kidsR
  let diffHd ← SP.and doCons (← SP.not (← SP.eq hdL hdR))
  let hLp ← SP.call diffHd openEntId (← SP.or hdL lvlFlag) bundlePtr
  let hRp ← SP.call diffHd openEntId (← SP.or hdR lvlFlag) bundlePtr
  let (hmL, _) ← SP.consRead diffHd hLp
  let (hmR, _) ← SP.consRead diffHd hRp
  requireEqWhen diffHd (← SP.and (← SP.shr hmL 8) one) z
  requireEqWhen diffHd (← SP.and (← SP.shr hmR 8) one) z
  requireEqWhen diffHd (← SP.shr hmL 16) (← SP.shr hmR 16)
  let recCond ← SP.and doCons (← SP.not (← SP.eq tlL tlR))
  let _ ← SP.call recCond selfId (← pack32 tlL tlR) bundlePtr
  return one

/-- **`R_5: check_lvl`** (`cost = 1`): certifies one `Level` (`ltag ∈ 0..4`) or `List Level`
(`ltag ∈ 5..6`) row at index `myIdx`, enforcing `ch1 < myIdx` and `ch2 < myIdx` (Fable `T1`) and
recomputing `(lval, hasParam, lvlHash)`. -/
def zlCheckLvlSrc : SemSrc := SP.region 5 "check_lvl" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openEntId ← SP.const 12#64
  let m8 ← SP.const 0xFF#64
  let itemPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, kids) ← SP.consRead one itemPtr
  let (myIdx, mword) ← split32 hdr
  let (ch1, ch2) ← split32 kids
  let ltag ← SP.and mword m8
  let hpShift ← SP.shr mword 8
  let hasParam ← SP.and hpShift one
  let lval ← SP.shr mword 16
  let t0 ← SP.eq ltag z
  let t1 ← SP.eq ltag one
  let t2 ← SP.eq ltag (← SP.const 2#64)
  let t3 ← SP.eq ltag (← SP.const 3#64)
  let t4 ← SP.eq ltag (← SP.const 4#64)
  let t5 ← SP.eq ltag (← SP.const 5#64)
  let t6 ← SP.eq ltag (← SP.const 6#64)
  let validTag ← SP.or (← SP.or (← SP.or t0 t1) (← SP.or t2 t3)) (← SP.or (← SP.or t4 t5) t6)
  requireMask validTag
  let use1 ← SP.or (← SP.or t1 t2) (← SP.or t3 t6)
  let use2 ← SP.or (← SP.or t2 t3) t6
  requireLtWhen use1 ch1 myIdx
  requireLtWhen use2 ch2 myIdx
  let lvlFlag ← SP.const 0x100000000#64
  let q1 ← SP.or ch1 lvlFlag
  let q2 ← SP.or ch2 lvlFlag
  let d1Ptr ← SP.call use1 openEntId q1 bundlePtr
  let d2Ptr ← SP.call use2 openEntId q2 bundlePtr
  let (m1, _) ← SP.consRead use1 d1Ptr
  let h1Ptr ← SP.addK d1Ptr 2#64
  let (h1_0, h1_1, h1_2, h1_3) ← SP.hashRead use1 h1Ptr
  let (m2, _) ← SP.consRead use2 d2Ptr
  let h2Ptr ← SP.addK d2Ptr 2#64
  let (h2_0, h2_1, h2_2, h2_3) ← SP.hashRead use2 h2Ptr
  let tg1 ← SP.and m1 m8
  let hp1 ← SP.and (← SP.shr m1 8) one
  let v1 ← SP.shr m1 16
  let tg2 ← SP.and m2 m8
  let hp2 ← SP.and (← SP.shr m2 8) one
  let v2 ← SP.shr m2 16
  -- Child kind guards: `succ/max/imax/cons` require `tg1 < 5`; `max/imax` require `tg2 < 5`; `cons` requires `tg2 ∈ {5,6}`
  requireLtWhen use1 tg1 (← SP.const 5#64)
  requireLtWhen (← SP.or t2 t3) tg2 (← SP.const 5#64)
  let tg2IsLst ← SP.or (← SP.eq tg2 (← SP.const 5#64)) (← SP.eq tg2 (← SP.const 6#64))
  requireWhen t6 tg2IsLst
  -- Recompute `hasParam` and `lval`:
  let expHp ← SP.mux (← SP.or t0 t5) z (← SP.mux t4 one (← SP.mux t1 hp1 (← SP.or hp1 hp2)))
  requireEq hasParam expHp
  let vMax ← maxU v1 v2
  let v2Zero ← SP.and (← SP.isZero v2) (← SP.isZero hp2)
  let vImax ← SP.mux v2Zero z vMax
  let v1Inc ← SP.addK v1 1#64
  let v2Inc ← SP.addK v2 1#64
  let expVal ← SP.mux (← SP.or t0 t5) z
    (← SP.mux t1 v1Inc (← SP.mux t2 vMax (← SP.mux t3 vImax (← SP.mux t4 ch1 v2Inc))))
  requireEq lval expVal
  -- Compute canonical `lvlHash`:
  let (p0, p1, p2, p3) ← hash8 use2 h1_0 h1_1 h1_2 h1_3 h2_0 h2_1 h2_2 h2_3
  let a2 ← SP.mux t4 ch1 (← SP.mux t1 h1_0 (← SP.mux use2 p0 z))
  let a3 ← SP.mux t1 h1_1 (← SP.mux use2 p1 z)
  let a4 ← SP.mux t1 h1_2 (← SP.mux use2 p2 z)
  let a5 ← SP.mux t1 h1_3 (← SP.mux use2 p3 z)
  let dN ← SP.const domLvlNode
  let (lh0, lh1, lh2, lh3) ← hash8 one dN ltag a2 a3 a4 a5 z z
  let dPtr ← SP.hashAlloc one mword z kids z
  let hPtr ← SP.hashAlloc one lh0 lh1 lh2 lh3
  SP.consAlloc one dPtr hPtr

/-- **`R_6: check_expr_leaf`** (`cost = 1`): certifies leaf `Expr` rows (`bvar=0, fvar=1, sort=2,
const=3, lit=8, opaque_env_subterm=10`), authenticating `ConstKind.ctor` in `EnvRoot` whenever
`isCtorNF == 1` (Fable `T3`), and authenticating `opaque_env_subterm` in `EnvRoot` ($O(1)$ lazy
handles for uninspected library subterms). -/
def zlCheckExprLeafSrc : SemSrc := SP.region 6 "check_expr_leaf" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openId ← SP.const 2#64
  let openEntId ← SP.const 12#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let itemPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, mword, d1, aux) ← SP.hashRead one itemPtr
  let (_myIdx, _) ← split32 hdr
  let item2 ← SP.addK itemPtr 2#64
  let (_, envPathPtr) ← SP.consRead one item2
  let etag ← SP.and mword m8
  let fvBit ← SP.and (← SP.shr mword 8) one
  let lpBit ← SP.and (← SP.shr mword 9) one
  let nfBit ← SP.and (← SP.shr mword 10) one
  let rng ← SP.and (← SP.shr mword 16) m16
  let fvb ← SP.shr mword 32
  let (_, lvlIdx) ← split32 aux
  let t0 ← SP.eq etag z
  let t1 ← SP.eq etag one
  let t2 ← SP.eq etag (← SP.const 2#64)
  let t3 ← SP.eq etag (← SP.const 3#64)
  let t8 ← SP.eq etag (← SP.const 8#64)
  let t10 ← SP.eq etag (← SP.const 10#64)
  let okTag ← SP.or (← SP.or (← SP.or t0 t1) (← SP.or t2 t3)) (← SP.or t8 t10)
  requireMask okTag
  -- Open universe level / level list for `sort (2)` or `const (3)`:
  let useLvl ← SP.or t2 t3
  let qLvl ← SP.or lvlIdx (← SP.const 0x100000000#64)
  let lDataPtr ← SP.call useLvl openEntId qLvl bundlePtr
  let (lMeta, _) ← SP.consRead useLvl lDataPtr
  let lhPtr ← SP.addK lDataPtr 2#64
  let (lh0, lh1, lh2, lh3) ← SP.hashRead useLvl lhPtr
  let lTag ← SP.and lMeta m8
  let lHp ← SP.and (← SP.shr lMeta 8) one
  let lVal ← SP.shr lMeta 16
  requireLtWhen t2 lTag (← SP.const 5#64)
  let isLst ← SP.or (← SP.eq lTag (← SP.const 5#64)) (← SP.eq lTag (← SP.const 6#64))
  requireWhen t3 isLst
  -- Summary checks. `d1` is a full 64-bit word, so it is bounded before the `+ 1`: bounding
  -- `d1 + 1` instead would let `d1 = 2^64 - 1` wrap to `0` and certify `bvar (2^64 - 1)` as closed.
  requireLtWhen t0 d1 (← SP.const 65535#64)
  requireLtWhen t1 d1 (← SP.const 0xFFFFFFFF#64)
  let d1Inc ← SP.addK d1 1#64
  let expRng ← SP.mux t0 d1Inc z
  let expFv ← SP.mux t1 one z
  let expFvb ← SP.mux t1 d1Inc z
  let expLp ← SP.mux useLvl lHp z
  requireEq rng expRng
  requireEq fvBit expFv
  requireEq fvb expFvb
  requireEq lpBit expLp
  -- Closed Constructor Normal Form (`nfBit == 1` only allowed on `const c []` verified as `ctor` in `EnvRoot`!):
  let nfOnOther ← SP.and (← SP.neZero nfBit) (← SP.not t3)
  SP.trapIf nfOnOther
  let checkCtorEnv ← SP.and t3 (← SP.neZero nfBit)
  requireEqWhen checkCtorEnv lVal z
  -- When `checkCtorEnv` (`entryKind = 0`, `declKind = 3 = ctor`) or `t10` (`opaque_env_subterm`, `entryKind = 4`):
  let needEnv ← SP.or checkCtorEnv t10
  let item3 ← SP.addK itemPtr 3#64
  let (envIdx, envHdrPtr) ← SP.consRead needEnv item3
  let (eh0, eh1, eh2, eh3) ← SP.hashRead needEnv envHdrPtr
  let b10 ← SP.addK bundlePtr 10#64
  let (depthsWord, _) ← SP.consRead needEnv b10
  let envDepth ← SP.and depthsWord m8
  -- `EnvRoot` leaf format: `H(DOM_ENV_LEAF, entryKind, id0, metaOrLps, h0, h1, h2, h3)`
  -- For `ctor`: `entryKind = 0`, `id0 = d1 (constId)`, `metaOrLps = numLParams | (3 << 8)` (here `0 | (3 << 8) = 0x300`)
  -- For `opaque_env_subterm`: `entryKind = 4`, `id0 = 0`, `metaOrLps = meta & 0xFFFFFFFF`
  let eKind ← SP.mux t10 (← SP.const 4#64) z
  let eId0 ← SP.mux t10 z d1
  let metaLo ← SP.and mword (← SP.const 0xFFFFFFFF#64)
  let eMeta ← SP.mux t10 metaLo (← SP.const 0x300#64)
  let dEL ← SP.const domEnvLeaf
  let (el0, el1, el2, el3) ← hash8 needEnv dEL eKind eId0 eMeta eh0 eh1 eh2 eh3
  let elPtr ← SP.hashAlloc needEnv el0 el1 el2 el3
  let envIdxSh ← SP.shl envIdx 16
  let di ← SP.or envDepth envIdxSh
  let reqPtr ← SP.hashAlloc needEnv di envPathPtr bundlePtr z
  let _ ← SP.call needEnv openId elPtr reqPtr
  -- Canonical `exprHash`:
  let sumWord ← SP.and mword (← SP.const 0xFFFFFFFF#64)
  let w2 ← SP.mux t2 lh0 d1
  let w3 ← SP.mux t2 lh1 (← SP.mux t3 lVal z)
  let w4 ← SP.mux t2 lh2 (← SP.mux t3 lh0 z)
  let w5 ← SP.mux t2 lh3 (← SP.mux t3 lh1 z)
  let w6 ← SP.mux t3 lh2 z
  let w7 ← SP.mux t3 lh3 z
  let dEN ← SP.const domExprNode
  let (ch0, ch1, ch2, ch3) ← hash8 (← SP.not t10) dEN sumWord w2 w3 w4 w5 w6 w7
  let fn0 ← SP.mux t10 eh0 ch0
  let fn1 ← SP.mux t10 eh1 ch1
  let fn2 ← SP.mux t10 eh2 ch2
  let fn3 ← SP.mux t10 eh3 ch3
  let dPtr ← SP.hashAlloc one mword d1 z aux
  let hPtr ← SP.hashAlloc one fn0 fn1 fn2 fn3
  SP.consAlloc one dPtr hPtr

/-- **`R_7: check_expr_node`** (`cost = 1`): certifies compound `Expr` rows (`app=4, lam=5,
forallE=6, letE=7, proj=9`), enforcing strict `ch < myIdx` on every child (Fable `T1`) and
recomputing `(bvarRange < 65536, fvBound, hasFVar, hasLParam, isCtorNF, exprHash)`. -/
def zlCheckExprNodeSrc : SemSrc := SP.region 7 "check_expr_node" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openEntId ← SP.const 12#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let itemPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, mword, d1, kids) ← SP.hashRead one itemPtr
  let (myIdx, _) ← split32 hdr
  let (ch1, ch2) ← split32 kids
  let item2 ← SP.addK itemPtr 2#64
  let (aux, _) ← SP.consRead one item2
  let (ch3, d2) ← split32 aux
  let etag ← SP.and mword m8
  let fvBit ← SP.and (← SP.shr mword 8) one
  let lpBit ← SP.and (← SP.shr mword 9) one
  let nfBit ← SP.and (← SP.shr mword 10) one
  let rng ← SP.and (← SP.shr mword 16) m16
  let fvb ← SP.shr mword 32
  let t4 ← SP.eq etag (← SP.const 4#64)
  let t5 ← SP.eq etag (← SP.const 5#64)
  let t6 ← SP.eq etag (← SP.const 6#64)
  let t7 ← SP.eq etag (← SP.const 7#64)
  let t9 ← SP.eq etag (← SP.const 9#64)
  let t56 ← SP.or t5 t6
  let use2 ← SP.or (← SP.or t4 t56) t7
  let okTag ← SP.or use2 t9
  requireMask okTag
  -- HARD FABLE `T1` CHECKS: every child handle `< myIdx`!
  requireLt ch1 myIdx
  requireLtWhen use2 ch2 myIdx
  requireLtWhen t7 ch3 myIdx
  let p1 ← SP.call one openEntId ch1 bundlePtr
  let p2 ← SP.call use2 openEntId ch2 bundlePtr
  let p3 ← SP.call t7 openEntId ch3 bundlePtr
  let (m1, _) ← SP.consRead one p1
  let (h1_0, h1_1, h1_2, h1_3) ← SP.hashRead one (← SP.addK p1 2#64)
  let (m2, _) ← SP.consRead use2 p2
  let (h2_0, h2_1, h2_2, h2_3) ← SP.hashRead use2 (← SP.addK p2 2#64)
  let (m3, _) ← SP.consRead t7 p3
  let (h3_0, h3_1, h3_2, h3_3) ← SP.hashRead t7 (← SP.addK p3 2#64)
  let fv1 ← SP.and (← SP.shr m1 8) one
  let lp1 ← SP.and (← SP.shr m1 9) one
  let nf1 ← SP.and (← SP.shr m1 10) one
  let r1 ← SP.and (← SP.shr m1 16) m16
  let fb1 ← SP.shr m1 32
  let fv2 ← SP.and (← SP.shr m2 8) one
  let lp2 ← SP.and (← SP.shr m2 9) one
  let nf2 ← SP.and (← SP.shr m2 10) one
  let r2 ← SP.and (← SP.shr m2 16) m16
  let fb2 ← SP.shr m2 32
  let fv3 ← SP.and (← SP.shr m3 8) one
  let lp3 ← SP.and (← SP.shr m3 9) one
  let r3 ← SP.and (← SP.shr m3 16) m16
  let fb3 ← SP.shr m3 32
  -- Summaries:
  let r12 ← maxU r1 r2
  let r2Dec ← sub1Sat r2
  let rBind ← maxU r1 r2Dec
  let r3Dec ← sub1Sat r3
  let rLet ← maxU r12 r3Dec
  let expRng ← SP.mux t4 r12 (← SP.mux t56 rBind (← SP.mux t7 rLet r1))
  requireEq rng expRng
  let fb12 ← maxU fb1 fb2
  let fb123 ← maxU fb12 fb3
  let expFvb ← SP.mux t9 fb1 (← SP.mux t7 fb123 fb12)
  requireEq fvb expFvb
  let fv12 ← SP.or fv1 fv2
  let fv123 ← SP.or fv12 fv3
  let expFv ← SP.mux t9 fv1 (← SP.mux t7 fv123 fv12)
  requireEq fvBit expFv
  let lp12 ← SP.or lp1 lp2
  let lp123 ← SP.or lp12 lp3
  let expLp ← SP.mux t9 lp1 (← SP.mux t7 lp123 lp12)
  requireEq lpBit expLp
  let nfApp ← SP.and nf1 nf2
  let expNf ← SP.mux t4 nfApp z
  requireEq nfBit expNf
  -- Canonical `exprHash`:
  let (p12_0, p12_1, p12_2, p12_3) ← hash8 use2 h1_0 h1_1 h1_2 h1_3 h2_0 h2_1 h2_2 h2_3
  let (p123_0, p123_1, p123_2, p123_3) ← hash8 t7 p12_0 p12_1 p12_2 p12_3 h3_0 h3_1 h3_2 h3_3
  let sumWord ← SP.and mword (← SP.const 0xFFFFFFFF#64)
  let w2 ← SP.mux t9 d1 (← SP.mux t7 p123_0 p12_0)
  let w3 ← SP.mux t9 d2 (← SP.mux t7 p123_1 p12_1)
  let w4 ← SP.mux t9 h1_0 (← SP.mux t7 p123_2 p12_2)
  let w5 ← SP.mux t9 h1_1 (← SP.mux t7 p123_3 p12_3)
  let w6 ← SP.mux t9 h1_2 z
  let w7 ← SP.mux t9 h1_3 z
  let dEN ← SP.const domExprNode
  let (eh0, eh1, eh2, eh3) ← hash8 one dEN sumWord w2 w3 w4 w5 w6 w7
  let dPtr ← SP.hashAlloc one mword d1 kids aux
  let hPtr ← SP.hashAlloc one eh0 eh1 eh2 eh3
  SP.consAlloc one dPtr hPtr

/-- **`R_8: check_cite_and_ctx`** (`cost = 1`):
* `sub ∈ {0=CiteTyping (cls=8), 1=CiteDelta (cls=7), 2=CiteRecSchema (cls=6)}`: opens `DeclLeaf` in
  48-byte `EnvRoot` via `R_2: merkle_open` (supporting `propext`, `Classical.choice`, `Quot.sound`
  as `CiteTyping` facts, monomorphic $O(1)$ `exprHash` match, or universe-polymorphic `LInst` premise);
* `sub = 3`: `BusImportHyp` (`cls = 1`, `ctx = emptyCtxSentinel`), opening `portRoot` (`dir == 1`);
  the term it types is the port's own variable `fvar (importFVarBase + slot)`;
* `sub ∈ {4=CtxNil, 5=CtxDecl, 6=MemHere, 7=MemThere}`: local context & lookup rules, over variables
  below `importFVarBase`. -/
def zlCheckCiteAndCtxSrc : SemSrc := SP.region 8 "check_cite_and_ctx" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openId ← SP.const 2#64
  let openEntId ← SP.const 12#64
  let premId ← SP.const 13#64
  let lvlListEqId ← SP.const 16#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let advPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, fw0, fw1, fw2) ← SP.hashRead one advPtr
  let adv2 ← SP.addK advPtr 2#64
  let (fw3, p1Spec, e1Adv, _) ← SP.hashRead one adv2
  let adv4 ← SP.addK advPtr 4#64
  let (envIdx, envPathPtr, rawHPtr, _) ← SP.hashRead one adv4
  let sub ← SP.and hdr m8
  let myRank ← SP.shr fw0 32
  let cls ← SP.and fw0 m8
  let n3 ← SP.and (← SP.shr fw0 8) m16
  let (g, cField) ← split32 fw1
  let (aField, bField) ← split32 fw2
  let (f3Lo, f3Hi) ← split32 fw3
  let premArg1 ← pack32 bundlePtr myRank
  let s0 ← SP.eq sub z
  let s1 ← SP.eq sub one
  let s2 ← SP.eq sub (← SP.const 2#64)
  let s3 ← SP.eq sub (← SP.const 3#64)
  let s4 ← SP.eq sub (← SP.const 4#64)
  let s5 ← SP.eq sub (← SP.const 5#64)
  let s6 ← SP.eq sub (← SP.const 6#64)
  let s7 ← SP.eq sub (← SP.const 7#64)
  let isCite ← SP.or (← SP.or s0 s1) s2
  let okSub ← SP.or (← SP.or isCite s3) (← SP.or (← SP.or s4 s5) (← SP.or s6 s7))
  requireMask okSub
  -- `sub ∈ 0..2`: `EnvRoot` citation:
  let expCiteCls ← SP.mux s0 (← SP.const 8#64) (← SP.mux s1 (← SP.const 7#64) (← SP.const 6#64))
  requireEqWhen isCite cls expCiteCls
  requireEqWhen (← SP.or s0 s1) g (← SP.const emptyCtxSentinel)
  let isCite3 ← SP.or isCite s3
  let eaPtr ← SP.call isCite3 openEntId aField bundlePtr
  let (ma, constIdA, _, auxA) ← SP.hashRead isCite3 eaPtr
  requireEqWhen isCite (← SP.and ma m8) (← SP.const 3#64)
  let (_, ulstA) ← split32 auxA
  -- Optional canonical closed universe list (`hdr >>> 16 = canonUlst + 1`) for non-canonical
  -- closed `Const c [max 1 0]` typing citations: verify `ulstA ≡ canonUlst` via `R_16` and
  -- authenticate `canonUlst` in `EnvRoot` while emitting the typing fact for the original `aField`.
  -- Delta and schema facts are about `aField`'s own levels, so `s1` and `s2` may not use it.
  let canonUlstP1 ← SP.shr hdr 16
  let hasCanonUlst ← SP.and isCite (← SP.neZero canonUlstP1)
  let canonUlst ← SP.subK canonUlstP1 1#64
  requireEqWhen hasCanonUlst (← SP.shr canonUlst 32) z
  let _ ← SP.call hasCanonUlst lvlListEqId (← pack32 ulstA canonUlst) bundlePtr
  let effUlst ← SP.mux hasCanonUlst canonUlst ulstA
  let lAPtr ← SP.call isCite openEntId (← SP.or effUlst (← SP.const 0x100000000#64)) bundlePtr
  let (lMetaA, _) ← SP.consRead isCite lAPtr
  let (la0, la1, la2, la3) ← SP.hashRead isCite (← SP.addK lAPtr 2#64)
  let lHasParam ← SP.and (← SP.shr lMetaA 8) one
  let numUs ← SP.shr lMetaA 16
  let ebPtr ← SP.call (← SP.or isCite s3) openEntId bField bundlePtr
  let bHashPtr ← SP.addK ebPtr 2#64
  let (bh0, bh1, bh2, bh3) ← SP.hashRead (← SP.or isCite s3) bHashPtr
  -- Raw uninstantiated hash `rawH` in `EnvRoot` (`p1Spec == 0` direct monomorphic/closed-level citation, or `p1Spec != 0` `LInst` premise):
  let (rh0, rh1, rh2, rh3) ← SP.hashRead isCite rawHPtr
  let directCite ← SP.and isCite (← SP.isZero p1Spec)
  let poly ← SP.and isCite (← SP.neZero p1Spec)
  requireEqWhen poly canonUlstP1 z
  requireEqWhen (← SP.or s1 s2) canonUlstP1 z
  -- No level parameter is in scope, and the arity keeps to its byte of the leaf's `citeMeta01`:
  requireEqWhen isCite lHasParam z
  requireLtWhen isCite numUs (← SP.const 256#64)
  let dirHasUs ← SP.and directCite (← SP.neZero numUs)
  let (ib0, ib1, ib2, ib3) ← hash8 dirHasUs la0 la1 la2 la3 bh0 bh1 bh2 bh3
  let expRh0 ← SP.mux dirHasUs ib0 bh0
  let expRh1 ← SP.mux dirHasUs ib1 bh1
  let expRh2 ← SP.mux dirHasUs ib2 bh2
  let expRh3 ← SP.mux dirHasUs ib3 bh3
  requireHashEqWhen directCite (expRh0, expRh1, expRh2, expRh3) (rh0, rh1, rh2, rh3)
  -- Polymorphic instantiation premise (`OP` `cls=4, opTag=3, c=ulstA, b=bField`, with `E[src].eh == rh`):
  let polyPremPtr ← SP.call poly premId p1Spec premArg1
  let (pf0, pf1, pf2, _) ← SP.hashRead poly polyPremPtr
  requireEqWhen poly (← SP.and pf0 m8) (← SP.const 4#64)
  requireEqWhen poly (← SP.and (← SP.shr pf0 24) m8) (← SP.const 3#64)
  requireEqWhen poly (← SP.and (← SP.shr pf0 8) m16) z
  let (_, polyUlst) ← split32 pf1
  let (polySrc, polyDst) ← split32 pf2
  requireEqWhen poly polyUlst ulstA
  requireEqWhen poly polyDst bField
  let psPtr ← SP.call poly openEntId polySrc bundlePtr
  let psh ← SP.hashRead poly (← SP.addK psPtr 2#64)
  requireHashEqWhen poly psh (rh0, rh1, rh2, rh3)
  -- For `s2` (`RecRuleSchema`): also open `E[cField] = .const ctorId cus`:
  let ecPtr ← SP.call s2 openEntId cField bundlePtr
  let (mc, ctorIdC, _, _) ← SP.hashRead s2 ecPtr
  requireEqWhen s2 (← SP.and mc m8) (← SP.const 3#64)
  -- Authenticate `DeclLeaf` against `bundle.envMerkleRoot`:
  let declKindByte ← SP.and (← SP.shr hdr 8) m8
  let citeMeta01 ← SP.or numUs (← SP.shl declKindByte 8)
  -- Pack schema arities for `s2`: `(numUs << 0) | (fw3 << 8)` check via `H(fw3, n3, ctorIdC, numUs, rh0..3)`
  let (sch0, sch1, sch2, sch3) ← hash8 s2 fw3 n3 ctorIdC numUs rh0 rh1 rh2 rh3
  let lfKind ← SP.mux s0 z (← SP.mux s1 one (← SP.const 2#64))
  let lfMeta ← SP.mux s2 ctorIdC citeMeta01
  let lh0 ← SP.mux s2 sch0 rh0
  let lh1 ← SP.mux s2 sch1 rh1
  let lh2 ← SP.mux s2 sch2 rh2
  let lh3 ← SP.mux s2 sch3 rh3
  let dEL ← SP.const domEnvLeaf
  let (el0, el1, el2, el3) ← hash8 isCite dEL lfKind constIdA lfMeta lh0 lh1 lh2 lh3
  let elPtr ← SP.hashAlloc isCite el0 el1 el2 el3
  let b10 ← SP.addK bundlePtr 10#64
  let (depthsWord, _) ← SP.consRead (← SP.or isCite s3) b10
  let envDepth ← SP.and depthsWord m8
  let diEnv ← SP.or envDepth (← SP.shl envIdx 16)
  let reqEnv ← SP.hashAlloc isCite diEnv envPathPtr bundlePtr z
  let _ ← SP.call isCite openId elPtr reqEnv
  -- `sub = 3` (`BusImportHyp`): `cls == 1`, `g == emptyCtxSentinel`, opens `portRoot` (`dir == 1`!):
  requireEqWhen s3 cls one
  requireEqWhen s3 g (← SP.const emptyCtxSentinel)
  let impBase ← SP.const importFVarBase
  requireEqWhen s3 (← SP.and ma m8) one
  requireEqWhen s3 constIdA (← SP.add impBase envIdx)
  let portDepth ← SP.and (← SP.shr depthsWord 32) m8
  let dirSlot ← SP.or one (← SP.shl envIdx 1) -- `dir = 1` (import hypothesis!)
  let portSchema ← SP.shr hdr 16
  let dBus ← SP.const domDrgLinkB
  let (pl0, pl1, pl2, pl3) ← hash8 s3 dBus dirSlot portSchema bh0 bh1 bh2 bh3 z
  let plPtr ← SP.hashAlloc s3 pl0 pl1 pl2 pl3
  let portRootPtr ← SP.addK bundlePtr 8#64
  let diPort ← SP.or portDepth (← SP.shl envIdx 16)
  let reqPort ← SP.hashAlloc s3 diPort envPathPtr portRootPtr z
  let _ ← SP.call s3 openId plPtr reqPort
  -- `sub = 4` (`CtxNil`): `cls == 2, n3 == 0, f3Hi (id_bound) == 0`
  requireEqWhen s4 cls (← SP.const 2#64)
  requireEqWhen s4 n3 z
  requireEqWhen s4 f3Hi z
  -- `sub ∈ {5=CtxDecl, 6=MemHere, 7=MemThere}`: read premise `p1`:
  let useCtxPrem ← SP.or (← SP.or s5 s6) s7
  let cpPtr ← SP.call useCtxPrem premId p1Spec premArg1
  let (cf0, cf1, cf2, cf3) ← SP.hashRead useCtxPrem cpPtr
  let cCls ← SP.and cf0 m8
  let cN3 ← SP.and (← SP.shr cf0 8) m16
  let (cG, cId) ← split32 cf1
  let (cA, cB) ← split32 cf2
  let (cX, cBound) ← split32 cf3
  -- `CtxDecl` (`s5`): `cls == 2`, `n3 ∈ {1, 2}`, `p1` is `CTX` at unique handle `g == cId`, `cBound <= x`, `f3Hi == x + 1`
  requireEqWhen s5 cls (← SP.const 2#64)
  let n3Is12 ← SP.or (← SP.eq n3 one) (← SP.eq n3 (← SP.const 2#64))
  requireWhen s5 n3Is12
  requireEqWhen s5 cCls (← SP.const 2#64)
  requireEqWhen s5 g cId
  requireWhen s5 (← leMask cBound f3Lo)
  requireLtWhen s5 f3Lo impBase
  requireEqWhen s5 f3Hi (← SP.addK f3Lo 1#64)
  -- `MemHere` (`s6`): `p1` is `CTX` (`cN3 ∈ {1, 2}`) at handle `g == cId`, `x == cX`, `(a, b, f3Hi) == (cA, cB, cN3)`
  requireEqWhen s6 cls (← SP.const 3#64)
  requireEqWhen s6 cCls (← SP.const 2#64)
  requireEqWhen s6 g cId
  requireWhen s6 (← SP.neZero cN3)
  requireEqWhen s6 f3Lo cX
  requireEqWhen s6 f3Hi cN3
  requireEqWhen s6 aField cA
  requireEqWhen s6 bField cB
  -- `MemThere` (`s7`): `p1` is `CTX` (`cN3 ∈ {1, 2}`) at handle `g == cId` with `f3Lo != cX`, and `p2` (at `e1Adv`) is `MEM` in `cG`!
  requireEqWhen s7 cls (← SP.const 3#64)
  requireEqWhen s7 cCls (← SP.const 2#64)
  requireEqWhen s7 g cId
  requireWhen s7 (← SP.neZero cN3)
  requireWhen s7 (← SP.neZero (← SP.xor f3Lo cX))
  let mp2Ptr ← SP.call s7 premId e1Adv premArg1
  let (mf0, mf1, mf2, mf3) ← SP.hashRead s7 mp2Ptr
  requireEqWhen s7 (← SP.and mf0 m8) (← SP.const 3#64)
  let (mG, _) ← split32 mf1
  requireEqWhen s7 mG cG
  requireEqWhen s7 fw2 mf2
  requireEqWhen s7 fw3 mf3
  SP.hashAlloc one fw0 fw1 fw2 fw3

/-- **`R_9: check_eq_struct`** (`cost = 1`):
the structural rows of the typed conversion judgment. A class-0 fact is `g ⊢ E[a] ≡ E[b] : E[c]`
with `c` the high half of `fw1`; a class-1 fact is `g ⊢ E[a] : E[b]`.
* `0 = Refl` (`a : c` gives `a ≡ a : c`), `1 = Symm`, `2 = Trans` (one type throughout);
* `3 = TyConv` and `7 = ConvType` move a typing or an equation along `A ≡ B : E[S]`, opening `E[S]`
  to see that it is a sort, so the target is a type;
* `4 = CloseEmptyCtx`; `5 = Delta`, from the environment's equation (class 7) and a typing of the
  constant; `6 = TyAxUse`; `8 = TyOfConv`, the typing of an equation's right side.
Zero sponge calls and a single batched equality-diff trap. -/
def zlCheckEqStructSrc : SemSrc := SP.region 9 "check_eq_struct" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let two ← SP.const 2#64
  let openEntId ← SP.const 12#64
  let premId ← SP.const 13#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let advPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, fw0, fw1, fw2) ← SP.hashRead one advPtr
  let adv2 ← SP.addK advPtr 2#64
  let (p1Spec, p2Spec) ← SP.consRead one adv2
  let sub ← SP.and hdr m8
  let cls ← SP.and fw0 m8
  let myRank ← SP.shr fw0 32
  let (g, cField) ← split32 fw1
  let (lhs, rhs) ← split32 fw2
  let premArg1 ← pack32 bundlePtr myRank
  let s0 ← SP.eq sub z
  let s1 ← SP.eq sub one
  let s2 ← SP.eq sub two
  let s3 ← SP.eq sub (← SP.const 3#64)
  let s4 ← SP.eq sub (← SP.const 4#64)
  let s5 ← SP.eq sub (← SP.const 5#64)
  let s6 ← SP.eq sub (← SP.const 6#64)
  let s7 ← SP.eq sub (← SP.const 7#64)
  let s8 ← SP.eq sub (← SP.const 8#64)
  let s37 ← SP.or s3 s7
  let okSub ← SP.or (← SP.or (← SP.or (← SP.or s0 s1) (← SP.or s2 s37)) (← SP.or (← SP.or s4 s5) s6)) s8
  requireMask okSub
  let emptyC ← SP.const emptyCtxSentinel
  let gNotEmpty ← SP.neZero (← SP.xor g emptyC)
  let p1Ptr ← SP.call one premId p1Spec premArg1
  let (p1_0, p1_1, p1_2, _) ← SP.hashRead one p1Ptr
  let p1Cls ← SP.and p1_0 m8
  let (p1G, p1C) ← split32 p1_1
  let (p1A, p1B) ← split32 p1_2
  let s6Ctx ← SP.and s6 gNotEmpty
  let s237 ← SP.or s2 s37
  let useP2 ← SP.or s237 (← SP.or (← SP.or s4 s5) s6Ctx)
  let p2Ptr ← SP.call useP2 premId p2Spec premArg1
  let (p2_0, p2_1, p2_2, _) ← SP.hashRead useP2 p2Ptr
  let p2Cls ← SP.and p2_0 m8
  let p2N3 ← SP.and (← SP.shr p2_0 8) m16
  let (p2G, p2C) ← split32 p2_1
  let (p2A, p2B) ← split32 p2_2
  -- `TyConv` / `ConvType`: the equation between the types is at a sort.
  let eS ← SP.call s37 openEntId p2C bundlePtr
  let (mS, _) ← SP.consRead s37 eS
  let diff (c a b : Nat) : SP Nat := do SP.and c (← SP.xor a b)
  let expCls ← SP.mux (← SP.or (← SP.or s3 s4) (← SP.or s6 s8)) one z
  let mut err ← SP.xor cls expCls
  err ← SP.or err (← diff s0 p1Cls one)
  err ← SP.or err (← diff s0 g p1G)
  err ← SP.or err (← diff s0 lhs rhs)
  err ← SP.or err (← diff s0 lhs p1A)
  err ← SP.or err (← diff s0 cField p1B)
  err ← SP.or err (← diff s1 p1Cls z)
  err ← SP.or err (← diff s1 g p1G)
  err ← SP.or err (← diff s1 lhs p1B)
  err ← SP.or err (← diff s1 rhs p1A)
  err ← SP.or err (← diff s1 cField p1C)
  err ← SP.or err (← diff s237 g p1G)
  err ← SP.or err (← diff s237 p2Cls z)
  err ← SP.or err (← diff s237 g p2G)
  err ← SP.or err (← diff s237 lhs p1A)
  err ← SP.or err (← diff s2 p1Cls z)
  err ← SP.or err (← diff s2 p1B p2A)
  err ← SP.or err (← diff s2 rhs p2B)
  err ← SP.or err (← diff s2 cField p1C)
  err ← SP.or err (← diff s2 cField p2C)
  err ← SP.or err (← diff s37 (← SP.and mS m8) two)
  err ← SP.or err (← diff s3 p1Cls one)
  err ← SP.or err (← diff s3 p1B p2A)
  err ← SP.or err (← diff s3 rhs p2B)
  err ← SP.or err (← diff s7 p1Cls z)
  err ← SP.or err (← diff s7 rhs p1B)
  err ← SP.or err (← diff s7 p1C p2A)
  err ← SP.or err (← diff s7 cField p2B)
  err ← SP.or err (← diff s4 g emptyC)
  err ← SP.or err (← diff s4 p1Cls one)
  err ← SP.or err (← diff s4 lhs p1A)
  err ← SP.or err (← diff s4 rhs p1B)
  err ← SP.or err (← diff s4 p2Cls two)
  err ← SP.or err (← diff s4 p2N3 z)
  err ← SP.or err (← diff s4 p1G p2C)
  err ← SP.or err (← diff s5 p1Cls (← SP.const 7#64))
  err ← SP.or err (← diff s5 lhs p1A)
  err ← SP.or err (← diff s5 rhs p1B)
  err ← SP.or err (← diff s5 p2Cls one)
  err ← SP.or err (← diff s5 g p2G)
  err ← SP.or err (← diff s5 lhs p2A)
  err ← SP.or err (← diff s5 cField p2B)
  err ← SP.or err (← diff s6 p1Cls (← SP.const 8#64))
  err ← SP.or err (← diff s6 lhs p1A)
  err ← SP.or err (← diff s6 rhs p1B)
  err ← SP.or err (← diff s6Ctx p2Cls two)
  err ← SP.or err (← diff s6Ctx g p2C)
  err ← SP.or err (← diff s8 p1Cls z)
  err ← SP.or err (← diff s8 g p1G)
  err ← SP.or err (← diff s8 lhs p1B)
  err ← SP.or err (← diff s8 rhs p1C)
  SP.trapIf (← SP.neZero err)
  SP.hashAlloc one fw0 fw1 fw2 z

/-- **`R_10: check_cong_subst_app`** (`cost = 1`):
Covers `CongApp (0)`, `SortEq/ConstLevels (2)`, `TySort (3)`, `TyFVar (4)`,
`TyLit (5)`, `TyApp / ModusPonens (6)`, `OpKeep/OpAbsKeep/LInstKeep (7)`, `OpLeaf/OpVar (8)`,
`OpCong (9)`, and `HashEquiv (10)`. No row types a projection, so there is no congruence for one:
`sub = 1` traps. `CongApp` takes `f ≡ f' : Π (x : A), B` and `a ≡ a' : A` and concludes at `B[a]`,
by the same codomain substitution (or `bvarRange == 0` fast path) as `TyApp`. `SortEq`,
`ConstLevels` and `HashEquiv` take a typing of the left side and conclude at its type. -/
def zlCheckCongSubstAppSrc : SemSrc := SP.region 10 "check_cong_subst_app" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openEntId ← SP.const 12#64
  let premId ← SP.const 13#64
  let lvlListEqId ← SP.const 16#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let advPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, fw0, fw1, fw2) ← SP.hashRead one advPtr
  let adv2 ← SP.addK advPtr 2#64
  let (fw3, p1Spec, p2Spec, p3Spec) ← SP.hashRead one adv2
  let sub ← SP.and hdr m8
  let cls ← SP.and fw0 m8
  let cutField ← SP.and (← SP.shr fw0 8) m16
  let opTag ← SP.and (← SP.shr fw0 24) m8
  let myRank ← SP.shr fw0 32
  let (g, argC) ← split32 fw1
  let (lhs, rhs) ← split32 fw2
  let (kOrX, _) ← split32 fw3
  let premArg1 ← pack32 bundlePtr myRank
  let s0 ← SP.eq sub z
  let s2 ← SP.eq sub (← SP.const 2#64)
  let s3 ← SP.eq sub (← SP.const 3#64)
  let s4 ← SP.eq sub (← SP.const 4#64)
  let s5 ← SP.eq sub (← SP.const 5#64)
  let s6 ← SP.eq sub (← SP.const 6#64)
  let s7 ← SP.eq sub (← SP.const 7#64)
  let s8 ← SP.eq sub (← SP.const 8#64)
  let s9 ← SP.eq sub (← SP.const 9#64)
  let s10 ← SP.eq sub (← SP.const 10#64)
  let okSub ← SP.or (← SP.or (← SP.or s0 (← SP.or s2 s3)) (← SP.or (← SP.or s4 s5) (← SP.or s6 s7))) (← SP.or (← SP.or s8 s9) s10)
  requireMask okSub
  -- Open `E[lhs]` (used by `s0..s10`):
  let eL ← SP.call one openEntId lhs bundlePtr
  let (mL, d1L, kidsL, auxL) ← SP.hashRead one eL
  let tagL ← SP.and mL m8
  let fvBitL ← SP.and (← SP.shr mL 8) one
  let lpBitL ← SP.and (← SP.shr mL 9) one
  let rngL ← SP.and (← SP.shr mL 16) m16
  let fvbL ← SP.shr mL 32
  let (ch1L, ch2L) ← split32 kidsL
  let (ch3L, d2L) ← split32 auxL
  -- Open `E[rhs]` (used by `s0, s2, s3, s5, s8, s9, s10`):
  let useER ← SP.or (← SP.or s0 (← SP.or s2 s3)) (← SP.or (← SP.or s5 s10) (← SP.or s8 s9))
  let eR ← SP.call useER openEntId rhs bundlePtr
  let (mR, d1R, kidsR, auxR) ← SP.hashRead useER eR
  let tagR ← SP.and mR m8
  let lpBitR ← SP.and (← SP.shr mR 9) one
  let (ch1R, ch2R) ← split32 kidsR
  let (ch3R, d2R) ← split32 auxR
  -- Premise 1 (used by `s0, s2, s4, s6, s9, s10`, `s8` on `instAt bvar == cut` lift, and `s3, s5` when `g` is non-empty):
  let gNotEmpty ← SP.neZero (← SP.xor g (← SP.const emptyCtxSentinel))
  let s35Ctx ← SP.and (← SP.or s3 s5) gNotEmpty
  let s210 ← SP.or s2 s10
  let liftOnInstEq ← SP.and s8 (← SP.neZero (← SP.shr hdr 8))
  let useP1 ← SP.or (← SP.or (← SP.or s0 s210) (← SP.or s4 s6)) (← SP.or (← SP.or s9 liftOnInstEq) s35Ctx)
  let p1Ptr ← SP.call useP1 premId p1Spec premArg1
  let (p1_0, p1_1, p1_2, p1_3) ← SP.hashRead useP1 p1Ptr
  let p1Cls ← SP.and p1_0 m8
  let (p1G, p1C) ← split32 p1_1
  let (p1A, p1B) ← split32 p1_2
  let (p1Lo3, _) ← split32 p1_3
  requireEqWhen s35Ctx p1Cls (← SP.const 2#64)
  requireEqWhen s35Ctx g p1C
  -- `s2, s10`: `p1` types the left side at the equation's type `argC`:
  requireEqWhen s210 p1Cls one
  requireEqWhen s210 g p1G
  requireEqWhen s210 lhs p1A
  requireEqWhen s210 argC p1B
  -- Premise 2 (used by `s0, s6`, and `s9` when 2+ children):
  let s9Has2 ← SP.and s9 (← SP.not (← SP.eq tagL (← SP.const 9#64)))
  let useP2 ← SP.or (← SP.or s0 s6) s9Has2
  let p2Ptr ← SP.call useP2 premId p2Spec premArg1
  let (p2_0, p2_1, p2_2, p2_3) ← SP.hashRead useP2 p2Ptr
  let p2Cls ← SP.and p2_0 m8
  let (p2G, p2C) ← split32 p2_1
  let (p2A, p2B) ← split32 p2_2
  let (p2Lo3, _) ← split32 p2_3
  -- `s0: CongApp` (`p1: f ≡ f' : p1C = forallE A B`, `p2: a ≡ a' : A`; the codomain is checked with `s6`):
  requireEqWhen s0 cls z
  requireEqWhen s0 tagL (← SP.const 4#64)
  requireEqWhen s0 tagR (← SP.const 4#64)
  requireEqWhen s0 p1Cls z
  requireEqWhen s0 p2Cls z
  requireEqWhen s0 g p1G
  requireEqWhen s0 g p2G
  requireEqWhen s0 ch1L p1A
  requireEqWhen s0 ch1R p1B
  requireEqWhen s0 ch2L p2A
  requireEqWhen s0 ch2R p2B
  -- `s2: SortEq / ConstLevels` (scalar `lval` equality strictly restricted to `Sort` `tagL == 2`;
  -- `Const` `tagL == 3` verifies elementwise `ListNil`/`ListCons` equivalence via `R_16`, `C-05`!):
  requireEqWhen s2 cls z
  requireEqWhen s2 tagL tagR
  let s2IsSort ← SP.eq tagL (← SP.const 2#64)
  let s2IsConst ← SP.eq tagL (← SP.const 3#64)
  requireWhen s2 (← SP.or s2IsSort s2IsConst)
  requireEqWhen s2 lpBitR z
  requireEqWhen (← SP.and s2 s2IsConst) d1L d1R
  let openL1 ← SP.or (← SP.and s2 s2IsSort) s3
  let openL2 ← SP.or openL1 s5
  let lLp ← SP.call openL1 openEntId (← SP.or d2L (← SP.const 0x100000000#64)) bundlePtr
  let (lmL, _) ← SP.consRead openL1 lLp
  let lRp ← SP.call openL2 openEntId (← SP.or d2R (← SP.const 0x100000000#64)) bundlePtr
  let (lmR, _, lRk, _) ← SP.hashRead openL2 lRp
  let eqHandle ← SP.eq d2L d2R
  let closedEqVal ← SP.and (← SP.and (← SP.isZero (← SP.and (← SP.shr lmL 8) one))
    (← SP.isZero (← SP.and (← SP.shr lmR 8) one))) (← SP.eq (← SP.shr lmL 16) (← SP.shr lmR 16))
  requireWhen (← SP.and s2 s2IsSort) (← SP.or eqHandle closedEqVal)
  let s2ConstDiff ← SP.and (← SP.and s2 s2IsConst) (← SP.not eqHandle)
  let _ ← SP.call s2ConstDiff lvlListEqId (← pack32 d2L d2R) bundlePtr
  -- `s3: TySort` (`E[lhs] = sort u` with `u` closed, `E[rhs] = sort (succ u)`):
  requireEqWhen s3 cls one
  requireEqWhen s3 lpBitL z
  requireEqWhen s3 tagL (← SP.const 2#64)
  requireEqWhen s3 tagR (← SP.const 2#64)
  requireEqWhen s3 (← SP.and lmR m8) one
  let (lRch1, _) ← split32 lRk
  requireEqWhen s3 lRch1 d2L
  -- `s4: TyFVar` (`E[lhs] = fvar x`, `p1` is `MEM(g, x -> rhs)`):
  requireEqWhen s4 cls one
  requireEqWhen s4 tagL one
  requireEqWhen s4 p1Cls (← SP.const 3#64)
  requireEqWhen s4 g p1G
  requireEqWhen s4 d1L p1Lo3
  requireEqWhen s4 rhs p1A
  -- `s5: TyLit` (`E[lhs] = lit n`, `E[rhs] = const natId []`, enforcing `ulst == ListNil`!):
  requireEqWhen s5 cls one
  requireEqWhen s5 tagL (← SP.const 8#64)
  requireEqWhen s5 tagR (← SP.const 3#64)
  requireEqWhen s5 (← SP.and lmR m8) (← SP.const 5#64)
  let b11 ← SP.addK bundlePtr 11#64
  let (_, natIdsPtr) ← SP.consRead s5 b11
  requireWhen s5 (← SP.neZero natIdsPtr)
  let (natId, _) ← SP.consRead s5 natIdsPtr
  requireEqWhen s5 d1R natId
  -- `s6: TyApp & ModusPonens` (`p1: f : forallE A B`, `p2: a : A`, `lhs = app f a`):
  requireEqWhen s6 cls one
  requireEqWhen s6 tagL (← SP.const 4#64)
  requireEqWhen s6 p1Cls one
  requireEqWhen s6 p2Cls one
  requireEqWhen s6 g p1G
  requireEqWhen s6 g p2G
  requireEqWhen s6 ch1L p1A
  requireEqWhen s6 ch2L p2A
  -- The Π of the function (`p1B` for `s6`, `p1C` for `s0`), its domain and the result type (`rhs`, `argC`):
  let s06 ← SP.or s0 s6
  let ePi ← SP.call s06 openEntId (← SP.mux s0 p1C p1B) bundlePtr
  let (mPi, _, kidsPi, _) ← SP.hashRead s06 ePi
  requireEqWhen s06 (← SP.and mPi m8) (← SP.const 6#64)
  let (piDom, piBody) ← split32 kidsPi
  requireEqWhen s06 piDom (← SP.mux s0 p2C p2B)
  let resTy ← SP.mux s0 argC rhs
  -- Open `E[piBody]` to check `bvarRange == 0` `ModusPonens` fast path:
  let eBody ← SP.call s06 openEntId piBody bundlePtr
  let (mBody, _) ← SP.consRead s06 eBody
  let rngBody ← SP.and (← SP.shr mBody 16) m16
  let fastCond ← SP.and (← SP.isZero p3Spec) (← SP.isZero rngBody)
  let mpFast ← SP.and s06 fastCond
  let mpSubst ← SP.and s06 (← SP.not fastCond)
  requireEqWhen mpFast resTy piBody
  -- Dependent codomain (`rngBody > 0`): `p3` is `OP(instAt 0 a piBody = resTy)`
  let s9Has3 ← SP.and s9 (← SP.eq tagL (← SP.const 7#64))
  let useP3 ← SP.or mpSubst s9Has3
  let p3Ptr ← SP.call useP3 premId p3Spec premArg1
  let (p3_0, p3_1, p3_2, p3_3) ← SP.hashRead useP3 p3Ptr
  let (p3Lo3, _) ← split32 p3_3
  requireEqWhen mpSubst (← SP.and p3_0 m8) (← SP.const 4#64)
  requireEqWhen mpSubst (← SP.and (← SP.shr p3_0 24) m8) z
  requireEqWhen mpSubst (← SP.and (← SP.shr p3_0 8) m16) z
  let (_, p3ArgC) ← split32 p3_1
  let (p3Src, p3Dst) ← split32 p3_2
  requireEqWhen mpSubst p3ArgC ch2L
  requireEqWhen mpSubst p3Src piBody
  requireEqWhen mpSubst p3Dst resTy
  -- `s7: OpKeep / OpAbsKeep / LInstKeep` (`O(1)` range/fvb/lparam bypass, `C-06`!):
  requireEqWhen s7 cls (← SP.const 4#64)
  requireEqWhen s7 lhs rhs
  let op01 ← SP.or (← SP.isZero opTag) (← SP.eq opTag one)
  let op2 ← SP.eq opTag (← SP.const 2#64)
  let op3 ← SP.eq opTag (← SP.const 3#64)
  requireWhen s7 (← SP.or (← SP.or op01 op2) op3)
  requireWhen (← SP.and s7 op01) (← leMask rngL cutField)
  let absKeepOk ← SP.or (← SP.isZero fvBitL) (← leMask fvbL kOrX)
  requireWhen (← SP.and s7 op2) absKeepOk
  requireEqWhen (← SP.and s7 op3) lpBitL z
  requireEqWhen (← SP.and s7 op3) cutField z
  requireEqWhen (← SP.and s7 op3) kOrX z
  -- `s8: OpLeaf / OpVar` (`bvar=0 / fvar=1 / sort=2 / const=3 / lit=8`, `opTag < 3`, `C-04`!):
  requireEqWhen s8 cls (← SP.const 4#64)
  requireLtWhen s8 opTag (← SP.const 3#64)
  let s8IsLeaf ← SP.or (← SP.or (← SP.isZero tagL) (← SP.eq tagL one))
    (← SP.or (← SP.eq tagL (← SP.const 2#64)) (← SP.or (← SP.eq tagL (← SP.const 3#64)) (← SP.eq tagL (← SP.const 8#64))))
  requireWhen s8 s8IsLeaf
  let s8Inst ← SP.and s8 (← SP.isZero opTag)
  let s8Lift ← SP.and s8 (← SP.eq opTag one)
  let s8Abs ← SP.and s8 (← SP.eq opTag (← SP.const 2#64))
  -- `instAt` on `bvar i`: `i < cut -> rhs == lhs`; `i == cut -> liftLoose 0 cut argC = rhs` (or `cut == 0 -> rhs == argC`); `i > cut -> E[rhs] = bvar (i - 1)`
  let iLtCut ← SP.ltu d1L cutField
  let iEqCut ← SP.eq d1L cutField
  let iGtCut ← SP.ltu cutField d1L
  requireEqWhen (← SP.and s8Inst (← SP.not (← SP.isZero tagL))) lhs rhs
  requireEqWhen (← SP.and (← SP.and s8Inst (← SP.isZero tagL)) iLtCut) lhs rhs
  let instEq0 ← SP.and (← SP.and s8Inst (← SP.isZero tagL)) (← SP.and iEqCut (← SP.isZero cutField))
  requireEqWhen instEq0 rhs argC
  let instEqPos ← SP.and (← SP.and s8Inst (← SP.isZero tagL)) (← SP.and iEqCut (← SP.neZero cutField))
  requireWhen instEqPos liftOnInstEq
  requireEqWhen instEqPos p1Cls (← SP.const 4#64)
  requireEqWhen instEqPos (← SP.and (← SP.shr p1_0 24) m8) one
  requireEqWhen instEqPos (← SP.and (← SP.shr p1_0 8) m16) z
  requireEqWhen instEqPos p1Lo3 cutField
  requireEqWhen instEqPos p1A argC
  requireEqWhen instEqPos p1B rhs
  let instGt ← SP.and (← SP.and s8Inst (← SP.isZero tagL)) iGtCut
  requireEqWhen instGt tagR z
  requireLtWhen instGt d1R (← SP.const 65535#64)
  requireEqWhen instGt (← SP.addK d1R 1#64) d1L
  -- `liftLoose cut k` on `bvar i`:
  requireEqWhen (← SP.and s8Lift (← SP.not (← SP.isZero tagL))) lhs rhs
  requireEqWhen (← SP.and (← SP.and s8Lift (← SP.isZero tagL)) iLtCut) lhs rhs
  let liftGe ← SP.and (← SP.and s8Lift (← SP.isZero tagL)) (← SP.not iLtCut)
  requireEqWhen liftGe tagR z
  -- Both summands stay below `2^16`, so `d1L + kOrX < 2^17` and the 64-bit add cannot wrap.
  requireLtWhen liftGe d1L (← SP.const 65536#64)
  requireLtWhen liftGe kOrX (← SP.const 65536#64)
  requireEqWhen liftGe d1R (← SP.add d1L kOrX)
  -- `abstractAt x cut` on `fvar y` / other leaves:
  requireEqWhen (← SP.and s8Abs (← SP.not (← SP.eq tagL one))) lhs rhs
  let absEq ← SP.and (← SP.and s8Abs (← SP.eq tagL one)) (← SP.eq d1L kOrX)
  let absNe ← SP.and (← SP.and s8Abs (← SP.eq tagL one)) (← SP.not (← SP.eq d1L kOrX))
  requireEqWhen absEq tagR z
  requireEqWhen absEq d1R cutField
  requireEqWhen absNe lhs rhs
  -- `s9: OpCong` across `app (4)`, `lam (5)`, `forallE (6)`, `letE (7)`, `proj (9)`:
  requireEqWhen s9 cls (← SP.const 4#64)
  requireLtWhen s9 opTag (← SP.const 3#64)
  requireEqWhen s9 tagL tagR
  let s9IsProj ← SP.eq tagL (← SP.const 9#64)
  let s9Ok ← SP.or (← SP.or (← SP.eq tagL (← SP.const 4#64)) (← SP.eq tagL (← SP.const 5#64)))
    (← SP.or (← SP.eq tagL (← SP.const 6#64)) (← SP.or (← SP.eq tagL (← SP.const 7#64)) s9IsProj))
  requireWhen s9 s9Ok
  requireEqWhen (← SP.and s9 s9IsProj) d1L d1R
  requireEqWhen (← SP.and s9 s9IsProj) d2L d2R
  requireEqWhen s9 p1Cls (← SP.const 4#64)
  requireEqWhen s9 (← SP.and (← SP.shr p1_0 24) m8) opTag
  requireEqWhen s9 (← SP.and (← SP.shr p1_0 8) m16) cutField
  requireEqWhen s9 p1C argC
  requireEqWhen s9 p1Lo3 kOrX
  requireEqWhen s9 ch1L p1A
  requireEqWhen s9 ch1R p1B
  requireEqWhen s9Has2 p2Cls (← SP.const 4#64)
  requireEqWhen s9Has2 (← SP.and (← SP.shr p2_0 24) m8) opTag
  let isBind56 ← SP.or (← SP.eq tagL (← SP.const 5#64)) (← SP.eq tagL (← SP.const 6#64))
  let expCut2 ← SP.mux isBind56 (← SP.addK cutField 1#64) cutField
  requireEqWhen s9Has2 (← SP.and (← SP.shr p2_0 8) m16) expCut2
  requireEqWhen s9Has2 p2C argC
  requireEqWhen s9Has2 p2Lo3 kOrX
  requireEqWhen s9Has2 ch2L p2A
  requireEqWhen s9Has2 ch2R p2B
  requireEqWhen s9Has3 (← SP.and p3_0 m8) (← SP.const 4#64)
  requireEqWhen s9Has3 (← SP.and (← SP.shr p3_0 24) m8) opTag
  requireEqWhen s9Has3 (← SP.and (← SP.shr p3_0 8) m16) (← SP.addK cutField 1#64)
  requireEqWhen s9Has3 p3ArgC argC
  requireEqWhen s9Has3 p3Lo3 kOrX
  requireEqWhen s9Has3 p3Src ch3L
  requireEqWhen s9Has3 p3Dst ch3R
  -- `s10: HashEquiv` (`E[lhs].exprHash == E[rhs].exprHash`, sound by `exprHash_inj_on` for `OpaqueSubterm` <-> AST):
  requireEqWhen s10 cls z
  let ehL ← SP.hashRead s10 (← SP.addK eL 2#64)
  let ehR ← SP.hashRead s10 (← SP.addK eR 2#64)
  requireHashEqWhen s10 ehL ehR
  SP.hashAlloc one fw0 fw1 fw2 fw3

/-- **`R_11: check_bind_iota`** (`cost = 1`):
Covers `Beta (0)`, `ZetaLet (1)`, `ZetaFVar (2)`, `CongLam/CongPi (3)`, `EtaLam (4)`,
`ProofIrrel (5)`, `NatLitZero/Succ (6)`, `TyLam (7)`, `TyPi (8)`, `TyLet (9)`, and `Iota` spine
walk & reduction (`IStart=10`, `IStep=11`, `Iota=12`). Every conversion row concludes at the type
`cField`: `ZetaLet`, `NatLit` and `Iota` take it from a typing of the left side; `Beta` takes the
function at a `Π` over the `λ`'s own domain and the argument in that domain, and concludes at the
codomain instantiated at the argument; `CongLam`/`CongPi` take the domains equal at a sort and the
bodies equal at a type, and conclude at the `Π` of it or at the `imax` sort. -/
def zlCheckBindIotaSrc : SemSrc := SP.region 11 "check_bind_iota" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openEntId ← SP.const 12#64
  let premId ← SP.const 13#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let advPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, fw0, fw1, fw2) ← SP.hashRead one advPtr
  let adv2 ← SP.addK advPtr 2#64
  let (fw3, p1Spec, p2Spec, p3Spec) ← SP.hashRead one adv2
  let adv4 ← SP.addK advPtr 4#64
  let (p4Spec, p5Spec, _, _) ← SP.hashRead one adv4
  let adv6 ← SP.addK advPtr 6#64
  let (_, _, p6Spec, p7Spec) ← SP.hashRead one adv6
  let sub ← SP.and hdr m8
  let cls ← SP.and fw0 m8
  let myRank ← SP.shr fw0 32
  let (g, cField) ← split32 fw1
  let (lhs, rhs) ← split32 fw2
  let (f3Lo, _) ← split32 fw3
  let premArg1 ← pack32 bundlePtr myRank
  let s0 ← SP.eq sub z                      -- Beta
  let s1 ← SP.eq sub one                    -- ZetaLet
  let s2 ← SP.eq sub (← SP.const 2#64)      -- ZetaFVar
  let s3 ← SP.eq sub (← SP.const 3#64)      -- CongLam / CongPi
  let s4 ← SP.eq sub (← SP.const 4#64)      -- EtaLam
  let s5 ← SP.eq sub (← SP.const 5#64)      -- ProofIrrel
  let s6 ← SP.eq sub (← SP.const 6#64)      -- NatLitZero / NatLitSucc
  let s7 ← SP.eq sub (← SP.const 7#64)      -- TyLam
  let s8 ← SP.eq sub (← SP.const 8#64)      -- TyPi
  let s9 ← SP.eq sub (← SP.const 9#64)      -- TyLet
  let s10 ← SP.eq sub (← SP.const 10#64)    -- IStart
  let s11 ← SP.eq sub (← SP.const 11#64)    -- IStep (PreSel/PreUnsel/CargDrop/CargSel)
  let s12 ← SP.eq sub (← SP.const 12#64)    -- Iota finish
  let okA ← SP.or (← SP.or (← SP.or s0 s1) (← SP.or s2 s3)) (← SP.or (← SP.or s4 s5) s6)
  let okB ← SP.or (← SP.or (← SP.or s7 s8) (← SP.or s9 s10)) (← SP.or s11 s12)
  requireMask (← SP.or okA okB)
  -- Open `E[lhs]` when needed (`s0, s1, s2, s3, s4, s6, s7, s8, s9, s11, s12`):
  let useEL ← SP.not (← SP.or s5 s10)
  let eL ← SP.call useEL openEntId lhs bundlePtr
  let (mL, d1L, kidsL, auxL) ← SP.hashRead useEL eL
  let tagL ← SP.and mL m8
  let (ch1L, ch2L) ← split32 kidsL
  let (ch3L, _) ← split32 auxL
  -- Premise 1:
  let p1Ptr ← SP.call one premId p1Spec premArg1
  let (p1_0, p1_1, p1_2, p1_3) ← SP.hashRead one p1Ptr
  let p1Cls ← SP.and p1_0 m8
  let (p1G, p1C) ← split32 p1_1
  let (p1A, p1B) ← split32 p1_2
  let (p1Lo3, p1Hi3) ← split32 p1_3
  requireEqWhen s6 p1Cls one
  requireEqWhen s6 g p1G
  requireEqWhen s6 p1A lhs
  requireEqWhen s6 p1B cField
  -- `s0: Beta` (`E[lhs] = app f a`, `E[f] = lam ty body`, `p1` is `OP(instAt 0 a body = rhs)`,
  -- `p2: f : forallE ty B`, `p3: a : ty`, `p4` is `OP(instAt 0 a B = cField)` unless `B` is closed):
  requireEqWhen s0 cls z
  requireEqWhen s0 tagL (← SP.const 4#64)
  let eLam ← SP.call (← SP.or s0 s4) openEntId (← SP.mux s0 ch1L ch2L) bundlePtr
  let (mLam, _, kidsLam, _) ← SP.hashRead (← SP.or s0 s4) eLam
  let (lamA, lamB) ← split32 kidsLam
  requireEqWhen s0 (← SP.and mLam m8) (← SP.const 5#64)
  requireEqWhen s0 p1Cls (← SP.const 4#64)
  requireEqWhen s0 (← SP.and (← SP.shr p1_0 24) m8) z
  requireEqWhen s0 (← SP.and (← SP.shr p1_0 8) m16) z
  requireEqWhen s0 p1C ch2L
  requireEqWhen s0 p1A lamB
  requireEqWhen s0 p1B rhs
  -- `s1: ZetaLet` (`E[lhs] = letE ty val body`, `p1` is `OP(instAt 0 val body = rhs)`, `p2: lhs : cField`):
  requireEqWhen s1 cls z
  requireEqWhen s1 tagL (← SP.const 7#64)
  requireEqWhen s1 p1Cls (← SP.const 4#64)
  requireEqWhen s1 (← SP.and (← SP.shr p1_0 24) m8) z
  requireEqWhen s1 (← SP.and (← SP.shr p1_0 8) m16) z
  requireEqWhen s1 p1C ch2L
  requireEqWhen s1 p1A ch3L
  requireEqWhen s1 p1B rhs
  -- `s2: ZetaFVar` (`E[lhs] = fvar x`, `p1` is `MEM(g, x -> ldecl cField, val = rhs)`):
  requireEqWhen s2 cls z
  requireEqWhen s2 tagL one
  requireEqWhen s2 p1Cls (← SP.const 3#64)
  requireEqWhen s2 g p1G
  requireEqWhen s2 p1Lo3 d1L
  requireEqWhen s2 p1Hi3 (← SP.const 2#64)
  requireEqWhen s2 p1B rhs
  requireEqWhen s2 p1A cField
  -- Premise 2 (`s0, s1, s3, s4, s5, s7, s8, s9, s11, s12`):
  let useP2 ← SP.or (← SP.or (← SP.or s3 s4) (← SP.or s5 s7)) (← SP.or (← SP.or s8 s9) (← SP.or (← SP.or s11 s12) (← SP.or s0 s1)))
  let p2Ptr ← SP.call useP2 premId p2Spec premArg1
  let (p2_0, p2_1, p2_2, p2_3) ← SP.hashRead useP2 p2Ptr
  let p2Cls ← SP.and p2_0 m8
  let p2N3 ← SP.and (← SP.shr p2_0 8) m16
  let (p2G, p2C) ← split32 p2_1
  let (p2A, p2B) ← split32 p2_2
  let (p2Lo3, _) ← split32 p2_3
  requireEqWhen s1 p2Cls one
  requireEqWhen s1 g p2G
  requireEqWhen s1 p2A lhs
  requireEqWhen s1 p2B cField
  -- Premise 3 (`s0, s3, s5, s7, s8, s9, s12`):
  let useP3 ← SP.or (← SP.or (← SP.or s0 s3) s5) (← SP.or (← SP.or s7 s12) (← SP.or s8 s9))
  let p3Ptr ← SP.call useP3 premId p3Spec premArg1
  let (p3_0, p3_1, p3_2, p3_3) ← SP.hashRead useP3 p3Ptr
  let p3Cls ← SP.and p3_0 m8
  let (p3G, p3C) ← split32 p3_1
  let (p3A, p3B) ← split32 p3_2
  let (p3Lo3, _) ← split32 p3_3
  requireEqWhen s12 p3Cls one
  requireEqWhen s12 g p3G
  requireEqWhen s12 p3A lhs
  requireEqWhen s12 p3B cField
  -- `s0`: the Π of the function (`p2B`) and its codomain; `s4` opens its Π and the applied body here:
  let s04 ← SP.or s0 s4
  let ePi ← SP.call s04 openEntId (← SP.mux s0 p2B p1B) bundlePtr
  let (mPi, _, kidsPi, _) ← SP.hashRead s04 ePi
  let (piDom, piBody) ← split32 kidsPi
  requireEqWhen s04 (← SP.and mPi m8) (← SP.const 6#64)
  let eBody ← SP.call s04 openEntId (← SP.mux s0 piBody lamB) bundlePtr
  let (mBody, d1Body, _, _) ← SP.hashRead s04 eBody
  let betaFast ← SP.and s0 (← SP.and (← SP.isZero p4Spec) (← SP.isZero (← SP.and (← SP.shr mBody 16) m16)))
  let betaSubst ← SP.and s0 (← SP.not betaFast)
  requireEqWhen s0 p2Cls one
  requireEqWhen s0 g p2G
  requireEqWhen s0 p2A ch1L
  requireEqWhen s0 piDom lamA
  requireEqWhen s0 p3Cls one
  requireEqWhen s0 g p3G
  requireEqWhen s0 p3A ch2L
  requireEqWhen s0 p3B lamA
  requireEqWhen betaFast cField piBody
  -- Premise 4 (`s3, s7, s8, s9`, and `s0` when the codomain is open):
  let useP4 ← SP.or (← SP.or (← SP.or s3 s7) (← SP.or s8 s9)) betaSubst
  let p4Ptr ← SP.call useP4 premId p4Spec premArg1
  let (p4_0, p4_1, p4_2, p4_3) ← SP.hashRead useP4 p4Ptr
  let p4Cls ← SP.and p4_0 m8
  let (p4G, p4C) ← split32 p4_1
  let (p4A, p4B) ← split32 p4_2
  let (p4Lo3, _) ← split32 p4_3
  requireEqWhen betaSubst p4Cls (← SP.const 4#64)
  requireEqWhen betaSubst (← SP.and (← SP.shr p4_0 24) m8) z
  requireEqWhen betaSubst (← SP.and (← SP.shr p4_0 8) m16) z
  requireEqWhen betaSubst p4C ch2L
  requireEqWhen betaSubst p4A piBody
  requireEqWhen betaSubst p4B cField
  -- Premise 5 (`s3, s7, s9`):
  let useP5 ← SP.or (← SP.or s3 s7) s9
  let p5Ptr ← SP.call useP5 premId p5Spec premArg1
  let (p5_0, _, p5_2, p5_3) ← SP.hashRead useP5 p5Ptr
  let p5Cls ← SP.and p5_0 m8
  let (p5A, p5B) ← split32 p5_2
  let (p5Lo3, _) ← split32 p5_3
  -- Open `E[rhs]` for `s3, s6, s7, s8, s11`:
  let useER ← SP.or (← SP.or (← SP.or s3 s6) (← SP.or s7 s8)) s11
  let eR ← SP.call useER openEntId rhs bundlePtr
  let (mR, d1R, kidsR, auxR) ← SP.hashRead useER eR
  let tagR ← SP.and mR m8
  let (ch1R, ch2R) ← split32 kidsR
  let (_, d2R) ← split32 auxR
  -- `s3: CongLam / CongPi` (`tagL == tagR ∈ {5, 6}`, `p1: A ≡ A' : p1C`, `p2: CTX cdecl x A :: g`, `p3: b ≡ b' : p3C`,
  -- `p4: abs x b = ch2L`, `p5: abs x b' = ch2R`; the sorts and the type `cField` are checked with `s7`/`s8`):
  requireEqWhen s3 cls z
  requireEqWhen s3 tagL tagR
  requireWhen s3 (← SP.or (← SP.eq tagL (← SP.const 5#64)) (← SP.eq tagL (← SP.const 6#64)))
  requireEqWhen s3 p1Cls z
  requireEqWhen s3 g p1G
  requireEqWhen s3 ch1L p1A
  requireEqWhen s3 ch1R p1B
  requireEqWhen s3 p2Cls (← SP.const 2#64)
  requireEqWhen s3 p2N3 one
  requireEqWhen s3 p2G g
  requireEqWhen s3 p2A ch1L
  requireEqWhen s3 p3Cls z
  requireEqWhen s3 p3G p2C
  requireEqWhen s3 p4Cls (← SP.const 4#64)
  requireEqWhen s3 (← SP.and (← SP.shr p4_0 24) m8) (← SP.const 2#64)
  requireEqWhen s3 (← SP.and (← SP.shr p4_0 8) m16) z
  requireEqWhen s3 p5Cls (← SP.const 4#64)
  requireEqWhen s3 (← SP.and (← SP.shr p5_0 24) m8) (← SP.const 2#64)
  requireEqWhen s3 (← SP.and (← SP.shr p5_0 8) m16) z
  requireEqWhen s3 p4Lo3 p2Lo3
  requireEqWhen s3 p5Lo3 p2Lo3
  requireEqWhen s3 p4A p3A
  requireEqWhen s3 p4B ch2L
  requireEqWhen s3 p5A p3B
  requireEqWhen s3 p5B ch2R
  -- `s4: EtaLam` (`lhs = lam A (app f1 (bvar 0))`, `p1: rhs : forallE A B`, `p2: liftLoose 0 1 rhs = f1`, `C-03`!):
  requireEqWhen s4 cls z
  requireEqWhen s4 tagL (← SP.const 5#64)
  requireEqWhen s4 (← SP.and mLam m8) (← SP.const 4#64)
  requireEqWhen s4 (← SP.and mBody m8) z
  requireEqWhen s4 d1Body z
  requireEqWhen s4 p1Cls one
  requireEqWhen s4 g p1G
  requireEqWhen s4 p1A rhs
  requireEqWhen s4 piDom ch1L
  requireEqWhen s4 cField p1B
  requireEqWhen s4 p2Cls (← SP.const 4#64)
  requireEqWhen s4 (← SP.and (← SP.shr p2_0 24) m8) one
  requireEqWhen s4 p2N3 z
  requireEqWhen s4 p2Lo3 one
  requireEqWhen s4 p2A rhs
  requireEqWhen s4 p2B lamA
  -- `s5: ProofIrrel` (`p1: P : sort 0`, `p2: lhs : P`, `p3: rhs : P`):
  requireEqWhen s5 cls z
  requireEqWhen s5 p1Cls one
  requireEqWhen s5 p2Cls one
  requireEqWhen s5 p3Cls one
  requireEqWhen s5 g p1G
  requireEqWhen s5 g p2G
  requireEqWhen s5 g p3G
  requireEqWhen s5 p2A lhs
  requireEqWhen s5 p3A rhs
  requireEqWhen s5 p2B p1A
  requireEqWhen s5 p3B p1A
  requireEqWhen s5 cField p1A
  let eSort0 ← SP.call s5 openEntId p1B bundlePtr
  let (ms0, _, _, auxS0) ← SP.hashRead s5 eSort0
  requireEqWhen s5 (← SP.and ms0 m8) (← SP.const 2#64)
  let (_, lvlS0) ← split32 auxS0
  let lS0 ← SP.call s5 openEntId (← SP.or lvlS0 (← SP.const 0x100000000#64)) bundlePtr
  let (lms0, _) ← SP.consRead s5 lS0
  requireEqWhen s5 (← SP.and (← SP.shr lms0 8) one) z
  requireEqWhen s5 (← SP.shr lms0 16) z
  -- `s6: NatLitZero / NatLitSucc` (enforcing `ulst == ListNil` on `Nat.zero` / `Nat.succ`!):
  requireEqWhen s6 cls z
  requireEqWhen s6 tagL (← SP.const 8#64)
  let b11 ← SP.addK bundlePtr 11#64
  let (_, natIdsPtr) ← SP.consRead s6 b11
  requireWhen s6 (← SP.neZero natIdsPtr)
  let (_, zeroId) ← SP.consRead s6 natIdsPtr
  let (succId, _) ← SP.consRead s6 (← SP.addK natIdsPtr 1#64)
  let litIs0 ← SP.and s6 (← SP.isZero d1L)
  let litPos ← SP.and s6 (← SP.neZero d1L)
  requireEqWhen litIs0 tagR (← SP.const 3#64)
  requireEqWhen litIs0 d1R zeroId
  requireEqWhen litPos tagR (← SP.const 4#64)
  let eSucc ← SP.call litPos openEntId ch1R bundlePtr
  let (mSc, d1Sc, _, auxSc) ← SP.hashRead litPos eSucc
  let (_, ulstSc) ← split32 auxSc
  requireEqWhen litPos (← SP.and mSc m8) (← SP.const 3#64)
  requireEqWhen litPos d1Sc succId
  let s6Ulst ← SP.mux litIs0 d2R ulstSc
  let lS6 ← SP.call s6 openEntId (← SP.or s6Ulst (← SP.const 0x100000000#64)) bundlePtr
  let (lmS6, _) ← SP.consRead s6 lS6
  requireEqWhen s6 (← SP.and lmS6 m8) (← SP.const 5#64)
  let ePrev ← SP.call litPos openEntId ch2R bundlePtr
  let (mPr, d1Pr, _, _) ← SP.hashRead litPos ePrev
  requireEqWhen litPos (← SP.and mPr m8) (← SP.const 8#64)
  requireEqWhen litPos (← SP.addK d1Pr 1#64) d1L
  -- `s7: TyLam` (`lhs = lam A b`, `rhs = forallE A B`, `p1: A : sort u`, `p2: CTX cdecl x A`, `p3: body : bodyTy`, `p4: abs x body = b`, `p5: abs x bodyTy = B`):
  requireEqWhen s7 cls one
  requireEqWhen s7 tagL (← SP.const 5#64)
  requireEqWhen s7 tagR (← SP.const 6#64)
  requireEqWhen s7 ch1L ch1R
  requireEqWhen s7 p1Cls one
  requireEqWhen s7 g p1G
  requireEqWhen s7 p1A ch1L
  let s3789 ← SP.or (← SP.or s3 s7) (← SP.or s8 s9)
  let eSortA ← SP.call s3789 openEntId (← SP.mux s3 p1C p1B) bundlePtr
  let (mSA, _, _, auxSA) ← SP.hashRead s3789 eSortA
  requireEqWhen s3789 (← SP.and mSA m8) (← SP.const 2#64)
  let (_, uLvlA) ← split32 auxSA
  requireEqWhen s7 p2Cls (← SP.const 2#64)
  requireEqWhen s7 p2N3 one
  requireEqWhen s7 p2G g
  requireEqWhen s7 p2A ch1L
  requireEqWhen s7 p3Cls one
  requireEqWhen s7 p3G p2C
  requireEqWhen s7 p4Cls (← SP.const 4#64)
  requireEqWhen s7 (← SP.and (← SP.shr p4_0 24) m8) (← SP.const 2#64)
  requireEqWhen s7 (← SP.and (← SP.shr p4_0 8) m16) z
  requireEqWhen s7 p5Cls (← SP.const 4#64)
  requireEqWhen s7 (← SP.and (← SP.shr p5_0 24) m8) (← SP.const 2#64)
  requireEqWhen s7 (← SP.and (← SP.shr p5_0 8) m16) z
  requireEqWhen s7 p4Lo3 p2Lo3
  requireEqWhen s7 p5Lo3 p2Lo3
  requireEqWhen s7 p4A p3A
  requireEqWhen s7 p4B ch2L
  requireEqWhen s7 p5A p3B
  requireEqWhen s7 p5B ch2R
  -- `s8: TyPi` (`lhs = forallE A B`, `rhs = sort (imax u v)`):
  requireEqWhen s8 cls one
  requireEqWhen s8 tagL (← SP.const 6#64)
  requireEqWhen s8 tagR (← SP.const 2#64)
  requireEqWhen s8 p1Cls one
  requireEqWhen s8 g p1G
  requireEqWhen s8 p1A ch1L
  requireEqWhen s8 p2Cls (← SP.const 2#64)
  requireEqWhen s8 p2N3 one
  requireEqWhen s8 p2G g
  requireEqWhen s8 p2A ch1L
  requireEqWhen s8 p3Cls one
  requireEqWhen s8 p3G p2C
  let nBefore ← SP.and p1Lo3 m16
  let inPre ← SP.ltu p2Lo3 nBefore
  -- `s3` opens the type `E[cField]` (`s11` opens its constructor application here): `forallE A X` for
  -- `CongLam`, `sort (imax u v)` for `CongPi`.
  let s3Lam ← SP.and s3 (← SP.eq tagL (← SP.const 5#64))
  let s3Pi ← SP.and s3 (← SP.eq tagL (← SP.const 6#64))
  let useEC ← SP.or s3 (← SP.and s11 (← SP.not inPre))
  let eC ← SP.call useEC openEntId cField bundlePtr
  let (mC, _, kidsC, auxC) ← SP.hashRead useEC eC
  let (ch1C, ch2C) ← split32 kidsC
  let (_, d2C) ← split32 auxC
  requireEqWhen s3Lam (← SP.and mC m8) (← SP.const 6#64)
  requireEqWhen s3Lam ch1C ch1L
  requireEqWhen s3Pi (← SP.and mC m8) (← SP.const 2#64)
  let s8Pi ← SP.or s8 s3Pi
  let eSortB ← SP.call s8Pi openEntId (← SP.mux s3 p3C p3B) bundlePtr
  let (mSB, _, _, auxSB) ← SP.hashRead s8Pi eSortB
  requireEqWhen s8Pi (← SP.and mSB m8) (← SP.const 2#64)
  let (_, vLvlB) ← split32 auxSB
  let lImax ← SP.call s8Pi openEntId (← SP.or (← SP.mux s3 d2C d2R) (← SP.const 0x100000000#64)) bundlePtr
  let (lmIm, _, lImKids, _) ← SP.hashRead s8Pi lImax
  requireEqWhen s8Pi (← SP.and lmIm m8) (← SP.const 3#64)
  let (imCh1, imCh2) ← split32 lImKids
  requireEqWhen s8Pi imCh1 uLvlA
  requireEqWhen s8Pi imCh2 vLvlB
  requireEqWhen s8 p4Cls (← SP.const 4#64)
  requireEqWhen s8 (← SP.and (← SP.shr p4_0 24) m8) (← SP.const 2#64)
  requireEqWhen s8 (← SP.and (← SP.shr p4_0 8) m16) z
  requireEqWhen s8 p4Lo3 p2Lo3
  requireEqWhen s8 p4A p3A
  requireEqWhen s8 p4B ch2L
  -- `s9: TyLet` (`lhs = letE A v b`, `p1..p7`):
  requireEqWhen s9 cls one
  requireEqWhen s9 tagL (← SP.const 7#64)
  requireEqWhen s9 p1Cls one
  requireEqWhen s9 p2Cls one
  requireEqWhen s9 g p1G
  requireEqWhen s9 g p2G
  requireEqWhen s9 p1A ch1L
  requireEqWhen s9 p2A ch2L
  requireEqWhen s9 p2B ch1L
  requireEqWhen s9 p3Cls (← SP.const 2#64)
  requireEqWhen s9 (← SP.and (← SP.shr p3_0 8) m16) (← SP.const 2#64)
  requireEqWhen s9 p3G g
  requireEqWhen s9 p3A ch1L
  requireEqWhen s9 p3B ch2L
  requireEqWhen s9 p4Cls one
  requireEqWhen s9 p4G p3C
  requireEqWhen s9 p5Cls (← SP.const 4#64)
  requireEqWhen s9 (← SP.and (← SP.shr p5_0 24) m8) (← SP.const 2#64)
  requireEqWhen s9 (← SP.and (← SP.shr p5_0 8) m16) z
  requireEqWhen s9 p5Lo3 p3Lo3
  requireEqWhen s9 p5A p4A
  requireEqWhen s9 p5B ch3L
  -- `p6: abs x T = codomain`, for the type of `s9`'s body and of `s3`'s λ bodies:
  let s9L ← SP.or s9 s3Lam
  let p6Ptr ← SP.call s9L premId p6Spec premArg1
  let (p6_0, _, p6_2, p6_3) ← SP.hashRead s9L p6Ptr
  let p7Ptr ← SP.call s9 premId p7Spec premArg1
  let (p7_0, p7_1, p7_2, _) ← SP.hashRead s9 p7Ptr
  requireEqWhen s9L (← SP.and p6_0 m8) (← SP.const 4#64)
  requireEqWhen s9L (← SP.and (← SP.shr p6_0 24) m8) (← SP.const 2#64)
  requireEqWhen s9L (← SP.and (← SP.shr p6_0 8) m16) z
  requireEqWhen s9 (← SP.and p7_0 m8) (← SP.const 4#64)
  requireEqWhen s9 (← SP.and (← SP.shr p7_0 24) m8) z
  requireEqWhen s9 (← SP.and (← SP.shr p7_0 8) m16) z
  let (p6A, p6B) ← split32 p6_2
  let (p6Lo3, _) ← split32 p6_3
  let (_, p7C) ← split32 p7_1
  let (p7A, p7B) ← split32 p7_2
  requireEqWhen s9 p6Lo3 p3Lo3
  requireEqWhen s9 p6A p4B
  requireEqWhen s3Lam p6Lo3 p2Lo3
  requireEqWhen s3Lam p6A p3C
  requireEqWhen s3Lam p6B ch2C
  requireEqWhen s9 p7C ch2L
  requireEqWhen s9 p7A p6B
  requireEqWhen s9 p7B rhs
  -- `s10: IStart` (`p1` is `IS (cls=6)` pinned at cut handle `p1G`, emits `IW (cls=5)` with `g == p1G` and `n1 = 0`):
  requireEqWhen s10 cls (← SP.const 5#64)
  requireEqWhen s10 p1Cls (← SP.const 6#64)
  requireEqWhen s10 g p1G
  requireEqWhen s10 f3Lo z
  requireEqWhen s10 lhs p1A
  requireEqWhen s10 rhs p1B
  requireEqWhen s10 cField p1C
  -- `s11: IStep` (`p1` is `IS (cls=6)`, `p2` is `IW (cls=5)` with `g == p1G == p2G`, advances 1 arg `argExpr = p3Spec`!):
  requireEqWhen s11 cls (← SP.const 5#64)
  requireEqWhen s11 p1Cls (← SP.const 6#64)
  requireEqWhen s11 p2Cls (← SP.const 5#64)
  requireEqWhen s11 g p1G
  requireEqWhen s11 g p2G
  requireEqWhen s11 f3Lo (← SP.addK p2Lo3 1#64)
  let nCargs ← SP.shr p1Lo3 16
  let nKeep ← SP.and p1Hi3 m16
  let nDrop ← SP.shr p1Hi3 16
  requireLtWhen s11 p2Lo3 (← SP.add nBefore nCargs)
  let inPreSel ← SP.and s11 (← SP.ltu p2Lo3 nKeep)
  let inPreUnsel ← SP.and s11 (← SP.and inPre (← SP.not (← SP.ltu p2Lo3 nKeep)))
  let inCargDrop ← SP.and s11 (← SP.and (← SP.not inPre) (← SP.ltu p2Lo3 (← SP.add nBefore nDrop)))
  let inCargSel ← SP.and s11 (← SP.and (← SP.not inPre) (← SP.not (← SP.ltu p2Lo3 (← SP.add nBefore nDrop))))
  -- In `inPre`: `E[lhs] = app p2A argExpr`, `cField == p2C`:
  requireEqWhen (← SP.and s11 inPre) tagL (← SP.const 4#64)
  requireEqWhen (← SP.and s11 inPre) ch1L p2A
  requireEqWhen (← SP.and s11 inPre) ch2L p3Spec
  requireEqWhen (← SP.and s11 inPre) cField p2C
  requireEqWhen inPreUnsel rhs p2B
  -- In `inPreSel` or `inCargSel`: `E[rhs] = app p2B argExpr`:
  requireEqWhen (← SP.or inPreSel inCargSel) tagR (← SP.const 4#64)
  requireEqWhen (← SP.or inPreSel inCargSel) ch1R p2B
  requireEqWhen (← SP.or inPreSel inCargSel) ch2R p3Spec
  -- In `!inPre`: `lhs == p2A`, `E[cField] = app p2C argExpr`:
  requireEqWhen (← SP.and s11 (← SP.not inPre)) (← SP.and mC m8) (← SP.const 4#64)
  requireEqWhen (← SP.and s11 (← SP.not inPre)) ch1C p2C
  requireEqWhen (← SP.and s11 (← SP.not inPre)) ch2C p3Spec
  requireEqWhen (← SP.and s11 (← SP.not inPre)) lhs p2A
  requireEqWhen inCargDrop rhs p2B
  -- `s12: Iota` (`p1` is `IW (cls=5)`, `p2` is `IS (cls=6)`, `p1G == p2G` exact schema match, `p1.n1 == nBefore + nCtorArgs`, `E[lhs] = app p1A p1C`, `rhs == p1B`, `p3: lhs : cField`):
  requireEqWhen s12 cls z
  requireEqWhen s12 p1Cls (← SP.const 5#64)
  requireEqWhen s12 p2Cls (← SP.const 6#64)
  requireEqWhen s12 p1G p2G
  let s12Before ← SP.and p2Lo3 m16
  let s12Cargs ← SP.shr p2Lo3 16
  requireEqWhen s12 p1Lo3 (← SP.add s12Before s12Cargs)
  requireEqWhen s12 tagL (← SP.const 4#64)
  requireEqWhen s12 ch1L p1A
  requireEqWhen s12 ch2L p1C
  requireEqWhen s12 rhs p1B
  SP.hashAlloc one fw0 fw1 fw2 fw3

/-- **`R_14: check_nat_mul`** (`cost = 2`): isolated 64-bit binary `Nat` literal `add`/`mul`
evaluation region using `SP.mul` (`IntMulCo`), costing `0` bits whenever untaken (`n_14 == 0`).
Authenticates the operator head `E[fIdx] == Expr.const (if isMul then mulId else addId) []`
against `EnvRoot` (`entryKind = 3` at `natIdsPtr`). The equation holds at the type `cField` that the
premise gives the left side. -/
def zlCheckNatMulSrc : SemSrc := SP.region 14 "check_nat_mul" 2 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openEntId ← SP.const 12#64
  let premId ← SP.const 13#64
  let m8 ← SP.const 0xFF#64
  let advPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, fw0, fw1, fw2) ← SP.hashRead one advPtr
  let adv4 ← SP.addK advPtr 4#64
  let (_, _, _, tyP1Spec) ← SP.hashRead one adv4
  requireEq (← SP.shr hdr 1) z
  let isMul ← SP.bit0 hdr
  requireEq (← SP.and fw0 m8) z
  let myRank ← SP.shr fw0 32
  let (g, cField) ← split32 fw1
  let (lhs, rhs) ← split32 fw2
  -- `g ⊢ E[lhs] : E[cField]`:
  let tyPtr ← SP.call one premId tyP1Spec (← pack32 bundlePtr myRank)
  let (t0, t1, t2, _) ← SP.hashRead one tyPtr
  requireEq (← SP.and t0 m8) one
  let (tG, _) ← split32 t1
  requireEq g tG
  let (tA, tB) ← split32 t2
  requireEq lhs tA
  requireEq cField tB
  -- Open `E[lhs] = app (app (const opId []) (lit a)) (lit b)` and `E[rhs] = lit c`:
  let eL ← SP.call one openEntId lhs bundlePtr
  let (mL, _, kidsL, _) ← SP.hashRead one eL
  requireEq (← SP.and mL m8) (← SP.const 4#64)
  let (app1Idx, litBIdx) ← split32 kidsL
  let eApp1 ← SP.call one openEntId app1Idx bundlePtr
  let (mA1, _, kidsA1, _) ← SP.hashRead one eApp1
  requireEq (← SP.and mA1 m8) (← SP.const 4#64)
  let (fIdx, litAIdx) ← split32 kidsA1
  let eF ← SP.call one openEntId fIdx bundlePtr
  let (mF, constIdF, _, auxF) ← SP.hashRead one eF
  requireEq (← SP.and mF m8) (← SP.const 3#64)
  let (_, ulstF) ← split32 auxF
  let lF ← SP.call one openEntId (← SP.or ulstF (← SP.const 0x100000000#64)) bundlePtr
  let (lmF, _) ← SP.consRead one lF
  requireEq (← SP.and lmF m8) (← SP.const 5#64)
  let b11 ← SP.addK bundlePtr 11#64
  let (_, natIdsPtr) ← SP.consRead one b11
  requireMask (← SP.neZero natIdsPtr)
  let (_, addId) ← SP.consRead one (← SP.addK natIdsPtr 1#64)
  let (mulId, _) ← SP.consRead one (← SP.addK natIdsPtr 2#64)
  let expOpId ← SP.mux isMul mulId addId
  requireEq constIdF expOpId
  let eA ← SP.call one openEntId litAIdx bundlePtr
  let (mA, valA, _, _) ← SP.hashRead one eA
  let eB ← SP.call one openEntId litBIdx bundlePtr
  let (mB, valB, _, _) ← SP.hashRead one eB
  let eR ← SP.call one openEntId rhs bundlePtr
  let (mR, valR, _, _) ← SP.hashRead one eR
  requireEq (← SP.and mA m8) (← SP.const 8#64)
  requireEq (← SP.and mB m8) (← SP.const 8#64)
  requireEq (← SP.and mR m8) (← SP.const 8#64)
  let (prodLo, prodHi) ← SP.mul valA valB
  requireEqWhen isMul prodHi z
  let sumAB ← SP.add valA valB
  -- No 64-bit wrapping overflow on `sumAB`: `valA <= sumAB`
  requireWhen (← SP.not isMul) (← leMask valA sumAB)
  let expVal ← SP.mux isMul prodLo sumAB
  requireEq valR expVal
  SP.hashAlloc one fw0 fw1 fw2 z

/-- **`R_0: zklean_root`** (`cost = 2`): main `.zolean` theorem certificate verifier.
Authenticates 48-byte `EnvRoot`, builds and pins `lvlRoot`, `exprRoot`, `cutRoot`, and `portRoot`
inside `sem_vm`, folds all salted `DRGLINK/BUS/v1` 48-byte bus port commitments, checks the closed
root `HasType ⟨env, []⟩ [] pf goalExpr` derivation, and settles `TS12_64(bindPre || bindGoal)`. -/
def zlRootSrc : SemSrc := SP.region 0 "zklean_root" 2 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openId ← SP.const 2#64
  let busId ← SP.const 3#64
  let buildId ← SP.const 4#64
  let openEntId ← SP.const 12#64
  let premId ← SP.const 13#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let hdrPtr ← SP.arg0
  let modeFlag ← SP.arg1
  let (er0, er1, er2, er3) ← SP.hashRead one hdrPtr
  let h2 ← SP.addK hdrPtr 2#64
  let (er4, er5, envCount, bundlePtr) ← SP.hashRead one h2
  let h4 ← SP.addK hdrPtr 4#64
  let (gh0, gh1, gh2, gh3) ← SP.hashRead one h4
  let h6 ← SP.addK hdrPtr 6#64
  let (gh4, gh5, goalSpecPtr, _) ← SP.hashRead one h6
  requireEq (← SP.shr bundlePtr 32) z
  -- Read `bundlePtr` roots, depths, counts, and `natIdsPtr`:
  let (em0, em1, em2, em3) ← SP.hashRead one bundlePtr
  let expPortRoot ← SP.hashRead one (← SP.addK bundlePtr 8#64)
  let (depthsWord, countsWord) ← SP.consRead one (← SP.addK bundlePtr 10#64)
  let (arrsPtr, natIdsPtr) ← SP.consRead one (← SP.addK bundlePtr 11#64)
  let envDepth ← SP.and depthsWord m8
  let lvlDepth ← SP.and (← SP.shr depthsWord 8) m8
  let exprDepth ← SP.and (← SP.shr depthsWord 16) m8
  let cutDepth ← SP.and (← SP.shr depthsWord 24) m8
  let portDepth ← SP.and (← SP.shr depthsWord 32) m8
  let nL ← SP.and countsWord m16
  let nE ← SP.and (← SP.shr countsWord 16) m16
  let nCut ← SP.and (← SP.shr countsWord 32) m16
  let nPorts ← SP.shr countsWord 48
  requireMask (← SP.neZero nE)
  -- Enforce `depth < 30` and `cnt <= (1 << depth)` across all five tables (`C-01`):
  requireMask (← leMask envCount (← pow2Lt30 envDepth))
  requireMask (← leMask nL (← pow2Lt30 lvlDepth))
  requireMask (← leMask nE (← pow2Lt30 exprDepth))
  requireMask (← leMask nCut (← pow2Lt30 cutDepth))
  requireMask (← leMask nPorts (← pow2Lt30 portDepth))
  -- 1. Verify outer 48B (`6`-word, 384-bit) `EnvRoot` commitment (`H-01`):
  let dER ← SP.const domEnvRoot
  let calcEnv ← hash8 one dER envDepth envCount em0 em1 em2 em3 z
  requireHashEq calcEnv (er0, er1, er2, er3)
  let dER1 ← SP.const (domEnvRoot ^^^ 1#64)
  let (ehi0, ehi1, _, _) ← hash8 one dER1 em0 em1 em2 em3 envCount envDepth calcEnv.1
  let notFF ← SP.const 0xFFFFFFFFFFFFFF00#64
  let expEr5 ← SP.or (← SP.and ehi1 notFF) (← SP.and envDepth m8)
  requireEq er4 ehi0
  requireEq er5 expEr5
  -- 2. If `natIdsPtr != 0`, verify `(natId, zeroId, succId, addId, mulId)` against `envMerkleRoot` (`entryKind = 3`):
  let hasNat ← SP.neZero natIdsPtr
  let (natId, zeroId) ← SP.consRead hasNat natIdsPtr
  let (succId, addId) ← SP.consRead hasNat (← SP.addK natIdsPtr 1#64)
  let (mulId, natEnvInfoPtr) ← SP.consRead hasNat (← SP.addK natIdsPtr 2#64)
  let (natEnvIdx, natEnvPath) ← SP.consRead hasNat natEnvInfoPtr
  let dEL ← SP.const domEnvLeaf
  let (nl0, nl1, nl2, nl3) ← hash8 hasNat dEL (← SP.const 3#64) natId zeroId succId addId mulId z
  let nlPtr ← SP.hashAlloc hasNat nl0 nl1 nl2 nl3
  let natReq ← SP.hashAlloc hasNat (← SP.or envDepth (← SP.shl natEnvIdx 16)) natEnvPath bundlePtr z
  let _ ← SP.call hasNat openId nlPtr natReq
  -- 3. Certify `lvlCertArr`, `exprCertArr`, `cutCertArr`, and `portRoot` inside `sem_vm` (`Fable T2` closed!):
  let zeroH := (z, z, z, z)
  let hasL ← SP.neZero nL
  let _ ← SP.call hasL buildId (← SP.shl lvlDepth 8) bundlePtr
  let _ ← SP.call one buildId (← SP.or one (← SP.shl exprDepth 8)) bundlePtr
  let hasCut ← SP.neZero nCut
  let _ ← SP.call hasCut buildId (← SP.or (← SP.const 2#64) (← SP.shl cutDepth 8)) bundlePtr
  let hasPort ← SP.neZero nPorts
  let gotPPtr ← SP.call hasPort buildId (← SP.or (← SP.const 3#64) (← SP.shl portDepth 8)) bundlePtr
  let gotP ← SP.hashRead hasPort gotPPtr
  requireHashEqWhen hasPort gotP expPortRoot
  requireHashEqWhen (← SP.not hasPort) zeroH expPortRoot
  -- 4. Fold salted `DRGLINK/BUS/v1` 48-byte (`6`-word) bus port commitments into 6-word `busAcc` (`ba0..ba5`):
  let (_, portArr) ← SP.consRead hasPort (← SP.addK arrsPtr 1#64)
  let zAccPtr ← SP.hashAlloc one z z z z
  let initBusSt ← SP.hashAlloc one portArr zAccPtr zAccPtr h4
  let busOutSt ← SP.call hasPort busId (← pack32 z nPorts) initBusSt
  let finalBusSt ← SP.mux hasPort busOutSt initBusSt
  let (_, finalAccLo, finalAccHi, _) ← SP.hashRead one finalBusSt
  let (ba0, ba1, ba2, ba3) ← SP.hashRead one finalAccLo
  let (ba4, ba5, _, _) ← SP.hashRead one finalAccHi
  -- 5. Verify root Goal Fact (`HasType ⟨env, []⟩ [] pf goalExpr`) and all 6 words of `goal_expr_hash` (`H-01`):
  let goalArg1 ← pack32 bundlePtr (← SP.const emptyCtxSentinel)
  let goalFactPtr ← SP.call one premId goalSpecPtr goalArg1
  let (gf0, gf1, gf2, _) ← SP.hashRead one goalFactPtr
  requireEq (← SP.and gf0 m8) one
  let (goalCtx, _) ← split32 gf1
  requireEq goalCtx (← SP.const emptyCtxSentinel)
  let (_, goalExprIdx) ← split32 gf2
  let geData ← SP.call one openEntId goalExprIdx bundlePtr
  let geHash ← SP.hashRead one (← SP.addK geData 2#64)
  requireHashEq geHash (gh0, gh1, gh2, gh3)
  let dG1 ← SP.const (domZoleanGoal ^^^ 1#64)
  let (ghi0, ghi1, _, _) ← hash8 one dG1 geHash.1 geHash.2.1 geHash.2.2.1 geHash.2.2.2 z z z
  requireEq gh4 ghi0
  requireEq gh5 ghi1
  -- 6. Settle `TS12_64(bindPre(envRoot48, busAcc48) || bindGoal(goalHash48, modeFlag))`:
  let dPre ← SP.const domZoleanPre
  let (p0, p1, p2, p3) ← hash8 one dPre er0 er1 er2 er3 er4 er5 envDepth
  let (bp0, bp1, bp2, bp3) ← hash8 one p0 p1 p2 p3 ba0 ba1 ba2 ba3
  let (bph0, bph1, bph2, bph3) ← hash8 one bp0 bp1 bp2 bp3 ba4 ba5 envDepth z
  let dGoal ← SP.const domZoleanGoal
  let (bg0, bg1, bg2, bg3) ← hash8 one dGoal gh0 gh1 gh2 gh3 gh4 gh5 modeFlag
  let (st0, st1, st2, st3) ← hash8 one bph0 bph1 bph2 bph3 bg0 bg1 bg2 bg3
  SP.hashAlloc one st0 st1 st2 st3

/-- **`R_15: reflect_upgrade`** (`cost = 2`, "Animating the Ghosts" Composition #2):
1. Runs an in-VM upgrade transformation on `synthCmdWord` (`arg1`: `opMode = 1` transforms
   iterative `spendIter` `act = 4` into O(1) batch `spendBatch` `act = 3` and enforces `onExpired = refuse`;
   `opMode = 0` evaluates `(aS, aE, aN, aX)` directly);
2. Reflects the synthesized `CodeTerm` into `ZkLean`'s `exprRoot`, **explicitly enforcing closed
   constructor normal form `isCtorNF == 1` (Fable `T3`)** and verifying the exact constructor spine
   `Code.mk aS aE aN aX` and goal `FloorStatement code`;
3. Calls `R_0: zklean_root` (`modeFlag = 1`) in the **same `sem_vm` transaction** to verify the
   hidden ZK proof of `FloorStatement code` (`Refines ∧ Live`)! -/
def zlReflectUpgradeSrc : SemSrc := SP.region 15 "reflect_upgrade" 2 do
  let one ← SP.const 1#64
  let rootId ← SP.const 0#64
  let openEntId ← SP.const 12#64
  let m8 ← SP.const 0xFF#64
  let refPtr ← SP.arg0
  let cmdWord ← SP.arg1
  -- Unpack `cmdWord = opMode | (inS << 8) | (inE << 16) | (inN << 24) | (inX << 32)`:
  let opMode ← SP.and cmdWord m8
  let inS ← SP.and (← SP.shr cmdWord 8) m8
  let inE ← SP.and (← SP.shr cmdWord 16) m8
  let inN ← SP.and (← SP.shr cmdWord 24) m8
  let inX ← SP.and (← SP.shr cmdWord 32) m8
  let isOpt ← SP.eq opMode one
  let isRaw ← SP.isZero opMode
  requireMask (← SP.or isRaw isOpt)
  -- In-VM upgrade transform: when `isOpt` and `inN == 4 (spendIter)`, emit `effN = 3 (spendBatch)` and `effX = 0 (refuse)`!
  let z ← SP.const 0#64
  let nIsIter ← SP.eq inN (← SP.const 4#64)
  let optN ← SP.mux nIsIter (← SP.const 3#64) inN
  let effS := inS
  let effE := inE
  let effN ← SP.mux isOpt optN inN
  let effX ← SP.mux isOpt z inX
  -- Read reflection header: `(zlHeaderPtr, codeExprIdx, goalExprIdx, floorHeadConstId)` + ctor id table:
  let (zlHdrPtr, codeIdx, goalIdx, floorHeadId) ← SP.hashRead one refPtr
  let (codeMkId, act0Id, act1Id, act2Id) ← SP.hashRead one (← SP.addK refPtr 2#64)
  let (act3Id, act4Id, _, _) ← SP.hashRead one (← SP.addK refPtr 4#64)
  let (_, _, _, bundlePtr) ← SP.hashRead one (← SP.addK zlHdrPtr 2#64)
  -- Map `eff ∈ 0..4` to expected `Act` constructor constant ID:
  let mapAct (actCode : Nat) : SP Nat := do
    requireLt actCode (← SP.const 5#64)
    let c0 ← SP.eq actCode z
    let c1 ← SP.eq actCode one
    let c2 ← SP.eq actCode (← SP.const 2#64)
    let c3 ← SP.eq actCode (← SP.const 3#64)
    SP.mux c0 act0Id (← SP.mux c1 act1Id (← SP.mux c2 act2Id (← SP.mux c3 act3Id act4Id)))
  let expIdS ← mapAct effS
  let expIdE ← mapAct effE
  let expIdN ← mapAct effN
  let expIdX ← mapAct effX
  -- Open `E[codeIdx]` and enforce Fable `T3` Closed Constructor Normal Form (`isCtorNF == 1`, `rng == 0`, `fv == 0`, `lp == 0`)!
  let cData ← SP.call one openEntId codeIdx bundlePtr
  let (mCode, _, kidsCode, _) ← SP.hashRead one cData
  requireEq (← SP.and mCode m8) (← SP.const 4#64)
  requireEq (← SP.and (← SP.shr mCode 10) one) one -- `isCtorNF == 1`!
  requireEq (← SP.shr mCode 16) z                  -- `bvarRange == 0` and `fvb == 0`!
  let (ap3Idx, argXIdx) ← split32 kidsCode
  let ap3D ← SP.call one openEntId ap3Idx bundlePtr
  let (mAp3, _, kidsAp3, _) ← SP.hashRead one ap3D
  requireEq (← SP.and mAp3 m8) (← SP.const 4#64)
  let (ap2Idx, argNIdx) ← split32 kidsAp3
  let ap2D ← SP.call one openEntId ap2Idx bundlePtr
  let (mAp2, _, kidsAp2, _) ← SP.hashRead one ap2D
  requireEq (← SP.and mAp2 m8) (← SP.const 4#64)
  let (ap1Idx, argEIdx) ← split32 kidsAp2
  let ap1D ← SP.call one openEntId ap1Idx bundlePtr
  let (mAp1, _, kidsAp1, _) ← SP.hashRead one ap1D
  requireEq (← SP.and mAp1 m8) (← SP.const 4#64)
  let (mkIdx, argSIdx) ← split32 kidsAp1
  -- Verify constructor leaves `Code.mk`, `aS`, `aE`, `aN`, `aX` (each already authenticated as `ConstKind.ctor` in `EnvRoot` by `isCtorNF == 1`!):
  let checkCtorLeaf (eIdx expId : Nat) : SP Unit := do
    let d ← SP.call one openEntId eIdx bundlePtr
    let (m, cid, _, _) ← SP.hashRead one d
    requireEq (← SP.and m m8) (← SP.const 3#64)
    requireEq (← SP.and (← SP.shr m 10) one) one
    requireEq cid expId
  checkCtorLeaf mkIdx codeMkId
  checkCtorLeaf argSIdx expIdS
  checkCtorLeaf argEIdx expIdE
  checkCtorLeaf argNIdx expIdN
  checkCtorLeaf argXIdx expIdX
  -- Verify `E[goalIdx] = .app (.const floorHeadId []) E[codeIdx]`:
  let gData ← SP.call one openEntId goalIdx bundlePtr
  let (mGoal, _, kidsGoal, _) ← SP.hashRead one gData
  requireEq (← SP.and mGoal m8) (← SP.const 4#64)
  let (headIdx, gArgIdx) ← split32 kidsGoal
  requireEq gArgIdx codeIdx
  let hData ← SP.call one openEntId headIdx bundlePtr
  let (mHead, headCid, _, auxHead) ← SP.hashRead one hData
  requireEq (← SP.and mHead m8) (← SP.const 3#64)
  requireEq headCid floorHeadId
  let (_, headUlst) ← split32 auxHead
  let headLvl ← SP.call one openEntId (← SP.or headUlst (← SP.const 0x100000000#64)) bundlePtr
  let (mHeadLvl, _) ← SP.consRead one headLvl
  requireEq (← SP.and mHeadLvl m8) (← SP.const 5#64)
  -- Verify `goalIdx` is the exact goal checked by `R_0: zklean_root` (`zlHdrPtr + 4` holds `zlGoalHash`):
  let gHash ← SP.hashRead one (← SP.addK gData 2#64)
  let zlGoalHash ← SP.hashRead one (← SP.addK zlHdrPtr 4#64)
  requireHashEq gHash zlGoalHash
  -- Call `R_0: zklean_root` (`modeFlag = 1`) in the SAME `sem_vm` transaction!
  SP.call one rootId zlHdrPtr one

/-- **The 24-Region Narrow Ragged `ZkLeanSemVm` Book (`zklean_semvm.sembook`).**
Includes `R_0..R_16` core kernel checking plus `R_17..R_23` linear-pass custom user inductive
verification (`#IND/#CTOR/#REC` strict positivity, 2-word SWAR `LevelNorm`, `Prop` large-elim
guard, canonical recursor & `ι`-reduction synthesis, and Merkle extension binding). -/
def zkLeanSemBook : SemBook :=
  { name := "zklean_semvm"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [
      zlRootSrc,             -- R_0
      zlMerkleClimbSrc,      -- R_1
      zlMerkleOpenSrc,       -- R_2
      zlBusPortChainSrc,     -- R_3
      zlBuildTableTreeSrc,   -- R_4
      zlCheckLvlSrc,         -- R_5
      zlCheckExprLeafSrc,    -- R_6
      zlCheckExprNodeSrc,    -- R_7
      zlCheckCiteAndCtxSrc,  -- R_8
      zlCheckEqStructSrc,    -- R_9
      zlCheckCongSubstAppSrc,-- R_10
      zlCheckBindIotaSrc,    -- R_11
      zlOpenEntrySrc,        -- R_12
      zlGetPremiseSrc,       -- R_13
      zlCheckNatMulSrc,      -- R_14
      zlReflectUpgradeSrc,   -- R_15
      zlCheckLvlListEqSrc    -- R_16
    ] ++ PanZk.ZkLean.InductiveKernelCheck.indCheckSemBookRegions }

/-! ### 7b. Universal Rule-Hiding `zkHolSemBook` Regions (`R_0 .. R_10`) -/

/-- **`R_4 (HOL): hol_node`** (`cost = 1`): checks `PanZk.ZkHol.rowOk` across all 11 node tags
(`0..10`) with strict `child < myIdx` (Fable `T1`), canonical unused-field zeroing, arrow typing,
`bool` closedness, `absCovered` (`K_BVOK` witness on `abs`), `rng` recomputation, and in-circuit
canonical semantic AST hashing (`nh0..3`), reading children via zero-hash `PointerLinkCo`-pinned
`nodeCertArr` and `memoCertArr`. -/
def zhNodeSrc : SemSrc := SP.region 4 "hol_node" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let itemPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, w0, w1, bvMemoIdx) ← SP.hashRead one itemPtr
  let (myIdx, _) ← split32 hdr
  let tag ← SP.and w0 m8
  let rng ← SP.and (← SP.shr w0 8) m16
  let padByte ← SP.and (← SP.shr w0 24) m8
  requireEq padByte z
  let a ← SP.shr w0 32
  let (b, c) ← split32 w1
  let (nodeCertArr, memoCertArr) ← SP.consRead one (← SP.addK bundlePtr 2#64)
  let (nNames, nStrs) ← SP.consRead one (← SP.addK bundlePtr 12#64)
  let (_, countsWord) ← SP.consRead one (← SP.addK bundlePtr 13#64)
  let nM ← SP.and (← SP.shr countsWord 16) m16
  let openNode (cond cIdx : Nat) : SP (Nat × Nat × (Nat × Nat × Nat × Nat)) := do
    requireLtWhen cond cIdx myIdx
    let (_, recPtr) ← SP.consRead cond (← SP.add nodeCertArr cIdx)
    requireEqWhen cond (← SP.bit0 recPtr) z
    let (cw0, cw1, _, _) ← SP.hashRead cond recPtr
    let (ch0, ch1, ch2, ch3) ← SP.hashRead cond (← SP.addK recPtr 2#64)
    return (cw0, cw1, (ch0, ch1, ch2, ch3))
  let t0 ← SP.eq tag z
  let t1 ← SP.eq tag one
  let t2 ← SP.eq tag (← SP.const 2#64)
  let t3 ← SP.eq tag (← SP.const 3#64)
  let t4 ← SP.eq tag (← SP.const 4#64)
  let t5 ← SP.eq tag (← SP.const 5#64)
  let t6 ← SP.eq tag (← SP.const 6#64)
  let t7 ← SP.eq tag (← SP.const 7#64)
  let t8 ← SP.eq tag (← SP.const 8#64)
  let t9 ← SP.eq tag (← SP.const 9#64)
  let t10 ← SP.eq tag (← SP.const 10#64)
  let isTyTag := fun (tg : Nat) => do SP.ltu tg (← SP.const 4#64)
  let isTmTag := fun (tg : Nat) => do
    let ge4 ← leMask (← SP.const 4#64) tg
    let lt9 ← SP.ltu tg (← SP.const 9#64)
    SP.and ge4 lt9
  let isListTag := fun (tg : Nat) => do
    let e9 ← SP.eq tg (← SP.const 9#64)
    let e10 ← SP.eq tg (← SP.const 10#64)
    SP.or e9 e10
  let okTag ← SP.or (← SP.or (← isTyTag tag) (← isTmTag tag)) (← isListTag tag)
  requireMask okTag
  -- Canonical zeroing of unused fields so `Node.view n₁ = Node.view n₂ ↔ n₁.pack = n₂.pack`:
  requireEqWhen t9 a z
  requireEqWhen (← SP.or t0 (← SP.or t1 t9)) b z
  requireEqWhen (← SP.not (← SP.or t3 (← SP.or t7 t8))) c z
  requireLtWhen t0 a nStrs
  requireLtWhen (← SP.or (← SP.or t1 t2) (← SP.or t3 (← SP.or t4 t5))) a nNames
  requireEqWhen (← SP.or (← isTyTag tag) (← isListTag tag)) rng z
  requireEqWhen (← SP.or t4 t5) rng z
  requireEqWhen t6 rng (← SP.addK a 1#64)
  let openA ← SP.or (← SP.or t7 t8) t10
  let (aw0, aw1, ah) ← openNode openA a
  let aTag ← SP.and aw0 m8
  let aRng ← SP.and (← SP.shr aw0 8) m16
  let (aF2, aF3) ← split32 aw1
  let aTy ← SP.mux (← leMask (← SP.const 7#64) aTag) aF3 aF2
  let openB ← SP.or (← SP.or (← SP.or t2 t3) (← SP.or t4 t5)) (← SP.or (← SP.or t6 t7) (← SP.or t8 t10))
  let (bw0, bw1, bh) ← openNode openB b
  let bTag ← SP.and bw0 m8
  let bRng ← SP.and (← SP.shr bw0 8) m16
  let (bF2, bF3) ← split32 bw1
  let bTy ← SP.mux (← leMask (← SP.const 7#64) bTag) bF3 bF2
  let openC ← SP.or t3 (← SP.or t7 t8)
  let (cw0, cw1, ch) ← openNode openC c
  let cTag ← SP.and cw0 m8
  let cName ← SP.shr cw0 32
  let (cArg1, cArg2) ← split32 cw1
  requireWhen (← SP.or t2 (← SP.or t3 (← SP.or t4 (← SP.or t5 t6)))) (← isTyTag bTag)
  requireWhen openC (← isTyTag cTag)
  requireWhen t8 (← isTyTag aTag)
  requireWhen (← SP.or t7 t10) (← isTmTag aTag)
  requireWhen (← SP.or t7 t8) (← isTmTag bTag)
  requireWhen t10 (← isListTag bTag)
  let needATy ← SP.or t7 t10
  let (ftw0, ftw1, _) ← openNode needATy aTy
  requireEqWhen t7 (← SP.and ftw0 m8) (← SP.const 3#64)
  requireEqWhen t7 (← SP.shr ftw0 32) one
  let (ftDom, ftCod) ← split32 ftw1
  requireEqWhen t7 ftDom bTy
  requireEqWhen t7 ftCod c
  requireEqWhen t7 rng (← maxU aRng bRng)
  requireEqWhen t8 cTag (← SP.const 3#64)
  requireEqWhen t8 cName one
  requireEqWhen t8 cArg1 a
  requireEqWhen t8 cArg2 bTy
  requireEqWhen t8 rng (← sub1Sat bRng)
  -- `absCovered` (`K_BVOK` in `memoCertArr[bvMemoIdx]`, 0 sponge hashes!):
  requireLtWhen t8 bvMemoIdx nM
  let (_, bvRecPtr) ← SP.consRead t8 (← SP.add memoCertArr bvMemoIdx)
  requireEqWhen t8 (← SP.bit0 bvRecPtr) z
  let (bvMw0, bvMw1, _, _) ← SP.hashRead t8 bvRecPtr
  requireEqWhen t8 bvMw0 (← pack32 (← SP.const 3#64) z)
  requireEqWhen t8 bvMw1 (← pack32 b a)
  requireEqWhen t10 (← SP.and ftw0 m8) one
  requireEqWhen t10 (← SP.shr ftw0 32) (← SP.const 2#64)
  requireEqWhen t10 aRng z
  -- Compute canonical arena-index-independent semantic AST hash `nh0..3`:
  let useAB ← SP.or (← SP.or t7 t8) t10
  let (pab0, pab1, pab2, pab3) ← hash8 useAB ah.1 ah.2.1 ah.2.2.1 ah.2.2.2 bh.1 bh.2.1 bh.2.2.1 bh.2.2.2
  let useC2 ← SP.or t3 (← SP.or t7 t8)
  let l2_0 ← SP.mux t3 bh.1 pab0
  let l2_1 ← SP.mux t3 bh.2.1 pab1
  let l2_2 ← SP.mux t3 bh.2.2.1 pab2
  let l2_3 ← SP.mux t3 bh.2.2.2 pab3
  let (pc0, pc1, pc2, pc3) ← hash8 useC2 l2_0 l2_1 l2_2 l2_3 ch.1 ch.2.1 ch.2.2.1 ch.2.2.2
  let scalarA ← SP.mux (← leMask tag (← SP.const 6#64)) a z
  let useBhOnly ← SP.or t2 (← SP.or t4 (← SP.or t5 t6))
  let sw3 ← SP.mux useBhOnly bh.1 (← SP.mux t10 pab0 (← SP.mux useC2 pc0 z))
  let sw4 ← SP.mux useBhOnly bh.2.1 (← SP.mux t10 pab1 (← SP.mux useC2 pc1 z))
  let sw5 ← SP.mux useBhOnly bh.2.2.1 (← SP.mux t10 pab2 (← SP.mux useC2 pc2 z))
  let sw6 ← SP.mux useBhOnly bh.2.2.2 (← SP.mux t10 pab3 (← SP.mux useC2 pc3 z))
  let dHSem ← SP.const domHolSem
  let (nh0, nh1, nh2, nh3) ← hash8 one dHSem tag scalarA sw3 sw4 sw5 sw6 z
  let hdrOut ← SP.hashAlloc one w0 w1 z z
  let semOut ← SP.hashAlloc one nh0 nh1 nh2 nh3
  SP.consAlloc one hdrOut semOut

/-- **`R_5 (HOL): hol_sort`** (`cost = 1`, **0 sponge hashes!**): walks `i = 0 .. nA - 1` in
strictly increasing 128-bit `(w0, w1)` order reading `nodeCertArr[origIdx]`, proving
`(ar.map Node.view).Nodup`! -/
def zhSortSrc : SemSrc := SP.region 5 "hol_sort" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const 5#64
  let idxCnt ← SP.arg0
  let stPtr ← SP.arg1
  let (idx, nA) ← split32 idxCnt
  let (sortArr, prevAndBundle) ← SP.consRead one stPtr
  let (prevPtr, bundlePtr) ← SP.consRead one prevAndBundle
  let cont ← SP.ltu idx nA
  let (_, origIdx) ← SP.consRead cont (← SP.add sortArr idx)
  requireLtWhen cont origIdx nA
  let (nodeCertArr, _) ← SP.consRead cont (← SP.addK bundlePtr 2#64)
  let (_, recPtr) ← SP.consRead cont (← SP.add nodeCertArr origIdx)
  requireEqWhen cont (← SP.bit0 recPtr) z
  let (w0, w1, _, _) ← SP.hashRead cont recPtr
  let hasPrev ← SP.and cont (← SP.neZero idx)
  let (pw0, pw1) ← SP.consRead hasPrev prevPtr
  let ltHi ← SP.ltu pw0 w0
  let eqHi ← SP.eq pw0 w0
  let ltLo ← SP.ltu pw1 w1
  let lexOk ← SP.or ltHi (← SP.and eqHi ltLo)
  requireWhen hasPrev lexOk
  let nextPrev ← SP.consAlloc cont w0 w1
  let nextPB ← SP.consAlloc cont nextPrev bundlePtr
  let nextSt ← SP.consAlloc cont sortArr nextPB
  let nextIC ← pack32 (← SP.addK idx 1#64) nA
  let rec ← SP.call cont selfId nextIC nextSt
  SP.mux cont rec one

/-- **`R_9 (HOL): hol_env_entry`** (`cost = 1`, **0 sponge hashes!**): certifies sentinel-bracketed
`ty_envs` & `fv_envs` entries (`PanZk.ZkHol.envsOk`) for `envCertArr`.
Key format for real entries (`0 < idx < nEnvAll - 1`):
`key64 = (1 << 62) | (isFv << 63) | (envId << 32) | key32`, so `0 < key64 < 0xFFFF_FFFF_FFFF_FFFF`! -/
def zhEnvEntrySrc : SemSrc := SP.region 9 "hol_env_entry" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let itemPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, key64, val, _) ← SP.hashRead one itemPtr
  let (myIdx, _) ← split32 hdr
  let (nodeCertArr, _) ← SP.consRead one (← SP.addK bundlePtr 2#64)
  let (_, nStrs) ← SP.consRead one (← SP.addK bundlePtr 12#64)
  let (_, countsWord) ← SP.consRead one (← SP.addK bundlePtr 13#64)
  let (_, sortPtrs) ← SP.consRead one (← SP.addK bundlePtr 14#64)
  let (nTyEnvs, nFvEnvs) ← SP.consRead one (← SP.addK sortPtrs 1#64)
  let nA ← SP.and countsWord m16
  let nEnvAll ← SP.shr countsWord 48
  let isLo ← SP.isZero myIdx
  let isHi ← SP.eq (← SP.addK myIdx 1#64) nEnvAll
  let isReal ← SP.and (← SP.not isLo) (← SP.not isHi)
  requireEqWhen isLo key64 z
  requireEqWhen isLo val z
  requireEqWhen isHi key64 (← SP.const 0xFFFFFFFFFFFFFFFF#64)
  requireEqWhen isHi val z
  -- Unpack `key64` on real entries:
  let (key32, hi32) ← split32 key64
  let tagBit ← SP.and (← SP.shr hi32 30) one
  let isFv ← SP.neZero (← SP.shr hi32 31)
  let envId ← SP.and hi32 (← SP.const 0x3FFFFFFF#64)
  requireEqWhen isReal tagBit one
  let isTyEnv ← SP.and isReal (← SP.not isFv)
  let isFvEnv ← SP.and isReal isFv
  requireLtWhen isTyEnv envId nTyEnvs
  requireLtWhen isTyEnv key32 nStrs
  requireLtWhen isFvEnv envId nFvEnvs
  -- Open `val` (and `key32` for `fv_envs`) directly in `nodeCertArr`:
  let openN (cond nIdx : Nat) : SP (Nat × Nat) := do
    requireLtWhen cond nIdx nA
    let (_, recPtr) ← SP.consRead cond (← SP.add nodeCertArr nIdx)
    requireEqWhen cond (← SP.bit0 recPtr) z
    let (nw0, nw1, _, _) ← SP.hashRead cond recPtr
    return (nw0, nw1)
  let (vw0, vw1) ← openN isReal val
  let vTag ← SP.and vw0 m8
  let vRng ← SP.and (← SP.shr vw0 8) m16
  let (vF2, vF3) ← split32 vw1
  let vTy ← SP.mux (← leMask (← SP.const 7#64) vTag) vF3 vF2
  requireLtWhen isTyEnv vTag (← SP.const 4#64)
  requireWhen isFvEnv (← SP.and (← leMask (← SP.const 4#64) vTag) (← SP.ltu vTag (← SP.const 9#64)))
  requireEqWhen isFvEnv vRng z
  let (kw0, kw1) ← openN isFvEnv key32
  requireEqWhen isFvEnv (← SP.and kw0 m8) (← SP.const 5#64)
  let (kTy, _) ← split32 kw1
  requireEqWhen isFvEnv vTy kTy
  SP.hashAlloc one key64 val z z

/-- **`R_10 (HOL): hol_env_sort`** (`cost = 1`, **0 sponge hashes!**): walks `i = 0 .. nEnvAll - 1`,
checking `key64[0] == 0`, `key64[nEnvAll - 1] == !0`, and strict `key64[i - 1] < key64[i]`
directly over `envCertArr`! -/
def zhEnvSortSrc : SemSrc := SP.region 10 "hol_env_sort" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const 10#64
  let idxCnt ← SP.arg0
  let stPtr ← SP.arg1
  let (idx, nAll) ← split32 idxCnt
  let (prevKey, bundlePtr) ← SP.consRead one stPtr
  let cont ← SP.ltu idx nAll
  let (_, envCertArr) ← SP.consRead cont (← SP.addK bundlePtr 3#64)
  let (_, recPtr) ← SP.consRead cont (← SP.add envCertArr idx)
  requireEqWhen cont (← SP.bit0 recPtr) z
  let (key64, _, _, _) ← SP.hashRead cont recPtr
  let isZeroIdx ← SP.and cont (← SP.isZero idx)
  let isPosIdx ← SP.and cont (← SP.neZero idx)
  let isLastIdx ← SP.and cont (← SP.eq (← SP.addK idx 1#64) nAll)
  requireEqWhen isZeroIdx key64 z
  requireLtWhen isPosIdx prevKey key64
  requireEqWhen isLastIdx key64 (← SP.const 0xFFFFFFFFFFFFFFFF#64)
  let nextSt ← SP.consAlloc cont key64 bundlePtr
  let rec ← SP.call cont selfId (← pack32 (← SP.addK idx 1#64) nAll) nextSt
  SP.mux cont rec one

/-- **`R_8 (HOL): hol_eq_parts`** (`cost = 1`, **0 sponge hashes!**): full `PanZk.ZkHol.eqParts`
checker on `c = arg0` against `bundlePtr = arg1`, authenticating
`c = App(App(Const(NAME_EQ, al -> (al -> bool)), l, al -> bool), r, bool)` directly in `nodeCertArr`
and returning `SP.hashAlloc one l r al 0`! -/
def zhEqPartsSrc : SemSrc := SP.region 8 "hol_eq_parts" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let cIdx ← SP.arg0
  let bundlePtr ← SP.arg1
  let (nodeCertArr, _) ← SP.consRead one (← SP.addK bundlePtr 2#64)
  let (_, countsWord) ← SP.consRead one (← SP.addK bundlePtr 13#64)
  let nA ← SP.and countsWord m16
  let openN (nIdx : Nat) : SP (Nat × Nat) := do
    requireLt nIdx nA
    let (_, recPtr) ← SP.consRead one (← SP.add nodeCertArr nIdx)
    requireEq (← SP.bit0 recPtr) z
    let (nw0, nw1, _, _) ← SP.hashRead one recPtr
    return (nw0, nw1)
  -- `c == App(c1, r, tb)`
  let (cw0, cw1) ← openN cIdx
  requireEq (← SP.and cw0 m8) (← SP.const 7#64)
  let c1 ← SP.shr cw0 32
  let (r, tb) ← split32 cw1
  -- `c1 == App(e, l, a1)`
  let (c1w0, c1w1) ← openN c1
  requireEq (← SP.and c1w0 m8) (← SP.const 7#64)
  let e ← SP.shr c1w0 32
  let (l, a1) ← split32 c1w1
  -- `e == Const(NAME_EQ=0, eqTy)`
  let (ew0, ew1) ← openN e
  requireEq (← SP.and ew0 m8) (← SP.const 4#64)
  requireEq (← SP.shr ew0 32) z
  let (eqTy, _) ← split32 ew1
  -- `a1 == TyOp2(NAME_ARROW=1, al, b)`
  let (a1w0, a1w1) ← openN a1
  requireEq (← SP.and a1w0 m8) (← SP.const 3#64)
  requireEq (← SP.shr a1w0 32) one
  let (al, b) ← split32 a1w1
  -- `eqTy == TyOp2(NAME_ARROW=1, al, a1)`
  let (etw0, etw1) ← openN eqTy
  requireEq (← SP.and etw0 m8) (← SP.const 3#64)
  requireEq (← SP.shr etw0 32) one
  let (al2, a1b) ← split32 etw1
  requireEq al2 al
  requireEq a1b a1
  -- `b == TyOp0(NAME_BOOL=2)` and `tb == TyOp0(NAME_BOOL=2)`
  let (bw0, _) ← openN b
  requireEq (← SP.and bw0 m8) one
  requireEq (← SP.shr bw0 32) (← SP.const 2#64)
  let (tbw0, _) ← openN tb
  requireEq (← SP.and tbw0 m8) one
  requireEq (← SP.shr tbw0 32) (← SP.const 2#64)
  SP.hashAlloc one l r al z

/-- **`R_6 (HOL): hol_memo`** (`cost = 1`, **0 sponge hashes!**): checks **all 11**
`PanZk.ZkHol.memoOk` kinds (`0..10`) with strict `m_k < myIdx` (Fable `T1`), $O(1)$ `rng <= cut`
bypass, and authenticated hit/miss lookup in sorted `envCertArr` for `K_TYINST` (`TyVar`) and
`K_FSUB` (`Fvar`). -/
def zhMemoSrc : SemSrc := SP.region 6 "hol_memo" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let itemPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, mw0, mw1, mw2) ← SP.hashRead one itemPtr
  let (m2_m3, envLookWord, _, _) ← SP.hashRead one (← SP.addK itemPtr 2#64)
  let (myIdx, _) ← split32 hdr
  let (kind, cut) ← split32 mw0
  let (src, env) ← split32 mw1
  let (dst, m1) ← split32 mw2
  let (m2, m3) ← split32 m2_m3
  requireLt kind (← SP.const 11#64)
  let (nodeCertArr, memoCertArr) ← SP.consRead one (← SP.addK bundlePtr 2#64)
  let (_, envCertArr) ← SP.consRead one (← SP.addK bundlePtr 3#64)
  let (_, countsWord) ← SP.consRead one (← SP.addK bundlePtr 13#64)
  let nA ← SP.and countsWord m16
  let nEnvAll ← SP.shr countsWord 48
  let openN (cond nIdx : Nat) : SP (Nat × Nat) := do
    requireLtWhen cond nIdx nA
    let (_, recPtr) ← SP.consRead cond (← SP.add nodeCertArr nIdx)
    requireEqWhen cond (← SP.bit0 recPtr) z
    let (nw0, nw1, _, _) ← SP.hashRead cond recPtr
    return (nw0, nw1)
  let (sw0, sw1) ← openN one src
  let sTag ← SP.and sw0 m8
  let sRng ← SP.and (← SP.shr sw0 8) m16
  let sA ← SP.shr sw0 32
  let (sB, sC) ← split32 sw1
  let (dw0, dw1) ← openN one dst
  let dTag ← SP.and dw0 m8
  let dA ← SP.shr dw0 32
  let (dB, dC) ← split32 dw1
  let k0 ← SP.isZero kind
  let k1 ← SP.eq kind one
  let k2 ← SP.eq kind (← SP.const 2#64)
  let k3 ← SP.eq kind (← SP.const 3#64)
  let k4 ← SP.eq kind (← SP.const 4#64)
  let k5 ← SP.eq kind (← SP.const 5#64)
  let k6 ← SP.eq kind (← SP.const 6#64)
  let k7 ← SP.eq kind (← SP.const 7#64)
  let k8 ← SP.eq kind (← SP.const 8#64)
  let k9 ← SP.eq kind (← SP.const 9#64)
  let k10 ← SP.eq kind (← SP.const 10#64)
  -- Open `env` node on `K_TSUB (0)`, `K_CLOSE (1)`, `K_NFREE (2)`:
  let needEnvNode ← SP.or k0 (← SP.or k1 k2)
  let (ew0, ew1) ← openN needEnvNode env
  let eTag ← SP.and ew0 m8
  let eA ← SP.shr ew0 32
  let (eB, _) ← split32 ew1
  let isTm (tg : Nat) : SP Nat := do
    SP.and (← leMask (← SP.const 4#64) tg) (← SP.ltu tg (← SP.const 9#64))
  requireWhen (← SP.or k0 (← SP.or k1 (← SP.or k2 (← SP.or k3 (← SP.or k5 k6))))) (← isTm sTag)
  requireWhen k4 (← SP.ltu sTag (← SP.const 4#64))
  requireWhen k0 (← isTm eTag)
  requireEqWhen (← SP.or k1 k2) eTag (← SP.const 5#64)
  -- Open earlier memo obligations `p < myIdx` (`Fable T1`!) directly in `memoCertArr`:
  let openMemo (cond pIdx : Nat) : SP (Nat × Nat × Nat × Nat × Nat) := do
    requireLtWhen cond pIdx myIdx
    let (_, recPtr) ← SP.consRead cond (← SP.add memoCertArr pIdx)
    requireEqWhen cond (← SP.bit0 recPtr) z
    let (pmw0, pmw1, pDst, _) ← SP.hashRead cond recPtr
    let (pk, pc) ← split32 pmw0
    let (ps, pe) ← split32 pmw1
    return (pk, pc, ps, pe, pDst)
  let useM1 ← SP.neZero (← SP.and (← SP.shr hdr 32) one)
  let useM2 ← SP.neZero (← SP.and (← SP.shr hdr 33) one)
  let useM3 ← SP.neZero (← SP.and (← SP.shr hdr 34) one)
  let (m1K, m1C, m1S, m1E, d1) ← openMemo useM1 m1
  let (m2K, m2C, m2S, m2E, d2) ← openMemo useM2 m2
  let (m3K, m3C, m3S, m3E, d3) ← openMemo useM3 m3
  let checkPtr (cond : Nat) (uM pK pC pS pE expK expS expE expC : Nat) : SP Unit := do
    requireWhen cond uM
    requireEqWhen cond pK expK
    requireEqWhen cond pS expS
    requireEqWhen cond pE expE
    requireEqWhen cond pC expC
  let sIs4 ← SP.eq sTag (← SP.const 4#64)
  let sIs5 ← SP.eq sTag (← SP.const 5#64)
  let sIs6 ← SP.eq sTag (← SP.const 6#64)
  let sIs7 ← SP.eq sTag (← SP.const 7#64)
  let sIs8 ← SP.eq sTag (← SP.const 8#64)
  let sIs9 ← SP.eq sTag (← SP.const 9#64)
  let sIs10 ← SP.eq sTag (← SP.const 10#64)
  let rngLe ← leMask sRng cut
  let cutInc ← SP.addK cut 1#64
  -- `K_TSUB (0)`:
  requireEqWhen (← SP.and k0 rngLe) dst src
  let k0Deep ← SP.and k0 (← SP.not rngLe)
  requireEqWhen (← SP.and k0Deep (← SP.or sIs4 sIs5)) dst src
  let k0Bv ← SP.and k0Deep sIs6
  requireEqWhen (← SP.and k0Bv (← SP.ltu sA cut)) dst src
  requireEqWhen (← SP.and k0Bv (← SP.eq sA cut)) dst env
  let k0BvGt ← SP.and k0Bv (← SP.ltu cut sA)
  requireEqWhen k0BvGt dTag (← SP.const 6#64)
  requireEqWhen k0BvGt (← SP.addK dA 1#64) sA
  requireEqWhen k0BvGt dB sB
  let k0App ← SP.and k0Deep sIs7
  checkPtr k0App useM1 m1K m1C m1S m1E z sA env cut
  checkPtr k0App useM2 m2K m2C m2S m2E z sB env cut
  requireEqWhen k0App dTag (← SP.const 7#64)
  requireEqWhen k0App dA d1
  requireEqWhen k0App dB d2
  requireEqWhen k0App dC sC
  let k0Abs ← SP.and k0Deep sIs8
  checkPtr k0Abs useM1 m1K m1C m1S m1E z sB env cutInc
  requireEqWhen k0Abs dTag (← SP.const 8#64)
  requireEqWhen k0Abs dA sA
  requireEqWhen k0Abs dB d1
  requireEqWhen k0Abs dC sC
  -- `K_CLOSE (1)`:
  let fvEqEnv ← SP.and (← SP.eq sA eA) (← SP.eq sB eB)
  let k1FvHit ← SP.and (← SP.and k1 sIs5) fvEqEnv
  let k1FvMiss ← SP.and (← SP.and k1 sIs5) (← SP.not fvEqEnv)
  requireEqWhen k1FvHit dTag (← SP.const 6#64)
  requireEqWhen k1FvHit dA cut
  requireEqWhen k1FvHit dB eB
  requireEqWhen (← SP.or k1FvMiss (← SP.and k1 (← SP.or sIs4 sIs6))) dst src
  let k1App ← SP.and k1 sIs7
  checkPtr k1App useM1 m1K m1C m1S m1E one sA env cut
  checkPtr k1App useM2 m2K m2C m2S m2E one sB env cut
  requireEqWhen k1App dTag (← SP.const 7#64)
  requireEqWhen k1App dA d1
  requireEqWhen k1App dB d2
  requireEqWhen k1App dC sC
  let k1Abs ← SP.and k1 sIs8
  checkPtr k1Abs useM1 m1K m1C m1S m1E one sB env cutInc
  requireEqWhen k1Abs dTag (← SP.const 8#64)
  requireEqWhen k1Abs dA sA
  requireEqWhen k1Abs dB d1
  requireEqWhen k1Abs dC sC
  -- `K_NFREE (2)`:
  requireWhen (← SP.and k2 sIs5) (← SP.not fvEqEnv)
  checkPtr (← SP.and k2 sIs7) useM1 m1K m1C m1S m1E (← SP.const 2#64) sA env z
  checkPtr (← SP.and k2 sIs7) useM2 m2K m2C m2S m2E (← SP.const 2#64) sB env z
  checkPtr (← SP.and k2 sIs8) useM1 m1K m1C m1S m1E (← SP.const 2#64) sB env z
  -- `K_BVOK (3)`:
  let k3Deep ← SP.and k3 (← SP.not rngLe)
  requireWhen (← SP.and k3Deep sIs6) (← SP.or (← SP.not (← SP.eq sA cut)) (← SP.eq sB env))
  checkPtr (← SP.and k3Deep sIs7) useM1 m1K m1C m1S m1E (← SP.const 3#64) sA env cut
  checkPtr (← SP.and k3Deep sIs7) useM2 m2K m2C m2S m2E (← SP.const 3#64) sB env cut
  checkPtr (← SP.and k3Deep sIs8) useM1 m1K m1C m1S m1E (← SP.const 3#64) sB env cutInc
  -- Authenticated `envCertArr` hit/miss lookup for `K_TYINST (4)` on `TyVar (sTag=0)` and `K_FSUB (6)` on `Fvar (sTag=5)`:
  let doTyLook ← SP.and k4 (← SP.isZero sTag)
  let doFvLook ← SP.and k6 sIs5
  let doEnvLook ← SP.or doTyLook doFvLook
  let lookKey32 ← SP.mux doFvLook src sA
  let lookHi ← SP.or (← SP.and env (← SP.const 0x3FFFFFFF#64))
    (← SP.or (← SP.const 0x40000000#64) (← SP.mux doFvLook (← SP.const 0x80000000#64) z))
  let qKey64 ← pack32 lookKey32 lookHi
  let (eIdx, hitFlag) ← split32 envLookWord
  let isHit ← SP.and doEnvLook (← SP.neZero hitFlag)
  let isMiss ← SP.and doEnvLook (← SP.isZero hitFlag)
  requireLtWhen doEnvLook eIdx nEnvAll
  let (_, loRecPtr) ← SP.consRead doEnvLook (← SP.add envCertArr eIdx)
  requireEqWhen doEnvLook (← SP.bit0 loRecPtr) z
  let (kLo, vLo, _, _) ← SP.hashRead doEnvLook loRecPtr
  requireEqWhen isHit kLo qKey64
  requireEqWhen isHit dst vLo
  let eIdx1 ← SP.addK eIdx 1#64
  requireLtWhen isMiss eIdx1 nEnvAll
  let (_, hiRecPtr) ← SP.consRead isMiss (← SP.add envCertArr eIdx1)
  requireEqWhen isMiss (← SP.bit0 hiRecPtr) z
  let (kHi, _, _, _) ← SP.hashRead isMiss hiRecPtr
  requireLtWhen isMiss kLo qKey64
  requireLtWhen isMiss qKey64 kHi
  requireEqWhen isMiss dst src
  -- `K_TYINST (4)` remaining tags (`1, 2, 3`):
  requireEqWhen (← SP.and k4 (← SP.eq sTag one)) dst src
  let k4Op1 ← SP.and k4 (← SP.eq sTag (← SP.const 2#64))
  checkPtr k4Op1 useM1 m1K m1C m1S m1E (← SP.const 4#64) sB env z
  requireEqWhen k4Op1 dTag (← SP.const 2#64)
  requireEqWhen k4Op1 dA sA
  requireEqWhen k4Op1 dB d1
  let k4Op2 ← SP.and k4 (← SP.eq sTag (← SP.const 3#64))
  checkPtr k4Op2 useM1 m1K m1C m1S m1E (← SP.const 4#64) sB env z
  checkPtr k4Op2 useM2 m2K m2C m2S m2E (← SP.const 4#64) sC env z
  requireEqWhen k4Op2 dTag (← SP.const 3#64)
  requireEqWhen k4Op2 dA sA
  requireEqWhen k4Op2 dB d1
  requireEqWhen k4Op2 dC d2
  -- `K_TMINST (5)`:
  let k5Leaf ← SP.and k5 (← SP.or sIs4 (← SP.or sIs5 sIs6))
  checkPtr k5Leaf useM1 m1K m1C m1S m1E (← SP.const 4#64) sB env z
  requireEqWhen k5Leaf dTag sTag
  requireEqWhen k5Leaf dA sA
  requireEqWhen k5Leaf dB d1
  let k5App ← SP.and k5 sIs7
  checkPtr k5App useM1 m1K m1C m1S m1E (← SP.const 5#64) sA env z
  checkPtr k5App useM2 m2K m2C m2S m2E (← SP.const 5#64) sB env z
  checkPtr k5App useM3 m3K m3C m3S m3E (← SP.const 4#64) sC env z
  requireEqWhen k5App dTag (← SP.const 7#64)
  requireEqWhen k5App dA d1
  requireEqWhen k5App dB d2
  requireEqWhen k5App dC d3
  let k5Abs ← SP.and k5 sIs8
  checkPtr k5Abs useM1 m1K m1C m1S m1E (← SP.const 4#64) sA env z
  checkPtr k5Abs useM2 m2K m2C m2S m2E (← SP.const 5#64) sB env z
  checkPtr k5Abs useM3 m3K m3C m3S m3E (← SP.const 4#64) sC env z
  requireEqWhen k5Abs dTag (← SP.const 8#64)
  requireEqWhen k5Abs dA d1
  requireEqWhen k5Abs dB d2
  requireEqWhen k5Abs dC d3
  -- `K_FSUB (6)` remaining tags (`4, 6, 7, 8`):
  requireEqWhen (← SP.and k6 (← SP.or sIs4 sIs6)) dst src
  let k6App ← SP.and k6 sIs7
  checkPtr k6App useM1 m1K m1C m1S m1E (← SP.const 6#64) sA env z
  checkPtr k6App useM2 m2K m2C m2S m2E (← SP.const 6#64) sB env z
  requireEqWhen k6App dTag (← SP.const 7#64)
  requireEqWhen k6App dA d1
  requireEqWhen k6App dB d2
  requireEqWhen k6App dC sC
  let k6Abs ← SP.and k6 sIs8
  checkPtr k6Abs useM1 m1K m1C m1S m1E (← SP.const 6#64) sB env z
  requireEqWhen k6Abs dTag (← SP.const 8#64)
  requireEqWhen k6Abs dA sA
  requireEqWhen k6Abs dB d1
  requireEqWhen k6Abs dC sC
  -- `K_MEM (7)`: `src == HCons(sA, sB)` and `(env == sA || m1 == (K_MEM, sB, env, 0))`
  requireWhen k7 sIs10
  let k7Rec ← SP.and k7 (← SP.not (← SP.eq env sA))
  checkPtr k7Rec useM1 m1K m1C m1S m1E (← SP.const 7#64) sB env z
  -- `K_SUB (8)`: `HNil` or `HCons(sA, sB)` with `((cut != 0 && sA + 1 == cut) || m1 == (K_MEM, env, sA, 0)) && m2 == (K_SUB, sB, env, cut)`
  requireWhen (← SP.or k8 (← SP.or k9 k10)) (← SP.or sIs9 sIs10)
  let k8Cons ← SP.and k8 sIs10
  let k8SkipHd ← SP.and (← SP.neZero cut) (← SP.eq (← SP.addK sA 1#64) cut)
  checkPtr (← SP.and k8Cons (← SP.not k8SkipHd)) useM1 m1K m1C m1S m1E (← SP.const 7#64) env sA z
  checkPtr k8Cons useM2 m2K m2C m2S m2E (← SP.const 8#64) sB env cut
  -- `K_NFREEL (9)`:
  let k9Cons ← SP.and k9 sIs10
  checkPtr k9Cons useM1 m1K m1C m1S m1E (← SP.const 2#64) sA env z
  checkPtr k9Cons useM2 m2K m2C m2S m2E (← SP.const 9#64) sB env z
  -- `K_MAPSUB (10)`:
  let k10Cons ← SP.and k10 sIs10
  let k10SubKind ← SP.mux (← SP.isZero cut) (← SP.const 6#64) (← SP.const 5#64)
  checkPtr k10Cons useM1 m1K m1C m1S m1E k10SubKind sA env z
  checkPtr k10Cons useM2 m2K m2C m2S m2E (← SP.const 7#64) dst d1 z
  checkPtr k10Cons useM3 m3K m3C m3S m3E (← SP.const 10#64) sB env cut
  requireEqWhen k10Cons d3 dst
  SP.hashAlloc one mw0 mw1 dst z

/-- **`R_7 (HOL): hol_step`** (`cost = 1`): checks **all 11** `PanZk.ZkHol.stepOk` / `ruleOk`
rules (`0..10`) with strict `p0 < myIdx ∧ p1 < myIdx` (Fable `T1`), full `R_8: hol_eq_parts`
verification, full `o1..o4` hypothesis-list obligations (`K_SUB`, `K_MAPSUB`, `K_NFREEL`, `K_CLOSE`,
`K_TSUB`, `K_MEM`) via zero-hash `PointerLinkCo` tables, and semantic `R_AXIOM` verification
against 48-byte `HolTheoryRoot`! -/
def zhStepSrc : SemSrc := SP.region 7 "hol_step" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openId ← SP.const 2#64
  let eqPartsId ← SP.const 8#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let itemPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, rule_aux, p0_p1, hyps_concl) ← SP.hashRead one itemPtr
  let (o1_o2, o3_o4, axPath, _) ← SP.hashRead one (← SP.addK itemPtr 2#64)
  let (myIdx, _) ← split32 hdr
  let (rule, aux) ← split32 rule_aux
  let (p0, p1) ← split32 p0_p1
  let (hyps, concl) ← split32 hyps_concl
  let (o1, o2) ← split32 o1_o2
  let (o3, o4) ← split32 o3_o4
  requireLt rule (← SP.const 11#64)
  let (nodeCertArr, memoCertArr) ← SP.consRead one (← SP.addK bundlePtr 2#64)
  let (stepCertArr, _) ← SP.consRead one (← SP.addK bundlePtr 3#64)
  let (depthsWord, countsWord) ← SP.consRead one (← SP.addK bundlePtr 13#64)
  let thDepth ← SP.and depthsWord m8
  let nA ← SP.and countsWord m16
  let nM ← SP.and (← SP.shr countsWord 16) m16
  let openNode (cond nIdx : Nat) : SP (Nat × Nat × (Nat × Nat × Nat × Nat)) := do
    requireLtWhen cond nIdx nA
    let (_, recPtr) ← SP.consRead cond (← SP.add nodeCertArr nIdx)
    requireEqWhen cond (← SP.bit0 recPtr) z
    let (nw0, nw1, _, _) ← SP.hashRead cond recPtr
    let (nh0, nh1, nh2, nh3) ← SP.hashRead cond (← SP.addK recPtr 2#64)
    return (nw0, nw1, (nh0, nh1, nh2, nh3))
  -- `stepOk` header: `concl` is a closed term of type `bool`, and `hyps` is a list (`HNil`/`HCons`):
  let (cw0, cw1, conclSem) ← openNode one concl
  let cTag ← SP.and cw0 m8
  let cRng ← SP.and (← SP.shr cw0 8) m16
  requireWhen one (← SP.and (← leMask (← SP.const 4#64) cTag) (← SP.ltu cTag (← SP.const 9#64)))
  requireEq cRng z
  let (cF2, cF3) ← split32 cw1
  let conclTy ← SP.mux (← leMask (← SP.const 7#64) cTag) cF3 cF2
  let (ctw0, _, _) ← openNode one conclTy
  requireEq (← SP.and ctw0 m8) one
  requireEq (← SP.shr ctw0 32) (← SP.const 2#64)
  let (hw0, _, _) ← openNode one hyps
  let hTag ← SP.and hw0 m8
  requireWhen one (← SP.or (← SP.eq hTag (← SP.const 9#64)) (← SP.eq hTag (← SP.const 10#64)))
  -- Premise step helper enforcing HARD FABLE `T1` (`p < myIdx`) directly in `stepCertArr`:
  let openStep (cond sIdx : Nat) : SP (Nat × Nat) := do
    requireLtWhen cond sIdx myIdx
    let (_, recPtr) ← SP.consRead cond (← SP.add stepCertArr sIdx)
    requireEqWhen cond (← SP.bit0 recPtr) z
    let (sh, sc, _, _) ← SP.hashRead cond recPtr
    return (sh, sc)
  let openOb (cond oIdx : Nat) : SP (Nat × Nat × Nat × Nat × Nat) := do
    requireLtWhen cond oIdx nM
    let (_, recPtr) ← SP.consRead cond (← SP.add memoCertArr oIdx)
    requireEqWhen cond (← SP.bit0 recPtr) z
    let (oMw0, oMw1, oDst, _) ← SP.hashRead cond recPtr
    let (ok, oc) ← split32 oMw0
    let (os, oe) ← split32 oMw1
    return (ok, oc, os, oe, oDst)
  let r0 ← SP.isZero rule
  let r1 ← SP.eq rule one
  let r2 ← SP.eq rule (← SP.const 2#64)
  let r3 ← SP.eq rule (← SP.const 3#64)
  let r4 ← SP.eq rule (← SP.const 4#64)
  let r5 ← SP.eq rule (← SP.const 5#64)
  let r6 ← SP.eq rule (← SP.const 6#64)
  let r7 ← SP.eq rule (← SP.const 7#64)
  let r8 ← SP.eq rule (← SP.const 8#64)
  let r9 ← SP.eq rule (← SP.const 9#64)
  let r10 ← SP.eq rule (← SP.const 10#64)
  let useP0 ← SP.or (← SP.or (← SP.or r1 r2) (← SP.or r3 r6)) (← SP.or r7 (← SP.or r8 r9))
  let useP1 ← SP.or (← SP.or r1 r2) (← SP.or r6 r7)
  let (s0Hyps, s0Concl) ← openStep useP0 p0
  let (s1Hyps, s1Concl) ← openStep useP1 p1
  -- Verify `eqParts` via `R_8: hol_eq_parts` (0 hashes!):
  let needEqC ← SP.or (← SP.or r0 r1) (← SP.or (← SP.or r2 r3) (← SP.or r4 r7))
  let eqCPtr ← SP.call needEqC eqPartsId concl bundlePtr
  let (cL, cR, cAl, _) ← SP.hashRead needEqC eqCPtr
  let needEq0 ← SP.or (← SP.or r1 r2) (← SP.or r3 r6)
  let eq0Ptr ← SP.call needEq0 eqPartsId s0Concl bundlePtr
  let (e0L, e0R, e0Al, _) ← SP.hashRead needEq0 eq0Ptr
  let needEq1 ← SP.or r1 r2
  let eq1Ptr ← SP.call needEq1 eqPartsId s1Concl bundlePtr
  let (e1L, e1R, e1Al, _) ← SP.hashRead needEq1 eq1Ptr
  -- Open memo obligations `o1..o4`:
  let useO1 ← SP.not r0
  let useO2 ← SP.or (← SP.or r1 r2) (← SP.or r3 (← SP.or r6 (← SP.or r7 (← SP.or r8 r9))))
  let (o1K, o1C, o1S, o1E, o1D) ← openOb useO1 o1
  let (o2K, o2C, o2S, o2E, o2D) ← openOb useO2 o2
  let (o3K, o3C, o3S, o3E, _) ← openOb r3 o3
  let (o4K, o4C, o4S, o4E, _) ← openOb r3 o4
  let reqObN (cond ok oc os oe expK expS expE expC : Nat) : SP Unit := do
    requireEqWhen cond ok expK
    requireEqWhen cond os expS
    requireEqWhen cond oe expE
    requireEqWhen cond oc expC
  let n1Idx ← SP.mux r2 e0Al (← SP.mux r3 aux (← SP.mux r4 cL (← SP.mux r6 e0Al (← SP.mux r7 cAl o1S))))
  let useN1 ← SP.or (← SP.or r2 r3) (← SP.or (← SP.or r4 r6) (← SP.or r7 r10))
  let (n1w0, n1w1, n1Sem) ← openNode useN1 n1Idx
  let n1Tag ← SP.and n1w0 m8
  let n1A ← SP.shr n1w0 32
  let (n1B, n1C) ← split32 n1w1
  let n2Idx ← SP.mux r2 cL (← SP.mux r3 cAl n1A)
  let useN2 ← SP.or r2 (← SP.or r3 r4)
  let (n2w0, n2w1, _) ← openNode useN2 n2Idx
  let n2Tag ← SP.and n2w0 m8
  let n2A ← SP.shr n2w0 32
  let (n2B, n2C) ← split32 n2w1
  let n3Idx ← SP.mux r2 cR (← SP.mux r3 cL n2C)
  let useN3 ← SP.or r2 (← SP.or r3 r4)
  let (n3w0, n3w1, _) ← openNode useN3 n3Idx
  let n3Tag ← SP.and n3w0 m8
  let n3A ← SP.shr n3w0 32
  let (n3B, n3C) ← split32 n3w1
  -- `R_REFL (0)`:
  requireEqWhen r0 cL cR
  -- `R_TRANS (1)`:
  requireEqWhen r1 e0R e1L
  requireEqWhen r1 e0Al e1Al
  requireEqWhen r1 cL e0L
  requireEqWhen r1 cR e1R
  requireEqWhen r1 cAl e0Al
  reqObN r1 o1K o1C o1S o1E (← SP.const 8#64) s0Hyps hyps z
  reqObN r1 o2K o2C o2S o2E (← SP.const 8#64) s1Hyps hyps z
  -- `R_APP (2)`:
  requireEqWhen r2 n1Tag (← SP.const 3#64)
  requireEqWhen r2 n1A one
  requireEqWhen r2 e1Al n1B
  requireEqWhen r2 cAl n1C
  requireEqWhen r2 n2Tag (← SP.const 7#64)
  requireEqWhen r2 n2A e0L
  requireEqWhen r2 n2B e1L
  requireEqWhen r2 n2C n1C
  requireEqWhen r2 n3Tag (← SP.const 7#64)
  requireEqWhen r2 n3A e0R
  requireEqWhen r2 n3B e1R
  requireEqWhen r2 n3C n1C
  reqObN r2 o1K o1C o1S o1E (← SP.const 8#64) s0Hyps hyps z
  reqObN r2 o2K o2C o2S o2E (← SP.const 8#64) s1Hyps hyps z
  -- `R_ABS (3)`:
  requireEqWhen r3 n1Tag (← SP.const 5#64)
  requireEqWhen r3 n2Tag (← SP.const 3#64)
  requireEqWhen r3 n2A one
  requireEqWhen r3 n2B n1B
  requireEqWhen r3 n2C e0Al
  requireEqWhen r3 n3Tag (← SP.const 8#64)
  requireEqWhen r3 n3A n1B
  requireEqWhen r3 n3C cAl
  let (cr3w0, cr3w1, _) ← openNode r3 cR
  requireEqWhen r3 (← SP.and cr3w0 m8) (← SP.const 8#64)
  requireEqWhen r3 (← SP.shr cr3w0 32) n1B
  let (br3, cr3Ty) ← split32 cr3w1
  requireEqWhen r3 cr3Ty cAl
  reqObN r3 o1K o1C o1S o1E one e0L aux z
  requireEqWhen r3 o1D n3B
  reqObN r3 o2K o2C o2S o2E one e0R aux z
  requireEqWhen r3 o2D br3
  reqObN r3 o3K o3C o3S o3E (← SP.const 9#64) s0Hyps aux z
  reqObN r3 o4K o4C o4S o4E (← SP.const 8#64) s0Hyps hyps z
  -- `R_BETA (4)`:
  requireEqWhen r4 n1Tag (← SP.const 7#64)
  requireEqWhen r4 n1C cAl
  requireEqWhen r4 n2Tag (← SP.const 8#64)
  requireEqWhen r4 n3Tag (← SP.const 3#64)
  requireEqWhen r4 n3A one
  requireEqWhen r4 n3B n2A
  requireEqWhen r4 n3C cAl
  reqObN r4 o1K o1C o1S o1E z n2B n1B z
  requireEqWhen r4 o1D cR
  -- `R_ASSUME (5)`:
  reqObN r5 o1K o1C o1S o1E (← SP.const 7#64) hyps concl z
  -- `R_EQMP (6)`:
  requireEqWhen r6 n1Tag one
  requireEqWhen r6 n1A (← SP.const 2#64)
  requireEqWhen r6 e0L s1Concl
  requireEqWhen r6 e0R concl
  reqObN r6 o1K o1C o1S o1E (← SP.const 8#64) s0Hyps hyps z
  reqObN r6 o2K o2C o2S o2E (← SP.const 8#64) s1Hyps hyps z
  -- `R_DEDUCT (7)`:
  requireEqWhen r7 cL s0Concl
  requireEqWhen r7 cR s1Concl
  requireEqWhen r7 n1Tag one
  requireEqWhen r7 n1A (← SP.const 2#64)
  reqObN r7 o1K o1C o1S o1E (← SP.const 8#64) s0Hyps hyps (← SP.addK s1Concl 1#64)
  reqObN r7 o2K o2C o2S o2E (← SP.const 8#64) s1Hyps hyps (← SP.addK s0Concl 1#64)
  -- `R_SUBST (8)` & `R_INST (9)`:
  let (_, sortPtrs) ← SP.consRead (← SP.or r8 r9) (← SP.addK bundlePtr 14#64)
  let (nTyEnvs, nFvEnvs) ← SP.consRead (← SP.or r8 r9) (← SP.addK sortPtrs 1#64)
  requireLtWhen r8 aux nFvEnvs
  reqObN r8 o1K o1C o1S o1E (← SP.const 6#64) s0Concl aux z
  requireEqWhen r8 o1D concl
  reqObN r8 o2K o2C o2S o2E (← SP.const 10#64) s0Hyps aux z
  requireEqWhen r8 o2D hyps
  requireLtWhen r9 aux nTyEnvs
  reqObN r9 o1K o1C o1S o1E (← SP.const 5#64) s0Concl aux z
  requireEqWhen r9 o1D concl
  reqObN r9 o2K o2C o2S o2E (← SP.const 10#64) s0Hyps aux one
  requireEqWhen r9 o2D hyps
  -- `R_AXIOM (10)`:
  reqObN r10 o1K o1C o1S o1E (← SP.const 8#64) o1S hyps z
  let (axSeq0, axSeq1, axSeq2, axSeq3) ← hash8 r10 n1Sem.1 n1Sem.2.1 n1Sem.2.2.1 n1Sem.2.2.2 conclSem.1 conclSem.2.1 conclSem.2.2.1 conclSem.2.2.2
  let dHL ← SP.const domHolLeaf
  let (al0, al1, al2, al3) ← hash8 r10 dHL aux axSeq0 axSeq1 axSeq2 axSeq3 z z
  let _ ← SP.call r10 openId (← SP.hashAlloc r10 al0 al1 al2 al3)
    (← SP.hashAlloc r10 (← SP.or thDepth (← SP.shl aux 16)) axPath bundlePtr z)
  SP.hashAlloc one hyps concl z z

/-- **`R_3 (HOL): hol_build_tree`** (`cost = 1`, **0 sponge hashes!**): binary divide-and-conquer
certifier pinning every entry `0 .. cnt - 1` of `nodeCertArr` (`kind = 0` -> `R_4`),
`memoCertArr` (`kind = 1` -> `R_6`), `stepCertArr` (`kind = 2` -> `R_7`), and
`envCertArr` (`kind = 3` -> `R_9`) via `PointerLinkCo`, enforcing `depth < 30`, `fullDepth < 30`,
`depth <= fullDepth`, and `cnt <= (1 << fullDepth)` (`C-01` & Fable `T2` closed!). -/
def zhBuildTreeSrc : SemSrc := SP.region 3 "hol_build_tree" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let selfId ← SP.const 3#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let m32 ← SP.const 0xFFFFFFFF#64
  let a0 ← SP.arg0
  let bundlePtr ← SP.arg1
  let kind ← SP.and a0 m8
  let depth ← SP.and (← SP.shr a0 8) m8
  let baseIdx ← SP.and (← SP.shr a0 16) m32
  let isBranch ← SP.neZero depth
  let isLeaf ← SP.isZero depth
  requireLt depth (← SP.const 30#64)
  let (depthsWord, countsWord) ← SP.consRead one (← SP.addK bundlePtr 13#64)
  let nodeDepth ← SP.and (← SP.shr depthsWord 8) m8
  let memoDepth ← SP.and (← SP.shr depthsWord 16) m8
  let stepDepth ← SP.and (← SP.shr depthsWord 24) m8
  let envDepth ← SP.and (← SP.shr depthsWord 32) m8
  let nA ← SP.and countsWord m16
  let nM ← SP.and (← SP.shr countsWord 16) m16
  let nS ← SP.and (← SP.shr countsWord 32) m16
  let nE ← SP.shr countsWord 48
  let k0 ← SP.isZero kind
  let k1 ← SP.eq kind one
  let k2 ← SP.eq kind (← SP.const 2#64)
  let k3 ← SP.eq kind (← SP.const 3#64)
  requireMask (← SP.or (← SP.or k0 k1) (← SP.or k2 k3))
  let fullDepth ← SP.mux k0 nodeDepth (← SP.mux k1 memoDepth (← SP.mux k2 stepDepth envDepth))
  let cnt ← SP.mux k0 nA (← SP.mux k1 nM (← SP.mux k2 nS nE))
  let fullCap ← pow2Lt30 fullDepth
  requireMask (← leMask depth fullDepth)
  requireMask (← leMask cnt fullCap)
  let d1 ← SP.subK depth 1#64
  let half ← pow2Shift5 d1
  let kd ← SP.or kind (← SP.shl d1 8)
  let rBase ← SP.add baseIdx half
  let callR ← SP.and isBranch (← SP.ltu rBase cnt)
  let _ ← SP.call isBranch selfId (← SP.or kd (← SP.shl baseIdx 16)) bundlePtr
  let _ ← SP.call callR selfId (← SP.or kd (← SP.shl rBase 16)) bundlePtr
  let (arrsPtr, _) ← SP.consRead isLeaf (← SP.addK bundlePtr 14#64)
  let (nodeArr, memoArr) ← SP.consRead isLeaf arrsPtr
  let (stepArr, envArr) ← SP.consRead isLeaf (← SP.addK arrsPtr 1#64)
  let arr ← SP.mux k0 nodeArr (← SP.mux k1 memoArr (← SP.mux k2 stepArr envArr))
  let expReg ← SP.mux k0 (← SP.const 4#64) (← SP.mux k1 (← SP.const 6#64) (← SP.mux k2 (← SP.const 7#64) (← SP.const 9#64)))
  let inB ← SP.ltu baseIdx cnt
  let act ← SP.and isLeaf inB
  let (regId, itemPtr) ← SP.consRead act (← SP.add arr baseIdx)
  requireEqWhen act regId expReg
  let (itemHdr, _) ← SP.consRead act itemPtr
  requireEqWhen act (← SP.and itemHdr m32) baseIdx
  let certPtr ← SP.call act regId itemPtr bundlePtr
  let (nodeCertArr, memoCertArr) ← SP.consRead act (← SP.addK bundlePtr 2#64)
  let (stepCertArr, envCertArr) ← SP.consRead act (← SP.addK bundlePtr 3#64)
  let certArr ← SP.mux k0 nodeCertArr (← SP.mux k1 memoCertArr (← SP.mux k2 stepCertArr envCertArr))
  let (_, tabPtr) ← SP.consRead act (← SP.add certArr baseIdx)
  requireEqWhen act (← SP.bit0 tabPtr) z
  let actNode ← SP.and act k0
  let actFlat ← SP.and act (← SP.not k0)
  let (nHdrPtr, nSemPtr) ← SP.consRead actNode certPtr
  requireHashEqWhen actNode (← SP.hashRead actNode nHdrPtr) (← SP.hashRead actNode tabPtr)
  requireHashEqWhen actNode (← SP.hashRead actNode nSemPtr) (← SP.hashRead actNode (← SP.addK tabPtr 2#64))
  requireHashEqWhen actFlat (← SP.hashRead actFlat certPtr) (← SP.hashRead actFlat tabPtr)
  return one

/-- **`R_11 (HOL): hol_bus_port_chain`** (`cost = 1`): 384-bit (`6`-word) bus-port chain for `zkHolSemBook`. -/
def zhFoldBusSrc : SemSrc := mkBusPortChainSrc 11 "hol_bus_port_chain"

/-- **`R_0 (HOL): hol_root`** (`cost = 2`): universal rule-hiding HOL `.zolean` verifier.
Authenticates all 6 words of 48-byte `HolTheoryRoot` (binding 384-bit `TurboShake128` `tablesDigest`
and `(nNames, nStrs)`), enforces `depth < 30` and `cnt <= 2^depth` across all tables (`C-01`),
pins `nodeCertArr`, `memoCertArr`, `stepCertArr`, and `envCertArr` via `R_3`, runs `R_5: hol_sort`
and `R_10: hol_env_sort`, folds 48-byte bus ports via `R_11`, verifies all 6 words of
`goal_expr_hash`, and settles `settled_root`. -/
def zhRootSrc : SemSrc := SP.region 0 "hol_root" 2 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let buildId ← SP.const 3#64
  let sortId ← SP.const 5#64
  let envSortId ← SP.const 10#64
  let busId ← SP.const 11#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let hdrPtr ← SP.arg0
  let modeFlag ← SP.arg1
  let (tr0, tr1, tr2, tr3) ← SP.hashRead one hdrPtr
  let (tr4, tr5, thAxiomCount, bundlePtr) ← SP.hashRead one (← SP.addK hdrPtr 2#64)
  let h4 ← SP.addK hdrPtr 4#64
  let (gh0, gh1, gh2, gh3) ← SP.hashRead one h4
  let (gh4, gh5, targetStepIdx, _) ← SP.hashRead one (← SP.addK hdrPtr 6#64)
  let (tm0, tm1, tm2, tm3) ← SP.hashRead one bundlePtr
  let (nodeCertArr, _) ← SP.consRead one (← SP.addK bundlePtr 2#64)
  let (stepCertArr, _) ← SP.consRead one (← SP.addK bundlePtr 3#64)
  let (td0, td1, td2, td3) ← SP.hashRead one (← SP.addK bundlePtr 6#64)
  let (td4, td5, _, _) ← SP.hashRead one (← SP.addK bundlePtr 8#64)
  let (nPorts, portArr) ← SP.consRead one (← SP.addK bundlePtr 10#64)
  let (nNames, nStrs) ← SP.consRead one (← SP.addK bundlePtr 12#64)
  let (depthsWord, countsWord) ← SP.consRead one (← SP.addK bundlePtr 13#64)
  let (_, sortPtrs) ← SP.consRead one (← SP.addK bundlePtr 14#64)
  let (nodeSortArr, _) ← SP.consRead one sortPtrs
  let thDepth ← SP.and depthsWord m8
  let nodeDepth ← SP.and (← SP.shr depthsWord 8) m8
  let memoDepth ← SP.and (← SP.shr depthsWord 16) m8
  let stepDepth ← SP.and (← SP.shr depthsWord 24) m8
  let envDepth ← SP.and (← SP.shr depthsWord 32) m8
  let nA ← SP.and countsWord m16
  let nM ← SP.and (← SP.shr countsWord 16) m16
  let nS ← SP.and (← SP.shr countsWord 32) m16
  let nEnvAll ← SP.shr countsWord 48
  requireMask (← SP.and (← SP.and (← SP.neZero nA) (← SP.neZero nS)) (← leMask (← SP.const 2#64) nEnvAll))
  -- Enforce `depth < 30` and `cnt <= (1 << depth)` across all tables (`C-01`):
  requireMask (← leMask thAxiomCount (← pow2Lt30 thDepth))
  requireMask (← leMask nA (← pow2Lt30 nodeDepth))
  requireMask (← leMask nM (← pow2Lt30 memoDepth))
  requireMask (← leMask nS (← pow2Lt30 stepDepth))
  requireMask (← leMask nEnvAll (← pow2Lt30 envDepth))
  -- 1. Verify full 48-byte (`6`-word, 384-bit) `HolTheoryRoot` (binding 6-word `TurboShake128` `tablesDigest`, `H-01`):
  let dHR ← SP.const domHolRoot
  let dHR1 ← SP.const (domHolRoot ^^^ 1#64)
  let dHR2 ← SP.const (domHolRoot ^^^ 2#64)
  let nsPacked ← pack32 nNames nStrs
  let (tf0, tf1, tf2, tf3) ← hash8 one dHR2 nsPacked td0 td1 td2 td3 td4 td5
  let calcTh ← hash8 one dHR thDepth nsPacked tf0 tm0 tm1 tm2 tm3
  requireHashEq calcTh (tr0, tr1, tr2, tr3)
  let (thi0, thi1, _, _) ← hash8 one dHR1 tm0 tm1 tm2 tm3 tf1 tf2 (← SP.xor tf3 calcTh.1)
  let notFF ← SP.const 0xFFFFFFFFFFFFFF00#64
  let expTr5 ← SP.or (← SP.and thi1 notFF) (← SP.and thDepth m8)
  requireEq tr4 thi0
  requireEq tr5 expTr5
  -- 2. Certify and pin `nodeCertArr`, `memoCertArr`, `stepCertArr`, and `envCertArr` (0 hashes!):
  let _ ← SP.call one buildId (← SP.shl nodeDepth 8) bundlePtr
  let hasM ← SP.neZero nM
  let _ ← SP.call hasM buildId (← SP.or one (← SP.shl memoDepth 8)) bundlePtr
  let _ ← SP.call one buildId (← SP.or (← SP.const 2#64) (← SP.shl stepDepth 8)) bundlePtr
  let _ ← SP.call one buildId (← SP.or (← SP.const 3#64) (← SP.shl envDepth 8)) bundlePtr
  -- 3. Run `R_5: hol_sort` (`0 .. nA - 1`) and `R_10: hol_env_sort` (`0 .. nEnvAll - 1`):
  let dummyPrev ← SP.consAlloc one z z
  let pb ← SP.consAlloc one dummyPrev bundlePtr
  let sortSt ← SP.consAlloc one nodeSortArr pb
  let _ ← SP.call one sortId (← pack32 z nA) sortSt
  let envSortSt ← SP.consAlloc one z bundlePtr
  let _ ← SP.call one envSortId (← pack32 z nEnvAll) envSortSt
  -- 4. Fold salted `DRGLINK/BUS/v1` 48-byte (`6`-word) bus ports into 6-word `busAcc` (`ba0..ba5`):
  let hasPort ← SP.neZero nPorts
  let zAccPtr ← SP.hashAlloc one z z z z
  let initBusSt ← SP.hashAlloc one portArr zAccPtr zAccPtr h4
  let busOutSt ← SP.call hasPort busId (← pack32 z nPorts) initBusSt
  let finalBusSt ← SP.mux hasPort busOutSt initBusSt
  let (_, finalAccLo, finalAccHi, _) ← SP.hashRead one finalBusSt
  let (ba0, ba1, ba2, ba3) ← SP.hashRead one finalAccLo
  let (ba4, ba5, _, _) ← SP.hashRead one finalAccHi
  -- 5. Read target step `(tHyps, tConcl)` in `stepCertArr`, certified semantic AST hashes in `nodeCertArr`, and check all 6 words of `goal_expr_hash`:
  requireLt targetStepIdx nS
  let (_, tStepRec) ← SP.consRead one (← SP.add stepCertArr targetStepIdx)
  requireEq (← SP.bit0 tStepRec) z
  let (tHyps, tConcl, _, _) ← SP.hashRead one tStepRec
  requireLt tHyps nA
  let (_, hNodeRec) ← SP.consRead one (← SP.add nodeCertArr tHyps)
  requireEq (← SP.bit0 hNodeRec) z
  let hypsSem ← SP.hashRead one (← SP.addK hNodeRec 2#64)
  requireLt tConcl nA
  let (_, cNodeRec) ← SP.consRead one (← SP.add nodeCertArr tConcl)
  requireEq (← SP.bit0 cNodeRec) z
  let conclSem ← SP.hashRead one (← SP.addK cNodeRec 2#64)
  let calcGoal ← hash8 one hypsSem.1 hypsSem.2.1 hypsSem.2.2.1 hypsSem.2.2.2 conclSem.1 conclSem.2.1 conclSem.2.2.1 conclSem.2.2.2
  requireHashEq calcGoal (gh0, gh1, gh2, gh3)
  let dG1 ← SP.const (domZoleanGoal ^^^ 1#64)
  let (ghi0, ghi1, _, _) ← hash8 one dG1 calcGoal.1 calcGoal.2.1 calcGoal.2.2.1 calcGoal.2.2.2 z z z
  requireEq gh4 ghi0
  requireEq gh5 ghi1
  -- 6. Settle `TS12_64(bindPre || bindGoal)`:
  let dPre ← SP.const domZoleanPre
  let (p0, p1, p2, p3) ← hash8 one dPre tr0 tr1 tr2 tr3 tr4 tr5 thDepth
  let (bp0, bp1, bp2, bp3) ← hash8 one p0 p1 p2 p3 ba0 ba1 ba2 ba3
  let (bph0, bph1, bph2, bph3) ← hash8 one bp0 bp1 bp2 bp3 ba4 ba5 thDepth z
  let dGoal ← SP.const domZoleanGoal
  let (bg0, bg1, bg2, bg3) ← hash8 one dGoal gh0 gh1 gh2 gh3 gh4 gh5 modeFlag
  let (st0, st1, st2, st3) ← hash8 one bph0 bph1 bph2 bph3 bg0 bg1 bg2 bg3
  SP.hashAlloc one st0 st1 st2 st3

/-- **The 12-Region Universal Rule-Hiding `ZkHolSemVm` Book (`zkhol_semvm.sembook`).** -/
def zkHolSemBook : SemBook :=
  { name := "zkhol_semvm"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [
      zhRootSrc,        -- R_0
      zlMerkleClimbSrc, -- R_1
      zlMerkleOpenSrc,  -- R_2
      zhBuildTreeSrc,   -- R_3
      zhNodeSrc,        -- R_4
      zhSortSrc,        -- R_5
      zhMemoSrc,        -- R_6
      zhStepSrc,        -- R_7
      zhEqPartsSrc,     -- R_8
      zhEnvEntrySrc,    -- R_9
      zhEnvSortSrc,     -- R_10
      zhFoldBusSrc      -- R_11
    ] }

/-! ## 8. Machine-Checked `SemBook` Invariants, Row-Width Shrink Teeth, and Artifact Emitter -/

/-- Whether a source instruction carries a 64x64->128 integer multiplication (`SOp.mul`) or hosted block (`SOp.block`). -/
def hasMulOrBlockOp : SOp → Bool
  | .mul _ _ => true
  | .block _ _ => true
  | _ => false

/-- The facts below about the two books, decided in one kernel evaluation: each region's
operations are built once and read for its cost and its multiplications. -/
private theorem zoleanBooks_facts :
    ((∀ s ∈ zkLeanSemBook.srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64) ∧
      (∀ s ∈ zkHolSemBook.srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64)) ∧
    ((SemReg.compile zlCheckNatMulSrc).circuit.mulRows.length = 1 ∧
      (∀ s ∈ zkLeanSemBook.srcs, s.regionId ≠ 14 → s.ops.any hasMulOrBlockOp = false) ∧
      (∀ s ∈ zkHolSemBook.srcs, s.ops.any hasMulOrBlockOp = false)) ∧
    ((SemReg.compile zlMerkleOpenSrc).circuit.numWords ≤ 96 ∧
      (SemReg.compile zlMerkleClimbSrc).circuit.numWords ≤ 128 ∧
      (SemReg.compile zlGetPremiseSrc).circuit.numWords < 284 ∧
      (SemReg.compile zlCheckEqStructSrc).circuit.numWords < 284) := by
  decide +kernel

/-- Every region of `zkLeanSemBook` satisfies `1 ≤ cost < 2^64` (the fuel hypothesis of
`SemVmRefine.book_sound` and `entry_sound`). -/
theorem zkLeanSemBook_costs : ∀ s ∈ zkLeanSemBook.srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64 :=
  zoleanBooks_facts.1.1

/-- Every region of `zkHolSemBook` satisfies `1 ≤ cost < 2^64`. -/
theorem zkHolSemBook_costs : ∀ s ∈ zkHolSemBook.srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64 :=
  zoleanBooks_facts.1.2

/-- Only `R_14: check_nat_mul` in `zkLeanSemBook` carries an `IntMul64Row`; all other 15 regions in
`zkLeanSemBook` and all 8 regions in `zkHolSemBook` contain zero multiplication or block instructions. -/
theorem zoleanBooks_mul_isolation :
    (SemReg.compile zlCheckNatMulSrc).circuit.mulRows.length = 1 ∧
    (∀ s ∈ zkLeanSemBook.srcs, s.regionId ≠ 14 → s.ops.any hasMulOrBlockOp = false) ∧
    (∀ s ∈ zkHolSemBook.srcs, s.ops.any hasMulOrBlockOp = false) :=
  zoleanBooks_facts.2.1

/-- **Row-width shrink tooth:** The hot structural equality, Merkle climb/open, and premise regions
compile to compact narrow lanes strictly narrower than `SlabEmit.lean`'s monolithic `284` words/fact! -/
theorem tooth_zkLeanSemBook_hot_regions_narrow :
    (SemReg.compile zlMerkleOpenSrc).circuit.numWords ≤ 96 ∧
    (SemReg.compile zlMerkleClimbSrc).circuit.numWords ≤ 128 ∧
    (SemReg.compile zlGetPremiseSrc).circuit.numWords < 284 ∧
    (SemReg.compile zlCheckEqStructSrc).circuit.numWords < 284 :=
  zoleanBooks_facts.2.2

/-- All `.zolean` `SemBook` artifacts emitted into `artifacts/zolean/`. -/
def allZoleanBookArtifacts : List (String × SemBook) :=
  [ ("zklean_semvm.sembook", zkLeanSemBook),
    ("zkhol_semvm.sembook", zkHolSemBook) ]

/-- Emit `zklean_semvm.sembook`, `zkhol_semvm.sembook`, and `zolean_book_digests.txt` into `outDir`. -/
def emitZoleanSemBooks (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  for (fname, book) in allZoleanBookArtifacts do
    let bytes := encodeSemBook book
    let path := s!"{outDir}/{fname}"
    IO.FS.writeBinFile path bytes
    IO.println s!"SEMBOOK {path} (name={book.name}, regions={book.regions.length}, bytes={bytes.size})"
    for r in book.regions do
      IO.println s!"  region {r.src.regionId} ({r.src.name}): words={r.circuit.numWords}, andRows={r.circuit.andRows.length}, mulRows={r.circuit.mulRows.length}, effects={r.effects.length}"
  let lines := allZoleanBookArtifacts.map fun (fname, book) =>
    let dg := PanZk.Zkvm.SemVmBookDigest.bookDigest book
    s!"{fname} {String.join (dg.map PanZk.Zkvm.SemVmBookDigest.hexByte)}\n"
  IO.FS.writeFile s!"{outDir}/zolean_book_digests.txt" (String.join lines)
  IO.println s!"BOOKDIGESTS {outDir}/zolean_book_digests.txt ({allZoleanBookArtifacts.length} books)"

end Books

end PanZk.ZkLean.SemVmBook

#assert_std_axioms PanZk.ZkLean.SemVmBook.stdAxiomSpec_closed
#assert_std_axioms PanZk.ZkLean.SemVmBook.tooth_sorryAx_refused
#assert_std_axioms PanZk.ZkLean.SemVmBook.admitStdAxiom_hasType
#assert_std_axioms PanZk.ZkLean.SemVmBook.isCtorNF_closed
#assert_std_axioms PanZk.ZkLean.SemVmBook.tooth_unnormalized_code_reflect_rejected
#assert_std_axioms PanZk.ZkLean.SemVmBook.tooth_defn_const_code_reflect_rejected
#assert_std_axioms PanZk.ZkLean.SemVmBook.collisionAmong_or_injOn
#assert_std_axioms PanZk.ZkLean.SemVmBook.SpongeInjOn.hashPair_inj
#assert_std_axioms PanZk.ZkLean.SemVmBook.drglinkBusCommit48_inj_on
#assert_std_axioms PanZk.ZkLean.SemVmBook.drglinkBusCommit48_or_collision
#assert_std_axioms PanZk.ZkLean.SemVmBook.rankedTable_sound
#assert_std_axioms PanZk.ZkLean.SemVmBook.tooth_cyclic_derivation_unsat
#assert_std_axioms PanZk.ZkLean.SemVmBook.tooth_self_loop_unsat
#assert_std_axioms PanZk.ZkLean.SemVmBook.modusPonens_busLink48_sound_on
#assert_std_axioms PanZk.ZkLean.SemVmBook.reflectsCode_upgradeFloor_sound_on
#assert_std_axioms PanZk.ZkLean.SemVmBook.strictlySorted128_nodup
#assert_std_axioms PanZk.ZkLean.SemVmBook.zkHolSemVm_exports_sound
#assert_std_axioms PanZk.ZkLean.SemVmBook.zkLeanSemBook_costs
#assert_std_axioms PanZk.ZkLean.SemVmBook.zkHolSemBook_costs
#assert_std_axioms PanZk.ZkLean.SemVmBook.zoleanBooks_mul_isolation
#assert_std_axioms PanZk.ZkLean.SemVmBook.tooth_zkLeanSemBook_hot_regions_narrow

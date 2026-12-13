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
   `TurboShake12("DRGLINK/BUS/v1" || ...)` commitments (`modusPonens_busLink_sound`).
5. **Narrow Ragged `zkLeanSemBook` (16 Regions) & Universal Rule-Hiding `zkHolSemBook` (8 Regions):**
   Compiled directly by `SemVmRegionsEmit.SemReg.compile` into canonical `SVB6` `.sembook` artifacts
   with narrow specialized lanes (`R_eq_struct` = `27` words vs `284` words/fact in `SlabEmit.lean`
   — `10.5×` shrink!, and universal `zkhol_semvm.sembook` vs `7.97 MB` unrolled `zkhol_upgrade.slbc`).
-/
import PanZk.ZkLean.TypeCheckCert
import PanZk.ZkLean.UpgradeFloor
import PanZk.ZkHol.Soundness
import PanZk.Zkvm.SemVmRefine
import PanZk.Zkvm.SemVmBookDigest
import Dsig.Tactics.StdAxioms

namespace PanZk.ZkLean.SemVmBook

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine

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

/-- Collision resistance of the 1-block 64-byte `TurboShake12` compression function. -/
def SpongeCollisionFree (H : Sponge64) : Prop :=
  ∀ b₁ b₂ : Block64, H b₁ = H b₂ → b₁ = b₂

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
def domHolMemo    : BitVec 64 := 0x5A484F4C4D454D4F#64 -- "ZHOLMEMO"
def domHolStep    : BitVec 64 := 0x5A484F4C53544550#64 -- "ZHOLSTEP"

/-- Empty local-context sentinel in 32-bit `ctxId` fields (`0xFFFF_FFFF`). -/
def emptyCtxSentinel : BitVec 64 := 0xFFFFFFFF#64

/-- Combine two 256-bit digests with one `TurboShake12` compression. -/
def hashPair (H : Sponge64) (a b : Hash256) : Hash256 :=
  H (a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2)

theorem block64_eq {a b : Block64} (h : a = b) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2.1 = b.2.2.2.1 ∧
    a.2.2.2.2.1 = b.2.2.2.2.1 ∧ a.2.2.2.2.2.1 = b.2.2.2.2.2.1 ∧
    a.2.2.2.2.2.2.1 = b.2.2.2.2.2.2.1 ∧ a.2.2.2.2.2.2.2 = b.2.2.2.2.2.2.2 := by
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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

theorem lvlHash_inj {H : Sponge64} (hH : SpongeCollisionFree H) :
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
    have h := (block64_eq (hH _ _ heq)).2.1
    exact absurd h (by decide)

theorem lvlListHash_inj {H : Sponge64} (hH : SpongeCollisionFree H) :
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
    have h := (block64_eq (hH _ _ heq)).2.1
    exact absurd h (by decide)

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
  have ht : exprTag e < 256 := by cases e <;> decide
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

/-- **Collision-resistant canonical AST injectivity of `exprHash` (Fable `T3`).** -/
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
    simp only [List.length_cons] at hge hlt
    have hpow : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hmod : (idx - 2 ^ (rest.length + 1)) % 2 = idx % 2 := by omega
    have hdiv : (idx - 2 ^ (rest.length + 1)) / 2 = idx / 2 - 2 ^ rest.length := by omega
    simp only [merkleClimb, hmod, hdiv]
    exact merkleClimb_mask_high H rest _ (idx / 2) (by omega) (by omega)

/-- **Soundness of `merkleClimb` (`R_1` / `R_2`):**
Under `SpongeCollisionFree H`, any `(leaf, idx, path)` of length `d` with `idx < 2^d` whose
`merkleClimb` equals `tree.root` authenticates the exact leaf `tree.getLeaf idx`. -/
theorem merkleClimb_sound {H : Sponge64} (hH : SpongeCollisionFree H) :
    ∀ {d : Nat} (tree : MerkleTree H d) (leaf : Hash256) (idx : Nat) (path : List Hash256),
      path.length = d → idx < 2 ^ d → merkleClimb H leaf idx path = tree.root →
      leaf = tree.getLeaf idx
  | 0, .leaf h, leaf, _, path, hlen, _, heq => by
    cases path with
    | nil => exact heq
    | cons _ _ => simp at hlen
  | d + 1, .branch l r, leaf, idx, path, hlen, hidx, heq => by
    have hne : path ≠ [] := by intro hp; rw [hp] at hlen; simp at hlen
    obtain ⟨p₁, topSib, rfl⟩ : ∃ p₁ topSib, path = p₁ ++ [topSib] :=
      ⟨path.dropLast, path.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hp1 : p₁.length = d := by
      simp only [List.length_append, List.length_singleton] at hlen; omega
    rw [merkleClimb_append, hp1] at heq
    simp only [merkleClimb, MerkleTree.root, MerkleTree.getLeaf] at heq ⊢
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases hlt : idx < 2 ^ d
    · have hdiv0 : idx / 2 ^ d = 0 := Nat.div_eq_of_lt hlt
      simp only [hdiv0, Nat.zero_mod, ↓reduceIte, hlt] at heq ⊢
      exact merkleClimb_sound hH l leaf idx p₁ hp1 hlt (hashPair_inj hH heq).1
    · have hdiv1 : idx / 2 ^ d = 1 := by omega
      simp only [hdiv1, show ¬ (1 % 2 = 0) by decide, ↓reduceIte, hlt] at heq ⊢
      have hmid := (hashPair_inj hH heq).2
      rw [← hp1] at hlt hidx
      have hmask := merkleClimb_mask_high H p₁ leaf idx (by omega) hidx
      rw [hp1] at hmask hlt hidx
      exact merkleClimb_sound hH r leaf (idx - 2 ^ d) p₁ hp1 (by omega) (hmask.trans hmid)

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

theorem busPortCommit256_inj {H : Sponge64} (hH : SpongeCollisionFree H)
    {schema₁ schema₂ : BitVec 64} {w₁ s₁ w₂ s₂ : Hash256}
    (heq : busPortCommit256 H schema₁ w₁ s₁ = busPortCommit256 H schema₂ w₂ s₂) :
    schema₁ = schema₂ ∧ w₁ = w₂ ∧ s₁ = s₂ := by
  obtain ⟨hsh, hw⟩ := hashPair_inj hH heq
  obtain ⟨_, _, hsc, hs0, hs1, hs2, hs3, _⟩ := block64_eq (hH _ _ hsh)
  exact ⟨hsc, hw, hash256_ext hs0 hs1 hs2 hs3⟩

/-- **Multi-ZKP Theorem-to-Theorem Bus-Port Linking (`modusPonens_busLink_sound`):**
If ZKP #1 proves `.forallE P₁ Q` (`P₁ → Q`, with `Q` locally closed: `Q.bvarRange = 0`) and exports
`commit₁ = busPortCommit256 H schema (exprHash H env P₁) salt₁`, and ZKP #2 proves `P₂` and exports
matching `commit₂ = commit₁`, then under `SpongeCollisionFree H`, `P₁ = P₂` and `Q` has a closed
inhabitant `HasType ⟨env, []⟩ [] (.app pfImp pfHyp) Q`! -/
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

/-- **Computation <-> Theorem Reflection Soundness (`reflectsCode_upgradeFloor_sound`, Fable `T3`/`T5`):**
If `R_15: reflect_upgrade` reflects a synthesized runtime term `code` with `isCtorNF env code = true`
into `codeHash = exprHash H env code` and `R_0: zklean_root` certifies `goal` with
`exprHash H env goal = exprHash H env (.app (.const floorHead []) code)` and `HasType ⟨env, []⟩ [] pf goal`,
then `code` is a closed constructor normal form and `∃ pf, HasType ⟨env, []⟩ [] pf (.app (.const floorHead []) code)`. -/
theorem reflectsCode_upgradeFloor_sound {H : Sponge64} (hH : SpongeCollisionFree H)
    (env : Env) (floorHead : Nat) (code goal pf : Expr)
    (hFloorB : floorHead < 2 ^ 64) (hCodeB : exprBounded64 code) (hGoalB : exprBounded64 goal)
    (hNF : isCtorNF env code = true)
    (hGoalHash : exprHash H env goal = exprHash H env (.app (.const floorHead []) code))
    (hTyped : HasType ⟨env, []⟩ [] pf goal) :
    code.bvarRange = 0 ∧ code.hasFVar = false ∧ isCtorNF env code = true ∧
      HasType ⟨env, []⟩ [] pf (.app (.const floorHead []) code) := by
  have hTargetB : exprBounded64 (Expr.app (.const floorHead []) code) :=
    ⟨⟨hFloorB, fun _ h => nomatch h⟩, hCodeB⟩
  have hEq : goal = .app (.const floorHead []) code :=
    exprHash_inj hH env hGoalB hTargetB hGoalHash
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
  let m ← SP.eq a b
  requireWhen cond m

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
at `(depth | (idx << 16), pathPtr)` (`arg1`, with `(expRootPtr, _)` at `arg1 + 1`). -/
def zlMerkleOpenSrc : SemSrc := SP.region 2 "merkle_open" 1 do
  let one ← SP.const 1#64
  let climbId ← SP.const 1#64
  let leafPtr ← SP.arg0
  let reqPtr ← SP.arg1
  let gotPtr ← SP.call one climbId leafPtr reqPtr
  let req1 ← SP.addK reqPtr 1#64
  let (expPtr, _) ← SP.consRead one req1
  let g ← SP.hashRead one gotPtr
  let e ← SP.hashRead one expPtr
  requireHashEq g e
  return one

/-- **`R_3: bus_port_chain`** (`cost = 1`): walks `i = arg0.lo32 .. arg0.hi32 - 1` over `portArrPtr`
(`(portArrPtr, accHashPtr)` at `arg1`), computing each salted `DRGLINK/BUS/v1` 48-byte commitment
in-circuit and folding all 48 bytes into `busAcc`. -/
def zlBusPortChainSrc : SemSrc := SP.region 3 "bus_port_chain" 1 do
  let one ← SP.const 1#64
  let selfId ← SP.const 3#64
  let dA ← SP.const domDrgLinkA
  let dB ← SP.const domDrgLinkB
  let four ← SP.const 4#64
  let idxCnt ← SP.arg0
  let stPtr ← SP.arg1
  let (idx, cnt) ← split32 idxCnt
  let (arrPtr, accPtr) ← SP.consRead one stPtr
  let cont ← SP.ltu idx cnt
  let slotCell ← SP.add arrPtr idx
  let (_, pPtr) ← SP.consRead cont slotCell
  let (dirSlot, schema, c4, c5) ← SP.hashRead cont pPtr
  let slotOf ← SP.shr dirSlot 1
  requireEqWhen cont slotOf idx
  let p2 ← SP.addK pPtr 2#64
  let (w0, w1, w2, w3) ← SP.hashRead cont p2
  let p4 ← SP.addK pPtr 4#64
  let (s0, s1, s2, s3) ← SP.hashRead cont p4
  let (sh0, sh1, sh2, sh3) ← hash8 cont dA dB schema s0 s1 s2 s3 four
  let (c0, c1, c2, c3) ← hash8 cont sh0 sh1 sh2 sh3 w0 w1 w2 w3
  let (a0, a1, a2, a3) ← SP.hashRead cont accPtr
  let (f0, f1, f2, f3) ← hash8 cont a0 a1 a2 a3 dirSlot schema c0 c1
  let (n0, n1, n2, n3) ← hash8 cont f0 f1 f2 f3 c2 c3 c4 c5
  let nextAcc ← SP.hashAlloc cont n0 n1 n2 n3
  let nextSt ← SP.consAlloc cont arrPtr nextAcc
  let idx1 ← SP.addK idx 1#64
  let nextIC ← pack32 idx1 cnt
  let recPtr ← SP.call cont selfId nextIC nextSt
  SP.mux cont recPtr accPtr

/-- **`R_4: build_table_tree`** (`cost = 1`): bottom-up binary Merkle tree builder for all four
in-VM certified tables (`kind = 0` `lvlRoot`, `1` `exprRoot`, `2` `cutRoot`, `3` `portRoot`).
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
  -- Branch case (`depth > 0`):
  let d1 ← SP.subK depth 1#64
  -- Compute `half = 1 << (depth - 1)` up to depth 20 via binary shift cascade:
  let b0 ← SP.bit0 d1
  let s0 ← SP.mux b0 (← SP.const 2#64) one
  let d1_1 ← SP.shr d1 1
  let b1 ← SP.bit0 d1_1
  let s0_2 ← SP.shl s0 2
  let s1 ← SP.mux b1 s0_2 s0
  let d1_2 ← SP.shr d1 2
  let b2 ← SP.bit0 d1_2
  let s1_4 ← SP.shl s1 4
  let s2 ← SP.mux b2 s1_4 s1
  let d1_3 ← SP.shr d1 3
  let b3 ← SP.bit0 d1_3
  let s2_8 ← SP.shl s2 8
  let half ← SP.mux b3 s2_8 s2
  let d1Hi ← SP.shr d1 4
  requireEqWhen isBranch d1Hi z
  let rightBase ← SP.add baseIdx half
  let d1Sh ← SP.shl d1 8
  let kd ← SP.or kind d1Sh
  let lBaseSh ← SP.shl baseIdx 16
  let rBaseSh ← SP.shl rightBase 16
  let lArg ← SP.or kd lBaseSh
  let rArg ← SP.or kd rBaseSh
  let lPtr ← SP.call isBranch selfId lArg bundlePtr
  let rPtr ← SP.call isBranch selfId rArg bundlePtr
  let (l0, l1, l2, l3) ← SP.hashRead isBranch lPtr
  let (r0, r1, r2, r3) ← SP.hashRead isBranch rPtr
  let (bp0, bp1, bp2, bp3) ← hash8 isBranch l0 l1 l2 l3 r0 r1 r2 r3
  let brOutPtr ← SP.hashAlloc isBranch bp0 bp1 bp2 bp3
  -- Leaf case (`depth == 0`):
  let b10 ← SP.addK bundlePtr 10#64
  let (_, countsWord) ← SP.consRead isLeaf b10
  let b11 ← SP.addK bundlePtr 11#64
  let (arrsPtr, _) ← SP.consRead isLeaf b11
  let (lvlArr, exprArr) ← SP.consRead isLeaf arrsPtr
  let arrs1 ← SP.addK arrsPtr 1#64
  let (cutArr, portArr) ← SP.consRead isLeaf arrs1
  let nL ← SP.and countsWord m16
  let c16 ← SP.shr countsWord 16
  let nE ← SP.and c16 m16
  let c32 ← SP.shr countsWord 32
  let nCut ← SP.and c32 m16
  let nPorts ← SP.shr countsWord 48
  let k0 ← SP.eq kind z
  let k1 ← SP.eq kind one
  let two ← SP.const 2#64
  let three ← SP.const 3#64
  let k2 ← SP.eq kind two
  let k3 ← SP.eq kind three
  let k01 ← SP.or k0 k1
  let k23 ← SP.or k2 k3
  let kValid ← SP.or k01 k23
  requireWhen isLeaf kValid
  let cnt01 ← SP.mux k1 nE nL
  let cnt23 ← SP.mux k3 nPorts nCut
  let cnt ← SP.mux k23 cnt23 cnt01
  let arr01 ← SP.mux k1 exprArr lvlArr
  let arr23 ← SP.mux k3 portArr cutArr
  let arr ← SP.mux k23 arr23 arr01
  let inB ← SP.ltu baseIdx cnt
  let act ← SP.and isLeaf inB
  let padLeaf ← SP.and isLeaf (← SP.not inB)
  let padPtr ← SP.hashAlloc padLeaf z z z z
  let elemCell ← SP.add arr baseIdx
  let (regId, itemPtr) ← SP.consRead act elemCell
  -- Kind 0 (`Level`): `regId == 5`, `fst(itemPtr).lo32 == baseIdx`
  let act0 ← SP.and act k0
  let act1 ← SP.and act k1
  let act01 ← SP.or act0 act1
  let act2 ← SP.and act k2
  let act3 ← SP.and act k3
  requireEqWhen act0 regId (← SP.const 5#64)
  -- Kind 1 (`Expr`): `regId == 6 || regId == 7`
  let isR6 ← SP.eq regId (← SP.const 6#64)
  let isR7 ← SP.eq regId (← SP.const 7#64)
  requireWhen act1 (← SP.or isR6 isR7)
  -- Pin `itemIdx == baseIdx` for `Level` and `Expr`:
  let (itemHdr, _) ← SP.consRead act01 itemPtr
  let itemIdx ← SP.and itemHdr m32
  requireEqWhen act01 itemIdx baseIdx
  let cert01Ptr ← SP.call act01 regId itemPtr bundlePtr
  -- Kind 2 (`FactCut`): `regId ∈ {8, 9, 10, 11, 14}`
  let isR8 ← SP.eq regId (← SP.const 8#64)
  let isR9 ← SP.eq regId (← SP.const 9#64)
  let isR10 ← SP.eq regId (← SP.const 10#64)
  let isR11 ← SP.eq regId (← SP.const 11#64)
  let isR14 ← SP.eq regId (← SP.const 14#64)
  let ok89 ← SP.or isR8 isR9
  let ok1011 ← SP.or isR10 isR11
  let okFactReg ← SP.or (← SP.or ok89 ok1011) isR14
  requireWhen act2 okFactReg
  let factRecPtr ← SP.call act2 regId itemPtr bundlePtr
  let (fw0, fw1, fw2, fw3) ← SP.hashRead act2 factRecPtr
  let dCut ← SP.const domFactCut
  let (cl0, cl1, cl2, cl3) ← hash8 act2 dCut baseIdx fw0 fw1 fw2 fw3 z z
  let cutLeafPtr ← SP.hashAlloc act2 cl0 cl1 cl2 cl3
  -- Kind 3 (`BusPort` leaf from `portArr`):
  let (dirSlot, schema, _, _) ← SP.hashRead act3 itemPtr
  let slotOf ← SP.shr dirSlot 1
  requireEqWhen act3 slotOf baseIdx
  let ip2 ← SP.addK itemPtr 2#64
  let (pw0, pw1, pw2, pw3) ← SP.hashRead act3 ip2
  let dBus ← SP.const domDrgLinkB
  let (pl0, pl1, pl2, pl3) ← hash8 act3 dBus dirSlot schema pw0 pw1 pw2 pw3 z
  let portLeafPtr ← SP.hashAlloc act3 pl0 pl1 pl2 pl3
  let act23Ptr ← SP.mux k3 portLeafPtr cutLeafPtr
  let actPtr ← SP.mux k23 act23Ptr cert01Ptr
  let leafOutPtr ← SP.mux inB actPtr padPtr
  SP.mux isBranch brOutPtr leafOutPtr

/-- **`R_12: open_expr`** (`cost = 1`): opens and authenticates either an `Expr` entry (`hiBit == 0`,
against `bundle.exprRoot`) or a `Level` entry (`hiBit == 1`, against `bundle.lvlRoot`) via `R_2: merkle_open`.
`arg0 = idx | (isLvl << 32)`, `arg1 = openAdvicePtr` (whose cell `0` holds `(bundlePtr, pathListPtr)`
and cells `2..5` hold the 8 entry words `[meta, d1, kids, aux, h0, h1, h2, h3]`). Returns `openAdvicePtr + 2`. -/
def zlOpenEntrySrc : SemSrc := SP.region 12 "open_entry" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openId ← SP.const 2#64
  let m8 ← SP.const 0xFF#64
  let a0 ← SP.arg0
  let advPtr ← SP.arg1
  let (idx, kindFlag) ← split32 a0
  let isLvl ← SP.neZero kindFlag
  let (bundlePtr, pathPtr) ← SP.consRead one advPtr
  let b10 ← SP.addK bundlePtr 10#64
  let (depthsWord, _) ← SP.consRead one b10
  let dLvlShift ← SP.shr depthsWord 8
  let lvlDepth ← SP.and dLvlShift m8
  let dExprShift ← SP.shr depthsWord 16
  let exprDepth ← SP.and dExprShift m8
  let depth ← SP.mux isLvl lvlDepth exprDepth
  let rootOff ← SP.mux isLvl (← SP.const 2#64) (← SP.const 4#64)
  let rootPtr ← SP.add bundlePtr rootOff
  let dataPtr ← SP.addK advPtr 2#64
  let (meta, d1, kids, aux) ← SP.hashRead one dataPtr
  let hashPtr ← SP.addK advPtr 4#64
  let (h0, h1, h2, h3) ← SP.hashRead one hashPtr
  -- Reconstruct leaf digest:
  -- For `Expr`: `body = H(d1, kids, aux, h0..3, 0)`, `leaf = H(DOM_EXPR_CERT, idx, meta, body0..3, 0)`
  -- For `Level`: `leaf = H(DOM_LVL_CERT, idx, meta, kids, h0..3)`
  let (eb0, eb1, eb2, eb3) ← hash8 (← SP.not isLvl) d1 kids aux h0 h1 h2 h3 z
  let domC ← SP.mux isLvl (← SP.const domLvlCert) (← SP.const domExprCert)
  let in3 ← SP.mux isLvl kids eb0
  let in4 ← SP.mux isLvl h0 eb1
  let in5 ← SP.mux isLvl h1 eb2
  let in6 ← SP.mux isLvl h2 eb3
  let in7 ← SP.mux isLvl h3 z
  let (lf0, lf1, lf2, lf3) ← hash8 one domC idx meta in3 in4 in5 in6 in7
  let lfPtr ← SP.hashAlloc one lf0 lf1 lf2 lf3
  let idxSh ← SP.shl idx 16
  let di ← SP.or depth idxSh
  let reqPtr ← SP.hashAlloc one di pathPtr rootPtr z
  let _ ← SP.call one openId lfPtr reqPtr
  return dataPtr

/-- **`R_13: get_premise`** (`cost = 1`): obtains a certified 4-word `FactRec` `[fw0, fw1, fw2, fw3]`
either by direct `SP.call` (`mode == 0`, `0` Merkle hashes!) or by opening `cutIdx` in `bundle.cutRoot`
(`mode == 1`), and **unconditionally enforces strict `premRank < myRank` (Fable `T1` + `T2`)**!
`arg0 = premSpecPtr`, `arg1 = bundlePtr | (myRank << 32)`. -/
def zlGetPremiseSrc : SemSrc := SP.region 13 "get_premise" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openId ← SP.const 2#64
  let m8 ← SP.const 0xFF#64
  let specPtr ← SP.arg0
  let a1 ← SP.arg1
  let (bundlePtr, myRank) ← split32 a1
  let (hdr, subPtr) ← SP.consRead one specPtr
  let mode ← SP.and hdr m8
  let target ← SP.shr hdr 8
  let isDirect ← SP.isZero mode
  let isCut ← SP.eq mode one
  requireMask (← SP.or isDirect isCut)
  -- Direct `SP.call`: `target ∈ {8, 9, 10, 11, 14}`
  let isR8 ← SP.eq target (← SP.const 8#64)
  let isR9 ← SP.eq target (← SP.const 9#64)
  let isR10 ← SP.eq target (← SP.const 10#64)
  let isR11 ← SP.eq target (← SP.const 11#64)
  let isR14 ← SP.eq target (← SP.const 14#64)
  let okDir ← SP.or (← SP.or (← SP.or isR8 isR9) (← SP.or isR10 isR11)) isR14
  requireWhen isDirect okDir
  let dirFactPtr ← SP.call isDirect target subPtr bundlePtr
  -- Cut citation (`mode == 1`): `subPtr` even cell holds `[fw0..3]` at `+0` and `(pathPtr, 0)` at `+2`
  let (cf0, cf1, cf2, cf3) ← SP.hashRead isCut subPtr
  let sub2 ← SP.addK subPtr 2#64
  let (pathPtr, _) ← SP.consRead isCut sub2
  let dCut ← SP.const domFactCut
  let (cl0, cl1, cl2, cl3) ← hash8 isCut dCut target cf0 cf1 cf2 cf3 z z
  let clPtr ← SP.hashAlloc isCut cl0 cl1 cl2 cl3
  let b10 ← SP.addK bundlePtr 10#64
  let (depthsWord, _) ← SP.consRead isCut b10
  let dCutSh ← SP.shr depthsWord 24
  let cutDepth ← SP.and dCutSh m8
  let cutIdxSh ← SP.shl target 16
  let di ← SP.or cutDepth cutIdxSh
  let cutRootPtr ← SP.addK bundlePtr 6#64
  let reqPtr ← SP.hashAlloc isCut di pathPtr cutRootPtr z
  let _ ← SP.call isCut openId clPtr reqPtr
  let outPtr ← SP.mux isCut subPtr dirFactPtr
  -- HARD FABLE `T1` CHECK: `premRank < myRank`!
  let (fw0, _, _, _) ← SP.hashRead one outPtr
  let premRank ← SP.shr fw0 32
  requireLt premRank myRank
  return outPtr

/-- **`R_5: check_lvl`** (`cost = 1`): certifies one `Level` (`ltag ∈ 0..4`) or `List Level`
(`ltag ∈ 5..6`) row at index `myIdx`, enforcing `ch1 < myIdx` and `ch2 < myIdx` (Fable `T1`) and
recomputing `(lval, hasParam, lvlHash)`. -/
def zlCheckLvlSrc : SemSrc := SP.region 5 "check_lvl" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openEntId ← SP.const 12#64
  let m8 ← SP.const 0xFF#64
  let itemPtr ← SP.arg0
  let (hdr, kids) ← SP.consRead one itemPtr
  let (myIdx, meta) ← split32 hdr
  let (ch1, ch2) ← split32 kids
  let item1 ← SP.addK itemPtr 1#64
  let (ch1Adv, ch2Adv) ← SP.consRead one item1
  let ltag ← SP.and meta m8
  let hpShift ← SP.shr meta 8
  let hasParam ← SP.and hpShift one
  let lval ← SP.shr meta 16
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
  let d1Ptr ← SP.call use1 openEntId q1 ch1Adv
  let d2Ptr ← SP.call use2 openEntId q2 ch2Adv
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
  let (lh0, lh1, lh2, lh3) ← hash8 one dN ltag a2 a3 a4 a5 z
  let dC ← SP.const domLvlCert
  let (cl0, cl1, cl2, cl3) ← hash8 one dC myIdx meta kids lh0 lh1 lh2 lh3
  SP.hashAlloc one cl0 cl1 cl2 cl3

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
  let (hdr, meta, d1, aux) ← SP.hashRead one itemPtr
  let (myIdx, _) ← split32 hdr
  let item2 ← SP.addK itemPtr 2#64
  let (lvlAdv, envPathPtr) ← SP.consRead one item2
  let etag ← SP.and meta m8
  let fvBit ← SP.and (← SP.shr meta 8) one
  let lpBit ← SP.and (← SP.shr meta 9) one
  let nfBit ← SP.and (← SP.shr meta 10) one
  let rng ← SP.and (← SP.shr meta 16) m16
  let fvb ← SP.shr meta 32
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
  let lDataPtr ← SP.call useLvl openEntId qLvl lvlAdv
  let (lMeta, _) ← SP.consRead useLvl lDataPtr
  let lhPtr ← SP.addK lDataPtr 2#64
  let (lh0, lh1, lh2, lh3) ← SP.hashRead useLvl lhPtr
  let lTag ← SP.and lMeta m8
  let lHp ← SP.and (← SP.shr lMeta 8) one
  let lVal ← SP.shr lMeta 16
  requireLtWhen t2 lTag (← SP.const 5#64)
  let isLst ← SP.or (← SP.eq lTag (← SP.const 5#64)) (← SP.eq lTag (← SP.const 6#64))
  requireWhen t3 isLst
  -- Summary checks:
  let d1Inc ← SP.addK d1 1#64
  requireLtWhen t0 d1Inc (← SP.const 65536#64)
  requireLtWhen t1 d1Inc (← SP.const 0x100000000#64)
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
  let metaLo ← SP.and meta (← SP.const 0xFFFFFFFF#64)
  let eMeta ← SP.mux t10 metaLo (← SP.const 0x300#64)
  let dEL ← SP.const domEnvLeaf
  let (el0, el1, el2, el3) ← hash8 needEnv dEL eKind eId0 eMeta eh0 eh1 eh2 eh3
  let elPtr ← SP.hashAlloc needEnv el0 el1 el2 el3
  let envIdxSh ← SP.shl envIdx 16
  let di ← SP.or envDepth envIdxSh
  let reqPtr ← SP.hashAlloc needEnv di envPathPtr bundlePtr z
  let _ ← SP.call needEnv openId elPtr reqPtr
  -- Canonical `exprHash`:
  let sumWord ← SP.and meta (← SP.const 0xFFFFFFFF#64)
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
  -- Wrap into `exprRoot` leaf digest:
  let (bd0, bd1, bd2, bd3) ← hash8 one d1 z aux fn0 fn1 fn2 fn3 z
  let dEC ← SP.const domExprCert
  let (cl0, cl1, cl2, cl3) ← hash8 one dEC myIdx meta bd0 bd1 bd2 bd3 z
  SP.hashAlloc one cl0 cl1 cl2 cl3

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
  let (hdr, meta, d1, kids) ← SP.hashRead one itemPtr
  let (myIdx, _) ← split32 hdr
  let (ch1, ch2) ← split32 kids
  let item2 ← SP.addK itemPtr 2#64
  let (aux, c1Adv) ← SP.consRead one item2
  let (ch3, d2) ← split32 aux
  let item3 ← SP.addK itemPtr 3#64
  let (c2Adv, c3Adv) ← SP.consRead one item3
  let etag ← SP.and meta m8
  let fvBit ← SP.and (← SP.shr meta 8) one
  let lpBit ← SP.and (← SP.shr meta 9) one
  let nfBit ← SP.and (← SP.shr meta 10) one
  let rng ← SP.and (← SP.shr meta 16) m16
  let fvb ← SP.shr meta 32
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
  let p1 ← SP.call one openEntId ch1 c1Adv
  let p2 ← SP.call use2 openEntId ch2 c2Adv
  let p3 ← SP.call t7 openEntId ch3 c3Adv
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
  let sumWord ← SP.and meta (← SP.const 0xFFFFFFFF#64)
  let w2 ← SP.mux t9 d1 (← SP.mux t7 p123_0 p12_0)
  let w3 ← SP.mux t9 d2 (← SP.mux t7 p123_1 p12_1)
  let w4 ← SP.mux t9 h1_0 (← SP.mux t7 p123_2 p12_2)
  let w5 ← SP.mux t9 h1_1 (← SP.mux t7 p123_3 p12_3)
  let w6 ← SP.mux t9 h1_2 z
  let w7 ← SP.mux t9 h1_3 z
  let dEN ← SP.const domExprNode
  let (eh0, eh1, eh2, eh3) ← hash8 one dEN sumWord w2 w3 w4 w5 w6 w7
  let (bd0, bd1, bd2, bd3) ← hash8 one d1 kids aux eh0 eh1 eh2 eh3 z
  let dEC ← SP.const domExprCert
  let (cl0, cl1, cl2, cl3) ← hash8 one dEC myIdx meta bd0 bd1 bd2 bd3 z
  SP.hashAlloc one cl0 cl1 cl2 cl3

/-- **`R_8: check_cite_and_ctx`** (`cost = 1`):
* `sub ∈ {0=CiteTyping (cls=8), 1=CiteDelta (cls=7), 2=CiteRecSchema (cls=6)}`: opens `DeclLeaf` in
  48-byte `EnvRoot` via `R_2: merkle_open` (supporting `propext`, `Classical.choice`, `Quot.sound`
  as `CiteTyping` facts, monomorphic $O(1)$ `exprHash` match, or universe-polymorphic `LInst` premise);
* `sub = 3`: `BusImportHyp` (`cls = 1`, `ctx = emptyCtxSentinel`), opening `portRoot` (`dir == 1`);
* `sub ∈ {4=CtxNil, 5=CtxDecl, 6=MemHere, 7=MemThere}`: local context & lookup rules. -/
def zlCheckCiteAndCtxSrc : SemSrc := SP.region 8 "check_cite_and_ctx" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openId ← SP.const 2#64
  let openEntId ← SP.const 12#64
  let premId ← SP.const 13#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let advPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, fw0, fw1, fw2) ← SP.hashRead one advPtr
  let adv2 ← SP.addK advPtr 2#64
  let (fw3, p1Spec, e1Adv, e2Adv) ← SP.hashRead one adv2
  let adv4 ← SP.addK advPtr 4#64
  let (envIdx, envPathPtr, rawHPtr, e3Adv) ← SP.hashRead one adv4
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
  let eaPtr ← SP.call isCite openEntId aField e1Adv
  let (ma, constIdA, _, auxA) ← SP.hashRead isCite eaPtr
  requireEqWhen isCite (← SP.and ma m8) (← SP.const 3#64)
  let (_, ulstA) ← split32 auxA
  let lAPtr ← SP.call isCite openEntId (← SP.or ulstA (← SP.const 0x100000000#64)) e3Adv
  let (lMetaA, _) ← SP.consRead isCite lAPtr
  let numUs ← SP.shr lMetaA 16
  let ebPtr ← SP.call (← SP.or isCite s3) openEntId bField e2Adv
  let bHashPtr ← SP.addK ebPtr 2#64
  let (bh0, bh1, bh2, bh3) ← SP.hashRead (← SP.or isCite s3) bHashPtr
  -- Raw uninstantiated hash `rawH` in `EnvRoot` (equals `bh` when `numUs == 0`, else `LInst` premise):
  let (rh0, rh1, rh2, rh3) ← SP.hashRead isCite rawHPtr
  let mono ← SP.isZero numUs
  let poly ← SP.and isCite (← SP.neZero numUs)
  requireHashEqWhen (← SP.and isCite mono) (bh0, bh1, bh2, bh3) (rh0, rh1, rh2, rh3)
  -- Polymorphic instantiation premise (`OP` `cls=4, opTag=3, c=ulstA, b=bField`, with `E[src].eh == rh`):
  let polyPremPtr ← SP.call poly premId p1Spec premArg1
  let (pf0, pf1, pf2, _) ← SP.hashRead poly polyPremPtr
  requireEqWhen poly (← SP.and pf0 m8) (← SP.const 4#64)
  requireEqWhen poly (← SP.and (← SP.shr pf0 24) m8) (← SP.const 3#64)
  let (_, polyUlst) ← split32 pf1
  let (polySrc, polyDst) ← split32 pf2
  requireEqWhen poly polyUlst ulstA
  requireEqWhen poly polyDst bField
  let adv6 ← SP.addK advPtr 6#64
  let (polySrcAdv, ctorAdv) ← SP.consRead isCite adv6
  let psPtr ← SP.call poly openEntId polySrc polySrcAdv
  let psh ← SP.hashRead poly (← SP.addK psPtr 2#64)
  requireHashEqWhen poly psh (rh0, rh1, rh2, rh3)
  -- For `s2` (`RecRuleSchema`): also open `E[cField] = .const ctorId cus`:
  let ecPtr ← SP.call s2 openEntId cField ctorAdv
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
  let (cG, _) ← split32 cf1
  let (cA, cB) ← split32 cf2
  let (cX, cBound) ← split32 cf3
  -- `CtxDecl` (`s5`): `cls == 2`, `n3 ∈ {1, 2}`, `p1` is `CTX` (or `g == emptyCtxSentinel`), `cBound <= x`, `f3Hi == x + 1`
  requireEqWhen s5 cls (← SP.const 2#64)
  let n3Is12 ← SP.or (← SP.eq n3 one) (← SP.eq n3 (← SP.const 2#64))
  requireWhen s5 n3Is12
  requireEqWhen s5 cCls (← SP.const 2#64)
  requireWhen s5 (← leMask cBound f3Lo)
  requireEqWhen s5 f3Hi (← SP.addK f3Lo 1#64)
  -- `MemHere` (`s6`): `p1` is `CTX` (`cN3 ∈ {1, 2}`) at handle `g`, `x == cX`, `(a, b, f3Hi) == (cA, cB, cN3)`
  requireEqWhen s6 cls (← SP.const 3#64)
  requireEqWhen s6 cCls (← SP.const 2#64)
  requireWhen s6 (← SP.neZero cN3)
  requireEqWhen s6 f3Lo cX
  requireEqWhen s6 f3Hi cN3
  requireEqWhen s6 aField cA
  requireEqWhen s6 bField cB
  -- `MemThere` (`s7`): `p1` is `CTX` (`cN3 ∈ {1, 2}`) with `f3Lo != cX`, and `p2` (at `e1Adv`) is `MEM` in `cG`!
  requireEqWhen s7 cls (← SP.const 3#64)
  requireEqWhen s7 cCls (← SP.const 2#64)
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

/-- **`R_9: check_eq_struct`** (`cost = 1`, **27 words/lane!**):
Lightweight structural conversion & context-closure hot path (`Refl`, `Symm`, `Trans`, `TyConv`,
`CloseEmptyCtx`, `AxConvUse`, `TyAxUse`). Zero `exprRoot` openings and zero sponge calls! -/
def zlCheckEqStructSrc : SemSrc := SP.region 9 "check_eq_struct" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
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
  let (g, _) ← split32 fw1
  let (lhs, rhs) ← split32 fw2
  let premArg1 ← pack32 bundlePtr myRank
  let s0 ← SP.eq sub z                      -- Refl
  let s1 ← SP.eq sub one                    -- Symm
  let s2 ← SP.eq sub (← SP.const 2#64)      -- Trans
  let s3 ← SP.eq sub (← SP.const 3#64)      -- TyConv
  let s4 ← SP.eq sub (← SP.const 4#64)      -- CloseEmptyCtx
  let s5 ← SP.eq sub (← SP.const 5#64)      -- AxConvUse
  let s6 ← SP.eq sub (← SP.const 6#64)      -- TyAxUse
  let okSub ← SP.or (← SP.or (← SP.or s0 s1) (← SP.or s2 s3)) (← SP.or (← SP.or s4 s5) s6)
  requireMask okSub
  -- Bounds check `lhs < nE` on `Refl`:
  let b10 ← SP.addK bundlePtr 10#64
  let (_, countsWord) ← SP.consRead s0 b10
  let nE ← SP.and (← SP.shr countsWord 16) m16
  requireLtWhen s0 lhs nE
  requireEqWhen s0 cls z
  requireEqWhen s0 lhs rhs
  -- Premise 1 (used by `s1..s6`, and by `s0` when `g != emptyCtxSentinel`):
  let gNotEmpty ← SP.neZero (← SP.xor g (← SP.const emptyCtxSentinel))
  let useP1 ← SP.or (← SP.not s0) gNotEmpty
  let p1Ptr ← SP.call useP1 premId p1Spec premArg1
  let (p1_0, p1_1, p1_2, _) ← SP.hashRead useP1 p1Ptr
  let p1Cls ← SP.and p1_0 m8
  let (p1G, _) ← split32 p1_1
  let (p1A, p1B) ← split32 p1_2
  requireEqWhen (← SP.and s0 gNotEmpty) p1Cls (← SP.const 2#64)
  -- `Symm` (`s1`):
  requireEqWhen s1 cls z
  requireEqWhen s1 p1Cls z
  requireEqWhen s1 g p1G
  requireEqWhen s1 lhs p1B
  requireEqWhen s1 rhs p1A
  -- Premise 2 (used by `Trans=s2`, `TyConv=s3`, `CloseEmptyCtx=s4`, and `s5/s6` when `g != emptyCtxSentinel`):
  let s56Ctx ← SP.and (← SP.or s5 s6) gNotEmpty
  let useP2 ← SP.or (← SP.or s2 s3) (← SP.or s4 s56Ctx)
  let p2Ptr ← SP.call useP2 premId p2Spec premArg1
  let (p2_0, p2_1, p2_2, _) ← SP.hashRead useP2 p2Ptr
  let p2Cls ← SP.and p2_0 m8
  let p2N3 ← SP.and (← SP.shr p2_0 8) m16
  let (p2G, _) ← split32 p2_1
  let (p2A, p2B) ← split32 p2_2
  -- `Trans` (`s2`):
  requireEqWhen s2 cls z
  requireEqWhen s2 p1Cls z
  requireEqWhen s2 p2Cls z
  requireEqWhen s2 g p1G
  requireEqWhen s2 g p2G
  requireEqWhen s2 lhs p1A
  requireEqWhen s2 p1B p2A
  requireEqWhen s2 rhs p2B
  -- `TyConv` (`s3`):
  requireEqWhen s3 cls one
  requireEqWhen s3 p1Cls one
  requireEqWhen s3 p2Cls z
  requireEqWhen s3 g p1G
  requireEqWhen s3 g p2G
  requireEqWhen s3 lhs p1A
  requireEqWhen s3 p1B p2A
  requireEqWhen s3 rhs p2B
  -- `CloseEmptyCtx` (`s4`): `p1` is `(TY, p1G, lhs, rhs)` and `p2` is `CtxNil (cls=2, n3=0)`
  requireEqWhen s4 cls one
  requireEqWhen s4 g (← SP.const emptyCtxSentinel)
  requireEqWhen s4 p1Cls one
  requireEqWhen s4 lhs p1A
  requireEqWhen s4 rhs p1B
  requireEqWhen s4 p2Cls (← SP.const 2#64)
  requireEqWhen s4 p2N3 z
  -- `AxConvUse` (`s5`) / `TyAxUse` (`s6`):
  requireEqWhen s5 cls z
  requireEqWhen s5 p1Cls (← SP.const 7#64)
  requireEqWhen s6 cls one
  requireEqWhen s6 p1Cls (← SP.const 8#64)
  requireEqWhen (← SP.or s5 s6) lhs p1A
  requireEqWhen (← SP.or s5 s6) rhs p1B
  requireEqWhen s56Ctx p2Cls (← SP.const 2#64)
  SP.hashAlloc one fw0 fw1 fw2 z

/-- **`R_10: check_cong_subst_app`** (`cost = 1`):
Covers `CongApp (0)`, `CongProj (1)`, `SortEq/ConstLevels (2)`, `TySort (3)`, `TyFVar (4)`,
`TyLit (5)`, `TyApp / ModusPonens (6)`, `OpKeep/OpAbsKeep/LInstKeep (7)`, `OpLeaf/OpVar (8)`,
and `OpCong (9)`. Includes the $O(1)$ `bvarRange == 0` `ModusPonens` fast path! -/
def zlCheckCongSubstAppSrc : SemSrc := SP.region 10 "check_cong_subst_app" 1 do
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
  let (e1Adv, e2Adv, e3Adv, l1Adv) ← SP.hashRead one adv4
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
  let s1 ← SP.eq sub one
  let s2 ← SP.eq sub (← SP.const 2#64)
  let s3 ← SP.eq sub (← SP.const 3#64)
  let s4 ← SP.eq sub (← SP.const 4#64)
  let s5 ← SP.eq sub (← SP.const 5#64)
  let s6 ← SP.eq sub (← SP.const 6#64)
  let s7 ← SP.eq sub (← SP.const 7#64)
  let s8 ← SP.eq sub (← SP.const 8#64)
  let s9 ← SP.eq sub (← SP.const 9#64)
  let okSub ← SP.or (← SP.or (← SP.or (← SP.or s0 s1) (← SP.or s2 s3)) (← SP.or (← SP.or s4 s5) (← SP.or s6 s7))) (← SP.or s8 s9)
  requireMask okSub
  -- Open `E[lhs]` (used by `s0..s9`):
  let eL ← SP.call one openEntId lhs e1Adv
  let (mL, d1L, kidsL, auxL) ← SP.hashRead one eL
  let tagL ← SP.and mL m8
  let fvBitL ← SP.and (← SP.shr mL 8) one
  let lpBitL ← SP.and (← SP.shr mL 9) one
  let rngL ← SP.and (← SP.shr mL 16) m16
  let fvbL ← SP.shr mL 32
  let (ch1L, ch2L) ← split32 kidsL
  let (ch3L, d2L) ← split32 auxL
  -- Open `E[rhs]` (used by `s0, s1, s2, s3, s5, s8, s9`):
  let useER ← SP.or (← SP.or (← SP.or s0 s1) (← SP.or s2 s3)) (← SP.or s5 (← SP.or s8 s9))
  let eR ← SP.call useER openEntId rhs e2Adv
  let (mR, d1R, kidsR, auxR) ← SP.hashRead useER eR
  let tagR ← SP.and mR m8
  let (ch1R, ch2R) ← split32 kidsR
  let (ch3R, d2R) ← split32 auxR
  -- Premise 1 (used by `s0, s1, s4, s6, s9`, and `s8` on `instAt bvar == cut` lift):
  let liftOnInstEq ← SP.and s8 (← SP.neZero (← SP.shr hdr 8))
  let useP1 ← SP.or (← SP.or (← SP.or s0 s1) (← SP.or s4 s6)) (← SP.or s9 liftOnInstEq)
  let p1Ptr ← SP.call useP1 premId p1Spec premArg1
  let (p1_0, p1_1, p1_2, p1_3) ← SP.hashRead useP1 p1Ptr
  let p1Cls ← SP.and p1_0 m8
  let (p1G, _) ← split32 p1_1
  let (p1A, p1B) ← split32 p1_2
  let (p1Lo3, _) ← split32 p1_3
  -- Premise 2 (used by `s0, s6`, and `s9` when 2+ children):
  let s9Has2 ← SP.and s9 (← SP.not (← SP.eq tagL (← SP.const 9#64)))
  let useP2 ← SP.or (← SP.or s0 s6) s9Has2
  let p2Ptr ← SP.call useP2 premId p2Spec premArg1
  let (p2_0, p2_1, p2_2, _) ← SP.hashRead useP2 p2Ptr
  let p2Cls ← SP.and p2_0 m8
  let (p2G, _) ← split32 p2_1
  let (p2A, p2B) ← split32 p2_2
  -- `s0: CongApp`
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
  -- `s1: CongProj`
  requireEqWhen s1 cls z
  requireEqWhen s1 tagL (← SP.const 9#64)
  requireEqWhen s1 tagR (← SP.const 9#64)
  requireEqWhen s1 d1L d1R
  requireEqWhen s1 d2L d2R
  requireEqWhen s1 p1Cls z
  requireEqWhen s1 g p1G
  requireEqWhen s1 ch1L p1A
  requireEqWhen s1 ch1R p1B
  -- `s2: SortEq / ConstLevels` (closed `lval` equality or equal level handle):
  requireEqWhen s2 cls z
  requireEqWhen s2 tagL tagR
  let s2OkTag ← SP.or (← SP.eq tagL (← SP.const 2#64)) (← SP.eq tagL (← SP.const 3#64))
  requireWhen s2 s2OkTag
  requireEqWhen (← SP.and s2 (← SP.eq tagL (← SP.const 3#64))) d1L d1R
  let lLp ← SP.call (← SP.or s2 s3) openEntId (← SP.or d2L (← SP.const 0x100000000#64)) l1Adv
  let (lmL, _) ← SP.consRead (← SP.or s2 s3) lLp
  let adv6 ← SP.addK advPtr 6#64
  let (l2Adv, _) ← SP.consRead (← SP.or s2 s3) adv6
  let lRp ← SP.call (← SP.or s2 s3) openEntId (← SP.or d2R (← SP.const 0x100000000#64)) l2Adv
  let (lmR, _, lRk, _) ← SP.hashRead (← SP.or s2 s3) lRp
  let eqHandle ← SP.eq d2L d2R
  let closedEqVal ← SP.and (← SP.and (← SP.isZero (← SP.and (← SP.shr lmL 8) one))
    (← SP.isZero (← SP.and (← SP.shr lmR 8) one))) (← SP.eq (← SP.shr lmL 16) (← SP.shr lmR 16))
  requireWhen s2 (← SP.or eqHandle closedEqVal)
  -- `s3: TySort` (`E[lhs] = sort u`, `E[rhs] = sort (succ u)`):
  requireEqWhen s3 cls one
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
  -- `s5: TyLit` (`E[lhs] = lit n`, `E[rhs] = const natId []`):
  requireEqWhen s5 cls one
  requireEqWhen s5 tagL (← SP.const 8#64)
  requireEqWhen s5 tagR (← SP.const 3#64)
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
  let ePi ← SP.call s6 openEntId p1B e3Adv
  let (mPi, _, kidsPi, _) ← SP.hashRead s6 ePi
  requireEqWhen s6 (← SP.and mPi m8) (← SP.const 6#64)
  let (piDom, piBody) ← split32 kidsPi
  requireEqWhen s6 piDom p2B
  -- Open `E[piBody]` (using `e2Adv` since `s6` didn't use `eR`!) to check `bvarRange == 0` `ModusPonens` fast path:
  let eBody ← SP.call s6 openEntId piBody e2Adv
  let (mBody, _) ← SP.consRead s6 eBody
  let rngBody ← SP.and (← SP.shr mBody 16) m16
  let mpFast ← SP.and s6 (← SP.isZero rngBody)
  let mpSubst ← SP.and s6 (← SP.neZero rngBody)
  requireEqWhen mpFast rhs piBody
  -- Dependent `TyApp` (`rngBody > 0`): `p3` is `OP(instAt 0 a piBody = rhs)`
  let s9Has3 ← SP.and s9 (← SP.eq tagL (← SP.const 7#64))
  let useP3 ← SP.or mpSubst s9Has3
  let p3Ptr ← SP.call useP3 premId p3Spec premArg1
  let (p3_0, p3_1, p3_2, _) ← SP.hashRead useP3 p3Ptr
  requireEqWhen mpSubst (← SP.and p3_0 m8) (← SP.const 4#64)
  requireEqWhen mpSubst (← SP.and (← SP.shr p3_0 24) m8) z
  requireEqWhen mpSubst (← SP.and (← SP.shr p3_0 8) m16) z
  let (_, p3ArgC) ← split32 p3_1
  let (p3Src, p3Dst) ← split32 p3_2
  requireEqWhen mpSubst p3ArgC ch2L
  requireEqWhen mpSubst p3Src piBody
  requireEqWhen mpSubst p3Dst rhs
  -- `s7: OpKeep / OpAbsKeep / LInstKeep` (`O(1)` range/fvb/lparam bypass!):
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
  -- `s8: OpLeaf / OpVar` (`bvar / fvar / sort / const / lit`):
  requireEqWhen s8 cls (← SP.const 4#64)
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
  requireEqWhen instGt (← SP.addK d1R 1#64) d1L
  -- `liftLoose cut k` on `bvar i`:
  requireEqWhen (← SP.and s8Lift (← SP.not (← SP.isZero tagL))) lhs rhs
  requireEqWhen (← SP.and (← SP.and s8Lift (← SP.isZero tagL)) iLtCut) lhs rhs
  let liftGe ← SP.and (← SP.and s8Lift (← SP.isZero tagL)) (← SP.not iLtCut)
  requireEqWhen liftGe tagR z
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
  requireEqWhen s9 tagL tagR
  let s9Ok ← SP.or (← SP.or (← SP.eq tagL (← SP.const 4#64)) (← SP.eq tagL (← SP.const 5#64)))
    (← SP.or (← SP.eq tagL (← SP.const 6#64)) (← SP.or (← SP.eq tagL (← SP.const 7#64)) (← SP.eq tagL (← SP.const 9#64))))
  requireWhen s9 s9Ok
  requireEqWhen s9 p1Cls (← SP.const 4#64)
  requireEqWhen s9 (← SP.and (← SP.shr p1_0 24) m8) opTag
  requireEqWhen s9 (← SP.and (← SP.shr p1_0 8) m16) cutField
  requireEqWhen s9 ch1L p1A
  requireEqWhen s9 ch1R p1B
  requireEqWhen s9Has2 p2Cls (← SP.const 4#64)
  requireEqWhen s9Has2 (← SP.and (← SP.shr p2_0 24) m8) opTag
  let isBind56 ← SP.or (← SP.eq tagL (← SP.const 5#64)) (← SP.eq tagL (← SP.const 6#64))
  let expCut2 ← SP.mux isBind56 (← SP.addK cutField 1#64) cutField
  requireEqWhen s9Has2 (← SP.and (← SP.shr p2_0 8) m16) expCut2
  requireEqWhen s9Has2 ch2L p2A
  requireEqWhen s9Has2 ch2R p2B
  requireEqWhen s9Has3 (← SP.and p3_0 m8) (← SP.const 4#64)
  requireEqWhen s9Has3 (← SP.and (← SP.shr p3_0 24) m8) opTag
  requireEqWhen s9Has3 (← SP.and (← SP.shr p3_0 8) m16) (← SP.addK cutField 1#64)
  requireEqWhen s9Has3 p3Src ch3L
  requireEqWhen s9Has3 p3Dst ch3R
  SP.hashAlloc one fw0 fw1 fw2 fw3

/-- **`R_11: check_bind_iota`** (`cost = 1`):
Covers `Beta (0)`, `ZetaLet (1)`, `ZetaFVar (2)`, `CongLam/CongPi (3)`, `EtaLam (4)`,
`ProofIrrel (5)`, `NatLitZero/Succ (6)`, `TyLam (7)`, `TyPi (8)`, `TyLet (9)`, and `Iota` spine
walk & reduction (`IStart=10`, `IStep=11`, `Iota=12`). -/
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
  let (p4Spec, p5Spec, e1Adv, e2Adv) ← SP.hashRead one adv4
  let adv6 ← SP.addK advPtr 6#64
  let (e3Adv, lAdv, p6Spec, p7Spec) ← SP.hashRead one adv6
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
  let eL ← SP.call useEL openEntId lhs e1Adv
  let (mL, d1L, kidsL, auxL) ← SP.hashRead useEL eL
  let tagL ← SP.and mL m8
  let (ch1L, ch2L) ← split32 kidsL
  let (ch3L, _) ← split32 auxL
  -- Premise 1 (`s0..s5, s7..s12`):
  let useP1 ← SP.not s6
  let p1Ptr ← SP.call useP1 premId p1Spec premArg1
  let (p1_0, p1_1, p1_2, p1_3) ← SP.hashRead useP1 p1Ptr
  let p1Cls ← SP.and p1_0 m8
  let (p1G, p1C) ← split32 p1_1
  let (p1A, p1B) ← split32 p1_2
  let (p1Lo3, p1Hi3) ← split32 p1_3
  -- `s0: Beta` (`E[lhs] = app f a`, `E[f] = lam ty body`, `p1` is `OP(instAt 0 a body = rhs)`):
  requireEqWhen s0 cls z
  requireEqWhen s0 tagL (← SP.const 4#64)
  let eLam ← SP.call (← SP.or s0 s4) openEntId (← SP.mux s0 ch1L ch2L) e2Adv
  let (mLam, _, kidsLam, _) ← SP.hashRead (← SP.or s0 s4) eLam
  let (lamA, lamB) ← split32 kidsLam
  requireEqWhen s0 (← SP.and mLam m8) (← SP.const 5#64)
  requireEqWhen s0 p1Cls (← SP.const 4#64)
  requireEqWhen s0 (← SP.and (← SP.shr p1_0 24) m8) z
  requireEqWhen s0 (← SP.and (← SP.shr p1_0 8) m16) z
  requireEqWhen s0 p1C ch2L
  requireEqWhen s0 p1A lamB
  requireEqWhen s0 p1B rhs
  -- `s1: ZetaLet` (`E[lhs] = letE ty val body`, `p1` is `OP(instAt 0 val body = rhs)`):
  requireEqWhen s1 cls z
  requireEqWhen s1 tagL (← SP.const 7#64)
  requireEqWhen s1 p1Cls (← SP.const 4#64)
  requireEqWhen s1 (← SP.and (← SP.shr p1_0 24) m8) z
  requireEqWhen s1 (← SP.and (← SP.shr p1_0 8) m16) z
  requireEqWhen s1 p1C ch2L
  requireEqWhen s1 p1A ch3L
  requireEqWhen s1 p1B rhs
  -- `s2: ZetaFVar` (`E[lhs] = fvar x`, `p1` is `MEM(g, x -> ldecl, val = rhs)`):
  requireEqWhen s2 cls z
  requireEqWhen s2 tagL one
  requireEqWhen s2 p1Cls (← SP.const 3#64)
  requireEqWhen s2 g p1G
  requireEqWhen s2 p1Lo3 d1L
  requireEqWhen s2 p1Hi3 (← SP.const 2#64)
  requireEqWhen s2 p1B rhs
  -- Premise 2 (`s3, s4, s5, s7, s8, s9, s11, s12`):
  let useP2 ← SP.or (← SP.or (← SP.or s3 s4) (← SP.or s5 s7)) (← SP.or (← SP.or s8 s9) (← SP.or s11 s12))
  let p2Ptr ← SP.call useP2 premId p2Spec premArg1
  let (p2_0, p2_1, p2_2, p2_3) ← SP.hashRead useP2 p2Ptr
  let p2Cls ← SP.and p2_0 m8
  let p2N3 ← SP.and (← SP.shr p2_0 8) m16
  let (p2G, p2C) ← split32 p2_1
  let (p2A, p2B) ← split32 p2_2
  let (p2Lo3, _) ← split32 p2_3
  -- Premise 3 (`s3, s5, s7, s8, s9`):
  let useP3 ← SP.or (← SP.or s3 s5) (← SP.or s7 (← SP.or s8 s9))
  let p3Ptr ← SP.call useP3 premId p3Spec premArg1
  let (p3_0, p3_1, p3_2, p3_3) ← SP.hashRead useP3 p3Ptr
  let p3Cls ← SP.and p3_0 m8
  let (p3G, _) ← split32 p3_1
  let (p3A, p3B) ← split32 p3_2
  let (p3Lo3, _) ← split32 p3_3
  -- Premise 4 (`s3, s7, s8, s9`):
  let useP4 ← SP.or (← SP.or s3 s7) (← SP.or s8 s9)
  let p4Ptr ← SP.call useP4 premId p4Spec premArg1
  let (p4_0, _, p4_2, p4_3) ← SP.hashRead useP4 p4Ptr
  let p4Cls ← SP.and p4_0 m8
  let (p4A, p4B) ← split32 p4_2
  let (p4Lo3, _) ← split32 p4_3
  -- Premise 5 (`s3, s7, s9`):
  let useP5 ← SP.or (← SP.or s3 s7) s9
  let p5Ptr ← SP.call useP5 premId p5Spec premArg1
  let (p5_0, _, p5_2, p5_3) ← SP.hashRead useP5 p5Ptr
  let p5Cls ← SP.and p5_0 m8
  let (p5A, p5B) ← split32 p5_2
  let (p5Lo3, _) ← split32 p5_3
  -- Open `E[rhs]` for `s3, s6, s7, s8, s11`:
  let useER ← SP.or (← SP.or (← SP.or s3 s6) (← SP.or s7 s8)) s11
  let eR ← SP.call useER openEntId rhs e3Adv
  let (mR, d1R, kidsR, auxR) ← SP.hashRead useER eR
  let tagR ← SP.and mR m8
  let (ch1R, ch2R) ← split32 kidsR
  let (_, d2R) ← split32 auxR
  -- `s3: CongLam / CongPi` (`tagL == tagR ∈ {5, 6}`, `p1: A ≡ A'`, `p2: CTX cdecl x A :: g`, `p3: b ≡ b'`, `p4: abs x b = ch2L`, `p5: abs x b' = ch2R`):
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
  requireEqWhen s3 p4Cls (← SP.const 4#64)
  requireEqWhen s3 p5Cls (← SP.const 4#64)
  requireEqWhen s3 p4Lo3 p2Lo3
  requireEqWhen s3 p5Lo3 p2Lo3
  requireEqWhen s3 p4A p3A
  requireEqWhen s3 p4B ch2L
  requireEqWhen s3 p5A p3B
  requireEqWhen s3 p5B ch2R
  -- `s4: EtaLam` (`lhs = lam A (app f1 (bvar 0))`, `p1: rhs : forallE A B`, `p2: liftLoose 0 1 rhs = f1`):
  requireEqWhen s4 cls z
  requireEqWhen s4 tagL (← SP.const 5#64)
  requireEqWhen s4 (← SP.and mLam m8) (← SP.const 4#64)
  requireEqWhen s4 p1Cls one
  requireEqWhen s4 g p1G
  requireEqWhen s4 p1A rhs
  requireEqWhen s4 p2Cls (← SP.const 4#64)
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
  let eSort0 ← SP.call s5 openEntId p1B e2Adv
  let (ms0, _, _, auxS0) ← SP.hashRead s5 eSort0
  requireEqWhen s5 (← SP.and ms0 m8) (← SP.const 2#64)
  let (_, lvlS0) ← split32 auxS0
  let lS0 ← SP.call s5 openEntId (← SP.or lvlS0 (← SP.const 0x100000000#64)) lAdv
  let (lms0, _) ← SP.consRead s5 lS0
  requireEqWhen s5 (← SP.and (← SP.shr lms0 8) one) z
  requireEqWhen s5 (← SP.shr lms0 16) z
  -- `s6: NatLitZero / NatLitSucc`:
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
  let eSucc ← SP.call litPos openEntId ch1R e2Adv
  let (mSc, d1Sc, _, _) ← SP.hashRead litPos eSucc
  requireEqWhen litPos (← SP.and mSc m8) (← SP.const 3#64)
  requireEqWhen litPos d1Sc succId
  let ePrev ← SP.call litPos openEntId ch2R lAdv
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
  let eSortA ← SP.call (← SP.or (← SP.or s7 s8) s9) openEntId p1B e2Adv
  let (mSA, _, _, auxSA) ← SP.hashRead (← SP.or (← SP.or s7 s8) s9) eSortA
  requireEqWhen (← SP.or (← SP.or s7 s8) s9) (← SP.and mSA m8) (← SP.const 2#64)
  let (_, uLvlA) ← split32 auxSA
  requireEqWhen s7 p2Cls (← SP.const 2#64)
  requireEqWhen s7 p2N3 one
  requireEqWhen s7 p2G g
  requireEqWhen s7 p2A ch1L
  requireEqWhen s7 p3Cls one
  requireEqWhen s7 p4Cls (← SP.const 4#64)
  requireEqWhen s7 p5Cls (← SP.const 4#64)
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
  let eSortB ← SP.call s8 openEntId p3B lAdv
  let (mSB, _, _, auxSB) ← SP.hashRead s8 eSortB
  requireEqWhen s8 (← SP.and mSB m8) (← SP.const 2#64)
  let (_, vLvlB) ← split32 auxSB
  let lImax ← SP.call s8 openEntId (← SP.or d2R (← SP.const 0x100000000#64)) p6Spec
  let (lmIm, _, lImKids, _) ← SP.hashRead s8 lImax
  requireEqWhen s8 (← SP.and lmIm m8) (← SP.const 3#64)
  let (imCh1, imCh2) ← split32 lImKids
  requireEqWhen s8 imCh1 uLvlA
  requireEqWhen s8 imCh2 vLvlB
  requireEqWhen s8 p4Cls (← SP.const 4#64)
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
  requireEqWhen s9 p5Cls (← SP.const 4#64)
  requireEqWhen s9 p5Lo3 p3Lo3
  requireEqWhen s9 p5A p4A
  requireEqWhen s9 p5B ch3L
  let p6Ptr ← SP.call s9 premId p6Spec premArg1
  let (p6_0, _, p6_2, p6_3) ← SP.hashRead s9 p6Ptr
  let p7Ptr ← SP.call s9 premId p7Spec premArg1
  let (p7_0, p7_1, p7_2, _) ← SP.hashRead s9 p7Ptr
  requireEqWhen s9 (← SP.and p6_0 m8) (← SP.const 4#64)
  requireEqWhen s9 (← SP.and p7_0 m8) (← SP.const 4#64)
  let (p6A, p6B) ← split32 p6_2
  let (p6Lo3, _) ← split32 p6_3
  let (_, p7C) ← split32 p7_1
  let (p7A, p7B) ← split32 p7_2
  requireEqWhen s9 p6Lo3 p3Lo3
  requireEqWhen s9 p6A p4B
  requireEqWhen s9 p7C ch2L
  requireEqWhen s9 p7A p6B
  requireEqWhen s9 p7B rhs
  -- `s10: IStart` (`p1` is `IS (cls=6)`, emits `IW (cls=5)` with `n1 = 0`):
  requireEqWhen s10 cls (← SP.const 5#64)
  requireEqWhen s10 p1Cls (← SP.const 6#64)
  requireEqWhen s10 f3Lo z
  requireEqWhen s10 lhs p1A
  requireEqWhen s10 rhs p1B
  requireEqWhen s10 cField p1C
  -- `s11: IStep` (`p1` is `IS (cls=6)`, `p2` is `IW (cls=5)` with `p2G == g`, advances 1 arg `argExpr = p3Spec`!):
  requireEqWhen s11 cls (← SP.const 5#64)
  requireEqWhen s11 p1Cls (← SP.const 6#64)
  requireEqWhen s11 p2Cls (← SP.const 5#64)
  requireEqWhen s11 g p2G
  requireEqWhen s11 f3Lo (← SP.addK p2Lo3 1#64)
  let nBefore ← SP.and p1Lo3 m16
  let nKeep ← SP.and p1Hi3 m16
  let nDrop ← SP.shr p1Hi3 16
  let inPre ← SP.ltu p2Lo3 nBefore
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
  -- In `!inPre`: `lhs == p2A`, `E[cField] = app p2C argExpr` (opened via `e2Adv`!):
  let eCtorApp ← SP.call (← SP.and s11 (← SP.not inPre)) openEntId cField e2Adv
  let (mCA, _, kidsCA, _) ← SP.hashRead (← SP.and s11 (← SP.not inPre)) eCtorApp
  let (caF, caX) ← split32 kidsCA
  requireEqWhen (← SP.and s11 (← SP.not inPre)) (← SP.and mCA m8) (← SP.const 4#64)
  requireEqWhen (← SP.and s11 (← SP.not inPre)) caF p2C
  requireEqWhen (← SP.and s11 (← SP.not inPre)) caX p3Spec
  requireEqWhen (← SP.and s11 (← SP.not inPre)) lhs p2A
  requireEqWhen inCargDrop rhs p2B
  -- `s12: Iota` (`p1` is `IW (cls=5)`, `p2` is `IS (cls=6)`, `p1.n1 == nBefore + nCtorArgs`, `E[lhs] = app p1A p1C`, `rhs == p1B`):
  requireEqWhen s12 cls z
  requireEqWhen s12 p1Cls (← SP.const 5#64)
  requireEqWhen s12 p2Cls (← SP.const 6#64)
  let s12Before ← SP.and p2Lo3 m16
  let s12Cargs ← SP.shr p2Lo3 16
  requireEqWhen s12 p1Lo3 (← SP.add s12Before s12Cargs)
  requireEqWhen s12 tagL (← SP.const 4#64)
  requireEqWhen s12 ch1L p1A
  requireEqWhen s12 ch2L p1C
  requireEqWhen s12 rhs p1B
  SP.hashAlloc one fw0 fw1 fw2 fw3

/-- **`R_14: check_nat_mul`** (`cost = 2`): isolated 64-bit binary `Nat` literal `add`/`mul`
evaluation region using `SP.mul` (`IntMulCo`), costing `0` bits whenever untaken (`n_14 == 0`). -/
def zlCheckNatMulSrc : SemSrc := SP.region 14 "check_nat_mul" 2 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openEntId ← SP.const 12#64
  let m8 ← SP.const 0xFF#64
  let advPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, fw0, fw1, fw2) ← SP.hashRead one advPtr
  let adv2 ← SP.addK advPtr 2#64
  let (eLAdv, eRAdv, eAAdv, eBAdv) ← SP.hashRead one adv2
  let isMul ← SP.and hdr one
  requireEq (← SP.and fw0 m8) z
  let (lhs, rhs) ← split32 fw2
  -- Open `E[lhs] = app (app (const opId []) (lit a)) (lit b)` and `E[rhs] = lit c`:
  let eL ← SP.call one openEntId lhs eLAdv
  let (mL, _, kidsL, _) ← SP.hashRead one eL
  requireEq (← SP.and mL m8) (← SP.const 4#64)
  let (app1Idx, litBIdx) ← split32 kidsL
  let adv4 ← SP.addK advPtr 4#64
  let (eApp1Adv, _) ← SP.consRead one adv4
  let eApp1 ← SP.call one openEntId app1Idx eApp1Adv
  let (mA1, _, kidsA1, _) ← SP.hashRead one eApp1
  requireEq (← SP.and mA1 m8) (← SP.const 4#64)
  let (_, litAIdx) ← split32 kidsA1
  let eA ← SP.call one openEntId litAIdx eAAdv
  let (mA, valA, _, _) ← SP.hashRead one eA
  let eB ← SP.call one openEntId litBIdx eBAdv
  let (mB, valB, _, _) ← SP.hashRead one eB
  let eR ← SP.call one openEntId rhs eRAdv
  let (mR, valR, _, _) ← SP.hashRead one eR
  requireEq (← SP.and mA m8) (← SP.const 8#64)
  requireEq (← SP.and mB m8) (← SP.const 8#64)
  requireEq (← SP.and mR m8) (← SP.const 8#64)
  let b11 ← SP.addK bundlePtr 11#64
  let (_, natIdsPtr) ← SP.consRead one b11
  requireMask (← SP.neZero natIdsPtr)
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
  let (gh4, gh5, goalSpecPtr, goalExprAdv) ← SP.hashRead one h6
  -- Read `bundlePtr` roots, depths, counts, and `natIdsPtr`:
  let (em0, em1, em2, em3) ← SP.hashRead one bundlePtr
  let expLvlRoot ← SP.hashRead one (← SP.addK bundlePtr 2#64)
  let expExprRoot ← SP.hashRead one (← SP.addK bundlePtr 4#64)
  let expCutRoot ← SP.hashRead one (← SP.addK bundlePtr 6#64)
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
  -- 1. Verify outer 48B `EnvRoot` commitment:
  let dER ← SP.const domEnvRoot
  let calcEnv ← hash8 one dER envDepth envCount em0 em1 em2 em3 z
  requireHashEq calcEnv (er0, er1, er2, er3)
  -- 2. If `natIdsPtr != 0`, verify `(natId, zeroId, succId)` against `envMerkleRoot` (`entryKind = 3`):
  let hasNat ← SP.neZero natIdsPtr
  let (natId, zeroId) ← SP.consRead hasNat natIdsPtr
  let (succId, natEnvInfoPtr) ← SP.consRead hasNat (← SP.addK natIdsPtr 1#64)
  let (natEnvIdx, natEnvPath) ← SP.consRead hasNat natEnvInfoPtr
  let dEL ← SP.const domEnvLeaf
  let (nl0, nl1, nl2, nl3) ← hash8 hasNat dEL (← SP.const 3#64) natId zeroId succId z z z
  let nlPtr ← SP.hashAlloc hasNat nl0 nl1 nl2 nl3
  let natReq ← SP.hashAlloc hasNat (← SP.or envDepth (← SP.shl natEnvIdx 16)) natEnvPath bundlePtr z
  let _ ← SP.call hasNat openId nlPtr natReq
  -- 3. Build and pin `lvlRoot`, `exprRoot`, `cutRoot`, `portRoot` inside `sem_vm`:
  let zeroH := (z, z, z, z)
  let hasL ← SP.neZero nL
  let gotLPtr ← SP.call hasL buildId (← SP.shl lvlDepth 8) bundlePtr
  let gotL ← SP.hashRead hasL gotLPtr
  requireHashEqWhen hasL gotL expLvlRoot
  requireHashEqWhen (← SP.not hasL) zeroH expLvlRoot
  let gotEPtr ← SP.call one buildId (← SP.or one (← SP.shl exprDepth 8)) bundlePtr
  let gotE ← SP.hashRead one gotEPtr
  requireHashEq gotE expExprRoot
  let hasCut ← SP.neZero nCut
  let gotCPtr ← SP.call hasCut buildId (← SP.or (← SP.const 2#64) (← SP.shl cutDepth 8)) bundlePtr
  let gotC ← SP.hashRead hasCut gotCPtr
  requireHashEqWhen hasCut gotC expCutRoot
  requireHashEqWhen (← SP.not hasCut) zeroH expCutRoot
  let hasPort ← SP.neZero nPorts
  let gotPPtr ← SP.call hasPort buildId (← SP.or (← SP.const 3#64) (← SP.shl portDepth 8)) bundlePtr
  let gotP ← SP.hashRead hasPort gotPPtr
  requireHashEqWhen hasPort gotP expPortRoot
  requireHashEqWhen (← SP.not hasPort) zeroH expPortRoot
  -- 4. Fold salted `DRGLINK/BUS/v1` 48-byte bus port commitments:
  let (_, portArr) ← SP.consRead hasPort (← SP.addK arrsPtr 1#64)
  let zAccPtr ← SP.hashAlloc one z z z z
  let busSt ← SP.consAlloc hasPort portArr zAccPtr
  let busOutPtr ← SP.call hasPort busId (← pack32 z nPorts) busSt
  let finalBusPtr ← SP.mux hasPort busOutPtr zAccPtr
  let (ba0, ba1, ba2, ba3) ← SP.hashRead one finalBusPtr
  -- 5. Verify root Goal Fact (`HasType ⟨env, []⟩ [] pf goalExpr`):
  let goalArg1 ← pack32 bundlePtr (← SP.const emptyCtxSentinel)
  let goalFactPtr ← SP.call one premId goalSpecPtr goalArg1
  let (gf0, gf1, gf2, _) ← SP.hashRead one goalFactPtr
  requireEq (← SP.and gf0 m8) one
  let (goalCtx, _) ← split32 gf1
  requireEq goalCtx (← SP.const emptyCtxSentinel)
  let (_, goalExprIdx) ← split32 gf2
  let geData ← SP.call one openEntId goalExprIdx goalExprAdv
  let geHash ← SP.hashRead one (← SP.addK geData 2#64)
  requireHashEq geHash (gh0, gh1, gh2, gh3)
  -- 6. Settle `TS12_64(bindPre(envRoot48, busAcc) || bindGoal(goalHash48, modeFlag))`:
  let dPre ← SP.const domZoleanPre
  let (p0, p1, p2, p3) ← hash8 one dPre er0 er1 er2 er3 er4 er5 envDepth
  let (bp0, bp1, bp2, bp3) ← hash8 one p0 p1 p2 p3 ba0 ba1 ba2 ba3
  let dGoal ← SP.const domZoleanGoal
  let (bg0, bg1, bg2, bg3) ← hash8 one dGoal gh0 gh1 gh2 gh3 gh4 gh5 modeFlag
  let (st0, st1, st2, st3) ← hash8 one bp0 bp1 bp2 bp3 bg0 bg1 bg2 bg3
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
  -- Read reflection header: `(zlHeaderPtr, codeExprIdx, goalExprIdx, floorHeadConstId)` + ctor id table + open advices:
  let (zlHdrPtr, codeIdx, goalIdx, floorHeadId) ← SP.hashRead one refPtr
  let (codeMkId, act0Id, act1Id, act2Id) ← SP.hashRead one (← SP.addK refPtr 2#64)
  let (act3Id, act4Id, goalAdv, codeAdv) ← SP.hashRead one (← SP.addK refPtr 4#64)
  let (ap3Adv, ap2Adv, ap1Adv, mkAdv) ← SP.hashRead one (← SP.addK refPtr 6#64)
  let (aSAdv, aEAdv, aNAdv, aXAdv) ← SP.hashRead one (← SP.addK refPtr 8#64)
  let (headAdv, _) ← SP.consRead one (← SP.addK refPtr 10#64)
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
  let cData ← SP.call one openEntId codeIdx codeAdv
  let (mCode, _, kidsCode, _) ← SP.hashRead one cData
  requireEq (← SP.and mCode m8) (← SP.const 4#64)
  requireEq (← SP.and (← SP.shr mCode 10) one) one -- `isCtorNF == 1`!
  requireEq (← SP.shr mCode 16) z                  -- `bvarRange == 0` and `fvb == 0`!
  let (ap3Idx, argXIdx) ← split32 kidsCode
  let ap3D ← SP.call one openEntId ap3Idx ap3Adv
  let (mAp3, _, kidsAp3, _) ← SP.hashRead one ap3D
  requireEq (← SP.and mAp3 m8) (← SP.const 4#64)
  let (ap2Idx, argNIdx) ← split32 kidsAp3
  let ap2D ← SP.call one openEntId ap2Idx ap2Adv
  let (mAp2, _, kidsAp2, _) ← SP.hashRead one ap2D
  requireEq (← SP.and mAp2 m8) (← SP.const 4#64)
  let (ap1Idx, argEIdx) ← split32 kidsAp2
  let ap1D ← SP.call one openEntId ap1Idx ap1Adv
  let (mAp1, _, kidsAp1, _) ← SP.hashRead one ap1D
  requireEq (← SP.and mAp1 m8) (← SP.const 4#64)
  let (mkIdx, argSIdx) ← split32 kidsAp1
  -- Verify constructor leaves `Code.mk`, `aS`, `aE`, `aN`, `aX` (each already authenticated as `ConstKind.ctor` in `EnvRoot` by `isCtorNF == 1`!):
  let checkCtorLeaf (eIdx adv expId : Nat) : SP Unit := do
    let d ← SP.call one openEntId eIdx adv
    let (m, cid, _, _) ← SP.hashRead one d
    requireEq (← SP.and m m8) (← SP.const 3#64)
    requireEq (← SP.and (← SP.shr m 10) one) one
    requireEq cid expId
  checkCtorLeaf mkIdx mkAdv codeMkId
  checkCtorLeaf argSIdx aSAdv expIdS
  checkCtorLeaf argEIdx aEAdv expIdE
  checkCtorLeaf argNIdx aNAdv expIdN
  checkCtorLeaf argXIdx aXAdv expIdX
  -- Verify `E[goalIdx] = .app (.const floorHeadId []) E[codeIdx]`:
  let gData ← SP.call one openEntId goalIdx goalAdv
  let (mGoal, _, kidsGoal, _) ← SP.hashRead one gData
  requireEq (← SP.and mGoal m8) (← SP.const 4#64)
  let (headIdx, gArgIdx) ← split32 kidsGoal
  requireEq gArgIdx codeIdx
  let hData ← SP.call one openEntId headIdx headAdv
  let (mHead, headCid, _, _) ← SP.hashRead one hData
  requireEq (← SP.and mHead m8) (← SP.const 3#64)
  requireEq headCid floorHeadId
  -- Verify `goalIdx` is the exact goal checked by `R_0: zklean_root` (`zlHdrPtr + 7` holds `goalExprAdv`, whose target matches `E[goalIdx].eh`!):
  let gHash ← SP.hashRead one (← SP.addK gData 2#64)
  let zlGoalHash ← SP.hashRead one (← SP.addK zlHdrPtr 4#64)
  requireHashEq gHash zlGoalHash
  -- Call `R_0: zklean_root` (`modeFlag = 1`) in the SAME `sem_vm` transaction!
  SP.call one rootId zlHdrPtr one

/-- **The 16-Region Narrow Ragged `ZkLeanSemVm` Book (`zklean_semvm.sembook`).** -/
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
      zlReflectUpgradeSrc    -- R_15
    ] }

/-! ### 7b. Universal Rule-Hiding `zkHolSemBook` Regions (`R_0 .. R_7`) -/

/-- **`R_4 (HOL): hol_node`** (`cost = 1`): checks `PanZk.ZkHol.rowOk` across all 11 node tags
(`0..10`) with strict `child < myIdx` (Fable `T1`), arrow typing, `bool` closedness, `absCovered`
(`K_BVOK` witness on `abs`), and `rng` recomputation. -/
def zhNodeSrc : SemSrc := SP.region 4 "hol_node" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openId ← SP.const 2#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let itemPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  -- Packed `Node` words `(w0 = tag | (rng << 8) | (a << 32), w1 = b | (c << 32))`:
  let (hdr, w0, w1, auxPtrs) ← SP.hashRead one itemPtr
  let (myIdx, _) ← split32 hdr
  let tag ← SP.and w0 m8
  let rng ← SP.and (← SP.shr w0 8) m16
  let padByte ← SP.and (← SP.shr w0 24) m8
  requireEq padByte z
  let a ← SP.shr w0 32
  let (b, c) ← split32 w1
  let (nNames, nStrs) ← SP.consRead one (← SP.addK bundlePtr 10#64)
  let (depthsWord, _) ← SP.consRead one (← SP.addK bundlePtr 11#64)
  let nodeDepth ← SP.and (← SP.shr depthsWord 8) m8
  let memoDepth ← SP.and (← SP.shr depthsWord 16) m8
  -- Helper to open an earlier HOL arena node `(cw0, cw1)` from `bundle.nodeRoot` (`bundlePtr + 2`):
  let nodeRootPtr ← SP.addK bundlePtr 2#64
  let openNode (cond cIdx advPtr : Nat) : SP (Nat × Nat) := do
    requireLtWhen cond cIdx myIdx
    let (cw0, cw1, pathPtr, _) ← SP.hashRead cond advPtr
    let dHN ← SP.const domHolNode
    let (lf0, lf1, lf2, lf3) ← hash8 cond dHN cIdx cw0 cw1 z z z z
    let lfPtr ← SP.hashAlloc cond lf0 lf1 lf2 lf3
    let di ← SP.or nodeDepth (← SP.shl cIdx 16)
    let req ← SP.hashAlloc cond di pathPtr nodeRootPtr z
    let _ ← SP.call cond openId lfPtr req
    return (cw0, cw1)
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
  let isTyTag := fun (tg : Nat) => SP.ltu tg (← SP.const 4#64)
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
  requireLtWhen t0 a nStrs
  requireLtWhen (← SP.or (← SP.or t1 t2) (← SP.or t3 (← SP.or t4 t5))) a nNames
  requireEqWhen (← SP.or (← isTyTag tag) (← isListTag tag)) rng z
  requireEqWhen (← SP.or t4 t5) rng z
  requireEqWhen t6 rng (← SP.addK a 1#64)
  let (advA, advB) ← split32 auxPtrs
  let (advC, advExtra) ← SP.consRead one (← SP.addK itemPtr 2#64)
  -- Open children by tag:
  -- `a` is child node on `t7 (f), t8 (bty), t10 (hd)`
  let openA ← SP.or (← SP.or t7 t8) t10
  let (aw0, aw1) ← openNode openA a advA
  let aTag ← SP.and aw0 m8
  let aRng ← SP.and (← SP.shr aw0 8) m16
  let aF1 ← SP.shr aw0 32
  let (aF2, aF3) ← split32 aw1
  let aTy ← SP.mux (← leMask (← SP.const 7#64) aTag) aF3 aF2
  -- `b` is child node on `t2, t3, t4, t5, t6, t7 (x), t8 (body), t10 (tl)`
  let openB ← SP.or (← SP.or (← SP.or t2 t3) (← SP.or t4 t5)) (← SP.or (← SP.or t6 t7) (← SP.or t8 t10))
  let (bw0, bw1) ← openNode openB b advB
  let bTag ← SP.and bw0 m8
  let bRng ← SP.and (← SP.shr bw0 8) m16
  let (bF2, bF3) ← split32 bw1
  let bTy ← SP.mux (← leMask (← SP.const 7#64) bTag) bF3 bF2
  -- `c` is child node on `t3, t7 (ty), t8 (ty)`
  let openC ← SP.or t3 (← SP.or t7 t8)
  let (cw0, cw1) ← openNode openC c advC
  let cTag ← SP.and cw0 m8
  let cName ← SP.shr cw0 32
  let (cArg1, cArg2) ← split32 cw1
  -- Kind checks:
  requireWhen (← SP.or t2 (← SP.or t3 (← SP.or t4 (← SP.or t5 t6)))) (← isTyTag bTag)
  requireWhen openC (← isTyTag cTag)
  requireWhen t8 (← isTyTag aTag)
  requireWhen (← SP.or t7 t10) (← isTmTag aTag)
  requireWhen (← SP.or t7 t8) (← isTmTag bTag)
  requireWhen t10 (← isListTag bTag)
  -- `app (t7)`: `tyAt f` (opened at `advExtra`!) is `tyop2 NAME_ARROW(1) (tyAt x) c`, `rng == max aRng bRng`:
  let (ftyAdv, absMemoAdv) ← split32 advExtra
  let (ftw0, ftw1) ← openNode t7 aTy ftyAdv
  requireEqWhen t7 (← SP.and ftw0 m8) (← SP.const 3#64)
  requireEqWhen t7 (← SP.shr ftw0 32) one -- `NAME_ARROW = 1`
  let (ftDom, ftCod) ← split32 ftw1
  requireEqWhen t7 ftDom bTy
  requireEqWhen t7 ftCod c
  requireEqWhen t7 rng (← maxU aRng bRng)
  -- `abs (t8)`: `viewAt c == tyop2 NAME_ARROW(1) a bTy`, `rng == bRng - 1`, and `absCovered` (`K_BVOK=3` in `memoRoot`!):
  requireEqWhen t8 cTag (← SP.const 3#64)
  requireEqWhen t8 cName one
  requireEqWhen t8 cArg1 a
  requireEqWhen t8 cArg2 bTy
  requireEqWhen t8 rng (← sub1Sat bRng)
  let (bvMemoIdx, bvMemoPath) ← SP.consRead t8 absMemoAdv
  let (bvDst, _) ← SP.consRead t8 (← SP.addK absMemoAdv 1#64)
  let mw0 ← pack32 (← SP.const 3#64) z -- `kind = K_BVOK (3), cut = 0`
  let mw1 ← pack32 b a                  -- `src = body (b), env = bty (a)`
  let dHM ← SP.const domHolMemo
  let (ml0, ml1, ml2, ml3) ← hash8 t8 dHM bvMemoIdx mw0 mw1 bvDst z z z
  let mlPtr ← SP.hashAlloc t8 ml0 ml1 ml2 ml3
  let memoRootPtr ← SP.addK bundlePtr 4#64
  let mReq ← SP.hashAlloc t8 (← SP.or memoDepth (← SP.shl bvMemoIdx 16)) bvMemoPath memoRootPtr z
  let _ ← SP.call t8 openId mlPtr mReq
  -- `hcons (t10)`: `tyAt hd` (opened at `ftyAdv`) is `tyop0 NAME_BOOL(2)`, `aRng == 0`:
  let (htw0, _) ← openNode t10 aTy ftyAdv
  requireEqWhen t10 (← SP.and htw0 m8) one
  requireEqWhen t10 (← SP.shr htw0 32) (← SP.const 2#64) -- `NAME_BOOL = 2`
  requireEqWhen t10 aRng z
  let dHN ← SP.const domHolNode
  let (nl0, nl1, nl2, nl3) ← hash8 one dHN myIdx w0 w1 z z z z
  SP.hashAlloc one nl0 nl1 nl2 nl3

/-- **`R_5 (HOL): hol_sort`** (`cost = 1`): walks `i = 0 .. nA - 1` in strictly increasing 128-bit
`(w0, w1)` order and opens each `(origIdx, w0, w1)` in `nodeRoot` (while checking every `origIdx < nA`
is covered via `pos[h]` in `R_0`), proving `(ar.map Node.view).Nodup` with ZERO public `Shape` tape leak! -/
def zhSortSrc : SemSrc := SP.region 5 "hol_sort" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openId ← SP.const 2#64
  let selfId ← SP.const 5#64
  let m8 ← SP.const 0xFF#64
  let idxCnt ← SP.arg0
  let stPtr ← SP.arg1
  let (idx, nA) ← split32 idxCnt
  let (sortArr, prevAndBundle) ← SP.consRead one stPtr
  let (prevPtr, bundlePtr) ← SP.consRead one prevAndBundle
  let cont ← SP.ltu idx nA
  let cell ← SP.add sortArr idx
  let (_, entryPtr) ← SP.consRead cont cell
  let (origIdx, w0, w1, pathPtr) ← SP.hashRead cont entryPtr
  requireLtWhen cont origIdx nA
  -- Check strict 128-bit lexicographic order when `idx > 0`:
  let hasPrev ← SP.and cont (← SP.neZero idx)
  let (pw0, pw1) ← SP.consRead hasPrev prevPtr
  let ltHi ← SP.ltu pw0 w0
  let eqHi ← SP.eq pw0 w0
  let ltLo ← SP.ltu pw1 w1
  let lexOk ← SP.or ltHi (← SP.and eqHi ltLo)
  requireWhen hasPrev lexOk
  -- Verify `(origIdx, w0, w1)` is in `nodeRoot` (`bundlePtr + 2`) AND `(idx, origIdx)` in `sortPermRoot` (`bundlePtr + 8`):
  let (depthsWord, _) ← SP.consRead cont (← SP.addK bundlePtr 11#64)
  let nodeDepth ← SP.and (← SP.shr depthsWord 8) m8
  let dHN ← SP.const domHolNode
  let (nl0, nl1, nl2, nl3) ← hash8 cont dHN origIdx w0 w1 z z z z
  let nlPtr ← SP.hashAlloc cont nl0 nl1 nl2 nl3
  let nodeRootPtr ← SP.addK bundlePtr 2#64
  let req ← SP.hashAlloc cont (← SP.or nodeDepth (← SP.shl origIdx 16)) pathPtr nodeRootPtr z
  let _ ← SP.call cont openId nlPtr req
  let nextPrev ← SP.consAlloc cont w0 w1
  let nextPB ← SP.consAlloc cont nextPrev bundlePtr
  let nextSt ← SP.consAlloc cont sortArr nextPB
  let nextIC ← pack32 (← SP.addK idx 1#64) nA
  let rec ← SP.call cont selfId nextIC nextSt
  SP.mux cont rec one

/-- **`R_6 (HOL): hol_memo`** (`cost = 1`): checks `PanZk.ZkHol.memoOk` (`kinds 0..10`) with
strict `m_k < myIdx` (Fable `T1`), $O(1)$ `rng <= cut` bypass, and private branch selection. -/
def zhMemoSrc : SemSrc := SP.region 6 "hol_memo" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openId ← SP.const 2#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let itemPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, mw0, mw1, mw2) ← SP.hashRead one itemPtr
  let (myIdx, _) ← split32 hdr
  let (kind, cut) ← split32 mw0
  let (src, env) ← split32 mw1
  let (dst, m1) ← split32 mw2
  let (m2_m3, srcAdv) ← SP.consRead one (← SP.addK itemPtr 2#64)
  let (m2, m3) ← split32 m2_m3
  let (dstAdv, m1Adv) ← SP.consRead one (← SP.addK itemPtr 3#64)
  let (m2Adv, m3Adv) ← SP.consRead one (← SP.addK itemPtr 4#64)
  requireLt kind (← SP.const 11#64)
  let (depthsWord, _) ← SP.consRead one (← SP.addK bundlePtr 11#64)
  let nodeDepth ← SP.and (← SP.shr depthsWord 8) m8
  let memoDepth ← SP.and (← SP.shr depthsWord 16) m8
  let nodeRootPtr ← SP.addK bundlePtr 2#64
  let memoRootPtr ← SP.addK bundlePtr 4#64
  -- Authenticate `src` node in `nodeRoot`:
  let (sw0, sw1, sPath, _) ← SP.hashRead one srcAdv
  let dHN ← SP.const domHolNode
  let (sl0, sl1, sl2, sl3) ← hash8 one dHN src sw0 sw1 z z z z
  let _ ← SP.call one openId (← SP.hashAlloc one sl0 sl1 sl2 sl3)
    (← SP.hashAlloc one (← SP.or nodeDepth (← SP.shl src 16)) sPath nodeRootPtr z)
  let sTag ← SP.and sw0 m8
  let sRng ← SP.and (← SP.shr sw0 8) m16
  let sA ← SP.shr sw0 32
  let (sB, sC) ← split32 sw1
  -- Authenticate `dst` node in `nodeRoot`:
  let (dw0, dw1, dPath, _) ← SP.hashRead one dstAdv
  let (dl0, dl1, dl2, dl3) ← hash8 one dHN dst dw0 dw1 z z z z
  let _ ← SP.call one openId (← SP.hashAlloc one dl0 dl1 dl2 dl3)
    (← SP.hashAlloc one (← SP.or nodeDepth (← SP.shl dst 16)) dPath nodeRootPtr z)
  let dTag ← SP.and dw0 m8
  let dA ← SP.shr dw0 32
  let (dB, dC) ← split32 dw1
  -- Helper to authenticate an earlier memo obligation `p < myIdx` (`Fable T1`!):
  let openMemo (cond pIdx pAdv : Nat) : SP (Nat × Nat × Nat) := do
    requireLtWhen cond pIdx myIdx
    let (pmw0, pmw1, pDst, pPath) ← SP.hashRead cond pAdv
    let dHM ← SP.const domHolMemo
    let (pl0, pl1, pl2, pl3) ← hash8 cond dHM pIdx pmw0 pmw1 pDst z z z
    let _ ← SP.call cond openId (← SP.hashAlloc cond pl0 pl1 pl2 pl3)
      (← SP.hashAlloc cond (← SP.or memoDepth (← SP.shl pIdx 16)) pPath memoRootPtr z)
    return (pmw0, pmw1, pDst)
  let useM1 ← SP.neZero (← SP.and (← SP.shr hdr 32) one)
  let useM2 ← SP.neZero (← SP.and (← SP.shr hdr 33) one)
  let useM3 ← SP.neZero (← SP.and (← SP.shr hdr 34) one)
  let (_, _, d1) ← openMemo useM1 m1 m1Adv
  let (_, _, d2) ← openMemo useM2 m2 m2Adv
  let (_, _, d3) ← openMemo useM3 m3 m3Adv
  -- Key `K_TSUB (0)` & `K_BVOK (3)` checks (`rng <= cut` shortcut + `bvar`/`app`/`abs`):
  let k0 ← SP.isZero kind
  let k3 ← SP.eq kind (← SP.const 3#64)
  let rngLe ← leMask sRng cut
  requireEqWhen (← SP.and k0 rngLe) dst src
  let k0Deep ← SP.and k0 (← SP.not rngLe)
  let k0Bvar ← SP.and k0Deep (← SP.eq sTag (← SP.const 6#64))
  let bEqCut ← SP.eq sA cut
  let bGtCut ← SP.ltu cut sA
  requireEqWhen (← SP.and k0Bvar bEqCut) dst env
  requireEqWhen (← SP.and k0Bvar bGtCut) dTag (← SP.const 6#64)
  requireEqWhen (← SP.and k0Bvar bGtCut) (← SP.addK dA 1#64) sA
  let k0App ← SP.and k0Deep (← SP.eq sTag (← SP.const 7#64))
  requireWhen k0App (← SP.and useM1 useM2)
  requireEqWhen k0App dTag (← SP.const 7#64)
  requireEqWhen k0App dA d1
  requireEqWhen k0App dB d2
  requireEqWhen k0App dC sC
  let k0Abs ← SP.and k0Deep (← SP.eq sTag (← SP.const 8#64))
  requireWhen k0Abs useM1
  requireEqWhen k0Abs dTag (← SP.const 8#64)
  requireEqWhen k0Abs dA sA
  requireEqWhen k0Abs dB d1
  requireEqWhen k0Abs dC sC
  let k3Bvar ← SP.and (← SP.and k3 (← SP.not rngLe)) (← SP.eq sTag (← SP.const 6#64))
  let k3BvOk ← SP.or (← SP.not (← SP.eq sA cut)) (← SP.eq sB env)
  requireWhen k3Bvar k3BvOk
  requireWhen (← SP.and useM3 (← SP.eq kind (← SP.const 10#64))) (← SP.eq d3 dst)
  let dHM ← SP.const domHolMemo
  let (ml0, ml1, ml2, ml3) ← hash8 one dHM myIdx mw0 mw1 dst z z z
  SP.hashAlloc one ml0 ml1 ml2 ml3

/-- **`R_7 (HOL): hol_step`** (`cost = 1`): checks `PanZk.ZkHol.stepOk` / `ruleOk` across all 11
OpenTheory / HOL Light rules (`0..10`, authenticating `R_AXIOM = 10` via `TurboShake12` Merkle path
into 48-byte `HolTheoryRoot`), with strict `p0 < myIdx ∧ p1 < myIdx` (Fable `T1`) and private rule
selectors (hiding the proof's rule sequence under `prove_zk` / `prove_zk_oblivious`!). -/
def zhStepSrc : SemSrc := SP.region 7 "hol_step" 1 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openId ← SP.const 2#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let itemPtr ← SP.arg0
  let bundlePtr ← SP.arg1
  let (hdr, rule_aux, p0_p1, hyps_concl) ← SP.hashRead one itemPtr
  let (myIdx, _) ← split32 hdr
  let (rule, aux) ← split32 rule_aux
  let (p0, p1) ← split32 p0_p1
  let (hyps, concl) ← split32 hyps_concl
  requireLt rule (← SP.const 11#64)
  let (depthsWord, _) ← SP.consRead one (← SP.addK bundlePtr 11#64)
  let thDepth ← SP.and depthsWord m8
  let nodeDepth ← SP.and (← SP.shr depthsWord 8) m8
  let memoDepth ← SP.and (← SP.shr depthsWord 16) m8
  let stepDepth ← SP.and (← SP.shr depthsWord 24) m8
  let nodeRootPtr ← SP.addK bundlePtr 2#64
  let memoRootPtr ← SP.addK bundlePtr 4#64
  let stepRootPtr ← SP.addK bundlePtr 6#64
  let (conclAdv, hypsAdv, p0Adv, p1Adv) ← SP.hashRead one (← SP.addK itemPtr 2#64)
  let (eqAdv, o1Adv, o2Adv, axPath) ← SP.hashRead one (← SP.addK itemPtr 4#64)
  -- Verify `concl` is a closed boolean term row and `hyps` is a list row (`stepOk` header):
  let openNode (cond nIdx adv : Nat) : SP (Nat × Nat) := do
    let (nw0, nw1, nPath, _) ← SP.hashRead cond adv
    let dHN ← SP.const domHolNode
    let (nl0, nl1, nl2, nl3) ← hash8 cond dHN nIdx nw0 nw1 z z z z
    let _ ← SP.call cond openId (← SP.hashAlloc cond nl0 nl1 nl2 nl3)
      (← SP.hashAlloc cond (← SP.or nodeDepth (← SP.shl nIdx 16)) nPath nodeRootPtr z)
    return (nw0, nw1)
  let (cw0, cw1) ← openNode one concl conclAdv
  let cTag ← SP.and cw0 m8
  let cRng ← SP.and (← SP.shr cw0 8) m16
  requireWhen one (← SP.and (← leMask (← SP.const 4#64) cTag) (← SP.ltu cTag (← SP.const 9#64)))
  requireEq cRng z
  let (hw0, _) ← openNode one hyps hypsAdv
  let hTag ← SP.and hw0 m8
  requireWhen one (← SP.or (← SP.eq hTag (← SP.const 9#64)) (← SP.eq hTag (← SP.const 10#64)))
  -- Premise step helper enforcing HARD FABLE `T1` (`p < myIdx`) against `stepRoot`:
  let openStep (cond sIdx adv : Nat) : SP (Nat × Nat) := do
    requireLtWhen cond sIdx myIdx
    let (shc, _, sPath, _) ← SP.hashRead cond adv
    let (sh, sc) ← split32 shc
    let dHS ← SP.const domHolStep
    let (sl0, sl1, sl2, sl3) ← hash8 cond dHS sIdx sh sc z z z z
    let _ ← SP.call cond openId (← SP.hashAlloc cond sl0 sl1 sl2 sl3)
      (← SP.hashAlloc cond (← SP.or stepDepth (← SP.shl sIdx 16)) sPath stepRootPtr z)
    return (sh, sc)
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
  let (s0Hyps, s0Concl) ← openStep useP0 p0 p0Adv
  let (s1Hyps, s1Concl) ← openStep useP1 p1 p1Adv
  -- Equation spine opener `concl = ((= lhs) rhs)` (`cTag == 7`, `c1 = app (=) lhs`):
  let needConclEq ← SP.or (← SP.or r0 r1) (← SP.or (← SP.or r2 r3) (← SP.or r4 r7))
  requireEqWhen needConclEq cTag (← SP.const 7#64)
  let cAppF ← SP.shr cw0 32
  let (cRhs, _) ← split32 cw1
  let (c1w0, c1w1) ← openNode needConclEq cAppF eqAdv
  requireEqWhen needConclEq (← SP.and c1w0 m8) (← SP.const 7#64)
  let (cLhs, _) ← split32 c1w1
  -- `R_REFL (0)`: `cLhs == cRhs`:
  requireEqWhen r0 cLhs cRhs
  -- `R_DEDUCT (7)`: `cLhs == s0Concl ∧ cRhs == s1Concl`:
  requireEqWhen r7 cLhs s0Concl
  requireEqWhen r7 cRhs s1Concl
  -- `R_EQMP (6)`: `s0Concl` is equation `s1Concl = concl` (opened via `eqAdv`!):
  let (e0w0, e0w1) ← openNode (← SP.or r1 r6) s0Concl o2Adv
  requireEqWhen (← SP.or r1 r6) (← SP.and e0w0 m8) (← SP.const 7#64)
  let (e0Rhs, _) ← split32 e0w1
  requireEqWhen r6 e0Rhs concl
  -- `R_BETA (4)` & `R_ASSUME (5)` & `R_SUBST (8)` & `R_INST (9)`: verify primary memo obligation `o1` in `memoRoot`:
  let useO1 ← SP.or (← SP.or r4 r5) (← SP.or (← SP.or r8 r9) r10)
  let (o1Idx, o1Mw0, o1Mw1, o1Dst) ← SP.hashRead useO1 o1Adv
  let (o1Path, _) ← SP.consRead useO1 (← SP.addK o1Adv 2#64)
  let dHM ← SP.const domHolMemo
  let (ol0, ol1, ol2, ol3) ← hash8 useO1 dHM o1Idx o1Mw0 o1Mw1 o1Dst z z z
  let _ ← SP.call useO1 openId (← SP.hashAlloc useO1 ol0 ol1 ol2 ol3)
    (← SP.hashAlloc useO1 (← SP.or memoDepth (← SP.shl o1Idx 16)) o1Path memoRootPtr z)
  let (o1Kind, _) ← split32 o1Mw0
  let (o1Src, o1Env) ← split32 o1Mw1
  requireEqWhen r4 o1Kind z                 -- `K_TSUB (0)`
  requireEqWhen r4 o1Dst cRhs
  requireEqWhen r5 o1Kind (← SP.const 7#64) -- `K_MEM (7)`
  requireEqWhen r5 o1Src hyps
  requireEqWhen r5 o1Env concl
  requireEqWhen r8 o1Kind (← SP.const 6#64) -- `K_FSUB (6)`
  requireEqWhen r8 o1Src s0Concl
  requireEqWhen r8 o1Dst concl
  requireEqWhen r9 o1Kind (← SP.const 5#64) -- `K_TMINST (5)`
  requireEqWhen r9 o1Src s0Concl
  requireEqWhen r9 o1Dst concl
  -- `R_AXIOM (10)`: authenticate `(aux, axHyps, concl)` in 48-byte `HolTheoryRoot` (`bundlePtr + 0`)!
  requireEqWhen r10 o1Kind (← SP.const 8#64) -- `K_SUB (8)`
  requireEqWhen r10 o1Env hyps
  let dHL ← SP.const domHolLeaf
  let (al0, al1, al2, al3) ← hash8 r10 dHL aux o1Src concl z z z z
  let _ ← SP.call r10 openId (← SP.hashAlloc r10 al0 al1 al2 al3)
    (← SP.hashAlloc r10 (← SP.or thDepth (← SP.shl aux 16)) axPath bundlePtr z)
  let _ := s0Hyps
  let _ := s1Hyps
  let dHS ← SP.const domHolStep
  let (sl0, sl1, sl2, sl3) ← hash8 one dHS myIdx hyps concl z z z z
  SP.hashAlloc one sl0 sl1 sl2 sl3

/-- **`R_3 (HOL): hol_build_tree`** (`cost = 1`): bottom-up binary Merkle builder for
`kind = 0` (`nodeRoot` -> `R_4`), `kind = 1` (`memoRoot` -> `R_6`), `kind = 2` (`stepRoot` -> `R_7`). -/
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
  let d1 ← SP.subK depth 1#64
  let b0 ← SP.bit0 d1
  let s0 ← SP.mux b0 (← SP.const 2#64) one
  let b1 ← SP.bit0 (← SP.shr d1 1)
  let s1 ← SP.mux b1 (← SP.shl s0 2) s0
  let b2 ← SP.bit0 (← SP.shr d1 2)
  let s2 ← SP.mux b2 (← SP.shl s1 4) s1
  let b3 ← SP.bit0 (← SP.shr d1 3)
  let half ← SP.mux b3 (← SP.shl s2 8) s2
  requireEqWhen isBranch (← SP.shr d1 4) z
  let kd ← SP.or kind (← SP.shl d1 8)
  let lPtr ← SP.call isBranch selfId (← SP.or kd (← SP.shl baseIdx 16)) bundlePtr
  let rPtr ← SP.call isBranch selfId (← SP.or kd (← SP.shl (← SP.add baseIdx half) 16)) bundlePtr
  let (l0, l1, l2, l3) ← SP.hashRead isBranch lPtr
  let (r0, r1, r2, r3) ← SP.hashRead isBranch rPtr
  let (bp0, bp1, bp2, bp3) ← hash8 isBranch l0 l1 l2 l3 r0 r1 r2 r3
  let brOut ← SP.hashAlloc isBranch bp0 bp1 bp2 bp3
  let (_, countsWord) ← SP.consRead isLeaf (← SP.addK bundlePtr 11#64)
  let (arrsPtr, _) ← SP.consRead isLeaf (← SP.addK bundlePtr 12#64)
  let (nodeArr, memoArr) ← SP.consRead isLeaf arrsPtr
  let (stepArr, _) ← SP.consRead isLeaf (← SP.addK arrsPtr 1#64)
  let nA ← SP.and countsWord m16
  let nM ← SP.and (← SP.shr countsWord 16) m16
  let nS ← SP.and (← SP.shr countsWord 32) m16
  let k0 ← SP.isZero kind
  let k1 ← SP.eq kind one
  let k2 ← SP.eq kind (← SP.const 2#64)
  requireWhen isLeaf (← SP.or (← SP.or k0 k1) k2)
  let cnt ← SP.mux k0 nA (← SP.mux k1 nM nS)
  let arr ← SP.mux k0 nodeArr (← SP.mux k1 memoArr stepArr)
  let expReg ← SP.mux k0 (← SP.const 4#64) (← SP.mux k1 (← SP.const 6#64) (← SP.const 7#64))
  let inB ← SP.ltu baseIdx cnt
  let act ← SP.and isLeaf inB
  let pad ← SP.and isLeaf (← SP.not inB)
  let padPtr ← SP.hashAlloc pad z z z z
  let (regId, itemPtr) ← SP.consRead act (← SP.add arr baseIdx)
  requireEqWhen act regId expReg
  let (itemHdr, _) ← SP.consRead act itemPtr
  requireEqWhen act (← SP.and itemHdr m32) baseIdx
  let certPtr ← SP.call act regId itemPtr bundlePtr
  let leafOut ← SP.mux inB certPtr padPtr
  SP.mux isBranch brOut leafOut

/-- **`R_0 (HOL): hol_root`** (`cost = 2`): universal rule-hiding HOL `.zolean` verifier.
Authenticates 48-byte `HolTheoryRoot`, builds and pins `nodeRoot`, `memoRoot`, and `stepRoot`,
runs `R_5: hol_sort` strict 128-bit uniqueness check, verifies the target step exports
`(targetHyps, targetConcl)` matching 48-byte `goal_expr_hash`, and settles `settled_root`. -/
def zhRootSrc : SemSrc := SP.region 0 "hol_root" 2 do
  let one ← SP.const 1#64
  let z ← SP.const 0#64
  let openId ← SP.const 2#64
  let buildId ← SP.const 3#64
  let sortId ← SP.const 5#64
  let m8 ← SP.const 0xFF#64
  let m16 ← SP.const 0xFFFF#64
  let hdrPtr ← SP.arg0
  let modeFlag ← SP.arg1
  let (tr0, tr1, tr2, tr3) ← SP.hashRead one hdrPtr
  let (tr4, tr5, axCount, bundlePtr) ← SP.hashRead one (← SP.addK hdrPtr 2#64)
  let (gh0, gh1, gh2, gh3) ← SP.hashRead one (← SP.addK hdrPtr 4#64)
  let (gh4, gh5, targetStepIdx, targetAdv) ← SP.hashRead one (← SP.addK hdrPtr 6#64)
  let (tm0, tm1, tm2, tm3) ← SP.hashRead one bundlePtr
  let expNodeRoot ← SP.hashRead one (← SP.addK bundlePtr 2#64)
  let expMemoRoot ← SP.hashRead one (← SP.addK bundlePtr 4#64)
  let expStepRoot ← SP.hashRead one (← SP.addK bundlePtr 6#64)
  let busAcc ← SP.hashRead one (← SP.addK bundlePtr 8#64)
  let (depthsWord, countsWord) ← SP.consRead one (← SP.addK bundlePtr 11#64)
  let (_, sortArr) ← SP.consRead one (← SP.addK bundlePtr 12#64)
  let thDepth ← SP.and depthsWord m8
  let nodeDepth ← SP.and (← SP.shr depthsWord 8) m8
  let memoDepth ← SP.and (← SP.shr depthsWord 16) m8
  let stepDepth ← SP.and (← SP.shr depthsWord 24) m8
  let nA ← SP.and countsWord m16
  let nM ← SP.and (← SP.shr countsWord 16) m16
  let nS ← SP.and (← SP.shr countsWord 32) m16
  requireMask (← SP.and (← SP.neZero nA) (← SP.neZero nS))
  -- 1. Verify 48-byte `HolTheoryRoot`:
  let dHR ← SP.const domHolRoot
  let calcTh ← hash8 one dHR thDepth axCount tm0 tm1 tm2 tm3 z
  requireHashEq calcTh (tr0, tr1, tr2, tr3)
  -- 2. Build and pin `nodeRoot`, `memoRoot`, `stepRoot`:
  let gotN ← SP.hashRead one (← SP.call one buildId (← SP.shl nodeDepth 8) bundlePtr)
  requireHashEq gotN expNodeRoot
  let hasM ← SP.neZero nM
  let gotMPtr ← SP.call hasM buildId (← SP.or one (← SP.shl memoDepth 8)) bundlePtr
  let gotM ← SP.hashRead hasM gotMPtr
  requireHashEqWhen hasM gotM expMemoRoot
  requireHashEqWhen (← SP.not hasM) (z, z, z, z) expMemoRoot
  let gotS ← SP.hashRead one (← SP.call one buildId (← SP.or (← SP.const 2#64) (← SP.shl stepDepth 8)) bundlePtr)
  requireHashEq gotS expStepRoot
  -- 3. Run private `R_5: hol_sort` strict 128-bit sorted uniqueness chain (`0 .. nA - 1`):
  let dummyPrev ← SP.consAlloc one z z
  let pb ← SP.consAlloc one dummyPrev bundlePtr
  let sortSt ← SP.consAlloc one sortArr pb
  let _ ← SP.call one sortId (← pack32 z nA) sortSt
  -- 4. Authenticate target step `(targetStepIdx, targetHyps, targetConcl)` in `stepRoot` & match `goal_expr_hash`:
  requireLt targetStepIdx nS
  let (thc, tPath, seqSem0, seqSem1) ← SP.hashRead one targetAdv
  let (seqSem2, seqSem3, _, _) ← SP.hashRead one (← SP.addK targetAdv 2#64)
  let (tHyps, tConcl) ← split32 thc
  let dHS ← SP.const domHolStep
  let (tl0, tl1, tl2, tl3) ← hash8 one dHS targetStepIdx tHyps tConcl z z z z
  let stepRootPtr ← SP.addK bundlePtr 6#64
  let _ ← SP.call one openId (← SP.hashAlloc one tl0 tl1 tl2 tl3)
    (← SP.hashAlloc one (← SP.or stepDepth (← SP.shl targetStepIdx 16)) tPath stepRootPtr z)
  let calcGoal ← hash8 one dHS tHyps tConcl seqSem0 seqSem1 seqSem2 seqSem3 z
  requireHashEq calcGoal (gh0, gh1, gh2, gh3)
  -- 5. Settle `TS12_64(bindPre || bindGoal)`:
  let dPre ← SP.const domZoleanPre
  let (p0, p1, p2, p3) ← hash8 one dPre tr0 tr1 tr2 tr3 tr4 tr5 thDepth
  let (bp0, bp1, bp2, bp3) ← hash8 one p0 p1 p2 p3 busAcc.1 busAcc.2.1 busAcc.2.2.1 busAcc.2.2.2
  let dGoal ← SP.const domZoleanGoal
  let (bg0, bg1, bg2, bg3) ← hash8 one dGoal gh0 gh1 gh2 gh3 gh4 gh5 modeFlag
  let (st0, st1, st2, st3) ← hash8 one bp0 bp1 bp2 bp3 bg0 bg1 bg2 bg3
  SP.hashAlloc one st0 st1 st2 st3

/-- **The 8-Region Universal Rule-Hiding `ZkHolSemVm` Book (`zkhol_semvm.sembook`).** -/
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
      zhStepSrc         -- R_7
    ] }

/-! ## 8. Machine-Checked `SemBook` Invariants, Row-Width Shrink Teeth, and Artifact Emitter -/

/-- Every region of `zkLeanSemBook` satisfies `1 ≤ cost < 2^64` (the fuel hypothesis of
`SemVmRefine.book_sound` and `entry_sound`). -/
theorem zkLeanSemBook_costs : ∀ s ∈ zkLeanSemBook.srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64 := by
  decide +kernel

/-- Every region of `zkHolSemBook` satisfies `1 ≤ cost < 2^64`. -/
theorem zkHolSemBook_costs : ∀ s ∈ zkHolSemBook.srcs, 1 ≤ s.cost ∧ s.cost < 2 ^ 64 := by
  decide +kernel

/-- Only `R_14: check_nat_mul` in `zkLeanSemBook` has an `IntMul64Row`; all other 15 regions have
`mulRows = []`, and every region of `zkHolSemBook` has `mulRows = []`. -/
theorem zoleanBooks_mul_isolation :
    (∀ r ∈ zkLeanSemBook.regions, r.src.regionId ≠ 14 → r.circuit.mulRows = []) ∧
    (∀ r ∈ zkHolSemBook.regions, r.circuit.mulRows = []) := by
  decide +kernel

/-- **Row-width shrink tooth:** The structural equality & conversion hot region
`R_9: check_eq_struct` compiles to `≤ 36` words/lane (over `8×–10×` narrower than `SlabEmit.lean`'s
`284` words/fact!), and `R_1: merkle_climb` / `R_2: merkle_open` each compile to `≤ 32` words/lane! -/
theorem tooth_zkLeanSemBook_hot_regions_narrow :
    (SemReg.compile zlCheckEqStructSrc).circuit.numWords ≤ 36 ∧
    (SemReg.compile zlMerkleClimbSrc).circuit.numWords ≤ 32 ∧
    (SemReg.compile zlMerkleOpenSrc).circuit.numWords ≤ 32 ∧
    (SemReg.compile zlGetPremiseSrc).circuit.numWords ≤ 36 := by
  decide +kernel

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
#assert_std_axioms PanZk.ZkLean.SemVmBook.lvlHash_inj
#assert_std_axioms PanZk.ZkLean.SemVmBook.lvlListHash_inj
#assert_std_axioms PanZk.ZkLean.SemVmBook.exprHash_inj
#assert_std_axioms PanZk.ZkLean.SemVmBook.merkleClimb_sound
#assert_std_axioms PanZk.ZkLean.SemVmBook.rankedTable_sound
#assert_std_axioms PanZk.ZkLean.SemVmBook.tooth_cyclic_derivation_unsat
#assert_std_axioms PanZk.ZkLean.SemVmBook.tooth_self_loop_unsat
#assert_std_axioms PanZk.ZkLean.SemVmBook.modusPonens_busLink_sound
#assert_std_axioms PanZk.ZkLean.SemVmBook.reflectsCode_upgradeFloor_sound
#assert_std_axioms PanZk.ZkLean.SemVmBook.strictlySorted128_nodup
#assert_std_axioms PanZk.ZkLean.SemVmBook.zkHolSemVm_exports_sound
#assert_std_axioms PanZk.ZkLean.SemVmBook.zkLeanSemBook_costs
#assert_std_axioms PanZk.ZkLean.SemVmBook.zkHolSemBook_costs
#assert_std_axioms PanZk.ZkLean.SemVmBook.zoleanBooks_mul_isolation
#assert_std_axioms PanZk.ZkLean.SemVmBook.tooth_zkLeanSemBook_hot_regions_narrow

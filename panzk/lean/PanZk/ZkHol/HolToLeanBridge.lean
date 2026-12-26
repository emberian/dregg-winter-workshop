import PanZk.ZkHol.HolToLean
import PanZk.ZkLean.ZkHolBookSound
import PanZk.ZkHol.HolBase
import PanZk.ZkHol.HolBaseSound
import PanZk.ZkLean.CertScaffolding
import PanZk.ZkLean.ZkLeanEnv
import Dsig.Tooth

/-!
# An accepted run of the HOL book proves the Lean translation of its sequent

`zkHolRun_to_lean`: a run of `zkHolSemBook` accepted for a sequent `(hyps, concl)` over a theory `axs` gives a
derivation (`zkHolRootContract_implies_deriv`), and `HolToLean.deriv_to_lean_seq` turns the derivation into a proof
term of `trSeq K V hyps concl` in the kernel of `PanZk.ZkLean`. The theory's axioms have to hold under the
valuations of the class `C`; without axioms nothing is asked (`zkHolRun_to_lean_pure`). The other outcomes are a
collision among the blocks hashed by the run and the statement, or a preimage of an empty leaf.

`zkHolRun_admits` is how a receiver uses it. Having accepted a HOL certificate for a sequent it knows, it computes
`trSeq K V hyps concl` and declares a theorem constant of that type. The type is a closed proposition with a proof in the
environment before the declaration. With a fresh name and an environment passing `reductionOk`,
`checkDecl` accepts its declaration certificate and the new constant proves it. Certificates of the CIC book over the new environment are ordinary closed ones
(`zkLeanSemBook_regions_sound`). `panzk_zkvm::zolean::hol_to_lean` is this receiver, with a translation
of its own in place of `trSeq`; `HolToLeanCases` writes the sequents on which its test compares the two.
-/

namespace PanZk.ZkHol.HolToLeanBridge

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol
open PanZk.ZkHol.HolToLean
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook
open PanZk.ZkLean.SemVmBookSound
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP (Heap)

set_option autoImplicit false

/-- The header of an accepted HOL run is stated for a theory, a sequent and its hash, and the run is closed. -/
structure HolStatement (H : Sponge64) (mem : Heap) (hdr : BitVec 64) (tb : Tables) (tablesDigest : Digest48)
    {d : Nat} (tree : MerkleTree H d) (axs : List (List Term × Term)) (hyps : List Term) (concl : Term)
    (seqHash : Digest48) : Prop where
  tables : HolTablesWf tb
  depth : d < 30
  built : buildHolTheoryTree H tb d axs = some tree
  closed : (mem ((readHash4 mem (hdr + 2#64)).2.2.2 + 10#64)).1 = 0#64
  theory :
    let (tr0, tr1, tr2, tr3) := readHash4 mem hdr
    let (tr4, tr5, _, _) := readHash4 mem (hdr + 2#64)
    ({ lo := (tr0, tr1, tr2, tr3), w4 := tr4, w5 := tr5 } : Digest48) =
      holTheoryRootHash48 H tb tablesDigest d tree.root
  sequent : holSequentHash48? H tb hyps concl = some seqHash
  goal :
    let (gh0, gh1, gh2, gh3) := readHash4 mem (hdr + 4#64)
    let (gh4, gh5, _, _) := readHash4 mem (hdr + 6#64)
    ({ lo := (gh0, gh1, gh2, gh3), w4 := gh4, w5 := gh5 } : Digest48) = seqHash

section
variable {H : Sponge64} {trace : List Block64} {mem : Heap} {hdr mode ret : BitVec 64} {tb : Tables}
  {tablesDigest : Digest48} {d : Nat} {tree : MerkleTree H d} {axs : List (List Term × Term)} {hyps : List Term}
  {concl : Term} {seqHash : Digest48}

/-- An accepted run gives a derivation. -/
theorem HolStatement.deriv (hS : HolStatement H mem hdr tb tablesDigest tree axs hyps concl seqHash)
    (hRun : ZkHolRootContract H (· ∈ trace) mem hdr mode ret) :
    CollisionAmong H (fun b => b ∈ trace ∨ b ∈ holStatementBlocks H tb tablesDigest tree axs hyps concl) ∨
      HolEmptyLeafPreimageAmong H (· ∈ trace) ∨ Deriv axs hyps concl := by
  have hGoal :
      let (gh0, gh1, gh2, gh3) := readHash4 mem (hdr + 4#64)
      let (gh4, gh5, _, _) := readHash4 mem (hdr + 6#64)
      holSequentHash48? H tb hyps concl =
        some { lo := (gh0, gh1, gh2, gh3), w4 := gh4, w5 := gh5 } := by
    have hg := hS.goal
    dsimp only at hg ⊢
    rw [hg, hS.sequent]
  rcases zkHolRootContract_implies_deriv H (· ∈ trace) mem hdr mode ret hRun tb hS.tables tablesDigest d hS.depth
    tree axs (buildHolTheoryTree_commits hS.built) hyps concl hS.closed hS.theory hGoal with h | h | ⟨_, _, _, _, _, _, h, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **An accepted HOL run has a Lean proof term**, over any theory whose axioms hold under the valuations of `C`. -/
theorem zkHolRun_to_lean (hS : HolStatement H mem hdr tb tablesDigest tree axs hyps concl seqHash)
    (hRun : ZkHolRootContract H (· ∈ trace) mem hdr mode ret) {K : Kit} {T : TCtx} (hK : K.Ok T) (C : VClass K T)
    (hax : ∀ V b Γ, C.mem V b Γ → ∀ hs c, (hs, c) ∈ axs → SeqInh K T V Γ hs c) {V : Val} {b : Nat} {Γ : LCtx}
    (hV : C.mem V b Γ) :
    CollisionAmong H (fun b => b ∈ trace ∨ b ∈ holStatementBlocks H tb tablesDigest tree axs hyps concl) ∨
      HolEmptyLeafPreimageAmong H (· ∈ trace) ∨ ∃ p, HasType T Γ p (trSeq K V hyps concl) :=
  (hS.deriv hRun).imp_right (Or.imp_right fun h => deriv_to_lean_seq hK C hax h hV)

/-- **A pure HOL theorem accepted by the HOL book is a theorem of the Lean kernel**, in the environment of the
six statements about `Eq`. -/
theorem zkHolRun_to_lean_pure {tree : MerkleTree H d}
    (hS : HolStatement H mem hdr tb tablesDigest tree [] hyps concl seqHash)
    (hRun : ZkHolRootContract H (· ∈ trace) mem hdr mode ret) :
    CollisionAmong H (fun b => b ∈ trace ∨ b ∈ holStatementBlocks H tb tablesDigest tree [] hyps concl) ∨
      HolEmptyLeafPreimageAmong H (· ∈ trace) ∨
      ∃ p, HasType ⟨eqEnv, []⟩ [] p (trSeq (constKit 1 2 3 4 5 6) Carriers.props.val hyps concl) :=
  (hS.deriv hRun).imp_right (Or.imp_right pure_hol_in_lean)

/-- `env` with the theorem `n : ty`, proved by `p`. -/
def addTheorem (env : Env) (n : Nat) (ty p : Expr) : Env :=
  { env with consts := ⟨n, [], ty, .thm p⟩ :: env.consts }

/-! ## From a typing derivation to a declaration certificate

A definition or recursor can introduce a term by reduction. An arbitrary extension of
the HOL base could have dangling names or variables in those bodies. The following
finite check is on the receiver's environment, independently of the sequent and proof.
Opaque theorem bodies never unfold. -/

def bodyOk (env : Env) (ci : ConstInfo) : Bool :=
  let ok := fun e : Expr => closedTerm e && e.consts.all env.contains
  ok ci.type && match ci.kind with
  | .defn v => ok v
  | .recursor r => r.rules.all fun rule => ok rule.rhs
  | _ => true

def reductionOk (env : Env) : Bool :=
  env.consts.all (bodyOk env) && match env.natIds with
    | some (n, z, s) => env.contains n && (env.contains z && env.contains s)
    | none => true

/-- The concrete base passes the receiver's environment check. -/
theorem base_reductionOk : reductionOk HolBaseEnv.baseEnv = true := by decide +kernel

namespace Admission

/-- Bound variables refer to one of the enclosing binders, free variables to a local
declaration and constants (including projection names) to the environment. -/
def Scoped (E : Env) (I : Nat → Prop) : Nat → Expr → Prop
  | k, .bvar i => i < k
  | _, .fvar x => I x
  | _, .sort _ | _, .lit _ => True
  | _, .const c _ => E.contains c = true
  | k, .app f a => Scoped E I k f ∧ Scoped E I k a
  | k, .lam A b | k, .forallE A b => Scoped E I k A ∧ Scoped E I (k + 1) b
  | k, .letE A v b => Scoped E I k A ∧ Scoped E I k v ∧ Scoped E I (k + 1) b
  | k, .proj s _ e => E.contains s = true ∧ Scoped E I k e

variable {E : Env} {I J : Nat → Prop}

theorem scoped_iff (e : Expr) (k : Nat) :
    Scoped E (fun _ => False) k e ↔
      e.bvarRange ≤ k ∧ e.hasFVar = false ∧ e.consts.all E.contains = true := by
  induction e generalizing k <;>
    simp [Scoped, Expr.bvarRange, Expr.hasFVar, Expr.consts, *, Nat.sub_le_iff_le_add, Nat.max_le,
      Nat.succ_le_iff, and_assoc, and_left_comm, and_comm]

theorem scoped_closed (e : Expr) :
    Scoped E (fun _ => False) 0 e ↔ closedTerm e = true ∧ e.consts.all E.contains = true := by
  simp [scoped_iff, closedTerm, and_assoc]

theorem Scoped.mono (h : ∀ x, I x → J x) : ∀ {e : Expr} {k m : Nat}, k ≤ m → Scoped E I k e → Scoped E J m e
  | .bvar _, _, _, hk, he => Nat.lt_of_lt_of_le he hk
  | .fvar _, _, _, _, he => h _ he
  | .sort _, _, _, _, he | .const _ _, _, _, _, he | .lit _, _, _, _, he => he
  | .app _ _, _, _, hk, he => ⟨he.1.mono h hk, he.2.mono h hk⟩
  | .lam _ _, _, _, hk, he | .forallE _ _, _, _, hk, he => ⟨he.1.mono h hk, he.2.mono h (Nat.succ_le_succ hk)⟩
  | .letE _ _ _, _, _, hk, he => ⟨he.1.mono h hk, he.2.1.mono h hk, he.2.2.mono h (Nat.succ_le_succ hk)⟩
  | .proj _ _ _, _, _, hk, he => ⟨he.1, he.2.mono h hk⟩

theorem Scoped.lift_eq : ∀ {e : Expr} {k : Nat} (d : Nat), Scoped E I k e → Expr.liftLoose k d e = e
  | .bvar i, k, _, h => by rw [Expr.liftLoose, ite_eq_left (show i < k from h)]
  | .fvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app _ _, _, d, h | .lam _ _, _, d, h | .forallE _ _, _, d, h => by
    simp only [Expr.liftLoose, h.1.lift_eq d, h.2.lift_eq d]
  | .letE _ _ _, _, d, h => by simp only [Expr.liftLoose, h.1.lift_eq d, h.2.1.lift_eq d, h.2.2.lift_eq d]
  | .proj _ _ _, _, d, h => by simp only [Expr.liftLoose, h.2.lift_eq d]

theorem Scoped.inst {v : Expr} (hv : Scoped E I 0 v) : ∀ {e : Expr} {k : Nat}, Scoped E I (k + 1) e →
    Scoped E I k (Expr.instAt k v e)
  | .bvar i, k, h => by
    have hi : i < k + 1 := h
    simp only [Expr.instAt]
    split
    · assumption
    · split
      · rw [hv.lift_eq]; exact hv.mono (fun _ h => h) (Nat.zero_le k)
      · omega
  | .fvar _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app _ _, _, h | .lam _ _, _, h | .forallE _ _, _, h => ⟨Scoped.inst hv h.1, Scoped.inst hv h.2⟩
  | .letE _ _ _, _, h => ⟨Scoped.inst hv h.1, Scoped.inst hv h.2.1, Scoped.inst hv h.2.2⟩
  | .proj _ _ _, _, h => ⟨h.1, Scoped.inst hv h.2⟩

theorem Scoped.abs {x : Nat} : ∀ {e : Expr} {k : Nat}, Scoped E (fun y => y = x ∨ I y) k e →
    Scoped E I (k + 1) (Expr.abstractAt x k e)
  | .bvar _, _, h => Nat.lt_succ_of_lt h
  | .fvar _, k, h => by
    simp only [Expr.abstractAt]
    split
    · exact Nat.lt_succ_self k
    · rename_i ne; exact h.resolve_left ne
  | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app _ _, _, h | .lam _ _, _, h | .forallE _ _, _, h => ⟨h.1.abs, h.2.abs⟩
  | .letE _ _ _, _, h => ⟨h.1.abs, h.2.1.abs, h.2.2.abs⟩
  | .proj _ _ _, _, h => ⟨h.1, h.2.abs⟩

theorem Scoped.levels (ps : List Nat) (us : List Level) : ∀ {e : Expr} {k : Nat},
    Scoped E I k e → Scoped E I k (e.instLevels ps us)
  | .bvar _, _, h | .fvar _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app _ _, _, h | .lam _ _, _, h | .forallE _ _, _, h => ⟨h.1.levels ps us, h.2.levels ps us⟩
  | .letE _ _ _, _, h => ⟨h.1.levels ps us, h.2.1.levels ps us, h.2.2.levels ps us⟩
  | .proj _ _ _, _, h => ⟨h.1, h.2.levels ps us⟩

theorem scoped_apps : ∀ {as : List Expr} {f : Expr},
    Scoped E I 0 (Expr.mkApps f as) ↔ Scoped E I 0 f ∧ ∀ a ∈ as, Scoped E I 0 a
  | [], _ => by simp [Expr.mkApps]
  | a :: as, f => by
    rw [Expr.mkApps, scoped_apps]
    simp [Scoped, and_assoc]

structure Locals (E : Env) (I : Nat → Prop) (Γ : LCtx) : Prop where
  vars : ∀ d ∈ Γ, I d.id ∧ Scoped E I 0 d.ty
  lets : ∀ x A v, LDecl.ldecl x A v ∈ Γ → Scoped E I 0 v

variable {Γ : LCtx}

theorem Locals.push {d : LDecl} (hs : Locals E I Γ) (ty : Scoped E I 0 d.ty) (ok : ∀ x A v, d = .ldecl x A v → Scoped E I 0 v) :
    Locals E (fun y => y = d.id ∨ I y) (d :: Γ) := by
  constructor
  · intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨.inl rfl, ty.mono (fun _ => Or.inr) (Nat.le_refl _)⟩
    · exact ⟨.inr (hs.vars _ ha).1, (hs.vars _ ha).2.mono (fun _ => Or.inr) (Nat.le_refl _)⟩
  · intro x A v hv
    apply Scoped.mono (I := I) (fun _ => Or.inr) (Nat.le_refl 0)
    rcases List.mem_cons.1 hv with e | m
    · exact ok x A v e.symm
    · exact hs.lets x A v m

theorem Locals.decl {x : Nat} {A : Expr} (hs : Locals E I Γ) (ty : Scoped E I 0 A) :
    Locals E (fun y => y = x ∨ I y) (.cdecl x A :: Γ) :=
  hs.push (d := .cdecl x A) ty fun _ _ _ h => nomatch h

theorem Locals.define {x : Nat} {A v : Expr} (hs : Locals E I Γ) (ty : Scoped E I 0 A) (val : Scoped E I 0 v) :
    Locals E (fun y => y = x ∨ I y) (.ldecl x A v :: Γ) :=
  hs.push (d := .ldecl x A v) ty fun _ _ _ h => by cases h; exact val

theorem proj_name {s i : Nat} {us : List Level} {ps : List Expr} {e F : Expr}
    (h : projType E s us ps e i = some F) : E.contains s = true := by
  unfold projType Env.structInfo? Env.indInfo? at h
  cases hf : E.find? s with
  | none => simp [hf] at h
  | some => simp [Env.contains, hf]

theorem body_scoped {ci : ConstInfo} {c : Nat} (hE : reductionOk E = true) (h : E.find? c = some ci) :
    bodyOk E ci = true := by
  simp only [reductionOk, Bool.and_eq_true] at hE
  exact List.all_eq_true.1 hE.1 ci (List.mem_of_find?_eq_some h)

theorem type_scoped {c : Nat} {ci : ConstInfo} (hE : reductionOk E = true)
    (h : E.find? c = some ci) : Scoped E I 0 ci.type := by
  have ok := body_scoped hE h
  simp only [bodyOk, Bool.and_eq_true] at ok
  exact ((scoped_closed _).2 ok.1).mono (fun _ h => False.elim h) (Nat.le_refl 0)

theorem def_scoped {c : Nat} {ps : List Nat} {v : Expr} (hE : reductionOk E = true)
    (h : E.defnVal? c = some (ps, v)) : Scoped E I 0 v := by
  unfold Env.defnVal? at h
  split at h
  · rename_i hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    have ok := body_scoped hE hf
    simp only [bodyOk, Bool.and_eq_true] at ok
    rw [← h.2]
    exact ((scoped_closed _).2 ok.2).mono
      (fun _ h => False.elim h) (Nat.le_refl 0)
  · contradiction

theorem rule_scoped {c n : Nat} {ps : List Nat} {ri : RecInfo} {r : RecRule}
    (hE : reductionOk E = true) (h : E.recInfo? c = some (ps, ri))
    (hr : ri.rules.find? (fun a => a.ctor == n) = some r) : Scoped E I 0 r.rhs := by
  unfold Env.recInfo? at h
  split at h
  · rename_i hf
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    have ok := body_scoped hE hf
    simp only [bodyOk, Bool.and_eq_true] at ok
    have rhs := List.all_eq_true.1 ok.2 r (h.2 ▸ List.mem_of_find?_eq_some hr)
    simp only [Bool.and_eq_true] at rhs
    exact ((scoped_closed _).2 rhs).mono
      (fun _ h => False.elim h) (Nat.le_refl 0)
  · contradiction

theorem nat_scoped {n z s : Nat} (hE : reductionOk E = true) (h : E.natIds = some (n, z, s)) :
    E.contains n = true ∧ E.contains z = true ∧ E.contains s = true := by
  simp only [reductionOk, h, Bool.and_eq_true] at hE
  exact hE.2

theorem pis_scoped : ∀ {ps : List Expr} {t t' : Expr}, instPis ps t = some t' →
    Scoped E I 0 t → (∀ p ∈ ps, Scoped E I 0 p) → Scoped E I 0 t' := by
  intro ps
  induction ps with
  | nil => intro t t' h ht _; cases h; exact ht
  | cons p ps ih =>
    intro t t' h ht hp
    cases t <;> simp only [instPis, reduceCtorEq] at h
    exact ih h (Scoped.inst (hp p (by simp)) ht.2) fun q hq => hp q (by simp [hq])

theorem walk_scoped {s : Nat} {e : Expr} {p : Bool} {fs : List Bool} (hs : E.contains s = true)
    (he : Scoped E I 0 e) : ∀ {i j : Nat} {t F : Expr},
    projWalk s e p fs i j t = some F → Scoped E I 0 t → Scoped E I 0 F := by
  intro i
  induction i with
  | zero =>
    intro j t F h ht
    cases t <;> simp only [projWalk, reduceCtorEq] at h
    split at h
    · contradiction
    · cases h; exact ht.1
  | succ i ih =>
    intro j t F h ht
    cases t <;> simp only [projWalk, reduceCtorEq] at h
    split at h
    · contradiction
    · exact ih h (Scoped.inst (v := .proj s j e) ⟨hs, he⟩ ht.2)

theorem proj_scoped {s i : Nat} {us : List Level} {ps : List Expr} {e F : Expr}
    (hE : reductionOk E = true) (h : projType E s us ps e i = some F) (he : Scoped E I 0 e)
    (hp : ∀ p ∈ ps, Scoped E I 0 p) : Scoped E I 0 F := by
  have hs := proj_name h
  unfold projType at h
  split at h
  · split at h
    · rename_i ci hk
      split at h
      · split at h
        · rename_i t ht
          exact walk_scoped hs he h (pis_scoped ht ((type_scoped hE hk).levels _ _) hp)
        · contradiction
      · contradiction
    · contradiction
  · contradiction

mutual
theorem defEq_scoped {T : TCtx} (hE : reductionOk T.env = true) :
    ∀ {Γ : LCtx} {a b A : Expr} {I : Nat → Prop}, Locals T.env I Γ → DefEq T Γ a b A →
      Scoped T.env I 0 a ∧ Scoped T.env I 0 b ∧ Scoped T.env I 0 A
  | _, _, _, _, _, hs, .refl h =>
    have he := typed_scoped hE hs h
    ⟨he.1, he⟩
  | _, _, _, _, _, hs, .symm h =>
    have he := defEq_scoped hE hs h
    ⟨he.2.1, he.1, he.2.2⟩
  | _, _, _, _, _, hs, .trans h g => ⟨(defEq_scoped hE hs h).1, (defEq_scoped hE hs g).2⟩
  | _, _, _, _, _, hs, .convType h g =>
    have he := defEq_scoped hE hs h
    ⟨he.1, he.2.1, (defEq_scoped hE hs g).2.1⟩
  | _, _, _, _, _, hs, .beta hf ha =>
    have f := typed_scoped hE hs hf
    have a := (typed_scoped hE hs ha).1
    ⟨⟨f.1, a⟩, Scoped.inst a f.1.2, Scoped.inst a f.2.2⟩
  | _, _, _, _, _, hs, .delta hv _ h =>
    have he := typed_scoped hE hs h
    ⟨he.1, (def_scoped hE hv).levels _ _, he.2⟩
  | _, _, _, _, _, hs, .zetaLet h =>
    have he := typed_scoped hE hs h
    ⟨he.1, Scoped.inst he.1.2.1 he.1.2.2, he.2⟩
  | _, _, _, _, _, hs, .zetaFVar hx =>
    have hd := List.mem_of_find?_eq_some hx
    ⟨(hs.vars _ hd).1, hs.lets _ _ _ hd, (hs.vars _ hd).2⟩
  | _, _, _, _, _, hs, .iota hr hrule _ _ _ h => by
    have hl := typed_scoped hE hs h
    have ha := (scoped_apps.1 hl.1).2
    refine ⟨hl.1, scoped_apps.2 ⟨(rule_scoped hE hr hrule).levels _ _, fun x hx => ?_⟩, hl.2⟩
    simp only [List.mem_append, List.mem_singleton] at ha hx
    rcases hx with (hx | hx) | hx
    · exact ha x (.inl (.inl (List.mem_of_mem_take hx)))
    · exact (scoped_apps.1 (ha _ (.inl (.inr rfl)))).2 x (List.mem_of_mem_drop hx)
    · exact ha x (.inr hx)
  | _, _, _, _, _, hs, .projStruct _ hf h =>
    have he := typed_scoped hE hs h
    ⟨he.1, (scoped_apps.1 he.1.2).2 _ (List.mem_of_getElem? hf), he.2⟩
  | _, _, _, _, _, hs, .natLitSucc hn h =>
    have ok := nat_scoped hE hn
    ⟨trivial, ⟨ok.2.2, trivial⟩, (typed_scoped hE hs h).2⟩
  | _, _, _, _, _, hs, .natLitZero hn h =>
    have ok := nat_scoped hE hn
    ⟨trivial, ok.2.1, (typed_scoped hE hs h).2⟩
  | _, _, _, _, _, hs, .sortEq _ _ h
  | _, _, _, _, _, hs, .constLevels _ _ h =>
    have he := typed_scoped hE hs h
    ⟨he.1, he.1, he.2⟩
  | _, _, _, _, _, hs, .congApp hf ha =>
    have f := defEq_scoped hE hs hf
    have a := defEq_scoped hE hs ha
    ⟨⟨f.1, a.1⟩, ⟨f.2.1, a.2.1⟩, Scoped.inst a.1 f.2.2.2⟩
  | _, _, _, _, _, hs, .congLam _ hA hb =>
    have A := defEq_scoped hE hs hA
    have b := defEq_scoped hE (hs.decl A.1) hb
    ⟨⟨A.1, b.1.abs⟩, ⟨A.2.1, b.2.1.abs⟩, A.1, b.2.2.abs⟩
  | _, _, _, _, _, hs, .congForall _ hA hb =>
    have A := defEq_scoped hE hs hA
    have b := defEq_scoped hE (hs.decl A.1) hb
    ⟨⟨A.1, b.1.abs⟩, ⟨A.2.1, b.2.1.abs⟩, trivial⟩
  | _, _, _, _, _, hs, .congProj h hf =>
    have e := defEq_scoped hE hs h
    ⟨⟨proj_name hf, e.1⟩, ⟨proj_name hf, e.2.1⟩, proj_scoped hE hf e.1 (scoped_apps.1 e.2.2).2⟩
  | _, _, _, _, _, hs, .etaLam h => by
    have f := typed_scoped hE hs h
    rw [f.1.lift_eq 1]
    exact ⟨⟨f.2.1, f.1.mono (fun _ h => h) (Nat.zero_le 1), Nat.zero_lt_succ _⟩, f⟩
  | _, _, _, _, _, hs, .proofIrrel _ hp hq => ⟨(typed_scoped hE hs hp).1, typed_scoped hE hs hq⟩

theorem typed_scoped {T : TCtx} (hE : reductionOk T.env = true) :
    ∀ {Γ : LCtx} {a A : Expr} {I : Nat → Prop}, Locals T.env I Γ → HasType T Γ a A →
      Scoped T.env I 0 a ∧ Scoped T.env I 0 A
  | _, _, _, _, hs, .fvar h => by
    have hvar := hs.vars _ (List.mem_of_find?_eq_some h)
    rw [LCtx.find?_id h] at hvar
    exact hvar
  | _, _, _, _, _, .sort _ => ⟨trivial, trivial⟩
  | _, _, _, _, _, .lit hn => ⟨trivial, (nat_scoped hE hn).1⟩
  | _, _, _, _, _, .const h _ _ => ⟨by simp [Scoped, Env.contains, h], (type_scoped hE h).levels _ _⟩
  | _, _, _, _, hs, .app hf ha =>
    have f := typed_scoped hE hs hf
    have a := (typed_scoped hE hs ha).1
    ⟨⟨f.1, a⟩, Scoped.inst a f.2.2⟩
  | _, _, _, _, hs, .lam _ hA hb =>
    have A := (typed_scoped hE hs hA).1
    have b := typed_scoped hE (hs.decl A) hb
    ⟨⟨A, b.1.abs⟩, A, b.2.abs⟩
  | _, _, _, _, hs, .forallE _ hA hb =>
    have A := (typed_scoped hE hs hA).1
    ⟨⟨A, (typed_scoped hE (hs.decl A) hb).1.abs⟩, trivial⟩
  | _, _, _, _, hs, .letE _ hA hv hb =>
    have A := (typed_scoped hE hs hA).1
    have v := (typed_scoped hE hs hv).1
    have b := typed_scoped hE (hs.define A v) hb
    ⟨⟨A, v, b.1.abs⟩, Scoped.inst v b.2.abs⟩
  | _, _, _, _, hs, .proj he h =>
    have e := typed_scoped hE hs he
    ⟨⟨proj_name h, e.1⟩, proj_scoped hE h e.1 (scoped_apps.1 e.2).2⟩
  | _, _, _, _, hs, .conv h hA => ⟨(typed_scoped hE hs h).1, (defEq_scoped hE hs hA).2.1⟩
  | _, _, _, _, hs, .ofDefEq h => (defEq_scoped hE hs h).2
end

end Admission

/-- The checker will accept a fresh theorem proved in the receiver's environment.
The two certificates are synthesized by completeness of the typing judgement. -/
theorem checked_theorem {env : Env} {n : Nat} {ty p : Expr} (ok : reductionOk env = true)
    (fresh : env.contains n = false) (h : HasType ⟨env, []⟩ [] p ty) (ht : HasType ⟨env, []⟩ [] ty propE) :
    ∃ c, checkDecl env (.thm n [] ty p) (.val c) = some (addTheorem env n ty p) := by
  have hs : Admission.Locals env (fun _ => False) [] := ⟨by simp, by simp⟩
  obtain ⟨sp, st⟩ := Admission.typed_scoped ok hs h
  obtain ⟨cp, dp⟩ := (Admission.scoped_closed _).1 sp
  obtain ⟨ct, dt⟩ := (Admission.scoped_closed _).1 st
  obtain ⟨c, hc⟩ := ProofCompiler.hasType_complete _ h
  obtain ⟨t, ht⟩ := ProofCompiler.hasType_complete _ ht
  refine ⟨⟨t, c⟩, ?_⟩
  have checked : checkValue env n [] ty p ⟨t, c⟩ = some .zero := by
    simp [checkValue, fresh, nodup, ct, cp, List.all_append, dt, dp, checkSort, ht, hc, propE]
  rw [checkDecl, checked]
  rfl

/-- A shadowing declaration would pass lookup in the prepended environment.
The real checker rejects it, for every proof and certificate. -/
#tooth tooth_shadowing :
    ∀ {env : Env} {n : Nat}, env.contains n = true → ∀ ty p c,
      (addTheorem env n ty p).find? n = some ⟨n, [], ty, .thm p⟩ ∧
      checkDecl env (.thm n [] ty p) (.val c) = none := by
  intro env n used ty p c
  simp [addTheorem, Env.find?, checkDecl, checkValue, used]

/-- The same certificate for `∀ P : Prop, P → P` succeeds once and is refused
when the receiver tries to install the same name again. -/
#tooth tooth_fresh_declaration :
    let ty := Expr.forallE propE (.forallE (.bvar 0) (.bvar 1))
    let p := Expr.lam propE (.lam (.bvar 0) (.bvar 0))
    let c : DeclCert := .val ⟨.forallE 0 (.sort .zero) (.forallE 1 (.fvar 0) (.fvar 0)),
      .lam 0 (.sort .zero) (.lam 1 (.fvar 0) (.fvar 1))⟩
    let next := addTheorem Env.empty 7 ty p
    checkDecl Env.empty (.thm 7 [] ty p) c = some next ∧
      checkDecl next (.thm 7 [] ty p) c = none := by decide +kernel

/-- **Declaring the theorem.** The translated sequent is a closed proposition, has a proof term `p` in `env`, and
the checker admits the declaration under the fresh name `n` with that exact type. -/
theorem zkHolRun_admits (hS : HolStatement H mem hdr tb tablesDigest tree axs hyps concl seqHash)
    (hRun : ZkHolRootContract H (· ∈ trace) mem hdr mode ret) {K : Kit} {env : Env} (hK : K.Ok ⟨env, []⟩)
    (C : VClass K ⟨env, []⟩)
    (hax : ∀ V b Γ, C.mem V b Γ → ∀ hs c, (hs, c) ∈ axs → SeqInh K ⟨env, []⟩ V Γ hs c) {V : Val}
    (hV : C.mem V 0 []) (n : Nat) (ok : reductionOk env = true) (fresh : env.contains n = false) :
    CollisionAmong H (fun b => b ∈ trace ∨ b ∈ holStatementBlocks H tb tablesDigest tree axs hyps concl) ∨
      HolEmptyLeafPreimageAmong H (· ∈ trace) ∨
      ∃ p c, Clean 0 (trSeq K V hyps concl) ∧ HasType ⟨env, []⟩ [] (trSeq K V hyps concl) propE ∧
        HasType ⟨env, []⟩ [] p (trSeq K V hyps concl) ∧
        checkDecl env (.thm n [] (trSeq K V hyps concl) p) (.val c) = some (addTheorem env n (trSeq K V hyps concl) p) ∧
        ∀ Γ, HasType ⟨addTheorem env n (trSeq K V hyps concl) p, []⟩ Γ (.const n []) (trSeq K V hyps concl) := by
  refine (hS.deriv hRun).imp_right (Or.imp_right fun h => ?_)
  obtain ⟨hc, hh⟩ := deriv_wt h
  obtain ⟨p, hp⟩ := deriv_to_lean_seq hK C hax h hV
  have ht := trSeq_hasType hK hc hyps hh (C.ok hV)
  obtain ⟨c, checked⟩ := checked_theorem ok fresh hp ht
  exact ⟨p, c, trSeq_clean hK (C.ok hV) concl hyps, ht, hp, checked, fun Γ =>
    const_hasType (T := ⟨addTheorem env n (trSeq K V hyps concl) p, []⟩) (n := n)
      (ci := ⟨n, [], trSeq K V hyps concl, .thm p⟩) (by simp [addTheorem, Env.find?]) rfl (instLevels_nil _) Γ⟩

/-- **A HOL4 theorem, declared.** `zkHolRun_admits` for a theory of HOL4's base and the definitions `ds`: its axioms cost the receiver nothing, because
`env`, which has the declarations of `HolBaseEnv.baseEnv`, proves the base's, and a definition is unfolded where its constant stands. `A` reads the type variables and the
names that are neither the base's nor defined. -/
theorem hol4Run_admits (hS : HolStatement H mem hdr tb tablesDigest tree axs hyps concl seqHash)
    (hRun : ZkHolRootContract H (· ∈ trace) mem hdr mode ret) {ds : List HolDef} (hd : DefsOk HolBase.baseNames [] ds) (hax : HolBase.Over ds axs)
    {env : Env} (hT : HolBase.Extends ⟨env, []⟩) {A : Carriers} (hA : A.Ok ⟨env, []⟩ 0 []) (hO : HolBase.OpsBase A.tys) (n : Nat)
    (ok : reductionOk env = true) (fresh : env.contains n = false) :
    let stmt := trSeq HolBaseEnv.baseKit (withDefs HolBaseEnv.baseKit (HolBase.withBase A) ds).val hyps concl
    CollisionAmong H (fun b => b ∈ trace ∨ b ∈ holStatementBlocks H tb tablesDigest tree axs hyps concl) ∨
      HolEmptyLeafPreimageAmong H (· ∈ trace) ∨
      ∃ p c, Clean 0 stmt ∧ HasType ⟨env, []⟩ [] stmt propE ∧ HasType ⟨env, []⟩ [] p stmt ∧
        checkDecl env (.thm n [] stmt p) (.val c) = some (addTheorem env n stmt p) ∧
        ∀ Γ, HasType ⟨addTheorem env n stmt p, []⟩ Γ (.const n []) stmt :=
  have hK := HolBase.baseKit_ok hT
  have hB := HolBase.baseWith_ok hd
  zkHolRun_admits hS hRun hK (theoryClass hK (HolBase.baseWith ds) hB) (axHolds_class hK hB (HolBase.over_holds hT hd hax))
    (HolBase.withBase_mem hT hA hO hd) n ok fresh

end

end PanZk.ZkHol.HolToLeanBridge

#assert_std_axioms
  PanZk.ZkHol.HolToLeanBridge.base_reductionOk
  PanZk.ZkHol.HolToLeanBridge.checked_theorem
  PanZk.ZkHol.HolToLeanBridge.tooth_shadowing
  PanZk.ZkHol.HolToLeanBridge.tooth_fresh_declaration
  PanZk.ZkHol.HolToLeanBridge.zkHolRun_to_lean
  PanZk.ZkHol.HolToLeanBridge.zkHolRun_to_lean_pure
  PanZk.ZkHol.HolToLeanBridge.zkHolRun_admits
  PanZk.ZkHol.HolToLeanBridge.hol4Run_admits

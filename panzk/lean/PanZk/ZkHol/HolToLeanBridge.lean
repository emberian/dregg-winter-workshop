import PanZk.ZkHol.HolToLean
import PanZk.ZkLean.ZkHolBookSound
import PanZk.ZkHol.HolBase
import PanZk.ZkHol.HolBaseSound

/-!
# An accepted run of the HOL book proves the Lean translation of its sequent

`zkHolRun_to_lean`: a run of `zkHolSemBook` accepted for a sequent `(hyps, concl)` over a theory `axs` gives a
derivation (`zkHolRootContract_implies_deriv`), and `HolToLean.deriv_to_lean_seq` turns the derivation into a proof
term of `trSeq K V hyps concl` in the kernel of `PanZk.ZkLean`. The theory's axioms have to hold under the
valuations of the class `C`; without axioms nothing is asked (`zkHolRun_to_lean_pure`). The other outcomes are a
collision among the blocks hashed by the run and the statement, or a preimage of an empty leaf.

`zkHolRun_admits` is how a receiver uses it. Having accepted a HOL certificate for a sequent it knows, it computes
`trSeq K V hyps concl` and declares a theorem constant of that type. The type is a closed proposition with a proof in the
environment before the declaration, which is what Lean asks of a theorem, and in the environment after it the
constant proves it. Certificates of the CIC book over the new environment are ordinary closed ones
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

/-- **Declaring the theorem.** The translated sequent is a closed proposition, has a proof term `p` in `env`, and
is the type of the constant `n` once declared. -/
theorem zkHolRun_admits (hS : HolStatement H mem hdr tb tablesDigest tree axs hyps concl seqHash)
    (hRun : ZkHolRootContract H (· ∈ trace) mem hdr mode ret) {K : Kit} {env : Env} (hK : K.Ok ⟨env, []⟩)
    (C : VClass K ⟨env, []⟩)
    (hax : ∀ V b Γ, C.mem V b Γ → ∀ hs c, (hs, c) ∈ axs → SeqInh K ⟨env, []⟩ V Γ hs c) {V : Val}
    (hV : C.mem V 0 []) (n : Nat) (hlvl : (trSeq K V hyps concl).instLevels [] [] = trSeq K V hyps concl) :
    CollisionAmong H (fun b => b ∈ trace ∨ b ∈ holStatementBlocks H tb tablesDigest tree axs hyps concl) ∨
      HolEmptyLeafPreimageAmong H (· ∈ trace) ∨
      ∃ p, Clean 0 (trSeq K V hyps concl) ∧ HasType ⟨env, []⟩ [] (trSeq K V hyps concl) propE ∧
        HasType ⟨env, []⟩ [] p (trSeq K V hyps concl) ∧
        ∀ Γ, HasType ⟨addTheorem env n (trSeq K V hyps concl) p, []⟩ Γ (.const n []) (trSeq K V hyps concl) := by
  refine (hS.deriv hRun).imp_right (Or.imp_right fun h => ?_)
  obtain ⟨hc, hh⟩ := deriv_wt h
  obtain ⟨p, hp⟩ := deriv_to_lean_seq hK C hax h hV
  exact ⟨p, trSeq_clean hK (C.ok hV) concl hyps, trSeq_hasType hK hc hyps hh (C.ok hV), hp, fun Γ =>
    const_hasType (T := ⟨addTheorem env n (trSeq K V hyps concl) p, []⟩) (n := n)
      (ci := ⟨n, [], trSeq K V hyps concl, .thm p⟩) (by simp [addTheorem, Env.find?]) rfl hlvl Γ⟩

/-- **A HOL4 theorem, declared.** `zkHolRun_admits` for a theory of HOL4's base and the definitions `ds`: its axioms cost the receiver nothing, because
`env`, which has the declarations of `HolBaseEnv.baseEnv`, proves the base's, and a definition is unfolded where its constant stands. `A` reads the type variables and the
names that are neither the base's nor defined. -/
theorem hol4Run_admits (hS : HolStatement H mem hdr tb tablesDigest tree axs hyps concl seqHash)
    (hRun : ZkHolRootContract H (· ∈ trace) mem hdr mode ret) {ds : List HolDef} (hd : DefsOk HolBase.baseNames [] ds) (hax : HolBase.Over ds axs)
    {env : Env} (hT : HolBase.Extends ⟨env, []⟩) {A : Carriers} (hA : A.Ok ⟨env, []⟩ 0 []) (hO : HolBase.OpsBase A.tys) (n : Nat)
    (hlvl : (trSeq HolBaseEnv.baseKit (withDefs HolBaseEnv.baseKit (HolBase.withBase A) ds).val hyps concl).instLevels [] [] =
      trSeq HolBaseEnv.baseKit (withDefs HolBaseEnv.baseKit (HolBase.withBase A) ds).val hyps concl) :
    let stmt := trSeq HolBaseEnv.baseKit (withDefs HolBaseEnv.baseKit (HolBase.withBase A) ds).val hyps concl
    CollisionAmong H (fun b => b ∈ trace ∨ b ∈ holStatementBlocks H tb tablesDigest tree axs hyps concl) ∨
      HolEmptyLeafPreimageAmong H (· ∈ trace) ∨
      ∃ p, Clean 0 stmt ∧ HasType ⟨env, []⟩ [] stmt propE ∧ HasType ⟨env, []⟩ [] p stmt ∧
        ∀ Γ, HasType ⟨addTheorem env n stmt p, []⟩ Γ (.const n []) stmt :=
  have hK := HolBase.baseKit_ok hT
  have hB := HolBase.baseWith_ok hd
  zkHolRun_admits hS hRun hK (theoryClass hK (HolBase.baseWith ds) hB) (axHolds_class hK hB (HolBase.over_holds hT hd hax))
    (HolBase.withBase_mem hT hA hO hd) n hlvl

end

end PanZk.ZkHol.HolToLeanBridge

#assert_std_axioms
  PanZk.ZkHol.HolToLeanBridge.zkHolRun_to_lean
  PanZk.ZkHol.HolToLeanBridge.zkHolRun_to_lean_pure
  PanZk.ZkHol.HolToLeanBridge.zkHolRun_admits
  PanZk.ZkHol.HolToLeanBridge.hol4Run_admits

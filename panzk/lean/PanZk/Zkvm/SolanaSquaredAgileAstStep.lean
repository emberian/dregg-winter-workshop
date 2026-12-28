-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileAst
import PanZk.Zkvm.SolanaSquaredAgileAstBook
import PanZk.Zkvm.SolanaSquaredAgileEntry
import Dsig.Tooth

/-!
# The code run by an Agile Step comes from the old held commitment

An independent opening names the program, the rounds and the other six implementation
digests. The AST pointer is recovered from the run. The only hash exception is scoped to
the run and the blocks of that opening. The interpreter can consume the resulting
`CodeAt` at exactly the pointer in `StepRan`.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Ast

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (Nm comp asked Flat flat_bits flat_index)
open PanZk.ZkLean (Expr)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64 exprBounded64)
open PanZk.ZkLean.KernelPrelude (bitsE indexE)
open PanZk.ZkLean.VaultFloor (Bits bitsOf)
open PanZk.ZkLean.AgileVerifier (bitsVal)

set_option autoImplicit false

open PanZk.Zkvm.SolanaSquared.Contract (B nm chainBlocks chain_asked)
open PanZk.ZkLean.AgileVerifier (Code)
open PanZk.ZkLean.AgileVerifierEnv (codeE)
open PanZk.ZkLean.SemVmBookSound
  (SemSponge ScopedSemSponge HashEvent TraceQueriedSponge exprHashBlocks)

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel}

theorem checked_read (hs : IsComp (comp H) (asked Q) sponge) (dictOk : Dict H Q mem)
    {p : Word} {d : Dg} (read : AstRead mem sponge p d) : Checked H Q mem p d := by
  obtain ⟨_, _, _, run, rfl⟩ := read
  exact of_call hs run rfl rfl dictOk

/-- An independent opening of the public prestate. Only the code field needs its preimage. The
fields are those of the verifier that the root is written for; `inForce` is the digest of the one
in force, which is the same unless a deferral is pending. -/
structure Opening where
  code : Code
  vk : Dg
  rounds : Word
  bound : Dg
  com : Dg
  view : Dg
  inv : Dg
  labels : Dg
  inForce : Dg
  root : Dg
  steward : Dg
  bounty : Word
  in0 : Word
  in1 : Word

def Opening.fields (o : Opening) (H : Sponge64) : List Dg :=
  [nm H (codeE o.code), o.vk, ⟨o.rounds, 0#64, 0#64, 0#64⟩, o.bound, o.com, o.view, o.inv, o.labels]

def Opening.written (o : Opening) (H : Sponge64) : Dg := chain (comp H) (o.fields H)

def Opening.impl (o : Opening) (H : Sponge64) : Dg := comp H o.inForce (o.written H)

def Opening.held (o : Opening) (H : Sponge64) : List Dg :=
  heldBlocks (o.impl H) o.root o.steward o.bounty o.in0 o.in1

def Opening.statement (o : Opening) (H : Sponge64) : List Block64 :=
  (exprHashBlocks H .empty (codeE o.code) ++ chainBlocks H Dg.zero (o.fields H)) ++
    (Contract.blk o.inForce (o.written H) :: chainBlocks H Dg.zero (o.held H))

theorem impl_code {o : Opening} {ptr p rounds : Word} {impl : Dg} {R : Block64 → Prop}
    (hs : IsComp (comp H) (asked Q) sponge) (dictOk : Dict H Q mem)
    (opened : ImplOpened H R mem sponge ptr impl p rounds)
    (incl : ∀ b, R b → Q b) (eq : impl = o.written H)
    (stmt : ∀ b ∈ o.statement H, Q b) (reg : RegCode o.code) (nb : ¬ HashEvent H Q) :
    CodeAt mem p o.code ∧ rounds = o.rounds := by
  obtain ⟨_, _, code, vk, bound, com, view, inv, labels, read, _, _, _, _, _, _, dig, queries⟩ := opened
  have field : ChainIn (comp H) (asked Q) Dg.zero (o.fields H) :=
    chain_asked fun b h => stmt b (List.mem_append_left _ (List.mem_append_right _ h))
  have fields := chain_eq (Contract.unbroken nb) (weaken_chain incl queries) field (dig.symm.trans eq)
  have names : code = nm H (codeE o.code) := (List.cons.inj fields).1
  have count : rounds = o.rounds :=
    congrArg Dg.a (List.cons.inj (List.cons.inj (List.cons.inj fields).2).2).1
  have name : Nm H Q code (codeE o.code) :=
    ⟨names, fun b h => stmt b (List.mem_append_left _ (List.mem_append_left _ h))⟩
  exact ⟨(checked_read hs dictOk read).codeAt name reg nb, count⟩

/-- Eliminate the old opening with the dictionary and sponge scope of this run.
The caller keeps its witnesses for the rest of the move. -/
theorem held_code (o : Opening) (reg : RegCode o.code)
    {blocks : List Block64} {cs : List Word} {ret p rounds : Word} {impl : Dg}
    (is : impl = implOf H mem)
    (took : Took H (· ∈ blocks) mem (ScopedSemSponge H (· ∈ blocks)) cs ret)
    (opened : ImplOpened H (· ∈ blocks) mem (ScopedSemSponge H (· ∈ blocks))
      (B mem 18).a (B mem 23) p rounds)
    (old : OpensHeld H (· ∈ blocks) (dgAt cs 0) impl (B mem 0) (B mem 2)
      (B mem 1).a (B mem 1).b (B mem 1).c)
    (before : dgAt cs 0 = chain (comp H) (o.held H))
    (nb : ¬ HashEvent H (fun b => b ∈ blocks ∨ b ∈ o.statement H)) :
    impl = o.impl H ∧ rounds = o.rounds ∧
      heldBlocks (o.impl H) (B mem 0) (B mem 2) (B mem 1).a (B mem 1).b (B mem 1).c = o.held H ∧
      CodeAt mem p o.code := by
  let scope := fun b => b ∈ blocks ∨ b ∈ o.statement H
  have incl : ∀ b ∈ blocks, scope b := fun _ h => .inl h
  have stmt : ∀ b ∈ o.statement H, scope b := fun _ h => .inr h
  have hs := Contract.scoped_mono (H := H) incl
  obtain ⟨V, n, executed⟩ := took.dictionary
  have dictionary : Dict H scope mem := executed.apply (P := fun _ => Dict H scope mem)
    fun _ _ => (dictM_bwp hs).weaken fun _ _ _ _ h => h.2.2
  have held : ChainIn (comp H) (asked scope) Dg.zero (o.held H) :=
    chain_asked fun b h => stmt b (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have fields := chain_eq (Contract.unbroken nb) (weaken_chain incl old.2) held (old.1.symm.trans before)
  have eq : impl = o.impl H := (List.cons.inj fields).1
  have pair : (B mem 22, B mem 23) = (o.inForce, o.written H) := Classical.byContradiction fun ne =>
    Contract.unbroken nb (.inl ⟨_, _, _, _, incl _ took.verifiers,
      stmt _ (List.mem_append_right _ List.mem_cons_self), ne, is.symm.trans eq⟩)
  have written : B mem 23 = o.written H := congrArg Prod.snd pair
  obtain ⟨atPtr, count⟩ := impl_code (o := o) hs dictionary opened incl written stmt reg nb
  rw [eq] at fields
  exact ⟨eq, count, fields, atPtr⟩

/-- A successful Step has an enabled run of the body with the named code at its actual
pointer and the named round count, or a hash event on run and prestate blocks. -/
theorem step_code {r : SRec} (o : Opening) (reg : RegCode o.code)
    (run : BookSem agileBook mem (SemSponge H) r) (id : r.region = 19#64)
    (ok : r.status = 0#64) (step : (B mem 1).d = 3#64)
    (before : dgAt r.carry 0 = chain (comp H) (o.held H)) :
    ∃ blocks : List Block64, (∀ b ∈ blocks, TraceQueriedSponge agileBook mem H b r) ∧
      (HashEvent H (fun b => b ∈ blocks ∨ b ∈ o.statement H) ∨
        ∃ p g0 g1 u v, CodeAt mem p o.code ∧
          StepRan mem (ScopedSemSponge H (· ∈ blocks)) (B mem 0) (B mem 1) (B mem 2) (B mem 4)
            (B mem 8) (B mem 9) (B mem 10) (B mem 11) (B mem 15) (B mem 16) (B mem 17)
            (B mem 19) (B mem 20) (B mem 21) (o.impl H) p o.rounds (dgAt r.carry 0) g0 g1 u v) := by
  obtain ⟨blocks, queried, took⟩ := agile_took run id ok
  refine ⟨blocks, queried, ?_⟩
  let scope := fun b => b ∈ blocks ∨ b ∈ o.statement H
  by_cases bad : HashEvent H scope
  · exact .inl bad
  right
  obtain ⟨impl, p, rounds, g0, g1, u, v, is, current, _, body⟩ := took.moved
  obtain ⟨opened, old⟩ := current (by rw [step]; decide)
  obtain ⟨eq, count, _, atPtr⟩ := held_code o reg is took opened old before bad
  refine ⟨p, g0, g1, u, v, atPtr, ?_⟩
  rw [← eq, ← count]
  exact body step

/-- One past the inclusive loop limit, even a trivial body cannot be the old
program of a successful Step unless a run or opening hash query witnesses an event. -/
#tooth step_loop_257 : ∀ {r : SRec} (o : Opening),
    o.code = .loop (bitsOf 257) (.assert .tt) →
    BookSem agileBook mem (SemSponge H) r → r.region = 19#64 →
    r.status = 0#64 → (B mem 1).d = 3#64 →
    dgAt r.carry 0 = chain (comp H) (o.held H) →
    ∃ blocks : List Block64, (∀ b ∈ blocks, TraceQueriedSponge agileBook mem H b r) ∧
      HashEvent H (fun b => b ∈ blocks ∨ b ∈ o.statement H) := by
  intro r o loop run id ok step before
  have reg : RegCode o.code := by rw [loop]; trivial
  obtain ⟨blocks, queried, result⟩ := step_code o reg run id ok step before
  refine ⟨blocks, queried, ?_⟩
  rcases result with event | ⟨_, _, _, _, _, atPtr, _⟩
  · exact event
  rw [loop, CodeAt] at atPtr
  have bound := atPtr.2.2.1
  rw [PanZk.ZkLean.AgileVerifier.bitsVal_num, PanZk.ZkLean.VaultFloor.num_bitsOf] at bound
  exact absurd bound (by decide)

#assert_std_axioms checked_read impl_code held_code step_code step_loop_257

end PanZk.Zkvm.SolanaSquared.Agile.Ast

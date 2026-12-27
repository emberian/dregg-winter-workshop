import Dsig.Logic.ParitySinglePerm
import Dsig.Logic.ParityCartesianCircuit
import Dsig.Kripke.ModalFixpoint
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dsig.Logic.ModalMuParityBridge` — Mechanized Denotational-to-Game Equivalence for Modal $\mu$-Calculus

Proves the complete Emerson–Jutla equivalence connecting the denotational Knaster–Tarski
semantics `evalModal K emptyVarEnv φ w` (`Dsig.Kripke.ModalFixpoint`) with the parity
evaluation game semantics `GameModels K φ w` (`Dsig.Logic.ParitySinglePerm`) for every
well-formed multi-agent Kripke frame `K` (`K.WF`) and every well-formed modal $\mu$-calculus
formula `φ` (`φ.WF K = true`), covering all 13 constructors including negation, epistemic
group modalities `everyone` ($E_G$) and `common` ($C_G$), and arbitrary nested/alternating
$\mu$ and $\nu$ fixpoints (including variable shadowing).

## Main Theorems
1. `evalGame_iff_flip`: Uniform polarity-indexed equivalence
   `Wins (evalGame K venv flip φ) flip w ↔ evalModal K venv φ w = true`
   for arbitrary free-variable environment `venv`, polarity `flip`, and world `w < K.numWorlds`.
2. `evalModal_iff_gameModels`:
   `evalModal K emptyVarEnv φ w = true ↔ GameModels K φ w`.
3. `modal_evalModal_certification`: End-to-end linear `O(|φ| · |K|)` single-permutation
   certificate soundness & completeness directly against `evalModal`.
4. `modal_circuit_evalModal_exact`: End-to-end 64-bit `SlabCircuit` soundness directly
   pinning the first `K.numWorlds` public bits to `bit (!(evalModal K emptyVarEnv φ w))`.
5. `#tooth` necessity refutations (`non_wf_frame_diverges`, `unclosed_neg_diverges`) proving
   that both `K.WF` and `φ.WF K = true` are strictly necessary.
-/

namespace Dsig.Logic.ModalMuParityBridge

open Dsig.Logic.SimplicialNerveCocycle
open Dsig.Logic.ParitySinglePerm
open Dsig.Logic.ParitySinglePerm.Evaluation
open Dsig.Logic.ParityCartesianCircuit
open Dsig.Kripke

set_option autoImplicit false

/-! ## 1. Parameterized Evaluation Game & Block Algebra -/

/-- Evaluation-game block program parameterized by a semantic oracle `venv` for free
variables (evaluated as terminal positions) and a binder-offset map `benv` for bound variables. -/
def programWith (K : KripkeFrame) (venv : VarEnv) (benv : Nat → Option Nat)
    (flip : Bool) (i : Nat) : ModalFormula → List Block
  | .top => [plain (!flip) []]
  | .bot => [plain flip []]
  | .atom p => [⟨fun w => K.valProp p w != flip, 0, []⟩]
  | .var x =>
    match benv x with
    | some j => [plain flip [(none, j)]]
    | none => [⟨fun w => venv x w != flip, 0, []⟩]
  | .neg a => plain flip [(none, i + 1)] :: programWith K venv benv (!flip) (i + 1) a
  | .and a b => plain (!flip) [(none, i + 1), (none, i + 1 + nodes a)] ::
      (programWith K venv benv flip (i + 1) a ++ programWith K venv benv flip (i + 1 + nodes a) b)
  | .or a b => plain flip [(none, i + 1), (none, i + 1 + nodes a)] ::
      (programWith K venv benv flip (i + 1) a ++ programWith K venv benv flip (i + 1 + nodes a) b)
  | .dia a b => plain flip [(some a, i + 1)] :: programWith K venv benv flip (i + 1) b
  | .box a b => plain (!flip) [(some a, i + 1)] :: programWith K venv benv flip (i + 1) b
  | .everyone as b => plain (!flip) (as.map fun a => (some a, i + 1)) ::
      programWith K venv benv flip (i + 1) b
  | .common as b => plain (!flip) (as.flatMap fun a => [(some a, i + 1), (some a, i)])
      (2 * (nodes b + 1) + flip.toNat) :: programWith K venv benv flip (i + 1) b
  | .mu x b => plain flip [(none, i + 1)] (2 * (nodes b + 1) + (!flip).toNat) ::
      programWith K venv (fun y => if y = x then some i else benv y) flip (i + 1) b
  | .nu x b => plain flip [(none, i + 1)] (2 * (nodes b + 1) + flip.toNat) ::
      programWith K venv (fun y => if y = x then some i else benv y) flip (i + 1) b

theorem nodes_pos (φ : ModalFormula) : 0 < nodes φ := by
  cases φ <;> simp [nodes] <;> omega

theorem programWith_length (K : KripkeFrame) (venv : VarEnv) (benv : Nat → Option Nat)
    (flip : Bool) (i : Nat) (φ : ModalFormula) :
    (programWith K venv benv flip i φ).length = nodes φ := by
  induction φ generalizing benv flip i with
  | var x => cases h : benv x <;> simp [nodes, programWith, h]
  | _ => simp [nodes, programWith, *] <;> omega

theorem programWith_emptyVarEnv (K : KripkeFrame) (benv : Nat → Option Nat)
    (flip : Bool) (i : Nat) (φ : ModalFormula) :
    programWith K emptyVarEnv benv flip i φ = Evaluation.program K benv flip i φ := by
  induction φ generalizing benv flip i with
  | var x =>
    cases hb : benv x with
    | none =>
      simp only [programWith, Evaluation.program, hb, Option.toList, List.map_nil, plain]
      congr 1; congr 1; funext w; cases flip <;> rfl
    | some j =>
      simp [programWith, Evaluation.program, hb]
  | neg a ih => simp [programWith, Evaluation.program, ih]
  | and a b iha ihb | or a b iha ihb => simp [programWith, Evaluation.program, iha, ihb]
  | dia _ b ih | box _ b ih | everyone _ b ih | common _ b ih =>
    simp [programWith, Evaluation.program, ih]
  | mu _ b ih | nu _ b ih => simp [programWith, Evaluation.program, ih]
  | top | bot | atom _ => rfl

def evalGame (K : KripkeFrame) (venv : VarEnv) (flip : Bool) (φ : ModalFormula) : ParityGame :=
  csr ((programWith K venv (fun _ => none) flip 0 φ).flatMap (rows K))

theorem evalGame_emptyVarEnv (K : KripkeFrame) (φ : ModalFormula) :
    evalGame K emptyVarEnv false φ = evalParityGame K φ := by
  simp [evalGame, evalParityGame, programWith_emptyVarEnv]

theorem evalGame_wf (K : KripkeFrame) (venv : VarEnv) (flip : Bool) (φ : ModalFormula) :
    (evalGame K venv flip φ).WF :=
  csr_wf _

def shiftArc (d : Nat) (a : Arc) : Arc := (a.1, a.2 + d)

def shiftBlock (d : Nat) (b : Block) : Block :=
  { b with arcs := b.arcs.map (shiftArc d) }

private theorem shiftBlock_plain (d : Nat) (p : Bool) (arcs : List Arc) (pr : Nat) :
    shiftBlock d (plain p arcs pr) = plain p (arcs.map (shiftArc d)) pr := rfl

theorem programWith_shift (K : KripkeFrame) (venv : VarEnv) (benv : Nat → Option Nat)
    (flip : Bool) (i d : Nat) (φ : ModalFormula) :
    programWith K venv (fun y => (benv y).map (· + d)) flip (i + d) φ =
      (programWith K venv benv flip i φ).map (shiftBlock d) := by
  induction φ generalizing benv flip i with
  | top | bot | atom _ => rfl
  | var x =>
    cases hb : benv x with
    | none => simp [programWith, hb, shiftBlock]
    | some j => simp [programWith, hb, shiftBlock, plain, shiftArc]
  | neg a ih =>
    have h1 : i + d + 1 = i + 1 + d := by omega
    simp only [programWith, List.map_cons, shiftBlock_plain, List.map_nil, shiftArc, h1]
    exact congrArg _ (ih benv (!flip) (i + 1))
  | and a b iha ihb | or a b iha ihb =>
    simp only [programWith, List.map_cons, List.map_append, shiftBlock_plain, List.map_nil,
      shiftArc]
    have h1 : i + d + 1 = (i + 1) + d := by omega
    have h2 : i + 1 + d + nodes a = (i + 1 + nodes a) + d := by omega
    rw [h1, h2, iha benv flip (i + 1), ihb benv flip (i + 1 + nodes a)]
  | dia _ b ih | box _ b ih =>
    simp only [programWith, List.map_cons, shiftBlock_plain, List.map_nil, shiftArc]
    have h1 : i + d + 1 = (i + 1) + d := by omega
    rw [h1, ih benv flip (i + 1)]
  | everyone as b ih =>
    simp only [programWith, List.map_cons, shiftBlock_plain, List.map_map]
    have h1 : i + d + 1 = (i + 1) + d := by omega
    rw [h1, ih benv flip (i + 1)]
    rfl
  | common as b ih =>
    simp only [programWith, List.map_cons, shiftBlock_plain, List.map_flatMap]
    have h1 : i + d + 1 = (i + 1) + d := by omega
    rw [h1, ih benv flip (i + 1)]
    rfl
  | mu x b ih | nu x b ih =>
    simp only [programWith, List.map_cons, shiftBlock_plain, List.map_nil, shiftArc]
    have h1 : i + d + 1 = (i + 1) + d := by omega
    have hfun : (fun y => if y = x then some (i + d) else (benv y).map (· + d)) =
        (fun y => (if y = x then some i else benv y).map (· + d)) := by
      funext y; by_cases hy : y = x <;> simp [hy]
    rw [h1, hfun, ih (fun y => if y = x then some i else benv y) flip (i + 1)]

/-- Environment congruence: `venv` only matters for free variables NOT bound in `benv`. -/
theorem programWith_congr_unbound (K : KripkeFrame)
    {venv₁ venv₂ : VarEnv} {benv₁ benv₂ : Nat → Option Nat}
    (flip : Bool) (i : Nat) (φ : ModalFormula)
    (hb : ∀ x ∈ φ.freeVars, benv₁ x = benv₂ x)
    (hv : ∀ x ∈ φ.freeVars, benv₁ x = none → venv₁ x = venv₂ x) :
    programWith K venv₁ benv₁ flip i φ = programWith K venv₂ benv₂ flip i φ := by
  induction φ generalizing benv₁ benv₂ flip i with
  | top | bot | atom _ => rfl
  | var x =>
    have hbx := hb x List.mem_cons_self
    cases h1 : benv₁ x with
    | some j => simp [programWith, h1, ← hbx]
    | none =>
      have hvx := hv x List.mem_cons_self h1
      simp [programWith, h1, ← hbx, hvx]
  | neg a ih =>
    simp only [programWith]
    exact congrArg _ (ih (!flip) (i + 1) hb hv)
  | and a b iha ihb | or a b iha ihb =>
    simp only [programWith]
    have ha := iha flip (i + 1)
      (fun x hx => hb x (List.mem_append.mpr (.inl hx)))
      (fun x hx h0 => hv x (List.mem_append.mpr (.inl hx)) h0)
    have hb' := ihb flip (i + 1 + nodes a)
      (fun x hx => hb x (List.mem_append.mpr (.inr hx)))
      (fun x hx h0 => hv x (List.mem_append.mpr (.inr hx)) h0)
    rw [ha, hb']
  | dia _ b ih | box _ b ih | everyone _ b ih | common _ b ih =>
    simp only [programWith]
    exact congrArg _ (ih flip (i + 1) hb hv)
  | mu x b ih | nu x b ih =>
    simp only [programWith]
    refine congrArg _ (ih flip (i + 1) ?_ ?_)
    · intro y hy
      by_cases hyx : y = x
      · simp [hyx]
      · simp [hyx, hb y (List.mem_filter.mpr ⟨hy, decide_eq_true hyx⟩)]
    · intro y hy hnone
      by_cases hyx : y = x
      · simp [hyx] at hnone
      · simp only [hyx, ↓reduceIte] at hnone
        exact hv y (List.mem_filter.mpr ⟨hy, decide_eq_true hyx⟩) hnone

theorem programWith_arcs_bound (K : KripkeFrame) (venv : VarEnv) (benv : Nat → Option Nat)
    (flip : Bool) (i : Nat) (φ : ModalFormula) (hφ : φ.WF K = true)
    (hb : ∀ x ∈ φ.freeVars, ∀ j, benv x = some j → j < i) :
    ∀ b ∈ programWith K venv benv flip i φ, ∀ arc ∈ b.arcs,
      arc.2 < i + nodes φ ∧ ∀ a, arc.1 = some a → a < K.numAgents := by
  induction φ generalizing benv flip i with
  | top | bot | atom _ =>
    intro b hb' arc harc
    simp only [programWith, plain, List.mem_singleton] at hb'
    subst hb'; cases harc
  | var x =>
    intro b hb' arc harc
    cases hbx : benv x with
    | none =>
      simp only [programWith, hbx, List.mem_singleton] at hb'
      subst hb'; cases harc
    | some j =>
      simp only [programWith, hbx, plain, List.mem_singleton] at hb'
      subst hb'
      simp only [List.mem_singleton] at harc
      subst harc
      have hj := hb x List.mem_cons_self j hbx
      exact ⟨by simp [nodes]; omega, fun _ h => by cases h⟩
  | neg a ih =>
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hφ
    intro b hb' arc harc
    simp only [programWith, List.mem_cons] at hb'
    rcases hb' with rfl | hb'
    · simp only [plain, List.mem_singleton] at harc; subst harc
      have := nodes_pos a
      exact ⟨by simp [nodes]; omega, fun _ h => by cases h⟩
    · have hrec := ih benv (!flip) (i + 1) hφ.2
        (fun x hx j hj => Nat.lt_trans (hb x hx j hj) (Nat.lt_succ_self i)) b hb' arc harc
      exact ⟨by simp [nodes]; omega, hrec.2⟩
  | and a b iha ihb | or a b iha ihb =>
    simp only [ModalFormula.WF, Bool.and_eq_true] at hφ
    intro blk hblk arc harc
    simp only [programWith, List.mem_cons, List.mem_append] at hblk
    rcases hblk with rfl | hblk | hblk
    · simp only [plain, List.mem_cons, List.not_mem_nil, or_false] at harc
      have := nodes_pos a; have := nodes_pos b
      rcases harc with rfl | rfl <;>
        exact ⟨by simp [nodes]; omega, fun _ h => by cases h⟩
    · have hrec := iha benv flip (i + 1) hφ.1
        (fun x hx j hj => Nat.lt_trans (hb x (List.mem_append.mpr (.inl hx)) j hj) (Nat.lt_succ_self i))
        blk hblk arc harc
      exact ⟨by simp [nodes]; omega, hrec.2⟩
    · have hrec := ihb benv flip (i + 1 + nodes a) hφ.2
        (fun x hx j hj => by
          have := hb x (List.mem_append.mpr (.inr hx)) j hj; omega)
        blk hblk arc harc
      exact ⟨by simp [nodes]; omega, hrec.2⟩
  | dia a b ih | box a b ih =>
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hφ
    intro blk hblk arc harc
    simp only [programWith, List.mem_cons] at hblk
    rcases hblk with rfl | hblk
    · simp only [plain, List.mem_singleton] at harc; subst harc
      have := nodes_pos b
      exact ⟨by simp [nodes]; omega, fun _ h => by cases h; exact hφ.1⟩
    · have hrec := ih benv flip (i + 1) hφ.2
        (fun x hx j hj => Nat.lt_trans (hb x hx j hj) (Nat.lt_succ_self i)) blk hblk arc harc
      exact ⟨by simp [nodes]; omega, hrec.2⟩
  | everyone as b ih =>
    simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hφ
    intro blk hblk arc harc
    simp only [programWith, List.mem_cons] at hblk
    rcases hblk with rfl | hblk
    · simp only [plain, List.mem_map] at harc
      obtain ⟨a, ha, rfl⟩ := harc
      have := nodes_pos b
      exact ⟨by simp [nodes]; omega, fun _ h => by cases h; exact hφ.1 a ha⟩
    · have hrec := ih benv flip (i + 1) hφ.2
        (fun x hx j hj => Nat.lt_trans (hb x hx j hj) (Nat.lt_succ_self i)) blk hblk arc harc
      exact ⟨by simp [nodes]; omega, hrec.2⟩
  | common as b ih =>
    classical
    simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hφ
    intro blk hblk arc harc
    simp only [programWith, List.mem_cons] at hblk
    rcases hblk with rfl | hblk
    · simp only [plain, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at harc
      obtain ⟨a, ha, rfl | rfl⟩ := harc
      · have := nodes_pos b
        exact ⟨by simp [nodes]; omega, fun _ h => by cases h; exact hφ.1 a ha⟩
      · have := nodes_pos b
        exact ⟨by simp [nodes]; omega, fun _ h => by cases h; exact hφ.1 a ha⟩
    · have hrec := ih benv flip (i + 1) hφ.2
        (fun x hx j hj => Nat.lt_trans (hb x hx j hj) (Nat.lt_succ_self i)) blk hblk arc harc
      exact ⟨by simp [nodes]; omega, hrec.2⟩
  | mu x b ih | nu x b ih =>
    simp only [ModalFormula.WF] at hφ
    intro blk hblk arc harc
    simp only [programWith, List.mem_cons] at hblk
    rcases hblk with rfl | hblk
    · simp only [plain, List.mem_singleton] at harc; subst harc
      have := nodes_pos b
      exact ⟨by simp [nodes]; omega, fun _ h => by cases h⟩
    · have hrec := ih (fun y => if y = x then some i else benv y) flip (i + 1) hφ
        (fun y hy j hj => by
          by_cases hyx : y = x
          · simp only [hyx, ↓reduceIte, Option.some.injEq] at hj; omega
          · simp only [hyx, ↓reduceIte] at hj
            exact Nat.lt_trans (hb y (List.mem_filter.mpr ⟨hy, decide_eq_true hyx⟩) j hj)
              (Nat.lt_succ_self i))
        blk hblk arc harc
      exact ⟨by simp [nodes]; omega, hrec.2⟩

/-- Every block generated by `programWith` for `φ` has priority strictly below `2 * (nodes φ + 1)`. -/
theorem programWith_prio_lt (K : KripkeFrame) (venv : VarEnv) (benv : Nat → Option Nat)
    (flip : Bool) (i : Nat) (φ : ModalFormula) :
    ∀ b ∈ programWith K venv benv flip i φ, b.priority < 2 * (nodes φ + 1) := by
  induction φ generalizing benv flip i with
  | top | bot | atom _ =>
    intro b hb; simp only [programWith, plain, List.mem_singleton] at hb; subst hb; simp [nodes]
  | var x =>
    intro b hb; cases h : benv x <;>
      (simp only [programWith, h, plain, List.mem_singleton] at hb; subst hb; simp [nodes])
  | neg a ih =>
    intro b hb; simp only [programWith, List.mem_cons] at hb
    rcases hb with rfl | hb
    · simp [plain, nodes]
    · have := ih benv (!flip) (i + 1) b hb; simp [nodes]; omega
  | and a b iha ihb | or a b iha ihb =>
    intro blk hblk; simp only [programWith, List.mem_cons, List.mem_append] at hblk
    rcases hblk with rfl | hblk | hblk
    · simp [plain, nodes]
    · have := iha benv flip (i + 1) blk hblk; simp [nodes]; omega
    · have := ihb benv flip (i + 1 + nodes a) blk hblk; simp [nodes]; omega
  | dia _ b ih | box _ b ih | everyone _ b ih =>
    intro blk hblk; simp only [programWith, List.mem_cons] at hblk
    rcases hblk with rfl | hblk
    · simp [plain, nodes]
    · have := ih benv flip (i + 1) blk hblk; simp [nodes]; omega
  | common _ b ih =>
    intro blk hblk; simp only [programWith, List.mem_cons] at hblk
    rcases hblk with rfl | hblk
    · simp only [plain, nodes]; cases flip <;> simp <;> omega
    · have := ih benv flip (i + 1) blk hblk; simp [nodes]; omega
  | mu _ b ih | nu _ b ih =>
    intro blk hblk; simp only [programWith, List.mem_cons] at hblk
    rcases hblk with rfl | hblk
    · simp only [plain, nodes]; cases flip <;> simp <;> omega
    · have := ih _ flip (i + 1) blk hblk; simp [nodes]; omega

/-- Binder-lifted environment: maps outer-bound variables by `+1` and binds free `x` to `some 0`. -/
def bindLift (x : Nat) (benv : Nat → Option Nat) (y : Nat) : Option Nat :=
  match benv y with
  | some j => some (j + 1)
  | none => if y = x then some 0 else none

/-- Exact block-by-block correspondence between the body of a binder (`μ x. ψ` / `ν x. ψ`)
and the unfolded body with `venv[x := S]` (valid for all well-formed `ψ`, including shadowing
and nested closed negations). -/
theorem binder_blocks_match (K : KripkeFrame) (venv : VarEnv) (S : WorldPred)
    (x : Nat) (benv : Nat → Option Nat) (flip : Bool) (i : Nat)
    (ψ : ModalFormula) (hψ : ψ.WF K = true) :
    ∀ k (hk₁ : k < (programWith K venv (bindLift x benv) flip (i + 1) ψ).length)
        (hk₂ : k < (programWith K (updateVarEnv venv x S) benv flip i ψ).length),
      (programWith K venv (bindLift x benv) flip (i + 1) ψ)[k] =
        shiftBlock 1 (programWith K (updateVarEnv venv x S) benv flip i ψ)[k] ∨
      ((programWith K venv (bindLift x benv) flip (i + 1) ψ)[k] = plain flip [(none, 0)] ∧
        (programWith K (updateVarEnv venv x S) benv flip i ψ)[k] = ⟨fun w => S w != flip, 0, []⟩) := by
  induction ψ generalizing benv flip i with
  | top | bot | atom _ =>
    intro k hk₁ hk₂
    have hk0 : k = 0 := by simp [programWith] at hk₁; omega
    subst hk0; left; rfl
  | var y =>
    intro k hk₁ hk₂
    have hk0 : k = 0 := by cases h : benv y <;> (simp [programWith, h] at hk₂; omega)
    subst hk0
    cases h : benv y with
    | some j =>
      left; simp [programWith, bindLift, h, shiftBlock, plain, shiftArc]
    | none =>
      by_cases hyx : y = x
      · subst hyx; right; simp [programWith, bindLift, h, updateVarEnv]
      · left; simp [programWith, bindLift, h, hyx, updateVarEnv, shiftBlock]
  | neg a _ =>
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hψ
    intro k hk₁ hk₂
    left
    have hEq : programWith K venv (bindLift x benv) (!flip) (i + 1 + 1) a =
        (programWith K (updateVarEnv venv x S) benv (!flip) (i + 1) a).map (shiftBlock 1) := by
      have h1 := programWith_congr_unbound K (!flip) (i + 1 + 1) a
        (venv₁ := venv) (venv₂ := updateVarEnv venv x S)
        (benv₁ := bindLift x benv) (benv₂ := fun y => (benv y).map (· + 1))
        (fun z hz => by rw [hψ.1] at hz; cases hz)
        (fun z hz _ => by rw [hψ.1] at hz; cases hz)
      exact h1.trans (programWith_shift K (updateVarEnv venv x S) benv (!flip) (i + 1) 1 a)
    cases k with
    | zero => simp [programWith, shiftBlock, plain, shiftArc]
    | succ k =>
      simp only [programWith, List.getElem_cons_succ, hEq, List.getElem_map]
  | and a b iha ihb | or a b iha ihb =>
    simp only [ModalFormula.WF, Bool.and_eq_true] at hψ
    intro k hk₁ hk₂
    cases k with
    | zero => left; simp [programWith, shiftBlock, plain, shiftArc]; omega
    | succ k =>
      simp only [programWith, List.getElem_cons_succ]
      have hlen₁ := programWith_length K venv (bindLift x benv) flip (i + 1 + 1) a
      have hlen₂ := programWith_length K (updateVarEnv venv x S) benv flip (i + 1) a
      by_cases hka : k < nodes a
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        exact iha benv flip (i + 1) hψ.1 k (by omega) (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [hlen₁, hlen₂]
        have hidx : i + 1 + 1 + nodes a = (i + 1 + nodes a) + 1 := by omega
        have hk' : k - nodes a < nodes b := by
          simp [programWith, programWith_length] at hk₂; omega
        have hrec := ihb benv flip (i + 1 + nodes a) hψ.2 (k - nodes a)
          (by rw [programWith_length]; exact hk') (by rw [programWith_length]; exact hk')
        simpa only [hidx] using hrec
  | dia a b ih | box a b ih =>
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hψ
    intro k hk₁ hk₂
    cases k with
    | zero => left; simp [programWith, shiftBlock, plain, shiftArc]
    | succ k =>
      simp only [programWith, List.getElem_cons_succ]
      exact ih benv flip (i + 1) hψ.2 k (by simpa [programWith] using hk₁)
        (by simpa [programWith] using hk₂)
  | everyone as b ih =>
    simp only [ModalFormula.WF, Bool.and_eq_true] at hψ
    intro k hk₁ hk₂
    cases k with
    | zero =>
      left
      simp only [programWith, List.getElem_cons_zero, shiftBlock_plain, List.map_map]
      rfl
    | succ k =>
      simp only [programWith, List.getElem_cons_succ]
      exact ih benv flip (i + 1) hψ.2 k (by simpa [programWith] using hk₁)
        (by simpa [programWith] using hk₂)
  | common as b ih =>
    simp only [ModalFormula.WF, Bool.and_eq_true] at hψ
    intro k hk₁ hk₂
    cases k with
    | zero =>
      left
      simp only [programWith, List.getElem_cons_zero, shiftBlock_plain, List.map_flatMap]
      rfl
    | succ k =>
      simp only [programWith, List.getElem_cons_succ]
      exact ih benv flip (i + 1) hψ.2 k (by simpa [programWith] using hk₁)
        (by simpa [programWith] using hk₂)
  | mu z b ih | nu z b ih =>
    simp only [ModalFormula.WF] at hψ
    intro k hk₁ hk₂
    cases k with
    | zero => left; simp [programWith, shiftBlock, plain, shiftArc]
    | succ k =>
      simp only [programWith, List.getElem_cons_succ]
      have hfun : (fun y => if y = z then some (i + 1) else bindLift x benv y) =
          bindLift x (fun y => if y = z then some i else benv y) := by
        funext y; by_cases hyz : y = z <;> simp [hyz, bindLift]
      have hk1' : k < (programWith K venv (bindLift x (fun y => if y = z then some i else benv y))
          flip (i + 1 + 1) b).length := by
        rw [programWith_length]; simpa [programWith, programWith_length] using hk₁
      have hk2' : k < (programWith K (updateVarEnv venv x S) (fun y => if y = z then some i else benv y)
          flip (i + 1) b).length := by
        rw [programWith_length]; simpa [programWith, programWith_length] using hk₂
      simpa only [hfun] using ih (fun y => if y = z then some i else benv y) flip (i + 1) hψ k hk1' hk2'

/-! ## 2. Block-Indexed CSR Accessors -/

private theorem rows_length (K : KripkeFrame) (b : Block) :
    (rows K b).length = K.numWorlds := by
  simp [rows, worlds]

theorem flatMap_rows_length (K : KripkeFrame) (bs : List Block) :
    (bs.flatMap (rows K)).length = bs.length * K.numWorlds := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons, List.length_append, rows_length, ih, List.length_cons, Nat.succ_mul]
    omega

theorem flatMap_rows_get (K : KripkeFrame) (bs : List Block) (b w : Nat)
    (hb : b < bs.length) (hw : w < K.numWorlds) :
    (bs.flatMap (rows K))[b * K.numWorlds + w]'(by
      rw [flatMap_rows_length]
      have := Nat.mul_le_mul_right K.numWorlds (Nat.succ_le_of_lt hb)
      rw [Nat.succ_mul] at this; omega) =
    Row.mk (bs[b].player w) bs[b].priority (bs[b].arcs.flatMap (stepTo K w)) := by
  induction bs generalizing b with
  | nil => simp at hb
  | cons hd tl ih =>
    cases b with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [rows_length]; exact hw)]
      simp [rows, worlds]
    | succ b =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [rows_length, Nat.succ_mul]; omega)]
      have hidx : (b + 1) * K.numWorlds + w - (rows K hd).length = b * K.numWorlds + w := by
        rw [rows_length, Nat.succ_mul]; omega
      simp only [hidx]
      exact ih b (by simpa using hb)

theorem stepTo_lt {K : KripkeFrame} (hK : K.WF) {w n : Nat} (hw : w < K.numWorlds)
    {arc : Arc} (ht : arc.2 < n) (hag : ∀ a, arc.1 = some a → a < K.numAgents)
    {u : Nat} (hu : u ∈ stepTo K w arc) : u < n * K.numWorlds := by
  rcases arc with ⟨op, t⟩
  dsimp only at ht hag
  have hmul : (t + 1) * K.numWorlds ≤ n * K.numWorlds :=
    Nat.mul_le_mul_right K.numWorlds (Nat.succ_le_of_lt ht)
  rw [Nat.succ_mul] at hmul
  cases op with
  | none =>
    simp only [stepTo, List.map_cons, List.map_nil, List.mem_singleton] at hu
    omega
  | some a =>
    have ha := hag a rfl
    simp only [stepTo, ha, ↓reduceIte, List.mem_map] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    have hu'lt := (hK a ha w hw).2 u' hu'
    omega

theorem stepTo_shiftArc (K : KripkeFrame) (w d : Nat) (arc : Arc) :
    stepTo K w (shiftArc d arc) = (stepTo K w arc).map (fun u => d * K.numWorlds + u) := by
  rcases arc with ⟨op, t⟩
  simp only [stepTo, shiftArc, List.map_map]
  congr 1; funext u
  simp only [Function.comp, Nat.add_mul]; omega

theorem blockGame_numVerts (K : KripkeFrame) (bs : List Block) :
    (csr (bs.flatMap (rows K))).numVerts = bs.length * K.numWorlds := by
  rw [csr_numVerts, flatMap_rows_length]

theorem blockGame_own (K : KripkeFrame) (bs : List Block) {b w : Nat}
    (hb : b < bs.length) (hw : w < K.numWorlds) :
    (csr (bs.flatMap (rows K))).own (b * K.numWorlds + w) = bs[b].player w := by
  have hlt : b * K.numWorlds + w < (bs.flatMap (rows K)).length := by
    rw [flatMap_rows_length]
    have := Nat.mul_le_mul_right K.numWorlds (Nat.succ_le_of_lt hb)
    rw [Nat.succ_mul] at this; omega
  rw [csr_own _ hlt, flatMap_rows_get K bs b w hb hw]

theorem blockGame_pr (K : KripkeFrame) (bs : List Block) {b w : Nat}
    (hb : b < bs.length) (hw : w < K.numWorlds) :
    (csr (bs.flatMap (rows K))).pr (b * K.numWorlds + w) = bs[b].priority := by
  have hlt : b * K.numWorlds + w < (bs.flatMap (rows K)).length := by
    rw [flatMap_rows_length]
    have := Nat.mul_le_mul_right K.numWorlds (Nat.succ_le_of_lt hb)
    rw [Nat.succ_mul] at this; omega
  rw [csr_pr _ hlt, flatMap_rows_get K bs b w hb hw]

theorem blockGame_adj {K : KripkeFrame} (hK : K.WF) (bs : List Block) {b w : Nat}
    (hb : b < bs.length) (hw : w < K.numWorlds)
    (harcs : ∀ arc ∈ bs[b].arcs, arc.2 < bs.length ∧ ∀ a, arc.1 = some a → a < K.numAgents) :
    (csr (bs.flatMap (rows K))).adj (b * K.numWorlds + w) =
      bs[b].arcs.flatMap (stepTo K w) := by
  have hlt : b * K.numWorlds + w < (bs.flatMap (rows K)).length := by
    rw [flatMap_rows_length]
    have := Nat.mul_le_mul_right K.numWorlds (Nat.succ_le_of_lt hb)
    rw [Nat.succ_mul] at this; omega
  rw [csr_adj _ hlt, flatMap_rows_get K bs b w hb hw]
  dsimp only
  apply List.filter_eq_self.mpr
  intro u hu
  obtain ⟨arc, harc, hstep⟩ := List.mem_flatMap.mp hu
  obtain ⟨ht, hag⟩ := harcs arc harc
  rw [flatMap_rows_length]
  exact decide_eq_true (stepTo_lt hK hw ht hag hstep)

/-! ## 3. General Parity-Game Combinators (`Wins`) -/

theorem wins_compl {G : ParityGame} (wf : G.WF) {p : Bool} {v : Nat} (hv : v < G.numVerts) :
    Wins G (!p) v ↔ ¬ Wins G p v := by
  have h := solveParityCertifying_complete wf
  rw [← winner_iff h hv, ← winner_iff h hv]
  cases (solveParityCertifying G).w v <;> cases p <;> decide

theorem wins_global_strat {G : ParityGame} (wf : G.WF) (p : Bool) :
    ∃ σ : Nat → Nat,
      (∀ u, u < G.numVerts → Wins G p u → G.own u = p → σ u ∈ G.adj u) ∧
      (∀ u w, u < G.numVerts → Wins G p u → w ∈ G.adj u →
        (G.own u = p → w = σ u) → Wins G p w) ∧
      (∀ π : Nat → Nat, π 0 < G.numVerts → Wins G p (π 0) →
        (∀ k, π (k + 1) ∈ G.adj (π k) ∧ (G.own (π k) = p → π (k + 1) = σ (π k))) →
        ∀ x, Limsup G π x → side x = p) := by
  let C := solveParityCertifying G
  have h := solveParityCertifying_complete wf
  refine ⟨C.move, ?_, ?_, ?_⟩
  · intro u hu hw ho
    exact positional_move h ⟨hu, (winner_iff h hu).mpr hw⟩ ho
  · intro u w hu hw hedge hσ
    have hreg := (active h ⟨hu, (winner_iff h hu).mpr hw⟩ ⟨hedge, hσ⟩).1
    exact (winner_iff h hreg.1).mp hreg.2
  · intro π h0 hw hstep x hl
    exact limsup_winner h ⟨h0, (winner_iff h h0).mpr hw⟩ (fun k => ⟨(hstep k).1, (hstep k).2⟩) hl

theorem limsup_shift {G : ParityGame} {π : Nat → Nat} {x : Nat} (d : Nat) :
    Limsup G (fun t => π (d + t)) x ↔ Limsup G π x := by
  constructor
  · rintro ⟨hinf, N, hmx⟩
    refine ⟨fun M => ?_, d + N, fun k hk => ?_⟩
    · obtain ⟨k, hk, hpr⟩ := hinf M
      exact ⟨d + k, by omega, hpr⟩
    · have : k = d + (k - d) := by omega
      rw [this]; exact hmx (k - d) (by omega)
  · rintro ⟨hinf, N, hmx⟩
    refine ⟨fun M => ?_, N, fun k hk => hmx (d + k) (by omega)⟩
    obtain ⟨k, hk, hpr⟩ := hinf (d + M)
    refine ⟨k - d, by omega, ?_⟩
    dsimp only
    have : d + (k - d) = k := by omega
    rwa [this]

theorem wins_step_own {G : ParityGame} (wf : G.WF) {p : Bool} {v : Nat}
    (hv : v < G.numVerts) (ho : G.own v = p) :
    Wins G p v ↔ ∃ u ∈ G.adj v, Wins G p u := by
  obtain ⟨σ, hmove, hclosed, hwin⟩ := wins_global_strat wf p
  constructor
  · intro hw
    exact ⟨σ v, hmove v hv hw ho, hclosed v (σ v) hv hw (hmove v hv hw ho) (fun _ => rfl)⟩
  · rintro ⟨u₀, hu₀, hwu₀⟩
    by_cases halready : Wins G p v
    · exact halready
    let R : Nat → Prop := fun z => z = v ∨ (z < G.numVerts ∧ Wins G p z)
    let σ' : Nat → Nat := fun z => if z = v then u₀ else σ z
    refine ⟨σ', R, Or.inl rfl, ?_, ?_, ?_, ?_⟩
    · intro z hz; rcases hz with rfl | ⟨hlt, _⟩ <;> assumption
    · intro z hz hzo
      rcases hz with rfl | ⟨hlt, hwz⟩
      · simp [σ', hu₀]
      · have hne : z ≠ v := fun he => halready (he ▸ hwz)
        simp only [σ', hne, ↓reduceIte]
        exact hmove z hlt hwz hzo
    · intro z w hz hedge hσ'
      rcases hz with rfl | ⟨hlt, hwz⟩
      · have hwEq : w = u₀ := by simpa [σ'] using hσ' ho
        subst hwEq
        exact Or.inr ⟨ParityGame.closed wf hv hu₀, hwu₀⟩
      · have hne : z ≠ v := fun he => halready (he ▸ hwz)
        have hσz : G.own z = p → w = σ z := fun hzo => by simpa [σ', hne] using hσ' hzo
        exact Or.inr ⟨ParityGame.closed wf hlt hedge, hclosed z w hlt hwz hedge hσz⟩
    · intro π h0 hst x hl
      have h1Eq : π 1 = u₀ := by
        have := (hst 0).2 (by rw [h0]; exact ho)
        simpa [σ', h0] using this
      have htailW : ∀ k, π (1 + k) < G.numVerts ∧ Wins G p (π (1 + k)) := by
        intro k
        induction k with
        | zero =>
          simp only [Nat.add_zero, h1Eq]
          exact ⟨ParityGame.closed wf hv hu₀, hwu₀⟩
        | succ k ih =>
          have hne : π (1 + k) ≠ v := fun he => halready (he ▸ ih.2)
          have hstep := hst (1 + k)
          have hσk : G.own (π (1 + k)) = p → π (1 + k + 1) = σ (π (1 + k)) := fun hzo => by
            simpa [σ', hne] using hstep.2 hzo
          exact ⟨ParityGame.closed wf ih.1 hstep.1, hclosed _ _ ih.1 ih.2 hstep.1 hσk⟩
      have htailSt : ∀ k, π (1 + (k + 1)) ∈ G.adj (π (1 + k)) ∧
          (G.own (π (1 + k)) = p → π (1 + (k + 1)) = σ (π (1 + k))) := by
        intro k
        have hne : π (1 + k) ≠ v := fun he => halready (he ▸ (htailW k).2)
        have hstep := hst (1 + k)
        have hidx : 1 + (k + 1) = 1 + k + 1 := by omega
        rw [hidx]
        refine ⟨hstep.1, fun hzo => ?_⟩
        simpa [σ', hne] using hstep.2 hzo
      exact hwin (fun t => π (1 + t)) (htailW 0).1 (htailW 0).2 htailSt x
        ((limsup_shift 1).mpr hl)

theorem wins_step_opp {G : ParityGame} (wf : G.WF) {p : Bool} {v : Nat}
    (hv : v < G.numVerts) (ho : G.own v ≠ p) :
    Wins G p v ↔ ∀ u ∈ G.adj v, Wins G p u := by
  have ho' : G.own v = !p := by revert ho; cases G.own v <;> cases p <;> decide
  rw [show p = !(!p) by cases p <;> rfl, wins_compl wf hv, wins_step_own wf hv ho']
  simp only [not_exists, not_and]
  constructor
  · intro h u hu
    exact (wins_compl wf (ParityGame.closed wf hv hu)).mpr (h u hu)
  · intro h u hu
    exact (wins_compl wf (ParityGame.closed wf hv hu)).mp (h u hu)

theorem wins_terminal {G : ParityGame} (wf : G.WF) {p : Bool} {v : Nat}
    (hv : v < G.numVerts) (hadj : G.adj v = []) :
    Wins G p v ↔ G.own v ≠ p := by
  by_cases ho : G.own v = p
  · rw [wins_step_own wf hv ho, hadj]; simp [ho]
  · rw [wins_step_opp wf hv ho, hadj]; simp [ho]

/-- Closed shifted subgame invariance: embedding a self-contained game `H` at vertex offset
`off` inside `G` preserves exact winning regions for both players. -/
theorem wins_closed_subgame {G H : ParityGame} (wfG : G.WF) (wfH : H.WF)
    {off : Nat} (hle : off + H.numVerts ≤ G.numVerts)
    (hown : ∀ u < H.numVerts, G.own (off + u) = H.own u)
    (hpr : ∀ u < H.numVerts, G.pr (off + u) = H.pr u)
    (hadj : ∀ u < H.numVerts, G.adj (off + u) = (H.adj u).map (off + ·))
    {p : Bool} {u : Nat} (hu : u < H.numVerts) :
    Wins G p (off + u) ↔ Wins H p u := by
  constructor
  · rintro ⟨σ, R, hRu, hRlt, hRmove, hRclosed, hRwin⟩
    refine ⟨fun x => σ (off + x) - off, fun x => x < H.numVerts ∧ R (off + x), ⟨hu, hRu⟩,
      fun _ h => h.1, ?_, ?_, ?_⟩
    · intro x ⟨hx, hRx⟩ hox
      dsimp only
      have hmv := hRmove (off + x) hRx (by rw [hown x hx]; exact hox)
      rw [hadj x hx, List.mem_map] at hmv
      obtain ⟨y, hy, heq⟩ := hmv
      have : σ (off + x) - off = y := by omega
      rwa [this]
    · intro x y ⟨hx, hRx⟩ hy hσ
      dsimp only at hσ
      refine ⟨ParityGame.closed wfH hx hy, ?_⟩
      apply hRclosed (off + x) (off + y) hRx (by rw [hadj x hx]; exact List.mem_map_of_mem hy)
      intro hox
      rw [hown x hx] at hox
      have hmv := hRmove (off + x) hRx (by rw [hown x hx]; exact hox)
      rw [hadj x hx, List.mem_map] at hmv
      obtain ⟨y', _, heq⟩ := hmv
      have hye := hσ hox
      omega
    · intro π hπ0 hst x hl
      dsimp only at hst
      have hlt : ∀ k, π k < H.numVerts := by
        intro k
        induction k with
        | zero => rw [hπ0]; exact hu
        | succ k ih => exact ParityGame.closed wfH ih (hst k).1
      have hRall : ∀ k, R (off + π k) := by
        intro k
        induction k with
        | zero => rw [hπ0]; exact hRu
        | succ k ih =>
          apply hRclosed (off + π k) (off + π (k + 1)) ih
            (by rw [hadj _ (hlt k)]; exact List.mem_map_of_mem (hst k).1)
          intro hox
          rw [hown _ (hlt k)] at hox
          have hmv := hRmove (off + π k) ih (by rw [hown _ (hlt k)]; exact hox)
          rw [hadj _ (hlt k), List.mem_map] at hmv
          obtain ⟨y', _, heq⟩ := hmv
          have := (hst k).2 hox
          omega
      apply hRwin (fun k => off + π k) (by rw [hπ0])
      · intro k
        refine ⟨by rw [hadj _ (hlt k)]; exact List.mem_map_of_mem (hst k).1, fun hox => ?_⟩
        rw [hown _ (hlt k)] at hox
        have hmv := hRmove (off + π k) (hRall k) (by rw [hown _ (hlt k)]; exact hox)
        rw [hadj _ (hlt k), List.mem_map] at hmv
        obtain ⟨y', _, heq⟩ := hmv
        have := (hst k).2 hox
        omega
      · obtain ⟨hinf, N, hmx⟩ := hl
        refine ⟨fun M => ?_, N, fun k hk => by rw [hpr _ (hlt k)]; exact hmx k hk⟩
        obtain ⟨k, hk, hpk⟩ := hinf M
        exact ⟨k, hk, by rw [hpr _ (hlt k)]; exact hpk⟩
  · rintro ⟨σ, R, hRu, hRlt, hRmove, hRclosed, hRwin⟩
    refine ⟨fun x => off + σ (x - off), fun x => off ≤ x ∧ R (x - off),
      ⟨Nat.le_add_right _ _, by simpa using hRu⟩, ?_, ?_, ?_, ?_⟩
    · intro x ⟨hge, hRx⟩
      have := hRlt (x - off) hRx; omega
    · intro x ⟨hge, hRx⟩ hox
      dsimp only
      have hlt := hRlt (x - off) hRx
      have heq : off + (x - off) = x := by omega
      have hsub : x - off = x - off := rfl
      rw [← heq] at hox
      have hmv := hRmove (x - off) hRx (by rwa [← hown _ hlt])
      rw [← heq, hadj _ hlt]
      simpa only [Nat.add_sub_cancel_left] using List.mem_map_of_mem (f := (off + ·)) hmv
    · intro x y ⟨hge, hRx⟩ hy hσ
      dsimp only at hσ
      have hlt := hRlt (x - off) hRx
      have heq : off + (x - off) = x := by omega
      rw [← heq, hadj _ hlt, List.mem_map] at hy
      obtain ⟨y', hy', rfl⟩ := hy
      refine ⟨Nat.le_add_right _ _, ?_⟩
      simp only [Nat.add_sub_cancel_left]
      apply hRclosed (x - off) y' hRx hy'
      intro hox
      have hσ' := hσ (by rw [← heq, hown _ hlt]; exact hox)
      omega
    · intro π hπ0 hst x hl
      dsimp only at hst
      have hRg : ∀ k, off ≤ π k ∧ R (π k - off) := by
        intro k
        induction k with
        | zero => rw [hπ0]; exact ⟨Nat.le_add_right _ _, by simpa using hRu⟩
        | succ k ih =>
          have hlt := hRlt (π k - off) ih.2
          have heq : off + (π k - off) = π k := by omega
          have hy := (hst k).1
          rw [← heq, hadj _ hlt, List.mem_map] at hy
          obtain ⟨y', hy', hyEq⟩ := hy
          rw [← hyEq]
          refine ⟨Nat.le_add_right _ _, ?_⟩
          simp only [Nat.add_sub_cancel_left]
          apply hRclosed (π k - off) y' ih.2 hy'
          intro hox
          have := (hst k).2 (by rw [← heq, hown _ hlt]; exact hox)
          omega
      apply hRwin (fun k => π k - off) (by rw [hπ0]; omega)
      · intro k
        have hge := (hRg k).1
        have hlt := hRlt (π k - off) (hRg k).2
        have heq : off + (π k - off) = π k := by omega
        have hy := (hst k).1
        rw [← heq, hadj _ hlt, List.mem_map] at hy
        obtain ⟨y', hy', hyEq⟩ := hy
        refine ⟨by rw [← hyEq, Nat.add_sub_cancel_left]; exact hy', fun hox => ?_⟩
        have := (hst k).2 (by rw [← heq, hown _ hlt]; exact hox)
        omega
      · obtain ⟨hinf, N, hmx⟩ := hl
        have hprk : ∀ k, H.pr (π k - off) = G.pr (π k) := by
          intro k
          have hge := (hRg k).1
          have hlt := hRlt (π k - off) (hRg k).2
          have heq : off + (π k - off) = π k := by omega
          rw [← hpr _ hlt, heq]
        refine ⟨fun M => ?_, N, fun k hk => by rw [hprk k]; exact hmx k hk⟩
        obtain ⟨k, hk, hpk⟩ := hinf M
        exact ⟨k, hk, by rw [hprk k]; exact hpk⟩

/-! ### Knaster–Tarski Binder Bridge (`wins_binder_lfp` & `wins_binder_gfp`) -/

/-- Structural interface linking a binder game `G` (block 0 = binder with dominating priority `P`,
blocks `1..m` = body) to the family of unfolded games `G_S` where free occurrences of the bound
variable are replaced by terminal oracle positions governed by `S : WorldPred`. -/
structure BinderEnv (N m P : Nat) (flip : Bool)
    (G : ParityGame) (G_S : WorldPred → ParityGame) : Prop where
  wfG : G.WF
  wfS : ∀ S, (G_S S).WF
  sizeG : G.numVerts = (1 + m) * N
  sizeS : ∀ S, (G_S S).numVerts = m * N
  head_own : ∀ w < N, G.own w = flip
  head_pr : ∀ w < N, G.pr w = P
  head_adj : ∀ w < N, G.adj w = [N + w]
  body_pr_lt : ∀ v, v < m * N → G.pr (N + v) < P
  body_match : ∀ v, v < m * N →
    (∀ S, G.own (N + v) = (G_S S).own v ∧ G.pr (N + v) = (G_S S).pr v ∧
      G.adj (N + v) = ((G_S S).adj v).map (N + ·)) ∨
    (∃ u, u < N ∧ G.own (N + v) = flip ∧ G.adj (N + v) = [u] ∧
      ∀ S, (G_S S).own v = (S u != flip) ∧ (G_S S).adj v = [])

private theorem bne_flip_iff (b flip : Bool) : ((b != flip) ≠ flip) ↔ b = true := by
  cases b <;> cases flip <;> decide

private theorem bne_flip_eq_iff (b flip : Bool) : ((b != flip) = flip) ↔ b = false := by
  cases b <;> cases flip <;> decide

/-- **Least-Fixpoint Binder Bridge (`wins_binder_lfp`)**:
When the binder's dominating priority `P` belongs to `!flip` (i.e., `side P = !flip`,
covering `.mu` at both `flip = false` and `flip = true`), player `flip`'s winning set at
block 0 equals `iterBot F N` (the Knaster–Tarski least fixpoint). -/
theorem wins_binder_lfp {N m P : Nat} {flip : Bool}
    {G : ParityGame} {G_S : WorldPred → ParityGame}
    (B : BinderEnv N m P flip G G_S)
    (hside : side P = !flip)
    {F : WorldPred → WorldPred} (hFmono : MonotoneOn N F)
    (hFeq : ∀ S w, w < N → (Wins (G_S S) flip w ↔ F S w = true))
    (hm : 0 < m) :
    ∀ w < N, Wins G flip w ↔ iterBot F N w = true := by
  classical
  have hNG : N ≤ G.numVerts := by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega
  have hNS : ∀ S, N ≤ (G_S S).numVerts := by
    intro S; rw [B.sizeS S]
    have := Nat.mul_le_mul_right N hm; omega
  obtain ⟨hFix, hLeast⟩ := iterBot_is_least_fixpoint hFmono
  -- Direction 1 (`→`): For any pre-fixpoint `S` (`F S ⊆ S`), `Wins G flip ⊆ S`.
  have hLePre : ∀ S : WorldPred, SubPred N (F S) S → ∀ w < N, Wins G flip w → S w = true := by
    intro S hPre w hw hWin
    apply Classical.byContradiction; intro hSwF
    have hSw : S w = false := by cases h : S w <;> simp_all
    obtain ⟨τ, hτmove, hτclosed, hτwin⟩ := wins_global_strat (B.wfS S) (!flip)
    let R : Nat → Prop := fun z =>
      (z < N ∧ S z = false) ∨ (N ≤ z ∧ z - N < m * N ∧ Wins (G_S S) (!flip) (z - N))
    let σ : Nat → Nat := fun z => N + τ (z - N)
    have hOppWin : Wins G (!flip) w := by
      refine ⟨σ, R, Or.inl ⟨hw, hSw⟩, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases hz with ⟨hlt, _⟩ | ⟨hge, hsub, _⟩
        · omega
        · rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega
      · intro z hz hoz
        rcases hz with ⟨hlt, _⟩ | ⟨hge, hsub, hwz⟩
        · rw [B.head_own z hlt] at hoz; cases flip <;> simp at hoz
        · have heq : N + (z - N) = z := by omega
          rcases B.body_match (z - N) hsub with hnorm | ⟨u, _, hownv, _, _⟩
          · obtain ⟨hO, _, hA⟩ := hnorm S
            have hmv := hτmove (z - N) (by rw [B.sizeS S]; exact hsub) hwz (by rwa [← hO, heq])
            dsimp only [σ]
            rw [← heq, hA]
            simpa only [Nat.add_sub_cancel_left] using List.mem_map_of_mem (f := (N + ·)) hmv
          · rw [← heq, hownv] at hoz; cases flip <;> simp at hoz
      · intro z y hz hy hσ
        rcases hz with ⟨hlt, hSz⟩ | ⟨hge, hsub, hwz⟩
        · rw [B.head_adj z hlt, List.mem_singleton] at hy; subst hy
          right
          refine ⟨Nat.le_add_right _ _, by simpa using (Nat.lt_of_lt_of_le hlt (by
            have := Nat.mul_le_mul_right N hm; omega)), ?_⟩
          simp only [Nat.add_sub_cancel_left]
          have hFSz : F S z = false := by
            cases h : F S z
            · rfl
            · rw [hPre z hlt h] at hSz; cases hSz
          have hnotW : ¬ Wins (G_S S) flip z := by rw [hFeq S z hlt, hFSz]; decide
          exact (wins_compl (B.wfS S) (Nat.lt_of_lt_of_le hlt (hNS S))).mpr hnotW
        · have heq : N + (z - N) = z := by omega
          rcases B.body_match (z - N) hsub with hnorm | ⟨u, hu, hownv, hadjv, hSv⟩
          · obtain ⟨hO, _, hA⟩ := hnorm S
            rw [← heq, hA, List.mem_map] at hy
            obtain ⟨y', hy', rfl⟩ := hy
            right
            have hy'lt : y' < m * N := by
              have := ParityGame.closed (B.wfS S) (by rw [B.sizeS S]; exact hsub) hy'
              rwa [B.sizeS S] at this
            refine ⟨Nat.le_add_right _ _, by simpa using hy'lt, ?_⟩
            simp only [Nat.add_sub_cancel_left]
            apply hτclosed (z - N) y' (by rw [B.sizeS S]; exact hsub) hwz hy'
            intro ho'
            have := hσ (by rw [← heq, hO]; exact ho')
            simp only [σ] at this; omega
          · rw [← heq, hadjv, List.mem_singleton] at hy; rw [hy]
            left
            refine ⟨hu, ?_⟩
            obtain ⟨hSo, hSa⟩ := hSv S
            have hwT := (wins_terminal (B.wfS S) (by rw [B.sizeS S]; exact hsub) hSa).mp hwz
            rw [hSo] at hwT
            have : (S u != flip) = flip := by revert hwT; cases S u <;> cases flip <;> decide
            exact (bne_flip_eq_iff (S u) flip).mp this
      · intro π hπ0 hst x hl
        have hRall : ∀ k, R (π k) := by
          intro k
          induction k with
          | zero => rw [hπ0]; exact Or.inl ⟨hw, hSw⟩
          | succ k ih =>
            rcases ih with ⟨hlt, hSz⟩ | ⟨hge, hsub, hwz⟩
            · have hy := (hst k).1
              rw [B.head_adj _ hlt, List.mem_singleton] at hy
              rw [hy]; right
              refine ⟨Nat.le_add_right _ _, by simpa using (Nat.lt_of_lt_of_le hlt (by
                have := Nat.mul_le_mul_right N hm; omega)), ?_⟩
              simp only [Nat.add_sub_cancel_left]
              have hFSz : F S (π k) = false := by
                cases h : F S (π k)
                · rfl
                · rw [hPre _ hlt h] at hSz; cases hSz
              exact (wins_compl (B.wfS S) (Nat.lt_of_lt_of_le hlt (hNS S))).mpr
                (by rw [hFeq S _ hlt, hFSz]; decide)
            · have heq : N + (π k - N) = π k := by omega
              rcases B.body_match (π k - N) hsub with hnorm | ⟨u, hu, hownv, hadjv, hSv⟩
              · obtain ⟨hO, _, hA⟩ := hnorm S
                have hy := (hst k).1
                rw [← heq, hA, List.mem_map] at hy
                obtain ⟨y', hy', hyEq⟩ := hy
                rw [← hyEq]; right
                have hy'lt : y' < m * N := by
                  have := ParityGame.closed (B.wfS S) (by rw [B.sizeS S]; exact hsub) hy'
                  rwa [B.sizeS S] at this
                refine ⟨Nat.le_add_right _ _, by simpa using hy'lt, ?_⟩
                simp only [Nat.add_sub_cancel_left]
                apply hτclosed (π k - N) y' (by rw [B.sizeS S]; exact hsub) hwz hy'
                intro ho'
                have := (hst k).2 (by rw [← heq, hO]; exact ho')
                simp only [σ] at this; omega
              · have hy := (hst k).1
                rw [← heq, hadjv, List.mem_singleton] at hy
                rw [hy]; left
                refine ⟨hu, ?_⟩
                obtain ⟨hSo, hSa⟩ := hSv S
                have hwT := (wins_terminal (B.wfS S) (by rw [B.sizeS S]; exact hsub) hSa).mp hwz
                rw [hSo] at hwT
                have : (S u != flip) = flip := by revert hwT; cases S u <;> cases flip <;> decide
                exact (bne_flip_eq_iff (S u) flip).mp this
        by_cases hinfHead : ∀ M, ∃ k, M ≤ k ∧ π k < N
        · -- Visits block 0 infinitely often → limsup is `P`, whose parity is `!flip`!
          have hAllLe : ∀ k, G.pr (π k) ≤ P := by
            intro k
            rcases hRall k with ⟨hlt, _⟩ | ⟨hge, hsub, _⟩
            · rw [B.head_pr _ hlt]; exact Nat.le_refl _
            · have heq : N + (π k - N) = π k := by omega
              rw [← heq]; exact Nat.le_of_lt (B.body_pr_lt _ hsub)
          obtain ⟨hinfX, M₀, hmxX⟩ := hl
          obtain ⟨k₁, hk₁, hlt₁⟩ := hinfHead M₀
          have hPx : P ≤ x := by rw [← B.head_pr _ hlt₁]; exact hmxX k₁ hk₁
          obtain ⟨k₂, _, hxk₂⟩ := hinfX 0
          have hxP : x ≤ P := by rw [← hxk₂]; exact hAllLe k₂
          have hxEq : x = P := Nat.le_antisymm hxP hPx
          rw [hxEq, hside]
        · -- Visits block 0 only finitely often → shifted tail is a `τ`-play in `G_S S`!
          obtain ⟨T, hT0⟩ := Classical.not_forall.mp hinfHead
          have hT : ∀ k, T ≤ k → N ≤ π k := fun k hk =>
            Nat.le_of_not_lt (fun hlt => hT0 ⟨k, hk, hlt⟩)
          have htailR : ∀ k, N ≤ π (T + k) ∧ π (T + k) - N < m * N ∧
              Wins (G_S S) (!flip) (π (T + k) - N) := by
            intro k
            rcases hRall (T + k) with ⟨hlt, _⟩ | hbody
            · exact absurd hlt (Nat.not_lt_of_ge (hT (T + k) (Nat.le_add_right _ _)))
            · exact hbody
          have htailNorm : ∀ k, G.own (π (T + k)) = (G_S S).own (π (T + k) - N) ∧
              G.pr (π (T + k)) = (G_S S).pr (π (T + k) - N) ∧
              G.adj (π (T + k)) = ((G_S S).adj (π (T + k) - N)).map (N + ·) := by
            intro k
            obtain ⟨hge, hsub, _⟩ := htailR k
            have heq : N + (π (T + k) - N) = π (T + k) := by omega
            rcases B.body_match (π (T + k) - N) hsub with hnorm | ⟨u, hu, _, hadjv, _⟩
            · simpa only [heq] using hnorm S
            · exfalso
              have hy := (hst (T + k)).1
              rw [← heq, hadjv, List.mem_singleton] at hy
              have hgeNext := hT (T + k + 1) (by omega)
              omega
          apply hτwin (fun k => π (T + k) - N) (by rw [B.sizeS S]; exact (htailR 0).2.1)
            (htailR 0).2.2
          · intro k
            obtain ⟨hO, _, hA⟩ := htailNorm k
            have hstep := hst (T + k)
            have hnext : T + (k + 1) = T + k + 1 := by omega
            rw [hnext]
            have hy := hstep.1
            rw [hA, List.mem_map] at hy
            obtain ⟨y', hy', hyEq⟩ := hy
            refine ⟨by rw [← hyEq, Nat.add_sub_cancel_left]; exact hy', fun ho' => ?_⟩
            have := hstep.2 (by rw [hO]; exact ho')
            simp only [σ] at this; omega
          · obtain ⟨hinfX, M₀, hmxX⟩ := (limsup_shift T).mpr hl
            refine ⟨fun M => ?_, M₀, fun k hk => by rw [← (htailNorm k).2.1]; exact hmxX k hk⟩
            obtain ⟨k, hk, hpk⟩ := hinfX M
            exact ⟨k, hk, by rw [← (htailNorm k).2.1]; exact hpk⟩
    exact ((wins_compl B.wfG (Nat.lt_of_lt_of_le hw hNG)).mp hOppWin) hWin
  -- Direction 2 (`←`): `S w := decide (w < N ∧ Wins G flip w)` is a pre-fixpoint of `F`!
  let S : WorldPred := fun z => decide (z < N ∧ Wins G flip z)
  have hSPre : SubPred N (F S) S := by
    intro z hz hFSz
    apply Classical.byContradiction; intro hSzF
    have hnotWin : ¬ Wins G flip z := by
      intro hwz; exact hSzF (decide_eq_true ⟨hz, hwz⟩)
    have hOppZ : Wins G (!flip) z :=
      (wins_compl B.wfG (Nat.lt_of_lt_of_le hz hNG)).mpr hnotWin
    obtain ⟨τ, hτmove, hτclosed, hτwin⟩ := wins_global_strat B.wfG (!flip)
    have hOppBody : Wins G (!flip) (N + z) := by
      apply hτclosed z (N + z) (Nat.lt_of_lt_of_le hz hNG) hOppZ
        (by rw [B.head_adj z hz]; exact List.mem_cons_self)
      intro ho; rw [B.head_own z hz] at ho; cases flip <;> simp at ho
    -- Restrict `τ` to `G_S S`!
    have hOppGS : Wins (G_S S) (!flip) z := by
      refine ⟨fun x => τ (N + x) - N, fun x => x < m * N ∧ Wins G (!flip) (N + x),
        ⟨Nat.lt_of_lt_of_le hz (by have := Nat.mul_le_mul_right N hm; omega), hOppBody⟩,
        fun _ h => by rw [B.sizeS S]; exact h.1, ?_, ?_, ?_⟩
      · intro x ⟨hx, hwx⟩ hox
        dsimp only
        rcases B.body_match x hx with hnorm | ⟨u, hu, hownv, hadjv, hSv⟩
        · obtain ⟨hO, _, hA⟩ := hnorm S
          have hmv := hτmove (N + x) (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) hwx
            (by rw [hO]; exact hox)
          rw [hA, List.mem_map] at hmv
          obtain ⟨y, hy, heq⟩ := hmv
          have : τ (N + x) - N = y := by omega
          rwa [this]
        · exfalso
          obtain ⟨hSo, _⟩ := hSv S
          have hOppU : Wins G (!flip) u := by
            apply hτclosed (N + x) u (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) hwx
              (by rw [hadjv]; exact List.mem_cons_self)
            intro ho; rw [hownv] at ho; cases flip <;> simp at ho
          have hSu : S u = false := by
            apply Bool.eq_false_iff.mpr; intro htrue
            have := (of_decide_eq_true htrue).2
            exact ((wins_compl B.wfG (Nat.lt_of_lt_of_le hu hNG)).mp hOppU) this
          rw [hSo, hSu] at hox
          cases flip <;> simp at hox
      · intro x y ⟨hx, hwx⟩ hy hσ
        dsimp only at hσ
        rcases B.body_match x hx with hnorm | ⟨_, _, _, _, hSv⟩
        · obtain ⟨hO, _, hA⟩ := hnorm S
          have hylt : y < m * N := by
            have := ParityGame.closed (B.wfS S) (by rw [B.sizeS S]; exact hx) hy
            rwa [B.sizeS S] at this
          refine ⟨hylt, ?_⟩
          apply hτclosed (N + x) (N + y) (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) hwx
            (by rw [hA]; exact List.mem_map_of_mem hy)
          intro ho
          rw [hO] at ho
          have hmv := hτmove (N + x) (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) hwx
            (by rw [hO]; exact ho)
          rw [hA, List.mem_map] at hmv
          obtain ⟨y', _, heq⟩ := hmv
          have := hσ ho; omega
        · rw [(hSv S).2] at hy; cases hy
      · intro π hπ0 hst x hl
        dsimp only at hst
        have hlt : ∀ k, π k < m * N := by
          intro k
          induction k with
          | zero => rw [hπ0]; exact Nat.lt_of_lt_of_le hz (by have := Nat.mul_le_mul_right N hm; omega)
          | succ k ih =>
            have := ParityGame.closed (B.wfS S) (by rw [B.sizeS S]; exact ih) (hst k).1
            rwa [B.sizeS S] at this
        have hnormk : ∀ k, G.own (N + π k) = (G_S S).own (π k) ∧
            G.pr (N + π k) = (G_S S).pr (π k) ∧
            G.adj (N + π k) = ((G_S S).adj (π k)).map (N + ·) := by
          intro k
          rcases B.body_match (π k) (hlt k) with hnorm | ⟨_, _, _, _, hSv⟩
          · exact hnorm S
          · have := (hst k).1; rw [(hSv S).2] at this; cases this
        have hWall : ∀ k, Wins G (!flip) (N + π k) := by
          intro k
          induction k with
          | zero => rw [hπ0]; exact hOppBody
          | succ k ih =>
            have hlk := hlt k
            obtain ⟨hO, _, hA⟩ := hnormk k
            apply hτclosed (N + π k) (N + π (k + 1))
              (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) ih
              (by rw [hA]; exact List.mem_map_of_mem (hst k).1)
            intro ho
            rw [hO] at ho
            have hmv := hτmove (N + π k) (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) ih
              (by rw [hO]; exact ho)
            rw [hA, List.mem_map] at hmv
            obtain ⟨y', _, heq⟩ := hmv
            have := (hst k).2 ho; omega
        apply hτwin (fun k => N + π k)
          (by rw [hπ0, B.sizeG, Nat.add_mul, Nat.one_mul]; have := Nat.mul_le_mul_right N hm; omega)
          (by rw [hπ0]; exact hOppBody)
        · intro k
          have hlk := hlt k
          obtain ⟨hO, _, hA⟩ := hnormk k
          refine ⟨by rw [hA]; exact List.mem_map_of_mem (hst k).1, fun ho => ?_⟩
          rw [hO] at ho
          have hmv := hτmove (N + π k) (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) (hWall k)
            (by rw [hO]; exact ho)
          rw [hA, List.mem_map] at hmv
          obtain ⟨y', _, heq⟩ := hmv
          have := (hst k).2 ho; omega
        · obtain ⟨hinf, M₀, hmx⟩ := hl
          refine ⟨fun M => ?_, M₀, fun k hk => by rw [(hnormk k).2.1]; exact hmx k hk⟩
          obtain ⟨k, hk, hpk⟩ := hinf M
          exact ⟨k, hk, by rw [(hnormk k).2.1]; exact hpk⟩
    have hWinGS : Wins (G_S S) flip z := (hFeq S z hz).mpr hFSz
    exact ((wins_compl (B.wfS S) (Nat.lt_of_lt_of_le hz (hNS S))).mp hOppGS) hWinGS
  intro w hw
  constructor
  · intro hWin
    exact hLePre (iterBot F N) (fun u hu hFu => by rwa [hFix u hu]) w hw hWin
  · intro hBot
    have hSw := hLeast S hSPre w hw hBot
    exact (of_decide_eq_true hSw).2

/-- **Greatest-Fixpoint Binder Bridge (`wins_binder_gfp`)**:
When the binder's dominating priority `P` belongs to `flip` (i.e., `side P = flip`,
covering `.nu` at both `flip = false` and `flip = true`), player `flip`'s winning set at
block 0 equals `iterTop F N N` (the Knaster–Tarski greatest fixpoint). -/
theorem wins_binder_gfp {N m P : Nat} {flip : Bool}
    {G : ParityGame} {G_S : WorldPred → ParityGame}
    (B : BinderEnv N m P flip G G_S)
    (hside : side P = flip)
    {F : WorldPred → WorldPred} (hFmono : MonotoneOn N F)
    (hFeq : ∀ S w, w < N → (Wins (G_S S) flip w ↔ F S w = true))
    (hm : 0 < m) :
    ∀ w < N, Wins G flip w ↔ iterTop F N N w = true := by
  classical
  have hNG : N ≤ G.numVerts := by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega
  have hNS : ∀ S, N ≤ (G_S S).numVerts := by
    intro S; rw [B.sizeS S]
    have := Nat.mul_le_mul_right N hm; omega
  obtain ⟨hFix, hGreat⟩ := iterTop_is_greatest_fixpoint hFmono
  -- Direction 1 (`←`): Any post-fixpoint `S` (`S ⊆ F S`) satisfies `S ⊆ Wins G flip`.
  have hGePost : ∀ S : WorldPred, SubPred N S (F S) → ∀ w < N, S w = true → Wins G flip w := by
    intro S hPost w hw hSw
    obtain ⟨σS, hσmove, hσclosed, hσwin⟩ := wins_global_strat (B.wfS S) flip
    let R : Nat → Prop := fun z =>
      (z < N ∧ S z = true) ∨ (N ≤ z ∧ z - N < m * N ∧ Wins (G_S S) flip (z - N))
    let σ : Nat → Nat := fun z =>
      if z < N then N + z
      else
        if hsub : z - N < m * N then
          match (G.adj z).head? with
          | some _ =>
            -- Distinguish normal vs bound-var vertex by whether `G_S S` has empty adj or not
            if (G_S S).adj (z - N) = [] then (G.adj z).headD 0
            else N + σS (z - N)
          | none => N + σS (z - N)
        else 0
    refine ⟨σ, R, Or.inl ⟨hw, hSw⟩, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases hz with ⟨hlt, _⟩ | ⟨hge, hsub, _⟩
      · omega
      · rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega
    · intro z hz hoz
      rcases hz with ⟨hlt, _⟩ | ⟨hge, hsub, hwz⟩
      · simp only [σ, hlt, ↓reduceIte]
        rw [B.head_adj z hlt]; exact List.mem_cons_self
      · have hnotlt : ¬ z < N := by omega
        have heq : N + (z - N) = z := by omega
        rcases B.body_match (z - N) hsub with hnorm | ⟨u, _, _, hadjv, hSv⟩
        · obtain ⟨hO, _, hA⟩ := hnorm S
          have hmv := hσmove (z - N) (by rw [B.sizeS S]; exact hsub) hwz (by rwa [← hO, heq])
          have hneS : (G_S S).adj (z - N) ≠ [] := List.ne_nil_of_mem hmv
          have hneG : G.adj z ≠ [] := by rw [← heq, hA]; simp [hneS]
          cases hhd : (G.adj z).head? with
          | none => exact absurd (List.head?_eq_none_iff.mp hhd) hneG
          | some _ =>
            simp only [σ, hnotlt, hsub, hhd, hneS, ↓reduceIte, ↓reduceDIte]
            rw [← heq, hA]
            simpa only [Nat.add_sub_cancel_left] using List.mem_map_of_mem (f := (N + ·)) hmv
        · have hadjz : G.adj z = [u] := by rwa [← heq]
          have hSa := (hSv S).2
          simp only [σ, hnotlt, hsub, hadjz, hSa, List.head?_cons, List.headD_cons,
            ↓reduceIte, ↓reduceDIte, List.mem_singleton]
    · intro z y hz hy hσ
      rcases hz with ⟨hlt, hSz⟩ | ⟨hge, hsub, hwz⟩
      · rw [B.head_adj z hlt, List.mem_singleton] at hy; subst hy
        right
        refine ⟨Nat.le_add_right _ _, by simpa using (Nat.lt_of_lt_of_le hlt (by
          have := Nat.mul_le_mul_right N hm; omega)), ?_⟩
        simp only [Nat.add_sub_cancel_left]
        exact (hFeq S z hlt).mpr (hPost z hlt hSz)
      · have hnotlt : ¬ z < N := by omega
        have heq : N + (z - N) = z := by omega
        rcases B.body_match (z - N) hsub with hnorm | ⟨u, hu, _, hadjv, hSv⟩
        · obtain ⟨hO, _, hA⟩ := hnorm S
          rw [← heq, hA, List.mem_map] at hy
          obtain ⟨y', hy', rfl⟩ := hy
          right
          have hy'lt : y' < m * N := by
            have := ParityGame.closed (B.wfS S) (by rw [B.sizeS S]; exact hsub) hy'
            rwa [B.sizeS S] at this
          refine ⟨Nat.le_add_right _ _, by simpa using hy'lt, ?_⟩
          simp only [Nat.add_sub_cancel_left]
          apply hσclosed (z - N) y' (by rw [B.sizeS S]; exact hsub) hwz hy'
          intro ho'
          have hneS : (G_S S).adj (z - N) ≠ [] := List.ne_nil_of_mem hy'
          have hneG : G.adj z ≠ [] := by rw [← heq, hA]; simp [hneS]
          have hstep := hσ (by rw [← heq, hO]; exact ho')
          cases hhd : (G.adj z).head? with
          | none => exact absurd (List.head?_eq_none_iff.mp hhd) hneG
          | some _ =>
            simp only [σ, hnotlt, hsub, hhd, hneS, ↓reduceIte, ↓reduceDIte] at hstep
            omega
        · rw [← heq, hadjv, List.mem_singleton] at hy; rw [hy]
          left
          refine ⟨hu, ?_⟩
          obtain ⟨hSo, hSa⟩ := hSv S
          have hwT := (wins_terminal (B.wfS S) (by rw [B.sizeS S]; exact hsub) hSa).mp hwz
          rw [hSo] at hwT
          exact (bne_flip_iff (S u) flip).mp hwT
    · intro π hπ0 hst x hl
      have hRall : ∀ k, R (π k) := by
        intro k
        induction k with
        | zero => rw [hπ0]; exact Or.inl ⟨hw, hSw⟩
        | succ k ih =>
          rcases ih with ⟨hlt, hSz⟩ | ⟨hge, hsub, hwz⟩
          · have hy := (hst k).1
            rw [B.head_adj _ hlt, List.mem_singleton] at hy
            rw [hy]; right
            refine ⟨Nat.le_add_right _ _, by simpa using (Nat.lt_of_lt_of_le hlt (by
              have := Nat.mul_le_mul_right N hm; omega)), ?_⟩
            simp only [Nat.add_sub_cancel_left]
            exact (hFeq S _ hlt).mpr (hPost _ hlt hSz)
          · have hnotlt : ¬ π k < N := by omega
            have heq : N + (π k - N) = π k := by omega
            rcases B.body_match (π k - N) hsub with hnorm | ⟨u, hu, _, hadjv, hSv⟩
            · obtain ⟨hO, _, hA⟩ := hnorm S
              have hy := (hst k).1
              rw [← heq, hA, List.mem_map] at hy
              obtain ⟨y', hy', hyEq⟩ := hy
              rw [← hyEq]; right
              have hy'lt : y' < m * N := by
                have := ParityGame.closed (B.wfS S) (by rw [B.sizeS S]; exact hsub) hy'
                rwa [B.sizeS S] at this
              refine ⟨Nat.le_add_right _ _, by simpa using hy'lt, ?_⟩
              simp only [Nat.add_sub_cancel_left]
              apply hσclosed (π k - N) y' (by rw [B.sizeS S]; exact hsub) hwz hy'
              intro ho'
              have hneS : (G_S S).adj (π k - N) ≠ [] := List.ne_nil_of_mem hy'
              have hneG : G.adj (π k) ≠ [] := by rw [← heq, hA]; simp [hneS]
              have hstep := (hst k).2 (by rw [← heq, hO]; exact ho')
              cases hhd : (G.adj (π k)).head? with
              | none => exact absurd (List.head?_eq_none_iff.mp hhd) hneG
              | some _ =>
                simp only [σ, hnotlt, hsub, hhd, hneS, ↓reduceIte, ↓reduceDIte] at hstep
                omega
            · have hy := (hst k).1
              rw [← heq, hadjv, List.mem_singleton] at hy
              rw [hy]; left
              refine ⟨hu, ?_⟩
              obtain ⟨hSo, hSa⟩ := hSv S
              have hwT := (wins_terminal (B.wfS S) (by rw [B.sizeS S]; exact hsub) hSa).mp hwz
              rw [hSo] at hwT
              exact (bne_flip_iff (S u) flip).mp hwT
      by_cases hinfHead : ∀ M, ∃ k, M ≤ k ∧ π k < N
      · have hAllLe : ∀ k, G.pr (π k) ≤ P := by
          intro k
          rcases hRall k with ⟨hlt, _⟩ | ⟨hge, hsub, _⟩
          · rw [B.head_pr _ hlt]; exact Nat.le_refl _
          · have heq : N + (π k - N) = π k := by omega
            rw [← heq]; exact Nat.le_of_lt (B.body_pr_lt _ hsub)
        obtain ⟨hinfX, M₀, hmxX⟩ := hl
        obtain ⟨k₁, hk₁, hlt₁⟩ := hinfHead M₀
        have hPx : P ≤ x := by rw [← B.head_pr _ hlt₁]; exact hmxX k₁ hk₁
        obtain ⟨k₂, _, hxk₂⟩ := hinfX 0
        have hxP : x ≤ P := by rw [← hxk₂]; exact hAllLe k₂
        rw [Nat.le_antisymm hxP hPx, hside]
      · obtain ⟨T, hT0⟩ := Classical.not_forall.mp hinfHead
        have hT : ∀ k, T ≤ k → N ≤ π k := fun k hk =>
          Nat.le_of_not_lt (fun hlt => hT0 ⟨k, hk, hlt⟩)
        have htailR : ∀ k, N ≤ π (T + k) ∧ π (T + k) - N < m * N ∧
            Wins (G_S S) flip (π (T + k) - N) := by
          intro k
          rcases hRall (T + k) with ⟨hlt, _⟩ | hbody
          · exact absurd hlt (Nat.not_lt_of_ge (hT (T + k) (Nat.le_add_right _ _)))
          · exact hbody
        have htailNorm : ∀ k, G.own (π (T + k)) = (G_S S).own (π (T + k) - N) ∧
            G.pr (π (T + k)) = (G_S S).pr (π (T + k) - N) ∧
            G.adj (π (T + k)) = ((G_S S).adj (π (T + k) - N)).map (N + ·) := by
          intro k
          obtain ⟨hge, hsub, _⟩ := htailR k
          have heq : N + (π (T + k) - N) = π (T + k) := by omega
          rcases B.body_match (π (T + k) - N) hsub with hnorm | ⟨u, hu, _, hadjv, _⟩
          · simpa only [heq] using hnorm S
          · exfalso
            have hy := (hst (T + k)).1
            rw [← heq, hadjv, List.mem_singleton] at hy
            have := hT (T + k + 1) (by omega); omega
        apply hσwin (fun k => π (T + k) - N) (by rw [B.sizeS S]; exact (htailR 0).2.1)
          (htailR 0).2.2
        · intro k
          obtain ⟨hO, _, hA⟩ := htailNorm k
          obtain ⟨hge, hsub, _⟩ := htailR k
          have hnotlt : ¬ π (T + k) < N := by omega
          have hstep := hst (T + k)
          have hnext : T + (k + 1) = T + k + 1 := by omega
          rw [hnext]
          have hy := hstep.1
          rw [hA, List.mem_map] at hy
          obtain ⟨y', hy', hyEq⟩ := hy
          refine ⟨by rw [← hyEq, Nat.add_sub_cancel_left]; exact hy', fun ho' => ?_⟩
          have hneS : (G_S S).adj (π (T + k) - N) ≠ [] := List.ne_nil_of_mem hy'
          have hneG : G.adj (π (T + k)) ≠ [] := by rw [hA]; simp [hneS]
          have hmv := hstep.2 (by rw [hO]; exact ho')
          cases hhd : (G.adj (π (T + k))).head? with
          | none => exact absurd (List.head?_eq_none_iff.mp hhd) hneG
          | some _ =>
            simp only [σ, hnotlt, hsub, hhd, hneS, ↓reduceIte, ↓reduceDIte] at hmv
            omega
        · obtain ⟨hinfX, M₀, hmxX⟩ := (limsup_shift T).mpr hl
          refine ⟨fun M => ?_, M₀, fun k hk => by rw [← (htailNorm k).2.1]; exact hmxX k hk⟩
          obtain ⟨k, hk, hpk⟩ := hinfX M
          exact ⟨k, hk, by rw [← (htailNorm k).2.1]; exact hpk⟩
  -- Direction 2 (`→`): `S w := decide (w < N ∧ Wins G flip w)` is a post-fixpoint of `F`!
  let S : WorldPred := fun z => decide (z < N ∧ Wins G flip z)
  have hSPost : SubPred N S (F S) := by
    intro z hz hSz
    have hWinZ : Wins G flip z := (of_decide_eq_true hSz).2
    obtain ⟨σ, hσmove, hσclosed, hσwin⟩ := wins_global_strat B.wfG flip
    have hWinBody : Wins G flip (N + z) := by
      have hmv := hσmove z (Nat.lt_of_lt_of_le hz hNG) hWinZ (B.head_own z hz)
      rw [B.head_adj z hz, List.mem_singleton] at hmv
      exact hσclosed z (N + z) (Nat.lt_of_lt_of_le hz hNG) hWinZ
        (by rw [B.head_adj z hz]; exact List.mem_cons_self) (fun _ => hmv.symm)
    apply (hFeq S z hz).mp
    refine ⟨fun x => σ (N + x) - N, fun x => x < m * N ∧ Wins G flip (N + x),
      ⟨Nat.lt_of_lt_of_le hz (by have := Nat.mul_le_mul_right N hm; omega), hWinBody⟩,
      fun _ h => by rw [B.sizeS S]; exact h.1, ?_, ?_, ?_⟩
    · intro x ⟨hx, hwx⟩ hox
      dsimp only
      rcases B.body_match x hx with hnorm | ⟨u, hu, hownv, hadjv, hSv⟩
      · obtain ⟨hO, _, hA⟩ := hnorm S
        have hmv := hσmove (N + x) (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) hwx
          (by rw [hO]; exact hox)
        rw [hA, List.mem_map] at hmv
        obtain ⟨y, hy, heq⟩ := hmv
        have : σ (N + x) - N = y := by omega
        rwa [this]
      · exfalso
        obtain ⟨hSo, _⟩ := hSv S
        have hmv := hσmove (N + x) (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) hwx hownv
        rw [hadjv, List.mem_singleton] at hmv
        have hWinU : Wins G flip u :=
          hσclosed (N + x) u (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) hwx
            (by rw [hadjv]; exact List.mem_cons_self) (fun _ => hmv.symm)
        have hSu : S u = true := decide_eq_true ⟨hu, hWinU⟩
        rw [hSo, hSu] at hox
        cases flip <;> simp at hox
    · intro x y ⟨hx, hwx⟩ hy hσ
      dsimp only at hσ
      rcases B.body_match x hx with hnorm | ⟨_, _, _, _, hSv⟩
      · obtain ⟨hO, _, hA⟩ := hnorm S
        have hylt : y < m * N := by
          have := ParityGame.closed (B.wfS S) (by rw [B.sizeS S]; exact hx) hy
          rwa [B.sizeS S] at this
        refine ⟨hylt, ?_⟩
        apply hσclosed (N + x) (N + y) (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) hwx
          (by rw [hA]; exact List.mem_map_of_mem hy)
        intro ho
        rw [hO] at ho
        have hmv := hσmove (N + x) (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) hwx
          (by rw [hO]; exact ho)
        rw [hA, List.mem_map] at hmv
        obtain ⟨y', _, heq⟩ := hmv
        have := hσ ho; omega
      · rw [(hSv S).2] at hy; cases hy
    · intro π hπ0 hst x hl
      dsimp only at hst
      have hlt : ∀ k, π k < m * N := by
        intro k
        induction k with
        | zero => rw [hπ0]; exact Nat.lt_of_lt_of_le hz (by have := Nat.mul_le_mul_right N hm; omega)
        | succ k ih =>
          have := ParityGame.closed (B.wfS S) (by rw [B.sizeS S]; exact ih) (hst k).1
          rwa [B.sizeS S] at this
      have hnormk : ∀ k, G.own (N + π k) = (G_S S).own (π k) ∧
          G.pr (N + π k) = (G_S S).pr (π k) ∧
          G.adj (N + π k) = ((G_S S).adj (π k)).map (N + ·) := by
        intro k
        rcases B.body_match (π k) (hlt k) with hnorm | ⟨_, _, _, _, hSv⟩
        · exact hnorm S
        · have := (hst k).1; rw [(hSv S).2] at this; cases this
      have hWall : ∀ k, Wins G flip (N + π k) := by
        intro k
        induction k with
        | zero => rw [hπ0]; exact hWinBody
        | succ k ih =>
          have hlk := hlt k
          obtain ⟨hO, _, hA⟩ := hnormk k
          apply hσclosed (N + π k) (N + π (k + 1))
            (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) ih
            (by rw [hA]; exact List.mem_map_of_mem (hst k).1)
          intro ho
          rw [hO] at ho
          have hmv := hσmove (N + π k) (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) ih
            (by rw [hO]; exact ho)
          rw [hA, List.mem_map] at hmv
          obtain ⟨y', _, heq⟩ := hmv
          have := (hst k).2 ho; omega
      apply hσwin (fun k => N + π k)
        (by rw [hπ0, B.sizeG, Nat.add_mul, Nat.one_mul]; have := Nat.mul_le_mul_right N hm; omega)
        (by rw [hπ0]; exact hWinBody)
      · intro k
        have hlk := hlt k
        obtain ⟨hO, _, hA⟩ := hnormk k
        refine ⟨by rw [hA]; exact List.mem_map_of_mem (hst k).1, fun ho => ?_⟩
        rw [hO] at ho
        have hmv := hσmove (N + π k) (by rw [B.sizeG, Nat.add_mul, Nat.one_mul]; omega) (hWall k)
          (by rw [hO]; exact ho)
        rw [hA, List.mem_map] at hmv
        obtain ⟨y', _, heq⟩ := hmv
        have := (hst k).2 ho; omega
      · obtain ⟨hinf, M₀, hmx⟩ := hl
        refine ⟨fun M => ?_, M₀, fun k hk => by rw [(hnormk k).2.1]; exact hmx k hk⟩
        obtain ⟨k, hk, hpk⟩ := hinf M
        exact ⟨k, hk, by rw [(hnormk k).2.1]; exact hpk⟩
  intro w hw
  constructor
  · intro hWin
    exact hGreat S hSPost w hw (decide_eq_true ⟨hw, hWin⟩)
  · intro hTop
    exact hGePost (iterTop F N N) (fun u hu hTu => by rwa [← hFix u hu]) w hw hTop

/-! ### Common Knowledge (`common`) Bridge -/

private def ReachBad (K : KripkeFrame) (as : List Nat) (P : WorldPred) : Nat → Nat → Prop
  | 0, u => ∃ v, GroupStep K as u v ∧ P v = false
  | d + 1, u => ∃ u', GroupStep K as u u' ∧ ReachBad K as P d u'

private theorem reachBad_iff_plus (K : KripkeFrame) (as : List Nat) (P : WorldPred) (u : Nat) :
    (∃ d, ReachBad K as P d u) ↔ ∃ v, PlusGroupReach K as u v ∧ P v = false := by
  constructor
  · rintro ⟨d, hd⟩
    induction d generalizing u with
    | zero =>
      obtain ⟨v, hstep, hP⟩ := hd
      exact ⟨v, ⟨v, hstep, .refl v⟩, hP⟩
    | succ d ih =>
      obtain ⟨u', hstep, hrec⟩ := hd
      obtain ⟨v, ⟨u'', hstep', hrt⟩, hP⟩ := ih u' hrec
      exact ⟨v, ⟨u', hstep, .head hstep' hrt⟩, hP⟩
  · rintro ⟨v, ⟨u', hstep, hrt⟩, hP⟩
    have aux : ∀ {x y : Nat}, Dsig.Piop.ReflTransGen (GroupStep K as) x y → P y = false →
        ∀ z, GroupStep K as z x → ∃ d, ReachBad K as P d z := by
      intro x y h
      induction h with
      | refl _ => intro hPy z hz; exact ⟨0, _, hz, hPy⟩
      | @head a b c hab _ ih =>
        intro hPc z hz
        obtain ⟨d, hd⟩ := ih hPc a hab
        exact ⟨d + 1, a, hz, hd⟩
    exact aux hrt hP u hstep

private theorem least_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hp⟩ := a; exact ih m hm hp
    · exact ⟨n, hn, fun m hp => Nat.le_of_not_lt (fun hlt => a ⟨m, hlt, hp⟩)⟩

/-! ## 4. Main Equivalence: `evalGame_iff_flip` and `evalModal_iff_gameModels` -/

/-- Helper: every block in a `programWith` with `benv = fun _ => none` has all arcs in range. -/
private theorem closed_arcs_bound {K : KripkeFrame} {venv : VarEnv} {flip : Bool}
    {φ : ModalFormula} (hφ : φ.WF K = true) :
    let bs := programWith K venv (fun _ => none) flip 0 φ
    ∀ b (hb : b < bs.length), ∀ arc ∈ bs[b].arcs,
      arc.2 < bs.length ∧ ∀ a, arc.1 = some a → a < K.numAgents := by
  intro bs b hb arc harc
  have h := programWith_arcs_bound K venv (fun _ => none) flip 0 φ hφ
    (fun _ _ _ h => by cases h) bs[b] (List.getElem_mem hb) arc harc
  rw [programWith_length]
  exact ⟨by omega, h.2⟩

/-- Helper: a shifted sub-block list embedded inside a larger block list forms a closed subgame. -/
private theorem shifted_subgame_wins {K : KripkeFrame} (hK : K.WF)
    {bs sub : List Block} {off : Nat}
    (hsub_wf : ∀ b (hb : b < sub.length), ∀ arc ∈ sub[b].arcs,
      arc.2 < sub.length ∧ ∀ a, arc.1 = some a → a < K.numAgents)
    (hle : off + sub.length ≤ bs.length)
    (hslice : ∀ b (hb : b < sub.length), bs[off + b]'(by omega) = shiftBlock off sub[b])
    {p : Bool} {w : Nat} (hw : w < K.numWorlds) (hpos : 0 < sub.length) :
    Wins (csr (bs.flatMap (rows K))) p (off * K.numWorlds + w) ↔
      Wins (csr (sub.flatMap (rows K))) p w := by
  let G := csr (bs.flatMap (rows K))
  let H := csr (sub.flatMap (rows K))
  have hGsz : G.numVerts = bs.length * K.numWorlds := blockGame_numVerts K bs
  have hHsz : H.numVerts = sub.length * K.numWorlds := blockGame_numVerts K sub
  have hNpos : 0 < K.numWorlds := Nat.lt_of_le_of_lt (Nat.zero_le _) hw
  have hleV : off * K.numWorlds + H.numVerts ≤ G.numVerts := by
    rw [hHsz, hGsz, ← Nat.add_mul]
    exact Nat.mul_le_mul_right K.numWorlds hle
  have hdecomp : ∀ u < H.numVerts,
      u / K.numWorlds < sub.length ∧ u % K.numWorlds < K.numWorlds ∧
      u = (u / K.numWorlds) * K.numWorlds + (u % K.numWorlds) := by
    intro u hu
    rw [hHsz] at hu
    refine ⟨(Nat.div_lt_iff_lt_mul hNpos).mpr hu, Nat.mod_lt u hNpos, ?_⟩
    have := Nat.div_add_mod u K.numWorlds
    rw [Nat.mul_comm]; omega
  have hbase : ∀ u < H.numVerts,
      off * K.numWorlds + u = (off + u / K.numWorlds) * K.numWorlds + (u % K.numWorlds) := by
    intro u hu
    obtain ⟨_, _, heq⟩ := hdecomp u hu
    rw [Nat.add_mul, Nat.add_assoc, ← heq]
  have hW := wins_closed_subgame (G := G) (H := H) (csr_wf _) (csr_wf _) hleV
    (fun u hu => by
      obtain ⟨hb, hm, heq⟩ := hdecomp u hu
      have hH := blockGame_own K sub hb hm
      rw [← heq] at hH
      rw [hbase u hu, blockGame_own K bs (by omega) hm, hslice _ hb, hH]; rfl)
    (fun u hu => by
      obtain ⟨hb, hm, heq⟩ := hdecomp u hu
      have hH := blockGame_pr K sub hb hm
      rw [← heq] at hH
      rw [hbase u hu, blockGame_pr K bs (by omega) hm, hslice _ hb, hH]; rfl)
    (fun u hu => by
      obtain ⟨hb, hm, heq⟩ := hdecomp u hu
      have harcsBs : ∀ arc ∈ bs[off + u / K.numWorlds].arcs,
          arc.2 < bs.length ∧ ∀ a, arc.1 = some a → a < K.numAgents := by
        rw [hslice _ hb]
        intro arc harc
        obtain ⟨arc₀, harc₀, rfl⟩ := List.mem_map.mp harc
        obtain ⟨ht, hag⟩ := hsub_wf _ hb arc₀ harc₀
        exact ⟨by simp [shiftArc]; omega, hag⟩
      have hH := blockGame_adj hK sub hb hm (hsub_wf _ hb)
      rw [← heq] at hH
      rw [hbase u hu, blockGame_adj hK bs (by omega) hm harcsBs, hslice _ hb, hH]
      simp only [shiftBlock, List.flatMap_map, List.map_flatMap]
      congr 1; funext arc
      exact stepTo_shiftArc K (u % K.numWorlds) off arc)
    (p := p) (u := w) (by
      rw [hHsz]
      have := Nat.mul_le_mul_right K.numWorlds (Nat.succ_le_of_lt hpos)
      rw [Nat.one_mul] at this; omega)
  exact hW

/-- **Main Uniform Inductive Equivalence (`evalGame_iff_flip`)**:
For every well-formed Kripke frame `K`, well-formed formula `φ`, free-variable oracle `venv`,
polarity `flip`, and world `w < K.numWorlds`, player `flip` wins `(0, w)` in
`evalGame K venv flip φ` if and only if `evalModal K venv φ w = true`. -/
theorem evalGame_iff_flip {K : KripkeFrame} (hK : K.WF)
    (φ : ModalFormula) (hφ : φ.WF K = true) (venv : VarEnv) (flip : Bool) :
    ∀ w < K.numWorlds, Wins (evalGame K venv flip φ) flip w ↔ evalModal K venv φ w = true := by
  induction φ generalizing venv flip with
  | top =>
    intro w hw
    have hown : (evalGame K venv flip .top).own w = !flip := by
      have h1 := blockGame_own K (programWith K venv (fun _ => none) flip 0 .top)
        (b := 0) (by simp [programWith]) hw
      simpa only [evalGame, programWith, plain, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero] using h1
    have hadj : (evalGame K venv flip .top).adj w = [] := by
      have h1 := blockGame_adj hK (programWith K venv (fun _ => none) flip 0 .top)
        (b := 0) (by simp [programWith]) hw (closed_arcs_bound hφ 0 (by simp [programWith]))
      simpa only [evalGame, programWith, plain, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero, List.flatMap_nil] using h1
    rw [wins_terminal (evalGame_wf ..) (by rw [evalGame, blockGame_numVerts]; simp [programWith, hw]) hadj,
      hown]
    simp [evalModal, hw]
  | bot =>
    intro w hw
    have hown : (evalGame K venv flip .bot).own w = flip := by
      have h1 := blockGame_own K (programWith K venv (fun _ => none) flip 0 .bot)
        (b := 0) (by simp [programWith]) hw
      simpa only [evalGame, programWith, plain, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero] using h1
    have hadj : (evalGame K venv flip .bot).adj w = [] := by
      have h1 := blockGame_adj hK (programWith K venv (fun _ => none) flip 0 .bot)
        (b := 0) (by simp [programWith]) hw (closed_arcs_bound hφ 0 (by simp [programWith]))
      simpa only [evalGame, programWith, plain, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero, List.flatMap_nil] using h1
    rw [wins_terminal (evalGame_wf ..) (by rw [evalGame, blockGame_numVerts]; simp [programWith, hw]) hadj,
      hown]
    simp [evalModal]
  | atom p =>
    intro w hw
    have hown : (evalGame K venv flip (.atom p)).own w = (K.valProp p w != flip) := by
      have h1 := blockGame_own K (programWith K venv (fun _ => none) flip 0 (.atom p))
        (b := 0) (by simp [programWith]) hw
      simpa only [evalGame, programWith, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero] using h1
    have hadj : (evalGame K venv flip (.atom p)).adj w = [] := by
      have h1 := blockGame_adj hK (programWith K venv (fun _ => none) flip 0 (.atom p))
        (b := 0) (by simp [programWith]) hw (closed_arcs_bound hφ 0 (by simp [programWith]))
      simpa only [evalGame, programWith, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero, List.flatMap_nil] using h1
    rw [wins_terminal (evalGame_wf ..) (by rw [evalGame, blockGame_numVerts]; simp [programWith, hw]) hadj,
      hown, bne_flip_iff]
    simp [evalModal, hw]
  | var x =>
    intro w hw
    have hown : (evalGame K venv flip (.var x)).own w = (venv x w != flip) := by
      have h1 := blockGame_own K (programWith K venv (fun _ => none) flip 0 (.var x))
        (b := 0) (by simp [programWith]) hw
      simpa only [evalGame, programWith, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero] using h1
    have hadj : (evalGame K venv flip (.var x)).adj w = [] := by
      have h1 := blockGame_adj hK (programWith K venv (fun _ => none) flip 0 (.var x))
        (b := 0) (by simp [programWith]) hw (closed_arcs_bound hφ 0 (by simp [programWith]))
      simpa only [evalGame, programWith, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero, List.flatMap_nil] using h1
    rw [wins_terminal (evalGame_wf ..) (by rw [evalGame, blockGame_numVerts]; simp [programWith, hw]) hadj,
      hown, bne_flip_iff]
    simp [evalModal, hw]
  | neg a ih =>
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hφ
    intro w hw
    let bs := programWith K venv (fun _ => none) flip 0 (.neg a)
    let sub := programWith K venv (fun _ => none) (!flip) 0 a
    have hsubEq : programWith K venv (fun _ => none) (!flip) 1 a = sub.map (shiftBlock 1) := by
      simpa [sub] using programWith_shift K venv (fun _ => none) (!flip) 0 1 a
    have hown : (evalGame K venv flip (.neg a)).own w = flip := by
      have h1 := blockGame_own K bs (b := 0) (by simp [bs, programWith]) hw
      simpa only [evalGame, bs, programWith, plain, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero] using h1
    have hadj : (evalGame K venv flip (.neg a)).adj w = [1 * K.numWorlds + w] := by
      have h1 := blockGame_adj hK bs (b := 0) (by simp [bs, programWith]) hw
        (closed_arcs_bound (by simp [ModalFormula.WF, hφ.1, hφ.2]) 0 (by simp [bs, programWith]))
      simpa only [evalGame, bs, programWith, plain, stepTo, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil] using h1
    have hwlt : w < (evalGame K venv flip (.neg a)).numVerts := by
      rw [evalGame, blockGame_numVerts, programWith_length]
      have := nodes_pos (.neg a)
      have := Nat.mul_le_mul_right K.numWorlds (Nat.succ_le_of_lt this); omega
    rw [wins_step_own (evalGame_wf ..) hwlt hown, hadj]
    simp only [List.mem_singleton, exists_eq_left]
    have hsubW := shifted_subgame_wins hK (bs := bs) (sub := sub) (off := 1)
      (closed_arcs_bound hφ.2)
      (by simp [bs, sub, programWith, hsubEq]; omega)
      (fun b hb => by simp [bs, programWith, hsubEq, Nat.add_comm])
      (p := flip) hw (by rw [programWith_length]; exact nodes_pos a)
    change Wins (csr (bs.flatMap (rows K))) flip (1 * K.numWorlds + w) ↔ _
    rw [hsubW]
    have hwSub : w < (evalGame K venv (!flip) a).numVerts := by
      rw [evalGame, blockGame_numVerts, programWith_length]
      have := Nat.mul_le_mul_right K.numWorlds (Nat.succ_le_of_lt (nodes_pos a)); omega
    change Wins (evalGame K venv (!flip) a) flip w ↔ _
    have hc := wins_compl (evalGame_wf K venv (!flip) a) hwSub (p := !flip)
    rw [Bool.not_not] at hc
    rw [hc, ih hφ.2 venv (!flip) w hw]
    simp [evalModal, hw]
  | and a b iha ihb =>
    simp only [ModalFormula.WF, Bool.and_eq_true] at hφ
    intro w hw
    let bs := programWith K venv (fun _ => none) flip 0 (.and a b)
    let subA := programWith K venv (fun _ => none) flip 0 a
    let subB := programWith K venv (fun _ => none) flip 0 b
    have hAeq : programWith K venv (fun _ => none) flip 1 a = subA.map (shiftBlock 1) := by
      simpa [subA] using programWith_shift K venv (fun _ => none) flip 0 1 a
    have hBeq : programWith K venv (fun _ => none) flip (1 + nodes a) b =
        subB.map (shiftBlock (1 + nodes a)) := by
      simpa [subB] using programWith_shift K venv (fun _ => none) flip 0 (1 + nodes a) b
    have hown : (evalGame K venv flip (.and a b)).own w = !flip := by
      have h1 := blockGame_own K bs (b := 0) (by simp [bs, programWith]) hw
      simpa only [evalGame, bs, programWith, plain, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero] using h1
    have hadj : (evalGame K venv flip (.and a b)).adj w =
        [1 * K.numWorlds + w, (1 + nodes a) * K.numWorlds + w] := by
      have h1 := blockGame_adj hK bs (b := 0) (by simp [bs, programWith]) hw
        (closed_arcs_bound (by simp [ModalFormula.WF, hφ.1, hφ.2]) 0 (by simp [bs, programWith]))
      simpa only [evalGame, bs, programWith, plain, stepTo, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append] using h1
    have hwlt : w < (evalGame K venv flip (.and a b)).numVerts := by
      rw [evalGame, blockGame_numVerts, programWith_length]
      have := Nat.mul_le_mul_right K.numWorlds (Nat.succ_le_of_lt (nodes_pos (.and a b))); omega
    rw [wins_step_opp (evalGame_wf ..) hwlt (by rw [hown]; cases flip <;> decide), hadj]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have hsubAW := shifted_subgame_wins hK (bs := bs) (sub := subA) (off := 1)
      (closed_arcs_bound hφ.1)
      (by simp [bs, subA, programWith, hAeq]; omega)
      (fun idx hidx => by
        have h1 : 1 + idx = idx + 1 := by omega
        simp only [bs, programWith, hAeq, h1, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp [hidx]), List.getElem_map])
      (p := flip) hw (by rw [programWith_length]; exact nodes_pos a)
    have hsubBW := shifted_subgame_wins hK (bs := bs) (sub := subB) (off := 1 + nodes a)
      (closed_arcs_bound hφ.2)
      (by simp [bs, subB, programWith, hAeq, hBeq, subA, programWith_length]; omega)
      (fun idx hidx => by
        have h1 : 1 + nodes a + idx = (nodes a + idx) + 1 := by omega
        simp only [bs, programWith, hAeq, hBeq, h1, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp [subA, programWith_length])]
        simp [subA, programWith_length])
      (p := flip) hw (by rw [programWith_length]; exact nodes_pos b)
    change (Wins (csr (bs.flatMap (rows K))) flip (1 * K.numWorlds + w) ∧
      Wins (csr (bs.flatMap (rows K))) flip ((1 + nodes a) * K.numWorlds + w)) ↔ _
    rw [hsubAW, hsubBW]
    change (Wins (evalGame K venv flip a) flip w ∧ Wins (evalGame K venv flip b) flip w) ↔ _
    rw [iha hφ.1 venv flip w hw, ihb hφ.2 venv flip w hw]
    simp [evalModal]
  | or a b iha ihb =>
    simp only [ModalFormula.WF, Bool.and_eq_true] at hφ
    intro w hw
    let bs := programWith K venv (fun _ => none) flip 0 (.or a b)
    let subA := programWith K venv (fun _ => none) flip 0 a
    let subB := programWith K venv (fun _ => none) flip 0 b
    have hAeq : programWith K venv (fun _ => none) flip 1 a = subA.map (shiftBlock 1) := by
      simpa [subA] using programWith_shift K venv (fun _ => none) flip 0 1 a
    have hBeq : programWith K venv (fun _ => none) flip (1 + nodes a) b =
        subB.map (shiftBlock (1 + nodes a)) := by
      simpa [subB] using programWith_shift K venv (fun _ => none) flip 0 (1 + nodes a) b
    have hown : (evalGame K venv flip (.or a b)).own w = flip := by
      have h1 := blockGame_own K bs (b := 0) (by simp [bs, programWith]) hw
      simpa only [evalGame, bs, programWith, plain, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero] using h1
    have hadj : (evalGame K venv flip (.or a b)).adj w =
        [1 * K.numWorlds + w, (1 + nodes a) * K.numWorlds + w] := by
      have h1 := blockGame_adj hK bs (b := 0) (by simp [bs, programWith]) hw
        (closed_arcs_bound (by simp [ModalFormula.WF, hφ.1, hφ.2]) 0 (by simp [bs, programWith]))
      simpa only [evalGame, bs, programWith, plain, stepTo, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append] using h1
    have hwlt : w < (evalGame K venv flip (.or a b)).numVerts := by
      rw [evalGame, blockGame_numVerts, programWith_length]
      have := Nat.mul_le_mul_right K.numWorlds (Nat.succ_le_of_lt (nodes_pos (.or a b))); omega
    rw [wins_step_own (evalGame_wf ..) hwlt hown, hadj]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    have hsubAW := shifted_subgame_wins hK (bs := bs) (sub := subA) (off := 1)
      (closed_arcs_bound hφ.1)
      (by simp [bs, subA, programWith, hAeq]; omega)
      (fun idx hidx => by
        have h1 : 1 + idx = idx + 1 := by omega
        simp only [bs, programWith, hAeq, h1, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp [hidx]), List.getElem_map])
      (p := flip) hw (by rw [programWith_length]; exact nodes_pos a)
    have hsubBW := shifted_subgame_wins hK (bs := bs) (sub := subB) (off := 1 + nodes a)
      (closed_arcs_bound hφ.2)
      (by simp [bs, subB, programWith, hAeq, hBeq, subA, programWith_length]; omega)
      (fun idx hidx => by
        have h1 : 1 + nodes a + idx = (nodes a + idx) + 1 := by omega
        simp only [bs, programWith, hAeq, hBeq, h1, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp [subA, programWith_length])]
        simp [subA, programWith_length])
      (p := flip) hw (by rw [programWith_length]; exact nodes_pos b)
    change (Wins (csr (bs.flatMap (rows K))) flip (1 * K.numWorlds + w) ∨
      Wins (csr (bs.flatMap (rows K))) flip ((1 + nodes a) * K.numWorlds + w)) ↔ _
    rw [hsubAW, hsubBW]
    change (Wins (evalGame K venv flip a) flip w ∨ Wins (evalGame K venv flip b) flip w) ↔ _
    rw [iha hφ.1 venv flip w hw, ihb hφ.2 venv flip w hw]
    simp [evalModal]
  | dia a b ih =>
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hφ
    intro w hw
    let bs := programWith K venv (fun _ => none) flip 0 (.dia a b)
    let sub := programWith K venv (fun _ => none) flip 0 b
    have hsubEq : programWith K venv (fun _ => none) flip 1 b = sub.map (shiftBlock 1) := by
      simpa [sub] using programWith_shift K venv (fun _ => none) flip 0 1 b
    have hown : (evalGame K venv flip (.dia a b)).own w = flip := by
      have h1 := blockGame_own K bs (b := 0) (by simp [bs, programWith]) hw
      simpa only [evalGame, bs, programWith, plain, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero] using h1
    have hadj : (evalGame K venv flip (.dia a b)).adj w =
        (K.neighbors a w).map (fun u => 1 * K.numWorlds + u) := by
      have h1 := blockGame_adj hK bs (b := 0) (by simp [bs, programWith]) hw
        (closed_arcs_bound (by simp [ModalFormula.WF, hφ.1, hφ.2]) 0 (by simp [bs, programWith]))
      simpa only [evalGame, bs, programWith, plain, stepTo, hφ.1, ↓reduceIte, Nat.zero_mul,
        Nat.zero_add, List.getElem_cons_zero, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] using h1
    have hwlt : w < (evalGame K venv flip (.dia a b)).numVerts := by
      rw [evalGame, blockGame_numVerts, programWith_length]
      have := Nat.mul_le_mul_right K.numWorlds (Nat.succ_le_of_lt (nodes_pos (.dia a b))); omega
    rw [wins_step_own (evalGame_wf ..) hwlt hown, hadj]
    simp only [List.mem_map, evalModal, hw, decide_true, Bool.true_and, List.any_eq_true]
    have hstepU : ∀ u ∈ K.neighbors a w,
        Wins (evalGame K venv flip (.dia a b)) flip (1 * K.numWorlds + u) ↔
          evalModal K venv b u = true := by
      intro u hu
      have hult := (hK a hφ.1 w hw).2 u hu
      have hsubW := shifted_subgame_wins hK (bs := bs) (sub := sub) (off := 1)
        (closed_arcs_bound hφ.2)
        (by simp [bs, sub, programWith, hsubEq]; omega)
        (fun idx hidx => by simp [bs, programWith, hsubEq, Nat.add_comm])
        (p := flip) hult (by rw [programWith_length]; exact nodes_pos b)
      change Wins (csr (bs.flatMap (rows K))) flip (1 * K.numWorlds + u) ↔ _
      rw [hsubW]
      exact ih hφ.2 venv flip u hult
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, hwu⟩
      exact ⟨u, hu, (hstepU u hu).mp hwu⟩
    · rintro ⟨u, hu, hev⟩
      exact ⟨1 * K.numWorlds + u, ⟨u, hu, rfl⟩, (hstepU u hu).mpr hev⟩
  | box a b ih =>
    simp only [ModalFormula.WF, Bool.and_eq_true, decide_eq_true_eq] at hφ
    intro w hw
    let bs := programWith K venv (fun _ => none) flip 0 (.box a b)
    let sub := programWith K venv (fun _ => none) flip 0 b
    have hsubEq : programWith K venv (fun _ => none) flip 1 b = sub.map (shiftBlock 1) := by
      simpa [sub] using programWith_shift K venv (fun _ => none) flip 0 1 b
    have hown : (evalGame K venv flip (.box a b)).own w = !flip := by
      have h1 := blockGame_own K bs (b := 0) (by simp [bs, programWith]) hw
      simpa only [evalGame, bs, programWith, plain, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero] using h1
    have hadj : (evalGame K venv flip (.box a b)).adj w =
        (K.neighbors a w).map (fun u => 1 * K.numWorlds + u) := by
      have h1 := blockGame_adj hK bs (b := 0) (by simp [bs, programWith]) hw
        (closed_arcs_bound (by simp [ModalFormula.WF, hφ.1, hφ.2]) 0 (by simp [bs, programWith]))
      simpa only [evalGame, bs, programWith, plain, stepTo, hφ.1, ↓reduceIte, Nat.zero_mul,
        Nat.zero_add, List.getElem_cons_zero, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] using h1
    have hwlt : w < (evalGame K venv flip (.box a b)).numVerts := by
      rw [evalGame, blockGame_numVerts, programWith_length]
      have := Nat.mul_le_mul_right K.numWorlds (Nat.succ_le_of_lt (nodes_pos (.box a b))); omega
    rw [wins_step_opp (evalGame_wf ..) hwlt (by rw [hown]; cases flip <;> decide), hadj]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, evalModal,
      hw, decide_true, Bool.true_and, List.all_eq_true]
    refine forall_congr' fun u => imp_congr_right fun hu => ?_
    have hult := (hK a hφ.1 w hw).2 u hu
    have hsubW := shifted_subgame_wins hK (bs := bs) (sub := sub) (off := 1)
      (closed_arcs_bound hφ.2)
      (by simp [bs, sub, programWith, hsubEq]; omega)
      (fun idx hidx => by simp [bs, programWith, hsubEq, Nat.add_comm])
      (p := flip) hult (by rw [programWith_length]; exact nodes_pos b)
    change Wins (csr (bs.flatMap (rows K))) flip (1 * K.numWorlds + u) ↔ _
    rw [hsubW]
    exact ih hφ.2 venv flip u hult
  | everyone as b ih =>
    simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hφ
    intro w hw
    let bs := programWith K venv (fun _ => none) flip 0 (.everyone as b)
    let sub := programWith K venv (fun _ => none) flip 0 b
    have hsubEq : programWith K venv (fun _ => none) flip 1 b = sub.map (shiftBlock 1) := by
      simpa [sub] using programWith_shift K venv (fun _ => none) flip 0 1 b
    have hown : (evalGame K venv flip (.everyone as b)).own w = !flip := by
      have h1 := blockGame_own K bs (b := 0) (by simp [bs, programWith]) hw
      simpa only [evalGame, bs, programWith, plain, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero] using h1
    have hadj : (evalGame K venv flip (.everyone as b)).adj w =
        as.flatMap (fun a => (K.neighbors a w).map (fun u => 1 * K.numWorlds + u)) := by
      have hWFe : (ModalFormula.everyone as b).WF K = true := by
        simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        exact hφ
      have h1 := blockGame_adj hK bs (b := 0) (by simp [bs, programWith]) hw
        (closed_arcs_bound hWFe 0 (by simp [bs, programWith]))
      simp only [evalGame, bs, programWith, plain, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero, List.flatMap_map] at h1 ⊢
      rw [h1]
      have hfm : ∀ l : List Nat, (∀ a ∈ l, a < K.numAgents) →
          l.flatMap (fun a => stepTo K w (some a, 1)) =
            l.flatMap (fun a => (K.neighbors a w).map (fun u => 1 * K.numWorlds + u)) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a l ih' =>
          intro hl
          rw [List.flatMap_cons, List.flatMap_cons, ih' (fun x hx => hl x (List.mem_cons_of_mem a hx))]
          simp [stepTo, hl a List.mem_cons_self]
      exact hfm as hφ.1
    have hwlt : w < (evalGame K venv flip (.everyone as b)).numVerts := by
      rw [evalGame, blockGame_numVerts, programWith_length]
      have := Nat.mul_le_mul_right K.numWorlds (Nat.succ_le_of_lt (nodes_pos (.everyone as b))); omega
    rw [wins_step_opp (evalGame_wf ..) hwlt (by rw [hown]; cases flip <;> decide), hadj]
    simp only [List.mem_flatMap, List.mem_map, forall_exists_index, and_imp, evalModal, hw,
      decide_true, Bool.true_and, List.all_eq_true]
    constructor
    · intro hAll a ha u hu
      have hult := (hK a (hφ.1 a ha) w hw).2 u hu
      have hsubW := shifted_subgame_wins hK (bs := bs) (sub := sub) (off := 1)
        (closed_arcs_bound hφ.2)
        (by simp [bs, sub, programWith, hsubEq]; omega)
        (fun idx hidx => by simp [bs, programWith, hsubEq, Nat.add_comm])
        (p := flip) hult (by rw [programWith_length]; exact nodes_pos b)
      exact (ih hφ.2 venv flip u hult).mp (hsubW.mp (hAll _ a ha u hu rfl))
    · rintro hAll _ a ha u hu rfl
      have hult := (hK a (hφ.1 a ha) w hw).2 u hu
      have hsubW := shifted_subgame_wins hK (bs := bs) (sub := sub) (off := 1)
        (closed_arcs_bound hφ.2)
        (by simp [bs, sub, programWith, hsubEq]; omega)
        (fun idx hidx => by simp [bs, programWith, hsubEq, Nat.add_comm])
        (p := flip) hult (by rw [programWith_length]; exact nodes_pos b)
      exact hsubW.mpr ((ih hφ.2 venv flip u hult).mpr (hAll a ha u hu))
  | common as b ih =>
    classical
    simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hφ
    intro w hw
    rw [commonKnowledge_iff_reachable K hK venv as b hφ.1 hw]
    let G := evalGame K venv flip (.common as b)
    let bs := programWith K venv (fun _ => none) flip 0 (.common as b)
    let sub := programWith K venv (fun _ => none) flip 0 b
    let N := K.numWorlds
    have hsubEq : programWith K venv (fun _ => none) flip 1 b = sub.map (shiftBlock 1) := by
      simpa [sub] using programWith_shift K venv (fun _ => none) flip 0 1 b
    have hWFc : (ModalFormula.common as b).WF K = true := by
      simp only [ModalFormula.WF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact hφ
    have hGsz : G.numVerts = (1 + nodes b) * N := by
      simp [G, evalGame, blockGame_numVerts, programWith_length, nodes, N]
    have hNle : N ≤ G.numVerts := by rw [hGsz, Nat.add_mul, Nat.one_mul]; omega
    have hown0 : ∀ u < N, G.own u = !flip := fun u hu => by
      have h1 := blockGame_own K bs (b := 0) (by simp [bs, programWith]) hu
      simpa only [G, evalGame, bs, programWith, plain, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero] using h1
    have hpr0 : ∀ u < N, G.pr u = 2 * (nodes b + 1) + flip.toNat := fun u hu => by
      have h1 := blockGame_pr K bs (b := 0) (by simp [bs, programWith]) hu
      simpa only [G, evalGame, bs, programWith, plain, Nat.zero_mul, Nat.zero_add,
        List.getElem_cons_zero] using h1
    have hadj0 : ∀ u < N, ∀ v, v ∈ G.adj u ↔
        (∃ u', GroupStep K as u u' ∧ (v = N + u' ∨ v = u')) := by
      intro u hu v
      have ha := blockGame_adj hK bs (b := 0) (by simp [bs, programWith]) hu
        (closed_arcs_bound hWFc 0 (by simp [bs, programWith]))
      simp only [Nat.zero_mul, Nat.zero_add] at ha
      change v ∈ (csr (bs.flatMap (rows K))).adj u ↔ _
      rw [ha]
      simp only [bs, programWith, plain, List.getElem_cons_zero, List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false, GroupStep]
      constructor
      · rintro ⟨arc, ⟨a, ha', rfl | rfl⟩, hstep⟩
        · simp only [stepTo, hφ.1 a ha', ↓reduceIte, List.mem_map, Nat.zero_add, Nat.one_mul] at hstep
          obtain ⟨u', hu', rfl⟩ := hstep
          exact ⟨u', ⟨a, ha', hu'⟩, Or.inl rfl⟩
        · simp only [stepTo, hφ.1 a ha', ↓reduceIte, List.mem_map, Nat.zero_mul, Nat.zero_add] at hstep
          obtain ⟨u', hu', rfl⟩ := hstep
          exact ⟨u', ⟨a, ha', hu'⟩, Or.inr rfl⟩
      · rintro ⟨u', ⟨a, ha', hu'⟩, hv | hv⟩
        · rw [hv]
          refine ⟨(some a, 0 + 1), ⟨a, ha', Or.inl rfl⟩, ?_⟩
          simp only [stepTo, hφ.1 a ha', ↓reduceIte, List.mem_map, Nat.zero_add, Nat.one_mul]
          exact ⟨u', hu', rfl⟩
        · rw [hv]
          refine ⟨(some a, 0), ⟨a, ha', Or.inr rfl⟩, ?_⟩
          simp only [stepTo, hφ.1 a ha', ↓reduceIte, List.mem_map, Nat.zero_mul, Nat.zero_add]
          exact ⟨u', hu', rfl⟩
    have hbodyClosed : ∀ z v, N ≤ z → z < G.numVerts → v ∈ G.adj z → N ≤ v := by
      intro z v hge hlt hv
      have hNpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hw
      have hblt : z / N < bs.length := by
        simp only [G, evalGame, blockGame_numVerts] at hlt
        exact (Nat.div_lt_iff_lt_mul hNpos).mpr hlt
      have hbge : 1 ≤ z / N := (Nat.le_div_iff_mul_le hNpos).mpr (by omega)
      have hmod : z % N < N := Nat.mod_lt z hNpos
      have heq : (z / N) * N + z % N = z := by rw [Nat.mul_comm]; exact Nat.div_add_mod z N
      rw [← heq] at hv
      have hadjz := blockGame_adj hK bs hblt hmod (closed_arcs_bound hWFc _ hblt)
      change v ∈ (csr (bs.flatMap (rows K))).adj _ at hv
      rw [hadjz, List.mem_flatMap] at hv
      obtain ⟨arc, harc, hstep⟩ := hv
      have hk : z / N - 1 < sub.length := by
        simp [bs, programWith, hsubEq] at hblt; omega
      have hblk : bs[z / N] = shiftBlock 1 sub[z / N - 1] := by
        have h1 : z / N = (z / N - 1) + 1 := by omega
        have h2 : bs[(z / N - 1) + 1]'(by omega) = shiftBlock 1 sub[z / N - 1] := by
          simp [bs, programWith, hsubEq]
        simpa only [← h1] using h2
      rw [hblk] at harc
      obtain ⟨arc₀, _, rfl⟩ := List.mem_map.mp harc
      rcases arc₀ with ⟨op, t⟩
      cases op with
      | none =>
        simp only [shiftArc, stepTo, List.map_cons, List.map_nil, List.mem_singleton] at hstep
        have hm := Nat.mul_le_mul_right K.numWorlds (show 1 ≤ t + 1 by omega)
        rw [Nat.one_mul] at hm
        change K.numWorlds ≤ v; omega
      | some a =>
        simp only [shiftArc, stepTo] at hstep
        split at hstep
        · obtain ⟨u', _, rfl⟩ := List.mem_map.mp hstep
          have hm := Nat.mul_le_mul_right K.numWorlds (show 1 ≤ t + 1 by omega)
          rw [Nat.one_mul] at hm
          change K.numWorlds ≤ _; omega
        · cases hstep
    have hsubW : ∀ u < N, Wins G flip (N + u) ↔ evalModal K venv b u = true := by
      intro u hu
      have h1 := shifted_subgame_wins hK (bs := bs) (sub := sub) (off := 1)
        (closed_arcs_bound hφ.2)
        (by simp [bs, sub, programWith, hsubEq]; omega)
        (fun idx hidx => by simp [bs, programWith, hsubEq, Nat.add_comm])
        (p := flip) hu (by rw [programWith_length]; exact nodes_pos b)
      simpa only [G, evalGame, N, Nat.one_mul] using h1.trans (ih hφ.2 venv flip u hu)
    constructor
    · intro hWin
      apply Classical.byContradiction; intro hnotAll
      obtain ⟨v₀, hv₀⟩ := Classical.not_forall.mp hnotAll
      obtain ⟨hreach₀, hv₀ne⟩ := Classical.not_imp.mp hv₀
      have hv₀F : evalModal K venv b v₀ = false := by cases h : evalModal K venv b v₀ <;> simp_all
      have hExBad : ∃ d, ReachBad K as (evalModal K venv b) d w :=
        (reachBad_iff_plus K as (evalModal K venv b) w).mpr ⟨v₀, hreach₀, hv₀F⟩
      obtain ⟨τG, hτmove, hτclosed, hτwin⟩ := wins_global_strat (evalGame_wf K venv flip (.common as b)) (!flip)
      let hasBad (u : Nat) : Prop := ∃ d, ReachBad K as (evalModal K venv b) d u
      let minDist (u : Nat) (h : hasBad u) : Nat :=
        Classical.choose (least_nat (fun d => ReachBad K as (evalModal K venv b) d u) h)
      have minDist_spec (u : Nat) (h : hasBad u) :
          ReachBad K as (evalModal K venv b) (minDist u h) u ∧
          ∀ m, ReachBad K as (evalModal K venv b) m u → minDist u h ≤ m :=
        Classical.choose_spec (least_nat (fun d => ReachBad K as (evalModal K venv b) d u) h)
      have stepBad_ex (u : Nat) (hlt : u < N) (hb : hasBad u) :
          ∃ y, y ∈ G.adj u ∧
            ((N ≤ y ∧ y < G.numVerts ∧ Wins G (!flip) y) ∨
             (y < N ∧ ∃ hb' : hasBad y, minDist y hb' < minDist u hb)) := by
        have hspec := (minDist_spec u hb).1
        generalize hdEq : minDist u hb = d at hspec
        cases d with
        | zero =>
          obtain ⟨v, ⟨a, ha, hv'⟩, hF⟩ := hspec
          have hvlt := (hK a (hφ.1 a ha) u hlt).2 v hv'
          have hNvlt : N + v < G.numVerts := by
            rw [hGsz, Nat.add_mul, Nat.one_mul]
            have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt (nodes_pos b)); omega
          refine ⟨N + v, (hadj0 u hlt _).mpr ⟨v, ⟨a, ha, hv'⟩, Or.inl rfl⟩, Or.inl ⟨Nat.le_add_right _ _, hNvlt, ?_⟩⟩
          exact (wins_compl (evalGame_wf ..) hNvlt).mpr (by rw [hsubW v hvlt, hF]; decide)
        | succ d' =>
          obtain ⟨u', ⟨a, ha, hu'⟩, hrec⟩ := hspec
          have hu'lt := (hK a (hφ.1 a ha) u hlt).2 u' hu'
          have hb' : hasBad u' := ⟨d', hrec⟩
          have hm' : minDist u' hb' ≤ d' := (minDist_spec u' hb').2 d' hrec
          exact ⟨u', (hadj0 u hlt _).mpr ⟨u', ⟨a, ha, hu'⟩, Or.inr rfl⟩,
            Or.inr ⟨hu'lt, hb', by omega⟩⟩
      let stepBad (u : Nat) : Nat :=
        if h : u < N ∧ hasBad u then Classical.choose (stepBad_ex u h.1 h.2) else 0
      have stepBad_spec (u : Nat) (hlt : u < N) (hb : hasBad u) :
          stepBad u ∈ G.adj u ∧
          ((N ≤ stepBad u ∧ stepBad u < G.numVerts ∧ Wins G (!flip) (stepBad u)) ∨
           (stepBad u < N ∧ ∃ hb' : hasBad (stepBad u), minDist (stepBad u) hb' < minDist u hb)) := by
        have h := Classical.choose_spec (stepBad_ex u hlt hb)
        simpa only [stepBad, hlt, hb, and_self, ↓reduceDIte] using h
      let R : Nat → Prop := fun z =>
        (z < N ∧ hasBad z) ∨ (N ≤ z ∧ z < G.numVerts ∧ Wins G (!flip) z)
      let τ : Nat → Nat := fun z => if z < N then stepBad z else τG z
      have hOppW : Wins G (!flip) w := by
        refine ⟨τ, R, Or.inl ⟨hw, hExBad⟩, ?_, ?_, ?_, ?_⟩
        · intro z hz; rcases hz with ⟨hlt, _⟩ | ⟨_, hlt, _⟩ <;> omega
        · intro z hz hoz
          rcases hz with ⟨hlt, hbz⟩ | ⟨hge, hlt, hwz⟩
          · simp only [τ, hlt, ↓reduceIte]
            exact (stepBad_spec z hlt hbz).1
          · have hnotlt : ¬ z < N := by omega
            simp only [τ, hnotlt, ↓reduceIte]
            exact hτmove z hlt hwz hoz
        · intro z y hz hy hτ
          rcases hz with ⟨hlt, hbz⟩ | ⟨hge, hlt, hwz⟩
          · have hyEq : y = stepBad z := by
              have := hτ (hown0 z hlt)
              simpa [τ, hlt] using this
            rw [hyEq]
            rcases (stepBad_spec z hlt hbz).2 with hBody | ⟨hlt', hb', _⟩
            · exact Or.inr hBody
            · exact Or.inl ⟨hlt', hb'⟩
          · have hnotlt : ¬ z < N := by omega
            have hτ' : G.own z = !flip → y = τG z := fun h => by simpa [τ, hnotlt] using hτ h
            right
            exact ⟨hbodyClosed z y hge hlt hy, ParityGame.closed (evalGame_wf ..) hlt hy,
              hτclosed z y hlt hwz hy hτ'⟩
        · intro π hπ0 hst x hl
          have hRall : ∀ k, R (π k) := by
            intro k
            induction k with
            | zero => rw [hπ0]; exact Or.inl ⟨hw, hExBad⟩
            | succ k ih =>
              rcases ih with ⟨hlt, hbz⟩ | ⟨hge, hlt, hwz⟩
              · have hyEq : π (k + 1) = stepBad (π k) := by
                  have := (hst k).2 (hown0 _ hlt)
                  simpa [τ, hlt] using this
                rw [hyEq]
                rcases (stepBad_spec (π k) hlt hbz).2 with hBody | ⟨hlt', hb', _⟩
                · exact Or.inr hBody
                · exact Or.inl ⟨hlt', hb'⟩
              · have hnotlt : ¬ π k < N := by omega
                have hτ' : G.own (π k) = !flip → π (k + 1) = τG (π k) := fun h => by
                  simpa [τ, hnotlt] using (hst k).2 h
                right
                exact ⟨hbodyClosed _ _ hge hlt (hst k).1,
                  ParityGame.closed (evalGame_wf ..) hlt (hst k).1,
                  hτclosed _ _ hlt hwz (hst k).1 hτ'⟩
          -- The play must enter `N..` within `minDist w + 1` steps!
          have hEnter : ∀ d k, π k < N → (hb : hasBad (π k)) → minDist (π k) hb ≤ d →
              ∃ T, N ≤ π T := by
            intro d
            induction d with
            | zero =>
              intro k hlt hb hle0
              have hyEq : π (k + 1) = stepBad (π k) := by
                have := (hst k).2 (hown0 _ hlt); simpa [τ, hlt] using this
              rcases (stepBad_spec (π k) hlt hb).2 with ⟨hge, _, _⟩ | ⟨_, _, hltD⟩
              · exact ⟨k + 1, by rw [hyEq]; exact hge⟩
              · omega
            | succ d ihd =>
              intro k hlt hb hled
              have hyEq : π (k + 1) = stepBad (π k) := by
                have := (hst k).2 (hown0 _ hlt); simpa [τ, hlt] using this
              rcases (stepBad_spec (π k) hlt hb).2 with ⟨hge, _, _⟩ | ⟨hlt', hb', hltD⟩
              · exact ⟨k + 1, by rw [hyEq]; exact hge⟩
              · exact ihd (k + 1) (by rw [hyEq]; exact hlt') (by rw [hyEq]; exact hb')
                  (by simp only [hyEq]; omega)
          obtain ⟨T, hTge⟩ := hEnter (minDist w hExBad) 0 (by rw [hπ0]; exact hw)
            (by rw [hπ0]; exact hExBad) (by simp only [hπ0]; exact Nat.le_refl _)
          have hStay : ∀ k, N ≤ π (T + k) ∧ π (T + k) < G.numVerts ∧ Wins G (!flip) (π (T + k)) := by
            intro k
            induction k with
            | zero =>
              simp only [Nat.add_zero]
              rcases hRall T with ⟨hlt, _⟩ | hbody
              · omega
              · exact hbody
            | succ k ih =>
              have hnext : T + (k + 1) = T + k + 1 := by omega
              rw [hnext]
              have hge' := hbodyClosed _ _ ih.1 ih.2.1 (hst (T + k)).1
              rcases hRall (T + k + 1) with ⟨hlt, _⟩ | hbody
              · omega
              · exact hbody
          apply hτwin (fun k => π (T + k)) (hStay 0).2.1 (hStay 0).2.2
          · intro k
            have hnotlt : ¬ π (T + k) < N := by have := (hStay k).1; omega
            have hnext : T + (k + 1) = T + k + 1 := by omega
            rw [hnext]
            exact ⟨(hst (T + k)).1, fun ho => by simpa [τ, hnotlt] using (hst (T + k)).2 ho⟩
          · exact (limsup_shift T).mpr hl
      exact ((wins_compl (evalGame_wf ..) (Nat.lt_of_lt_of_le hw hNle)).mp hOppW) hWin
    · intro hAll
      obtain ⟨σG, hσmove, hσclosed, hσwin⟩ := wins_global_strat (evalGame_wf K venv flip (.common as b)) flip
      let Good0 (u : Nat) : Prop := ∀ v, PlusGroupReach K as u v → evalModal K venv b v = true
      let R : Nat → Prop := fun z =>
        (z < N ∧ Good0 z) ∨ (N ≤ z ∧ z < G.numVerts ∧ Wins G flip z)
      refine ⟨σG, R, Or.inl ⟨hw, hAll⟩, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases hz with ⟨hlt, _⟩ | ⟨_, hlt, _⟩
        · exact Nat.lt_of_lt_of_le hlt hNle
        · exact hlt
      · intro z hz hoz
        rcases hz with ⟨hlt, _⟩ | ⟨_, hlt, hwz⟩
        · rw [hown0 z hlt] at hoz; cases flip <;> simp at hoz
        · exact hσmove z hlt hwz hoz
      · intro z y hz hy hσ
        rcases hz with ⟨hlt, hgz⟩ | ⟨hge, hlt, hwz⟩
        · obtain ⟨u', hstep, hyEq | hyEq⟩ := (hadj0 z hlt y).mp hy
          · rw [hyEq]; obtain ⟨a, ha, hu'⟩ := hstep
            have hu'lt := (hK a (hφ.1 a ha) z hlt).2 u' hu'
            have hNvlt : N + u' < G.numVerts := by
              rw [hGsz, Nat.add_mul, Nat.one_mul]
              have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt (nodes_pos b)); omega
            right
            refine ⟨Nat.le_add_right _ _, hNvlt, ?_⟩
            exact (hsubW u' hu'lt).mpr (hgz u' ⟨u', ⟨a, ha, hu'⟩, .refl u'⟩)
          · rw [hyEq]; obtain ⟨a, ha, hu'⟩ := hstep
            have hu'lt := (hK a (hφ.1 a ha) z hlt).2 u' hu'
            left
            refine ⟨hu'lt, fun v ⟨u'', hst', hrt⟩ => hgz v ⟨u', ⟨a, ha, hu'⟩, .head hst' hrt⟩⟩
        · right
          exact ⟨hbodyClosed z y hge hlt hy, ParityGame.closed (evalGame_wf ..) hlt hy,
            hσclosed z y hlt hwz hy hσ⟩
      · intro π hπ0 hst x hl
        have hRall : ∀ k, R (π k) := by
          intro k
          induction k with
          | zero => rw [hπ0]; exact Or.inl ⟨hw, hAll⟩
          | succ k ih =>
            rcases ih with ⟨hlt, hgz⟩ | ⟨hge, hlt, hwz⟩
            · obtain ⟨u', hstep, hy | hy⟩ := (hadj0 _ hlt _).mp (hst k).1
              · rw [hy]; obtain ⟨a, ha, hu'⟩ := hstep
                have hu'lt := (hK a (hφ.1 a ha) _ hlt).2 u' hu'
                have hNvlt : N + u' < G.numVerts := by
                  rw [hGsz, Nat.add_mul, Nat.one_mul]
                  have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt (nodes_pos b)); omega
                right
                exact ⟨Nat.le_add_right _ _, hNvlt,
                  (hsubW u' hu'lt).mpr (hgz u' ⟨u', ⟨a, ha, hu'⟩, .refl u'⟩)⟩
              · rw [hy]; obtain ⟨a, ha, hu'⟩ := hstep
                have hu'lt := (hK a (hφ.1 a ha) _ hlt).2 u' hu'
                left
                exact ⟨hu'lt, fun v ⟨u'', hst', hrt⟩ => hgz v ⟨u', ⟨a, ha, hu'⟩, .head hst' hrt⟩⟩
            · right
              exact ⟨hbodyClosed _ _ hge hlt (hst k).1,
                ParityGame.closed (evalGame_wf ..) hlt (hst k).1,
                hσclosed _ _ hlt hwz (hst k).1 (hst k).2⟩
        by_cases hStay0 : ∀ k, π k < N
        · obtain ⟨hinf, _, _⟩ := hl
          obtain ⟨k, _, hpk⟩ := hinf 0
          rw [hpr0 _ (hStay0 k)] at hpk
          rw [← hpk]; simp [side]; cases flip <;> decide
        · obtain ⟨T, hT0⟩ := Classical.not_forall.mp hStay0
          have hTge : N ≤ π T := Nat.le_of_not_lt hT0
          have hBodyT : ∀ k, N ≤ π (T + k) ∧ π (T + k) < G.numVerts ∧ Wins G flip (π (T + k)) := by
            intro k
            induction k with
            | zero =>
              simp only [Nat.add_zero]
              rcases hRall T with ⟨hlt, _⟩ | hbody
              · omega
              · exact hbody
            | succ k ih =>
              have hnext : T + (k + 1) = T + k + 1 := by omega
              rw [hnext]
              have hge' := hbodyClosed _ _ ih.1 ih.2.1 (hst (T + k)).1
              rcases hRall (T + k + 1) with ⟨hlt, _⟩ | hbody
              · omega
              · exact hbody
          apply hσwin (fun k => π (T + k)) (hBodyT 0).2.1 (hBodyT 0).2.2
          · intro k
            have hnext : T + (k + 1) = T + k + 1 := by omega
            rw [hnext]; exact hst (T + k)
          · exact (limsup_shift T).mpr hl
  | mu x b ih =>
    simp only [ModalFormula.WF] at hφ
    let N := K.numWorlds
    let m := nodes b
    let P := 2 * (m + 1) + (!flip).toNat
    let G := evalGame K venv flip (.mu x b)
    let G_S : WorldPred → ParityGame := fun S => evalGame K (updateVarEnv venv x S) flip b
    let bs := programWith K venv (fun _ => none) flip 0 (.mu x b)
    have hWFm : (ModalFormula.mu x b).WF K = true := hφ
    have hbind : BinderEnv N m P flip G G_S := by
      refine ⟨evalGame_wf .., fun S => evalGame_wf ..,
        by simp [G, evalGame, blockGame_numVerts, programWith_length, nodes, m, N],
        fun S => by simp [G_S, evalGame, blockGame_numVerts, programWith_length, m, N],
        fun w hw => by
          have h1 := blockGame_own K bs (b := 0) (by simp [bs, programWith]) hw
          simpa only [G, evalGame, bs, programWith, plain, Nat.zero_mul, Nat.zero_add,
            List.getElem_cons_zero] using h1,
        fun w hw => by
          have h1 := blockGame_pr K bs (b := 0) (by simp [bs, programWith]) hw
          simpa only [G, evalGame, bs, programWith, plain, P, m, Nat.zero_mul, Nat.zero_add,
            List.getElem_cons_zero] using h1,
        fun w hw => by
          have h1 := blockGame_adj hK bs (b := 0) (by simp [bs, programWith]) hw
            (closed_arcs_bound hWFm 0 (by simp [bs, programWith]))
          simpa only [G, evalGame, bs, programWith, plain, stepTo, N, Nat.zero_mul, Nat.zero_add,
            Nat.one_mul, List.getElem_cons_zero, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.map_cons, List.map_nil] using h1,
        ?_, ?_⟩
      · intro v hv
        have hNpos : 0 < N := by
          by_cases h0 : N = 0
          · simp [h0] at hv
          · omega
        have hblt : v / K.numWorlds < nodes b := (Nat.div_lt_iff_lt_mul hNpos).mpr hv
        have hmod : v % K.numWorlds < K.numWorlds := Nat.mod_lt v hNpos
        have heq : N + v = (1 + v / K.numWorlds) * K.numWorlds + v % K.numWorlds := by
          change K.numWorlds + v = _
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (v / K.numWorlds), Nat.add_assoc, Nat.div_add_mod]
        rw [heq]
        dsimp only [G, evalGame, N]
        rw [blockGame_pr K bs (b := 1 + v / K.numWorlds) (by simp [bs, programWith, programWith_length]; omega) hmod]
        have hmem : bs[1 + v / K.numWorlds]'(by simp [bs, programWith, programWith_length]; omega) ∈
            programWith K venv (fun y => if y = x then some 0 else none) flip 1 b := by
          have h1 : 1 + v / K.numWorlds = v / K.numWorlds + 1 := by omega
          simp only [bs, programWith, h1, List.getElem_cons_succ]
          exact List.getElem_mem _
        have hlt := programWith_prio_lt K venv _ flip 1 b _ hmem
        simp only [P, m]; omega
      · intro v hv
        have hNpos : 0 < N := by
          by_cases h0 : N = 0
          · simp [h0] at hv
          · omega
        have hblt : v / K.numWorlds < nodes b := (Nat.div_lt_iff_lt_mul hNpos).mpr hv
        have hmod : v % K.numWorlds < K.numWorlds := Nat.mod_lt v hNpos
        have heq : N + v = (1 + v / K.numWorlds) * K.numWorlds + v % K.numWorlds := by
          change K.numWorlds + v = _
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (v / K.numWorlds), Nat.add_assoc, Nat.div_add_mod]
        have heqv : v = (v / K.numWorlds) * K.numWorlds + v % K.numWorlds := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod v K.numWorlds).symm
        have hbfun : (fun y => if y = x then some 0 else none) = bindLift x (fun _ => none) := by
          funext y; simp [bindLift]
        have h1 : 1 + v / K.numWorlds = v / K.numWorlds + 1 := by omega
        -- Check `binder_blocks_match` at `S = fun _ => false` to decide whether block `v / N` is normal or `var x`!
        have hmatch0 := binder_blocks_match K venv (fun _ => false) x (fun _ => none) flip 0 b hφ
          (v / K.numWorlds) (by rw [programWith_length]; exact hblt) (by rw [programWith_length]; exact hblt)
        rcases hmatch0 with hnorm0 | ⟨hL1, _⟩
        · left
          intro S
          have hmatchS := binder_blocks_match K venv S x (fun _ => none) flip 0 b hφ
            (v / K.numWorlds) (by rw [programWith_length]; exact hblt) (by rw [programWith_length]; exact hblt)
          have hblkEq : bs[1 + v / K.numWorlds]'(by simp [bs, programWith, programWith_length]; omega) =
              shiftBlock 1 ((programWith K (updateVarEnv venv x S) (fun _ => none) flip 0 b)[v / K.numWorlds]'(by
                rw [programWith_length]; exact hblt)) := by
            rcases hmatchS with hnormS | ⟨hL1S, _⟩
            · simpa only [bs, programWith, h1, List.getElem_cons_succ, hbfun] using hnormS
            · -- Impossible because `hnorm0` says `L₁[v/N]` has shifted arcs (all `≥ 1`), whereas `hL1S` has arc `(none, 0)`!
              exfalso
              rw [hL1S] at hnorm0
              have harc : (none, 0) ∈ (shiftBlock 1 ((programWith K (updateVarEnv venv x (fun _ => false))
                  (fun _ => none) flip 0 b)[v / K.numWorlds]'(by rw [programWith_length]; exact hblt))).arcs := by
                rw [← hnorm0]; simp [plain]
              obtain ⟨arc₀, _, hEqArc⟩ := List.mem_map.mp harc
              simp [shiftArc] at hEqArc
          have hsubB := closed_arcs_bound (K := K) (venv := updateVarEnv venv x S) (flip := flip) hφ
            (v / K.numWorlds) (by rw [programWith_length]; exact hblt)
          refine ⟨?_, ?_, ?_⟩
          · have h2 := blockGame_own K (programWith K (updateVarEnv venv x S) (fun _ => none) flip 0 b)
              (by rw [programWith_length]; exact hblt) hmod
            rw [← heqv] at h2
            rw [heq]
            dsimp only [G, G_S, evalGame, N]
            rw [blockGame_own K bs (b := 1 + v / K.numWorlds) (by simp [bs, programWith, programWith_length]; omega) hmod, hblkEq]
            exact h2.symm
          · have h2 := blockGame_pr K (programWith K (updateVarEnv venv x S) (fun _ => none) flip 0 b)
              (by rw [programWith_length]; exact hblt) hmod
            rw [← heqv] at h2
            rw [heq]
            dsimp only [G, G_S, evalGame, N]
            rw [blockGame_pr K bs (b := 1 + v / K.numWorlds) (by simp [bs, programWith, programWith_length]; omega) hmod, hblkEq]
            exact h2.symm
          · have h2 := blockGame_adj hK (programWith K (updateVarEnv venv x S) (fun _ => none) flip 0 b)
              (by rw [programWith_length]; exact hblt) hmod hsubB
            rw [← heqv] at h2
            rw [heq]
            dsimp only [G, G_S, evalGame, N]
            rw [blockGame_adj hK bs (b := 1 + v / K.numWorlds) (by simp [bs, programWith, programWith_length]; omega) hmod
              (closed_arcs_bound hWFm _ (by simp [bs, programWith, programWith_length]; omega)), hblkEq]
            change _ = ((csr _).adj v).map _
            rw [h2]
            simp only [shiftBlock, List.flatMap_map, List.map_flatMap]
            congr 1; funext arc
            simpa only [Nat.one_mul] using stepTo_shiftArc K (v % K.numWorlds) 1 arc
        · right
          refine ⟨v % K.numWorlds, hmod, ?_, ?_, fun S => ?_⟩
          · rw [heq]
            dsimp only [G, evalGame, N]
            rw [blockGame_own K bs (b := 1 + v / K.numWorlds) (by simp [bs, programWith, programWith_length]; omega) hmod]
            have hL1' : bs[1 + v / K.numWorlds]'(by simp [bs, programWith, programWith_length]; omega) =
                plain flip [(none, 0)] := by
              simpa only [bs, programWith, h1, List.getElem_cons_succ, hbfun] using hL1
            rw [hL1']; rfl
          · rw [heq]
            dsimp only [G, evalGame, N]
            rw [blockGame_adj hK bs (b := 1 + v / K.numWorlds) (by simp [bs, programWith, programWith_length]; omega) hmod
              (closed_arcs_bound hWFm _ (by simp [bs, programWith, programWith_length]; omega))]
            have hL1' : bs[1 + v / K.numWorlds]'(by simp [bs, programWith, programWith_length]; omega) =
                plain flip [(none, 0)] := by
              simpa only [bs, programWith, h1, List.getElem_cons_succ, hbfun] using hL1
            rw [hL1']; simp [plain, stepTo]
          · have hmatchS := binder_blocks_match K venv S x (fun _ => none) flip 0 b hφ
              (v / K.numWorlds) (by rw [programWith_length]; exact hblt) (by rw [programWith_length]; exact hblt)
            have hL2S : (programWith K (updateVarEnv venv x S) (fun _ => none) flip 0 b)[v / K.numWorlds]'(by
                rw [programWith_length]; exact hblt) = ⟨fun w => S w != flip, 0, []⟩ := by
              rcases hmatchS with hnormS | ⟨_, h2⟩
              · exfalso
                rw [hL1] at hnormS
                have harc : (none, 0) ∈ (shiftBlock 1 ((programWith K (updateVarEnv venv x S)
                    (fun _ => none) flip 0 b)[v / K.numWorlds]'(by rw [programWith_length]; exact hblt))).arcs := by
                  rw [← hnormS]; simp [plain]
                obtain ⟨arc₀, _, hEqArc⟩ := List.mem_map.mp harc
                simp [shiftArc] at hEqArc
              · exact h2
            refine ⟨?_, ?_⟩
            · have h2 := blockGame_own K (programWith K (updateVarEnv venv x S) (fun _ => none) flip 0 b)
                (by rw [programWith_length]; exact hblt) hmod
              rw [← heqv] at h2
              dsimp only [G_S, evalGame]
              rw [h2, hL2S]
            · have h2 := blockGame_adj hK (programWith K (updateVarEnv venv x S) (fun _ => none) flip 0 b)
                (by rw [programWith_length]; exact hblt) hmod
                (closed_arcs_bound hφ _ (by rw [programWith_length]; exact hblt))
              rw [← heqv] at h2
              dsimp only [G_S, evalGame]
              rw [h2, hL2S]; rfl
    exact wins_binder_lfp hbind (by simp [P, side]; cases flip <;> decide)
      (body_monotoneOn K hK venv x b hφ) (fun S w hw => ih hφ (updateVarEnv venv x S) flip w hw)
      (nodes_pos b)
  | nu x b ih =>
    simp only [ModalFormula.WF] at hφ
    let N := K.numWorlds
    let m := nodes b
    let P := 2 * (m + 1) + flip.toNat
    let G := evalGame K venv flip (.nu x b)
    let G_S : WorldPred → ParityGame := fun S => evalGame K (updateVarEnv venv x S) flip b
    let bs := programWith K venv (fun _ => none) flip 0 (.nu x b)
    have hWFn : (ModalFormula.nu x b).WF K = true := hφ
    have hbind : BinderEnv N m P flip G G_S := by
      refine ⟨evalGame_wf .., fun S => evalGame_wf ..,
        by simp [G, evalGame, blockGame_numVerts, programWith_length, nodes, m, N],
        fun S => by simp [G_S, evalGame, blockGame_numVerts, programWith_length, m, N],
        fun w hw => by
          have h1 := blockGame_own K bs (b := 0) (by simp [bs, programWith]) hw
          simpa only [G, evalGame, bs, programWith, plain, Nat.zero_mul, Nat.zero_add,
            List.getElem_cons_zero] using h1,
        fun w hw => by
          have h1 := blockGame_pr K bs (b := 0) (by simp [bs, programWith]) hw
          simpa only [G, evalGame, bs, programWith, plain, P, m, Nat.zero_mul, Nat.zero_add,
            List.getElem_cons_zero] using h1,
        fun w hw => by
          have h1 := blockGame_adj hK bs (b := 0) (by simp [bs, programWith]) hw
            (closed_arcs_bound hWFn 0 (by simp [bs, programWith]))
          simpa only [G, evalGame, bs, programWith, plain, stepTo, N, Nat.zero_mul, Nat.zero_add,
            Nat.one_mul, List.getElem_cons_zero, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.map_cons, List.map_nil] using h1,
        ?_, ?_⟩
      · intro v hv
        have hNpos : 0 < N := by
          by_cases h0 : N = 0
          · simp [h0] at hv
          · omega
        have hblt : v / K.numWorlds < nodes b := (Nat.div_lt_iff_lt_mul hNpos).mpr hv
        have hmod : v % K.numWorlds < K.numWorlds := Nat.mod_lt v hNpos
        have heq : N + v = (1 + v / K.numWorlds) * K.numWorlds + v % K.numWorlds := by
          change K.numWorlds + v = _
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (v / K.numWorlds), Nat.add_assoc, Nat.div_add_mod]
        rw [heq]
        dsimp only [G, evalGame, N]
        rw [blockGame_pr K bs (b := 1 + v / K.numWorlds) (by simp [bs, programWith, programWith_length]; omega) hmod]
        have hmem : bs[1 + v / K.numWorlds]'(by simp [bs, programWith, programWith_length]; omega) ∈
            programWith K venv (fun y => if y = x then some 0 else none) flip 1 b := by
          have h1 : 1 + v / K.numWorlds = v / K.numWorlds + 1 := by omega
          simp only [bs, programWith, h1, List.getElem_cons_succ]
          exact List.getElem_mem _
        have hlt := programWith_prio_lt K venv _ flip 1 b _ hmem
        simp only [P, m]; omega
      · intro v hv
        have hNpos : 0 < N := by
          by_cases h0 : N = 0
          · simp [h0] at hv
          · omega
        have hblt : v / K.numWorlds < nodes b := (Nat.div_lt_iff_lt_mul hNpos).mpr hv
        have hmod : v % K.numWorlds < K.numWorlds := Nat.mod_lt v hNpos
        have heq : N + v = (1 + v / K.numWorlds) * K.numWorlds + v % K.numWorlds := by
          change K.numWorlds + v = _
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (v / K.numWorlds), Nat.add_assoc, Nat.div_add_mod]
        have heqv : v = (v / K.numWorlds) * K.numWorlds + v % K.numWorlds := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod v K.numWorlds).symm
        have hbfun : (fun y => if y = x then some 0 else none) = bindLift x (fun _ => none) := by
          funext y; simp [bindLift]
        have h1 : 1 + v / K.numWorlds = v / K.numWorlds + 1 := by omega
        have hmatch0 := binder_blocks_match K venv (fun _ => false) x (fun _ => none) flip 0 b hφ
          (v / K.numWorlds) (by rw [programWith_length]; exact hblt) (by rw [programWith_length]; exact hblt)
        rcases hmatch0 with hnorm0 | ⟨hL1, _⟩
        · left
          intro S
          have hmatchS := binder_blocks_match K venv S x (fun _ => none) flip 0 b hφ
            (v / K.numWorlds) (by rw [programWith_length]; exact hblt) (by rw [programWith_length]; exact hblt)
          have hblkEq : bs[1 + v / K.numWorlds]'(by simp [bs, programWith, programWith_length]; omega) =
              shiftBlock 1 ((programWith K (updateVarEnv venv x S) (fun _ => none) flip 0 b)[v / K.numWorlds]'(by
                rw [programWith_length]; exact hblt)) := by
            rcases hmatchS with hnormS | ⟨hL1S, _⟩
            · simpa only [bs, programWith, h1, List.getElem_cons_succ, hbfun] using hnormS
            · exfalso
              rw [hL1S] at hnorm0
              have harc : (none, 0) ∈ (shiftBlock 1 ((programWith K (updateVarEnv venv x (fun _ => false))
                  (fun _ => none) flip 0 b)[v / K.numWorlds]'(by rw [programWith_length]; exact hblt))).arcs := by
                rw [← hnorm0]; simp [plain]
              obtain ⟨arc₀, _, hEqArc⟩ := List.mem_map.mp harc
              simp [shiftArc] at hEqArc
          have hsubB := closed_arcs_bound (K := K) (venv := updateVarEnv venv x S) (flip := flip) hφ
            (v / K.numWorlds) (by rw [programWith_length]; exact hblt)
          refine ⟨?_, ?_, ?_⟩
          · have h2 := blockGame_own K (programWith K (updateVarEnv venv x S) (fun _ => none) flip 0 b)
              (by rw [programWith_length]; exact hblt) hmod
            rw [← heqv] at h2
            rw [heq]
            dsimp only [G, G_S, evalGame, N]
            rw [blockGame_own K bs (b := 1 + v / K.numWorlds) (by simp [bs, programWith, programWith_length]; omega) hmod, hblkEq]
            exact h2.symm
          · have h2 := blockGame_pr K (programWith K (updateVarEnv venv x S) (fun _ => none) flip 0 b)
              (by rw [programWith_length]; exact hblt) hmod
            rw [← heqv] at h2
            rw [heq]
            dsimp only [G, G_S, evalGame, N]
            rw [blockGame_pr K bs (b := 1 + v / K.numWorlds) (by simp [bs, programWith, programWith_length]; omega) hmod, hblkEq]
            exact h2.symm
          · have h2 := blockGame_adj hK (programWith K (updateVarEnv venv x S) (fun _ => none) flip 0 b)
              (by rw [programWith_length]; exact hblt) hmod hsubB
            rw [← heqv] at h2
            rw [heq]
            dsimp only [G, G_S, evalGame, N]
            rw [blockGame_adj hK bs (b := 1 + v / K.numWorlds) (by simp [bs, programWith, programWith_length]; omega) hmod
              (closed_arcs_bound hWFn _ (by simp [bs, programWith, programWith_length]; omega)), hblkEq]
            change _ = ((csr _).adj v).map _
            rw [h2]
            simp only [shiftBlock, List.flatMap_map, List.map_flatMap]
            congr 1; funext arc
            simpa only [Nat.one_mul] using stepTo_shiftArc K (v % K.numWorlds) 1 arc
        · right
          refine ⟨v % K.numWorlds, hmod, ?_, ?_, fun S => ?_⟩
          · rw [heq]
            dsimp only [G, evalGame, N]
            rw [blockGame_own K bs (b := 1 + v / K.numWorlds) (by simp [bs, programWith, programWith_length]; omega) hmod]
            have hL1' : bs[1 + v / K.numWorlds]'(by simp [bs, programWith, programWith_length]; omega) =
                plain flip [(none, 0)] := by
              simpa only [bs, programWith, h1, List.getElem_cons_succ, hbfun] using hL1
            rw [hL1']; rfl
          · rw [heq]
            dsimp only [G, evalGame, N]
            rw [blockGame_adj hK bs (b := 1 + v / K.numWorlds) (by simp [bs, programWith, programWith_length]; omega) hmod
              (closed_arcs_bound hWFn _ (by simp [bs, programWith, programWith_length]; omega))]
            have hL1' : bs[1 + v / K.numWorlds]'(by simp [bs, programWith, programWith_length]; omega) =
                plain flip [(none, 0)] := by
              simpa only [bs, programWith, h1, List.getElem_cons_succ, hbfun] using hL1
            rw [hL1']; simp [plain, stepTo]
          · have hmatchS := binder_blocks_match K venv S x (fun _ => none) flip 0 b hφ
              (v / K.numWorlds) (by rw [programWith_length]; exact hblt) (by rw [programWith_length]; exact hblt)
            have hL2S : (programWith K (updateVarEnv venv x S) (fun _ => none) flip 0 b)[v / K.numWorlds]'(by
                rw [programWith_length]; exact hblt) = ⟨fun w => S w != flip, 0, []⟩ := by
              rcases hmatchS with hnormS | ⟨_, h2⟩
              · exfalso
                rw [hL1] at hnormS
                have harc : (none, 0) ∈ (shiftBlock 1 ((programWith K (updateVarEnv venv x S)
                    (fun _ => none) flip 0 b)[v / K.numWorlds]'(by rw [programWith_length]; exact hblt))).arcs := by
                  rw [← hnormS]; simp [plain]
                obtain ⟨arc₀, _, hEqArc⟩ := List.mem_map.mp harc
                simp [shiftArc] at hEqArc
              · exact h2
            refine ⟨?_, ?_⟩
            · have h2 := blockGame_own K (programWith K (updateVarEnv venv x S) (fun _ => none) flip 0 b)
                (by rw [programWith_length]; exact hblt) hmod
              rw [← heqv] at h2
              dsimp only [G_S, evalGame]
              rw [h2, hL2S]
            · have h2 := blockGame_adj hK (programWith K (updateVarEnv venv x S) (fun _ => none) flip 0 b)
                (by rw [programWith_length]; exact hblt) hmod
                (closed_arcs_bound hφ _ (by rw [programWith_length]; exact hblt))
              rw [← heqv] at h2
              dsimp only [G_S, evalGame]
              rw [h2, hL2S]; rfl
    exact wins_binder_gfp hbind (by simp [P, side]; cases flip <;> decide)
      (body_monotoneOn K hK venv x b hφ) (fun S w hw => ih hφ (updateVarEnv venv x S) flip w hw)
      (nodes_pos b)

/-- **Headline Theorem 1 — Denotational-to-Game Equivalence (`evalModal_iff_gameModels`)**:
For every well-formed Kripke frame `K`, well-formed modal $\mu$-calculus formula `φ`, and
world `w < K.numWorlds`, Knaster–Tarski evaluation `evalModal K emptyVarEnv φ w = true` holds
iff Even wins position `(0, w)` in `evalParityGame K φ`. -/
theorem evalModal_iff_gameModels
    {K : KripkeFrame} (hK : K.WF)
    {φ : ModalFormula} (hφ : φ.WF K = true)
    {w : Nat} (hw : w < K.numWorlds) :
    evalModal K emptyVarEnv φ w = true ↔ GameModels K φ w := by
  unfold GameModels
  rw [← evalGame_emptyVarEnv K φ]
  exact (evalGame_iff_flip hK φ hφ emptyVarEnv false w hw).symm

/-- **Headline Theorem 2 — End-to-End Linear Modal $\mu$-Calculus Certification**:
Every well-formed `(K, φ)` admits a single-permutation certificate `C` checked in at most
`15 * formulaSize φ * frameSize K` row-model operations, and EVERY accepted certificate `C`
decides `evalModal K emptyVarEnv φ w = true` exactly at every world `w < K.numWorlds`. -/
theorem modal_evalModal_certification
    {K : KripkeFrame} (hK : K.WF)
    {φ : ModalFormula} (hφ : φ.WF K = true)
    {w : Nat} (hw : w < K.numWorlds) :
    let G := evalParityGame K φ
    (∃ C, checkParitySinglePerm G C = true) ∧
    ∀ C, checkParitySinglePerm G C = true →
      (C.w w = false ↔ evalModal K emptyVarEnv φ w = true) ∧
      (checkParitySinglePermCounted G C).2 ≤ 15 * formulaSize φ * frameSize K := by
  obtain ⟨hex, hall⟩ := modal_certification K φ w hw
  refine ⟨hex, fun C hC => ?_⟩
  obtain ⟨hgm, hcost⟩ := hall C hC
  exact ⟨hgm.trans (evalModal_iff_gameModels hK hφ hw).symm, hcost⟩

/-- **Headline Theorem 3 — End-to-End 64-Bit Circuit Certification for `evalModal`**:
Any satisfying witness of `emitParitySinglePermCircuit (evalParityGame K φ)` pins every
world's public output word `pub[w]?` directly to `bit (!(evalModal K emptyVarEnv φ w))`
(`0#64` iff `evalModal = true`, `1#64` iff `evalModal = false`). -/
theorem modal_circuit_evalModal_exact
    {K : KripkeFrame} (hK : K.WF)
    {φ : ModalFormula} (hφ : φ.WF K = true)
    (hfit : Fits (evalParityGame K φ))
    {pub : List Word} {wit : Trace}
    (hsat : (emitParitySinglePermCircuit (evalParityGame K φ)).Sat pub wit)
    {w : Nat} (hw : w < K.numWorlds) :
    pub[w]? = some (bit (!(evalModal K emptyVarEnv φ w))) := by
  have hwf := (modal_linear K φ).1
  have hpub := circuit_sound hwf hfit hsat
  have hC := (modal_linear K φ).2.1
  have hcert := (modal_evalModal_certification hK hφ hw).2 _ hC
  have hwlt : w < (evalParityGame K φ).numVerts := by
    rw [evalParityGame, blockGame_numVerts, program_length]
    have := Nat.mul_le_mul_right K.numWorlds (Nat.succ_le_of_lt (nodes_pos φ)); omega
  rw [hpub, parityWinPubIo, publicBits, ParityGame.verts, List.getElem?_map,
    List.getElem?_range hwlt]
  simp only [Option.map_some, Option.some.injEq]
  congr 1
  cases hev : evalModal K emptyVarEnv φ w with
  | true => exact hcert.1.mpr hev
  | false =>
    cases hcw : (solveParityCertifying (evalParityGame K φ)).w w with
    | false => exact absurd (hcert.1.mp hcw) (by simp [hev])
    | true => rfl

/-! ## 5. Necessity Refutations (`#tooth`) -/

/-- **Necessity of `K.WF` (`#tooth`)**:
On `overflowFrame2` (`numWorlds = 1`, `neighbors 0 0 = [2]`), `evalModal` evaluates
`◇₀ (⊥ ∨ ⊤)` at world `0` to `false` (because `evalModal` checks `u < 1` at `⊤` and `⊥`),
whereas `stepTo` computes `1 * 1 + 2 = 3` which overflows into block `3` (`⊤`), so Even wins! -/
private def overflowFrame2 : KripkeFrame where
  numWorlds := 1
  numAgents := 1
  numProps := 0
  neighbors := fun _ _ => [2]
  valProp := fun _ _ => false

#tooth non_wf_frame_diverges :
    let φ : ModalFormula := .dia 0 (.or .bot .top)
    ¬ overflowFrame2.WF ∧
    φ.WF overflowFrame2 = true ∧
    evalModal overflowFrame2 emptyVarEnv φ 0 = false ∧
    GameModels overflowFrame2 φ 0 := by
  let φ : ModalFormula := .dia 0 (.or .bot .top)
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro hwf
    have h2 := (hwf 0 (by decide) 0 (by decide)).2 2 List.mem_cons_self
    simp [overflowFrame2] at h2
  · let C : SinglePermCert := ⟨#[false, false, true, false], #[3, 3, 0, 0], #[0, 1, 3, 2]⟩
    have hC : checkParitySinglePerm (evalParityGame overflowFrame2 φ) C = true := by decide
    exact (winner_iff hC (by decide)).mp rfl

/-- **Necessity of `φ.WF K = true` (`#tooth`)**:
The non-monotone formula `μ X. ¬ X` is rejected by `ModalFormula.WF` (because `X` is free
inside `neg`). On a 1-world frame, `evalModal` runs `iterBot` for 1 step (`iterBot 0 = false`,
`iterBot 1 = !false = true`), whereas `evalParityGame` creates an ODD self-loop (`priority 7`,
Even loses), so `evalModal = true` while `¬ GameModels`! -/
private def oneWorldFrame : KripkeFrame where
  numWorlds := 1
  numAgents := 0
  numProps := 0
  neighbors := fun _ _ => []
  valProp := fun _ _ => false

#tooth unclosed_neg_diverges :
    let φ : ModalFormula := .mu 0 (.neg (.var 0))
    oneWorldFrame.WF ∧
    φ.WF oneWorldFrame = false ∧
    evalModal oneWorldFrame emptyVarEnv φ 0 = true ∧
    ¬ GameModels oneWorldFrame φ 0 := by
  let φ : ModalFormula := .mu 0 (.neg (.var 0))
  refine ⟨fun a ha => by simp [oneWorldFrame] at ha, by decide, by decide, ?_⟩
  let C : SinglePermCert := ⟨#[true, true, true], #[1, 2, 0], #[2, 0, 1]⟩
  have hC : checkParitySinglePerm (evalParityGame oneWorldFrame φ) C = true := by decide
  intro hgm
  have hfalse := (winner_iff hC (by decide)).mpr hgm
  exact Bool.noConfusion hfalse

#assert_std_axioms
  programWith_length programWith_emptyVarEnv evalGame_emptyVarEnv evalGame_wf
  programWith_shift programWith_congr_unbound programWith_arcs_bound programWith_prio_lt
  binder_blocks_match flatMap_rows_length flatMap_rows_get stepTo_lt stepTo_shiftArc
  blockGame_numVerts blockGame_own blockGame_pr blockGame_adj
  wins_compl wins_global_strat limsup_shift wins_step_own wins_step_opp wins_terminal
  wins_closed_subgame wins_binder_lfp wins_binder_gfp
  evalGame_iff_flip evalModal_iff_gameModels modal_evalModal_certification
  modal_circuit_evalModal_exact non_wf_frame_diverges unclosed_neg_diverges

end Dsig.Logic.ModalMuParityBridge

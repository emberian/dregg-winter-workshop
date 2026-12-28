-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.AgileVerifierPending
import PanZk.ZkLean.AgileVerifierShards
import PanZk.ZkLean.NamedGoal
import Dsig.Tactics.StdAxioms

/-!
# What the three certificates of a deferral show

`SolanaSquaredAgile.entryProg` takes `Defer` (move 6) with three `.zolean` certificates. Their goals are
`AdmitsVerifier` of the new verifier, `ParetoEquiv` with its finder named, and `Migrates`, the last two
from the verifier that the root is written for.

* `defer_shown`: proofs of the three goals over `AgileVerifierEnv.env` are the premises of `Run'.defer`,
  for a cell with any root and any verifier in force.
* `a_deferral_has_one_finder`: two goals of `ParetoEquiv` with a finder are one only for one finder.
* `deferred_account_keeps_its_identity`: so an account that began under an admitted verifier keeps its
  identity over a deferral and all that led to it.

That an accepted run of the book asked for these three certificates, and what else it did, is `agile_defer`
(`SolanaSquaredAgileEntryDefer`). Between the two is what `SolanaSquaredAgileDagTrace` leaves open: that the
registered statements of a certificate's shards make a derivation of its goal.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.ZkLean PanZk.ZkLean.KernelPrelude PanZk.ZkLean.AgileVerifierEnv PanZk.ZkLean.AgileVerifierModel
open PanZk.ZkLean.AgileVerifierConsistency PanZk.ZkLean.KernelPreludeModel
open PanZk.ZkLean.KernelModel hiding entries val constVal
open PanZk.ZkLean.VaultFloor (Bits)
open PanZk.ZkLean.AgileVerifier
open PanZk.ZkLean.AgileVerifierShards (LowProved)

set_option autoImplicit false

/-- The constants that `paretoGoalM` names the finder with. -/
def finderNames : NamedGoal.Names :=
  ⟨.const iAnd [], .const iEq [.succ .zero], .const iBits [], .const iBitsNil [], .const iBitsB0 [], .const iBitsB1 []⟩

def admitsE (id : Identity) (new : Impl) : Expr :=
  goalE id.ports id.exit id.permitted new.code new.vk new.rounds new.bound new.com new.view new.inv new.labels

def paretoE (id : Identity) (w new : Impl) (t : Translation) (finder : List Bool) : Expr :=
  finderNames.named (goalParetoE id.ports w.code w.vk w.com w.view w.inv new.code new.vk new.com new.view new.inv
    t.to t.nxt t.wit t.back t.nxt' t.wit') finder

def migratesE (mg : Mig) (w new : Impl) : Expr :=
  goalMigratesE mg.code mg.vk mg.rounds mg.bound w.com w.view w.inv new.com new.view new.inv

/-- The bits of an address, as Lean has them. -/
def bitsFrom : List Bool → Bits
  | [] => .nil
  | false :: l => .b0 (bitsFrom l)
  | true :: l => .b1 (bitsFrom l)

theorem address_eq : ∀ f, finderNames.address f = bitsE (bitsFrom f)
  | [] => rfl
  | false :: l => congrArg (Expr.app (.const iBitsB0 [])) (address_eq l)
  | true :: l => congrArg (Expr.app (.const iBitsB1 [])) (address_eq l)

universe w
variable {N : Nat} {M : SetModel.{w} N} {ℓ : Nat → Nat} {ρ : Nat → Pt M} {σ : List (Pt M)}

theorem v_named {goal : Expr} {P : Prop} (h : V (vals M) ℓ ρ goal σ P) (f : List Bool) :
    V (vals M) ℓ ρ (finderNames.named goal f) σ (P ∧ bitsFrom f = bitsFrom f) := by
  unfold NamedGoal.Names.named
  rw [address_eq]
  exact v_and h (v_eq (h_const rfl M.nat_U) (v_bitsE _) (v_bitsE _))

/-- **The certificates of a deferral are what the chain's rule asks for it.** `im` is the verifier in
force, `w` the one that the root `r` is written for. -/
theorem defer_shown (I : Interp) {id : Identity} {w new : Impl} {t : Translation} {mg : Mig} {finder : List Bool}
    (admits : LowProved env (admitsE id new)) (pareto : LowProved env (paretoE id w new t finder))
    (migrates : LowProved env (migratesE mg w new)) (one : w.rounds = 0) (one' : new.rounds = 0)
    {start : Cell'} {es : List Event} {im : Impl} {r : Nat} (run : Run' I id start es ⟨im, w, r⟩) :
    Run' I id start es ⟨new, w, r⟩ := by
  obtain ⟨_, ha⟩ := admits
  obtain ⟨_, hp⟩ := pareto
  obtain ⟨_, hm⟩ := migrates
  exact .defer run (agile_admits_consistent_below_three ha)
    (of_model KernelSets.threeUniverses (by decide)
      (fun _ => v_named (v_goalParetoE id.ports w.code w.vk w.com w.view w.inv new.code new.vk new.com new.view
        new.inv t.to t.nxt t.wit t.back t.nxt' t.wit') finder) hp).1
    one one' (agile_migrates_below_three hm)

theorem a_deferral_has_one_finder {id id' : Identity} {w new w' new' : Impl} {t t' : Translation} {f g : List Bool}
    (len : f.length = g.length) (same : paretoE id w new t f = paretoE id' w' new' t' g) : f = g :=
  (NamedGoal.named_names_one (by decide) len same).2

/-- **An account keeps its identity over a deferral.** -/
theorem deferred_account_keeps_its_identity {I : Interp} {Q : Nat → Nat → Prop} (cover : QueryCover I Q) (hl : Lawful I.alu)
    {id : Identity} {g : Impl} {s₀ : Nat → Nat} (hg : Admits id g) (h₀ : holds I.H I.alu I.sg I.ex g.inv s₀)
    {w new im : Impl} {t : Translation} {mg : Mig} {finder : List Bool}
    (admits : LowProved env (admitsE id new)) (pareto : LowProved env (paretoE id w new t finder))
    (migrates : LowProved env (migratesE mg w new)) (one : w.rounds = 0) (one' : new.rounds = 0)
    {es : List Event} {r : Nat} (run : Run' I id ⟨g, g, root I.H I.alu I.sg I.ex g.com s₀⟩ es ⟨im, w, r⟩) (cost : LobCost I g es) :
    Admits id new ∧
      ((∃ s, r = root I.H I.alu I.sg I.ex w.com s ∧ holds I.H I.alu I.sg I.ex w.inv s ∧ Tracks I id g s₀ es w s) ∨
        Excused I Q id g s₀ es) :=
  deferred_chain_sound cover hl hg h₀ (defer_shown I admits pareto migrates one one' run) cost

#assert_std_axioms defer_shown a_deferral_has_one_finder deferred_account_keeps_its_identity

end PanZk.Zkvm.SolanaSquared.Agile

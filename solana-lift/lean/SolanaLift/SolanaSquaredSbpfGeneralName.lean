-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneral

/-! # Two name formats

The chain directory names all eighteen words. A later deployment uses
four zero words in place of the key and stores only the first four output
words. Its address must therefore be checked independently.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared.Book (Comp Word Dg headD50)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence (programNameSpec headDgOf)

set_option autoImplicit false

def masked (img : List Word) := Dg.zero.words ++ img.drop 4

def deployedName (img : List Word) : Dg := headDgOf (programNameSpec (masked img))

namespace DeployedSparse

variable {env : ExecEnv} (d : DeployedSparse env) {H : Comp} {img : List Word}

def DeployedClash (H : Comp) (opened : List Word) : Prop :=
  opened.length = 18 ∧ masked opened ≠ masked (d.image H) ∧
    deployedName opened = deployedName (d.image H)

/-- Supplying a matching name alone does not authorize a change of key. -/
theorem image_of_deployed (len : img.length = 18) (key : img.take 4 = d.key.words)
    (named : deployedName img = deployedName (d.image H)) :
    img = d.image H ∨ d.DeployedClash H img := by
  by_cases same : masked img = masked (d.image H)
  · have tail : img.drop 4 = (d.image H).drop 4 := List.append_cancel_left same
    have pre : img.take 4 = (d.image H).take 4 := key
    left
    calc
      img = img.take 4 ++ img.drop 4 := (List.take_append_drop 4 img).symm
      _ = (d.image H).take 4 ++ (d.image H).drop 4 := by rw [pre, tail]
      _ = d.image H := List.take_append_drop 4 (d.image H)
  · exact Or.inr ⟨len, same, named⟩

inductive Named (H : Comp) (opened : List Word) : Prop where
  | directory (name : headD50 (programNameSpec opened) = d.name H)
  | deployed (key : opened.take 4 = d.key.words)
      (name : deployedName opened = deployedName (d.image H))

theorem Named.resolve {d : DeployedSparse env} (h : d.Named H img) (len : img.length = 18) :
    img = d.image H ∨ d.NameClash H img ∨ d.DeployedClash H img := by
  cases h with
  | directory eq => exact (d.image_of_name len eq).imp_right Or.inl
  | deployed key eq => exact (d.image_of_deployed len key eq).imp_right Or.inr

theorem masked_rekey (k : Dg) :
    masked (k.words ++ (d.image H).drop 4) = masked (d.image H) := rfl

theorem key_rejected (k : Dg) (ne : k ≠ d.key) :
    (k.words ++ (d.image H).drop 4).take 4 ≠ d.key.words := by
  intro eq
  exact ne (congrArg headDgOf eq)

end DeployedSparse

#assert_std_axioms DeployedSparse.Named.resolve DeployedSparse.masked_rekey DeployedSparse.key_rejected

end SolanaLift.SolanaSquared.SbpfGeneral

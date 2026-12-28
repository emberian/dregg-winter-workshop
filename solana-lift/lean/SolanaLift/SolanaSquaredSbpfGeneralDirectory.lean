-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralName
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLookup

/-! # Find the ELF by its committed name

Region 34 selects by address. At a directory hit we recover a 50-byte
name from the manifest text. At a later deployment we compare the two
openings at the same address under the initial root. Only that second
name masks the address.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked IsComp Word Dg D50 headD50 Broken Opens slotOf)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence

set_option autoImplicit false

variable {env : ExecEnv} {mem : Heap} {sponge : SpongeRel} {H : Comp} {Q : Asked}

def directoryName (mem : Heap) (j : Word) : D50 :=
  let w := textSliceWord mem (mem 13#64).2 (nameOffset j) 6
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6 &&& 0xffff#64⟩

/-- Independent pins for the loader. A deployment opening is needed only
when there is no entry for the address in the entire genesis directory. -/
structure Installed (H : Comp) (Q : Asked) (mem : Heap) (root : Dg)
    (d : DeployedSparse env) : Prop where
  initial : ∀ j : Word, j.toNat < (mem 12#64).1.toNat →
    headDgAt mem (imageAtSpec (mem 12#64).2 j) = d.key → directoryName mem j = d.name H
  later : (∀ j : Word, j.toNat < (mem 12#64).1.toNat →
    headDgAt mem (imageAtSpec (mem 12#64).2 j) ≠ d.key) →
    ∃ n port, Opens H Q root (slotOf d.key) (programRecord d.key n (deployedName (d.image H)) port)

theorem Installed.named {d : DeployedSparse env} {root key : Dg} {later ptr : Word}
    (pins : Installed H Q mem root d) (nb : ¬ Broken H Q)
    (sel : Selected H Q mem sponge root key later ptr) (addr : key = d.key) :
    d.Named H (heapWords mem ptr 9) := by
  subst key
  by_cases hit : later = 0#64
  · obtain ⟨j, bound, atPtr, named⟩ := (sel.genesis hit).named
    have keyEq : headDgAt mem (imageAtSpec (mem 12#64).2 j) = d.key := by
      rw [← atPtr]; exact sel.address
    apply DeployedSparse.Named.directory
    rw [← pins.initial j bound keyEq, atPtr]
    have eq := named.2
    unfold headD50 directoryName
    rw [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
      eq 4 (by decide), eq 5 (by decide), eq 6 (by decide)]
  · obtain ⟨miss, _, _, n, port, actual⟩ := sel.deployed hit
    obtain ⟨n', port', expected⟩ := pins.later miss
    exact .deployed (congrArg (fun k : Dg => k.words) sel.address)
      (deployed_name_unique nb actual expected)

#assert_std_axioms Installed.named

end SolanaLift.SolanaSquared.SbpfGeneral

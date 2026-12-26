-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.RecordsKept

/-!
# The way home as one run

`home_acts` reads an account's way home in parts, each from the words that the one before it leaves. What a run did to all of its accounts is read off one last state, so here the whole text is run once more, for
each depth and for the two ways in which the accounts can be the same (`way_0` and the others; those of two instances are in `HomeWaysDeep`). `LeftKept` has what follows.
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm.SolanaSquared.Book Crossing Life

set_option autoImplicit false
-- One after another: a run takes some GB in the kernel.
set_option Elab.async false

/-- The account in place `r` was made with `n` bytes. -/
def madeLong (r n : Nat) (o : Trail) : Bool := o.evs.any fun e => (match e.act with | .create p t _ k => t = r && k = n && e.notes = createNotes p r | _ => false) &&
  Sym.look .b8 r aLen o.at_.sym.cells = some (.new (e.given + 2))
/-- A record of `n` bytes under the name `t` was made in place `r`, or was there and has its head still; and it has the lamports that it was made with, or those that it had. -/
def recAt (r : Nat) (t : UInt64) (n : Nat) (o : Trail) : Bool :=
  (madeLong r n o && fundedBy r o && Sym.look .b8 r (aData + 0) o.at_.sym.cells = some (.lit t)) || (ownX r o && headKept r o && lenKept r o && lamKept r o)

/-! ## The run -/

/-- The accounts of a way home of `d` instances. -/
def wayKs (d : Nat) : List Nat := [0, 1, 2, 3, 4] ++ (if 1 ≤ d then [7] else []) ++ (if 2 ≤ d then [8] else [])
/-- Whose the account is, and what is done as the first byte says: no more of it is needed than where the data is read on. -/
def ownerJ : List Join :=
  { stm := ownerOf (at_ zDepth + 7), outs := [sp xAt 16, sp xNeed 8, sp xMover 8, sp xOwner 8, sp slices 208, sp (nameAt 0) 8, sp bumpAt 40], names := nm [xAt, xLeft, xOwner] } ::
    (ownerS.filter fun s => match s with | .unless _ _ => true | _ => false).map fun s => match s.foot with
      | some [] => { stm := s, outs := [] }
      | some _ => { stm := s, outs := [sp xAt 16, sp zTo 8], names := nm [xAt, xLeft] }
      | none => { stm := s, outs := [sp lanes 520] }
/-- One instance further down, of which no more is needed than that it writes the heap, and which words are read after it. -/
def downJ : List Join := [down 0, down 1].map fun s =>
  { stm := s, outs := [sp zState 336, sp zHome 48, sp xAt 16, sp xNode 32, sp xDigest 32, sp lanes 520], names := nm [xAt, xLeft, zDepth, zMark, zLamports, zInbox, zState, zState + 8, zState + 16, zState + 24, zName, zName + 8, zName + 16, zName + 24] }
def portsTag : UInt64 := Kit.word "SSQPORTS"
/-- The record of an instance that is not the vault's own was made, or it was there under its name. -/
def portAt (r : Nat) (o : Trail) : Bool :=
  ((o.evs.any fun e => ownBy r e o) && Sym.look .b8 r (aData + 0) o.at_.sym.cells = some (.lit portsTag)) ||
    (ownX r o && ([⟨.eq, .old .b8 r (aData + 0), .lit portsTag, true⟩] : List Fact) ∈ o.at_.sym.facts && headKept r o)
/-- The records that are changed: that the account was paid, of what left the first instance, and of the second. -/
def wayOf (d r : Nat) : Bool := r == 3 || (decide (1 ≤ d) && r == 8) || (decide (2 ≤ d) && r == 9)
def wayKeeps (d : Nat) (who : Nat → Nat) (o : Trail) : Bool := tidy 2 (wayKs d) who (fun r _ => wayOf d r) o && sits 2 o
def wayMarks (d : Nat) (o : Trail) : Bool := recAt 3 (Kit.word "SSQESCAP") 8 o && (d == 0 || recAt 8 (Kit.word "SSQWENT1") 64 o) && (decide (d < 2) || portAt 9 o)
/-- Each last state is as `ok` says, but for those that cannot be. -/
def wayTo (d : Nat) (who : Nat → Nat) (ok : Trail → Bool) : Bool := match sweep (regionsOf (wayKs d) who) (downJ ++ homeJ ++ rentsJ ++ ownerJ) 6000 ⟨⟨begins (wayKs d) who, [], homeText d⟩, []⟩ with
  | some outs => outs.all fun o => absurd_ o.at_.sym || ok o
  | none => false
def wayRuns (d : Nat) (who : Nat → Nat) : Bool := wayTo d who fun o => wayKeeps d who o && wayMarks d o
/-- Two runs that each show one half. -/
theorem way_both {d : Nat} {who : Nat → Nat} (a : wayTo d who (wayKeeps d who) = true) (b : wayTo d who (wayMarks d) = true) : wayRuns d who = true := by
  unfold wayRuns
  unfold wayTo at *
  split at a
  · rename_i outs e
    rw [e] at b
    refine List.all_eq_true.mpr fun o ho => ?_
    have a := List.all_eq_true.mp a o ho
    have b := List.all_eq_true.mp b o ho
    simp only [Bool.or_eq_true, Bool.and_eq_true] at a b ⊢
    exact a.elim .inl fun a => b.elim .inl fun b => .inr ⟨a, b⟩
  · cases a
theorem way_0 : wayRuns 0 id = true := by decide +kernel
theorem way_0' : wayRuns 0 keyToo = true := by decide +kernel
theorem way_1 : wayRuns 1 id = true := by decide +kernel
theorem way_1' : wayRuns 1 keyToo = true := by decide +kernel

#assert_std_axioms way_0 way_0' way_1 way_1'
end SolanaLift.Vault

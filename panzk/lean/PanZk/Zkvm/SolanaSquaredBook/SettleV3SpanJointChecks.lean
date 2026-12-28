-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanJointSound

/-!
# Joint witnesses for the candidate's premises

The same hash port serves the original span and the two new sponges.
For the copy premises we use a ledger with one six-block account and
one occupied cell, before and after increasing the native balance by
one. The set of queried pairs is restricted to the two states. This
checks the representation premises, without assuming an accepted proof.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.TransparentDuplex (realSponge perm perm_length getD_append_25 lanes_eq)
open Dsig.Compiler.SlabKeccak (keccakP12)

set_option autoImplicit false

def vmHash (a b : Dg) : Dg :=
  dgAt (SemVmLinks.spongeOutOf 12 0x1f (a.words ++ b.words)) 0

def queries (sp : SpongeRel) : Asked :=
  fun a b => ∃ r : Dg, sp (a.words ++ b.words ++ r.words)

/-- For an actual trace only the rows at the trace's port are queried. -/
theorem port_laws {sp : SpongeRel} (real : ∀ io, sp io → realSponge 12 0x1f io) :
    IsComp vmHash (queries sp) sp ∧ IsPerm (perm 12) sp ∧ MlDsaBook.IsPerm sp := by
  have row (xs ys : List Word) (lx : xs.length = 25) (h : sp (xs ++ ys)) (i : Nat) (hi : i < 25) :
      ys.getD i 0#64 = keccakPRounds 12 12 (fun j => xs.getD j 0#64) i := by
    have e := (SemVmLinks.permReal_of_length (real _ h) (by rw [List.length_append, lx]; omega)).2 i hi
    rw [getD_append_25 _ _ lx, lanes_eq _ _ lx] at e
    exact e
  refine ⟨?_, ?_, ?_⟩
  · intro a b r hr
    have e := SemVmLinks.spongeReal_append (inp := a.words ++ b.words) (out := r.words) rfl
      (SemVmLinks.spongeReal_of_length (real _ hr) (by simp [Dg.words]))
    exact ⟨congrArg (fun ws => dgAt ws 0) e, r, hr⟩
  · intro xs ys lx ly h
    apply List.ext_getElem
    · rw [ly, perm_length]
    intro i hi _
    rw [ly] at hi
    simpa [perm, List.getD_eq_getElem?_getD, hi, ly] using row xs ys lx h i hi
  · intro xs ys lx _ h i hi
    have rounds : keccakPRounds 12 12 = keccakP12 := by
      unfold keccakPRounds keccakP12 Dsig.Compiler.SlabKeccak.keccakRounds
      rfl
    rw [← rounds]
    exact row xs ys lx h i hi

theorem machine_ports :
    IsComp vmHash (queries (realSponge 12 0x1f)) (realSponge 12 0x1f) ∧
    IsPerm (perm 12) (realSponge 12 0x1f) ∧ MlDsaBook.IsPerm (realSponge 12 0x1f) :=
  port_laws fun _ h => h

private theorem row_of_eight (xs : List Word) (len : xs.length = 8) :
    SemVmLinks.SpongeReal 12 0x1f (xs ++ SemVmLinks.spongeOutOf 12 0x1f xs) := by
  let ys := SemVmLinks.spongeOutOf 12 0x1f xs
  have size : ys.length = 4 := by simp [ys, SemVmLinks.spongeOutOf]
  change (xs ++ ys).length = 12 ∧ _
  refine ⟨by rw [List.length_append, len, size], ?_⟩
  intro j hj
  have init : sponge64InitState 0x1f (fun i => (xs ++ ys).getD i 0#64) =
      sponge64InitState 0x1f (fun i => xs.getD i 0#64) := by
    funext i
    unfold sponge64InitState
    split
    · simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · rfl
  rw [init]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show xs.length ≤ 8 + j by omega),
    len, show 8 + j - 8 = j by omega]
  simp [SemVmLinks.spongeOutOf, hj, List.getD_eq_getElem?_getD]

/-- The VM relation restricted to a particular set of queried compression
pairs, with the same answers and the full permutation port. -/
def ports (Q : Asked) : SpongeRel := fun io =>
  realSponge 12 0x1f io ∧ (io.length = 12 → Q (dgAt io 0) (dgAt io 4))

theorem queries_ports (Q : Asked) : queries (ports Q) = Q := by
  funext a b
  apply propext
  constructor
  · rintro ⟨r, _, asked⟩
    exact asked rfl
  · intro asked
    have out : (vmHash a b).words = SemVmLinks.spongeOutOf 12 0x1f (a.words ++ b.words) := rfl
    refine ⟨vmHash a b, .inl ?_, fun _ => asked⟩
    rw [out]
    exact row_of_eight _ rfl

theorem concrete_ports (Q : Asked) :
    IsComp vmHash Q (ports Q) ∧ IsPerm (perm 12) (ports Q) ∧ MlDsaBook.IsPerm (ports Q) := by
  have laws := port_laws (sp := ports Q) (fun _ h => h.1)
  rw [queries_ports] at laws
  exact laws

/-- In the actual candidate the retained-record regions reuse the span's
climb and meet their contracts on the same query port. -/
theorem record_regions (Q : Asked) (fixed : Dg) :
    PlaceContracts vmHash Q Keep.placeIds (contracts fixed vmHash Q (perm 12) (ports Q)) ∧
      ∀ r ∈ Keep.sources, RegionSatisfiesContract (book fixed) (ports Q)
        (contracts fixed vmHash Q (perm 12) (ports Q)) r := by
  have placed : PlaceContracts vmHash Q Keep.placeIds (contracts fixed vmHash Q (perm 12) (ports Q)) :=
    ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hc, _, hk⟩ := concrete_ports Q
  exact ⟨placed, Keep.regions hc hk placed rfl rfl⟩

#tooth entry_inputs : (dwAt 2).Lt 11 ∧ (dwAt 6).Lt 11 ∧
    (dwAt 2).wires.map (·.id) ++ (dwAt 6).wires.map (·.id) = List.range' 2 8 :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩, rfl⟩

/-- The headers, changed keys and decoded record count used together
by the producer come from a single entry run and a single input slice. -/
theorem Run.inputs {H : Comp} {Q : Asked} {P : Permutation} {sp : SpongeRel}
    {mem : Heap} {bk : SemBook} {fixed pre vault : Dg} {ret : Word}
    (run : Run H Q P bk sp mem fixed pre vault ret) :
    let p := (mem (mem 9#64).1).1
    let n := (mem (mem 9#64).1).2
    ∃ a b d r fees sums y,
      Keep.Header H Q run.span.s.pre a d r ⟨fees, run.x.consumed, 0, 0⟩ sums ∧
      Keep.Header H Q run.span.s.post b (recAt mem p) (recAt mem (p + 2#64))
        (recAt mem (p + 4#64)) (recAt mem (p + 6#64)) ∧
      Keep.Updated H Q mem p n a b ∧ Keep.decodeKept (payloadBytes mem) = some y ∧
      y.entries.length = n.toNat ∧ Records H Q run.span.s run.x y.entries y.done y.registry y.counts y.sums := by
  obtain ⟨_, _, a, b, d, r, fees, sums, _, first, last, updates, _⟩ := run.records
  obtain ⟨y, read, size, records⟩ := run.payload
  exact ⟨a, b, d, r, fees, sums, y, first, last, updates, read, size, records⟩

namespace Example

def account (owner : Dg) (paid : Bool) : Account :=
  .svm (if paid then 2 else 1) none (wide owner)

def state (k owner : Dg) (paid : Bool) : L2State :=
  ⟨[(wide k, account owner paid)], [], [(native, if paid then 2 else 1)], 0,
    if paid then 1 else 0, [], 0, 1⟩

noncomputable def table (H : Comp) (k owner : Dg) : Table :=
  ⟨[enc (wide k) (account owner false)], mapRoot H (setLeaf H []), mapRoot H (setLeaf H []),
    ⟨0, 0, 0, 0⟩, ⟨vaultW (state k owner false).vault, 1, 0, 0⟩⟩

/-- Intersection of the query relations covering the two concrete ledgers. -/
def needed (H : Comp) (k owner : Dg) (Q : Asked) : Prop :=
  ∀ paid, StateIn H Q (state k owner paid) ∧ RootIn H Q (state k owner paid)

def used (H : Comp) (k owner : Dg) : Asked :=
  fun a b => ∀ Q, needed H k owner Q → Q a b

variable {H : Comp} {k owner : Dg}

private theorem chain_used {xs : List Dg} {a : Dg}
    (h : ∀ Q, needed H k owner Q → ChainIn H Q a xs) : ChainIn H (used H k owner) a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih => exact ⟨fun Q q => (h Q q).1, ih fun Q q => (h Q q).2⟩

private theorem tree_used {n : Nat} {f : Nat → Dg}
    (h : ∀ Q, needed H k owner Q → TreeIn H Q n f) : TreeIn H (used H k owner) n f := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih => exact ⟨fun i hi Q q => (h Q q).1 i hi, ih fun Q q => (h Q q).2⟩

private theorem good (k owner : Dg) (paid : Bool) : Good (state k owner paid) := by
  have sets : GoodSet [] := ⟨by simp, by simp⟩
  refine ⟨⟨?_, ?_, by simp [state]⟩, sets, sets, ?_, show 0 < lim by decide, ?_, ?_, ?_⟩
  · intro e he
    simp [state] at he
    subst e
    exact narrow_wide k
  · intro e he
    simp [state] at he
    subst e
    cases paid <;> exact .svm _ _ (by decide) (narrow_wide owner)
  · cases paid
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
  · cases paid <;> simp [state] <;> decide
  · exact show 1 < 2^64 by decide
  · exact show 0 < 2^64 by decide

private theorem kept_state (H : Comp) (k owner : Dg) (paid : Bool) :
    Kept H (used H k owner) (state k owner paid) := by
  have sets : SetIn H (used H k owner) [] := by
    refine ⟨⟨fun _ ne => absurd rfl ne, tree_used fun Q q => (q paid).1.done.tree.tree, ?_⟩, by simp⟩
    intro d
    apply CellIn.of_not_two
    rintro ⟨i, _, _, hi, _⟩
    apply hi
    unfold only
    split <;> rfl
  have hashed : ChainIn H (used H k owner) Dg.zero (enc (wide k) (account owner paid)) :=
    chain_used fun Q q => (q paid).1.ledger.records (wide k, account owner paid) List.mem_cons_self
  have atKey (i : Nat) (h : accLeaf H (state k owner paid).accounts i ≠ Dg.zero) : slot (wide k) = i := by
    by_cases eq : slot (wide k) = i
    · exact eq
    · exact (h (by simp [state, accLeaf, eq])).elim
  refine ⟨good k owner paid, ⟨⟨⟨?_, tree_used fun Q q => (q paid).1.ledger.tree.tree, ?_⟩, ?_⟩,
    sets, sets, ?_⟩, chain_used fun Q q => (q paid).2.1, chain_used fun Q q => (q paid).2.2⟩
  · intro i hi
    rw [← atKey i hi]
    simpa [state, accLeaf] using enc_val hashed
  · intro d
    apply CellIn.of_not_two
    rintro ⟨i, j, ne, hi, hj⟩
    apply ne
    have onlyAt (a : Nat) (h : only H 0 d (accLeaf H (state k owner paid).accounts) a ≠ Dg.zero) :
        slot (wide k) = a := by
      apply atKey
      intro e
      exact h (by simp [only, e])
    exact (onlyAt i hi).symm.trans (onlyAt j hj)
  · intro e he
    simp [state] at he
    subst e
    exact hashed
  · simp [MintsIn, state, account]

/-- A real six-block row and two different roots' inputs can satisfy
the ledger and cell premises simultaneously. No collision premise is used. -/
theorem copy_states (H : Comp) (k owner : Dg) :
    Kept H (used H k owner) (state k owner false) ∧
    Kept H (used H k owner) (state k owner true) ∧
    (table H k owner).Has H (used H k owner) (state k owner false) ∧
    Keep.Cells (table H k owner).records ∧
    (state k owner false).inbox + 1 = (state k owner true).inbox := by
  have old := kept_state H k owner false
  refine ⟨old, kept_state H k owner true, ⟨?_, ?_, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  · intro i
    by_cases same : slotOf (nar (wide k)) = i <;>
      simp [state, table, Table.leaf, lastAt, accLeaf, account, enc, slot, same]
  · intro r hr
    simp [table] at hr
    subst r
    exact old.within.ledger.records (wide k, account owner false) List.mem_cons_self
  · simp [Keep.Cells, table, account, enc]

/-- The actual VM answers the compression queries of this example.
This is a statement about requests and responses, not trace extraction. -/
theorem copy_ports (k owner : Dg) :
    needed vmHash k owner (queries (ports (used vmHash k owner))) ∧
    IsComp vmHash (used vmHash k owner) (ports (used vmHash k owner)) ∧
    IsPerm (perm 12) (ports (used vmHash k owner)) ∧ MlDsaBook.IsPerm (ports (used vmHash k owner)) := by
  refine ⟨?_, concrete_ports _⟩
  rw [queries_ports]
  intro paid
  have h := kept_state vmHash k owner paid
  exact ⟨h.within, h.root⟩

end Example

#assert_std_axioms queries_ports concrete_ports record_regions Example.copy_ports
#assert_std_axioms port_laws machine_ports entry_inputs Run.inputs Example.copy_states

end PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller

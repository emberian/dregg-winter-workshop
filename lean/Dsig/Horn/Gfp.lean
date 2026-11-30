import Dsig.Horn.Basic

/-! # The greatest-fixpoint half of the Horn layer

`gfpDescriptor c` is the `datalog` descriptor without its rank bounds: every active row is still
an EDB row or a rule instance whose body facts are rows, but rows may justify each other in a
cycle. A satisfying assignment therefore certifies membership in a *post-fixpoint* of the
immediate-consequence operator (`PostFixed`), i.e. in the greatest model, not the least one
(`gfpDescriptor_sound`). `Dsig.Emit.Datalog.Sound.tooth_datalog_drop_lt` is the same fact seen
from the other side: without the bounds a fact derives itself.

This is the right certificate for greatest-fixpoint properties (invariants, `AG`, `EG`,
bisimulations): the prover commits an invariant set and the circuit checks it is closed, with no
ranking. It is the wrong one for least-fixpoint properties, which is why the translations into it
(`Dsig.Horn.CtlNu`) accept only `ν`-operators and state formulas. -/
namespace Dsig.Horn

open Dsig.Datalog.Positive Dsig.Emit.Datalog Dsig.Emit.Datalog.Sound Dsig.Ir Dsig.Piop

set_option autoImplicit false

def gfpDescriptor (c : DatalogCircuit) : CanonicalDescriptor :=
  { compileDatalogDescriptor c with beforeBounds := [] }

/-- Every fact of `S` is an EDB fact or the head of a rule instance whose body lies in `S`. -/
def PostFixed (P : Program) (edb : List Fact) (S : Fact → Prop) : Prop :=
  ∀ f, S f → f ∈ edb ∨
    ∃ r ∈ P.rules, ∃ env : Nat → Nat, r.head.ground P.width env = f ∧
      ∀ a ∈ r.body, S (a.ground P.width env)

/-- `f` lies in the greatest model of `P` over `edb`. -/
def GfpDerives (P : Program) (edb : List Fact) (f : Fact) : Prop :=
  ∃ S : Fact → Prop, PostFixed P edb S ∧ S f

/-- Every least-model fact is a greatest-model fact (the least model is a post-fixpoint). -/
theorem gfpDerives_of_derives {P : Program} {edb : List Fact} {f : Fact}
    (h : Derives P edb f) : GfpDerives P edb f := by
  refine ⟨Derives P edb, fun g hg => ?_, h⟩
  cases hg with
  | edb hm => exact Or.inl hm
  | fire env hr hb => exact Or.inr ⟨_, hr, env, rfl, hb⟩

/-- Renaming each rule's variables keeps post-fixpoints post-fixed. -/
theorem postFixed_rename (P : Program) (ρ : Rule → Nat → Nat) {edb : List Fact} {S : Fact → Prop}
    (h : PostFixed ⟨P.width, P.rules.map fun r => r.rename (ρ r)⟩ edb S) : PostFixed P edb S := by
  intro f hf
  rcases h f hf with he | ⟨r', hr', env, hhead, hbody⟩
  · exact Or.inl he
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine Or.inr ⟨r, hr, env ∘ ρ r, ?_, fun a ha => ?_⟩
    · simpa [Rule.rename, Atom.ground_rename] using hhead
    · have := hbody (a.rename (ρ r)) (List.mem_map_of_mem ha)
      rwa [Atom.ground_rename] at this

section
variable {c : DatalogCircuit} {pub w : TableAssignment}

/-- The facts of the active rows. -/
def rowFacts (c : DatalogCircuit) (w : TableAssignment) (f : Fact) : Prop :=
  ∃ r < 1 <<< c.logRows, w "fact" "hr" r ≠ Fp61.ofNat 0 ∧ factOf c w r = f

theorem rowFacts_postFixed (h : SatGP (D c) pub w) (hwf : c.wf = true) :
    PostFixed c.prog (edbFacts c pub) (rowFacts c w) := by
  rintro f ⟨r, hr, hnz, rfl⟩
  rcases active h hr hnz with ⟨i, hi, hsel⟩ | hedb
  · obtain ⟨hhead, hbody⟩ := rule_row h hwf hi hr hsel
    obtain ⟨_, hwb, hlen⟩ := wf_rule hwf (List.get_mem c.prog.rules ⟨i, hi⟩)
    refine Or.inr ⟨_, List.get_mem _ ⟨i, hi⟩, envOf w r, hhead.symm, fun a ha => ?_⟩
    obtain ⟨⟨k, hk⟩, rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨hb, hbf⟩ := hbody k hk
    have hks : k < c.slots := Nat.lt_of_lt_of_le hk hlen
    obtain ⟨j, hj, hfj, hjr, -⟩ := body_pull h hwf hks hr hb
    refine ⟨j, hj, fun h0 => ?_, hfj.trans hbf⟩
    have hrel : (w "fact" (brCol k) r).val = ((c.prog.rules.get ⟨i, hi⟩).body.get ⟨k, hk⟩).rel :=
      congrArg Prod.fst hbf
    have : (w "fact" (brCol k) r).val = 0 := by rw [← hjr, h0]; rfl
    have h1 := (atomWf_rel (hwb _ ha)).1
    omega
  · rw [edb_row h hr hedb]
    refine Or.inl (List.mem_filterMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩)
    simp only [show (pub "fact" "edb" r).val = 1 by rw [hedb]; rfl, ↓reduceIte]

end

/-- **Soundness of the greatest-fixpoint descriptor.** A satisfying assignment puts the public
goal in a post-fixpoint of `c.prog` over the public EDB. -/
theorem gfpDescriptor_sound (c : DatalogCircuit) (hwf : c.wf = true) (pub w : TableAssignment)
    (h : Sat (gfpDescriptor c) pub w) : GfpDerives c.prog (edbFacts c pub) (goalFact c pub) := by
  have hgp : SatGP (D c) pub w := ⟨h.1, fun p hp =>
    (logupPullSat_congr_tables (d := gfpDescriptor c) (fun _ _ => rfl) rfl).trans (h.2.1 p hp)⟩
  obtain ⟨j, hj, hfj⟩ := goal_pull hgp
  refine ⟨rowFacts c w, rowFacts_postFixed hgp hwf, j, hj, fun h0 => goal_nz hgp ?_, hfj⟩
  have := congrArg Prod.fst hfj
  unfold factOf goalFact at this
  simp only at this
  rw [h0] at this
  exact Fp61.ext (by rw [← this])

/-- **The Horn layer's greatest-fixpoint theorem**, for any program through `canonProgram`. -/
theorem hornGfpDescriptor_sound (P : Program) (logRows logRange : Nat)
    (hwf : (circuitOf (canonProgram P) logRows logRange).wf = true) (pub w : TableAssignment)
    (h : Sat (gfpDescriptor (circuitOf (canonProgram P) logRows logRange)) pub w) :
    GfpDerives P (edbFacts (circuitOf (canonProgram P) logRows logRange) pub)
      (goalFact (circuitOf (canonProgram P) logRows logRange) pub) := by
  obtain ⟨S, hS, hg⟩ := gfpDescriptor_sound _ hwf pub w h
  exact ⟨S, postFixed_rename P (fun r v => r.order.idxOf v) hS, hg⟩

end Dsig.Horn

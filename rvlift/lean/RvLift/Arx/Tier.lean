import RvLift.Arx.PlanSound
import Dsig.Compiler.SlabCallArx

/-!
# The RISC-V plan's key and what its receiver establishes

A lifted program is a template of the plan protocol `Dsig.Compiler.SlabPlan`: `arxTmpl p` is a key
with no rows whose public words are the program's input words then its output words, and one call
of the coprocessor `arxCo 64 p` (tag `arx`, the program's ARXP bytes as parameters) on them.
`arxTmpl_rel`: when the node's prover for that name enforces the program's relation (`ArxRel`), a
proof under the template gives the program's relation on its inputs and outputs for some advice
words, which is `progRel`, what the segment tier's `sound` reads. So the segment tier over the
library `arxLib` is `segTier`, `liftTier` read through `arxTmpl_rel` (`Tier.mono`).

The key of a whole proof is then `SlabPlan.planCanon`'s key of (`AState.init e`, the plan): the
plan's one key, `planKey arxLib` of the instances `Tier.expand` gives. `tier_received` is
`SlabPlan.plan_received` for any tier over the RISC-V interface with a receiver that also checks
`AState.exits` on the final abstract state: the run from the ELF's initial state halts with code
`0` and writes exactly the public output, or the proof system's failure event. `whole_received` is
it at `segTier`; this is the statement the Rust receiver has to meet.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig.Compiler.Arx
open Dsig.Compiler.SlabCall (arxCo Family)
open Dsig.Compiler.SlabKey (Rels Key CallForm)
open Dsig.Compiler.SlabPlan (AVal Outs Inst Iface Tier Tmpl libRel planKey plan_received flatKey readsIn keyWords)

set_option autoImplicit false

/-! ## The template of a lifted program -/

/-- **A lifted program as a template**: `p.inputs + p.outputs.length` words, all public, the inputs
first, and one call of `arxCo 64 p` with the inputs as its input ports and the outputs as its output
ports. No rows. -/
def arxTmpl (p : Prog 64) : Tmpl :=
  ⟨⟨{ numWords := p.inputs + p.outputs.length
      pubIoWords := List.range (p.inputs + p.outputs.length)
      andRows := [] },
    [Dsig.Compiler.SlabKey.CallBlock.form
      ⟨arxCo 64 p, [Family.one (List.range p.inputs) ((List.range p.outputs.length).map (p.inputs + ·))]⟩]⟩,
   p.inputs⟩

/-- The template library of lifted programs: every program has its template. -/
def arxLib : Prog 64 → Option Tmpl := fun p => some (arxTmpl p)

/-- The node gives the name `arx` with a program's ARXP bytes the relation of `arxCo 64 p`: every
instance it accepts under those parameters is in the program's relation. -/
def ArxRel (R : Rels) : Prop :=
  ∀ (p : Prog 64) i o, R (arxCo 64 p).tag (arxCo 64 p).params i o → (arxCo 64 p).Rel i o

theorem arxTmpl_flat (p : Prog 64) : flatKey (arxTmpl p).key = true := rfl

/-- The template reads no word at or past its `numWords`, so `planKey` places it. -/
theorem arxTmpl_readsIn (p : Prog 64) : readsIn (arxTmpl p).key = true := by
  simp [readsIn, keyWords, arxTmpl, Dsig.Compiler.SlabKey.CallBlock.form, Family.one,
    Dsig.Compiler.SlabCall.Family.inWords, Dsig.Compiler.SlabCall.Family.outWords,
    Dsig.Compiler.SlabCall.portWord]
  intro x hx
  exact decide_eq_true (by omega)

/-- **A proof under a lifted program's template proves the program.** If the node enforces the
programs' relations (`ArxRel`) and the template's statement holds of the inputs `ins` and outputs
`outs` (some witness of its key with those public words), then for some advice words the program's
relation holds of `ins` and the first `p.outputs.length` outputs. This is `progRel`, the hypothesis
of `inst_sound` for the instance. Who discharges `hR`: the node, whose `ArxCo` prover for the name
`arx` decodes the parameters to the program and enforces `prog.eval` (as `KeccakRel` for
Keccak-f); `h` is `planKey_sat` of a witness of the plan's key. -/
theorem arxTmpl_rel {R : Rels} (hR : ArxRel R) {p : Prog 64} {ins : List Word} {outs : Nat → Word}
    (h : (arxTmpl p).rel R ins outs) :
    ∃ adv, Rel p ins adv ((List.range p.outputs.length).map outs) := by
  obtain ⟨w, ⟨hlen, hpub, -, -, -⟩, hcalls⟩ := h
  have hn : (arxTmpl p).key.base.pubIoWords.length - (arxTmpl p).nin = p.outputs.length := by
    simp [arxTmpl]
  rw [hn] at hlen hpub
  have hin : ins.length = p.inputs := by
    simp [arxTmpl] at hlen
    omega
  have hw : ∀ m (hm : m < p.inputs + p.outputs.length),
      w m = (ins ++ (List.range p.outputs.length).map outs)[m]'(by simp [hin]; omega) := by
    intro m hm
    have := hpub m (by simp [hin]; omega) (by simp [arxTmpl]; omega)
    simpa [arxTmpl] using this
  have hc := hcalls _ (List.mem_singleton_self _) _ (List.mem_singleton_self _) 0 (by simp [Family.one])
  simp only [Dsig.Compiler.SlabKey.CallBlock.form, Family.one_inWords, Family.one_outWords] at hc
  have hi : (List.range p.inputs).map w = ins := by
    apply List.ext_getElem
    · simp [hin]
    · intro m h₁ h₂
      simp only [List.getElem_map, List.getElem_range]
      rw [hw m (by simp at h₁; omega), List.getElem_append_left h₂]
  have ho : ((List.range p.outputs.length).map (p.inputs + ·)).map w =
      (List.range p.outputs.length).map outs := by
    apply List.ext_getElem
    · simp
    · intro q h₁ h₂
      simp only [List.getElem_map, List.getElem_range]
      simp only [List.length_map, List.length_range] at h₁
      rw [hw _ (by omega), List.getElem_append_right (by simp [hin])]
      simp [hin]
  rw [hi, ho] at hc
  have hrel := hR p _ _ hc
  simp only [arxCo, BitVec.setWidth_eq, List.map_id'] at hrel
  exact ⟨p.advice ins, hrel ▸ honest_rel p ins hin⟩

/-- The node accepts every instance in a program's relation under that program's name and ARXP
bytes: the converse of `ArxRel`, what the prover needs. -/
def ArxComplete (R : Rels) : Prop :=
  ∀ (p : Prog 64) i o, (arxCo 64 p).Rel i o → R (arxCo 64 p).tag (arxCo 64 p).params i o

/-- **The prover's side of a lifted program's template.** If the node accepts the programs'
relations (`ArxComplete`), then for every program, inputs `ins` of its input count and outputs
`outs` whose first `p.outputs.length` words are `p.eval ins`, the template's statement holds: the
witness is the inputs, then the outputs. With `SlabPlan.planKey_complete` this gives a witness of a
plan's key from its instances' runs. -/
theorem arxTmpl_rel_of {R : Rels} (hR : ArxComplete R) {p : Prog 64} {ins : List Word}
    {outs : Nat → Word} (hlen : ins.length = p.inputs)
    (h : (List.range p.outputs.length).map outs = p.eval ins) : (arxTmpl p).rel R ins outs := by
  have hn : (arxTmpl p).key.base.pubIoWords.length - (arxTmpl p).nin = p.outputs.length := by
    simp [arxTmpl]
  let w : Nat → Word := fun m => if m < p.inputs then ins.getD m 0 else outs (m - p.inputs)
  have hw : ∀ m (hm : m < (ins ++ (List.range ((arxTmpl p).key.base.pubIoWords.length -
      (arxTmpl p).nin)).map outs).length), w m = (ins ++ (List.range ((arxTmpl p).key.base.pubIoWords.length -
      (arxTmpl p).nin)).map outs)[m] := by
    intro m hm
    simp only [hn] at hm ⊢
    simp only [w]
    split
    · rename_i hlt
      rw [List.getElem_append_left (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rename_i hge
      rw [List.getElem_append_right (by omega)]
      simp [hlen]
  have hi : (List.range p.inputs).map w = ins := by
    apply List.ext_getElem
    · simp [hlen]
    · intro m h₁ h₂
      simp only [List.getElem_map, List.getElem_range]
      rw [hw m (by simp [hn]; omega), List.getElem_append_left h₂]
  have ho : ((List.range p.outputs.length).map (p.inputs + ·)).map w =
      (List.range p.outputs.length).map outs := by
    apply List.ext_getElem
    · simp
    · intro q h₁ h₂
      simp only [List.length_map, List.length_range] at h₁
      simp only [List.getElem_map, List.getElem_range, w,
        show ¬(p.inputs + q < p.inputs) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  refine ⟨w, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · rw [hn]; simp [arxTmpl, hlen]
  · intro m hm hmw
    have : (arxTmpl p).key.base.pubIoWords[m] = m := by simp [arxTmpl]
    rw [this]
    exact hw m hm
  · intro r hr
    simp [arxTmpl, Dsig.Compiler.SlabCircuit.SlabCircuit.allAndRows] at hr
  · intro r hr
    simp [arxTmpl] at hr
  · intro rd hrd
    simp [arxTmpl, Dsig.Compiler.SlabCircuit.SlabCircuit.allShoutReads] at hrd
  · intro b hb f hf r hr
    simp only [arxTmpl, List.mem_singleton] at hb
    subst hb
    simp only [Dsig.Compiler.SlabKey.CallBlock.form, List.mem_singleton] at hf
    subst hf
    have hr0 : r = 0 := by simpa [Family.one] using hr
    subst hr0
    simp only [Dsig.Compiler.SlabKey.CallBlock.form, Family.one_inWords, Family.one_outWords, hi, ho]
    apply hR
    simp only [arxCo, BitVec.setWidth_eq, List.map_id']
    exact h

/-! ## The segment tier over the library of lifted programs -/

/-- An instance of a lifted program's template holds of its program (`arxTmpl_rel`). -/
theorem progRel_of_arx {R : Rels} (hR : ArxRel R) :
    ∀ p ins outs, libRel R arxLib p ins outs → progRel p ins outs := fun _ _ _ h => by
  obtain ⟨tm, htm, h⟩ := h
  cases htm
  exact arxTmpl_rel hR h

/-- **The segment tier with its templates.** `liftTier` (a region is a segment, its instances
`segNext`'s) whose instances are the templates `arxTmpl` of their programs: a plan's instances
hold under the library `arxLib` when a witness of its key exists (`planKey_sat`), and then they
hold under `progRel` by `arxTmpl_rel`. -/
def segTier {e : Elf} (he : e.imageOk = true) (pub : List (BitVec 8)) {R : Rels} (hR : ArxRel R) :
    Tier Leads (iface e pub) (Prog 64) (libRel R arxLib) :=
  (liftTier he pub).mono (progRel_of_arx hR)

/-! ## What the receiver establishes -/

/-- **What a receiver of a whole RISC-V proof establishes, for any tier.** The claim carries the
ELF and the plan (the code of `SlabPlan.planCanon`: `AState.init e` and the regions); the receiver
expands the plan (`hx`), checks that the final abstract state is the exit call with code `0` and all
of `pub` written (`hex`), computes the wiring value of the plan's key at the proof's point (`hval`)
and runs the rest of the verification with it (`hcheck`). Then the machine run from the ELF's
initial state halts with exit code `0` and has written exactly `pub`, or `Bad` occurred.

Who discharges the hypotheses: `sound` is the proof system's soundness with the key entering as its
one wiring value (the verifier of `dsig_slab::slab_circuit`); `hw` is the theorem of the receiver's
evaluator of the plan key's wiring value (`SlabKey.expand_spec` for the one that materialises
`planKey`); the tier's `sound`, inside `t`, is the lane's local theorem (`expandReps_sound` for
segments); `he` is checked by `Elf.parse`; `hx`, `hex`, `hval` and `hcheck` are the receiver's
computations and checks. -/
theorem tier_received {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {R : Rels} {T : Type}
    {lib : T → Option Tmpl} (t : Tier Leads (iface e pub) T (libRel R lib))
    {Proof Pt Val : Type} {Bad : Prop} {wiring : Key → Pt → Val} {point : List Word → Proof → Pt}
    {check : List Word → Proof → Val → Prop}
    (sound : ∀ k io π, check io π (wiring k (point io π)) → Bad ∨ k.proves R io)
    {weight : AState × List t.Region → Pt → Option Val}
    (hw : ∀ c x v, weight c x = some v →
      ∃ K, ((t.expand c.1 0 c.2).bind fun r => planKey lib r.2) = some K ∧ wiring K x = v)
    {plan : List t.Region} {io : List Word} {π : Proof} {v : Val}
    (hval : weight (AState.init e, plan) (point io π) = some v) (hcheck : check io π v)
    {Af : AState} {insts : List (Inst T)} (hx : t.expand (AState.init e) 0 plan = some (Af, insts))
    (hex : Af.exits e pub = true) :
    Bad ∨ ∃ N, (run N (e.initState [])).2.status = .halted 0 ∧ (run N (e.initState [])).2.output = pub := by
  rcases plan_received (tier := t) Leads.refl (fun _ _ _ => Leads.trans) sound hw hval hcheck with hb | h
  · exact .inl hb
  · obtain ⟨a', insts', W, s', hx', ⟨n, rfl⟩, hd, -⟩ := h _ fun W => init_desc e pub W
    rw [hx] at hx'
    cases hx'
    obtain ⟨h1, h2⟩ := exits_halts he hd hex
    exact .inr ⟨n + 1, by rw [run_add]; exact h1, by rw [run_add]; exact h2⟩

/-- **What a receiver of a whole RISC-V proof planned by segments establishes.** `tier_received` at
`segTier`: the proof's key is `planCanon`'s key of (`AState.init e`, the plan), `planKey arxLib` of
the instances the segment tier expands; with the node enforcing the lifted programs' relations
(`hR`), a receiver that checks the rest of the proof against it and checks `AState.exits` on the
final abstract state establishes that the run from the ELF's initial state halts with exit code `0`
and writes exactly `pub`, or `Bad` occurred. Who discharges the hypotheses: as for
`tier_received`; `hR` is the node's `ArxCo` prover. -/
theorem whole_received {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {R : Rels}
    (hR : ArxRel R)
    {Proof Pt Val : Type} {Bad : Prop} {wiring : Key → Pt → Val} {point : List Word → Proof → Pt}
    {check : List Word → Proof → Val → Prop}
    (sound : ∀ k io π, check io π (wiring k (point io π)) → Bad ∨ k.proves R io)
    {weight : AState × List Seg → Pt → Option Val}
    (hw : ∀ c x v, weight c x = some v →
      ∃ K, (((segTier he pub hR).expand c.1 0 c.2).bind fun r => planKey arxLib r.2) = some K ∧
        wiring K x = v)
    {plan : List Seg} {io : List Word} {π : Proof} {v : Val}
    (hval : weight (AState.init e, plan) (point io π) = some v) (hcheck : check io π v)
    {Af : AState} {insts : List (Inst (Prog 64))}
    (hx : (segTier he pub hR).expand (AState.init e) 0 plan = some (Af, insts))
    (hex : Af.exits e pub = true) :
    Bad ∨ ∃ N, (run N (e.initState [])).2.status = .halted 0 ∧ (run N (e.initState [])).2.output = pub :=
  tier_received he (segTier he pub hR) sound hw hval hcheck hx hex

#assert_std_axioms arxTmpl_readsIn arxTmpl_rel arxTmpl_rel_of progRel_of_arx segTier tier_received whole_received

end RvLift.Arx

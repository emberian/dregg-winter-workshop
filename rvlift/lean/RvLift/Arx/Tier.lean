import RvLift.Arx.PlanSound
import RvLift.Arx.PortArg
import Dsig.Compiler.SlabCallArx
import Dsig.Compiler.ArxEncode

/-!
# The RISC-V plan's key and what its receiver establishes

A lifted program with `np` port reads is a template of the plan protocol `Dsig.Compiler.SlabPlan`:
`arxTmpl (p, np)` is a key with no rows whose public words are the program's linked input words,
its output words, then its port-read words, and one call of the coprocessor `arxCo 64 p` (tag
`arx`, the program's ARXP bytes as parameters) whose input ports are the linked inputs then the
port reads. `arxTmpl_rel`: when the node's prover for that name enforces the program's relation
(`ArxRel`), a proof under the template gives `progRel`, what the segment tier's `sound` reads. So
the segment tier over the library `arxLib` is `segTier`, `liftTier` read through `arxTmpl_rel`
(`Tier.mono`).

The key of a whole proof is `rvKey` of what the receiver's expansion gives (`Tier.expand` from
`AState.init e`): the plan's one key (`SlabPlan.planKey`'s, `SlabPlan.keyOf` of its placement), and
when the plan makes port accesses one call `rvmem` with the image's parameters (`memParams`) whose
input ports are every access's key, read and written words, in order. With no access it is the
plan's key itself. `rvKey_sat`: a witness of it makes every instance hold of the outputs it reads,
and when the node's memory argument enforces the port's contract (`MemRel`) the accesses meet it
(`PortValid`). `tier_received` is the receiver's theorem for any tier over the RISC-V interface:
the run from the ELF's initial state halts with code `0` and writes exactly the public output, or
the proof system's failure event. `whole_received` is it at `segTier`; this is the statement the
Rust receiver has to meet.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig.Compiler.Arx
open Dsig.Compiler.SlabCall (arxCo Family)
open Dsig.Compiler.SlabKey (Rels Key CallForm)
open Dsig.Compiler.SlabPlan (AVal Outs Inst Iface Tier Tmpl Slot libRel planKey planParts planOuts outWord
  constPool flatKey readsIn keyWords)

set_option autoImplicit false

/-! ## The template of a lifted program -/

/-- **A lifted program with `np` port reads as a template**: `p.inputs + p.outputs.length` words, all
public: the `p.inputs - np` linked inputs, the outputs, then the port reads; one call of `arxCo 64 p`
with the linked inputs and the port reads as its input ports and the outputs as its output ports.
No rows. -/
def arxTmpl (t : Prog 64 × Nat) : Tmpl :=
  let p := t.1
  let nl := p.inputs - t.2
  let nout := p.outputs.length
  ⟨⟨{ numWords := p.inputs + nout
      pubIoWords := List.range (p.inputs + nout)
      andRows := [] },
    [Dsig.Compiler.SlabKey.CallBlock.form
      ⟨arxCo 64 p, [Family.one (List.range nl ++ (List.range t.2).map (nl + nout + ·)) ((List.range nout).map (nl + ·))]⟩]⟩,
   nl⟩

/-- The template library of lifted programs: every program that the `ARXP` format holds, with at most
its input count of port reads, has its template. -/
def arxLib : Prog 64 × Nat → Option Tmpl := fun t =>
  if t.2 ≤ t.1.inputs ∧ t.1.fits = true then some (arxTmpl t) else none

/-- The node gives the name `arx` with a program's ARXP bytes the relation of `arxCo 64 p`: every
instance it accepts under those parameters is in the program's relation. Of a program that fits the
format, since the bytes of one that does not are another program's (`encode_not_injective`).
`rvNode_arxRel` is a node that does. -/
def ArxRel (R : Rels) : Prop :=
  ∀ (p : Prog 64), p.Fits → ∀ i o, R (arxCo 64 p).tag (arxCo 64 p).params i o → (arxCo 64 p).Rel i o

theorem arxTmpl_flat (t : Prog 64 × Nat) : flatKey (arxTmpl t).key = true := rfl

/-- The template reads no word at or past its `numWords`, so `planKey` places it. -/
theorem arxTmpl_readsIn (t : Prog 64 × Nat) (ht : t.2 ≤ t.1.inputs) : readsIn (arxTmpl t).key = true := by
  simp [readsIn, keyWords, arxTmpl, Dsig.Compiler.SlabKey.CallBlock.form, Family.one,
    Dsig.Compiler.SlabCall.Family.inWords, Dsig.Compiler.SlabCall.Family.outWords,
    Dsig.Compiler.SlabCall.portWord]
  exact ⟨fun x hx => decide_eq_true (by omega), fun x hx => decide_eq_true (by omega),
    fun x hx => decide_eq_true (by omega)⟩

/-- **A proof under a lifted program's template proves the program.** If the node enforces the
programs' relations (`ArxRel`) and the template's statement holds of the inputs `ins` and outputs
`outs`, then for some advice words the program's relation holds of `ins` followed by the port reads
(the template's words after its outputs) and the first `p.outputs.length` outputs: `progRel`, the
hypothesis of `inst_sound` for the instance. Who discharges `hR`: the node, whose `ArxCo` prover
for the name `arx` decodes the parameters to the program and enforces `prog.eval`; `h` is
`rvKey_sat` of a witness of the proof's key. -/
theorem arxTmpl_rel {R : Rels} (hR : ArxRel R) {t : Prog 64 × Nat} (hf : t.1.Fits) (ht : t.2 ≤ t.1.inputs) {ins : List Word}
    {outs : Nat → Word} (h : (arxTmpl t).rel R ins outs) : progRel t ins outs := by
  obtain ⟨p, np⟩ := t
  simp only at ht
  obtain ⟨w, ⟨hlen, hpub, -, -, -⟩, hcalls⟩ := h
  have hn : (arxTmpl (p, np)).key.base.pubIoWords.length - (arxTmpl (p, np)).nin = p.outputs.length + np := by
    simp [arxTmpl]; omega
  rw [hn] at hlen hpub
  have hin : ins.length = p.inputs - np := by
    simp [arxTmpl] at hlen
    omega
  have hw : ∀ m (hm : m < p.inputs + p.outputs.length),
      w m = (ins ++ (List.range (p.outputs.length + np)).map outs)[m]'(by simp [hin]; omega) := by
    intro m hm
    have := hpub m (by simp [hin]; omega) (by simp [arxTmpl]; omega)
    simpa [arxTmpl] using this
  have hc := hcalls _ (List.mem_singleton_self _) _ (List.mem_singleton_self _) 0 (by simp [Family.one])
  simp only [Dsig.Compiler.SlabKey.CallBlock.form, Family.one_inWords, Family.one_outWords] at hc
  have hi : (List.range (p.inputs - np) ++ (List.range np).map (p.inputs - np + p.outputs.length + ·)).map w =
      ins ++ (List.range np).map fun j => outs (p.outputs.length + j) := by
    rw [List.map_append]
    congr 1
    · apply List.ext_getElem
      · simp [hin]
      · intro m h₁ h₂
        simp only [List.getElem_map, List.getElem_range]
        rw [hw m (by simp at h₁; omega), List.getElem_append_left h₂]
    · apply List.ext_getElem
      · simp
      · intro j h₁ h₂
        simp only [List.length_map, List.length_range] at h₁
        simp only [List.getElem_map, List.getElem_range]
        rw [hw _ (by omega), List.getElem_append_right (by rw [hin]; omega)]
        simp only [List.getElem_map, List.getElem_range, hin]
        all_goals (try congr 1)
        all_goals omega
  have ho : ((List.range p.outputs.length).map (p.inputs - np + ·)).map w =
      (List.range p.outputs.length).map outs := by
    apply List.ext_getElem
    · simp
    · intro q h₁ h₂
      simp only [List.getElem_map, List.getElem_range]
      simp only [List.length_map, List.length_range] at h₁
      rw [hw _ (by omega), List.getElem_append_right (by simp [hin])]
      simp [hin]
  rw [hi, ho] at hc
  have hrel := hR p hf _ _ hc
  simp only [arxCo, BitVec.setWidth_eq, List.map_id'] at hrel
  exact ⟨p.advice _, hrel ▸ honest_rel p _ (by simp [hin]; omega)⟩

/-- The node accepts every instance in the relation of a program that fits the format, under that
program's name and ARXP bytes: the converse of `ArxRel`, what the prover needs. -/
def ArxComplete (R : Rels) : Prop :=
  ∀ (p : Prog 64), p.Fits → ∀ i o, (arxCo 64 p).Rel i o → R (arxCo 64 p).tag (arxCo 64 p).params i o

/-- **The prover's side of a lifted program's template.** If the node accepts the programs'
relations (`ArxComplete`), then for every program with `np` port reads, linked inputs `ins` of its
linked input count, and outputs `outs` whose first `p.outputs.length` words are the program's
outputs on `ins` followed by the port reads (`outs` after the outputs), the template's statement
holds: the witness is the inputs, then the outputs and port reads. With `SlabPlan.planKey_complete`
this gives a witness of a plan's key from its instances' runs. -/
theorem arxTmpl_rel_of {R : Rels} (hR : ArxComplete R) {p : Prog 64} (hf : p.Fits) {np : Nat} (hnp : np ≤ p.inputs)
    {ins : List Word} {outs : Nat → Word} (hlen : ins.length = p.inputs - np)
    (h : (List.range p.outputs.length).map outs = p.eval (ins ++ (List.range np).map fun j => outs (p.outputs.length + j))) :
    (arxTmpl (p, np)).rel R ins outs := by
  have hn : (arxTmpl (p, np)).key.base.pubIoWords.length - (arxTmpl (p, np)).nin = p.outputs.length + np := by
    simp [arxTmpl]; omega
  let nl := p.inputs - np
  let w : Nat → Word := fun m => if m < nl then ins.getD m 0 else outs (m - nl)
  have hw : ∀ m (hm : m < (ins ++ (List.range ((arxTmpl (p, np)).key.base.pubIoWords.length -
      (arxTmpl (p, np)).nin)).map outs).length), w m = (ins ++ (List.range ((arxTmpl (p, np)).key.base.pubIoWords.length -
      (arxTmpl (p, np)).nin)).map outs)[m] := by
    intro m hm
    simp only [hn] at hm ⊢
    simp only [w]
    split
    · rename_i hlt
      rw [List.getElem_append_left (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rename_i hge
      rw [List.getElem_append_right (by omega)]
      simp [hlen, nl]
  have hi : (List.range nl ++ (List.range np).map (nl + p.outputs.length + ·)).map w =
      ins ++ (List.range np).map fun j => outs (p.outputs.length + j) := by
    rw [List.map_append]
    congr 1
    · apply List.ext_getElem
      · simp [hlen, nl]
      · intro m h₁ h₂
        simp only [List.getElem_map, List.getElem_range, w]
        rw [if_pos (by simp at h₁; omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]
    · apply List.ext_getElem
      · simp
      · intro j h₁ h₂
        simp only [List.getElem_map, List.getElem_range, w, show ¬(nl + p.outputs.length + j < nl) by omega,
          ↓reduceIte]
        congr 1; omega
  have ho : ((List.range p.outputs.length).map (nl + ·)).map w = (List.range p.outputs.length).map outs := by
    apply List.ext_getElem
    · simp
    · intro q h₁ h₂
      simp only [List.length_map, List.length_range] at h₁
      simp only [List.getElem_map, List.getElem_range, w, show ¬(nl + q < nl) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
  refine ⟨w, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · rw [hn]; simp [arxTmpl, hlen]; omega
  · intro m hm hmw
    have : (arxTmpl (p, np)).key.base.pubIoWords[m] = m := by simp [arxTmpl]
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
    simp only [Dsig.Compiler.SlabKey.CallBlock.form, Family.one_inWords, Family.one_outWords]
    rw [hi, ho]
    apply hR p hf
    simp only [arxCo, BitVec.setWidth_eq, List.map_id']
    exact h

/-! ## A node -/

/-- The relations of a node with a prover for each of a guest's two names: under `arx` it reads the
parameters as a program that fits the format and runs it; under `rvmem` it accepts what the memory
coprocessor accepts for the images with those parameters; it accepts nothing under another name. -/
def rvNode (F : Dsig.BinField.ChallengeField) (node : Nat → F.E) : Rels := fun tag params i o =>
  if tag = "arx" then ∃ p : Prog 64, p.Fits ∧ (arxCo 64 p).params = params ∧ (arxCo 64 p).Rel i o
  else if tag = "rvmem" then ∀ e, memParams e = params → ∃ (L : PortLayout) (host : Nat → Word),
    L.ok e = true ∧ i = L.ws.map host ∧ PortAccepted F node e L host
  else False

section Node
variable (F : Dsig.BinField.ChallengeField) (node : Nat → F.E)

/-- The bytes name one program (`encode_inj`), so what the node ran is the program asked for. -/
theorem rvNode_arxRel : ArxRel (rvNode F node) := fun p hp i o h => by
  rw [rvNode, show (arxCo 64 p).tag = "arx" from rfl, ite_eq_left rfl] at h
  obtain ⟨q, hq, e, hrel⟩ := h
  exact encode_inj (by decide) hq hp e ▸ hrel

theorem rvNode_arxComplete : ArxComplete (rvNode F node) := fun p hp i o h => by
  rw [rvNode, show (arxCo 64 p).tag = "arx" from rfl, ite_eq_left rfl]
  exact ⟨p, hp, rfl, h⟩

theorem rvNode_memAccepted (e : Elf) : MemAccepted F node (rvNode F node) e := fun i o h => by
  rw [rvNode, ite_eq_right (by decide), ite_eq_left rfl] at h
  exact h e rfl

end Node

/-! ## The segment tier over the library of lifted programs -/

/-- An instance of a lifted program's template holds of its program (`arxTmpl_rel`). -/
theorem progRel_of_arx {R : Rels} (hR : ArxRel R) :
    ∀ t ins outs, libRel R arxLib t ins outs → progRel t ins outs := fun t _ _ h => by
  obtain ⟨tm, htm, h⟩ := h
  simp only [arxLib] at htm
  split at htm
  · rename_i ht
    cases htm
    exact arxTmpl_rel hR ((Prog.fits_iff _).1 ht.2) ht.1 h
  · cases htm

/-- **The segment tier with its templates.** `liftTier` (a region is a segment, its instances
`segNext`'s) whose instances are the templates `arxTmpl` of their programs: a plan's instances
hold under the library `arxLib` when a witness of its key exists (`rvKey_sat`), and then they hold
under `progRel` by `arxTmpl_rel`. -/
def segTier {e : Elf} (he : e.imageOk = true) (pub : List (BitVec 8)) {R : Rels} (hR : ArxRel R) :
    Tier Leads (iface e pub) (Prog 64 × Nat) (libRel R arxLib) :=
  (liftTier he pub).mono (progRel_of_arx hR)

/-! ## The memory argument's call -/

/-- A receiver's word for a value: an output word's place in the plan's key. -/
def avalWord (ss : List Slot) : AVal → Option Nat
  | .out k q => some (outWord ss k q)
  | .const _ => none

/-- The key's words of the accesses, three per access. -/
def accWords (ss : List Slot) : List AAcc → Option (List Nat)
  | [] => some []
  | x :: t =>
    match avalWord ss x.key, avalWord ss x.rd, avalWord ss x.wr, accWords ss t with
    | some a, some b, some c, some r => some (a :: b :: c :: r)
    | _, _, _, _ => none

theorem accWords_eval {ss : List Slot} {w : Nat → Word} :
    ∀ {acc : List AAcc} {ws : List Nat}, accWords ss acc = some ws →
      triples (ws.map w) = acc.map (AAcc.eval fun k q => w (outWord ss k q))
  | [], ws, h => by simp only [accWords, Option.some.injEq] at h; subst h; rfl
  | x :: t, ws, h => by
    simp only [accWords] at h
    split at h
    · rename_i a b c r ha hb hc hr
      simp only [Option.some.injEq] at h; subst h
      have ev : ∀ {v : AVal} {i : Nat}, avalWord ss v = some i → w i = v.eval fun k q => w (outWord ss k q) := by
        intro v i hv
        cases v with
        | out k q => simp only [avalWord, Option.some.injEq] at hv; subst hv; rfl
        | const c => cases hv
      simp only [List.map_cons, triples, AAcc.eval, ev ha, ev hb, ev hc, accWords_eval hr]
    · cases h

/-- The `rvmem` call on the accesses' words. -/
def memForm (e : Elf) (ss : List Slot) (acc : List AAcc) : Option CallForm :=
  (accWords ss acc).map fun ws => ⟨"rvmem", memParams e, ws.length, 0, [Family.one ws []]⟩

/-- **The key of a whole RISC-V proof**, from the final abstract state and the instances the
receiver's expansion gives: the plan's key, and when the plan makes port accesses the `rvmem` call
on their words. With no access it is `planKey lib insts`. -/
def rvKey (e : Elf) {T : Type} (lib : T → Option Tmpl) (r : AState × List (Inst T)) : Option Key :=
  (planParts lib r.2).bind fun p =>
    let K := Dsig.Compiler.SlabPlan.keyOf .exact (constPool r.2) p.1 p.2
    if r.1.acc.isEmpty then some K else (memForm e p.2 r.1.acc).map fun f => { K with calls := K.calls ++ [f] }

theorem rvKey_planKey (e : Elf) {T : Type} (lib : T → Option Tmpl) {A : AState} {insts : List (Inst T)}
    (h : A.acc = []) : rvKey e lib (A, insts) = planKey lib insts := by
  simp only [rvKey, h, List.isEmpty_nil, ite_true, planKey]
  cases planParts lib insts <;> rfl

theorem rvKey_pub {e : Elf} {T : Type} {lib : T → Option Tmpl} {r : AState × List (Inst T)} {K : Key}
    (h : rvKey e lib r = some K) : K.base.pubIoWords = [] := by
  obtain ⟨p, -, hK⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at hK
  split at hK
  · simp only [Option.some.injEq] at hK; subst hK; rfl
  · obtain ⟨f, -, rfl⟩ := Option.map_eq_some_iff.1 hK; rfl

theorem portValid_nil (e : Elf) : PortValid e [] :=
  ⟨[], [], by simp, fun k => ⟨[], List.Perm.refl _, rfl⟩⟩

/-- **A witness of the key proves the plan and its accesses.** Every instance holds of the outputs
the witness's words carry, and when the node's memory argument enforces the port's contract
(`MemRel`), the accesses under those outputs meet it. Who discharges `hM`: the node's `rvmem`
prover. -/
theorem rvKey_sat {e : Elf} {R : Rels} (hM : MemRel R e) {T : Type} {lib : T → Option Tmpl} {A : AState}
    {insts : List (Inst T)} {K : Key} {w : Nat → Word} (h : rvKey e lib (A, insts) = some K) (hs : K.Sat R [] w) :
    (∀ k (hk : k < insts.length), (insts[k]).Ok (libRel R lib) (planOuts .exact lib insts w) k) ∧
      PortValid e (A.acc.map (AAcc.eval (planOuts .exact lib insts w))) := by
  obtain ⟨p, hpp, hK⟩ := Option.bind_eq_some_iff.1 h
  have hK0 : planKey lib insts = some (Dsig.Compiler.SlabPlan.keyOf .exact (constPool insts) p.1 p.2) := by
    simp [planKey, hpp]
  have hW : planOuts .exact lib insts w = fun k q => w (outWord p.2 k q) := by
    funext k q; simp [planOuts, hpp]
  dsimp only at hK
  split at hK
  · rename_i he
    simp only [Option.some.injEq] at hK; subst hK
    refine ⟨Dsig.Compiler.SlabPlan.planKey_sat R lib insts _ w hK0 hs, ?_⟩
    rw [List.isEmpty_iff.1 he]; exact portValid_nil e
  · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 hK
    obtain ⟨hb, hc⟩ := hs
    have hs0 : (Dsig.Compiler.SlabPlan.keyOf .exact (constPool insts) p.1 p.2).Sat R [] w :=
      ⟨hb, fun b hb' => hc b (List.mem_append_left _ hb')⟩
    refine ⟨Dsig.Compiler.SlabPlan.planKey_sat R lib insts _ w hK0 hs0, ?_⟩
    obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.1 hf
    have hcall := hc _ (List.mem_append_right _ (List.mem_singleton_self _)) _ (List.mem_singleton_self _) 0
      (by simp [Family.one])
    simp only [Family.one_inWords, Family.one_outWords] at hcall
    rw [hW, ← accWords_eval hws]
    exact hM _ _ hcall

/-! ## What the receiver establishes -/

/-- **What a receiver of a whole RISC-V proof establishes, for any tier.** The claim carries the
ELF and the plan; the receiver expands the plan (`hx`), checks that the final abstract state is the
exit call with code `0` and all of `pub` written (`hex`), computes the wiring value of the proof's
key `rvKey` at the proof's point (`hval`) and runs the rest of the verification with it
(`hcheck`). Then the machine run from the ELF's initial state halts with exit code `0` and has
written exactly `pub`, or `Bad` occurred.

Who discharges the hypotheses: `sound` is the proof system's soundness with the key entering as its
one wiring value (the verifier of `dsig_slab::slab_circuit`); `hw` is the theorem of the receiver's
evaluator of the key's wiring value (`SlabKey.expand_spec` for the one that materialises `rvKey`);
`hM` is the node's memory argument (`MemRel`: its `rvmem` prover enforces the port's contract);
the tier's `sound`, inside `t`, is the lane's local theorem (`expandReps_sound` for segments);
`he` is checked by `Elf.parse`; `hx`, `hex`, `hval` and `hcheck` are the receiver's computations
and checks. -/
theorem tier_received {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {R : Rels} (hM : MemRel R e)
    {T : Type} {lib : T → Option Tmpl} (t : Tier Leads (iface e pub) T (libRel R lib))
    {Proof Pt Val : Type} {Bad : Prop} {wiring : Key → Pt → Val} {point : List Word → Proof → Pt}
    {check : List Word → Proof → Val → Prop}
    (sound : ∀ k io π, check io π (wiring k (point io π)) → Bad ∨ k.proves R io)
    {weight : AState × List t.Region → Pt → Option Val}
    (hw : ∀ c x v, weight c x = some v →
      ∃ K, ((t.expand c.1 0 c.2).bind (rvKey e lib)) = some K ∧ wiring K x = v)
    {plan : List t.Region} {io : List Word} {π : Proof} {v : Val}
    (hval : weight (AState.init e, plan) (point io π) = some v) (hcheck : check io π v)
    {Af : AState} {insts : List (Inst T)} (hx : t.expand (AState.init e) 0 plan = some (Af, insts))
    (hex : Af.exits e pub = true) :
    Bad ∨ ∃ N, (run N (e.initState [])).2.status = .halted 0 ∧ (run N (e.initState [])).2.output = pub := by
  obtain ⟨K, hK, rfl⟩ := hw _ _ v hval
  rcases sound K io π hcheck with hb | ⟨w, hs⟩
  · exact .inl hb
  · simp only [hx, Option.bind_some] at hK
    have hio : io = [] := by
      have h1 := hs.1.1
      rw [rvKey_pub hK] at h1
      exact List.eq_nil_of_length_eq_zero h1
    subst hio
    obtain ⟨hok, hport⟩ := rvKey_sat hM hK hs
    exact .inr (tier_run he t hx hex _ hok hport)

/-- **What a receiver of a whole RISC-V proof planned by segments establishes.** `tier_received`
at `segTier`: the proof's key is `rvKey` of the instances the segment tier expands (the plan's key,
with the `rvmem` call on the port's accesses when there are any); with the node enforcing the lifted
programs' relations (`hR`) and accepting a memory call only on the coprocessor's acceptance (`hM`), a receiver that checks the rest of the
proof against it and checks `AState.exits` on the final abstract state establishes that the run
from the ELF's initial state halts with exit code `0` and writes exactly `pub`, or `Bad` occurred.
Who discharges the hypotheses: as for `tier_received`; `hR` is the node's `ArxCo` prover; `hn` is
`nodes_bin320` or `nodes_bin192`; `hM` is the soundness of the node's rule for the call `rvmem`
(`MemAccepted`: more challenges accepted with true output claims than the coprocessor's error share),
from which `memRel_of_accepted` proves the port's contract. -/
theorem whole_received {e : Elf} (he : e.imageOk = true) {pub : List (BitVec 8)} {R : Rels}
    (hR : ArxRel R) {F : Dsig.BinField.ChallengeField} {node : Nat → F.E} (hn : Nodes F node) (hM : MemAccepted F node R e)
    {Proof Pt Val : Type} {Bad : Prop} {wiring : Key → Pt → Val} {point : List Word → Proof → Pt}
    {check : List Word → Proof → Val → Prop}
    (sound : ∀ k io π, check io π (wiring k (point io π)) → Bad ∨ k.proves R io)
    {weight : AState × List Seg → Pt → Option Val}
    (hw : ∀ c x v, weight c x = some v →
      ∃ K, (((segTier he pub hR).expand c.1 0 c.2).bind (rvKey e arxLib)) = some K ∧ wiring K x = v)
    {plan : List Seg} {io : List Word} {π : Proof} {v : Val}
    (hval : weight (AState.init e, plan) (point io π) = some v) (hcheck : check io π v)
    {Af : AState} {insts : List (Inst (Prog 64 × Nat))}
    (hx : (segTier he pub hR).expand (AState.init e) 0 plan = some (Af, insts))
    (hex : Af.exits e pub = true) :
    Bad ∨ ∃ N, (run N (e.initState [])).2.status = .halted 0 ∧ (run N (e.initState [])).2.output = pub :=
  tier_received he (memRel_of_accepted hn hM) (segTier he pub hR) sound hw hval hcheck hx hex

#assert_std_axioms arxTmpl_readsIn arxTmpl_rel arxTmpl_rel_of rvNode_arxRel rvNode_arxComplete rvNode_memAccepted progRel_of_arx segTier accWords_eval rvKey_planKey rvKey_pub portValid_nil
  rvKey_sat tier_received whole_received

end RvLift.Arx

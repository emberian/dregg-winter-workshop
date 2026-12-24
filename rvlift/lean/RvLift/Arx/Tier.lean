import RvLift.Arx.PlanSound
import RvLift.Arx.PortArg
import Dsig.Compiler.SlabCallArx
import Dsig.Compiler.ArxEncode
import Dsig.Compiler.SlabPlanC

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
`AState.init e`): the plan's one key (`SlabPlan.planKey`'s), with one call `rvmem` on every access's key,
read and written words, in order, when the plan makes port accesses, and the words the run wrote as its
public words. `rvKey_sat`: a witness of it makes every instance hold of the outputs it reads, and when
the node's memory argument enforces the port's contract (`MemRel`) the accesses meet it (`PortValid`).
`tier_received` is the receiver's theorem for any tier over the RISC-V interface: on some private input
the run from the ELF's initial state halts with code `0` and writes exactly the proof's public words, or
the proof system's failure event. `whole_received` is it at `segTier`; this is the statement the Rust
receiver has to meet.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig.Compiler.Arx
open Dsig.Compiler.SlabCall (arxCo Family)
open Dsig.Compiler.SlabKey (Rels Key CallForm)
open Dsig.Compiler.SlabPlan (AVal Outs Inst Iface Tier Tmpl libRel planOuts flatKey readsIn keyWords)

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
def segTier {e : Elf} (he : e.imageOk = true) (I : List (BitVec 8)) {R : Rels} (hR : ArxRel R) :
    Tier Leads (iface e I) (Prog 64 × Nat) (libRel R arxLib) :=
  (liftTier he I).mono (progRel_of_arx hR)

/-! ## The key: the plan's instances, the memory's call, the public words

The accesses' words and the output's words are linked like any instance's inputs: the key is the plan's
key (`SlabPlan.planKey`) of the instances and two more. `memTmpl`'s instance links every access's key,
read and written words, in order, and its template is the `rvmem` call on them; `ioTmpl`'s links the words
the run wrote, and its template is a call named `io` on them that no node runs: `ioOut` takes it away and
makes its words the key's public words. A constant among them is a word of the plan's pool. -/

instance : DecidableEq (Prog 64) := fun p q =>
  decidable_of_iff (p.inputs = q.inputs ∧ p.ops = q.ops ∧ p.outputs = q.outputs)
    ⟨fun ⟨a, b, c⟩ => by cases p; cases q; simp_all, fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

instance : Hashable (Prog 64) := ⟨fun p => mixHash (hash p.ops) (hash p.outputs)⟩

/-- A template of the plan, the memory's call, or the public words. -/
inductive Ext (T : Type) where
  | inst (t : T)
  | mem
  | io
  deriving DecidableEq, Hashable

/-- `n` linked words under one call and nothing else. -/
def callTmpl (tag : String) (params : List UInt8) (n : Nat) : Tmpl :=
  ⟨⟨{ numWords := n, pubIoWords := List.range n, andRows := [] },
    [⟨tag, params, n, 0, [Family.one (List.range n) []]⟩]⟩, n⟩

def AAcc.vals (x : AAcc) : List AVal := [x.key, x.rd, x.wr]

/-- The library with the two templates of `rvInsts` added. -/
def extLib (e : Elf) {T : Type} (lib : T → Option Tmpl) (acc : List AAcc) (out : List AVal) : Ext T → Option Tmpl
  | .inst t => lib t
  | .mem => some (callTmpl "rvmem" (memParams e) (acc.flatMap AAcc.vals).length)
  | .io => some (callTmpl "io" [] out.length)

/-- The plan's instances, then the memory's when there are accesses, then the public words'. -/
def rvInsts {T : Type} (acc : List AAcc) (out : List AVal) (insts : List (Inst T)) : List (Inst (Ext T)) :=
  insts.map (Inst.map .inst) ++ ((if acc.isEmpty then [] else [⟨.mem, acc.flatMap AAcc.vals, []⟩]) ++
    [⟨.io, out, []⟩])

/-- The key with the words of its one `io` call public and the call gone; `none` when it is not one call. -/
def ioOut (K : Key) : Option Key :=
  match K.calls.filter (·.tag == "io") with
  | [b] => match Dsig.Compiler.SlabCall.expandAll b.families with
    | [(ws, [])] => some ⟨{ K.base with pubIoWords := ws }, K.calls.filter (·.tag != "io")⟩
    | _ => none
  | _ => none

/-- **The key of a whole RISC-V proof**, from the accesses and the output of the final abstract state
and the instances the receiver's expansion gives. Its public words are the output's. -/
def rvKey (e : Elf) {T : Type} [DecidableEq T] [Hashable T] (lib : T → Option Tmpl) (acc : List AAcc) (out : List AVal)
    (insts : List (Inst T)) : Option Key :=
  (Dsig.Compiler.SlabPlanC.planKeyC .exact (extLib e lib acc out) (rvInsts acc out insts)).bind ioOut

/-- The node's relations with `io` naming the public words. -/
def withIo (io : List Word) (R : Rels) : Rels := fun tag params i o => if tag = "io" then i = io else R tag params i o

theorem withIo_key {io : List Word} {R : Rels} {k : Key} (h : ∀ b ∈ k.calls, b.tag ≠ "io") {pub : List Word} {w : Nat → Word}
    (hs : k.Sat (withIo io R) pub w) : k.Sat R pub w := by
  refine ⟨hs.1, fun b hb f hf r hr => ?_⟩
  have := hs.2 b hb f hf r hr
  simpa only [withIo, h b hb, ite_false] using this

theorem ioOut_sat {K K' : Key} (h : ioOut K = some K') (h0 : K.base.pubIoWords = []) {R : Rels} {io : List Word}
    {w : Nat → Word} (hs : K'.Sat R io w) : K.Sat (withIo io R) [] w := by
  unfold ioOut at h
  split at h
  case h_2 => cases h
  rename_i b hb
  split at h
  case h_2 => cases h
  rename_i ws hws
  simp only [Option.some.injEq] at h; subst h
  obtain ⟨⟨hlen, hpub, hand, hmul, hsh⟩, hcalls⟩ := hs
  refine ⟨⟨by rw [h0]; rfl, fun k hk => (by cases hk), hand, hmul, hsh⟩, fun c hc => ?_⟩
  by_cases ht : c.tag = "io"
  · have hcb : c = b := by
      have : c ∈ K.calls.filter (·.tag == "io") := List.mem_filter.2 ⟨hc, by simp [ht]⟩
      rw [hb] at this; exact List.mem_singleton.1 this
    subst hcb
    refine (Dsig.Compiler.SlabCall.sat_iff_expand ⟨c.tag, c.params, c.ins, c.outs, withIo io R c.tag c.params⟩ c.families w).2 ?_
    rw [hws]
    intro p hp
    rw [List.mem_singleton.1 hp]
    simp only [withIo, ht, ite_true]
    apply List.ext_getElem
    · simpa using hlen.symm
    · intro k h1 h2
      simp only [List.length_map] at h1
      simpa using hpub k h2 h1
  · intro f hf r hr
    have := hcalls c (List.mem_filter.2 ⟨hc, by simp [ht]⟩) f hf r hr
    simpa only [withIo, ht, ite_false] using this

/-- What a call's template says: the call holds of its links' values. -/
theorem callTmpl_rel {R : Rels} {tag : String} {params : List UInt8} {n : Nat} {ins : List Word} {outs : Nat → Word}
    (h : (callTmpl tag params n).rel R ins outs) : R tag params ins [] := by
  obtain ⟨w, ⟨hlen, hpub, -, -, -⟩, hcalls⟩ := h
  have hn : (callTmpl tag params n).key.base.pubIoWords.length - (callTmpl tag params n).nin = 0 := by simp [callTmpl]
  rw [hn] at hlen hpub
  simp only [List.range_zero, List.map_nil, List.append_nil] at hlen hpub
  have hin : ins.length = n := by simpa [callTmpl] using hlen
  have hc := hcalls _ (List.mem_singleton_self _) _ (List.mem_singleton_self _) 0 (by simp [Family.one])
  simp only [Family.one_inWords, Family.one_outWords, List.map_nil] at hc
  have : (List.range n).map w = ins := by
    apply List.ext_getElem
    · simp [hin]
    · intro k h1 h2
      have := hpub k h2 (by simp [callTmpl]; omega)
      simpa [callTmpl] using this
  rwa [this] at hc

theorem triples_vals (W : Outs) : ∀ acc : List AAcc,
    triples ((acc.flatMap AAcc.vals).map (AVal.eval W)) = acc.map (AAcc.eval W)
  | [] => rfl
  | x :: t => by
    have := triples_vals W t
    simp only [List.flatMap_cons, AAcc.vals, List.map_append, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, triples, AAcc.eval] at this ⊢
    rw [this]

theorem portValid_nil (e : Elf) : PortValid e [] :=
  ⟨[], [], by simp, fun k => ⟨[], List.Perm.refl _, rfl⟩⟩

/-- **A witness of the key proves the plan, its accesses and its output.** For some outputs `W`, every
instance holds, the accesses meet the port's contract when the node's memory argument enforces it
(`MemRel`), and the public words are the words the final abstract state says were written. Who
discharges `hM`: the node's `rvmem` prover; `hlib` is a fact of the library (`arxLib_io`). -/
theorem rvKey_sat {e : Elf} {R : Rels} (hM : MemRel R e) {T : Type} [DecidableEq T] [Hashable T] {lib : T → Option Tmpl}
    (hlib : ∀ t tm, lib t = some tm → ∀ b ∈ tm.key.calls, b.tag ≠ "io") {acc : List AAcc} {out : List AVal}
    {insts : List (Inst T)} {K : Key} {w : Nat → Word} {io : List Word} (h : rvKey e lib acc out insts = some K)
    (hs : K.Sat R io w) :
    ∃ W : Outs, (∀ k (hk : k < insts.length), (insts[k]).Ok (libRel R lib) W k) ∧
      PortValid e (acc.map (AAcc.eval W)) ∧ out.map (AVal.eval W) = io := by
  obtain ⟨K₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  rw [Dsig.Compiler.SlabPlanC.planKeyC_eq] at h1
  have hs1 := ioOut_sat h2 (Dsig.Compiler.SlabPlan.planKey_pub h1) hs
  have hok := Dsig.Compiler.SlabPlan.planKey_sat (withIo io R) _ _ _ w h1 hs1
  refine ⟨planOuts .exact (extLib e lib acc out) (rvInsts acc out insts) w, fun k hk => ?_, ?_, ?_⟩
  · have hk' : k < (rvInsts acc out insts).length := by simp only [rvInsts, List.length_append, List.length_map]; omega
    obtain ⟨⟨tm, htm, hrel⟩, hpin⟩ := hok k hk'
    have hg : (rvInsts acc out insts)[k] = (insts[k]).map .inst := by
      simp only [rvInsts]; rw [List.getElem_append_left (by simpa using hk), List.getElem_map]
    rw [hg] at htm hrel hpin
    obtain ⟨v, hv⟩ := hrel
    exact ⟨⟨tm, htm, v, withIo_key (hlib _ _ htm) hv⟩, hpin⟩
  · cases hac : acc.isEmpty with
    | true => rw [List.isEmpty_iff.1 hac]; exact portValid_nil e
    | false =>
      have hk' : insts.length < (rvInsts acc out insts).length := by
        simp only [rvInsts, List.length_append, List.length_map, hac, Bool.false_eq_true, ite_false, List.length_singleton]; omega
      obtain ⟨⟨tm, htm, hrel⟩, -⟩ := hok _ hk'
      have hg : (rvInsts acc out insts)[insts.length] = ⟨.mem, acc.flatMap AAcc.vals, []⟩ := by
        simp [rvInsts, hac]
      rw [hg] at htm hrel
      simp only [extLib, Option.some.injEq] at htm; subst htm
      have := callTmpl_rel hrel
      rw [show withIo io R "rvmem" (memParams e) = R "rvmem" (memParams e) from by
        funext i o; simp only [withIo, show ¬ "rvmem" = "io" by decide, ite_false]] at this
      have := hM _ _ this
      rwa [triples_vals] at this
  · have hk' : (rvInsts acc out insts).length - 1 < (rvInsts acc out insts).length := by
      simp only [rvInsts, List.length_append, List.length_singleton]; omega
    obtain ⟨⟨tm, htm, hrel⟩, -⟩ := hok _ hk'
    have hg : (rvInsts acc out insts)[(rvInsts acc out insts).length - 1] = ⟨.io, out, []⟩ := by
      simp only [rvInsts, ← List.append_assoc]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hg] at htm hrel
    simp only [extLib, Option.some.injEq] at htm; subst htm
    have := callTmpl_rel hrel
    simpa only [withIo, ite_true] using this

theorem arxLib_io : ∀ t tm, arxLib t = some tm → ∀ b ∈ tm.key.calls, b.tag ≠ "io" := by
  intro t tm h b hb
  simp only [arxLib] at h
  split at h
  · cases h
    simp only [arxTmpl, List.mem_singleton] at hb
    subst hb
    show ¬ "arx" = "io"
    decide
  · cases h

/-! ## What the receiver establishes -/

/-- **What a receiver of a whole RISC-V proof establishes, for any tier.** The claim carries the ELF and
the plan; the receiver expands the plan (`hx`), checks that the final abstract state is the exit call
with code `0` (`hex`), computes the proof's key `rvKey` (`hK`) and accepts the proof under it with the
public words `io` (`hcheck`). Then on some private input, of eight bytes per word the plan read, the
machine run from the ELF's initial state halts with exit code `0` and has written exactly the bytes of
`io`, or `Bad` occurred.

Who discharges the hypotheses: `sound` is the proof system's soundness (the verifier of
`dsig_slab::slab_circuit`); `hM` is the node's memory argument (`MemRel`: its `rvmem` prover enforces the
port's contract); the tier's `sound`, inside `t`, is the machine's local theorem; the tier is given for
every private input because its regions and their expansion do not depend on it; `he` is checked by
`Elf.parse`; `hx`, `hex`, `hK` and `hcheck` are the receiver's computations and checks. -/
theorem tier_received {e : Elf} (he : e.imageOk = true) {R : Rels} (hM : MemRel R e)
    {T : Type} [DecidableEq T] [Hashable T] {lib : T → Option Tmpl} (hlib : ∀ t tm, lib t = some tm → ∀ b ∈ tm.key.calls, b.tag ≠ "io")
    (t : ∀ I, Tier Leads (iface e I) T (libRel R lib)) {Proof : Type} {Bad : Key → List Word → Proof → Prop} {check : Key → List Word → Proof → Prop}
    (sound : ∀ k io π, check k io π → Bad k io π ∨ k.proves R io)
    {plan : ∀ I, List (t I).Region} {Af : AState} {insts : List (Inst T)}
    (hx : ∀ I, (t I).expand (AState.init e) 0 (plan I) = some (Af, insts)) (hex : Af.exits e = true)
    {K : Key} (hK : rvKey e lib Af.acc Af.out insts = some K) {io : List Word} {π : Proof} (hcheck : check K io π) :
    Bad K io π ∨ e.Writes (8 * Af.inp.length) (io.map (·.setWidth 8)) := by
  rcases sound K io π hcheck with hb | ⟨w, hs⟩
  · exact .inl hb
  · obtain ⟨W, hok, hport, rfl⟩ := rvKey_sat hM hlib hK hs
    have := tier_run he (t (Af.read W)) (hx _) hex hok hport
    rw [List.map_map]; exact .inr this

/-- **What a receiver of a whole RISC-V proof planned by segments and reads establishes.**
`tier_received` at `segTier`. Who discharges the hypotheses: as for `tier_received`; `hR` is the node's
`ArxCo` prover; `hn` is `nodes_bin320` or `nodes_bin192`; `hM` is the soundness of the node's rule for
the call `rvmem` (`MemAccepted`: more challenges accepted with true output claims than the coprocessor's
error share), from which `memRel_of_accepted` proves the port's contract. -/
theorem whole_received {e : Elf} (he : e.imageOk = true) {R : Rels}
    (hR : ArxRel R) {F : Dsig.BinField.ChallengeField} {node : Nat → F.E} (hn : Nodes F node) (hM : MemAccepted F node R e)
    {Proof : Type} {Bad : Key → List Word → Proof → Prop} {check : Key → List Word → Proof → Prop}
    (sound : ∀ k io π, check k io π → Bad k io π ∨ k.proves R io)
    {plan : List Piece} {Af : AState} {insts : List (Inst (Prog 64 × Nat))}
    (hx : ∀ I, (segTier he I hR).expand (AState.init e) 0 plan = some (Af, insts)) (hex : Af.exits e = true)
    {K : Key} (hK : rvKey e arxLib Af.acc Af.out insts = some K) {io : List Word} {π : Proof} (hcheck : check K io π) :
    Bad K io π ∨ e.Writes (8 * Af.inp.length) (io.map (·.setWidth 8)) :=
  tier_received he (memRel_of_accepted hn hM) arxLib_io (fun I => segTier he I hR) sound hx hex hK hcheck

#assert_std_axioms arxTmpl_readsIn arxTmpl_rel arxTmpl_rel_of rvNode_arxRel rvNode_arxComplete rvNode_memAccepted progRel_of_arx segTier
  ioOut_sat callTmpl_rel triples_vals portValid_nil rvKey_sat tier_received whole_received

end RvLift.Arx

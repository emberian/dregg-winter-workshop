import RvLift.Arx.PlanFile
import RvLift.Arx.PlanOpt
import Dsig.Compiler.SlabRun

/-!
# The key of a guest, derived once

`Guest.key` is the key of a whole RISC-V proof, a function of the ELF and the plan: the plan is
expanded (`PlanFile.expandBy`), its instances are rewritten with fewer words (`RvLift.Arx.optimize`),
their key is `rvKey`, and `squash` renames the key's words: every word a row fixes to a constant is
merged with the other words fixed to it, the holes this leaves are closed, and the instances of a call
block are written as strided families. `squash` is sound for every renaming (`squash_refines`), so the
renaming it is given is advice.

**What is public.** The key's public words are the bytes the run writes, one a word. The guest's private
input is not among them and is named nowhere: it is free words of the key, and `Guest.Halts` says that
some input holds. So one key serves every input and every output of the same control path, and a hiding
proof under it (`dsig_slab::slab_circuit::prove_slab_circuit`) shows the output and nothing else of the
input than that the run takes the plan's path.

A node derives the key once and records its digest (`Recomputed`); afterwards it checks a proof against
the key the digest names and never expands the plan again. `registered_received` is what it then
establishes. The key is written as `SLCL` bytes (`keyBytes`), which `dsig_slab::slab_circuit` loads,
proves and verifies.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig Dsig.Compiler.Arx Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open Dsig.Compiler.SlabKey (Rels Key CallForm Canon Statement Refines Recomputed recomputed_stands)
open Dsig.Compiler.SlabPlan (AVal Inst Tmpl eqConst libRel)
open RvLift.Arx.PlanFile (expandBy expandBy_expand)

set_option autoImplicit false

/-! ## Renaming a key's words -/

/-- A call block on renamed words, its instances written as strided families. -/
def squashCall (σ : Nat → Nat) (b : CallForm) : CallForm :=
  { b with families := group ((expandAll b.families).map fun p => (p.1.map σ, p.2.map σ)) }

/-- `K` on the words `σ`, `n` of them: its rows without repeats and its calls regrouped, except the
calls `skip` accepts. `none` when `K` has uniform rows or lookups. -/
def squash (skip : CallForm → Bool) (σ : Nat → Nat) (n : Nat) (K : Key) : Option Key :=
  if K.base.blocks.all (fun b => b.templateAndRows.isEmpty && b.templateShoutReads.isEmpty) &&
      K.base.shoutReads.isEmpty then
    some ⟨{ numWords := n
            pubIoWords := K.base.pubIoWords.map σ
            andRows := (K.base.andRows.map (renRow σ)).eraseDups
            mulRows := K.base.mulRows.map (renMul σ) },
          (K.calls.filter fun b => !skip b).map (squashCall σ)⟩
  else none

theorem form_sat_iff (R : Rels) (b : CallForm) (w : Nat → Word) :
    b.Sat R w ↔ ∀ p ∈ expandAll b.families, R b.tag b.params (p.1.map w) (p.2.map w) :=
  sat_iff_expand ⟨b.tag, b.params, b.ins, b.outs, R b.tag b.params⟩ b.families w

/-- **A squashed key refines the key**, for every renaming `σ` and word count: a witness `w` of the
squashed key gives the witness `w ∘ σ`. Who discharges `hskip`: a skipped call states nothing (for
`Guest.key`, `idle_sat`). -/
theorem squash_refines {R : Rels} {skip : CallForm → Bool} (hskip : ∀ b w, skip b = true → CallForm.Sat R b w)
    {σ : Nat → Nat} {n : Nat} {K K' : Key} (h : squash skip σ n K = some K') :
    Refines (K'.proves R) (K.proves R) := by
  unfold squash at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hc
    obtain ⟨hb, hr⟩ := hc
    cases h
    rintro io ⟨w, ⟨hlen, hpub, hand, hmul, -⟩, hcalls⟩
    refine ⟨fun i => w (σ i), ⟨by simpa using hlen, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro k hk hkw
      have := hpub k hk (by simpa using hkw)
      simpa using this
    · intro r hr'
      have hr' : r ∈ K.base.andRows := by
        rcases List.mem_append.1 hr' with h1 | h1
        · obtain ⟨b, hbm, h2⟩ := List.mem_flatMap.1 h1
          simp [UniformRowBlock.unrollAnd, (hb b hbm).1] at h2
        · exact h1
      refine (renRow_sat σ r w).1 (hand _ (List.mem_append_right _ ?_))
      exact List.mem_eraseDups.2 (List.mem_map_of_mem hr')
    · intro r hr'
      exact (renMul_sat σ r w).1 (hmul _ (List.mem_map_of_mem hr'))
    · intro rd hrd
      rcases List.mem_append.1 hrd with h1 | h1
      · obtain ⟨b, hbm, h2⟩ := List.mem_flatMap.1 h1
        simp [UniformRowBlock.unrollReads, (hb b hbm).2] at h2
      · rw [hr] at h1; cases h1
    · intro b hbm
      by_cases hs : skip b = true
      · exact hskip b _ hs
      · have := (form_sat_iff R _ w).1 (hcalls (squashCall σ b)
          (List.mem_map_of_mem (List.mem_filter.2 ⟨hbm, by simpa using hs⟩)))
        refine (form_sat_iff R b _).2 fun p hp => ?_
        have h2 := this (p.1.map σ, p.2.map σ) (by
          simp only [squashCall, group_expand]
          exact List.mem_map.2 ⟨p, hp, rfl⟩)
        simpa [squashCall, List.map_map, Function.comp_def] using h2
  · cases h

/-! ## The renaming: constants once, no holes -/

/-- The word and the constant a row fixes it to, for a row `eqConst x c`. -/
def fixedOf (r : SlabAndRow) : Option (Nat × Word) :=
  let ts := r.a.terms ++ r.b.terms ++ r.c.terms
  match ts with
  | (x, _) :: _ =>
    [r.a.constWord, r.b.constWord, r.c.constWord].findSome? fun c => if eqConst x c = r then some (x, c) else none
  | [] => none

/-- Every word of `K` fixed to a constant goes to the first word fixed to it, and the words that are
left are numbered in order: the renaming as a table, and how many words are left. -/
def mergeConsts (K : Key) : Array Nat × Nat := Id.run do
  let mut rep : Std.HashMap Nat Nat := {}
  let mut first : Std.HashMap Nat Nat := {}
  for r in K.base.andRows do
    if let some (x, c) := fixedOf r then
      match first[c.toNat]? with
      | some y => rep := rep.insert x y
      | none => first := first.insert c.toNat x
  let mut rank : Array Nat := Array.replicate K.base.numWords 0
  let mut n := 0
  for x in [0:K.base.numWords] do
    unless rep.contains x do
      rank := rank.set! x n
      n := n + 1
  let mut σ := rank
  for (x, y) in rep.toList do σ := σ.set! x rank[y]!
  return (σ, n)

/-! ## The key of a guest -/

/-- A call of a program with no operation and no output: what a `read` of the private input takes its
words by, and what is left of a segment whose every value is a constant. -/
def idleProg (m : Nat) : Prog 64 := ⟨m, [], []⟩

def idle (b : CallForm) : Bool :=
  b.tag == (arxCo 64 (idleProg b.ins)).tag && b.params == (arxCo 64 (idleProg b.ins)).params && (idleProg b.ins).fits &&
    b.families.all fun f => f.ins.length == b.ins && f.outs.isEmpty

/-- Such a call states nothing about the witness. Who discharges `hR`: the node, which accepts the
instances of a program's relation (`rvNode_arxComplete`). -/
theorem idle_sat {R : Rels} (hR : ArxComplete R) (b : CallForm) (w : Nat → Word) (h : idle b = true) : b.Sat R w := by
  simp only [idle, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨ht, hp⟩, hf⟩, hfam⟩ := h
  intro f hm r _
  obtain ⟨-, ho⟩ := hfam f hm
  rw [ht, hp, show f.outWords r = [] by simp [Family.outWords, ho]]
  exact hR _ ((Prog.fits_iff _).1 hf) _ _ rfl

/-- What a guest's key is derived from: the ELF and the plan's regions. -/
structure Guest where
  elf : Elf
  plan : List Piece

/-- On some private input the guest's run halts with code `0` having written exactly the bytes `io`, one
the low byte of each word. -/
def Guest.Halts (g : Guest) (io : List Word) : Prop := ∃ n, g.elf.Writes n (io.map (·.setWidth 8))

/-- The key's instances with each template named by its segment's number. -/
def bySeg (yss : List (List (Inst (Prog 64 × Nat)))) : List (Inst Nat) :=
  yss.zipIdx.flatMap fun p => p.1.map fun x => ⟨p.2, x.links, x.pins⟩

/-- The templates of the segments, one per segment. -/
def segTmpls (yss : List (List (Inst (Prog 64 × Nat)))) : Array (Prog 64 × Nat) :=
  (yss.map fun xs => (xs.head?.map (·.tmpl)).getD (⟨0, [], []⟩, 0)).toArray

/-- A guest's plan expanded and rewritten: the final abstract state, and the programs, instances,
accesses and public words its key is of. -/
structure Expanded where
  fin : AState
  yss : List (List (Inst (Prog 64 × Nat)))
  ts : Array (Prog 64 × Nat)
  insts : List (Inst Nat)
  acc : List AAcc
  out : List AVal

def Guest.expand (g : Guest) : Option Expanded :=
  if g.elf.imageOk then
    match expandBy g.elf (AState.init g.elf) 0 g.plan with
    | some (Af, yss) =>
      if Af.exits g.elf then
        (optimize (segTmpls yss) (bySeg yss) Af.acc Af.out).map fun r => ⟨Af, yss, r.1, r.2.1, r.2.2.1, r.2.2.2⟩
      else none
    | none => none
  else none

/-- The templates of an expansion's programs, by number. -/
def Expanded.lib (x : Expanded) : Nat → Option Tmpl := fun i => ((x.ts.map arxLib)[i]?).getD none

/-- The key of an expansion. The templates are made once here, not at each look into `Expanded.lib`. -/
def Expanded.key (e : Elf) (x : Expanded) : Option Key :=
  let a := x.ts.map arxLib
  rvKey e (fun i => (a[i]?).getD none) x.acc x.out x.insts

/-- The key of a guest before its words are renamed. -/
def Guest.rawKey (g : Guest) : Option (Expanded × Key) :=
  g.expand.bind fun x => (x.key g.elf).map (x, ·)

/-- **The key of a guest**: the key of its plan's rewritten expansion, squashed. -/
def Guest.key (g : Guest) : Option Key :=
  g.rawKey.bind fun r =>
    let m := mergeConsts r.2
    squash idle (fun i => m.1.getD i 0) m.2 r.2

/-- Every instance of `yss` is its segment's: `bySeg` with the numbers read back. -/
theorem bySeg_get {yss : List (List (Inst (Prog 64 × Nat)))}
    (ht : ∀ xs ∈ yss, ∀ x ∈ xs, ∀ y ∈ xs, x.tmpl = y.tmpl) :
    (bySeg yss).map (Inst.map fun i => (segTmpls yss).getD i (⟨0, [], []⟩, 0)) = yss.flatten := by
  have key : ∀ (l : List (List (Inst (Prog 64 × Nat)))) (k : Nat),
      (∀ xs ∈ l, ∀ x ∈ xs, ∀ y ∈ xs, x.tmpl = y.tmpl) →
      (∀ i (h : i < l.length), (segTmpls yss)[k + i]? = some ((l[i].head?.map (·.tmpl)).getD (⟨0, [], []⟩, 0))) →
      ((l.zipIdx k).flatMap fun p => p.1.map fun x => (⟨p.2, x.links, x.pins⟩ : Inst Nat)).map
        (Inst.map fun i => (segTmpls yss).getD i (⟨0, [], []⟩, 0)) = l.flatten := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons xs l ih =>
      intro k h1 h2
      rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.flatten_cons,
        ih (k + 1) (fun ys hy => h1 ys (List.mem_cons_of_mem _ hy)) (fun i hi => by
          have := h2 (i + 1) (by simpa using hi)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)]
      congr 1
      rw [List.map_map]
      conv => rhs; rw [← List.map_id xs]
      apply List.map_congr_left
      intro x hx
      have h0 := h2 0 (by simp)
      cases xs with
      | nil => cases hx
      | cons y ys =>
        have : x.tmpl = y.tmpl := h1 _ List.mem_cons_self x hx y List.mem_cons_self
        simp only [Nat.add_zero, List.getElem_cons_zero, List.head?_cons, Option.map_some, Option.getD_some] at h0
        simp only [Function.comp, Inst.map, Array.getD_eq_getD_getElem?, h0, Option.getD_some, ← this, id]
  have := key yss 0 ht (fun i hi => by simp [segTmpls, hi])
  simpa [bySeg] using this

theorem lib_io (x : Expanded) : ∀ t tm, x.lib t = some tm → ∀ b ∈ tm.key.calls, b.tag ≠ "io" := by
  intro t tm h
  simp only [Expanded.lib, Array.getElem?_map] at h
  cases hq : x.ts[t]? with
  | none => rw [hq] at h; cases h
  | some p => rw [hq] at h; exact arxLib_io p tm (by simpa using h)

/-- **A witness of a guest's key proves a run**: on some private input the guest halts with code `0`
having written the bytes that are the key's public words. For every node whose provers enforce the
lifted programs' relations (`hR`) and accept them (`hC`), and enforce the port's contract (`hM`). -/
theorem Guest.key_halts {R : Rels} (hR : ArxRel R) (hC : ArxComplete R) (hM : ∀ e, MemRel R e) (g : Guest) {K : Key}
    (h : g.key = some K) {io : List Word} (hp : K.proves R io) : g.Halts io := by
  obtain ⟨⟨x, K₀⟩, hraw, hsq⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w, hs⟩ := squash_refines (R := R) (idle_sat hC) hsq io hp
  obtain ⟨x', hx', hmap⟩ := Option.bind_eq_some_iff.1 hraw
  obtain ⟨K₁, hK, he⟩ := Option.map_eq_some_iff.1 hmap
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  clear hmap hraw
  obtain ⟨W', hok, hport, hio⟩ := rvKey_sat (hM g.elf) (lib_io x') (show rvKey g.elf x'.lib x'.acc x'.out x'.insts = some K₁ from hK) hs
  unfold Guest.expand at hx'
  split at hx'
  case isFalse => cases hx'
  rename_i he
  split at hx'
  case h_2 => cases hx'
  rename_i Af yss hx
  split at hx'
  case isFalse => cases hx'
  rename_i hex
  obtain ⟨⟨ts', insts', acc', out'⟩, hopt, rfl⟩ := Option.map_eq_some_iff.1 hx'
  obtain ⟨W, hok', hacc, hout⟩ := optimize_sound hopt (W' := W') fun k hk => by
    obtain ⟨⟨tm, htm, hrel⟩, hpin⟩ := hok k hk
    refine ⟨?_, hpin⟩
    simp only [Expanded.lib, Array.getElem?_map] at htm
    cases hq : ts'[(insts'[k]).tmpl]? with
    | none => rw [hq] at htm; cases htm
    | some t => rw [hq] at htm; exact ⟨t, hq, progRel_of_arx hR t _ _ ⟨tm, by simpa using htm, hrel⟩⟩
  dsimp only at hport hio
  rw [← hacc] at hport
  rw [← hout] at hio
  have ht := bySeg_get (PlanFile.expandBy_tmpl _ _ _ _ _ hx)
  have hl : (bySeg yss).length = yss.flatten.length := by rw [← ht, List.length_map]
  have := plan_sound he (W := W) (Af := Af) (insts := yss.flatten) (plan := g.plan)
    (PlanFile.expandBy_lift he _ _ _ _ _ _ hx) hex (fun k hk => by
      obtain ⟨⟨t, ht1, hrel⟩, hpin⟩ := hok' k (by omega)
      have hget : yss.flatten[k] = ((bySeg yss)[k]'(by omega)).map
          fun i => (segTmpls yss).getD i (⟨0, [], []⟩, 0) := by
        simp only [← ht, List.getElem_map]
      rw [hget]
      refine ⟨?_, hpin⟩
      show progRel ((segTmpls yss).getD _ _) _ _
      rw [Array.getD_eq_getD_getElem?, ht1]; exact hrel) hport
  refine ⟨8 * Af.inp.length, ?_⟩
  rw [← hio, List.map_map]
  exact this

/-- **A guest's key at the node of `rvNode`**: a witness of the key proves a run, with nothing assumed
of the node's relations. -/
theorem Guest.key_halts_node {F : Dsig.BinField.ChallengeField} {node : Nat → F.E} (hn : Nodes F node) (g : Guest) {K : Key}
    (h : g.key = some K) {io : List Word} (hp : K.proves (rvNode F node) io) : g.Halts io :=
  g.key_halts (rvNode_arxRel F node) (rvNode_arxComplete F node)
    (fun e => memRel_of_accepted hn (rvNode_memAccepted F node e)) h hp

/-- **The RISC-V guest's recomputed key** (`SlabKey.Canon`): its code is the ELF and the plan; its
statement of public words `io` is that on some private input the guest halts with code `0` having
written `io`'s bytes. -/
def rvCanon {R : Rels} (hR : ArxRel R) (hC : ArxComplete R) {F : Dsig.BinField.ChallengeField} {node : Nat → F.E}
    (hn : Nodes F node) (hM : ∀ e, MemAccepted F node R e) : Canon R Guest where
  spec := fun g io => g.Halts io
  key := Guest.key
  sound := fun g _ h _ hp => g.key_halts hR hC (fun e => memRel_of_accepted hn (hM e)) h hp

/-- **What a proof checked against a guest's registered digest establishes.** The node derived the
key once (`hreg`: `id` is the digest of `rvCanon`'s key of the guest); a proof accepted under `id` with
the public words `io` then shows that some private input exists on which the guest halts with code `0`
having written `io`'s bytes, or the key digest collided, or `Bad`. The check of the proof reads no ELF
and no plan. Who discharges the hypotheses: `hreg` is `rv-key`'s run and the node's record of it;
`proved` is the soundness of the slab-circuit verifier for the key it loaded, whose bytes have the digest
`id`, hiding or not; `hR`, `hC`, `hM` are the provers the node runs under the names `arx` and `rvmem`. -/
theorem registered_received {R : Rels} (hR : ArxRel R) (hC : ArxComplete R) {F : Dsig.BinField.ChallengeField}
    {node : Nat → F.E} (hn : Nodes F node) (hM : ∀ e, MemAccepted F node R e)
    {Hk : Key → Digest50} {g : Guest} {id : Digest50} (hreg : Recomputed (rvCanon hR hC hn hM) Hk g id)
    {Bad : Prop} {io : List Word} {k : Key} (proved : Bad ∨ (Hk k = id ∧ k.proves R io)) :
    Bad ∨ Dsig.CollisionIn Hk (k :: g.key.toList) ∨ g.Halts io := by
  rcases proved with hb | ⟨hk, hp⟩
  · exact .inl hb
  · obtain ⟨k₀, hk₀, hst⟩ := recomputed_stands hreg
    rcases hst.refines_or_collision hk with hc | href
    · refine .inr (.inl (hc.mono fun x hx => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (by simpa [rvCanon, hk₀])
    · exact .inr (.inr (href io hp))

/-! ## Bytes -/

/-- A key as a circuit, its relations forgotten. -/
def keyCircuit (K : Key) : Circuit :=
  ⟨K.base, K.calls.map fun b => ⟨⟨b.tag, b.params, b.ins, b.outs, fun _ _ => True⟩, b.families⟩⟩

/-- A key's `SLCL` bytes; the digest a node records is of them. -/
def keyBytes (K : Key) : ByteArray := encode (keyCircuit K)

/-- What a prover computes the witness of a guest's key from. The inputs: every free word of the
instances (port reads, quotients, private input), instance by instance in the plan's order, each with
the word of the key it is, read off the key `K₀` before its renaming `σ`. Then the definitions: the
constants, and every instance's outputs in order. Checked by the prover, no part of the key. -/
def witnessRun (x : Expanded) (K₀ K : Key) (σ : Nat → Nat) : List (Nat × Nat) × List Dsig.Compiler.SlabCall.Def := Id.run do
  let mut ds : Array Dsig.Compiler.SlabCall.Def := #[]
  for (r, i) in K.base.andRows.zipIdx do
    if let some (x, _) := fixedOf r then ds := ds.push (.row x i)
  -- the blocks of one program each, its instances in the plan's order
  let raw := (K₀.calls.map fun b => (b.params, (Dsig.Compiler.SlabCall.expandAll b.families).toArray)).toArray
  let blocks := (K.calls.map fun b => (b.params, (b.families.zipIdx.flatMap fun (f, i) =>
    (List.range f.count).map fun r => (i, r)).toArray)).toArray
  let codes := x.ts.map fun t => (arxCo 64 t.1).params
  let find {α : Type} (a : Array (List UInt8 × α)) : Array (Option Nat) :=
    let at_ : Std.HashMap (List UInt8) Nat := a.zipIdx.foldl (fun m p => m.insertIfNew p.1.1 p.2) {}
    codes.map (at_[·]?)
  let rawOf := find raw
  let blockOf := find blocks
  let mut nextRaw : Array Nat := Array.replicate raw.size 0
  let mut next : Array Nat := Array.replicate blocks.size 0
  let mut frees : Array (Nat × Nat) := #[]
  for y in x.insts do
    let (p, np) := x.ts[y.tmpl]!
    if let some b := rawOf[y.tmpl]! then
      if np > 0 then
        let ws := raw[b]!.2[nextRaw[b]!]!.1
        for w in ws.drop (p.inputs - np) do frees := frees.push (σ w, frees.size)
      nextRaw := nextRaw.modify b (· + 1)
    if let some b := blockOf[y.tmpl]! then
      let (f, r) := blocks[b]!.2[next[b]!]!
      ds := ds.push (.call b f r)
      next := next.modify b (· + 1)
  return (frees.toList, ds.toList)

#assert_std_axioms squash_refines bySeg_get idle_sat Guest.key_halts Guest.key_halts_node rvCanon registered_received

end RvLift.Arx

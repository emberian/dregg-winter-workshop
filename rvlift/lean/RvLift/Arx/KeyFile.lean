import RvLift.Arx.PlanFile
import Dsig.Compiler.SlabPlanC
import Dsig.Compiler.SlabRun

/-!
# The key of a guest, derived once

`rvKey` (`RvLift.Arx.Tier`) is the key of a whole RISC-V proof: a function of the ELF, the public
output and the plan. `rvCanon` is that function as a recomputed key (`SlabKey.Canon`), followed by
`squash`, a renaming of the key's words that merges every word a row fixes to a constant with the
other words fixed to it, closes the holes this leaves, and writes the instances of a call block
as strided families. `squash` is sound for every renaming (`squash_refines`), so the renaming it is
given is advice.

A node derives the key once and records its digest (`Recomputed`); afterwards it checks a proof
against the key the digest names and never expands the plan again. `registered_received` is what
it then establishes, the conclusion of `whole_received`. The key is written as `SLCL` bytes
(`keyBytes`), which `dsig_slab::slab_circuit` loads, proves and verifies.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig Dsig.Compiler.Arx Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall
open Dsig.Compiler.SlabKey (Rels Key CallForm Canon Statement Refines Recomputed recomputed_stands)
open Dsig.Compiler.SlabPlan (AVal Inst Tmpl eqConst planKey)
open Dsig.Compiler.SlabPlanC (planKeyC planKeyC_eq)
open RvLift.Arx.PlanFile (expandBy expandBy_expand)

set_option autoImplicit false

/-! ## Renaming a key's words -/

/-- The call blocks with no port at all state nothing about the witness. -/
def portless (b : CallForm) : Bool := b.families.all fun f => f.ins.isEmpty && f.outs.isEmpty

/-- A call block on renamed words, its instances written as strided families. -/
def squashCall (σ : Nat → Nat) (b : CallForm) : CallForm :=
  { b with families := group ((expandAll b.families).map fun p => (p.1.map σ, p.2.map σ)) }

/-- `K` on the words `σ`, `n` of them: its rows without repeats and its calls regrouped, except the
portless calls `skip` accepts. `none` when `K` has uniform rows or lookups. -/
def squash (skip : CallForm → Bool) (σ : Nat → Nat) (n : Nat) (K : Key) : Option Key :=
  if K.base.blocks.all (fun b => b.templateAndRows.isEmpty && b.templateShoutReads.isEmpty) &&
      K.base.shoutReads.isEmpty then
    some ⟨{ numWords := n
            pubIoWords := K.base.pubIoWords.map σ
            andRows := (K.base.andRows.map (renRow σ)).eraseDups
            mulRows := K.base.mulRows.map (renMul σ) },
          (K.calls.filter fun b => !(portless b && skip b)).map (squashCall σ)⟩
  else none

theorem form_sat_iff (R : Rels) (b : CallForm) (w : Nat → Word) :
    b.Sat R w ↔ ∀ p ∈ expandAll b.families, R b.tag b.params (p.1.map w) (p.2.map w) :=
  sat_iff_expand ⟨b.tag, b.params, b.ins, b.outs, R b.tag b.params⟩ b.families w

/-- **A squashed key refines the key**, for every renaming `σ` and word count: a witness `w` of the
squashed key gives the witness `w ∘ σ`. Who discharges `hskip`: the relation of a skipped portless
call holds of no words (for `rvCanon`, `ArxEmpty`). -/
theorem squash_refines {R : Rels} {skip : CallForm → Bool} (hskip : ∀ b, skip b = true → R b.tag b.params [] [])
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
      by_cases hs : (portless b && skip b) = true
      · simp only [Bool.and_eq_true, portless, List.all_eq_true, List.isEmpty_iff] at hs
        intro f hf r _
        simp only [Family.inWords, Family.outWords, (hs.1 f hf).1, (hs.1 f hf).2, List.map_nil]
        exact hskip b hs.2
      · have := (form_sat_iff R _ w).1 (hcalls (squashCall σ b)
          (List.mem_map_of_mem (List.mem_filter.2 ⟨hbm, by rw [Bool.not_eq_true] at hs; rw [hs]; rfl⟩)))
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

/-- The empty program's call holds of no words. Who discharges it: the node, for which `arx` with
the empty program's bytes is the empty program's relation. -/
def ArxEmpty (R : Rels) : Prop := R (arxCo 64 ⟨0, [], []⟩).tag (arxCo 64 ⟨0, [], []⟩).params [] []

def emptyArx (b : CallForm) : Bool :=
  b.tag == (arxCo 64 ⟨0, [], []⟩).tag && b.params == (arxCo 64 ⟨0, [], []⟩).params

/-- What a guest's key is derived from: the ELF, the public output and the plan's segments. -/
structure Guest where
  elf : Elf
  pub : List (BitVec 8)
  plan : List Seg

/-- The guest's run from its initial state halts with code `0` and writes exactly `pub`. -/
def Guest.Halts (g : Guest) : Prop :=
  ∃ N, (run N (g.elf.initState [])).2.status = .halted 0 ∧ (run N (g.elf.initState [])).2.output = g.pub

/-- The key's instances with each template named by its segment's number. -/
def bySeg (yss : List (List (Inst (Prog 64 × Nat)))) : List (Inst Nat) :=
  yss.zipIdx.flatMap fun p => p.1.map fun x => ⟨p.2, x.links, x.pins⟩

/-- The templates of the segments, one per segment. -/
def segTmpls (yss : List (List (Inst (Prog 64 × Nat)))) : Array (Prog 64 × Nat) :=
  (yss.map fun xs => (xs.head?.map (·.tmpl)).getD (⟨0, [], []⟩, 0)).toArray

/-- `rvKey` of an expansion, computed by `planKeyC` on instances that name their segment's program
by number; `none` when the numbering is not the instances' own. -/
def rvKeyC (e : Elf) (Af : AState) (yss : List (List (Inst (Prog 64 × Nat)))) : Option Key :=
  let ts := segTmpls yss
  let lib := ts.map arxLib
  if Af.acc.isEmpty then planKeyC .exact (fun i => (lib[i]?).getD none) (bySeg yss)
  else rvKey e (fun i => (lib[i]?).getD none) (Af, bySeg yss)

/-- The key of a guest before its words are renamed. -/
def Guest.rawKey (g : Guest) : Option (AState × List (List (Inst (Prog 64 × Nat))) × Key) :=
  if g.elf.imageOk then
    match expandBy g.elf g.pub (AState.init g.elf) 0 g.plan with
    | some (Af, yss) => if Af.exits g.elf g.pub then (rvKeyC g.elf Af yss).map fun K => (Af, yss, K) else none
    | none => none
  else none

/-- **The key of a guest**: the key of its plan's expansion, squashed. -/
def Guest.key (g : Guest) : Option Key :=
  g.rawKey.bind fun r =>
    let m := mergeConsts r.2.2
    squash emptyArx (fun i => m.1.getD i 0) m.2 r.2.2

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

/-- **A witness of a guest's key proves its run**, for every node whose provers enforce the lifted
programs' relations (`hR`), the port's contract (`hM`) and the empty program's (`hE`). -/
theorem Guest.key_halts {R : Rels} (hR : ArxRel R) (hM : ∀ e, MemRel R e) (hE : ArxEmpty R) (g : Guest) {K : Key}
    (h : g.key = some K) {io : List Word} (hp : K.proves R io) : g.Halts := by
  obtain ⟨⟨Af, yss, K₀⟩, hraw, hsq⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w, hs⟩ := squash_refines (R := R) (fun b hb => by
    simp only [emptyArx, Bool.and_eq_true, beq_iff_eq] at hb
    rw [hb.1, hb.2]; exact hE) hsq io hp
  unfold Guest.rawKey at hraw
  split at hraw
  · rename_i he
    split at hraw
    · rename_i Af' yss' hx
      split at hraw
      · rename_i hex
        obtain ⟨K₁, hK, heq⟩ := Option.map_eq_some_iff.1 hraw
        cases heq
        let lib : Nat → Option Tmpl := fun i => (((segTmpls yss).map arxLib)[i]?).getD none
        have hK' : rvKey g.elf lib (Af, bySeg yss) = some K₀ := by
          unfold rvKeyC at hK
          split at hK
          · rename_i hac
            rw [rvKey_planKey _ _ (List.isEmpty_iff.1 hac), ← planKeyC_eq]; exact hK
          · exact hK
        have hio : io = [] := by
          have h1 := hs.1.1
          rw [rvKey_pub hK'] at h1
          exact List.eq_nil_of_length_eq_zero h1
        subst hio
        obtain ⟨hok, hport⟩ := rvKey_sat (hM g.elf) hK' hs
        have ht := bySeg_get (PlanFile.expandBy_tmpl _ _ _ _ _ hx)
        refine tier_run he (segTier he g.pub hR) (expandBy_expand he g.pub hR _ _ _ _ _ hx) hex _ ?_ hport
        intro k hk
        have hl : (bySeg yss).length = yss.flatten.length := by rw [← ht, List.length_map]
        obtain ⟨⟨tm, htm, hrel⟩, hpin⟩ := hok k (by omega)
        have hget : yss.flatten[k] = ((bySeg yss)[k]'(by omega)).map
            fun i => (segTmpls yss).getD i (⟨0, [], []⟩, 0) := by
          simp only [← ht, List.getElem_map]
        rw [hget]
        refine ⟨⟨tm, ?_, hrel⟩, hpin⟩
        simp only [lib, Array.getElem?_map] at htm
        simp only [Inst.map, Array.getD_eq_getD_getElem?]
        cases hq : (segTmpls yss)[((bySeg yss)[k]'(by omega)).tmpl]? with
        | none => rw [hq] at htm; cases htm
        | some t => rw [hq] at htm; simpa using htm
      · cases hraw
    · cases hraw
  · cases hraw

/-- **A guest's key at the node of `rvNode`**: a witness of the key proves the run, with nothing assumed
of the node's relations. -/
theorem Guest.key_halts_node {F : Dsig.BinField.ChallengeField} {node : Nat → F.E} (hn : Nodes F node) (g : Guest) {K : Key}
    (h : g.key = some K) {io : List Word} (hp : K.proves (rvNode F node) io) : g.Halts :=
  g.key_halts (rvNode_arxRel F node) (fun e => memRel_of_accepted hn (rvNode_memAccepted F node e))
    (rvNode_arxComplete F node ⟨0, [], []⟩ (by decide) [] [] rfl) h hp

/-- **The RISC-V guest's recomputed key** (`SlabKey.Canon`): its code is the ELF, the public output
and the plan; its statement is that the guest halts with code `0` having written that output. -/
def rvCanon {R : Rels} (hR : ArxRel R) {F : Dsig.BinField.ChallengeField} {node : Nat → F.E} (hn : Nodes F node)
    (hM : ∀ e, MemAccepted F node R e) (hE : ArxEmpty R) : Canon R Guest where
  spec := fun g _ => g.Halts
  key := Guest.key
  sound := fun g _ h _ hp => g.key_halts hR (fun e => memRel_of_accepted hn (hM e)) hE h hp

/-- **What a proof checked against a guest's registered digest establishes.** The node derived the
key once (`hreg`: `id` is the digest of `rvCanon`'s key of the guest); a proof accepted under `id`
then gives the conclusion of `whole_received`, or the key digest collided, or `Bad`. The check of
the proof reads no ELF and no plan. Who discharges the hypotheses: `hreg` is `rv-key`'s run and the
node's record of it; `proved` is the soundness of the slab-circuit verifier for the key it loaded,
whose bytes have the digest `id`; `hR`, `hM`, `hE` are the provers the node runs under the names
`arx` and `rvmem`. -/
theorem registered_received {R : Rels} (hR : ArxRel R) {F : Dsig.BinField.ChallengeField} {node : Nat → F.E}
    (hn : Nodes F node) (hM : ∀ e, MemAccepted F node R e) (hE : ArxEmpty R)
    {Hk : Key → Digest50} {g : Guest} {id : Digest50} (hreg : Recomputed (rvCanon hR hn hM hE) Hk g id)
    {Bad : Prop} {io : List Word} {k : Key} (proved : Bad ∨ (Hk k = id ∧ k.proves R io)) :
    Bad ∨ Dsig.CollisionIn Hk (k :: g.key.toList) ∨ g.Halts := by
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

/-- The definitions that give the witness of a guest's key, in order: the constants, then every
instance's outputs in the plan's order. Checked by the prover, no part of the key. -/
def witnessDefs (K : Key) (yss : List (List (Inst (Prog 64 × Nat)))) : List Dsig.Compiler.SlabCall.Def := Id.run do
  let mut ds : Array Dsig.Compiler.SlabCall.Def := #[]
  for (r, i) in K.base.andRows.zipIdx do
    if let some (x, _) := fixedOf r then ds := ds.push (.row x i)
  -- each block's instances in order, as (family, instance)
  let blocks := (K.calls.map fun b => (b.params, (b.families.zipIdx.flatMap fun (f, i) =>
    (List.range f.count).map fun r => (i, r)).toArray)).toArray
  let mut next : Array Nat := Array.replicate blocks.size 0
  for xs in yss do
    let some x := xs.head? | continue
    let bytes := (arxCo 64 x.tmpl.1).params
    let some b := blocks.findIdx? (·.1 == bytes) | continue
    for _ in xs do
      let (f, r) := blocks[b]!.2[next[b]!]!
      ds := ds.push (.call b f r)
      next := next.modify b (· + 1)
  return ds.toList

#assert_std_axioms squash_refines bySeg_get Guest.key_halts Guest.key_halts_node rvCanon registered_received

end RvLift.Arx

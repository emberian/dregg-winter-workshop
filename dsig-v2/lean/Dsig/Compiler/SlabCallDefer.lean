import Dsig.Compiler.SlabCallArx

/-!
# `Dsig.Compiler.SlabCallDefer` — call instances proved once, outside the circuits that make them

A circuit's call block (`SlabCall.CallBlock`) is normally proved inside the circuit's own proof:
its coprocessor runs on a segment of the same table, wired to the circuit's port words. Here a
call block is **deferred**: the main proof commits only the port words, and a separate proof of
the coprocessor alone (for `arx`, one `dsig_slab::arx::ArxCo` over a segment of its own) commits
a **table** of instances. Several circuits (the steps of a block) defer into one table, each
reading a consecutive range of its entries, so the coprocessor is proved once for all of them.

What binds a deferred block to the table is an **ordered equality of words**: the `k`-th instance
of the block (families in order, instances in order: `CallBlock.ports`) has the input and output
words of entry `first + k`, up to a projection the coprocessor's relation does not see (for `arx`
the low `width` bits, which is what the Rust wiring links). It is not a multiset relation, and no
digest of the table is compared: the receiver holds one commitment root for the table and one per
main proof, and the link is a list of evaluation claims on both at points drawn after both are
committed (`dsig_slab::deferred`). The table's claims from every step are linear claims on one
committed table, batched into its single opening (`Dsig.Spine.ClaimBatch.claim_batch_sound`).

* `linked_sat`: a deferred block linked into a table whose every entry is in its coprocessor's
  relation is satisfied.
* `deferred_sat`: a circuit whose main proof gives `base.Sat` and the kept blocks, and whose
  deferred blocks are linked into consecutive ranges of such a table, is satisfied: every theorem
  `c.Sat pubIo w → Spec pubIo` about the circuit applies unchanged.
* `block_sat`: the same for every circuit of a block sharing one table.
* `sat_of_calls`: the general form `dsig_slab::deferred` discharges: every call block is either
  proved in the main proof or linked into a satisfied table of its own coprocessor (one table per
  program: the bank step's BLAKE3 and SHA-256 blocks go to two tables), in any order of blocks.
* `arx_tableSat`: a table of `ArxCo` slots in `Arx.Rel` is a table of `arxCo width prog`.
-/

namespace Dsig.Compiler.SlabCall

set_option autoImplicit false

/-! ## Tables and links -/

/-- The port words of a block's instances in order: families in order, instances `r < count` in
order. Entry `k` of the block's range in a table is instance `k` of this list. -/
def CallBlock.ports (b : CallBlock) : List (List Nat × List Nat) := expandAll b.families

/-- A table of one coprocessor's instances: per entry, the input words and the output words its
own proof commits. -/
abbrev Table := List (List (BitVec 64) × List (BitVec 64))

/-- Every entry of the table is in the coprocessor's relation. Discharged by the table's own
proof (for `arx`, `arx_tableSat` from `ArxCo`'s statement). -/
def TableSat (co : Coprocessor) (T : Table) : Prop := ∀ e ∈ T, co.Rel e.1 e.2

/-- The coprocessor's relation does not see what `proj` removes from a word. -/
def RelProj (co : Coprocessor) (proj : BitVec 64 → BitVec 64) : Prop :=
  ∀ i o, co.Rel (i.map proj) (o.map proj) → co.Rel i o

/-- **The link**: instance `k` of block `b` has, after `proj`, the words of entry `first + k`.
Discharged by the cross-table evaluation claims of `dsig_slab::deferred`. -/
def Linked (proj : BitVec 64 → BitVec 64) (T : Table) (first : Nat) (b : CallBlock)
    (w : Nat → BitVec 64) : Prop :=
  ∀ k p, b.ports[k]? = some p → T[first + k]? = some ((p.1.map w).map proj, (p.2.map w).map proj)

/-- Blocks `bs` linked into consecutive ranges of `T` from `first`. -/
def LinkedAll (proj : BitVec 64 → BitVec 64) (T : Table) : Nat → List CallBlock →
    (Nat → BitVec 64) → Prop
  | _, [], _ => True
  | first, b :: bs, w => Linked proj T first b w ∧ LinkedAll proj T (first + b.ports.length) bs w

theorem mem_ports {b : CallBlock} {f : Family} (hf : f ∈ b.families) {r : Nat} (hr : r < f.count) :
    (f.inWords r, f.outWords r) ∈ b.ports := by
  unfold CallBlock.ports expandAll Family.expand
  exact List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩

/-- **A deferred block linked into a satisfied table is satisfied.** -/
theorem linked_sat (co : Coprocessor) (proj : BitVec 64 → BitVec 64) (hproj : RelProj co proj)
    (T : Table) (hT : TableSat co T) (b : CallBlock) (hb : b.co = co) (first : Nat)
    (w : Nat → BitVec 64) (hL : Linked proj T first b w) : b.Sat w := by
  intro f hf r hr
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (mem_ports hf hr)
  have he := hL k _ hk
  have hmem : ((((f.inWords r).map w).map proj, ((f.outWords r).map w).map proj)) ∈ T :=
    List.mem_of_getElem? he
  rw [hb]
  exact hproj _ _ (hT _ hmem)

theorem linkedAll_sat (co : Coprocessor) (proj : BitVec 64 → BitVec 64) (hproj : RelProj co proj)
    (T : Table) (hT : TableSat co T) (w : Nat → BitVec 64) :
    ∀ (bs : List CallBlock) (first : Nat), (∀ b ∈ bs, b.co = co) →
      LinkedAll proj T first bs w → ∀ b ∈ bs, b.Sat w
  | [], _, _, _ => by simp
  | b :: bs, first, hco, hL => by
    intro b' hb'
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact linked_sat co proj hproj T hT b' (hco b' (List.mem_cons_self ..)) first w hL.1
    · exact linkedAll_sat co proj hproj T hT w bs (first + b.ports.length)
        (fun x hx => hco x (List.mem_cons_of_mem _ hx)) hL.2 b' hb'

/-- **A circuit with deferred call blocks.** Its calls are `kept ++ deferred`. The main proof
gives `base.Sat` and every kept block (its coprocessors, as without deferral); the link gives
`LinkedAll`; the table's proof gives `TableSat`. Then the circuit is satisfied, so every theorem
about it holds of the deferred proof. -/
theorem deferred_sat (c : Circuit) (kept deferred : List CallBlock) (hc : c.calls = kept ++ deferred)
    (co : Coprocessor) (hco : ∀ b ∈ deferred, b.co = co) (proj : BitVec 64 → BitVec 64)
    (hproj : RelProj co proj) (T : Table) (hT : TableSat co T) (first : Nat)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (hbase : c.base.Sat pubIo w) (hkept : ∀ b ∈ kept, b.Sat w)
    (hL : LinkedAll proj T first deferred w) : c.Sat pubIo w := by
  refine ⟨hbase, fun b hb => ?_⟩
  rw [hc] at hb
  rcases List.mem_append.1 hb with hb | hb
  · exact hkept b hb
  · exact linkedAll_sat co proj hproj T hT w deferred first hco hL b hb

/-- One step of a block: a circuit, the split of its calls, its public words and witness. -/
structure DeferStep where
  circuit : Circuit
  kept : List CallBlock
  deferred : List CallBlock
  pubIo : List (BitVec 64)
  w : Nat → BitVec 64

/-- The instances the step defers. -/
def DeferStep.instances (s : DeferStep) : Nat := (s.deferred.map fun b => b.ports.length).sum

/-- The main proofs' part of a block: step `s` reads its range from `first`, and the next step's
range follows it. -/
def MainAll (co : Coprocessor) (proj : BitVec 64 → BitVec 64) (T : Table) : Nat → List DeferStep → Prop
  | _, [] => True
  | first, s :: ss =>
    (s.circuit.calls = s.kept ++ s.deferred ∧ (∀ b ∈ s.deferred, b.co = co) ∧
      s.circuit.base.Sat s.pubIo s.w ∧ (∀ b ∈ s.kept, b.Sat s.w) ∧
      LinkedAll proj T first s.deferred s.w) ∧
    MainAll co proj T (first + s.instances) ss

/-- **A block of circuits sharing one table.** Every step's main proof and link, and one proof of
the table, give every step's circuit satisfied. -/
theorem block_sat (co : Coprocessor) (proj : BitVec 64 → BitVec 64) (hproj : RelProj co proj)
    (T : Table) (hT : TableSat co T) :
    ∀ (ss : List DeferStep) (first : Nat), MainAll co proj T first ss →
      ∀ s ∈ ss, s.circuit.Sat s.pubIo s.w
  | [], _, _ => by simp
  | s :: ss, first, ⟨⟨hc, hco, hb, hk, hL⟩, hrest⟩ => by
    intro s' hs'
    rcases List.mem_cons.1 hs' with rfl | hs'
    · exact deferred_sat s'.circuit s'.kept s'.deferred hc co hco proj hproj T hT first s'.pubIo s'.w
        hb hk hL
    · exact block_sat co proj hproj T hT ss (first + s.instances) hrest s' hs'

/-! ## Any number of tables, blocks in any order -/

/-- What discharges one call block: the main proof, or a link into a table of its own
coprocessor whose entries are all in its relation. -/
def BlockOk (w : Nat → BitVec 64) (b : CallBlock) : Prop :=
  b.Sat w ∨ ∃ (proj : BitVec 64 → BitVec 64) (T : Table) (first : Nat),
    RelProj b.co proj ∧ TableSat b.co T ∧ Linked proj T first b w

/-- **A circuit is satisfied when its base is and every call block is either proved in the main
proof or linked into a satisfied table of its coprocessor.** The main proof discharges `base.Sat`
and the kept blocks; the link (`dsig_slab::deferred`) `Linked`; each table's proof `TableSat`
(`arx_tableSat` for `ArxCo`); `RelProj` is a property of the coprocessor (`arx_relProj`). -/
theorem sat_of_calls (c : Circuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (hbase : c.base.Sat pubIo w) (hcalls : ∀ b ∈ c.calls, BlockOk w b) : c.Sat pubIo w := by
  refine ⟨hbase, fun b hb => ?_⟩
  rcases hcalls b hb with h | ⟨proj, T, first, hproj, hT, hL⟩
  · exact h
  · exact linked_sat b.co proj hproj T hT b rfl first w hL

/-! ## The `arx` table -/

/-- The low `width` bits of a word, as a word. -/
def lowWord (width : Nat) (x : BitVec 64) : BitVec 64 := (x.setWidth width).setWidth 64

theorem setWidth_lowWord {width : Nat} (hw : width ≤ 64) (x : BitVec 64) :
    (lowWord width x).setWidth width = x.setWidth width := by
  unfold lowWord
  rw [BitVec.setWidth_setWidth_of_le _ hw, BitVec.setWidth_eq]

/-- `arxCo` reads only the low `width` bits of its words. -/
theorem arx_relProj (width : Nat) (hw : width ≤ 64) (prog : Arx.Prog width) :
    RelProj (arxCo width prog) (lowWord width) := by
  intro i o h
  have e : ∀ l : List (BitVec 64), (l.map (lowWord width)).map (·.setWidth width) = l.map (·.setWidth width) :=
    fun l => by simp [List.map_map, Function.comp_def, setWidth_lowWord hw]
  show o.map (·.setWidth width) = prog.eval (i.map (·.setWidth width))
  have h' : (o.map (lowWord width)).map (·.setWidth width) =
      prog.eval ((i.map (lowWord width)).map (·.setWidth width)) := h
  rwa [e, e] at h'

/-- **A table of `ArxCo` slots is a table of `arxCo width prog`.** Each entry is a slot's input and
output words; `ArxCo` proves that every slot, with its advice words, is in `Arx.Rel prog`, and
`Arx.rel_sound` makes its outputs `prog.eval` of its inputs. -/
theorem arx_tableSat (width : Nat) (prog : Arx.Prog width) (T : Table)
    (h : ∀ e ∈ T, ∃ adv, Arx.Rel prog (e.1.map (·.setWidth width)) adv (e.2.map (·.setWidth width))) :
    TableSat (arxCo width prog) T := by
  intro e he
  obtain ⟨adv, hr⟩ := h e he
  exact Arx.rel_sound prog _ adv _ hr


/-- Compare one projected instance at a time, refusing missing entries as well as
wrong words or arities. The same table can hold other steps before and after this range. -/
def checkLink (proj : BitVec 64 → BitVec 64) (T : Table) (first : Nat) (b : CallBlock)
    (w : Nat → BitVec 64) : Bool :=
  (List.range b.ports.length).all fun k =>
    match b.ports[k]? with
    | none => false
    | some p => T[first + k]? == some ((p.1.map w).map proj, (p.2.map w).map proj)

theorem checkLink_sound {proj : BitVec 64 → BitVec 64} {T : Table} {first : Nat}
    {b : CallBlock} {w : Nat → BitVec 64} (h : checkLink proj T first b w = true) :
    Linked proj T first b w := by
  intro k p hp
  have hk := (List.getElem?_eq_some_iff.mp hp).1
  have he := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simpa only [hp, beq_iff_eq] using he

/-- The ARX proof supplies the table relation, while the measured word width
determines the projection used on both sides of the link. -/
theorem checked_arx_block {width : Nat} (hw : width ≤ 64) (prog : Arx.Prog width)
    {b : CallBlock} (hb : b.co = arxCo width prog) (T : Table)
    (hT : ∀ e ∈ T, ∃ adv, Arx.Rel prog (e.1.map (·.setWidth width)) adv (e.2.map (·.setWidth width)))
    {first : Nat} {w : Nat → BitVec 64} (h : checkLink (lowWord width) T first b w = true) :
    BlockOk w b := by
  refine .inr ⟨lowWord width, T, first, ?_, ?_, checkLink_sound h⟩
  · rw [hb]; exact arx_relProj width hw prog
  · rw [hb]; exact arx_tableSat width prog T hT

/-- Mixed main proof and deferred ARX calls. Each deferred block has its own
offset. The same slot proof may serve multiple blocks. -/
theorem sat_of_checked_arx (c : Circuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (hbase : c.base.Sat pubIo w) {width : Nat} (hw : width ≤ 64) (prog : Arx.Prog width)
    (T : Table)
    (hT : ∀ e ∈ T, ∃ adv, Arx.Rel prog (e.1.map (·.setWidth width)) adv (e.2.map (·.setWidth width)))
    (calls : ∀ b ∈ c.calls, b.Sat w ∨
      (b.co = arxCo width prog ∧ ∃ first, checkLink (lowWord width) T first b w = true)) :
    c.Sat pubIo w := by
  apply sat_of_calls c pubIo w hbase
  intro b hb
  rcases calls b hb with h | ⟨hco, _, h⟩
  · exact .inl h
  · exact checked_arx_block hw prog hco T hT h

end Dsig.Compiler.SlabCall

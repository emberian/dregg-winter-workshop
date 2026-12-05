import Dsig.Emit.MlDsa.Tables
import Dsig.Emit.MlDsa.KeccakF

/-! # The parts of the ML-DSA-65 descriptors that their soundness proofs share

`mlDsa65Descriptor`, `mlDsa65DescriptorK` and `mlDsa65ResidueDescriptor` contain the same sponge,
hint and SampleInBall tables, and the last two the same Keccak-f tables. The proofs about those
tables are stated once, about two small descriptors that hold only them:

* `mlDsa65SharedPart` (`DS`): `h`, `kin`, `kout`, `st`, `sp`, `sb`, their gates, and the pulls
  among them (all pulls of `mlDsa65Descriptor` but those into the row machine `m`);
* `mlDsa65KeccakPart` (`DK`): `kin`, `kout`, `kf`, `kpin`, `kpout`, the Keccak-f gates and buses.

`SubDescriptor d' d` says each constraint of `d'` is one of `d` and reads the same tables there,
so `Sat d` implies `Sat d'` on the same assignment (`SubDescriptor.sat`). `sharedPart_of_base`
and `keccakPart_of_K` instantiate it for the two existing descriptors; the residue descriptor's
instances are in `Dsig.Emit.MlDsa65ResidueSound`.
-/
namespace Dsig.Emit.MlDsa

open Dsig.Piop Dsig.Ir Dsig.Ir.IntReflect

set_option autoImplicit false

/-! ## Parts of a descriptor -/

/-- `d'` is a part of `d`: each gate, pull, bus and range bound of `d'` is one of `d`, and every
    table it reads is found in `d'` as it is in `d`. -/
structure SubDescriptor (d' d : CanonicalDescriptor) : Prop where
  gates : ∀ g ∈ d'.polyGates, g ∈ d.polyGates ∧ findTable d' g.table = findTable d g.table
  pulls : ∀ p ∈ d'.logupPulls, p ∈ d.logupPulls ∧
    (∀ s ∈ p.sources, findTable d' s.table = findTable d s.table) ∧
    findTable d' p.target = findTable d p.target
  buses : ∀ b ∈ d'.linmemBuses, b ∈ d.linmemBuses ∧
    ∀ tm ∈ b.terms, findTable d' tm.table = findTable d tm.table
  bounds : ∀ bb ∈ d'.beforeBounds, bb ∈ d.beforeBounds ∧
    findTable d' bb.table = findTable d bb.table ∧ findTable d' bb.rangeTable = findTable d bb.rangeTable

section
variable {d d' : CanonicalDescriptor} {pub w : TableAssignment}

theorem polyGateSat_of_find {g : EmitPolyGate} (h : findTable d' g.table = findTable d g.table) :
    polyGateSat d' pub w g = polyGateSat d pub w g := by
  unfold polyGateSat; unfold findTable at h; rw [h]; rfl

theorem linmemTermCollect_of_find {tm : EmitLinMemTerm} (h : findTable d' tm.table = findTable d tm.table) :
    linmemTermCollect d' pub w tm = linmemTermCollect d pub w tm := by
  unfold linmemTermCollect; unfold findTable at h; rw [h]; rfl

theorem collectLinMemOp_of_find (op : String) : ∀ ts : List EmitLinMemTerm,
    (∀ tm ∈ ts, findTable d' tm.table = findTable d tm.table) →
    collectLinMemOp d' pub w op ts = collectLinMemOp d pub w op ts
  | [], _ => rfl
  | tm :: ts, h => by
    simp only [collectLinMemOp, linmemTermCollect_of_find (h tm List.mem_cons_self),
      collectLinMemOp_of_find op ts (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem linmemBusSat_of_find {b : EmitLinMemBus}
    (h : ∀ tm ∈ b.terms, findTable d' tm.table = findTable d tm.table) :
    linmemBusSat d' pub w b = linmemBusSat d pub w b := by
  unfold linmemBusSat
  rw [collectLinMemOp_of_find "push" b.terms h, collectLinMemOp_of_find "pop" b.terms h]

theorem beforeBoundSat_of_find {bb : EmitBeforeBound} (h1 : findTable d' bb.table = findTable d bb.table)
    (h2 : findTable d' bb.rangeTable = findTable d bb.rangeTable) :
    beforeBoundSat d' pub w bb = beforeBoundSat d pub w bb := by
  unfold beforeBoundSat; unfold findTable at h1 h2; rw [h1, h2]; rfl

/-- **A part of a satisfied descriptor is satisfied**, by the same assignment. -/
theorem SubDescriptor.sat (hsub : SubDescriptor d' d) (hs : Sat d pub w) : Sat d' pub w := by
  refine ⟨fun g hg => ?_, fun p hp => ?_, fun b hb => ?_, fun bb hbb => ?_⟩
  · obtain ⟨hm, hf⟩ := hsub.gates g hg
    rw [polyGateSat_of_find hf]; exact hs.1 g hm
  · obtain ⟨hm, hsrc, htgt⟩ := hsub.pulls p hp
    rw [logupPullSat_congr_tables hsrc htgt]; exact hs.2.1 p hm
  · obtain ⟨hm, hf⟩ := hsub.buses b hb
    rw [linmemBusSat_of_find hf]; exact hs.2.2.1 b hm
  · obtain ⟨hm, h1, h2⟩ := hsub.bounds bb hbb
    rw [beforeBoundSat_of_find h1 h2]; exact hs.2.2.2 bb hm

/-- A part found by name: the constraints of `d'` read only the tables named in `ns`, which `d`
    finds as `d'` does. -/
theorem SubDescriptor.of_names (ns : List String)
    (hfind : ∀ s ∈ ns, findTable d' s = findTable d s)
    (hg : ∀ g ∈ d'.polyGates, g ∈ d.polyGates) (hgn : (d'.polyGates.all fun g => ns.contains g.table) = true)
    (hp : ∀ p ∈ d'.logupPulls, p ∈ d.logupPulls)
    (hpn : (d'.logupPulls.all fun p => ns.contains p.target &&
      p.sources.all fun s => ns.contains s.table) = true)
    (hb : ∀ b ∈ d'.linmemBuses, b ∈ d.linmemBuses)
    (hbn : (d'.linmemBuses.all fun b => b.terms.all fun tm => ns.contains tm.table) = true)
    (hbb : d'.beforeBounds = []) : SubDescriptor d' d where
  gates g hm := ⟨hg g hm, hfind _ (List.elem_iff.mp (List.all_eq_true.mp hgn g hm))⟩
  pulls p hm := by
    have h := List.all_eq_true.mp hpn p hm
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨hp p hm, fun s hs => hfind _ (List.elem_iff.mp (h.2 s hs)), hfind _ (List.elem_iff.mp h.1)⟩
  buses b hm := by
    have h := List.all_eq_true.mp hbn b hm
    rw [List.all_eq_true] at h
    exact ⟨hb b hm, fun tm htm => hfind _ (List.elem_iff.mp (h tm htm))⟩
  bounds bb hm := by rw [hbb] at hm; cases hm

end

/-- `rowZ` reads only the assignment; the descriptor only fixes the assignment's type. -/
theorem rowZ_desc (d d' : CanonicalDescriptor) (pub w : TableAssignment) (t : EmitTable) (r : Nat)
    (c : String) : rowZ (d := d) pub w t r c = rowZ (d := d') pub w t r c := rfl

/-! ## The shared tables -/

/-- The tables of ML-DSA-65 verification other than the row machine `m`, the NTTs and the eval
    checks: the hint, sponge and SampleInBall tables, their gates, and the pulls among them. -/
def mlDsa65SharedPart : CanonicalDescriptor :=
  { tables := [hTable, kinTable, koutTable, stTable, spTable, sbTable]
    polyGates := hGates ++ kGates ++ stGates ++ spGates ++ sbGates
    logupPulls := hPulls.tail ++ kPulls ++ stPulls ++ spPulls ++ sbPulls.take 2
    linmemBuses := []
    beforeBounds := []
    keccakCalls := [] }

abbrev DS : CanonicalDescriptor := mlDsa65SharedPart

def sharedNames : List String := ["h", "kin", "kout", "st", "sp", "sb"]

set_option maxRecDepth 100000 in
theorem sharedPart_gate_tables : (DS.polyGates.all fun g => sharedNames.contains g.table) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sharedPart_pull_tables : (DS.logupPulls.all fun p => sharedNames.contains p.target &&
    p.sources.all fun s => sharedNames.contains s.table) = true := by
  decide +kernel

/-- The pulls of `mlDsa65Descriptor` that `DS` leaves out are those into `m`. -/
theorem hPulls_tail_mem {p : EmitLogUpPull} (h : p ∈ hPulls.tail) : p ∈ hPulls := List.mem_of_mem_tail h
theorem sbPulls_take_mem {p : EmitLogUpPull} (h : p ∈ sbPulls.take 2) : p ∈ sbPulls := List.mem_of_mem_take h

/-- `DS` is a part of `mlDsa65Descriptor`. -/
theorem sharedPart_sub_base : SubDescriptor DS mlDsa65Descriptor :=
  SubDescriptor.of_names sharedNames
    (fun s hs => by
      simp only [sharedNames, List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun g hg => by
      simp only [DS, mlDsa65SharedPart, List.mem_append] at hg
      show g ∈ memGates ++ hGates ++ kGates ++ stGates ++ spGates ++ sbGates
      simp only [List.mem_append]
      rcases hg with (((h | h) | h) | h) | h <;> simp only [h, true_or, or_true])
    sharedPart_gate_tables
    (fun p hp => by
      simp only [DS, mlDsa65SharedPart, List.mem_append] at hp
      show p ∈ memPulls ++ hPulls ++ kPulls ++ stPulls ++ spPulls ++ sbPulls
      simp only [List.mem_append]
      rcases hp with (((h | h) | h) | h) | h
      · simp only [hPulls_tail_mem h, true_or, or_true]
      · simp only [h, true_or, or_true]
      · simp only [h, true_or, or_true]
      · simp only [h, true_or, or_true]
      · simp only [sbPulls_take_mem h, or_true])
    sharedPart_pull_tables (fun _ hb => by cases hb) rfl rfl

theorem sharedPart_of_base {pub w : TableAssignment} (h : Sat mlDsa65Descriptor pub w) : Sat DS pub w :=
  sharedPart_sub_base.sat h

/-! ## The Keccak-f tables -/

/-- The Keccak-f tables of `mlDsa65DescriptorK` and `mlDsa65ResidueDescriptor` with the sponge
    tables they read: the Keccak-f gates and buses. -/
def mlDsa65KeccakPart : CanonicalDescriptor :=
  { tables := [kinTable, koutTable, kfTable, kpinTable, kpoutTable]
    polyGates := kfGates
    logupPulls := []
    linmemBuses := kfBuses
    beforeBounds := []
    keccakCalls := [] }

abbrev DK : CanonicalDescriptor := mlDsa65KeccakPart

def keccakNames : List String := ["kin", "kout", "kf", "kpin", "kpout"]

set_option maxRecDepth 100000 in
theorem keccakPart_gate_tables : (DK.polyGates.all fun g => keccakNames.contains g.table) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem keccakPart_bus_tables :
    (DK.linmemBuses.all fun b => b.terms.all fun tm => keccakNames.contains tm.table) = true := by
  decide +kernel

/-- `DK` is a part of `mlDsa65DescriptorK`. -/
theorem keccakPart_sub_K : SubDescriptor DK mlDsa65DescriptorK :=
  SubDescriptor.of_names keccakNames
    (fun s hs => by
      simp only [keccakNames, List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun _ hg => List.mem_append_right _ hg) keccakPart_gate_tables
    (fun _ hp => by cases hp) rfl
    (fun _ hb => List.mem_append_right _ hb) keccakPart_bus_tables rfl

theorem keccakPart_of_K {pub w : TableAssignment} (h : Sat mlDsa65DescriptorK pub w) : Sat DK pub w :=
  keccakPart_sub_K.sat h

end Dsig.Emit.MlDsa

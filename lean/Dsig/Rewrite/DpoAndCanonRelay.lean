import Dsig.Piop.Ir
import Dsig.Tooth

/-! Monic hypergraph rule spans and modular register traces. -/
namespace Dsig.Rewrite

attribute [local instance high] instBEqOfDecidableEq

/-- Ports are ordered and may repeat. Parallel edges are separate occurrences.
Vertices are explicit so that isolated vertices participate in gluing. -/
structure Edge where
  label : Nat
  ports : List Nat
  deriving DecidableEq, Repr

structure Graph where
  vertices : List Nat
  edges : List Edge
  deriving DecidableEq, Repr

def Edge.rename (σ : Nat → Nat) (e : Edge) : Edge := ⟨e.label, e.ports.map σ⟩

/-- A span of inclusions K → L, K → R in disjoint-parts form. The shared edges
of K can only touch vertices of K. -/
structure Rule where
  keep : Graph
  cut : Graph
  paste : Graph
  deriving Repr

def Rule.names (r : Rule) := r.keep.vertices ++ r.cut.vertices ++ r.paste.vertices

private def incident (vertices : List Nat) (edges : List Edge) : Bool :=
  edges.all fun e => e.ports.all (fun v => decide (v ∈ vertices))

def Graph.wf (g : Graph) : Bool := decide g.vertices.Nodup && incident g.vertices g.edges

def Rule.wf (r : Rule) : Bool :=
  decide r.names.Nodup && incident r.keep.vertices r.keep.edges &&
  incident (r.keep.vertices ++ r.cut.vertices) r.cut.edges &&
  incident (r.keep.vertices ++ r.paste.vertices) r.paste.edges

private theorem bagEq_sound {α : Type} [DecidableEq α] {xs ys : List α}
    (h : xs.isPerm ys = true) : ys.Perm xs := by
  induction xs generalizing ys with
  | nil => rw [List.isEmpty_iff.mp h]
  | cons x xs ih =>
    obtain ⟨hm, ht⟩ := Bool.and_eq_true_iff.mp h
    exact (Dsig.Piop.perm_cons_erase_of_mem (List.contains_iff_mem.mp hm)).trans ((ih ht).cons x)

/-- The frame holds the external vertices and the edges outside the matched
subgraph. Its edges may attach to interface vertices. -/
def Graph.join (a b : Graph) : Graph := ⟨a.vertices ++ b.vertices, a.edges ++ b.edges⟩

def Graph.rename (g : Graph) (σ : Nat → Nat) : Graph :=
  ⟨g.vertices.map σ, g.edges.map (Edge.rename σ)⟩

def glue (frame keep part : Graph) (σ : Nat → Nat) : Graph :=
  frame.join ((keep.rename σ).join (part.rename σ))

private def graphBagEq (a b : Graph) :=
  a.vertices.isPerm b.vertices && a.edges.isPerm b.edges

def Graph.Equivalent (a b : Graph) :=
  a.vertices.Perm b.vertices ∧ a.edges.Perm b.edges

private theorem graphBag_sound (h : graphBagEq a b = true) : b.Equivalent a := by
  obtain ⟨hv, he⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨bagEq_sound hv, bagEq_sound he⟩

private def injectiveOn (vs : List Nat) (σ : Nat → Nat) : Bool :=
  vs.all fun u => vs.all fun v => decide (σ u = σ v → u = v)

private def danglingOK (r : Rule) (frame : Graph) (σ : Nat → Nat) : Bool :=
  r.cut.vertices.all fun v => frame.edges.all fun e => decide (σ v ∉ e.ports)

private def freshOK (r : Rule) (g : Graph) (σ : Nat → Nat) : Bool :=
  r.paste.vertices.all fun v => decide (σ v ∉ g.vertices)

def checkDpoStep (r : Rule) (g h frame : Graph) (σ : Nat → Nat) : Bool :=
  r.wf && g.wf && h.wf && injectiveOn r.names σ &&
  graphBagEq (glue frame r.keep r.cut σ) g && graphBagEq (glue frame r.keep r.paste σ) h &&
  danglingOK r frame σ && freshOK r g σ

/-- An operational double pushout up to permutation of occurrences. The
intermediate graph retains the frame and the image of K. In particular every
edge in that intermediate graph has endpoints there. -/
structure DpoStep (r : Rule) (g h : Graph) : Prop where
  witness : ∃ (frame : Graph) (σ : Nat → Nat),
    r.wf ∧ g.wf ∧ h.wf ∧
    (∀ u ∈ r.names, ∀ v ∈ r.names, σ u = σ v → u = v) ∧
    g.Equivalent (glue frame r.keep r.cut σ) ∧ h.Equivalent (glue frame r.keep r.paste σ) ∧
    (∀ v ∈ r.cut.vertices, ∀ e ∈ frame.edges, σ v ∉ e.ports) ∧
    (∀ v ∈ r.paste.vertices, σ v ∉ g.vertices)

theorem dpoStep_sound (ok : checkDpoStep r g h frame σ = true) : DpoStep r g h := by
  simp only [checkDpoStep, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hr,hg⟩,hh⟩,hi⟩,hl⟩,ht⟩,hd⟩,hf⟩ := ok
  exact ⟨frame, σ, hr, hg, hh, by simpa only [injectiveOn, List.all_eq_true, decide_eq_true_eq] using hi,
    graphBag_sound hl, graphBag_sound ht,
    by simpa only [danglingOK, List.all_eq_true, decide_eq_true_eq] using hd,
    by simpa only [freshOK, List.all_eq_true, decide_eq_true_eq] using hf⟩

/-! ### The two pushout squares

A morphism assigns images to every vertex and edge occurrence. Its edge image
list preserves multiplicity, labels and port order. The target can have any
vertex and edge types, including empty types. Partial maps on ambient names
represent functions on a finite vertex support up to equality on that support. -/

abbrev Signature (V : Type) := Nat × List V

private def portsAt (f : Nat → Option V) (e : Edge) : Signature (Option V) :=
  (e.label,e.ports.map f)

structure Morphism {V E : Type} (target : E → Signature V) (g : Graph) where
  vertex : Nat → Option V
  total : ∀ v ∈ g.vertices, (vertex v).isSome = true
  edges : List E
  incidence : edges.map (fun e => ((target e).1,(target e).2.map some)) = g.edges.map (portsAt vertex)

private theorem Morphism.edge_count (h : Morphism sig g) : h.edges.length = g.edges.length := by
  simpa only [List.length_map] using congrArg List.length h.incidence

def Agree (vs : List Nat) (f g : Nat → Option V) := ∀ v ∈ vs, f v = g v

/-- The two restrictions specify the morphisms along the canonical inclusion
maps. The common edge segment is taken once in the glued presentation. -/
def Extends {sig : E → Signature V} (frame k part : Graph)
    (l : Morphism sig (frame.join k)) (r : Morphism sig (k.join part))
    (u : Morphism sig (frame.join (k.join part))) : Prop :=
  Agree (frame.join k).vertices u.vertex l.vertex ∧
  Agree (k.join part).vertices u.vertex r.vertex ∧
  u.edges.take (frame.join k).edges.length = l.edges ∧
  u.edges.drop frame.edges.length = r.edges

def IsPushout (frame k part : Graph) : Prop :=
  ∀ {V E : Type} (sig : E → Signature V)
    (l : Morphism sig (frame.join k)) (r : Morphism sig (k.join part)),
    Agree k.vertices l.vertex r.vertex →
    l.edges.drop frame.edges.length = r.edges.take k.edges.length →
    ∃ u, Extends frame k part l r u ∧
      ∀ other, Extends frame k part l r other →
        Agree (frame.join (k.join part)).vertices other.vertex u.vertex ∧ other.edges = u.edges

private def InScope (vs : List Nat) (es : List Edge) :=
  ∀ e ∈ es, ∀ v ∈ e.ports, v ∈ vs

private theorem scope_of_incident (h : incident vs es = true) : InScope vs es := by
  simpa only [incident, List.all_eq_true, decide_eq_true_eq, InScope] using h

private theorem map_ports_eq (closed : InScope vs es) (agree : Agree vs f g) :
    es.map (portsAt f) = es.map (portsAt g) := by
  apply List.map_congr_left
  intro e he
  exact congrArg (Prod.mk e.label) (List.map_congr_left fun v hv => agree v (closed e he v hv))

private theorem gluing_pushout (frame k part : Graph)
    (nd : (frame.join (k.join part)).vertices.Nodup)
    (cl : InScope (frame.join k).vertices (frame.join k).edges)
    (cr : InScope (k.join part).vertices part.edges) : IsPushout frame k part := by
  rename_i V E
  intro sig l r shared seam
  let vs := (frame.join k).vertices
  let nodes (v : Nat) := if v ∈ vs then l.vertex v else r.vertex v
  have left : Agree vs nodes l.vertex := fun v hv => ite_eq_left hv
  have right : Agree (k.join part).vertices nodes r.vertex := by
    intro v hv
    unfold nodes
    split
    · rename_i hleft
      apply shared
      rcases List.mem_append.mp hv with hk | hp
      · exact hk
      · change (frame.vertices ++ (k.vertices ++ part.vertices)).Nodup at nd
        rw [← List.append_assoc] at nd
        exact False.elim ((List.pairwise_append.mp nd).2.2 v hleft v hp rfl)
    · rfl
  have cover (v : Nat) (hv : v ∈ (frame.join (k.join part)).vertices) :
      v ∈ vs ∨ v ∈ (k.join part).vertices :=
    (List.mem_append.mp hv).imp (fun h => List.mem_append_left _ h) id
  have len := l.edge_count
  change l.edges.length = (frame.edges ++ k.edges).length at len
  rw [List.length_append] at len
  let images := l.edges ++ r.edges.drop k.edges.length
  let u : Morphism sig (frame.join (k.join part)) :=
    { vertex := nodes
      total := by
        intro v hv
        rcases cover v hv with hl | hr
        · rw [left v hl]; exact l.total v hl
        · rw [right v hr]; exact r.total v hr
      edges := images
      incidence := by
        simp only [images, List.map_append, List.map_drop, l.incidence, r.incidence]
        change _ ++ List.drop k.edges.length ((k.edges ++ part.edges).map _) =
          (frame.edges ++ (k.edges ++ part.edges)).map _
        rw [← List.map_drop]
        simp only [List.drop_append, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append]
        calc
          _ = ((frame.join k).edges.map (portsAt nodes)) ++ part.edges.map (portsAt nodes) :=
            congrArg₂_list (map_ports_eq cl left).symm (map_ports_eq cr right).symm
          _ = _ := by rw [← List.map_append]; simp only [Graph.join, List.append_assoc] }
  have extU : Extends frame k part l r u := by
    refine ⟨left, right, ?_, ?_⟩
    · change images.take (frame.edges ++ k.edges).length = l.edges
      rw [List.length_append, ← len]
      simp [images]
    · change images.drop frame.edges.length = r.edges
      dsimp only [images]
      rw [List.drop_append_of_le_length (by omega), seam, List.take_append_drop]
  refine ⟨u,extU,?_⟩
  intro other ho
  refine ⟨?_,?_⟩
  · intro v hv
    rcases cover v hv with hl | hr
    · exact (ho.1 v hl).trans (extU.1 v hl).symm
    · exact (ho.2.1 v hr).trans (extU.2.1 v hr).symm
  · change other.edges = images
    rw [← List.take_append_drop (frame.join k).edges.length other.edges, ho.2.2.1]
    change _ ++ other.edges.drop (frame.edges ++ k.edges).length = _
    rw [List.length_append, ← List.drop_drop, ho.2.2.2]
where
  congrArg₂_list {α : Type} {xs ys zs ws : List α} (h : xs = ys) (j : zs = ws) :
      xs ++ zs = ys ++ ws := h ▸ j ▸ rfl

private theorem renamed_scope (σ : Nat → Nat) (h : InScope vs es) :
    InScope (vs.map σ) (es.map (Edge.rename σ)) := by
  intro e he v hv
  obtain ⟨src,hs,rfl⟩ := List.mem_map.mp he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  exact List.mem_map.mpr ⟨p,h _ hs _ hp,rfl⟩

/-- Both squares have the universal property, in the occurrence orders given
by the witness. The same well-formed pushout complement serves both squares. -/
theorem dpoStep_pushouts (ok : checkDpoStep r g h frame σ = true) :
    let k := r.keep.rename σ
    (frame.join k).wf = true ∧
    IsPushout frame k (r.cut.rename σ) ∧ IsPushout frame k (r.paste.rename σ) := by
  simp only [checkDpoStep, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hr,hg⟩,hh⟩,_⟩,hl⟩,ht⟩,hd⟩,_⟩ := ok
  have gl := graphBag_sound hl
  have gr := graphBag_sound ht
  simp only [Graph.wf, Bool.and_eq_true, decide_eq_true_eq] at hg hh
  have nd := gl.1.nodup_iff.mp hg.1
  have nd' := gr.1.nodup_iff.mp hh.1
  simp only [Rule.wf, Bool.and_eq_true] at hr
  have sk := renamed_scope σ (scope_of_incident hr.1.1.2)
  have sl := renamed_scope σ (scope_of_incident hr.1.2)
  have sr := renamed_scope σ (scope_of_incident hr.2)
  rw [List.map_append] at sl sr
  simp only [danglingOK, List.all_eq_true, decide_eq_true_eq] at hd
  have closed : InScope (frame.join (r.keep.rename σ)).vertices (frame.join (r.keep.rename σ)).edges := by
    intro e he v hv
    rcases List.mem_append.mp he with hf | hk
    · have eg := gl.2.mem_iff.mpr (List.mem_append_left _ hf)
      have vg := gl.1.mem_iff.mp (scope_of_incident hg.2 _ eg _ hv)
      rcases List.mem_append.mp vg with hf' | hrest
      · exact List.mem_append_left _ hf'
      · rcases List.mem_append.mp hrest with hk' | hc
        · exact List.mem_append_right _ hk'
        · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
          exact False.elim (hd p hp e hf hv)
    · exact List.mem_append_right _ (sk _ hk _ hv)
  have complementNd : (frame.join (r.keep.rename σ)).vertices.Nodup := by
    change (frame.vertices ++ (_ ++ _)).Nodup at nd
    rw [← List.append_assoc] at nd
    exact (List.pairwise_append.mp nd).1
  exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true complementNd,
    by simpa only [incident, List.all_eq_true, decide_eq_true_eq, InScope] using closed⟩,
    gluing_pushout _ _ _ nd closed sl, gluing_pushout _ _ _ nd' closed sr⟩

private def empty : Graph := ⟨[],[]⟩

#tooth tooth_dangling_vertex_corrupts_context :
    let r : Rule := ⟨empty, ⟨[1],[]⟩, empty⟩
    let frame : Graph := ⟨[2],[⟨3,[2,1]⟩]⟩
    let g := glue frame r.keep r.cut id
    let h := glue frame r.keep r.paste id
    graphBagEq (glue frame r.keep r.cut id) g = true ∧
    graphBagEq (glue frame r.keep r.paste id) h = true ∧
    danglingOK r frame id = false ∧ checkDpoStep r g h frame id = false := by decide

#tooth tooth_nonfresh_rhs_merges_distinct_nodes :
    let r : Rule := ⟨empty, empty, ⟨[7],[⟨1,[7]⟩]⟩⟩
    let frame : Graph := ⟨[7],[]⟩
    let merged : Graph := ⟨[7],[⟨1,[7]⟩]⟩
    frame.wf = true ∧ merged.wf = true ∧
    (glue frame r.keep r.cut id).edges.isPerm frame.edges = true ∧
    (glue frame r.keep r.paste id).edges.isPerm merged.edges = true ∧
    injectiveOn r.names id = true ∧ freshOK r frame id = false ∧
    checkDpoStep r frame merged frame id = false := by decide

#guard
  let r : Rule := ⟨⟨[1],[]⟩, ⟨[2],[⟨4,[1,2]⟩]⟩, ⟨[3],[⟨5,[3,1]⟩]⟩⟩
  let frame : Graph := ⟨[0],[⟨9,[0,1]⟩]⟩
  checkDpoStep r ⟨[2,1,0],[⟨4,[1,2]⟩,⟨9,[0,1]⟩]⟩ (glue frame r.keep r.paste id) frame id

/-! ## Two-modulus relay

A register is a little-endian vector of field columns. The column modulus can
be much smaller than the ALU modulus. Read and write limbs alone are ranged.
The ALU yields a congruence modulo the application modulus and the canonical
write-back leg selects its integer representative. -/

abbrev Bank (k width : Nat) := Fin k → Fin width → Int

def pack (base : Int) (limbs : Fin width → Int) : Int :=
  ((List.finRange width).map fun i => base ^ i.val * limbs i).sum

def regVal (base : Int) (cols : Bank k width) (r : Fin k) : Int :=
  pack base (fun i => cols r i % (Dsig.Piop.p61 : Int))

structure Instruction (k : Nat) where
  left : Fin k
  right : Fin k
  dst : Fin k
  op : Int → Int → Int

def interpret (m : Int) (i : Instruction k) (st : Fin k → Int) (r : Fin k) : Int :=
  if r = i.dst then i.op (st i.left) (st i.right) % m else st r

structure Row (width : Nat) where
  x : Fin width → Int
  y : Fin width → Int
  z : Fin width → Int

private abbrev P : Int := Dsig.Piop.p61

structure RowLegs (b m : Int) (i : Instruction k) (a next : Bank k width)
    (row : Row width) : Prop where
  xRange : ∀ j, 0 ≤ row.x j ∧ row.x j < b
  yRange : ∀ j, 0 ≤ row.y j ∧ row.y j < b
  zRange : ∀ j, 0 ≤ row.z j ∧ row.z j < b
  readX : ∀ j, row.x j % P = a i.left j % P
  readY : ∀ j, row.y j % P = a i.right j % P
  write : ∀ j, next i.dst j % P = row.z j % P
  hold : ∀ r, r ≠ i.dst → ∀ j, next r j % P = a r j % P
  alu : pack b row.z % m = i.op (pack b row.x) (pack b row.y) % m
  canonical : 0 ≤ pack b row.z ∧ pack b row.z < m

private theorem read_exact (hb : b ≤ P) (limbs : Fin w → Int) (a : Bank k w) (r : Fin k)
    (range : ∀ j, 0 ≤ limbs j ∧ limbs j < b) (route : ∀ j, limbs j % P = a r j % P) :
    pack b limbs = regVal b a r := by
  apply congrArg (pack b)
  funext j
  exact (Int.emod_eq_of_lt (range j).1 (Int.lt_of_lt_of_le (range j).2 hb)).symm.trans (route j)

theorem relay_step (hb : b ≤ P) (legs : RowLegs b m i a next row)
    (tracks : ∀ r, regVal b a r = st r) :
    ∀ r, regVal b next r = interpret m i st r := by
  have hx := (read_exact hb _ _ _ legs.xRange legs.readX).trans (tracks _)
  have hy := (read_exact hb _ _ _ legs.yRange legs.readY).trans (tracks _)
  intro r
  unfold interpret
  split
  · rename_i he
    subst r
    rw [← read_exact hb _ _ _ legs.zRange (fun j => (legs.write j).symm),
      ← Int.emod_eq_of_lt legs.canonical.1 legs.canonical.2, legs.alu, hx, hy]
  · rename_i he
    rw [← tracks r]
    exact congrArg (pack b) (funext (legs.hold r he))

/-- Every prefix tracks the exact integer interpreter state, including registers
held through arbitrarily many rows. Raw column representatives may differ by P. -/
theorem canonRelay_exact_int_tracking (hb : b ≤ P) (a : Nat → Bank k w)
    (prog : Nat → Instruction k) (rows : Nat → Row w) (init : Fin k → Int)
    (start : ∀ r, regVal b (a 0) r = init r)
    (legs : ∀ t, t < n → RowLegs b m (prog t) (a t) (a (t+1)) (rows t)) :
    ∀ r, regVal b (a n) r = Nat.rec init (fun t st => interpret m (prog t) st) n r := by
  induction n with
  | zero => exact start
  | succ n ih =>
    exact relay_step hb (legs n (Nat.lt_succ_self _))
      (ih fun t ht => legs t (Nat.lt_trans ht (Nat.lt_succ_self _)))

/-- The canonical application-modulus bound is independent of the limb bound.
A seven in one byte satisfies the ALU relation for two modulo five. -/
#tooth tooth_noncanonical_write_alias :
    let i : Instruction 1 := ⟨0,0,0,fun _ _ => 2⟩
    let cols : Bank 1 1 := fun _ _ => (Dsig.Piop.p61 : Int) + 7
    (7 : Int) < 256 ∧ (7 : Int) % 5 = 2 % 5 ∧ regVal 256 cols 0 = 7 ∧
    regVal 256 cols 0 ≠ interpret 5 i (fun _ => 0) 0 := by decide

end Dsig.Rewrite

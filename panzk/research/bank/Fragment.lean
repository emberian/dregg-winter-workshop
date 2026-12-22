import Solana.Difference

/-! The algebraic boundary of the fragment reader. Images here are the
full preimages extracted from the proof. The observer uses the same
coordinate on both sides. The extraction and bank linkage are premises. -/
namespace BankFragment
open SignedDifference

def keyOf (x : Image) : Image := x.drop (x.length - 32)

/-- No pivot denotes a literal image. For an omitted body, retain the
length, lamports, executable/owner/key suffix and one payload byte. -/
def observe (pivot : Option Nat) (x : Image) : Image × Nat × Image × Option UInt8 :=
  match pivot with
  | none => (x, x.length, [], none)
  | some i => (x.take 8, x.length, x.drop (x.length - 65), x[8+i]?)

structure Row where
  key : Image
  old : Option Image
  new : Option Image
  pivot : Option Nat
  before : ∀ x ∈ old, keyOf x = key
  after : ∀ x ∈ new, keyOf x = key
  changed : old.map (observe pivot) ≠ new.map (observe pivot)

def delta (rs : List Row) : Delta :=
  ⟨rs.filterMap Row.new, rs.filterMap Row.old⟩

theorem side_key (pick : Row → Option Image)
    (bound : ∀ r x, x ∈ pick r → keyOf x = r.key)
    {rs : List Row} {x : Image} (h : x ∈ rs.filterMap pick) :
    keyOf x ∈ rs.map Row.key := by
  obtain ⟨r, hr, hx⟩ := List.mem_filterMap.mp h
  exact List.mem_map.mpr ⟨r,hr,(bound r x hx).symm⟩

theorem unique_side (pick : Row → Option Image)
    (bound : ∀ r x, x ∈ pick r → keyOf x = r.key)
    {rs : List Row} (keys : (rs.map Row.key).Nodup) :
    (rs.filterMap pick).Nodup := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.nodup_cons] at keys
    cases e : pick r with
    | none => simpa [List.filterMap_cons,e] using ih keys.2
    | some x =>
      simp only [List.filterMap_cons, e, List.nodup_cons]
      refine ⟨fun h => keys.1 ?_,ih keys.2⟩
      rw [← bound r x e]
      exact side_key pick bound h

theorem same_key {rs : List Row} (keys : (rs.map Row.key).Nodup)
    {a b : Row} (ha : a ∈ rs) (hb : b ∈ rs) (eq : a.key = b.key) : a = b := by
  induction rs with
  | nil => simp at ha
  | cons r rs ih =>
    simp only [List.map_cons, List.nodup_cons] at keys
    rcases List.mem_cons.mp ha with rfl | ta <;>
      rcases List.mem_cons.mp hb with rfl | tb
    · rfl
    · exact (keys.1 (List.mem_map.mpr ⟨b,tb,eq.symm⟩)).elim
    · exact (keys.1 (List.mem_map.mpr ⟨a,ta,eq⟩)).elim
    · exact ih keys.2 ta tb

theorem canonical {rs : List Row} (keys : (rs.map Row.key).Nodup) :
    Canonical (delta rs) rs.length := by
  refine ⟨unique_side Row.new Row.after keys, unique_side Row.old Row.before keys,
    ?_, List.length_filterMap_le Row.new rs, List.length_filterMap_le Row.old rs⟩
  intro x hp hn
  obtain ⟨a,ha,ea⟩ := List.mem_filterMap.mp hp
  obtain ⟨b,hb,eb⟩ := List.mem_filterMap.mp hn
  have eq := same_key keys ha hb ((a.after x ea).symm.trans (b.before x eb))
  subst b
  exact a.changed (congrArg (Option.map (observe a.pivot)) (eb.trans ea.symm))

theorem false_record {rs : List Row} {actual : Delta} {n : Nat}
    (keys : (rs.map Row.key).Nodup) (honest : Canonical actual n)
    (parent : Coord → Int) (L : Lattice)
    (same : advance parent (delta rs) L = advance parent actual L)
    (target : Image) (shown : target ∈ (delta rs).post)
    (absent : target ∉ actual.post) :
    Relation L (2 * rs.length + 2 * n) target :=
  false_positive (canonical keys) honest parent L same target shown absent

#print axioms false_record
end BankFragment

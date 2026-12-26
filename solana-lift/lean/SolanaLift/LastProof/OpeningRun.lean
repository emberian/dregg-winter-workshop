-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.StepsQueries
import Dsig.Tooth

/-!
# Binding the opening's oracle words to the verifier's two commitments

At a place under a cap, fix one row admitting a path to that cap. This
choice depends on the public commitments and place, independently of the
queries, siblings and later transcript. For a first-round row both its
prover bytes and its fixed bytes must have such a path. Give a place with
no possible opening a zero row. No successful query can reach that case.

A different opening at the same place yields two different inputs with
the same SHA-256 digest on the two paths. This is a deterministic alternative,
with no assumption that SHA-256 is injective.
-/

namespace SolanaLift.LastProof.OpeningRun

open SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.LastProof.Multiproof

set_option autoImplicit false

abbrev Block := List UInt8

/-- The public data determining a path's length and top node. -/
structure Tree where
  nodes : List Block
  height : Nat

def Tree.check (tree : Tree) (x : Nat) (data : Block) (path : List Block) : Prop :=
  path.length = tree.height ∧
    tree.nodes[x / 2 ^ tree.height]? = some (climb node2 x (sha data) path)

private def parentInput (x : Nat) (data sibling : Block) : Block :=
  if x % 2 = 0 then sha data ++ sibling else sibling ++ sha data

private theorem parent_eq (x : Nat) (data sibling : Block) :
    up node2 x (sha data) sibling = sha (parentInput x data sibling) := by
  unfold parentInput up node2
  split <;> rfl

/-- Exact SHA-256 inputs from the leaf up to the cap. -/
def pathInputs (x : Nat) (data : Block) : List Block → List Block
  | [] => [data]
  | s :: ss => data :: pathInputs (x / 2) (parentInput x data s) ss

/-- The two SHA-256 inputs occur on paths to the same node of the given cap. -/
def Collision (tree : Tree) (x : Nat) (a b : Block) : Prop :=
  a ≠ b ∧ ∃ left right, tree.check x a left ∧ tree.check x b right ∧
    ∃ u ∈ pathInputs x a left, ∃ v ∈ pathInputs x b right, u ≠ v ∧ sha u = sha v

private theorem climb_conflict (x : Nat) (a b : Block) (left right : List Block)
    (hlen : left.length = right.length) (hne : a ≠ b)
    (he : climb node2 x (sha a) left = climb node2 x (sha b) right) :
    ∃ u ∈ pathInputs x a left, ∃ v ∈ pathInputs x b right, u ≠ v ∧ sha u = sha v := by
  induction left generalizing x a b right with
  | nil =>
    cases right with
    | nil => exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, hne, he⟩
    | cons => simp at hlen
  | cons s ss ih =>
    cases right with
    | nil => simp at hlen
    | cons t ts =>
      by_cases same : sha a = sha b
      · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, hne, same⟩
      have next : parentInput x a s ≠ parentInput x b t := by
        intro eq
        have hl : (sha a).length = (sha b).length := by rw [sha_length, sha_length]
        unfold parentInput at eq
        split at eq
        · exact same (List.append_inj_left eq hl)
        · exact same (List.append_inj_right' eq hl)
      rw [climb, climb, parent_eq, parent_eq] at he
      obtain ⟨u, hu, v, hv, h⟩ := ih _ _ _ ts (Nat.succ.inj hlen) next he
      exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, h⟩

/-- A mutation of an authenticated leaf exposes a collision along those paths. -/
#tooth tooth_changed_leaf : ∀ {tree : Tree} {x : Nat} {a b : Block} {left right : List Block},
    tree.check x a left → tree.check x b right → a ≠ b → Collision tree x a b := by
  intro tree x a b left right ha hb hne
  refine ⟨hne, left, right, ha, hb, climb_conflict x a b left right (ha.1.trans hb.1.symm) hne ?_⟩
  exact Option.some.inj (ha.2.symm.trans hb.2)

/-- The prover and the fixed portions of a 64-word base-field row. -/
def prover (r : Block) : Block := r.take 108 ++ (r.drop 128).take 108
def fixed (r : Block) : Block := (r.drop 108).take 20 ++ (r.drop 236).take 20

private theorem join_row (r : Block) (hr : r.length = 256) :
    ((r.take 108 ++ (r.drop 108).take 20) ++ (r.drop 128).take 108) ++ (r.drop 236).take 20 = r := by
  rw [← List.take_add, ← List.take_add, ← List.take_add]
  exact List.take_of_length_le (by omega)

theorem unsplit {a b : Block} (ha : a.length = 256) (hb : b.length = 256)
    (hp : prover a = prover b) (hf : fixed a = fixed b) : a = b := by
  have p1 := List.append_inj_left hp (by simp [ha, hb])
  have p2 := List.append_inj_right hp (by simp [ha, hb])
  have f1 := List.append_inj_left hf (by simp [ha, hb])
  have f2 := List.append_inj_right hf (by simp [ha, hb])
  exact (join_row a ha).symm.trans (by rw [p1, p2, f1, f2, join_row b hb])

/-- Round-dependent commitments, with the fixed tree present only in round zero. -/
structure Caps where
  first : Tree
  second : Option Tree
  width : Nat

def Caps.valid (C : Caps) (x : Nat) (data : Block) : Prop :=
  data.length = C.width ∧
    match C.second with
    | none => ∃ path, C.first.check x data path
    | some f => data.length = 256 ∧ (∃ path, C.first.check x (prover data) path) ∧
        ∃ path, f.check x (fixed data) path

/-- Fixed before draws. Only the commitments, widths and the address are arguments. -/
noncomputable def Caps.row (C : Caps) (x : Nat) : Block :=
  open Classical in
  if h : ∃ data, C.valid x data then Classical.choose h else List.replicate C.width 0

theorem Caps.row_valid {C : Caps} {x : Nat} {data : Block} (h : C.valid x data) :
    C.valid x (C.row x) := by
  have ex : ∃ data, C.valid x data := ⟨data, h⟩
  rw [Caps.row, dif_pos ex]
  exact Classical.choose_spec ex

/-- A collision in the relevant part of the actual opened row. -/
def Caps.conflict (C : Caps) (x : Nat) (data : Block) : Prop :=
  match C.second with
  | none => Collision C.first x data (C.row x)
  | some f => Collision C.first x (prover data) (prover (C.row x)) ∨
      Collision f x (fixed data) (fixed (C.row x))

theorem Caps.bind {C : Caps} {x : Nat} {data : Block} (h : C.valid x data) :
    C.conflict x data ∨ C.row x = data := by
  by_cases e : C.row x = data
  · exact .inr e
  have hr := Caps.row_valid h
  left
  unfold Caps.valid at h hr
  unfold Caps.conflict
  cases ec : C.second with
  | none =>
    rw [ec] at h hr
    obtain ⟨u, hu⟩ := h.2
    obtain ⟨v, hv⟩ := hr.2
    exact tooth_changed_leaf hu hv (Ne.symm e)
  | some f =>
    rw [ec] at h hr
    obtain ⟨ha, ⟨u, hu⟩, ⟨v, hv⟩⟩ := h.2
    obtain ⟨hb, ⟨u', hu'⟩, ⟨v', hv'⟩⟩ := hr.2
    by_cases hp : prover data = prover (C.row x)
    · exact .inr (tooth_changed_leaf hv hv' (fun hf => e (unsplit ha hb hp hf).symm))
    · exact .inl (tooth_changed_leaf hu hu' hp)

/-- Decode every byte of each symbol, in the same order as the machine reads. -/
def symbols (p : Plan) (i : Nat) (r : Block) : List Ext :=
  (List.range (2 ^ (p.rounds[i]!).k)).map fun b =>
    if i = 0 then natToRing (w32 r (4 * b)) else ofWords (fun j => w32 r (24 * b + 4 * j))

theorem symbols_get (p : Plan) (i at_ : Nat) (M : Bytes) (q b : Nat)
    (hb : b < 2 ^ (p.rounds[i]!).k) :
    (symbols p i (rowBytesOf p i at_ M q)).getD b CommRingOps.zero = symOf p i at_ M q b := by
  rw [symbols, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
  simp only [Option.map_some, Option.getD_some, symOf]
  split
  · rfl
  · rename_i hi
    apply ofWords_congr
    intro j hj
    have size : p.rowBytes i = 24 * 2 ^ (p.rounds[i]!).k := by
      unfold Plan.rowBytes Plan.symbol Plan.fe
      rw [if_neg hi, Nat.shiftLeft_eq]
    have off : UInt64.ofNat (4 * j) = cOf j := by
      apply UInt64.toNat_inj.mp
      rw [adr_toNat (by omega), cof_toNat _ hj]
    rw [rowBytesOf, w32_bytes _ _ _ _ (by rw [size]; omega), ← Nat.add_assoc, ← adr_add, off]
    rfl


/-- Caps as read by one execution of `queriesF`. The tree heights include
the siblings consumed from the shared pool. -/
def capsAt (p : Plan) (i cap : Nat) (second : Option Second) (I : Bytes) : Caps :=
  let r := p.rounds[i]!
  ⟨⟨chunks I cap (2 ^ r.cap), Plan.own r + r.m⟩,
   second.map fun f => ⟨chunks I f.cap (2 ^ p.fixed.cap), p.ownFixed + p.fixed.m⟩,
   p.rowBytes i⟩

/-- A single leaf's path, extracted from the successful multiproof.
The node and path length are those of the cap and the two climb stages. -/
theorem Tree.from_opened {nodes : List Block} {b m : Nat} {drawn : List Nat} {rs : List (Row Block)}
    {aux rest : List Block} (h : opened node2 nodes b m drawn rs aux = some rest)
    (r : Row Block) (hr : r ∈ rs) (data : Block) (e : r.2.1 = sha data) :
    (Tree.mk nodes (b + m)).check r.1 data (Classical.choose ((opened_paths node2 h).2 r hr)) := by
  have path := Classical.choose_spec ((opened_paths node2 h).2 r hr)
  unfold Tree.check
  rw [← e]
  exact path

/-- A successful multiproof places every submitted row under the actual cap. -/
theorem valid_of_merkle {p : Plan} {i cap at_ : Nat} {second : Option Second}
    {V : Bytes} {u : Nat × Nat} (hs : QueryShape p i second) (h : MerkleAt p i cap at_ second V u)
    (q : Nat) (hq : q < (p.rounds[i]!).t) :
    (capsAt p i cap second V).valid (placeOf p i V (numOf at_ V q)) (rowBytesOf p i at_ V q) := by
  have hmem (f two : Bool) : (placeOf p i V (numOf at_ V q), leafOf p i at_ V f two q,
      if f then chunks V (rowAt p i at_ q + p.rowBytes i + 32 * Plan.own (p.rounds[i]!)) p.ownFixed
      else chunks V (rowAt p i at_ q + p.rowBytes i) (Plan.own (p.rounds[i]!))) ∈ rowsOf p i at_ V f two :=
    List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩
  have len : (rowBytesOf p i at_ V q).length = p.rowBytes i := bytesAt_length _ _ _
  refine ⟨len, ?_⟩
  cases second with
  | none =>
    exact ⟨_, Tree.from_opened h.1 _ (hmem false false) _ rfl⟩
  | some f =>
    have first := (hs.fixed f rfl).1
    have width : p.rowBytes i = 256 := by
      rw [Plan.rowBytes, hs.first first, first]
      rfl
    exact ⟨len.trans width, ⟨_, Tree.from_opened h.1 _ (hmem false true) _ rfl⟩,
      ⟨_, Tree.from_opened h.2 _ (hmem true true) _ rfl⟩⟩

theorem view_out (I : Bytes) (σ : VSt) (z : UInt64)
    (hz : z.toNat < 0x200000000 ∨ input ≤ z.toNat) : viewMem I σ z = I z := by
  unfold viewMem
  have := z.toNat_lt
  have h1 : ¬ (z - adr heap).toNat < 32 := by
    intro hh; rw [sub_toNat, toNat_adr (by decide)] at hh; split at hh <;> lits
  have h2 : ¬ (z - adr pool).toNat < 8 := by
    intro hh; rw [sub_toNat, toNat_adr (by decide)] at hh; split at hh <;> lits
  rw [if_neg h1, if_neg h2]

private theorem view_nodes (I : Bytes) (σ : VSt) (a n : Nat)
    (h : a + 32 * n ≤ 0x200000000 ∨ input ≤ a ∧ a + 32 * n ≤ 2 ^ 64) :
    chunks (viewMem I σ) a n = chunks I a n := by
  apply List.map_congr_left
  intro j hj
  have hj := List.mem_range.mp hj
  apply bytesAt_congr
  intro k hk
  apply view_out
  rw [adr_add, toNat_adr (by omega)]
  omega

private theorem view_caps {p : Plan} {i cap at_ final : Nat} {w : Places} {second : Option Second}
    {I : Bytes} {σ : VSt} (hn : QueriesNeed p i cap at_ final w second I σ) :
    capsAt p i cap second (viewMem I σ) = capsAt p i cap second I := by
  obtain ⟨_, _, _, hd, _, _, _, _, _, hc, _, _, hc', _, _, hf, hs⟩ := hn
  have depth := hs.depth
  have size : 2 ^ (p.rounds[i]!).cap ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold capsAt
  dsimp only
  rw [view_nodes I σ cap _ (.inr ⟨hc, by omega⟩)]
  cases second with
  | none => rfl
  | some f =>
    simp only [Option.map_some]
    rw [view_nodes I σ f.cap _ (.inl hf)]

private theorem draw_matches (p : Plan) (i : Nat) (I : Bytes) (σ : VSt) :
    placeOf p i (viewMem I σ) = placeOf p i (memOfDigest σ.dig) := by
  have hd : digestAt (viewMem I σ) = digestAt (memOfDigest σ.dig) := by
    apply bytesAt_congr
    intro j hj
    have e : (0x300000000 : UInt64) + UInt64.ofNat j - adr heap = UInt64.ofNat j := by
      rw [heap_lit, UInt64.add_comm, UInt64.add_sub_cancel]
    unfold viewMem memOfDigest
    rw [e, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), if_pos hj, if_pos hj]
  funext j
  unfold placeOf
  rw [hd]

def position (p : Plan) (i at_ : Nat) (I : Bytes) (d : Block) (q : Nat) : Nat :=
  placeOf p i (memOfDigest d) (numOf at_ I q)

theorem position_eq {p : Plan} {i cap at_ final : Nat} {w : Places} {second : Option Second}
    {I : Bytes} {σ : VSt} (hn : QueriesNeed p i cap at_ final w second I σ)
    (q : Nat) (hq : q < (p.rounds[i]!).t) :
    placeOf p i (viewMem I σ) (numOf at_ (viewMem I σ) q) = position p i at_ I σ.dig q := by
  obtain ⟨_, ht, _, _, _, _, _, _, ha, _, _, ha', _⟩ := hn
  rw [draw_matches, position, numOf, numOf, view_out I σ _ (.inr ?_)]
  rw [toNat_adr (by omega)]
  omega

/-- The oracle symbol array for one round, selected by the commitments. -/
noncomputable def word (p : Plan) (i cap : Nat) (second : Option Second) (I : Bytes) (x : Nat) : List Ext :=
  symbols p i ((capsAt p i cap second I).row x)

/-- The conflict occurs at one of the rows actually read, with both SHA-256
inputs in the paths witnessing `Collision`. -/
def RowConflict (p : Plan) (i cap at_ : Nat) (second : Option Second) (I : Bytes) (σ : VSt) : Prop :=
  ∃ q, q < (p.rounds[i]!).t ∧ (capsAt p i cap second I).conflict
    (position p i at_ I σ.dig q) (rowBytesOf p i at_ (viewMem I σ) q)

/-- The query's read obligations survive the writes of its results, points
and tree scratch to the value state. -/
theorem query_needs {p : Plan} {i cap at_ final : Nat} {w : Places} {second : Option Second}
    {I : Bytes} {σ : VSt}
    (ok : (queriesVal p i cap at_ final w second I σ).ok) :
    QueriesNeed p i cap at_ final w second I σ := ok.2

/-- Success of the emitted query step binds the symbols used in every dot
product to the selected word under the input and fixed caps. -/
theorem query_rows {p : Plan} {i cap at_ final : Nat} {w : Places} {second : Option Second}
    {I : Bytes} {σ : VSt}
    (ok : (queriesVal p i cap at_ final w second I σ).ok)
    (hf : (queriesVal p i cap at_ final w second I σ).facts) :
    RowConflict p i cap at_ second I σ ∨
      ∀ q, q < (p.rounds[i]!).t → ∀ b, b < 2 ^ (p.rounds[i]!).k →
        (word p i cap second I (position p i at_ I σ.dig q)).getD b CommRingOps.zero =
          symOf p i at_ (viewMem I σ) q b := by
  have hn := query_needs ok
  have hm : MerkleAt p i cap at_ second (viewMem I σ) (usedOf p i cap at_ second (viewMem I σ)) :=
    hf.2.2.2.1
  have eq := view_caps hn
  have pos := position_eq hn
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs⟩ := hn
  by_cases h : RowConflict p i cap at_ second I σ
  · exact .inl h
  right
  intro q hq b hb
  have valid := valid_of_merkle hs hm q hq
  rw [eq, pos q hq] at valid
  have same := (Caps.bind valid).resolve_left (fun c => h ⟨q, hq, c⟩)
  rw [word, same]
  exact symbols_get p i at_ _ q b hb

end SolanaLift.LastProof.OpeningRun

#assert_std_axioms SolanaLift.LastProof.OpeningRun.tooth_changed_leaf SolanaLift.LastProof.OpeningRun.unsplit
  SolanaLift.LastProof.OpeningRun.Caps.row_valid SolanaLift.LastProof.OpeningRun.Caps.bind
  SolanaLift.LastProof.OpeningRun.symbols_get SolanaLift.LastProof.OpeningRun.query_needs
  SolanaLift.LastProof.OpeningRun.valid_of_merkle SolanaLift.LastProof.OpeningRun.query_rows
  SolanaLift.LastProof.OpeningRun.Tree.from_opened

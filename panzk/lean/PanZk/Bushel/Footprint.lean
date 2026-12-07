import PanZk.Bushel.Examples

/-! # `PanZk.Bushel.Footprint` — openable state and the fields an operation touches

The state of an object is committed field by field, so that a holder can open some fields
without the rest, and an operation declares which fields it reads or writes.

* **A keyed commitment.** `mroot` is a binary Merkle root over `2 ^ depth` word cells, for any
  leaf and node hash. `mpath` is the opening of one cell and `mfold` recomputes a root from a
  cell, its value and a path. `mfold_mpath`: an honest opening verifies. `mfold_binding`: an
  opening that verifies against the root of `w` shows `w`'s value and is `w`'s path, or the two
  hashes collide (`MerkleCollision`, an explicit witness). `mfold_update`: the root after
  writing one cell is computed from that cell's old path alone.
* **`StateLayout B`** places the fields of `B`'s state in cells. `openFields` opens a list of
  fields against `commit`, and `updateFields` is the verifier's side of a partial update: each
  entry is checked against the running root and advances it. `openFields_verify` and
  `updateFields_proveUpdates` are their completeness; `updateFields_sound_step` is the soundness
  of one update against a committed store.
* **`Footprint B L`** gives each operation a list of fields with two proofs: fields outside it
  are unchanged, and the fields inside it after the call depend only on the fields inside it
  before. A field an operation only reads is in its footprint.
* **`instanceTurn_confined`**: the call of an object placed at `base` in a keyed store is
  `Necessity.Confined` to the keys of its footprint. So
  **`disjoint_bushel_footprints_commute`**: two calls, of any two bushels, whose footprints are
  disjoint as key sets commute as store transformers. `revoke_distinct_limbs_commute` is the
  instance inside one object and `distinct_instances_commute` the instance across two objects,
  where every operation commutes with every operation of the other.

The escrow's own operations do not have pairwise disjoint footprints: `settle`, `roll` and
`expire` all read `closed`. That is the fact, not a gap in the footprints. -/

namespace PanZk.Bushel

set_option autoImplicit false

open PanZk.Layerless

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-! ## A binary Merkle commitment to word cells -/

section Merkle

variable {D : Type} (leaf : BitVec 64 → D) (node : D → D → D)

/-- The root over cells `0 .. 2 ^ d - 1` of `w`. -/
def mroot : (d : Nat) → (Nat → BitVec 64) → D
  | 0, w => leaf (w 0)
  | d + 1, w => node (mroot d w) (mroot d fun i => w (2 ^ d + i))

/-- The opening of cell `k`: the sibling roots, from the top down. -/
def mpath : (d : Nat) → (Nat → BitVec 64) → Nat → List D
  | 0, _, _ => []
  | d + 1, w, k =>
    if k < 2 ^ d then (mroot leaf node d fun i => w (2 ^ d + i)) :: mpath d w k
    else mroot leaf node d w :: mpath d (fun i => w (2 ^ d + i)) (k - 2 ^ d)

/-- The root a cell, its value and a path determine; `none` when the path has the wrong length. -/
def mfold : (d : Nat) → Nat → BitVec 64 → List D → Option D
  | 0, _, v, path =>
    match path with
    | [] => some (leaf v)
    | _ :: _ => none
  | d + 1, k, v, path =>
    match path with
    | [] => none
    | sib :: rest =>
      if k < 2 ^ d then (mfold d k v rest).map fun h => node h sib
      else (mfold d (k - 2 ^ d) v rest).map fun h => node sib h

/-- Two different inputs of the leaf hash or of the node hash with the same output. -/
def MerkleCollision : Prop :=
  (∃ a b, a ≠ b ∧ leaf a = leaf b) ∨
    (∃ a b a' b', ¬ (a = a' ∧ b = b') ∧ node a b = node a' b')

/-- Write `v` to cell `k`. -/
def upd (w : Nat → BitVec 64) (k : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun i => if i = k then v else w i

theorem mroot_congr (d : Nat) : ∀ (w w' : Nat → BitVec 64), (∀ i, i < 2 ^ d → w i = w' i) →
    mroot leaf node d w = mroot leaf node d w' := by
  induction d with
  | zero =>
    intro w w' h
    simp only [mroot, h 0 (by decide)]
  | succ d ih =>
    intro w w' h
    simp only [mroot]
    rw [ih w w' (fun i hi => h i (by rw [Nat.pow_succ]; omega)),
      ih (fun i => w (2 ^ d + i)) (fun i => w' (2 ^ d + i))
        (fun i hi => h (2 ^ d + i) (by rw [Nat.pow_succ]; omega))]

/-- **An honest opening verifies.** -/
theorem mfold_mpath (d : Nat) : ∀ (w : Nat → BitVec 64) (k : Nat), k < 2 ^ d →
    mfold leaf node d k (w k) (mpath leaf node d w k) = some (mroot leaf node d w) := by
  induction d with
  | zero =>
    intro w k hk
    have hk0 : k = 0 := by rw [Nat.pow_zero] at hk; omega
    subst hk0
    rfl
  | succ d ih =>
    intro w k hk
    by_cases hlt : k < 2 ^ d
    · simp only [mpath, mfold, hlt, ↓reduceIte, ih w k hlt, Option.map_some, mroot]
    · have e : 2 ^ d + (k - 2 ^ d) = k := by omega
      have h2 := ih (fun i => w (2 ^ d + i)) (k - 2 ^ d) (by rw [Nat.pow_succ] at hk; omega)
      simp only [e] at h2
      simp only [mpath, mfold, hlt, ↓reduceIte, h2, Option.map_some, mroot]

/-- **An opening binds the cell.** A value and a path that verify against the root of `w` are
`w`'s value and `w`'s path at that cell, or the hashes collide. -/
theorem mfold_binding (d : Nat) : ∀ (w : Nat → BitVec 64) (k : Nat) (v : BitVec 64)
    (path : List D), k < 2 ^ d → mfold leaf node d k v path = some (mroot leaf node d w) →
    (v = w k ∧ path = mpath leaf node d w k) ∨ MerkleCollision leaf node := by
  induction d with
  | zero =>
    intro w k v path hk h
    have hk0 : k = 0 := by rw [Nat.pow_zero] at hk; omega
    subst hk0
    cases path with
    | cons s r => simp [mfold] at h
    | nil =>
      simp only [mfold, mroot, Option.some.injEq] at h
      by_cases hv : v = w 0
      · exact .inl ⟨hv, rfl⟩
      · exact .inr (.inl ⟨v, w 0, hv, h⟩)
  | succ d ih =>
    intro w k v path hk h
    cases path with
    | nil => simp [mfold] at h
    | cons sib rest =>
      by_cases hlt : k < 2 ^ d
      · simp only [mfold, hlt, ↓reduceIte, mroot] at h
        cases hm : mfold leaf node d k v rest with
        | none => simp [hm] at h
        | some hh =>
          simp only [hm, Option.map_some, Option.some.injEq] at h
          by_cases he : hh = mroot leaf node d w ∧
              sib = mroot leaf node d (fun i => w (2 ^ d + i))
          · rcases ih w k v rest hlt (by rw [hm, he.1]) with ⟨hv, hp⟩ | hc
            · refine .inl ⟨hv, ?_⟩
              simp only [mpath, hlt, ↓reduceIte, he.2, hp]
            · exact .inr hc
          · exact .inr (.inr ⟨_, _, _, _, he, h⟩)
      · simp only [mfold, hlt, ↓reduceIte, mroot] at h
        have e : 2 ^ d + (k - 2 ^ d) = k := by omega
        cases hm : mfold leaf node d (k - 2 ^ d) v rest with
        | none => simp [hm] at h
        | some hh =>
          simp only [hm, Option.map_some, Option.some.injEq] at h
          by_cases he : sib = mroot leaf node d w ∧
              hh = mroot leaf node d (fun i => w (2 ^ d + i))
          · rcases ih (fun i => w (2 ^ d + i)) (k - 2 ^ d) v rest
                (by rw [Nat.pow_succ] at hk; omega) (by rw [hm, he.2]) with ⟨hv, hp⟩ | hc
            · have hv' : v = w (2 ^ d + (k - 2 ^ d)) := hv
              rw [e] at hv'
              refine .inl ⟨hv', ?_⟩
              simp only [mpath, hlt, ↓reduceIte, he.1, hp]
            · exact .inr hc
          · exact .inr (.inr ⟨_, _, _, _, he, h⟩)

/-- **A partial update needs one path.** The root after writing `v` to cell `k` is what `v` and
the old path of `k` determine; no other cell is read. -/
theorem mfold_update (d : Nat) : ∀ (w : Nat → BitVec 64) (k : Nat) (v : BitVec 64), k < 2 ^ d →
    mfold leaf node d k v (mpath leaf node d w k) = some (mroot leaf node d (upd w k v)) := by
  induction d with
  | zero =>
    intro w k v hk
    have hk0 : k = 0 := by rw [Nat.pow_zero] at hk; omega
    subst hk0
    simp [mfold, mpath, mroot, upd]
  | succ d ih =>
    intro w k v hk
    by_cases hlt : k < 2 ^ d
    · have hR : mroot leaf node d (fun i => upd w k v (2 ^ d + i)) =
          mroot leaf node d (fun i => w (2 ^ d + i)) :=
        mroot_congr leaf node d _ _ fun i _ => ite_neg' (by omega) _ _
      simp only [mpath, mfold, hlt, ↓reduceIte, ih w k v hlt, Option.map_some, mroot, hR]
    · have hL : mroot leaf node d (upd w k v) = mroot leaf node d w :=
        mroot_congr leaf node d _ _ fun i hi => ite_neg' (by omega) _ _
      have hR : mroot leaf node d (fun i => upd w k v (2 ^ d + i)) =
          mroot leaf node d (upd (fun i => w (2 ^ d + i)) (k - 2 ^ d) v) :=
        mroot_congr leaf node d _ _ fun i _ => by
          show (if 2 ^ d + i = k then v else w (2 ^ d + i)) =
            (if i = k - 2 ^ d then v else w (2 ^ d + i))
          by_cases hi : i = k - 2 ^ d
          · rw [ite_pos' hi, ite_pos' (by omega)]
          · rw [ite_neg' hi, ite_neg' (by omega)]
      have h2 := ih (fun i => w (2 ^ d + i)) (k - 2 ^ d) v (by rw [Nat.pow_succ] at hk; omega)
      simp only [mpath, mfold, hlt, ↓reduceIte, h2, Option.map_some, mroot, hL, hR]

/-- Write a list of cells, in order. -/
def updAll (w : Nat → BitVec 64) : List (Nat × BitVec 64) → Nat → BitVec 64
  | [] => w
  | (k, v) :: r => updAll (upd w k v) r

/-- The prover's side of a partial update: for each write, the old value and the path against
the store as the earlier writes left it. -/
def proveUpdates (d : Nat) (w : Nat → BitVec 64) :
    List (Nat × BitVec 64) → List (Nat × BitVec 64 × BitVec 64 × List D)
  | [] => []
  | (k, v) :: r => (k, w k, v, mpath leaf node d w k) :: proveUpdates d (upd w k v) r

variable [DecidableEq D]

/-- **The verifier's side of a partial update.** Each entry `(k, old, new, path)` must open
`old` at `k` against the running root; the root then advances to the one `new` and the same path
determine. -/
def updateFields (d : Nat) : D → List (Nat × BitVec 64 × BitVec 64 × List D) → Option D
  | root, [] => some root
  | root, (k, old, new, path) :: rest =>
    if mfold leaf node d k old path = some root then
      match mfold leaf node d k new path with
      | some root' => updateFields d root' rest
      | none => none
    else none

/-- The honest prover's updates are accepted and end at the root of the written store. -/
theorem updateFields_proveUpdates (d : Nat) : ∀ (kvs : List (Nat × BitVec 64))
    (w : Nat → BitVec 64), (∀ e ∈ kvs, e.1 < 2 ^ d) →
    updateFields leaf node d (mroot leaf node d w) (proveUpdates leaf node d w kvs) =
      some (mroot leaf node d (updAll w kvs))
  | [], _, _ => rfl
  | (k, v) :: r, w, h => by
    have hk : k < 2 ^ d := h (k, v) List.mem_cons_self
    simp only [proveUpdates, updateFields, updAll, mfold_mpath leaf node d w k hk,
      mfold_update leaf node d w k v hk, ↓reduceIte]
    exact updateFields_proveUpdates d r _ fun e he => h e (List.mem_cons_of_mem _ he)

/-- **One accepted update is the update of the committed store**, or the hashes collide: if the
verifier accepts `(k, old, new, path)` against the root of `w`, then `old` is `w k` and the new
root is the root of `w` with `new` at `k`. -/
theorem updateFields_sound_step (d : Nat) (w : Nat → BitVec 64) (k : Nat) (old new : BitVec 64)
    (path : List D) (root' : D) (hk : k < 2 ^ d)
    (h : updateFields leaf node d (mroot leaf node d w) [(k, old, new, path)] = some root') :
    (old = w k ∧ root' = mroot leaf node d (upd w k new)) ∨ MerkleCollision leaf node := by
  simp only [updateFields] at h
  split at h
  · rename_i ho
    rcases mfold_binding leaf node d w k old path hk ho with ⟨hv, hp⟩ | hc
    · rw [hp, mfold_update leaf node d w k new hk] at h
      simp only [Option.some.injEq] at h
      exact .inl ⟨hv, h.symm⟩
    · exact .inr hc
  · cases h

end Merkle

/-! ## Layouts -/

/-- Where the fields of `B`'s state sit: `n` word fields in cells `0 .. n - 1` of a tree of
depth `depth`, with a state for every assignment of the fields. -/
structure StateLayout (B : BushelSpec) where
  depth : Nat
  n : Nat
  hn : n ≤ 2 ^ depth
  get : B.State → Nat → BitVec 64
  put : (Nat → BitVec 64) → B.State
  get_put : ∀ w k, k < n → get (put w) k = w k
  put_get : ∀ s, put (get s) = s
  /-- Cells past the fields are zero. -/
  get_out : ∀ s k, n ≤ k → get s k = 0#64
  /-- A state is determined by its fields. -/
  put_congr : ∀ w w', (∀ k, k < n → w k = w' k) → put w = put w'

namespace StateLayout

variable {B : BushelSpec} {D : Type} (leaf : BitVec 64 → D) (node : D → D → D)

/-- The commitment of a state: the Merkle root of its field cells. -/
def commit (L : StateLayout B) (s : B.State) : D := mroot leaf node L.depth (L.get s)

/-- Open the listed fields: each with its value and its path. -/
def openFields (L : StateLayout B) (s : B.State) (ks : List Nat) :
    List (Nat × BitVec 64 × List D) :=
  ks.map fun k => (k, L.get s k, mpath leaf node L.depth (L.get s) k)

/-- **Opened fields verify against the commitment**, each on its own. -/
theorem openFields_verify (L : StateLayout B) (s : B.State) (ks : List Nat)
    (hks : ∀ k ∈ ks, k < 2 ^ L.depth) :
    ∀ e ∈ L.openFields leaf node s ks,
      mfold leaf node L.depth e.1 e.2.1 e.2.2 = some (L.commit leaf node s) := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  exact mfold_mpath leaf node L.depth (L.get s) k (hks k hk)

/-- **An opened field is the state's field**, or the hashes collide. -/
theorem open_binding (L : StateLayout B) (s : B.State) (k : Nat) (v : BitVec 64) (path : List D)
    (hk : k < 2 ^ L.depth)
    (h : mfold leaf node L.depth k v path = some (L.commit leaf node s)) :
    v = L.get s k ∨ MerkleCollision leaf node :=
  (mfold_binding leaf node L.depth (L.get s) k v path hk h).imp (fun h => h.1) id

end StateLayout

/-! ## Footprints -/

/-- The fields each operation of `B` reads or writes, with the two proofs that make the list
mean that. -/
structure Footprint (B : BushelSpec) (L : StateLayout B) where
  mask : B.Op → List Nat
  mask_lt : ∀ o k, k ∈ mask o → k < L.n
  /-- Fields outside the footprint are unchanged. -/
  frame : ∀ (x : B.Call) p s k, k ∉ mask x.2 → L.get (B.next p x s) k = L.get s k
  /-- The fields inside the footprint after the call depend only on those fields before. -/
  local_ : ∀ (x : B.Call) p s₁ s₂, (∀ k ∈ mask x.2, L.get s₁ k = L.get s₂ k) →
    ∀ k ∈ mask x.2, L.get (B.next p x s₁) k = L.get (B.next p x s₂) k

/-- Every operation touches at most every field: the footprint any layout has. -/
def Footprint.full {B : BushelSpec} (L : StateLayout B) : Footprint B L where
  mask := fun _ => List.range L.n
  mask_lt := fun _ _ hk => List.mem_range.mp hk
  frame := fun x p s k hk => by
    have hge : L.n ≤ k := Nat.le_of_not_lt fun h => hk (List.mem_range.mpr h)
    rw [L.get_out _ k hge, L.get_out _ k hge]
  local_ := fun x p s₁ s₂ h k _ => by
    have e : s₁ = s₂ := by
      rw [← L.put_get s₁, ← L.put_get s₂]
      exact L.put_congr _ _ fun j hj => h j (List.mem_range.mpr hj)
    rw [e]

/-- A keyed store of word cells. -/
abbrev Store := Necessity.World (BitVec 64)

/-- The call `x` of the object whose fields sit at keys `base .. base + n - 1` of a store. -/
def instanceTurn {B : BushelSpec} (L : StateLayout B) (base : Nat) (p : B.Params) (x : B.Call)
    (w : Store) : Store :=
  fun key =>
    if base ≤ key ∧ key < base + L.n then
      L.get (B.next p x (L.put fun k => w (base + k))) (key - base)
    else w key

/-- **A call is confined to its footprint.** Keys outside the footprint are unchanged, and the
keys inside it after the call depend only on the keys inside it before. -/
theorem instanceTurn_confined {B : BushelSpec} (L : StateLayout B) (F : Footprint B L)
    (base : Nat) (p : B.Params) (x : B.Call) :
    Necessity.Confined (fun key => ∃ k ∈ F.mask x.2, key = base + k)
      (instanceTurn L base p x) where
  frame := by
    intro w key hP
    show (if base ≤ key ∧ key < base + L.n then
        L.get (B.next p x (L.put fun k => w (base + k))) (key - base) else w key) = w key
    split
    · rename_i hr
      have hk : key - base ∉ F.mask x.2 := fun hm => hP ⟨key - base, hm, by omega⟩
      rw [F.frame x p _ _ hk, L.get_put _ _ (by omega)]
      show w (base + (key - base)) = w key
      rw [show base + (key - base) = key by omega]
    · rfl
  local_ := by
    intro w w' hag key hP
    obtain ⟨k, hk, rfl⟩ := hP
    have hn := F.mask_lt x.2 k hk
    have hr : base ≤ base + k ∧ base + k < base + L.n := ⟨by omega, by omega⟩
    show (if base ≤ base + k ∧ base + k < base + L.n then
        L.get (B.next p x (L.put fun j => w (base + j))) (base + k - base) else w (base + k)) =
      (if base ≤ base + k ∧ base + k < base + L.n then
        L.get (B.next p x (L.put fun j => w' (base + j))) (base + k - base) else w' (base + k))
    rw [ite_pos' hr, ite_pos' hr, Nat.add_sub_cancel_left]
    refine F.local_ x p _ _ (fun j hj => ?_) k hk
    rw [L.get_put _ _ (F.mask_lt _ _ hj), L.get_put _ _ (F.mask_lt _ _ hj)]
    exact hag (base + j) ⟨j, hj, rfl⟩

/-- **Calls with disjoint footprints commute.** Two calls, of any two bushels, placed anywhere
in a keyed store, whose footprints share no key, give the same store in either order. -/
theorem disjoint_bushel_footprints_commute {B₁ B₂ : BushelSpec} (L₁ : StateLayout B₁)
    (L₂ : StateLayout B₂) (F₁ : Footprint B₁ L₁) (F₂ : Footprint B₂ L₂) (b₁ b₂ : Nat)
    (p₁ : B₁.Params) (p₂ : B₂.Params) (x₁ : B₁.Call) (x₂ : B₂.Call)
    (hdisj : ∀ k₁ ∈ F₁.mask x₁.2, ∀ k₂ ∈ F₂.mask x₂.2, b₁ + k₁ ≠ b₂ + k₂) (w : Store) :
    instanceTurn L₁ b₁ p₁ x₁ (instanceTurn L₂ b₂ p₂ x₂ w) =
      instanceTurn L₂ b₂ p₂ x₂ (instanceTurn L₁ b₁ p₁ x₁ w) :=
  Necessity.disjoint_turns_commute (instanceTurn_confined L₁ F₁ b₁ p₁ x₁)
    (instanceTurn_confined L₂ F₂ b₂ p₂ x₂)
    (fun _ h₁ h₂ => by
      obtain ⟨k₁, hk₁, e₁⟩ := h₁
      obtain ⟨k₂, hk₂, e₂⟩ := h₂
      exact hdisj k₁ hk₁ k₂ hk₂ (e₁.symm.trans e₂)) w

/-- **Calls on distinct objects commute.** Two objects whose fields occupy disjoint key ranges:
every call of one commutes with every call of the other, whatever the operations. -/
theorem distinct_instances_commute {B₁ B₂ : BushelSpec} (L₁ : StateLayout B₁)
    (L₂ : StateLayout B₂) (b₁ b₂ : Nat) (hsep : b₁ + L₁.n ≤ b₂) (p₁ : B₁.Params)
    (p₂ : B₂.Params) (x₁ : B₁.Call) (x₂ : B₂.Call) (w : Store) :
    instanceTurn L₁ b₁ p₁ x₁ (instanceTurn L₂ b₂ p₂ x₂ w) =
      instanceTurn L₂ b₂ p₂ x₂ (instanceTurn L₁ b₁ p₁ x₁ w) :=
  disjoint_bushel_footprints_commute L₁ L₂ (Footprint.full L₁) (Footprint.full L₂) b₁ b₂ p₁ p₂
    x₁ x₂ (fun k₁ h₁ k₂ _ => by
      have := List.mem_range.mp h₁
      omega) w

/-! ## The revocation set: one field per limb -/

open Examples

def revLayout : StateLayout RevocationSetBushel where
  depth := 2
  n := 4
  hn := by decide
  get := fun s k => if h : k < 4 then s ⟨k, h⟩ else 0#64
  put := fun w i => w i.val
  get_put := fun w k hk => by simp [hk]
  put_get := fun s => by
    funext i
    simp [i.isLt]
  get_out := fun s k hk => by
    have h : ¬ k < 4 := by omega
    simp [h]
  put_congr := fun w w' h => funext fun i => h i.val i.isLt

/-- `revoke` touches the one limb it names. -/
def revFootprint : Footprint RevocationSetBushel revLayout where
  mask := fun o => [o.limb.val]
  mask_lt := fun o k hk => by
    have e : k = o.limb.val := by simpa using hk
    subst e
    exact o.limb.isLt
  frame := by
    intro x p s k hk
    have hne : k ≠ x.2.limb.val := by simpa using hk
    show (if h : k < 4 then revJoin s x.2.limb x.2.mask ⟨k, h⟩ else 0#64) =
      (if h : k < 4 then s ⟨k, h⟩ else 0#64)
    by_cases h : k < 4
    · have hf : (⟨k, h⟩ : Fin 4) ≠ x.2.limb := fun e => hne (congrArg Fin.val e)
      simp [h, revJoin, hf]
    · simp [h]
  local_ := by
    intro x p s₁ s₂ hag k hk
    have e : k = x.2.limb.val := by simpa using hk
    subst e
    have h := hag x.2.limb.val (by simp)
    have hs : s₁ x.2.limb = s₂ x.2.limb := by simpa [revLayout] using h
    show (if h : x.2.limb.val < 4 then revJoin s₁ x.2.limb x.2.mask ⟨x.2.limb.val, h⟩ else 0#64) =
      (if h : x.2.limb.val < 4 then revJoin s₂ x.2.limb x.2.mask ⟨x.2.limb.val, h⟩ else 0#64)
    simp [revJoin, hs]

/-- **Revocations in different limbs commute by footprint**, in any store and at any base. -/
theorem revoke_distinct_limbs_commute (base : Nat) (x y : RevocationSetBushel.Call)
    (h : x.2.limb ≠ y.2.limb) (w : Store) :
    instanceTurn revLayout base () x (instanceTurn revLayout base () y w) =
      instanceTurn revLayout base () y (instanceTurn revLayout base () x w) :=
  disjoint_bushel_footprints_commute revLayout revLayout revFootprint revFootprint base base () ()
    x y (fun k₁ h₁ k₂ h₂ e => by
      have e₁ : k₁ = x.2.limb.val := by simpa [revFootprint] using h₁
      have e₂ : k₂ = y.2.limb.val := by simpa [revFootprint] using h₂
      exact h (Fin.ext (by omega))) w

/-! ## The tab escrow: eight fields -/

def tabLayout : StateLayout TabEscrowBushel where
  depth := 3
  n := 8
  hn := by decide
  get := fun s k => (tabCells s).getD k 0#64
  put := fun w => ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7⟩
  get_put := fun w k hk =>
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
    | k + 8, h => absurd h (by omega)
  put_get := fun _ => rfl
  get_out := fun s k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
    rfl
  put_congr := fun w w' h => by
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
      h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- **A payee can be shown the escrow's `settled` field and nothing else**: the opening of
field `4` verifies against the escrow's commitment, and any opening of field `4` that verifies
shows the escrow's `settled`, or the hashes collide. -/
theorem tab_open_settled {D : Type} (leaf : BitVec 64 → D) (node : D → D → D) (s : TabState) :
    (∀ e ∈ tabLayout.openFields leaf node s [4],
      mfold leaf node 3 e.1 e.2.1 e.2.2 = some (tabLayout.commit leaf node s)) ∧
    ∀ v path, mfold leaf node 3 4 v path = some (tabLayout.commit leaf node s) →
      v = s.settled ∨ MerkleCollision leaf node :=
  ⟨tabLayout.openFields_verify leaf node s [4] (by decide),
    fun v path h => tabLayout.open_binding leaf node s 4 v path (by decide) h⟩

/-- Two escrows side by side in one store: every call on one commutes with every call on the
other. -/
theorem tab_instances_commute (p₁ p₂ : TabParams) (x₁ x₂ : TabEscrowBushel.Call) (w : Store) :
    instanceTurn tabLayout 0 p₁ x₁ (instanceTurn tabLayout 8 p₂ x₂ w) =
      instanceTurn tabLayout 8 p₂ x₂ (instanceTurn tabLayout 0 p₁ x₁ w) :=
  distinct_instances_commute tabLayout tabLayout 0 8 (by decide) p₁ p₂ x₁ x₂ w

#print axioms disjoint_bushel_footprints_commute
#print axioms mfold_binding
#print axioms updateFields_sound_step

end PanZk.Bushel

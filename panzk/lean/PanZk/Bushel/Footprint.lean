import Dsig.Prelude.CollisionIn
import PanZk.Bushel.Examples
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Bushel.Footprint` — openable state and the fields an operation touches

The state of an object is committed field by field, so that a holder can open some fields
without the rest, and an operation declares which fields it reads and which it writes.

* **A keyed commitment.** `mroot` is a binary Merkle root over `2 ^ depth` word cells, for any
  leaf and node hash. `mpath` is the opening of one cell and `mfold` recomputes a root from a
  cell, its value and a path. `mfold_mpath`: an honest opening verifies. `mfold_binding`: an
  opening that verifies against the root of `w` shows `w`'s value and is `w`'s path, or the two
  hashes collide (`MerkleCollision`, an explicit witness). `mfold_update`: the root after
  writing one cell is computed from that cell's old path alone.
* **`StateLayout B`** places the fields of `B`'s state in cells. `openFields` opens a list of
  fields against `commit`, and `updateFields` is the verifier's side of a partial update: each
  entry is checked against the running root and advances it. `openFields_verify` and
  `updateFields_proveUpdates` are their completeness; `updateFields_sound` is the soundness of a
  batch of any length against a committed store: an accepted batch is the honest prover's batch
  for the writes it names, entry for entry, and ends at the root of the written store, or the
  hashes collide.
* **`Footprint B L`** gives each operation two lists of fields, `reads` and `writes`, with two
  proofs: fields outside the writes are unchanged, and the written fields after the call depend
  only on the read fields before. A field an operation may leave as it was or overwrite is in
  both.
* **`instanceTurn_confined`**: the call of an object placed at `base` in a keyed store is
  `Necessity.ConfinedRW` on the keys of its reads and writes. So
  **`disjoint_rw_footprints_commute`**: two calls, of any two bushels, commute as store
  transformers when neither writes a key the other reads or writes. Two calls that read a key
  in common and write apart commute. `disjoint_bushel_footprints_commute` is the case where the
  calls touch no key in common, `revoke_distinct_limbs_commute` the instance inside one object
  and `distinct_instances_commute` the instance across two objects, where every operation
  commutes with every operation of the other.

`settle` and `roll` of the escrow both read `closed`, `payer` and nothing the other writes:
`tab_settle_roll_commute`. With one list per operation their footprints would meet at `closed`
(`tab_settle_roll_share_a_read`) and say nothing. `expire` writes `closed`, which both read, so
it commutes with neither by footprint; that is the fact, not a gap in the footprints. -/

namespace PanZk.Bushel

set_option autoImplicit false

open PanZk.Layerless

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-! ## A binary Merkle commitment to word cells -/

section Merkle

variable {D V : Type} (leaf : V → D) (node : D → D → D)

/-- The root over cells `0 .. 2 ^ d - 1` of `w`. -/
def mroot : (d : Nat) → (Nat → V) → D
  | 0, w => leaf (w 0)
  | d + 1, w => node (mroot d w) (mroot d fun i => w (2 ^ d + i))

/-- The opening of cell `k`: the sibling roots, from the top down. -/
def mpath : (d : Nat) → (Nat → V) → Nat → List D
  | 0, _, _ => []
  | d + 1, w, k =>
    if k < 2 ^ d then (mroot leaf node d fun i => w (2 ^ d + i)) :: mpath d w k
    else mroot leaf node d w :: mpath d (fun i => w (2 ^ d + i)) (k - 2 ^ d)

/-- The root a cell, its value and a path determine; `none` when the path has the wrong length. -/
def mfold : (d : Nat) → Nat → V → List D → Option D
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

/-- The `(left, right)` pairs `mfold leaf node d k v path` passes to `node`. -/
def mfoldNodeInputs : Nat → Nat → V → List D → List (D × D)
  | 0, _, _, _ => []
  | _ + 1, _, _, [] => []
  | d + 1, k, v, sib :: rest =>
    if k < 2 ^ d then
      match mfold leaf node d k v rest with
      | some hh => (hh, sib) :: mfoldNodeInputs d k v rest
      | none => mfoldNodeInputs d k v rest
    else
      match mfold leaf node d (k - 2 ^ d) v rest with
      | some hh => (sib, hh) :: mfoldNodeInputs d (k - 2 ^ d) v rest
      | none => mfoldNodeInputs d (k - 2 ^ d) v rest

/-- The `(left, right)` pairs along the path of `k` in `mroot leaf node d w`. -/
def mpathNodeInputs : Nat → (Nat → V) → Nat → List (D × D)
  | 0, _, _ => []
  | d + 1, w, k =>
    (mroot leaf node d w, mroot leaf node d (fun i => w (2 ^ d + i))) ::
      if k < 2 ^ d then mpathNodeInputs d w k
      else mpathNodeInputs d (fun i => w (2 ^ d + i)) (k - 2 ^ d)

/-- Located Merkle collision: either `leaf` collides among `lqs`, or `node` collides among `nqs`. -/
def MerkleCollisionIn (lqs : List V) (nqs : List (D × D)) : Prop :=
  Dsig.CollisionIn leaf lqs ∨ Dsig.CollisionIn (fun p => node p.1 p.2) nqs

theorem MerkleCollisionIn.mono {leaf : V → D} {node : D → D → D}
    {lqs lqs' : List V} {nqs nqs' : List (D × D)}
    (h : MerkleCollisionIn leaf node lqs nqs)
    (hl : ∀ x ∈ lqs, x ∈ lqs') (hn : ∀ p ∈ nqs, p ∈ nqs') :
    MerkleCollisionIn leaf node lqs' nqs' :=
  h.imp (fun c => c.mono hl) (fun c => c.mono hn)

theorem MerkleCollisionIn.of_id {D : Type} {node : D → D → D}
    {lqs : List D} {nqs : List (D × D)}
    (h : MerkleCollisionIn (id : D → D) node lqs nqs) :
    Dsig.CollisionIn (fun p => node p.1 p.2) nqs := by
  rcases h with ⟨x, _, y, _, hne, heq⟩ | hn
  · exact absurd heq hne
  · exact hn

/-- Write `v` to cell `k`. -/
def upd (w : Nat → V) (k : Nat) (v : V) : Nat → V :=
  fun i => if i = k then v else w i

theorem mroot_congr (d : Nat) : ∀ (w w' : Nat → V), (∀ i, i < 2 ^ d → w i = w' i) →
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
theorem mfold_mpath (d : Nat) : ∀ (w : Nat → V) (k : Nat), k < 2 ^ d →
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
`w`'s value and `w`'s path at that cell, or `leaf` collides on `[v, w k]` or `node` collides among
the node pairs folded for them. -/
theorem mfold_binding (d : Nat) : ∀ (w : Nat → V) (k : Nat) (v : V)
    (path : List D), k < 2 ^ d → mfold leaf node d k v path = some (mroot leaf node d w) →
    (v = w k ∧ path = mpath leaf node d w k) ∨
      MerkleCollisionIn leaf node [v, w k]
        (mfoldNodeInputs leaf node d k v path ++ mpathNodeInputs leaf node d w k) := by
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
      · exact .inr (.inl ⟨v, List.mem_cons_self, w 0, List.mem_cons_of_mem _ List.mem_cons_self, hv, h⟩)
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
            · exact .inr (hc.mono (fun _ hx => hx) fun p hp => by
                simp only [mfoldNodeInputs, mpathNodeInputs, hlt, ↓reduceIte, hm, List.mem_append, List.mem_cons] at hp ⊢
                rcases hp with hp | hp
                · exact .inl (.inr hp)
                · exact .inr (.inr hp))
          · exact .inr (.inr ⟨(hh, sib),
              List.mem_append_left _ (by simp [mfoldNodeInputs, hlt, hm]),
              (mroot leaf node d w, mroot leaf node d (fun i => w (2 ^ d + i))),
              List.mem_append_right _ (by simp [mpathNodeInputs]),
              by simpa [Prod.mk.injEq] using he, h⟩)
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
            · exact .inr (hc.mono (fun _ hx => by simpa [e] using hx) fun p hp => by
                simp only [mfoldNodeInputs, mpathNodeInputs, hlt, ↓reduceIte, hm, List.mem_append, List.mem_cons] at hp ⊢
                rcases hp with hp | hp
                · exact .inl (.inr hp)
                · exact .inr (.inr hp))
          · exact .inr (.inr ⟨(sib, hh),
              List.mem_append_left _ (by simp [mfoldNodeInputs, hlt, hm]),
              (mroot leaf node d w, mroot leaf node d (fun i => w (2 ^ d + i))),
              List.mem_append_right _ (by simp [mpathNodeInputs]),
              by simpa [Prod.mk.injEq] using he, h⟩)

/-- **A partial update needs one path.** The root after writing `v` to cell `k` is what `v` and
the old path of `k` determine; no other cell is read. -/
theorem mfold_update (d : Nat) : ∀ (w : Nat → V) (k : Nat) (v : V), k < 2 ^ d →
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
def updAll (w : Nat → V) : List (Nat × V) → Nat → V
  | [] => w
  | (k, v) :: r => updAll (upd w k v) r

/-- The prover's side of a partial update: for each write, the old value and the path against
the store as the earlier writes left it. -/
def proveUpdates (d : Nat) (w : Nat → V) :
    List (Nat × V) → List (Nat × V × V × List D)
  | [] => []
  | (k, v) :: r => (k, w k, v, mpath leaf node d w k) :: proveUpdates d (upd w k v) r

variable [DecidableEq D]

/-- **The verifier's side of a partial update.** Each entry `(k, old, new, path)` must open
`old` at `k` against the running root; the root then advances to the one `new` and the same path
determine. -/
def updateFields (d : Nat) : D → List (Nat × V × V × List D) → Option D
  | root, [] => some root
  | root, (k, old, new, path) :: rest =>
    if mfold leaf node d k old path = some root then
      match mfold leaf node d k new path with
      | some root' => updateFields d root' rest
      | none => none
    else none

/-- The honest prover's updates are accepted and end at the root of the written store. -/
theorem updateFields_proveUpdates (d : Nat) : ∀ (kvs : List (Nat × V))
    (w : Nat → V), (∀ e ∈ kvs, e.1 < 2 ^ d) →
    updateFields leaf node d (mroot leaf node d w) (proveUpdates leaf node d w kvs) =
      some (mroot leaf node d (updAll w kvs))
  | [], _, _ => rfl
  | (k, v) :: r, w, h => by
    have hk : k < 2 ^ d := h (k, v) List.mem_cons_self
    simp only [proveUpdates, updateFields, updAll, mfold_mpath leaf node d w k hk,
      mfold_update leaf node d w k v hk, ↓reduceIte]
    exact updateFields_proveUpdates d r _ fun e he => h e (List.mem_cons_of_mem _ he)

/-- The leaf values compared while checking `entries` against `w`. -/
def updateLeafInputs (w : Nat → V) : List (Nat × V × V × List D) → List V
  | [] => []
  | (k, old, new, _) :: rest => old :: w k :: updateLeafInputs (upd w k new) rest

/-- The node pairs hashed while checking `entries` against `w`. -/
def updateNodeInputs (d : Nat) (w : Nat → V) : List (Nat × V × V × List D) → List (D × D)
  | [] => []
  | (k, old, new, path) :: rest =>
    mfoldNodeInputs leaf node d k old path ++ mpathNodeInputs leaf node d w k ++
      updateNodeInputs d (upd w k new) rest

/-- **An accepted batch is the batch of the committed store**, or the hashes collide among the
leaves and node pairs hashed for `w` and `entries`. If the verifier accepts a list of entries of
any length against the root of `w`, then the entries are exactly what the honest prover sends for
the writes they name (each old value is the value in the store as the earlier writes left it, each
path is that store's path) and the final root is the root of `w` with those writes applied in
order. -/
theorem updateFields_sound (d : Nat) :
    ∀ (entries : List (Nat × V × V × List D)) (w : Nat → V) (root' : D),
    (∀ e ∈ entries, e.1 < 2 ^ d) →
    updateFields leaf node d (mroot leaf node d w) entries = some root' →
    (entries = proveUpdates leaf node d w (entries.map fun e => (e.1, e.2.2.1)) ∧
        root' = mroot leaf node d (updAll w (entries.map fun e => (e.1, e.2.2.1)))) ∨
      MerkleCollisionIn leaf node (updateLeafInputs w entries)
        (updateNodeInputs leaf node d w entries)
  | [], w, root', _, h => by
    simp only [updateFields, Option.some.injEq] at h
    exact .inl ⟨rfl, h.symm⟩
  | (k, old, new, path) :: rest, w, root', hk, h => by
    have hk0 : k < 2 ^ d := hk (k, old, new, path) List.mem_cons_self
    simp only [updateFields] at h
    split at h
    · rename_i ho
      rcases mfold_binding leaf node d w k old path hk0 ho with ⟨hv, hp⟩ | hc
      · rw [hp, mfold_update leaf node d w k new hk0] at h
        have h' : updateFields leaf node d (mroot leaf node d (upd w k new)) rest = some root' := h
        rcases updateFields_sound d rest (upd w k new) root'
            (fun e he => hk e (List.mem_cons_of_mem _ he)) h' with ⟨he, hr⟩ | hc
        · refine .inl ⟨?_, hr⟩
          show (k, old, new, path) :: rest =
            (k, w k, new, mpath leaf node d w k) ::
              proveUpdates leaf node d (upd w k new) (rest.map fun e => (e.1, e.2.2.1))
          rw [hv, hp, ← he]
        · exact .inr (hc.mono
            (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
            (fun _ hp => List.mem_append_right _ hp))
      · exact .inr (hc.mono
          (fun _ hx => by
            simp only [updateLeafInputs, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
            rcases hx with rfl | rfl
            · exact .inl rfl
            · exact .inr (.inl rfl))
          (fun _ hp => List.mem_append_left _ hp))
    · cases h

/-- The old values of an accepted batch are the values of the committed store: the first entry
reads `w`, or `leaf` collides on `[old, w k]` or `node` collides along that path. -/
theorem updateFields_sound_head (d : Nat) (w : Nat → V) (k : Nat) (old new : V)
    (path : List D) (rest : List (Nat × V × V × List D)) (root' : D)
    (hk : ∀ e ∈ (k, old, new, path) :: rest, e.1 < 2 ^ d)
    (h : updateFields leaf node d (mroot leaf node d w) ((k, old, new, path) :: rest) =
      some root') :
    old = w k ∨ MerkleCollisionIn leaf node [old, w k]
      (mfoldNodeInputs leaf node d k old path ++ mpathNodeInputs leaf node d w k) := by
  simp only [updateFields] at h
  split at h
  · rename_i ho
    exact (mfold_binding leaf node d w k old path (hk _ List.mem_cons_self) ho).imp (·.1) id
  · cases h

/-! ### A reader with the store and the input records

A record indexed by a digest supplies the input that was hashed. It need not be
trusted. Each input is checked against its own digest, separately for leaves and
nodes. Repeated queries are allowed. -/

def merkleLogChecks [DecidableEq V] (leaves : D → Option V) (nodes : D → Option (D × D))
    (lqs : List V) (nqs : List (D × D)) : Bool :=
  lqs.all (fun v => decide (leaves (leaf v) = some v)) &&
    nqs.all (fun p => decide (nodes (node p.1 p.2) = some p))

theorem merkleLogChecks_sound [DecidableEq V] {leaves : D → Option V} {nodes : D → Option (D × D)}
    {lqs : List V} {nqs : List (D × D)} (h : merkleLogChecks leaf node leaves nodes lqs nqs = true) :
    ¬ MerkleCollisionIn leaf node lqs nqs := by
  simp only [merkleLogChecks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rintro (⟨x, hx, y, hy, ne, e⟩ | ⟨x, hx, y, hy, ne, e⟩)
  · exact ne (Option.some.inj ((h.1 x hx).symm.trans ((congrArg leaves e).trans (h.1 y hy))))
  · exact ne (Option.some.inj ((h.2 x hx).symm.trans ((congrArg nodes e).trans (h.2 y hy))))

/-- Replaying the logged leaves and nodes against the successive stores removes
the exceptional case of `updateFields_sound` for this batch. -/
theorem updateFields_of_checked_log [DecidableEq V] (d : Nat)
    (entries : List (Nat × V × V × List D)) (w : Nat → V) (root' : D)
    (hk : ∀ e ∈ entries, e.1 < 2 ^ d)
    (run : updateFields leaf node d (mroot leaf node d w) entries = some root')
    {leaves : D → Option V} {nodes : D → Option (D × D)}
    (log : merkleLogChecks leaf node leaves nodes (updateLeafInputs w entries)
      (updateNodeInputs leaf node d w entries) = true) :
    entries = proveUpdates leaf node d w (entries.map fun e => (e.1, e.2.2.1)) ∧
      root' = mroot leaf node d (updAll w (entries.map fun e => (e.1, e.2.2.1))) :=
  (updateFields_sound leaf node d entries w root' hk run).resolve_right (merkleLogChecks_sound leaf node log)

/-- Two writes of the same cell. The second path is checked against the intermediate
store. The first node record alone does not cover the second write. -/
theorem two_writes_check :
    let w : Nat → Nat := fun i => i + 1
    let node := fun a b : Nat => 10 * a + b
    let es := proveUpdates id node 1 w [(0, 3), (0, 4)]
    let check := fun nodes => merkleLogChecks id node some nodes (updateLeafInputs w es)
      (updateNodeInputs id node 1 w es)
    updateFields id node 1 (mroot id node 1 w) es = some 42 ∧
      check (fun d => some (d / 10, d % 10)) = true ∧
      check (fun d => if d = 12 then some (1, 2) else none) = false := by decide

#assert_std_axioms merkleLogChecks_sound updateFields_of_checked_log two_writes_check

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

/-- **An opened field is the state's field**, or the hashes collide along its path. -/
theorem open_binding (L : StateLayout B) (s : B.State) (k : Nat) (v : BitVec 64) (path : List D)
    (hk : k < 2 ^ L.depth)
    (h : mfold leaf node L.depth k v path = some (L.commit leaf node s)) :
    v = L.get s k ∨ MerkleCollisionIn leaf node [v, L.get s k]
      (mfoldNodeInputs leaf node L.depth k v path ++ mpathNodeInputs leaf node L.depth (L.get s) k) :=
  (mfold_binding leaf node L.depth (L.get s) k v path hk h).imp (fun h => h.1) id

end StateLayout

/-! ## Footprints -/

/-- The fields each operation of `B` reads and the fields it writes, with the two proofs that
make the lists mean that. -/
structure Footprint (B : BushelSpec) (L : StateLayout B) where
  reads : B.Op → List Nat
  writes : B.Op → List Nat
  reads_lt : ∀ o k, k ∈ reads o → k < L.n
  writes_lt : ∀ o k, k ∈ writes o → k < L.n
  /-- Fields outside the writes are unchanged. -/
  frame : ∀ (x : B.Call) p s k, k ∉ writes x.2 → L.get (B.next p x s) k = L.get s k
  /-- The written fields after the call depend only on the read fields before. -/
  local_ : ∀ (x : B.Call) p s₁ s₂, (∀ k ∈ reads x.2, L.get s₁ k = L.get s₂ k) →
    ∀ k ∈ writes x.2, L.get (B.next p x s₁) k = L.get (B.next p x s₂) k

/-- The fields an operation reads or writes. -/
def Footprint.touched {B : BushelSpec} {L : StateLayout B} (F : Footprint B L) (o : B.Op) :
    List Nat :=
  F.reads o ++ F.writes o

/-- Every operation reads and writes at most every field: the footprint any layout has. -/
def Footprint.full {B : BushelSpec} (L : StateLayout B) : Footprint B L where
  reads := fun _ => List.range L.n
  writes := fun _ => List.range L.n
  reads_lt := fun _ _ hk => List.mem_range.mp hk
  writes_lt := fun _ _ hk => List.mem_range.mp hk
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

/-- **A call is confined to its footprint.** Keys outside its writes are unchanged, and the keys
it writes depend, after the call, only on the keys it reads before. -/
theorem instanceTurn_confined {B : BushelSpec} (L : StateLayout B) (F : Footprint B L)
    (base : Nat) (p : B.Params) (x : B.Call) :
    Necessity.ConfinedRW (fun key => ∃ k ∈ F.reads x.2, key = base + k)
      (fun key => ∃ k ∈ F.writes x.2, key = base + k) (instanceTurn L base p x) where
  frame := by
    intro w key hP
    show (if base ≤ key ∧ key < base + L.n then
        L.get (B.next p x (L.put fun k => w (base + k))) (key - base) else w key) = w key
    split
    · rename_i hr
      have hk : key - base ∉ F.writes x.2 := fun hm => hP ⟨key - base, hm, by omega⟩
      rw [F.frame x p _ _ hk, L.get_put _ _ (by omega)]
      show w (base + (key - base)) = w key
      rw [show base + (key - base) = key by omega]
    · rfl
  local_ := by
    intro w w' hag key hP
    obtain ⟨k, hk, rfl⟩ := hP
    have hn := F.writes_lt x.2 k hk
    have hr : base ≤ base + k ∧ base + k < base + L.n := ⟨by omega, by omega⟩
    show (if base ≤ base + k ∧ base + k < base + L.n then
        L.get (B.next p x (L.put fun j => w (base + j))) (base + k - base) else w (base + k)) =
      (if base ≤ base + k ∧ base + k < base + L.n then
        L.get (B.next p x (L.put fun j => w' (base + j))) (base + k - base) else w' (base + k))
    rw [ite_pos' hr, ite_pos' hr, Nat.add_sub_cancel_left]
    refine F.local_ x p _ _ (fun j hj => ?_) k hk
    rw [L.get_put _ _ (F.reads_lt _ _ hj), L.get_put _ _ (F.reads_lt _ _ hj)]
    exact hag (base + j) ⟨j, hj, rfl⟩

/-- **Calls commute when neither writes what the other reads or writes.** Two calls, of any two
bushels, placed anywhere in a keyed store, give the same store in either order as soon as no
key written by one is read or written by the other. Keys both only read do not matter. -/
theorem disjoint_rw_footprints_commute {B₁ B₂ : BushelSpec} (L₁ : StateLayout B₁)
    (L₂ : StateLayout B₂) (F₁ : Footprint B₁ L₁) (F₂ : Footprint B₂ L₂) (b₁ b₂ : Nat)
    (p₁ : B₁.Params) (p₂ : B₂.Params) (x₁ : B₁.Call) (x₂ : B₂.Call)
    (h₁ : ∀ k₁ ∈ F₁.writes x₁.2, ∀ k₂ ∈ F₂.touched x₂.2, b₁ + k₁ ≠ b₂ + k₂)
    (h₂ : ∀ k₂ ∈ F₂.writes x₂.2, ∀ k₁ ∈ F₁.touched x₁.2, b₁ + k₁ ≠ b₂ + k₂) (w : Store) :
    instanceTurn L₁ b₁ p₁ x₁ (instanceTurn L₂ b₂ p₂ x₂ w) =
      instanceTurn L₂ b₂ p₂ x₂ (instanceTurn L₁ b₁ p₁ x₁ w) :=
  Necessity.rw_disjoint_turns_commute (instanceTurn_confined L₁ F₁ b₁ p₁ x₁)
    (instanceTurn_confined L₂ F₂ b₂ p₂ x₂)
    (fun _ hw =>
      let ⟨k₁, hk₁, e₁⟩ := hw
      ⟨fun ⟨k₂, hk₂, e₂⟩ => h₁ k₁ hk₁ k₂ (List.mem_append_left _ hk₂) (e₁.symm.trans e₂),
        fun ⟨k₂, hk₂, e₂⟩ => h₁ k₁ hk₁ k₂ (List.mem_append_right _ hk₂) (e₁.symm.trans e₂)⟩)
    (fun _ hw =>
      let ⟨k₂, hk₂, e₂⟩ := hw
      ⟨fun ⟨k₁, hk₁, e₁⟩ => h₂ k₂ hk₂ k₁ (List.mem_append_left _ hk₁) (e₁.symm.trans e₂),
        fun ⟨k₁, hk₁, e₁⟩ => h₂ k₂ hk₂ k₁ (List.mem_append_right _ hk₁) (e₁.symm.trans e₂)⟩) w

/-- **Calls that touch no key in common commute.** -/
theorem disjoint_bushel_footprints_commute {B₁ B₂ : BushelSpec} (L₁ : StateLayout B₁)
    (L₂ : StateLayout B₂) (F₁ : Footprint B₁ L₁) (F₂ : Footprint B₂ L₂) (b₁ b₂ : Nat)
    (p₁ : B₁.Params) (p₂ : B₂.Params) (x₁ : B₁.Call) (x₂ : B₂.Call)
    (hdisj : ∀ k₁ ∈ F₁.touched x₁.2, ∀ k₂ ∈ F₂.touched x₂.2, b₁ + k₁ ≠ b₂ + k₂) (w : Store) :
    instanceTurn L₁ b₁ p₁ x₁ (instanceTurn L₂ b₂ p₂ x₂ w) =
      instanceTurn L₂ b₂ p₂ x₂ (instanceTurn L₁ b₁ p₁ x₁ w) :=
  disjoint_rw_footprints_commute L₁ L₂ F₁ F₂ b₁ b₂ p₁ p₂ x₁ x₂
    (fun k₁ h₁ k₂ h₂ => hdisj k₁ (List.mem_append_right _ h₁) k₂ h₂)
    (fun k₂ h₂ k₁ h₁ => hdisj k₁ h₁ k₂ (List.mem_append_right _ h₂)) w

/-- **Calls on distinct objects commute.** Two objects whose fields occupy disjoint key ranges:
every call of one commutes with every call of the other, whatever the operations. -/
theorem distinct_instances_commute {B₁ B₂ : BushelSpec} (L₁ : StateLayout B₁)
    (L₂ : StateLayout B₂) (b₁ b₂ : Nat) (hsep : b₁ + L₁.n ≤ b₂) (p₁ : B₁.Params)
    (p₂ : B₂.Params) (x₁ : B₁.Call) (x₂ : B₂.Call) (w : Store) :
    instanceTurn L₁ b₁ p₁ x₁ (instanceTurn L₂ b₂ p₂ x₂ w) =
      instanceTurn L₂ b₂ p₂ x₂ (instanceTurn L₁ b₁ p₁ x₁ w) :=
  disjoint_bushel_footprints_commute L₁ L₂ (Footprint.full L₁) (Footprint.full L₂) b₁ b₂ p₁ p₂
    x₁ x₂ (fun k₁ h₁ k₂ _ => by
      have : k₁ < L₁.n := by
        rcases List.mem_append.mp h₁ with h | h <;> exact List.mem_range.mp h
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
  reads := fun o => [o.limb.val]
  writes := fun o => [o.limb.val]
  reads_lt := fun o k hk => by
    have e : k = o.limb.val := by simpa using hk
    subst e
    exact o.limb.isLt
  writes_lt := fun o k hk => by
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
      have e₁ : k₁ = x.2.limb.val := by simpa [revFootprint, Footprint.touched] using h₁
      have e₂ : k₂ = y.2.limb.val := by simpa [revFootprint, Footprint.touched] using h₂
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
      v = s.settled ∨ MerkleCollisionIn leaf node [v, tabLayout.get s 4]
        (mfoldNodeInputs leaf node 3 4 v path ++ mpathNodeInputs leaf node 3 (tabLayout.get s) 4) :=
  ⟨tabLayout.openFields_verify leaf node s [4] (by decide),
    fun v path h => tabLayout.open_binding leaf node s 4 v path (by decide) h⟩

/-- Two escrows side by side in one store: every call on one commutes with every call on the
other. -/
theorem tab_instances_commute (p₁ p₂ : TabParams) (x₁ x₂ : TabEscrowBushel.Call) (w : Store) :
    instanceTurn tabLayout 0 p₁ x₁ (instanceTurn tabLayout 8 p₂ x₂ w) =
      instanceTurn tabLayout 8 p₂ x₂ (instanceTurn tabLayout 0 p₁ x₁ w) :=
  distinct_instances_commute tabLayout tabLayout 0 8 (by decide) p₁ p₂ x₁ x₂ w

/-! ### The escrow's reads and writes -/

/-- The fields each escrow operation reads: `settle` reads `budget`, `settled`, `closed`,
`payer` and `payee`; `roll` reads `expiry`, `closed` and `payer`; `expire` reads `grace`,
`expiry`, `closed` and `payer`. -/
def tabReads : TabOp → List Nat
  | .settle _ => [1, 4, 5, 6, 7]
  | .roll _ => [3, 5, 6]
  | .expire => [2, 3, 5, 6]

/-- The one field each escrow operation writes: `settled`, `expiry`, `closed`. -/
def tabWrites : TabOp → List Nat
  | .settle _ => [4]
  | .roll _ => [3]
  | .expire => [5]

/-- What `settle` leaves in `settled`, from the fields it reads. -/
def tabSettleNew (c : AuthCtx) (tick budget settled closed payer payee : BitVec 64) : BitVec 64 :=
  if c.caller = payee ∧ c.actsFor 0 = payer then
    if closed = 0#64 then
      if settled.toNat < tick.toNat then
        if tick.toNat ≤ budget.toNat ∧ c.grant.offset.toNat ≤ settled.toNat ∧
            tick.toNat ≤ c.sliceEnd.toNat then tick
        else settled
      else settled
    else settled
  else settled

/-- What `roll` leaves in `expiry`, from the fields it reads. -/
def tabRollNew (c : AuthCtx) (e expiry closed payer : BitVec 64) : BitVec 64 :=
  if c.actsFor 1 = payer then
    if closed = 0#64 then
      if expiry.toNat ≤ e.toNat then e else expiry
    else expiry
  else expiry

/-- What `expire` leaves in `closed`, from the fields it reads. -/
def tabExpireNew (c : AuthCtx) (grace expiry closed payer : BitVec 64) : BitVec 64 :=
  if c.actsFor 2 = payer then
    if closed = 0#64 then
      if expiry.toNat ≤ c.verifiedEra.toNat ∧ grace.toNat ≤ (c.verifiedEra - expiry).toNat then
        1#64
      else closed
    else closed
  else closed

theorem tab_next_settle (p : TabParams) (c : AuthCtx) (s : TabState) (tick : BitVec 64) :
    TabEscrowBushel.next p (c, .settle tick) s =
      { s with settled := tabSettleNew c tick s.budget s.settled s.closed s.payer s.payee } := by
  obtain ⟨asset, budget, grace, expiry, settled, closed, payer, payee⟩ := s
  show stepNext tabStepP p (c, .settle tick) _ = _
  simp only [stepNext, tabStepP, tabStep, tabSettleNew]
  by_cases h1 : c.caller = payee ∧ c.actsFor 0 = payer
  · simp only [ite_pos' h1]
    by_cases h2 : closed = 0#64
    · simp only [ite_pos' h2]
      by_cases h3 : settled.toNat < tick.toNat
      · simp only [ite_pos' h3]
        by_cases h4 : tick.toNat ≤ budget.toNat ∧ c.grant.offset.toNat ≤ settled.toNat ∧
            tick.toNat ≤ c.sliceEnd.toNat
        · simp only [ite_pos' h4]
        · simp only [ite_neg' h4]
      · simp only [ite_neg' h3]
    · simp only [ite_neg' h2]
  · simp only [ite_neg' h1]

theorem tab_next_roll (p : TabParams) (c : AuthCtx) (s : TabState) (e : BitVec 64) :
    TabEscrowBushel.next p (c, .roll e) s =
      { s with expiry := tabRollNew c e s.expiry s.closed s.payer } := by
  obtain ⟨asset, budget, grace, expiry, settled, closed, payer, payee⟩ := s
  show stepNext tabStepP p (c, .roll e) _ = _
  simp only [stepNext, tabStepP, tabStep, tabRollNew]
  by_cases h1 : c.actsFor 1 = payer
  · simp only [ite_pos' h1]
    by_cases h2 : closed = 0#64
    · simp only [ite_pos' h2]
      by_cases h3 : expiry.toNat ≤ e.toNat
      · simp only [ite_pos' h3]
      · simp only [ite_neg' h3]
    · simp only [ite_neg' h2]
  · simp only [ite_neg' h1]

theorem tab_next_expire (p : TabParams) (c : AuthCtx) (s : TabState) :
    TabEscrowBushel.next p (c, .expire) s =
      { s with closed := tabExpireNew c s.grace s.expiry s.closed s.payer } := by
  obtain ⟨asset, budget, grace, expiry, settled, closed, payer, payee⟩ := s
  show stepNext tabStepP p (c, .expire) _ = _
  simp only [stepNext, tabStepP, tabStep, tabExpireNew]
  by_cases h1 : c.actsFor 2 = payer
  · simp only [ite_pos' h1]
    by_cases h2 : closed = 0#64
    · simp only [ite_pos' h2]
      by_cases h3 : expiry.toNat ≤ c.verifiedEra.toNat ∧
          grace.toNat ≤ (c.verifiedEra - expiry).toNat
      · simp only [ite_pos' h3]
      · simp only [ite_neg' h3]
    · simp only [ite_neg' h2]
  · simp only [ite_neg' h1]

/-- The escrow's footprint: each operation writes one field and reads the few its guard and its
new value depend on. -/
def tabFootprint : Footprint TabEscrowBushel tabLayout where
  reads := tabReads
  writes := tabWrites
  reads_lt := fun o k hk => by
    show k < 8
    cases o <;> simp [tabReads] at hk <;> omega
  writes_lt := fun o k hk => by
    show k < 8
    cases o <;> simp [tabWrites] at hk <;> omega
  frame := by
    rintro ⟨c, o⟩ p s k hk
    cases o with
    | settle tick =>
      have hne : k ≠ 4 := fun e => hk (by rw [e]; exact List.mem_singleton.mpr rfl)
      rw [tab_next_settle]
      match k, hne with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, h => exact absurd rfl h
      | 5, _ => rfl
      | 6, _ => rfl
      | 7, _ => rfl
      | _ + 8, _ => rfl
    | roll e =>
      have hne : k ≠ 3 := fun e => hk (by rw [e]; exact List.mem_singleton.mpr rfl)
      rw [tab_next_roll]
      match k, hne with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, h => exact absurd rfl h
      | 4, _ => rfl
      | 5, _ => rfl
      | 6, _ => rfl
      | 7, _ => rfl
      | _ + 8, _ => rfl
    | expire =>
      have hne : k ≠ 5 := fun e => hk (by rw [e]; exact List.mem_singleton.mpr rfl)
      rw [tab_next_expire]
      match k, hne with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
      | 5, h => exact absurd rfl h
      | 6, _ => rfl
      | 7, _ => rfl
      | _ + 8, _ => rfl
  local_ := by
    rintro ⟨c, o⟩ p s₁ s₂ hag k hk
    cases o with
    | settle tick =>
      have e : k = 4 := List.mem_singleton.mp hk
      subst e
      have h1 : s₁.budget = s₂.budget := hag 1 (by simp [tabReads])
      have h4 : s₁.settled = s₂.settled := hag 4 (by simp [tabReads])
      have h5 : s₁.closed = s₂.closed := hag 5 (by simp [tabReads])
      have h6 : s₁.payer = s₂.payer := hag 6 (by simp [tabReads])
      have h7 : s₁.payee = s₂.payee := hag 7 (by simp [tabReads])
      rw [tab_next_settle, tab_next_settle]
      show tabSettleNew c tick s₁.budget s₁.settled s₁.closed s₁.payer s₁.payee =
        tabSettleNew c tick s₂.budget s₂.settled s₂.closed s₂.payer s₂.payee
      rw [h1, h4, h5, h6, h7]
    | roll e =>
      have e' : k = 3 := List.mem_singleton.mp hk
      subst e'
      have h3 : s₁.expiry = s₂.expiry := hag 3 (by simp [tabReads])
      have h5 : s₁.closed = s₂.closed := hag 5 (by simp [tabReads])
      have h6 : s₁.payer = s₂.payer := hag 6 (by simp [tabReads])
      rw [tab_next_roll, tab_next_roll]
      show tabRollNew c e s₁.expiry s₁.closed s₁.payer = tabRollNew c e s₂.expiry s₂.closed s₂.payer
      rw [h3, h5, h6]
    | expire =>
      have e : k = 5 := List.mem_singleton.mp hk
      subst e
      have h2 : s₁.grace = s₂.grace := hag 2 (by simp [tabReads])
      have h3 : s₁.expiry = s₂.expiry := hag 3 (by simp [tabReads])
      have h5 : s₁.closed = s₂.closed := hag 5 (by simp [tabReads])
      have h6 : s₁.payer = s₂.payer := hag 6 (by simp [tabReads])
      rw [tab_next_expire, tab_next_expire]
      show tabExpireNew c s₁.grace s₁.expiry s₁.closed s₁.payer =
        tabExpireNew c s₂.grace s₂.expiry s₂.closed s₂.payer
      rw [h2, h3, h5, h6]

/-- Both `settle` and `roll` read `closed`: with one list of fields per operation, their
footprints meet. -/
theorem tab_settle_roll_share_a_read (tick e : BitVec 64) :
    5 ∈ tabFootprint.touched (.settle tick) ∧ 5 ∈ tabFootprint.touched (.roll e) := by
  constructor <;> simp [Footprint.touched, tabFootprint, tabReads, tabWrites]

/-- **A settlement and a lease extension on one escrow commute.** They read `closed` and `payer`
in common; `settle` writes `settled`, which `roll` does not read, and `roll` writes `expiry`,
which `settle` does not read. Whoever calls them, in any store and at any base, the order does
not matter. -/
theorem tab_settle_roll_commute (base : Nat) (p : TabParams) (c₁ c₂ : AuthCtx)
    (tick e : BitVec 64) (w : Store) :
    instanceTurn tabLayout base p (c₁, .settle tick) (instanceTurn tabLayout base p (c₂, .roll e) w) =
      instanceTurn tabLayout base p (c₂, .roll e)
        (instanceTurn tabLayout base p (c₁, .settle tick) w) :=
  disjoint_rw_footprints_commute tabLayout tabLayout tabFootprint tabFootprint base base p p
    (c₁, .settle tick) (c₂, .roll e)
    (fun k₁ h₁ k₂ h₂ => by
      simp [Footprint.touched, tabFootprint, tabReads, tabWrites] at h₁ h₂
      omega)
    (fun k₂ h₂ k₁ h₁ => by
      simp [Footprint.touched, tabFootprint, tabReads, tabWrites] at h₁ h₂
      omega) w

#assert_std_axioms disjoint_rw_footprints_commute
#assert_std_axioms mfold_binding
#assert_std_axioms updateFields_sound
#assert_std_axioms tab_settle_roll_commute

end PanZk.Bushel

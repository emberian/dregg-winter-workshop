import PanZk.Bushel.Footprint
import PanZk.Bushel.CompiledExamples
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Bushel.SparseCompile` — a compiled operation over a few cells of a large object

`compileBushelProg` compiles an operation over `ncells` cells and its circuit loads every one of
them. An object with `2 ^ depth` cells is committed by `mroot` and never loaded. A
`SparseBushelOp` binds a compiled operation to the cells of such an object it touches: slot `j`
of the operation is cell `cellMap[j]` of the object, and the indices are distinct.

* `project` reads the touched cells of a store and `scatter` writes them back.
  `scatter_of_not_mem`: every other cell is as it was.
* `verifyOpens` checks one opening per touched cell against the root, and `sparseVerify` is the
  verifier of a turn: the openings, then one `updateFields` entry for each cell of
  `writtenCells`, carrying the word the circuit left on that cell's output port.
* **`sparseBushelOp_wprg_merkle_sound`**: a satisfying trace of the compiled circuit whose input
  cells are the opened words, whose accept port is `1` and whose output cells are `post`, with a
  batch `sparseVerify` accepts against the root of `store`, shows that `BushelProg.run` on the
  projected cells commits `post` and that the new root is the root of `scatter store cellMap
  post`, or exhibits a `MerkleCollision`.
* `sparseBushelOp_wprg_reject_sound`: a trace whose accept port is `0` shows the run refused.
* `sparseBushelOp_honest_accepted`: the honest prover's openings and updates are accepted and
  end at that root.
* `mfold_some_length` and `sparseVerifyHashes_le`: an accepted path has `depth` siblings, and the
  verifier folds one path for each opened cell and two for each written cell, at most
  `3 * ncells * depth` node hashes whatever `2 ^ depth` is.

`tabSparse16` and `tabSparse20` place the ten cells of the escrow operation in objects of
`2 ^ 16` and `2 ^ 20` cells. -/

namespace PanZk.Bushel

open PanZk.Pancake
open PanZk.Compile PanZk.Compile.Proc
open PanZk.Zkvm.WordCompile
open Examples

set_option autoImplicit false

/-! ## Indexed lists -/

theorem getD_eq_getElem_nat (ks : List Nat) (j : Nat) (h : j < ks.length) :
    ks.getD j 0 = ks[j] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_mem_nat (ks : List Nat) (j : Nat) (h : j < ks.length) : ks.getD j 0 ∈ ks := by
  rw [getD_eq_getElem_nat ks j h]
  exact List.getElem_mem h

theorem exists_getD_of_mem_nat (ks : List Nat) (i : Nat) (h : i ∈ ks) :
    ∃ j, j < ks.length ∧ ks.getD j 0 = i := by
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
  exact ⟨j, hj, by rw [getD_eq_getElem_nat ks j hj, e]⟩

/-- Distinct entries sit at distinct positions. -/
theorem getD_inj_of_nodup : ∀ (ks : List Nat) (a b : Nat), ks.Nodup → a < ks.length →
    b < ks.length → ks.getD a 0 = ks.getD b 0 → a = b
  | [], _, _, _, h, _, _ => by simp at h
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | k :: ks, 0, b + 1, hnd, _, hb, e => by
    have hm := getD_mem_nat ks b (by simpa using hb)
    have e' : k = ks.getD b 0 := by simpa using e
    rw [← e'] at hm
    exact absurd hm (List.nodup_cons.mp hnd).1
  | k :: ks, a + 1, 0, hnd, ha, _, e => by
    have hm := getD_mem_nat ks a (by simpa using ha)
    have e' : ks.getD a 0 = k := by simpa using e
    rw [e'] at hm
    exact absurd hm (List.nodup_cons.mp hnd).1
  | _ :: ks, a + 1, b + 1, hnd, ha, hb, e => by
    have := getD_inj_of_nodup ks a b (List.nodup_cons.mp hnd).2 (by simpa using ha)
      (by simpa using hb) (by simpa using e)
    omega

theorem getD_map_at (store : Nat → BitVec 64) (ks : List Nat) (j : Nat) (h : j < ks.length) :
    (ks.map store).getD j 0 = store (ks.getD j 0) := by
  simp [List.getD_eq_getElem?_getD, h]

/-! ## Reading and writing the touched cells -/

/-- The words of a store at the listed cells. -/
def project {V : Type} (store : Nat → V) (cellMap : List Nat) : List V :=
  cellMap.map store

/-- Write the listed cells: `vs[j]` to cell `ks[j]`. -/
def scatter (store : Nat → BitVec 64) : List Nat → List (BitVec 64) → Nat → BitVec 64
  | [], _ => store
  | _ :: _, [] => store
  | k :: ks, v :: vs => fun i => if i = k then v else scatter store ks vs i

/-- **A cell that is not listed is as it was.** -/
theorem scatter_of_not_mem (store : Nat → BitVec 64) : ∀ (ks : List Nat) (vs : List (BitVec 64))
    (i : Nat), i ∉ ks → scatter store ks vs i = store i
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | k :: ks, v :: vs, i, h => by
    have hne : i ≠ k := fun e => h (by rw [e]; exact List.mem_cons_self)
    show (if i = k then v else scatter store ks vs i) = store i
    rw [ite_neg' hne]
    exact scatter_of_not_mem store ks vs i fun m => h (List.mem_cons_of_mem _ m)

/-- A listed cell holds its word. -/
theorem scatter_getD (store : Nat → BitVec 64) : ∀ (ks : List Nat) (vs : List (BitVec 64))
    (j : Nat), ks.Nodup → ks.length = vs.length → j < ks.length →
    scatter store ks vs (ks.getD j 0) = vs.getD j 0
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | k :: ks, v :: vs, 0, _, _, _ => by
    show (if (k :: ks).getD 0 0 = k then v else _) = (v :: vs).getD 0 0
    simp
  | k :: ks, v :: vs, j + 1, hnd, hl, hj => by
    have hj' : j < ks.length := by simpa using hj
    have hne : ks.getD j 0 ≠ k := fun e =>
      (List.nodup_cons.mp hnd).1 (by rw [← e]; exact getD_mem_nat ks j hj')
    show (if (k :: ks).getD (j + 1) 0 = k then v else scatter store ks vs ((k :: ks).getD (j + 1) 0)) =
      (v :: vs).getD (j + 1) 0
    rw [List.getD_cons_succ, List.getD_cons_succ, ite_neg' hne]
    exact scatter_getD store ks vs j (List.nodup_cons.mp hnd).2 (by simpa using hl) hj'

/-! ## Batches of writes with distinct keys -/

theorem updAll_skip {V : Type} : ∀ (kvs : List (Nat × V)) (w : Nat → V) (i : Nat),
    (∀ e ∈ kvs, e.1 ≠ i) → updAll w kvs i = w i
  | [], _, _, _ => rfl
  | (k, v) :: r, w, i, h => by
    show updAll (upd w k v) r i = w i
    rw [updAll_skip r (upd w k v) i fun e he => h e (List.mem_cons_of_mem _ he)]
    exact ite_neg' (fun e => h (k, v) List.mem_cons_self e.symm) _ _

theorem updAll_last {V : Type} : ∀ (kvs : List (Nat × V)) (w : Nat → V) (k : Nat)
    (v : V), w k = v → (∀ e ∈ kvs, e.1 = k → e.2 = v) → updAll w kvs k = v
  | [], _, _, _, hw, _ => hw
  | (k', v') :: r, w, k, v, hw, h => by
    show updAll (upd w k' v') r k = v
    refine updAll_last r _ k v ?_ fun e he => h e (List.mem_cons_of_mem _ he)
    show (if k = k' then v' else w k) = v
    by_cases e : k = k'
    · rw [ite_pos' e]
      exact h (k', v') List.mem_cons_self e.symm
    · rw [ite_neg' e]
      exact hw

theorem updAll_hit {V : Type} : ∀ (kvs : List (Nat × V)) (w : Nat → V) (k : Nat)
    (v : V), (k, v) ∈ kvs → (∀ e ∈ kvs, e.1 = k → e.2 = v) → updAll w kvs k = v
  | [], _, _, _, hm, _ => by simp at hm
  | (k', v') :: r, w, k, v, hm, h => by
    show updAll (upd w k' v') r k = v
    rcases List.mem_cons.mp hm with e | hr
    · cases e
      exact updAll_last r _ k' v' (ite_pos' rfl _ _) fun e he => h e (List.mem_cons_of_mem _ he)
    · exact updAll_hit r _ k v hr fun e he => h e (List.mem_cons_of_mem _ he)

/-- **Writing some of the listed cells is writing all of them**, when the cells left out already
hold their word. -/
theorem updAll_writes_eq_scatter (store : Nat → BitVec 64) (ks : List Nat)
    (post : List (BitVec 64)) (js : List Nat) (hnd : ks.Nodup) (hlen : ks.length = post.length)
    (hjs : ∀ j ∈ js, j < ks.length)
    (hframe : ∀ j, j < ks.length → j ∉ js → post.getD j 0 = store (ks.getD j 0)) (i : Nat) :
    updAll store (js.map fun j => (ks.getD j 0, post.getD j 0)) i = scatter store ks post i := by
  by_cases hi : i ∈ ks
  · obtain ⟨j, hj, rfl⟩ := exists_getD_of_mem_nat ks i hi
    rw [scatter_getD store ks post j hnd hlen hj]
    by_cases hm : j ∈ js
    · refine updAll_hit _ store _ _ (List.mem_map.mpr ⟨j, hm, rfl⟩) fun e he hk => ?_
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp he
      have e' : j' = j := getD_inj_of_nodup ks j' j hnd (hjs j' hj') hj hk
      rw [e']
    · rw [updAll_skip _ store _ fun e he hk => by
        obtain ⟨j', hj', rfl⟩ := List.mem_map.mp he
        have e' : j' = j := getD_inj_of_nodup ks j' j hnd (hjs j' hj') hj hk
        exact hm (e' ▸ hj')]
      exact (hframe j hj hm).symm
  · rw [scatter_of_not_mem store ks post i hi, updAll_skip _ store _ fun e he hk => by
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp he
      exact hi (hk ▸ getD_mem_nat ks j' (hjs j' hj'))]

/-! ## Openings of the touched cells -/

section Merkle

variable {D V : Type} (leaf : V → D) (node : D → D → D)

/-- **An accepted path has one sibling per level.** -/
theorem mfold_some_length : ∀ (d k : Nat) (v : V) (path : List D) (r : D),
    mfold leaf node d k v path = some r → path.length = d
  | 0, _, _, [], _, _ => rfl
  | 0, _, _, _ :: _, _, h => by simp [mfold] at h
  | _ + 1, _, _, [], _, h => by simp [mfold] at h
  | d + 1, k, v, sib :: rest, r, h => by
    simp only [mfold] at h
    split at h
    · cases hm : mfold leaf node d k v rest with
      | none => simp [hm] at h
      | some x => simp [mfold_some_length d k v rest x hm]
    · cases hm : mfold leaf node d (k - 2 ^ d) v rest with
      | none => simp [hm] at h
      | some x => simp [mfold_some_length d (k - 2 ^ d) v rest x hm]

theorem proveUpdates_writes (d : Nat) : ∀ (kvs : List (Nat × V)) (w : Nat → V),
    (proveUpdates leaf node d w kvs).map (fun e => (e.1, e.2.2.1)) = kvs
  | [], _ => rfl
  | (k, v) :: r, w => by
    show (k, v) :: (proveUpdates leaf node d (upd w k v) r).map (fun e => (e.1, e.2.2.1)) =
      (k, v) :: r
    rw [proveUpdates_writes d r]

variable [DecidableEq D]

/-- Check one opening per listed cell against `root`. -/
def verifyOpens (d : Nat) (root : D) : List Nat → List (V × List D) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | k :: ks, o :: os =>
    decide (mfold leaf node d k o.1 o.2 = some root) && verifyOpens d root ks os

/-- The honest openings of the listed cells. -/
def openCells (d : Nat) (store : Nat → V) (ks : List Nat) : List (V × List D) :=
  ks.map fun k => (store k, mpath leaf node d store k)

theorem verifyOpens_openCells (d : Nat) (store : Nat → V) : ∀ (ks : List Nat),
    (∀ k ∈ ks, k < 2 ^ d) →
    verifyOpens leaf node d (mroot leaf node d store) ks (openCells leaf node d store ks) = true
  | [], _ => rfl
  | k :: ks, h => by
    show (decide (mfold leaf node d k (store k) (mpath leaf node d store k) =
        some (mroot leaf node d store)) &&
      verifyOpens leaf node d (mroot leaf node d store) ks (openCells leaf node d store ks)) = true
    rw [verifyOpens_openCells d store ks fun k' hk' => h k' (List.mem_cons_of_mem _ hk'),
      mfold_mpath leaf node d store k (h k List.mem_cons_self)]
    simp

omit [DecidableEq D] in
theorem openCells_values (d : Nat) (store : Nat → V) (ks : List Nat) :
    (openCells leaf node d store ks).map Prod.fst = project store ks := by
  simp [openCells, project, List.map_map, Function.comp_def]

/-- The leaf values compared by `verifyOpens` for `ks` and `os` against `store`. -/
def verifyOpensLeafInputs (store : Nat → V) : List Nat → List (V × List D) → List V
  | k :: ks, o :: os => o.1 :: store k :: verifyOpensLeafInputs store ks os
  | _, _ => []

/-- The node pairs hashed by `verifyOpens` for `ks` and `os` against `store`. -/
def verifyOpensNodeInputs (d : Nat) (store : Nat → V) :
    List Nat → List (V × List D) → List (D × D)
  | k :: ks, o :: os =>
    mfoldNodeInputs leaf node d k o.1 o.2 ++ mpathNodeInputs leaf node d store k ++
      verifyOpensNodeInputs d store ks os
  | _, _ => []

/-- **Accepted openings are the words of the store**, or the hashes collide among the leaves and
node pairs hashed for those openings. -/
theorem verifyOpens_sound (d : Nat) (store : Nat → V) : ∀ (ks : List Nat)
    (os : List (V × List D)), (∀ k ∈ ks, k < 2 ^ d) →
    verifyOpens leaf node d (mroot leaf node d store) ks os = true →
    os.map Prod.fst = project store ks ∨
      MerkleCollisionIn leaf node (verifyOpensLeafInputs store ks os)
        (verifyOpensNodeInputs leaf node d store ks os)
  | [], [], _, _ => .inl rfl
  | [], _ :: _, _, h => by simp [verifyOpens] at h
  | _ :: _, [], _, h => by simp [verifyOpens] at h
  | k :: ks, o :: os, hk, h => by
    simp only [verifyOpens, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases mfold_binding leaf node d store k o.1 o.2 (hk k List.mem_cons_self) h.1 with
      ⟨hv, _⟩ | hc
    · rcases verifyOpens_sound d store ks os (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk'))
          h.2 with ht | hc
      · refine .inl ?_
        show o.1 :: os.map Prod.fst = store k :: project store ks
        rw [hv, ht]
      · exact .inr (hc.mono
          (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
          (fun _ hp => List.mem_append_right _ hp))
    · exact .inr (hc.mono
        (fun _ hx => by
          simp only [verifyOpensLeafInputs, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          rcases hx with rfl | rfl
          · exact .inl rfl
          · exact .inr (.inl rfl))
        (fun _ hp => List.mem_append_left _ hp))

end Merkle

/-! ## Sparse operations -/

/-- A compiled operation and the cells of a `2 ^ depth` object it runs on: slot `j` of the
operation is cell `cellMap[j]`. -/
structure SparseBushelOp where
  sg : ProgSig
  prog : BushelProg
  hOk : prog.ok sg = true
  depth : Nat
  cellMap : List Nat
  hLen : cellMap.length = sg.ncells
  hLt : ∀ k ∈ cellMap, k < 2 ^ depth
  hNodup : cellMap.Nodup

namespace SparseBushelOp

/-- The writes of a turn that left `post` in the operation's cells: one for each cell the
operation can write. -/
def writes (op : SparseBushelOp) (post : List (BitVec 64)) : List (Nat × BitVec 64) :=
  (writtenCells op.sg op.prog).map fun j => (op.cellMap.getD j 0, post.getD j 0)

theorem writes_lt (op : SparseBushelOp) (post : List (BitVec 64)) :
    ∀ e ∈ op.writes post, e.1 < 2 ^ op.depth := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  exact op.hLt _ (getD_mem_nat _ _ (by rw [op.hLen]; exact writtenCells_lt _ _ j hj))

end SparseBushelOp

/-- Node hashes the verifier of a turn evaluates: one path for each opened cell and two for each
written cell. -/
def sparseVerifyHashes (op : SparseBushelOp) : Nat :=
  (op.sg.ncells + 2 * (writtenCells op.sg op.prog).length) * op.depth

/-- **The verifier's work does not depend on the size of the object**, only on its depth. -/
theorem sparseVerifyHashes_le (op : SparseBushelOp) :
    sparseVerifyHashes op ≤ 3 * op.sg.ncells * op.depth := by
  have h : (writtenCells op.sg op.prog).length ≤ op.sg.ncells := by
    have := List.length_filter_le (fun j => op.prog.sets.contains (op.sg.nargs + j))
      (List.range op.sg.ncells)
    simpa [writtenCells] using this
  unfold sparseVerifyHashes
  exact Nat.mul_le_mul_right _ (by omega)

/-- A cell the operation cannot write holds, after an accepted run, the word it held before. -/
theorem BushelProg.run_unwritten (sg : ProgSig) (p : BushelProg) (args cells c : List Word)
    (hargs : args.length = sg.nargs) (hcells : cells.length = sg.ncells)
    (hrun : (p.run sg (opEnv args cells)).1 = some c) (j : Nat) (hj : j < sg.ncells)
    (hn : j ∉ writtenCells sg p) : c.getD j 0 = cells.getD j 0 := by
  have hlen : (opEnv args cells).length = sg.nargs + sg.ncells + 1 := by
    simp [opEnv, hargs, hcells]
    omega
  have hc := BushelProg.run_cells sg p _ c (by omega) hrun
  have h1 : c.getD j 0 = (p.run sg (opEnv args cells)).2.1.getD (sg.nargs + j) 0 := by
    rw [hc]
    simp [cellsOf, List.getD_eq_getElem?_getD, hj]
  rw [h1, BushelProg.run_unset sg p _ _ (not_mem_sets_of_not_written sg p j hj hn) (by omega)]
  show ((args ++ cells) ++ [0]).getD (sg.nargs + j) 0 = cells.getD j 0
  rw [getD_lt _ _ _ _ (by simp [hargs, hcells]; omega), ← hargs]
  exact getD_append_add args cells j

section Verify

variable {D : Type} [DecidableEq D] (leaf : BitVec 64 → D) (node : D → D → D)

/-- **The verifier of a sparse turn.** Each touched cell is opened against `preRoot`; the update
entries name exactly the cells the operation can write, with the words `post` holds for them;
the root then advances entry by entry. -/
def sparseVerify (op : SparseBushelOp) (preRoot : D) (opens : List (BitVec 64 × List D))
    (post : List (BitVec 64)) (entries : List (Nat × BitVec 64 × BitVec 64 × List D)) : Option D :=
  if verifyOpens leaf node op.depth preRoot op.cellMap opens = true ∧
      entries.map (fun e => (e.1, e.2.2.1)) = op.writes post then
    updateFields leaf node op.depth preRoot entries
  else none

/-- The honest prover's update entries. -/
def sparseEntries (op : SparseBushelOp) (store : Nat → BitVec 64) (post : List (BitVec 64)) :
    List (Nat × BitVec 64 × BitVec 64 × List D) :=
  proveUpdates leaf node op.depth store (op.writes post)

/-- The projected run of an accepted trace, and the frame of its cells. -/
theorem sparse_run_frame (op : SparseBushelOp) (store : Nat → BitVec 64) (args : List Word)
    (post : List (BitVec 64)) (hargs : args.length = op.sg.nargs)
    (hrun : (op.prog.run op.sg (opEnv args (project store op.cellMap))).1 = some post) (i : Nat) :
    updAll store (op.writes post) i = scatter store op.cellMap post i := by
  have hpl : post.length = op.sg.ncells := BushelProg.run_cells_length op.sg op.prog _ post hrun
  refine updAll_writes_eq_scatter store op.cellMap post _ op.hNodup (by rw [op.hLen, hpl])
    (fun j hj => by rw [op.hLen]; exact writtenCells_lt _ _ j hj) (fun j hj hn => ?_) i
  rw [BushelProg.run_unwritten op.sg op.prog args (project store op.cellMap) post hargs
    (by simp [project, op.hLen]) hrun j (by rw [← op.hLen]; exact hj) hn]
  exact getD_map_at store op.cellMap j hj

/-- **Sparse Merkle `WPRG` soundness.** Take a satisfying trace of the compiled circuit of the
operation whose input cells are the opened words, whose accept port carries `1` and whose
output cell ports carry `post`. If `sparseVerify` accepts the openings and the update entries
against the root of `store` and returns `postRoot`, then the hashes collide, or

* `BushelProg.run` on the cells of `store` at `cellMap` commits `post`;
* `postRoot` is the root of `scatter store cellMap post`;
* every cell outside `cellMap` holds in that store the word it held in `store`, and cell
  `cellMap[j]` holds `post[j]`.

The verifier folds `ncells + 2 * |writtenCells|` paths (`sparseVerifyHashes_le`) and never reads
another cell. -/
theorem sparseBushelOp_wprg_merkle_sound (op : SparseBushelOp) (store : Nat → BitVec 64)
    (args tmp : List Word) (clock : Word) (opens : List (BitVec 64 × List D))
    (post : List (BitVec 64)) (entries : List (Nat × BitVec 64 × BitVec 64 × List D))
    (postRoot : D) (hargs : args.length = op.sg.nargs) (htmp : tmp.length = progTmp op.sg op.prog)
    (hcl : 1 + (op.prog.run op.sg (opEnv args (opens.map Prod.fst))).2.2 ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : (progCircuit op.sg op.prog).Sat w)
    (hin : ∀ i : Fin (nPortsP (progLayout op.sg op.prog)),
      (w i.val).toNat =
        encodeP (progLayout op.sg op.prog) (progIn args (opens.map Prod.fst) tmp clock) i)
    (hacc : w ((progCircuit op.sg op.prog).outputOffset +
      (nPorts (progLayout op.sg op.prog) + 1)) = 1#64)
    (hpostLen : post.length = op.sg.ncells)
    (hpost : ∀ k, k < op.sg.ncells →
      post.getD k 0 = w ((progCircuit op.sg op.prog).outputOffset +
        ((progLayout op.sg op.prog).nvars + k)))
    (hver : sparseVerify leaf node op (mroot leaf node op.depth store) opens post entries =
      some postRoot) :
    MerkleCollisionIn leaf node
      (verifyOpensLeafInputs store op.cellMap opens ++ updateLeafInputs store entries)
      (verifyOpensNodeInputs leaf node op.depth store op.cellMap opens ++
        updateNodeInputs leaf node op.depth store entries) ∨
      ((op.prog.run op.sg (opEnv args (project store op.cellMap))).1 = some post ∧
        postRoot = mroot leaf node op.depth (scatter store op.cellMap post) ∧
        (∀ i, i ∉ op.cellMap → scatter store op.cellMap post i = store i) ∧
        ∀ j, j < op.sg.ncells → scatter store op.cellMap post (op.cellMap.getD j 0) =
          post.getD j 0) := by
  unfold sparseVerify at hver
  split at hver
  · rename_i hchk
    obtain ⟨hop, hent⟩ := hchk
    rcases verifyOpens_sound leaf node op.depth store op.cellMap opens op.hLt hop with hcells | hc
    · have hcl' : (opens.map Prod.fst).length = op.sg.ncells := by
        rw [hcells]
        simp [project, op.hLen]
      obtain ⟨hrv, hmem⟩ := compileBushelProg_wprg_ports op.sg op.prog op.hOk args
        (opens.map Prod.fst) tmp clock hargs hcl' htmp hcl w hsat hin
      rw [hacc] at hrv
      cases hr : (op.prog.run op.sg (opEnv args (opens.map Prod.fst))).1 with
      | none =>
        rw [hr] at hrv
        exact absurd hrv (by decide)
      | some c =>
        have hclen := BushelProg.run_cells_length op.sg op.prog _ c hr
        have hpc : post = c := by
          refine ext_getD (by rw [hpostLen, hclen]) fun i hi => ?_
          have hi' : i < op.sg.ncells := by omega
          rw [hpost i hi', hmem i hi', hr]
          rfl
        subst hpc
        rw [hcells] at hr
        have hkE : ∀ e ∈ entries, e.1 < 2 ^ op.depth := by
          intro e he
          have hm : (e.1, e.2.2.1) ∈ op.writes post := by
            rw [← hent]
            exact List.mem_map.mpr ⟨e, he, rfl⟩
          exact op.writes_lt post _ hm
        rcases updateFields_sound leaf node op.depth entries store postRoot hkE hver with
          ⟨_, hroot⟩ | hc
        · refine .inr ⟨hr, ?_, fun i hi => scatter_of_not_mem store _ _ i hi, fun j hj => ?_⟩
          · rw [hroot, hent]
            exact mroot_congr leaf node op.depth _ _ fun i _ =>
              sparse_run_frame op store args post hargs hr i
          · exact scatter_getD store op.cellMap post j op.hNodup (by rw [op.hLen, hpostLen])
              (by rw [op.hLen]; exact hj)
        · exact .inl (hc.mono (fun _ hx => List.mem_append_right _ hx) (fun _ hp => List.mem_append_right _ hp))
    · exact .inl (hc.mono (fun _ hx => List.mem_append_left _ hx) (fun _ hp => List.mem_append_left _ hp))
  · cases hver

/-- **A refused run moves nothing.** A satisfying trace whose input cells open against the root
of `store` and whose accept port carries `0` shows that `BushelProg.run` on the projected cells
refuses, or the hashes collide among the opened paths. The verifier keeps the root it had. -/
theorem sparseBushelOp_wprg_reject_sound (op : SparseBushelOp) (store : Nat → BitVec 64)
    (args tmp : List Word) (clock : Word) (opens : List (BitVec 64 × List D))
    (hargs : args.length = op.sg.nargs) (htmp : tmp.length = progTmp op.sg op.prog)
    (hcl : 1 + (op.prog.run op.sg (opEnv args (opens.map Prod.fst))).2.2 ≤ clock.toNat)
    (w : Nat → BitVec 64) (hsat : (progCircuit op.sg op.prog).Sat w)
    (hin : ∀ i : Fin (nPortsP (progLayout op.sg op.prog)),
      (w i.val).toNat =
        encodeP (progLayout op.sg op.prog) (progIn args (opens.map Prod.fst) tmp clock) i)
    (hacc : w ((progCircuit op.sg op.prog).outputOffset +
      (nPorts (progLayout op.sg op.prog) + 1)) = 0#64)
    (hop : verifyOpens leaf node op.depth (mroot leaf node op.depth store) op.cellMap opens =
      true) :
    MerkleCollisionIn leaf node (verifyOpensLeafInputs store op.cellMap opens)
      (verifyOpensNodeInputs leaf node op.depth store op.cellMap opens) ∨
      (op.prog.run op.sg (opEnv args (project store op.cellMap))).1 = none := by
  rcases verifyOpens_sound leaf node op.depth store op.cellMap opens op.hLt hop with hcells | hc
  · have hcl' : (opens.map Prod.fst).length = op.sg.ncells := by
      rw [hcells]
      simp [project, op.hLen]
    obtain ⟨hrv, _⟩ := compileBushelProg_wprg_ports op.sg op.prog op.hOk args
      (opens.map Prod.fst) tmp clock hargs hcl' htmp hcl w hsat hin
    rw [hacc] at hrv
    rw [hcells] at hrv
    cases hr : (op.prog.run op.sg (opEnv args (project store op.cellMap))).1 with
    | none => exact .inr rfl
    | some c =>
      rw [hr] at hrv
      have hrv' : (0#64 : BitVec 64) = 1#64 := hrv
      exact absurd hrv' (by decide)
  · exact .inl hc

/-- **The honest prover is accepted.** When the run on the projected cells commits `post`, the
openings of the touched cells and the update entries of the written ones pass `sparseVerify`,
which returns the root of `scatter store cellMap post`. -/
theorem sparseBushelOp_honest_accepted (op : SparseBushelOp) (store : Nat → BitVec 64)
    (args : List Word) (post : List (BitVec 64)) (hargs : args.length = op.sg.nargs)
    (hrun : (op.prog.run op.sg (opEnv args (project store op.cellMap))).1 = some post) :
    sparseVerify leaf node op (mroot leaf node op.depth store)
        (openCells leaf node op.depth store op.cellMap) post
        (sparseEntries leaf node op store post) =
      some (mroot leaf node op.depth (scatter store op.cellMap post)) := by
  unfold sparseVerify sparseEntries
  rw [ite_pos' ⟨verifyOpens_openCells leaf node op.depth store op.cellMap op.hLt,
    proveUpdates_writes leaf node op.depth _ store⟩,
    updateFields_proveUpdates leaf node op.depth _ store (op.writes_lt post)]
  exact congrArg some (mroot_congr leaf node op.depth _ _ fun i _ =>
    sparse_run_frame op store args post hargs hrun i)

/-! ## Zero-knowledge sparse turns (witness-hiding `WPRG` verification) -/

/-- Helper: two mapped lists agree pairwise when both projections match. -/
private theorem list_map_pair_eq {α β γ δ : Type} (f₁ : α → γ) (f₂ : α → δ)
    (g₁ : β → γ) (g₂ : β → δ) : ∀ (xs : List α) (ys : List β),
    xs.map f₁ = ys.map g₁ → xs.map f₂ = ys.map g₂ →
    xs.map (fun x => (f₁ x, f₂ x)) = ys.map (fun y => (g₁ y, g₂ y))
  | [], [], _, _ => rfl
  | [], _ :: _, h1, _ => by simp at h1
  | _ :: _, [], h1, _ => by simp at h1
  | x :: xs, y :: ys, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2 ⊢
    exact ⟨Prod.ext h1.1 h2.1, list_map_pair_eq f₁ f₂ g₁ g₂ xs ys h1.2 h2.2⟩

/-- The verifier of a ZK sparse turn. Unlike `sparseVerify`,
this verifier does not receive the full `post` vector or evaluate `BushelProg.run` in the clear:
it checks the cell openings against `preRoot`, checks that `entries` names the exact written
cells of `op`, and folds `entries` to `postRoot`. Consistency of the written words with the
opened cells (and any revealed arguments) is established by the hiding `WPRG` proof witness
(`SparseZkWitness`). -/
def sparseVerifyZk (op : SparseBushelOp) (preRoot : D) (opens : List (BitVec 64 × List D))
    (entries : List (Nat × BitVec 64 × BitVec 64 × List D)) : Option D :=
  if verifyOpens leaf node op.depth preRoot op.cellMap opens = true ∧
      entries.map Prod.fst = (writtenCells op.sg op.prog).map (fun j => op.cellMap.getD j 0) then
    updateFields leaf node op.depth preRoot entries
  else none

/-- Knowledge-extracted witness from a hiding `WordBundleZkProof` over `progCircuit op.sg op.prog`:
only the opened input cells, the revealed arguments (`revealedMask`), the written output cell
words of `entries`, and the accept port (`1#64`) are public; unrevealed arguments, `tmp` slots,
unwritten output ports, and all interior circuit wires remain private to the prover. -/
structure SparseZkWitness (op : SparseBushelOp) (revealedMask : Nat → Bool)
    (pubArg : Nat → Word) (opens : List (BitVec 64 × List D))
    (entries : List (Nat × BitVec 64 × BitVec 64 × List D)) where
  args : List Word
  tmp : List Word
  clock : Word
  w : Nat → BitVec 64
  hargs : args.length = op.sg.nargs
  hpub : ∀ i, i < op.sg.nargs → revealedMask i = true → args.getD i 0 = pubArg i
  htmp : tmp.length = progTmp op.sg op.prog
  hcl : 1 + (op.prog.run op.sg (opEnv args (opens.map Prod.fst))).2.2 ≤ clock.toNat
  hsat : (progCircuit op.sg op.prog).Sat w
  hin : ∀ i : Fin (nPortsP (progLayout op.sg op.prog)),
    (w i.val).toNat =
      encodeP (progLayout op.sg op.prog) (progIn args (opens.map Prod.fst) tmp clock) i
  hacc : w ((progCircuit op.sg op.prog).outputOffset +
    (nPorts (progLayout op.sg op.prog) + 1)) = 1#64
  hwrit : entries.map (fun e => e.2.2.1) =
    (writtenCells op.sg op.prog).map fun j =>
      w ((progCircuit op.sg op.prog).outputOffset + ((progLayout op.sg op.prog).nvars + j))

/-- ZK Sparse Merkle `WPRG` soundness:
When `sparseVerifyZk` accepts the openings and written update entries against the root of `store`
and a sound hiding `WPRG` proof yields a `SparseZkWitness` (leaving unrevealed arguments, `tmp`
slots, and interior circuit wires private), then either the Merkle hashes collide, OR there exist
full arguments `args` agreeing with `pubArg` on every revealed slot and post-cells `post` such
that:
* `BushelProg.run` on `(args, project store op.cellMap)` commits `post`;
* `entries` writes the exact `op.writes post` cells;
* `postRoot = mroot leaf node op.depth (scatter store op.cellMap post)`;
* every cell outside `op.cellMap` is unchanged and every `op.cellMap[j]` holds `post[j]`. -/
theorem sparseBushelOp_zk_turn_sound (op : SparseBushelOp) (store : Nat → BitVec 64)
    (revealedMask : Nat → Bool) (pubArg : Nat → Word)
    (opens : List (BitVec 64 × List D))
    (entries : List (Nat × BitVec 64 × BitVec 64 × List D))
    (postRoot : D)
    (wit : SparseZkWitness op revealedMask pubArg opens entries)
    (hver : sparseVerifyZk leaf node op (mroot leaf node op.depth store) opens entries =
      some postRoot) :
    MerkleCollisionIn leaf node
      (verifyOpensLeafInputs store op.cellMap opens ++ updateLeafInputs store entries)
      (verifyOpensNodeInputs leaf node op.depth store op.cellMap opens ++
        updateNodeInputs leaf node op.depth store entries) ∨
      ∃ (args : List Word) (post : List (BitVec 64)),
        args.length = op.sg.nargs ∧
        (∀ i, i < op.sg.nargs → revealedMask i = true → args.getD i 0 = pubArg i) ∧
        (op.prog.run op.sg (opEnv args (project store op.cellMap))).1 = some post ∧
        entries.map (fun e => (e.1, e.2.2.1)) = op.writes post ∧
        postRoot = mroot leaf node op.depth (scatter store op.cellMap post) ∧
        (∀ i, i ∉ op.cellMap → scatter store op.cellMap post i = store i) ∧
        ∀ j, j < op.sg.ncells → scatter store op.cellMap post (op.cellMap.getD j 0) =
          post.getD j 0 := by
  unfold sparseVerifyZk at hver
  split at hver
  · rename_i hchk
    obtain ⟨hop, hkeys⟩ := hchk
    rcases verifyOpens_sound leaf node op.depth store op.cellMap opens op.hLt hop with hcells | hc
    · have hcl' : (opens.map Prod.fst).length = op.sg.ncells := by
        rw [hcells]
        simp [project, op.hLen]
      obtain ⟨hrv, hmem⟩ := compileBushelProg_wprg_ports op.sg op.prog op.hOk wit.args
        (opens.map Prod.fst) wit.tmp wit.clock wit.hargs hcl' wit.htmp wit.hcl wit.w wit.hsat wit.hin
      rw [wit.hacc] at hrv
      cases hr : (op.prog.run op.sg (opEnv wit.args (opens.map Prod.fst))).1 with
      | none =>
        rw [hr] at hrv
        exact absurd hrv (by decide)
      | some post =>
        have hpostLen := BushelProg.run_cells_length op.sg op.prog _ post hr
        have hvals : entries.map (fun e => e.2.2.1) =
            (writtenCells op.sg op.prog).map (fun j => post.getD j 0) := by
          rw [wit.hwrit]
          refine List.map_congr_left fun j hj => ?_
          have hjlt : j < op.sg.ncells := writtenCells_lt op.sg op.prog j hj
          have hm := hmem j hjlt
          rw [hr] at hm
          exact hm
        have hent : entries.map (fun e => (e.1, e.2.2.1)) = op.writes post :=
          list_map_pair_eq Prod.fst (fun e => e.2.2.1)
            (fun j => op.cellMap.getD j 0) (fun j => post.getD j 0)
            entries (writtenCells op.sg op.prog) hkeys hvals
        have hsp : sparseVerify leaf node op (mroot leaf node op.depth store) opens post entries =
            some postRoot := by
          unfold sparseVerify
          rw [ite_pos' ⟨hop, hent⟩]
          exact hver
        have hpostPorts : ∀ k, k < op.sg.ncells →
            post.getD k 0 = wit.w ((progCircuit op.sg op.prog).outputOffset +
              ((progLayout op.sg op.prog).nvars + k)) := by
          intro k hk
          have hm := hmem k hk
          rw [hr] at hm
          exact hm.symm
        rcases sparseBushelOp_wprg_merkle_sound leaf node op store wit.args wit.tmp wit.clock
            opens post entries postRoot wit.hargs wit.htmp wit.hcl wit.w wit.hsat wit.hin wit.hacc
            hpostLen hpostPorts hsp with hc | ⟨hrun, hroot, hframe, hget⟩
        · exact .inl hc
        · exact .inr ⟨wit.args, post, wit.hargs, wit.hpub, hrun, hent, hroot, hframe, hget⟩
    · exact .inl (hc.mono (fun _ hx => List.mem_append_left _ hx) (fun _ hp => List.mem_append_left _ hp))
  · cases hver

/-- **Negative tooth: a tampered write-cell list is rejected by `sparseVerifyZk`.** -/
theorem tooth_sparse_zk_wrong_write_cells_rejected (op : SparseBushelOp) (preRoot : D)
    (opens : List (BitVec 64 × List D))
    (entries : List (Nat × BitVec 64 × BitVec 64 × List D))
    (hbad : entries.map Prod.fst ≠
      (writtenCells op.sg op.prog).map (fun j => op.cellMap.getD j 0)) :
    sparseVerifyZk leaf node op preRoot opens entries = none := by
  unfold sparseVerifyZk
  rw [ite_neg' (fun h => hbad h.2)]

end Verify

/-! ## Shared objects: salted leaves and public sibling paths

On an object shared by several holders, a turn that reveals only its new root strands the
others: a holder of an untouched cell needs the new digests of the written cells to open its own
cell against the new root, and the writer is under no obligation to hand them over. So a turn on
a shared object publishes, for each cell it writes, the index and the new leaf digest
(`publicLeafDeltas`), and nothing else about the cell.

For that to keep the values private the leaves are salted: the leaf of a cell holding `v` under
salt `s` is `HL v s` (concretely `TurboSHAKE256("SPARSE_SALT_LEAF_V1" ‖ v ‖ s)`, see
`PanZk.Bushel.SaltedLeafSlab`), and the object is the tree of `mroot` over those digests with
the identity as leaf hash. Then

* `saltedSparseVerify` is the verifier of a turn: every entry `(k, oldLeaf, newLeaf, path)` is
  public, because it consists of digests only;
* **`publicLeafDeltas_reconstruct_all_paths`**: a peer holding the leaf digests the old root
  commits computes, from the published `(k, newLeaf)` pairs alone, the leaf digests the new root
  commits and a verifying path for every cell of the object, or the node hash collides;
* `peer_turn_after_sync_accepted`: with them it writes its own cells against the new root;
* `saltedLeaf_hides_value`: with the leaf hash a random oracle, swapping the oracle's inputs at
  the salts of the cells (`saltSwap`, an involution that fixes every input whose salt is no
  cell's) turns the leaf digests of one store into those of any other, so a uniform oracle gives
  both stores the same distribution of everything published. What tells them apart is a query of
  the oracle at a cell's salt, or two cells drawing one salt. Without the salt the published
  digest decides every guess of the value (`unsalted_leaf_decides_value`);
* `saltedCellTurn_sound`: a turn whose old and new leaves open, in zero knowledge, to values
  related by the operation moves the hidden store by that operation, or a hash collides. -/

section Salted

variable {D S : Type} (node : D → D → D)

/-- The leaf digests of a store under per-cell salts. -/
def leafDigests (HL : BitVec 64 → S → D) (w : Nat → BitVec 64) (salt : Nat → S) : Nat → D :=
  fun i => HL (w i) (salt i)

/-- The public delta of a turn on a shared object: each written cell with its new leaf digest. -/
def publicLeafDeltas (entries : List (Nat × D × D × List D)) : List (Nat × D) :=
  entries.map fun e => (e.1, e.2.2.1)

/-- What a peer computes from the leaf digests it holds and a public delta. No secret enters. -/
def syncLeafDigests (L : Nat → D) (ds : List (Nat × D)) : Nat → D :=
  updAll L ds

/-- The cell among the first `N` whose salt is `s`, if one is. -/
def saltCell [DecidableEq S] (salt : Nat → S) (N : Nat) (s : S) : Option Nat :=
  (List.range N).find? fun i => decide (salt i = s)

/-- `a` and `b` exchanged, every other value fixed. -/
def swapValue (a b v : BitVec 64) : BitVec 64 := if v = a then b else if v = b then a else v

/-- **The swap of the leaf oracle's inputs at the cells' salts.** At the salt of cell `i` (one of
the first `N`) it exchanges the value `w i` with `w' i`; an input whose salt is no cell's it
fixes. -/
def saltSwap [DecidableEq S] (w w' : Nat → BitVec 64) (salt : Nat → S) (N : Nat) (x : BitVec 64 × S) :
    BitVec 64 × S :=
  match saltCell salt N x.2 with
  | some i => (swapValue (w i) (w' i) x.1, x.2)
  | none => x

theorem swapValue_swapValue (a b v : BitVec 64) : swapValue a b (swapValue a b v) = v := by
  unfold swapValue
  by_cases h1 : v = a
  · rw [ite_eq_left h1]
    by_cases h2 : b = a
    · rw [ite_eq_left h2, h2, h1]
    · rw [ite_eq_right h2, ite_eq_left (Eq.refl b), h1]
  · rw [ite_eq_right h1]
    by_cases h2 : v = b
    · rw [ite_eq_left h2, ite_eq_left (Eq.refl a), h2]
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

theorem saltSwap_snd [DecidableEq S] (w w' : Nat → BitVec 64) (salt : Nat → S) (N : Nat) (x : BitVec 64 × S) :
    (saltSwap w w' salt N x).2 = x.2 := by
  unfold saltSwap
  split <;> rfl

theorem saltSwap_saltSwap [DecidableEq S] (w w' : Nat → BitVec 64) (salt : Nat → S) (N : Nat) (x : BitVec 64 × S) :
    saltSwap w w' salt N (saltSwap w w' salt N x) = x := by
  cases hc : saltCell salt N x.2 with
  | none =>
    have e : saltSwap w w' salt N x = x := by unfold saltSwap; rw [hc]
    rw [e, e]
  | some i =>
    have e : ∀ y : BitVec 64 × S, y.2 = x.2 → saltSwap w w' salt N y = (swapValue (w i) (w' i) y.1, y.2) := by
      intro y hy
      unfold saltSwap
      rw [hy, hc]
    rw [e x rfl, e (swapValue (w i) (w' i) x.1, x.2) rfl, swapValue_swapValue]

theorem saltCell_none [DecidableEq S] {salt : Nat → S} {N : Nat} {s : S} (h : ∀ i, i < N → salt i ≠ s) :
    saltCell salt N s = none :=
  List.find?_eq_none.mpr fun i hi e => h i (List.mem_range.mp hi) (of_decide_eq_true e)

theorem saltCell_cell [DecidableEq S] {salt : Nat → S} {N : Nat}
    (distinct : ∀ i j, i < N → j < N → salt i = salt j → i = j) {i : Nat} (hi : i < N) :
    saltCell salt N (salt i) = some i := by
  cases hc : saltCell salt N (salt i) with
  | none =>
    exact (List.find?_eq_none.mp hc i (List.mem_range.mpr hi) (decide_eq_true rfl)).elim
  | some j =>
    have hc' : (List.range N).find? (fun k => decide (salt k = salt i)) = some j := hc
    have hj : j < N := List.mem_range.mp (List.mem_of_find?_eq_some hc')
    have e : salt j = salt i := by
      have e0 := List.find?_some hc'
      simpa using e0
    rw [distinct j i hj hi e]

theorem saltSwap_off [DecidableEq S] (w w' : Nat → BitVec 64) (salt : Nat → S) (N : Nat) {x : BitVec 64 × S}
    (h : ∀ i, i < N → salt i ≠ x.2) : saltSwap w w' salt N x = x := by
  unfold saltSwap
  rw [saltCell_none h]

theorem saltSwap_cell [DecidableEq S] (w w' : Nat → BitVec 64) (salt : Nat → S) (N : Nat)
    (distinct : ∀ i j, i < N → j < N → salt i = salt j → i = j) {i : Nat} (hi : i < N) :
    saltSwap w w' salt N (w' i, salt i) = (w i, salt i) := by
  unfold saltSwap
  simp only [saltCell_cell distinct hi]
  unfold swapValue
  by_cases h : w' i = w i
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h, ite_eq_left (Eq.refl (w' i))]

/-- **Salted leaves hide the values, the leaf hash a random oracle.** For any two stores `w` and
`w'` and salts that differ on the first `N` cells there is an involution `π` of the oracle's
inputs that fixes every input whose salt is no cell's, such that for every oracle `HL` the
oracle `HL ∘ π` gives `w'` exactly the leaf digests `HL` gives `w`. Composing with an involution
is a bijection of oracles, so a uniform `HL` gives both stores one distribution of leaf digests,
and of everything that is a function of them; an adversary who also queries the oracle sees the
same as long as no query has a cell's salt. Nothing is assumed of `HL`. -/
theorem saltedLeaf_hides_value [DecidableEq S] (N : Nat) (w w' : Nat → BitVec 64) (salt : Nat → S)
    (distinct : ∀ i j, i < N → j < N → salt i = salt j → i = j) :
    ∃ π : BitVec 64 × S → BitVec 64 × S, (∀ x, π (π x) = x) ∧
      (∀ x, (∀ i, i < N → salt i ≠ x.2) → π x = x) ∧
      ∀ (HL : BitVec 64 → S → D) i, i < N →
        leafDigests (fun v s => HL (π (v, s)).1 (π (v, s)).2) w' salt i = leafDigests HL w salt i :=
  ⟨saltSwap w w' salt N, saltSwap_saltSwap w w' salt N, fun _ h => saltSwap_off w w' salt N h,
    fun HL i hi => by simp only [leafDigests, saltSwap_cell w w' salt N distinct hi]⟩

/-- Every public function of the first `N` leaf digests takes the same value on both stores,
oracle by oracle through the swap of `saltedLeaf_hides_value`. -/
theorem saltedLeaf_public_view_eq [DecidableEq S] {α : Type} (N : Nat) (w w' : Nat → BitVec 64)
    (salt : Nat → S) (distinct : ∀ i j, i < N → j < N → salt i = salt j → i = j)
    (view : (Nat → D) → α) (seesFirst : ∀ L L' : Nat → D, (∀ i, i < N → L i = L' i) → view L = view L') :
    ∃ π : BitVec 64 × S → BitVec 64 × S, (∀ x, π (π x) = x) ∧
      (∀ x, (∀ i, i < N → salt i ≠ x.2) → π x = x) ∧
      ∀ HL : BitVec 64 → S → D,
        view (leafDigests (fun v s => HL (π (v, s)).1 (π (v, s)).2) w' salt) = view (leafDigests HL w salt) := by
  obtain ⟨π, inv, off, he⟩ := saltedLeaf_hides_value (D := D) N w w' salt distinct
  exact ⟨π, inv, off, fun HL => seesFirst _ _ fun i hi => he HL i hi⟩

/-- **Without a salt the published digest decides the value.** For an injective unsalted leaf
hash, anyone holding a published leaf digest learns, of every guess, whether it is the value. -/
theorem unsalted_leaf_decides_value (leaf : BitVec 64 → D) (hinj : Function.Injective leaf)
    (v guess : BitVec 64) : leaf guess = leaf v ↔ guess = v :=
  ⟨fun h => hinj h, fun h => h ▸ rfl⟩

variable [DecidableEq D]

/-- **The verifier of a turn on a shared salted object.** The entries are digests: the written
cell, its old leaf, its new leaf and its path. Each must name a cell of the tree, open its old
leaf against the running root, and advance the root by its new leaf (`updateFields`). -/
def saltedSparseVerify (d : Nat) (preRoot : D) (entries : List (Nat × D × D × List D)) :
    Option D :=
  if entries.all (fun e => decide (e.1 < 2 ^ d)) = true then
    updateFields id node d preRoot entries
  else none

theorem saltedSparseVerify_keys {d : Nat} {preRoot postRoot : D}
    {entries : List (Nat × D × D × List D)}
    (h : saltedSparseVerify node d preRoot entries = some postRoot) :
    (∀ e ∈ entries, e.1 < 2 ^ d) ∧ updateFields id node d preRoot entries = some postRoot := by
  unfold saltedSparseVerify at h
  split at h
  · rename_i hk
    exact ⟨fun e he => by simpa using List.all_eq_true.mp hk e he, h⟩
  · cases h

/-- **Public leaf deltas reconstruct every path.** Let a peer hold leaf digests `L` whose root is
the root a turn starts from, and let the verifier accept the turn's entries with root
`postRoot`. Then, or the node hash collides, the digests `syncLeafDigests L (publicLeafDeltas
entries)`, which the peer computes from `L` and the published `(cell, new leaf)` pairs alone,

* have root `postRoot`;
* give every cell `j < 2 ^ d` a path that verifies against `postRoot`;
* agree with `L` on every cell the turn does not write.

The writer's values and salts do not enter: the peer needs no witness from the writer. -/
theorem publicLeafDeltas_reconstruct_all_paths (d : Nat) (L : Nat → D)
    (entries : List (Nat × D × D × List D)) (postRoot : D)
    (hver : saltedSparseVerify node d (mroot id node d L) entries = some postRoot) :
    Dsig.CollisionIn (fun p => node p.1 p.2) (updateNodeInputs id node d L entries) ∨
      (mroot id node d (syncLeafDigests L (publicLeafDeltas entries)) = postRoot ∧
        (∀ j, j < 2 ^ d →
          mfold id node d j (syncLeafDigests L (publicLeafDeltas entries) j)
            (mpath id node d (syncLeafDigests L (publicLeafDeltas entries)) j) =
              some postRoot) ∧
        ∀ j, (∀ e ∈ entries, e.1 ≠ j) →
          syncLeafDigests L (publicLeafDeltas entries) j = L j) := by
  obtain ⟨hk, hup⟩ := saltedSparseVerify_keys node hver
  rcases updateFields_sound id node d entries L postRoot hk hup with ⟨_, hroot⟩ | hc
  · have hr : mroot id node d (syncLeafDigests L (publicLeafDeltas entries)) = postRoot :=
      hroot.symm
    refine .inr ⟨hr, fun j hj => ?_, fun j hj => ?_⟩
    · rw [mfold_mpath id node d (syncLeafDigests L (publicLeafDeltas entries)) j hj, hr]
    · exact updAll_skip _ L j fun e he hk' => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact hj e' he' hk'
  · exact .inl hc.of_id

/-- **After syncing, a peer's own turn is accepted against the new root.** Any writes the peer
makes to cells of the tree, entered with the paths of the synced digests, pass
`saltedSparseVerify` from `postRoot` and end at the root of the synced digests with those writes
applied, or the node hash collides among the turn's entries. -/
theorem peer_turn_after_sync_accepted (d : Nat) (L : Nat → D)
    (entries : List (Nat × D × D × List D)) (postRoot : D)
    (hver : saltedSparseVerify node d (mroot id node d L) entries = some postRoot)
    (kvs : List (Nat × D)) (hkvs : ∀ e ∈ kvs, e.1 < 2 ^ d) :
    Dsig.CollisionIn (fun p => node p.1 p.2) (updateNodeInputs id node d L entries) ∨
      saltedSparseVerify node d postRoot
          (proveUpdates id node d (syncLeafDigests L (publicLeafDeltas entries)) kvs) =
        some (mroot id node d (updAll (syncLeafDigests L (publicLeafDeltas entries)) kvs)) := by
  rcases publicLeafDeltas_reconstruct_all_paths node d L entries postRoot hver with
    hc | ⟨hr, _, _⟩
  · exact .inl hc
  · refine .inr ?_
    have hkeys : ∀ e ∈ proveUpdates id node d (syncLeafDigests L (publicLeafDeltas entries)) kvs,
        e.1 < 2 ^ d := by
      intro e he
      have hm : (e.1, e.2.2.1) ∈ kvs := by
        rw [← proveUpdates_writes id node d kvs (syncLeafDigests L (publicLeafDeltas entries))]
        exact List.mem_map.mpr ⟨e, he, rfl⟩
      exact hkvs _ hm
    unfold saltedSparseVerify
    rw [ite_pos' (List.all_eq_true.mpr fun e he => by simpa using hkeys e he), ← hr]
    exact updateFields_proveUpdates id node d kvs _ hkvs

/-- **A salted turn on one cell moves the hidden store by the operation.** Let Alice's private
store `w` under salts `salt` commit the root a turn starts from, and let the verifier accept one
entry `(k, old, new, path)` with root `postRoot`. If the turn's proof shows values `vIn`, `vOut`
and salts with `HL vIn sIn = old`, `HL vOut sOut = new` and `R vIn vOut`, then `node` collides
along the entry's path, or `HL` collides on `[(vIn, sIn), (w k, salt k)]`, or `R` holds from
Alice's actual value at `k` to `vOut` and `postRoot` is the root of the store with `vOut` written
at `k` under salt `sOut`. Nothing but `old`, `new`, `path` and the roots is public. -/
theorem saltedCellTurn_sound (HL : BitVec 64 → S → D) (R : BitVec 64 → BitVec 64 → Prop)
    (d : Nat) (w : Nat → BitVec 64) (salt : Nat → S) (k : Nat) (old new : D) (path : List D)
    (postRoot : D)
    (hver : saltedSparseVerify node d (mroot id node d (leafDigests HL w salt))
      [(k, old, new, path)] = some postRoot)
    (vIn vOut : BitVec 64) (sIn sOut : S) (hIn : HL vIn sIn = old) (hOut : HL vOut sOut = new)
    (hR : R vIn vOut) :
    Dsig.CollisionIn (fun p => node p.1 p.2)
        (updateNodeInputs id node d (leafDigests HL w salt) [(k, old, new, path)]) ∨
      Dsig.CollisionIn (fun p => HL p.1 p.2) [(vIn, sIn), (w k, salt k)] ∨
      (R (w k) vOut ∧
        postRoot = mroot id node d (leafDigests HL (upd w k vOut) (upd salt k sOut))) := by
  obtain ⟨hk, hup⟩ := saltedSparseVerify_keys node hver
  rcases updateFields_sound id node d _ (leafDigests HL w salt) postRoot hk hup with
    ⟨he, hroot⟩ | hc
  · have hold : old = HL (w k) (salt k) := by
      simp only [List.map_cons, List.map_nil, proveUpdates, List.cons.injEq, Prod.mk.injEq] at he
      exact he.1.2.1
    by_cases hv : vIn = w k
    · refine .inr (.inr ⟨by rw [← hv]; exact hR, ?_⟩)
      rw [hroot]
      congr 1
      funext i
      show updAll (leafDigests HL w salt) [(k, new)] i = HL (upd w k vOut i) (upd salt k sOut i)
      show (if i = k then new else HL (w i) (salt i)) =
        HL (if i = k then vOut else w i) (if i = k then sOut else salt i)
      by_cases hi : i = k
      · rw [ite_pos' hi, ite_pos' hi, ite_pos' hi, hOut]
      · rw [ite_neg' hi, ite_neg' hi, ite_neg' hi]
    · exact .inr (.inl ⟨(vIn, sIn), List.mem_cons_self,
        (w k, salt k), List.mem_cons_of_mem _ List.mem_cons_self,
        fun e => hv (Prod.mk.inj e).1, hIn.trans hold⟩)
  · exact .inl hc.of_id

end Salted

/-! ## The escrow operation in a large object -/

/-- Ten cells of an object of `2 ^ 16`. -/
def tabCellMap16 : List Nat := [5, 1000, 4097, 9000, 12345, 20000, 32768, 40000, 50001, 65535]

/-- Ten cells of an object of `2 ^ 20`. -/
def tabCellMap20 : List Nat :=
  [7, 65536, 100003, 262144, 300000, 524287, 524288, 700001, 999999, 1048575]

theorem tabProg_ok : tabProg.ok tabSg = true := by decide +kernel

/-- The escrow operation over ten cells of a `2 ^ 16`-cell object. -/
def tabSparse16 : SparseBushelOp where
  sg := tabSg
  prog := tabProg
  hOk := tabProg_ok
  depth := 16
  cellMap := tabCellMap16
  hLen := rfl
  hLt := by decide
  hNodup := by decide

/-- The escrow operation over ten cells of a `2 ^ 20`-cell object. -/
def tabSparse20 : SparseBushelOp where
  sg := tabSg
  prog := tabProg
  hOk := tabProg_ok
  depth := 20
  cellMap := tabCellMap20
  hLen := rfl
  hLt := by decide
  hNodup := by decide

/-- The writes of an escrow turn in the `2 ^ 16` object: `expiry`, `settled`, `closed` and the
two delta cells, at the cells they are mapped to. -/
theorem tabSparse16_writes (post : List (BitVec 64)) :
    tabSparse16.writes post =
      [(9000, post.getD 3 0), (12345, post.getD 4 0), (20000, post.getD 5 0),
        (50001, post.getD 8 0), (65535, post.getD 9 0)] := by
  show (writtenCells tabSg tabProg).map _ = _
  rw [tab_written_cells]
  rfl

/-- A turn on the `2 ^ 20` object costs the verifier at most `600` node hashes. -/
theorem tabSparse20_hashes : sparseVerifyHashes tabSparse20 ≤ 600 :=
  Nat.le_trans (sparseVerifyHashes_le tabSparse20) (by decide)

#assert_std_axioms sparseBushelOp_wprg_merkle_sound
#assert_std_axioms sparseBushelOp_wprg_reject_sound
#assert_std_axioms sparseBushelOp_honest_accepted
#assert_std_axioms sparseBushelOp_zk_turn_sound
#assert_std_axioms publicLeafDeltas_reconstruct_all_paths
#assert_std_axioms peer_turn_after_sync_accepted
#assert_std_axioms saltedCellTurn_sound
#assert_std_axioms saltedLeaf_hides_value saltedLeaf_public_view_eq saltSwap_saltSwap

end PanZk.Bushel

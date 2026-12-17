-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TrieCircuit
import Dreggference.Evm.BlockTrie

/-!
# Opened tries of any shape, one Keccak-256 per node, and writes on them as symbols

A block opens many keys under one root, and its writes may change the trie's shape: a new key
lands under an empty child of a branch, or on another key's leaf (a new branch, perhaps under a
new extension), a removed key folds its branch into the parent. This module makes the opened
trie before and the one after two separate tree shapes over the same unopened subtrees, and
checks that the writes take one to the other once, on symbols, for every witness.

* `OT`: an opened trie: leaves (numbered bottom nodes, whose encodings the caller's leaf pieces
  hash), holes (unopened subtrees, standing for four witness words each: `holeV sb h`),
  extensions and branches (their opened children by index, the rest empty).
* `OT.build st lf`: the node it spells, holes as `.stub (st h)` and leaves as `lf i`.
* `OT.digW sb bots`: the circuit: every extension and branch one Keccak-256 over its encoding,
  whose child references are the children's digest words, a hole's words, or `0x80`.
  `OT.digW_sound`: its output words name the node `build` spells, over the hole references
  `holeRef w sb` and leaves hashed by `bots`.
* `relabel f g`: a node with every leaf value `v` replaced by `f v` and every stub reference `r`
  by `g r`. Writes and reads never look at a value or inside a stub, so they commute with it
  (`relabel_get`, `relabel_setAll`), and a tree spelled over relabelled leaves and holes is the
  relabelled tree (`relabel_build`).
* `SymOk PB PA ws reads`: on the trees spelled over symbols (leaf `i`'s value the bytes of a
  number naming it, hole `h` the bytes of `h`), the writes `ws` take `PB` to `PA` and the keys
  read as `reads` say. It is a `Bool` the emitter evaluates on the block's shape.
  `symOk_transport`: then the same holds of every relabelling, which is to say of the tries the
  circuit's witness spells.
-/

namespace Dreggference.Evm.TrieOpen
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieCircuit
open Dreggference.Evm.BlockTrie
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak
set_option autoImplicit false

/-! ## Relabelling leaf values and stub references -/

mutual
def relabel (f g : Raw → Raw) : Node → Node
  | .empty => .empty
  | .stub r => .stub (g r)
  | .leaf p v => .leaf p (f v)
  | .ext p c => .ext p (relabel f g c)
  | .branch cs => .branch (relabelL f g cs)
def relabelL (f g : Raw → Raw) : List Node → List Node
  | [] => []
  | c :: cs => relabel f g c :: relabelL f g cs
end

theorem relabelL_eq (f g : Raw → Raw) : ∀ cs : List Node, relabelL f g cs = cs.map (relabel f g)
  | [] => rfl
  | c :: cs => by simp [relabelL, relabelL_eq f g cs]

theorem relabel_branch (f g : Raw → Raw) (cs : List Node) :
    relabel f g (.branch cs) = .branch (cs.map (relabel f g)) := by
  rw [relabel, relabelL_eq]

theorem relabel_isEmpty (f g : Raw → Raw) (t : Node) : (relabel f g t).isEmpty = t.isEmpty := by
  cases t <;> rfl

theorem relabel_isStub (f g : Raw → Raw) (t : Node) : (relabel f g t).isStub = t.isStub := by
  cases t <;> rfl

mutual
theorem relabel_get (f g : Raw → Raw) : ∀ (t : Node) (k : List Nat),
    (relabel f g t).get k = (t.get k).map (Option.map f)
  | .empty, _ => rfl
  | .stub _, _ => rfl
  | .leaf p v, k => by
    simp only [relabel, Node.get]
    by_cases h : p = k <;> simp [h]
  | .ext p c, k => by
    simp only [relabel, Node.get]
    split
    · exact relabel_get f g c _
    · rfl
  | .branch _, [] => rfl
  | .branch cs, n :: k => by
    simp only [relabel, Node.get]
    exact relabel_getKids f g cs n k
theorem relabel_getKids (f g : Raw → Raw) : ∀ (cs : List Node) (n : Nat) (k : List Nat),
    Node.getKids (relabelL f g cs) n k = (Node.getKids cs n k).map (Option.map f)
  | [], _, _ => rfl
  | c :: _, 0, k => relabel_get f g c k
  | _ :: cs, n + 1, k => relabel_getKids f g cs n k
end

theorem relabel_wrap (f g : Raw → Raw) (c : List Nat) (n : Node) :
    relabel f g (wrap c n) = wrap c (relabel f g n) := by
  unfold wrap; split <;> rfl

theorem relabel_branch2 (f g : Raw → Raw) (a : Nat) (x : Node) (b : Nat) (y : Node) :
    relabel f g (branch2 a x b y) = branch2 a (relabel f g x) b (relabel f g y) := by
  simp only [branch2, relabel_branch, List.map_set, emptyKids, List.map_replicate]
  rfl

mutual
theorem relabel_put (f g : Raw → Raw) : ∀ (t : Node) (k : List Nat) (v : Raw),
    (relabel f g t).put k (f v) = (t.put k v).map (relabel f g)
  | .empty, _, _ => rfl
  | .stub _, _, _ => rfl
  | .leaf p w, k, v => by
    simp only [relabel, Node.put]
    split
    · rfl
    · rcases split p k with ⟨c, _ | ⟨a, p'⟩, _ | ⟨b, k'⟩⟩ <;>
        simp [relabel_wrap, relabel_branch2, relabel]
  | .ext p ch, k, v => by
    simp only [relabel, Node.put]
    rcases split p k with ⟨c, _ | ⟨a, p'⟩, _ | ⟨b, k'⟩⟩
    · simp only [relabel_put f g ch]; cases ch.put _ v <;> rfl
    · simp only [relabel_put f g ch]; cases ch.put _ v <;> rfl
    · rfl
    · simp [relabel_wrap, relabel_branch2, relabel]
  | .branch _, [], _ => rfl
  | .branch cs, n :: k, v => by
    simp only [relabel, Node.put]
    rw [relabel_putKids f g cs n k v]
    cases Node.putKids cs n k v <;> simp [relabel]
theorem relabel_putKids (f g : Raw → Raw) : ∀ (cs : List Node) (n : Nat) (k : List Nat) (v : Raw),
    Node.putKids (relabelL f g cs) n k (f v) = (Node.putKids cs n k v).map (relabelL f g)
  | [], _, _, _ => rfl
  | c :: cs, 0, k, v => by
    simp only [relabelL, Node.putKids]
    rw [relabel_put f g c k v]
    cases c.put k v <;> rfl
  | c :: cs, n + 1, k, v => by
    simp only [relabelL, Node.putKids]
    rw [relabel_putKids f g cs n k v]
    cases Node.putKids cs n k v <;> rfl
end

theorem relabel_lift (f g : Raw → Raw) (i : Nat) (c : Node) :
    lift i (relabel f g c) = (lift i c).map (relabel f g) := by
  cases c <;> simp [lift, relabel, relabelL_eq]

theorem relabel_join (f g : Raw → Raw) (p : List Nat) (c : Node) :
    join p (relabel f g c) = (join p c).map (relabel f g) := by
  cases c <;> simp [join, relabel, relabelL_eq]

theorem getD_map_relabel (f g : Raw → Raw) (cs : List Node) (i : Nat) :
    (cs.map (relabel f g)).getD i .empty = relabel f g (cs.getD i .empty) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases cs[i]? <;> rfl

theorem relabel_sole (f g : Raw → Raw) (cs : List Node) : sole (cs.map (relabel f g)) = sole cs := by
  unfold sole
  simp only [List.length_map, getD_map_relabel, relabel_isEmpty]

theorem relabel_settle (f g : Raw → Raw) (cs : List Node) :
    settle (cs.map (relabel f g)) = (settle cs).map (relabel f g) := by
  unfold settle
  rw [relabel_sole]
  split
  · rw [getD_map_relabel, relabel_lift]
  · simp [relabel_branch]

mutual
theorem relabel_del (f g : Raw → Raw) : ∀ (t : Node) (k : List Nat),
    (relabel f g t).del k = (t.del k).map (relabel f g)
  | .empty, _ => rfl
  | .stub _, _ => rfl
  | .leaf p w, k => by
    simp only [relabel, Node.del]
    split <;> rfl
  | .ext p ch, k => by
    simp only [relabel, Node.del]
    split
    · rw [relabel_del f g ch]
      cases ch.del _ with
      | none => rfl
      | some c => simp [relabel_join]
    · rfl
  | .branch cs, [] => by simp [relabel, Node.del]
  | .branch cs, n :: k => by
    simp only [relabel, Node.del]
    rw [relabel_delKids f g cs n k]
    cases Node.delKids cs n k with
    | none => rfl
    | some cs' => simp [relabelL_eq, relabel_settle]
theorem relabel_delKids (f g : Raw → Raw) : ∀ (cs : List Node) (n : Nat) (k : List Nat),
    Node.delKids (relabelL f g cs) n k = (Node.delKids cs n k).map (relabelL f g)
  | [], _, _ => rfl
  | c :: cs, 0, k => by
    simp only [relabelL, Node.delKids]
    rw [relabel_del f g c k]
    cases c.del k <;> rfl
  | c :: cs, n + 1, k => by
    simp only [relabelL, Node.delKids]
    rw [relabel_delKids f g cs n k]
    cases Node.delKids cs n k <;> rfl
end

theorem relabel_setKey (f g : Raw → Raw) (t : Node) (k : List Nat) (o : Option Raw) :
    setKey (relabel f g t) k (o.map f) = (setKey t k o).map (relabel f g) := by
  cases o with
  | none => exact relabel_del f g t k
  | some v => exact relabel_put f g t k v

theorem relabel_setAll (f g : Raw → Raw) : ∀ (ws : List (List Nat × Option Raw)) (t : Node),
    setAll (relabel f g t) (ws.map fun e => (e.1, e.2.map f)) = (setAll t ws).map (relabel f g)
  | [], _ => rfl
  | (k, o) :: ws, t => by
    simp only [List.map_cons, setAll]
    rw [relabel_setKey]
    cases setKey t k o with
    | none => rfl
    | some u => simp only [Option.map_some, Option.bind_some]; exact relabel_setAll f g ws u

#assert_std_axioms relabel_get relabel_setAll

/-! ## Equality of nodes, as the emitter decides it -/

mutual
def nodeBeq : Node → Node → Bool
  | .empty, .empty => true
  | .stub r, .stub r' => r == r'
  | .leaf p v, .leaf p' v' => p == p' && v == v'
  | .ext p c, .ext p' c' => p == p' && nodeBeq c c'
  | .branch cs, .branch cs' => nodesBeq cs cs'
  | _, _ => false
def nodesBeq : List Node → List Node → Bool
  | [], [] => true
  | c :: cs, c' :: cs' => nodeBeq c c' && nodesBeq cs cs'
  | _, _ => false
end

mutual
theorem nodeBeq_eq : ∀ (a b : Node), nodeBeq a b = true → a = b
  | .empty, .empty, _ => rfl
  | .stub r, .stub r', h => by simp only [nodeBeq, beq_iff_eq] at h; rw [h]
  | .leaf p v, .leaf p' v', h => by
    simp only [nodeBeq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | .ext p c, .ext p' c', h => by
    simp only [nodeBeq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, nodeBeq_eq c c' h.2]
  | .branch cs, .branch cs', h => by
    simp only [nodeBeq] at h; rw [nodesBeq_eq cs cs' h]
  | .empty, .stub _, h | .empty, .leaf .., h | .empty, .ext .., h | .empty, .branch _, h
  | .stub _, .empty, h | .stub _, .leaf .., h | .stub _, .ext .., h | .stub _, .branch _, h
  | .leaf .., .empty, h | .leaf .., .stub _, h | .leaf .., .ext .., h | .leaf .., .branch _, h
  | .ext .., .empty, h | .ext .., .stub _, h | .ext .., .leaf .., h | .ext .., .branch _, h
  | .branch _, .empty, h | .branch _, .stub _, h | .branch _, .leaf .., h | .branch _, .ext .., h =>
    by simp [nodeBeq] at h
theorem nodesBeq_eq : ∀ (a b : List Node), nodesBeq a b = true → a = b
  | [], [], _ => rfl
  | c :: cs, c' :: cs', h => by
    simp only [nodesBeq, Bool.and_eq_true] at h
    rw [nodeBeq_eq c c' h.1, nodesBeq_eq cs cs' h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [nodesBeq] at h
end

/-! ## What the symbols say of every relabelling -/

/-- The writes `ws` take `PB` to `PA`, and each key of `reads` reads as it says. -/
def SymOk (PB PA : Node) (ws reads : List (List Nat × Option Raw)) : Bool :=
  (match setAll PB ws with
   | some X => nodeBeq X PA
   | none => false) &&
  reads.all fun e => decide (PB.get e.1 = some e.2)

/-- **Symbols to every relabelling.** -/
theorem symOk_transport (f g : Raw → Raw) {PB PA : Node} {ws reads : List (List Nat × Option Raw)}
    (h : SymOk PB PA ws reads = true) :
    setAll (relabel f g PB) (ws.map fun e => (e.1, e.2.map f)) = some (relabel f g PA) ∧
      ∀ e ∈ reads, (relabel f g PB).get e.1 = some (e.2.map f) := by
  simp only [SymOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, fun e he => ?_⟩
  · rw [relabel_setAll]
    revert h
    cases setAll PB ws with
    | none => intro h; simp at h
    | some X => intro h; simp only at h; rw [nodeBeq_eq X PA h.1]; rfl
  · rw [relabel_get, h.2 e he]; rfl

#assert_std_axioms symOk_transport

/-! ## Opened tries -/

mutual
/-- An opened trie: leaves (bottom node `i`), holes (an unopened subtree whose reference is
witness words `h`), extensions, branches with their opened children by index. -/
inductive OT where
  | leaf (i : Nat)
  | hole (h : Nat)
  | ext (p : List Nat) (c : OT)
  | br (kids : OKids)
inductive OKids where
  | nil
  | cons (j : Nat) (t : OT) (rest : OKids)
end

mutual
/-- The node an opened trie spells: holes as stubs with references `st h`, leaves `lf i`. -/
def OT.build (st : Nat → Raw) (lf : Nat → Node) : OT → Node
  | .leaf i => lf i
  | .hole h => .stub (st h)
  | .ext p c => .ext p (c.build st lf)
  | .br kids =>
    let ns := kids.build st lf
    .branch ((List.range 16).map fun j => (ns.lookup j).getD .empty)
def OKids.build (st : Nat → Raw) (lf : Nat → Node) : OKids → List (Nat × Node)
  | .nil => []
  | .cons j t rest => (j, t.build st lf) :: rest.build st lf
end

mutual
def OT.bots : OT → List Nat
  | .leaf i => [i]
  | .hole _ => []
  | .ext _ c => c.bots
  | .br kids => kids.bots
def OKids.bots : OKids → List Nat
  | .nil => []
  | .cons _ t rest => t.bots ++ rest.bots
end

mutual
/-- Each leaf with its nibble path from the top. -/
def OT.paths : OT → List (Nat × List Nat)
  | .leaf i => [(i, [])]
  | .hole _ => []
  | .ext p c => c.paths.map fun e => (e.1, p ++ e.2)
  | .br kids => kids.paths
def OKids.paths : OKids → List (Nat × List Nat)
  | .nil => []
  | .cons j t rest => t.paths.map (fun e => (e.1, j :: e.2)) ++ rest.paths
end

mutual
def OT.holes : OT → List Nat
  | .leaf _ => []
  | .hole h => [h]
  | .ext _ c => c.holes
  | .br kids => kids.holes
def OKids.holes : OKids → List Nat
  | .nil => []
  | .cons _ t rest => t.holes ++ rest.holes
end

def OT.isHole : OT → Bool
  | .hole _ => true
  | _ => false

theorem lookup_map_snd {α β : Type} (f : α → β) : ∀ (ds : List (Nat × α)) (j : Nat),
    (ds.map fun e => (e.1, f e.2)).lookup j = (ds.lookup j).map f
  | [], _ => rfl
  | (k, a) :: ds, j => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : j = k
    · subst h; simp
    · have hb : (j == k) = false := by simp [h]
      simp [hb, lookup_map_snd f ds j]

mutual
/-- **A tree spelled over relabelled holes and leaves is the relabelled tree.** -/
theorem relabel_build (f g : Raw → Raw) (st : Nat → Raw) (lf : Nat → Node) : ∀ t : OT,
    relabel f g (t.build st lf) = t.build (fun h => g (st h)) (fun i => relabel f g (lf i))
  | .leaf _ => rfl
  | .hole _ => rfl
  | .ext p c => by simp only [OT.build, relabel, relabel_build f g st lf c]
  | .br kids => by
    simp only [OT.build, relabel_branch, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp, ← relabelKids_build f g st lf kids, lookup_map_snd]
    cases (kids.build st lf).lookup j <;> rfl
theorem relabelKids_build (f g : Raw → Raw) (st : Nat → Raw) (lf : Nat → Node) : ∀ kids : OKids,
    (kids.build st lf).map (fun e => (e.1, relabel f g e.2)) =
      kids.build (fun h => g (st h)) (fun i => relabel f g (lf i))
  | .nil => rfl
  | .cons j t rest => by
    simp only [OKids.build, List.map_cons, relabel_build f g st lf t, relabelKids_build f g st lf rest]
end

#assert_std_axioms relabel_build

/-! ## The circuit -/

/-- The four witness words of hole `h`. -/
def holeV (sb h : Nat) : WVec 4 := ⟨[⟨sb + 4 * h⟩, ⟨sb + 4 * h + 1⟩, ⟨sb + 4 * h + 2⟩, ⟨sb + 4 * h + 3⟩], rfl⟩

/-- A hole's reference: the RLP string of its four words' 32 bytes. -/
def holeRef (w : Nat → BitVec 64) (sb h : Nat) : Raw := rlpBytes (wordBytes w (holeV sb h).indices)

def z4 : List Nat := [0, 0, 0, 0]

/-- A branch's child `j` as segments: an opened child's reference words, or `0x80`. -/
def kidSegsO (ds : List (Nat × List Nat)) (j : Nat) : List Seg :=
  match ds.lookup j with
  | some ws => hashRef ws
  | none => [.c [0x80]]

def brSegsO (ds : List (Nat × List Nat)) : List Seg :=
  listSegs (((List.range 16).flatMap (kidSegsO ds)) ++ [.c [0x80]])

def extSegsO (p : List Nat) (below : List Nat) : List Seg :=
  listSegs ([.c (rlpBytes (hp p false))] ++ hashRef below)

mutual
/-- The reference words of a tree's top, each extension and branch one Keccak-256. -/
def OT.digW (sb : Nat) (bots : Nat → WVec 4) : OT → SlabM (WVec 4)
  | .leaf i => pure (bots i)
  | .hole h => pure (holeV sb h)
  | .ext p c => do
    let d ← c.digW sb bots
    keccakLayW (segsLen (extSegsO p d.indices)) (segLay 0 (extSegsO p d.indices))
  | .br kids => do
    let ds ← kids.digW sb bots
    let gs := brSegsO (ds.map fun e => (e.1, e.2.indices))
    keccakLayW (segsLen gs) (segLay 0 gs)
def OKids.digW (sb : Nat) (bots : Nat → WVec 4) : OKids → SlabM (List (Nat × WVec 4))
  | .nil => pure []
  | .cons j t rest => do
    let d ← t.digW sb bots
    let r ← rest.digW sb bots
    pure ((j, d) :: r)
end

mutual
def OKids.idxs : OKids → List Nat
  | .nil => []
  | .cons j _ rest => j :: rest.idxs
end

mutual
/-- Every extension and branch is at least 32 bytes long, every child index below 16. -/
def OT.Ok : OT → Bool
  | .leaf _ => true
  | .hole _ => true
  | .ext p c => decide (32 ≤ segsLen (extSegsO p z4)) && c.Ok
  | .br kids => decide (32 ≤ segsLen (brSegsO (kids.idxs.map (·, z4)))) && kids.Ok
def OKids.Ok : OKids → Bool
  | .nil => true
  | .cons j t rest => decide (j < 16) && t.Ok && rest.Ok
end

mutual
/-- Extension paths are nibbles, shorter than `2 ^ 32`. -/
def OT.NibsOk : OT → Prop
  | .leaf _ => True
  | .hole _ => True
  | .ext p c => Nibs p ∧ p.length < 2 ^ 32 ∧ c.NibsOk
  | .br kids => kids.NibsOk
def OKids.NibsOk : OKids → Prop
  | .nil => True
  | .cons _ t rest => t.NibsOk ∧ rest.NibsOk
end

/-- A node whose parent holds its digest. -/
def Hashed (w : Nat → BitVec 64) (d : WVec 4) (n : Node) : Prop :=
  Digest w d n ∧ n.inner = true ∧ 32 ≤ n.enc.length

/-- The reference a parent holds of `n` is the RLP string of the 32 bytes `d` holds. -/
def Ref (w : Nat → BitVec 64) (d : WVec 4) (n : Node) : Prop :=
  childRef n n.enc = rlpBytes (wordBytes w d.indices)

theorem Hashed.ref {w : Nat → BitVec 64} {d : WVec 4} {n : Node} (h : Hashed w d n) : Ref w d n := by
  unfold Ref; rw [childRef_hashed h.2.1 h.2.2, h.1]

/-- Opened children's reference words against their nodes, index by index. -/
def KidsRel (w : Nat → BitVec 64) : List (Nat × WVec 4) → List (Nat × Node) → Prop
  | [], [] => True
  | (j, d) :: ds, (j', n) :: ns => j = j' ∧ Ref w d n ∧ KidsRel w ds ns
  | _, _ => False

theorem kidsRel_lookup (w : Nat → BitVec 64) : ∀ (ds : List (Nat × WVec 4)) (ns : List (Nat × Node)),
    KidsRel w ds ns → ∀ j, (ds.lookup j = none ∧ ns.lookup j = none) ∨
      ∃ d n, ds.lookup j = some d ∧ ns.lookup j = some n ∧ Ref w d n
  | [], [], _, _ => .inl ⟨rfl, rfl⟩
  | (k, d) :: ds, (k', n) :: ns, ⟨hk, hh, hr⟩, j => by
    subst hk
    simp only [List.lookup_cons]
    by_cases h : j = k
    · subst h; exact .inr ⟨d, n, by simp, by simp, hh⟩
    · have hb : (j == k) = false := by simp [h]
      simp only [hb]
      exact kidsRel_lookup w ds ns hr j
  | [], _ :: _, h, _ => absurd h id
  | _ :: _, [], h, _ => absurd h id

theorem kidsRel_idxs (w : Nat → BitVec 64) : ∀ (ds : List (Nat × WVec 4)) (ns : List (Nat × Node)),
    KidsRel w ds ns → ds.map (·.1) = ns.map (·.1)
  | [], [], _ => rfl
  | (k, _) :: ds, (k', _) :: ns, ⟨hk, _, hr⟩ => by simp [hk, kidsRel_idxs w ds ns hr]
  | [], _ :: _, h => absurd h id
  | _ :: _, [], h => absurd h id

mutual
theorem OKids.build_idxs (st : Nat → Raw) (lf : Nat → Node) :
    ∀ ks : OKids, (ks.build st lf).map (·.1) = ks.idxs
  | .nil => rfl
  | .cons j _ rest => by simp [OKids.build, OKids.idxs, OKids.build_idxs st lf rest]
end

theorem mem_of_lookup {α : Type} : ∀ {ds : List (Nat × α)} {j : Nat} {x : α}, ds.lookup j = some x → (j, x) ∈ ds
  | [], _, _, h => by simp at h
  | (k, a) :: ds, j, x, h => by
    simp only [List.lookup_cons] at h
    by_cases hj : j = k
    · subst hj; simp at h; subst h; exact List.mem_cons_self ..
    · have hb : (j == k) = false := by simp [hj]
      simp only [hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem kidSegsO_ok (w : Nat → BitVec 64) (ds : List (Nat × List Nat)) (hds : ∀ e ∈ ds, e.2.length = 4)
    (j pos : Nat) : segsOk w pos (kidSegsO ds j) := by
  unfold kidSegsO
  cases hl : ds.lookup j with
  | some ws => exact hashRef_ok w _ (hds _ (mem_of_lookup hl)) pos
  | none => exact ⟨trivial, trivial⟩

theorem kidSegsO_len (ds : List (Nat × List Nat)) (j : Nat) :
    segsLen (kidSegsO ds j) = segsLen (kidSegsO (ds.map fun e => (e.1, z4)) j) := by
  unfold kidSegsO
  rw [lookup_map_snd (fun _ => z4)]
  cases ds.lookup j <;> rfl

theorem brSegsO_len (ds : List (Nat × List Nat)) :
    segsLen (brSegsO ds) = segsLen (brSegsO (ds.map fun e => (e.1, z4))) := by
  have h := segsLen_flatMap_range (kidSegsO ds) (kidSegsO (ds.map fun e => (e.1, z4))) 16 (kidSegsO_len ds)
  simp only [brSegsO, listSegs, segsLen, segsLen_append, h]

theorem extSegsO_len (p : List Nat) (below : List Nat) : segsLen (extSegsO p below) = segsLen (extSegsO p z4) := by
  simp [extSegsO, listSegs, segsLen, hashRef, Seg.len]

theorem kidSegsO_eval (w : Nat → BitVec 64) (ds : List (Nat × WVec 4)) (ns : List (Nat × Node))
    (hr : KidsRel w ds ns) (j : Nat) :
    (kidSegsO (ds.map fun e => (e.1, e.2.indices)) j).flatMap (Seg.eval w) =
      childRef ((ns.lookup j).getD .empty) ((ns.lookup j).getD .empty).enc := by
  unfold kidSegsO
  rw [lookup_map_snd (fun v : WVec 4 => v.indices)]
  rcases kidsRel_lookup w ds ns hr j with ⟨h1, h2⟩ | ⟨d, n, h1, h2, hh⟩
  · rw [h1, h2]; simp [Seg.eval, childRef]
  · rw [h1, h2]
    simp only [Option.map_some, Option.getD_some]
    rw [hashRef_eval w _ (WVec.indices_length d), hh]

mutual
/-- **The reference words of an opened trie.** If every leaf of `t` is hashed by its parent with
the words `bots i`, every accepted witness of `t.digW sb bots` gives words that are the reference
of the node `t` spells over the hole references `holeRef w sb`, and its digest when the top is
not a hole. -/
theorem OT.digW_sound (w : Nat → BitVec 64) (sb : Nat) (bots : Nat → WVec 4) (lf : Nat → Node) :
    ∀ t : OT, t.Ok = true → (∀ i ∈ t.bots, Hashed w (bots i) (lf i)) →
      SlabSound w (t.digW sb bots) (fun d => Ref w d (t.build (holeRef w sb) lf) ∧
        (t.isHole = false → Hashed w d (t.build (holeRef w sb) lf)))
  | .leaf i, _, hb => SlabSound.pure w _ ⟨(hb i (by simp [OT.bots])).ref, fun _ => hb i (by simp [OT.bots])⟩
  | .hole h, _, _ => SlabSound.pure w _ ⟨rfl, fun h' => by simp [OT.isHole] at h'⟩
  | .ext p c, hok, hb => by
    simp only [OT.Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold OT.digW
    apply (OT.digW_sound w sb bots lf c hok.2 (fun i hi => hb i (by simpa [OT.bots] using hi))).step
    intro d ⟨hd, _⟩
    have hok' : segsOk w 0 (extSegsO p d.indices) := by
      refine listSegs_ok w _ _ ?_
      rw [segsOk_append]; exact ⟨⟨trivial, trivial⟩, hashRef_ok w _ (WVec.indices_length d) _⟩
    have he : (extSegsO p d.indices).flatMap (Seg.eval w) = (OT.build (holeRef w sb) lf (.ext p c)).enc := by
      simp only [extSegsO, OT.build, Node.enc]
      refine listSegs_eval w _ 0 ?_ _ ?_
      · rw [segsOk_append]; exact ⟨⟨trivial, trivial⟩, hashRef_ok w _ (WVec.indices_length d) _⟩
      · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil,
          hashRef_eval w _ (WVec.indices_length d), List.flatten_cons, List.flatten_nil]
        rw [hd]
    refine (keccakLayW_digest w _ hok' _ he).weaken fun out hout => ?_
    have hH : Hashed w out (OT.build (holeRef w sb) lf (.ext p c)) := by
      refine ⟨hout, rfl, ?_⟩
      rw [← he, eval_length w _ 0 hok', extSegsO_len]
      exact hok.1
    exact ⟨hH.ref, fun _ => hH⟩
  | .br kids, hok, hb => by
    simp only [OT.Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold OT.digW
    apply (OKids.digW_sound w sb bots lf kids hok.2 (fun i hi => hb i (by simpa [OT.bots] using hi))).step
    intro ds hds
    have hdl : ∀ e ∈ ds.map (fun e => (e.1, e.2.indices)), e.2.length = 4 := fun e he => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp he; exact WVec.indices_length _
    have hok' : segsOk w 0 (brSegsO (ds.map fun e => (e.1, e.2.indices))) := by
      refine listSegs_ok w _ _ ?_
      rw [segsOk_append]
      exact ⟨flatMap_range_ok w _ (kidSegsO_ok w _ hdl) 16 _, ⟨trivial, trivial⟩⟩
    have he : (brSegsO (ds.map fun e => (e.1, e.2.indices))).flatMap (Seg.eval w) =
        (OT.build (holeRef w sb) lf (.br kids)).enc := by
      simp only [brSegsO, OT.build, Node.enc]
      refine listSegs_eval w _ 0 ?_ _ ?_
      · rw [segsOk_append]
        exact ⟨flatMap_range_ok w _ (kidSegsO_ok w _ hdl) 16 _, ⟨trivial, trivial⟩⟩
      · rw [List.flatMap_append, encKids_map, List.flatten_append, flatMap_range_assoc, List.map_map,
          flatten_map]
        simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil, List.flatten_cons,
          List.flatten_nil]
        congr 1
        exact flatMap_range_congr _ _ 16 fun j _ => kidSegsO_eval w ds _ hds j
    refine (keccakLayW_digest w _ hok' _ he).weaken fun out hout => ?_
    have hH : Hashed w out (OT.build (holeRef w sb) lf (.br kids)) := by
      refine ⟨hout, rfl, ?_⟩
      rw [← he, eval_length w _ 0 hok', brSegsO_len]
      have hi : (ds.map fun e => (e.1, e.2.indices)).map (fun e => (e.1, z4)) = kids.idxs.map (·, z4) := by
        rw [List.map_map, ← OKids.build_idxs (holeRef w sb) lf kids, ← kidsRel_idxs w ds _ hds, List.map_map]
        rfl
      rw [hi]; exact hok.1
    exact ⟨hH.ref, fun _ => hH⟩
theorem OKids.digW_sound (w : Nat → BitVec 64) (sb : Nat) (bots : Nat → WVec 4) (lf : Nat → Node) :
    ∀ ks : OKids, ks.Ok = true → (∀ i ∈ ks.bots, Hashed w (bots i) (lf i)) →
      SlabSound w (ks.digW sb bots) (fun ds => KidsRel w ds (ks.build (holeRef w sb) lf))
  | .nil, _, _ => SlabSound.pure w _ trivial
  | .cons j t rest, hok, hb => by
    simp only [OKids.Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold OKids.digW
    apply (OT.digW_sound w sb bots lf t hok.1.2
      (fun i hi => hb i (by simp [OKids.bots, hi]))).step; intro d hd
    apply (OKids.digW_sound w sb bots lf rest hok.2
      (fun i hi => hb i (by simp [OKids.bots, hi]))).step; intro r hr
    exact SlabSound.pure w _ ⟨rfl, hd.1, hr⟩
end

#assert_std_axioms OT.digW_sound

/-! ## Well formed, not a stub -/

theorem getD_range_map (f : Nat → Node) {j : Nat} (hj : j < 16) : ((List.range 16).map f).getD j .empty = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

mutual
theorem OT.wf_build (st : Nat → Raw) (lf : Nat → Node) (hst : ∀ h, ∃ d : Raw, d.length = 32 ∧ st h = rlpBytes d) :
    ∀ t : OT, t.NibsOk → (∀ i ∈ t.bots, Wf true (lf i)) → Wf true (t.build st lf)
  | .leaf i, _, hl => hl i (by simp [OT.bots])
  | .hole h, _, _ => by
    obtain ⟨d, hd, he⟩ := hst h
    simp only [OT.build, he]; exact .stub hd
  | .ext p c, hn, hl => .ext hn.1 hn.2.1 (OT.wf_build st lf hst c hn.2.2 (fun i hi => hl i (by simpa [OT.bots] using hi)))
  | .br kids, hn, hl => by
    refine .branch (by simp) fun m => ?_
    by_cases hm : m < 16
    · rw [getD_range_map _ hm]
      exact OKids.wf_lookup st lf hst kids hn (fun i hi => hl i (by simpa [OT.bots] using hi)) m
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hm)]
      exact .empty true
theorem OKids.wf_lookup (st : Nat → Raw) (lf : Nat → Node) (hst : ∀ h, ∃ d : Raw, d.length = 32 ∧ st h = rlpBytes d) :
    ∀ kids : OKids, kids.NibsOk → (∀ i ∈ kids.bots, Wf true (lf i)) →
      ∀ m, Wf true (((kids.build st lf).lookup m).getD .empty)
  | .nil, _, _, _ => .empty true
  | .cons j t rest, hn, hl, m => by
    simp only [OKids.build, List.lookup_cons]
    by_cases h : m = j
    · subst h
      simp only [beq_self_eq_true, Option.getD_some]
      exact OT.wf_build st lf hst t hn.1 (fun i hi => hl i (by simp [OKids.bots, hi]))
    · have hb : (m == j) = false := by simp [h]
      simp only [hb]
      exact OKids.wf_lookup st lf hst rest hn.2 (fun i hi => hl i (by simp [OKids.bots, hi])) m
end

theorem holeRef_wf (w : Nat → BitVec 64) (sb : Nat) : ∀ h, ∃ d : Raw, d.length = 32 ∧ holeRef w sb h = rlpBytes d :=
  fun h => ⟨_, by rw [wordBytes_length]; rfl, rfl⟩

theorem OT.build_not_stub (st : Nat → Raw) (lf : Nat → Node) (hlf : ∀ i, (lf i).isStub = false) :
    ∀ t : OT, t.isHole = false → (t.build st lf).isStub = false
  | .leaf i, _ => hlf i
  | .hole _, h => by simp [OT.isHole] at h
  | .ext _ _, _ => rfl
  | .br _, _ => rfl

#assert_std_axioms OT.wf_build

/-! ## A trie that may be empty -/

/-- An opened trie, or the empty one. -/
def optBuild (st : Nat → Raw) (lf : Nat → Node) : Option OT → Node
  | none => .empty
  | some t => t.build st lf

theorem relabel_optBuild (f g : Raw → Raw) (st : Nat → Raw) (lf : Nat → Node) (t : Option OT) :
    relabel f g (optBuild st lf t) = optBuild (fun h => g (st h)) (fun i => relabel f g (lf i)) t := by
  cases t with
  | none => rfl
  | some t => exact relabel_build f g st lf t

/-- The symbols: hole `h`'s reference the bytes of `h`. -/
def symHole (h : Nat) : Raw := beBytes h

/-- Relabel the symbol of hole `h` to its reference under `w`. -/
def holeOf (w : Nat → BitVec 64) (sb : Nat) (r : Raw) : Raw := holeRef w sb (Osaka.big r)

theorem holeOf_sym (w : Nat → BitVec 64) (sb h : Nat) : holeOf w sb (symHole h) = holeRef w sb h := by
  simp [holeOf, symHole, big_beBytes]

mutual
/-- Extension paths are nibbles, shorter than `2 ^ 32`, as a check. -/
def OT.nibsB : OT → Bool
  | .leaf _ => true
  | .hole _ => true
  | .ext p c => p.all (· < 16) && decide (p.length < 2 ^ 32) && c.nibsB
  | .br kids => kids.nibsB
def OKids.nibsB : OKids → Bool
  | .nil => true
  | .cons _ t rest => t.nibsB && rest.nibsB
end

mutual
theorem OT.nibsOk_of : ∀ t : OT, t.nibsB = true → t.NibsOk
  | .leaf _, _ => trivial
  | .hole _, _ => trivial
  | .ext p c, h => by
    simp only [OT.nibsB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, OT.nibsOk_of c h.2⟩
  | .br kids, h => OKids.nibsOk_of kids h
theorem OKids.nibsOk_of : ∀ k : OKids, k.nibsB = true → k.NibsOk
  | .nil, _ => trivial
  | .cons _ t rest, h => by
    simp only [OKids.nibsB, Bool.and_eq_true] at h
    exact ⟨OT.nibsOk_of t h.1, OKids.nibsOk_of rest h.2⟩
end


mutual
theorem OT.digW_noPub (sb : Nat) (bots : Nat → WVec 4) : ∀ t : OT, Sym.NoPub (t.digW sb bots)
  | .leaf _ => Sym.NoPub.pure _
  | .hole _ => Sym.NoPub.pure _
  | .ext _ c => Sym.NoPub.bind (OT.digW_noPub sb bots c) fun _ => Sym.NoPub.of (keccakLayW_pubIoRev _ _)
  | .br kids => Sym.NoPub.bind (OKids.digW_noPub sb bots kids) fun _ => Sym.NoPub.of (keccakLayW_pubIoRev _ _)
theorem OKids.digW_noPub (sb : Nat) (bots : Nat → WVec 4) : ∀ k : OKids, Sym.NoPub (k.digW sb bots)
  | .nil => Sym.NoPub.pure _
  | .cons _ t rest => Sym.NoPub.bind (OT.digW_noPub sb bots t) fun _ =>
      Sym.NoPub.bind (OKids.digW_noPub sb bots rest) fun _ => Sym.NoPub.pure _
end


end Dreggference.Evm.TrieOpen

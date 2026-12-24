-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.Trie
import Dreggference.Evm.KeccakBridge
import Dsig.Prelude.CollisionIn
import Dsig.Tactics.StdAxioms

/-!
# Ethereum's Merkle-Patricia trie as a Lean object, with update

The state trie and every account's storage trie map 32-byte keys (64 nibbles of the Keccak-256
of the address or the slot) to RLP byte strings. `Node` is a trie node; `Node.stub` is a subtree
that a proof leaves unopened, standing for its reference bytes (the RLP string of its 32-byte
hash, or its own encoding when that is shorter than 32 bytes). `Node.enc` is the node's RLP
encoding, `rootOf` the Keccak-256 of the root's encoding: for a trie without stubs this is the
root a block header commits to (checked on a recorded storage trie below).

`get` reads a key: `some (some v)` present, `some none` absent, `none` when the walk reaches a
stub. `put` writes a nonempty value and `del` removes a key, keeping the trie in the canonical
shape Ethereum hashes: a leaf split into a branch on the first differing nibble, under an
extension for the shared prefix; a branch left with one child folded into its parent's path.
Both return `none` when the path needs a node that is a stub; a branch left with a single child
needs that child opened, because folding changes the child's own encoding.

Storage and state keys all have 64 nibbles, so branches never carry a value (`enc` writes the
seventeenth item empty).

Proved here, standard axioms only:
* `put_get`, `del_get`: on a trie without stubs whose keys have `n` nibbles (`Shaped n`), a
  write or a removal succeeds, keeps the trie shaped, and changes what exactly one key reads.
* `refines_enc`, `refines_put`, `refines_del`: a trie with some subtrees left as stubs
  (`Refines P T`) has the root of the whole trie, and a write or removal that succeeds on it is
  the same write or removal on the whole trie, up to stubs.
* `storage_transition`: writes in order on an opened path give the root of the whole storage
  after those writes, and that storage reads as before updated by the writes (`readAfter`).
* `canon_unique`, `put_canon`, `del_canon`: tries in the shape Ethereum hashes (`Canon`) are
  determined by what they hold, and writes and removals keep that shape.
* `storage_root_after`: from an opened path of a storage trie in Ethereum's shape, the root
  after writes is the root of every trie in that shape holding the updated contents.

* `refines_of_root`: an opened path (`Wf true`) with the root of a trie without stubs
  (`Wf false`) refines it, or two distinct byte strings have one Keccak-256 digest; built on
  RLP read-back (`rlpBytes_inj`, `rlpList_inj`), hex-prefix read-back (`hp_inj`) and one level
  of `enc` read back for well-formed nodes (`bind_aux`).
* `storage_root_of_root`: the two together. An opened path with an account's storage root,
  after writes that succeed on it, has the root Ethereum assigns to the updated storage, or
  Keccak-256 has a collision.
-/

namespace Dreggference.Evm.StateTrie
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
set_option autoImplicit false

/-! ## RLP and hex-prefix encoding -/

/-- Minimal big-endian bytes of a natural: `[]` for zero. -/
def beBytes (n : Nat) : Raw :=
  if h : n = 0 then [] else beBytes (n / 256) ++ [UInt8.ofNat (n % 256)]
termination_by n
decreasing_by omega

def rlpHeader (base len : Nat) : Raw :=
  if len < 56 then [UInt8.ofNat (base + len)]
  else
    let l := beBytes len
    UInt8.ofNat (base + 55 + l.length) :: l

/-- The RLP string of a byte string. -/
def rlpBytes (b : Raw) : Raw :=
  if b.length = 1 ∧ (b.headD 0).toNat < 128 then b else rlpHeader 128 b.length ++ b

/-- The RLP list of already encoded items. -/
def rlpList (items : List Raw) : Raw :=
  let body := items.flatten
  rlpHeader 192 body.length ++ body

def packNibs : List Nat → Raw
  | a :: b :: r => UInt8.ofNat (16 * a + b) :: packNibs r
  | _ => []

/-- Hex-prefix encoding of a nibble path: flag 2 for a leaf, plus 1 when the length is odd. -/
def hp (p : List Nat) (leaf : Bool) : Raw :=
  let f := if leaf then 2 else 0
  if p.length % 2 = 1 then UInt8.ofNat (16 * (f + 1) + p.headD 0) :: packNibs p.tail
  else UInt8.ofNat (16 * f) :: packNibs p

/-- Keccak-256 as Jaune's EVM evaluates `KECCAK256`, as 32 bytes. The circuit's Keccak gadget
computes the same bytes (`KeccakBridge.keccak256Words_eq_jaune`). -/
def kec (e : Raw) : Raw := (Jaune.Bytes.keccak e).toBytes

theorem kec_length (e : Raw) : (kec e).length = 32 := by
  unfold kec
  rw [← KeccakBridge.keccak256Words_eq_jaune, Dsig.Compiler.SlabKeccak.flatMap_le8_length]
  rfl

/-- The reference to a child with encoding `e`: the encoding itself when shorter than 32 bytes,
else the RLP string of its Keccak-256. -/
def refOf (e : Raw) : Raw :=
  if e.length < 32 then e else rlpBytes (kec e)

/-! ## Nodes -/

inductive Node where
  | empty
  /-- An unopened subtree, standing for its reference bytes. -/
  | stub (ref : Raw)
  | leaf (path : List Nat) (value : Raw)
  | ext (path : List Nat) (child : Node)
  | branch (children : List Node)
  deriving Inhabited, Repr

/-- The reference of a child given its encoding: stubs are their reference, the empty node is
the empty string. -/
def childRef (c : Node) (e : Raw) : Raw :=
  match c with
  | .stub r => r
  | .empty => [0x80]
  | _ => refOf e

mutual
def Node.enc : Node → Raw
  | .empty => [0x80]
  | .stub r => r
  | .leaf p v => rlpList [rlpBytes (hp p true), rlpBytes v]
  | .ext p c => rlpList [rlpBytes (hp p false), childRef c c.enc]
  | .branch cs => rlpList (Node.encKids cs ++ [[0x80]])
def Node.encKids : List Node → List Raw
  | [] => []
  | c :: cs => childRef c c.enc :: Node.encKids cs
end

/-- The root hash: Keccak-256 of the root node's encoding, however short. -/
def rootOf (t : Node) : Raw := kec t.enc

/-! ## Reading -/

mutual
def Node.get : Node → List Nat → Option (Option Raw)
  | .empty, _ => some none
  | .stub _, _ => none
  | .leaf p v, k => some (if p = k then some v else none)
  | .ext p c, k => if p.isPrefixOf k then c.get (k.drop p.length) else some none
  | .branch _, [] => some none
  | .branch cs, n :: k => Node.getKids cs n k
def Node.getKids : List Node → Nat → List Nat → Option (Option Raw)
  | [], _, _ => some none
  | c :: _, 0, k => c.get k
  | _ :: cs, n + 1, k => Node.getKids cs n k
end

/-! ## Writing -/

/-- Common prefix of two paths and the two remainders. -/
def split : List Nat → List Nat → List Nat × List Nat × List Nat
  | a :: p, b :: k =>
    if a = b then
      let (c, p', k') := split p k
      (a :: c, p', k')
    else ([], a :: p, b :: k)
  | p, k => ([], p, k)

def emptyKids : List Node := List.replicate 16 .empty

/-- A branch with two children. -/
def branch2 (a : Nat) (x : Node) (b : Nat) (y : Node) : Node :=
  .branch ((emptyKids.set a x).set b y)

/-- A node under a shared path, if any. -/
def wrap (c : List Nat) (n : Node) : Node := if c = [] then n else .ext c n

mutual
/-- Write a value at a key. -/
def Node.put : Node → List Nat → Raw → Option Node
  | .empty, k, v => some (.leaf k v)
  | .stub _, _, _ => none
  | .leaf p w, k, v =>
    if p = k then some (.leaf k v)
    else match split p k with
      | (c, a :: p', b :: k') => some (wrap c (branch2 a (.leaf p' w) b (.leaf k' v)))
      | _ => none
  | .ext p ch, k, v =>
    match split p k with
    | (_, [], k') => (ch.put k' v).map (.ext p ·)
    | (c, a :: p', b :: k') => some (wrap c (branch2 a (wrap p' ch) b (.leaf k' v)))
    | _ => none
  | .branch _, [], _ => none
  | .branch cs, n :: k, v => (Node.putKids cs n k v).map .branch
def Node.putKids : List Node → Nat → List Nat → Raw → Option (List Node)
  | [], _, _, _ => none
  | c :: cs, 0, k, v => (c.put k v).map (· :: cs)
  | c :: cs, n + 1, k, v => (Node.putKids cs n k v).map (c :: ·)
end

def Node.isEmpty : Node → Bool
  | .empty => true
  | _ => false

/-- Put nibble `n` in front of the path of a branch's only remaining child. -/
def lift (n : Nat) : Node → Option Node
  | .leaf p v => some (.leaf (n :: p) v)
  | .ext p c => some (.ext (n :: p) c)
  | .branch cs => some (.ext [n] (.branch cs))
  | _ => none

/-- An extension over a child that a removal may have changed. -/
def join (p : List Nat) : Node → Option Node
  | .empty => some .empty
  | .leaf q v => some (.leaf (p ++ q) v)
  | .ext q c => some (.ext (p ++ q) c)
  | .branch cs => some (.ext p (.branch cs))
  | .stub _ => none

/-- The index of the only nonempty child, when exactly one is. -/
def sole (cs : List Node) : Option Nat :=
  match (List.range cs.length).filter (fun i => !(cs.getD i .empty).isEmpty) with
  | [i] => some i
  | _ => none

/-- A branch after one child changed: kept while two children remain, folded otherwise. -/
def settle (cs : List Node) : Option Node :=
  match sole cs with
  | some i => lift i (cs.getD i .empty)
  | none => some (.branch cs)

mutual
/-- Remove a key; absent keys leave the trie as it is. -/
def Node.del : Node → List Nat → Option Node
  | .empty, _ => some .empty
  | .stub _, _ => none
  | .leaf p w, k => some (if p = k then .empty else .leaf p w)
  | .ext p ch, k =>
    if p.isPrefixOf k then (ch.del (k.drop p.length)).bind (join p) else some (.ext p ch)
  | .branch cs, [] => some (.branch cs)
  | .branch cs, n :: k => (Node.delKids cs n k).bind settle
def Node.delKids : List Node → Nat → List Nat → Option (List Node)
  | [], _, _ => none
  | c :: cs, 0, k => (c.del k).map (· :: cs)
  | c :: cs, n + 1, k => (Node.delKids cs n k).map (c :: ·)
end

/-- A storage write: slot values are stored as the RLP string of their minimal big-endian
bytes, and writing zero removes the slot. -/
def Node.store (t : Node) (k : List Nat) (v : Nat) : Option Node :=
  if v = 0 then t.del k else t.put k (rlpBytes (beBytes v))

/-- The trie key of a storage slot: the nibbles of Keccak-256 of its 32 big-endian bytes. -/
def slotKey (slot : Nat) : List Nat :=
  (Trie.nibbles (kec (Trie.word slot))).map (·.toNat)

/-! ## Reading after a write

`Shaped n t`: `t` has no stubs, every key below it has `n` nibbles, every nibble is below 16,
every extension path is nonempty and every branch has 16 children. `put_get`: on such a trie a
write at a key of `n` nibbles succeeds, keeps the trie shaped, and afterwards every key reads
as before except the written one, which reads the written value. -/

def Nibs (p : List Nat) : Prop := ∀ x ∈ p, x < 16

inductive Shaped : Nat → Node → Prop
  | empty (n : Nat) : Shaped n .empty
  | leaf {n : Nat} {p : List Nat} {v : Raw} : p.length = n → Nibs p → Shaped n (.leaf p v)
  | ext {n : Nat} {p : List Nat} {c : Node} : p ≠ [] → p.length ≤ n → Nibs p →
      Shaped (n - p.length) c → Shaped n (.ext p c)
  | branch {n : Nat} {cs : List Node} : cs.length = 16 → (∀ c ∈ cs, Shaped n c) →
      Shaped (n + 1) (.branch cs)

@[simp] theorem get_empty (k : List Nat) : Node.empty.get k = some none := by simp [Node.get]
@[simp] theorem get_leaf (p k : List Nat) (v : Raw) :
    (Node.leaf p v).get k = some (if p = k then some v else none) := by simp [Node.get]
theorem get_ext (p k : List Nat) (c : Node) :
    (Node.ext p c).get k = if p.isPrefixOf k then c.get (k.drop p.length) else some none := by
  simp [Node.get]
@[simp] theorem get_branch_nil (cs : List Node) : (Node.branch cs).get [] = some none := by
  simp [Node.get]

theorem getKids_eq : ∀ (cs : List Node) (i : Nat) (k : List Nat),
    Node.getKids cs i k = (cs.getD i .empty).get k
  | [], i, k => by simp [Node.getKids]
  | c :: cs, 0, k => by simp [Node.getKids]
  | c :: cs, i + 1, k => by simp [Node.getKids, getKids_eq cs i k]

@[simp] theorem get_branch_cons (cs : List Node) (j : Nat) (r : List Nat) :
    (Node.branch cs).get (j :: r) = (cs.getD j .empty).get r := by
  simp [Node.get, getKids_eq]

theorem putKids_eq : ∀ (cs : List Node) (i : Nat) (k : List Nat) (v : Raw), i < cs.length →
    Node.putKids cs i k v = ((cs.getD i .empty).put k v).map (cs.set i ·)
  | [], i, k, v, h => by simp at h
  | c :: cs, 0, k, v, _ => by
    simp only [Node.putKids, List.getD_cons_zero]
    cases c.put k v <;> rfl
  | c :: cs, i + 1, k, v, h => by
    simp only [Node.putKids, List.getD_cons_succ, List.set_cons_succ]
    rw [putKids_eq cs i k v (by simpa using h)]
    cases (cs.getD i .empty).put k v <;> rfl

theorem split_spec : ∀ (p k : List Nat),
    p = (split p k).1 ++ (split p k).2.1 ∧ k = (split p k).1 ++ (split p k).2.2 ∧
      ∀ a b x y, (split p k).2.1 = a :: x → (split p k).2.2 = b :: y → a ≠ b
  | a :: p, b :: k => by
    by_cases h : a = b
    · subst h
      obtain ⟨h1, h2, h3⟩ := split_spec p k
      simp only [split, List.cons_append]
      exact ⟨congrArg _ h1, congrArg _ h2, h3⟩
    · simp only [split, if_neg h]
      refine ⟨by simp, by simp, ?_⟩
      intro a' b' x y h1 h2
      cases h1; cases h2; exact h
  | [], k => by simp [split]
  | a :: p, [] => by simp [split]

theorem isPrefixOf_append (c r : List Nat) : c.isPrefixOf (c ++ r) = true := by
  rw [List.isPrefixOf_iff_prefix]; exact List.prefix_append c r

theorem emptyKids_length : emptyKids.length = 16 := rfl

theorem emptyKids_getD (j : Nat) : (emptyKids[j]?).getD .empty = .empty := by
  unfold emptyKids; rw [List.getElem?_replicate]; split <;> rfl

/-- How a branch of two children under a shared path reads. -/
theorem get_wrap_branch2 (c : List Nat) {a b : Nat} (x y : Node) (hab : a ≠ b) (ha : a < 16)
    (hb : b < 16) (k : List Nat) :
    (wrap c (branch2 a x b y)).get k =
      if c.isPrefixOf k then
        match k.drop c.length with
        | [] => some none
        | j :: r => if j = a then x.get r else if j = b then y.get r else some none
      else some none := by
  have hbr : ∀ k', (branch2 a x b y).get k' = match k' with
      | [] => some none
      | j :: r => if j = a then x.get r else if j = b then y.get r else some none := by
    intro k'
    cases k' with
    | nil => simp [branch2]
    | cons j r =>
      simp only [branch2, get_branch_cons, List.getD_eq_getElem?_getD, List.getElem?_set,
        List.length_set, emptyKids_length]
      by_cases hj : j = b
      · subst hj; simp [hb, Ne.symm hab]
      · by_cases hja : j = a
        · subst hja; simp [ha, hab, Ne.symm hj]
        · simp only [Ne.symm hj, Ne.symm hja, hj, hja, ite_false, emptyKids_getD, get_empty]
  unfold wrap
  split
  · next hc => subst hc; simp [hbr]
  · rw [get_ext]; split <;> simp [hbr, *]

theorem get_wrap (c k : List Nat) (X : Node) :
    (wrap c X).get k = if c.isPrefixOf k then X.get (k.drop c.length) else some none := by
  unfold wrap
  split
  · next hc => subst hc; simp
  · exact get_ext c k X

theorem isPrefixOf_append_append (c x y : List Nat) :
    (c ++ x).isPrefixOf (c ++ y) = x.isPrefixOf y := by
  induction c with
  | nil => rfl
  | cons a c ih => simp [List.isPrefixOf, ih]

theorem prefix_of_isPrefixOf {c k : List Nat} (h : c.isPrefixOf k = true) : ∃ r, k = c ++ r := by
  obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.mp h
  exact ⟨r, hr.symm⟩

theorem not_isPrefixOf_of {c q k : List Nat} (hc : c.isPrefixOf k = false) :
    (c ++ q).isPrefixOf k = false := by
  cases h : (c ++ q).isPrefixOf k
  · rfl
  · obtain ⟨r, rfl⟩ := prefix_of_isPrefixOf h
    rw [List.append_assoc, isPrefixOf_append] at hc
    cases hc

theorem nibs_append {a b : List Nat} : Nibs (a ++ b) ↔ Nibs a ∧ Nibs b := by
  simp only [Nibs, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem nibs_cons {a : Nat} {b : List Nat} : Nibs (a :: b) ↔ a < 16 ∧ Nibs b := by
  simp [Nibs]

theorem shaped_branch2 {m a b : Nat} {x y : Node}
    (hx : Shaped m x) (hy : Shaped m y) : Shaped (m + 1) (branch2 a x b y) := by
  refine .branch (by simp [emptyKids_length]) ?_
  intro z hz
  rcases List.mem_or_eq_of_mem_set hz with hz | rfl
  · rcases List.mem_or_eq_of_mem_set hz with hz | rfl
    · unfold emptyKids at hz
      rw [List.eq_of_mem_replicate hz]
      exact .empty m
    · exact hx
  · exact hy

theorem shaped_wrap {n : Nat} {c : List Nat} {X : Node} (hc : c.length ≤ n) (hn : Nibs c)
    (hX : Shaped (n - c.length) X) : Shaped n (wrap c X) := by
  unfold wrap
  split
  · next h => subst h; simpa using hX
  · next h => exact .ext h hc hn hX

theorem drop_skip (c r : List Nat) (j m : Nat) :
    List.drop (c.length + (m + 1)) (c ++ j :: r) = List.drop m r := by
  induction c with
  | nil => rw [List.nil_append, List.length_nil, Nat.zero_add, List.drop_succ_cons]
  | cons a c ih =>
    rw [List.cons_append, List.length_cons,
      show c.length + 1 + (m + 1) = (c.length + (m + 1)) + 1 by omega, List.drop_succ_cons, ih]

theorem put_get {n : Nat} {t : Node} (ht : Shaped n t) :
    ∀ (k : List Nat) (v : Raw), k.length = n → Nibs k →
      ∃ t', t.put k v = some t' ∧ Shaped n t' ∧
        ∀ k', k'.length = n → t'.get k' = if k' = k then some (some v) else t.get k' := by
  induction ht with
  | empty n =>
    intro k v hk hkn
    refine ⟨.leaf k v, by simp [Node.put], .leaf hk hkn, ?_⟩
    intro k' _
    by_cases h : k' = k
    · subst h; simp
    · simp [h, Ne.symm h]
  | @leaf n p w hp hpn =>
    intro k v hk hkn
    by_cases hpk : p = k
    · subst hpk
      refine ⟨.leaf p v, by simp [Node.put], .leaf hp hpn, ?_⟩
      intro k' _
      by_cases h : k' = p
      · subst h; simp
      · simp [h, Ne.symm h]
    · obtain ⟨e1, e2, e3⟩ := split_spec p k
      generalize hs : split p k = s at e1 e2 e3
      obtain ⟨c, P, K⟩ := s
      simp only at e1 e2 e3
      have hlen : P.length = K.length := by
        have := congrArg List.length e1; have := congrArg List.length e2
        simp at *; omega
      cases P with
      | nil =>
        cases K with
        | nil => exact absurd (e1.trans e2.symm) hpk
        | cons => simp at hlen
      | cons a p' =>
        cases K with
        | nil => simp at hlen
        | cons b k' =>
          have hab := e3 a b p' k' rfl rfl
          subst e1 e2
          rw [nibs_append, nibs_cons] at hpn hkn
          refine ⟨wrap c (branch2 a (.leaf p' w) b (.leaf k' v)), ?_, ?_, ?_⟩
          · simp [Node.put, hpk, hs]
          · simp only [List.length_append, List.length_cons] at hp hk hlen
            refine shaped_wrap (by omega) hpn.1 ?_
            rw [show n - c.length = p'.length + 1 by omega]
            exact shaped_branch2 (.leaf rfl hpn.2.2) (.leaf (by omega) hkn.2.2)
          · intro q hq
            rw [get_wrap_branch2 c _ _ hab hpn.2.1 hkn.2.1, get_leaf]
            cases hc : c.isPrefixOf q with
            | false =>
              have h1 : q ≠ c ++ b :: k' := fun h => by subst h; rw [isPrefixOf_append] at hc; cases hc
              have h2 : c ++ a :: p' ≠ q := fun h => by subst h; rw [isPrefixOf_append] at hc; cases hc
              simp [h1, h2]
            | true =>
              obtain ⟨r, rfl⟩ := prefix_of_isPrefixOf hc
              simp only [ite_true, List.drop_left, List.append_cancel_left_eq]
              cases r with
              | nil => simp at hq hp; omega
              | cons j r =>
                simp only [List.cons.injEq]
                by_cases hja : j = a
                · subst hja
                  simp [hab, get_leaf]
                · by_cases hjb : j = b
                  · subst hjb
                    by_cases h : k' = r
                    · simp [h, hab, Ne.symm hab]
                    · simp [h, hab, Ne.symm hab, Ne.symm h]
                  · simp [hja, hjb, Ne.symm hja]
  | @ext n p ch hne hle hpn hch ih =>
    intro k v hk hkn
    obtain ⟨e1, e2, e3⟩ := split_spec p k
    generalize hs : split p k = s at e1 e2 e3
    obtain ⟨c, P, K⟩ := s
    simp only at e1 e2 e3
    cases P with
    | nil =>
      simp only [List.append_nil] at e1
      subst e1 e2
      rw [nibs_append] at hkn
      obtain ⟨ch', hput, hsh, hget⟩ := ih K v (by simp at hk; omega) hkn.2
      refine ⟨.ext p ch', by simp [Node.put, hs, hput], .ext hne hle hpn hsh, ?_⟩
      intro q hq
      rw [get_ext, get_ext]
      cases hc : p.isPrefixOf q with
      | false =>
        have : q ≠ p ++ K := fun h => by subst h; rw [isPrefixOf_append] at hc; cases hc
        simp [this]
      | true =>
        obtain ⟨r, rfl⟩ := prefix_of_isPrefixOf hc
        simp only [ite_true, List.drop_left, List.append_cancel_left_eq]
        exact hget r (by simp at hq; omega)
    | cons a p' =>
      cases K with
      | nil =>
        subst e1 e2
        simp at hle hk; omega
      | cons b k' =>
        have hab := e3 a b p' k' rfl rfl
        subst e1 e2
        rw [nibs_append, nibs_cons] at hpn hkn
        simp only [List.length_append, List.length_cons] at hle hk hch
        refine ⟨wrap c (branch2 a (wrap p' ch) b (.leaf k' v)), ?_, ?_, ?_⟩
        · simp [Node.put, hs]
        · refine shaped_wrap (by omega) hpn.1 ?_
          rw [show n - c.length = (n - c.length - 1) + 1 by omega]
          refine shaped_branch2 (shaped_wrap (by omega) hpn.2.2 ?_)
            (.leaf (by omega) hkn.2.2)
          rw [show n - c.length - 1 - p'.length = n - (c.length + (p'.length + 1)) by omega]
          exact hch
        · intro q hq
          rw [get_wrap_branch2 c _ _ hab hpn.2.1 hkn.2.1, get_ext]
          cases hc : c.isPrefixOf q with
          | false =>
            have h1 : q ≠ c ++ b :: k' := fun h => by subst h; rw [isPrefixOf_append] at hc; cases hc
            simp [h1, not_isPrefixOf_of hc]
          | true =>
            obtain ⟨r, rfl⟩ := prefix_of_isPrefixOf hc
            simp only [ite_true, List.drop_left, List.append_cancel_left_eq, isPrefixOf_append_append]
            cases r with
            | nil => simp at hq; omega
            | cons j r =>
              by_cases hja : j = a
              · subst hja
                simp only [ite_true, List.cons.injEq, hab, false_and, ite_false, get_wrap,
                  List.isPrefixOf, decide_true, Bool.true_and, List.length_append,
                  List.length_cons]
                rw [drop_skip]
                simp
              · by_cases hjb : j = b
                · subst hjb
                  by_cases h : r = k'
                  · subst h; simp [hja, Ne.symm hja, List.isPrefixOf, hab, Ne.symm hab]
                  · simp [hja, Ne.symm hja, h, Ne.symm h, List.isPrefixOf, hab, Ne.symm hab]
                · simp [hja, hjb, List.isPrefixOf]
                  intro h; exact absurd h.symm hja
  | @branch n cs hlen hcs ih =>
    intro k v hk hkn
    cases k with
    | nil => simp at hk
    | cons j r =>
      rw [nibs_cons] at hkn
      have hj : j < cs.length := by omega
      have hmem : cs.getD j .empty ∈ cs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        exact List.getElem_mem hj
      obtain ⟨c', hput, hsh, hget⟩ := ih _ hmem r v (by simpa using hk) hkn.2
      refine ⟨.branch (cs.set j c'), ?_, ?_, ?_⟩
      · rw [Node.put, putKids_eq cs j r v hj, hput]; rfl
      · refine .branch (by simp [hlen]) ?_
        intro z hz
        rcases List.mem_or_eq_of_mem_set hz with hz | rfl
        · exact hcs z hz
        · exact hsh
      · intro q hq
        cases q with
        | nil => simp at hq
        | cons j' r' =>
          simp only [get_branch_cons, List.getD_eq_getElem?_getD, List.getElem?_set, List.cons.injEq]
          by_cases hjj : j = j'
          · subst hjj
            simp only [ite_true, hj, Option.getD_some, true_and]
            exact hget r' (by simpa using hq)
          · simp [hjj, Ne.symm hjj]

#assert_std_axioms put_get

/-! ## Reading after a removal

`del_get`: on a shaped trie, removing a key of `n` nibbles succeeds, keeps the trie shaped, and
afterwards that key is absent and every other key reads as before. A branch left with one
child is folded into its parent (`settle`), which `del_get` covers. -/

theorem delKids_eq : ∀ (cs : List Node) (i : Nat) (k : List Nat), i < cs.length →
    Node.delKids cs i k = ((cs.getD i .empty).del k).map (cs.set i ·)
  | [], i, k, h => by simp at h
  | c :: cs, 0, k, _ => by
    simp only [Node.delKids, List.getD_cons_zero]
    cases c.del k <;> rfl
  | c :: cs, i + 1, k, h => by
    simp only [Node.delKids, List.getD_cons_succ, List.set_cons_succ]
    rw [delKids_eq cs i k (by simpa using h)]
    cases (cs.getD i .empty).del k <;> rfl

theorem sole_spec {cs : List Node} {i : Nat} (h : sole cs = some i) :
    (cs.getD i .empty).isEmpty = false ∧ ∀ j, j ≠ i → (cs.getD j .empty).isEmpty = true := by
  unfold sole at h
  split at h
  · next l hl =>
    cases h
    have hi : i ∈ (List.range cs.length).filter (fun i => !(cs.getD i .empty).isEmpty) := by
      rw [hl]; exact List.mem_singleton_self i
    rw [List.mem_filter] at hi
    refine ⟨by simpa using hi.2, ?_⟩
    intro j hj
    cases hc : (cs.getD j .empty).isEmpty
    · exfalso
      by_cases hjl : j < cs.length
      · have : j ∈ (List.range cs.length).filter (fun i => !(cs.getD i .empty).isEmpty) := by
          rw [List.mem_filter, List.mem_range]
          refine ⟨hjl, ?_⟩
          show (!(cs.getD j .empty).isEmpty) = true
          rw [hc]; rfl
        rw [hl, List.mem_singleton] at this
        exact hj this
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hc
        cases hc
    · rfl
  · cases h

theorem isEmpty_get {c : Node} (h : c.isEmpty = true) (k : List Nat) : c.get k = some none := by
  cases c <;> simp_all [Node.isEmpty]

theorem drop_len_add (p r : List Nat) (m : Nat) : List.drop (p.length + m) (p ++ r) = List.drop m r := by
  induction p with
  | nil => simp
  | cons a p ih => rw [List.cons_append, List.length_cons, show p.length + 1 + m = (p.length + m) + 1 by omega,
      List.drop_succ_cons, ih]

/-- A shaped node that is not empty: a leaf, an extension or a branch. -/
theorem settle_spec {n : Nat} {cs : List Node} (hlen : cs.length = 16) (hcs : ∀ c ∈ cs, Shaped n c) :
    ∃ t, settle cs = some t ∧ Shaped (n + 1) t ∧
      ∀ j r, t.get (j :: r) = (cs.getD j .empty).get r := by
  unfold settle
  split
  · next i hi =>
    obtain ⟨hne, hrest⟩ := sole_spec hi
    have hil : i < cs.length := by
      rcases Nat.lt_or_ge i cs.length with h | h
      · exact h
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at hne; cases hne
    have hmem : cs.getD i .empty ∈ cs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]; exact List.getElem_mem hil
    have hsh := hcs _ hmem
    have hother : ∀ j r, j ≠ i → (cs.getD j .empty).get r = some none :=
      fun j r hj => isEmpty_get (hrest j hj) r
    have hi16 : i < 16 := by omega
    generalize hcdef : cs.getD i .empty = c at hne hsh hother ⊢
    cases hsh with
    | empty => cases hne
    | @leaf _ p v hp hpn =>
      refine ⟨.leaf (i :: p) v, rfl, .leaf (by simp [hp]) (nibs_cons.mpr ⟨hi16, hpn⟩), ?_⟩
      intro j r
      by_cases hj : j = i
      · subst hj; rw [hcdef]; simp
      · rw [hother j r hj]; simp [Ne.symm hj]
    | @ext _ p c' hne' hle hpn hc' =>
      refine ⟨.ext (i :: p) c', rfl, .ext (by simp) (by simp; omega) (nibs_cons.mpr ⟨hi16, hpn⟩)
        (by simpa using hc'), ?_⟩
      intro j r
      by_cases hj : j = i
      · subst hj; rw [hcdef]; simp [get_ext, List.isPrefixOf]
      · rw [hother j r hj, get_ext]; simp [List.isPrefixOf, Ne.symm hj]
    | @branch m cs' hl' hcs' =>
      refine ⟨.ext [i] (.branch cs'), rfl, .ext (by simp) (by simp) (nibs_cons.mpr ⟨hi16, by simp [Nibs]⟩)
        (by simpa using Shaped.branch hl' hcs'), ?_⟩
      intro j r
      by_cases hj : j = i
      · subst hj; rw [hcdef]; simp [get_ext, List.isPrefixOf]
      · rw [hother j r hj, get_ext]; simp [List.isPrefixOf, Ne.symm hj]
  · exact ⟨.branch cs, rfl, .branch hlen hcs, fun j r => by simp⟩

theorem join_spec {n : Nat} {p : List Nat} {c : Node} (hne : p ≠ []) (hle : p.length ≤ n) (hpn : Nibs p)
    (hc : Shaped (n - p.length) c) :
    ∃ t, join p c = some t ∧ Shaped n t ∧ ∀ k, t.get k = (Node.ext p c).get k := by
  generalize hm : n - p.length = m at hc
  cases hc with
  | empty =>
    refine ⟨.empty, rfl, .empty n, fun k => ?_⟩
    rw [get_ext]; split <;> simp
  | @leaf _ q v hq hqn =>
    refine ⟨.leaf (p ++ q) v, rfl, .leaf (by simp [hq]; omega) (nibs_append.mpr ⟨hpn, hqn⟩), fun k => ?_⟩
    rw [get_ext, get_leaf]
    cases hk : p.isPrefixOf k with
    | false =>
      have : p ++ q ≠ k := fun h => by subst h; rw [isPrefixOf_append] at hk; cases hk
      simp [this]
    | true =>
      obtain ⟨r, rfl⟩ := prefix_of_isPrefixOf hk
      simp
  | @ext _ q c' hqne hqle hqn hc' =>
    refine ⟨.ext (p ++ q) c', rfl, .ext (by simp [hne]) (by simp; omega) (nibs_append.mpr ⟨hpn, hqn⟩)
      (by rw [← hm] at hc'; simpa [Nat.sub_sub] using hc'), fun k => ?_⟩
    rw [get_ext, get_ext, get_ext]
    cases hk : p.isPrefixOf k with
    | false => simp [not_isPrefixOf_of hk]
    | true =>
      obtain ⟨r, rfl⟩ := prefix_of_isPrefixOf hk
      simp only [isPrefixOf_append_append, ite_true, List.drop_left, List.length_append]
      rw [drop_len_add]
  | @branch m cs hl hcs =>
    exact ⟨.ext p (.branch cs), rfl, .ext hne hle hpn (hm ▸ .branch hl hcs), fun _ => rfl⟩

theorem del_get {n : Nat} {t : Node} (ht : Shaped n t) :
    ∀ (k : List Nat), k.length = n → Nibs k →
      ∃ t', t.del k = some t' ∧ Shaped n t' ∧
        ∀ k', k'.length = n → t'.get k' = if k' = k then some none else t.get k' := by
  induction ht with
  | empty n =>
    intro k _ _
    exact ⟨.empty, by simp [Node.del], .empty n, fun k' _ => by split <;> simp⟩
  | @leaf n p w hp hpn =>
    intro k hk _
    by_cases hpk : p = k
    · subst hpk
      refine ⟨.empty, by simp [Node.del], .empty n, fun k' _ => ?_⟩
      by_cases h : k' = p
      · simp [h]
      · simp [h, Ne.symm h]
    · refine ⟨.leaf p w, by simp [Node.del, hpk], .leaf hp hpn, fun k' _ => ?_⟩
      by_cases h : k' = k
      · subst h; simp [hpk]
      · simp [h]
  | @ext n p ch hne hle hpn hch ih =>
    intro k hk hkn
    cases hpk : p.isPrefixOf k with
    | false =>
      refine ⟨.ext p ch, by simp [Node.del, hpk], .ext hne hle hpn hch, fun k' _ => ?_⟩
      by_cases h : k' = k
      · subst h; simp [get_ext, hpk]
      · simp [h]
    | true =>
      obtain ⟨K, rfl⟩ := prefix_of_isPrefixOf hpk
      rw [nibs_append] at hkn
      obtain ⟨ch', hdel, hsh, hget⟩ := ih K (by simp at hk; omega) hkn.2
      obtain ⟨t', hj, hsh', hget'⟩ := join_spec hne hle hpn hsh
      refine ⟨t', by simp [Node.del, hpk, hdel, hj], hsh', fun q hq => ?_⟩
      rw [hget', get_ext, get_ext]
      cases hc : p.isPrefixOf q with
      | false =>
        have : q ≠ p ++ K := fun h => by subst h; rw [isPrefixOf_append] at hc; cases hc
        simp [this]
      | true =>
        obtain ⟨r, rfl⟩ := prefix_of_isPrefixOf hc
        simp only [ite_true, List.drop_left, List.append_cancel_left_eq]
        exact hget r (by simp at hq; omega)
  | @branch n cs hlen hcs ih =>
    intro k hk hkn
    cases k with
    | nil => simp at hk
    | cons j r =>
      rw [nibs_cons] at hkn
      have hj : j < cs.length := by omega
      have hmem : cs.getD j .empty ∈ cs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        exact List.getElem_mem hj
      obtain ⟨c', hdel, hsh, hget⟩ := ih _ hmem r (by simpa using hk) hkn.2
      have hcs' : ∀ z ∈ cs.set j c', Shaped n z := by
        intro z hz
        rcases List.mem_or_eq_of_mem_set hz with hz | rfl
        · exact hcs z hz
        · exact hsh
      obtain ⟨t', hset, hsh', hget'⟩ := settle_spec (by simp [hlen]) hcs'
      refine ⟨t', ?_, hsh', ?_⟩
      · rw [Node.del, delKids_eq cs j r hj, hdel]; exact hset
      · intro q hq
        cases q with
        | nil => simp at hq
        | cons j' r' =>
          rw [hget']
          simp only [get_branch_cons, List.getD_eq_getElem?_getD, List.getElem?_set, List.cons.injEq]
          by_cases hjj : j = j'
          · subst hjj
            simp only [ite_true, hj, Option.getD_some, true_and]
            rw [← List.getD_eq_getElem?_getD]
            exact hget r' (by simpa using hq)
          · simp [hjj, Ne.symm hjj]

#assert_std_axioms del_get

/-! ## Opened paths

A proof of a write opens the nodes on the written key's path and leaves the rest as stubs.
`Refines P T`: `P` is `T` with some nonempty subtrees replaced by stubs holding their
references. Then `P` and `T` have the same root (`refines_enc`), and a write or removal on `P`
that succeeds is the same write or removal on `T`, again up to stubs (`refines_put`,
`refines_del`), so `store_root`: the root computed from the opened path after a write is the
root of the whole trie after that write. -/

inductive Refines : Node → Node → Prop
  | stub {r : Raw} {t : Node} : t.isEmpty = false → (∀ r', t ≠ .stub r') →
      childRef t t.enc = r → Refines (.stub r) t
  | empty : Refines .empty .empty
  | leaf (p : List Nat) (v : Raw) : Refines (.leaf p v) (.leaf p v)
  | ext (p : List Nat) {c c' : Node} : Refines c c' → Refines (.ext p c) (.ext p c')
  | branch {cs cs' : List Node} : cs.length = cs'.length →
      (∀ i, Refines (cs.getD i .empty) (cs'.getD i .empty)) → Refines (.branch cs) (.branch cs')

def Node.isStub : Node → Bool
  | .stub _ => true
  | _ => false

theorem encKids_map : ∀ cs : List Node, Node.encKids cs = cs.map fun c => childRef c c.enc
  | [] => by simp [Node.encKids]
  | c :: cs => by simp [Node.encKids, encKids_map cs]

theorem refines_enc {P T : Node} (h : Refines P T) :
    childRef P P.enc = childRef T T.enc ∧ (P.isStub = false → P.enc = T.enc) := by
  induction h with
  | stub hne hns href => exact ⟨href.symm, fun h => by cases h⟩
  | empty => exact ⟨rfl, fun _ => rfl⟩
  | leaf => exact ⟨rfl, fun _ => rfl⟩
  | @ext p c c' _ ih =>
    have he : (Node.ext p c).enc = (Node.ext p c').enc := by simp only [Node.enc, ih.1]
    exact ⟨by simp only [childRef, he], fun _ => he⟩
  | @branch cs cs' hl _ ih =>
    have hk : Node.encKids cs = Node.encKids cs' := by
      rw [encKids_map, encKids_map]
      apply List.ext_getElem (by simp [hl])
      intro i h1 h2
      have := (ih i).1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1),
        List.getElem?_eq_getElem (by simpa [hl] using h1), Option.getD_some] at this
      simpa using this
    have he : (Node.branch cs).enc = (Node.branch cs').enc := by simp only [Node.enc, hk]
    exact ⟨by simp only [childRef, he], fun _ => he⟩

theorem refines_isEmpty {P T : Node} (h : Refines P T) : P.isEmpty = T.isEmpty := by
  cases h with
  | stub hne => rw [hne]; rfl
  | _ => rfl

theorem refines_getD {cs cs' : List Node} (hl : cs.length = cs'.length)
    (h : ∀ i, Refines (cs.getD i .empty) (cs'.getD i .empty)) {j : Nat} {c' : Node} {t' : Node}
    (hc : Refines c' t') :
    ∀ i, Refines ((cs.set j c').getD i .empty) ((cs'.set j t').getD i .empty) := by
  intro i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, ← hl]
  by_cases hji : j = i
  · subst hji
    by_cases hj : j < cs.length
    · simpa [hj] using hc
    · have h1 : cs[j]? = none := List.getElem?_eq_none (by omega)
      have h2 : cs'[j]? = none := List.getElem?_eq_none (by omega)
      simp only [hj, h1, h2, if_false, ite_true, Option.getD_none]
      exact .empty
  · simpa [hji, List.getD_eq_getElem?_getD] using h i

theorem refines_wrap {X X' : Node} (c : List Nat) (h : Refines X X') : Refines (wrap c X) (wrap c X') := by
  unfold wrap; split
  · exact h
  · exact .ext c h

theorem refines_branch2 {x x' y y' : Node} (a b : Nat) (hx : Refines x x') (hy : Refines y y') :
    Refines (branch2 a x b y) (branch2 a x' b y') := by
  refine .branch (by simp) ?_
  have h0 : ∀ i, Refines (emptyKids.getD i .empty) (emptyKids.getD i .empty) := by
    intro i; rw [List.getD_eq_getElem?_getD, emptyKids_getD]; exact .empty
  exact refines_getD (by simp) (refines_getD rfl h0 hx) hy

theorem refines_put {P T : Node} (h : Refines P T) :
    ∀ (k : List Nat) (v : Raw) (P' : Node), P.put k v = some P' →
      ∃ T', T.put k v = some T' ∧ Refines P' T' := by
  induction h with
  | stub => intro k v P' hp; simp [Node.put] at hp
  | empty =>
    intro k v P' hp
    simp [Node.put] at hp; subst hp
    exact ⟨_, by simp [Node.put], .leaf k v⟩
  | leaf p w =>
    intro k v P' hp
    refine ⟨P', hp, ?_⟩
    simp only [Node.put] at hp
    split at hp
    · cases hp; exact .leaf _ _
    · split at hp
      · cases hp; exact refines_wrap _ (refines_branch2 _ _ (.leaf _ _) (.leaf _ _))
      · cases hp
  | @ext p c c' hc ih =>
    intro k v P' hp
    simp only [Node.put] at hp ⊢
    split at hp
    · next K hs =>
      obtain ⟨c'', hc'', hpc⟩ := Option.map_eq_some_iff.mp hp
      obtain ⟨t'', ht'', hr⟩ := ih K v c'' hc''
      subst hpc
      exact ⟨_, by rw [ht'']; rfl, .ext p hr⟩
    · next cc a p' b k' hs =>
      cases hp
      exact ⟨_, rfl, refines_wrap _ (refines_branch2 _ _ (refines_wrap _ hc) (.leaf _ _))⟩
    · cases hp
  | @branch cs cs' hl hcs ih =>
    intro k v P' hp
    cases k with
    | nil => simp [Node.put] at hp
    | cons j r =>
      simp only [Node.put] at hp ⊢
      by_cases hj : j < cs.length
      · rw [putKids_eq cs j r v hj] at hp
        obtain ⟨cs2, hcs2, rfl⟩ := Option.map_eq_some_iff.mp hp
        obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.mp hcs2
        obtain ⟨t'', ht'', hr⟩ := ih j r v c'' hc''
        rw [putKids_eq cs' j r v (by omega), ht'']
        exact ⟨_, rfl, .branch (by simp [hl]) (refines_getD hl hcs hr)⟩
      · exfalso
        have : Node.putKids cs j r v = none := by
          clear hp ih hcs hl
          induction cs generalizing j with
          | nil => simp [Node.putKids]
          | cons c cs ihc =>
            cases j with
            | zero => simp at hj
            | succ j => simp [Node.putKids, ihc j (by simpa using hj)]
        rw [this] at hp; cases hp

#assert_std_axioms refines_enc refines_put

theorem sole_congr {cs cs' : List Node} (hl : cs.length = cs'.length)
    (h : ∀ i, (cs.getD i .empty).isEmpty = (cs'.getD i .empty).isEmpty) : sole cs = sole cs' := by
  unfold sole
  rw [hl, List.filter_congr (fun i _ => by rw [h i])]

theorem refines_lift {c c' : Node} (i : Nat) (h : Refines c c') {L : Node} (hl : lift i c = some L) :
    ∃ L', lift i c' = some L' ∧ Refines L L' := by
  cases h with
  | stub => simp [lift] at hl
  | empty => simp [lift] at hl
  | leaf p v => simp [lift] at hl; subst hl; exact ⟨_, rfl, .leaf _ _⟩
  | ext p hc => simp [lift] at hl; subst hl; exact ⟨_, rfl, .ext _ hc⟩
  | branch hlen hcs => simp [lift] at hl; subst hl; exact ⟨_, rfl, .ext _ (.branch hlen hcs)⟩

theorem refines_join {c c' : Node} (p : List Nat) (h : Refines c c') {J : Node} (hj : join p c = some J) :
    ∃ J', join p c' = some J' ∧ Refines J J' := by
  cases h with
  | stub => simp [join] at hj
  | empty => simp [join] at hj; subst hj; exact ⟨_, rfl, .empty⟩
  | leaf q v => simp [join] at hj; subst hj; exact ⟨_, rfl, .leaf _ _⟩
  | ext q hc => simp [join] at hj; subst hj; exact ⟨_, rfl, .ext _ hc⟩
  | branch hlen hcs => simp [join] at hj; subst hj; exact ⟨_, rfl, .ext _ (.branch hlen hcs)⟩

theorem refines_settle {cs cs' : List Node} (hl : cs.length = cs'.length)
    (h : ∀ i, Refines (cs.getD i .empty) (cs'.getD i .empty)) {S : Node} (hs : settle cs = some S) :
    ∃ S', settle cs' = some S' ∧ Refines S S' := by
  unfold settle at hs ⊢
  rw [← sole_congr hl (fun i => refines_isEmpty (h i))]
  split at hs
  · exact refines_lift _ (h _) hs
  · cases hs; exact ⟨_, rfl, .branch hl h⟩

theorem kids_none {α : Type} (f : List Node → Nat → Option α)
    (hnil : ∀ j, f [] j = none) (hcons : ∀ c cs j, f cs j = none → f (c :: cs) (j + 1) = none) :
    ∀ (cs : List Node) (j : Nat), cs.length ≤ j → f cs j = none
  | [], j, _ => hnil j
  | c :: cs, 0, h => by simp at h
  | c :: cs, j + 1, h => hcons c cs j (kids_none f hnil hcons cs j (by simpa using h))

theorem refines_del {P T : Node} (h : Refines P T) :
    ∀ (k : List Nat) (P' : Node), P.del k = some P' →
      ∃ T', T.del k = some T' ∧ Refines P' T' := by
  induction h with
  | stub => intro k P' hp; simp [Node.del] at hp
  | empty =>
    intro k P' hp
    simp [Node.del] at hp; subst hp
    exact ⟨_, by simp [Node.del], .empty⟩
  | leaf p w =>
    intro k P' hp
    refine ⟨P', hp, ?_⟩
    simp only [Node.del] at hp
    cases hp; split
    · exact .empty
    · exact .leaf _ _
  | @ext p c c' hc ih =>
    intro k P' hp
    simp only [Node.del] at hp ⊢
    split at hp
    · next hpre =>
      rw [if_pos hpre]
      obtain ⟨c'', hc'', hj⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨t'', ht'', hr⟩ := ih _ c'' hc''
      obtain ⟨J', hJ', hrJ⟩ := refines_join p hr hj
      exact ⟨J', by rw [ht'']; exact hJ', hrJ⟩
    · next hpre =>
      rw [if_neg hpre]; cases hp
      exact ⟨_, rfl, .ext p hc⟩
  | @branch cs cs' hl hcs ih =>
    intro k P' hp
    cases k with
    | nil =>
      simp only [Node.del] at hp ⊢; cases hp
      exact ⟨_, rfl, .branch hl hcs⟩
    | cons j r =>
      simp only [Node.del] at hp ⊢
      by_cases hj : j < cs.length
      · rw [delKids_eq cs j r hj] at hp
        obtain ⟨cs2, hcs2, hset⟩ := Option.bind_eq_some_iff.mp hp
        obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.mp hcs2
        obtain ⟨t'', ht'', hr⟩ := ih j r c'' hc''
        obtain ⟨S', hS', hrS⟩ := refines_settle (by simp [hl]) (refines_getD hl hcs hr) hset
        rw [delKids_eq cs' j r (by omega), ht'']
        exact ⟨S', hS', hrS⟩
      · exfalso
        rw [kids_none (fun cs j => Node.delKids cs j r) (fun _ => by simp [Node.delKids])
          (fun _ _ _ h => by simp [Node.delKids, h]) cs j (by omega)] at hp
        cases hp

#assert_std_axioms refines_del

/-- Writes in order: each slot key with its new value, zero removing the slot. -/
def Node.storeAll : Node → List (List Nat × Nat) → Option Node
  | t, [] => some t
  | t, (k, v) :: ws => (t.store k v).bind (·.storeAll ws)

/-- What a key reads after writes in order. -/
def readAfter (ws : List (List Nat × Nat)) (g : List Nat → Option (Option Raw)) : List Nat → Option (Option Raw) :=
  ws.foldl (fun g (k, v) => fun k' =>
    if k' = k then (if v = 0 then some none else some (some (rlpBytes (beBytes v)))) else g k') g

theorem refines_store {P T : Node} (h : Refines P T) {k : List Nat} {v : Nat} {P' : Node}
    (hs : P.store k v = some P') : ∃ T', T.store k v = some T' ∧ Refines P' T' := by
  unfold Node.store at hs ⊢
  split at hs
  · rw [if_pos ‹_›]; exact refines_del h k P' hs
  · rw [if_neg ‹_›]; exact refines_put h k _ P' hs

theorem refines_storeAll : ∀ (ws : List (List Nat × Nat)) {P T P' : Node}, Refines P T →
    P.storeAll ws = some P' → ∃ T', T.storeAll ws = some T' ∧ Refines P' T'
  | [], _, _, _, h, hs => by cases hs; exact ⟨_, rfl, h⟩
  | (k, v) :: ws, P, T, P', h, hs => by
    obtain ⟨Q, hQ, hQs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨U, hU, hr⟩ := refines_store h hQ
    obtain ⟨T', hT', hr'⟩ := refines_storeAll ws hr hQs
    exact ⟨T', by simp [Node.storeAll, hU, hT'], hr'⟩

theorem store_shaped {n : Nat} {T : Node} (hT : Shaped n T) {k : List Nat} (hk : k.length = n)
    (hkn : Nibs k) (v : Nat) :
    ∃ T', T.store k v = some T' ∧ Shaped n T' ∧ ∀ k', k'.length = n →
      T'.get k' = if k' = k then (if v = 0 then some none else some (some (rlpBytes (beBytes v))))
        else T.get k' := by
  unfold Node.store
  by_cases hv : v = 0
  · obtain ⟨T', h1, h2, h3⟩ := del_get hT k hk hkn
    exact ⟨T', by simp [hv, h1], h2, fun k' hk' => by simp [h3 k' hk', hv]⟩
  · obtain ⟨T', h1, h2, h3⟩ := put_get hT k (rlpBytes (beBytes v)) hk hkn
    exact ⟨T', by simp [hv, h1], h2, fun k' hk' => by simp [h3 k' hk', hv]⟩

theorem storeAll_shaped {n : Nat} : ∀ (ws : List (List Nat × Nat)) {T : Node}, Shaped n T →
    (∀ w ∈ ws, w.1.length = n ∧ Nibs w.1) →
    ∃ T', T.storeAll ws = some T' ∧ Shaped n T' ∧
      ∀ k', k'.length = n → T'.get k' = readAfter ws T.get k'
  | [], T, hT, _ => ⟨T, rfl, hT, fun _ _ => rfl⟩
  | (k, v) :: ws, T, hT, hws => by
    obtain ⟨hk, hkn⟩ := hws (k, v) (List.mem_cons_self ..)
    obtain ⟨U, hU, hUs, hUg⟩ := store_shaped hT hk hkn v
    obtain ⟨T', hT', hT's, hT'g⟩ := storeAll_shaped ws hUs (fun w hw => hws w (List.mem_cons_of_mem _ hw))
    refine ⟨T', by simp [Node.storeAll, hU, hT'], hT's, fun k' hk' => ?_⟩
    rw [hT'g k' hk']
    simp only [readAfter, List.foldl_cons]
    -- the remaining writes read the same through `U.get` and through the one-step update of `T.get`
    have : ∀ (ws : List (List Nat × Nat)) (f g : List Nat → Option (Option Raw)),
        (∀ q, q.length = n → f q = g q) → ∀ q, q.length = n →
          ws.foldl (fun g (k, v) => fun k' =>
            if k' = k then (if v = 0 then some none else some (some (rlpBytes (beBytes v)))) else g k') f q =
          ws.foldl (fun g (k, v) => fun k' =>
            if k' = k then (if v = 0 then some none else some (some (rlpBytes (beBytes v)))) else g k') g q := by
      intro ws
      induction ws with
      | nil => intro f g h q hq; exact h q hq
      | cons w ws ih =>
        intro f g h q hq
        simp only [List.foldl_cons]
        refine ih _ _ ?_ q hq
        intro q' hq'
        split
        · rfl
        · exact h q' hq'
    exact this ws _ _ (fun q hq => hUg q hq) k' hk'

theorem store_not_stub {t t' : Node} {k : List Nat} {v : Nat} (h : t.store k v = some t') :
    t'.isStub = false := by
  unfold Node.store at h
  split at h
  · cases t with
    | stub => simp [Node.del] at h
    | empty => simp [Node.del] at h; subst h; rfl
    | leaf => simp [Node.del] at h; subst h; split <;> rfl
    | ext p c =>
      simp only [Node.del] at h
      split at h
      · obtain ⟨c', _, hj⟩ := Option.bind_eq_some_iff.mp h
        cases c' <;> simp [join] at hj <;> subst hj <;> rfl
      · cases h; rfl
    | branch cs =>
      cases k with
      | nil => simp [Node.del] at h; subst h; rfl
      | cons j r =>
        simp only [Node.del] at h
        obtain ⟨cs', _, hs⟩ := Option.bind_eq_some_iff.mp h
        unfold settle at hs
        split at hs
        · rename_i i _
          generalize cs'.getD i .empty = c at hs
          cases c <;> simp [lift] at hs <;> subst hs <;> rfl
        · cases hs; rfl
  · cases t with
    | stub => simp [Node.put] at h
    | empty => simp [Node.put] at h; subst h; rfl
    | leaf p w =>
      simp only [Node.put] at h
      split at h
      · cases h; rfl
      · split at h
        · cases h; unfold wrap; split <;> rfl
        · cases h
    | ext p c =>
      simp only [Node.put] at h
      split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
      · cases h; unfold wrap; split <;> rfl
      · cases h
    | branch cs =>
      cases k with
      | nil => simp [Node.put] at h
      | cons j r =>
        simp only [Node.put] at h
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

theorem storeAll_not_stub : ∀ (ws : List (List Nat × Nat)) {t t' : Node}, t.isStub = false →
    t.storeAll ws = some t' → t'.isStub = false
  | [], _, _, h, hs => by cases hs; exact h
  | (k, v) :: ws, t, t', _, hs => by
    obtain ⟨u, hu, hus⟩ := Option.bind_eq_some_iff.mp hs
    exact storeAll_not_stub ws (store_not_stub hu) hus

/-- **A storage transition from an opened path.** Let `T` be a shaped trie (the account's
whole storage) and `P` the same trie with some subtrees left as stubs, its root opened. If the
writes `ws` succeed on `P`, giving `P'`, then they succeed on `T`, giving `T'`; `P` has the root
of `T`, `P'` has the root of `T'`, `T'` is shaped, and every key reads in `T'` what it read in
`T` updated by the writes in order. Who discharges `Refines P T`: `refines_of_root`, from equal
roots, unless Keccak-256 has a collision. -/
theorem storage_transition {n : Nat} {P T : Node} (hT : Shaped n T) (h : Refines P T)
    (hP : P.isStub = false) {ws : List (List Nat × Nat)} (hws : ∀ w ∈ ws, w.1.length = n ∧ Nibs w.1)
    {P' : Node} (hs : P.storeAll ws = some P') :
    rootOf P = rootOf T ∧ ∃ T', T.storeAll ws = some T' ∧ rootOf P' = rootOf T' ∧ Shaped n T' ∧
      ∀ k', k'.length = n → T'.get k' = readAfter ws T.get k' := by
  refine ⟨by unfold rootOf; rw [(refines_enc h).2 hP], ?_⟩
  obtain ⟨T', hT', hr⟩ := refines_storeAll ws h hs
  obtain ⟨T'', hT'', hsh, hget⟩ := storeAll_shaped ws hT hws
  rw [hT'] at hT''; cases hT''
  exact ⟨T', hT', by unfold rootOf; rw [(refines_enc hr).2 (storeAll_not_stub ws hP hs)], hsh, hget⟩

#assert_std_axioms storage_transition

/-! ## Canonical tries are determined by what they hold

`Canon n t`: a nonempty subtree in the shape Ethereum hashes, for keys of `n` nibbles: a leaf;
an extension with a nonempty path over a branch; a branch of 16 children, each empty or
canonical, at least two of them nonempty. `canon_unique`: two canonical subtrees that read the
same at every key of `n` nibbles are equal, so they have one encoding and one root. -/

inductive Canon : Nat → Node → Prop
  | leaf {n : Nat} {p : List Nat} {v : Raw} : p.length = n → Nibs p → Canon n (.leaf p v)
  | ext {n : Nat} {p : List Nat} {cs : List Node} : p ≠ [] → p.length ≤ n → Nibs p →
      Canon (n - p.length) (.branch cs) → Canon n (.ext p (.branch cs))
  | branch {n : Nat} {cs : List Node} : cs.length = 16 →
      (∀ i, (cs.getD i .empty).isEmpty = false → Canon n (cs.getD i .empty)) →
      (∃ i j, i ≠ j ∧ (cs.getD i .empty).isEmpty = false ∧ (cs.getD j .empty).isEmpty = false) →
      Canon (n + 1) (.branch cs)

theorem canon_branch_pos : ∀ {m : Nat} {cs : List Node}, Canon m (.branch cs) → 0 < m
  | _, _, .branch .. => Nat.succ_pos _

theorem canon_branch_pred {m : Nat} {cs : List Node} (h : Canon m (.branch cs)) :
    Canon ((m - 1) + 1) (.branch cs) := by
  rw [Nat.sub_add_cancel (canon_branch_pos h)]; exact h

/-- Every canonical subtree holds a key of its depth. -/
theorem canon_key {n : Nat} {t : Node} (h : Canon n t) : ∃ k v, k.length = n ∧ t.get k = some (some v) := by
  induction h with
  | @leaf n p v hp _ => exact ⟨p, v, hp, by simp⟩
  | @ext n p cs _ hle _ _ ih =>
    obtain ⟨k, v, hk, hg⟩ := ih
    exact ⟨p ++ k, v, by simp [hk]; omega, by rw [get_ext, isPrefixOf_append]; simpa using hg⟩
  | @branch n cs _ hch htwo ih =>
    obtain ⟨i, _, _, hi, _⟩ := htwo
    obtain ⟨k, v, hk, hg⟩ := ih i hi
    exact ⟨i :: k, v, by simp [hk], by simpa using hg⟩

/-- A canonical branch holds two keys that differ in their first nibble. -/
theorem branch_two {n : Nat} {cs : List Node} (h : Canon (n + 1) (.branch cs)) :
    ∃ i j r s v w, i ≠ j ∧ r.length = n ∧ s.length = n ∧
      (Node.branch cs).get (i :: r) = some (some v) ∧ (Node.branch cs).get (j :: s) = some (some w) := by
  cases h with
  | branch _ hch htwo =>
    obtain ⟨i, j, hij, hi, hj⟩ := htwo
    have key : ∀ i, (cs.getD i .empty).isEmpty = false →
        ∃ r v, r.length = n ∧ (cs.getD i .empty).get r = some (some v) := by
      intro i hi
      obtain ⟨r, v, hr, hg⟩ := canon_key (hch i hi); exact ⟨r, v, hr, hg⟩
    obtain ⟨r, v, hr, hg⟩ := key i hi
    obtain ⟨s, w, hs, hg'⟩ := key j hj
    exact ⟨i, j, r, s, v, w, hij, hr, hs, by simpa using hg, by simpa using hg'⟩

/-- Every key a canonical extension holds starts with its path. -/
theorem ext_keys {p k : List Nat} {c : Node} {v : Raw} (h : (Node.ext p c).get k = some (some v)) :
    ∃ r, k = p ++ r := by
  rw [get_ext] at h
  split at h
  · exact prefix_of_isPrefixOf ‹_›
  · cases h

theorem leaf_key {p k : List Nat} {w v : Raw} (h : (Node.leaf p w).get k = some (some v)) : p = k ∧ w = v := by
  rw [get_leaf] at h
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

theorem get_eq_of_isEmpty {c : Node} (h : c.isEmpty = true) : ∀ k, c.get k = some none :=
  isEmpty_get h

theorem canon_not_empty {n : Nat} {t : Node} (h : Canon n t) : t.isEmpty = false := by
  cases h <;> rfl

theorem prefix_le {p q r1 r2 a1 a2 : List Nat} {i j : Nat} (hij : i ≠ j)
    (e1 : p ++ i :: r1 = q ++ a1) (e2 : p ++ j :: r2 = q ++ a2) : q.length ≤ p.length := by
  rcases Nat.lt_or_ge p.length q.length with h | h
  · exfalso
    have c1 := congrArg (·[p.length]?) e1
    have c2 := congrArg (·[p.length]?) e2
    simp only [List.getElem?_append_left h, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero] at c1 c2
    exact hij (Option.some.inj (c1.trans c2.symm))
  · exact h

theorem canon_unique {n : Nat} {t : Node} (h : Canon n t) :
    ∀ {t' : Node}, Canon n t' → (∀ k, k.length = n → t.get k = t'.get k) → t = t' := by
  induction h with
  | @leaf n p v hp hpn =>
    intro t' h' hg
    have hl := hg p hp
    rw [get_leaf, if_pos rfl] at hl
    cases h' with
    | @leaf _ q w hq _ =>
      obtain ⟨rfl, rfl⟩ := leaf_key hl.symm; rfl
    | @ext _ q cs hqne hqle _ hb =>
      exfalso
      obtain ⟨r, rfl⟩ := ext_keys hl.symm
      obtain ⟨i, j, r1, r2, v1, v2, hij, h1, h2, g1, g2⟩ := branch_two (canon_branch_pred hb)
      have := canon_branch_pos hb
      have k1 := hg (q ++ i :: r1) (by simp at hp h1 ⊢; omega)
      have k2 := hg (q ++ j :: r2) (by simp at hp h2 ⊢; omega)
      rw [get_ext, isPrefixOf_append] at k1 k2
      simp only [ite_true, List.drop_left] at k1 k2
      rw [g1, get_leaf] at k1; rw [g2, get_leaf] at k2
      split at k1 <;> split at k2 <;> simp_all
    | @branch m cs _ _ htwo =>
      exfalso
      obtain ⟨i, j, r1, r2, v1, v2, hij, h1, h2, g1, g2⟩ := branch_two (Canon.branch ‹_› ‹_› htwo)
      have k1 := hg (i :: r1) (by simp [h1])
      have k2 := hg (j :: r2) (by simp [h2])
      rw [g1, get_leaf] at k1; rw [g2, get_leaf] at k2
      split at k1 <;> split at k2 <;> simp_all
  | @ext n p cs hne hle hpn hb ih =>
    intro t' h' hg
    obtain ⟨i, j, r1, r2, v1, v2, hij, h1, h2, g1, g2⟩ := branch_two (canon_branch_pred hb)
    have hk1 : (Node.ext p (.branch cs)).get (p ++ i :: r1) = some (some v1) := by
      rw [get_ext, isPrefixOf_append]; simpa using g1
    have hk2 : (Node.ext p (.branch cs)).get (p ++ j :: r2) = some (some v2) := by
      rw [get_ext, isPrefixOf_append]; simpa using g2
    have hlen1 : (p ++ i :: r1).length = n := by have := canon_branch_pos hb; simp at h1 ⊢; omega
    have hlen2 : (p ++ j :: r2).length = n := by have := canon_branch_pos hb; simp at h2 ⊢; omega
    have k1 := (hg _ hlen1).symm.trans hk1
    have k2 := (hg _ hlen2).symm.trans hk2
    cases h' with
    | leaf =>
      obtain ⟨e1, _⟩ := leaf_key k1; obtain ⟨e2, _⟩ := leaf_key k2
      have := e1.symm.trans e2
      simp at this; exact absurd this.1 hij
    | @ext _ q cs' hqne hqle _ hb' =>
      -- both paths are the longest common prefix of the keys
      obtain ⟨i', j', s1, s2, w1, w2, hij', hs1, hs2, g1', g2'⟩ := branch_two (canon_branch_pred hb')
      have hq1 : (Node.ext q (.branch cs')).get (q ++ i' :: s1) = some (some w1) := by
        rw [get_ext, isPrefixOf_append]; simpa using g1'
      have hq2 : (Node.ext q (.branch cs')).get (q ++ j' :: s2) = some (some w2) := by
        rw [get_ext, isPrefixOf_append]; simpa using g2'
      have hl1 : (q ++ i' :: s1).length = n := by have := canon_branch_pos hb'; simp at hs1 ⊢; omega
      have hl2 : (q ++ j' :: s2).length = n := by have := canon_branch_pos hb'; simp at hs2 ⊢; omega
      have m1 := (hg _ hl1).trans hq1
      have m2 := (hg _ hl2).trans hq2
      obtain ⟨a1, e1⟩ := ext_keys k1
      obtain ⟨a2, e2⟩ := ext_keys k2
      obtain ⟨b1, f1⟩ := ext_keys m1
      obtain ⟨b2, f2⟩ := ext_keys m2
      have hpq : p = q :=
        (List.append_inj e1 (Nat.le_antisymm (prefix_le hij' f1 f2) (prefix_le hij e1 e2))).1
      subst hpq
      have hc := ih hb' (fun r hr => by
        have := hg (p ++ r) (by simp; omega)
        rw [get_ext, get_ext, isPrefixOf_append] at this
        simpa using this)
      rw [hc]
    | @branch m cs' _ _ htwo =>
      exfalso
      obtain ⟨i', j', s1, s2, w1, w2, hij', hs1, hs2, g1', g2'⟩ := branch_two (Canon.branch ‹_› ‹_› htwo)
      have m1 := (hg (i' :: s1) (by simp [hs1])).trans g1'
      have m2 := (hg (j' :: s2) (by simp [hs2])).trans g2'
      obtain ⟨a1, e1⟩ := ext_keys m1
      obtain ⟨a2, e2⟩ := ext_keys m2
      cases p with
      | nil => exact hne rfl
      | cons x p =>
        simp at e1 e2
        exact hij' (e1.1.trans e2.1.symm)
  | @branch n cs hl hch htwo ih =>
    intro t' h' hg
    obtain ⟨i, j, r1, r2, v1, v2, hij, h1, h2, g1, g2⟩ := branch_two (Canon.branch hl hch htwo)
    have k1 := (hg (i :: r1) (by simp [h1])).symm.trans g1
    have k2 := (hg (j :: r2) (by simp [h2])).symm.trans g2
    cases h' with
    | leaf =>
      obtain ⟨e1, _⟩ := leaf_key k1; obtain ⟨e2, _⟩ := leaf_key k2
      have := e1.symm.trans e2
      simp at this; exact absurd this.1 hij
    | @ext _ q _ hqne _ _ _ =>
      exfalso
      obtain ⟨a1, e1⟩ := ext_keys k1
      obtain ⟨a2, e2⟩ := ext_keys k2
      cases q with
      | nil => exact absurd rfl hqne
      | cons x q =>
        simp at e1 e2
        exact hij (e1.1.trans e2.1.symm)
    | @branch _ cs' hl' hch' _ =>
      congr 1
      apply List.ext_getElem (by rw [hl, hl'])
      intro m hm hm'
      have hcm : cs.getD m .empty = cs'.getD m .empty := by
        have hgm : ∀ r, r.length = n → (cs.getD m .empty).get r = (cs'.getD m .empty).get r := by
          intro r hr
          have := hg (m :: r) (by simp [hr])
          simpa using this
        cases he : (cs.getD m .empty).isEmpty with
        | true =>
          cases he' : (cs'.getD m .empty).isEmpty with
          | true =>
            generalize cs.getD m .empty = a at he hgm
            generalize cs'.getD m .empty = b at he' hgm
            cases a <;> cases b <;> simp_all [Node.isEmpty]
          | false =>
            exfalso
            obtain ⟨r, v, hr, hgv⟩ := canon_key (hch' m he')
            rw [← hgm r hr, isEmpty_get he] at hgv; cases hgv
        | false =>
          cases he' : (cs'.getD m .empty).isEmpty with
          | true =>
            exfalso
            obtain ⟨r, v, hr, hgv⟩ := canon_key (hch m he)
            rw [hgm r hr, isEmpty_get he'] at hgv; cases hgv
          | false => exact ih m he (hch' m he') hgm
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, List.getElem?_eq_getElem hm'] using hcm

#assert_std_axioms canon_unique

/-! ## Writes keep the canonical shape -/

theorem canon_shaped {n : Nat} {t : Node} (h : Canon n t) : Shaped n t := by
  induction h with
  | leaf hp hpn => exact .leaf hp hpn
  | ext hne hle hpn _ ih => exact .ext hne hle hpn ih
  | @branch n cs hl hch _ ih =>
    refine .branch hl fun c hc => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hg : cs.getD i .empty = cs[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    cases he : cs[i].isEmpty with
    | true => cases hci : cs[i] <;> simp_all [Node.isEmpty]; exact .empty n
    | false => exact hg ▸ ih i (hg ▸ he)

theorem canon_branch2 {m a b : Nat} {x y : Node} (hab : a ≠ b) (ha : a < 16) (hb : b < 16)
    (hx : Canon m x) (hy : Canon m y) : Canon (m + 1) (branch2 a x b y) := by
  have hget : ∀ i, (((emptyKids.set a x).set b y).getD i .empty) =
      if i = b then y else if i = a then x else .empty := by
    intro i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set, emptyKids_length]
    by_cases hib : i = b
    · subst hib; simp [hb]
    · by_cases hia : i = a
      · subst hia; simp [ha, Ne.symm hib, hib]
      · simp only [Ne.symm hib, Ne.symm hia, hib, hia, ite_false, emptyKids_getD]
  refine .branch (by simp [emptyKids_length]) (fun i hi => ?_) ⟨a, b, hab, ?_, ?_⟩
  · rw [hget] at hi ⊢
    split
    · exact hy
    · split
      · exact hx
      · simp_all [Node.isEmpty]
  · rw [hget, if_neg hab, if_pos rfl]; exact canon_not_empty hx
  · rw [hget, if_pos rfl]; exact canon_not_empty hy

theorem canon_wrap_branch {n : Nat} {c : List Nat} {cs : List Node} (hc : c.length ≤ n) (hn : Nibs c)
    (h : Canon (n - c.length) (.branch cs)) : Canon n (wrap c (.branch cs)) := by
  unfold wrap; split
  · next he => subst he; simpa using h
  · next he => exact .ext he hc hn h

theorem canon_wrap_leaf_branch {n : Nat} {c : List Nat} {a b : Nat} {x y : Node} (hab : a ≠ b)
    (ha : a < 16) (hb : b < 16) (hc : c.length + 1 ≤ n) (hn : Nibs c)
    (hx : Canon (n - c.length - 1) x) (hy : Canon (n - c.length - 1) y) :
    Canon n (wrap c (branch2 a x b y)) := by
  unfold branch2
  refine canon_wrap_branch (by omega) hn ?_
  have := canon_branch2 hab ha hb hx hy
  rwa [show n - c.length - 1 + 1 = n - c.length by omega] at this

theorem put_isEmpty {t t' : Node} {k : List Nat} {v : Raw} (h : t.put k v = some t') :
    t'.isEmpty = false := by
  cases t with
  | stub => simp [Node.put] at h
  | empty => simp [Node.put] at h; subst h; rfl
  | leaf p w =>
    simp only [Node.put] at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; unfold wrap; split <;> rfl
      · cases h
  | ext p c =>
    simp only [Node.put] at h
    split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h; unfold wrap; split <;> rfl
    · cases h
  | branch cs =>
    cases k with
    | nil => simp [Node.put] at h
    | cons j r => simp only [Node.put] at h; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

theorem put_canon {n : Nat} {t : Node} (ht : Canon n t) :
    ∀ (k : List Nat) (v : Raw) (t' : Node), k.length = n → Nibs k → t.put k v = some t' → Canon n t' := by
  induction ht with
  | @leaf n p w hp hpn =>
    intro k v t' hk hkn hput
    simp only [Node.put] at hput
    split at hput
    · cases hput; subst ‹p = k›; exact .leaf hp hpn
    · obtain ⟨e1, e2, e3⟩ := split_spec p k
      split at hput
      · next c a p' b k' hs =>
        cases hput
        rw [hs] at e1 e2 e3
        simp only at e1 e2 e3
        have hab := e3 a b p' k' rfl rfl
        subst e1 e2
        rw [nibs_append, nibs_cons] at hpn hkn
        simp only [List.length_append, List.length_cons] at hp hk
        exact canon_wrap_leaf_branch hab hpn.2.1 hkn.2.1 (by omega) hpn.1
          (.leaf (by omega) hpn.2.2) (.leaf (by omega) hkn.2.2)
      · cases hput
  | @ext n p cs hne hle hpn hb ih =>
    intro k v t' hk hkn hput
    obtain ⟨e1, e2, e3⟩ := split_spec p k
    simp only [Node.put] at hput
    split at hput
    · next c K hs =>
      rw [hs] at e1 e2
      simp only [List.append_nil] at e1 e2
      subst e1 e2
      obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.mp hput
      rw [nibs_append] at hkn
      have hcan := ih K v c'' (by simp at hk; omega) hkn.2 hc''
      cases K with
      | nil => simp [Node.put] at hc''
      | cons j r =>
        simp only [Node.put] at hc''
        obtain ⟨cs'', _, rfl⟩ := Option.map_eq_some_iff.mp hc''
        exact .ext hne hle hpn hcan
    · next c a p' b k' hs =>
      cases hput
      rw [hs] at e1 e2 e3
      simp only at e1 e2 e3
      have hab := e3 a b p' k' rfl rfl
      subst e1 e2
      rw [nibs_append, nibs_cons] at hpn hkn
      simp only [List.length_append, List.length_cons] at hle hk hb
      have hpos := canon_branch_pos hb
      refine canon_wrap_leaf_branch hab hpn.2.1 hkn.2.1 (by omega) hpn.1 ?_ (.leaf (by omega) hkn.2.2)
      exact canon_wrap_branch (by omega) hpn.2.2
        (by rwa [show n - c.length - 1 - p'.length = n - (c.length + (p'.length + 1)) by omega])
    · cases hput
  | @branch n cs hl hch htwo ih =>
    intro k v t' hk hkn hput
    cases k with
    | nil => simp at hk
    | cons j r =>
      rw [nibs_cons] at hkn
      have hj : j < cs.length := by omega
      simp only [Node.put] at hput
      rw [putKids_eq cs j r v hj] at hput
      obtain ⟨cs2, hcs2, rfl⟩ := Option.map_eq_some_iff.mp hput
      obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.mp hcs2
      have hcan : Canon n c'' := by
        cases he : (cs.getD j .empty).isEmpty with
        | false => exact ih j he r v c'' (by simpa using hk) hkn.2 hc''
        | true =>
          generalize hcj : cs.getD j .empty = cj at he hc''
          cases cj <;> simp [Node.isEmpty] at he
          simp [Node.put] at hc''; subst hc''
          exact .leaf (by simpa using hk) hkn.2
      have hget : ∀ i, (cs.set j c'').getD i .empty = if i = j then c'' else cs.getD i .empty := by
        intro i
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [hij, Ne.symm hij]
      obtain ⟨i0, j0, hij0, hi0, hj0⟩ := htwo
      refine .branch (by simp [hl]) (fun i hi => ?_) ⟨i0, j0, hij0, ?_, ?_⟩
      · rw [hget] at hi ⊢
        split
        · exact hcan
        · next hij => rw [if_neg hij] at hi; exact hch i hi
      · rw [hget]; split
        · exact canon_not_empty hcan
        · exact hi0
      · rw [hget]; split
        · exact canon_not_empty hcan
        · exact hj0

#assert_std_axioms put_canon

theorem lt_of_getD_ne {cs : List Node} {x : Nat} (h : (cs.getD x .empty).isEmpty = false) :
    x < cs.length := by
  rcases Nat.lt_or_ge x cs.length with hx | hx
  · exact hx
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hx] at h; cases h

theorem two_of_sole_none {cs : List Node} (hs : sole cs = none) {x : Nat}
    (hne : (cs.getD x .empty).isEmpty = false) :
    ∃ i j, i ≠ j ∧ (cs.getD i .empty).isEmpty = false ∧ (cs.getD j .empty).isEmpty = false := by
  have hx := lt_of_getD_ne hne
  have hmem : ∀ y, y ∈ (List.range cs.length).filter (fun i => !(cs.getD i .empty).isEmpty) ↔
      y < cs.length ∧ (cs.getD y .empty).isEmpty = false := by
    intro y; simp [List.mem_filter]
  have hnd : ((List.range cs.length).filter (fun i => !(cs.getD i .empty).isEmpty)).Nodup :=
    (List.nodup_range).filter _
  unfold sole at hs
  generalize hl : (List.range cs.length).filter (fun i => !(cs.getD i .empty).isEmpty) = l at hs hmem hnd
  have hxl : x ∈ l := (hmem x).mpr ⟨hx, hne⟩
  match l, hs, hxl, hnd, hmem with
  | [a], hs, _, _, _ => simp at hs
  | a :: b :: t, _, _, hnd, hmem =>
    have hab : a ≠ b := fun h => by subst h; simp at hnd
    exact ⟨a, b, hab, ((hmem a).mp (by simp)).2, ((hmem b).mp (by simp)).2⟩

theorem canon_lift {n i : Nat} {c : Node} (hi : i < 16) (hc : Canon n c) :
    ∃ L, lift i c = some L ∧ Canon (n + 1) L := by
  cases hc with
  | leaf hp hpn => exact ⟨_, rfl, .leaf (by simp [hp]) (nibs_cons.mpr ⟨hi, hpn⟩)⟩
  | ext hne hle hpn hb =>
    exact ⟨_, rfl, .ext (by simp) (by simp; omega) (nibs_cons.mpr ⟨hi, hpn⟩) (by simpa using hb)⟩
  | branch hl hch htwo =>
    exact ⟨_, rfl, .ext (by simp) (by simp) (nibs_cons.mpr ⟨hi, by simp [Nibs]⟩)
      (by simpa using Canon.branch hl hch htwo)⟩

theorem del_canon {n : Nat} {t : Node} (ht : Canon n t) :
    ∀ (k : List Nat) (t' : Node), t.del k = some t' →
      (t' = .empty ∧ ∃ p v, t = .leaf p v) ∨ Canon n t' := by
  induction ht with
  | @leaf n p w hp hpn =>
    intro k t' hd
    simp only [Node.del] at hd
    cases hd
    split
    · exact .inl ⟨rfl, _, _, rfl⟩
    · exact .inr (.leaf hp hpn)
  | @ext n p cs hne hle hpn hb ih =>
    intro k t' hd
    simp only [Node.del] at hd
    split at hd
    · obtain ⟨D, hD, hj⟩ := Option.bind_eq_some_iff.mp hd
      rcases ih _ D hD with ⟨_, _, _, h⟩ | hcan
      · cases h
      · right
        generalize hm : n - p.length = m at hcan
        cases hcan with
        | leaf hq hqn =>
          simp [join] at hj; subst hj
          exact .leaf (by simp [hq]; omega) (nibs_append.mpr ⟨hpn, hqn⟩)
        | ext hqne hqle hqn hb' =>
          simp [join] at hj; subst hj
          exact .ext (by simp [hne]) (by simp; omega) (nibs_append.mpr ⟨hpn, hqn⟩)
            (by rw [← hm] at hb'; simpa [Nat.sub_sub] using hb')
        | branch hl' hch' htwo' =>
          simp [join] at hj; subst hj
          exact .ext hne hle hpn (hm ▸ Canon.branch hl' hch' htwo')
    · cases hd; exact .inr (.ext hne hle hpn hb)
  | @branch n cs hl hch htwo ih =>
    intro k t' hd
    right
    cases k with
    | nil => simp only [Node.del] at hd; cases hd; exact .branch hl hch htwo
    | cons j r =>
      simp only [Node.del] at hd
      obtain ⟨cs2, hcs2, hset⟩ := Option.bind_eq_some_iff.mp hd
      by_cases hj : j < cs.length
      · rw [delKids_eq cs j r hj] at hcs2
        obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.mp hcs2
        have hDc : D.isEmpty = true ∨ Canon n D := by
          cases he : (cs.getD j .empty).isEmpty with
          | false =>
            rcases ih j he r D hD with ⟨rfl, _⟩ | hc
            · exact .inl rfl
            · exact .inr hc
          | true =>
            generalize hcj : cs.getD j .empty = cj at he hD
            cases cj <;> simp [Node.isEmpty] at he
            simp [Node.del] at hD; subst hD; exact .inl rfl
        have hget : ∀ i, (cs.set j D).getD i .empty = if i = j then D else cs.getD i .empty := by
          intro i
          simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
          by_cases hij : i = j
          · subst hij; simp [hj]
          · simp [hij, Ne.symm hij]
        have hch' : ∀ i, ((cs.set j D).getD i .empty).isEmpty = false → Canon n ((cs.set j D).getD i .empty) := by
          intro i hi
          rw [hget] at hi ⊢
          split
          · next h => rw [if_pos h] at hi; rcases hDc with he | hc
                      · rw [he] at hi; cases hi
                      · exact hc
          · next h => rw [if_neg h] at hi; exact hch i hi
        unfold settle at hset
        split at hset
        · next i hi =>
          have hne := (sole_spec hi).1
          have hil := lt_of_getD_ne hne
          obtain ⟨L, hL, hcanL⟩ := canon_lift (i := i) (by simpa [hl] using hil) (hch' i hne)
          rw [hL] at hset; cases hset; exact hcanL
        · next hnone =>
          cases hset
          obtain ⟨i0, j0, hij0, hi0, hj0⟩ := htwo
          have hx : ∃ x, ((cs.set j D).getD x .empty).isEmpty = false := by
            by_cases h : i0 = j
            · exact ⟨j0, by rw [hget, if_neg (fun e => hij0 (h.trans e.symm))]; exact hj0⟩
            · exact ⟨i0, by rw [hget, if_neg h]; exact hi0⟩
          obtain ⟨x, hxne⟩ := hx
          exact .branch (by simp [hl]) hch' (two_of_sole_none hnone hxne)
      · exfalso
        rw [kids_none (fun cs j => Node.delKids cs j r) (fun _ => by simp [Node.delKids])
          (fun _ _ _ h => by simp [Node.delKids, h]) cs j (by omega)] at hcs2
        cases hcs2

#assert_std_axioms del_canon

/-- A trie in the shape Ethereum hashes: empty, or a canonical subtree. -/
def CanonRoot (n : Nat) (t : Node) : Prop := t = .empty ∨ Canon n t

theorem canonRoot_unique {n : Nat} {t t' : Node} (h : CanonRoot n t) (h' : CanonRoot n t')
    (hg : ∀ k, k.length = n → t.get k = t'.get k) : t = t' := by
  rcases h with rfl | hc <;> rcases h' with rfl | hc'
  · rfl
  · exfalso; obtain ⟨k, v, hk, hgv⟩ := canon_key hc'; rw [← hg k hk] at hgv; simp at hgv
  · exfalso; obtain ⟨k, v, hk, hgv⟩ := canon_key hc; rw [hg k hk] at hgv; simp at hgv
  · exact canon_unique hc hc' hg

theorem store_canonRoot {n : Nat} {T T' : Node} (hT : CanonRoot n T) {k : List Nat} (hk : k.length = n)
    (hkn : Nibs k) {v : Nat} (hs : T.store k v = some T') : CanonRoot n T' := by
  unfold Node.store at hs
  rcases hT with rfl | hc
  · split at hs
    · simp [Node.del] at hs; exact .inl hs.symm
    · simp [Node.put] at hs; subst hs; exact .inr (.leaf hk hkn)
  · split at hs
    · rcases del_canon hc k T' hs with ⟨rfl, _⟩ | h
      · exact .inl rfl
      · exact .inr h
    · exact .inr (put_canon hc k _ T' hk hkn hs)

theorem storeAll_canonRoot {n : Nat} : ∀ (ws : List (List Nat × Nat)) {T T' : Node}, CanonRoot n T →
    (∀ w ∈ ws, w.1.length = n ∧ Nibs w.1) → T.storeAll ws = some T' → CanonRoot n T'
  | [], _, _, h, _, hs => by cases hs; exact h
  | (k, v) :: ws, T, T', h, hws, hs => by
    obtain ⟨U, hU, hUs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨hk, hkn⟩ := hws (k, v) (List.mem_cons_self ..)
    exact storeAll_canonRoot ws (store_canonRoot h hk hkn hU)
      (fun w hw => hws w (List.mem_cons_of_mem _ hw)) hUs

theorem canonRoot_shaped {n : Nat} {t : Node} (h : CanonRoot n t) : Shaped n t := by
  rcases h with rfl | hc
  · exact .empty n
  · exact canon_shaped hc

/-- **The post-state storage root from an opened path.** Let `T` be an account's storage trie
in the shape Ethereum hashes, `P` the same trie with subtrees left as stubs (`Refines P T`),
its root opened. If writes in order succeed on `P`, giving `P'`, then `rootOf P = rootOf T`,
and `rootOf P'` is the root of every trie in the shape Ethereum hashes that holds `T`'s
contents updated by the writes: the storage root Ethereum assigns to the account after them.
Who discharges `Refines P T`: `refines_of_root` derives it from `rootOf P = rootOf T`
unless Keccak-256 has a collision (`storage_root_of_root`). -/
theorem storage_root_after {n : Nat} {P T : Node} (hT : CanonRoot n T) (h : Refines P T)
    (hP : P.isStub = false) {ws : List (List Nat × Nat)} (hws : ∀ w ∈ ws, w.1.length = n ∧ Nibs w.1)
    {P' : Node} (hs : P.storeAll ws = some P') :
    rootOf P = rootOf T ∧ ∀ U, CanonRoot n U →
      (∀ k, k.length = n → U.get k = readAfter ws T.get k) → rootOf P' = rootOf U := by
  obtain ⟨hroot, T', hT', hr', _, hget⟩ := storage_transition (canonRoot_shaped hT) h hP hws hs
  refine ⟨hroot, fun U hU hUg => ?_⟩
  have hT'c := storeAll_canonRoot ws hT hws hT'
  have : T' = U := canonRoot_unique hT'c hU (fun k hk => (hget k hk).trans (hUg k hk).symm)
  rw [hr', this]

#assert_std_axioms storage_root_after

/-! ## Reading RLP back

`readHdr` reads the header of an RLP item: its own length and the payload length. An `Item`
is a byte string whose header reads off its own length whatever follows, so a concatenation
of items splits back into the same items (`items_inj`), and `rlpBytes` and `rlpList` are
injective (`rlpBytes_inj`, `rlpList_inj`). Lengths stay below `2 ^ 64`, as RLP requires. -/

def readHdr : Raw → Option (Nat × Nat)
  | [] => none
  | t :: rest =>
    let n := t.toNat
    if n < 128 then some (0, 1)
    else if n < 184 then some (1, n - 128)
    else if n < 192 then some (1 + (n - 183), Osaka.big (rest.take (n - 183)))
    else if n < 248 then some (1, n - 192)
    else some (1 + (n - 247), Osaka.big (rest.take (n - 247)))

def Item (x : Raw) : Prop := ∃ h l, h + l = x.length ∧ ∀ r, readHdr (x ++ r) = some (h, l)

theorem big_append_one (xs : Raw) (b : UInt8) : Osaka.big (xs ++ [b]) = 256 * Osaka.big xs + b.toNat := by
  simp [Osaka.big, List.foldl_append]

theorem big_beBytes (n : Nat) : Osaka.big (beBytes n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [beBytes]
    split
    · next h => subst h; rfl
    · next h =>
      rw [big_append_one, ih (n / 256) (by omega)]
      simp [Nat.mod_lt n (by decide : 256 > 0), Nat.mod_eq_of_lt (Nat.mod_lt n (by decide : 256 > 0))]
      omega

theorem beBytes_length_le : ∀ (k n : Nat), n < 256 ^ k → (beBytes n).length ≤ k := by
  intro k
  induction k with
  | zero => intro n h; simp at h; subst h; simp [beBytes]
  | succ k ih =>
    intro n h
    rw [beBytes]
    split
    · simp
    · simp only [List.length_append, List.length_singleton]
      have := ih (n / 256) (by rw [Nat.pow_succ] at h; omega)
      omega

theorem beBytes_pos {n : Nat} (h : 0 < n) : 0 < (beBytes n).length := by
  rw [beBytes]; split
  · omega
  · simp

theorem toNat_ofNat_lt {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

theorem header_read (base len : Nat) (hb : base = 128 ∨ base = 192) (hl : len < 2 ^ 64) (rest : Raw) :
    readHdr (rlpHeader base len ++ rest) = some ((rlpHeader base len).length, len) := by
  unfold rlpHeader
  split
  · next hs =>
    simp only [List.singleton_append, readHdr, List.length_singleton]
    rcases hb with rfl | rfl
    · rw [toNat_ofNat_lt (by omega)]
      simp only [show ¬ (128 + len < 128) by omega, show 128 + len < 184 by omega, ite_false,
        ite_true, show 128 + len - 128 = len by omega]
    · rw [toNat_ofNat_lt (by omega)]
      simp only [show ¬ (192 + len < 128) by omega, show ¬ (192 + len < 184) by omega,
        show ¬ (192 + len < 192) by omega, show 192 + len < 248 by omega, ite_false, ite_true,
        show 192 + len - 192 = len by omega]
  · next hs =>
    have hL := beBytes_length_le 8 len (by simpa using hl)
    have hL0 := beBytes_pos (n := len) (by omega)
    simp only [List.cons_append, readHdr, List.length_cons]
    have htake : ((beBytes len) ++ rest).take (beBytes len).length = beBytes len := by simp
    rcases hb with rfl | rfl
    · rw [toNat_ofNat_lt (by omega)]
      simp only [show ¬ (128 + 55 + (beBytes len).length < 128) by omega,
        show ¬ (128 + 55 + (beBytes len).length < 184) by omega,
        show 128 + 55 + (beBytes len).length < 192 by omega, ite_false, ite_true,
        show 128 + 55 + (beBytes len).length - 183 = (beBytes len).length by omega, htake, big_beBytes]
      congr 2; omega
    · rw [toNat_ofNat_lt (by omega)]
      simp only [show ¬ (192 + 55 + (beBytes len).length < 128) by omega,
        show ¬ (192 + 55 + (beBytes len).length < 184) by omega,
        show ¬ (192 + 55 + (beBytes len).length < 192) by omega,
        show ¬ (192 + 55 + (beBytes len).length < 248) by omega, ite_false,
        show 192 + 55 + (beBytes len).length - 247 = (beBytes len).length by omega, htake, big_beBytes]
      congr 2; omega

theorem header_item (base len : Nat) (hb : base = 128 ∨ base = 192) (hl : len < 2 ^ 64) (body : Raw)
    (hbody : body.length = len) : Item (rlpHeader base len ++ body) :=
  ⟨(rlpHeader base len).length, len, by simp [hbody],
    fun r => by rw [List.append_assoc]; exact header_read base len hb hl _⟩

theorem rlpBytes_item (b : Raw) (hl : b.length < 2 ^ 64) : Item (rlpBytes b) := by
  unfold rlpBytes
  split
  · next h =>
    obtain ⟨x, rfl⟩ : ∃ x, b = [x] := by
      match b, h.1 with
      | [x], _ => exact ⟨x, rfl⟩
    refine ⟨0, 1, rfl, fun r => ?_⟩
    simp only [List.singleton_append, readHdr]
    simp at h; simp [h]
  · exact header_item 128 b.length (.inl rfl) hl b rfl

theorem rlpList_item (xs : List Raw) (hl : xs.flatten.length < 2 ^ 64) : Item (rlpList xs) :=
  header_item 192 _ (.inr rfl) hl _ rfl

theorem item_ne_nil {x : Raw} (h : Item x) : x ≠ [] := by
  obtain ⟨_, _, _, hr⟩ := h
  intro e; subst e; have := hr []; simp [readHdr] at this

theorem item_split {x y r s : Raw} (hx : Item x) (hy : Item y) (h : x ++ r = y ++ s) : x = y ∧ r = s := by
  obtain ⟨h1, l1, e1, r1⟩ := hx
  obtain ⟨h2, l2, e2, r2⟩ := hy
  have := (r1 r).symm.trans (h ▸ r2 s)
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  have hlen : x.length = y.length := by omega
  exact List.append_inj h hlen

theorem items_inj : ∀ (xs ys : List Raw), (∀ x ∈ xs, Item x) → (∀ y ∈ ys, Item y) →
    xs.flatten = ys.flatten → xs = ys
  | [], [], _, _, _ => rfl
  | x :: xs, [], hx, _, h => by
    have := item_ne_nil (hx x (List.mem_cons_self ..)); simp_all
  | [], y :: ys, _, hy, h => by
    have := item_ne_nil (hy y (List.mem_cons_self ..)); simp_all
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [List.flatten_cons] at h
    obtain ⟨rfl, ht⟩ := item_split (hx x (List.mem_cons_self ..)) (hy y (List.mem_cons_self ..)) h
    rw [items_inj xs ys (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) ht]

theorem rlpHeader_inj {base a b : Nat} (hb : base = 128 ∨ base = 192) (ha : a < 2 ^ 64) (hb' : b < 2 ^ 64)
    {A B : Raw} (h : rlpHeader base a ++ A = rlpHeader base b ++ B) : a = b ∧ A = B := by
  have := (header_read base a hb ha A).symm.trans (h ▸ header_read base b hb hb' B)
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  obtain ⟨_, rfl⟩ := this
  exact ⟨rfl, List.append_cancel_left h⟩

theorem rlpList_inj {xs ys : List Raw} (hxs : ∀ x ∈ xs, Item x) (hys : ∀ y ∈ ys, Item y)
    (hx : xs.flatten.length < 2 ^ 64) (hy : ys.flatten.length < 2 ^ 64)
    (h : rlpList xs = rlpList ys) : xs = ys :=
  items_inj xs ys hxs hys (rlpHeader_inj (.inr rfl) hx hy h).2

theorem ofNat_inj {x y : Nat} (hx : x < 256) (hy : y < 256) (h : UInt8.ofNat x = UInt8.ofNat y) :
    x = y := by
  have := congrArg UInt8.toNat h
  rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hy] at this

/-- An RLP header's first byte lies in its base's range: `[128, 192)` for strings, `[192, 256)`
for lists. -/
theorem rlpHeader_head (base len : Nat) (hb : base = 128 ∨ base = 192) (hl : len < 2 ^ 64) :
    ∃ t r, rlpHeader base len = t :: r ∧ base ≤ t.toNat ∧ t.toNat < base + 64 := by
  unfold rlpHeader
  split
  · exact ⟨_, [], rfl, by rw [toNat_ofNat_lt (by omega)]; omega,
      by rw [toNat_ofNat_lt (by omega)]; omega⟩
  · have hL := beBytes_length_le 8 len (by simpa using hl)
    exact ⟨_, _, rfl, by rw [toNat_ofNat_lt (by omega)]; omega,
      by rw [toNat_ofNat_lt (by omega)]; omega⟩

theorem rlpHeader_length_le (base len : Nat) (hl : len < 2 ^ 64) :
    (rlpHeader base len).length ≤ 9 := by
  unfold rlpHeader
  split
  · simp
  · have := beBytes_length_le 8 len (by simpa using hl); simp; omega

theorem rlpBytes_length_le (b : Raw) (hl : b.length < 2 ^ 64) : (rlpBytes b).length ≤ b.length + 9 := by
  unfold rlpBytes
  split
  · omega
  · have := rlpHeader_length_le 128 b.length hl; simp; omega

theorem rlpBytes_32 {d : Raw} (hd : d.length = 32) : (rlpBytes d).length = 33 := by
  simp [rlpBytes, hd, rlpHeader]

theorem rlpBytes_inj {a b : Raw} (ha : a.length < 2 ^ 64) (hb : b.length < 2 ^ 64)
    (h : rlpBytes a = rlpBytes b) : a = b := by
  unfold rlpBytes at h
  split at h <;> split at h
  · exact h
  · next h1 _ =>
    obtain ⟨t, r, ht, h128, _⟩ := rlpHeader_head 128 b.length (.inl rfl) hb
    obtain ⟨x, rfl⟩ : ∃ x, a = [x] := by
      match a, h1.1 with
      | [x], _ => exact ⟨x, rfl⟩
    rw [ht] at h; simp at h1; have hx := (List.cons.inj h).1; subst hx; omega
  · next _ h2 =>
    obtain ⟨t, r, ht, h128, _⟩ := rlpHeader_head 128 a.length (.inl rfl) ha
    obtain ⟨x, rfl⟩ : ∃ x, b = [x] := by
      match b, h2.1 with
      | [x], _ => exact ⟨x, rfl⟩
    rw [ht] at h; simp at h2; have hx := (List.cons.inj h).1; subst hx; omega
  · exact (rlpHeader_inj (.inl rfl) ha hb h).2

theorem rlpList_head (xs : List Raw) (hl : xs.flatten.length < 2 ^ 64) :
    ∃ t r, rlpList xs = t :: r ∧ 192 ≤ t.toNat := by
  obtain ⟨t, r, ht, h, _⟩ := rlpHeader_head 192 _ (.inr rfl) hl
  exact ⟨t, r ++ xs.flatten, by simp only [rlpList, ht, List.cons_append], h⟩

theorem rlpList_ne_80 (xs : List Raw) (hl : xs.flatten.length < 2 ^ 64) : rlpList xs ≠ [0x80] := by
  obtain ⟨t, r, ht, h⟩ := rlpList_head xs hl
  rw [ht]; intro e; cases e; simp at h

/-! ### Hex-prefix paths read back -/

theorem packNibs_length : ∀ p : List Nat, (packNibs p).length ≤ p.length
  | a :: b :: r => by have := packNibs_length r; simp [packNibs]; omega
  | [a] => by simp [packNibs]
  | [] => by simp [packNibs]

theorem packNibs_inj : ∀ (p q : List Nat), Nibs p → Nibs q → p.length % 2 = 0 → q.length % 2 = 0 →
    packNibs p = packNibs q → p = q
  | [], [], _, _, _, _, _ => rfl
  | [], [_], _, _, _, hq, _ => by simp at hq
  | [_], _, _, _, hp, _, _ => by simp at hp
  | _, [_], _, _, _, hq, _ => by simp at hq
  | [], _ :: _ :: _, _, _, _, _, h => by simp [packNibs] at h
  | _ :: _ :: _, [], _, _, _, _, h => by simp [packNibs] at h
  | a :: b :: r, c :: d :: s, hp, hq, hpl, hql, h => by
    simp only [packNibs, List.cons.injEq] at h
    rw [nibs_cons, nibs_cons] at hp hq
    have e := ofNat_inj (by omega) (by omega) h.1
    have hac : a = c := by omega
    have hbd : b = d := by omega
    subst hac hbd
    rw [packNibs_inj r s hp.2.2 hq.2.2 (by simp at hpl; omega) (by simp at hql; omega) h.2]

theorem hp_length (p : List Nat) (l : Bool) : (hp p l).length ≤ p.length + 1 := by
  unfold hp
  dsimp only
  split
  · have := packNibs_length p.tail
    have h3 : p.tail.length ≤ p.length := by cases p <;> simp
    simp only [List.length_cons]; omega
  · have := packNibs_length p; simp only [List.length_cons]; omega

theorem hp_inj {p q : List Nat} {l m : Bool} (hp' : Nibs p) (hq : Nibs q) (h : hp p l = hp q m) :
    p = q ∧ l = m := by
  have hflag : ∀ b b' : Bool, (if b then 2 else 0) = (if b' then 2 else 0) → b = b' := by
    intro b b'; cases b <;> cases b' <;> simp
  have hf : ∀ b : Bool, (if b then 2 else 0) = 0 ∨ (if b then 2 else 0) = 2 := by
    intro b; cases b <;> simp
  have hd : ∀ (r : List Nat), Nibs r → r.length % 2 = 1 → r.headD 0 < 16 := by
    intro r hr hl; cases r with
    | nil => simp at hl
    | cons x _ => exact (nibs_cons.mp hr).1
  have hcons : ∀ (r : List Nat), r.length % 2 = 1 → r = r.headD 0 :: r.tail := by
    intro r hl; cases r with
    | nil => simp at hl
    | cons _ _ => rfl
  have hnt : ∀ (r : List Nat), Nibs r → Nibs r.tail := by
    intro r hr; cases r with
    | nil => exact hr
    | cons _ _ => exact (nibs_cons.mp hr).2
  have htl : ∀ (r : List Nat), r.length % 2 = 1 → r.tail.length % 2 = 0 := by
    intro r hl; cases r with
    | nil => simp at hl
    | cons _ _ => simp at hl ⊢; omega
  unfold hp at h
  dsimp only at h
  have hl := hf l; have hm := hf m
  have hlm := hflag l m
  generalize (if l then 2 else 0) = F at h hl hlm
  generalize (if m then 2 else 0) = G at h hm hlm
  split at h <;> split at h
  · next h1 h2 =>
    simp only [List.cons.injEq] at h
    have := hd p hp' h1; have := hd q hq h2
    have e := ofNat_inj (by omega) (by omega) h.1
    have hhd : p.headD 0 = q.headD 0 := by omega
    have ht := packNibs_inj _ _ (hnt p hp') (hnt q hq) (htl p h1) (htl q h2) h.2
    exact ⟨by rw [hcons p h1, hcons q h2, hhd, ht], hlm (by omega)⟩
  · next h1 h2 =>
    simp only [List.cons.injEq] at h
    have := hd p hp' h1
    have e := ofNat_inj (by omega) (by omega) h.1
    omega
  · next h1 h2 =>
    simp only [List.cons.injEq] at h
    have := hd q hq h2
    have e := ofNat_inj (by omega) (by omega) h.1
    omega
  · next h1 h2 =>
    simp only [List.cons.injEq] at h
    have e := ofNat_inj (by omega) (by omega) h.1
    exact ⟨packNibs_inj p q hp' hq (by omega) (by omega) h.2, hlm (by omega)⟩


/-! ### One node read back -/

/-- An opened path as a proof lays it out (`s = true`), or a whole trie (`s = false`, no stubs):
paths of nibbles, branches of 16 children, paths and values shorter than `2 ^ 32` bytes, and
each stub the RLP string of a 32-byte digest. -/
inductive Wf : Bool → Node → Prop
  | empty (s : Bool) : Wf s .empty
  | stub {d : Raw} : d.length = 32 → Wf true (.stub (rlpBytes d))
  | leaf {s : Bool} {p : List Nat} {v : Raw} : Nibs p → p.length < 2 ^ 32 → v.length < 2 ^ 32 →
      Wf s (.leaf p v)
  | ext {s : Bool} {p : List Nat} {c : Node} : Nibs p → p.length < 2 ^ 32 → Wf s c → Wf s (.ext p c)
  | branch {s : Bool} {cs : List Node} : cs.length = 16 → (∀ i, Wf s (cs.getD i .empty)) →
      Wf s (.branch cs)

/-- Two distinct byte strings with the same Keccak-256 digest. -/
def Collision : Prop := ∃ a b : Raw, a ≠ b ∧ kec a = kec b

/-- Two different byte strings among `Q` with one Keccak-256 digest. `Q` lists what the objects of
a statement hashed; that some two byte strings somewhere have one digest is true by counting. -/
abbrev Clash (Q : List Raw) : Prop := Dsig.CollisionIn kec Q

theorem Clash.collision {Q : List Raw} (h : Clash Q) : Collision :=
  let ⟨a, _, b, _, hne, he⟩ := h
  ⟨a, b, hne, he⟩

theorem kec_inj_in {Q : List Raw} (nb : ¬ Clash Q) {a b : Raw} (ha : a ∈ Q) (hb : b ∈ Q) (h : kec a = kec b) :
    a = b :=
  (Dsig.eq_or_collisionIn ha hb h).resolve_right nb

mutual
/-- The encodings hashed to commit to a trie: every opened node's, the node itself first. (A node
shorter than 32 bytes stands in its parent unhashed; its encoding is listed all the same.) -/
def Node.nodes : Node → List Raw
  | .stub _ => []
  | .empty => [Node.empty.enc]
  | .leaf p v => [(Node.leaf p v).enc]
  | .ext p c => (Node.ext p c).enc :: c.nodes
  | .branch cs => (Node.branch cs).enc :: Node.nodesKids cs
def Node.nodesKids : List Node → List Raw
  | [] => []
  | c :: cs => c.nodes ++ Node.nodesKids cs
end

theorem enc_mem_nodes {t : Node} (h : t.isStub = false) : t.enc ∈ t.nodes := by
  cases t <;> simp_all [Node.nodes, Node.isStub]

theorem nodes_kid : ∀ {cs : List Node} {c : Node}, c ∈ cs → ∀ x ∈ c.nodes, x ∈ Node.nodesKids cs
  | d :: cs, c, h, x, hx => by
    rw [Node.nodesKids, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hx
    · exact .inr (nodes_kid h x hx)

/-- A leaf, extension or branch: a node encoded as an RLP list. -/
def Node.inner : Node → Bool
  | .leaf .. | .ext .. | .branch _ => true
  | _ => false

/-- The items of a node's RLP list. -/
def encItems : Node → List Raw
  | .leaf p v => [rlpBytes (hp p true), rlpBytes v]
  | .ext p c => [rlpBytes (hp p false), childRef c c.enc]
  | .branch cs => Node.encKids cs ++ [[0x80]]
  | _ => []

theorem enc_inner {t : Node} (h : t.inner = true) : t.enc = rlpList (encItems t) := by
  cases t <;> simp_all [Node.inner, Node.enc, encItems]

theorem childRef_inner {t : Node} (h : t.inner = true) (e : Raw) : childRef t e = refOf e := by
  cases t <;> simp_all [Node.inner, childRef]

theorem refOf_length (e : Raw) : (refOf e).length < 32 ∨ (refOf e).length = 33 := by
  unfold refOf; split
  · exact .inl ‹_›
  · exact .inr (rlpBytes_32 (kec_length _))

theorem flatten_length_le {k : Nat} : ∀ xs : List Raw, (∀ x ∈ xs, x.length ≤ k) →
    xs.flatten.length ≤ k * xs.length
  | [], _ => by simp
  | x :: xs, h => by
    have := flatten_length_le xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x (List.mem_cons_self ..)
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega

theorem mem_getD {cs : List Node} {c : Node} (h : c ∈ cs) : ∃ i, cs.getD i .empty = c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨i, by simp [List.getD_eq_getElem?_getD, hi]⟩

theorem empty_80 : Item [0x80] := by
  have := rlpBytes_item [] (by decide); simpa [rlpBytes, rlpHeader] using this

/-- The items of a well-formed node are RLP items with a body shorter than `2 ^ 64`, and its
reference is an item of at most 33 bytes. -/
theorem wf_items {s : Bool} {t : Node} (h : Wf s t) :
    (∀ x ∈ encItems t, Item x) ∧ (encItems t).flatten.length < 2 ^ 64 ∧
      Item (childRef t t.enc) ∧ (childRef t t.enc).length ≤ 33 := by
  have inner_ref : ∀ {t : Node}, t.inner = true → (encItems t).flatten.length < 2 ^ 64 →
      Item (childRef t t.enc) ∧ (childRef t t.enc).length ≤ 33 := by
    intro t ht hl
    rw [childRef_inner ht]
    unfold refOf; split
    · next hs => exact ⟨by rw [enc_inner ht]; exact rlpList_item _ hl, by omega⟩
    · exact ⟨rlpBytes_item _ (by rw [kec_length]; decide), Nat.le_of_eq (rlpBytes_32 (kec_length _))⟩
  induction h with
  | empty s => exact ⟨by simp [encItems], by simp [encItems], by simpa [childRef] using empty_80,
      by simp [childRef]⟩
  | stub hd => exact ⟨by simp [encItems], by simp [encItems],
      by simpa [childRef] using rlpBytes_item _ (by omega), by simp [childRef, rlpBytes_32 hd]⟩
  | @leaf s p v _ hpl hvl =>
    have h1 := hp_length p true
    have h2 := rlpBytes_length_le (hp p true) (by omega)
    have h3 := rlpBytes_length_le v (by omega)
    have hl : (encItems (.leaf p v)).flatten.length < 2 ^ 64 := by simp [encItems]; omega
    refine ⟨?_, hl, inner_ref rfl hl⟩
    simp only [encItems, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact rlpBytes_item _ (by omega)
    · exact rlpBytes_item _ (by omega)
  | @ext s p c _ hpl _ ih =>
    have h1 := hp_length p false
    have h2 := rlpBytes_length_le (hp p false) (by omega)
    have hl : (encItems (.ext p c)).flatten.length < 2 ^ 64 := by simp [encItems]; omega
    refine ⟨?_, hl, inner_ref rfl hl⟩
    simp only [encItems, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact rlpBytes_item _ (by omega)
    · exact ih.2.2.1
  | @branch s cs hlen _ ih =>
    have hk : ∀ x ∈ Node.encKids cs, Item x ∧ x.length ≤ 33 := by
      intro x hx
      rw [encKids_map] at hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, rfl⟩ := mem_getD hc
      exact ⟨(ih i).2.2.1, (ih i).2.2.2⟩
    have hl : (encItems (.branch cs)).flatten.length < 2 ^ 64 := by
      have := flatten_length_le (k := 33) (Node.encKids cs ++ [[0x80]]) (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact (hk x hx).2
        · simp at hx; subst hx; simp)
      have hn : (Node.encKids cs).length = 16 := by rw [encKids_map]; simp [hlen]
      simp only [encItems]; simp only [List.length_append, hn, List.length_singleton] at this; omega
    refine ⟨?_, hl, inner_ref rfl hl⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hk x hx).1
    · simp at hx; subst hx; exact empty_80

theorem wf_inner_enc_ne {s : Bool} {t : Node} (h : Wf s t) (ht : t.inner = true) : t.enc ≠ [0x80] := by
  rw [enc_inner ht]; exact rlpList_ne_80 _ (wf_items h).2.1

theorem wf_inner_ref_ne {s : Bool} {t : Node} (h : Wf s t) (ht : t.inner = true) :
    childRef t t.enc ≠ [0x80] := by
  rw [childRef_inner ht]
  unfold refOf; split
  · exact wf_inner_enc_ne h ht
  · intro e; have := congrArg List.length e; rw [rlpBytes_32 (kec_length _)] at this; simp at this

theorem wf_false_cases {t : Node} (h : Wf false t) : t = .empty ∨ t.inner = true := by
  cases h <;> simp [Node.inner]

theorem wf_items_eq {s s' : Bool} {P T : Node} (hP : Wf s P) (hT : Wf s' T) (hPi : P.inner = true)
    (hTi : T.inner = true) (h : P.enc = T.enc) : encItems P = encItems T := by
  rw [enc_inner hPi, enc_inner hTi] at h
  exact rlpList_inj (wf_items hP).1 (wf_items hT).1 (wf_items hP).2.1 (wf_items hT).2.1 h

/-- Equal references are of equal encodings, when the two do not collide. -/
theorem refOf_eq {Q : List Raw} (nb : ¬ Clash Q) {a b : Raw} (ha : a ∈ Q) (hb : b ∈ Q) (h : refOf a = refOf b) :
    a = b := by
  unfold refOf at h
  split at h <;> split at h
  · exact h
  · next ha _ =>
    have := congrArg List.length h; rw [rlpBytes_32 (kec_length _)] at this; omega
  · next _ hb =>
    have := congrArg List.length h; rw [rlpBytes_32 (kec_length _)] at this; omega
  · exact kec_inj_in nb ha hb (rlpBytes_inj (by rw [kec_length]; decide) (by rw [kec_length]; decide) h)

theorem encKids_getD : ∀ (cs : List Node) (i : Nat),
    (Node.encKids cs).getD i [0x80] = childRef (cs.getD i .empty) (cs.getD i .empty).enc
  | [], i => by simp [Node.encKids, childRef]
  | c :: cs, 0 => by simp [Node.encKids]
  | c :: cs, i + 1 => by simp only [Node.encKids, List.getD_cons_succ]; exact encKids_getD cs i

theorem encKids_length (cs : List Node) : (Node.encKids cs).length = cs.length := by
  rw [encKids_map]; simp

theorem inner_not_stub {t : Node} (h : t.inner = true) : t.isStub = false := by
  cases t <;> simp_all [Node.inner, Node.isStub]

theorem bind_child {Q : List Raw} (nb : ¬ Clash Q) {s : Bool} {P T : Node} (hP : Wf s P) (hPi : P.inner = true)
    (hT : Wf false T) (qP : ∀ x ∈ P.nodes, x ∈ Q) (qT : ∀ x ∈ T.nodes, x ∈ Q)
    (hnode : P.enc = T.enc → Refines P T) :
    childRef P P.enc = childRef T T.enc → Refines P T := by
  intro h
  rcases wf_false_cases hT with rfl | hTi
  · exact absurd (h.trans (by simp [childRef])) (wf_inner_ref_ne hP hPi)
  · rw [childRef_inner hPi, childRef_inner hTi] at h
    exact hnode (refOf_eq nb (qP _ (enc_mem_nodes (inner_not_stub hPi))) (qT _ (enc_mem_nodes (inner_not_stub hTi))) h)

/-- **One level of the trie read back from its encoding.** For an opened path `P` and a trie
`T` without stubs, both well formed, no two of whose nodes have one Keccak-256 digest: equal
encodings, or equal references, make `P` refine `T`. -/
theorem bind_aux {Q : List Raw} (nb : ¬ Clash Q) {s : Bool} {P : Node} (hP : Wf s P) (qP : ∀ x ∈ P.nodes, x ∈ Q) :
    ∀ {T : Node}, Wf false T → (∀ x ∈ T.nodes, x ∈ Q) →
    (P.isStub = false → P.enc = T.enc → Refines P T) ∧
    (childRef P P.enc = childRef T T.enc → Refines P T) := by
  induction hP with
  | empty s =>
    intro T hT _
    have key : ∀ (T : Node), Wf false T → [0x80] = childRef T T.enc → Refines .empty T := by
      intro T hT h
      rcases wf_false_cases hT with rfl | hTi
      · exact .empty
      · exact absurd h.symm (wf_inner_ref_ne hT hTi)
    refine ⟨fun _ h => ?_, fun h => (key T hT (by simpa [childRef] using h))⟩
    rcases wf_false_cases hT with rfl | hTi
    · exact .empty
    · exact absurd (by simpa [Node.enc] using h.symm) (wf_inner_enc_ne hT hTi)
  | @stub d hd =>
    intro T hT _
    refine ⟨fun h => by simp [Node.isStub] at h, fun h => ?_⟩
    simp only [childRef] at h
    rcases wf_false_cases hT with rfl | hTi
    · have := congrArg List.length h; rw [rlpBytes_32 hd] at this; simp at this
    · refine .stub ?_ ?_ h.symm
      · cases T <;> simp_all [Node.inner, Node.isEmpty]
      · intro r' e; subst e; simp [Node.inner] at hTi
  | @leaf s p v hpn hpl hvl =>
    intro T hT qT
    have hP : Wf s (.leaf p v) := .leaf hpn hpl hvl
    have node : (Node.leaf p v).enc = T.enc → Refines (.leaf p v) T := by
      intro h
      rcases wf_false_cases hT with rfl | hTi
      · exact absurd h (wf_inner_enc_ne hP rfl)
      have hi := wf_items_eq hP hT rfl hTi h
      cases hT with
      | empty => simp [Node.inner] at hTi
      | @leaf _ q w hqn hql hwl =>
        simp only [encItems, List.cons.injEq, and_true] at hi
        obtain ⟨rfl, -⟩ := hp_inj hpn hqn (rlpBytes_inj (by have := hp_length p true; omega)
          (by have := hp_length q true; omega) hi.1)
        rw [rlpBytes_inj (by omega) (by omega) hi.2]
        exact .leaf _ _
      | @ext _ q c hqn _ _ =>
        simp only [encItems, List.cons.injEq] at hi
        have := (hp_inj hpn hqn (rlpBytes_inj (by have := hp_length p true; omega)
          (by have := hp_length q false; omega) hi.1)).2
        cases this
      | @branch _ cs hcs _ =>
        have := congrArg List.length hi
        simp [encItems, encKids_length, hcs] at this
    exact ⟨fun _ => node, bind_child nb hP rfl hT qP qT node⟩
  | @ext s p c hpn hpl hc ih =>
    intro T hT qT
    have hP : Wf s (.ext p c) := .ext hpn hpl hc
    have node : (Node.ext p c).enc = T.enc → Refines (.ext p c) T := by
      intro h
      rcases wf_false_cases hT with rfl | hTi
      · exact absurd h (wf_inner_enc_ne hP rfl)
      have hi := wf_items_eq hP hT rfl hTi h
      cases hT with
      | empty => simp [Node.inner] at hTi
      | @leaf _ q w hqn _ _ =>
        simp only [encItems, List.cons.injEq] at hi
        have := (hp_inj hpn hqn (rlpBytes_inj (by have := hp_length p false; omega)
          (by have := hp_length q true; omega) hi.1)).2
        cases this
      | @ext _ q c' hqn hql hc' =>
        simp only [encItems, List.cons.injEq, and_true] at hi
        obtain ⟨rfl, -⟩ := hp_inj hpn hqn (rlpBytes_inj (by have := hp_length p false; omega)
          (by have := hp_length q false; omega) hi.1)
        exact .ext p ((ih (fun x hx => qP x (by simp [Node.nodes, hx])) hc'
          (fun x hx => qT x (by simp [Node.nodes, hx]))).2 hi.2)
      | @branch _ cs hcs _ =>
        have := congrArg List.length hi
        simp [encItems, encKids_length, hcs] at this
    exact ⟨fun _ => node, bind_child nb hP rfl hT qP qT node⟩
  | @branch s cs hlen hcs ih =>
    intro T hT qT
    have hP : Wf s (.branch cs) := .branch hlen hcs
    have node : (Node.branch cs).enc = T.enc → Refines (.branch cs) T := by
      intro h
      rcases wf_false_cases hT with rfl | hTi
      · exact absurd h (wf_inner_enc_ne hP rfl)
      have hi := wf_items_eq hP hT rfl hTi h
      cases hT with
      | empty => simp [Node.inner] at hTi
      | leaf =>
        have := congrArg List.length hi
        simp [encItems, encKids_length, hlen] at this
      | ext =>
        have := congrArg List.length hi
        simp [encItems, encKids_length, hlen] at this
      | @branch _ cs' hlen' hcs' =>
        simp only [encItems] at hi
        have hk := List.append_cancel_right hi
        refine .branch (hlen.trans hlen'.symm) fun i => ?_
        by_cases hil : i < 16
        · have := congrArg (·.getD i [0x80]) hk
          simp only [encKids_getD] at this
          have kid : ∀ {ds : List Node}, ds.length = 16 → ∀ x ∈ (ds.getD i .empty).nodes, x ∈ (Node.branch ds).nodes := by
            intro ds hds x hx
            have hm : ds.getD i .empty ∈ ds := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
            rw [Node.nodes]
            exact List.mem_cons_of_mem _ (nodes_kid hm x hx)
          exact (ih i (fun x hx => qP x (kid hlen x hx)) (hcs' i) (fun x hx => qT x (kid hlen' x hx))).2 this
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
            List.getElem?_eq_none (by omega)]
          exact .empty
    exact ⟨fun _ => node, bind_child nb hP rfl hT qP qT node⟩

/-- **An opened path with the root of a trie refines it.** If an opened path `P` (stubs holding
32-byte digests) and a trie `T` without stubs, both well formed, have the same root, and no two of
their nodes (`Node.nodes`) have one Keccak-256 digest, then `P` is `T` with some subtrees left as
stubs. Who discharges the hypotheses: `Wf true P` is the layout of the opened path the prover
supplies; `Wf false T` holds of every trie in Ethereum's shape whose values are shorter than
`2 ^ 32` bytes (`canon_wf`). -/
theorem refines_in {Q : List Raw} (nb : ¬ Clash Q) {P T : Node} (hP : Wf true P) (hT : Wf false T)
    (hPs : P.isStub = false) (qP : ∀ x ∈ P.nodes, x ∈ Q) (qT : ∀ x ∈ T.nodes, x ∈ Q)
    (h : rootOf P = rootOf T) : Refines P T := by
  have hTs : T.isStub = false := by cases hT <;> rfl
  exact (bind_aux nb hP qP hT qT).1 hPs (kec_inj_in nb (qP _ (enc_mem_nodes hPs)) (qT _ (enc_mem_nodes hTs)) h)

theorem refines_of_root {P T : Node} (hP : Wf true P) (hT : Wf false T) (hPs : P.isStub = false)
    (h : rootOf P = rootOf T) : Refines P T ∨ Clash (P.nodes ++ T.nodes) := by
  by_cases nb : Clash (P.nodes ++ T.nodes)
  · exact .inr nb
  · exact .inl (refines_in nb hP hT hPs (fun _ => List.mem_append_left _) (fun _ => List.mem_append_right _) h)

#assert_std_axioms refines_in refines_of_root

/-! ### The nodes of a trie after a write on an opened path

A write on an opened path changes the trie only along the path: every node of the trie after it is
a node of the path after the write or a node of the trie before (`nodes_put`). A statement about a
chain of writes therefore names the openings and the trie before it, not the tries in between. -/

/-- `B` is `A` with each stub of `A` filled by a subtree whose nodes are among `U`. -/
inductive Kept (U : List Raw) : Node → Node → Prop
  | stub {r : Raw} {t : Node} : (∀ x ∈ t.nodes, x ∈ U) → Kept U (.stub r) t
  | empty : Kept U .empty .empty
  | leaf (p : List Nat) (v : Raw) : Kept U (.leaf p v) (.leaf p v)
  | ext (p : List Nat) {c c' : Node} : Kept U c c' → Kept U (.ext p c) (.ext p c')
  | branch {cs cs' : List Node} : cs.length = cs'.length →
      (∀ i, Kept U (cs.getD i .empty) (cs'.getD i .empty)) → Kept U (.branch cs) (.branch cs')

theorem mem_nodesKids {x : Raw} : ∀ {cs : List Node}, x ∈ Node.nodesKids cs →
    ∃ i < cs.length, x ∈ (cs.getD i .empty).nodes
  | [], h => by simp [Node.nodesKids] at h
  | c :: cs, h => by
    rw [Node.nodesKids, List.mem_append] at h
    rcases h with h | h
    · exact ⟨0, by simp, by simpa using h⟩
    · obtain ⟨i, hi, hx⟩ := mem_nodesKids h
      exact ⟨i + 1, by simp; omega, by simpa using hx⟩

theorem mem_nodesKids_of {x : Raw} {cs : List Node} {i : Nat} (hi : i < cs.length)
    (h : x ∈ (cs.getD i .empty).nodes) : x ∈ Node.nodesKids cs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  exact nodes_kid (List.getElem_mem hi) x h

theorem Kept.mono {U V : List Raw} (s : ∀ x ∈ U, x ∈ V) {A B : Node} (h : Kept U A B) : Kept V A B := by
  induction h with
  | stub hs => exact .stub fun x hx => s x (hs x hx)
  | empty => exact .empty
  | leaf p v => exact .leaf p v
  | ext p _ ih => exact .ext p ih
  | branch hl _ ih => exact .branch hl ih

/-- **What a refined trie hashes beyond its opened path**: every node of `B` is a node of `A` or a
node of a subtree that fills one of `A`'s stubs. -/
theorem Kept.nodes {U : List Raw} {A B : Node} (h : Kept U A B) :
    Refines A B → ∀ x ∈ B.nodes, x ∈ A.nodes ∨ x ∈ U := by
  induction h with
  | stub hs => exact fun _ x hx => .inr (hs x hx)
  | empty => exact fun _ x hx => .inl hx
  | leaf => exact fun _ x hx => .inl hx
  | @ext p c c' _ ih =>
    intro hr x hx
    have he := (refines_enc hr).2 rfl
    cases hr with
    | ext _ hc =>
      simp only [Node.nodes, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · exact .inl (.inl he.symm)
      · exact (ih hc x hx).imp .inr id
  | @branch cs cs' hl _ ih =>
    intro hr x hx
    have he := (refines_enc hr).2 rfl
    cases hr with
    | branch _ hcs =>
      simp only [Node.nodes, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · exact .inl (.inl he.symm)
      · obtain ⟨i, hi, hxi⟩ := mem_nodesKids hx
        exact (ih i (hcs i) x hxi).imp (fun h => .inr (mem_nodesKids_of (by omega) h)) id

/-- A refined trie fills its opening's stubs with its own subtrees. -/
theorem Refines.kept {A B : Node} (h : Refines A B) : Kept B.nodes A B := by
  induction h with
  | stub => exact .stub fun x hx => hx
  | empty => exact .empty
  | leaf p v => exact .leaf p v
  | ext p _ ih => exact .ext p (ih.mono fun x hx => by simp only [Node.nodes, List.mem_cons]; exact .inr hx)
  | @branch cs cs' hl _ ih =>
    refine .branch hl fun i => ?_
    by_cases hi : i < cs'.length
    · exact (ih i).mono fun x hx => by
        simp only [Node.nodes, List.mem_cons]; exact .inr (mem_nodesKids_of hi hx)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show cs.length ≤ i by omega),
        List.getElem?_eq_none (show cs'.length ≤ i by omega), Option.getD_none]
      exact .empty

theorem kept_getD {U : List Raw} {cs cs' : List Node} (hl : cs.length = cs'.length)
    (h : ∀ i, Kept U (cs.getD i .empty) (cs'.getD i .empty)) {j : Nat} {c' t' : Node} (hc : Kept U c' t') :
    ∀ i, Kept U ((cs.set j c').getD i .empty) ((cs'.set j t').getD i .empty) := by
  intro i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, ← hl]
  by_cases hji : j = i
  · subst hji
    by_cases hj : j < cs.length
    · simpa [hj] using hc
    · have h1 : cs[j]? = none := List.getElem?_eq_none (by omega)
      have h2 : cs'[j]? = none := List.getElem?_eq_none (by omega)
      simp only [hj, h1, h2, if_false, ite_true, Option.getD_none]
      exact .empty
  · simpa [hji, List.getD_eq_getElem?_getD] using h i

theorem kept_wrap {U : List Raw} {X X' : Node} (c : List Nat) (h : Kept U X X') : Kept U (wrap c X) (wrap c X') := by
  unfold wrap; split
  · exact h
  · exact .ext c h

theorem kept_branch2 {U : List Raw} {x x' y y' : Node} (a b : Nat) (hx : Kept U x x') (hy : Kept U y y') :
    Kept U (branch2 a x b y) (branch2 a x' b y') := by
  refine .branch (by simp) ?_
  have h0 : ∀ i, Kept U (emptyKids.getD i .empty) (emptyKids.getD i .empty) := by
    intro i; rw [List.getD_eq_getElem?_getD, emptyKids_getD]; exact .empty
  exact kept_getD (by simp) (kept_getD rfl h0 hx) hy

/-- A write keeps the subtrees that fill the opening's stubs. -/
theorem Kept.put {U : List Raw} {P T : Node} (h : Kept U P T) :
    ∀ (k : List Nat) (v : Raw) (P' T' : Node), P.put k v = some P' → T.put k v = some T' → Kept U P' T' := by
  induction h with
  | stub => intro k v P' T' hp; simp [Node.put] at hp
  | empty =>
    intro k v P' T' hp ht
    simp [Node.put] at hp ht; subst hp ht
    exact .leaf k v
  | leaf p w =>
    intro k v P' T' hp ht
    rw [hp] at ht; cases ht
    simp only [Node.put] at hp
    split at hp
    · cases hp; exact .leaf _ _
    · split at hp
      · cases hp; exact kept_wrap _ (kept_branch2 _ _ (.leaf _ _) (.leaf _ _))
      · cases hp
  | @ext p c c' hc ih =>
    intro k v P' T' hp ht
    simp only [Node.put] at hp ht
    split at hp
    · next K hs =>
      simp only [hs] at ht
      obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.mp hp
      obtain ⟨t'', ht'', rfl⟩ := Option.map_eq_some_iff.mp ht
      exact .ext p (ih K v c'' t'' hc'' ht'')
    · next cc a p' b k' hs =>
      simp only [hs] at ht
      cases hp; cases ht
      exact kept_wrap _ (kept_branch2 _ _ (kept_wrap _ hc) (.leaf _ _))
    · cases hp
  | @branch cs cs' hl hcs ih =>
    intro k v P' T' hp ht
    cases k with
    | nil => simp [Node.put] at hp
    | cons j r =>
      simp only [Node.put] at hp ht
      by_cases hj : j < cs.length
      · rw [putKids_eq cs j r v hj] at hp
        rw [putKids_eq cs' j r v (by omega)] at ht
        obtain ⟨cs2, hcs2, rfl⟩ := Option.map_eq_some_iff.mp hp
        obtain ⟨c'', hc'', rfl⟩ := Option.map_eq_some_iff.mp hcs2
        obtain ⟨ts2, hts2, rfl⟩ := Option.map_eq_some_iff.mp ht
        obtain ⟨t'', ht'', rfl⟩ := Option.map_eq_some_iff.mp hts2
        exact .branch (by simp [hl]) (kept_getD hl hcs (ih j r v c'' t'' hc'' ht''))
      · exfalso
        have : Node.putKids cs j r v = none := by
          clear hp ht ih hcs hl
          induction cs generalizing j with
          | nil => simp [Node.putKids]
          | cons c cs ihc =>
            cases j with
            | zero => simp at hj
            | succ j => simp [Node.putKids, ihc j (by simpa using hj)]
        rw [this] at hp; cases hp

/-- **A write on an opened path changes the trie only along the path.** When `P` refines `T`,
every node of the trie after writing `v` at `k` is a node of the path after the write or a node of
`T`. -/
theorem nodes_put {P T P' T' : Node} (h : Refines P T) {k : List Nat} {v : Raw} (hp : P.put k v = some P')
    (ht : T.put k v = some T') : ∀ x ∈ T'.nodes, x ∈ P'.nodes ∨ x ∈ T.nodes := by
  obtain ⟨T'', ht'', hr⟩ := refines_put h k v P' hp
  rw [ht] at ht''; cases ht''
  exact (h.kept.put k v P' T' hp ht).nodes hr

#assert_std_axioms Kept.nodes Refines.kept Kept.put nodes_put


/-- Every value the trie holds is shorter than `2 ^ 32` bytes. A storage value is the RLP
string of at most 32 bytes; an account is four short fields. -/
def Vals (t : Node) : Prop := ∀ k v, t.get k = some (some v) → v.length < 2 ^ 32

theorem canon_wf {n : Nat} {t : Node} (h : Canon n t) (hn : n < 2 ^ 32) (hv : Vals t) : Wf false t := by
  induction h with
  | @leaf n p v hp hpn => exact .leaf hpn (by omega) (hv p v (by simp))
  | @ext n p cs _ hle hpn _ ih =>
    refine .ext hpn (by omega) (ih (by omega) fun k v hk => hv (p ++ k) v ?_)
    rw [get_ext, isPrefixOf_append]; simpa using hk
  | @branch n cs hlen hch _ ih =>
    refine .branch hlen fun i => ?_
    cases he : (cs.getD i .empty).isEmpty
    · exact ih i he (by omega) fun k v hk => hv (i :: k) v (by simpa using hk)
    · have : cs.getD i .empty = .empty := by
        revert he; cases cs.getD i .empty <;> simp [Node.isEmpty]
      rw [this]; exact .empty false

theorem canonRoot_wf {n : Nat} {t : Node} (h : CanonRoot n t) (hn : n < 2 ^ 32) (hv : Vals t) :
    Wf false t := by
  rcases h with rfl | h
  · exact .empty false
  · exact canon_wf h hn hv

/-- **The post-state storage root from the pre-state root.** Let `T` be an account's storage
trie in the shape Ethereum hashes, and `P` an opened path with `T`'s root. If writes in order
succeed on `P`, giving `P'`, then `rootOf P'` is the root of every trie in that shape holding
`T`'s contents updated by the writes, or two nodes of `P` and `T` have one Keccak-256 digest.
Who discharges the hypotheses: `CanonRoot n T` and `Vals T` hold of every storage trie Ethereum
commits to (keys of `n = 64` nibbles, values of at most 33 bytes); `Wf true P`, `P.isStub =
false` and `rootOf P = rootOf T` are what the circuit for the path checks. -/
theorem storage_root_of_root {n : Nat} {P T : Node} (hT : CanonRoot n T) (hn : n < 2 ^ 32)
    (hv : Vals T) (hP : Wf true P) (hPs : P.isStub = false) (hroot : rootOf P = rootOf T)
    {ws : List (List Nat × Nat)} (hws : ∀ w ∈ ws, w.1.length = n ∧ Nibs w.1)
    {P' : Node} (hs : P.storeAll ws = some P') :
    Clash (P.nodes ++ T.nodes) ∨ ∀ U, CanonRoot n U →
      (∀ k, k.length = n → U.get k = readAfter ws T.get k) → rootOf P' = rootOf U := by
  rcases refines_of_root hP (canonRoot_wf hT hn hv) hPs hroot with hr | hc
  · exact .inr (storage_root_after hT hr hPs hws hs).2
  · exact .inl hc

#assert_std_axioms storage_root_of_root

/-! ## A recorded storage trie

The WETH9 token's storage on the anvil node of `dreggference/fixtures/evm/weth9-transfer-anvil.json`
holds two balances. The trie built by `store` from the empty trie has the storage root the node
reported before the transfer, and the two writes of the transfer give the root it reported
after it. -/

def slotA : Nat := 0xc651ee22c6951bb8b5bd29e8210fb394645a94315fe10eff2cc73de1aa75c137
def slotB : Nat := 0x9c35da83f88043b3115f30d93beacec49ca14b6238430bdff196a249c29baa80

def fixturePre : Option Node :=
  (Node.empty.store (slotKey slotA) 0x4563918244f40000).bind
    (·.store (slotKey slotB) 0xde0b6b3a7640000)

#guard (fixturePre.map rootOf) =
  some (Trie.word 0x0caea5866d12f6ce7a22d76853223e9da4823da772f54a2c11c43eb10a07f0cb)

#guard ((fixturePre.bind (·.store (slotKey slotA) 0x30927f74c9de0000)).bind
    (·.store (slotKey slotB) 0x22b1c8c1227a0000)).map rootOf =
  some (Trie.word 0xee7e0b34d45b072db565f867a3244cdfcbdeba98a4a44ab7d74d5452e78a5d2a)

end Dreggference.Evm.StateTrie

-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.Osaka
import Dsig.Tactics.StdAxioms

/-!
Bounded Ethereum Merkle-Patricia lookups for the existing fill and
absence checks in dreggference-wire/src/solana_fill/evidence.rs.

The root is independently selected. The caller supplies the complete
encoded key and an ordered list of byte strings containing raw RLP nodes.
The outer Option rejects a malformed or incomplete walk. Within a successful
walk, none is an authenticated absence and some bytes is the exact value.
Only a hash reference consumes a proof node. A short list embedded in its
parent consumes no further proof bytes.
-/
namespace Dreggference.Finality.Trie
open History (Raw)
set_option autoImplicit false

def word (n : Nat) : Raw :=
  (List.range 32).reverse.map fun i => UInt8.ofNat (n / 256^i)

def hash (raw : Raw) : Raw := word (Osaka.keccak raw)

/-- Input is a decoded u64 transaction index. -/
def receiptKey (index : Nat) : Raw :=
  if index = 0 then [0x80]
  else if index < 128 then [UInt8.ofNat index]
  else
    let body := (word index).dropWhile (· == 0)
    UInt8.ofNat (128 + body.length) :: body

/-- Strip exactly one canonical RLP byte string. -/
def blob (raw : Raw) : Option Raw := do
  let item ← Osaka.take raw
  guard (!item.list && item.rest.isEmpty)
  return item.body

def parts : Nat → Raw → Option (List Raw)
  | 0, body => if body.isEmpty then some [] else none
  | fuel + 1, body => do
    if body.isEmpty then return []
    let item ← Osaka.take body
    let raw := body.take (body.length - item.rest.length)
    return raw :: (← parts fuel item.rest)

/-- Split one canonical RLP list into at most limit encoded children.
    Preserve each child's prefix, including embedded list prefixes. -/
def items (limit : Nat) (raw : Raw) : Option (List Raw) := do
  parts limit (← Osaka.listBody raw)

/-- Proof nodes are byte strings. Consume each wrapper once and keep just its body. -/
def nodes (limit : Nat) (raw : Raw) : Option (List Raw) := do
  let rec read : Nat → Raw → Option (List Raw)
    | 0, xs => if xs.isEmpty then some [] else none
    | n + 1, xs => do
      if xs.isEmpty then return []
      let item ← Osaka.take xs
      guard (!item.list)
      return item.body :: (← read n item.rest)
  read limit (← Osaka.listBody raw)

def nibbles (key : Raw) : Raw :=
  key.flatMap fun (b : UInt8) => [b >>> 4, b &&& 15]

theorem nibbles_length (key : Raw) : (nibbles key).length = 2 * key.length := by
  induction key with
  | nil => simp [nibbles]
  | cons _ _ ih =>
    simp only [nibbles, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at *
    omega

inductive Ref where
  | root (digest : Nat)
  | child (digest : Nat)
  | embedded (raw : Raw)
  deriving DecidableEq, Repr

def reference (encoded : Raw) : Option Ref := do
  let item ← Osaka.take encoded
  guard item.rest.isEmpty
  if item.list then
    guard (encoded.length < 32)
    return .embedded encoded
  guard (item.body.length == 32)
  return .child (Osaka.big item.body)

/-- The root may be a hash of a short encoding. A hashed child may not. -/
def load : Ref → List Raw → Option (Raw × List Raw)
  | .embedded raw, proof => some (raw, proof)
  | .root digest, raw :: rest =>
    if Osaka.keccak raw = digest then some (raw, rest) else none
  | .child digest, raw :: rest =>
    if raw.length ≥ 32 ∧ Osaka.keccak raw = digest then some (raw, rest) else none
  | _, [] => none

inductive Action where
  | stop (answer : Option Raw)
  | follow (child : Ref) (suffix : Raw)
  deriving DecidableEq, Repr

def pair (path child key : Raw) : Option Action := do
  let encoded ← blob path
  let flag :: low :: more := nibbles encoded | none
  guard (flag ≤ 3)
  let odd := flag &&& 1 == 1
  guard (odd || low == 0)
  let segment := if odd then low :: more else more
  guard (flag ≥ 2 || !segment.isEmpty)
  if key.take segment.length != segment then return .stop none
  let suffix := key.drop segment.length
  if flag ≥ 2 then
    if suffix.isEmpty then return .stop (some (← blob child))
    else return .stop none
  return .follow (← reference child) suffix

def branch (children : List Raw) (key : Raw) : Option Action := do
  match key with
  | [] =>
    let value ← blob (← children[16]?)
    return .stop (if value.isEmpty then none else some value)
  | nib :: rest =>
    guard (nib < 16)
    let child ← children[nib.toNat]?
    if blob child == some [] then return .stop none
    return .follow (← reference child) rest

/-- Inspect the focused route only. Never turn a failed proof-node load
    into evidence of absence. The encoding of the empty string is the whole
    of an empty trie, under which every key is absent. Only a root can be
    it: a hashed child has 32 bytes or more and an embedded one is a list. -/
def inspect (raw key : Raw) : Option Action := do
  if raw = [0x80] then return .stop none
  let xs ← items 17 raw
  match xs with
  | [p, child] => pair p child key
  | _ =>
    guard (xs.length == 17)
    branch xs key

def walk : Nat → Ref → Raw → List Raw → Option (Option Raw)
  | 0, _, _, _ => none
  | fuel+1, ref, key, proof => do
    let (raw, rest) ← load ref proof
    match ← inspect raw key with
    | .stop answer => if rest.isEmpty then some answer else none
    | .follow next suffix => walk fuel next suffix rest

/-- All account/storage keys have 32 bytes. RLP transaction indices
    have 1–9 bytes. Every nonterminal move consumes at least one nibble. -/
def lookup (root : Nat) (key : Raw) (proof : List Raw) : Option (Option Raw) :=
  if key.length ≤ 32 ∧ proof.length ≤ 65 then
    walk (2 * key.length + 1) (.root root) (nibbles key) proof
  else none

/-- Pairwise binding only on the hashed nodes actually supplied by two
    accepted walks. Embedded nodes are already bytes of an agreed parent. -/
def Binds (p q : List Raw) : Prop :=
  ∀ a ∈ p, ∀ b ∈ q, Osaka.keccak a = Osaka.keccak b → a = b

variable {ref : Ref} {key raw other : Raw} {p q ps qs : List Raw}
  {x y : Option Raw} {root fuel : Nat}

private theorem head_bound {a b : Raw}
    (bound : Binds (a :: ps) (b :: qs)) (equal : Osaka.keccak a = Osaka.keccak b) :
    a = b ∧ Binds ps qs := by
  refine ⟨bound _ List.mem_cons_self _ List.mem_cons_self equal, ?_⟩
  intro i hi j hj
  exact bound i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)

theorem load_unique (left : load ref p = some (raw, ps))
    (right : load ref q = some (other, qs)) (bind : Binds p q) :
    raw = other ∧ Binds ps qs ∧ (ps = qs → p = q) := by
  cases ref with
  | embedded =>
    simp [load] at left right
    obtain ⟨rfl, rfl⟩ := left
    obtain ⟨rfl, rfl⟩ := right
    exact ⟨rfl, bind, id⟩
  | root | child =>
    cases p <;> cases q <;> simp [load] at left right
    all_goals
      obtain ⟨same, tails⟩ := head_bound bind (by
        first | exact left.1.trans right.1.symm | exact left.1.2.trans right.1.2.symm)
      obtain ⟨_, rfl, rfl⟩ := left
      obtain ⟨_, rfl, rfl⟩ := right
      exact ⟨same, tails, fun t => by rw [same, t]⟩

/-- If two walks succeeded then the supplied node lists agree byte for
    byte as well as the answer, even for non-membership. -/
theorem walk_unique (left : walk fuel ref key p = some x)
    (right : walk fuel ref key q = some y) (bind : Binds p q) : x = y ∧ p = q := by
  induction fuel generalizing ref key p q with
  | zero => simp [walk] at left
  | succ n ih =>
    rw [walk] at left right
    obtain ⟨⟨a, as⟩, la, l⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨⟨b, bs⟩, lb, r⟩ := Option.bind_eq_some_iff.mp right
    obtain ⟨rfl, tails, join⟩ := load_unique la lb bind
    obtain ⟨action, tested, l⟩ := Option.bind_eq_some_iff.mp l
    obtain ⟨action', tested', r⟩ := Option.bind_eq_some_iff.mp r
    cases Option.some.inj (tested.symm.trans tested')
    cases action with
    | stop =>
      simp at l r
      exact ⟨l.2.symm.trans r.2, join (l.1.trans r.1.symm)⟩
    | follow =>
      obtain ⟨same, equal⟩ := ih l r tails
      exact ⟨same, join equal⟩

theorem lookup_binding (left : lookup root key p = some x)
    (right : lookup root key q = some y) (bind : Binds p q) : x = y ∧ p = q := by
  unfold lookup at left right
  split at left <;> split at right <;> try contradiction
  exact walk_unique left right bind

theorem lookup_unique (left : lookup root key p = some x)
    (right : lookup root key q = some y) (bind : Binds p q) : x = y :=
  (lookup_binding left right bind).1

private theorem branch_shorter {children : List Raw} {suffix : Raw}
    (ok : branch children key = some (.follow ref suffix)) : suffix.length < key.length := by
  cases key with
  | nil => simp [branch, Option.bind_eq_some_iff] at ok
  | cons n ks =>
    simp [branch, Option.bind_eq_some_iff] at ok
    obtain ⟨_, _, _, hit⟩ := ok
    split at hit
    · cases hit
    · obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp hit
      cases eq
      simp

private theorem pair_shorter {path child suffix : Raw}
    (ok : pair path child key = some (.follow ref suffix)) : suffix.length < key.length := by
  unfold pair at ok
  obtain ⟨p, _, after⟩ := Option.bind_eq_some_iff.mp ok
  split at after
  · next flag low more eq =>
    simp [Option.bind_eq_some_iff, guard] at after
    generalize hs : (if flag &&& 1 = 1 then low :: more else more) = seg at after
    obtain ⟨_, _, nonempty, hit⟩ := after
    split at hit
    · next matching =>
      split at hit
      · split at hit
        · obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp hit
          cases eq
        · cases hit
      · next ext =>
        obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp hit
        cases eq
        have len := congrArg List.length matching
        have pos : 0 < seg.length := by
          have ne := nonempty (by simpa using ext)
          cases seg with
          | nil => exact False.elim (ne rfl)
          | cons => simp
        simp only [List.length_take, List.length_drop] at *
        omega
    · cases hit
  · contradiction

theorem inspect_shorter {suffix : Raw}
    (ok : inspect raw key = some (.follow ref suffix)) : suffix.length < key.length := by
  unfold inspect at ok
  split at ok
  · cases ok
  · obtain ⟨children, _, hit⟩ := Option.bind_eq_some_iff.mp ok
    split at hit
    · exact pair_shorter hit
    · obtain ⟨_, _, branchOK⟩ := Option.bind_eq_some_iff.mp hit
      exact branch_shorter branchOK

/-- A valid focused path without fuel. Its terminal consumes exactly the
    remaining proof, and every child is specified by the preceding node.
    The path can have more steps than explicit witness nodes. -/
inductive Path : Ref → Raw → List Raw → Option Raw → Prop where
  | stop {ref key proof raw value} (openNode : load ref proof = some (raw, []))
      (terminal : inspect raw key = some (.stop value)) : Path ref key proof value
  | follow {ref key proof raw rest child suffix value}
      (openNode : load ref proof = some (raw, rest))
      (next : inspect raw key = some (.follow child suffix))
      (tail : Path child suffix rest value) : Path ref key proof value

theorem walk_sound (ok : walk fuel ref key p = some x) : Path ref key p x := by
  induction fuel generalizing ref key p with
  | zero => simp [walk] at ok
  | succ n ih =>
    rw [walk] at ok
    obtain ⟨⟨node, rest⟩, opened, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨action, checked, result⟩ := Option.bind_eq_some_iff.mp more
    cases action with
    | stop =>
      simp at result
      obtain ⟨rfl, rfl⟩ := result
      exact .stop opened checked
    | follow => exact .follow opened checked (ih result)

theorem Path.complete (path : Path ref key p x) (bound : key.length < fuel) :
    walk fuel ref key p = some x := by
  induction path generalizing fuel with
  | stop opened terminal =>
    cases fuel with
    | zero => omega
    | succ => simp [walk, opened, terminal]
  | follow opened next _ ih =>
    have shorter := inspect_shorter next
    cases fuel with
    | zero => omega
    | succ n => simpa [walk, opened, next] using ih (fuel := n) (by omega)

private theorem load_size (ok : load ref p = some (raw, ps)) : p.length ≤ ps.length + 1 := by
  cases ref <;> cases p <;> simp [load] at ok <;> grind

theorem Path.size (path : Path ref key p x) : p.length ≤ key.length + 1 := by
  induction path with
  | stop opened _ =>
    have bound := load_size opened
    simp at bound
    omega
  | follow opened next _ ih =>
    have shorter := inspect_shorter next
    have used := load_size opened
    omega

theorem lookup_exact :
    lookup root key p = some x ↔ key.length ≤ 32 ∧ Path (.root root) (nibbles key) p x := by
  unfold lookup
  constructor
  · intro ok
    split at ok
    · next budget => exact ⟨budget.1, walk_sound ok⟩
    · contradiction
  · rintro ⟨small, path⟩
    have size := path.size
    rw [nibbles_length] at size
    split
    · apply path.complete
      rw [nibbles_length]; omega
    · omega

theorem membership_excludes_absence {value : Raw}
    (present : lookup root key p = some (some value))
    (missing : lookup root key q = some none) (bind : Binds p q) : False := by
  cases lookup_unique present missing bind

/-- The digest of the empty trie: of the encoding of the empty string. -/
def emptyRoot : Nat := Osaka.keccak [0x80]

/-- **Under the root of the empty trie every key is absent**, by the one node `[0x80]`. -/
theorem empty_absent (small : key.length ≤ 32) : lookup emptyRoot key [[0x80]] = some none := by
  have budget : key.length ≤ 32 ∧ ([[0x80]] : List Raw).length ≤ 65 := ⟨small, by decide⟩
  have opened : load (.root emptyRoot) [[0x80]] = some ([0x80], []) := by simp [load, emptyRoot]
  have absent : inspect [0x80] (nibbles key) = some (.stop none) := by simp [inspect]
  unfold lookup
  rw [ite_eq_left budget]
  exact (Path.stop opened absent).complete (by rw [nibbles_length]; omega)

/-- A short extension for nibble 1 embeds a branch whose slot 2 embeds an
    empty-suffix leaf holding byte 42. Slot 3 is vacant. Neither opening
    requires a detached child. -/
private def inlineExample : Raw :=
  [0xd5, 0x11, 0xd3, 0x80, 0x80, 0xc2, 0x20, 42] ++ List.replicate 14 0x80

theorem embedded_value :
    walk 3 (.embedded inlineExample) [1, 2] [] = some (some [42]) := by decide

theorem embedded_absence :
    walk 3 (.embedded inlineExample) [1, 3] [] = some none := by decide

#assert_std_axioms empty_absent

end Dreggference.Finality.Trie

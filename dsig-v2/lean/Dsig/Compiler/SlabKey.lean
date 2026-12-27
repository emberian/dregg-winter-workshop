import Dsig.Compiler.SlabCall
import Dsig.Digest50
import Dsig.Prelude.CollisionIn
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dsig.Compiler.SlabKey` — which keys a node accepts for a statement

A proof system that fixes one circuit for every instance proves the worst case every time. Here
the circuit a proof is checked under (its *key*) may be the shortest one for the instance at
hand, and this module says when a node may take a proof under such a key as a proof of the
statement the protocol relies on.

* A `Key` is a circuit as data: the rows, and for each call the coprocessor's name, parameter
  bytes and ports. It is what `SlabCall.encode` writes and what a key's digest covers; what a
  coprocessor name enforces is the node's (`Rels`). `Circuit.key` forgets the relations a
  `SlabCall.Circuit` carries, and `key_sat` says nothing is lost when the node's relations are
  the circuit's.
* A `Statement` is a predicate on public words. `Key.proves R k` is the statement a proof under
  `k` establishes: some witness satisfies `k` with those public words. `Refines S' S` is "a proof
  of `S'` may be taken as a proof of `S`"; `Equivalent` is refinement both ways, so nothing `S`
  proves is lost either.

## The two ways a key comes to stand for a statement

**Recomputed** (`Canon`). The key is a function of public code: `key : Code → Option Key`, with
one theorem `sound` for every code. `Code` holds whatever the key may depend on, the shape of the
instance included (a block's call plan and the shapes of its storage paths, not only a
contract's bytes). The conditions a node needs before it runs such a function on data it did not
choose are properties of the function, not of a run:

* *total*: `key` is a Lean function, so it returns on every code, and returns `none` where it
  has no key to give;
* *canonical*: its one argument is the code; it takes no advice, no budget of time and no
  search state, so two nodes compute the same key;
* *bounded*: `Canon.Bounded limit` — every key it returns weighs at most `limit`
  (`Key.weight`: words, rows and their terms, call instances; this is what hashing the key, and
  a receiver evaluating its wiring, cost). `Canon.capped limit` makes any `Canon` bounded by
  returning `none` past the limit.

**Certified** (`Sim`, `simCheck`). A key from anywhere, a search included, with a certificate
that it refines the recomputed key. The certificate here is a simulation: for each word of the
recomputed key `K` the word of the offered key `K'` that holds it, and for each row and call
instance of `K` the place in `K'` where its image is. `simCheck_sound`: a checked certificate
turns every satisfying witness of `K'` into one of `K` for the same public words. The check is
one pass over `K`. It certifies merging words that are equal by construction (two computations
of one value from the same words), dropping words nothing reads, reordering, and adding rows.

## What a node records, and what a receipt says

`Stands R Hk S id k`: `k` has digest `id` and refines `S`, so any other key with digest `id`
collides with `k` under `Hk`. A registry is a list of `Entry` (a code and a key digest), and
`Registry.Sound C Hk reg keys` records that every entry in `reg` is justified by a key in the
finite list `keys` that stands for its code's specification.

`Evidence` is why a node adds an entry: it recomputed the key, or it checked a certificate
against the recomputed key (`Evidence.key` gives that key). `admits_stands`: either gives a key
that `Stands`. `Recomputed C Hk c id` is the proposition recomputation decides
(`admits_recomputed_iff`): `id` is the digest of `C.key c`. A proof that the recomputation was
done, checked by any verifier, has `Recomputed` as the conclusion of its soundness statement, and
`recomputed_stands` is then all a registry needs: no definition here changes.

A `Claim` is what a receipt says: a code, a key digest and public words. It has no field for
how the key came to stand for the code. `accepts_means`: if the registry is sound with admitted
keys `keys` and holds the claim's pair, and a key `k` with the claim's digest proves the claim's
public words, then the code's specification holds of those words, or two keys in `k :: keys`
collide under `Hk`. Adding an entry changes no other entry and no key's digest (`admit_keeps`):
a key's identity is its own digest, never a digest of the registry.

## Changing the code over time

A *floor* for a code is a statement `F` that every key standing for it must refine, whatever
version of the code is current. `Stands.weaken`: a key that stands for a specification refining
`F` stands for `F`. So a new version is admitted by exactly the evidence above, against a `Canon`
whose specification for the new code refines the floor (`upgrade_stands`), and the entries of
the old version stay as they are. `PanZk.Bushel.Meta` is the class object that holds a bushel's
floor digest and gates the change by authority; this module is what its certificate check is of
when the code is a slab circuit.

## A call between separately proved statements

A caller that does not execute its callee names the call as a `Record`: the callee's code and the
callee's public words (its input, what it returned, the state before and after). The caller's
proof binds a digest `Hr` of the record among its public words and uses the returned words as
advice. The callee's proof is made separately, under whatever key the registry holds for the
record's code: the key is chosen by data. `call_linked`: when the callee's claim is accepted and
its digest of (code, public words) is the one the caller bound, the callee's specification holds
of the very record the caller used, or two keys in `k :: keys` collide under `Hk`, or the two
compared records collide under `Hr`. Nothing has to cancel under a challenge, so the two proofs
share no randomness.

## A key known by its digest

A per-instance key is not registered before the instance exists, and a node that verifies many
children should not have to hold each child's key. `committed_child` and `committed_accepts`
state what a node establishes when it takes the one key-dependent value of a verification with
an opening of the key's digest; `Registry.Admits` is the registry invariant they use
(`admit_admits`), and `direct` is the reading in which the node holds the key. `planned_child` is
the case with no digest at all: the claim names the code and the node computes the value from it.

## A block of members, and a registry known by its root

One proof may cover many circuits (a block's templates), each run in lanes. `Canon.sum` and
`Canon.lanes` build the block's rewriting from its templates', and `planned_block` is what a node
establishes of every member when it computes each member's wiring value from the member's code. A receiver that keeps no registry keeps its
root (`Registry.root`): the root moves only by an entry being added, `follow_reaches` is what
following a list of proved moves establishes, and `root_accepts` what a claim shown under the
root then means.

## What stays outside

`Hk` (the digest of a key) and `R` (what each coprocessor name enforces) are parameters. That a
verified proof gives a satisfying witness of *some* key with the receipt's digest is the proof
system's statement, taken as the hypothesis `proved` of `accepts_means`.
-/

namespace Dsig.Compiler.SlabKey

open Dsig Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall

set_option autoImplicit false

abbrev Word := BitVec 64

/-- What each coprocessor name enforces on the input and output words of one instance. Who
supplies it: the node, as the soundness statements of the provers it runs under those names. -/
abbrev Rels := String → List UInt8 → List Word → List Word → Prop

/-! ## Keys -/

/-- A call block as the encoding carries it. -/
structure CallForm where
  tag : String
  params : List UInt8
  ins : Nat
  outs : Nat
  families : List Family
  deriving DecidableEq, Repr, Inhabited

/-- A circuit as data. -/
structure Key where
  base : SlabCircuit
  calls : List CallForm := []
  deriving DecidableEq, Repr, Inhabited

def CallForm.Sat (R : Rels) (b : CallForm) (w : Nat → Word) : Prop :=
  ∀ f ∈ b.families, ∀ r, r < f.count → R b.tag b.params ((f.inWords r).map w) ((f.outWords r).map w)

def Key.Sat (R : Rels) (k : Key) (pubIo : List Word) (w : Nat → Word) : Prop :=
  k.base.Sat pubIo w ∧ ∀ b ∈ k.calls, b.Sat R w

def CallBlock.form (b : CallBlock) : CallForm :=
  ⟨b.co.tag, b.co.params, b.co.ins, b.co.outs, b.families⟩

/-- The key of a circuit: its rows and the names of what it calls. -/
def Circuit.key (c : Circuit) : Key := ⟨c.base, c.calls.map CallBlock.form⟩

/-- The node's relations are the ones the circuit was written against. -/
def Agrees (R : Rels) (c : Circuit) : Prop :=
  ∀ b ∈ c.calls, ∀ i o, R b.co.tag b.co.params i o ↔ b.co.Rel i o

theorem key_sat (R : Rels) (c : Circuit) (hR : Agrees R c) (pubIo : List Word) (w : Nat → Word) :
    (Circuit.key c).Sat R pubIo w ↔ c.Sat pubIo w := by
  unfold Key.Sat Circuit.Sat Circuit.key
  refine and_congr Iff.rfl ⟨fun h b hb f hf r hr => ?_, fun h b' hb' f hf r hr => ?_⟩
  · exact (hR b hb _ _).1 (h _ (List.mem_map_of_mem hb) f hf r hr)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact (hR b hb _ _).2 (h b hb f hf r hr)

/-- What a key costs to hash and to evaluate: its words, its rows with their terms, and its call
instances. -/
def Key.weight (k : Key) : Nat :=
  k.base.numWords +
    (k.base.allAndRows.map fun r => 1 + r.a.terms.length + r.b.terms.length + r.c.terms.length).sum +
    (k.base.mulRows.map fun r =>
      1 + r.lhs.terms.length + r.rhs.terms.length + r.lo.terms.length + r.hi.terms.length).sum +
    k.base.allShoutReads.length +
    (k.calls.map fun b => (b.families.map fun f => f.count * (b.ins + b.outs)).sum).sum

/-! ## Statements -/

/-- What public words are claimed to satisfy. -/
abbrev Statement := List Word → Prop

/-- The statement a proof under `k` establishes. -/
def Key.proves (R : Rels) (k : Key) : Statement := fun pubIo => ∃ w, k.Sat R pubIo w

/-- A proof of `S'` may be taken as a proof of `S`. -/
def Refines (S' S : Statement) : Prop := ∀ pubIo, S' pubIo → S pubIo

/-- Refinement both ways: the two statements hold of the same public words. -/
def Equivalent (S' S : Statement) : Prop := ∀ pubIo, S' pubIo ↔ S pubIo

theorem Refines.rfl (S : Statement) : Refines S S := fun _ h => h

theorem Refines.trans {S₁ S₂ S₃ : Statement} (h₁ : Refines S₁ S₂) (h₂ : Refines S₂ S₃) :
    Refines S₁ S₃ := fun p h => h₂ p (h₁ p h)

theorem equivalent_iff (S' S : Statement) : Equivalent S' S ↔ Refines S' S ∧ Refines S S' :=
  ⟨fun h => ⟨fun p => (h p).1, fun p => (h p).2⟩, fun h p => ⟨h.1 p, h.2 p⟩⟩

/-- A circuit's front-end theorem is a refinement by its key. -/
theorem refines_of_circuit (R : Rels) (c : Circuit) (hR : Agrees R c) (S : Statement)
    (h : ∀ pubIo w, c.Sat pubIo w → S pubIo) : Refines ((Circuit.key c).proves R) S :=
  fun p ⟨w, hw⟩ => h p w ((key_sat R c hR p w).1 hw)

/-! ## Recomputed keys -/

/-- A rewriting every node recomputes: for each code the statement the protocol relies on, the
key that proves it, and the theorem that it does. Who discharges `sound`: the front end that
defines `key`, once, for every code. -/
structure Canon (R : Rels) (Code : Type) where
  spec : Code → Statement
  key : Code → Option Key
  sound : ∀ c k, key c = some k → Refines (k.proves R) (spec c)

/-- Every key the rewriting returns weighs at most `limit`. -/
def Canon.Bounded {R : Rels} {Code : Type} (C : Canon R Code) (limit : Nat) : Prop :=
  ∀ c k, C.key c = some k → k.weight ≤ limit

/-- The rewriting that gives no key past `limit`. -/
def Canon.capped {R : Rels} {Code : Type} (C : Canon R Code) (limit : Nat) : Canon R Code where
  spec := C.spec
  key := fun c => (C.key c).filter fun k => decide (k.weight ≤ limit)
  sound := by
    intro c k h
    obtain ⟨hk, _⟩ := Option.filter_eq_some_iff.1 h
    exact C.sound c k hk

theorem Canon.capped_bounded {R : Rels} {Code : Type} (C : Canon R Code) (limit : Nat) :
    (C.capped limit).Bounded limit := by
  intro c k h
  obtain ⟨_, hw⟩ := Option.filter_eq_some_iff.1 h
  exact of_decide_eq_true hw

/-! ## Certified keys: a simulation -/

/-- One call instance: name, parameter bytes, input words, output words. -/
abbrev Inst := String × List UInt8 × List Nat × List Nat

/-- The call instances of a key, in order. -/
def Key.instances (k : Key) : List Inst :=
  k.calls.flatMap fun b => b.families.flatMap fun f =>
    (List.range f.count).map fun r => (b.tag, b.params, f.inWords r, f.outWords r)

theorem calls_sat_iff (R : Rels) (k : Key) (w : Nat → Word) :
    (∀ b ∈ k.calls, b.Sat R w) ↔ ∀ t ∈ k.instances, R t.1 t.2.1 (t.2.2.1.map w) (t.2.2.2.map w) := by
  unfold Key.instances CallForm.Sat
  constructor
  · intro h t ht
    obtain ⟨b, hb, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨f, hf, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
    exact h b hb f hf r (List.mem_range.1 hr)
  · intro h b hb f hf r hr
    exact h (b.tag, b.params, f.inWords r, f.outWords r)
      (List.mem_flatMap.2 ⟨b, hb, List.mem_flatMap.2 ⟨f, hf,
        List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩⟩)

/-- A simulation certificate from a key `K'` to a key `K`. -/
structure Sim where
  /-- For each word of `K`, the word of `K'` that holds it. -/
  word : Array Nat
  /-- For each AND row of `K`, the index in `K'` of that row on `K'`'s words. -/
  row : Array Nat
  /-- The same for multiplication rows. -/
  mul : Array Nat
  /-- For each call instance of `K` in order: block, family and instance of `K'`. -/
  call : Array (Nat × Nat × Nat)

/-- The instance of `K'` at a certificate's `(block, family, instance)`. -/
def instAt (k : Key) (t : Nat × Nat × Nat) : Option Inst :=
  match k.calls[t.1]? with
  | none => none
  | some b =>
    match b.families[t.2.1]? with
    | none => none
    | some f => if t.2.2 < f.count then some (b.tag, b.params, f.inWords t.2.2, f.outWords t.2.2) else none

theorem instAt_mem {k : Key} {t : Nat × Nat × Nat} {i : Inst} (h : instAt k t = some i) :
    i ∈ k.instances := by
  unfold instAt at h
  split at h
  · cases h
  · next b hb =>
    split at h
    · cases h
    · next f hf =>
      split at h
      · next hr =>
        cases h
        exact List.mem_flatMap.2 ⟨b, List.mem_of_getElem? hb, List.mem_flatMap.2 ⟨f,
          List.mem_of_getElem? hf, List.mem_map.2 ⟨_, List.mem_range.2 hr, rfl⟩⟩⟩
      · cases h

def renInst (σ : Nat → Nat) (t : Inst) : Inst := (t.1, t.2.1, t.2.2.1.map σ, t.2.2.2.map σ)

/-- Each `x` paired with its place `y`, checked by `p`. -/
def placed {α β : Type} (p : α → β → Bool) (xs : List α) (ys : Array β) : Bool :=
  ys.size == xs.length && (xs.zip ys.toList).all fun t => p t.1 t.2

theorem all_zip {α β : Type} (p : α → β → Bool) : ∀ (xs : List α) (ys : List β),
    ys.length = xs.length → (xs.zip ys).all (fun t => p t.1 t.2) = true → ∀ x ∈ xs, ∃ y, p x y = true
  | [], _, _, _ => fun _ hx => by cases hx
  | _ :: _, [], hl, _ => by simp at hl
  | x :: xs, y :: ys, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨y, h.1⟩
    · exact all_zip p xs ys (by simpa using hl) h.2 a ha

theorem placed_spec {α β : Type} {p : α → β → Bool} {xs : List α} {ys : Array β}
    (h : placed p xs ys = true) : ∀ x ∈ xs, ∃ y, p x y = true := by
  unfold placed at h
  obtain ⟨hl, ha⟩ := Bool.and_eq_true_iff.1 h
  exact all_zip p xs ys.toList (by simpa using hl) ha

/-- The check of a simulation certificate `s` from `K'` to `K`: `K` is rows and calls only; its
public words are `K'`'s under the word map; each of its rows and call instances, on `K'`'s
words, is where the certificate says it is. -/
def simCheck (K' K : Key) (s : Sim) : Bool :=
  let σ : Nat → Nat := fun i => s.word.getD i 0
  let rows' := K'.base.andRows.toArray
  let muls' := K'.base.mulRows.toArray
  K.base.shoutTables.isEmpty && K.base.shoutReads.isEmpty && K.base.blocks.isEmpty &&
    K'.base.pubIoWords == K.base.pubIoWords.map σ &&
    placed (fun r i => rows'[i]? == some (renRow σ r)) K.base.andRows s.row &&
    placed (fun r i => muls'[i]? == some (renMul σ r)) K.base.mulRows s.mul &&
    placed (fun t i => instAt K' i == some (renInst σ t)) K.instances s.call

theorem pub_ren (pub' pub : List Nat) (σ : Nat → Nat) (h : pub' = pub.map σ) (p : List Word)
    (w : Nat → Word)
    (hp : ∀ (k : Nat) (hk : k < p.length) (hkw : k < pub'.length), w (pub'[k]'hkw) = p[k]'hk) :
    ∀ (k : Nat) (hk : k < p.length) (hkw : k < pub.length), w (σ (pub[k]'hkw)) = p[k]'hk := by
  subst h
  intro k hk hkw
  have := hp k hk (by simpa using hkw)
  simpa using this

/-- **A checked simulation is a refinement.** Every satisfying witness `w` of `K'` gives the
satisfying witness `fun i => w (σ i)` of `K` for the same public words, whatever the node's
coprocessor relations are. -/
theorem simCheck_sound (R : Rels) (K' K : Key) (s : Sim) (h : simCheck K' K s = true) :
    Refines (K'.proves R) (K.proves R) := by
  unfold simCheck at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨htab, hrd⟩, hblk⟩, hpub⟩, hrow⟩, hmul⟩, hcall⟩ := h
  intro p ⟨w, ⟨hlen, hpubw, hand, hmulw, _⟩, hcalls⟩
  refine ⟨fun i => w (s.word.getD i 0), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hlen, hpub, List.length_map]
  · exact pub_ren _ _ _ hpub p w hpubw
  · intro r hr
    have hr' : r ∈ K.base.andRows := by simpa [SlabCircuit.allAndRows, hblk] using hr
    obtain ⟨i, hi⟩ := placed_spec hrow r hr'
    have hmem : renRow (fun i => s.word.getD i 0) r ∈ K'.base.andRows :=
      List.mem_of_getElem? (by simpa using hi)
    exact (renRow_sat _ r w).1 (hand _ (List.mem_append_right _ hmem))
  · intro r hr
    obtain ⟨i, hi⟩ := placed_spec hmul r hr
    have hmem : renMul (fun i => s.word.getD i 0) r ∈ K'.base.mulRows :=
      List.mem_of_getElem? (by simpa using hi)
    exact (renMul_sat _ r w).1 (hmulw _ hmem)
  · intro rd hrd'
    have : rd ∈ K.base.shoutReads := by simpa [SlabCircuit.allShoutReads, hblk] using hrd'
    rw [hrd] at this
    cases this
  · refine (calls_sat_iff R K _).2 fun t ht => ?_
    obtain ⟨i, hi⟩ := placed_spec hcall t ht
    have := (calls_sat_iff R K' w).1 hcalls _ (instAt_mem (by simpa using hi))
    simpa [renInst, List.map_map, Function.comp_def] using this

/-! ## What a node records -/

/-- `k` has digest `id` and refines `S`: any other key with digest `id` collides with `k` under
`Hk`. -/
def Stands (R : Rels) (Hk : Key → Digest50) (S : Statement) (id : Digest50) (k : Key) : Prop :=
  Hk k = id ∧ Refines (k.proves R) S

theorem stands_of_key {R : Rels} {Hk : Key → Digest50} {S : Statement} {k : Key}
    (h : Refines (k.proves R) S) : Stands R Hk S (Hk k) k := ⟨rfl, h⟩

/-- A key that stands for a statement stands for every statement it refines. -/
theorem Stands.weaken {R : Rels} {Hk : Key → Digest50} {S F : Statement} {id : Digest50} {k : Key}
    (h : Stands R Hk S id k) (hF : Refines S F) : Stands R Hk F id k :=
  ⟨h.1, h.2.trans hF⟩

/-- Any key `k` with digest `id` refines `S`, or `k` and `k₀` collide under `Hk`. -/
theorem Stands.refines_or_collision {R : Rels} {Hk : Key → Digest50} {S : Statement}
    {id : Digest50} {k₀ k : Key} (h : Stands R Hk S id k₀) (hk : Hk k = id) :
    CollisionIn Hk [k, k₀] ∨ Refines (k.proves R) S := by
  by_cases e : k = k₀
  · exact .inr (e ▸ h.2)
  · exact .inl (CollisionIn.intro (by simp) (by simp) e (hk.trans h.1.symm))

/-- `id` is the digest of the key the rewriting gives `c`. Recomputation decides this; a proof of
the recomputation has it as the conclusion of its soundness statement. -/
def Recomputed {R : Rels} {Code : Type} (C : Canon R Code) (Hk : Key → Digest50) (c : Code)
    (id : Digest50) : Prop :=
  ∃ k, C.key c = some k ∧ Hk k = id

theorem recomputed_stands {R : Rels} {Code : Type} {C : Canon R Code} {Hk : Key → Digest50}
    {c : Code} {id : Digest50} (h : Recomputed C Hk c id) :
    ∃ k, C.key c = some k ∧ Stands R Hk (C.spec c) id k := by
  obtain ⟨k, hk, hid⟩ := h
  exact ⟨k, hk, hid, C.sound c k hk⟩

/-- Why a node adds an entry. -/
inductive Evidence where
  /-- The node ran the rewriting on the code and hashed the key. -/
  | recomputed
  /-- The node was given a key and a simulation to the key it recomputed. -/
  | certified (key : Key) (sim : Sim)

/-- The key an admission evidence certifies. -/
def Evidence.key {R : Rels} {Code : Type} (C : Canon R Code) (c : Code) : Evidence → Option Key
  | .recomputed => C.key c
  | .certified k' _ => some k'

/-- The node's check of an entry `(c, id)` on its evidence. -/
def admits {R : Rels} {Code : Type} (C : Canon R Code) (Hk : Key → Digest50) (c : Code)
    (id : Digest50) : Evidence → Bool
  | .recomputed =>
    match C.key c with
    | some k => Hk k == id
    | none => false
  | .certified k' s =>
    match C.key c with
    | some k => Hk k' == id && simCheck k' k s
    | none => false

theorem admits_recomputed_iff {R : Rels} {Code : Type} (C : Canon R Code) (Hk : Key → Digest50)
    (c : Code) (id : Digest50) : admits C Hk c id .recomputed = true ↔ Recomputed C Hk c id := by
  unfold admits Recomputed
  cases C.key c <;> simp

/-- **Either evidence gives the admitted key that stands.** -/
theorem admits_stands {R : Rels} {Code : Type} {C : Canon R Code} {Hk : Key → Digest50} {c : Code}
    {id : Digest50} {ev : Evidence} (h : admits C Hk c id ev = true) :
    ∃ k, ev.key C c = some k ∧ Stands R Hk (C.spec c) id k := by
  cases ev with
  | recomputed => exact recomputed_stands ((admits_recomputed_iff C Hk c id).1 h)
  | certified k' s =>
    simp only [admits] at h
    cases hk : C.key c with
    | none => simp [hk] at h
    | some k =>
      simp only [hk, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨k', rfl, h.1, (simCheck_sound R k' k s h.2).trans (C.sound c k hk)⟩

/-! ## Strided routing

An incidence matrix needs one occurrence per addressed pair. A weighted sum can
instead intentionally count repetitions. Only the former requires this check.
It is local to a progression, so disjointness between runs is a separate question. -/

/-- The two coordinates can have different widths, as in a stream and a word table. -/
structure Progression where
  rowBits : Nat
  colBits : Nat
  off : Nat
  base : Nat
  count : Nat
  s1 : Nat
  s2 : Nat

namespace Progression

def cell (p : Progression) (t : Nat) : Nat × Nat :=
  ((p.off + t * p.s1) % 2 ^ p.rowBits, (p.base + t * p.s2) % 2 ^ p.colBits)

private def period (k s : Nat) : Nat := 2 ^ k / Nat.gcd (2 ^ k) s

/-- The first simultaneous return, including a constant coordinate (period one). -/
def pairPeriod (p : Progression) : Nat :=
  Nat.lcm (period p.rowBits p.s1) (period p.colBits p.s2)

/-- No enumeration of lanes. A run of exactly one period still fits. -/
def check (p : Progression) : Bool := decide (p.count ≤ p.pairPeriod)

private theorem coord_eq (k a s i d : Nat) :
    (a + i * s) % 2 ^ k = (a + (i + d) * s) % 2 ^ k ↔ period k s ∣ d := by
  rw [period, Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _)
    (Nat.gcd_pos_of_pos_left _ (Nat.two_pow_pos k)), Nat.dvd_gcd_mul_iff_dvd_mul,
    Nat.mul_comm s d, Nat.add_mul, ← Nat.add_assoc]
  constructor
  · intro h
    obtain ⟨u, v, e⟩ := Nat.mod_eq_mod_iff.mp h
    rw [Nat.add_assoc _ (d * s), Nat.add_left_cancel_iff] at e
    apply (Nat.dvd_add_left (Nat.dvd_mul_left (2 ^ k) v)).mp
    rw [← e]
    exact Nat.dvd_mul_left _ _
  · rintro ⟨u, hu⟩
    rw [hu, Nat.add_mul_mod_self_left]

theorem cell_eq_iff (p : Progression) (i d : Nat) :
    p.cell i = p.cell (i + d) ↔ p.pairPeriod ∣ d := by
  rw [cell, cell, Prod.mk.injEq, coord_eq, coord_eq, pairPeriod, Nat.lcm_dvd_iff]

/-- Exact admission, even when one coordinate wraps many times or has width zero. -/
theorem check_iff (p : Progression) :
    p.check = true ↔ ∀ i < p.count, ∀ j < p.count, p.cell i = p.cell j → i = j := by
  rw [check, decide_eq_true_eq]
  constructor
  · intro bound i hi j hj eq
    have ordered (a b : Nat) (lt : a < b) (hb : b < p.count) (e : p.cell a = p.cell b) :
        False := by
      have dvd := (p.cell_eq_iff a (b - a)).mp (by rwa [Nat.add_sub_of_le (Nat.le_of_lt lt)])
      have := Nat.le_of_dvd (by omega : 0 < b - a) dvd
      omega
    rcases Nat.lt_trichotomy i j with lt | same | gt
    · exact (ordered i j lt hj eq).elim
    · exact same
    · exact (ordered j i gt hi eq.symm).elim
  · intro inj
    have pos : 0 < p.pairPeriod := Nat.lcm_pos
      (Nat.div_gcd_pos_of_pos_left _ (Nat.two_pow_pos _))
      (Nat.div_gcd_pos_of_pos_left _ (Nat.two_pow_pos _))
    apply Nat.le_of_not_gt
    intro h
    have eq := (p.cell_eq_iff 0 p.pairPeriod).mpr (Nat.dvd_refl _)
    rw [Nat.zero_add] at eq
    exact (Nat.ne_of_lt pos) (inj 0 (by omega) _ h eq)

private theorem mod_eq_of_bits {x y k : Nat}
    (h : (fun i : Fin k => x.testBit i.val) = (fun i : Fin k => y.testBit i.val)) :
    x % 2 ^ k = y % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · simpa [Nat.testBit_mod_two_pow, hi] using congrFun h ⟨i, hi⟩
  · simp [Nat.testBit_mod_two_pow, hi]

/-- The low-bit premise of Virtual Spartan's equality-mode progression matrix.
In monomial mode these are distinct basis indices, not necessarily disjoint supports. -/
theorem distinct_bits (p : Progression) (h : p.check = true) (i j : Fin p.count)
    (e : ((fun b : Fin p.rowBits => (p.off + i.val * p.s1).testBit b.val),
          (fun b : Fin p.colBits => (p.base + i.val * p.s2).testBit b.val)) =
         ((fun b : Fin p.rowBits => (p.off + j.val * p.s1).testBit b.val),
          (fun b : Fin p.colBits => (p.base + j.val * p.s2).testBit b.val))) : i = j := by
  rw [Prod.mk.injEq] at e
  exact Fin.ext ((p.check_iff.mp h) _ i.isLt _ j.isLt
    (Prod.ext (mod_eq_of_bits e.1) (mod_eq_of_bits e.2)))

/-- Aurora's two-bit root fixture wraps the offsets and still gives three distinct pairs. -/
theorem root_example : (Progression.mk 2 2 7 2 3 3 5).check = true := by decide

/-- Both strides are nonzero and the count fits the cube. The fifth edge repeats the first. -/
#tooth joint_wrap :
    let p := Progression.mk 3 3 53 31 5 2 4
    p.cell 0 = p.cell 4 ∧ p.check = false ∧ { p with count := 4 }.check = true := by decide

end Progression

/-- The receiver derives the runs from the actual key under consideration, including
when a simulation supplies a different key. Ordinary key admission is unchanged. -/
def admitsStrided {R : Rels} {Code : Type} (C : Canon R Code) (Hk : Key → Digest50)
    (runs : Key → List Progression) (c : Code) (id : Digest50) (ev : Evidence) : Bool :=
  admits C Hk c id ev && (ev.key C c).any fun k => (runs k).all Progression.check

theorem admitsStrided_stands {R : Rels} {Code : Type} {C : Canon R Code} {Hk : Key → Digest50}
    {runs : Key → List Progression} {c : Code} {id : Digest50} {ev : Evidence}
    (h : admitsStrided C Hk runs c id ev = true) :
    ∃ k, ev.key C c = some k ∧ Stands R Hk (C.spec c) id k ∧
      ∀ p ∈ runs k, ∀ i < p.count, ∀ j < p.count, p.cell i = p.cell j → i = j := by
  rw [admitsStrided, Bool.and_eq_true] at h
  obtain ⟨admitted, checked⟩ := h
  obtain ⟨k, hk, hs⟩ := admits_stands admitted
  rw [hk, Option.any_some, List.all_eq_true] at checked
  exact ⟨k, hk, hs, fun p hp => p.check_iff.mp (checked p hp)⟩

/-- A code and the digest of a key accepted for it. -/
structure Entry (Code : Type) where
  code : Code
  id : Digest50

abbrev Registry (Code : Type) := List (Entry Code)

/-- Every entry in `reg` is justified by an admitted key in the finite list `keys` that stands for
its code's specification. -/
def Registry.Sound {R : Rels} {Code : Type} (C : Canon R Code) (Hk : Key → Digest50)
    (reg : Registry Code) (keys : List Key) : Prop :=
  ∀ e ∈ reg, ∃ k ∈ keys, Stands R Hk (C.spec e.code) e.id k

/-- Add `(c, id)` when its evidence checks. -/
def Registry.admit {R : Rels} {Code : Type} (C : Canon R Code) (Hk : Key → Digest50)
    (reg : Registry Code) (c : Code) (id : Digest50) (ev : Evidence) : Option (Registry Code) :=
  if admits C Hk c id ev then some (⟨c, id⟩ :: reg) else none

/-- For a routing registry the receiver must supply the same run schedule it
evaluates. Only runs in this schedule are checked, each separately. -/
def Registry.admitStrided {R : Rels} {Code : Type} (C : Canon R Code) (Hk : Key → Digest50)
    (runs : Key → List Progression) (reg : Registry Code) (c : Code) (id : Digest50)
    (ev : Evidence) : Option (Registry Code) :=
  if admitsStrided C Hk runs c id ev then some (⟨c, id⟩ :: reg) else none

theorem admitStrided_iff {R : Rels} {Code : Type} {C : Canon R Code} {Hk : Key → Digest50}
    {runs : Key → List Progression} {reg reg' : Registry Code} {c : Code}
    {id : Digest50} {ev : Evidence} :
    Registry.admitStrided C Hk runs reg c id ev = some reg' ↔
      Registry.admit C Hk reg c id ev = some reg' ∧
      ∀ k, ev.key C c = some k → ∀ p ∈ runs k, ∀ i < p.count, ∀ j < p.count,
        p.cell i = p.cell j → i = j := by
  by_cases ha : admits C Hk c id ev = true
  · obtain ⟨k, hk, _⟩ := admits_stands ha
    simp [Registry.admitStrided, Registry.admit, admitsStrided, ha, hk,
      List.all_eq_true, Progression.check_iff, and_comm]
  · simp [Registry.admitStrided, Registry.admit, admitsStrided, ha]

theorem admit_sound {R : Rels} {Code : Type} {C : Canon R Code} {Hk : Key → Digest50}
    {reg reg' : Registry Code} {keys : List Key} {c : Code} {id : Digest50} {ev : Evidence}
    (hreg : Registry.Sound C Hk reg keys) (h : Registry.admit C Hk reg c id ev = some reg') :
    Registry.Sound C Hk reg' ((ev.key C c).toList ++ keys) := by
  unfold Registry.admit at h
  split at h
  · next ha =>
    cases h
    obtain ⟨k₀, hk₀, hst⟩ := admits_stands ha
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨k₀, List.mem_append_left _ (by simp [hk₀]), hst⟩
    · obtain ⟨k, hk, hsk⟩ := hreg e he
      exact ⟨k, List.mem_append_right _ hk, hsk⟩
  · cases h

/-- Admission adds one entry and changes none. -/
theorem admit_keeps {R : Rels} {Code : Type} {C : Canon R Code} {Hk : Key → Digest50}
    {reg reg' : Registry Code} {c : Code} {id : Digest50} {ev : Evidence}
    (h : Registry.admit C Hk reg c id ev = some reg') : reg' = ⟨c, id⟩ :: reg := by
  unfold Registry.admit at h
  split at h
  · cases h; rfl
  · cases h

/-- What a receipt says: the code, the digest of the key its proof is under, the public words. -/
structure Claim (Code : Type) where
  code : Code
  key : Digest50
  pubIo : List Word

/-- The registry holds the claim's code with the claim's key. -/
def Registry.accepts {Code : Type} [DecidableEq Code] (reg : Registry Code) (cl : Claim Code) : Bool :=
  reg.any fun e => decide (e.code = cl.code) && e.id == cl.key

/-- **An accepted claim means the code's specification.** Who discharges the hypotheses:
`hreg` is the invariant `admit_sound` keeps from the empty registry; `hacc` is the node's
lookup; `hk` and `hproves` are the proof system's soundness for the receipt's proof (a verified
proof under the key digest `cl.key` gives a satisfying witness of a key `k` with that digest).
Otherwise `k` collides with one of the registry's admitted keys `keys` under `Hk`. -/
theorem accepts_means {R : Rels} {Code : Type} [DecidableEq Code] {C : Canon R Code}
    {Hk : Key → Digest50} {reg : Registry Code} {keys : List Key} {cl : Claim Code}
    (hreg : Registry.Sound C Hk reg keys) (hacc : reg.accepts cl = true)
    {k : Key} (hk : Hk k = cl.key) (hproves : k.proves R cl.pubIo) :
    CollisionIn Hk (k :: keys) ∨ C.spec cl.code cl.pubIo := by
  unfold Registry.accepts at hacc
  obtain ⟨e, he, hm⟩ := List.any_eq_true.1 hacc
  obtain ⟨hc, hid⟩ := Bool.and_eq_true_iff.1 hm
  have hc : e.code = cl.code := of_decide_eq_true hc
  have hid : e.id = cl.key := by simpa using hid
  obtain ⟨k₀, hk₀, hst⟩ := hreg e he
  rcases hst.refines_or_collision (hk.trans hid.symm) with hcol | href
  · refine .inl (hcol.mono fun x hx => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ hk₀
  · exact .inr (hc ▸ href cl.pubIo hproves)

/-! ## A floor -/

/-- **A new version of the code is admitted by the same evidence.** `F` is the floor: a
statement every key standing for the code must refine. If the rewriting `C'` of the new version
keeps its specification within the floor (`hF`, a theorem about `C'`, proved once), an entry its
evidence admits gives an admitted key that stands for the floor. -/
theorem upgrade_stands {R : Rels} {Code : Type} {C' : Canon R Code} {Hk : Key → Digest50}
    {F : Statement} {c : Code} {id : Digest50} {ev : Evidence}
    (hF : Refines (C'.spec c) F) (h : admits C' Hk c id ev = true) :
    ∃ k, ev.key C' c = some k ∧ Stands R Hk F id k := by
  obtain ⟨k, hk, hs⟩ := admits_stands h
  exact ⟨k, hk, hs.weaken hF⟩


/-! ## A call between separately proved statements -/

/-- What a caller names of a call it did not execute: the callee's code and the callee's public
words. -/
structure Record (Code : Type) where
  code : Code
  pubIo : List Word

/-- **The record a caller bound is the statement the callee proved.** `rec` is the record the
caller's rows hashed into its public words; `hlink` is the receiver's (or a join's) comparison
of that digest with the digest of the callee claim's code and public words. Who discharges the
rest: as in `accepts_means`, for the callee's claim. Otherwise `k` collides with an admitted key
in `keys` under `Hk`, or the two records collide under `Hr`. -/
theorem call_linked {R : Rels} {Code : Type} [DecidableEq Code] {C : Canon R Code}
    {Hk : Key → Digest50} {Hr : Record Code → Digest50}
    {reg : Registry Code} {keys : List Key}
    (hreg : Registry.Sound C Hk reg keys) (callee : Claim Code) (hacc : reg.accepts callee = true)
    {k : Key} (hk : Hk k = callee.key) (hproves : k.proves R callee.pubIo)
    (rec : Record Code) (hlink : Hr rec = Hr ⟨callee.code, callee.pubIo⟩) :
    CollisionIn Hk (k :: keys) ∨ CollisionIn Hr [rec, ⟨callee.code, callee.pubIo⟩] ∨
      C.spec rec.code rec.pubIo := by
  rcases accepts_means hreg hacc hk hproves with hcol | hspec
  · exact .inl hcol
  · by_cases he : rec = ⟨callee.code, callee.pubIo⟩
    · exact .inr (.inr (he ▸ hspec))
    · exact .inr (.inl (CollisionIn.intro (by simp) (by simp) he hlink))

/-! ## A child proved under a key the node does not hold

A verifier reads a key in one place: the value of the key's wiring map at a point its coins fix.
`wiring k x` is that value, `point pub π` the point a proof fixes, and `check pub π v` the rest of
the verification given the value. A node that holds the key computes the value. A node that holds
only the key's digest takes the value with evidence `opened id x v o` that the key of that digest
has it.

`committed_child`: if the registry admitted `id` for a statement (`Admitted`: some key of that
digest refines it, which either evidence of `admits` gives: `admits_admitted`), the child's
verification accepts with value `v`, and `v` is opened from `id` at the proof's point, then the
statement holds of the child's public words, or the event `Bad` occurred. No collision
resistance of `Hk` is used: the opening binds the value to the admitted key itself.

Three ways a node comes by the value, one definition of acceptance:

* the node holds the key (`direct`): the evidence is the key, and the check is that it has the
  digest and the value. This is what a receiver does today (`dsig_slab::slab_circuit` builds the
  plan from the circuit; the cycle's final receiver evaluates each registered key's maps once);
  its cost is the key's weight per child. `direct_binding` discharges `binding` for it up to a
  collision of `Hk`.
* the key is named by its code (`planned_child`): the claim carries the code, no digest and no
  registry entry, and the node computes the value from the code with a function `weight` that
  agrees with the wiring of `C.key`. `expand` is the `weight` that materialises the key and
  evaluates it; a `weight` that evaluates each family of repeated template instances in closed
  form costs time in the size of the code, not of the key. This is the reading for a key whose
  structure varies with the instance (a Solana bank's: the code is a few numbers per account
  change, the key megabytes), because there the code is the whole of what varies.
* the digest is a commitment and the evidence an opening at the point (`committed_child` with
  `binding` the commitment's evaluation binding). An evaluator that reads a key's words as loop
  bounds and indices (`PanZk.Zkvm.KeyWeight`, the compiled `Dsig.Verifier.WordRowsC`) cannot run
  on committed values. What can be committed is the key's entry list: the word-row value is the
  multilinear extension of the sparse matrix of `Key.wordEntries`
  (`Dsig.Verifier.WordRowsSpec.WordSys.weight_eq_mle`), so a commitment to the entries' columns
  (row, side, word, shift) determines it, and the evidence is a sum over the entries whose three
  factors are read at the committed indices, ending in one opening. Only the entry count and the
  variable counts stay public. Measured on a 64,202-entry key
  (`dsig-slab/tests/key_table_cost.rs`): the table's own opening is 194 KB; several hundred keys
  in ONE commitment open with one claim in 0.5 MB, but as separate commitments cost 97.5 KB
  each; and reading the three factors with the lookup the crate has costs thirty times the proof
  the key is for. So this reading waits on a lookup into tables the verifier evaluates, at about
  the cost of one sum-check term per read.

Who discharges the hypotheses: `sound` is the proof system's soundness with the key entering as
this one value (for slab circuits, the verifier of `dsig_slab::slab_circuit`; for cycle nodes,
`PanZk.Zkvm.CycleSound`, where the value is the claim a line fold carries); `binding` as above;
`Bad` is the union of their failure events. -/

/-- Some key with digest `id` refines `S`. -/
def Admitted (R : Rels) (Hk : Key → Digest50) (S : Statement) (id : Digest50) : Prop :=
  ∃ k, Hk k = id ∧ Refines (k.proves R) S

/-- **Either evidence gives a key of the entry's digest that refines the specification.** -/
theorem admits_admitted {R : Rels} {Code : Type} {C : Canon R Code} {Hk : Key → Digest50} {c : Code}
    {id : Digest50} {ev : Evidence} (h : admits C Hk c id ev = true) :
    Admitted R Hk (C.spec c) id := by
  cases ev with
  | recomputed =>
    obtain ⟨k, hk, hid⟩ := (admits_recomputed_iff C Hk c id).1 h
    exact ⟨k, hid, C.sound c k hk⟩
  | certified k' s =>
    simp only [admits] at h
    cases hk : C.key c with
    | none => simp [hk] at h
    | some k =>
      simp only [hk, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨k', h.1, (simCheck_sound R k' k s h.2).trans (C.sound c k hk)⟩

/-- Every entry has a key of its digest that refines its code's specification. -/
def Registry.Admits {R : Rels} {Code : Type} (C : Canon R Code) (Hk : Key → Digest50)
    (reg : Registry Code) : Prop :=
  ∀ e ∈ reg, Admitted R Hk (C.spec e.code) e.id

theorem admit_admits {R : Rels} {Code : Type} {C : Canon R Code} {Hk : Key → Digest50}
    {reg reg' : Registry Code} {c : Code} {id : Digest50} {ev : Evidence}
    (hreg : Registry.Admits C Hk reg) (h : Registry.admit C Hk reg c id ev = some reg') :
    Registry.Admits C Hk reg' := by
  unfold Registry.admit at h
  split at h
  · next ha =>
    cases h
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact admits_admitted ha
    · exact hreg e he
  · cases h

/-- **What a node establishes of a child whose key it knows by digest.** -/
theorem committed_child {R : Rels} {Hk : Key → Digest50} {Proof Pt Val Opening : Type} {Bad : Prop}
    {wiring : Key → Pt → Val} {point : List Word → Proof → Pt}
    {check : List Word → Proof → Val → Prop} {opened : Digest50 → Pt → Val → Opening → Prop}
    (sound : ∀ k pub π, check pub π (wiring k (point pub π)) → Bad ∨ k.proves R pub)
    (binding : ∀ k x v o, opened (Hk k) x v o → Bad ∨ wiring k x = v)
    {S : Statement} {id : Digest50} (hadm : Admitted R Hk S id)
    {pub : List Word} {π : Proof} {v : Val} {o : Opening}
    (hcheck : check pub π v) (hopen : opened id (point pub π) v o) : Bad ∨ S pub := by
  obtain ⟨k, hk, href⟩ := hadm
  rcases binding k _ v o (hk ▸ hopen) with bad | e
  · exact .inl bad
  · exact (sound k pub π (e ▸ hcheck)).imp (fun b => b) (href pub)

/-- **An accepted claim under a key known by digest means the code's specification.** Who
discharges the hypotheses: `hreg` is the invariant `admit_admits` keeps from the empty registry;
`hacc` the node's lookup; `hcheck` and `hopen` the node's two checks; `sound` and `binding` as in
the section's text. -/
theorem committed_accepts {R : Rels} {Code : Type} [DecidableEq Code] {C : Canon R Code}
    {Hk : Key → Digest50} {Proof Pt Val Opening : Type} {Bad : Prop}
    {wiring : Key → Pt → Val} {point : List Word → Proof → Pt}
    {check : List Word → Proof → Val → Prop} {opened : Digest50 → Pt → Val → Opening → Prop}
    (sound : ∀ k pub π, check pub π (wiring k (point pub π)) → Bad ∨ k.proves R pub)
    (binding : ∀ k x v o, opened (Hk k) x v o → Bad ∨ wiring k x = v)
    {reg : Registry Code} (hreg : Registry.Admits C Hk reg) {cl : Claim Code}
    (hacc : reg.accepts cl = true) {π : Proof} {v : Val} {o : Opening}
    (hcheck : check cl.pubIo π v) (hopen : opened cl.key (point cl.pubIo π) v o) :
    Bad ∨ C.spec cl.code cl.pubIo := by
  unfold Registry.accepts at hacc
  obtain ⟨e, he, hm⟩ := List.any_eq_true.1 hacc
  obtain ⟨hc, hid⟩ := Bool.and_eq_true_iff.1 hm
  have hc : e.code = cl.code := of_decide_eq_true hc
  have hid : e.id = cl.key := by simpa using hid
  exact committed_child sound binding (hc ▸ hid ▸ hreg e he) hcheck hopen

/-- **What a node establishes of a child whose key is named by its code.** The claim carries the
code `c`; the node computes the key's wiring value at the proof's point from the code and runs
the rest of the verification with it. `Bad k pub π` is the proof system's failure event at a key,
public words and a proof: the conclusion has it at the key of `c` and the proof shown, never as one
proposition for every proof (which a succinct verifier, accepting false proofs that exist, makes
true). Who discharges the hypotheses: `sound` as in
`committed_child`; `hw` is the theorem of the function `weight` the node runs (`expand_spec` for
the one that materialises the key; for a closed-form evaluator, its agreement with the wiring of
the expanded key); `hval` and `hcheck` are the node's computation and check. -/
theorem planned_child {R : Rels} {Code : Type} {C : Canon R Code} {Proof Pt Val : Type}
    {Bad : Key → List Word → Proof → Prop}
    {wiring : Key → Pt → Val} {point : List Word → Proof → Pt}
    {check : List Word → Proof → Val → Prop}
    (sound : ∀ k pub π, check pub π (wiring k (point pub π)) → Bad k pub π ∨ k.proves R pub)
    {weight : Code → Pt → Option Val}
    (hw : ∀ c x v, weight c x = some v → ∃ k, C.key c = some k ∧ wiring k x = v)
    {c : Code} {pub : List Word} {π : Proof} {v : Val}
    (hval : weight c (point pub π) = some v) (hcheck : check pub π v) :
    (∃ k, C.key c = some k ∧ Bad k pub π) ∨ C.spec c pub := by
  obtain ⟨k, hk, e⟩ := hw c _ v hval
  exact (sound k pub π (e ▸ hcheck)).imp (fun b => ⟨k, hk, b⟩) (C.sound c k hk pub)

/-- The value computed by materialising the key of the code and evaluating its wiring. -/
def expand {R : Rels} {Code Pt Val : Type} (C : Canon R Code) (wiring : Key → Pt → Val) :
    Code → Pt → Option Val :=
  fun c x => (C.key c).map (wiring · x)

theorem expand_spec {R : Rels} {Code Pt Val : Type} (C : Canon R Code) (wiring : Key → Pt → Val) :
    ∀ c x v, expand C wiring c x = some v → ∃ k, C.key c = some k ∧ wiring k x = v := by
  intro c x v h
  unfold expand at h
  cases hk : C.key c with
  | none => simp [hk] at h
  | some k => exact ⟨k, rfl, by simpa [hk] using h⟩

/-- The node holds the key: the evidence is a key with the digest and the value. -/
def direct {Pt Val : Type} (Hk : Key → Digest50) (wiring : Key → Pt → Val) :
    Digest50 → Pt → Val → Key → Prop :=
  fun id x v k => Hk k = id ∧ wiring k x = v

/-- A node that holds the key binds the value, or the two keys collide under `Hk`. -/
theorem direct_binding {Pt Val : Type} (Hk : Key → Digest50) (wiring : Key → Pt → Val) :
    ∀ k x v o, direct Hk wiring (Hk k) x v o → CollisionIn Hk [o, k] ∨ wiring k x = v := by
  intro k x v o ⟨hd, hv⟩
  by_cases e : o = k
  · exact .inr (e ▸ hv)
  · exact .inl (CollisionIn.intro (by simp) (by simp) e hd)

/-- Replay a newest-first admission log from genesis. Keep precisely the materialised
keys for the collision alternative of `accepts_means`. -/
def Registry.replay {R : Rels} {Code : Type} (C : Canon R Code) (Hk : Key → Digest50) :
    List (Entry Code × Evidence) → Option (Registry Code × List Key)
  | [] => some ([], [])
  | (e, ev) :: es => do
    let state ← Registry.replay C Hk es
    let reg ← Registry.admit C Hk state.1 e.code e.id ev
    pure (reg, (ev.key C e.code).toList ++ state.2)

theorem Registry.replay_sound {R : Rels} {Code : Type} {C : Canon R Code} {Hk : Key → Digest50} :
    ∀ {es : List (Entry Code × Evidence)} {reg keys},
      Registry.replay C Hk es = some (reg, keys) → Registry.Sound C Hk reg keys
  | [], reg, keys, h => by
    cases h
    exact fun _ he => nomatch he
  | (e, ev) :: es, reg, keys, h => by
    simp only [Registry.replay, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨prev, ks⟩, hp, next, ha, rfl, rfl⟩ := h
    exact admit_sound (Registry.replay_sound hp) ha

/-- Evaluate the first resident key matching the requested digest. Missing keys fail closed. -/
def lookupDirect {Pt Val : Type} (Hk : Key → Digest50) (wiring : Key → Pt → Val)
    (held : List Key) (id : Digest50) (x : Pt) : Option (Key × Val) :=
  (held.find? (fun k => Hk k == id)).map fun k => (k, wiring k x)

theorem lookupDirect_sound {Pt Val : Type} {Hk : Key → Digest50} {wiring : Key → Pt → Val}
    {held : List Key} {id : Digest50} {x : Pt} {o : Key} {v : Val}
    (h : lookupDirect Hk wiring held id x = some (o, v)) :
    o ∈ held ∧ direct Hk wiring id x v o := by
  obtain ⟨k, hk, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  exact ⟨List.mem_of_find?_eq_some hk, by simpa using List.find?_some hk, rfl⟩

/-- A verifier using a resident key after replay. The receipt proof system
still supplies its own soundness. Digest collisions remain explicit. -/
theorem replay_accepts {R : Rels} {Code : Type} [DecidableEq Code] {C : Canon R Code}
    {Hk : Key → Digest50} {Pt Val Proof : Type} {wiring : Key → Pt → Val}
    {point : List Word → Proof → Pt} {check : List Word → Proof → Val → Prop}
    {Bad : Prop} (sound : ∀ k pub π, check pub π (wiring k (point pub π)) → Bad ∨ k.proves R pub)
    {es : List (Entry Code × Evidence)} {reg keys} (hr : Registry.replay C Hk es = some (reg, keys))
    {cl : Claim Code} (ha : reg.accepts cl = true) {π : Proof} {o : Key} {v : Val}
    (hl : lookupDirect Hk wiring keys cl.key (point cl.pubIo π) = some (o, v))
    (hc : check cl.pubIo π v) :
    Bad ∨ CollisionIn Hk (o :: keys) ∨ C.spec cl.code cl.pubIo := by
  obtain ⟨_, hd, hv⟩ := lookupDirect_sound hl
  rw [← hv] at hc
  exact (sound o _ π hc).imp id (accepts_means (Registry.replay_sound hr) ha hd)

/-! ## A block: many keys under one proof

One proof may cover several circuits at once (`dsig_slab::slab_circuit::verify_slab_circuit_batch`:
the members share one commitment and one opening, and each member's key enters its own word-row
check as one value). A member that runs one template many times is the template written once
with a count (`Dreggference.Evm.TmplBlock.tmplCircuit`), so what the receiver must know of a
block's key is one value per distinct template and, per member, the count.

* `Canon.sum` puts two rewritings side by side: a block's codes are of several kinds (a fixed
  library of templates, a contract's code segments, whole execution paths), each with its own
  `Canon`.
* `Canon.lanes rep inst hrep` is the rewriting whose code is a template's code and a count: its
  key is `rep` of the template's key, and its specification says every lane's public words
  (`inst`) satisfy the template's specification.
* `planned_block` is `planned_child` for a list of members under one proof: every member's
  specification holds of its public words.

Who discharges `Canon.lanes`'s `hrep`: the theorem of the repetition used
(`Dreggference.Evm.TmplBlock.tmplKey_sat` for `tmplKey` of a flat template).

What a member in lanes costs the node: a key's word-row value is a sum over its entries
(`Dsig.Verifier.WordRowsSpec`: `Key.wordEntries`, `Key.wordWeight`), and the entries of `n`
instances of a template are summed in closed form, one strided sum per template term whatever
the stride and the count (`Dsig.Verifier.WordRowsBlocks.block_eq`, `WordSys.weight_eq_items`). So
the node's work for a member is the size of its template, and for a block the size of its
distinct templates. The value of `n` lanes is not a function of the template's one value unless
the lanes' word stride is a power of two, so no lemma here derives one from the other: `hw` of
`planned_block` is discharged for the lane key itself. -/

/-- Two rewritings side by side. -/
def Canon.sum {R : Rels} {A B : Type} (CA : Canon R A) (CB : Canon R B) : Canon R (A ⊕ B) where
  spec := fun c => match c with
    | .inl a => CA.spec a
    | .inr b => CB.spec b
  key := fun c => match c with
    | .inl a => CA.key a
    | .inr b => CB.key b
  sound := by
    intro c k h
    cases c with
    | inl a => exact CA.sound a k h
    | inr b => exact CB.sound b k h

/-- A template run in lanes: the code is the template's code and the number of lanes, the key is
the repetition `rep` of the template's key, and every lane's public words (`inst k r` of the
member's public words) satisfy the template's specification. -/
def Canon.lanes {R : Rels} {Code : Type} (C : Canon R Code) (rep : Key → Nat → Key)
    (inst : Key → Nat → List Word → List Word)
    (hrep : ∀ k n pub, (rep k n).proves R pub → ∀ r, r < n → k.proves R (inst k r pub)) :
    Canon R (Code × Nat) where
  spec := fun cn pub => ∀ k, C.key cn.1 = some k → ∀ r, r < cn.2 → C.spec cn.1 (inst k r pub)
  key := fun cn => (C.key cn.1).map (rep · cn.2)
  sound := by
    intro cn k' h pub hp k hk r hr
    rw [hk] at h
    cases h
    exact C.sound cn.1 k hk _ (hrep k cn.2 pub hp r hr)

/-- `items` are the keys of the members `cls`, computed from their codes, each with its member's public
words, in order. -/
inductive KeysOf {R : Rels} {Code : Type} (C : Canon R Code) :
    List (Key × List Word) → List (Code × List Word) → Prop
  | nil : KeysOf C [] []
  | cons {it : Key × List Word} {cl : Code × List Word} {items : List (Key × List Word)}
      {cls : List (Code × List Word)} :
      it.2 = cl.2 → C.key cl.1 = some it.1 → KeysOf C items cls → KeysOf C (it :: items) (cl :: cls)

theorem KeysOf.exists_mem {R : Rels} {Code : Type} {C : Canon R Code} {items : List (Key × List Word)}
    {cls : List (Code × List Word)} (h : KeysOf C items cls) :
    ∀ cl ∈ cls, ∃ it ∈ items, it.2 = cl.2 ∧ C.key cl.1 = some it.1 := by
  induction h with
  | nil => intro _ hc; cases hc
  | @cons it cl items cls h1 h2 _ ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨it, List.mem_cons_self, h1, h2⟩
    · obtain ⟨it', hit, h'⟩ := ih c hc
      exact ⟨it', List.mem_cons_of_mem _ hit, h'⟩

/-- The keys of a list of planned members: one per member, with its wiring value at the member's
point. -/
theorem plan_items {R : Rels} {Code Pt Val : Type} (C : Canon R Code) (wiring : Key → Pt → Val)
    (weight : Code → Pt → Option Val)
    (hw : ∀ c x v, weight c x = some v → ∃ k, C.key c = some k ∧ wiring k x = v) :
    ∀ (cls : List (Code × List Word)) (xs : List Pt) (vs : List Val), xs.length = cls.length →
      List.zipWith (fun cl x => weight cl.1 x) cls xs = vs.map some →
      ∃ items : List (Key × List Word), items.map (·.2) = cls.map (·.2) ∧
        List.zipWith (fun it x => wiring it.1 x) items xs = vs ∧ KeysOf C items cls
  | [], xs, vs, hl, h => by
    cases vs with
    | nil => exact ⟨[], rfl, by simp, .nil⟩
    | cons v vs => simp at h
  | cl :: cls, [], _, hl, _ => by simp at hl
  | cl :: cls, x :: xs, vs, hl, h => by
    cases vs with
    | nil => simp at h
    | cons v vs =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq] at h
      obtain ⟨k, hk, e⟩ := hw cl.1 x v h.1
      obtain ⟨items, hpub, hval, hall⟩ := plan_items C wiring weight hw cls xs vs (by simpa using hl) h.2
      exact ⟨(k, cl.2) :: items, by simp [hpub], by simp [hval, e], .cons rfl hk hall⟩

/-- **What a node establishes of a block whose members are named by their codes.** The claim is a
list of members, each a code and its public words. The node computes each member's wiring value
at that member's point from its code, runs the rest of the batch verification with the values,
and every member's specification then holds of its public words. Who discharges the hypotheses:
`sound` is the batch proof system's soundness with each member's key entering as one value (the
verifier of `dsig_slab::slab_circuit::verify_slab_circuit_batch`); `hw` as in `planned_child`,
for each member's key (a template in lanes included); `hlen`, `hval` and `hcheck` are the node's
computation and check. -/
theorem planned_block {R : Rels} {Code : Type} {C : Canon R Code} {Proof Pt Val : Type}
    {Bad : List (Key × List Word) → Proof → Prop}
    {wiring : Key → Pt → Val} {points : List (List Word) → Proof → List Pt}
    {check : List (List Word) → Proof → List Val → Prop}
    (sound : ∀ (items : List (Key × List Word)) π,
      check (items.map (·.2)) π
        (List.zipWith (fun it x => wiring it.1 x) items (points (items.map (·.2)) π)) →
      Bad items π ∨ ∀ it ∈ items, it.1.proves R it.2)
    {weight : Code → Pt → Option Val}
    (hw : ∀ c x v, weight c x = some v → ∃ k, C.key c = some k ∧ wiring k x = v)
    {cls : List (Code × List Word)} {π : Proof} {vs : List Val}
    (hlen : (points (cls.map (·.2)) π).length = cls.length)
    (hval : List.zipWith (fun cl x => weight cl.1 x) cls (points (cls.map (·.2)) π) = vs.map some)
    (hcheck : check (cls.map (·.2)) π vs) :
    (∃ items, KeysOf C items cls ∧ Bad items π) ∨ ∀ cl ∈ cls, C.spec cl.1 cl.2 := by
  obtain ⟨items, hpub, hvals, hkeys⟩ := plan_items C wiring weight hw cls _ vs hlen hval
  have := sound items π (by rw [hpub, hvals]; exact hcheck)
  refine this.imp (fun b => ⟨items, hkeys, b⟩) fun h cl hcl => ?_
  obtain ⟨it, hit, h1, h2⟩ := hkeys.exists_mem cl hcl
  exact C.sound cl.1 it.1 h2 cl.2 (h1 ▸ h it hit)

/-! ## A registry known by its root

A receiver that keeps no registry keeps one digest, the registry's *root*: `Registry.root Hr g`
hashes each entry onto the root before it, from the genesis root `g`, so the only way the root
moves is by an entry being added. `Reaches`: the roots reachable from genesis by additions whose
entries are `Admitted`. `reaches_registry`: such a root is the root of a registry every entry of
which is admitted. `follow` is the receiver's check of a list of moves, each with a proof, and
`follow_reaches` what it establishes; `recheck` is the move proof of a node that holds the
entry and its evidence (`recheck_sound`), and a succinct proof of a move has the same statement
as the conclusion of its soundness (`sound` of `follow_reaches`): the entry's digest is the
digest of a key that refines the specification of the entry's code, which a proof of the
recomputation, or of the check of a certificate against the recomputed key, gives
(`recomputed_admitted`, `admits_admitted`).

`shown` is how one entry is shown under a root: the root before it and the entries added after
it. `shown_mem`: an entry shown under the root of a registry is an entry of that registry, or two
inputs hashed for the showing and the registry collide or hit the genesis root (`ChainCollisionIn`).
`root_accepts` puts the pieces together for a receiver that holds a root, is shown the claim's
entry under it, and verifies the claim's proof with an opening of the key's digest. -/

/-- The root of a registry: each entry hashed onto the root of the entries before it. -/
def Registry.root {Code : Type} (Hr : Digest50 → Entry Code → Digest50) (g : Digest50) :
    Registry Code → Digest50
  | [] => g
  | e :: reg => Hr (Registry.root Hr g reg) e

/-- Every `(root, entry)` pair hashed while computing `Registry.root Hr g reg`. -/
def Registry.rootInputs {Code : Type} (Hr : Digest50 → Entry Code → Digest50) (g : Digest50) :
    Registry Code → List (Digest50 × Entry Code)
  | [] => []
  | e :: reg => (Registry.root Hr g reg, e) :: Registry.rootInputs Hr g reg

/-- Two different `(root, entry)` pairs among `qs` with one hash, or a pair among `qs` whose hash
is the genesis root `g`. -/
def ChainCollisionIn {Code : Type} (Hr : Digest50 → Entry Code → Digest50) (g : Digest50)
    (qs : List (Digest50 × Entry Code)) : Prop :=
  CollisionIn (fun p : Digest50 × Entry Code => Hr p.1 p.2) qs ∨ ∃ p ∈ qs, Hr p.1 p.2 = g

theorem ChainCollisionIn.of_collision {Code : Type} {Hr : Digest50 → Entry Code → Digest50}
    {g : Digest50} {qs : List (Digest50 × Entry Code)} {p q : Digest50 × Entry Code}
    (hp : p ∈ qs) (hq : q ∈ qs) (ne : p ≠ q) (eq : Hr p.1 p.2 = Hr q.1 q.2) :
    ChainCollisionIn Hr g qs :=
  .inl (CollisionIn.intro hp hq ne eq)

theorem ChainCollisionIn.of_genesis {Code : Type} {Hr : Digest50 → Entry Code → Digest50}
    {g : Digest50} {qs : List (Digest50 × Entry Code)} {p : Digest50 × Entry Code}
    (hp : p ∈ qs) (eq : Hr p.1 p.2 = g) : ChainCollisionIn Hr g qs :=
  .inr ⟨p, hp, eq⟩

theorem ChainCollisionIn.mono {Code : Type} {Hr : Digest50 → Entry Code → Digest50} {g : Digest50}
    {qs rs : List (Digest50 × Entry Code)} (h : ChainCollisionIn Hr g qs)
    (s : ∀ p ∈ qs, p ∈ rs) : ChainCollisionIn Hr g rs :=
  h.imp (fun c => c.mono s) fun ⟨p, hp, eq⟩ => ⟨p, s p hp, eq⟩

theorem chain_inj {Code : Type} {Hr : Digest50 → Entry Code → Digest50}
    {a a' : Digest50} {e e' : Entry Code} (h : Hr a e = Hr a' e') :
    CollisionIn (fun p : Digest50 × Entry Code => Hr p.1 p.2) [(a, e), (a', e')] ∨
      (a = a' ∧ e = e') := by
  by_cases hne : (a, e) = (a', e')
  · exact .inr (by cases hne; exact ⟨rfl, rfl⟩)
  · exact .inl (CollisionIn.intro (by simp) (by simp) hne h)

/-- **A root names one registry**, or two inputs hashed for the two registries collide or hit `g`. -/
theorem root_inj {Code : Type} {Hr : Digest50 → Entry Code → Digest50} {g : Digest50} :
    ∀ (reg reg' : Registry Code), Registry.root Hr g reg = Registry.root Hr g reg' →
      ChainCollisionIn Hr g (Registry.rootInputs Hr g reg ++ Registry.rootInputs Hr g reg') ∨
        reg = reg'
  | [], [], _ => .inr rfl
  | [], e :: reg', h =>
    .inl (.of_genesis (List.mem_append_right _ List.mem_cons_self) h.symm)
  | e :: reg, [], h =>
    .inl (.of_genesis (List.mem_append_left _ List.mem_cons_self) h)
  | e :: reg, e' :: reg', h => by
    rcases chain_inj h with c | ⟨ha, he⟩
    · refine .inl (.inl (c.mono fun p hp => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_right _ List.mem_cons_self
    · rcases root_inj reg reg' ha with c | hr
      · refine .inl (c.mono fun p hp => ?_)
        rcases List.mem_append.1 hp with hp | hp
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
      · exact .inr (by rw [he, hr])

/-- The registries and roots reachable from genesis by adding admitted entries. -/
inductive Reaches {R : Rels} {Code : Type} (C : Canon R Code) (Hk : Key → Digest50)
    (Hr : Digest50 → Entry Code → Digest50) (g : Digest50) : Registry Code → Digest50 → Prop
  | genesis : Reaches C Hk Hr g [] g
  | add {reg : Registry Code} {r : Digest50} (e : Entry Code) :
      Reaches C Hk Hr g reg r → Admitted R Hk (C.spec e.code) e.id →
      Reaches C Hk Hr g (e :: reg) (Hr r e)

/-- **A reachable root is the root of its registry, whose every entry is admitted.** -/
theorem reaches_registry {R : Rels} {Code : Type} {C : Canon R Code} {Hk : Key → Digest50}
    {Hr : Digest50 → Entry Code → Digest50} {g r : Digest50} {reg : Registry Code}
    (h : Reaches C Hk Hr g reg r) :
    Registry.Admits C Hk reg ∧ Registry.root Hr g reg = r := by
  induction h with
  | genesis => exact ⟨fun _ he => (by cases he), rfl⟩
  | add e _ hadm ih =>
    obtain ⟨hreg, hroot⟩ := ih
    refine ⟨fun e' he' => ?_, by simp [Registry.root, hroot]⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact hadm
    · exact hreg e' he'

theorem recomputed_admitted {R : Rels} {Code : Type} {C : Canon R Code} {Hk : Key → Digest50}
    {c : Code} {id : Digest50} (h : Recomputed C Hk c id) : Admitted R Hk (C.spec c) id := by
  obtain ⟨k, hk, hid⟩ := h
  exact ⟨k, hid, C.sound c k hk⟩

/-- The receiver's check of a list of moves of the root, each the next root and a proof of the
move: the root it ends at. -/
def follow {Proof : Type} (verify : Digest50 → Digest50 → Proof → Bool) :
    Digest50 → List (Digest50 × Proof) → Option Digest50
  | r, [] => some r
  | r, (r', π) :: rest => if verify r r' π then follow verify r' rest else none

/-- **A root a receiver followed to is reachable.** Who discharges `sound`: the soundness of
the proof of a move (its statement: the new root is the old root with one entry hashed on, and
the entry's digest is the digest of a key that refines the specification of the entry's code);
`recheck_sound` for a node that holds the entries. -/
theorem follow_reaches {R : Rels} {Code Proof : Type} {C : Canon R Code} {Hk : Key → Digest50}
    {Hr : Digest50 → Entry Code → Digest50} {g : Digest50} {Bad : Prop}
    {verify : Digest50 → Digest50 → Proof → Bool}
    (sound : ∀ r r' π, verify r r' π = true →
      Bad ∨ ∃ e : Entry Code, r' = Hr r e ∧ Admitted R Hk (C.spec e.code) e.id) :
    ∀ (moves : List (Digest50 × Proof)) (reg : Registry Code) (r r' : Digest50),
      Reaches C Hk Hr g reg r → follow verify r moves = some r' →
      Bad ∨ ∃ reg', Reaches C Hk Hr g reg' r'
  | [], reg, r, r', hr, h => by
    simp only [follow, Option.some.injEq] at h
    exact .inr ⟨reg, h ▸ hr⟩
  | (r₁, π) :: rest, reg, r, r', hr, h => by
    simp only [follow] at h
    split at h
    · next hv =>
      rcases sound r r₁ π hv with bad | ⟨e, he, hadm⟩
      · exact .inl bad
      · exact follow_reaches sound rest (e :: reg) r₁ r' (he ▸ Reaches.add e hr hadm) h
    · cases h

/-- The move proof of a node that holds the entry and its evidence: the entry, and the evidence
`admits` checks. -/
def recheck {R : Rels} {Code : Type} (C : Canon R Code) (Hk : Key → Digest50)
    (Hr : Digest50 → Entry Code → Digest50) (r r' : Digest50) (π : Entry Code × Evidence) : Bool :=
  r' == Hr r π.1 && admits C Hk π.1.code π.1.id π.2

theorem recheck_sound {R : Rels} {Code : Type} (C : Canon R Code) (Hk : Key → Digest50)
    (Hr : Digest50 → Entry Code → Digest50) (r r' : Digest50) (π : Entry Code × Evidence)
    (h : recheck C Hk Hr r r' π = true) :
    False ∨ ∃ e : Entry Code, r' = Hr r e ∧ Admitted R Hk (C.spec e.code) e.id := by
  unfold recheck at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  exact .inr ⟨π.1, by simpa using h1, admits_admitted h2⟩

/-- The root after `later` (newest first) is added to a registry whose root is `r`. -/
def shown {Code : Type} (Hr : Digest50 → Entry Code → Digest50) (r : Digest50) :
    List (Entry Code) → Digest50
  | [] => r
  | e :: later => Hr (shown Hr r later) e

/-- Every `(root, entry)` pair hashed while computing `shown Hr r later`. -/
def shownInputs {Code : Type} (Hr : Digest50 → Entry Code → Digest50) (r : Digest50) :
    List (Entry Code) → List (Digest50 × Entry Code)
  | [] => []
  | e :: later => (shown Hr r later, e) :: shownInputs Hr r later

/-- **An entry shown under a registry's root is an entry of the registry**, or two inputs hashed
for the showing and the registry collide or hit `g`. The showing is the root before the entry
(`prev`) and the entries added after it. -/
theorem shown_mem {Code : Type} {Hr : Digest50 → Entry Code → Digest50} {g prev : Digest50}
    {e : Entry Code} : ∀ (later : List (Entry Code)) (reg : Registry Code),
      shown Hr (Hr prev e) later = Registry.root Hr g reg →
      ChainCollisionIn Hr g
        ((prev, e) :: shownInputs Hr (Hr prev e) later ++ Registry.rootInputs Hr g reg) ∨
        e ∈ reg
  | [], [], h => .inl (.of_genesis List.mem_cons_self h)
  | [], e' :: reg, h => by
    rcases chain_inj h with c | ⟨_, he⟩
    · refine .inl (.inl (c.mono fun p hp => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    · exact .inr (he ▸ List.mem_cons_self)
  | l :: later, [], h =>
    .inl (.of_genesis (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)) h)
  | l :: later, e' :: reg, h => by
    rcases chain_inj h with c | ⟨ha, _⟩
    · refine .inl (.inl (c.mono fun p hp => ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    · refine (shown_mem later reg ha).imp (fun c => c.mono fun p hp => ?_) (List.mem_cons_of_mem _)
      rcases List.mem_cons.1 hp with rfl | hp
      · exact List.mem_cons_self
      · rcases List.mem_append.1 hp with hp | hp
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _ hp))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hp))

/-- **A claim accepted by a receiver that holds only the registry's root.** The receiver followed
the root from genesis (`hreach`, from `follow_reaches`, for registry `reg`), is shown the claim's
entry under it (`hshown`), and verifies the claim's proof with the key's one wiring value opened
from the claim's digest. Who discharges `sound` and `binding`: as in `committed_child`. -/
theorem root_accepts {R : Rels} {Code : Type} {C : Canon R Code} {Hk : Key → Digest50}
    {Hr : Digest50 → Entry Code → Digest50} {g r prev : Digest50} {reg : Registry Code}
    {Proof Pt Val Opening : Type} {Bad : Prop}
    {wiring : Key → Pt → Val} {point : List Word → Proof → Pt}
    {check : List Word → Proof → Val → Prop} {opened : Digest50 → Pt → Val → Opening → Prop}
    (sound : ∀ k pub π, check pub π (wiring k (point pub π)) → Bad ∨ k.proves R pub)
    (binding : ∀ k x v o, opened (Hk k) x v o → Bad ∨ wiring k x = v)
    (hreach : Reaches C Hk Hr g reg r) {cl : Claim Code} {later : List (Entry Code)}
    (hshown : shown Hr (Hr prev ⟨cl.code, cl.key⟩) later = r)
    {π : Proof} {v : Val} {o : Opening}
    (hcheck : check cl.pubIo π v) (hopen : opened cl.key (point cl.pubIo π) v o) :
    ChainCollisionIn Hr g
        ((prev, ⟨cl.code, cl.key⟩) :: shownInputs Hr (Hr prev ⟨cl.code, cl.key⟩) later ++
          Registry.rootInputs Hr g reg) ∨
      Bad ∨ C.spec cl.code cl.pubIo := by
  obtain ⟨hreg, hroot⟩ := reaches_registry hreach
  rcases shown_mem later reg (hshown.trans hroot.symm) with c | hmem
  · exact .inl c
  · exact .inr (committed_child sound binding (hreg _ hmem) hcheck hopen)

/-! ## A small case

`twice` computes `w0 & w1` into two words and checks them equal; `once` computes it into one. The
certificate sends both of `twice`'s product words to `once`'s. A map that sends them elsewhere
fails the check. -/

namespace Small

def andRow (a b c : Nat) : SlabAndRow := ⟨SlabLin.word a, SlabLin.word b, SlabLin.word c⟩

def twice : Key :=
  ⟨{ numWords := 4, pubIoWords := [0, 1],
     andRows := [andRow 0 1 2, andRow 0 1 3, SlabAndRow.eqLin (SlabLin.word 2) (SlabLin.word 3)] }, []⟩

def once : Key :=
  ⟨{ numWords := 3, pubIoWords := [0, 1],
     andRows := [andRow 0 1 2, SlabAndRow.eqLin (SlabLin.word 2) (SlabLin.word 2)] }, []⟩

def merge : Sim := ⟨#[0, 1, 2, 2], #[0, 0, 1], #[], #[]⟩

example : simCheck once twice merge = true := by decide
example : simCheck once twice ⟨#[0, 1, 2, 0], #[0, 0, 1], #[], #[]⟩ = false := by decide
example : once.weight < twice.weight := by decide

private def smallCanon : Canon (fun _ _ _ _ => True) Unit where
  spec := fun _ => twice.proves (fun _ _ _ _ => True)
  key := fun _ => some twice
  sound := by intro _ k h; cases h; exact Refines.rfl _

set_option exponentiation.threshold 512 in
/-- The certified three-word key has an odd row stride. The recomputed four-word
key returns to the same pair after two lanes. Both pass the ordinary check. -/
#tooth strided_evidence_key :
    let runs := fun k : Key => [Progression.mk 2 2 7 2 3 k.base.numWords 2]
    let two := fun k : Key => [Progression.mk 2 2 7 2 3 3 5,
      Progression.mk 2 2 7 2 3 (k.base.numWords - 1) 2]
    let digest := fun k : Key => BitVec.ofNat 400 k.base.numWords
    admits smallCanon digest () (digest twice) .recomputed = true ∧
    admitsStrided smallCanon digest runs () (digest twice) .recomputed = false ∧
    admitsStrided smallCanon digest runs () (digest once) (.certified once merge) = true ∧
    (Registry.admitStrided smallCanon digest two [] () (digest twice) .recomputed).isSome = true ∧
    (Registry.admitStrided smallCanon digest two [] () (digest once)
      (.certified once merge)).isSome = false := by decide

end Small

#assert_std_axioms key_sat equivalent_iff refines_of_circuit Canon.capped_bounded calls_sat_iff
  Progression.check_iff Progression.distinct_bits Progression.joint_wrap Progression.root_example
  admitsStrided_stands admitStrided_iff Small.strided_evidence_key
  simCheck_sound stands_of_key Stands.weaken Stands.refines_or_collision recomputed_stands
  admits_recomputed_iff admits_stands admit_sound admit_keeps accepts_means upgrade_stands
  call_linked admits_admitted admit_admits committed_child committed_accepts planned_child
  expand_spec direct_binding plan_items planned_block ChainCollisionIn.of_collision
  ChainCollisionIn.of_genesis ChainCollisionIn.mono chain_inj root_inj reaches_registry
  recomputed_admitted follow_reaches recheck_sound shown_mem root_accepts

end Dsig.Compiler.SlabKey

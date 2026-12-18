import PanZk.Zkvm.CycleUnified

/-! # `Residual.resolve2`: the shared opening's split

The fourth key of a tree (`Gate::Shared`) verifies its children without
their openings and then one opening of all their tables together
(`standard.rs` `compile_mode` with a `pool`: per child `verify_child` on
`Input::held`, then `successor::record_pool` and `wire_pool`). Natively
(`opening.rs`): `Key::prove_held` proves a child without its opening,
`Key::replay_held` replays its KeccakCo, SelfShoutCo and `UnifiedStepCo`
proofs and leaves the claims an opening must prove, and `verify_bundle`
checks one `pcs::forest` opening of every child's root at its claims, on a
transcript that absorbs every child's end state. A held child leaves one
claim (`Input::held` requires `Held::single`): the unified argument's table
claim `(o.rho, o.tableVal)`.

* `Pool`: the child verifier with that split: `held` (KeccakCo and
  SelfShoutCo, which yield the prior claims), `opens` (one child's own
  BinPcs opening at its table claim, `Key::close`/`verify_values`) and
  `pool` (one forest opening of all the children's roots at their claims,
  `verify_bundle`), with the unified argument, keys and geometry of
  `CycleUnified.Parts`.
* `Pool.parts`: the `CycleUnified.Parts` whose `rest` is `held` and `opens`,
  the verifier of a closed child; `recorded` reads the held part of a child
  proof only.
* `Pool.pooled`: what the Shared Join records of its children: for each
  entry a recorded held proof whose unified argument accepts at the proposed
  answers and whose key's point maps at the fresh point read `native` at its
  coordinates, whose `held` accepts, and whose table claim is the one the
  pool opens; and one accepted pool opening of them all.
* `Closes`: an accepted pool opening gives each of its members an accepted
  opening of its own. `PoolExtraction`, in the place `Extraction` has for
  `resolve`: held acceptance under each child's kind's digest and an accepted
  pool opening make each child a shell; `pool_extraction` proves it from
  `Extraction` and `Closes`.
* `resolve2_field`: `Residual.resolve2` for every experiment whose `pooled`
  is `Pool.pooled`, from `Registered` (through `CycleUnified.split`) and
  `PoolExtraction`. `tree_residual`: all six fields of `Residual` for a tree
  registration, `resolve2` discharged from `Extraction` and `Closes`.

Who discharges what. `Registered`, the geometry facts and `Extraction` are
`CycleUnified.tree_residual`'s. `held`, `opens`, `pool` and `recorded` are
parameters (`leanverifier` per coprocessor; the BinPcs and forest
verifiers). `Closes` is the opening's part of the knowledge soundness of
the forest opening; what of it is proved is in its docstring.
-/

namespace PanZk.Zkvm.CyclePool

open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter PanZk.Zkvm.CycleResolve PanZk.Zkvm.CycleUnified
open PanZk.Zkvm.KeyWeight
open PanZk.Zkvm.CycleBase (ι)
open PanZk.Zkvm.CycleStep (StepKey Geo)
open PanZk.Zkvm.CycleLanes (Hashed)
open PanZk.Zkvm.CycleWork PanZk.Zkvm.LineFold
open Dsig.Verifier.UnifiedDyn (Shape)
open Dsig.BinField

set_option autoImplicit false

/-- **A cycle child's verifier with its opening apart.** `H` is a held
    child's KeccakCo and SelfShoutCo proofs with its root, `O` one child's
    own opening, `Pf` a forest opening of several children. -/
structure Pool (A ι H O Pf : Type) where
  /-- The child key of digest `d` (`CycleUnified.Parts.key`). -/
  key : Digest → Option (Shape × Key)
  /-- KeccakCo and SelfShoutCo under the key of digest `d` accept the held
      part and yield the prior claims (`Key::replay_held` before
      `UnifiedStepCo`). -/
  held : Digest → H → List (List E × E) → Prop
  /-- One child's own BinPcs opening of the root its held part carries, at
      the table claim (`Key::close`, checked by `verify_values`). -/
  opens : Digest → H → O → List E × E → Prop
  /-- One forest opening of every member's root at its table claim, under
      the members' digests (`open_bundle`, checked by `verify_bundle`;
      in-circuit `successor::record_pool`, `wire_pool`). -/
  pool : Pf → List (Digest × H × (List E × E)) → Prop
  /-- Which held child proof a parent's table records
      (`ChildVerifier.recorded`). -/
  recorded : List E → Digest → A → Frame → Counter → Carry ι → ChildProof H → Prop
  consts : Consts E
  node : Nat → E
  inv : E → E
  emb : GF2_64 → E
  /-- The registration's fresh-point geometry. -/
  g : Geo

variable {A H O Pf : Type}

/-- `R` holds of the entries of two lists of one length, in order. -/
inductive Paired {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Paired R [] []
  | cons {a : α} {b : β} {l1 : List α} {l2 : List β} : R a b → Paired R l1 l2 → Paired R (a :: l1) (b :: l2)

/-- The held part of a child proof: its rest without the opening. -/
def heldOf {X : Type} (π : ChildProof (H × X)) : ChildProof H := ⟨π.priors, π.pins, π.pf, π.ch, π.rest.1⟩

/-- **The verifier of a closed child**: `CycleUnified.Parts` whose rest is
    `held` and the child's own opening at the unified argument's table claim. -/
def Pool.parts (P : Pool A ι H O Pf) : Parts A ι (H × O) where
  key := P.key
  rest d q priors cl := P.held d q.1 priors ∧ P.opens d q.1 q.2 cl
  recorded tape d a f n y π := P.recorded tape d a f n y (heldOf π)
  consts := P.consts
  node := P.node
  inv := P.inv
  emb := P.emb
  g := P.g

/-- **The verifier of a held child**: `CycleUnified.Parts` whose rest is
    `held`, with the table claim it leaves carried in the proof. Its
    `accepts` is held acceptance: the unified argument at the exact static
    answers and `held`, leaving that claim. -/
def Pool.heldParts (P : Pool A ι H O Pf) : Parts A ι (H × (List E × E)) where
  key := P.key
  rest d q priors cl := P.held d q.1 priors ∧ q.2 = cl
  recorded tape d a f n y π := P.recorded tape d a f n y (heldOf π)
  consts := P.consts
  node := P.node
  inv := P.inv
  emb := P.emb
  g := P.g

/-- A held proof with the table claim it leaves. -/
def withClaim (π : ChildProof H) (cl : List E × E) : ChildProof (H × (List E × E)) :=
  ⟨π.priors, π.pins, π.pf, π.ch, (π.rest, cl)⟩

/-- Held acceptance of `π` under digest `d`, leaving the table claim `cl`. -/
def Pool.heldAccepts (P : Pool A ι H O Pf) (d : Digest) (π : ChildProof H) (cl : List E × E) : Prop :=
  P.heldParts.verifier.accepts d (withClaim π cl)

/-- A member of a pool: its digest, its held proof and its table claim. -/
abbrev Member (H : Type) := Digest × ChildProof H × (List E × E)

/-- What a pool opening takes of its members. -/
def opened (ms : List (Member H)) : List (Digest × H × (List E × E)) :=
  ms.map fun m => (m.1, m.2.1.rest, m.2.2)

/-- **What the Shared Join records of one child** `p` for `P`: the member's
    digest is the one its equations take; its held proof is recorded; the
    unified argument's proof-dependent part accepts at the proposed answers;
    the key's point maps at the fresh point read `native` at the argument's
    coordinates; `held` accepts; and the member's claim is the unified
    argument's table claim (the conjuncts of `Parts.verifier.dyn`, with
    `held` in place of `rest`). -/
def Pool.member (P : Pool A ι H O Pf) (a : A) (p : Pending ι) (m : Member H) : Prop :=
  m.1 = p.key ∧ P.recorded p.tape p.key a p.frame p.count p.carry m.2.1 ∧
  ∃ sh k o, P.key p.key = some (sh, k) ∧
    Dsig.Verifier.UnifiedDyn.dyn P.node P.inv P.emb sh m.2.1.priors m.2.1.pins m.2.1.pf m.2.1.ch p.c p.w = some o ∧
    (k.cycle P.g).at p.x = native k P.g.taps3 P.g.lift o.coords ∧ P.held p.key m.2.1.rest m.2.1.priors ∧
    m.2.2 = (o.rho, o.tableVal)

/-- **The pooled equations** (`Experiment.pooled`): one member per entry,
    each `Pool.member` of its entry, and one accepted pool opening of them
    all. -/
def Pool.pooled (P : Pool A ι H O Pf) : List (Pending ι) → A → Prop :=
  fun ps a => ∃ (ms : List (Member H)) (pf : Pf), Paired (P.member a) ps ms ∧ P.pool pf (opened ms)

/-- **The pool opening's part.** An accepted pool opening gives each of its
    members an accepted opening of its own root at its claim.

    A hypothesis. It is the opening's part of the knowledge soundness of
    the forest opening under Fiat–Shamir: the tables the roots commit to
    satisfy their claims, so each has its own opening. Proved toward it, over
    `2^K` tables: the batching coin and the `K` index rounds carry the one
    remaining claim of the combined table back to every table's claim when
    no coin is exceptional (`ForestIndex.forest_claims`; on the emitted rows
    of `Dsig.Sheetpan.Forest.head`, from the cell `claimOut` to every cell
    `sigma_i`, `ForestIndex.head_tables`), the exceptional coins counted by
    `ForestIndex.batchExc_bound` (at most `2^K - 1` coins) and
    `ForestIndex.rounds_count` (at most `2 K |S|^(K-1)` tapes); the
    remaining table is the index-weighted sum (`ForestIndex.remaining`); each
    table's value is the multilinear extension of its 64 lane evaluations
    (`Dsig.Sheetpan.OpeningSound.lanes_value`, `lanes_value_eq`) and the
    opening's rounds carry its start claim (`OpeningSound.rounds_claim`,
    `sent_foldC0`). Not proved: that the Shared Join key's pool rows
    (`successor::record_pool`, `wire_pool`, hand-written Rust) place
    `Forest.head` with cell `sigma_i` the table claim of child `i` and the
    weight of table `i` that of its claim point, with the coins drawn by
    the transcript that absorbs every child's end state; the knowledge
    soundness of the opening of the one combined table at the remaining
    claim and the proximity of the combined stage-0 word (not in Lean); and
    that a table satisfying its claim under its root has an accepted
    opening of its own (completeness of the BinPcs opening). -/
def Closes (P : Pool A ι H O Pf) : Prop :=
  ∀ pf ms, P.pool pf ms → ∀ m ∈ ms, ∃ o, P.opens m.1 m.2.1 o m.2.2

/-- **Extraction of a pool**, in the place `Extraction` has for `resolve`:
    members each recorded on its tape under the digest of a kind the
    registration has and held-accepted under it, with an accepted pool
    opening of them all, are each a shell of `e` on its tape. A hypothesis;
    `pool_extraction` proves it from `Extraction` and `Closes`. -/
def PoolExtraction (k : KeyList ι) (P : Pool A ι H O Pf) (e : Experiment A ι) : Prop :=
  ∀ a (ps : List (Pending ι)) (ms : List (Member H)) pf,
    Paired (fun p m => ∃ κ, k.Has κ ∧ p.key = k.digest κ ∧ m.1 = p.key ∧
      P.recorded p.tape p.key a p.frame p.count p.carry m.2.1 ∧ P.heldAccepts p.key m.2.1 m.2.2) ps ms →
    P.pool pf (opened ms) → ∀ p ∈ ps, e.shell p.tape p.key a p.frame p.count p.carry

theorem paired_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, Paired R l1 l2 → ∀ x ∈ l1, ∃ y ∈ l2, R x y
  | _, _, .nil, _, hx => by simp at hx
  | _, _, .cons hr rest, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, r⟩ := paired_mem rest x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, r⟩

theorem paired_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, Paired R l1 l2 → (∀ x ∈ l1, ∀ y, R x y → S x y) → Paired S l1 l2
  | _, _, .nil, _ => .nil
  | _, _, .cons hr rest, h =>
    .cons (h _ List.mem_cons_self _ hr) (paired_imp_mem rest fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **Pool extraction from the child's extraction and the pool's part.**
    For every experiment `e`: `Extraction` of the closed child verifier
    `P.parts` (knowledge soundness of the Slab proof under the child's key
    and Fiat–Shamir, as for `resolve`) and `Closes` give `PoolExtraction`:
    a held-accepted member with its own opening is an accepted closed child
    proof whose held part is recorded. -/
theorem pool_extraction (k : KeyList ι) (P : Pool A ι H O Pf) (e : Experiment A ι)
    (ext : Extraction k P.parts.verifier e) (closes : Closes P) : PoolExtraction k P e := by
  intro a ps ms pf hF hpool p hp
  obtain ⟨m, hm, κ, has, hkey, hd, rec, acc⟩ := paired_mem hF p hp
  obtain ⟨o, hop⟩ := closes pf _ hpool _ (List.mem_map_of_mem hm)
  obtain ⟨sh, key, out, hk, hdyn, hheld, hcl⟩ := acc
  have hcl' : m.2.2 = (out.rho, out.tableVal) := hcl
  have hop' : P.opens (k.digest κ) m.2.1.rest o (out.rho, out.tableVal) := by
    rw [← hkey, ← hd, ← hcl']; exact hop
  have hheld' : P.held (k.digest κ) m.2.1.rest m.2.1.priors := by rw [← hkey]; exact hheld
  rw [hkey] at rec hk ⊢
  exact ext κ has p.tape a p.frame p.count p.carry ⟨m.2.1.priors, m.2.1.pins, m.2.1.pf, m.2.1.ch, (m.2.1.rest, o)⟩
    rec ⟨sh, key, out, hk, hdyn, hheld', hop'⟩

/-- **`Residual.resolve2` from the split.** For every experiment whose
    pooled equations are `P.pooled`: when every child is of a kind the
    registration has and its proposed answers are the exact static answers
    of that kind's maps at its fresh point, the pooled equations of the
    children make each child a shell on its own tape.
    Hypotheses: `hp` (the experiment records `P.pooled`, by construction);
    `hreg` (`CycleUnified.Registered`, how the registration is built; it
    gives `CycleUnified.split` for the held verifier); `pext`
    (`PoolExtraction`, from `Extraction` and `Closes` by
    `pool_extraction`). -/
theorem resolve2_field (k : KeyList ι) (P : Pool A ι H O Pf) (e : Experiment A ι) (hp : e.pooled = P.pooled)
    (hreg : Registered k P.parts) (pext : PoolExtraction k P e) :
    ∀ a (cs : List (Child ι)),
      (∀ c ∈ cs, k.Has c.kind ∧ c.w = (k.of c.kind).weight c.x ∧ c.c = (k.of c.kind).correction c.x) →
      e.pooled ((placed [] cs).map (Child.pending k)) a →
      ∀ q ∈ placed [] cs, e.shell q.1 (k.digest q.2.kind) a q.2.frame q.2.count q.2.carry := by
  intro a cs hcs pool q hq
  rw [hp] at pool
  obtain ⟨ms, pf, hF, hpool⟩ := pool
  have split' := split k P.heldParts hreg
  refine pext a _ ms pf (paired_imp_mem hF fun p hp' m hm => ?_) hpool (Child.pending k q)
    (List.mem_map_of_mem hq)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp'
  have has := hcs r.2 (placed_mem hr)
  obtain ⟨hd, rec, sh, key, o, hk, hdyn, hx, hheld, hcl⟩ := hm
  refine ⟨r.2.kind, has.1, rfl, hd, rec, ?_⟩
  have hw : (Child.pending k r).w = (k.of r.2.kind).weight r.2.x := has.2.1
  have hc : (Child.pending k r).c = (k.of r.2.kind).correction r.2.x := has.2.2
  rw [hw, hc] at hdyn
  exact split' r.2.kind has.1 (withClaim m.2.1 m.2.2) r.2.x ⟨sh, key, o, hk, hdyn, hx, hheld, hcl⟩

/-- **`Residual` for a tree registration, all six fields.**
    `CycleUnified.tree_residual` for the closed child verifier `P.parts`,
    on an experiment whose pooled equations are `P.pooled`, with `resolve2`
    discharged by `resolve2_field` and `pool_extraction`.
    Hypotheses: `hreg`, `hg`, `hgs`, `hgj`, `ext` and the key facts as in
    `CycleUnified.tree_residual`; `hp`, that the experiment records
    `P.pooled` (by construction); `closes` (`Closes`, the pool opening's
    part of the forest opening's knowledge soundness). -/
theorem tree_residual (perm : List UInt64 → List UInt64) (e : Experiment A ι) (P : Pool A ι H O Pf)
    (k : KeyList ι) {deg : Nat} (play : Play ι deg) (St : List Word → Prop) (b : CycleBase.BaseKey) (sk : StepKey)
    (t : CycleJoin.Tree) (hd : CycleJoin.Distinct k) (hst : ∀ s, b.Allows perm s → St s)
    (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0) (pre : List ι)
    (hsel : k.sel = pre ++ CycleStep.treeSel) (hps : sk.geo.Below pre) (hp2 : t.j2.geo.Below pre) (hp4 : t.j4.geo.Below pre)
    (hmul : sk.c.mulRows = []) (hk1 : sk.y.copies = 1) (hs0 : 0 < sk.p.stateOut.length)
    (hlen : sk.p.stateIn.length = sk.p.stateOut.length) (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (jmul : t.j2.c.mulRows = []) (js0 : 0 < t.j2.p.stateOut.length)
    (jlen : t.j2.p.stateIn.length = 2 * t.j2.p.stateOut.length) (jports : ∀ q ∈ t.j2.hs, q.output.length ≤ 17)
    (hk2 : 0 < t.j2.y.copies) (hk4 : 0 < t.j4.y.copies) (h2 : k.fan .closed = t.j2.fan)
    (h4 : k.fan .shared = t.j4.fan) (hg : P.g.Fits) (hgs : sk.geo = P.g) (hgj : t.j2.geo = P.g)
    (hreg : Registered k P.parts) (hp : e.pooled = P.pooled)
    (ext : Extraction k P.parts.verifier
      (CycleJoin.treeExp perm (e.verifying P.parts.verifier) k play St b sk t P.parts.records))
    (closes : Closes P) :
    Residual (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) (t.j2.J perm) (leafDigest perm)
      (stepDigest perm) (joinDigest perm) k play
      (CycleJoin.treeExp perm (e.verifying P.parts.verifier) k play St b sk t P.parts.records) :=
  CycleUnified.tree_residual perm e P.parts k play St b sk t hd hst hs hwidth pre hsel hps hp2 hp4 hmul hk1 hs0 hlen hports
    jmul js0 jlen jports hk2 hk4 h2 h4 hg hgs hgj hreg ext
    (resolve2_field k P _ hp hreg (pool_extraction k P _ ext closes))

/-! ## Instances -/

/-- A pool whose opening accepts every list records the empty list of
    children. -/
example (P : Pool A ι H O Unit) (hpool : ∀ ms, P.pool () ms) (a : A) : P.pooled [] a :=
  ⟨[], (), .nil, hpool _⟩

/-- `Closes` holds for an opening that accepts every claim. -/
example (P : Pool A ι H Unit Pf) (hop : ∀ d h cl, P.opens d h () cl) : Closes P :=
  fun _ _ _ _ _ => ⟨(), hop _ _ _⟩

#assert_std_axioms paired_mem paired_imp_mem pool_extraction resolve2_field tree_residual

end PanZk.Zkvm.CyclePool

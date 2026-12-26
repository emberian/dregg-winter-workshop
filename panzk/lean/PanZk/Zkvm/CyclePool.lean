import PanZk.Zkvm.CycleUnified
import PanZk.Zkvm.ForestIndex
import Dsig.Spine.Batch
import Dsig.Tooth

/-! # `Residual.resolve2`: the shared opening's split

The fourth key of a tree (`Gate::Shared`) verifies its children without
their openings and then one opening of all their tables together
(`standard.rs` `compile_mode` with a `pool`: per child `verify_child` on
`Input::held`, then `successor::record_pool` and `wire_pool`). Natively
(`opening.rs`): `Key::prove_held` proves a child without its opening,
`Key::replay_held` replays its KeccakCo, PointerLinkCo and `UnifiedStepCo`
proofs and leaves the claims an opening must prove, and `verify_bundle`
checks one `pcs::forest` opening of every child's root at its claims, on a
transcript that absorbs every child's end state. A held child leaves one
claim (`Input::held` requires `Held::single`): the unified argument's table
claim `(o.rho, o.tableVal)`.

* `Pool`: the child verifier with that split: `held` (KeccakCo and
  PointerLinkCo, which yield the prior claims), `opens` (one child's own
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
    child's KeccakCo and PointerLinkCo proofs with its root, `O` one child's
    own opening, `Pf` a forest opening of several children. -/
structure Pool (A ι H O Pf : Type) where
  /-- The child key of digest `d` (`CycleUnified.Parts.key`). -/
  key : Digest → Option (Shape × Key)
  /-- KeccakCo and PointerLinkCo under the key of digest `d` accept the held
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
  /-- Opening-coin bad event for the forest opening `pf` over `ms`
      (e.g., an exceptional batching coin `ForestIndex.batchExc` or
      index-round coin `ForestIndex.exc`). -/
  poolBad : Pf → List (Digest × H × (List E × E)) → Prop := fun _ _ => False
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

/-- **The pool opening's soundness contract off `P.poolBad`.** An accepted
    pool opening either triggers the opening-coin bad event `P.poolBad pf ms`
    (counted over the opening's coins by `ForestIndex.batchExc_bound` and
    `ForestIndex.rounds_count`, see `forest_pool_closes` and
    `forest_pool_bad_count_le`) or gives each of its members an accepted
    opening of its own root at its claim. -/
def Closes (P : Pool A ι H O Pf) : Prop :=
  ∀ pf ms, P.pool pf ms → P.poolBad pf ms ∨ ∀ m ∈ ms, ∃ o, P.opens m.1 m.2.1 o m.2.2

/-- **Extraction of a pool off `e.openBad`**, in the place `Extraction` has for
    `resolve`: members each recorded on its tape under the digest of a kind the
    registration has and held-accepted under it, with an accepted pool
    opening of them all, either trigger `e.openBad` or are each a shell of `e`
    on its own tape. `pool_extraction` derives it from `Extraction` and `Closes`
    for the generic residual. `forest_pool_extraction` keeps the forest
    exception local to a single proof and extracts the children's application logs. -/
def PoolExtraction (k : KeyList ι) (P : Pool A ι H O Pf) (e : Experiment A ι) : Prop :=
  ∀ a (ps : List (Pending ι)) (ms : List (Member H)) pf,
    Paired (fun p m => ∃ κ, k.Has κ ∧ p.key = k.digest κ ∧ m.1 = p.key ∧
      P.recorded p.tape p.key a p.frame p.count p.carry m.2.1 ∧ P.heldAccepts p.key m.2.1 m.2.2) ps ms →
    P.pool pf (opened ms) →
    e.openBad ∨ ∀ p ∈ ps, e.shell p.tape p.key a p.frame p.count p.carry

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

/-- At a fixed opening, the forest exception names precisely the submitted transcript and
the ordered member list. The closed verifier has its own extraction assumption, applied
only after reconstructing each child's individual opening. -/
theorem pool_extraction_at (k : KeyList ι) (P : Pool A ι H O Pf) (e : Experiment A ι)
    (ext : Extraction k P.parts.verifier e) (closes : Closes P) (clean : ¬ e.openBad)
    (a : A) (ps : List (Pending ι)) (ms : List (Member H)) (pf : Pf)
    (paired : Paired (fun p m => ∃ κ, k.Has κ ∧ p.key = k.digest κ ∧ m.1 = p.key ∧
      P.recorded p.tape p.key a p.frame p.count p.carry m.2.1 ∧ P.heldAccepts p.key m.2.1 m.2.2) ps ms)
    (accepted : P.pool pf (opened ms)) :
    P.poolBad pf (opened ms) ∨ ∀ p ∈ ps, (∃ κ, k.Has κ ∧ p.key = k.digest κ) ∧
      e.shell p.tape p.key a p.frame p.count p.carry := by
  rcases closes pf _ accepted with hbad | hopen
  · exact .inl hbad
  refine .inr fun p hp => ?_
  obtain ⟨m, hm, κ, has, hkey, hd, rec, acc⟩ := paired_mem paired p hp
  obtain ⟨o, hop⟩ := hopen _ (List.mem_map_of_mem hm)
  obtain ⟨sh, key, out, hk, hdyn, hheld, hcl⟩ := acc
  have hcl' : m.2.2 = (out.rho, out.tableVal) := hcl
  have hop' : P.opens (k.digest κ) m.2.1.rest o (out.rho, out.tableVal) := by
    rw [← hkey, ← hd, ← hcl']; exact hop
  have hheld' : P.held (k.digest κ) m.2.1.rest m.2.1.priors := by rw [← hkey]; exact hheld
  refine ⟨⟨κ, has, hkey⟩, ?_⟩
  rw [hkey] at rec hk ⊢
  exact (ext κ has p.tape a p.frame p.count p.carry
    ⟨m.2.1.priors, m.2.1.pins, m.2.1.pf, m.2.1.ch, (m.2.1.rest, o)⟩
    rec ⟨sh, key, out, hk, hdyn, hheld', hop'⟩).resolve_left clean

/-- **Pool extraction from the child's extraction and the pool's part.**
    For every experiment `e`: `Extraction` of the closed child verifier
    `P.parts` (knowledge soundness of the Slab proof under the child's key
    and Fiat–Shamir, as for `resolve`) and `Closes` give `PoolExtraction`:
    a held-accepted member with its own opening is an accepted closed child
    proof whose held part is recorded. -/
theorem pool_extraction (k : KeyList ι) (P : Pool A ι H O Pf) (e : Experiment A ι)
    (ext : Extraction k P.parts.verifier e) (closes : Closes P)
    (hPoolBad : ∀ pf ms, P.pool pf ms → P.poolBad pf ms → e.openBad) : PoolExtraction k P e := by
  intro a ps ms pf hF hpool
  by_cases hob : e.openBad
  · exact .inl hob
  rcases pool_extraction_at k P e ext closes hob a ps ms pf hF hpool with hbad | shells
  · exact .inl (hPoolBad _ _ hpool hbad)
  · exact .inr fun p hp => (shells p hp).2

/-- **`Residual.resolve2` from the split.** For every experiment whose
    pooled equations are `P.pooled`: when every child is of a kind the
    registration has and its proposed answers are the exact static answers
    of that kind's maps at its fresh point, the pooled equations of the
    children either trigger `e.openBad` or make each child a shell on its own tape. -/
theorem resolve2_field (k : KeyList ι) (P : Pool A ι H O Pf) (e : Experiment A ι) (hp : e.pooled = P.pooled)
    (hreg : Registered k P.parts) (pext : PoolExtraction k P e) :
    ∀ a (cs : List (Child ι)),
      (∀ c ∈ cs, k.Has c.kind ∧ c.w = (k.of c.kind).weight c.x ∧ c.c = (k.of c.kind).correction c.x) →
      e.pooled ((placed [] cs).map (Child.pending k)) a →
      e.openBad ∨ ∀ q ∈ placed [] cs, e.shell q.1 (k.digest q.2.kind) a q.2.frame q.2.count q.2.carry := by
  intro a cs hcs pool
  rw [hp] at pool
  obtain ⟨ms, pf, hF, hpool⟩ := pool
  have split' := split k P.heldParts hreg
  have hRes := pext a _ ms pf (paired_imp_mem hF fun p hp' m hm => ?_) hpool
  · rcases hRes with hob | hAll
    · exact Or.inl hob
    · exact Or.inr fun q hq => hAll (Child.pending k q) (List.mem_map_of_mem hq)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp'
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
    discharged by `resolve2_field` and `pool_extraction` (routing `P.poolBad`
    into `e.openBad`). -/
theorem tree_residual {Rel : List Word → List Word → List Word → Prop} (perm : List UInt64 → List UInt64)
    (e : Experiment A ι) (P : Pool A ι H O Pf)
    (k : KeyList ι) {deg : Nat} (play : Play ι deg) (St : List Word → Prop)
    (sh ss : List E → A → Frame → Counter → Carry ι → Prop) (t : CycleJoin.Tree) (hd : CycleJoin.Distinct k)
    (hbase : BaseField (leafDigest perm) k play
      (CycleBase.registered (e.verifying P.parts.verifier) (k.digest .base) St sh))
    (hstep : StepField Rel (stepDigest perm) k play
      (CycleStep.withShell (CycleBase.registered (e.verifying P.parts.verifier) (k.digest .base) St sh)
        (k.digest .step) ss))
    (pre : List ι) (hsel : k.sel = pre ++ CycleStep.treeSel) (hp2 : t.j2.geo.Below pre) (hp4 : t.j4.geo.Below pre)
    (jmul : t.j2.c.mulRows = []) (js0 : 0 < t.j2.p.stateOut.length)
    (jlen : t.j2.p.stateIn.length = 2 * t.j2.p.stateOut.length) (jports : ∀ q ∈ t.j2.hs, q.output.length ≤ 17)
    (hk2 : 0 < t.j2.y.copies) (hk4 : 0 < t.j4.y.copies) (h2 : k.fan .closed = t.j2.fan)
    (h4 : k.fan .shared = t.j4.fan) (hg : P.g.Fits) (hgj : t.j2.geo = P.g)
    (hreg : Registered k P.parts) (hp : e.pooled = P.pooled)
    (ext : Extraction k P.parts.verifier
      (CycleJoin.treeExp perm (e.verifying P.parts.verifier) k play St sh ss t P.parts.records))
    (closes : Closes P)
    (hPoolBad : ∀ pf ms, P.pool pf ms → P.poolBad pf ms → e.openBad) :
    Residual Rel (t.j2.J perm) (leafDigest perm) (stepDigest perm) (joinDigest perm) k play
      (CycleJoin.treeExp perm (e.verifying P.parts.verifier) k play St sh ss t P.parts.records) :=
  CycleUnified.tree_residual perm e P.parts k play St sh ss t hd hbase hstep pre hsel hp2 hp4
    jmul js0 jlen jports hk2 hk4 h2 h4 hg hgj hreg ext
    (resolve2_field k P _ hp hreg (pool_extraction k P _ ext closes hPoolBad))

/-! ## Forest-opening pool (`ForestIndex`): `Closes`, `PoolExtraction`, and coin-space bound -/

/-- A held member's committed table and weight map for a `2^k`-table forest opening. -/
structure ForestHeld (ι : Type) where
  table : ι → E
  weight : ι → E

/-- A forest opening transcript over `2^k` tables: batching coin `g`, index-round prover messages
`c0`, `c2`, and `k` index-round coins `r`. -/
structure ForestProof where
  g : E
  c0 : Nat → E
  c2 : Nat → E
  r : Nat → E

private def forestTableAt {ι : Type} (ms : List (Digest × ForestHeld ι × (List E × E))) (i : Nat) :
    ι → E :=
  match ms[i]? with
  | some m => m.2.1.table
  | none => fun _ => 0

private def forestWeightAt {ι : Type} (ms : List (Digest × ForestHeld ι × (List E × E))) (i : Nat) :
    ι → E :=
  match ms[i]? with
  | some m => m.2.1.weight
  | none => fun _ => 0

private def forestClaimAt {ι : Type} (ms : List (Digest × ForestHeld ι × (List E × E))) (i : Nat) : E :=
  match ms[i]? with
  | some m => m.2.2.2
  | none => 0

/-- Concrete `2^k`-table forest opening `Pool` whose `pool` predicate is the combined-table check
of `ForestIndex.forest_claims` and whose `poolBad` predicate is the exact exceptional-coin event
(`ForestIndex.batchExc` or a round `ForestIndex.exc`). -/
def forestPool (A : Type) (k : Nat) (idx : List ι)
    (keyFn : Digest → Option (Shape × Key))
    (heldFn : Digest → ForestHeld ι → List (List E × E) → Prop)
    (recFn : List E → Digest → A → Frame → Counter → Carry ι → ChildProof (ForestHeld ι) → Prop)
    (consts : Consts E) (node : Nat → E) (inv : E → E) (emb : GF2_64 → E) (g : Geo) :
    Pool A ι (ForestHeld ι) E ForestProof where
  key := keyFn
  held := heldFn
  opens _ h o cl := o = ForestRound.pair h.table h.weight idx ∧ o = cl.2
  pool pf ms :=
    ms.length = 2 ^ k ∧
    ForestIndex.claims (Dsig.Sheetpan.ForestSound.sumTo (fun i => pf.g ^ i * forestClaimAt ms i) (2 ^ k))
        pf.c0 pf.c2 pf.r k =
      ForestRound.pair
        (fun x => Dsig.Sheetpan.ForestSound.sumTo
          (fun i => ForestIndex.coef pf.r k i * forestTableAt ms i x) (2 ^ k))
        (fun x => Dsig.Sheetpan.ForestSound.sumTo
          (fun i => ForestIndex.coef pf.r k i * (pf.g ^ i * forestWeightAt ms i x)) (2 ^ k)) idx
  poolBad pf ms :=
    ForestIndex.batchExc (2 ^ k)
      (fun i => ForestRound.pair (forestTableAt ms i) (forestWeightAt ms i) idx)
      (forestClaimAt ms) pf.g = true ∨
    ∃ j, j < k ∧
      ForestIndex.exc (k - 1 - j) idx
        (ForestIndex.after (forestTableAt ms) pf.r j)
        (ForestIndex.after (fun i x => pf.g ^ i * forestWeightAt ms i x) pf.r j)
        (ForestIndex.claims
          (Dsig.Sheetpan.ForestSound.sumTo (fun i => pf.g ^ i * forestClaimAt ms i) (2 ^ k))
          pf.c0 pf.c2 pf.r j)
        (pf.c0 j) (pf.c2 j) (pf.r j) = true
  recorded := recFn
  consts := consts
  node := node
  inv := inv
  emb := emb
  g := g

/-- **`Closes` holds for `forestPool` directly from `ForestIndex.forest_claims`** with zero
undischarged assumptions: every accepted combined-table forest opening either hits an exceptional
batching/index coin (`poolBad`) or certifies every member's individual claim. -/
theorem forest_pool_closes (A : Type) (k : Nat) (idx : List ι)
    (keyFn : Digest → Option (Shape × Key))
    (heldFn : Digest → ForestHeld ι → List (List E × E) → Prop)
    (recFn : List E → Digest → A → Frame → Counter → Carry ι → ChildProof (ForestHeld ι) → Prop)
    (consts : Consts E) (node : Nat → E) (inv : E → E) (emb : GF2_64 → E) (g : Geo) :
    Closes (forestPool A k idx keyFn heldFn recFn consts node inv emb g) := by
  intro pf ms ⟨hlen, hlast⟩
  by_cases hbad : (forestPool A k idx keyFn heldFn recFn consts node inv emb g).poolBad pf ms
  · exact Or.inl hbad
  · refine Or.inr fun m hm => ?_
    have hgb : ForestIndex.batchExc (2 ^ k)
        (fun i => ForestRound.pair (forestTableAt ms i) (forestWeightAt ms i) idx)
        (forestClaimAt ms) pf.g = false := by
      cases h : ForestIndex.batchExc (2 ^ k)
          (fun i => ForestRound.pair (forestTableAt ms i) (forestWeightAt ms i) idx)
          (forestClaimAt ms) pf.g with
      | false => rfl
      | true => exact absurd (Or.inl h) hbad
    have hfresh : ∀ j, j < k →
        ForestIndex.exc (k - 1 - j) idx
          (ForestIndex.after (forestTableAt ms) pf.r j)
          (ForestIndex.after (fun i x => pf.g ^ i * forestWeightAt ms i x) pf.r j)
          (ForestIndex.claims
            (Dsig.Sheetpan.ForestSound.sumTo (fun i => pf.g ^ i * forestClaimAt ms i) (2 ^ k))
            pf.c0 pf.c2 pf.r j)
          (pf.c0 j) (pf.c2 j) (pf.r j) = false := by
      intro j hj
      cases h : ForestIndex.exc (k - 1 - j) idx
          (ForestIndex.after (forestTableAt ms) pf.r j)
          (ForestIndex.after (fun i x => pf.g ^ i * forestWeightAt ms i x) pf.r j)
          (ForestIndex.claims
            (Dsig.Sheetpan.ForestSound.sumTo (fun i => pf.g ^ i * forestClaimAt ms i) (2 ^ k))
            pf.c0 pf.c2 pf.r j)
          (pf.c0 j) (pf.c2 j) (pf.r j) with
      | false => rfl
      | true => exact absurd (Or.inr ⟨j, hj, h⟩) hbad
    have hall := ForestIndex.forest_claims k idx (forestTableAt ms) (forestWeightAt ms)
      (forestClaimAt ms) pf.g pf.c0 pf.c2 pf.r hgb hfresh hlast
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi2k : i < 2 ^ k := hlen ▸ hi
    have heq := hall i hi2k
    have hget : ms[i]? = some (ms[i]'hi) := List.getElem?_eq_getElem hi
    unfold forestTableAt forestWeightAt forestClaimAt at heq
    rw [hget] at heq
    exact ⟨(ms[i]'hi).2.2.2, heq.symm, rfl⟩

private theorem sum_replicate_nat : ∀ (n m : Nat), (List.replicate n m).sum = n * m
  | 0, _ => by simp
  | n + 1, m => by rw [List.replicate_succ, List.sum_cons, sum_replicate_nat n m, Nat.succ_mul, Nat.add_comm]

private theorem tuples_length_pow {α : Type} (S : List α) :
    ∀ k, (Dsig.Piop.Twist.tuples S k).length = S.length ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [Dsig.Piop.Twist.tuples, List.length_flatMap, List.map_const', List.length_map,
      tuples_length_pow S k, sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]

/-- **Coin-space soundness bound for `forestPool` (`forest_pool_bad_count_le`):**
if any member `i < 2^k` of `ms` has a false claim `pair (table i) (weight i) idx ≠ claim i`, then
across `(g, rs) ∈ S × S^k` (against any adaptive prover strategy `play g`), the combined forest
opening accepts on at most `((2^k - 1) + 2 * k) / |S|` of coin pairs, composing
`ForestIndex.batchExc_bound` and `ForestIndex.rounds_count`. -/
theorem forest_pool_bad_count_le (S : List E) (nd : S.Nodup) (k : Nat) (idx : List ι)
    (ms : List (Digest × ForestHeld ι × (List E × E)))
    (hfalse : ∃ i, i < 2 ^ k ∧
      ForestRound.pair (forestTableAt ms i) (forestWeightAt ms i) idx ≠ forestClaimAt ms i)
    (play : E → List E → E × E) :
    let coins := Dsig.Spine.coinPairs S (Dsig.Piop.Twist.tuples S k)
    (coins.filter fun gr => decide
      (ForestIndex.claims
          (Dsig.Sheetpan.ForestSound.sumTo (fun i => gr.1 ^ i * forestClaimAt ms i) (2 ^ k))
          (fun j => (ForestIndex.msgAt (play gr.1) gr.2 j).1)
          (fun j => (ForestIndex.msgAt (play gr.1) gr.2 j).2)
          (ForestIndex.coinAt gr.2) k =
        ForestRound.pair
          (ForestIndex.after (forestTableAt ms) (ForestIndex.coinAt gr.2) k 0)
          (ForestIndex.after (fun i x => gr.1 ^ i * forestWeightAt ms i x)
            (ForestIndex.coinAt gr.2) k 0) idx)).length * S.length ≤
      ((2 ^ k - 1) + 2 * k) * coins.length := by
  intro coins
  let badG : E → Bool :=
    ForestIndex.batchExc (2 ^ k)
      (fun i => ForestRound.pair (forestTableAt ms i) (forestWeightAt ms i) idx)
      (forestClaimAt ms)
  have hB1 : (S.filter badG).length ≤ 2 ^ k - 1 :=
    ForestIndex.batchExc_bound (2 ^ k) _ _ S nd
  have hTwo := Dsig.Spine.two_stage_weighted_le S (Dsig.Piop.Twist.tuples S k) badG
    (fun gr => decide
      (ForestIndex.claims
          (Dsig.Sheetpan.ForestSound.sumTo (fun i => gr.1 ^ i * forestClaimAt ms i) (2 ^ k))
          (fun j => (ForestIndex.msgAt (play gr.1) gr.2 j).1)
          (fun j => (ForestIndex.msgAt (play gr.1) gr.2 j).2)
          (ForestIndex.coinAt gr.2) k =
        ForestRound.pair
          (ForestIndex.after (forestTableAt ms) (ForestIndex.coinAt gr.2) k 0)
          (ForestIndex.after (fun i x => gr.1 ^ i * forestWeightAt ms i x)
            (ForestIndex.coinAt gr.2) k 0) idx))
    (2 ^ k - 1) (2 * k) S.length hB1 (fun g _ hgood => by
      have htot : ForestIndex.total k (forestTableAt ms) (fun i x => g ^ i * forestWeightAt ms i x) idx ≠
          Dsig.Sheetpan.ForestSound.sumTo (fun i => g ^ i * forestClaimAt ms i) (2 ^ k) := by
        intro e
        obtain ⟨i, hi, hne⟩ := hfalse
        have hsum : Dsig.Sheetpan.ForestSound.sumTo
            (fun a => g ^ a * ForestRound.pair (forestTableAt ms a) (forestWeightAt ms a) idx) (2 ^ k) =
            Dsig.Sheetpan.ForestSound.sumTo (fun a => g ^ a * forestClaimAt ms a) (2 ^ k) := by
          rw [← e, ForestIndex.total]
          exact Dsig.Sheetpan.ForestSound.sumTo_congr fun a _ =>
            (ForestIndex.pair_scale (forestTableAt ms a) (forestWeightAt ms a) (g ^ a) idx).symm
        have hb : badG g = true := by
          simp only [badG, ForestIndex.batchExc, Bool.and_eq_true, List.any_eq_true,
            List.mem_range, decide_eq_true_eq]
          exact ⟨⟨i, hi, hne⟩, hsum⟩
        rw [hgood] at hb
        exact Bool.false_ne_true hb
      have hrc := ForestIndex.rounds_count S nd k idx (forestTableAt ms)
        (fun i x => g ^ i * forestWeightAt ms i x) _ (play g) htot
      rwa [tuples_length_pow])
  rw [Dsig.Spine.length_coinPairs]
  have hrhs : ((2 ^ k - 1) * S.length + S.length * (2 * k)) * (Dsig.Piop.Twist.tuples S k).length =
      ((2 ^ k - 1) + 2 * k) * (S.length * (Dsig.Piop.Twist.tuples S k).length) := by
    rw [Nat.mul_comm S.length (2 * k), ← Nat.add_mul, Nat.mul_assoc]
  exact hrhs ▸ hTwo

/-- One forest proof yields the registered application history of every child, unless
that very proof and list hit an exceptional forest coin. The child's own extraction and
residual laws are hypotheses, as in `induction_at`. Its last carry must hold and its fold
tape must be clean. No global existential over unrelated forest openings is used. -/
theorem forest_pool_extraction (A : Type) (k : Nat) (idx : List ι)
    (kl : KeyList ι)
    (keyFn : Digest → Option (Shape × Key))
    (heldFn : Digest → ForestHeld ι → List (List E × E) → Prop)
    (recFn : List E → Digest → A → Frame → Counter → Carry ι → ChildProof (ForestHeld ι) → Prop)
    (consts : Consts E) (node : Nat → E) (inv : E → E) (emb : GF2_64 → E) (g : Geo)
    {R : List Word → List Word → List Word → Prop}
    {J : List Word → List Word → List Word → List Word → Prop}
    {L : Leaf} {C : Compress} {G : Combine} {deg : Nat} {play : Play ι deg}
    (e : Experiment A ι) (laws : Residual R J L C G kl play e) (clean : ¬ e.openBad)
    (a : A) (ps : List (Pending ι)) (ms : List (Member (ForestHeld ι))) (pf : ForestProof)
    (last : ∀ p ∈ ps, p.carry.Holds kl.blended)
    (folds : ∀ p ∈ ps, ¬ Leak (budget deg) play kl.blended p.tape) :
    let P := forestPool A k idx keyFn heldFn recFn consts node inv emb g
    Extraction kl P.parts.verifier e →
    Paired (fun p m => ∃ κ, kl.Has κ ∧ p.key = kl.digest κ ∧ m.1 = p.key ∧
      P.recorded p.tape p.key a p.frame p.count p.carry m.2.1 ∧ P.heldAccepts p.key m.2.1 m.2.2) ps ms →
    P.pool pf (opened ms) →
    P.poolBad pf (opened ms) ∨ ∀ p ∈ ps,
      e.shell p.tape p.key a p.frame p.count p.carry ∧
      History R J L C G kl e a p.tape p.count p.frame p.carry ∧
      ∃ log : Log, log.size = value p.count ∧ Run R J (e.start a) log p.frame.state ∧
        log.digest L C G = p.frame.digest := by
  intro P ext paired accepted
  have closes := forest_pool_closes A k idx keyFn heldFn recFn consts node inv emb g
  rcases pool_extraction_at kl P e ext closes clean a ps ms pf paired accepted with bad | shells
  · exact .inl bad
  refine .inr fun p hp => ?_
  obtain ⟨⟨κ, has, key⟩, shell⟩ := shells p hp
  refine ⟨shell, ?_⟩
  rw [key] at shell
  have history := induction_at laws clean a p.tape κ p.count p.frame p.carry has shell
    (last p hp) (folds p hp)
  exact ⟨history, history.reaches.2⟩

/-- A single table needs no index rounds. Its actual claim passes and changing just
the claimed value is rejected, for every choice of the transcript. -/
#tooth tooth_forest_changed_claim :
    ∀ (idx : List ι) (keyFn : Digest → Option (Shape × Key))
      (heldFn : Digest → ForestHeld ι → List (List E × E) → Prop)
      (recFn : List E → Digest → A → Frame → Counter → Carry ι → ChildProof (ForestHeld ι) → Prop)
      (consts : Consts E) (node : Nat → E) (inv : E → E) (emb : GF2_64 → E) (g : Geo)
      (pf : ForestProof) (d : Digest) (h : ForestHeld ι) (point : List E) (v : E),
    let P := forestPool A 0 idx keyFn heldFn recFn consts node inv emb g
    let actual := ForestRound.pair h.table h.weight idx
    P.pool pf [(d, h, point, actual)] ∧
      (v ≠ actual → ¬ P.pool pf [(d, h, point, v)]) := by
  intro idx keyFn heldFn recFn consts node inv emb g pf d h point v P actual
  have hz : ∀ x : E, 0 + x = x := by intro x; grind
  simp [P, actual, forestPool, ForestIndex.claims, Dsig.Sheetpan.ForestSound.sumTo,
    ForestIndex.coef, Dsig.Sheetpan.ForestSound.prodTo, forestClaimAt, forestTableAt, forestWeightAt,
    Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.one_mul, hz]

/-- An experiment of one submitted opening. Another transcript or another
ordered list cannot discharge the pool check of this experiment. -/
def Pool.atOpening (P : Pool A ι H O Pf) (pf : Pf) (ms : List (Digest × H × (List E × E))) :
    Pool A ι H O Pf :=
  { P with pool := fun q ns => q = pf ∧ ns = ms ∧ P.pool q ns }

/-- A producer for applications that read the table value from the statement.
The wiring hypothesis concerns only the held verifier's claimed scalar. Extraction
identifies it with the actual table pairing, for this proof and these members. -/
theorem forest_value_extraction (A : Type) (k : Nat) (idx : List ι)
    (kl : KeyList ι)
    (keyFn : Digest → Option (Shape × Key))
    (heldFn : Digest → ForestHeld ι → List (List E × E) → Prop)
    (recFn : List E → Digest → A → Frame → Counter → Carry ι → ChildProof (ForestHeld ι) → Prop)
    (consts : Consts E) (node : Nat → E) (inv : E → E) (emb : GF2_64 → E) (g : Geo)
    (start : A → List Word → Prop) (claim : A → Frame → E)
    (pf : ForestProof) (ms : List (Digest × ForestHeld ι × (List E × E))) :
    let P := forestPool A k idx keyFn heldFn recFn consts node inv emb g
    let Q := P.atOpening pf ms
    let e : Experiment A ι := {
      start := start
      shell := fun tape d a f n y =>
        ∃ π, recFn tape d a f n y π ∧ ForestRound.pair π.rest.table π.rest.weight idx = claim a f
      pending := Q.parts.verifier.pending
      pooled := Q.pooled
      openBad := P.poolBad pf ms
    }
    (∀ tape d a f n y π cl, recFn tape d a f n y π → P.heldAccepts d π cl → cl.2 = claim a f) →
    Extraction kl Q.parts.verifier e ∧ PoolExtraction kl Q e := by
  intro P Q e wired
  have ext : Extraction kl Q.parts.verifier e := by
    intro κ _ tape a f n y π rec acc
    obtain ⟨sh, key, out, hk, dyn, held, paired, val⟩ := acc
    have eq := wired tape (kl.digest κ) a f n y (heldOf π) (out.rho, out.tableVal)
      rec ⟨sh, key, out, hk, dyn, held, rfl⟩
    exact .inr ⟨heldOf π, rec, paired.symm.trans (val.trans eq)⟩
  have closes : Closes Q := fun q ns ok =>
    forest_pool_closes A k idx keyFn heldFn recFn consts node inv emb g q ns ok.2.2
  refine ⟨ext, pool_extraction kl Q e ext closes ?_⟩
  intro q ns ok bad
  change q = pf ∧ ns = ms ∧ P.pool q ns at ok
  obtain ⟨rfl, rfl, _⟩ := ok
  exact bad

/-- With two zero tables, the clean claim list passes. Another accepted list
at the same transcript has a bad batching coin. Only the latter is exceptional. -/
#tooth tooth_bad_opening_is_local :
    ∀ (keyFn : Digest → Option (Shape × Key))
      (heldFn : Digest → ForestHeld ι → List (List E × E) → Prop)
      (recFn : List E → Digest → A → Frame → Counter → Carry ι → ChildProof (ForestHeld ι) → Prop)
      (consts : Consts E) (node : Nat → E) (inv : E → E) (emb : GF2_64 → E) (g : Geo)
      (d : Digest),
    let P := forestPool A 1 [0] keyFn heldFn recFn consts node inv emb g
    let pf : ForestProof := ⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩
    let tab : ForestHeld ι := ⟨fun _ => 0, fun _ => 0⟩
    let row := fun v : E => (d, tab, [(0 : E)], v)
    let good := [row 0, row 0]
    let other := [row 0, row 1]
    P.pool pf good ∧ ¬ P.poolBad pf good ∧ P.pool pf other ∧ P.poolBad pf other ∧
      ¬ (P.atOpening pf good).pool pf other := by
  intro keyFn heldFn recFn consts node inv emb g d P pf tab row good other
  have ne : (0 : E) ≠ 1 := by decide
  have zeroMul : ∀ x : E, 0 * x = 0 := by intro x; grind
  have mulZero : ∀ x : E, x * 0 = 0 := by intro x; grind
  have zeroAdd : ∀ x : E, 0 + x = x := by intro x; grind
  have h0 : (0 : E) ^ 1 = 0 := by grind
  have pass : ∀ v, P.pool pf [row 0, row v] := by
    intro v
    simp [P, forestPool, pf, row, tab, forestClaimAt, forestTableAt, forestWeightAt, ForestIndex.claims,
      ForestRound.pair, ForestRound.sent, Dsig.Sheetpan.ForestSound.sumTo, h0, zeroMul, mulZero, zeroAdd]
  refine ⟨pass _, ?_, pass _, Or.inl ?_, fun eq => ?_⟩
  · have one : List.range 2 = [0, 1] := by decide
    simp [P, forestPool, good, pf, row, tab, forestClaimAt, forestTableAt, forestWeightAt, ForestIndex.batchExc,
      ForestIndex.exc, ForestIndex.total, ForestIndex.after, ForestIndex.claims, ForestRound.pair,
      List.any_eq_true, one, Dsig.Sheetpan.ForestSound.sumTo, mulZero, zeroAdd]
  · simp [other, pf, row, tab, forestClaimAt, forestTableAt, forestWeightAt, ForestIndex.batchExc,
      ForestRound.pair, show List.range 2 = [0, 1] by decide, Dsig.Sheetpan.ForestSound.sumTo,
      ne, h0, zeroMul, mulZero, zeroAdd]
  · have same : other = good := eq.2.1
    exact ne (congrArg (fun l => l.2.2.2) (List.cons.inj (List.cons.inj same).2).1).symm

#assert_std_axioms forest_value_extraction tooth_bad_opening_is_local
  paired_mem paired_imp_mem pool_extraction_at pool_extraction resolve2_field tree_residual
  forest_pool_closes forest_pool_bad_count_le forest_pool_extraction tooth_forest_changed_claim

end PanZk.Zkvm.CyclePool

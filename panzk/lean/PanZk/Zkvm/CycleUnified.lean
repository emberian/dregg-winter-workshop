import PanZk.Zkvm.CycleResolve
import PanZk.Zkvm.KeyWeightDegree
import Dsig.Verifier.UnifiedDyn

/-! # A cycle child's verifier with its unified argument in split form

A cycle child is verified by its KeccakCo GKR, its PointerLinkCo lookup, its
`UnifiedStepCo` argument (whose prior claims are those coprocessors' claims)
and the BinPcs opening of the unified argument's table claim. Only the
unified argument reads the child key's static values, and those are what the
cycle carries as a claim: `Maps::at` evaluates `KeyWeight.Key.weight` and
`Key.correction` of each registered key at the fresh point.

* `Key.cycle`: the point maps `Maps::weigh` reads a key at, `Key.point` of
  the fresh point's first `nq` coordinates and of `Maps::power`'s three
  ladders (each a tapped coordinate followed by the ladder coordinates).
  `cycle_at`: at a fresh point of the geometry over queried coordinates `q`
  (`CycleStep.Fresh`), those maps read the key at `native` of `q`.
* `native`: `KeyWeight.Key.point` at coordinates, each ladder the
  successive squares of the coordinate at a tapped position (`alpha_in`, the
  transcript's `zeta`, the squeeze's `zeta`). At the key's own positions
  (`Key.taps`) it is where the native verifier reads the static values.
* `Parts`: the child verifier with the unified argument's proof-dependent
  part `Dsig.Verifier.UnifiedDyn.dyn` and the rest (`rest`: the other
  coprocessors, which yield the prior claims, and the opening of the table
  claim) as a parameter, the child key of each digest (`key`) and the
  registration's geometry (`g`).
* `Parts.verifier`: the `CycleResolve.ChildVerifier`. `dyn`: the unified
  argument's `dyn` at the proposed answers, the key's point maps at the
  fresh point equal to `native` at the geometry's positions and `dyn`'s
  coordinates, and the rest. `accepts`: the unified argument's `dyn` at the
  static values read at `native` at the key's positions, and the rest.
* `Parts.records`: what a parent's table records of a child for this
  verifier (`CycleStep.Records`); `Parts.reads`: it gives the verifier's
  child equations at every fresh point of the geometry over the recorded
  queried coordinates (`CycleStep.Reads`), so the Step and Join keys' rows
  (`CycleStep.fresh_of_bind`) supply the point part of `pending`.
* `split`: `CycleResolve.Split` for that verifier, for every key list whose
  maps at each registered kind are the static values of the child key with
  that kind's digest at its point maps, with the key's tapped positions the
  geometry's (`Registered`).
* `chain_reaches`, `tree_residual`: `CycleResolve`'s with the split
  discharged and the Step and Join shells recording `Parts.records`.

Who discharges what. `Registered` is how the registration is built: the
receiver's maps are `Key.maps` of the decoded registered keys at
`Key.cycle`, the point `Maps::weigh` reads, which `KeyWeightCMain.compiled_eq`
proves the compiled `KeyWeightC` computes; the tapped positions of every
registered key are `Maps.taps` (`indices` over `Query::new`'s order).
`Geo.Fits` and that every key's geometry is `g` are `cycle.rs` `Form` and
`prepare` (`m.taps != taps` is refused). `rest` is a parameter until the
other coprocessors' and the opening's proof-dependent parts are Lean
definitions. Of `Parts.records`, still recorded rather than read from the
parent's rows: `recorded` (which child proof the table holds), that the
child verifier's challenges are the queried coordinates (`o.coords = q`:
the in-circuit transcript, hand-written Rust in `standard_unified.rs`), that
`UnifiedDyn.dyn` accepts (its FFT-GKR rounds and finals and its two round
chains have Lean templates, `FftSound.verifies_rows`,
`ChainSound.deg3_chain`, `deg2_chain`, whose cells are not yet segments of
the Step and Join keys' tables; the outer terminal check, the inner target
and the final check are `standard_claims.rs` rows, which the sp-pieces seat
lowers) and `rest` (leanverifier's per coprocessor).
`Extraction` remains knowledge soundness and Fiat–Shamir.
-/

namespace PanZk.Zkvm.CycleUnified

open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter PanZk.Zkvm.CycleWork PanZk.Zkvm.LineFold
open PanZk.Zkvm.CycleResolve PanZk.Zkvm.KeyWeight PanZk.Zkvm.KeyWeightDegree
open PanZk.Zkvm.CycleBase (ι)
open PanZk.Zkvm.CycleStep (StepKey chained chainSel Geo Fresh coord Records Reads)
open PanZk.Zkvm.CycleLanes (Hashed)
open Dsig.Verifier.UnifiedDyn (Shape Out)
open Dsig.BinField

set_option autoImplicit false

/-- `[a, a^2, a^4, …]`, `n` entries. -/
def squares (a : E) (n : Nat) : List E := (List.range n).map fun k => a ^ 2 ^ k

/-- Where `alpha_in`, the transcript's `zeta` and the squeeze's `zeta` are in
    the coordinates of `Key.point`. -/
def _root_.PanZk.Zkvm.KeyWeight.Key.taps (k : Key) : Nat × Nat × Nat :=
  let (rv, lv, pv) := k.linkDims
  let o5 := k.maxOuter + k.fft.dFinal + k.fft.batchVars + k.fft.finalVars + k.layout.bitVars
  let gb := o5 + 1 + (if k.words.isEmpty then 0 else 1)
  let tb := gb + (if k.exts.isEmpty then 0 else 1)
  let bt := tb + (if k.exts.isEmpty then 0 else 9 + k.maxSlot + k.maxLane) + 6 + rv + lv + pv
  (o5, bt + 2, bt + 4)

/-- The point a key's static values are read at from coordinates `coords`:
    ladders of 8, `lift` and 16 entries that are the successive squares of
    the coordinates at the tapped positions `t`. -/
def native (k : Key) (t : Nat × Nat × Nat) (lift : Nat) (coords : List E) : Point E :=
  k.point coords (squares (coords.getD t.1 0) 8) (squares (coords.getD t.2.1 0) lift)
    (squares (coords.getD t.2.2 0) 16)

/-! ## The point maps of `Maps::power` -/

/-- Coordinate `j` of the fresh point, a map of degree one. -/
def coordCo (j : Nat) : Co ι := (fun x => coord x j, 1)

/-- The first `n` coordinates. -/
def coordsCo (n : Nat) : List (Co ι) := (List.range n).map coordCo

/-- A ladder of `Maps::power`: the tapped coordinate, then `sq` ladder
    coordinates from `first`. -/
def ladderCo (tap first sq : Nat) : List (Co ι) := coordCo tap :: (List.range sq).map fun k => coordCo (first + k)

/-- The zero map, `Key.point`'s default at maps. -/
@[instance_reducible] def coZero : OfNat (Co ι) 0 := ⟨zeroCo⟩

/-- **The point maps `Maps::weigh` reads key `k` at** (`Maps::power`):
    `Key.point` of the first `g.nq` coordinates and the three ladders. -/
def _root_.PanZk.Zkvm.KeyWeight.Key.cycle (k : Key) (g : Geo) : Point (Co ι) :=
  @Key.point (Co ι) coZero k (coordsCo g.nq) (ladderCo (g.tap 0) (g.first 0) (g.sq 0))
    (ladderCo (g.tap 1) (g.first 1) (g.sq 1)) (ladderCo (g.tap 2) (g.first 2) (g.sq 2))

/-- `Key.point` of maps, read at `x`, is `Key.point` of their values. -/
theorem point_at (k : Key) (cs al ze sq : List (Co ι)) (x : ι → E) :
    (@Key.point (Co ι) coZero k cs al ze sq).at x = k.point (vals cs x) (vals al x) (vals ze x) (vals sq x) := by
  have hs : ∀ a n, vals (slice cs a n) x = slice (vals cs x) a n := by
    intro a n; simp [vals, slice, List.map_take, List.map_drop]
  have hg : ∀ i, (cs.getD i (@OfNat.ofNat (Co ι) 0 coZero)).1 x = (vals cs x).getD i 0 := by
    intro i
    simp only [vals, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases cs[i]? <;> rfl
  rcases h : k.linkDims with ⟨rv, lv, pv⟩
  simp only [Key.point, h, KeyWeight.Point.at, hs, hg]

theorem squares_succ (a : E) (n : Nat) : squares a (n + 1) = a :: (List.range n).map fun k => a ^ 2 ^ (k + 1) := by
  simp only [squares, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero,
    Lean.Grind.Semiring.pow_one]
  rfl

/-- At a fresh point, a ladder's maps are the successive squares of the
    tapped coordinate. -/
theorem vals_ladder {g : Geo} {q : List E} {x : ι → E} (hf : Fresh g q x) (i : Nat) (hi : i < 3) :
    vals (ladderCo (g.tap i) (g.first i) (g.sq i)) x = squares (coord x (g.tap i)) (g.sq i + 1) := by
  rw [squares_succ]
  simp only [ladderCo, coordCo, vals, List.map_cons, List.map_map, Function.comp_def]
  congr 1
  exact List.map_congr_left fun k hk => hf.ladder i hi k (List.mem_range.1 hk)

/-- At a fresh point, its first `g.nq` coordinates are the queried ones. -/
theorem vals_coords {g : Geo} {q : List E} {x : ι → E} (hf : Fresh g q x) : vals (coordsCo g.nq) x = q := by
  apply List.ext_getElem
  · simp [coordsCo, hf.len]
  · intro j h1 h2
    simp only [coordsCo, vals, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply, coordCo]
    rw [hf.coords j (by simpa [coordsCo] using h1), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

/-- **The point maps at a fresh point.** For every key, every geometry that
    fits and every fresh point of it over queried coordinates `q`, the maps
    `Maps::weigh` reads the key at give `native` of `q` at the geometry's
    tapped positions. -/
theorem cycle_at (k : Key) {g : Geo} (hg : g.Fits) {q : List E} {x : ι → E} (hf : Fresh g q x) :
    (k.cycle g).at x = native k g.taps3 g.lift q := by
  have t0 : coord x (g.tap 0) = q.getD g.tap0 0 := hf.coords _ hg.tap0
  have t1 : coord x (g.tap 1) = q.getD g.tap1 0 := hf.coords _ hg.tap1
  have t2 : coord x (g.tap 2) = q.getD g.tap2 0 := hf.coords _ hg.tap2
  have l1 : g.sq 1 + 1 = g.lift := by have := hg.lift; simp only [Geo.sq]; omega
  rw [Key.cycle, point_at, vals_coords hf, vals_ladder hf 0 (by decide), vals_ladder hf 1 (by decide),
    vals_ladder hf 2 (by decide), t0, t1, t2, l1]
  rfl

/-- A child proof as the child verifier reads it: the prior claims, the
    statement's pinned words, the unified argument's proof and challenges, and
    the rest. -/
structure ChildProof (Q : Type) where
  priors : List (List E × E)
  /-- The child statement's words at the key's dynamic positions. -/
  pins : List GF2_64
  pf : Dsig.Verifier.UnifiedDyn.Proof E
  ch : Nat → E
  rest : Q

/-- **A cycle child's verifier, the unified argument in split form.** -/
structure Parts (A ι Q : Type) where
  /-- The child key of digest `d`: the unified argument's shape and its
      static key (`decKey` of the registered words). -/
  key : Digest → Option (Shape × Key)
  /-- The other coprocessors, which yield the prior claims, and the opening
      of the table claim, under the key of digest `d`. -/
  rest : Digest → Q → List (List E × E) → List E × E → Prop
  /-- Which child proof a parent's table records (`ChildVerifier.recorded`). -/
  recorded : List E → Digest → A → Frame → Counter → Carry ι → ChildProof Q → Prop
  consts : Consts E
  node : Nat → E
  inv : E → E
  emb : GF2_64 → E
  /-- The registration's fresh-point geometry (`Form`, `Maps::power`). -/
  g : Geo

variable {A Q : Type}

/-- The `ChildVerifier` of `V`. -/
def Parts.verifier (V : Parts A ι Q) : ChildVerifier A ι where
  Proof := ChildProof Q
  recorded := V.recorded
  dyn d π x w c := ∃ sh k o, V.key d = some (sh, k) ∧
    Dsig.Verifier.UnifiedDyn.dyn V.node V.inv V.emb sh π.priors π.pins π.pf π.ch c w = some o ∧
    (k.cycle V.g).at x = native k V.g.taps3 V.g.lift o.coords ∧ V.rest d π.rest π.priors (o.rho, o.tableVal)
  accepts d π := ∃ sh k o, V.key d = some (sh, k) ∧
    Dsig.Verifier.UnifiedDyn.dyn V.node V.inv V.emb sh π.priors π.pins π.pf π.ch
      (k.correction V.consts (native k k.taps V.g.lift o.coords))
      (k.weight V.consts (native k k.taps V.g.lift o.coords)) = some o ∧
    V.rest d π.rest π.priors (o.rho, o.tableVal)

/-- **What a parent's table records of a child for `V`** (`CycleStep.Records`):
    a recorded child proof whose unified argument's proof-dependent part
    accepts at the proposed answers, whose challenges at the query's
    positions are the queried coordinates `q` the parent's main segment
    holds, and whose other coprocessors and opening accept. -/
def Parts.records (V : Parts A ι Q) : Records A :=
  fun tape d a f n y q w c => ∃ π, V.recorded tape d a f n y π ∧ ∃ sh k o, V.key d = some (sh, k) ∧
    Dsig.Verifier.UnifiedDyn.dyn V.node V.inv V.emb sh π.priors π.pins π.pf π.ch c w = some o ∧
    o.coords = q ∧ V.rest d π.rest π.priors (o.rho, o.tableVal)

/-- **The point part of `pending` from the rows.** For every geometry that
    fits, what `Parts.records` records of a child gives the child equations
    of `V.verifier` at every fresh point of the geometry over the recorded
    queried coordinates: the key's point maps there read `native` of the
    child verifier's coordinates (`cycle_at`). `hg` is the registration's
    geometry (`cycle.rs` `Form`, `indices`). -/
theorem Parts.reads (V : Parts A ι Q) (hg : V.g.Fits) : Reads V.g V.records V.verifier.pending := by
  intro tape d a f n y q x w c hf hr
  obtain ⟨π, rec, sh, k, o, hk, hdyn, hq, hrest⟩ := hr
  refine ⟨π, rec, sh, k, o, hk, hdyn, ?_, hrest⟩
  rw [cycle_at k hg hf, hq]

/-- At every registered kind whose digest names a child key, the key list's
    maps are the static values of that key at the point maps `Maps::weigh`
    uses (`Key.cycle`), and that key's tapped positions are the geometry's.
    A kind whose digest names no key (a tree registration without a Step
    key) constrains nothing: no child is accepted under it. -/
def Registered (k : KeyList ι) (V : Parts A ι Q) : Prop :=
  ∀ κ, k.Has κ → ∀ sh key, V.key (k.digest κ) = some (sh, key) → key.taps = V.g.taps3 ∧
    k.of κ = key.maps V.consts (key.cycle V.g)

/-- **The split of a cycle child's verifier.** For a registration whose maps
    are its keys' static values (`Registered`), the unified argument's
    proof-dependent part at the exact static answers of a registered kind, at
    a fresh point whose maps read the key at `dyn`'s coordinates with squared
    ladders, is acceptance under that kind's digest. -/
theorem split (k : KeyList ι) (V : Parts A ι Q) (h : Registered k V) : Split k V.verifier := by
  intro κ has π x hd
  obtain ⟨sh, key, o, hk, hdyn, hx, hr⟩ := hd
  obtain ⟨ht, hm⟩ := h κ has sh key hk
  rw [← ht] at hx
  have hw : (k.of κ).weight x = key.weight V.consts (native key key.taps V.g.lift o.coords) := by
    rw [hm]; show key.weight V.consts ((key.cycle V.g).at x) = _; rw [hx]
  have hc : (k.of κ).correction x = key.correction V.consts (native key key.taps V.g.lift o.coords) := by
    rw [hm]; show key.correction V.consts ((key.cycle V.g).at x) = _; rw [hx]
  rw [hw, hc] at hdyn
  exact ⟨sh, key, o, hk, hdyn, hr⟩

/-- **A chain receipt with the unified split discharged.**
    `CycleResolve.chain_reaches` for the child verifier of `V`, with the Step
    shells recording `V.records`.
    Hypotheses: `hreg` (`Registered`, how the registration is built), `hg`
    and `hgeo` (the registration's geometry fits and is the Step key's:
    `cycle.rs` `Form`, `prepare`), `ext` (`Extraction`: knowledge soundness
    of the Slab proof under the child's key and Fiat–Shamir for its
    transcript), and those of `CycleResolve.chain_residual` for the keys. -/
theorem chain_reaches {G : Combine} (perm : List UInt64 → List UInt64) (V : Parts A ι Q)
    (k : KeyList ι) (p : Play ι) (St : List Word → Prop) (b : CycleBase.BaseKey) (sk : StepKey)
    (hst : ∀ s, b.Allows perm s → St s) (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0)
    (hne : k.digest .base ≠ k.digest .step) (hsel : k.sel = chainSel)
    (hmul : sk.c.mulRows = []) (hk1 : sk.y.copies = 1) (hs0 : 0 < sk.p.stateOut.length)
    (hlen : sk.p.stateIn.length = sk.p.stateOut.length) (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (hg : V.g.Fits) (hgeo : sk.geo = V.g)
    (hreg : Registered k V) (ext : Extraction k V.verifier (chained perm V.verifier.alone k p St b sk V.records))
    {a : A} {f : Frame} {κ : Kind} {count : Counter} {coins : List E}
    (ok : Decision k (chained perm V.verifier.alone k p St b sk V.records) a f κ count coins)
    (clean : ¬ Failure (chained perm V.verifier.alone k p St b sk V.records) (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) (fun _ _ _ _ => False)
      (leafDigest perm) (stepDigest perm) G k p κ count coins) :
    ∃ s es, St s ∧ es.length = value count ∧
      Executed (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) s es f.state ∧
      rolling (stepDigest perm) (leafDigest perm s) es = f.digest :=
  PanZk.Zkvm.CycleResolve.chain_reaches perm V.verifier k p St b sk V.records hst hs hwidth hne hsel hmul hk1 hs0
    hlen hports (hgeo ▸ hg) (hgeo ▸ V.reads hg) (split k V hreg) ext ok clean

/-- **`Residual` for a tree registration with the unified split discharged.**
    `CycleResolve.tree_residual` for the child verifier of `V`, with the Join
    shells recording `V.records`: `resolve2` (the shared opening's split)
    remains a hypothesis, `Split` is `split`.
    Hypotheses: `hreg`, `hg`, `ext` as in `chain_reaches`; `hgj` (the Join
    key's geometry is the registration's); `hbase`, `hstep`, `r2` and the
    Join key facts as in `CycleResolve.tree_residual`. For the four keys'
    registration `hstep` is `CycleStep.step_field` at `V.records`, its
    geometry facts `sk.geo = V.g` and `V.reads`. -/
theorem tree_residual {Rel : List Word → List Word → List Word → Prop} (perm : List UInt64 → List UInt64)
    (e : Experiment A ι) (V : Parts A ι Q)
    (k : KeyList ι) {deg : Nat} (play : Play ι deg) (St : List Word → Prop)
    (sh ss : List E → A → Frame → Counter → Carry ι → Prop) (t : CycleJoin.Tree) (hd : CycleJoin.Distinct k)
    (hbase : BaseField (leafDigest perm) k play
      (CycleBase.registered (e.verifying V.verifier) (k.digest .base) St sh))
    (hstep : StepField Rel (stepDigest perm) k play
      (CycleStep.withShell (CycleBase.registered (e.verifying V.verifier) (k.digest .base) St sh) (k.digest .step) ss))
    (pre : List ι) (hsel : k.sel = pre ++ CycleStep.treeSel) (hp2 : t.j2.geo.Below pre) (hp4 : t.j4.geo.Below pre)
    (jmul : t.j2.c.mulRows = []) (js0 : 0 < t.j2.p.stateOut.length)
    (jlen : t.j2.p.stateIn.length = 2 * t.j2.p.stateOut.length) (jports : ∀ q ∈ t.j2.hs, q.output.length ≤ 17)
    (hk2 : 0 < t.j2.y.copies) (hk4 : 0 < t.j4.y.copies) (h2 : k.fan .closed = t.j2.fan)
    (h4 : k.fan .shared = t.j4.fan) (hg : V.g.Fits) (hgj : t.j2.geo = V.g)
    (hreg : Registered k V)
    (ext : Extraction k V.verifier (CycleJoin.treeExp perm (e.verifying V.verifier) k play St sh ss t V.records))
    (r2 : ∀ a (cs : List (Child ι)),
      (∀ c ∈ cs, k.Has c.kind ∧ c.w = (k.of c.kind).weight c.x ∧ c.c = (k.of c.kind).correction c.x) →
      (CycleJoin.treeExp perm (e.verifying V.verifier) k play St sh ss t V.records).pooled
        ((placed [] cs).map (Child.pending k)) a →
      (CycleJoin.treeExp perm (e.verifying V.verifier) k play St sh ss t V.records).openBad ∨
        ∀ q ∈ placed [] cs,
          (CycleJoin.treeExp perm (e.verifying V.verifier) k play St sh ss t V.records).shell q.1 (k.digest q.2.kind) a
            q.2.frame q.2.count q.2.carry) :
    Residual Rel (t.j2.J perm) (leafDigest perm) (stepDigest perm) (joinDigest perm) k play
      (CycleJoin.treeExp perm (e.verifying V.verifier) k play St sh ss t V.records) :=
  PanZk.Zkvm.CycleResolve.tree_residual perm e V.verifier k play St sh ss t V.records hd hbase hstep pre hsel hp2 hp4
    jmul js0 jlen jports hk2 hk4 h2 h4 (hgj ▸ hg) (hgj ▸ V.reads hg) (split k V hreg) ext r2

#assert_std_axioms point_at squares_succ vals_ladder vals_coords cycle_at Parts.reads split chain_reaches
  tree_residual

end PanZk.Zkvm.CycleUnified

import PanZk.Zkvm.CycleResolve
import PanZk.Zkvm.KeyWeightDegree
import Dsig.Verifier.UnifiedDyn

/-! # A cycle child's verifier with its unified argument in split form

A cycle child is verified by its KeccakCo GKR, its SelfShoutCo lookup, its
`UnifiedStepCo` argument (whose prior claims are those coprocessors' claims)
and the BinPcs opening of the unified argument's table claim. Only the
unified argument reads the child key's static values, and those are what the
cycle carries as a claim: `Maps::at` evaluates `KeyWeight.Key.weight` and
`Key.correction` of each registered key at the fresh point.

* `Parts`: the child verifier with the unified argument's proof-dependent
  part `Dsig.Verifier.UnifiedDyn.dyn` and the rest (`rest`: the other
  coprocessors, which yield the prior claims, and the opening of the table
  claim) as a parameter, the child key of each digest (`key`) and the point
  maps of `Maps::at` (`point`).
* `native`: `KeyWeight.Key.point` at the coordinates `dyn` returns, each
  ladder the successive squares of its tapped coordinate (`alpha_in`, the
  transcript's `zeta`, the squeeze's `zeta`): where the native verifier
  reads the static values.
* `Parts.verifier`: the `CycleResolve.ChildVerifier`. `dyn`: the unified
  argument's `dyn` at the proposed answers, the fresh point's coordinates
  read by the key's point maps equal to `native` at `dyn`'s points, and the
  rest. `accepts`: the unified argument's `dyn` at the static values read at
  `native`, and the rest.
* `split`: `CycleResolve.Split` for that verifier, for every key list whose
  maps at each registered kind are the static values of the child key with
  that kind's digest (`Registered`).
* `chain_reaches`: `CycleResolve.chain_reaches` with the split discharged.

Who discharges what. `Registered` is how the registration is built: the
receiver's maps are `Key.maps` of the decoded registered keys at the point
maps `Maps::weigh` uses, which `KeyWeightCMain.compiled_eq` proves the
compiled `KeyWeightC` computes. `rest` is a parameter until the other
coprocessors' and the opening's proof-dependent parts are Lean definitions.
That the fresh point's coordinates are `dyn`'s points with squared ladders
is what the Step key's rows give (`LineSound.bound` ties the queried
coordinates to the child verifier's cells, `LineSound.ladders` squares the
ladders); no theorem yet derives a shell's `pending` from them.
`Extraction` remains knowledge soundness and Fiat–Shamir.
-/

namespace PanZk.Zkvm.CycleUnified

open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter PanZk.Zkvm.CycleWork PanZk.Zkvm.LineFold
open PanZk.Zkvm.CycleResolve PanZk.Zkvm.KeyWeight PanZk.Zkvm.KeyWeightDegree
open PanZk.Zkvm.CycleBase (ι)
open PanZk.Zkvm.CycleStep (StepKey chained chainSel)
open PanZk.Zkvm.CycleLanes (Hashed)
open Dsig.Verifier.UnifiedDyn (Shape Out)
open Dsig.BinField

set_option autoImplicit false

/-- `[a, a^2, a^4, …]`, `n` entries. -/
def squares (a : E) : Nat → List E
  | 0 => []
  | n + 1 => a :: squares (a * a) n

/-- Where `alpha_in`, the transcript's `zeta` and the squeeze's `zeta` are in
    the coordinates of `Key.point`. -/
def _root_.PanZk.Zkvm.KeyWeight.Key.taps (k : Key) : Nat × Nat × Nat :=
  let (rv, lv, pv) := k.linkDims
  let o5 := k.maxOuter + k.fft.dFinal + k.fft.batchVars + k.fft.finalVars + k.layout.bitVars
  let gb := o5 + 1 + (if k.words.isEmpty then 0 else 1)
  let tb := gb + (if k.exts.isEmpty then 0 else 1)
  let bt := tb + (if k.exts.isEmpty then 0 else 9 + k.maxSlot + k.maxLane) + 6 + rv + lv + pv
  (o5, bt + 2, bt + 4)

/-- The point the native verifier reads the static values at: the
    coordinates, and ladders of widths `wa`, `wz`, `ws` that are the
    successive squares of the tapped coordinates. -/
def native (k : Key) (wa wz ws : Nat) (coords : List E) : Point E :=
  k.point coords (squares (coords.getD k.taps.1 0) wa) (squares (coords.getD k.taps.2.1 0) wz)
    (squares (coords.getD k.taps.2.2 0) ws)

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
  /-- The point maps `Maps::at` reads the key of digest `d` at. -/
  point : Digest → Point (Co ι)
  /-- The other coprocessors, which yield the prior claims, and the opening
      of the table claim, under the key of digest `d`. -/
  rest : Digest → Q → List (List E × E) → List E × E → Prop
  /-- Which child proof a parent's table records (`ChildVerifier.recorded`). -/
  recorded : List E → Digest → A → Frame → Counter → Carry ι → ChildProof Q → Prop
  consts : Consts E
  node : Nat → E
  inv : E → E
  emb : GF2_64 → E
  wa : Nat
  wz : Nat
  ws : Nat

variable {A Q : Type}

/-- The `ChildVerifier` of `V`. -/
def Parts.verifier (V : Parts A ι Q) : ChildVerifier A ι where
  Proof := ChildProof Q
  recorded := V.recorded
  dyn d π x w c := ∃ sh k o, V.key d = some (sh, k) ∧
    Dsig.Verifier.UnifiedDyn.dyn V.node V.inv V.emb sh π.priors π.pins π.pf π.ch c w = some o ∧
    (V.point d).at x = native k V.wa V.wz V.ws o.coords ∧ V.rest d π.rest π.priors (o.rho, o.tableVal)
  accepts d π := ∃ sh k o, V.key d = some (sh, k) ∧
    Dsig.Verifier.UnifiedDyn.dyn V.node V.inv V.emb sh π.priors π.pins π.pf π.ch
      (k.correction V.consts (native k V.wa V.wz V.ws o.coords))
      (k.weight V.consts (native k V.wa V.wz V.ws o.coords)) = some o ∧
    V.rest d π.rest π.priors (o.rho, o.tableVal)

/-- The key list's maps at every registered kind are the static values of the
    child key with that kind's digest at the point maps `Maps::at` uses. -/
def Registered (k : KeyList ι) (V : Parts A ι Q) : Prop :=
  ∀ κ, k.Has κ → ∃ sh key, V.key (k.digest κ) = some (sh, key) ∧ k.of κ = key.maps V.consts (V.point (k.digest κ))

/-- **The split of a cycle child's verifier.** For a registration whose maps
    are its keys' static values (`Registered`), the unified argument's
    proof-dependent part at the exact static answers of a registered kind, at
    a fresh point whose coordinates are its points with squared ladders, is
    acceptance under that kind's digest. -/
theorem split (k : KeyList ι) (V : Parts A ι Q) (h : Registered k V) : Split k V.verifier := by
  intro κ has π x hd
  obtain ⟨sh, key, o, hk, hdyn, hx, hr⟩ := hd
  obtain ⟨sh', key', hk', hm⟩ := h κ has
  rw [hk] at hk'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hk')
  have hw : (k.of κ).weight x = key.weight V.consts (native key V.wa V.wz V.ws o.coords) := by
    rw [hm]; show key.weight V.consts ((V.point (k.digest κ)).at x) = _; rw [hx]
  have hc : (k.of κ).correction x = key.correction V.consts (native key V.wa V.wz V.ws o.coords) := by
    rw [hm]; show key.correction V.consts ((V.point (k.digest κ)).at x) = _; rw [hx]
  rw [hw, hc] at hdyn
  exact ⟨sh, key, o, hk, hdyn, hr⟩

/-- **A chain receipt with the unified split discharged.**
    `CycleResolve.chain_reaches` for the child verifier of `V`.
    Hypotheses: `hreg` (`Registered`, how the registration is built),
    `ext` (`Extraction`: knowledge soundness of the Slab proof under the
    child's key and Fiat–Shamir for its transcript), and those of
    `CycleResolve.chain_residual` for the keys. -/
theorem chain_reaches {G : Combine} (perm : List UInt64 → List UInt64) (V : Parts A ι Q)
    (k : KeyList ι) (p : Play ι) (St : List Word → Prop) (b : CycleBase.BaseKey) (sk : StepKey)
    (hst : ∀ s, b.Allows perm s → St s) (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0)
    (hne : k.digest .base ≠ k.digest .step) (hsel : k.sel = chainSel)
    (hmul : sk.c.mulRows = []) (hk1 : sk.y.copies = 1) (hs0 : 0 < sk.p.stateOut.length)
    (hlen : sk.p.stateIn.length = sk.p.stateOut.length) (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (hreg : Registered k V) (ext : Extraction k V.verifier (chained perm V.verifier.alone k p St b sk))
    {a : A} {f : Frame} {κ : Kind} {count : Counter} {coins : List E}
    (ok : Decision k (chained perm V.verifier.alone k p St b sk) a f κ count coins)
    (clean : ¬ Failure A (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) (fun _ _ _ _ => False)
      (leafDigest perm) (stepDigest perm) G k p κ count coins) :
    ∃ s es, St s ∧ es.length = value count ∧
      Executed (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) s es f.state ∧
      rolling (stepDigest perm) (leafDigest perm s) es = f.digest :=
  PanZk.Zkvm.CycleResolve.chain_reaches perm V.verifier k p St b sk hst hs hwidth hne hsel hmul hk1 hs0 hlen hports
    (split k V hreg) ext ok clean

/-- **`Residual` for a tree registration with the unified split discharged.**
    `CycleResolve.tree_residual` for the child verifier of `V`: `resolve2`
    (the shared opening's split) remains a hypothesis, `Split` is `split`.
    Hypotheses: `hreg`, `ext` as in `chain_reaches`; `r2` and the key facts
    as in `CycleResolve.tree_residual`. -/
theorem tree_residual (perm : List UInt64 → List UInt64) (e : Experiment A ι) (V : Parts A ι Q)
    (k : KeyList ι) (play : Play ι) (St : List Word → Prop) (b : CycleBase.BaseKey) (sk : StepKey)
    (t : CycleJoin.Tree) (hd : CycleJoin.Distinct k) (hst : ∀ s, b.Allows perm s → St s)
    (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0) (hsel : k.sel = CycleStep.treeSel)
    (hmul : sk.c.mulRows = []) (hk1 : sk.y.copies = 1) (hs0 : 0 < sk.p.stateOut.length)
    (hlen : sk.p.stateIn.length = sk.p.stateOut.length) (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (jmul : t.j2.c.mulRows = []) (js0 : 0 < t.j2.p.stateOut.length)
    (jlen : t.j2.p.stateIn.length = 2 * t.j2.p.stateOut.length) (jports : ∀ q ∈ t.j2.hs, q.output.length ≤ 17)
    (hk2 : 0 < t.j2.y.copies) (hk4 : 0 < t.j4.y.copies) (h2 : k.fan .closed = t.j2.fan)
    (h4 : k.fan .shared = t.j4.fan) (hreg : Registered k V)
    (ext : Extraction k V.verifier (CycleJoin.treeExp perm (e.verifying V.verifier) k play St b sk t))
    (r2 : ∀ a (cs : List (Child ι)),
      (∀ c ∈ cs, k.Has c.kind ∧ c.w = (k.of c.kind).weight c.x ∧ c.c = (k.of c.kind).correction c.x) →
      (CycleJoin.treeExp perm (e.verifying V.verifier) k play St b sk t).pooled
        ((placed [] cs).map (Child.pending k)) a →
      ∀ q ∈ placed [] cs,
        (CycleJoin.treeExp perm (e.verifying V.verifier) k play St b sk t).shell q.1 (k.digest q.2.kind) a
          q.2.frame q.2.count q.2.carry) :
    Residual (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) (t.j2.J perm) (leafDigest perm)
      (stepDigest perm) (joinDigest perm) k play
      (CycleJoin.treeExp perm (e.verifying V.verifier) k play St b sk t) :=
  PanZk.Zkvm.CycleResolve.tree_residual perm e V.verifier k play St b sk t hd hst hs hwidth hsel hmul hk1 hs0
    hlen hports jmul js0 jlen jports hk2 hk4 h2 h4 (split k V hreg) ext r2

#assert_std_axioms split chain_reaches tree_residual

end PanZk.Zkvm.CycleUnified

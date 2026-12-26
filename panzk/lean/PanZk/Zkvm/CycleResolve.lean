import PanZk.Zkvm.CycleJoin

/-! # `Residual.resolve` from the split of the child verifier

`CycleSound.Residual.resolve` asks, at a kind the registration has, that a
child's proof-dependent equations at the two exact static answers make the
child an accepted shell. Every key's shells (`CycleStep.stepShell`,
`CycleStep.chainShell`, `CycleJoin.joinShell`) record `e.pending` of the
experiment `e` they are built over, so `pending` means what that experiment
defines it to mean. This module defines it as the equations of a child
verifier in split form and proves `resolve` from two hypotheses kept outside
`Residual`.

* `ChildVerifier`: a type of child proofs, `dyn d π x w c` (the verifier's
  proof-dependent equations under the key of digest `d`, at the point `x`,
  with proposed static answers `w` and `c`), `accepts d π` (acceptance under
  that key) and `recorded` (which child proof a parent's table records for a
  child statement on a tape; part of the extraction experiment, as `shell`
  is).
* `Experiment.verifying e V`: `e` whose `pending` is `V.pending`: some
  recorded proof of the child satisfies `V.dyn` at the point and the
  proposed answers.
* `Split k V`: at every kind the registration has, `V.dyn` at the exact
  static answers of that kind's maps is acceptance under that kind's digest.
* `Extraction k V e`: at every kind the registration has, a recorded child
  proof accepted under that kind's digest is a shell of `e` on its tape.
* `resolve_field`: `Residual.resolve` for every experiment whose `pending` is
  `V.pending`, from `Split` and `Extraction`.
* `chain_residual`: all six fields of `Residual` on the experiment of a chain
  registration whose Base and Step shells are the tables of its two keys and
  whose child equations are `V`'s; `chain_reaches` is
  `CycleSound.reaches_chain` for it.
* `tree_residual`: the same for a tree registration, with `resolve2`, the
  shared opening's split, as a hypothesis.

Who discharges the hypotheses. `Split` is stated over the parameter `V`; it
is instantiated by the compiled child verifier when its split into a
proof-dependent part and static answers is stated per coprocessor (for a
cycle child: KeccakCo, PointerLinkCo, `UnifiedStepCo::verify_with` and the
BinPcs opening), with `accepts` that verifier and `dyn` its proof-dependent
part, together with the registration fact that the key list's maps are
`KeyWeight.Key.maps` of the registered keys (`CycleDegree.Evaluated`), whose
values `Dsig.Sheetpan.KeyWeightC` computes (`KeyWeightCMain.compiled_eq`).
`PanZk.Zkvm.CycleUnified.split` proves `Split` for the child verifier whose
unified argument is `Dsig.Verifier.UnifiedDyn.dyn`, with the other
coprocessors and the opening still a parameter of that verifier, for every
registration whose maps are its keys' static values (`Registered`), and
`CycleUnified.chain_reaches` is `chain_reaches` with it. `Extraction` is knowledge soundness of the
Slab proof under the child's key and Fiat–Shamir for its transcript, the
assumption the `base`, `step`, `join` and `shared` fields leave outside
`Residual` for the parent; it stays a hypothesis.

The shells record `R` of each child: its statement, the child verifier's
queried coordinates as the parent's main segment holds them, and the
proposed answers (`CycleStep.Records`). The fresh point is not recorded:
the field theorems take `pending` at it from `R` through
`CycleStep.Reads`, since the Step and Join keys' rows make it a fresh
point of the registration's geometry over those coordinates
(`CycleStep.fresh_of_bind`). For the cycle child verifier, `R` is
`CycleUnified.Parts.records` and `Reads` is `CycleUnified.Parts.reads`;
which of its conjuncts are still recorded rather than read from the
parent's rows is listed there.
-/

namespace PanZk.Zkvm.CycleResolve

open PanZk.Zkvm.CycleSound PanZk.Zkvm.CycleCounter PanZk.Zkvm.CycleWork PanZk.Zkvm.LineFold
open PanZk.Zkvm.CycleBase (ι)
open PanZk.Zkvm.CycleStep (StepKey chained treeSel chainSel chain_step_field chain_base_field chain_no_join Records
  Reads)
open PanZk.Zkvm.CycleJoin (Tree Distinct treeExp tree_base_step lift join_field shared_field)
open PanZk.Zkvm.CycleLanes (Hashed)

set_option autoImplicit false

/-- **A child verifier in split form.** `dyn d π x w c`: the proof-dependent
    equations of the verifier of the key with digest `d` hold of the child
    proof `π` at the point `x`, with `w` and `c` in place of the static
    weight and correction. `accepts d π`: the verifier accepts `π` under that
    key. `recorded tape d a g n y π`: `π` is the proof of the child statement
    `g`, size `n` and carry `y` that a parent's table records under digest
    `d` on the tape `tape` and anchor `a`. -/
structure ChildVerifier (A ι : Type) where
  Proof : Type
  recorded : List E → Digest → A → Frame → Counter → Carry ι → Proof → Prop
  dyn : Digest → Proof → (ι → E) → E → E → Prop
  accepts : Digest → Proof → Prop

variable {A : Type}

/-- What `pending` is under `V`: a recorded proof of the child satisfies the
    proof-dependent equations at the point and the proposed answers. -/
def ChildVerifier.pending (V : ChildVerifier A ι) :
    List E → Digest → A → Frame → Counter → Carry ι → (ι → E) → E → E → Prop :=
  fun tape d a g n y x w c => ∃ π, V.recorded tape d a g n y π ∧ V.dyn d π x w c

/-- `e` with `V`'s child equations. -/
def _root_.PanZk.Zkvm.CycleSound.Experiment.verifying (e : Experiment A ι) (V : ChildVerifier A ι) :
    Experiment A ι :=
  { e with pending := V.pending }

/-- The experiment before any key's shells are added: no start, no shell,
    `V`'s child equations and no pooled equations. A chain registration is
    built over it: it has no shared-opening key, so nothing records
    `pooled`. -/
def ChildVerifier.alone (V : ChildVerifier A ι) : Experiment A ι where
  start := fun _ _ => False
  shell := fun _ _ _ _ _ _ => False
  pending := V.pending
  pooled := fun _ _ => False

/-- **The split of the child verifier.** At every kind `κ` the registration
    has, the proof-dependent equations under `κ`'s digest at the exact
    static answers of `κ`'s maps at `x` are acceptance under that digest.
    Instantiated by the compiled child verifier's split per coprocessor and
    the registration fact that `k.of κ` is `KeyWeight.Key.maps` of the key
    with digest `k.digest κ` (`CycleUnified.split`, with the coprocessors
    other than the unified argument still a parameter). -/
def Split (k : KeyList ι) (V : ChildVerifier A ι) : Prop :=
  ∀ κ, k.Has κ → ∀ π x, V.dyn (k.digest κ) π x ((k.of κ).weight x) ((k.of κ).correction x) →
    V.accepts (k.digest κ) π

/-- **Extraction of a child off `e.openBad`.** At every kind the registration has, a child
    proof recorded under `κ`'s digest on a tape and accepted under that
    digest is either a shell of `e` on that tape or triggers the opening
    bad event `e.openBad` (knowledge soundness of the Slab proof under the
    child's key and Fiat–Shamir for its transcript). -/
def Extraction (k : KeyList ι) (V : ChildVerifier A ι) (e : Experiment A ι) : Prop :=
  ∀ κ, k.Has κ → ∀ tape a g n y π, V.recorded tape (k.digest κ) a g n y π →
    V.accepts (k.digest κ) π → e.openBad ∨ e.shell tape (k.digest κ) a g n y

/-- **`Residual.resolve` from the split.** For every experiment whose child
    equations are `V`'s: a child's pending equations at the exact static
    answers of a kind the registration has make it a shell, or trigger
    `e.openBad`.
    Hypotheses: `split` (`Split`, by the compiled child verifier's split) and
    `ext` (`Extraction`, knowledge soundness and Fiat–Shamir off `e.openBad`). -/
theorem resolve_field (k : KeyList ι) (V : ChildVerifier A ι) (e : Experiment A ι)
    (hp : e.pending = V.pending) (split : Split k V) (ext : Extraction k V e) :
    ∀ tape a g n prev x κ, k.Has κ →
      e.pending tape (k.digest κ) a g n prev x ((k.of κ).weight x) ((k.of κ).correction x) →
      e.openBad ∨ e.shell tape (k.digest κ) a g n prev := by
  intro tape a g n prev x κ has pend
  rw [hp] at pend
  obtain ⟨π, rec, dyn⟩ := pend
  exact ext κ has tape a g n prev π rec (split κ has π x dyn)

/-! ## The chain registration -/

/-- **`Residual` for a chain registration, all six fields.** On the
    experiment whose Base shells are the tables of the Base key `b`, whose
    Step shells are those of the chain Step key `sk` and whose child
    equations are `V`'s, `base` and `step` are `chain_base_field` and
    `chain_step_field`, `join` and `shared` hold because the key list has no
    Join keys, `resolve` is `resolve_field` and `resolve2` holds because a
    chain records no pooled equations.

    Hypotheses: `split` and `ext` as in `resolve_field`; `hne`, `hs`, `hwidth`
    as in `chain_base_field`; `hsel`, `hmul`, `hk1`, `hs0`, `hlen`, `hports`,
    `hg` as in `chain_step_field`; `hR`, that what the Step shells record
    (`R`) gives `V`'s child equations at the fresh point the rows make
    (`CycleUnified.Parts.reads` for the cycle child verifier). -/
theorem chain_residual {G : Combine} (perm : List UInt64 → List UInt64) (V : ChildVerifier A ι)
    (k : KeyList ι) (p : Play ι) (St : List Word → Prop) (b : CycleBase.BaseKey) (sk : StepKey) (R : Records A)
    (hst : ∀ s, b.Allows perm s → St s) (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0)
    (hne : k.digest .base ≠ k.digest .step) (hsel : k.sel = chainSel)
    (hmul : sk.c.mulRows = []) (hk1 : sk.y.copies = 1) (hs0 : 0 < sk.p.stateOut.length)
    (hlen : sk.p.stateIn.length = sk.p.stateOut.length) (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (hg : sk.geo.Fits) (hR : Reads sk.geo R V.pending)
    (split : Split k V) (ext : Extraction k V (chained perm V.alone k p St b sk R)) :
    Residual (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) (fun _ _ _ _ => False)
      (leafDigest perm) (stepDigest perm) G k p (chained perm V.alone k p St b sk R) where
  base := base_of_neutral (chain_base_field perm V.alone k p b sk R St hst hs hwidth hne)
  step := fun _ => chain_step_field perm V.alone k p St b sk R hsel hmul hk1 hs0 hlen hports hg hR
  join := fun has => absurd has (chain_no_join k hsel .closed)
  shared := fun has => absurd has (chain_no_join k hsel .shared)
  resolve := resolve_field k V _ rfl split ext
  resolve2 := fun _ _ _ pool => (pool : False).elim

/-- **What a receiver of a chain receipt obtains, under the split and
    extraction.** `CycleSound.reaches_chain` on the experiment of
    `chain_residual`: outside the failure event an accepted receipt of size
    `count` is reached from a start `St` admits by exactly `value count`
    applications of the registered step relation, whose published words
    have rolling digest `f.digest` from the leaf digest of the start.
    Hypotheses: those of `chain_residual`. -/
theorem chain_reaches {G : Combine} (perm : List UInt64 → List UInt64) (V : ChildVerifier A ι)
    (k : KeyList ι) (p : Play ι) (St : List Word → Prop) (b : CycleBase.BaseKey) (sk : StepKey) (R : Records A)
    (hst : ∀ s, b.Allows perm s → St s) (hs : 0 < b.p.stateOut.length) (hwidth : 224 ≤ b.leaf.getD 4 0)
    (hne : k.digest .base ≠ k.digest .step) (hsel : k.sel = chainSel)
    (hmul : sk.c.mulRows = []) (hk1 : sk.y.copies = 1) (hs0 : 0 < sk.p.stateOut.length)
    (hlen : sk.p.stateIn.length = sk.p.stateOut.length) (hports : ∀ q ∈ sk.hs, q.output.length ≤ 17)
    (hg : sk.geo.Fits) (hR : Reads sk.geo R V.pending)
    (split : Split k V) (ext : Extraction k V (chained perm V.alone k p St b sk R))
    {a : A} {f : Frame} {κ : Kind} {count : Counter} {coins : List E}
    (ok : Decision k (chained perm V.alone k p St b sk R) a f κ count coins)
    (clean : ¬ Failure (chained perm V.alone k p St b sk R) (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) (fun _ _ _ _ => False)
      (leafDigest perm) (stepDigest perm) G k p κ count coins) :
    ∃ s es, St s ∧ es.length = value count ∧
      Executed (Hashed.Relation (portHash perm) sk.c sk.p sk.hs) s es f.state ∧
      rolling (stepDigest perm) (leafDigest perm s) es = f.digest :=
  reaches_chain (chain_residual perm V k p St b sk R hst hs hwidth hne hsel hmul hk1 hs0 hlen hports hg hR split ext)
    ok clean

/-! ## The tree registration -/

/-- **`Residual` for a tree registration, five fields from the keys.** On
    the experiment whose Base shells are `sh`, whose Step shells are `ss`,
    whose Join and shared-opening Join shells are the tables of its two Join
    keys and whose child equations are `V`'s: `base` and `step` are the
    hypotheses `hbase` and `hstep` (`CycleJoin.tree_base_step`), `join` and
    `shared` are `join_field` and `shared_field`, and `resolve` is
    `resolve_field`.

    Hypotheses: `hbase`, the Base field for the registered Base shells (for
    the four keys' registration `CycleSound.base_of_neutral` of
    `CycleBase.base_field`; for a verified slot leaf
    `Solana.SlotLeaf.slot_base`); `hstep`, the Step field once the Step
    shells are added (for the four keys' `CycleStep.step_field`; for a
    registration without Step shells it holds because there are none);
    `split` and `ext` as in `resolve_field`; `r2`, the `resolve2` field (the
    shared opening's split, together with each child's); `hd` the four
    digests distinct; `hsel` the tree selectors after `pre` and `hp2`, `hp4`
    placing `pre` in each Join key's zero coordinates; the join program's
    `jmul`, `js0`, `jlen`, `jports`, the Join keys' copies `hk2`, `hk4` and
    arities `h2`, `h4`; `hgj`, `hRj` as `hg`, `hR` in `chain_residual`, for
    the Join key. -/
theorem tree_residual {Rel : List Word → List Word → List Word → Prop} (perm : List UInt64 → List UInt64)
    (e : Experiment A ι) (V : ChildVerifier A ι)
    (k : KeyList ι) {deg : Nat} (play : Play ι deg) (St : List Word → Prop)
    (sh ss : List E → A → Frame → Counter → Carry ι → Prop) (t : Tree) (R : Records A) (hd : Distinct k)
    (hbase : BaseField (leafDigest perm) k play (CycleBase.registered (e.verifying V) (k.digest .base) St sh))
    (hstep : StepField Rel (stepDigest perm) k play
      (CycleStep.withShell (CycleBase.registered (e.verifying V) (k.digest .base) St sh) (k.digest .step) ss))
    (pre : List ι) (hsel : k.sel = pre ++ treeSel) (hp2 : t.j2.geo.Below pre) (hp4 : t.j4.geo.Below pre)
    (jmul : t.j2.c.mulRows = []) (js0 : 0 < t.j2.p.stateOut.length)
    (jlen : t.j2.p.stateIn.length = 2 * t.j2.p.stateOut.length) (jports : ∀ q ∈ t.j2.hs, q.output.length ≤ 17)
    (hk2 : 0 < t.j2.y.copies) (hk4 : 0 < t.j4.y.copies) (h2 : k.fan .closed = t.j2.fan)
    (h4 : k.fan .shared = t.j4.fan) (hgj : t.j2.geo.Fits) (hRj : Reads t.j2.geo R V.pending)
    (split : Split k V) (ext : Extraction k V (treeExp perm (e.verifying V) k play St sh ss t R))
    (r2 : ∀ a (cs : List (Child ι)),
      (∀ c ∈ cs, k.Has c.kind ∧ c.w = (k.of c.kind).weight c.x ∧ c.c = (k.of c.kind).correction c.x) →
      (treeExp perm (e.verifying V) k play St sh ss t R).pooled ((placed [] cs).map (Child.pending k)) a →
      (treeExp perm (e.verifying V) k play St sh ss t R).openBad ∨
        ∀ q ∈ placed [] cs,
          (treeExp perm (e.verifying V) k play St sh ss t R).shell q.1 (k.digest q.2.kind) a q.2.frame q.2.count
            q.2.carry) :
    Residual Rel (t.j2.J perm) (leafDigest perm) (stepDigest perm) (joinDigest perm) k play
      (treeExp perm (e.verifying V) k play St sh ss t R) where
  base := (tree_base_step perm _ k play St sh ss t R hd hbase hstep).1
  step := (tree_base_step perm _ k play St sh ss t R hd hbase hstep).2
  join := fun _ => lift hd.join_shared (join_field perm _ k play t.j2 R pre hsel hp2 h2 jmul js0 jlen jports hk2 hgj hRj)
  shared := fun _ => by
    rw [← t.same_J perm]
    exact shared_field perm _ k play t.j4 pre hsel hp4 h4 (by rw [t.same_c]; exact jmul) (by rw [t.same_p]; exact js0)
      (by rw [t.same_p]; exact jlen) (by rw [t.same_hs]; exact jports) hk4
  resolve := resolve_field k V _ rfl split ext
  resolve2 := r2

#assert_std_axioms resolve_field chain_residual chain_reaches tree_residual

end PanZk.Zkvm.CycleResolve

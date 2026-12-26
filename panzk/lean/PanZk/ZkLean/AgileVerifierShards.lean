-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import PanZk.ZkLean.AgileVerifierConsistency
import PanZk.ZkLean.KernelLow
import PanZk.ZkLean.ClosureNbeAndPropErasure
import PanZk.ZkLean.SharedCert
import PanZk.ZkLean.ShardedProof
import PanZk.ZkLean.ReflectiveTacticBooks

/-!
# `PanZk.ZkLean.AgileVerifierShards` — sharded proofs, proof erasure, and shared prefixes for `AgileVerifier`

Connects the proof-compression and composition theorems of `PanZk.ZkLean` directly to the agile
verifier statements over `AgileVerifierEnv.env`:

* **`agileShards_lowTyped_sound`** and **`agileShards_inhabited_sound`**: an acyclic DAG of closed
  proposition shards linked by non-dependent implication (`A₁ → … → Aₙ → G`), where each parent
  exports `LowInhabitedProp` (proof-object erasure, M1) or `LowProved`, proves
  every goal in the DAG over `AgileVerifierEnv.env` — and hence makes Lean's actual
  `AdmitsVerifier`, `CagedVerifier`, `Refines`, `Migrates`, and `ParetoEquiv` statements true
  (`agileShards_admits_true`, `agileShards_caged_true`, `agileShards_refines_true`,
  `agileShards_migrates_true`, `agileShards_pareto_true`).
* **`linkBatch?_sound_and_budget`**: advancing one `SharedCert.Prefix` via `SharedCert.link?`
  reuses every shared prefix slot across multiple goals without increasing cost and discharges all
  goals simultaneously.
* **`m6_abstractAt_shortcircuit`** and **`m4_sortEq_of_swar128`**: connect 64-bit `fvarBloom`
  (`M6`) and 128-bit SWAR level normalization (`M4`) directly into `LowEq` / kernel rules.
* **`reflectiveCutTable_of_tactic`**: lifts any sound reflective tactic checker (LRAT/Farkas/PAC/CC)
  whose conclusion bridges to a closed `HasType` witness into a `ProofCompiler.ReflectionCutTable`.
-/

namespace PanZk.ZkLean.AgileVerifierShards

open PanZk.ZkLean
open PanZk.ZkLean.AgileVerifierEnv
open PanZk.ZkLean.AgileVerifierConsistency
open PanZk.ZkLean.ClosureNbeAndPropErasure
open PanZk.ZkLean.ProofCompiler
open PanZk.ZkLean.SharedCert
open PanZk.ZkLean.NextSizeUpgrade (arrows Shard Linked arrows_closed)
open PanZk.ZkLean.VaultFloor (Bits)
open PanZk.ZkLean.AgileVerifier
  (Tm Fm Code Tms Ports Lbls AdmitsVerifier CagedVerifier Refines Migrates ParetoEquiv)

set_option autoImplicit false

/-! ## 1. Sharded `LowTyped` & `InhabitedProp` Composition over Arbitrary Environments -/

/-- Closed `LowTyped` (`Below 3`) inhabitation over any environment `env`. -/
def LowProved (env : Env) (G : Expr) : Prop :=
  ∃ pf, LowTyped ⟨env, []⟩ [] pf G

theorem LowProved.cut {env : Env} {A G : Expr} (hG : G.bvarRange = 0)
    (h : LowProved env (.forallE A G)) (hA : LowProved env A) : LowProved env G := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨a, ha⟩ := hA
  have happ : LowTyped ⟨env, []⟩ [] (.app f a) (Expr.inst1 G a) := EqIn.app hf ha
  rw [show Expr.inst1 G a = G from Expr.instAt_of_range_le G 0 a (by omega)] at happ
  exact ⟨.app f a, happ⟩

theorem lowArrows_cut {env : Env} {G : Expr} (hG : G.bvarRange = 0) :
    ∀ {As : List Expr}, (∀ A ∈ As, A.bvarRange = 0) →
      LowProved env (arrows As G) → (∀ A ∈ As, LowProved env A) → LowProved env G
  | [], _, h, _ => h
  | _ :: _, hclo, h, hk =>
    lowArrows_cut hG (fun B hB => hclo B (List.mem_cons_of_mem _ hB))
      (h.cut (arrows_closed hG fun B hB => hclo B (List.mem_cons_of_mem _ hB))
        (hk _ List.mem_cons_self))
      (fun B hB => hk B (List.mem_cons_of_mem _ hB))

/-- **Acyclic `LowTyped` shard composition (`agileShards_lowTyped_sound`):**
If each shard in an acyclic DAG proves `A₁ → … → Aₙ → G` in `LowTyped ⟨env, []⟩ []` using only
earlier shard goals, then every shard's goal is `LowProved env`. -/
theorem agileShards_lowTyped_sound {env : Env} :
    ∀ {ss : List Shard} {done : List Expr},
      (∀ A ∈ done, LowProved env A) →
      Linked done ss →
      (∀ s ∈ ss, LowProved env s.stmt) →
      ∀ s ∈ ss, LowProved env s.goal
  | [], _, _, _, _ => by simp
  | s :: ss, done, hd, hl, hp => by
    have hs : LowProved env s.goal :=
      lowArrows_cut hl.2.1 hl.2.2.1 (hp s List.mem_cons_self) fun A hA => hd A (hl.1 A hA)
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hs
    · refine agileShards_lowTyped_sound (done := s.goal :: done) (fun A hA => ?_) hl.2.2.2
        (fun u hu => hp u (List.mem_cons_of_mem _ hu)) t ht
      rcases List.mem_cons.1 hA with rfl | hA
      · exact hs
      · exact hd A hA

/-- Discharge a chain of closed `Prop` imports (`InhabitedProp`, M1 proof-object erasure) against
any `HasType T [] f (arrows As G)`. -/
theorem inhabitedArrows_cut {T : TCtx} {G : Expr} (hG : G.bvarRange = 0)
    (hGsort : HasType T [] G (.sort .zero)) :
    ∀ {As : List Expr}, (∀ A ∈ As, A.bvarRange = 0) →
      (∃ pf, HasType T [] pf (arrows As G)) →
      (∀ A ∈ As, InhabitedProp T [] A) →
      InhabitedProp T [] G
  | [], _, ⟨pf, hpf⟩, _ => ⟨hGsort, ⟨⟨pf, hpf⟩⟩⟩
  | A :: As, hclo, ⟨f, hf⟩, hk => by
    have hAsClosed : ∀ B ∈ As, B.bvarRange = 0 := fun B hB => hclo B (List.mem_cons_of_mem _ hB)
    have hRestClosed : (arrows As G).bvarRange = 0 := arrows_closed hG hAsClosed
    rcases hk A List.mem_cons_self with ⟨_, ⟨⟨a, ha⟩⟩⟩
    have happ : HasType T [] (.app f a) (arrows As G) := by
      have h0 := HasType.app hf ha
      rwa [show Expr.inst1 (arrows As G) a = arrows As G from Expr.instAt_of_range_le (arrows As G) 0 a (by omega)] at h0
    exact inhabitedArrows_cut hG hGsort hAsClosed ⟨.app f a, happ⟩
      (fun B hB => hk B (List.mem_cons_of_mem _ hB))

/-- Erase a closed proposition's proof object while retaining the sort bound used by the
three-universe model. Both judgments refer to the same environment and closed context. -/
def LowInhabitedProp (env : Env) (G : Expr) : Prop :=
  LowTyped ⟨env, []⟩ [] G (.sort .zero) ∧ Nonempty { pf : Expr // LowTyped ⟨env, []⟩ [] pf G }

theorem LowInhabitedProp.proved {env : Env} {G : Expr} (h : LowInhabitedProp env G) :
    LowProved env G := by
  obtain ⟨⟨pf, hpf⟩⟩ := h.2
  exact ⟨pf, hpf⟩

theorem LowInhabitedProp.erase {env : Env} {G : Expr} (h : LowInhabitedProp env G) :
    InhabitedProp ⟨env, []⟩ [] G := by
  obtain ⟨pf, hpf⟩ := h.proved
  exact ⟨h.1.hasType, ⟨⟨pf, hpf.hasType⟩⟩⟩

/-- Every linked shard yields an erased proposition whose witness still types below three.
The cuts stay inside `LowTyped`, so the same witness suffices for the truth theorems below. -/
theorem agileShards_inhabited_sound {env : Env} {ss : List Shard} {done : List Expr}
    (hd : ∀ A ∈ done, LowInhabitedProp env A) (hl : Linked done ss)
    (hp : ∀ s ∈ ss, LowTyped ⟨env, []⟩ [] s.goal (.sort .zero) ∧ LowInhabitedProp env s.stmt)
    (s : Shard) (hs : s ∈ ss) : LowInhabitedProp env s.goal := by
  obtain ⟨pf, hpf⟩ := agileShards_lowTyped_sound (env := env) (fun A hA => (hd A hA).proved)
    hl (fun t ht => (hp t ht).2.proved) s hs
  exact ⟨(hp s hs).1, ⟨⟨pf, hpf⟩⟩⟩

/-- No linked family of erased proofs from an empty prefix can conclude `∀ P : Prop, P`. -/
#tooth erased_shards_refuse_false : ∀ {ss : List Shard}, Linked [] ss →
    (∀ s ∈ ss, LowTyped ⟨AgileVerifierEnv.env, []⟩ [] s.goal (.sort .zero) ∧
      LowInhabitedProp AgileVerifierEnv.env s.stmt) →
    ∀ s ∈ ss, s.goal ≠ KernelPreludeModel.falseE := by
  intro ss hl hp s hs eq
  have result := (agileShards_inhabited_sound (env := AgileVerifierEnv.env) (by simp) hl hp s hs).proved
  rw [eq] at result
  exact agile_consistent_below_three [] result

/-- `∀ P : Prop, P → P`. -/
def idE : Expr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))

/-- A family of two shards: the first proves `idE`, the second takes `idE` for proved and gives `idE → idE`. -/
def idShards : List Shard := [⟨[], idE⟩, ⟨[idE], .forallE idE idE⟩]

private theorem toProp {T : TCtx} {Γ : LCtx} {e : Expr} {u : Level} (h : LowTyped T Γ e (.sort u)) (z : Level.equiv u .zero = true)
    (p : u.paramsIn T.lps = true) (low : LowSort u) : LowTyped T Γ e (.sort .zero) :=
  EqIn.convType h (EqIn.sortEq z rfl (EqIn.sort low p))

private theorem prop_low {T : TCtx} {Γ : LCtx} : LowTyped T Γ (.sort .zero) (.sort (.succ .zero)) := EqIn.sort (show (0 : Nat) < 3 by decide) rfl

private theorem arrow_prop {T : TCtx} {Γ : LCtx} {x : Nat} {A b : Expr} (hx : Γ.fresh x = true) (hA : LowTyped T Γ A (.sort .zero))
    (hb : LowTyped T (.cdecl x A :: Γ) b (.sort .zero)) : LowTyped T Γ (.forallE A (Expr.abstractAt x 0 b)) (.sort .zero) :=
  toProp (EqIn.forallE hx hA hb) (by decide) rfl (show (0 : Nat) < 3 by decide)

private theorem idE_prop {T : TCtx} {Γ : LCtx} {x : Nat} (hx : Γ.fresh x = true) (hy : LCtx.fresh (.cdecl x (.sort .zero) :: Γ) (x + 1) = true) :
    LowTyped T Γ idE (.sort .zero) := by
  have v : LowTyped T (.cdecl x (.sort .zero) :: Γ) (.fvar x) (.sort .zero) := EqIn.fvar (d := .cdecl x (.sort .zero)) (by simp [LCtx.find?, LDecl.id])
  have v' : LowTyped T (.cdecl (x + 1) (.fvar x) :: .cdecl x (.sort .zero) :: Γ) (.fvar x) (.sort .zero) :=
    EqIn.fvar (d := .cdecl x (.sort .zero)) (by simp [LCtx.find?, LDecl.id])
  have h := EqIn.forallE (S := LowSort) hx prop_low (arrow_prop hy v v')
  have e : Expr.forallE (.sort .zero) (Expr.abstractAt x 0 (.forallE (.fvar x) (Expr.abstractAt (x + 1) 0 (.fvar x)))) = idE := by
    simp [Expr.abstractAt, idE]
  rw [e] at h
  exact toProp h (by decide) rfl (show (0 : Nat) < 3 by decide)

/-- **The premises of `agileShards_inhabited_sound` are met** by a family whose second shard uses the first, in the environment of the verifier statements; and each goal is
then proved below three. -/
theorem idShards_proved : Linked [] idShards ∧
    (∀ s ∈ idShards, LowTyped ⟨AgileVerifierEnv.env, []⟩ [] s.goal (.sort .zero) ∧ LowInhabitedProp AgileVerifierEnv.env s.stmt) ∧
    ∀ s ∈ idShards, LowInhabitedProp AgileVerifierEnv.env s.goal := by
  let T : TCtx := ⟨AgileVerifierEnv.env, []⟩
  have closed : idE.bvarRange = 0 := by decide
  have linked : Linked [] idShards := by
    simp [idShards, Linked, closed, Expr.bvarRange]
  have i0 : LowTyped T [] idE (.sort .zero) := idE_prop (x := 0) rfl rfl
  have i1 : LowTyped T [.cdecl 0 idE] idE (.sort .zero) := idE_prop (x := 1) rfl rfl
  have i2 : LowTyped T [.cdecl 1 idE, .cdecl 0 idE] idE (.sort .zero) := idE_prop (x := 2) rfl rfl
  have ii0 : LowTyped T [] (.forallE idE idE) (.sort .zero) := arrow_prop (x := 0) rfl i0 i1
  have ii1 : LowTyped T [.cdecl 0 idE] (.forallE idE idE) (.sort .zero) := arrow_prop (x := 1) rfl i1 i2
  have iii : LowTyped T [] (.forallE idE (.forallE idE idE)) (.sort .zero) := arrow_prop (x := 0) rfl i0 ii1
  have first : ∃ p, LowTyped T [] p idE := by
    have h : LowTyped T [.cdecl 1 (.fvar 0), .cdecl 0 (.sort .zero)] (.fvar 1) (.fvar 0) := EqIn.fvar (d := .cdecl 1 (.fvar 0)) rfl
    have v : LowTyped T [.cdecl 0 (.sort .zero)] (.fvar 0) (.sort .zero) := EqIn.fvar (d := .cdecl 0 (.sort .zero)) rfl
    exact ⟨_, EqIn.lam (x := 0) rfl prop_low (EqIn.lam (x := 1) rfl v h)⟩
  have second : ∃ p, LowTyped T [] p (.forallE idE (.forallE idE idE)) := by
    have h : LowTyped T [.cdecl 1 idE, .cdecl 0 idE] (.fvar 0) idE := EqIn.fvar (d := .cdecl 0 idE) rfl
    exact ⟨_, EqIn.lam (x := 0) rfl i0 (EqIn.lam (x := 1) rfl i1 h)⟩
  have premises : ∀ s ∈ idShards, LowTyped T [] s.goal (.sort .zero) ∧ LowInhabitedProp AgileVerifierEnv.env s.stmt := by
    intro s hs
    simp only [idShards, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨i0, i0, first.elim fun p h => ⟨⟨p, h⟩⟩⟩
    · exact ⟨ii0, iii, second.elim fun p h => ⟨⟨p, h⟩⟩⟩
  exact ⟨linked, premises, agileShards_inhabited_sound (by simp) linked premises⟩

/-! ## 2. End-to-End Sharded Soundness for All Five `AgileVerifier` Statements -/

/-- A sharded `LowTyped` DAG over `AgileVerifierEnv.env` concluding `goalE` implies Lean's
`AdmitsVerifier`. -/
theorem agileShards_admits_true
    {ports : Ports} {exit : Nat} {permitted : Lbls} {code : Code} {vk : Tms}
    {rounds : Nat} {bound : Bits} {com : Tm} {view : Tms} {inv : Fm} {labels : Lbls}
    {ss : List Shard} {s : Shard}
    (hl : Linked [] ss)
    (hp : ∀ t ∈ ss, LowProved AgileVerifierEnv.env t.stmt)
    (hs : s ∈ ss)
    (hg : s.goal = goalE ports exit permitted code vk rounds bound com view inv labels) :
    AdmitsVerifier ports exit permitted code vk rounds bound com view inv labels := by
  have hlow := agileShards_lowTyped_sound (env := AgileVerifierEnv.env) (by simp) hl hp s hs
  rw [hg] at hlow
  obtain ⟨pf, hpf⟩ := hlow
  exact agile_admits_consistent_below_three hpf

theorem agileShards_caged_true
    {ports : Ports} {permitted : Lbls} {code : Code} {vk : Tms}
    {rounds : Nat} {bound : Bits} {com : Tm} {view : Tms} {inv : Fm} {labels : Lbls}
    {ss : List Shard} {s : Shard}
    (hl : Linked [] ss)
    (hp : ∀ t ∈ ss, LowProved AgileVerifierEnv.env t.stmt)
    (hs : s ∈ ss)
    (hg : s.goal = goalCagedE ports permitted code vk rounds bound com view inv labels) :
    CagedVerifier ports permitted code vk rounds bound com view inv labels := by
  have hlow := agileShards_lowTyped_sound (env := AgileVerifierEnv.env) (by simp) hl hp s hs
  rw [hg] at hlow
  obtain ⟨pf, hpf⟩ := hlow
  exact agile_caged_below_three hpf

theorem agileShards_refines_true
    {code : Code} {vk : Tms} {rounds : Nat} {bound : Bits} {spec : Code}
    {ss : List Shard} {s : Shard}
    (hl : Linked [] ss)
    (hp : ∀ t ∈ ss, LowProved AgileVerifierEnv.env t.stmt)
    (hs : s ∈ ss)
    (hg : s.goal = goalRefinesE code vk rounds bound spec) :
    Refines code vk rounds bound spec := by
  have hlow := agileShards_lowTyped_sound (env := AgileVerifierEnv.env) (by simp) hl hp s hs
  rw [hg] at hlow
  obtain ⟨pf, hpf⟩ := hlow
  exact agile_refines_below_three hpf

theorem agileShards_migrates_true
    {code : Code} {vk : Tms} {rounds : Nat} {bound : Bits}
    {com : Tm} {view : Tms} {inv : Fm} {com' : Tm} {view' : Tms} {inv' : Fm}
    {ss : List Shard} {s : Shard}
    (hl : Linked [] ss)
    (hp : ∀ t ∈ ss, LowProved AgileVerifierEnv.env t.stmt)
    (hs : s ∈ ss)
    (hg : s.goal = goalMigratesE code vk rounds bound com view inv com' view' inv') :
    Migrates code vk rounds bound com view inv com' view' inv' := by
  have hlow := agileShards_lowTyped_sound (env := AgileVerifierEnv.env) (by simp) hl hp s hs
  rw [hg] at hlow
  obtain ⟨pf, hpf⟩ := hlow
  exact agile_migrates_below_three hpf

theorem agileShards_pareto_true
    {ports : Ports} {code : Code} {vk : Tms} {com : Tm} {view : Tms} {inv : Fm}
    {code' : Code} {vk' : Tms} {com' : Tm} {view' : Tms} {inv' : Fm}
    {to nxt wit back nxt' wit' : Tms}
    {ss : List Shard} {s : Shard}
    (hl : Linked [] ss)
    (hp : ∀ t ∈ ss, LowProved AgileVerifierEnv.env t.stmt)
    (hs : s ∈ ss)
    (hg : s.goal = goalParetoE ports code vk com view inv code' vk' com' view' inv' to nxt wit back nxt' wit') :
    ParetoEquiv ports code vk com view inv code' vk' com' view' inv' to nxt wit back nxt' wit' := by
  have hlow := agileShards_lowTyped_sound (env := AgileVerifierEnv.env) (by simp) hl hp s hs
  rw [hg] at hlow
  obtain ⟨pf, hpf⟩ := hlow
  exact agile_pareto_below_three hpf

/-! ## 3. `SharedCert.Prefix` Multi-Certificate Batch Linking & Cost Non-Increase -/

/-- Advance a `SharedCert.Prefix` across a list of `(CompiledCert, goal)` pairs via `SharedCert.link?`,
returning the final prefix, every root index, and the total incremental suffix cost. -/
def linkBatch? {T : TCtx} {cuts : ReflectionCutTable T} :
    Prefix T cuts → List (CompiledCert × Expr) → Option (Prefix T cuts × List Nat × Nat)
  | p, [] => some (p, [], 0)
  | p, (D, g) :: rest => do
    let ext ← SharedCert.link? p D g
    let (pFinal, roots, restCost) ← linkBatch? ext.next rest
    some (pFinal, ext.suffix.rootNode :: roots, compiledCertCost ext.suffix + restCost)

/-- Linking a batch of agile certificates through one `SharedCert.Prefix` discharges every goal
simultaneously and never exceeds the sum of standalone certificate costs. -/
theorem linkBatch?_sound_and_budget {T : TCtx} {cuts : ReflectionCutTable T} :
    ∀ (p : Prefix T cuts) (items : List (CompiledCert × Expr))
      (pFinal : Prefix T cuts) (roots : List Nat) (totCost : Nat),
      linkBatch? p items = some (pFinal, roots, totCost) →
      (∀ i < p.slots.length, pFinal.slots[i]? = p.slots[i]?) ∧
      totCost ≤ (items.map fun x => compiledCertCost x.1).sum ∧
      ∀ item ∈ items, ∃ pf, HasType T [] pf item.2
  | p, [], pFinal, roots, totCost, h => by
    simp only [linkBatch?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨fun _ _ => rfl, Nat.le_refl 0, fun _ hm => nomatch hm⟩
  | p, (D, g) :: rest, pFinal, roots, totCost, h => by
    simp only [linkBatch?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ext, hext, ⟨pF, rRest, cRest⟩, hrest, hret⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at hret
    rcases hret with ⟨rfl, rfl, rfl⟩
    obtain ⟨hkeepRest, hbudRest, hgoalsRest⟩ := linkBatch?_sound_and_budget ext.next rest pF rRest cRest hrest
    refine ⟨fun i hi => ?_, ?_, fun item hmem => ?_⟩
    · have h1 := SharedCert.retained ext.replay i hi
      have hlen : p.slots.length ≤ ext.next.slots.length := by
        have := (evalCompiledSteps_prefix T cuts _ _ _ (SharedCert.evaluated ext.replay)).1
        omega
      rw [hkeepRest i (Nat.lt_of_lt_of_le hi hlen), h1]
    · simp only [List.map_cons, List.sum_cons]
      have hb := ext.budget
      omega
    · rcases List.mem_cons.1 hmem with rfl | hmem
      · exact ext.sound
      · exact hgoalsRest item hmem

/-! ## 4. Direct M6 (`fvarBloom`), M4 (`Swar128`), and `ReflectiveTacticBooks` Kernel Bridges -/

/-- M6 (`fvarBloom`) `O(1)` abstraction bypass for `LowTyped` / `HasType` `lam`/`forallE` rules. -/
theorem m6_abstractAt_shortcircuit {e : Expr} {x depth : Nat}
    (h : (fvarBloom e &&& fvarBitMask x) = 0#64) :
    Expr.abstractAt x depth e = e :=
  fvarBloom_zero_implies_not_free (by simpa [fvarBitMask] using h)

/-- M4 (`Swar128`) 2-word `SortEq` derivation in `LowEq`. -/
theorem m4_sortEq_of_swar128 {T : TCtx} {Γ : LCtx} {l₁ l₂ : Level} {ty : Expr}
    (hp₁ : l₁.paramsIn [0, 1, 2] = true)
    (hp₂ : l₂.paramsIn [0, 1, 2] = true)
    (hb₁ : l₁.eval (fun _ => 1) < 64)
    (hb₂ : l₂.eval (fun _ => 1) < 64)
    (hsw : swar128OfLevel l₁ = swar128OfLevel l₂)
    (hvp : l₂.paramsIn T.lps = true)
    (ht  : LowTyped T Γ (.sort l₁) ty) :
    LowEq T Γ (.sort l₁) (.sort l₂) ty :=
  LowEq.sortEq ((level_equiv_iff_swar128_eq hp₁ hp₂ hb₁ hb₂).2 hsw) hvp ht

/-- Lift any verified reflective tactic family (e.g. `ReflectiveTacticBooks` `R_lrat_rup`,
`R_farkas_lia`, `R_pac_grobner`, `R_cc_node`) into a `ProofCompiler.ReflectionCutTable`. -/
def reflectiveCutTable_of_tactic (env : TCtx)
    (decode : Expr → Nat → Option PanZk.ZkLean.ReflectiveTacticBooks.TacticProblem)
    (check : PanZk.ZkLean.ReflectiveTacticBooks.TacticProblem → Nat → Bool)
    (hCheck : ∀ prob cert, check prob cert = true → prob.Holds)
    (hLift : ∀ Q cert prob, decode Q cert = some prob → prob.Holds → ∃ pf, HasType env [] pf Q)
    (extract : Expr → Option Nat) :
    ReflectionCutTable env where
  fastCheck Q cert :=
    match decode Q cert with
    | some prob => check prob cert
    | none => false
  extractCert? := extract
  hSound Q cert h := by
    cases hd : decode Q cert with
    | none => simp [hd] at h
    | some prob =>
      simp only [hd] at h
      exact hLift Q cert prob hd (hCheck prob cert h)

#assert_std_axioms
  agileShards_lowTyped_sound
  LowInhabitedProp.proved LowInhabitedProp.erase agileShards_inhabited_sound erased_shards_refuse_false
  toProp prop_low arrow_prop idE_prop idShards_proved
  agileShards_admits_true
  agileShards_caged_true
  agileShards_refines_true
  agileShards_migrates_true
  agileShards_pareto_true
  linkBatch?_sound_and_budget
  m6_abstractAt_shortcircuit
  m4_sortEq_of_swar128
  reflectiveCutTable_of_tactic

end PanZk.ZkLean.AgileVerifierShards

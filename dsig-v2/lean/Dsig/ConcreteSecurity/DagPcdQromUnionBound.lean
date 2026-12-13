import Dsig.ConcreteSecurity.BinPcsPlan
import Dsig.ConcreteSecurity.BinZkPlan
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.ConcreteSecurity.DagPcdQromUnionBound` — `[CDHZ25]` QROM Headroom & Zero-Loss `M`-to-1 `DagPcd` Union Bound

Across an `M`-node acyclic causal-cone `DagPcd` proof tree against a `T = 2^64` quantum
random-oracle adversary, per-node QROM extraction failures add (`ε_tree ≤ Σ_{v ∈ V} ε_v`). If
internal recursion nodes only satisfy `128`-bit QROM soundness (`ε_v ≤ 2^-128`), a causal cone of
`M = 2^20 = 1,048,576` proofs degrades to `108` bits (`2^-108 > 2^-128`; even independent
`2^-128`-tight events fail with exact probability `1 - (1 - 2^-128)^(2^20) > 2^-109`).

This module mechanizes:

1. **Exact `[CDHZ25]` RBR-to-QROM composition** (`interactive_rbr_union_bound`,
   `qromEnvelopeAt_mono`, `cdhz25_qrom_rbr_and_gf320_fold_148`): matching `BinPcsPlan.lean` and
   `BinZkPlan.lean`'s exact fraction envelope
   `slack · (320 (T + k + 1)(T + k) ε_RBR + 6380 T^3 / 2^d)` at `T = 2^64`, `d = 384` (48-byte
   `TurboSHAKE256` digests), together with `GF(2^320)` algebraic folding error `deg / 2^320`.
2. **Topological causal-cone induction & zero-security-loss union bound**
   (`dag_pcd_cone_sound_of_all_nodes_sound`, `dag_pcd_qrom_union_bound`,
   `dag_pcd_1m_nodes_qrom148_zero_loss`): for any acyclic causal cone `|V| ≤ 2^h` where every node
   satisfies `ε_node ≤ 2^-(targetBits + h)` (in particular `qromBits ≥ 148` at `h = 20`,
   `M ≤ 2^20 = 1,048,576`, achievable at `rbrBits ≥ 285` and a fortiori `305`), the whole-tree
   knowledge-soundness error satisfies `ε_tree ≤ 2^-targetBits` (`≤ 2^-128`) with **zero security
   degradation**.
3. **Concrete `BinPcs` `Qrom148` headroom row certificate** (`qrom148_row20_meets_and_tight`):
   exact kernel proof that a `bitVars = 20`, `rate = 1/8`, `pow = 16`, `queries = 190` shape meets
   the `+20`-bit QROM headroom (`≤ 2^-148` per node, `≤ 2^-128` across `2^20` nodes), and `189`
   queries misses it.
4. **Negative security teeth** (`tooth_zero_headroom_dag_exceeds_128bit_budget`,
   `tooth_rbr_284_misses_qrom148`): proving both the `2^-108 > 2^-128` union-bound loss AND the
   exact independent failure probability `1 - (1 - 2^-128)^(2^20) > 2^-109` via an elementary
   second-order Bonferroni inequality over `Nat`.
-/

namespace Dsig.ConcreteSecurity.DagPcdQromUnionBound

set_option autoImplicit false
set_option exponentiation.threshold 8192

open Dsig.ConcreteSecurity
open Dsig.ConcreteSecurity.BinPcsPlan (Row Target)
open Dsig.ConcreteSecurity.BinZkPlan (qromEnvelopeAt qromEnvelopeAt_eq)
open Dsig.Spine (qromEnvelope qromEnvelope_mono frac_mul_le_mul)

/-! ## 1. Exact Fraction Sum and Power-of-Two Headroom Lemmas -/

/-- Sum of a finite list of exact nonnegative fractions. -/
def fracSum : List Frac → Frac
  | [] => 0
  | x :: xs => x + fracSum xs

theorem frac_add_zero_right (a : Frac) : a + (0 : Frac) ≤ a ∧ a ≤ a + (0 : Frac) := by
  constructor
  · rw [Frac.le_def]; show (a.num * 1 + 0 * a.den) * a.den ≤ a.num * (a.den * 1)
    simp only [Nat.mul_one, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  · rw [Frac.le_def]; show a.num * (a.den * 1) ≤ (a.num * 1 + 0 * a.den) * a.den
    simp only [Nat.mul_one, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _

theorem frac_zero_add (a : Frac) : (0 : Frac) + a ≤ a ∧ a ≤ (0 : Frac) + a := by
  constructor
  · rw [Frac.le_def]; show (0 * a.den + a.num * 1) * a.den ≤ a.num * (1 * a.den)
    simp only [Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul]; exact Nat.le_refl _
  · rw [Frac.le_def]; show a.num * (1 * a.den) ≤ (0 * a.den + a.num * 1) * a.den
    simp only [Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul]; exact Nat.le_refl _

theorem frac_twoNeg_antitone {a b : Nat} (h : a ≤ b) : Frac.twoNeg b ≤ Frac.twoNeg a := by
  rw [Frac.le_def]
  simp only [Frac.twoNeg, Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide) h

theorem frac_twoNeg_lt {a b : Nat} (h : a < b) : Frac.twoNeg b < Frac.twoNeg a := by
  rw [Frac.lt_def]
  simp only [Frac.twoNeg, Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide) h

/-- Multiplying `2^-(target + h)` by any count `m ≤ 2^h` stays at or below `2^-target`. -/
theorem frac_mul_twoNeg_le (m target h : Nat) (hm : m ≤ 2 ^ h) :
    (⟨m, 1, Nat.one_pos⟩ : Frac) * Frac.twoNeg (target + h) ≤ Frac.twoNeg target := by
  rw [Frac.le_def]
  show (m * 1) * 2 ^ target ≤ 1 * (1 * 2 ^ (target + h))
  rw [Nat.mul_one, Nat.one_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm (2 ^ target) (2 ^ h)]
  exact Nat.mul_le_mul_right (2 ^ target) hm

/-- Exact identity for the union bound of `2^h` events each of size `2^-(a + h)`. -/
theorem frac_pow2_mul_twoNeg_eq (a h : Nat) :
    (⟨2 ^ h, 1, Nat.one_pos⟩ : Frac) * Frac.twoNeg (a + h) ≤ Frac.twoNeg a ∧
    Frac.twoNeg a ≤ (⟨2 ^ h, 1, Nat.one_pos⟩ : Frac) * Frac.twoNeg (a + h) := by
  constructor
  · exact frac_mul_twoNeg_le (2 ^ h) a h (Nat.le_refl _)
  · rw [Frac.le_def]
    show 1 * (1 * 2 ^ (a + h)) ≤ (2 ^ h * 1) * 2 ^ a
    rw [Nat.one_mul, Nat.one_mul, Nat.mul_one, Nat.pow_add]
    exact Nat.le_of_eq (Nat.mul_comm _ _)

/-- Distributivity upper bound `(n : Frac) * B + B ≤ (n + 1 : Frac) * B`. -/
theorem frac_nat_succ_mul (n : Nat) (B : Frac) :
    B + (⟨n, 1, Nat.one_pos⟩ : Frac) * B ≤ (⟨n + 1, 1, Nat.one_pos⟩ : Frac) * B := by
  obtain ⟨bn, bd, hbd⟩ := B
  rw [Frac.le_def]
  change (bn * (1 * bd) + n * bn * bd) * (1 * bd) ≤ (n + 1) * bn * (bd * (1 * bd))
  simp only [Nat.one_mul, Nat.add_mul]
  exact Nat.le_of_eq (by ac_rfl)

/-- Union bound over a list: if every term is at most `B`, their sum is at most `|xs| · B`. -/
theorem fracSum_le_length_mul : ∀ (xs : List Frac) (B : Frac),
    (∀ x ∈ xs, x ≤ B) → fracSum xs ≤ (⟨xs.length, 1, Nat.one_pos⟩ : Frac) * B
  | [], B, _ => by
    rw [Frac.le_def]
    show 0 * (1 * B.den) ≤ 0 * B.num * 1
    simp
  | x :: xs, B, hall => by
    have hx : x ≤ B := hall x List.mem_cons_self
    have hxs : fracSum xs ≤ (⟨xs.length, 1, Nat.one_pos⟩ : Frac) * B :=
      fracSum_le_length_mul xs B (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    have hsum : x + fracSum xs ≤ B + (⟨xs.length, 1, Nat.one_pos⟩ : Frac) * B :=
      Frac.add_le_add hx hxs
    exact Frac.le_trans hsum (frac_nat_succ_mul xs.length B)

/-- Monotonicity of `fracSum` under pointwise dominance. -/
theorem fracSum_le_of_forall_le {α : Type} (f g : α → Frac) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) → fracSum (xs.map f) ≤ fracSum (xs.map g)
  | [], _ => Frac.le_refl _
  | x :: xs, h =>
    Frac.add_le_add (h x List.mem_cons_self)
      (fracSum_le_of_forall_le f g xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Power-of-two union bound: at most `2^h` events each `≤ 2^-(target + h)` sum to `≤ 2^-target`. -/
theorem fracSum_le_twoNeg (xs : List Frac) (target h : Nat) (hlen : xs.length ≤ 2 ^ h)
    (hbound : ∀ x ∈ xs, x ≤ Frac.twoNeg (target + h)) :
    fracSum xs ≤ Frac.twoNeg target :=
  Frac.le_trans (fracSum_le_length_mul xs (Frac.twoNeg (target + h)) hbound)
    (frac_mul_twoNeg_le xs.length target h hlen)

/-! ## 2. `[CDHZ25]` `k`-Round RBR → QROM Fiat–Shamir Composition -/

/-- Interactive round-by-round soundness error accumulated across `k` public-coin rounds. -/
def interactiveRbrSum (roundErrs : List Frac) : Frac := fracSum roundErrs

/-- Across at most `k` rounds each having RBR state-function error `≤ epsRbr`, the interactive
soundness error is at most `k · epsRbr`. -/
theorem interactive_rbr_union_bound (roundErrs : List Frac) (k : Nat) (epsRbr : Frac)
    (hk : roundErrs.length ≤ k) (hround : ∀ e ∈ roundErrs, e ≤ epsRbr) :
    interactiveRbrSum roundErrs ≤ (⟨k, 1, Nat.one_pos⟩ : Frac) * epsRbr := by
  have h1 := fracSum_le_length_mul roundErrs epsRbr hround
  have h2 : (⟨roundErrs.length, 1, Nat.one_pos⟩ : Frac) ≤ ⟨k, 1, Nat.one_pos⟩ := by
    rw [Frac.le_def]; simpa using hk
  exact Frac.le_trans h1 (frac_mul_le_mul h2 (Frac.le_refl _))

/-- Monotonicity of `[CDHZ25]` `qromEnvelopeAt`: increasing `logT`, `k`, or `eps`, or shrinking
digest width `digest`, only increases the QROM failure bound. -/
theorem qromEnvelopeAt_mono {logT₁ logT₂ k₁ k₂ d₁ d₂ : Nat} {e₁ e₂ : Frac}
    (ht : logT₁ ≤ logT₂) (hk : k₁ ≤ k₂) (hd : d₂ ≤ d₁) (he : e₁ ≤ e₂) :
    qromEnvelopeAt logT₁ k₁ d₁ e₁ ≤ qromEnvelopeAt logT₂ k₂ d₂ e₂ := by
  unfold qromEnvelopeAt
  have hT : 2 ^ logT₁ ≤ 2 ^ logT₂ := Nat.pow_le_pow_right (by decide) ht
  have hpair :
      (⟨320 * ((2 ^ logT₁ + k₁ + 1) * (2 ^ logT₁ + k₁)), 1, Nat.one_pos⟩ : Frac) ≤
      ⟨320 * ((2 ^ logT₂ + k₂ + 1) * (2 ^ logT₂ + k₂)), 1, Nat.one_pos⟩ := by
    rw [Frac.le_def]
    simp only [Nat.mul_one]
    exact Nat.mul_le_mul_left 320
      (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hT hk) 1) (Nat.add_le_add hT hk))
  have hmerkle :
      (⟨6380 * (2 ^ logT₁) ^ 3, 2 ^ d₁, Nat.pow_pos (by decide)⟩ : Frac) ≤
      ⟨6380 * (2 ^ logT₂) ^ 3, 2 ^ d₂, Nat.pow_pos (by decide)⟩ := by
    rw [Frac.le_def]
    have hT3 : (2 ^ logT₁) ^ 3 ≤ (2 ^ logT₂) ^ 3 := Nat.pow_le_pow_left hT 3
    have hD : 2 ^ d₂ ≤ 2 ^ d₁ := Nat.pow_le_pow_right (by decide) hd
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 6380 hT3) hD
  exact frac_mul_le_mul (Frac.le_refl _) (Frac.add_le_add (frac_mul_le_mul hpair he) hmerkle)

/-- Exact `[CDHZ25]` `(T + k + 1)(T + k)` threshold at `T = 2^64`, `k ≤ 256`, 384-bit
`TurboSHAKE256` Merkle digests, and `GF(2^320)` algebraic folding degree `≤ 2^20`:
`rbrBits ≥ 285` guarantees total per-node error `≤ 2^-148`! -/
theorem cdhz25_qrom_rbr285_and_gf320_le_148 :
    qromEnvelope 256 (Frac.twoNeg 285) +
      (⟨2 ^ 20, 2 ^ 320, Nat.two_pow_pos 320⟩ : Frac) ≤ Frac.twoNeg 148 := by
  decide +kernel

/-- At `rbrBits ≥ 305` (providing full `2 × 148 + 9`-bit margin), the `[CDHZ25]` QROM error at
`T = 2^64`, `k ≤ 256` is even below `2^-168` (`≪ 2^-148`). -/
theorem cdhz25_qrom_rbr305_le_168 :
    qromEnvelope 256 (Frac.twoNeg 305) +
      (⟨2 ^ 20, 2 ^ 320, Nat.two_pow_pos 320⟩ : Frac) ≤ Frac.twoNeg 168 := by
  decide +kernel

/-- Parametric version: any node with `k ≤ 256`, `epsRbr ≤ 2^-285`, and `GF(2^320)` folding degree
`deg ≤ 2^20` satisfies `qromEnvelope k epsRbr + deg / 2^320 ≤ 2^-148`. -/
theorem cdhz25_qrom_rbr_and_gf320_fold_148 {k deg : Nat} {epsRbr : Frac}
    (hk : k ≤ 256) (heps : epsRbr ≤ Frac.twoNeg 285) (hdeg : deg ≤ 2 ^ 20) :
    qromEnvelope k epsRbr + (⟨deg, 2 ^ 320, Nat.two_pow_pos 320⟩ : Frac) ≤ Frac.twoNeg 148 := by
  have h1 : qromEnvelope k epsRbr ≤ qromEnvelope 256 (Frac.twoNeg 285) :=
    qromEnvelope_mono hk heps
  have h2 : (⟨deg, 2 ^ 320, Nat.two_pow_pos 320⟩ : Frac) ≤
      ⟨2 ^ 20, 2 ^ 320, Nat.two_pow_pos 320⟩ := by
    rw [Frac.le_def]; exact Nat.mul_le_mul_right _ hdeg
  exact Frac.le_trans (Frac.add_le_add h1 h2) cdhz25_qrom_rbr285_and_gf320_le_148

/-! ## 3. Acyclic Causal-Cone `DagPcd` Tree & Zero-Security-Loss Union Bound -/

/-- Security accounting record for one node in a recursive `DagPcd` causal cone. -/
structure DagPcdNodeSpec where
  /-- Fiat–Shamir challenge rounds `k` charged by `[CDHZ25]`. -/
  challengeRounds : Nat
  /-- Node round-by-round soundness error `ε_RBR`. -/
  rbrErr : Frac
  /-- Algebraic folding polynomial degree over `GF(2^320)` (`CarriedMatrixClaim` RLC +
  `ShardBoundaryAccumulator` UFD grand product, contributing `gf320FoldDeg / 2^320`). -/
  gf320FoldDeg : Nat

/-- Single-node `[CDHZ25]` QROM error at `T = 2^64` queries and 384-bit `TurboSHAKE256` digests. -/
def DagPcdNodeSpec.qromErr (v : DagPcdNodeSpec) : Frac :=
  qromEnvelope v.challengeRounds v.rbrErr

/-- Total single-node soundness failure bound: `[CDHZ25]` QROM extraction + `GF(2^320)` fold. -/
def DagPcdNodeSpec.totalNodeErr (v : DagPcdNodeSpec) : Frac :=
  v.qromErr + ⟨v.gf320FoldDeg, 2 ^ 320, Nat.two_pow_pos 320⟩

/-- An acyclic causal-cone `DagPcd` proof DAG in topological order (covering `m = 0` leaves,
`m = 1` chains, and `m ≥ 2` reconvergent diamond merges). -/
structure DagPcdCone where
  nodes : List DagPcdNodeSpec
  parents : Nat → List Nat
  /-- Topological acyclicity: every parent index strictly precedes its child (`p < v`). -/
  acyclic : ∀ v, v < nodes.length → ∀ p ∈ parents v, p < v

/-- Total causal-cone union-bound extraction error `Σ_{v ∈ V} totalNodeErr v`. -/
def DagPcdCone.treeError (cone : DagPcdCone) : Frac :=
  fracSum (cone.nodes.map DagPcdNodeSpec.totalNodeErr)

/-- **Topological causal-cone induction (`dag_pcd_cone_sound_of_all_nodes_sound`).**
If every vertex `v` propagates compliance from its causal parents whenever `v` does not suffer a
local QROM extraction or `GF(2^320)` folding failure (`¬ Failed v`), then absence of failures
across the cone implies **every** vertex (including any reconvergent sink/root) is compliant!
Equivalently, any non-compliant root witnesses at least one failing vertex in the cone, justifying
the union bound `cone.treeError = Σ_{v ∈ V} totalNodeErr v`. -/
theorem dag_pcd_cone_sound_of_all_nodes_sound (cone : DagPcdCone)
    (Compliant Failed : Nat → Prop)
    (hstep : ∀ v, v < cone.nodes.length →
      (∀ p ∈ cone.parents v, Compliant p) → ¬ Failed v → Compliant v)
    (hnoFail : ∀ v, v < cone.nodes.length → ¬ Failed v) :
    ∀ v, v < cone.nodes.length → Compliant v := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
    intro hv
    apply hstep v hv
    · intro p hp
      have hlt : p < v := cone.acyclic v hv p hp
      exact ih p hlt (Nat.lt_trans hlt hv)
    · exact hnoFail v hv

/-- Contrapositive fault-localization form: a non-compliant sink `root < |V|` implies some vertex
`v < |V|` in the causal cone experienced a local QROM extraction or folding failure. -/
theorem dag_pcd_noncompliant_root_implies_node_failure (cone : DagPcdCone)
    (Compliant Failed : Nat → Prop)
    (hstep : ∀ v, v < cone.nodes.length →
      (∀ p ∈ cone.parents v, Compliant p) → ¬ Failed v → Compliant v)
    (root : Nat) (hroot : root < cone.nodes.length) (hbad : ¬ Compliant root) :
    ∃ v, v < cone.nodes.length ∧ Failed v := by
  refine Classical.byContradiction fun hnone => hbad ?_
  exact dag_pcd_cone_sound_of_all_nodes_sound cone Compliant Failed hstep
    (fun v hv hf => hnone ⟨v, hv, hf⟩) root hroot

/-- **Master `DagPcd` QROM union bound (`dag_pcd_qrom_union_bound`).**
For any acyclic causal cone `cone` of size `|V| ≤ 2^h`: if every node `v ∈ cone.nodes` achieves
per-node error `v.totalNodeErr ≤ 2^-(targetBits + h)` (equivalently `qromBits ≥ targetBits + h`
including its `GF(2^320)` algebraic fold), then total tree knowledge-soundness error satisfies
`cone.treeError ≤ 2^-targetBits` with **zero security degradation**. -/
theorem dag_pcd_qrom_union_bound (cone : DagPcdCone) (targetBits h : Nat)
    (hsize : cone.nodes.length ≤ 2 ^ h)
    (hnodes : ∀ v ∈ cone.nodes, v.totalNodeErr ≤ Frac.twoNeg (targetBits + h)) :
    cone.treeError ≤ Frac.twoNeg targetBits := by
  unfold DagPcdCone.treeError
  apply fracSum_le_twoNeg (cone.nodes.map DagPcdNodeSpec.totalNodeErr) targetBits h
  · rw [List.length_map]; exact hsize
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact hnodes v hv

/-- **Zero-loss `128`-bit QROM security across `M ≤ 2^20 = 1,048,576`-node `DagPcd` trees
(`dag_pcd_1m_nodes_qrom148_zero_loss`).**
When every internal recursion node satisfies `challengeRounds ≤ 256`, `rbrErr ≤ 2^-285` (and a
fortiori `rbrErr ≤ 2^-305`), and `GF(2^320)` algebraic fold degree `≤ 2^20`, each node achieves
`totalNodeErr ≤ 2^-148` (`+20`-bit headroom), so the entire `1,048,576`-node DAG maintains
`treeError ≤ 2^-128` at `T = 2^64` quantum queries! -/
theorem dag_pcd_1m_nodes_qrom148_zero_loss (cone : DagPcdCone)
    (hsize : cone.nodes.length ≤ 2 ^ 20)
    (hnodes : ∀ v ∈ cone.nodes,
      v.challengeRounds ≤ 256 ∧ v.rbrErr ≤ Frac.twoNeg 285 ∧ v.gf320FoldDeg ≤ 2 ^ 20) :
    cone.treeError ≤ Frac.twoNeg 128 := by
  apply dag_pcd_qrom_union_bound cone 128 20 hsize
  intro v hv
  obtain ⟨hk, hrbr, hdeg⟩ := hnodes v hv
  exact cdhz25_qrom_rbr_and_gf320_fold_148 hk hrbr hdeg

/-- Same zero-loss corollary explicitly parameterized for `rbrErr ≤ 2^-305`. -/
theorem dag_pcd_1m_nodes_rbr305_zero_loss (cone : DagPcdCone)
    (hsize : cone.nodes.length ≤ 2 ^ 20)
    (hnodes : ∀ v ∈ cone.nodes,
      v.challengeRounds ≤ 256 ∧ v.rbrErr ≤ Frac.twoNeg 305 ∧ v.gf320FoldDeg ≤ 2 ^ 20) :
    cone.treeError ≤ Frac.twoNeg 128 :=
  dag_pcd_1m_nodes_qrom148_zero_loss cone hsize fun v hv =>
    let ⟨hk, hrbr, hdeg⟩ := hnodes v hv
    ⟨hk, Frac.le_trans hrbr (frac_twoNeg_antitone (by decide)), hdeg⟩

/-! ## 4. Concrete Certified `BinPcs` `Qrom148` Row (`+20`-Bit Headroom) -/

/-- Decidable headroom check for a `BinPcsPlan.Row` targeting `128 + h` QROM bits (`rbr ≤ 2^-(264 + h)`
and `qromEnvelope k rbr ≤ 2^-(128 + h)`). -/
def rowMeetsQromHeadroom (r : Row) (h : Nat) : Bool :=
  r.shapeOk && r.shape.proximity.isSome &&
    decide (r.rbr ≤ Frac.twoNeg (264 + h)) &&
    decide (qromEnvelope r.challengeRounds r.rbr ≤ Frac.twoNeg (128 + h))

/-- Concrete `bitVars = 20` `Qrom148` row (`+14` queries over `Qrom128`'s `176`, same `pad_bits = 8`
under `UniformPlan`!). -/
def qrom148Row20 : Row :=
  { bitVars := 20
    target := .qrom128
    logInvRate := 3
    folds := [5]
    finalVars := 9
    powBits := 16
    agreement := 381697
    mcaM := 876
    mcaD := 19458
    queries := 190 }

/-- Exact kernel certification: `qrom148Row20` (`queries = 190`) achieves `≥ 148`-bit `[CDHZ25]`
QROM soundness (`≤ 2^-148`), while `189` queries misses `148` bits (tight!). -/
theorem qrom148_row20_meets_and_tight :
    rowMeetsQromHeadroom qrom148Row20 20 = true ∧
    rowMeetsQromHeadroom { qrom148Row20 with queries := 189 } 20 = false ∧
    qromEnvelope qrom148Row20.challengeRounds qrom148Row20.rbr +
      (⟨2 ^ 20, 2 ^ 320, Nat.two_pow_pos 320⟩ : Frac) ≤ Frac.twoNeg 148 := by
  decide +kernel

/-- Concrete 4-node reconvergent diamond `DagPcd` cone (`0 -> {1, 2} -> 3`) using `qrom148Row20`
(inhabitance witness proving `dag_pcd_qrom_union_bound` is non-vacuous). -/
def diamondQrom148Cone : DagPcdCone where
  nodes := List.replicate 4 ⟨qrom148Row20.challengeRounds, qrom148Row20.rbr, 2 ^ 16⟩
  parents
    | 0 => []
    | 1 => [0]
    | 2 => [0]
    | 3 => [1, 2]
    | _ => []
  acyclic := by
    intro v hv p hp
    match v with
    | 0 => cases hp
    | 1 => simp at hp; omega
    | 2 => simp at hp; omega
    | 3 => simp at hp; omega
    | v + 4 => simp at hv; omega

theorem diamondQrom148Cone_sound : diamondQrom148Cone.treeError ≤ Frac.twoNeg 128 := by
  apply dag_pcd_qrom_union_bound diamondQrom148Cone 128 20 (by decide)
  intro v hv
  have hmem : v = ⟨qrom148Row20.challengeRounds, qrom148Row20.rbr, 2 ^ 16⟩ :=
    List.eq_of_mem_replicate hv
  subst hmem
  unfold DagPcdNodeSpec.totalNodeErr DagPcdNodeSpec.qromErr
  have hdeg : (⟨2 ^ 16, 2 ^ 320, Nat.two_pow_pos 320⟩ : Frac) ≤
      ⟨2 ^ 20, 2 ^ 320, Nat.two_pow_pos 320⟩ := by
    rw [Frac.le_def]; exact Nat.mul_le_mul_right _ (by decide)
  exact Frac.le_trans (Frac.add_le_add (Frac.le_refl _) hdeg) qrom148_row20_meets_and_tight.2.2

/-! ## 5. Negative Security Teeth (Zero Headroom Loses 20 Bits; `284` RBR Misses `148`) -/

/-- Exact independent failure probability `1 - (1 - 1/b)^m = (b^m - (b - 1)^m) / b^m` for `m`
independent trials each failing with probability `1/b`. -/
def independentFailureFrac (b m : Nat) (hb : 0 < b) : Frac :=
  ⟨b ^ m - (b - 1) ^ m, b ^ m, Nat.pow_pos hb⟩

/-- Elementary second-order Bonferroni inequality over `Nat`: for every `b ≥ 1` and `m ≥ 0`,
`2 b^2 (b - 1)^m + 2 m b^(m + 1) ≤ 2 b^(m + 2) + m (m - 1) b^m`, i.e.,
`1 - (1 - 1/b)^m ≥ m/b - m(m - 1) / (2 b^2)`. -/
theorem bonferroni_pow_bound (b : Nat) (hb : 1 ≤ b) : ∀ m : Nat,
    2 * b ^ 2 * (b - 1) ^ m + 2 * m * b ^ (m + 1) ≤
      2 * b ^ (m + 2) + m * (m - 1) * b ^ m
  | 0 => by
    simp only [Nat.pow_zero, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.zero_mul]
    exact Nat.le_refl _
  | m + 1 => by
    have ih := bonferroni_pow_bound b hb m
    obtain ⟨c, hc⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have hsub : b - 1 = c := by omega
    rw [hsub] at ih ⊢
    -- Multiply `ih` by `c = b - 1` and compare against the `(m + 1)` target.
    have hmul := Nat.mul_le_mul_right c ih
    have hpow1 : c ^ (m + 1) = c ^ m * c := Nat.pow_succ c m
    have hbm1 : b ^ (m + 1) = b ^ m * b := Nat.pow_succ b m
    have hbm2 : b ^ (m + 2) = b ^ (m + 1) * b := Nat.pow_succ b (m + 1)
    have hbm3 : b ^ (m + 3) = b ^ (m + 2) * b := Nat.pow_succ b (m + 2)
    have hmm : (m + 1) * m = m * (m - 1) + 2 * m := by
      cases m with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel]; grind
    have hstep :
        2 * b ^ 2 * (c ^ m * c) + 2 * (m + 1) * (b ^ (m + 1) * b) ≤
          2 * (b ^ (m + 2) * b) + (m + 1) * m * (b ^ m * b) := by
      have hLHS : 2 * b ^ 2 * (c ^ m * c) + 2 * (m + 1) * (b ^ (m + 1) * b) =
          (2 * b ^ 2 * c ^ m + 2 * m * b ^ (m + 1)) * c +
            2 * b ^ (m + 1) * b + 2 * m * b ^ (m + 1) := by
        rw [hc]; grind
      have hRHS : 2 * (b ^ (m + 2) * b) + (m + 1) * m * (b ^ m * b) =
          (2 * b ^ (m + 2) + m * (m - 1) * b ^ m) * c +
            2 * b ^ (m + 1) * b + 2 * m * b ^ (m + 1) + m * (m - 1) * b ^ m := by
        rw [hbm2, hbm1, hmm, hc]; grind
      rw [hLHS, hRHS]
      have hadd := Nat.add_le_add_right hmul (2 * b ^ (m + 1) * b + 2 * m * b ^ (m + 1))
      rw [← Nat.add_assoc] at hadd
      have hadd' :
          (2 * b ^ 2 * c ^ m + 2 * m * b ^ (m + 1)) * c + 2 * b ^ (m + 1) * b + 2 * m * b ^ (m + 1) ≤
            (2 * b ^ (m + 2) + m * (m - 1) * b ^ m) * c + 2 * b ^ (m + 1) * b + 2 * m * b ^ (m + 1) := by
        omega
      exact Nat.le_trans hadd' (Nat.le_add_right _ _)
    simpa only [hpow1, Nat.add_sub_cancel, hbm1, hbm2, hbm3] using hstep

/-- Generic strict lower bound on `1 - (1 - 1/b)^m` from `bonferroni_pow_bound`:
whenever `2 b^2 < 2^k · (2 m b - m (m - 1))`, `Frac.twoNeg k < independentFailureFrac b m hb`.
Parameterized over abstract `(b, m, k)` so `b^m` is never numerically expanded! -/
theorem independentFailureFrac_gt_twoNeg (b m k : Nat) (hb : 0 < b)
    (hcoeff : 2 * b ^ 2 < 2 ^ k * (2 * m * b - m * (m - 1))) :
    Frac.twoNeg k < independentFailureFrac b m hb := by
  have hbonf := bonferroni_pow_bound b (Nat.succ_le_of_lt hb) m
  have h2b2_pos : 0 < 2 * b ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos hb)
  have hbm_pos : 0 < b ^ m := Nat.pow_pos hb
  have hbm1 : b ^ (m + 1) = b ^ m * b := Nat.pow_succ b m
  have hbm2 : b ^ (m + 2) = b ^ m * b ^ 2 := by rw [Nat.pow_add]
  have h1 : 2 * b ^ 2 * (b - 1) ^ m + 2 * m * b * b ^ m ≤
      2 * b ^ 2 * b ^ m + m * (m - 1) * b ^ m := by
    rw [hbm1, hbm2] at hbonf
    have hl : 2 * m * b * b ^ m = 2 * m * (b ^ m * b) := by ac_rfl
    have hr : 2 * b ^ 2 * b ^ m = 2 * (b ^ m * b ^ 2) := by ac_rfl
    rw [hl, hr]
    exact hbonf
  have hdiff_mul :
      (2 * m * b - m * (m - 1)) * b ^ m ≤ 2 * b ^ 2 * (b ^ m - (b - 1) ^ m) := by
    have hsub : (b - 1) ^ m ≤ b ^ m := Nat.pow_le_pow_left (Nat.sub_le _ _) m
    have hsub2 : 2 * b ^ 2 * (b - 1) ^ m ≤ 2 * b ^ 2 * b ^ m := Nat.mul_le_mul_left _ hsub
    rw [Nat.mul_sub_left_distrib (2 * b ^ 2) (b ^ m) ((b - 1) ^ m),
      Nat.sub_mul (2 * m * b) (m * (m - 1)) (b ^ m)]
    omega
  have hstrict :
      2 * b ^ 2 * b ^ m < 2 * b ^ 2 * ((b ^ m - (b - 1) ^ m) * 2 ^ k) := by
    calc 2 * b ^ 2 * b ^ m
        < (2 ^ k * (2 * m * b - m * (m - 1))) * b ^ m :=
          Nat.mul_lt_mul_of_pos_right hcoeff hbm_pos
      _ = 2 ^ k * ((2 * m * b - m * (m - 1)) * b ^ m) := Nat.mul_assoc _ _ _
      _ ≤ 2 ^ k * (2 * b ^ 2 * (b ^ m - (b - 1) ^ m)) :=
          Nat.mul_le_mul_left _ hdiff_mul
      _ = 2 * b ^ 2 * ((b ^ m - (b - 1) ^ m) * 2 ^ k) := by ac_rfl
  rw [Frac.lt_def]
  show 1 * b ^ m < (b ^ m - (b - 1) ^ m) * 2 ^ k
  rw [Nat.one_mul]
  exact Nat.lt_of_mul_lt_mul_left hstrict

theorem frac_lt_of_le_of_lt {a b c : Frac} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [Frac.le_def] at hab
  rw [Frac.lt_def] at hbc ⊢
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right _ hab
  have h2 : b.num * c.den * a.den < c.num * b.den * a.den := Nat.mul_lt_mul_of_pos_right hbc a.pos
  have h3 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
      _ ≤ b.num * a.den * c.den := h1
      _ = b.num * c.den * a.den := by ac_rfl
      _ < c.num * b.den * a.den := h2
      _ = c.num * a.den * b.den := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right h3

/-- **Negative tooth (`tooth_zero_headroom_dag_exceeds_128bit_budget`):**
Without `+20`-bit headroom, an `M = 2^20`-node causal cone with per-node error `ε_node = 2^-128`:
1. Has union bound `M · 2^-128 = 2^-108`, strictly exceeding `2^-128` (`20` bits lost!), AND
2. Even when all `M = 2^20` `2^-128`-tight failure events are mutually independent, the exact
   failure probability `1 - (1 - 2^-128)^(2^20)` strictly exceeds `2^-109` (and hence `2^-128`). -/
theorem tooth_zero_headroom_dag_exceeds_128bit_budget :
    let M := 2 ^ 20
    let epsNode := Frac.twoNeg 128
    -- (1) Union bound equals `2^-108` and strictly violates `2^-128`:
    ((⟨M, 1, Nat.one_pos⟩ : Frac) * epsNode ≤ Frac.twoNeg 108 ∧
     Frac.twoNeg 108 ≤ (⟨M, 1, Nat.one_pos⟩ : Frac) * epsNode ∧
     Frac.twoNeg 128 < (⟨M, 1, Nat.one_pos⟩ : Frac) * epsNode ∧
     ¬ ((⟨M, 1, Nat.one_pos⟩ : Frac) * epsNode ≤ Frac.twoNeg 128)) ∧
    -- (2) Exact independent failure `1 - (1 - 2^-128)^(2^20) > 2^-109 > 2^-128`:
    (Frac.twoNeg 109 < independentFailureFrac (2 ^ 128) M (Nat.two_pow_pos 128) ∧
     ¬ (independentFailureFrac (2 ^ 128) M (Nat.two_pow_pos 128) ≤ Frac.twoNeg 128)) := by
  intro M epsNode
  have h108 : (⟨M, 1, Nat.one_pos⟩ : Frac) * epsNode ≤ Frac.twoNeg 108 ∧
      Frac.twoNeg 108 ≤ (⟨M, 1, Nat.one_pos⟩ : Frac) * epsNode :=
    frac_pow2_mul_twoNeg_eq 108 20
  have hgt128 : Frac.twoNeg 128 < (⟨M, 1, Nat.one_pos⟩ : Frac) * epsNode := by
    rw [Frac.lt_def]
    show 1 * (1 * 2 ^ 128) < (2 ^ 20 * 1) * 2 ^ 128
    rw [Nat.one_mul, Nat.one_mul, Nat.mul_one]
    have h1 : (1 : Nat) < 2 ^ 20 := by decide
    have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos 128)
    simpa only [Nat.one_mul] using h2
  have hind : Frac.twoNeg 109 < independentFailureFrac (2 ^ 128) M (Nat.two_pow_pos 128) :=
    independentFailureFrac_gt_twoNeg (2 ^ 128) M 109 (Nat.two_pow_pos 128) (by decide)
  have hnot128 : ¬ (independentFailureFrac (2 ^ 128) M (Nat.two_pow_pos 128) ≤ Frac.twoNeg 128) :=
    Frac.not_le_of_lt (frac_lt_of_le_of_lt (frac_twoNeg_antitone (by decide)) hind)
  exact ⟨⟨h108.1, h108.2, hgt128, Frac.not_le_of_lt hgt128⟩, ⟨hind, hnot128⟩⟩

/-- Sharp RBR threshold tooth: `284` RBR bits is one bit short of `148` QROM bits under `[CDHZ25]`
at `T = 2^64`, `k = 26` (`~147.65 < 148`). -/
theorem tooth_rbr_284_misses_qrom148 :
    ¬ (qromEnvelope 26 (Frac.twoNeg 284) ≤ Frac.twoNeg 148) := by
  decide +kernel

#assert_std_axioms interactive_rbr_union_bound qromEnvelopeAt_mono
  cdhz25_qrom_rbr285_and_gf320_le_148 cdhz25_qrom_rbr305_le_168
  cdhz25_qrom_rbr_and_gf320_fold_148
  dag_pcd_cone_sound_of_all_nodes_sound dag_pcd_noncompliant_root_implies_node_failure
  dag_pcd_qrom_union_bound dag_pcd_1m_nodes_qrom148_zero_loss dag_pcd_1m_nodes_rbr305_zero_loss
  qrom148_row20_meets_and_tight diamondQrom148Cone_sound
  bonferroni_pow_bound tooth_zero_headroom_dag_exceeds_128bit_budget tooth_rbr_284_misses_qrom148

end Dsig.ConcreteSecurity.DagPcdQromUnionBound

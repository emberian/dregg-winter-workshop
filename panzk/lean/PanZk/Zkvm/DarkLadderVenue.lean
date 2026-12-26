-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tactics.KernelDecide
import Dsig.Compiler.SlabDsl
import Dsig.Compiler.SlabCall
import Dsig.Compiler.SlabRun
import Dsig.Emit.TurboShake
import PanZk.Zkvm.SolanaSquaredL2
import PanZk.Bushel.UnimodularClearing

set_option maxHeartbeats 1200000
set_option autoImplicit false

/-!
# `PanZk.Zkvm.DarkLadderVenue`: Reversible Min-Plus Tap-Out LP Bins, Multi-Tier Incidence `RatPrice` & `(SLBC, SLRN)` Circuit

Promotes `DarkLadder` into a SolanaSquared venue module coupled with Hint-MLWE `AggregateExcessDemand`,
`DRGRIGHT/v1` bearer `(bin, entry_side)` sub-assets, directed network-incidence root systems (`e_i - e_j`
spreads & complete sets) with multi-tier piecewise-concave `ValuationTier` schedules and rational
`RatPrice` weak duality (`incidence_weak_duality_rat`), and a verified `(SLBC, SLRN)` clearing circuit:

1. **Reversible Min-Plus Tap-Out LP Bins**:
   - `prefix_optimal`: $O(n)$ dual certificate `p * k = cost (xs.take k) + discount p xs` without
     replaying search.
   - `Block`, `applyBlock b x = max b.lo (min b.hi (x + b.shift))`, `follow`, `compose`,
     `associative`: associative min-plus monoid of clamped cursor shifts.
   - `tap_conserves`, `tap_out`, `adjacent_exits`, `funded_step`, `funded_run`, `cannot_exit_again`.
   - `tap_out_only_observation`: across ANY two valid trade trajectories ending at the same cursor,
     every LP observes the exact same payout and the vault holds identical `(x, y)` balances
     (zero dependence on intermediate round-trip volume or trade history).
2. **Bearer `(bin, entry_side)` Sub-Assets (`DRGRIGHT/v1`)**:
   - `EntrySide`, `binSubAssetKind`, `binSubAsset`, `binSubAssetKind_inj`, `binSubAsset_ne_native`,
     `binSubAsset_msg_inj`.
3. **Hint-MLWE `AggregateExcessDemand` Flow-Curve Coupling**:
   - `FlowCurveDemand`, `clearAgainstFlowCurve`, `clearAgainstFlowCurve_backed`.
4. **Directed Network-Incidence Root Systems (`e_i - e_j` Spreads) & Multi-Tier `RatPrice` Weak Duality**:
   - `RootIncidenceLeg`, `root_system_spreads_tu` (Poincaré TU via `UnimodularClearing.network_incidence_det_tu`),
   - Multi-tier `IncidenceOrder` (`List ValuationTier`), `RatPrice`, `incidence_weak_duality_rat`,
     and `tooth_half_tick_spread_rat_optimum` (exact half-tick `denom = 2` optimum closing an
     integer-price duality gap).
5. **Clearing Verifier `(SLBC, SLRN)` Circuit & Canonical `"SSQMOSVK1"` Mosaic VK**:
   - `darkLadderCircuit`, `darkLadderDefs`, `darkLadderCircuit_runOkFast`,
     `darkLadderCircuit_sat_sound`, and `darkLadderMosaicVk`
     (`TurboSHAKE256("SSQMOSVK1" || mosaicSubcubeDesc || gbfStructureRoot)`).
-/

namespace PanZk.Zkvm.DarkLadderVenue

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabDsl Dsig.Compiler.SlabCall Dsig.Compiler.SlabGadgets
open PanZk.Zkvm.SolanaSquared (Key Digest Asset native subAsset subAssetMsg subAsset_ne_native subAssetMsg_inj)
open PanZk.Bushel.UnimodularClearing (Matrix IsNetworkCol IsNetworkMatrix det network_incidence_det_tu
  ValuationTier OrderSide tiersLots primalUtility indirectUtility fenchel_young_le sumGoods
  sumGoods_zero sumGoods_congr sumGoods_add sumGoods_mul_left sumGoods_le)

/-! ## 1. Reversible Min-Plus Tap-Out LP Bins -/

structure Lot where
  owner : Nat
  price : Nat
  deriving DecidableEq, Repr

abbrev Ordered (xs : List Lot) := xs.Pairwise (fun a b => a.price ≤ b.price)

def cost : List Lot → Nat
  | [] => 0
  | a :: xs => a.price + cost xs

/-- Sum of positive parts `(p - a.price)` at one supporting price `p` (additive across LPs). -/
def discount (p : Nat) : List Lot → Nat
  | [] => 0
  | a :: xs => (p - a.price) + discount p xs

theorem additive (p : Nat) (a b : List Lot) :
    discount p (a ++ b) = discount p a + discount p b := by
  induction a with
  | nil => simp [discount]
  | cons x a ih => simp [discount, ih, Nat.add_assoc]

/-- Dual lower bound for any selection `ys.Sublist xs`, even ignoring per-owner prefixes. -/
theorem lower {xs ys : List Lot} (sub : ys.Sublist xs) (p : Nat) :
    p * ys.length ≤ cost ys + discount p xs := by
  induction sub with
  | slnil => simp
  | cons a _ ih => simp only [discount]; omega
  | cons_cons a _ ih =>
    simp only [List.length_cons, Nat.mul_succ, cost, discount]
    omega

private theorem exhausted (xs : List Lot) {a : Lot} (h : a ∈ xs) :
    a.price ≤ cost xs := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    simp only [cost]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

def Boundary (a b : List Lot) (p : Nat) : Prop :=
  (∀ x ∈ a, x.price ≤ p) ∧ (∀ y ∈ b, p ≤ y.price)

theorem boundary_exists {a b : List Lot} (h : Ordered (a ++ b)) :
    ∃ p, Boundary a b p := by
  cases b with
  | nil => exact ⟨cost a, fun _ hx => exhausted _ hx, by simp⟩
  | cons v vs =>
    obtain ⟨_, hr, cross⟩ := List.pairwise_append.mp h
    refine ⟨v.price, fun x hx => cross x hx v (by simp), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp hr).1 y hy

theorem tight {a b : List Lot} {p : Nat} (h : Boundary a b p) :
    p * a.length = cost a + discount p (a ++ b) := by
  obtain ⟨ha, hb⟩ := h
  have zero : discount p b = 0 := by
    induction b with
    | nil => rfl
    | cons x xs ih =>
      have hx := hb x (by simp)
      have ht := ih fun y hy => hb y (List.mem_cons_of_mem _ hy)
      simp [discount, Nat.sub_eq_zero_of_le hx, ht]
  rw [additive, zero, Nat.add_zero]
  induction a with
  | nil => simp [cost, discount]
  | cons x xs ih =>
    have hx := ha x (by simp)
    have ht := ih fun y hy => ha y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons, Nat.mul_succ, cost, discount]
    omega

/-- Dual certificate optimality: verifiable in $O(n)$ without replaying a search. -/
theorem prefix_optimal {xs : List Lot} (h : Ordered xs) (k : Nat) (hk : k ≤ xs.length) :
    (∃ p, p * k = cost (xs.take k) + discount p xs) ∧
    (∀ ys : List Lot, ys.Sublist xs → ys.length = k → cost (xs.take k) ≤ cost ys) := by
  obtain ⟨p, hp⟩ := boundary_exists (a := xs.take k) (b := xs.drop k)
    (by rw [List.take_append_drop]; exact h)
  have t := tight hp
  rw [List.take_append_drop, List.length_take_of_le hk] at t
  refine ⟨⟨p, t⟩, ?_⟩
  intro ys sub len
  have lb := lower sub p
  rw [len] at lb
  omega

def owned (i : Nat) (xs : List Lot) : List Lot := xs.filter (fun x => x.owner == i)
def remove (i : Nat) (xs : List Lot) : List Lot := xs.filter (fun x => x.owner != i)

/-- The sole LP tap-out payout: base lots above cursor `k`, quote cost below cursor `k`. -/
def payout (i : Nat) (xs : List Lot) (k : Nat) : Nat × Nat :=
  ((owned i (xs.drop k)).length, cost (owned i (xs.take k)))

private theorem others (xs : List Lot) {i j : Nat} (hne : j ≠ i) :
    owned j (remove i xs) = owned j xs := by
  unfold owned remove
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases h : x.owner = j
  · simp [h, hne]
  · simp [h]

theorem keep_order {xs : List Lot} (h : Ordered xs) (i : Nat) :
    Ordered (remove i xs) := List.Pairwise.filter _ h

theorem owner_prefix (xs : List Lot) (k i : Nat) :
    (owned i xs).take (owned i (xs.take k)).length = owned i (xs.take k) := by
  have eq : owned i xs = owned i (xs.take k) ++ owned i (xs.drop k) := by
    unfold owned
    rw [← List.filter_append, List.take_append_drop]
  rw [eq, List.take_left]

private theorem partition (xs : List Lot) (i : Nat) :
    (owned i xs).length + (remove i xs).length = xs.length ∧
    cost (owned i xs) + cost (remove i xs) = cost xs := by
  unfold owned remove
  induction xs with
  | nil => simp [cost]
  | cons a xs ih =>
    by_cases h : a.owner = i <;> simp [h, cost] <;> omega

theorem tap_conserves (xs : List Lot) (k i : Nat) :
    let rest := remove i xs
    let next := (remove i (xs.take k)).length
    (payout i xs k).1 + (rest.drop next).length = (xs.drop k).length ∧
    (payout i xs k).2 + cost (rest.take next) = cost (xs.take k) := by
  have split : remove i xs = remove i (xs.take k) ++ remove i (xs.drop k) := by
    unfold remove
    rw [← List.filter_append, List.take_append_drop]
  dsimp only [payout]
  rw [split, List.drop_left, List.take_left]
  exact ⟨(partition (xs.drop k) i).1, (partition (xs.take k) i).2⟩

theorem tap_out (xs : List Lot) (k : Nat) {i j : Nat} (hne : j ≠ i) :
    payout j (remove i xs) (remove i (xs.take k)).length = payout j xs k := by
  have split : remove i xs = remove i (xs.take k) ++ remove i (xs.drop k) := by
    unfold remove
    rw [← List.filter_append, List.take_append_drop]
  unfold payout
  rw [split, List.drop_left, List.take_left, others _ hne, others _ hne]

/-- Signed quote transfer moving cursor from `a` to `b` (`> 0` quote into vault). -/
def payment (xs : List Lot) (a b : Nat) : Int :=
  (cost (xs.take b) : Int) - (cost (xs.take a) : Int)

theorem telescope (xs : List Lot) (a b c : Nat) :
    payment xs a b + payment xs b c = payment xs a c := by
  unfold payment; omega

theorem payment_roundtrip_zero (xs : List Lot) (a b : Nat) :
    payment xs a b + payment xs b a = 0 := by
  unfold payment; omega

/-- Reversible min-plus clamped cursor shift `max(lo, min(hi, x + shift))`. -/
structure Block where
  shift : Int
  lo : Int
  hi : Int
  valid : lo ≤ hi

def applyBlock (b : Block) (x : Int) : Int := max b.lo (min b.hi (x + b.shift))

theorem monotone (b : Block) {x y : Int} (h : x ≤ y) :
    applyBlock b x ≤ applyBlock b y := by
  unfold applyBlock; omega

def follow (a b : Block) : Block :=
  ⟨a.shift + b.shift, applyBlock b a.lo, applyBlock b a.hi, monotone b a.valid⟩

theorem compose (a b : Block) (x : Int) :
    applyBlock (follow a b) x = applyBlock b (applyBlock a x) := by
  have ha := a.valid
  have hb := b.valid
  simp only [applyBlock, follow]
  omega

theorem associative (a b c : Block) :
    follow (follow a b) c = follow a (follow b c) := by
  simp only [follow, Int.add_assoc]
  congr 1
  · exact (compose b c a.lo).symm
  · exact (compose b c a.hi).symm

/-- Vault state: sorted bin book, cursor `k`, held base `x`, held quote `y`. -/
structure Vault where
  book : List Lot
  k : Nat
  x : Int
  y : Int
  deriving DecidableEq, Repr

def Backed (v : Vault) : Prop :=
  Ordered v.book ∧ v.k ≤ v.book.length ∧
  v.x = ((v.book.drop v.k).length : Int) ∧ v.y = (cost (v.book.take v.k) : Int)

def move (v : Vault) (k : Nat) : Vault :=
  ⟨v.book, k, v.x - ((k : Int) - v.k), v.y + payment v.book v.k k⟩

def leave (v : Vault) (i : Nat) : Vault :=
  let pay := payout i v.book v.k
  ⟨remove i v.book, (remove i (v.book.take v.k)).length, v.x - pay.1, v.y - pay.2⟩

inductive Step (v : Vault) : Vault → Prop
  | trade (k : Nat) (ok : k ≤ v.book.length) : Step v (move v k)
  | exit (i : Nat) (active : owned i v.book ≠ []) : Step v (leave v i)

theorem funded_step {v w : Vault} (h : Backed v) (s : Step v w) : Backed w := by
  obtain ⟨ord, bound, hx, hy⟩ := h
  cases s with
  | trade k ok =>
    refine ⟨ord, ok, ?_, ?_⟩
    · simp only [move, List.length_drop] at hx ⊢; omega
    · simp only [move, payment]; omega
  | exit i _ =>
    have hp := tap_conserves v.book v.k i
    have sub := (List.take_sublist v.k v.book).filter (fun x => x.owner != i)
    refine ⟨keep_order ord i, sub.length_le, ?_, ?_⟩ <;>
      dsimp only [leave] at hp ⊢ <;> omega

inductive Run (v : Vault) : Vault → Prop
  | start : Run v v
  | next {w u : Vault} (r : Run v w) (s : Step w u) : Run v u

theorem funded_run {v w : Vault} (h : Backed v) (r : Run v w) : Backed w := by
  induction r with
  | start => exact h
  | next _ s ih => exact funded_step ih s

theorem cannot_exit_again (v : Vault) (i : Nat) :
    owned i (leave v i).book = [] := by
  simp only [leave, owned, remove, List.filter_filter]
  apply List.filter_eq_nil_iff.mpr
  intro a _
  simp

private theorem del_comm (xs : List Lot) (i j : Nat) :
    remove i (remove j xs) = remove j (remove i xs) := by
  simp only [remove, List.filter_filter]
  apply List.filter_congr
  intro x _
  exact Bool.and_comm _ _

private theorem del_prefix (xs : List Lot) (i k : Nat) :
    (remove i xs).take (remove i (xs.take k)).length = remove i (xs.take k) := by
  have eq : remove i xs = remove i (xs.take k) ++ remove i (xs.drop k) := by
    unfold remove
    rw [← List.filter_append, List.take_append_drop]
  rw [eq, List.take_left]

theorem adjacent_exits (v : Vault) {i j : Nat} (h : i ≠ j) :
    leave (leave v i) j = leave (leave v j) i := by
  simp only [leave, del_prefix, tap_out v.book v.k h, tap_out v.book v.k (Ne.symm h)]
  rw [del_comm v.book j i, del_comm (v.book.take v.k) j i]
  congr 1 <;> omega

/-- Execute a finite sequence of reversible cursor trades `ks`. -/
def applyTradeSeq (v : Vault) : List Nat → Vault
  | [] => v
  | k :: rest => applyTradeSeq (move v k) rest

private theorem move_move (v : Vault) (k₁ k₂ : Nat) :
    move (move v k₁) k₂ = move v k₂ := by
  simp only [move, payment]
  congr 1 <;> omega

theorem applyTradeSeq_eq_last (v : Vault) (ks : List Nat) (kFinal : Nat) :
    applyTradeSeq v (ks ++ [kFinal]) = move v kFinal := by
  induction ks generalizing v with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.cons_append, applyTradeSeq, ih, move_move]

/-- **Tap-out-only LP observation**: any two trade trajectories ending at the same terminal cursor
`kFinal` leave the vault in the EXACT same state and yield the EXACT same tap-out payout for every
LP `i`, completely independent of intermediate round-trip volume or trade history. -/
theorem tap_out_only_observation (v : Vault) (path₁ path₂ : List Nat) (kFinal : Nat) (i : Nat) :
    let v₁ := applyTradeSeq v (path₁ ++ [kFinal])
    let v₂ := applyTradeSeq v (path₂ ++ [kFinal])
    v₁ = v₂ ∧ payout i v₁.book v₁.k = payout i v₂.book v₂.k ∧ leave v₁ i = leave v₂ i := by
  dsimp only
  rw [applyTradeSeq_eq_last v path₁ kFinal, applyTradeSeq_eq_last v path₂ kFinal]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 2. Bearer `(bin, entry_side)` Sub-Assets (`DRGRIGHT/v1`) -/

/-- Entry side of an LP's reversible bin position: entered with base (`0`) or with quote (`1`). -/
inductive EntrySide where
  | base
  | quote
  deriving DecidableEq, Repr

def EntrySide.bit : EntrySide → Nat
  | .base => 0
  | .quote => 1

/-- Injective 64-bit sub-asset kind encoding `(binId, entrySide)` (`binId * 2 + side.bit`). -/
def binSubAssetKind (binId : Nat) (side : EntrySide) : BitVec 64 :=
  BitVec.ofNat 64 (binId * 2 + side.bit)

/-- Derived `"DRGRIGHT/v1"` bearer sub-asset id for `(binId, entrySide)` issued solely by `venueHome`. -/
def binSubAsset (venueHome : Key) (binId : Nat) (side : EntrySide) : Asset :=
  subAsset venueHome (binSubAssetKind binId side)

theorem binSubAssetKind_inj {b₁ b₂ : Nat} {s₁ s₂ : EntrySide}
    (hb₁ : b₁ < 2 ^ 63) (hb₂ : b₂ < 2 ^ 63)
    (heq : binSubAssetKind b₁ s₁ = binSubAssetKind b₂ s₂) :
    b₁ = b₂ ∧ s₁ = s₂ := by
  have hnat := congrArg BitVec.toNat heq
  unfold binSubAssetKind at hnat
  have hs₁ : s₁.bit < 2 := by cases s₁ <;> decide
  have hs₂ : s₂.bit < 2 := by cases s₂ <;> decide
  have hlt₁ : b₁ * 2 + s₁.bit < 2 ^ 64 := by omega
  have hlt₂ : b₂ * 2 + s₂.bit < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hnat
  have hside : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp [EntrySide.bit] at hnat ⊢ <;> omega
  subst hside
  exact ⟨by omega, rfl⟩

theorem binSubAsset_ne_native (venueHome : Key) (binId : Nat) (side : EntrySide) :
    binSubAsset venueHome binId side ≠ native :=
  subAsset_ne_native venueHome (binSubAssetKind binId side)

theorem binSubAsset_msg_inj {h₁ h₂ : Key} {b₁ b₂ : Nat} {s₁ s₂ : EntrySide}
    (hb₁ : b₁ < 2 ^ 63) (hb₂ : b₂ < 2 ^ 63)
    (e : subAssetMsg h₁ (binSubAssetKind b₁ s₁) = subAssetMsg h₂ (binSubAssetKind b₂ s₂)) :
    h₁ = h₂ ∧ b₁ = b₂ ∧ s₁ = s₂ := by
  obtain ⟨eh, ek⟩ := subAssetMsg_inj e
  obtain ⟨eb, es⟩ := binSubAssetKind_inj hb₁ hb₂ ek
  exact ⟨eh, eb, es⟩

/-! ## 3. Coupling to Hint-MLWE `AggregateExcessDemand` Flow Curves -/

/-- Decrypted aggregate excess-demand curve over `ticks` price levels (`FlowCurve.reconstruct`). -/
structure FlowCurveDemand where
  ticks : Nat
  buyDemand : Nat → Nat
  sellSupply : Nat → Nat
  tickPrice : Nat → Nat

/-- Net aggregate excess demand `D(t) - S(t)` at uniform clearing tick `t`. -/
def netFlowShift (d : FlowCurveDemand) (tick : Nat) : Int :=
  (d.buyDemand tick : Int) - (d.sellSupply tick : Int)

/-- Min-plus clamped cursor advance driven by `AggregateExcessDemand` at `clearingTick`. -/
def flowBlock (v : Vault) (d : FlowCurveDemand) (clearingTick : Nat) : Block :=
  ⟨netFlowShift d clearingTick, 0, (v.book.length : Int), by omega⟩

def clearAgainstFlowCurve (v : Vault) (d : FlowCurveDemand) (clearingTick : Nat) : Vault :=
  let nextK : Nat := (applyBlock (flowBlock v d clearingTick) (v.k : Int)).toNat
  move v nextK

theorem clearAgainstFlowCurve_backed {v : Vault} (hv : Backed v)
    (d : FlowCurveDemand) (clearingTick : Nat) :
    Step v (clearAgainstFlowCurve v d clearingTick) ∧
    Backed (clearAgainstFlowCurve v d clearingTick) ∧
    ∃ p, p * (clearAgainstFlowCurve v d clearingTick).k =
      cost ((clearAgainstFlowCurve v d clearingTick).book.take (clearAgainstFlowCurve v d clearingTick).k) +
      discount p (clearAgainstFlowCurve v d clearingTick).book := by
  unfold clearAgainstFlowCurve
  have hge : 0 ≤ applyBlock (flowBlock v d clearingTick) (v.k : Int) := by
    unfold applyBlock flowBlock; dsimp only; omega
  have hle : applyBlock (flowBlock v d clearingTick) (v.k : Int) ≤ (v.book.length : Int) := by
    unfold applyBlock flowBlock; dsimp only; omega
  have hok : (applyBlock (flowBlock v d clearingTick) (v.k : Int)).toNat ≤ v.book.length := by omega
  have hstep : Step v (move v (applyBlock (flowBlock v d clearingTick) (v.k : Int)).toNat) :=
    Step.trade _ hok
  have hbacked : Backed (move v (applyBlock (flowBlock v d clearingTick) (v.k : Int)).toNat) :=
    funded_step hv hstep
  obtain ⟨⟨p, hp⟩, _⟩ := prefix_optimal hv.1 _ hok
  exact ⟨hstep, hbacked, ⟨p, hp⟩⟩

/-! ## 4. Directed Network-Incidence Root Systems (`e_i - e_j` Spreads) & Multi-Tier `RatPrice` Duality -/

/-- Extended unimodular order leg: single goods, complete sets, consecutive intervals `[l, r]`,
and directed network-incidence root-system spreads `e_i - e_j` (`A_n` root system). -/
inductive RootIncidenceLeg where
  | singleGood (k : Nat)
  | completeSet
  | intervalBasket (start endIdx : Nat)
  | spread (receiveGood deliverGood : Nat)
  deriving DecidableEq, Repr

def RootIncidenceLeg.wellFormed (K : Nat) : RootIncidenceLeg → Bool
  | .singleGood k => decide (k < K)
  | .completeSet => decide (0 < K)
  | .intervalBasket l r => decide (l ≤ r ∧ r < K)
  | .spread i j => decide (i < K ∧ j < K ∧ i ≠ j)

/-- Exact signed incidence coefficient `v_leg[g] ∈ {-1, 0, 1}` for good `g`. -/
def RootIncidenceLeg.coeff (K : Nat) (leg : RootIncidenceLeg) (g : Nat) : Int :=
  if !leg.wellFormed K then 0
  else match leg with
  | .singleGood k => if g = k then 1 else 0
  | .completeSet => if g < K then 1 else 0
  | .intervalBasket l r => if l ≤ g ∧ g ≤ r then 1 else 0
  | .spread i j => if g = i then 1 else if g = j then -1 else 0

/-- Pure directed network-incidence legs (`singleGood` and `e_i - e_j` `spread`). -/
def RootIncidenceLeg.isNetworkArc : RootIncidenceLeg → Bool
  | .singleGood _ => true
  | .spread _ _ => true
  | _ => false

/-- **Poincaré Total Unimodularity for `e_i - e_j` Spread Root Systems (`A_n`)**:
Every `m × m` submatrix drawn from single goods `{e_k}` and directed spreads `{e_i - e_j}` over
any injective subset of goods `rows : Fin m → Nat` is a directed network-incidence matrix and has
exact integer determinant in `{-1, 0, 1}`! -/
theorem root_system_spreads_tu (K m : Nat) (rows : Fin m → Nat)
    (hinj : ∀ i₁ i₂ : Fin m, rows i₁ = rows i₂ → i₁ = i₂)
    (legs : Fin m → RootIncidenceLeg)
    (hnet : ∀ j, (legs j).isNetworkArc = true) :
    let M : Matrix m := fun i j => (legs j).coeff K (rows i)
    det M = -1 ∨ det M = 0 ∨ det M = 1 := by
  intro M
  refine network_incidence_det_tu m M fun j => ?_
  have hj := hnet j
  cases hleg : legs j with
  | completeSet => rw [hleg] at hj; cases hj
  | intervalBasket l r => rw [hleg] at hj; cases hj
  | singleGood k =>
    by_cases hwf : (RootIncidenceLeg.singleGood k).wellFormed K = true
    · refine ⟨fun i => ?_, fun i₁ i₂ h1 h2 => ?_, fun i₁ _ h1 => ?_⟩
      · simp only [M, hleg, RootIncidenceLeg.coeff, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split <;> decide
      · simp only [M, hleg, RootIncidenceLeg.coeff, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2
        split at h1 <;> split at h2 <;> try omega
        rename_i e1 e2
        exact hinj i₁ i₂ (e1.trans e2.symm)
      · simp only [M, hleg, RootIncidenceLeg.coeff, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
        split at h1 <;> omega
    · have hf : (RootIncidenceLeg.singleGood k).wellFormed K = false := by
        cases h : (RootIncidenceLeg.singleGood k).wellFormed K <;> simp_all
      refine ⟨fun i => ?_, fun i₁ _ h1 => ?_, fun i₁ _ h1 => ?_⟩ <;>
        simp [M, hleg, RootIncidenceLeg.coeff, hf] at *
  | spread r d =>
    by_cases hwf : (RootIncidenceLeg.spread r d).wellFormed K = true
    · have hrd : r ≠ d := by
        simp only [RootIncidenceLeg.wellFormed, decide_eq_true_eq] at hwf; exact hwf.2.2
      refine ⟨fun i => ?_, fun i₁ i₂ h1 h2 => ?_, fun i₁ i₂ h1 h2 => ?_⟩
      · simp only [M, hleg, RootIncidenceLeg.coeff, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split
        · exact Or.inr (Or.inr rfl)
        · split <;> decide
      · simp only [M, hleg, RootIncidenceLeg.coeff, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2
        split at h1
        · split at h2
          · rename_i e1 e2; exact hinj i₁ i₂ (e1.trans e2.symm)
          · split at h2 <;> omega
        · split at h1 <;> omega
      · simp only [M, hleg, RootIncidenceLeg.coeff, hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2
        split at h1
        · omega
        · split at h1
          · split at h2
            · omega
            · split at h2
              · rename_i _ e1 _ e2; exact hinj i₁ i₂ (e1.trans e2.symm)
              · omega
          · omega
    · have hf : (RootIncidenceLeg.spread r d).wellFormed K = false := by
        cases h : (RootIncidenceLeg.spread r d).wellFormed K <;> simp_all
      refine ⟨fun i => ?_, fun i₁ _ h1 => ?_, fun i₁ _ h1 => ?_⟩ <;>
        simp [M, hleg, RootIncidenceLeg.coeff, hf] at *

/-- Multi-tier piecewise-concave order over any `RootIncidenceLeg`. -/
structure IncidenceOrder where
  leg : RootIncidenceLeg
  side : OrderSide
  tiers : List ValuationTier
  deriving DecidableEq, Repr

def IncidenceOrder.totalLots (o : IncidenceOrder) : Nat := tiersLots o.tiers

/-- Exact rational price vector `p_k = num[k] / denom` (`denom > 0`, eliminates integer-tick
duality gaps on `{-1, 0, 1}` spread + bundle books, matching `Dsig.DarkCoord.RatPrice`). -/
structure RatPrice where
  num : List Nat
  denom : Nat := 1
  deriving DecidableEq, Repr

def ratAt (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

/-- Scaled leg quote `denom * <p, v_leg> = ∑_{k < K} p.num[k] * leg.coeff K k`. -/
def legRatQuote (K : Nat) (p : RatPrice) (leg : RootIncidenceLeg) : Int :=
  sumGoods K fun k => (ratAt p.num k : Int) * leg.coeff K k

/-- Scaled indirect utility `denom * f_o(<p, v_o>) = ∑_t lots_t * max(0, denom * limit_t - quote_o)`. -/
def scaledIndirectUtility (denom : Nat) (scaledQuote : Int) : List ValuationTier → Int
  | [] => 0
  | t :: rest =>
    (t.lots : Int) * max 0 ((denom : Int) * t.limitPrice - scaledQuote) +
      scaledIndirectUtility denom scaledQuote rest

/-- Scaled Fenchel–Young inequality over rational prices `p = num / denom`:
`denom * u_o(z) - z * (denom * <p, v_o>) ≤ scaledIndirectUtility denom (denom * <p, v_o>) tiers`. -/
theorem fenchel_young_rat_le (denom : Nat) (scaledQuote : Int) :
    ∀ (tiers : List ValuationTier) (z : Nat), z ≤ tiersLots tiers →
      (denom : Int) * primalUtility tiers z - (z : Int) * scaledQuote ≤
        scaledIndirectUtility denom scaledQuote tiers
  | [], z, hz => by
    simp only [tiersLots] at hz
    have : z = 0 := by omega
    subst this
    simp [primalUtility, scaledIndirectUtility]
  | t :: rest, z, hz => by
    simp only [tiersLots] at hz
    simp only [primalUtility, scaledIndirectUtility]
    have hrem : z - min z t.lots ≤ tiersLots rest := by omega
    have ih := fenchel_young_rat_le denom scaledQuote rest (z - min z t.lots) hrem
    have hzSplit : (z : Int) = ((min z t.lots : Nat) : Int) + ((z - min z t.lots : Nat) : Int) := by omega
    have htakeLe : ((min z t.lots : Nat) : Int) ≤ (t.lots : Int) := by omega
    have htakeNonneg : (0 : Int) ≤ ((min z t.lots : Nat) : Int) := by omega
    have hmarginLe : (denom : Int) * t.limitPrice - scaledQuote ≤
        max 0 ((denom : Int) * t.limitPrice - scaledQuote) := Int.le_max_right _ _
    have hmaxNonneg : (0 : Int) ≤ max 0 ((denom : Int) * t.limitPrice - scaledQuote) := Int.le_max_left _ _
    have hstep1 := Int.mul_le_mul_of_nonneg_left hmarginLe htakeNonneg
    have hstep2 := Int.mul_le_mul_of_nonneg_right htakeLe hmaxNonneg
    have h1 : (denom : Int) * (((min z t.lots : Nat) : Int) * t.limitPrice +
        primalUtility rest (z - min z t.lots)) =
        ((min z t.lots : Nat) : Int) * ((denom : Int) * t.limitPrice) +
        (denom : Int) * primalUtility rest (z - min z t.lots) := by
      rw [Int.mul_add, Int.mul_left_comm]
    have h2 : (z : Int) * scaledQuote =
        ((min z t.lots : Nat) : Int) * scaledQuote +
        ((z - min z t.lots : Nat) : Int) * scaledQuote := by
      rw [hzSplit, Int.add_mul]
    have h3 : ((min z t.lots : Nat) : Int) * ((denom : Int) * t.limitPrice - scaledQuote) =
        ((min z t.lots : Nat) : Int) * ((denom : Int) * t.limitPrice) -
        ((min z t.lots : Nat) : Int) * scaledQuote := Int.mul_sub ..
    omega

/-- Signed net leg demand for an order of side `buy` (`+z`) or `sell` (`z - totalLots`, where `z`
is the retained quantity and `totalLots - z` is sold, matching `incidence.rs`). -/
def orderNetQty (side : OrderSide) (totalLots z : Nat) : Int :=
  match side with
  | .buy => (z : Int)
  | .sell => (z : Int) - (totalLots : Int)

/-- Dual endowment supply term (`0` for buyers; `totalLots * scaledQuote` for sellers, matching
`evaluate_incidence_dual` in `incidence.rs`). -/
def orderDualSupplyTerm (side : OrderSide) (totalLots : Nat) (scaledQuote : Int) : Int :=
  match side with
  | .buy => 0
  | .sell => (totalLots : Int) * scaledQuote

def incidenceNet (K : Nat) : List IncidenceOrder → List Nat → Nat → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | o :: os, z :: zs, k =>
    orderNetQty o.side o.totalLots z * o.leg.coeff K k + incidenceNet K os zs k

def incidenceWelfare : List IncidenceOrder → List Nat → Int
  | [], _ => 0
  | _, [] => 0
  | o :: os, z :: zs => primalUtility o.tiers z + incidenceWelfare os zs

def incidenceTotalRatQuote (K : Nat) (p : RatPrice) : List IncidenceOrder → List Nat → Int
  | [], _ => 0
  | _, [] => 0
  | o :: os, z :: zs =>
    orderNetQty o.side o.totalLots z * legRatQuote K p o.leg + incidenceTotalRatQuote K p os zs

def incidenceScaledDualSum (K : Nat) (p : RatPrice) : List IncidenceOrder → Int
  | [] => 0
  | o :: os =>
    scaledIndirectUtility p.denom (legRatQuote K p o.leg) o.tiers +
      orderDualSupplyTerm o.side o.totalLots (legRatQuote K p o.leg) +
      incidenceScaledDualSum K p os

def incidenceFeasibleAllocs : List IncidenceOrder → List Nat → Prop
  | [], [] => True
  | o :: os, z :: zs => z ≤ o.totalLots ∧ incidenceFeasibleAllocs os zs
  | _, _ => False

private theorem innerProd_incidenceNet_eq (K : Nat) (p : RatPrice) :
    ∀ (orders : List IncidenceOrder) (alloc : List Nat),
      sumGoods K (fun k => (ratAt p.num k : Int) * incidenceNet K orders alloc k) =
        incidenceTotalRatQuote K p orders alloc
  | [], _ => by simp only [incidenceNet, incidenceTotalRatQuote, Int.mul_zero]; exact sumGoods_zero K
  | _ :: _, [] => by simp only [incidenceNet, incidenceTotalRatQuote, Int.mul_zero]; exact sumGoods_zero K
  | o :: os, z :: zs => by
    simp only [incidenceNet, incidenceTotalRatQuote, legRatQuote]
    have hsplit : sumGoods K (fun k =>
        (ratAt p.num k : Int) * (orderNetQty o.side o.totalLots z * o.leg.coeff K k + incidenceNet K os zs k)) =
        sumGoods K (fun k => orderNetQty o.side o.totalLots z * ((ratAt p.num k : Int) * o.leg.coeff K k)) +
        sumGoods K (fun k => (ratAt p.num k : Int) * incidenceNet K os zs k) := by
      rw [← sumGoods_add]
      refine sumGoods_congr fun k _ => ?_
      rw [Int.mul_add, Int.mul_left_comm]
    rw [hsplit, sumGoods_mul_left, innerProd_incidenceNet_eq K p os zs]

private theorem incidence_orders_weak_rat_le (K : Nat) (p : RatPrice) :
    ∀ (orders : List IncidenceOrder) (alloc : List Nat),
      incidenceFeasibleAllocs orders alloc →
      (p.denom : Int) * incidenceWelfare orders alloc - incidenceTotalRatQuote K p orders alloc ≤
        incidenceScaledDualSum K p orders
  | [], [], _ => by simp [incidenceWelfare, incidenceTotalRatQuote, incidenceScaledDualSum]
  | o :: os, z :: zs, ⟨hz, hrest⟩ => by
    have h1 := fenchel_young_rat_le p.denom (legRatQuote K p o.leg) o.tiers z hz
    have h2 := incidence_orders_weak_rat_le K p os zs hrest
    simp only [incidenceWelfare, incidenceTotalRatQuote, incidenceScaledDualSum, Int.mul_add]
    cases o.side with
    | buy =>
      simp only [orderNetQty, orderDualSupplyTerm, Int.add_zero]
      omega
    | sell =>
      simp only [orderNetQty, orderDualSupplyTerm]
      rw [Int.sub_mul]
      omega

/-- **Rational Weak Duality for Multi-Tier Directed-Incidence Clearing (`incidence_weak_duality_rat`)**:
Over ANY multi-tier piecewise-concave `IncidenceOrder` book (mixing both `.buy` and `.sell` orders
over single goods, intervals, complete sets, and `e_i - e_j` spreads) and ANY valid rational price
vector `p : RatPrice` (`0 < p.denom`) on the scaled simplex `∑_{k < K} p.num[k] = p.denom * setScale`,
every supply-feasible allocation `(alloc, sets)` satisfies
`(p.denom : Int) * (welfare - sets * setScale) ≤ incidenceScaledDualSum`. -/
theorem incidence_weak_duality_rat (K setScale : Nat) (orders : List IncidenceOrder)
    (alloc : List Nat) (sets : Int) (p : RatPrice)
    (_hDenom : 0 < p.denom)
    (hSimp : sumGoods K (fun k => (ratAt p.num k : Int)) = (p.denom : Int) * (setScale : Int))
    (hFeas : incidenceFeasibleAllocs orders alloc)
    (hClear : ∀ k < K, incidenceNet K orders alloc k ≤ sets) :
    (p.denom : Int) * (incidenceWelfare orders alloc - sets * (setScale : Int)) ≤
      incidenceScaledDualSum K p orders := by
  have hweak := incidence_orders_weak_rat_le K p orders alloc hFeas
  have hpriced : incidenceTotalRatQuote K p orders alloc ≤ sets * ((p.denom : Int) * (setScale : Int)) := by
    rw [← innerProd_incidenceNet_eq]
    calc sumGoods K (fun k => (ratAt p.num k : Int) * incidenceNet K orders alloc k)
        ≤ sumGoods K (fun k => sets * (ratAt p.num k : Int)) := by
          refine sumGoods_le K _ _ fun k hk => ?_
          rw [Int.mul_comm sets]
          exact Int.mul_le_mul_of_nonneg_left (hClear k hk) (by omega)
      _ = sets * sumGoods K (fun k => (ratAt p.num k : Int)) := sumGoods_mul_left K sets _
      _ = sets * ((p.denom : Int) * (setScale : Int)) := by rw [hSimp]
  have hsub : (p.denom : Int) * (incidenceWelfare orders alloc - sets * (setScale : Int)) =
      (p.denom : Int) * incidenceWelfare orders alloc - sets * ((p.denom : Int) * (setScale : Int)) := by
    rw [Int.mul_sub, Int.mul_left_comm]
  omega

/-- Half-tick rational dual optimum KAT on a 2-good `e_0 - e_1` / `e_1 - e_0` spread + single-good
book (`scale = 1`, `orders = [singleGood 0 @ 1 (1), singleGood 1 @ 1 (1), spread 0 1 @ 0 (2),
spread 1 0 @ 0 (2)]`): primal surplus `= 1` (`alloc = [1, 1, 0, 0], sets = 1`) achieves ZERO
duality gap at `p = (1/2, 1/2)` (`denom = 2`), whereas both integer simplex prices `(1, 0)` and
`(0, 1)` have strictly positive duality gap (`3 > 1`). -/
theorem tooth_half_tick_spread_rat_optimum :
    let orders : List IncidenceOrder :=
      [ ⟨.singleGood 0, .buy, [⟨1, 1⟩]⟩
      , ⟨.singleGood 1, .buy, [⟨1, 1⟩]⟩
      , ⟨.spread 0 1, .buy, [⟨0, 2⟩]⟩
      , ⟨.spread 1 0, .buy, [⟨0, 2⟩]⟩ ]
    let alloc : List Nat := [1, 1, 0, 0]
    let pHalf : RatPrice := ⟨[1, 1], 2⟩
    let pInt0 : RatPrice := ⟨[1, 0], 1⟩
    let pInt1 : RatPrice := ⟨[0, 1], 1⟩
    0 < pHalf.denom ∧
    (pHalf.denom : Int) * (incidenceWelfare orders alloc - 1 * 1) = incidenceScaledDualSum 2 pHalf orders ∧
    (pInt0.denom : Int) * (incidenceWelfare orders alloc - 1 * 1) < incidenceScaledDualSum 2 pInt0 orders ∧
    (pInt1.denom : Int) * (incidenceWelfare orders alloc - 1 * 1) < incidenceScaledDualSum 2 pInt1 orders := by
  kernel_decide

/-- Mixed Buy + Sell Walrasian clearing KAT (`OrderSide.buy` + `OrderSide.sell` on both single-good
and `e_0 - e_1` spread legs, `setScale = 10`, `sets = 0`): buyer wants 2 lots of good 0 at `8`,
seller offers 2 lots of good 1 at `3`, and spread seller offers 2 lots of `e_0 - e_1` at `4`.
At `p = (7, 3)` (`denom = 1`), net demand is identically `0` on both goods and primal welfare (`16`)
equals the exact dual bound (`2 + 6 + 8 = 16`). -/
theorem tooth_mixed_buy_sell_spread_rat_optimum :
    let orders : List IncidenceOrder :=
      [ ⟨.singleGood 0, .buy, [⟨8, 2⟩]⟩
      , ⟨.singleGood 1, .sell, [⟨3, 2⟩]⟩
      , ⟨.spread 0 1, .sell, [⟨4, 2⟩]⟩ ]
    let alloc : List Nat := [2, 0, 0]
    let p : RatPrice := ⟨[7, 3], 1⟩
    0 < p.denom ∧
    incidenceNet 2 orders alloc 0 = 0 ∧
    incidenceNet 2 orders alloc 1 = 0 ∧
    (p.denom : Int) * (incidenceWelfare orders alloc - 0 * 10) = incidenceScaledDualSum 2 p orders := by
  kernel_decide

/-! ## 5. `(SLBC, SLRN)` Clearing Verifier Circuit & Canonical `"SSQMOSVK1"` Mosaic VK -/

private def le8Bytes (n : Nat) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((n / 256 ^ i) % 256)

private def numBytes : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * numBytes bs

private def frameBytes (b : List UInt8) : List UInt8 :=
  le8Bytes b.length ++ b

def mosaicVkDigest (mosaicSubcubeDesc gbfStructureRoot : List UInt8) : Digest :=
  let pre := frameBytes "SSQMOSVK1".toUTF8.data.toList ++
    frameBytes mosaicSubcubeDesc ++ frameBytes gbfStructureRoot
  BitVec.ofNat 400 (numBytes (Dsig.Emit.turboShake256List pre 0x1f 50))

/-- Domain separation tag `"DRGLADDER1"` for in-circuit `TurboSHAKE256` commitment to the 4 sorted
ladder bin prices `[p0, p1, p2, p3]`. -/
def darkLadderCommitTag : List UInt8 :=
  "DRGLADDER1".toUTF8.data.toList

private def constW (v : BitVec 64) : SlabM WWord := do
  let x ← allocPrivWord
  emitRow (SlabAndRow.eqLin x.lin (SlabLin.const v))
  return x

private theorem constW_pubIoRev (v : BitVec 64) (s : SlabSt) :
    ((constW v).run s).2.pubIoRev = s.pubIoRev := rfl

private theorem constW_sound (w : Nat → BitVec 64) (v : BitVec 64) :
    SlabSound w (constW v) (fun x => x.val w = v) := by
  unfold constW
  apply (allocPrivWord_sound w).step; intro x _
  apply (emitRow_sound w _).step; intro _ h
  rw [eqLin_sat_iff, WWord.eval_lin, eval_const] at h
  exact SlabSound.pure w x h

private theorem sar63_of_srl63_bv (v : BitVec 64) :
    v.sshiftRight 63 = if (v >>> 63).toNat = 1 then BitVec.allOnes 64 else 0#64 := by
  have hmsb : (v >>> 63).toNat = v.msb.toNat := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have := v.isLt
    have : v.toNat / 2 ^ 63 < 2 := by omega
    by_cases hh : v.toNat / 2 ^ 63 % 2 = 1 <;> simp [hh] <;> omega
  rw [hmsb]
  cases hm : v.msb
  · simp only [Bool.toNat_false, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight]
    by_cases hi0 : i = 0
    · subst hi0; simpa [BitVec.msb_eq_getLsbD_last] using hm
    · simp [show ¬ (63 + i < 64) by omega, show ¬ (64 ≤ i) by omega, hm]
  · simp only [Bool.toNat_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes, decide_eq_true hi]
    by_cases hi0 : i = 0
    · subst hi0; simpa [BitVec.msb_eq_getLsbD_last] using hm
    · simp [show ¬ (63 + i < 64) by omega, show ¬ (64 ≤ i) by omega, hm]

/-- Compute an in-circuit 64-bit mask `m` equal to `BitVec.allOnes 64` iff `k.toNat ≤ (x.val w).toNat`
and `0#64` otherwise (`2` words, `2` AND rows, 100% schedulable via `Def.carry` + `Def.row`). -/
private def isGeConstMaskW (k : BitVec 64) (x : WWord) : SlabM WWord := do
  let c ← allocPrivWord
  let m ← allocPrivWord
  emitRows
    [ carryRow x.lin (SlabLin.const (~~~k)) (SlabLin.const 1#64) c.idx
    , SlabAndRow.eqLin m.lin (SlabLin.shift c.idx (.sar 63)) ]
  return m

private theorem isGeConstMaskW_pubIoRev (k : BitVec 64) (x : WWord) (s : SlabSt) :
    ((isGeConstMaskW k x).run s).2.pubIoRev = s.pubIoRev := rfl

private theorem isGeConstMaskW_sound (w : Nat → BitVec 64) (k : BitVec 64) (x : WWord) :
    SlabSound w (isGeConstMaskW k x)
      (fun m => m.val w = if k.toNat ≤ (x.val w).toNat then BitVec.allOnes 64 else 0#64) := by
  unfold isGeConstMaskW
  apply (allocPrivWord_sound w).step; intro c _
  apply (allocPrivWord_sound w).step; intro m _
  apply (emitRows_sound w _).step; intro _ hrows
  apply SlabSound.pure
  have hcr := hrows _ List.mem_cons_self
  have hmr := hrows _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc := (carryRow_spec (by rw [eval_const]; exact one_bits) hcr).1
  rw [WWord.eval_lin, eval_const, eval_const, show ((1#64).getLsbD 0).toNat = 1 from by decide,
    BitVec.toNat_not] at hc
  rw [eqLin_sat_iff, WWord.eval_lin, eval_shift] at hmr
  have hsar : (SlabShiftOp.sar 63).eval (w c.idx) = (w c.idx).sshiftRight 63 := rfl
  rw [hsar, sar63_of_srl63_bv, hc] at hmr
  rw [hmr]
  have hk := k.isLt
  have hx := (x.val w).isLt
  by_cases hle : k.toNat ≤ (x.val w).toNat
  · have hge : 2 ^ 64 ≤ (x.val w).toNat + (2 ^ 64 - 1 - k.toNat) + 1 := by omega
    simp [hle, hge]
  · have hlt : ¬ (2 ^ 64 ≤ (x.val w).toNat + (2 ^ 64 - 1 - k.toNat) + 1) := by omega
    simp [hle, hlt]

private def vecAt {n : Nat} (v : WVec n) (i : Nat) (hi : i < n) : WWord :=
  v.words[i]'(by rw [v.len_eq]; exact hi)

private theorem vecAt_val {n : Nat} (v : WVec n) (i : Nat) (hi : i < n) (w : Nat → BitVec 64) :
    (vecAt v i hi).val w = (v.vals w)[i]'(by simp [WVec.vals, v.len_eq, hi]) := by
  simp [vecAt, WVec.vals]

/-- Wire handles for the committed 4-bin `DarkLadder` clearing verifier circuit:
`pub` carries `10` `Word64` public inputs
`[bookCommit[0..3], cursorAfter, baseAfter, yQuoteAfter, boundaryPrice, clampLo, clampHi]`,
while `p0..p3` are private witness bin prices cryptographically bound to `bookCommit`. -/
structure DarkLadderClearWires where
  pub : WVec 10
  p0 : WWord
  p1 : WWord
  p2 : WWord
  p3 : WWord
  deriving DecidableEq, Repr

/-- Monadic `SlabM` specification of the committed 4-bin `DarkLadder` clearing verifier circuit:
1. Binds private bin prices `[p0, p1, p2, p3]` to public `bookCommit = TurboSHAKE256("DRGLADDER1" || LE(p0..p3))`.
2. Enforces sorted bin order `p0 ≤ p1 ≤ p2 ≤ p3`.
3. Enforces vault base conservation (`baseAfter + cursorAfter = 4`) and min-plus `Block` clamp bounds
   (`clampLo ≤ cursorAfter ≤ clampHi`).
4. Computes `costAfter = ∑_{i < cursorAfter} p_i` IN-CIRCUIT from the committed bins and enforces
   `yQuoteAfter = costAfter` (zero unconstrained `costAfter`!).
5. Enforces exact `boundaryPrice` separator inequalities on all 4 committed bins (`p_i ≤ boundaryPrice`
   for `i < cursorAfter`, `boundaryPrice ≤ p_i` for `i ≥ cursorAfter`), which implies exact
   `prefix_optimal` (`boundaryPrice * cursorAfter = cost (book.take cursorAfter) + discount boundaryPrice book`). -/
def darkLadderClearM : SlabM DarkLadderClearWires := do
  let pub ← allocPubVec 10
  let bookCommit : WVec 4 := ⟨pub.words.take 4, by simp [pub.len_eq]⟩
  let cursorAfter := vecAt pub 4 (by decide)
  let baseAfter := vecAt pub 5 (by decide)
  let yQuoteAfter := vecAt pub 6 (by decide)
  let boundaryPrice := vecAt pub 7 (by decide)
  let clampLo := vecAt pub 8 (by decide)
  let clampHi := vecAt pub 9 (by decide)
  let p0 ← allocPrivWord
  let p1 ← allocPrivWord
  let p2 ← allocPrivWord
  let p3 ← allocPrivWord
  let computedCommit ← turboShake1BlockW darkLadderCommitTag ⟨[p0, p1, p2, p3], rfl⟩
  assertEqVec computedCommit bookCommit
  assertLeW p0 p1
  assertLeW p1 p2
  assertLeW p2 p3
  let four ← constW 4#64
  assertAddNoOverflowW baseAfter cursorAfter four
  assertLeW clampLo cursorAfter
  assertLeW cursorAfter clampHi
  let zero ← constW 0#64
  let m0 ← isGeConstMaskW 1#64 cursorAfter
  let m1 ← isGeConstMaskW 2#64 cursorAfter
  let m2 ← isGeConstMaskW 3#64 cursorAfter
  let m3 ← isGeConstMaskW 4#64 cursorAfter
  let c0 ← selectMaskW m0 p0 zero
  let c1 ← selectMaskW m1 p1 zero
  let c2 ← selectMaskW m2 p2 zero
  let c3 ← selectMaskW m3 p3 zero
  let s01 ← addNoOverflowW c0 c1
  let s23 ← addNoOverflowW c2 c3
  let costAfter ← addNoOverflowW s01 s23
  assertEqW yQuoteAfter costAfter
  assertLeW c0 boundaryPrice
  assertLeW c1 boundaryPrice
  assertLeW c2 boundaryPrice
  assertLeW c3 boundaryPrice
  let b0 ← selectMaskW m0 zero boundaryPrice
  assertLeW b0 p0
  let b1 ← selectMaskW m1 zero boundaryPrice
  assertLeW b1 p1
  let b2 ← selectMaskW m2 zero boundaryPrice
  assertLeW b2 p2
  let b3 ← selectMaskW m3 zero boundaryPrice
  assertLeW b3 p3
  pure ⟨pub, p0, p1, p2, p3⟩

/-- The committed 4-bin `DarkLadder` `(SLBC)` circuit wrapped in `Dsig.Compiler.SlabCall.Circuit`. -/
def darkLadderCircuit : Dsig.Compiler.SlabCall.Circuit :=
  ⟨SlabM.build darkLadderClearM, []⟩

/-- Input word indices (`0..13`: the 10 public words + 4 private committed bin prices `p0..p3`). -/
def darkLadderInputs : List Nat := List.range 14

/-- Explicit `(SLRN)` witness definition list (`List Dsig.Compiler.SlabCall.Def`) computing all 359
derived words (the 325-word `TurboSHAKE256` book commitment + sortedness/clamp/prefix/cost/separator
witnesses) deterministically from `darkLadderInputs`. -/
def darkLadderDefs : List Dsig.Compiler.SlabCall.Def :=
  ((List.range 325).map fun j => .row (14 + j) j) ++
  [ .carry 339 329, .carry 340 331, .carry 341 333
  , .row 342 335
  , .carry 343 338, .carry 344 340
  , .row 345 342
  , .carry 346 343, .row 347 344
  , .carry 348 345, .row 349 346
  , .carry 350 347, .row 351 348
  , .carry 352 349, .row 353 350
  , .row 354 351, .row 355 352, .row 356 353, .row 357 354
  , .sum 358 355, .sum 359 357, .sum 360 359
  , .carry 361 362, .carry 362 364, .carry 363 366, .carry 364 368
  , .row 365 370, .carry 366 371
  , .row 367 373, .carry 368 374
  , .row 369 376, .carry 370 377
  , .row 371 379, .carry 372 380 ]

#guard darkLadderCircuit.runOkFast (fun _ => none) darkLadderInputs
  (darkLadderCircuit.schedule darkLadderInputs)

#guard darkLadderCircuit.runOkFast (fun _ => none) darkLadderInputs darkLadderDefs

private theorem contains_insAll_of_mem : ∀ (l : List Nat) (m : Std.HashSet Nat) (a : Nat),
    (a ∈ l ∨ m.contains a = true) → (Dsig.Compiler.SlabCall.insAll m l).contains a = true
  | [], _, _, .inl h => nomatch h
  | [], _, _, .inr h => h
  | i :: l, m, a, h => by
    refine contains_insAll_of_mem l (m.insert i) a ?_
    rcases h with hmem | hcont
    · rcases List.mem_cons.1 hmem with rfl | htail
      · right; rw [Std.HashSet.contains_insert]; simp
      · left; exact htail
    · right; rw [Std.HashSet.contains_insert]; simp [hcont]

private def insBits (known : Nat) : List Nat → Nat
  | [] => known
  | w :: ws => insBits (known ||| 2 ^ w) ws

private theorem testBit_insBits : ∀ (ws : List Nat) (known u : Nat),
    (insBits known ws).testBit u = true → u ∈ ws ∨ known.testBit u = true
  | [], _, _, h => .inr h
  | w :: ws, known, u, h => by
    rcases testBit_insBits ws (known ||| 2 ^ w) u h with hmem | hbit
    · exact .inl (List.mem_cons_of_mem w hmem)
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hbit
      rcases hbit with hk | heq
      · exact .inr hk
      · subst heq; exact .inl List.mem_cons_self

private def checkBits (x : Dsig.Compiler.SlabCall.Circuit.Ix) (fn : Dsig.Compiler.SlabCall.Fns) :
    Nat → List Dsig.Compiler.SlabCall.Def → Option Nat
  | known, [] => some known
  | known, d :: ds =>
    match x.step fn d with
    | some s =>
      if s.wf && s.reads.all (fun w => known.testBit w) then
        checkBits x fn (insBits known s.dsts) ds
      else none
    | none => none

private theorem checkBits_sound (x : Dsig.Compiler.SlabCall.Circuit.Ix)
    (fn : Dsig.Compiler.SlabCall.Fns) :
    ∀ (ds : List Dsig.Compiler.SlabCall.Def) (kb : Nat) (ks : Std.HashSet Nat) (out : Nat),
      (∀ w, kb.testBit w = true → ks.contains w = true) →
      checkBits x fn kb ds = some out →
      ∃ after, x.check fn ks ds = some after ∧ ∀ w, out.testBit w = true → after.contains w = true
  | [], kb, ks, out, hcov, hchk => by
    simp only [checkBits, Option.some.injEq] at hchk
    subst hchk
    exact ⟨ks, rfl, hcov⟩
  | d :: ds, kb, ks, out, hcov, hchk => by
    simp only [checkBits] at hchk
    cases hs : x.step fn d with
    | none => simp [hs] at hchk
    | some s =>
      simp only [hs] at hchk
      split at hchk
      · rename_i hok
        simp only [Bool.and_eq_true, List.all_eq_true] at hok
        have hreads : s.reads.all ks.contains = true :=
          List.all_eq_true.2 fun w hw => hcov w (hok.2 w hw)
        have hcov' : ∀ w, (insBits kb s.dsts).testBit w = true →
            (Dsig.Compiler.SlabCall.insAll ks s.dsts).contains w = true := by
          intro w hw
          rcases testBit_insBits s.dsts kb w hw with hd | hk
          · exact contains_insAll_of_mem _ _ _ (.inl hd)
          · exact contains_insAll_of_mem _ _ _ (.inr (hcov w hk))
        obtain ⟨after, hrest, hout⟩ := checkBits_sound x fn ds (insBits kb s.dsts)
          (Dsig.Compiler.SlabCall.insAll ks s.dsts) out hcov' hchk
        exact ⟨after, by
          simp only [Dsig.Compiler.SlabCall.Circuit.Ix.check, hs, hok.1, hreads,
            Bool.and_self, ↓reduceIte, hrest], hout⟩
      · cases hchk

private def runOkBits (c : Dsig.Compiler.SlabCall.Circuit) (fn : Dsig.Compiler.SlabCall.Fns)
    (inputs : List Nat) (ds : List Dsig.Compiler.SlabCall.Def) : Bool :=
  match checkBits c.ix fn (insBits 0 inputs) ds with
  | some after => (List.range c.base.numWords).all (fun w => after.testBit w)
  | none => false

private theorem runOkFast_of_runOkBits (c : Dsig.Compiler.SlabCall.Circuit)
    (fn : Dsig.Compiler.SlabCall.Fns) (inputs : List Nat) (ds : List Dsig.Compiler.SlabCall.Def)
    (h : runOkBits c fn inputs ds = true) :
    c.runOkFast fn inputs ds = true := by
  unfold runOkBits at h
  cases hchk : checkBits c.ix fn (insBits 0 inputs) ds with
  | none => simp [hchk] at h
  | some out =>
    simp only [hchk, List.all_eq_true] at h
    have hinit : ∀ w, (insBits 0 inputs).testBit w = true →
        (Dsig.Compiler.SlabCall.insAll {} inputs).contains w = true := by
      intro w hw
      rcases testBit_insBits inputs 0 w hw with hmem | hzero
      · exact contains_insAll_of_mem inputs {} w (.inl hmem)
      · simp at hzero
    obtain ⟨after, hfast, hout⟩ := checkBits_sound c.ix fn ds (insBits 0 inputs) _ out hinit hchk
    unfold Dsig.Compiler.SlabCall.Circuit.runOkFast
    rw [hfast]
    exact List.all_eq_true.2 fun w hw => hout w (h w hw)

/-- Kernel-checked proof that `(darkLadderCircuit, darkLadderDefs)` passes `runOkFast`. -/
theorem darkLadderCircuit_runOkFast :
    darkLadderCircuit.runOkFast (fun _ => none) darkLadderInputs darkLadderDefs = true :=
  runOkFast_of_runOkBits darkLadderCircuit (fun _ => none) darkLadderInputs darkLadderDefs
    (by kernel_decide)

/-- Soundness of `darkLadderCircuit`: every satisfying witness produces 4 committed ladder bin prices
`[p0, p1, p2, p3]` matching the public 32-byte `TurboSHAKE256("DRGLADDER1" || LE(p0..p3))` digest,
sorted (`Ordered book`), with vault base backing `xAfter + k = 4`, min-plus clamp bounds
`lo ≤ k ≤ hi`, exact in-circuit computed quote cost `yAfter = cost (book.take k)`, AND exact
`prefix_optimal` dual optimality `bp * k = cost (book.take k) + discount bp book` on the committed book. -/
theorem darkLadderCircuit_sat_sound {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : darkLadderCircuit.Sat pubIo w) :
    ∃ (bookCommit : List (BitVec 64)) (k xAfter yAfter bp lo hi p0 p1 p2 p3 : BitVec 64),
      let book : List Lot :=
        [⟨0, p0.toNat⟩, ⟨1, p1.toNat⟩, ⟨2, p2.toNat⟩, ⟨3, p3.toNat⟩]
      [p0, p1, p2, p3] = [w 10, w 11, w 12, w 13] ∧
      pubIo = bookCommit ++ [k, xAfter, yAfter, bp, lo, hi] ∧
      bookCommit = turboShake1Block32 darkLadderCommitTag [p0, p1, p2, p3] ∧
      Ordered book ∧
      xAfter.toNat + k.toNat = 4 ∧
      lo.toNat ≤ k.toNat ∧
      k.toNat ≤ hi.toNat ∧
      yAfter.toNat = cost (book.take k.toNat) ∧
      bp.toNat * k.toNat = cost (book.take k.toNat) + discount bp.toNat book := by
  have hspec : SlabSoundPub w darkLadderClearM (fun x => x.pub.vals w)
      (fun x =>
        let bookCommit := (x.pub.vals w).take 4
        let k := (vecAt x.pub 4 (by decide)).val w
        let xAfter := (vecAt x.pub 5 (by decide)).val w
        let yAfter := (vecAt x.pub 6 (by decide)).val w
        let bp := (vecAt x.pub 7 (by decide)).val w
        let lo := (vecAt x.pub 8 (by decide)).val w
        let hi := (vecAt x.pub 9 (by decide)).val w
        let p0 := x.p0.val w
        let p1 := x.p1.val w
        let p2 := x.p2.val w
        let p3 := x.p3.val w
        let book : List Lot := [⟨0, p0.toNat⟩, ⟨1, p1.toNat⟩, ⟨2, p2.toNat⟩, ⟨3, p3.toNat⟩]
        bookCommit = turboShake1Block32 darkLadderCommitTag [p0, p1, p2, p3] ∧
        Ordered book ∧
        xAfter.toNat + k.toNat = 4 ∧
        lo.toNat ≤ k.toNat ∧
        k.toNat ≤ hi.toNat ∧
        yAfter.toNat = cost (book.take k.toNat) ∧
        bp.toNat * k.toNat = cost (book.take k.toNat) + discount bp.toNat book) := by
    unfold darkLadderClearM
    refine (allocPubVec_pubSound w 10).step_pub (pub₂ := fun _ _ => [])
      (fun _ s => by
        simp [allocPrivWord_pubIoRev, turboShake1BlockW_pubIoRev, assertEqVec_pubIoRev,
          assertLeW_pubIoRev, constW_pubIoRev, assertAddNoOverflowW_pubIoRev,
          isGeConstMaskW_pubIoRev, selectMaskW_pubIoRev, addNoOverflowW_pubIoRev, assertEqW_pubIoRev])
      (fun _ _ => by simp) fun pub _ => ?_
    let bookCommit : WVec 4 := ⟨pub.words.take 4, by simp [pub.len_eq]⟩
    let cursorAfter := vecAt pub 4 (by decide)
    let baseAfter := vecAt pub 5 (by decide)
    let yQuoteAfter := vecAt pub 6 (by decide)
    let boundaryPrice := vecAt pub 7 (by decide)
    let clampLo := vecAt pub 8 (by decide)
    let clampHi := vecAt pub 9 (by decide)
    apply (allocPrivWord_sound w).step; intro p0 _
    apply (allocPrivWord_sound w).step; intro p1 _
    apply (allocPrivWord_sound w).step; intro p2 _
    apply (allocPrivWord_sound w).step; intro p3 _
    apply (turboShake1BlockW_sound w darkLadderCommitTag ⟨[p0, p1, p2, p3], rfl⟩).step
    intro computedCommit hCommit
    apply (assertEqVec_sound w computedCommit bookCommit).step; intro _ hCommitEq
    apply (assertLeW_sound w p0 p1).step; intro _ hOrd01
    apply (assertLeW_sound w p1 p2).step; intro _ hOrd12
    apply (assertLeW_sound w p2 p3).step; intro _ hOrd23
    apply (constW_sound w 4#64).step; intro four hFour
    apply (assertAddNoOverflowW_sound w baseAfter cursorAfter four).step; intro _ hBase
    apply (assertLeW_sound w clampLo cursorAfter).step; intro _ hLo
    apply (assertLeW_sound w cursorAfter clampHi).step; intro _ hHi
    apply (constW_sound w 0#64).step; intro zero hZero
    apply (isGeConstMaskW_sound w 1#64 cursorAfter).step; intro m0 hM0
    apply (isGeConstMaskW_sound w 2#64 cursorAfter).step; intro m1 hM1
    apply (isGeConstMaskW_sound w 3#64 cursorAfter).step; intro m2 hM2
    apply (isGeConstMaskW_sound w 4#64 cursorAfter).step; intro m3 hM3
    apply (selectMaskW_sound w m0 p0 zero).step; intro c0 hC0
    apply (selectMaskW_sound w m1 p1 zero).step; intro c1 hC1
    apply (selectMaskW_sound w m2 p2 zero).step; intro c2 hC2
    apply (selectMaskW_sound w m3 p3 zero).step; intro c3 hC3
    apply (addNoOverflowW_sound w c0 c1).step; intro s01 hS01
    apply (addNoOverflowW_sound w c2 c3).step; intro s23 hS23
    apply (addNoOverflowW_sound w s01 s23).step; intro costAfter hCostSum
    apply (assertEqW_sound w yQuoteAfter costAfter).step; intro _ hYEq
    apply (assertLeW_sound w c0 boundaryPrice).step; intro _ hBp0
    apply (assertLeW_sound w c1 boundaryPrice).step; intro _ hBp1
    apply (assertLeW_sound w c2 boundaryPrice).step; intro _ hBp2
    apply (assertLeW_sound w c3 boundaryPrice).step; intro _ hBp3
    apply (selectMaskW_sound w m0 zero boundaryPrice).step; intro b0 hB0
    apply (assertLeW_sound w b0 p0).step; intro _ hOpen0
    apply (selectMaskW_sound w m1 zero boundaryPrice).step; intro b1 hB1
    apply (assertLeW_sound w b1 p1).step; intro _ hOpen1
    apply (selectMaskW_sound w m2 zero boundaryPrice).step; intro b2 hB2
    apply (assertLeW_sound w b2 p2).step; intro _ hOpen2
    apply (selectMaskW_sound w m3 zero boundaryPrice).step; intro b3 hB3
    apply (assertLeW_sound w b3 p3).step; intro _ hOpen3
    refine SlabSound.pure w (⟨pub, p0, p1, p2, p3⟩ : DarkLadderClearWires) ?_
    dsimp only
    have hCommitFinal : (pub.vals w).take 4 =
        turboShake1Block32 darkLadderCommitTag [p0.val w, p1.val w, p2.val w, p3.val w] := by
      have hbc : bookCommit.vals w = (pub.vals w).take 4 := by
        simp [bookCommit, WVec.vals, List.map_take]
      rw [← hbc, ← hCommitEq]
      simpa [WVec.vals] using hCommit
    have hFourNat : (four.val w).toNat = 4 := by rw [hFour]; decide
    have hZeroNat : (zero.val w).toNat = 0 := by rw [hZero]; decide
    have hBase4 : (baseAfter.val w).toNat + (cursorAfter.val w).toNat = 4 := by omega
    have hOrd : Ordered [⟨0, (p0.val w).toNat⟩, ⟨1, (p1.val w).toNat⟩,
        ⟨2, (p2.val w).toNat⟩, ⟨3, (p3.val w).toNat⟩] := by
      exact List.Pairwise.cons (by simp; omega)
        (List.Pairwise.cons (by simp; omega)
          (List.Pairwise.cons (by simp; omega)
            (List.Pairwise.cons (by simp) List.Pairwise.nil)))
    have hYNat : (yQuoteAfter.val w).toNat =
        (c0.val w).toNat + (c1.val w).toNat + (c2.val w).toNat + (c3.val w).toNat := by
      have hy := congrArg BitVec.toNat hYEq
      omega
    have hkCases : (cursorAfter.val w).toNat = 0 ∨ (cursorAfter.val w).toNat = 1 ∨
        (cursorAfter.val w).toNat = 2 ∨ (cursorAfter.val w).toNat = 3 ∨
        (cursorAfter.val w).toNat = 4 := by omega
    have hCostAndOpt :
        (yQuoteAfter.val w).toNat =
          cost ([⟨0, (p0.val w).toNat⟩, ⟨1, (p1.val w).toNat⟩,
                 ⟨2, (p2.val w).toNat⟩, ⟨3, (p3.val w).toNat⟩].take (cursorAfter.val w).toNat) ∧
        (boundaryPrice.val w).toNat * (cursorAfter.val w).toNat =
          cost ([⟨0, (p0.val w).toNat⟩, ⟨1, (p1.val w).toNat⟩,
                 ⟨2, (p2.val w).toNat⟩, ⟨3, (p3.val w).toNat⟩].take (cursorAfter.val w).toNat) +
          discount (boundaryPrice.val w).toNat
            [⟨0, (p0.val w).toNat⟩, ⟨1, (p1.val w).toNat⟩,
             ⟨2, (p2.val w).toNat⟩, ⟨3, (p3.val w).toNat⟩] := by
      rcases hkCases with hk | hk | hk | hk | hk
      · have hm0 : m0.val w = 0#64 := by rw [hM0]; simp [hk]
        have hm1 : m1.val w = 0#64 := by rw [hM1]; simp [hk]
        have hm2 : m2.val w = 0#64 := by rw [hM2]; simp [hk]
        have hm3 : m3.val w = 0#64 := by rw [hM3]; simp [hk]
        have hc0 : c0.val w = zero.val w := hC0.2.2 hm0
        have hc1 : c1.val w = zero.val w := hC1.2.2 hm1
        have hc2 : c2.val w = zero.val w := hC2.2.2 hm2
        have hc3 : c3.val w = zero.val w := hC3.2.2 hm3
        have hb0 : b0.val w = boundaryPrice.val w := hB0.2.2 hm0
        have hb1 : b1.val w = boundaryPrice.val w := hB1.2.2 hm1
        have hb2 : b2.val w = boundaryPrice.val w := hB2.2.2 hm2
        have hb3 : b3.val w = boundaryPrice.val w := hB3.2.2 hm3
        rw [hc0, hc1, hc2, hc3, hZeroNat] at hYNat
        rw [hb0] at hOpen0; rw [hb1] at hOpen1; rw [hb2] at hOpen2; rw [hb3] at hOpen3
        refine ⟨by rw [hk]; simp [cost]; omega, ?_⟩
        rw [hk]
        exact tight (a := [])
          (b := [⟨0, (p0.val w).toNat⟩, ⟨1, (p1.val w).toNat⟩,
                 ⟨2, (p2.val w).toNat⟩, ⟨3, (p3.val w).toNat⟩])
          ⟨fun _ hx => by simp at hx,
           fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption⟩
      · have hm0 : m0.val w = BitVec.allOnes 64 := by rw [hM0]; simp [hk]
        have hm1 : m1.val w = 0#64 := by rw [hM1]; simp [hk]
        have hm2 : m2.val w = 0#64 := by rw [hM2]; simp [hk]
        have hm3 : m3.val w = 0#64 := by rw [hM3]; simp [hk]
        have hc0 : c0.val w = p0.val w := hC0.2.1 hm0
        have hc1 : c1.val w = zero.val w := hC1.2.2 hm1
        have hc2 : c2.val w = zero.val w := hC2.2.2 hm2
        have hc3 : c3.val w = zero.val w := hC3.2.2 hm3
        have hb1 : b1.val w = boundaryPrice.val w := hB1.2.2 hm1
        have hb2 : b2.val w = boundaryPrice.val w := hB2.2.2 hm2
        have hb3 : b3.val w = boundaryPrice.val w := hB3.2.2 hm3
        rw [hc0, hc1, hc2, hc3, hZeroNat] at hYNat
        rw [hc0] at hBp0; rw [hb1] at hOpen1; rw [hb2] at hOpen2; rw [hb3] at hOpen3
        refine ⟨by rw [hk]; simp [cost]; omega, ?_⟩
        rw [hk]
        exact tight (a := [⟨0, (p0.val w).toNat⟩])
          (b := [⟨1, (p1.val w).toNat⟩, ⟨2, (p2.val w).toNat⟩, ⟨3, (p3.val w).toNat⟩])
          ⟨fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl; exact hBp0,
           fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption⟩
      · have hm0 : m0.val w = BitVec.allOnes 64 := by rw [hM0]; simp [hk]
        have hm1 : m1.val w = BitVec.allOnes 64 := by rw [hM1]; simp [hk]
        have hm2 : m2.val w = 0#64 := by rw [hM2]; simp [hk]
        have hm3 : m3.val w = 0#64 := by rw [hM3]; simp [hk]
        have hc0 : c0.val w = p0.val w := hC0.2.1 hm0
        have hc1 : c1.val w = p1.val w := hC1.2.1 hm1
        have hc2 : c2.val w = zero.val w := hC2.2.2 hm2
        have hc3 : c3.val w = zero.val w := hC3.2.2 hm3
        have hb2 : b2.val w = boundaryPrice.val w := hB2.2.2 hm2
        have hb3 : b3.val w = boundaryPrice.val w := hB3.2.2 hm3
        rw [hc0, hc1, hc2, hc3, hZeroNat] at hYNat
        rw [hc0] at hBp0; rw [hc1] at hBp1; rw [hb2] at hOpen2; rw [hb3] at hOpen3
        refine ⟨by rw [hk]; simp [cost]; omega, ?_⟩
        rw [hk]
        exact tight (a := [⟨0, (p0.val w).toNat⟩, ⟨1, (p1.val w).toNat⟩])
          (b := [⟨2, (p2.val w).toNat⟩, ⟨3, (p3.val w).toNat⟩])
          ⟨fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> assumption,
           fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> assumption⟩
      · have hm0 : m0.val w = BitVec.allOnes 64 := by rw [hM0]; simp [hk]
        have hm1 : m1.val w = BitVec.allOnes 64 := by rw [hM1]; simp [hk]
        have hm2 : m2.val w = BitVec.allOnes 64 := by rw [hM2]; simp [hk]
        have hm3 : m3.val w = 0#64 := by rw [hM3]; simp [hk]
        have hc0 : c0.val w = p0.val w := hC0.2.1 hm0
        have hc1 : c1.val w = p1.val w := hC1.2.1 hm1
        have hc2 : c2.val w = p2.val w := hC2.2.1 hm2
        have hc3 : c3.val w = zero.val w := hC3.2.2 hm3
        have hb3 : b3.val w = boundaryPrice.val w := hB3.2.2 hm3
        rw [hc0, hc1, hc2, hc3, hZeroNat] at hYNat
        rw [hc0] at hBp0; rw [hc1] at hBp1; rw [hc2] at hBp2; rw [hb3] at hOpen3
        refine ⟨by rw [hk]; simp [cost]; omega, ?_⟩
        rw [hk]
        exact tight (a := [⟨0, (p0.val w).toNat⟩, ⟨1, (p1.val w).toNat⟩, ⟨2, (p2.val w).toNat⟩])
          (b := [⟨3, (p3.val w).toNat⟩])
          ⟨fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption,
           fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl; exact hOpen3⟩
      · have hm0 : m0.val w = BitVec.allOnes 64 := by rw [hM0]; simp [hk]
        have hm1 : m1.val w = BitVec.allOnes 64 := by rw [hM1]; simp [hk]
        have hm2 : m2.val w = BitVec.allOnes 64 := by rw [hM2]; simp [hk]
        have hm3 : m3.val w = BitVec.allOnes 64 := by rw [hM3]; simp [hk]
        have hc0 : c0.val w = p0.val w := hC0.2.1 hm0
        have hc1 : c1.val w = p1.val w := hC1.2.1 hm1
        have hc2 : c2.val w = p2.val w := hC2.2.1 hm2
        have hc3 : c3.val w = p3.val w := hC3.2.1 hm3
        rw [hc0, hc1, hc2, hc3] at hYNat
        rw [hc0] at hBp0; rw [hc1] at hBp1; rw [hc2] at hBp2; rw [hc3] at hBp3
        refine ⟨by rw [hk]; simp [cost]; omega, ?_⟩
        rw [hk]
        exact tight
          (a := [⟨0, (p0.val w).toNat⟩, ⟨1, (p1.val w).toNat⟩,
                 ⟨2, (p2.val w).toNat⟩, ⟨3, (p3.val w).toNat⟩])
          (b := [])
          ⟨fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption,
           fun _ hx => by simp at hx⟩
    exact ⟨hCommitFinal, hOrd, hBase4, hLo, hHi, hCostAndOpt.1, hCostAndOpt.2⟩
  obtain ⟨hpub, hp⟩ := SlabM.run_sound hspec hsat.1
  let a := (darkLadderClearM.run SlabSt.empty).1
  have hListSplit : ∀ (l : List (BitVec 64)) (h : l.length = 10),
      l = l.take 4 ++
        [l[4]'(by omega), l[5]'(by omega), l[6]'(by omega),
         l[7]'(by omega), l[8]'(by omega), l[9]'(by omega)] := by
    intro l h
    match l, h with
    | [_, _, _, _, _, _, _, _, _, _], _ => rfl
  have hSplit : a.pub.vals w = (a.pub.vals w).take 4 ++
      [(vecAt a.pub 4 (by decide)).val w, (vecAt a.pub 5 (by decide)).val w,
       (vecAt a.pub 6 (by decide)).val w, (vecAt a.pub 7 (by decide)).val w,
       (vecAt a.pub 8 (by decide)).val w, (vecAt a.pub 9 (by decide)).val w] := by
    simpa [vecAt_val] using hListSplit (a.pub.vals w) (a.pub.vals_length w)
  exact ⟨(a.pub.vals w).take 4, (vecAt a.pub 4 (by decide)).val w, (vecAt a.pub 5 (by decide)).val w,
    (vecAt a.pub 6 (by decide)).val w, (vecAt a.pub 7 (by decide)).val w,
    (vecAt a.pub 8 (by decide)).val w, (vecAt a.pub 9 (by decide)).val w,
    a.p0.val w, a.p1.val w, a.p2.val w, a.p3.val w, rfl, hpub.trans hSplit, hp⟩

/-- Canonical `SLBC` binary encoding of `darkLadderCircuit`. -/
def darkLadderSlbcBytes : ByteArray :=
  encodeSlabCircuitSlbc darkLadderCircuit.base

/-- Canonical `SLRN` witness run-order encoding of `darkLadderCircuit`. -/
def darkLadderSlrnBytes : ByteArray :=
  Dsig.Compiler.SlabCall.encodeRun darkLadderCircuit
    (darkLadderInputs.map fun i => (i, i)) darkLadderDefs

/-- Deterministic Mosaic Boolean subcube descriptor for `darkLadderCircuit`. -/
def darkLadderSubcubeDesc : List UInt8 :=
  "dark_ladder_clear_v1".toUTF8.data.toList ++
  [darkLadderCircuit.base.numWords,
   darkLadderCircuit.base.pubIoWords.length,
   darkLadderCircuit.base.andRows.length,
   darkLadderCircuit.base.mulRows.length,
   darkLadderCircuit.base.shoutReads.length,
   darkLadderDefs.length].flatMap le8Bytes

/-- Canonical `Π_GBF2` structure root (`TurboSHAKE256` 32-byte commitment to `SLBC || SLRN`). -/
def darkLadderGbfRoot : List UInt8 :=
  Dsig.Emit.turboShake256List
    (frameBytes darkLadderSlbcBytes.data.toList ++ frameBytes darkLadderSlrnBytes.data.toList)
    0x1f 32

/-- Canonical `"SSQMOSVK1"` Mosaic VK digest for `darkLadderCircuit`. -/
def darkLadderMosaicVk : Digest :=
  mosaicVkDigest darkLadderSubcubeDesc darkLadderGbfRoot

/-! ## 6. Reference Vectors & Axiom Audit -/

private def demo : List Lot :=
  [⟨1, 1⟩, ⟨0, 2⟩, ⟨1, 3⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨1, 7⟩, ⟨1, 8⟩, ⟨0, 9⟩]

theorem darkLadder_demo_vectors :
    payment demo 2 5 = 13 ∧ payment demo 5 3 = -10 ∧
    payment demo 2 3 = 3 ∧ payout 0 demo 3 = (3, 2) ∧ payout 1 demo 3 = (2, 4) ∧
    payment (remove 1 demo) 1 2 = 4 := by
  kernel_decide

#assert_std_axioms exhausted others partition del_comm del_prefix move_move applyTradeSeq_eq_last innerProd_incidenceNet_eq
  incidence_orders_weak_rat_le constW_pubIoRev constW_sound sar63_of_srl63_bv isGeConstMaskW_pubIoRev isGeConstMaskW_sound vecAt_val
  contains_insAll_of_mem testBit_insBits checkBits_sound runOkFast_of_runOkBits

end PanZk.Zkvm.DarkLadderVenue

#assert_std_axioms
  PanZk.Zkvm.DarkLadderVenue.additive
  PanZk.Zkvm.DarkLadderVenue.lower
  PanZk.Zkvm.DarkLadderVenue.boundary_exists
  PanZk.Zkvm.DarkLadderVenue.tight
  PanZk.Zkvm.DarkLadderVenue.prefix_optimal
  PanZk.Zkvm.DarkLadderVenue.keep_order
  PanZk.Zkvm.DarkLadderVenue.owner_prefix
  PanZk.Zkvm.DarkLadderVenue.tap_conserves
  PanZk.Zkvm.DarkLadderVenue.tap_out
  PanZk.Zkvm.DarkLadderVenue.telescope
  PanZk.Zkvm.DarkLadderVenue.payment_roundtrip_zero
  PanZk.Zkvm.DarkLadderVenue.monotone
  PanZk.Zkvm.DarkLadderVenue.compose
  PanZk.Zkvm.DarkLadderVenue.associative
  PanZk.Zkvm.DarkLadderVenue.funded_step
  PanZk.Zkvm.DarkLadderVenue.funded_run
  PanZk.Zkvm.DarkLadderVenue.cannot_exit_again
  PanZk.Zkvm.DarkLadderVenue.adjacent_exits
  PanZk.Zkvm.DarkLadderVenue.tap_out_only_observation
  PanZk.Zkvm.DarkLadderVenue.binSubAssetKind_inj
  PanZk.Zkvm.DarkLadderVenue.binSubAsset_ne_native
  PanZk.Zkvm.DarkLadderVenue.binSubAsset_msg_inj
  PanZk.Zkvm.DarkLadderVenue.clearAgainstFlowCurve_backed
  PanZk.Zkvm.DarkLadderVenue.root_system_spreads_tu
  PanZk.Zkvm.DarkLadderVenue.fenchel_young_rat_le
  PanZk.Zkvm.DarkLadderVenue.incidence_weak_duality_rat
  PanZk.Zkvm.DarkLadderVenue.tooth_half_tick_spread_rat_optimum
  PanZk.Zkvm.DarkLadderVenue.tooth_mixed_buy_sell_spread_rat_optimum
  PanZk.Zkvm.DarkLadderVenue.darkLadderCircuit_runOkFast
  PanZk.Zkvm.DarkLadderVenue.darkLadderCircuit_sat_sound
  PanZk.Zkvm.DarkLadderVenue.darkLadder_demo_vectors

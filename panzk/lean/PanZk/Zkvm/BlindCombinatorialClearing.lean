-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowKeeperSettle
import Dsig.DarkCoord.DarkMechanismAndOpt
import Dsig.Compiler.SlabRun
import Dsig.Compiler.SlabHashBank
import Dsig.Tactics.KernelDecide

/-! Confidential exchange across directed basis channels and settlement of sparse bundles. -/
namespace PanZk.Zkvm.BlindCombinatorialClearing

open PanZk.Pool.FlowCurve
open Dsig.DarkCoord
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabCall
set_option autoImplicit false

structure RootSystemFlowBook where
  goods : Nat
  channels : Nat
  tiers : Nat
  fits : channels * tiers ≤ 256
  tiersPos : 0 < tiers
  source : Fin channels → Option (Fin goods)
  target : Fin channels → Option (Fin goods)
  directed : ∀ c, source c ≠ target c
  marginal : Fin channels → Fin tiers → Int
  concave : ∀ c i j, i ≤ j → marginal c j ≤ marginal c i
  minBatchOrders : Nat
  minPos : 0 < minBatchOrders

def slot (b : RootSystemFlowBook) (c : Fin b.channels) (j : Fin b.tiers) : Fin 256 :=
  ⟨c.val * b.tiers + j.val, by
    have h := Nat.mul_le_mul_right b.tiers c.isLt
    rw [Nat.succ_mul] at h
    have := b.fits
    omega⟩

/-- Row-major quantities, followed by zero padding. -/
def lotsAt (b : RootSystemFlowBook) (x : Fin b.channels → Fin b.tiers → Nat) (i : Fin 256) : Nat :=
  if h : i.val / b.tiers < b.channels then x ⟨_, h⟩ ⟨i.val % b.tiers, Nat.mod_lt _ b.tiersPos⟩ else 0

theorem lotsAt_slot (b : RootSystemFlowBook) (x) (c : Fin b.channels) (j : Fin b.tiers) :
    lotsAt b x (slot b c j) = x c j := by
  have div : (c.val * b.tiers + j.val) / b.tiers = c.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ b.tiersPos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  simp [lotsAt, slot, div, Nat.mod_eq_of_lt j.isLt, c.isLt]

def channelMaxOutlay (b : RootSystemFlowBook) (x : Fin b.channels → Fin b.tiers → Nat)
    (c : Fin b.channels) : Nat := ((List.finRange b.tiers).map fun j => (b.marginal c j).toNat * x c j).sum

/-- Maximum units of good `g` an order `x` can be required to deliver across all sell/spread channels
    whose `source` is `some g`. -/
def goodMaxSupply (b : RootSystemFlowBook) (x : Fin b.channels → Fin b.tiers → Nat)
    (g : Fin b.goods) : Nat :=
  ((List.finRange b.channels).map fun c =>
    if b.source c = some g then ((List.finRange b.tiers).map fun j => x c j).sum else 0).sum

/-- Full collateral backing: cash escrow covers positive marginal outlays AND each good `g`'s escrow
    covers the total offered supply across all sell/spread channels sourcing `g`. -/
def Funded (b : RootSystemFlowBook) (x : Fin b.channels → Fin b.tiers → Nat)
    (cashEscrow : Nat) (goodEscrow : Fin b.goods → Nat) : Prop :=
  ((List.finRange b.channels).map (channelMaxOutlay b x)).sum ≤ cashEscrow ∧
  ∀ g : Fin b.goods, goodMaxSupply b x g ≤ goodEscrow g

def packed (b : RootSystemFlowBook) (x : Fin b.channels → Fin b.tiers → Nat) : FlowStepSchedule :=
  ⟨fun i => lotsAt b x ⟨i.val, by omega⟩, fun i => lotsAt b x ⟨128 + i.val, by omega⟩⟩

def scaledAt (n : Nat) : Nat × Nat := ((flowDelta * n) % q0, (flowDelta * n) % q1)

theorem packed_at (b : RootSystemFlowBook) (x) (i : Fin 256) :
    encodeScaledSchedule (packed b x) i = scaledAt (lotsAt b x i) := by
  unfold encodeScaledSchedule packed
  split <;> rename_i h
  · rfl
  · have hi : 128 + (i.val - 128) = i.val := by omega
    simp [scaledAt, hi]

theorem reconstruct_channel (b : RootSystemFlowBook) (orders : List (Fin b.channels → Fin b.tiers → Nat))
    (c : Fin b.channels) (j : Fin b.tiers) :
    crtSumBatch (orders.map fun x => encodeScaledSchedule (packed b x)) (slot b c j) =
      scaledAt ((orders.map fun x => x c j).sum) := by
  induction orders with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, crtSumBatch, crtAdd, packed_at, lotsAt_slot, ih]
    apply Prod.ext <;> simp [scaledAt, Nat.mul_add, Nat.add_mod]

theorem reconstruct_lots_exact (b : RootSystemFlowBook) (orders : List (Fin b.channels → Fin b.tiers → Nat)) (c : Fin b.channels) (j : Fin b.tiers)
    (room : flowDelta * ((orders.map fun x => x c j).sum) < modulusQ) :
    let y := crtSumBatch (orders.map fun x => encodeScaledSchedule (packed b x)) (slot b c j)
    crtReconstruct y.1 y.2 / flowDelta = ((orders.map fun x => x c j).sum) := by
  change crtReconstruct _ _ / flowDelta = _
  rw [reconstruct_channel]
  dsimp [scaledAt]
  rw [crtReconstruct_of_mods _ room, Nat.mul_div_cancel_left _ (by decide : 0 < flowDelta)]

/-- Positive and negative noise terms let us state cancellation directly in the CRT ring. -/
structure CipherSum where
  u : CrtVecFlow
  w : CrtPoly
  noisy : CrtPoly
  subtractNoise : CrtPoly
  message : CrtPoly

def mask (key u : CrtVecFlow) : CrtPoly := crtIntt256 (crtDot key fun k => crtNtt256 (u k))

def CipherSum.Correct (s : CipherSum) (key : CrtVecFlow) :=
  crtAdd s.w s.subtractNoise = crtAdd (mask key s.u) (crtAdd s.noisy s.message)

def CipherSum.plus (s t : CipherSum) : CipherSum :=
  ⟨fun k => crtAdd (s.u k) (t.u k), crtAdd s.w t.w, crtAdd s.noisy t.noisy,
    crtAdd s.subtractNoise t.subtractNoise, crtAdd s.message t.message⟩

theorem mask_add (key u v : CrtVecFlow) :
    mask key (fun k => crtAdd (u k) (v k)) = crtAdd (mask key u) (mask key v) := by
  simp only [mask, crtNtt256_add, crtDot_add_right, crtIntt256_add]

theorem crt_pair_sums (a b c d : CrtPoly) :
    crtAdd (crtAdd a b) (crtAdd c d) = crtAdd (crtAdd a c) (crtAdd b d) := by
  funext i
  apply Prod.ext <;> simp only [crtAdd, Nat.add_mod_mod, Nat.mod_add_mod] <;> congr 1 <;> omega

theorem CipherSum.combine_correct {key : CrtVecFlow} {s t : CipherSum}
    (hs : s.Correct key) (ht : t.Correct key) : (s.plus t).Correct key := by
  unfold Correct plus
  dsimp only
  rw [crt_pair_sums s.w t.w, hs, ht, crt_pair_sums (mask key s.u) _ (mask key t.u),
    crt_pair_sums s.noisy s.message, mask_add]

theorem aggregate_ciphertext_correct {key : CrtVecFlow} (head : CipherSum) (hh : head.Correct key)
    (orders : List CipherSum) (ha : ∀ o ∈ orders, o.Correct key) :
    (orders.foldl CipherSum.plus head).Correct key := by
  induction orders generalizing head with
  | nil => exact hh
  | cons x xs ih =>
    exact ih _ (CipherSum.combine_correct hh (ha x List.mem_cons_self))
      (fun o ho => ha o (List.mem_cons_of_mem _ ho))

theorem admitted_ciphertext_correct (b : RootSystemFlowBook) (x : Fin b.channels → Fin b.tiers → Nat)
    (a : Fin flowRank → CrtVecFlow) (key pkError : CrtVecFlow) (tag : FlowStepSchedule → List (BitVec 64))
    (cm : List (BitVec 64)) (u : CrtVecFlow) (v : CrtPoly) (r e : Fin flowRank → Fin 256 → Int)
    (err : Fin 256 → Int) (note : EscrowNoteOpening)
    (sat : FlowOrderNttSat a (fun k => crtAdd (crtMatTransposeVec a key k) (pkError k))
      0 tag cm u v r e err (packed b x) note) :
    (CipherSum.mk u v (crtAdd (crtIntt256 (crtDot pkError fun k => crtNtt256 (encodeIntPoly (r k))))
      (encodeIntPoly err)) (mask key fun k => encodeIntPoly (e k))
      (encodeScaledSchedule (packed b x))).Correct key :=
  (flowOrderNttSat_sound a key pkError 0 tag cm u v r e err _ note sat).2.2.2

def acceptRootBatch (b : RootSystemFlowBook)
    (orders : List ((Fin b.channels → Fin b.tiers → Nat) × Nat × (Fin b.goods → Nat))) : Bool :=
  decide (b.minBatchOrders ≤ orders.length) &&
    orders.all fun (x, cashEscrow, goodEscrow) =>
      decide (((List.finRange b.channels).map (channelMaxOutlay b x)).sum ≤ cashEscrow) &&
      (List.finRange b.goods).all fun g => decide (goodMaxSupply b x g ≤ goodEscrow g)

theorem root_batch_funded (b : RootSystemFlowBook) (orders)
    (h : acceptRootBatch b orders = true) :
    b.minBatchOrders ≤ orders.length ∧ ∀ o ∈ orders, Funded b o.1 o.2.1 o.2.2 := by
  simp only [acceptRootBatch, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  exact ⟨h.1, fun o ho => h.2 o ho⟩

/-- **Tooth: unbacked sell/spread spoofing is rejected.** Any order with positive offered lots on a
    sell or spread channel (`source c = some g`) whose good `g` escrow is short of `goodMaxSupply`
    cannot pass `acceptRootBatch`, regardless of how much cash is escrowed. -/
#tooth tooth_unbacked_sell_or_spread_rejected :
    ∀ (b : RootSystemFlowBook)
      (orders : List ((Fin b.channels → Fin b.tiers → Nat) × Nat × (Fin b.goods → Nat)))
      (o : (Fin b.channels → Fin b.tiers → Nat) × Nat × (Fin b.goods → Nat))
      (g : Fin b.goods),
      o ∈ orders → o.2.2 g < goodMaxSupply b o.1 g →
      acceptRootBatch b orders = false := by
  intro b orders o g hmem hshort
  cases h : acceptRootBatch b orders
  · rfl
  · have hok := (root_batch_funded b orders h).2 o hmem
    have := hok.2 g
    omega

def excessAtPrice (b : RootSystemFlowBook) (p : RatPrice)
    (qty : Fin b.channels → Fin b.tiers → Nat) (assetIdx : Fin b.goods) : Int :=
  total (List.finRange b.channels) fun c =>
    let source := b.source c
    let target := b.target c
    let atEndpoint := fun (x : Option (Fin b.goods)) => (x.map fun j => (atN p.num j.val : Int)).getD 0
    let spread := atEndpoint target - atEndpoint source
    let direction : Int := (if target = some assetIdx then 1 else 0) - (if source = some assetIdx then 1 else 0)
    total (List.finRange b.tiers) fun j =>
      if spread ≤ (p.denom : Int) * b.marginal c j then direction * qty c j else 0

theorem homomorphic_excess_demand (b : RootSystemFlowBook) (p : RatPrice)
    (orders : List (Fin b.channels → Fin b.tiers → Nat)) (g : Fin b.goods)
    (room : ∀ c j, flowDelta * (orders.map fun x => x c j).sum < modulusQ) :
    let agg := crtSumBatch (orders.map fun x => encodeScaledSchedule (packed b x))
    excessAtPrice b p (fun c j => let y := agg (slot b c j); crtReconstruct y.1 y.2 / flowDelta) g =
      excessAtPrice b p (fun c j => (orders.map fun x => x c j).sum) g := by
  dsimp only
  apply congrArg (fun qty => excessAtPrice b p qty g)
  funext c j
  exact reconstruct_lots_exact b orders c j (room c j)

/-- The signed Garner representative used by the Rust flow decoder after subtracting
    the combined partial decryption from W. -/
def centeredPhase (w opened : CrtPoly) (i : Fin 256) : Int :=
  let r := crtSub w opened i
  let z := crtReconstruct r.1 r.2
  if z > modulusQ / 2 then (z : Int) - modulusQ else z

/-- Exactness of the operational decoder under its no-wrap, half-delta noise condition.
    The residual is measured before rounding. The CRT equation for accumulated ciphertext
    and key noise is `aggregate_ciphertext_correct`. -/
theorem rounded_excess_demand_exact (b : RootSystemFlowBook) (p : RatPrice) (g : Fin b.goods)
    (orders : List (Fin b.channels → Fin b.tiers → Nat)) (w opened : CrtPoly)
    (bounded : ∀ c j, let n := (orders.map fun x => x c j).sum;
        let e := centeredPhase w opened (slot b c j) - (flowDelta : Int) * n;
        -((flowDelta / 2 : Nat) : Int) ≤ e ∧ e < ((flowDelta / 2 : Nat) : Int)) :
    excessAtPrice b p (fun c j => (roundDeltaInt (centeredPhase w opened (slot b c j))).toNat) g =
      excessAtPrice b p (fun c j => (orders.map fun x => x c j).sum) g := by
  apply congrArg (fun qty => excessAtPrice b p qty g)
  funext c j
  let n := (orders.map fun x => x c j).sum
  let x := centeredPhase w opened (slot b c j)
  have h := roundDelta_exact_of_noise_lt_half n (x - (flowDelta : Int)*n) (bounded c j).1 (bounded c j).2
  have cancel : (flowDelta : Int)*n + (x - (flowDelta : Int)*n) = x := by omega
  rw [cancel] at h
  exact congrArg Int.toNat h

/-- The view consists of the outside evaluations and anything the enclave releases.
    An intact solver's additional public output must agree in the two experiments. -/
structure Threshold where
  seats : Nat
  threshold : Nat
  positive : 0 < threshold
  enough : threshold ≤ seats

structure AttestedBlindSolver extends Threshold where
  vendorCap : Nat
  operatorCap : Nat
  badOther : Nat
  diverse : max vendorCap operatorCap + badOther < threshold

theorem outside_below_threshold (s : AttestedBlindSolver) {outside : Nat}
    (h : outside ≤ max s.vendorCap s.operatorCap + s.badOther) : outside < s.threshold :=
  Nat.lt_of_le_of_lt h s.diverse

/-- Each roster entry is one Shamir point. Compromise of a whole vendor (or a whole operator)
    plus extra seats counts the union, so an overlapping seat is counted only once. -/
theorem domain_release_bound {A : Type} (s : AttestedBlindSolver) (roster : List A)
    (domain extra : A → Bool)
    (cap : (roster.filter domain).length ≤ max s.vendorCap s.operatorCap)
    (other : (roster.filter extra).length ≤ s.badOther) :
    (roster.filter (fun x => domain x || extra x)).length < s.threshold := by
  apply outside_below_threshold s
  have unionBound : ∀ l : List A, (l.filter (fun x => domain x || extra x)).length ≤
      (l.filter domain).length + (l.filter extra).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      cases h : domain x <;> cases h' : extra x <;>
        simp [h, h'] at * <;> omega
  exact Nat.le_trans (unionBound roster) (Nat.add_le_add cap other)

inductive EnclaveState where
  | intact
  | breached
  deriving DecidableEq

def SolverEnclaveUnbroken (e : EnclaveState) : Prop := e = .intact

def privateMemoryView (e : EnclaveState) (secret : Nat) : Option Nat :=
  if e = .breached then some secret else none

theorem confidentiality (s : AttestedBlindSolver) (q : Nat) (hq : 1 < q)
    (seats invs : List Nat) (hlen : seats.length = invs.length)
    (hinv : ∀ p ∈ seats.zip invs, (p.2 * p.1) % q = 1)
    (e : EnclaveState) (a b : Nat)
    (conditions : SolverEnclaveUnbroken e ∧ seats.length < s.threshold) :
    let d := s.threshold - 1
    ∃ f g : (Fin d → Fin q) → (Fin d → Fin q), Function.LeftInverse g f ∧
      Function.RightInverse g f ∧ ∀ r,
        (privateMemoryView e b, seats.map (shamirShareMod q d b (f r))) =
          (privateMemoryView e a, seats.map (shamirShareMod q d a r)) := by
  have h := shamir_collusion_view_hiding_bijection hq (s.threshold - 1) seats invs hlen
    (by have := conditions.2; omega) hinv a b
  refine ⟨_, _, h.1, h.2.1, fun r => Prod.ext (by simp [privateMemoryView, show e = .intact from conditions.1]) ?_⟩
  exact List.map_congr_left fun i hi => h.2.2 r i hi

/-- In the uniform-pad hybrid the coalition sees the same threshold evaluations and
    masked CRT polynomial under a two-sided change of coins. The computational step
    from a real Hint-MLWE transcript to that hybrid is a separate assumption. -/
theorem threshold_pad_hybrid (s : Threshold) (q : Nat) (hq : 1 < q)
    (seats invs : List Nat) (hlen : seats.length = invs.length)
    (small : seats.length < s.threshold) (inv : ∀ p ∈ seats.zip invs, (p.2 * p.1) % q = 1)
    (a b : Nat) (u v : CrtPoly) :
    let Coins := (Fin (s.threshold-1) → Fin q) × CanonicalCrtPad
    ∃ f g : Coins → Coins, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
      ∀ r, (seats.map (shamirShareMod q (s.threshold-1) b (f r).1),
             crtAdd v (padToCrtPoly (f r).2)) =
           (seats.map (shamirShareMod q (s.threshold-1) a r.1), crtAdd u (padToCrtPoly r.2)) := by
  let f := shiftShamirRand q hq (d := s.threshold-1) invs a b
  let g := shiftShamirRand q hq (d := s.threshold-1) invs b a
  obtain ⟨l, r, h⟩ := shamir_collusion_view_hiding_bijection hq (s.threshold-1) seats invs hlen
    (by omega) inv a b
  have hpad := batch_hint_pad_view_hiding_bijection u v
  refine ⟨fun x => (f x.1, shiftBatchHintPad u v x.2), fun x => (g x.1, shiftBatchHintPad v u x.2),
    fun x => Prod.ext (l x.1) (hpad.1 x.2), fun x => Prod.ext (r x.1) (hpad.2.1 x.2), fun x => ?_⟩
  exact Prod.ext (List.map_congr_left fun i hi => h x.1 i hi) (hpad.2.2 x.2)

abbrev MaskCoins (q d : Nat) := (Fin d → Fin q) × CanonicalCrtPad

/-- The distinguisher receives auxiliary public information, coalition shares, and the masked
    polynomial. It may compress the polynomial and compute any further public output. -/
def maskTest {A : Type} (q d secret : Nat) (seats : List Nat) (message : CrtPoly)
    (test : A → List Nat → CrtPoly → Bool) (aux : A) (r : MaskCoins q d) : Bool :=
  test aux (seats.map (shamirShareMod q d secret r.1)) (crtAdd message (padToCrtPoly r.2))

/-- Two real-to-uniform distinguishing bounds imply the real message-hiding bound for the
    same observer. Scores use a common integer denominator. Auxiliary data can include the
    public matrix, the U components, and the permitted aggregate. The two hypotheses about
    the real laws concern the base mask along with that auxiliary data. They are where the
    computational Hint-MLWE assumption enters. -/
theorem real_view_hiding_of_hint_mlwe {A : Type} (s : Threshold) (q : Nat) (hq : 1 < q)
    (seats invs : List Nat) (hlen : seats.length = invs.length) (small : seats.length < s.threshold)
    (hinv : ∀ p ∈ seats.zip invs, (p.2 * p.1) % q = 1) (a b : Nat) (u v : CrtPoly)
    (observe : A → List Nat → CrtPoly → Bool)
    (realA realB ideal : (A → MaskCoins q (s.threshold-1) → Bool) → Int)
    (uniform : ∀ f g : MaskCoins q (s.threshold-1) → MaskCoins q (s.threshold-1),
      Function.LeftInverse g f → Function.RightInverse g f → ∀ test,
        ideal (fun aux r => test aux (f r)) = ideal test)
    (epsilon : Int)
    (leftHop : let event := maskTest q (s.threshold-1) a seats u observe;
               -epsilon ≤ realA event - ideal event ∧ realA event - ideal event ≤ epsilon)
    (rightHop : let event := maskTest q (s.threshold-1) b seats v observe;
                -epsilon ≤ realB event - ideal event ∧ realB event - ideal event ≤ epsilon) :
    let gap := realA (maskTest q (s.threshold-1) a seats u observe) -
      realB (maskTest q (s.threshold-1) b seats v observe);
    -(2*epsilon) ≤ gap ∧ gap ≤ 2*epsilon := by
  obtain ⟨f,g,hl,hr,hview⟩ := threshold_pad_hybrid s q hq seats invs hlen small hinv a b u v
  let e₀ := maskTest q (s.threshold-1) a seats u observe
  let e₁ := maskTest q (s.threshold-1) b seats v observe
  have same : (fun aux r => e₁ aux (f r)) = e₀ := by
    funext aux r
    exact congrArg (fun pair : List Nat × CrtPoly => observe aux pair.1 pair.2) (hview r)
  have h := uniform f g hl hr e₁
  rw [same] at h
  change -epsilon ≤ realA e₀ - ideal e₀ ∧ realA e₀ - ideal e₀ ≤ epsilon at leftHop
  change -epsilon ≤ realB e₁ - ideal e₁ ∧ realB e₁ - ideal e₁ ≤ epsilon at rightHop
  change -(2*epsilon) ≤ realA e₀ - realB e₁ ∧ realA e₀ - realB e₁ ≤ 2*epsilon
  omega

/-! A signed accounting expression is compiled as two unsigned totals. Each sum and product
    must fit in one word. The semantic result is their difference over the integers. -/
inductive Amount where
  | word (idx : Nat)
  | zero
  | add (a b : Amount)
  | sub (a b : Amount)
  | mul (a b : Amount)
  | scalar (i : Nat) (b : Amount)
  | unsigned (i j : Nat)
  | directed (i plus minus : Nat)
  deriving Inhabited

def Amount.value (w : Nat → BitVec 64) : Amount → Int
  | .word i => (w i).toNat
  | .zero => 0
  | .add a b => a.value w + b.value w
  | .sub a b => a.value w - b.value w
  | .mul a b => a.value w * b.value w
  | .scalar i b => (w i).toNat * b.value w
  | .unsigned i j => ((w i).toNat : Int) * (w j).toNat
  | .directed i p n => ((w i).toNat : Int) * ((w p).toNat - ((w n).toNat : Int))

abbrev SignedW := WWord × WWord
def signedVal (w : Nat → BitVec 64) (x : SignedW) : Int :=
  (x.1.val w).toNat - ((x.2.val w).toNat : Int)

def plusM (a b : SignedW) : SlabM SignedW := do
  return (← addNoOverflowW a.1 b.1, ← addNoOverflowW a.2 b.2)

theorem plusM_sound (w) (a b : SignedW) : SlabSound w (plusM a b)
    (fun r => signedVal w r = signedVal w a + signedVal w b) := by
  unfold plusM
  apply (addNoOverflowW_sound w _ _).step; intro x hx
  apply (addNoOverflowW_sound w _ _).step; intro y hy
  apply SlabSound.pure
  simp only [signedVal]
  omega

/-- Two bare output words let the run-order checker recognize the multiplication. -/
def productM (x y : WWord) : SlabM WWord := do
  let low ← allocPrivWord
  let high ← allocPrivWord
  emitMulRow ⟨x.lin, y.lin, low.lin, high.lin⟩
  assertEqConstW high 0#64
  return low

theorem productM_sound (w) (x y : WWord) : SlabSound w (productM x y)
    (fun q => (q.val w).toNat = (x.val w).toNat * (y.val w).toNat) := by
  unfold productM
  apply (allocPrivWord_sound w).step; intro lo _
  apply (allocPrivWord_sound w).step; intro hi _
  apply (emitMulRow_sound w _).step; intro _ hm
  apply (assertEqConstW_sound w hi _).step; intro _ hz
  apply SlabSound.pure
  simpa [SlabMul64Row.Sat, hz] using hm.symm

def timesM (a b : SignedW) : SlabM SignedW := do
  let pp ← productM a.1 b.1
  let nn ← productM a.2 b.2
  let pn ← productM a.1 b.2
  let np ← productM a.2 b.1
  return (← addNoOverflowW pp nn, ← addNoOverflowW pn np)

theorem timesM_sound (w) (a b : SignedW) : SlabSound w (timesM a b)
    (fun r => signedVal w r = signedVal w a * signedVal w b) := by
  unfold timesM
  apply (productM_sound w _ _).step; intro pp hpp
  apply (productM_sound w _ _).step; intro nn hnn
  apply (productM_sound w _ _).step; intro pn hpn
  apply (productM_sound w _ _).step; intro np hnp
  apply (addNoOverflowW_sound w _ _).step; intro x hx
  apply (addNoOverflowW_sound w _ _).step; intro y hy
  apply SlabSound.pure
  simp only [signedVal, Int.sub_mul, Int.mul_sub]
  omega

/-- A directed channel has incidence 0 or 1 at either endpoint. Check
the bit before selecting its contribution, including on the negative side. -/
private def bitProduct (z x b : WWord) : SlabM WWord := do
  let one ← allocPrivWord
  assertEqConstW one 1#64
  assertLeW b one
  selectMaskW (← isNonZeroMaskW b) x z

private theorem bitProduct_sound (w) (z x b : WWord) (hz : z.val w = 0#64) :
    SlabSound w (bitProduct z x b) (fun y => (y.val w).toNat = (x.val w).toNat * (b.val w).toNat) := by
  unfold bitProduct
  apply (allocPrivWord_sound w).step; intro one _
  apply (assertEqConstW_sound w one _).step; intro _ ho
  apply (assertLeW_sound w b one).step; intro _ hb
  apply (isNonZeroMaskW_sound w b).step; intro mask hm
  apply (selectMaskW_sound w mask x z).weaken; intro y hy
  rw [ho] at hb
  by_cases h : b.val w = 0#64
  · rw [ite_eq_left h] at hm
    rw [hy.2.2 hm, hz, h]; simp
  · rw [ite_eq_right h] at hm
    have nz : (b.val w).toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    have e : (b.val w).toNat = 1 := by change (b.val w).toNat ≤ 1 at hb; omega
    rw [hy.2.1 hm, e, Nat.mul_one]

def Amount.emit (z : WWord) : Amount → SlabM SignedW
  | .word i => pure (⟨i⟩, z)
  | .zero => pure (z, z)
  | .add a b => do plusM (← a.emit z) (← b.emit z)
  | .sub a b => do
    let x ← a.emit z
    let y ← b.emit z
    plusM x (y.2, y.1)
  | .mul a b => do timesM (← a.emit z) (← b.emit z)
  | .unsigned i j => do return (← productM ⟨i⟩ ⟨j⟩, z)
  | .scalar i b => do
    let y ← b.emit z
    return (← productM ⟨i⟩ y.1, ← productM ⟨i⟩ y.2)
  | .directed i p n => do return (← bitProduct z ⟨i⟩ ⟨p⟩, ← bitProduct z ⟨i⟩ ⟨n⟩)

theorem Amount.emit_sound (w) (z : WWord) (hz : z.val w = 0#64) (e : Amount) :
    SlabSound w (e.emit z) (fun r => signedVal w r = e.value w) := by
  induction e with
  | word i => apply SlabSound.pure; simp [signedVal, Amount.value, WWord.val] at *; simp [hz]
  | zero => apply SlabSound.pure; simp [signedVal, Amount.value]
  | add a b ha hb =>
    apply ha.step; intro x hx; apply hb.step; intro y hy
    exact (plusM_sound w x y).weaken fun r hr => by rw [hr, hx, hy]; rfl
  | sub a b ha hb =>
    apply ha.step; intro x hx; apply hb.step; intro y hy
    exact (plusM_sound w x (y.2, y.1)).weaken fun r hr => by
      simp only [Amount.value, signedVal] at *; omega
  | mul a b ha hb =>
    apply ha.step; intro x hx; apply hb.step; intro y hy
    exact (timesM_sound w x y).weaken fun r hr => by rw [hr, hx, hy]; rfl

  | unsigned i j =>
    apply (productM_sound w ⟨i⟩ ⟨j⟩).step; intro x hx
    apply SlabSound.pure
    simp only [signedVal, Amount.value, hx, hz, Int.natCast_mul]
    simp [WWord.val]
  | scalar i b ih =>
    apply ih.step; intro y hy
    apply (productM_sound w ⟨i⟩ y.1).step; intro pp hp
    apply (productM_sound w ⟨i⟩ y.2).step; intro nn hn
    apply SlabSound.pure
    simp only [Amount.value, ← hy, signedVal, hp, hn, Int.natCast_mul, Int.mul_sub]
    rfl
  | directed i p n =>
    apply (bitProduct_sound w z ⟨i⟩ ⟨p⟩ hz).step; intro pp hp
    apply (bitProduct_sound w z ⟨i⟩ ⟨n⟩ hz).step; intro nn hn
    apply SlabSound.pure
    simp only [signedVal, Amount.value, hp, hn, Int.natCast_mul, Int.mul_sub]
    rfl

/-- Each constraint is checked against the same witness, including the digests. -/
inductive Constraint where
  | constant (i : Nat) (v : BitVec 64)
  | le (a b : Amount)
  | sponge {n : Nat} (domain : List UInt8) (message : WVec n) (digest : WVec 4)

def Constraint.Holds (w : Nat → BitVec 64) : Constraint → Prop
  | .constant i v => w i = v
  | .le a b => a.value w ≤ b.value w
  | .sponge tag msg d => d.vals w = turboShake1Block32 tag (msg.vals w) 0x1f

def Constraint.emit (z : WWord) : Constraint → SlabM Unit
  | .constant i n => assertEqConstW ⟨i⟩ n
  | .le a b => do
    let x ← a.emit z
    let y ← b.emit z
    assertLeW (← addNoOverflowW x.1 y.2) (← addNoOverflowW y.1 x.2)
  | .sponge tag msg d => do assertEqVec d (← turboShake1BlockW tag msg 0x1f)

theorem Constraint.sound (w) (z : WWord) (hz : z.val w = 0#64) (c : Constraint) :
    SlabSound w (c.emit z) (fun _ => c.Holds w) := by
  cases c with
  | constant i v => exact assertEqConstW_sound w ⟨i⟩ v
  | le a b =>
    apply (a.emit_sound w z hz).step; intro x hx
    apply (b.emit_sound w z hz).step; intro y hy
    apply (addNoOverflowW_sound w _ _).step; intro l hl
    apply (addNoOverflowW_sound w _ _).step; intro r hr
    apply (assertLeW_sound w _ _).weaken; intro _ h
    simp only [Constraint.Holds, signedVal] at *
    omega
  | sponge tag msg d =>
    apply (turboShake1BlockW_sound w tag msg 0x1f).step; intro q hq
    exact (assertEqVec_sound w d q).weaken fun _ h => h.trans hq

def emitAll (z : WWord) : List Constraint → SlabM Unit
  | [] => pure ()
  | c :: cs => do c.emit z; emitAll z cs

theorem emitAll_sound (w) (z : WWord) (hz : z.val w = 0#64) (cs : List Constraint) :
    SlabSound w (emitAll z cs) (fun _ => ∀ c ∈ cs, c.Holds w) := by
  induction cs with
  | nil => exact SlabSound.pure _ _ (by simp)
  | cons c cs ih =>
    apply (c.sound w z hz).step; intro _ hc
    exact ih.weaken fun _ h d hd => (List.mem_cons.mp hd).elim (fun eq => eq ▸ hc) (h d)

def verifier (publicCount privateCount : Nat) (cs : List Constraint) : Circuit :=
  let initial : SlabSt := { nextWord := publicCount + privateCount, pubIoRev := (List.range publicCount).reverse }
  let m : SlabM Unit := do
    let z ← allocPrivWord
    assertEqConstW z 0#64
    emitAll z cs
  ⟨(m.run initial).2.toCircuit, []⟩

theorem verifier_public {w pub priv cs io} (sat : (verifier pub priv cs).Sat io w) :
    ∃ suffix, io = (List.range pub).map w ++ suffix := by
  let initial : SlabSt := { nextWord := pub + priv, pubIoRev := (List.range pub).reverse }
  let m : SlabM Unit := do
    let z ← allocPrivWord
    assertEqConstW z 0#64
    emitAll z cs
  obtain ⟨extra, h⟩ := (m.lawful initial).pub_ext
  have hio := ((sat_iff_pubIo _ _ _).1 sat.1).1
  change io = (m.run initial).2.pubIoRev.reverse.map w at hio
  rw [h] at hio
  exact ⟨extra.map w, by simpa [initial] using hio⟩

theorem verifier_sound (w) (publicCount privateCount) (cs : List Constraint) (io)
    (sat : (verifier publicCount privateCount cs).Sat io w) : ∀ c ∈ cs, c.Holds w := by
  let m : SlabM Unit := do
    let z ← allocPrivWord
    assertEqConstW z 0#64
    emitAll z cs
  have h : SlabSound w m (fun _ => ∀ c ∈ cs, c.Holds w) := by
    apply (allocPrivWord_sound w).step; intro z _
    apply (assertEqConstW_sound w z _).step; intro _ hz
    exact emitAll_sound w z hz cs
  exact h.hold _ ((toCircuit_rows_iff w _).1 ⟨sat.1.2.2.1, sat.1.2.2.2.1⟩)

def eqRows (a b : Amount) : List Constraint := [.le a b, .le b a]

theorem eqRows_sound (w) (a b : Amount) (h : ∀ c ∈ eqRows a b, c.Holds w) :
    a.value w = b.value w := Int.le_antisymm (h (.le a b) (by simp [eqRows])) (h (.le b a) (by simp [eqRows]))

/-- The denominator and both sides of a rational price and budget equation are actual wires.
    Quantity and the limit are denominated per lot; cash is in integral note units. -/
structure CashRow where
  denom : Amount
  fill : Amount
  limit : Amount
  quote : Amount
  before : Amount
  after : Amount
  payment : Amount

def CashRow.rows (r : CashRow) : List Constraint :=
  .le (.mul r.fill r.quote) (.mul r.fill (.mul r.denom r.limit)) ::
    (eqRows (.sub r.before r.after) r.payment ++ eqRows (.mul r.denom r.payment) (.mul r.fill r.quote))

theorem CashRow.sound (w) (r : CashRow) (h : ∀ c ∈ r.rows, c.Holds w) :
    r.fill.value w * r.quote.value w ≤ r.fill.value w * (r.denom.value w * r.limit.value w) ∧
    r.denom.value w * (r.before.value w - r.after.value w) = r.fill.value w * r.quote.value w := by
  have bal := eqRows_sound w (.sub r.before r.after) r.payment (fun c hc => h c
    (List.mem_cons_of_mem _ (List.mem_append_left _ hc)))
  change r.before.value w - r.after.value w = r.payment.value w at bal
  rw [bal]
  exact ⟨h _ List.mem_cons_self, eqRows_sound w _ _ fun c hc => h c
    (List.mem_cons_of_mem _ (List.mem_append_right _ hc))⟩

def sumTerms (xs : List Amount) : Amount := xs.foldr Amount.add .zero

theorem sumTerms_value (xs : List Amount) (w) :
    (sumTerms xs).value w = (xs.map fun a => a.value w).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change a.value w + (sumTerms xs).value w = _; simp [ih]

/-- Positive rational denominators let a tight dual bound certify the integer optimum, including
    when the feasible alternatives include complete-set issuance. -/
theorem optimal_of_tight_bound (b : Book) (a : Allocation) (p : RatPrice)
    (hp : simplexRat b p = true) (tight : scaledDualObjective b p ≤ (p.denom : Int) * surplus b a)
    (other : Allocation) (hf : feasible b other = true) : surplus b other ≤ surplus b a := by
  have h := Int.le_trans (weak_duality_rat b other p hp hf) tight
  have hs := hp
  simp only [simplexRat, Bool.and_eq_true, decide_eq_true_eq] at hs
  by_cases hn : surplus b other ≤ surplus b a
  · exact hn
  exfalso
  have hgt : surplus b a + 1 ≤ surplus b other := by omega
  have hm := Int.mul_le_mul_of_nonneg_left hgt (by have := hs.1.1; omega : 0 ≤ (p.denom : Int))
  rw [Int.mul_add, Int.mul_one] at hm
  have := hs.1.1
  omega


def readTier {A : Type} (b : RootSystemFlowBook) (f : Fin b.channels → Fin b.tiers → A)
    (i : Nat) (otherwise : A) : A :=
  if h : i / b.tiers < b.channels then f ⟨_, h⟩ ⟨i % b.tiers, Nat.mod_lt _ b.tiersPos⟩ else otherwise

def rootBook (b : RootSystemFlowBook) (qty : Fin b.channels → Fin b.tiers → Nat) (scale : Nat) : Book where
  outcomes := b.goods
  orders := b.channels * b.tiers
  scale := scale
  preSupply := fun _ => 0
  preLocked := 0
  limit i := readTier b b.marginal i 0
  capacity i := readTier b qty i 0
  flow i j := readTier b (fun c _ =>
    (if (b.target c).map Fin.val = some j then 1 else 0) -
    (if (b.source c).map Fin.val = some j then 1 else 0)) i 0

def checkRootClearing (b : RootSystemFlowBook) (qty : Fin b.channels → Fin b.tiers → Nat)
    (scale : Nat) (fills : Nat → Nat) (price : RatPrice) : Bool :=
  let book := rootBook b qty scale
  let a : Allocation := ⟨fills, 0⟩
  simplexRat book price && feasible book a &&
    (List.range b.goods).all (fun j => decide (net book a j = 0)) &&
    decide ((price.denom : Int) * surplus book a = scaledDualObjective book price)

theorem root_clearing_conserves_and_maximizes (b : RootSystemFlowBook) (qty scale fills price)
    (h : checkRootClearing b qty scale fills price = true) :
    let book := rootBook b qty scale
    let a : Allocation := ⟨fills, 0⟩
    feasible book a = true ∧ (∀ j < b.goods, net book a j = 0) ∧
      ∀ other, feasible book other = true → surplus book other ≤ surplus book a := by
  simp only [checkRootClearing, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, fun j hj => h.1.2 j (List.mem_range.mpr hj),
    fun other ho => optimal_of_tight_bound _ _ _ h.1.1.1 (Int.le_of_eq h.2.symm) other ho⟩

/-! The four-tier lane of the public book compares the positive and negative
sides of each scaled price. Its last lane checks three zero net quantities.
This is a second way to establish the same clearing predicate, without
carrying a computed dual sum from lane to lane. -/

private theorem sum_mul (xs : List Nat) (z : Int) (f : Nat → Int) :
    total xs (fun i => z * f i) = z * total xs f := by
  induction xs with
  | nil => exact (Int.mul_zero _).symm
  | cons x xs ih =>
    change z * f x + total xs _ = z * (f x + total xs f)
    rw [ih, Int.mul_add]

private theorem sum_plus (xs : List Nat) (f g : Nat → Int) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + total xs _ = (f x + total xs f) + (g x + total xs g)
    rw [ih]; omega

private theorem total_eq (xs : List Nat) {f g : Nat → Int} (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g :=
  congrArg List.sum (List.map_congr_left h)

private theorem sum_nil (ys : List Nat) : total ys (fun _ => 0) = 0 := by
  induction ys with
  | nil => rfl
  | cons y ys ih => exact (Int.zero_add _).trans ih

private theorem sum_swap (xs ys : List Nat) (f : Nat → Nat → Int) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    exact (sum_nil ys).symm
  | cons x xs ih =>
    change total ys (f x) + total xs _ = total ys (fun y => f x y + total xs (fun i => f i y))
    rw [ih, sum_plus]

theorem tier_value {limit price : Int} {cap fill : Nat}
    (up : price < limit → fill = cap) (down : limit < price → fill = 0) :
    (fill : Int) * limit = (fill : Int) * price + (cap : Int) * max 0 (limit - price) := by
  by_cases hi : price < limit
  · rw [up hi, Int.max_eq_right (by omega), Int.mul_sub]; omega
  · rw [Int.max_eq_left (by omega), Int.mul_zero, Int.add_zero]
    by_cases lo : limit < price
    · simp [down lo]
    · rw [show limit = price by omega]

/-- Complementary slackness plus exact conservation gives the full dual
equality, including at ties with an arbitrary partial fill. -/
theorem tier_certificate (b : RootSystemFlowBook) (qty : Fin b.channels → Fin b.tiers → Nat)
    (scale : Nat) (fills : Nat → Nat) (p : RatPrice)
    (valid : simplexRat (rootBook b qty scale) p = true)
    (bounded : ∀ i < b.channels * b.tiers, fills i ≤ (rootBook b qty scale).capacity i)
    (empty : ∀ j < b.goods, net (rootBook b qty scale) ⟨fills, 0⟩ j = 0)
    (tiers : ∀ i < b.channels * b.tiers,
      let book := rootBook b qty scale
      let value := (p.denom : Int) * book.limit i
      let price := quote book p.num i
      (price < value → fills i = book.capacity i) ∧ (value < price → fills i = 0)) :
    checkRootClearing b qty scale fills p = true := by
  let book := rootBook b qty scale
  let a : Allocation := ⟨fills, 0⟩
  let os := List.range book.orders
  let js := List.range book.outcomes
  have priced : total os (fun i => (fills i : Int) * quote book p.num i) = 0 := calc
    _ = total os (fun i => total js (fun j => (atN p.num j : Int) * ((fills i : Int) * book.flow i j))) := by
      apply total_eq
      intro i _
      unfold quote
      rw [← sum_mul]
      apply total_eq
      intro j _
      exact Int.mul_left_comm ..
    _ = total js (fun j => (atN p.num j : Int) * net book a j) := by
      rw [sum_swap]
      apply total_eq
      intro j _
      apply sum_mul
    _ = total js (fun _ => 0) := by
      apply total_eq
      intro j hj
      exact congrArg ((atN p.num j : Int) * ·) (empty j (List.mem_range.mp hj)) |>.trans (Int.mul_zero _)
    _ = 0 := sum_nil js
  have tight : (p.denom : Int) * surplus book a = scaledDualObjective book p := by
    unfold surplus
    rw [show a.sets = 0 by rfl, Int.zero_mul, Int.sub_zero, ← sum_mul]
    calc
      _ = total os (fun i => (fills i : Int) * quote book p.num i +
          (book.capacity i : Int) * max 0 ((p.denom : Int) * book.limit i - quote book p.num i)) := by
        apply total_eq
        intro i hi
        obtain ⟨up, down⟩ := tiers i (List.mem_range.mp hi)
        exact (Int.mul_left_comm (p.denom : Int) (fills i : Int) (book.limit i)).trans (tier_value up down)
      _ = _ := by rw [sum_plus, priced, Int.zero_add]; rfl
  have can : feasible book a = true := by
    simp only [feasible, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun i hi => bounded i (List.mem_range.mp hi), fun j hj => Int.le_of_eq (empty j (List.mem_range.mp hj))⟩
  simp only [checkRootClearing, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨valid, can⟩, fun j hj => empty j (List.mem_range.mp hj)⟩, tight⟩

#assert_std_axioms tier_value tier_certificate

/-- The cash asset is slot zero in the list of notes. Each other asset has a signed
    per-lot flow. Padding unused legs with zero hides a bundle's support. -/
structure Shape where
  orders : Nat
  goods : Nat
  deriving Repr

namespace Shape

def pubCount (s : Shape) := 12 + 5 * s.goods + s.orders * (s.goods + 1) * 8
def stride (s : Shape) := 13 + 4 * s.goods + 10 * (s.goods + 1)
def start (s : Shape) (i : Nat) := s.pubCount + i * s.stride
def cell (s : Shape) (i j : Nat) := s.start i + 13 + 4 * s.goods + 10 * j
def noteIdx (s : Shape) (i j : Nat) := 12 + 5 * s.goods + 8 * (i * (s.goods + 1) + j)
def cap (s : Shape) (i : Nat) := s.start i
def fillIdx (s : Shape) (i : Nat) := s.start i + 1
def slack (s : Shape) (i : Nat) := s.start i + 2
def limit (s : Shape) (i : Nat) := Amount.sub (.word (s.start i + 3)) (.word (s.start i + 4))
def flow (s : Shape) (i j : Nat) := Amount.sub (.word (s.cell i (j+1) + 8)) (.word (s.cell i (j+1) + 9))
def priceIdx (j : Nat) := 12 + 5*j + 4
def totalE (n : Nat) (f : Nat → Amount) := sumTerms ((List.range n).map f)

theorem totalE_value (n : Nat) (f : Nat → Amount) (w) :
    (totalE n f).value w = total (List.range n) (fun i => (f i).value w) := by
  simp [totalE, sumTerms_value, total, List.map_map, Function.comp_def]

def scaledQuote (s : Shape) (i : Nat) :=
  totalE s.goods fun j => .mul (.word (priceIdx j)) (s.flow i j)

def prices (s : Shape) (w : Nat → BitVec 64) : RatPrice :=
  ⟨(List.range s.goods).map (fun j => (w (priceIdx j)).toNat), (w 2).toNat⟩

def book (s : Shape) (w : Nat → BitVec 64) : Book where
  outcomes := s.goods
  orders := s.orders
  scale := (w 3).toNat
  preSupply := fun _ => 0
  preLocked := 0
  limit i := (s.limit i).value w
  capacity i := (w (s.cap i)).toNat
  flow i j := (s.flow i j).value w

def allocation (s : Shape) (w : Nat → BitVec 64) : Allocation :=
  ⟨fun i => (w (s.fillIdx i)).toNat, 0⟩

theorem price_at (s : Shape) (w) (j : Nat) (hj : j ∈ List.range s.goods) :
    atN (s.prices w).num j = (w (priceIdx j)).toNat := by
  simp [atN, prices, List.mem_range.mp hj]

theorem quote_value (s : Shape) (w) (i) :
    (s.scaledQuote i).value w = quote (s.book w) (s.prices w).num i := by
  unfold scaledQuote quote
  rw [totalE_value]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [price_at s w j hj]
  rfl

def dualRows (s : Shape) (i : Nat) : List Constraint :=
  [.le (.word (s.fillIdx i)) (.word (s.cap i)),
   .le (.sub (.mul (.word 2) (s.limit i)) (s.scaledQuote i)) (.word (s.slack i))]

def balanceRows (s : Shape) (j : Nat) := eqRows
  (totalE s.orders fun i => .mul (.word (s.fillIdx i)) (s.flow i j)) .zero

def primal (s : Shape) := totalE s.orders fun i => .mul (.word (s.fillIdx i)) (s.limit i)
def bound (s : Shape) := totalE s.orders fun i => .mul (.word (s.cap i)) (.word (s.slack i))

def noteTotals (s : Shape) (j : Nat) := eqRows
  (totalE s.orders fun i => .word (s.cell i j))
  (totalE s.orders fun i => .word (s.cell i j + 1))

def priceRows (s : Shape) : List Constraint :=
  [.constant 0 1#64, .constant 1 0#64, .le (.word 0) (.word 2)] ++
  eqRows (totalE s.goods fun j => .word (priceIdx j)) (.mul (.word 2) (.word 3)) ++
  (List.range s.goods).map (fun j => .le (.word (priceIdx j)) (.mul (.word 2) (.word 3)))

def header (s : Shape) : List Constraint :=
  (List.range (s.goods+1)).flatMap s.noteTotals ++ s.priceRows

def cashRow (s : Shape) (i : Nat) : CashRow :=
  ⟨.word 2, .word (s.fillIdx i), s.limit i, s.scaledQuote i,
   .word (s.cell i 0), .word (s.cell i 0 + 1), .sub (.word (s.cell i 0 + 8)) (.word (s.cell i 0 + 9))⟩

def consecutive (base n : Nat) : WVec n :=
  ⟨(List.range n).map fun j => ⟨base + j⟩, by simp⟩
def single (i : Nat) : WVec 1 := WVec.ofSingle ⟨i⟩
def tagAt (s : Shape) (i j : Nat) := consecutive (s.start i + 9 + 4*j) 4
def asset (j : Nat) := consecutive (if j = 0 then 8 else 12 + 5*(j-1)) 4

def tagRows (s : Shape) (i : Nat) : List Constraint :=
  .sponge "SSQBID01".toUTF8.data.toList
    (consecutive 4 4 ++w asset 0 ++w consecutive (s.start i + 5) 4 ++w
      single (s.cap i) ++w consecutive (s.start i + 3) 2) (s.tagAt i 0) ::
  (List.range s.goods).map (fun j => .sponge "SSQLEG01".toUTF8.data.toList
    (s.tagAt i j ++w asset (j+1) ++w consecutive (s.cell i (j+1) + 8) 2) (s.tagAt i (j+1)))

def noteRows (s : Shape) (i j : Nat) : List Constraint :=
  let a := s.cell i j
  let owner := consecutive (s.start i + 5) 4
  let zeros : WVec 4 := ⟨List.replicate 4 ⟨1⟩, by simp⟩
  let tag := PanZk.Pool.Pool5Spend.note5Tag
  [.sponge tag (asset j ++w single a ++w owner ++w s.tagAt i s.goods ++w consecutive (a+2) 3)
     (consecutive (s.noteIdx i j) 4),
   .sponge tag (asset j ++w single (a+1) ++w owner ++w zeros ++w consecutive (a+5) 3)
     (consecutive (s.noteIdx i j + 4) 4)]

def receiptRows (s : Shape) (i : Nat) := (s.cashRow i).rows ++ s.tagRows i ++
  (List.range (s.goods+1)).flatMap (s.noteRows i) ++ (List.range s.goods).flatMap fun j =>
    eqRows (.sub (.word (s.cell i (j+1)+1)) (.word (s.cell i (j+1))))
      (.mul (.word (s.fillIdx i)) (s.flow i j))

/-- The public clearing certificate is shared by the account and note paths.
One row per channel tier, in packed order. Only the note path needs the
sponge receipts. The account path exposes all the primary words to the
receiver, including quantities, schedule, prices and allocation. -/
def clearingRows (s : Shape) := s.priceRows ++ (List.range s.orders).flatMap s.dualRows ++
  (List.range s.goods).flatMap s.balanceRows ++ eqRows (.mul (.word 2) s.primal) s.bound

/-- The aggregate uses the same certificate equations as the note book.
Specialize unsigned and incidence products in the public path so its
transparent proof fits alongside the batch. The row projections stay fixed. -/
def endpoints (s : Shape) : List Nat :=
  (List.range s.orders).flatMap fun i => (List.range s.goods).map fun j => s.cell i (j+1) + 8

private def multiply (es : List Nat) (x y : Amount) : Amount :=
  match x, y with
  | .word i, .word j => .unsigned i j
  | .word i, .sub (.word p) (.word n) =>
    if es.contains p then .directed i p n else .scalar i y
  | .word i, _ => .scalar i y
  | _, _ => .mul x y

private theorem multiply_value (es) (x y : Amount) (w) :
    (multiply es x y).value w = x.value w * y.value w := by
  unfold multiply
  split <;> first | rfl | split <;> rfl

private def specialize (es : List Nat) : Amount → Amount
  | .add a b => .add (specialize es a) (specialize es b)
  | .sub a b => .sub (specialize es a) (specialize es b)
  | .mul a b => multiply es (specialize es a) (specialize es b)
  | a => a

private theorem specialize_value (es) (w) (a : Amount) :
    (specialize es a).value w = a.value w := by
  induction a <;> simp_all only [specialize, Amount.value, multiply_value]

private def specializeRow (es : List Nat) : Constraint → Constraint
  | .le x y => .le (specialize es x) (specialize es y)
  | c => c

def publicClearing (s : Shape) :=
  verifier (s.pubCount + s.orders * s.stride) 0 (s.clearingRows.map (specializeRow s.endpoints))

def Clearing (s : Shape) (w : Nat → BitVec 64) := ∀ c ∈ s.clearingRows, c.Holds w

theorem clearing_of_public (s : Shape) {io w} (h : s.publicClearing.Sat io w) : s.Clearing w := by
  intro c hc
  have ok := verifier_sound _ _ _ _ _ h _ (List.mem_map_of_mem (f := specializeRow s.endpoints) hc)
  cases c <;> simpa only [specializeRow, Constraint.Holds, specialize_value] using ok

def rows (s : Shape) := s.header ++ (List.range s.orders).flatMap s.dualRows ++
  (List.range s.goods).flatMap s.balanceRows ++ eqRows (.mul (.word 2) s.primal) s.bound ++
  (List.range s.orders).flatMap s.receiptRows

def circuit (s : Shape) := verifier s.pubCount (s.orders * s.stride) s.rows

theorem accepted (s : Shape) {io w} (h : s.circuit.Sat io w) : ∀ c ∈ s.rows, c.Holds w :=
  verifier_sound _ _ _ _ _ h

theorem clearing_of_notes (s : Shape) {io w} (h : s.circuit.Sat io w) : s.Clearing w := by
  intro c hc
  apply s.accepted h
  simp only [clearingRows, List.mem_append] at hc
  simp only [rows, header, List.mem_append]
  exact Or.inl (hc.imp_left (fun h => h.imp_left (fun h => h.imp_left Or.inr)))

theorem clearing_simplex (s : Shape) {w} (h : s.Clearing w) :
    simplexRat (s.book w) (s.prices w) = true := by
  have holds : ∀ c ∈ s.priceRows, c.Holds w := fun c hc => h c (by simp [clearingRows, hc])
  have ho := holds (.constant 0 1#64) (by simp [priceRows])
  have hd := holds (.le (.word 0) (.word 2)) (by simp [priceRows])
  change w 0 = 1#64 at ho
  change ((w 0).toNat : Int) ≤ (w 2).toNat at hd
  rw [ho] at hd
  change (1 : Int) ≤ (w 2).toNat at hd
  have hs := eqRows_sound w (totalE s.goods fun j => .word (priceIdx j)) (.mul (.word 2) (.word 3))
    (fun c hc => holds c (by simp [priceRows, hc]))
  rw [totalE_value] at hs
  simp only [simplexRat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨by change 0 < (w 2).toNat; omega, by simp [prices, book], ?_⟩, ?_⟩
  · change total (List.range s.goods) _ = ((w 2).toNat : Int) * (w 3).toNat
    simp only [Amount.value] at hs
    rw [← hs]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    rw [price_at s w j hj]
  · intro n hn
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hn
    have hj' := holds (.le (.word (priceIdx j)) (.mul (.word 2) (.word 3)))
      (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩))
    change ((w (priceIdx j)).toNat : Int) ≤ (w 2).toNat * (w 3).toNat at hj'
    change (w (priceIdx j)).toNat ≤ (w 2).toNat * (w 3).toNat
    exact_mod_cast hj'

theorem simplex (s : Shape) {io w} (h : s.circuit.Sat io w) :
    simplexRat (s.book w) (s.prices w) = true := s.clearing_simplex (s.clearing_of_notes h)

theorem balanced (s : Shape) {w} (h : s.Clearing w) (j : Nat) (hj : j < s.goods) :
    net (s.book w) (s.allocation w) j = 0 := by
  have hb := eqRows_sound w _ _ (fun c (hc : c ∈ s.balanceRows j) =>
    h c (by simp only [clearingRows, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨j, List.mem_range.mpr hj, hc⟩)))
  rw [totalE_value] at hb
  exact hb

theorem clearing_feasible (s : Shape) {w} (h : s.Clearing w) :
    feasible (s.book w) (s.allocation w) = true := by
  simp only [feasible, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro i hi
    have hh := h (.le (.word (s.fillIdx i)) (.word (s.cap i)))
      (by simp only [clearingRows, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inr ⟨i, hi, by simp [dualRows]⟩)))
    change ((w (s.fillIdx i)).toNat : Int) ≤ (w (s.cap i)).toNat at hh
    change (w (s.fillIdx i)).toNat ≤ (w (s.cap i)).toNat
    omega
  · intro j hj
    exact Int.le_of_eq (s.balanced h j (List.mem_range.mp hj))

theorem feasible_clear (s : Shape) {io w} (h : s.circuit.Sat io w) :
    feasible (s.book w) (s.allocation w) = true := s.clearing_feasible (s.clearing_of_notes h)

theorem sum_le {A : Type} (l : List A) (f g : A → Int) (h : ∀ x ∈ l, f x ≤ g x) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem clearing_bound (s : Shape) {w} (h : s.Clearing w) :
    scaledDualObjective (s.book w) (s.prices w) ≤ ((s.prices w).denom : Int) * surplus (s.book w) (s.allocation w) := by
  have ht := eqRows_sound w (.mul (.word 2) s.primal) s.bound (fun c hc => h c (by simp [clearingRows, hc]))
  simp only [Amount.value, primal, bound, totalE_value] at ht
  have upper : scaledDualObjective (s.book w) (s.prices w) ≤ (s.bound.value w) := by
    unfold scaledDualObjective bound
    rw [totalE_value]
    apply sum_le
    intro i hi
    have hm := h (.le (.sub (.mul (.word 2) (s.limit i)) (s.scaledQuote i)) (.word (s.slack i)))
      (by simp only [clearingRows, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inr ⟨i, hi, by simp [dualRows]⟩)))
    change ((w 2).toNat : Int) * (s.limit i).value w - (s.scaledQuote i).value w ≤ ((w (s.slack i)).toNat : Int) at hm
    rw [quote_value] at hm
    apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    exact Int.max_le.mpr ⟨Int.natCast_nonneg _, hm⟩
  apply Int.le_trans upper
  rw [bound, totalE_value]
  simp only [Amount.value]
  rw [← ht]
  simp [surplus, book, prices, allocation]

theorem optimal (s : Shape) {io w} (h : s.circuit.Sat io w) {a : Allocation}
    (ha : feasible (s.book w) a = true) : surplus (s.book w) a ≤ surplus (s.book w) (s.allocation w) :=
  optimal_of_tight_bound _ _ _ (s.simplex h) (s.clearing_bound (s.clearing_of_notes h)) _ ha

/-- Over the receiver's packed book the aggregate circuit proves the exact
predicate used by the root solver. This does not authorize taking any
individual user's escrow: the allocation and its payments need the signed
group of account claims as well. -/
theorem publicClearing_root (s : Shape) {io w} (h : s.publicClearing.Sat io w)
    (b : RootSystemFlowBook) (qty : Fin b.channels → Fin b.tiers → Nat)
    (size : b.goods = s.goods) (slots : b.channels * b.tiers = s.orders)
    (caps : ∀ i < s.orders, (rootBook b qty (w 3).toNat).capacity i = (s.book w).capacity i)
    (limits : ∀ i < s.orders, (rootBook b qty (w 3).toNat).limit i = (s.book w).limit i)
    (ports : ∀ i < s.orders, ∀ j < s.goods, (rootBook b qty (w 3).toNat).flow i j = (s.book w).flow i j) :
    checkRootClearing b qty (w 3).toNat (s.allocation w).lots (s.prices w) = true := by
  have core : s.Clearing w := s.clearing_of_public h
  let r := rootBook b qty (w 3).toNat
  let a := s.allocation w
  let p := s.prices w
  have pricesOk : simplexRat r p = true := by
    unfold simplexRat
    rw [show r.outcomes = (s.book w).outcomes from size]
    exact s.clearing_simplex core
  have n : r.orders = (s.book w).orders := slots
  have k : r.outcomes = (s.book w).outcomes := size
  have zero : ∀ j < b.goods, net r a j = 0 := by
    intro j hj
    have hj' : j < s.goods := size ▸ hj
    refine Eq.trans ?_ (s.balanced core j hj')
    unfold net total
    rw [n]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    exact congrArg (fun x => (a.lots i : Int) * x) (ports i (List.mem_range.mp hi) j hj')
  have can : feasible r a = true := by
    have hf := s.clearing_feasible core
    simp only [feasible, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf ⊢
    refine ⟨fun i hi => ?_, fun j hj => Int.le_of_eq (zero _ (List.mem_range.mp hj))⟩
    rw [n] at hi
    exact (caps i (List.mem_range.mp hi)).symm ▸ hf.1 i hi
  have quoted : ∀ i < s.orders, quote r p.num i = quote (s.book w) p.num i := by
    intro i hi
    unfold quote total
    rw [k]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    exact congrArg (fun x => (atN p.num j : Int) * x) (ports i hi j (List.mem_range.mp hj))
  have dual : scaledDualObjective r p = scaledDualObjective (s.book w) p := by
    unfold scaledDualObjective total
    rw [n]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have hi' : i < s.orders := List.mem_range.mp hi
    rw [quoted i hi', show r.capacity i = _ from caps i hi', show r.limit i = _ from limits i hi']
  have value : surplus r a = surplus (s.book w) a := by
    unfold surplus total
    rw [n, show r.scale = (s.book w).scale from rfl]
    congr 2
    apply List.map_congr_left
    intro i hi
    exact congrArg (fun x => (a.lots i : Int) * x) (limits i (List.mem_range.mp hi))
  have tight : (p.denom : Int) * surplus r a = scaledDualObjective r p := by
    rw [value, dual]
    exact Int.le_antisymm (weak_duality_rat _ _ _ (s.clearing_simplex core) (s.clearing_feasible core)) (s.clearing_bound core)
  simp only [checkRootClearing, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨pricesOk, can⟩, fun j hj => zero j (List.mem_range.mp hj)⟩, tight⟩

theorem settlement_sound (s : Shape) {io w} (h : s.circuit.Sat io w)
    {i : Nat} (hi : i ∈ List.range s.orders) : ∀ c ∈ s.receiptRows i, c.Holds w :=
  fun c hc => s.accepted h c (by simp only [rows, List.mem_append, List.mem_flatMap]; exact .inr ⟨i, hi, hc⟩)

theorem note_conservation (s : Shape) {io w} (h : s.circuit.Sat io w)
    (j : Nat) (hj : j ≤ s.goods) :
    total (List.range s.orders) (fun i => ((w (s.cell i j)).toNat : Int)) =
    total (List.range s.orders) (fun i => ((w (s.cell i j + 1)).toNat : Int)) := by
  have sub : ∀ row ∈ s.noteTotals j, row ∈ s.header := by
    intro row hr
    unfold header
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), hr⟩)
  have eq := eqRows_sound w _ _ (fun c (hc : c ∈ s.noteTotals j) =>
    s.accepted h c (by have := sub c hc; simp [rows, *]))
  simpa only [totalE_value, Amount.value] using eq

/-- Running with the supplied primary words computes all arithmetic and sponge advice.
    A shape can only be exported with a checked definition order. -/
def inputs (s : Shape) := List.range (s.pubCount + s.orders * s.stride)
def compile (s : Shape) : Option (Circuit × List Def) :=
  let c := s.circuit
  let ds := c.schedule s.inputs
  if c.runOkFast (fun _ => none) s.inputs ds then some (c, ds) else none

theorem compile_checked {s : Shape} {c ds} (hc : s.compile = some (c, ds)) :
    c = s.circuit ∧ c.runOkFast (fun _ => none) s.inputs ds = true := by
  dsimp only [compile] at hc
  split at hc
  · cases hc
    exact ⟨rfl, by assumption⟩
  · contradiction

/-- A breached solver can submit any trace. Acceptance still implies all account equations and
    global optimality for the book opened by its escrow commitments. -/
theorem integrity_solvency_optimality {s : Shape} {c ds} (key : s.compile = some (c, ds))
    {io w} (acceptedTrace : c.Sat io w) :
    c.runOkFast (fun _ => none) s.inputs ds = true ∧
    feasible (s.book w) (s.allocation w) = true ∧
    (∀ i ∈ List.range s.orders, ∀ row ∈ s.receiptRows i, row.Holds w) ∧
    (∀ j ≤ s.goods, total (List.range s.orders) (fun i => ((w (s.cell i j)).toNat : Int)) =
      total (List.range s.orders) (fun i => ((w (s.cell i j + 1)).toNat : Int))) ∧
    ∀ a, feasible (s.book w) a = true → surplus (s.book w) a ≤ surplus (s.book w) (s.allocation w) := by
  obtain ⟨rfl, checked⟩ := compile_checked key
  exact ⟨checked, s.feasible_clear acceptedTrace, fun _ hi => s.settlement_sound acceptedTrace hi,
    s.note_conservation acceptedTrace, fun _ ha => s.optimal acceptedTrace ha⟩

/-- The opened account batch. Keep the scale, venue, cash and asset identifiers
and each tier's volume, signed marginal and directed flow. A zero result area
denotes a pending book. A cleared book retains those inputs and records a
nonzero phase, the rational price vector and the fills. -/
def fixedWords (s : Shape) : List Nat :=
  List.range' 3 9 ++ (List.range s.goods).flatMap (fun j => List.range' (12 + 5*j) 4) ++
  (List.range s.orders).flatMap fun i => [s.cap i, s.start i + 3, s.start i + 4] ++
    (List.range s.goods).flatMap fun j => [s.cell i (j+1) + 8, s.cell i (j+1) + 9]

def results (s : Shape) : List Nat :=
  [0, 2] ++ (List.range s.goods).map priceIdx ++ (List.range s.orders).map s.fillIdx

def pending (s : Shape) := s.fixedWords ++ List.replicate s.results.length 1
def cleared (s : Shape) := s.fixedWords ++ s.results

theorem equal_states (s : Shape) : s.pending.length = s.cleared.length := by
  simp [pending, cleared]

/-- The Mosaic layout re-exposes the two projections of the same witness.
The state words are indices of existing wires and cannot be supplied as a
second independent statement. This book moves no assets on its own. -/
def report (s : Shape) : Circuit :=
  let c := s.publicClearing
  { c with base := { c.base with pubIoWords := s.inputs ++ s.pending ++ s.cleared } }

theorem report_sound (s : Shape) {io w} (h : s.report.Sat io w) :
    io = s.inputs.map w ++ s.pending.map w ++ s.cleared.map w ∧
    s.publicClearing.Sat (s.publicClearing.base.pubIoWords.map w) w := by
  have e := ((sat_iff_pubIo _ _ _).1 h.1).1
  refine ⟨by simpa only [report, List.map_append] using e, ?_⟩
  exact ⟨⟨by simp, fun k hk _ => by simp, h.1.2.2⟩, h.2⟩

/-- A receiver opens a pending account with the actual schedule and
aggregated quantities. Only the words committed by that opening must
agree with the witness. The post-state retains the schedule and identifies
the allocation and prices for which the root clearing predicate holds. -/
theorem report_clears_pending (s : Shape) {io w} (h : s.report.Sat io w)
    (b : RootSystemFlowBook) (qty : Fin b.channels → Fin b.tiers → Nat)
    (opened : Nat → BitVec 64) (pre : s.pending.map w = s.pending.map opened)
    (size : b.goods = s.goods) (slots : b.channels * b.tiers = s.orders)
    (caps : ∀ i < s.orders, (rootBook b qty (opened 3).toNat).capacity i = (s.book opened).capacity i)
    (limits : ∀ i < s.orders, (rootBook b qty (opened 3).toNat).limit i = (s.book opened).limit i)
    (ports : ∀ i < s.orders, ∀ j < s.goods, (rootBook b qty (opened 3).toNat).flow i j = (s.book opened).flow i j) :
    checkRootClearing b qty (opened 3).toNat (s.allocation w).lots (s.prices w) = true ∧
    s.cleared.map w = s.fixedWords.map opened ++
      (1#64 :: w 2 :: (List.range s.goods).map (fun j => w (priceIdx j))) ++
        (List.range s.orders).map (fun i => w (s.fillIdx i)) := by
  have words : ∀ i ∈ s.fixedWords, w i = opened i :=
    fun i hi => List.map_inj_left.mp pre i (List.mem_append_left _ hi)
  have sc : w 3 = opened 3 := words 3 (by simp [fixedWords, List.range'])
  have row (i) (hi : i < s.orders) : ∀ x ∈ [s.cap i, s.start i + 3, s.start i + 4] ++
      (List.range s.goods).flatMap (fun j => [s.cell i (j+1) + 8, s.cell i (j+1) + 9]), w x = opened x :=
    fun x hx => words x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hx⟩))
  have sat := (s.report_sound h).2
  constructor
  · rw [← sc]
    apply s.publicClearing_root sat b qty size slots
    · intro i hi
      change _ = (w (s.cap i)).toNat
      rw [sc, row i hi _ (by simp)]
      exact caps i hi
    · intro i hi
      rw [sc, limits i hi]
      simp only [book, limit, Amount.value, row i hi (s.start i + 3) (by simp), row i hi (s.start i + 4) (by simp)]
    · intro i hi j hj
      rw [sc, ports i hi j hj]
      have e (x) (hx : x ∈ [s.cell i (j+1) + 8, s.cell i (j+1) + 9]) :=
        row i hi x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hx⟩))
      simp only [book, flow, Amount.value, e (s.cell i (j+1) + 8) (by simp), e (s.cell i (j+1) + 9) (by simp)]
  · have core : s.Clearing w := s.clearing_of_public sat
    have one : w 0 = 1#64 := core (.constant 0 1#64) (by simp [clearingRows, priceRows])
    simp only [cleared, results, List.map_append, List.map_cons, List.map_map,
      List.map_inj_left.mpr words, one, List.cons_append, List.nil_append, List.append_assoc]
    rfl

end Shape

namespace Dealer

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Dsig.Compiler.SlabHashBank (slot bankBlock bankBlock_slot allocBank NoPub)
open Dsig.Compiler.SlabKeccak (keccakRounds rounds_of_rel keccakRounds_congr turboShake12OneBlock_sat_iff)
open Dsig.Compiler.SlabDivWide (wdivVal)

/-! ### Typed Arithmetic & Sponge Gadgets (All `runOkFast`-Schedulable) -/

/-- Allocate an 8-word `SlabDivWide` block and constrain `hi < modulus`, returning `(q, r)`
    explicitly with zero raw wire-index offset arithmetic. -/
def allocSlabDivWide (hi lo modulus : WWord) : SlabM (WWord × WWord) :=
  ⟨fun s =>
    let b := s.nextWord
    let rows := Dsig.Compiler.SlabDivWide.rows hi.idx lo.idx modulus.idx b ++ [topBitRow .always b 0#64]
    let mrow := Dsig.Compiler.SlabDivWide.mulRow modulus.idx b
    ((⟨b + 1⟩, ⟨b + 2⟩), { s with
      nextWord := b + 8
      rowsRev := rows.reverse ++ s.rowsRev
      mulRowsRev := mrow :: s.mulRowsRev }),
   fun _ => ⟨by dsimp only; omega, fun _ h => List.mem_append_right _ h, ⟨[], by simp⟩,
     fun _ h => List.mem_cons_of_mem _ h⟩⟩

@[simp] theorem allocSlabDivWide_pubIoRev (hi lo modulus : WWord) (s : SlabSt) :
    ((allocSlabDivWide hi lo modulus).run s).2.pubIoRev = s.pubIoRev := rfl

theorem allocSlabDivWide_sound (w : Nat → BitVec 64) (hi lo modulus : WWord) :
    SlabSound w (allocSlabDivWide hi lo modulus) (fun qr =>
      (qr.1.val w).toNat = (2 ^ 64 * (hi.val w).toNat + (lo.val w).toNat) / (modulus.val w).toNat ∧
      (qr.2.val w).toNat = (2 ^ 64 * (hi.val w).toNat + (lo.val w).toNat) % (modulus.val w).toNat ∧
      (hi.val w).toNat < (modulus.val w).toNat ∧ 0 < (modulus.val w).toNat) := ⟨by
  intro s hsat
  let b := s.nextWord
  have hrows : ∀ r ∈ Dsig.Compiler.SlabDivWide.rows hi.idx lo.idx modulus.idx b ++ [topBitRow .always b 0#64], r.Sat w :=
    fun r hr => hsat.1 r (List.mem_append_left _ (List.mem_reverse.mpr hr))
  have hdiv : ∀ r ∈ Dsig.Compiler.SlabDivWide.rows hi.idx lo.idx modulus.idx b, r.Sat w :=
    fun r hr => hrows r (List.mem_append_left _ hr)
  have htop : (topBitRow .always b 0#64).Sat w :=
    hrows _ (List.mem_append_right _ List.mem_cons_self)
  have hmul : (Dsig.Compiler.SlabDivWide.mulRow modulus.idx b).Sat w :=
    hsat.2 _ List.mem_cons_self
  obtain ⟨hq, hr, hge⟩ := Dsig.Compiler.SlabDivWide.rows_sound hdiv hmul
  have hbit : (w b).getLsbD 63 = false := by
    have ht := topBitRow_sound htop trivial
    have h0 := congrArg (fun v : BitVec 64 => v.getLsbD 0) ht
    simpa [BitVec.getLsbD_ushiftRight] using h0
  rw [hbit] at hge
  have hlt : (w hi.idx).toNat < (w modulus.idx).toNat := by
    exact Nat.lt_of_not_ge (of_decide_eq_false hge.symm)
  have hpos : 0 < (w modulus.idx).toNat := by omega
  have hmodLt : (2 ^ 64 * (w hi.idx).toNat + (w lo.idx).toNat) % (w modulus.idx).toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mod_lt _ hpos) (w modulus.idx).isLt
  have hdivLt : (2 ^ 64 * (w hi.idx).toNat + (w lo.idx).toNat) / (w modulus.idx).toNat < 2 ^ 64 := by
    apply (Nat.div_lt_iff_lt_mul hpos).2
    have := (w lo.idx).isLt
    have h1 : (w hi.idx).toNat + 1 ≤ (w modulus.idx).toNat := hlt
    have h2 : 2 ^ 64 * ((w hi.idx).toNat + 1) ≤ 2 ^ 64 * (w modulus.idx).toNat :=
      Nat.mul_le_mul_left _ h1
    omega
  simp only [allocSlabDivWide, WWord.val]
  rw [hq, hr, wdivVal, ite_eq_left hlt]
  refine ⟨?_, ?_, hlt, hpos⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdivLt]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmodLt]⟩

/-- Typed 128-by-64 division of `a * b` by `modulus`, returning `(quotient, remainder)` explicitly. -/
def divModW (a b modulus : WWord) : SlabM (WWord × WWord) := do
  let lo ← allocPrivWord
  let hi ← allocPrivWord
  emitMulRow ⟨a.lin, b.lin, lo.lin, hi.lin⟩
  allocSlabDivWide hi lo modulus

@[simp] theorem divModW_pubIoRev (a b modulus : WWord) (s : SlabSt) :
    ((divModW a b modulus).run s).2.pubIoRev = s.pubIoRev := by
  simp [divModW]

theorem divModW_sound (w : Nat → BitVec 64) (a b modulus : WWord) :
    SlabSound w (divModW a b modulus) (fun qr =>
      (qr.1.val w).toNat = (a.val w).toNat * (b.val w).toNat / (modulus.val w).toNat ∧
      (qr.2.val w).toNat = (a.val w).toNat * (b.val w).toNat % (modulus.val w).toNat ∧
      0 < (modulus.val w).toNat) := by
  unfold divModW
  apply (allocPrivWord_sound w).step; intro lo _
  apply (allocPrivWord_sound w).step; intro hi _
  apply (emitMulRow_sound w _).step; intro _ hmul
  apply (allocSlabDivWide_sound w hi lo modulus).weaken; intro qr hqr
  simp only [SlabMul64Row.Sat, WWord.eval_lin] at hmul
  have hprod : 2 ^ 64 * (hi.val w).toNat + (lo.val w).toNat = (a.val w).toNat * (b.val w).toNat := by
    omega
  rw [hprod] at hqr
  exact ⟨hqr.1, hqr.2.1, hqr.2.2.2⟩

/-- Typed modular residue `(a * b) % modulus` from `divModW` (no raw index offset). -/
def residue (a b modulus : WWord) : SlabM WWord := do
  let (_, rem) ← divModW a b modulus
  return rem

@[simp] theorem residue_pubIoRev (a b modulus : WWord) (s : SlabSt) :
    ((residue a b modulus).run s).2.pubIoRev = s.pubIoRev := by
  simp [residue]

theorem residue_sound (w : Nat → BitVec 64) (a b modulus : WWord) :
    SlabSound w (residue a b modulus) (fun r =>
      (r.val w).toNat = (a.val w).toNat * (b.val w).toNat % (modulus.val w).toNat ∧
      0 < (modulus.val w).toNat) := by
  unfold residue
  apply (divModW_sound w a b modulus).step; intro qr hqr
  exact SlabSound.pure w qr.2 ⟨hqr.2.1, hqr.2.2⟩

/-- 64-bit product `a * b` with no overflow (`hi = 0`), schedulable by `Circuit.runOkFast`. -/
def mulNoOverflowW (a b : WWord) : SlabM WWord := do
  let lo ← allocPrivWord
  let hi ← allocPrivWord
  emitMulRow ⟨a.lin, b.lin, lo.lin, hi.lin⟩
  assertEqConstW hi 0#64
  return lo

@[simp] theorem mulNoOverflowW_pubIoRev (a b : WWord) (s : SlabSt) :
    ((mulNoOverflowW a b).run s).2.pubIoRev = s.pubIoRev := by
  simp [mulNoOverflowW]

theorem mulNoOverflowW_sound (w : Nat → BitVec 64) (a b : WWord) :
    SlabSound w (mulNoOverflowW a b) (fun lo =>
      (lo.val w).toNat = (a.val w).toNat * (b.val w).toNat) := by
  unfold mulNoOverflowW
  apply (allocPrivWord_sound w).step; intro lo _
  apply (allocPrivWord_sound w).step; intro hi _
  apply (emitMulRow_sound w _).step; intro _ hmul
  apply (assertEqConstW_sound w hi 0#64).step; intro _ hzero
  refine SlabSound.pure w lo ?_
  simp only [SlabMul64Row.Sat, WWord.eval_lin, hzero, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero] at hmul
  exact hmul.symm

/-- 64-bit subtraction `a - b` with no underflow (`b ≤ a`), schedulable by `Circuit.runOkFast`. -/
def subNoUnderflowW (a b : WWord) : SlabM WWord := do
  let c ← allocPrivWord
  let d ← allocPrivWord
  emitRow (carryRow a.lin b.lin.not (SlabLin.const 1#64) c.idx)
  emitRow (SlabAndRow.eqLin d.lin (((a.lin.xor b.lin.not).xor (sl1 c.idx)).xor (SlabLin.const 1#64)))
  emitRow (topBitRow .always c.idx 1#64)
  return d

@[simp] theorem subNoUnderflowW_pubIoRev (a b : WWord) (s : SlabSt) :
    ((subNoUnderflowW a b).run s).2.pubIoRev = s.pubIoRev := by
  simp [subNoUnderflowW]

theorem subNoUnderflowW_sound (w : Nat → BitVec 64) (a b : WWord) :
    SlabSound w (subNoUnderflowW a b) (fun d =>
      (b.val w).toNat + (d.val w).toNat = (a.val w).toNat) := by
  unfold subNoUnderflowW
  apply (allocPrivWord_sound w).step; intro c _
  apply (allocPrivWord_sound w).step; intro d _
  apply (emitRow_sound w _).step; intro _ hc
  apply (emitRow_sound w _).step; intro _ hd
  apply (emitRow_sound w _).step; intro _ htop
  refine SlabSound.pure w d ?_
  have h1 : ∀ i, 0 < i → ((SlabLin.const 1#64).eval w).getLsbD i = false := fun i hi => by
    rw [eval_const]; exact one_bits i hi
  obtain ⟨hc1, hc2⟩ := carryRow_spec h1 hc
  rw [eqLin_sat_iff] at hd
  have ht := topBitRow_sound htop trivial
  simp only [WWord.eval_lin, eval_not, eval_const, eval_xor, eval_sl1,
    show ((1#64).getLsbD 0).toNat = 1 from rfl, BitVec.toNat_not] at hc1 hc2 hd
  have htopVal : (w c.idx >>> 63).toNat = 1 := by rw [ht]; rfl
  rw [htopVal] at hc1
  have hdEq : (d.val w).toNat = ((a.val w).toNat + (2 ^ 64 - 1 - (b.val w).toNat) + 1) % 2 ^ 64 := by
    simpa only [hd, BitVec.xor_assoc] using hc2
  have haLt := (a.val w).isLt
  have hbLt := (b.val w).isLt
  have hge : (b.val w).toNat ≤ (a.val w).toNat := by
    split at hc1
    · omega
    · cases hc1
  rw [hdEq]
  have hmod : ((a.val w).toNat + (2 ^ 64 - 1 - (b.val w).toNat) + 1) % 2 ^ 64 =
      (a.val w).toNat - (b.val w).toNat := by
    have : (a.val w).toNat + (2 ^ 64 - 1 - (b.val w).toNat) + 1 =
        ((a.val w).toNat - (b.val w).toNat) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Allocate a fresh wire constrained to constant `n`. -/
def literal (n : Nat) : SlabM WWord := do
  let w ← allocPrivWord
  assertEqConstW w (BitVec.ofNat 64 n)
  return w

@[simp] theorem literal_pubIoRev (n : Nat) (s : SlabSt) :
    ((literal n).run s).2.pubIoRev = s.pubIoRev := by
  simp [literal]

theorem literal_sound (w : Nat → BitVec 64) (n : Nat) :
    SlabSound w (literal n) (fun x => x.val w = BitVec.ofNat 64 n) := by
  unfold literal
  apply (allocPrivWord_sound w).step; intro x _
  apply (assertEqConstW_sound w x (BitVec.ofNat 64 n)).step; intro _ hx
  exact SlabSound.pure w x hx

/-- Allocate a fresh wire equal to `a &&& b`. -/
def andW (a b : SlabLin) : SlabM WWord := do
  let out ← allocPrivWord
  emitRow ⟨a, b, out.lin⟩
  return out

@[simp] theorem andW_pubIoRev (a b : SlabLin) (s : SlabSt) :
    ((andW a b).run s).2.pubIoRev = s.pubIoRev := by
  simp [andW]

theorem andW_sound (w : Nat → BitVec 64) (a b : SlabLin) :
    SlabSound w (andW a b) (fun out => out.val w = a.eval w &&& b.eval w) := by
  unfold andW
  apply (allocPrivWord_sound w).step; intro out _
  apply (emitRow_sound w _).step; intro _ hr
  refine SlabSound.pure w out ?_
  rw [SlabAndRow.Sat, BitVec.xor_eq_zero_iff, WWord.eval_lin] at hr
  exact hr.symm

/-- Allocate a fresh wire equal to a linear form `l`. -/
def linW (l : SlabLin) : SlabM WWord := do
  let out ← allocPrivWord
  emitRow (SlabAndRow.eqLin out.lin l)
  return out

@[simp] theorem linW_pubIoRev (l : SlabLin) (s : SlabSt) :
    ((linW l).run s).2.pubIoRev = s.pubIoRev := by
  simp [linW]

theorem linW_sound (w : Nat → BitVec 64) (l : SlabLin) :
    SlabSound w (linW l) (fun out => out.val w = l.eval w) := by
  unfold linW
  apply (allocPrivWord_sound w).step; intro out _
  apply (emitRow_sound w _).step; intro _ hr
  refine SlabSound.pure w out ?_
  simpa [eqLin_sat_iff, WWord.eval_lin] using hr

/-! ### Multi-Block Word-Aligned `TurboSHAKE256` Sponge Over `SlabHashBank` -/

/-- Number of 136-byte (`17`-word) rate blocks for `nWords` 64-bit words plus `0x1f` domain padding. -/
def spongeBlockCount (nWords : Nat) : Nat := nWords / 17 + 1

/-- Padded 64-bit word absorbed into lane `j < 25` of block `b < blocks` for word-aligned input `all`. -/
def padWordAt (all : Array (BitVec 64)) (blocks b j : Nat) : BitVec 64 :=
  let wIdx := b * 17 + j
  let base := if j < 17 then all.getD wIdx 0#64 else 0#64
  let d := if j < 17 && wIdx == all.size then 0x1f#64 else 0#64
  let e := if b + 1 == blocks && j == 16 then 0x8000000000000000#64 else 0#64
  base ^^^ d ^^^ e

/-- Pure `TurboSHAKE256` (domain `0x1f`) state after `b` blocks over word-aligned input `all`. -/
def spongeStateAt (all : Array (BitVec 64)) : Nat → (Nat → BitVec 64)
  | 0 => fun _ => 0#64
  | b + 1 =>
    let prev := spongeStateAt all b
    let blocks := spongeBlockCount all.size
    let absorbed : Nat → BitVec 64 := fun j =>
      if j < 25 then prev j ^^^ padWordAt all blocks b j else 0#64
    keccakRounds 12 absorbed

/-- Pure 32-byte (`4`-word) `TurboSHAKE256` (domain `0x1f`) digest of 8-byte-aligned `(pfx ++ words)`. -/
def turboShakeWordsSpec (pfx : List (BitVec 64)) (words : List (BitVec 64)) : List (BitVec 64) :=
  let all := (pfx ++ words).toArray
  let st := spongeStateAt all (spongeBlockCount all.size)
  [st 0, st 1, st 2, st 3]

/-- Linear form for the padded word absorbed into lane `j < 25` of block `b` for `(pfx, xs)`. -/
def padLinAt (pfx : Array (BitVec 64)) (xs : Array WWord) (blocks b j : Nat) : SlabLin :=
  let total := pfx.size + xs.size
  let wIdx := b * 17 + j
  let base : SlabLin :=
    if j < 17 then
      if h1 : wIdx < pfx.size then SlabLin.const pfx[wIdx]
      else if h2 : wIdx < total then xs[wIdx - pfx.size]!.lin
      else SlabLin.zero
    else SlabLin.zero
  let d : BitVec 64 := if j < 17 && wIdx == total then 0x1f#64 else 0#64
  let e : BitVec 64 := if b + 1 == blocks && j == 16 then 0x8000000000000000#64 else 0#64
  (base.xor (SlabLin.const d)).xor (SlabLin.const e)

theorem padLinAt_eval (w : Nat → BitVec 64) (pfx : Array (BitVec 64)) (xs : Array WWord)
    (blocks b j : Nat) :
    (padLinAt pfx xs blocks b j).eval w =
      padWordAt (pfx ++ xs.map (fun x => x.val w)) blocks b j := by
  unfold padLinAt padWordAt
  simp only [eval_xor, eval_const, Array.size_append, Array.size_map]
  congr 2
  split
  · rename_i hj
    split
    · rename_i h1
      rw [eval_const, Array.getD_eq_getD_getElem?, Array.getElem?_append_left h1,
        Array.getElem?_eq_getElem h1, Option.getD_some]
    · rename_i h1
      split
      · rename_i h2
        have hlt : b * 17 + j - pfx.size < xs.size := by omega
        have hge : pfx.size ≤ b * 17 + j := by omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_right hge,
          Array.getElem?_map, Array.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some,
          Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt,
          Option.getD_some, WWord.eval_lin]
      · rename_i h2
        have hge : pfx.size + xs.size ≤ b * 17 + j := by omega
        rw [eval_zero, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_none (by simp [Array.size_append, Array.size_map]; omega), Option.getD_none]
  · rw [eval_zero]

/-- Absorb block `b` into slot `Dsig.Compiler.SlabHashBank.slot bankBase b`, XORing with the output of slot `b - 1` when `b > 0`. -/
def absorbBankBlockW (bankBase blocks : Nat) (pfx : Array (BitVec 64)) (xs : Array WWord)
    (b : Nat) : SlabM Unit :=
  emitRows ((List.range 25).map fun j =>
    let cur := Dsig.Compiler.SlabHashBank.slot bankBase b
    let input := padLinAt pfx xs blocks b j
    let prev : SlabLin := match b with
      | 0 => SlabLin.zero
      | b' + 1 => SlabLin.word (Dsig.Compiler.SlabHashBank.slot bankBase b' + 300 + j)
    SlabAndRow.eqLin (SlabLin.word (cur + j)) (prev.xor input))

@[simp] theorem absorbBankBlockW_pubIoRev (bankBase blocks : Nat) (pfx : Array (BitVec 64))
    (xs : Array WWord) (b : Nat) (s : SlabSt) :
    ((absorbBankBlockW bankBase blocks pfx xs b).run s).2.pubIoRev = s.pubIoRev := rfl

/-- Emit absorption rows for blocks `0 .. n - 1` in bank `bankBase`. -/
def absorbBankPrefixW (bankBase blocks : Nat) (pfx : Array (BitVec 64)) (xs : Array WWord) :
    Nat → SlabM Unit
  | 0 => pure ()
  | n + 1 => do
    absorbBankPrefixW bankBase blocks pfx xs n
    absorbBankBlockW bankBase blocks pfx xs n

@[simp] theorem absorbBankPrefixW_pubIoRev (bankBase blocks : Nat) (pfx : Array (BitVec 64))
    (xs : Array WWord) (n : Nat) (s : SlabSt) :
    ((absorbBankPrefixW bankBase blocks pfx xs n).run s).2.pubIoRev = s.pubIoRev := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [absorbBankPrefixW, SlabM.run_bind, absorbBankBlockW_pubIoRev, ih]

theorem absorbBankPrefixW_sound (w : Nat → BitVec 64) (bankBase : Nat)
    (pfx : Array (BitVec 64)) (xs : Array WWord)
    (hbank : ∀ i, i < spongeBlockCount (pfx.size + xs.size) →
      ∀ r ∈ Dsig.Compiler.SlabKeccak.emitTurboShake12OneBlock (Dsig.Compiler.SlabHashBank.slot bankBase i), r.Sat w) :
    ∀ n, n ≤ spongeBlockCount (pfx.size + xs.size) →
      SlabSound w (absorbBankPrefixW bankBase (spongeBlockCount (pfx.size + xs.size)) pfx xs n)
        (fun _ => ∀ j < 25,
          (match n with
           | 0 => 0#64
           | k + 1 => w (Dsig.Compiler.SlabHashBank.slot bankBase k + 300 + j)) =
          spongeStateAt (pfx ++ xs.map (fun x => x.val w)) n j)
  | 0, _ => SlabSound.pure w () (fun _ _ => rfl)
  | n + 1, hle => by
    unfold absorbBankPrefixW
    apply (absorbBankPrefixW_sound w bankBase pfx xs hbank n (by omega)).step
    intro _ hprev
    unfold absorbBankBlockW
    apply (emitRows_sound w _).weaken
    intro _ habs j hj
    have hallSize : (pfx ++ xs.map (fun x => x.val w)).size = pfx.size + xs.size := by
      simp [Array.size_append, Array.size_map]
    have h0 : ∀ m, m < 25 →
        w (Dsig.Compiler.SlabHashBank.slot bankBase n + m) =
          (if m < 25 then
            spongeStateAt (pfx ++ xs.map (fun x => x.val w)) n m ^^^
              padWordAt (pfx ++ xs.map (fun x => x.val w))
                (spongeBlockCount (pfx ++ xs.map (fun x => x.val w)).size) n m
          else 0#64) := fun m hm => by
      have hr := habs _ (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩)
      rw [eqLin_sat_iff, eval_word, eval_xor, padLinAt_eval] at hr
      rw [ite_eq_left hm, hr, hallSize]
      cases n with
      | zero =>
        simp only [eval_zero]
        rw [← hprev m hm]
      | succ k =>
        simp only [eval_word]
        exact congrArg (fun x => x ^^^ _) (hprev m hm)
    have hperm := (turboShake12OneBlock_sat_iff (Dsig.Compiler.SlabHashBank.slot bankBase n) w).1 (hbank n hle)
    have h12 := rounds_of_rel (Dsig.Compiler.SlabHashBank.slot bankBase n) w hperm 12 (Nat.le_refl _) j hj
    have hcongr := keccakRounds_congr h0 12 j hj
    have he : Dsig.Compiler.SlabHashBank.slot bankBase n + 25 * 12 + j = Dsig.Compiler.SlabHashBank.slot bankBase n + 300 + j := by omega
    rw [he] at h12
    exact h12.trans hcongr

/-- Multi-block `TurboSHAKE256` digest of `(pfx ++ xs)` using `spongeBlockCount (pfx.size + xs.size)`
    contiguous slots starting at `bankBase`. -/
def turboShakeWordsW (bankBase : Nat) (pfx : Array (BitVec 64)) (xs : Array WWord) : SlabM (WVec 4) := do
  let blocks := spongeBlockCount (pfx.size + xs.size)
  absorbBankPrefixW bankBase blocks pfx xs blocks
  let outBase := Dsig.Compiler.SlabHashBank.slot bankBase (blocks - 1) + 300
  return ⟨allocRangeWords outBase 4, allocRangeWords_length outBase 4⟩

@[simp] theorem turboShakeWordsW_pubIoRev (bankBase : Nat) (pfx : Array (BitVec 64))
    (xs : Array WWord) (s : SlabSt) :
    ((turboShakeWordsW bankBase pfx xs).run s).2.pubIoRev = s.pubIoRev := by
  simp [turboShakeWordsW]

theorem turboShakeWordsW_sound (w : Nat → BitVec 64) (bankBase : Nat)
    (pfx : Array (BitVec 64)) (xs : Array WWord)
    (hbank : ∀ i, i < spongeBlockCount (pfx.size + xs.size) →
      ∀ r ∈ Dsig.Compiler.SlabKeccak.emitTurboShake12OneBlock (Dsig.Compiler.SlabHashBank.slot bankBase i), r.Sat w) :
    SlabSound w (turboShakeWordsW bankBase pfx xs) (fun out =>
      out.vals w = turboShakeWordsSpec pfx.toList (xs.toList.map (fun x => x.val w))) := by
  unfold turboShakeWordsW
  apply (absorbBankPrefixW_sound w bankBase pfx xs hbank _ (Nat.le_refl _)).step
  intro _ hst
  refine SlabSound.pure w _ ?_
  have hpos : 0 < spongeBlockCount (pfx.size + xs.size) := by unfold spongeBlockCount; omega
  have hpred : spongeBlockCount (pfx.size + xs.size) = (spongeBlockCount (pfx.size + xs.size) - 1) + 1 := by
    omega
  have hall : (pfx.toList ++ xs.toList.map (fun x => x.val w)).toArray =
      pfx ++ xs.map (fun x => x.val w) := by
    apply Array.ext'
    simp [Array.toList_append, Array.toList_map]
  have hsz : (pfx ++ xs.map (fun x => x.val w)).size = pfx.size + xs.size := by
    simp [Array.size_append, Array.size_map]
  have hlane : ∀ m < 4, w (Dsig.Compiler.SlabHashBank.slot bankBase (spongeBlockCount (pfx.size + xs.size) - 1) + 300 + m) =
      spongeStateAt (pfx ++ xs.map (fun x => x.val w)) (spongeBlockCount (pfx.size + xs.size)) m := by
    intro m hm
    have h1 := hst m (by omega)
    rw [hpred] at h1
    rw [hpred]
    exact h1
  unfold turboShakeWordsSpec
  simp only [hall, hsz]
  show [w (Dsig.Compiler.SlabHashBank.slot bankBase (spongeBlockCount (pfx.size + xs.size) - 1) + 300),
        w (Dsig.Compiler.SlabHashBank.slot bankBase (spongeBlockCount (pfx.size + xs.size) - 1) + 300 + 1),
        w (Dsig.Compiler.SlabHashBank.slot bankBase (spongeBlockCount (pfx.size + xs.size) - 1) + 300 + 1 + 1),
        w (Dsig.Compiler.SlabHashBank.slot bankBase (spongeBlockCount (pfx.size + xs.size) - 1) + 300 + 1 + 1 + 1)] = _
  rw [show Dsig.Compiler.SlabHashBank.slot bankBase (spongeBlockCount (pfx.size + xs.size) - 1) + 300 =
        Dsig.Compiler.SlabHashBank.slot bankBase (spongeBlockCount (pfx.size + xs.size) - 1) + 300 + 0 from rfl,
      hlane 0 (by decide),
      show Dsig.Compiler.SlabHashBank.slot bankBase (spongeBlockCount (pfx.size + xs.size) - 1) + 300 + 0 + 1 =
        Dsig.Compiler.SlabHashBank.slot bankBase (spongeBlockCount (pfx.size + xs.size) - 1) + 300 + 1 from rfl,
      hlane 1 (by decide),
      show Dsig.Compiler.SlabHashBank.slot bankBase (spongeBlockCount (pfx.size + xs.size) - 1) + 300 + 1 + 1 =
        Dsig.Compiler.SlabHashBank.slot bankBase (spongeBlockCount (pfx.size + xs.size) - 1) + 300 + 2 from rfl,
      hlane 2 (by decide),
      show Dsig.Compiler.SlabHashBank.slot bankBase (spongeBlockCount (pfx.size + xs.size) - 1) + 300 + 2 + 1 =
        Dsig.Compiler.SlabHashBank.slot bankBase (spongeBlockCount (pfx.size + xs.size) - 1) + 300 + 3 from rfl,
      hlane 3 (by decide)]

/-! ### Verified NTT Transform & 4-Lane SIMD Projection Helpers -/

/-- Pure modular NTT butterfly transform matching `Dealer.transform` step-for-step. -/
def nttLevelSpec (prime root : Nat) (level : Nat) (v : Array Nat) : Array Nat := Id.run do
  let width := 128 / 2 ^ level
  let mut cur := v
  for block in [:2 ^ level] do
    let z := zetaAt prime root (2 ^ level + block)
    for offset in [:width] do
      let j := block * 2 * width + offset
      let a := cur[j]!
      let t := (z * cur[j + width]!) % prime
      let neg := prime - t
      cur := (cur.set! j (a + t)).set! (j + width) (a + neg)
  return cur

/-- Exact modular NTT specification over `256` coefficients modulo `prime`. -/
def nttSpec (prime root : Nat) (poly : Array Nat) : Array Nat := Id.run do
  let mut v := poly
  for level in [:8] do
    v := nttLevelSpec prime root level v
  return v.map (· % prime)

/-- Ascending `0..n-1` loop in `SlabM` with one-line `pubIoRev` preservation. -/
def forN {α : Type} : Nat → α → (Nat → α → SlabM α) → SlabM α
  | 0, acc, _ => pure acc
  | n + 1, acc, f => do
    let a ← forN n acc f
    f n a

@[simp] theorem forN_pubIoRev {α : Type} (n : Nat) (init : α) (f : Nat → α → SlabM α)
    (hf : ∀ i a s, ((f i a).run s).2.pubIoRev = s.pubIoRev) (s : SlabSt) :
    ((forN n init f).run s).2.pubIoRev = s.pubIoRev := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [forN, SlabM.run_bind]
    rw [hf, ih]

/-- Order-preserving array map in `SlabM` built on `forN`. -/
def mapArrayM {α β : Type} [Inhabited α] (xs : Array α) (f : α → SlabM β) : SlabM (Array β) :=
  forN xs.size #[] fun i acc => do
    let y ← f xs[i]!
    return acc.push y

@[simp] theorem mapArrayM_pubIoRev {α β : Type} [Inhabited α] (xs : Array α) (f : α → SlabM β)
    (hf : ∀ x s, ((f x).run s).2.pubIoRev = s.pubIoRev) (s : SlabSt) :
    ((mapArrayM xs f).run s).2.pubIoRev = s.pubIoRev := by
  unfold mapArrayM
  apply forN_pubIoRev
  intro i a s'
  simp only [SlabM.run_bind, SlabM.run_pure, hf]

/-- At each level the unnormalized coefficient grows by at most one modulus. For both
    primes, eight levels starting from a coefficient at most eight still fit a word.
    Every subtraction uses `subNoUnderflowW` and every residue uses `SlabDivWide`-backed
    `residue`, so the entire transform is `runOkFast`-schedulable with zero raw index offsets. -/
def transform (q one : WWord) (roots : Array WWord) (poly : Array WWord) (normalizeHalfway : Bool := false) : SlabM (Array WWord) := do
  let v ← forN 8 poly fun level v => do
    let width := 128 / 2 ^ level
    let v ← forN (2 ^ level) v fun block v => do
      let root := roots[2 ^ level + block]!
      forN width v fun offset v => do
        let j := block * 2 * width + offset
        let a := v[j]!
        let t ← residue root v[j + width]! q
        let negative ← subNoUnderflowW q t
        let l ← addNoOverflowW a t
        let r ← addNoOverflowW a negative
        return (v.set! j l).set! (j + width) r
    if normalizeHalfway && level == 3 then mapArrayM v fun x => residue x one q else pure v
  mapArrayM v fun x => residue x one q

@[simp] theorem transform_pubIoRev (q one : WWord) (roots poly : Array WWord)
    (normalizeHalfway : Bool) (s : SlabSt) :
    ((transform q one roots poly normalizeHalfway).run s).2.pubIoRev = s.pubIoRev := by
  unfold transform
  simp only [SlabM.run_bind]
  rw [mapArrayM_pubIoRev _ _ (fun _ _ => residue_pubIoRev _ _ _ _)]
  apply forN_pubIoRev
  intro level v s1
  simp only [SlabM.run_bind]
  have hmid : ∀ s2 v2, ((if normalizeHalfway && level == 3 then
      mapArrayM v2 (fun x => residue x one q) else pure v2).run s2).2.pubIoRev = s2.pubIoRev := by
    intro s2 v2
    split
    · exact mapArrayM_pubIoRev _ _ (fun _ _ => residue_pubIoRev _ _ _ _) s2
    · rfl
  rw [hmid]
  apply forN_pubIoRev
  intro block v2 s2
  apply forN_pubIoRev
  intro offset v3 s3
  simp [residue_pubIoRev, subNoUnderflowW_pubIoRev, addNoOverflowW_pubIoRev]

/-- Helper: assert every wire in `xs[0..n-1]` is `≤ bound`. -/
def assertAllLeW (xs : Array WWord) (bound : WWord) : Nat → SlabM Unit
  | 0 => pure ()
  | n + 1 => do
    assertAllLeW xs bound n
    assertLeW xs[n]! bound

@[simp] theorem assertAllLeW_pubIoRev (xs : Array WWord) (bound : WWord) (n : Nat) (s : SlabSt) :
    ((assertAllLeW xs bound n).run s).2.pubIoRev = s.pubIoRev := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [assertAllLeW, SlabM.run_bind, assertLeW_pubIoRev, ih]

theorem assertAllLeW_sound (w : Nat → BitVec 64) (xs : Array WWord) (bound : WWord) :
    ∀ n, SlabSound w (assertAllLeW xs bound n)
      (fun _ => ∀ j < n, (xs[j]!.val w).toNat ≤ (bound.val w).toNat)
  | 0 => SlabSound.pure w () (fun _ h => nomatch h)
  | n + 1 => by
    unfold assertAllLeW
    apply (assertAllLeW_sound w xs bound n).step; intro _ hprev
    apply (assertLeW_sound w xs[n]! bound).weaken; intro _ hlast j hj
    by_cases heq : j = n
    · subst heq; exact hlast
    · exact hprev j (by omega)

/-- Helper: sum `xs[0..n-1]` with no overflow. -/
def sumWordsW (xs : Array WWord) (zero : WWord) : Nat → SlabM WWord
  | 0 => pure zero
  | n + 1 => do
    let acc ← sumWordsW xs zero n
    addNoOverflowW acc xs[n]!

@[simp] theorem sumWordsW_pubIoRev (xs : Array WWord) (zero : WWord) (n : Nat) (s : SlabSt) :
    ((sumWordsW xs zero n).run s).2.pubIoRev = s.pubIoRev := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [sumWordsW, SlabM.run_bind, addNoOverflowW_pubIoRev, ih]

theorem sumWordsW_sound (w : Nat → BitVec 64) (xs : Array WWord) (zero : WWord)
    (hz : zero.val w = 0#64) :
    ∀ n, SlabSound w (sumWordsW xs zero n)
      (fun acc => (acc.val w).toNat = ((List.range n).map fun j => (xs[j]!.val w).toNat).sum)
  | 0 => SlabSound.pure w zero (by simp [hz])
  | n + 1 => by
    unfold sumWordsW
    apply (sumWordsW_sound w xs zero hz n).step; intro acc hacc
    apply (addNoOverflowW_sound w acc xs[n]!).weaken; intro sum hsum
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    omega

/-- 16-bit lane `m ∈ {0, 1, 2, 3}` of a 64-bit word. -/
def lane16 (v : BitVec 64) (m : Nat) : Nat := (v >>> (16 * m)).toNat % 2 ^ 16

/-- Four-lane mask replicating bit `16 * m` into bits `16 * m .. 16 * m + 3` in zero AND rows. -/
def mask4Lin (b : WWord) : SlabLin :=
  ((b.lin.xor (b.shift (.sll 1))).xor (b.shift (.sll 2))).xor (b.shift (.sll 3))

/-- Constant `0x0001_0001_0001_0001` selecting bit 0 of each 16-bit lane. -/
def laneOnes : BitVec 64 := 0x0001000100010001#64

/-- Constant `0x0000_0000_0000_FFFF` extracting one 16-bit lane. -/
def mask16 : BitVec 64 := 0x000000000000FFFF#64

/-- Extract the 2-bit weight in `{0, 1, 2}` for coordinate `j < dealerCoords` from a packed row `rowWords`. -/
def packedWeight (rowWords : Array (BitVec 64)) (j : Nat) : Nat :=
  let t := j / 4
  let m := j % 4
  let idx := t / 8
  let g := t % 8
  let pw := rowWords.getD idx 0#64
  let bit0 := if pw.getLsbD (16 * m + 2 * g) then 1 else 0
  let bit1 := if pw.getLsbD (16 * m + 2 * g + 1) then 2 else 0
  bit0 + bit1

/-- Pack `small[0..4*n-1]` (each `≤ 8`) into `n` 4-lane 16-bit SIMD words. -/
def packSmall4W (small : Array WWord) : Nat → SlabM (Array WWord)
  | 0 => pure #[]
  | n + 1 => do
    let prev ← packSmall4W small n
    let j := 4 * n
    let packed ← linW (((small[j]!.lin.xor (small[j + 1]!.shift (.sll 16))).xor
      (small[j + 2]!.shift (.sll 32))).xor (small[j + 3]!.shift (.sll 48)))
    return prev.push packed

@[simp] theorem packSmall4W_pubIoRev (small : Array WWord) (n : Nat) (s : SlabSt) :
    ((packSmall4W small n).run s).2.pubIoRev = s.pubIoRev := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [packSmall4W, SlabM.run_bind, linW_pubIoRev, SlabM.run_pure, ih]

theorem eval_sll_nat (k : Nat) (x : BitVec 64) :
    (SlabShiftOp.sll (UInt8.ofNat k)).eval x =
      if (UInt8.ofNat k).toNat ≥ 64 then 0#64 else x <<< (UInt8.ofNat k).toNat := rfl

theorem eval_srl_nat (k : Nat) (x : BitVec 64) :
    (SlabShiftOp.srl (UInt8.ofNat k)).eval x =
      if (UInt8.ofNat k).toNat ≥ 64 then 0#64 else x >>> (UInt8.ofNat k).toNat := rfl

private theorem packSmall4_lane (a0 a1 a2 a3 : BitVec 64)
    (h0 : a0.toNat ≤ 8) (h1 : a1.toNat ≤ 8) (h2 : a2.toNat ≤ 8) (h3 : a3.toNat ≤ 8) :
    let v := a0 ^^^ (a1 <<< 16) ^^^ (a2 <<< 32) ^^^ (a3 <<< 48)
    lane16 v 0 = a0.toNat ∧ lane16 v 1 = a1.toNat ∧ lane16 v 2 = a2.toNat ∧ lane16 v 3 = a3.toNat := by
  have hbit : ∀ (x : BitVec 64), x.toNat ≤ 8 → ∀ i, 4 ≤ i → x.getLsbD i = false := by
    intro x hx i hi
    show x.toNat.testBit i = false
    exact Nat.testBit_lt_two_pow (by
      have : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
      omega)
  have checkLane : ∀ (m : Nat) (hm : m < 4) (y : BitVec 64),
      (∀ i < 16, ((a0 ^^^ (a1 <<< 16) ^^^ (a2 <<< 32) ^^^ (a3 <<< 48)) >>> (16 * m)).getLsbD i = y.getLsbD i) →
      y.toNat < 2 ^ 16 →
      lane16 (a0 ^^^ (a1 <<< 16) ^^^ (a2 <<< 32) ^^^ (a3 <<< 48)) m = y.toNat := by
    intro m hm y heq hy
    unfold lane16
    have hv : (((a0 ^^^ (a1 <<< 16) ^^^ (a2 <<< 32) ^^^ (a3 <<< 48)) >>> (16 * m)) &&& mask16) = y := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and]
      by_cases h16 : i < 16
      · have hm16 : mask16.getLsbD i = true := by
          have : ∀ k : Fin 16, mask16.getLsbD k.val = true := by decide
          exact this ⟨i, h16⟩
        rw [hm16, Bool.and_true, heq i h16]
      · have hm16 : mask16.getLsbD i = false := by
          have : ∀ k : Fin 64, 16 ≤ k.val → mask16.getLsbD k.val = false := by decide
          exact this ⟨i, hi⟩ (Nat.le_of_not_gt h16)
        have hy0 : y.getLsbD i = false := by
          show y.toNat.testBit i = false
          exact Nat.testBit_lt_two_pow (by
            have : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
            omega)
        rw [hm16, Bool.and_false, hy0]
    have hmod : (((a0 ^^^ (a1 <<< 16) ^^^ (a2 <<< 32) ^^^ (a3 <<< 48)) >>> (16 * m)) &&& mask16).toNat =
        ((a0 ^^^ (a1 <<< 16) ^^^ (a2 <<< 32) ^^^ (a3 <<< 48)) >>> (16 * m)).toNat % 2 ^ 16 := by
      have : mask16 = BitVec.ofNat 64 (2 ^ 16 - 1) := rfl
      rw [this, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide),
        Nat.and_two_pow_sub_one_eq_mod]
    rw [← hmod, hv]
  refine ⟨checkLane 0 (by decide) a0 ?_ (by omega), checkLane 1 (by decide) a1 ?_ (by omega),
    checkLane 2 (by decide) a2 ?_ (by omega), checkLane 3 (by decide) a3 ?_ (by omega)⟩
  · intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, Bool.not_true, Bool.true_and,
      Nat.mul_zero, Nat.zero_add, show i < 64 by omega, show i < 16 by omega,
      show i < 32 by omega, show i < 48 by omega, decide_true,
      Bool.false_and, Bool.xor_false]
  · intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, Bool.not_true, Bool.not_false, Bool.true_and,
      Nat.mul_one, show 16 + i < 64 by omega, show ¬ (16 + i < 16) by omega,
      show 16 + i < 32 by omega, show 16 + i < 48 by omega,
      show 16 + i - 16 = i by omega, decide_false, decide_true, Bool.false_and, Bool.true_and,
      Bool.xor_false, hbit a0 h0 (16 + i) (by omega), Bool.false_xor]
  · intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, Bool.not_true, Bool.not_false, Bool.true_and,
      show 16 * 2 + i < 64 by omega, show ¬ (16 * 2 + i < 16) by omega, show ¬ (16 * 2 + i < 32) by omega,
      show 16 * 2 + i < 48 by omega, show 16 * 2 + i - 32 = i by omega,
      decide_false, decide_true, Bool.false_and, Bool.true_and, Bool.xor_false,
      hbit a0 h0 (16 * 2 + i) (by omega), hbit a1 h1 (16 * 2 + i - 16) (by omega), Bool.false_xor]
  · intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, Bool.not_false, Bool.true_and,
      show 16 * 3 + i < 64 by omega, show ¬ (16 * 3 + i < 16) by omega, show ¬ (16 * 3 + i < 32) by omega,
      show ¬ (16 * 3 + i < 48) by omega, show 16 * 3 + i - 48 = i by omega,
      decide_false, decide_true, Bool.true_and, hbit a0 h0 (16 * 3 + i) (by omega),
      hbit a1 h1 (16 * 3 + i - 16) (by omega), hbit a2 h2 (16 * 3 + i - 32) (by omega), Bool.false_xor]

/-- One 4-lane SIMD multiply-accumulate step for group `t < dealerCoords / 4` (`idx = t / 8`, `g = t % 8`).
    Computes all 4 ternary products simultaneously with zero `SlabMul64Row`s. -/
def simdStep4W (small4 : Array WWord) (pw : WWord) (t : Nat) (acc : WWord) : SlabM WWord := do
  let g := t % 8
  let b0 ← andW (pw.shift (.srl (UInt8.ofNat (2 * g)))) (.const laneOnes)
  let b1 ← andW (pw.shift (.srl (UInt8.ofNat (2 * g + 1)))) (.const laneOnes)
  emitRow ⟨b0.lin, b1.lin, SlabLin.zero⟩
  let p0 ← andW small4[t]!.lin (mask4Lin b0)
  let p1 ← andW small4[t]!.lin (mask4Lin b1)
  let term ← linW (p0.lin.xor (p1.shift (.sll 1)))
  addNoOverflowW acc term

@[simp] theorem simdStep4W_pubIoRev (small4 : Array WWord) (pw : WWord) (t : Nat) (acc : WWord)
    (s : SlabSt) : ((simdStep4W small4 pw t acc).run s).2.pubIoRev = s.pubIoRev := by
  simp [simdStep4W]

/-- Accumulate `n` 4-lane SIMD steps for projection row `row` (for `n = dealerCoords / 4`, all coordinates). -/
def simdRowAccW (small4 projPacked : Array WWord) (rowBase : Nat) (zero : WWord) :
    Nat → SlabM WWord
  | 0 => pure zero
  | n + 1 => do
    let acc ← simdRowAccW small4 projPacked rowBase zero n
    let pw := projPacked[rowBase + n / 8]!
    simdStep4W small4 pw n acc

@[simp] theorem simdRowAccW_pubIoRev (small4 projPacked : Array WWord) (rowBase : Nat)
    (zero : WWord) (n : Nat) (s : SlabSt) :
    ((simdRowAccW small4 projPacked rowBase zero n).run s).2.pubIoRev = s.pubIoRev := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [simdRowAccW, SlabM.run_bind, simdStep4W_pubIoRev, ih]

/-- Unpack and sum the 4 16-bit lanes of a SIMD accumulator `acc`. -/
def sumLanes16W (acc : WWord) : SlabM WWord := do
  let l0 ← andW acc.lin (.const mask16)
  let l1 ← andW (acc.shift (.srl 16)) (.const mask16)
  let l2 ← andW (acc.shift (.srl 32)) (.const mask16)
  let l3 ← andW (acc.shift (.srl 48)) (.const mask16)
  let s01 ← addNoOverflowW l0 l1
  let s23 ← addNoOverflowW l2 l3
  addNoOverflowW s01 s23

@[simp] theorem sumLanes16W_pubIoRev (acc : WWord) (s : SlabSt) :
    ((sumLanes16W acc).run s).2.pubIoRev = s.pubIoRev := by
  simp [sumLanes16W]

private theorem and_mask16_toNat (v : BitVec 64) : (v &&& mask16).toNat = v.toNat % 2 ^ 16 := by
  have : mask16 = BitVec.ofNat 64 (2 ^ 16 - 1) := rfl
  rw [this, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide),
    Nat.and_two_pow_sub_one_eq_mod]

theorem sumLanes16W_sound (w : Nat → BitVec 64) (acc : WWord) :
    SlabSound w (sumLanes16W acc) (fun dot =>
      (dot.val w).toNat = lane16 (acc.val w) 0 + lane16 (acc.val w) 1 +
        lane16 (acc.val w) 2 + lane16 (acc.val w) 3) := by
  unfold sumLanes16W
  apply (andW_sound w _ _).step; intro l0 hl0
  apply (andW_sound w _ _).step; intro l1 hl1
  apply (andW_sound w _ _).step; intro l2 hl2
  apply (andW_sound w _ _).step; intro l3 hl3
  apply (addNoOverflowW_sound w l0 l1).step; intro s01 hs01
  apply (addNoOverflowW_sound w l2 l3).step; intro s23 hs23
  apply (addNoOverflowW_sound w s01 s23).weaken; intro dot hdot
  have e0 : (l0.val w).toNat = lane16 (acc.val w) 0 := by
    rw [hl0, WWord.eval_lin, eval_const, and_mask16_toNat]; rfl
  have e1 : (l1.val w).toNat = lane16 (acc.val w) 1 := by
    rw [hl1, WWord.eval_shift, eval_const]
    simpa [SlabShiftOp.eval, lane16] using and_mask16_toNat (acc.val w >>> 16)
  have e2 : (l2.val w).toNat = lane16 (acc.val w) 2 := by
    rw [hl2, WWord.eval_shift, eval_const]
    simpa [SlabShiftOp.eval, lane16] using and_mask16_toNat (acc.val w >>> 32)
  have e3 : (l3.val w).toNat = lane16 (acc.val w) 3 := by
    rw [hl3, WWord.eval_shift, eval_const]
    simpa [SlabShiftOp.eval, lane16] using and_mask16_toNat (acc.val w >>> 48)
  omega

-- Keep the kernel from expanding every iteration of a production-size circuit during
-- reduction. The executable and its dimension proof both use the ledger's flowRank.
opaque circuitRank : { k : Nat // k = flowRank } := ⟨flowRank, rfl⟩
def rank : Nat := circuitRank.val
theorem rank_eq : rank = flowRank := circuitRank.property

def dealerCoords : Nat := 2 * rank * 256
def projectionWords : Nat := dealerCoords / 32
def limbPolys : Nat := rank * (rank + 1)

-- Each residue is below 2^61. Reduce after every seven products plus the incoming residue.
def addTerm (i : Nat) (acc prod one q : WWord) : SlabM WWord := do
  let next ← addNoOverflowW acc prod
  if i % 7 == 6 then residue next one q else pure next

@[simp] theorem addTerm_pubIoRev (i : Nat) (acc prod one q : WWord) (s : SlabSt) :
    ((addTerm i acc prod one q).run s).2.pubIoRev = s.pubIoRev := by
  unfold addTerm
  simp only [SlabM.run_bind]
  split <;> simp [addNoOverflowW_pubIoRev, residue_pubIoRev]

/-- Check one JL projection row `row`: `dot(R_row + 1, small) + 131072 + blind = target + sum`
    with `blind ≤ 255`. -/
def checkProjRowW (small4 projPacked projTargets : Array WWord) (zero offset byteMax sum : WWord)
    (row : Nat) : SlabM WWord := do
  let acc ← simdRowAccW small4 projPacked (row * projectionWords) zero (dealerCoords / 4)
  let dot ← sumLanes16W acc
  let lhs ← addNoOverflowW dot offset
  let rhs ← addNoOverflowW projTargets[row]! sum
  let blind ← subNoUnderflowW rhs lhs
  assertLeW blind byteMax
  return blind

@[simp] theorem checkProjRowW_pubIoRev (small4 projPacked projTargets : Array WWord)
    (zero offset byteMax sum : WWord) (row : Nat) (s : SlabSt) :
    ((checkProjRowW small4 projPacked projTargets zero offset byteMax sum row).run s).2.pubIoRev =
      s.pubIoRev := by
  simp only [checkProjRowW, SlabM.run_bind, SlabM.run_pure, assertLeW_pubIoRev, subNoUnderflowW_pubIoRev, addNoOverflowW_pubIoRev, sumLanes16W_pubIoRev, simdRowAccW_pubIoRev]

/-- Domain prefix `"ssq/flow-dealer/stmt/v2\x00"` (24 bytes = 3 little-endian 64-bit words). -/
def dealerStmtPrefix : Array (BitVec 64) :=
  #[0x776f6c662f717373#64, 0x2f72656c6165642d#64, 0x0032762f746d7473#64]

def dealerMatrixWords : Nat := 2 * limbPolys * 256
def dealerProjPackedWords : Nat := 64 * projectionWords
def dealerProjTargetWords : Nat := 64
def dealerStmtWords : Nat := dealerMatrixWords + dealerProjPackedWords + dealerProjTargetWords
def dealerBankBlocks : Nat := spongeBlockCount (dealerStmtPrefix.size + dealerStmtWords)

/-- Handles to the primary witness arrays of `Dealer.relationBodyM`. -/
structure WitnessWires where
  data : Array WWord
  projPacked : Array WWord
  projTargets : Array WWord
  small : Array WWord
  bankBase : Nat

/-- Prefix of `Dealer.relationBodyM`: compact 4-word `pubIo` binding via `SlabHashBank` and
    secret smallness bounds `small[j] ≤ 8`. -/
def relationPrefixM (stmtHash : WVec 4) : SlabM (WitnessWires × WWord) := do
  let dataVec ← allocPrivVec dealerMatrixWords
  let projPackedVec ← allocPrivVec dealerProjPackedWords
  let projTargetsVec ← allocPrivVec dealerProjTargetWords
  let coeff ← allocPrivVec dealerCoords
  let bankBase ← allocBank dealerBankBlocks
  let data := dataVec.words.toArray
  let projPacked := projPackedVec.words.toArray
  let projTargets := projTargetsVec.words.toArray
  let small := coeff.words.toArray
  let stmtDigest ← turboShakeWordsW bankBase dealerStmtPrefix (data ++ projPacked ++ projTargets)
  assertEqVec stmtHash stmtDigest
  let one ← literal 1
  let eight ← literal 8
  assertAllLeW small eight dealerCoords
  return (⟨data, projPacked, projTargets, small, bankBase⟩, one)

theorem relationPrefixM_noPub (stmtHash : WVec 4) :
    Dsig.Compiler.SlabHashBank.NoPub (relationPrefixM stmtHash) := by
  intro s
  unfold relationPrefixM
  simp [SlabM.run_bind, assertAllLeW_pubIoRev, literal_pubIoRev,
    assertEqVec_pubIoRev, turboShakeWordsW_pubIoRev,
    Dsig.Compiler.SlabHashBank.allocBank_pubIoRev, allocPrivVec_pubIoRev]

/-- NTT prime-limb equations and 64-row 4-lane SIMD projection checks of `Dealer.relationBodyM`. -/
def relationRestM (w : WitnessWires) (one : WWord) : SlabM Unit := do
  let _ ← forN 2 () fun limb _ => do
    let prime := if limb = 0 then q0 else q1
    let root := if limb = 0 then psi0 else psi1
    let q ← literal prime
    let roots ← forN 255 #[one] fun i roots => do
      let rt ← literal (zetaAt prime root (i + 1))
      return roots.push rt
    let hats ← forN (2 * rank) #[] fun j hats => do
      let h ← transform q one roots (w.small.extract (256 * j) (256 * (j + 1)))
      return hats.push h
    forN rank () fun col _ =>
      forN 256 () fun k _ => do
        let acc ← forN rank hats[rank + col]![k]! fun row acc => do
          let a := w.data[(limb * limbPolys + row * rank + col) * 256 + k]!
          let prod ← residue a hats[row]![k]! q
          addTerm row acc prod one q
        let reduced ← residue acc one q
        assertEqW reduced w.data[(limb * limbPolys + rank * rank + col) * 256 + k]!
  let zero ← literal 0
  let offset ← literal 131072
  let byteMax ← literal 255
  let sum ← sumWordsW w.small zero dealerCoords
  let small4 ← packSmall4W w.small (dealerCoords / 4)
  let _ ← forN 64 () fun row _ => do
    let _ ← checkProjRowW small4 w.projPacked w.projTargets zero offset byteMax sum row
    pure ()
  pure ()

theorem relationRestM_noPub (w : WitnessWires) (one : WWord) :
    Dsig.Compiler.SlabHashBank.NoPub (relationRestM w one) := by
  intro s
  unfold relationRestM
  simp only [SlabM.run_bind, SlabM.run_pure]
  rw [forN_pubIoRev 64 _ _ (fun _ _ s' => by simp [checkProjRowW_pubIoRev])]
  rw [packSmall4W_pubIoRev, sumWordsW_pubIoRev, literal_pubIoRev, literal_pubIoRev, literal_pubIoRev]
  exact forN_pubIoRev 2 _ _ (fun limb _ s1 => by
    simp only [SlabM.run_bind]
    rw [forN_pubIoRev rank _ _ (fun col _ s2 =>
      forN_pubIoRev 256 _ _ (fun k _ s3 => by
        simp only [SlabM.run_bind]
        rw [assertEqW_pubIoRev, residue_pubIoRev]
        exact forN_pubIoRev rank _ _ (fun row acc s4 => by
          simp [residue_pubIoRev]) s3) s2)]
    rw [forN_pubIoRev (2 * rank) _ _ (fun j hats s2 => by simp [transform_pubIoRev])]
    rw [forN_pubIoRev 255 _ _ (fun i roots s2 => by simp [literal_pubIoRev])]
    rw [literal_pubIoRev]) s

/-- Compact-`pubIo` dealer circuit body (`pubIo = 4` words = 32-byte `TurboSHAKE256` commitment
    to `(A, b_adj, R_packed, targets)`).
    Uses `SlabHashBank` for all Keccak-f12 statement blocks, `SlabDivWide`-backed `residue`,
    `subNoUnderflowW`, and 4-lane SIMD projection (`0` projection `mulRows`). -/
def relationBodyM (stmtHash : WVec 4) : SlabM WitnessWires := do
  let (wires, one) ← relationPrefixM stmtHash
  relationRestM wires one
  return wires

theorem relationBodyM_noPub (stmtHash : WVec 4) :
    Dsig.Compiler.SlabHashBank.NoPub (relationBodyM stmtHash) := by
  intro s
  unfold relationBodyM
  simp only [SlabM.run_bind, SlabM.run_pure]
  rw [relationRestM_noPub, relationPrefixM_noPub]

/-- Exact word index where `Dealer`'s `SlabHashBank` begins (`4` pub + `358,464` stmt + `12,800` small). -/
def dealerBankBase : Nat := 4 + dealerStmtWords + dealerCoords

/-- Full `Dealer` circuit with `4`-word (`32`-byte) compact `pubIo` and one `SlabHashBank` block. -/
noncomputable def circuit : SlabCircuit :=
  Dsig.Compiler.SlabHashBank.withBank 4 relationBodyM dealerBankBase dealerBankBlocks

/-- Primary input word indices (`4` public + `358,464` statement + `12,800` small secret coords). -/
def primaryInputs : List Nat := List.range (4 + dealerStmtWords + dealerCoords)

/-- Soundness of the compact statement commitment and smallness bounds of `Dealer.circuit`:
    every satisfying witness for `4`-word `pubIo = stmtHash` has
    1. `stmtHash = turboShakeWordsSpec dealerStmtPrefix (data ++ projPacked ++ projTargets)`
       (exact cryptographic binding of the `332,800`-word NTT matrix/target, `25,600`-word packed JL
       matrix, and `64`-word shifted projection targets to the `32`-byte public commitment), and
    2. every secret coordinate `small[j] ≤ 8` (centered `[-4, 4]`). -/
theorem circuit_stmt_and_small_sound {io : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : circuit.Sat io w) :
    io = turboShakeWordsSpec dealerStmtPrefix.toList
      (((List.range dealerStmtWords).map fun i => w (4 + i))) ∧
    ∀ j < dealerCoords, (w (4 + dealerStmtWords + j)).toNat ≤ 8 := by
  have hsound : ∀ (p : WVec 4), p.vals w = io →
      (∀ i, i < dealerBankBlocks →
        ∀ r ∈ Dsig.Compiler.SlabKeccak.emitTurboShake12OneBlock (Dsig.Compiler.SlabHashBank.slot dealerBankBase i), r.Sat w) →
      SlabSound w (relationBodyM p) (fun wires =>
        (wires.bankBase = dealerBankBase →
          io = turboShakeWordsSpec dealerStmtPrefix.toList
            ((wires.data ++ wires.projPacked ++ wires.projTargets).toList.map fun x => x.val w)) ∧
        ∀ j < dealerCoords, (wires.small[j]!.val w).toNat ≤ 8) := by
    intro p hp hbank
    simp only [relationBodyM, relationPrefixM, bind_assoc, pure_bind]
    apply (allocPrivVec_sound w dealerMatrixWords).step; intro dataVec _
    apply (allocPrivVec_sound w dealerProjPackedWords).step; intro projPackedVec _
    apply (allocPrivVec_sound w dealerProjTargetWords).step; intro projTargetsVec _
    apply (allocPrivVec_sound w dealerCoords).step; intro coeff _
    apply (⟨fun _ _ => trivial⟩ : SlabSound w (allocBank dealerBankBlocks) (fun _ => True)).step
    intro bankBase _
    have hlen : (dataVec.words.toArray ++ projPackedVec.words.toArray ++ projTargetsVec.words.toArray).size =
        dealerStmtWords := by
      simp [WVec.len_eq, dealerStmtWords, dealerMatrixWords,
        dealerProjPackedWords, dealerProjTargetWords, Nat.add_assoc]
    have hbankStep : SlabSound w
        (turboShakeWordsW bankBase dealerStmtPrefix
          (dataVec.words.toArray ++ projPackedVec.words.toArray ++ projTargetsVec.words.toArray))
        (fun d => bankBase = dealerBankBase →
          d.vals w = turboShakeWordsSpec dealerStmtPrefix.toList
            ((dataVec.words.toArray ++ projPackedVec.words.toArray ++
              projTargetsVec.words.toArray).toList.map fun x => x.val w)) := by
      by_cases hb : bankBase = dealerBankBase
      · subst hb
        have hbank' : ∀ i, i < spongeBlockCount (dealerStmtPrefix.size +
            (dataVec.words.toArray ++ projPackedVec.words.toArray ++ projTargetsVec.words.toArray).size) →
            ∀ r ∈ Dsig.Compiler.SlabKeccak.emitTurboShake12OneBlock (Dsig.Compiler.SlabHashBank.slot dealerBankBase i), r.Sat w := by
          rw [hlen]; exact hbank
        exact (turboShakeWordsW_sound w dealerBankBase dealerStmtPrefix _ hbank').weaken fun _ hd _ => hd
      · exact ⟨fun _ _ h => absurd h hb⟩
    apply hbankStep.step; intro stmtDigest hdig
    apply (assertEqVec_sound w p stmtDigest).step; intro _ heq
    apply (literal_sound w 1).step; intro one _
    apply (literal_sound w 8).step; intro eight height
    apply (assertAllLeW_sound w coeff.words.toArray eight dealerCoords).step; intro _ hle
    apply (⟨fun _ _ => trivial⟩ : SlabSound w (relationRestM _ one) (fun _ => True)).step
    intro _ _
    refine SlabSound.pure w _ ⟨fun hbb => hp.symm.trans (heq.trans (hdig hbb)), fun j hj => ?_⟩
    have := hle j hj
    rw [height] at this
    simpa using this
  have hmain := Dsig.Compiler.SlabHashBank.withBank_sound relationBodyM_noPub hsound hsat
  have hbaseEq : (Dsig.Compiler.SlabHashBank.wiresOf 4 relationBodyM).bankBase = dealerBankBase := by
    unfold Dsig.Compiler.SlabHashBank.wiresOf Dsig.Compiler.SlabHashBank.pubThen
      relationBodyM relationPrefixM
    simp only [SlabM.run_bind, SlabM.run_pure, allocPubVec, allocPrivVec, allocBank,
      SlabSt.empty, dealerBankBase, dealerStmtWords, dealerMatrixWords,
      dealerProjPackedWords, dealerProjTargetWords]
    omega
  have hstmtList :
      let wires := Dsig.Compiler.SlabHashBank.wiresOf 4 relationBodyM
      (wires.data ++ wires.projPacked ++ wires.projTargets).toList.map (fun x => x.val w) =
      (List.range dealerStmtWords).map (fun i => w (4 + i)) := by
    have hidx : ∀ (base n : Nat),
        (allocRangeWords base n).map (fun x => x.val w) = (List.range n).map (fun i => w (base + i)) := by
      intro base n
      induction n generalizing base with
      | zero => rfl
      | succ n ih =>
        rw [allocRangeWords, List.map_cons, ih (base + 1), List.range_succ_eq_map, List.map_cons,
          List.map_map]
        congr 1
        apply List.map_congr_left
        intro k _
        show w (base + 1 + k) = w (base + (k + 1))
        congr 1; omega
    have hsplit : ∀ (a b c : Nat),
        (List.range a).map (fun i => w (4 + i)) ++
        (List.range b).map (fun i => w (4 + a + i)) ++
        (List.range c).map (fun i => w (4 + a + b + i)) =
        (List.range (a + b + c)).map (fun i => w (4 + i)) := by
      intro a b c
      rw [List.range_add, List.map_append, List.map_map, List.range_add, List.map_append, List.map_map]
      congr 1
      · congr 1
        apply List.map_congr_left; intro k _; simp [Nat.add_assoc]
      · apply List.map_congr_left; intro k _; simp [Nat.add_assoc]
    dsimp only
    unfold Dsig.Compiler.SlabHashBank.wiresOf Dsig.Compiler.SlabHashBank.pubThen
      relationBodyM relationPrefixM
    simp only [SlabM.run_bind, SlabM.run_pure, allocPubVec, allocPrivVec, allocBank, SlabSt.empty,
      Array.toList_append, List.map_append, hidx, dealerStmtWords, Nat.zero_add]
    exact hsplit dealerMatrixWords dealerProjPackedWords dealerProjTargetWords
  have hsmallAt : ∀ j < dealerCoords,
      ((Dsig.Compiler.SlabHashBank.wiresOf 4 relationBodyM).small[j]!).val w =
      w (4 + dealerStmtWords + j) := by
    intro j hj
    have hlen : (allocRangeWords (4 + dealerStmtWords) dealerCoords).length = dealerCoords :=
      allocRangeWords_length _ _
    have hget := allocRangeWords_getElem (4 + dealerStmtWords) dealerCoords j (by rw [hlen]; omega)
    unfold Dsig.Compiler.SlabHashBank.wiresOf Dsig.Compiler.SlabHashBank.pubThen
      relationBodyM relationPrefixM
    have hbase4 : 0 + 4 + dealerMatrixWords + dealerProjPackedWords + dealerProjTargetWords =
        4 + dealerStmtWords := by
      simp [dealerStmtWords, Nat.add_assoc]
    simp only [SlabM.run_bind, SlabM.run_pure, allocPubVec, allocPrivVec, allocBank, SlabSt.empty,
      hbase4, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_eq_getElem (by rw [hlen]; omega), Option.getD_some, hget, WWord.val]
  refine ⟨?_, fun j hj => ?_⟩
  · have h1 := hmain.1 hbaseEq
    rwa [hstmtList] at h1
  · have h2 := hmain.2 j hj
    rwa [hsmallAt j hj] at h2

/-- Compact self-contained gadget harness exercising EVERY `Dealer` primitive (`allocBank` +
    `turboShakeWordsW`, `divModW`, `residue`, `subNoUnderflowW`, `mulNoOverflowW`, `packSmall4W`,
    `simdStep4W`, `sumLanes16W`) and verified by `Circuit.runOkFast`! -/
def gadgetHarnessBody (stmtHash : WVec 4) : SlabM Unit := do
  let data ← allocPrivVec 4
  let projPacked ← allocPrivVec 1
  let target ← allocPrivWord
  let small ← allocPrivVec 4
  let bankBase ← allocBank (spongeBlockCount (dealerStmtPrefix.size + 6))
  let dig ← turboShakeWordsW bankBase dealerStmtPrefix
    (data.words.toArray ++ projPacked.words.toArray ++ #[target])
  assertEqVec stmtHash dig
  let zero ← literal 0
  let _one ← literal 1
  let eight ← literal 8
  let byteMax ← literal 255
  let q ← literal q0
  assertAllLeW small.words.toArray eight 4
  let r ← residue data.words[0]! small.words[0]! q
  let neg ← subNoUnderflowW q r
  let _ ← addNoOverflowW data.words[1]! neg
  let _ ← mulNoOverflowW small.words[1]! small.words[2]!
  let sum ← sumWordsW small.words.toArray zero 4
  let small4 ← packSmall4W small.words.toArray 1
  let acc ← simdStep4W small4 projPacked.words[0]! 0 zero
  let dot ← sumLanes16W acc
  let rhs ← addNoOverflowW target sum
  let blind ← subNoUnderflowW rhs dot
  assertLeW blind byteMax

def gadgetHarnessCircuit : SlabCircuit :=
  Dsig.Compiler.SlabHashBank.withBank 4 gadgetHarnessBody 14
    (spongeBlockCount (dealerStmtPrefix.size + 6))

#guard
  let c : Circuit := ⟨gadgetHarnessCircuit, []⟩
  let ins := List.range 14
  let ds := c.schedule ins
  c.base.pubIoWords == [0, 1, 2, 3] && !ds.isEmpty && c.runOkFast (fun _ => none) ins ds

end Dealer

#assert_std_axioms rounded_excess_demand_exact real_view_hiding_of_hint_mlwe root_clearing_conserves_and_maximizes domain_release_bound verifier_public mask_add crt_pair_sums CipherSum.combine_correct aggregate_ciphertext_correct
  admitted_ciphertext_correct threshold_pad_hybrid Shape.note_conservation
  root_batch_funded tooth_unbacked_sell_or_spread_rejected homomorphic_excess_demand Shape.integrity_solvency_optimality
  lotsAt_slot packed_at reconstruct_channel reconstruct_lots_exact outside_below_threshold
  productM_sound confidentiality plusM_sound timesM_sound Amount.emit_sound Constraint.sound emitAll_sound verifier_sound
  eqRows_sound CashRow.sound sumTerms_value optimal_of_tight_bound Shape.totalE_value Shape.price_at
  Shape.quote_value Shape.accepted Shape.simplex Shape.feasible_clear Shape.sum_le Shape.optimal
  Shape.settlement_sound Shape.compile_checked Shape.publicClearing_root Shape.equal_states Shape.report_sound Shape.report_clears_pending
  Dealer.allocSlabDivWide_sound Dealer.divModW_sound Dealer.residue_sound Dealer.mulNoOverflowW_sound
  Dealer.subNoUnderflowW_sound Dealer.literal_sound Dealer.andW_sound Dealer.linW_sound
  Dealer.turboShakeWordsW_sound Dealer.assertAllLeW_sound Dealer.sumWordsW_sound Dealer.sumLanes16W_sound
  Dealer.relationBodyM_noPub Dealer.circuit_stmt_and_small_sound

end PanZk.Zkvm.BlindCombinatorialClearing

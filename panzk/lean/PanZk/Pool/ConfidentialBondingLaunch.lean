-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.CompactDarkOrder
import PanZk.Pool.FlowZeroLeakRss
import PanZk.Zkvm.AutopoieticVenue

/-! One launch asset per registered home. A tick prices a grain (one token
atom), and a lot is 256 grains. Prices are geometric with integer rounding.
Only the residual at the chosen tick can debit either physical reserve.
This is a settlement specification. Lock completeness, clock authenticity
and the binding of private openings to consensus are external premises. -/

namespace PanZk.Pool.ConfidentialBondingLaunch

open PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared
open PanZk.Pool.FlowKeeperSettle (Market Border Clear grains)
open PanZk.Pool.FlowOrderAdmission (Ladder)
open PanZk.Pool.CompactDarkOrder
open PanZk.Zkvm.AutopoieticVenue (up le_up)

set_option autoImplicit false

structure ConfidentialCurveParams where
  virtualSol : Nat
  virtualTokens : Nat
  totalSupply : Nat
  maxCreatorBps : Nat
  minCliffEpochs : Nat
  graduationSolTarget : Nat
  solPos : 0 < virtualSol
  tokensPos : 0 < virtualTokens
  supplyPos : 0 < totalSupply
  bounded : maxCreatorBps ≤ 1000
  cliffPos : 0 < minCliffEpochs
  targetPos : 0 < graduationSolTarget

structure CurveReserveState where
  solReserve : Nat
  tokenReserve : Nat
  deriving DecidableEq

def launchAsset (home : Key) : Asset := subAsset home 0#64

structure CreatorNote where
  amount : Nat
  unlockEpoch : Nat

/-- The cliff application commits the epoch in the tag. Only the release
transition may replace that tag by the ordinary spend tag. -/
def CreatorNote.commit (n : CreatorNote) (home : Key) (tag : Key → Nat → List (BitVec 64))
    (owner salt : List (BitVec 64)) : Option (List (BitVec 64)) :=
  if n.amount < 2^64 ∧ n.unlockEpoch < 2^64 then
    some (Pool5Spend.note5Commit [launchAsset home, 0#64, 0#64, 0#64] (BitVec.ofNat 64 n.amount)
      owner (tag home n.unlockEpoch) salt)
  else none

def CreatorNote.release (n : CreatorNote) (epoch : Nat) : Option Nat :=
  if n.unlockEpoch ≤ epoch then some n.amount else none

def releaseGrant (epoch : Nat) : Option CreatorNote → Option (Nat × Option CreatorNote)
  | none => none
  | some n => (n.release epoch).map fun a => (a, none)

theorem creator_single_use {epoch paid : Nat} {before after : Option CreatorNote}
    (ok : releaseGrant epoch before = some (paid, after)) (later : Nat) :
    releaseGrant later after = none := by
  cases before with
  | none => simp [releaseGrant] at ok
  | some n =>
    cases result : n.release epoch with
    | none => simp [releaseGrant, result] at ok
    | some a =>
      rw [releaseGrant, result] at ok
      have eq : (a, (none : Option CreatorNote)) = (paid, after) := Option.some.inj ok
      rw [← (Prod.mk.inj eq).2] <;> rfl

structure Genesis where
  reserves : CurveReserveState
  notes : List CreatorNote

def initFairLaunch (p : ConfidentialCurveParams) (epoch alloc unlock : Nat) : Option Genesis :=
  if alloc * 10000 ≤ p.totalSupply * p.maxCreatorBps ∧
      (alloc = 0 ∨ epoch + p.minCliffEpochs ≤ unlock) then
    some ⟨⟨0, p.totalSupply - alloc⟩, if alloc = 0 then [] else [⟨alloc, unlock⟩]⟩
  else none

/-- Registration is essential. A hash-derived name alone says nothing
about a ledger's mint namespace. Quantify over *every* kernel action. -/
theorem fair_launch_supply_conservation_and_no_unvested_creator
    {p : ConfidentialCurveParams} {epoch alloc unlock : Nat} {g : Genesis}
    (ok : initFairLaunch p epoch alloc unlock = some g)
    {cfg : Config} {home : Key}
    (own : isHomeSubAsset cfg home (launchAsset home) = true)
    (apart : ∀ k, cfg.assetOf k ≠ launchAsset home) :
    g.reserves.solReserve = 0 ∧ g.reserves.tokenReserve = p.totalSupply - alloc ∧
    g.reserves.tokenReserve + (g.notes.map CreatorNote.amount).sum = p.totalSupply ∧
    alloc * 10000 ≤ p.totalSupply * p.maxCreatorBps ∧
    (∀ n ∈ g.notes, epoch + p.minCliffEpochs ≤ n.unlockEpoch ∧
      ∀ e, e < epoch + p.minCliffEpochs → n.release e = none) ∧
    (∀ k, isHomeSubAsset cfg k (launchAsset home) = true → k = home) ∧
    (∀ {P : Type} (be : Backend P) (acts : List (Action P)) (s s' : L2State),
      applyAll cfg be s acts = some s' → Unminted (launchAsset home) s.accounts →
      EntriesPortSolvent cfg s.accounts → Unminted (launchAsset home) s'.accounts) := by
  unfold initFairLaunch at ok
  split at ok
  · rename_i h
    obtain ⟨cap, cliff⟩ := h
    obtain rfl := Option.some.inj ok
    have bound := Nat.mul_le_mul_left p.totalSupply p.bounded
    have small : alloc ≤ p.totalSupply := by omega
    refine ⟨rfl, rfl, ?_, cap, ?_, fun _ hk => isHomeSubAsset_unique_home hk own, ?_⟩
    · by_cases z : alloc = 0
      · simp [z]
      · simp [z, Nat.sub_add_cancel small]
    · by_cases z : alloc = 0
      · simp [z]
      · have lo := cliff.resolve_left z
        intro n hn
        simp [z] at hn
        subst n
        refine ⟨lo, fun e he => ?_⟩
        exact ite_eq_right (Nat.not_le.mpr (Nat.lt_of_lt_of_le he lo))
    · intro P be acts s s' run u ps
      exact (applyAll_subAsset_inv apart acts run u ps).1
  · contradiction

def cash (p : ConfidentialCurveParams) (s : CurveReserveState) := p.virtualSol + s.solReserve
def stock (p : ConfidentialCurveParams) (s : CurveReserveState) := p.virtualTokens + s.tokenReserve
def product (p : ConfidentialCurveParams) (s : CurveReserveState) := cash p s * stock p s

def spotTick : Nat := 64

def grow (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => grow a n + up (grow a n) 64

def shrink (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => max 1 (shrink a n - up (shrink a n) 65)

def center (p : ConfidentialCurveParams) (s : CurveReserveState) := up (cash p s) (stock p s)

def price (p : ConfidentialCurveParams) (s : CurveReserveState) (t : Fin 128) : Nat :=
  if spotTick ≤ t.val then grow (center p s) (t.val - spotTick)
  else shrink (center p s) (spotTick - t.val)

/-- Each ceil error is strictly less than one unit. In particular the
upper recurrence is ceil(65a/64) and the lower one (before the penny
floor) is floor(64a/65). -/
theorem rounding_bound (a b : Nat) (pos : 0 < b) :
    a ≤ up a b * b ∧ up a b * b < a + b := by
  refine ⟨le_up pos, ?_⟩
  have h := Nat.div_mul_le_self (a + (b - 1)) b
  unfold up
  omega

private theorem grow_mono (a : Nat) {i j : Nat} (h : i ≤ j) : grow a i ≤ grow a j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [grow]; exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem shrink_pos (a : Nat) (ha : 0 < a) (i : Nat) : 0 < shrink a i := by
  cases i with
  | zero => exact ha
  | succ i => rw [shrink]; exact Nat.le_max_left _ _

private theorem shrink_mono (a : Nat) (ha : 0 < a) {i j : Nat} (h : i ≤ j) :
    shrink a j ≤ shrink a i := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [shrink]
    exact Nat.le_trans (Nat.max_le_of_le_of_le (shrink_pos a ha k) (Nat.sub_le _ _)) ih

theorem center_pos (p : ConfidentialCurveParams) (s : CurveReserveState) : 0 < center p s := by
  have hy : 0 < stock p s := Nat.lt_of_lt_of_le p.tokensPos (Nat.le_add_right _ _)
  have hx : 0 < cash p s := Nat.lt_of_lt_of_le p.solPos (Nat.le_add_right _ _)
  have h : cash p s ≤ center p s * stock p s := le_up hy
  by_cases hz : 0 < center p s
  · exact hz
  · rw [Nat.eq_zero_of_not_pos hz, Nat.zero_mul] at h
    omega

theorem price_pos (p : ConfidentialCurveParams) (s : CurveReserveState) (t : Fin 128) :
    0 < price p s t := by
  unfold price
  split
  · exact Nat.lt_of_lt_of_le (center_pos p s) (grow_mono _ (Nat.zero_le _))
  · exact shrink_pos _ (center_pos p s) _

theorem price_mono (p : ConfidentialCurveParams) (s : CurveReserveState)
    {i j : Fin 128} (h : i.val ≤ j.val) : price p s i ≤ price p s j := by
  unfold price
  split <;> split
  · exact grow_mono _ (by omega)
  · omega
  · exact Nat.le_trans (shrink_mono _ (center_pos p s) (Nat.zero_le _))
      (grow_mono _ (Nat.zero_le _))
  · exact shrink_mono _ (center_pos p s) (by omega)

/-- Natural capacities are computed before narrowing to ledger words. The
chosen Border must fit them. Hold back the final real atom for the LP. -/
structure CurveBorder where
  px : Nat
  into : Nat
  out : Nat
  deriving DecidableEq

def discretizeCurveBorder (p : ConfidentialCurveParams) (s : CurveReserveState)
    (t : Fin 128) : CurveBorder :=
  let a := price p s t
  if spotTick ≤ t.val then
    ⟨a, min (s.tokenReserve - 1) (stock p s - up (cash p s) a), 0⟩
  else
    ⟨a, 0, min (s.solReserve / a) (cash p s / a - stock p s)⟩

private theorem up_antitone (x : Nat) {a b : Nat} (pos : 0 < a) (ab : a ≤ b) :
    up x b ≤ up x a := by
  have lower := Nat.le_trans (le_up (a := x) pos) (Nat.mul_le_mul_left (up x a) ab)
  have upper := (rounding_bound x b (Nat.lt_of_lt_of_le pos ab)).2
  by_cases h : up x b ≤ up x a
  · exact h
  · have more := Nat.mul_le_mul_right b (show up x a + 1 ≤ up x b by omega)
    rw [Nat.add_mul, Nat.one_mul] at more
    omega

/-- Monotone supply and antitone demand, including both physical clamps. -/
theorem border_mono (p : ConfidentialCurveParams) (s : CurveReserveState)
    {i j : Fin 128} (h : i.val ≤ j.val) :
    (discretizeCurveBorder p s i).into ≤ (discretizeCurveBorder p s j).into ∧
    (discretizeCurveBorder p s j).out ≤ (discretizeCurveBorder p s i).out := by
  have ab := price_mono p s h
  have pos := price_pos p s i
  have a := up_antitone (cash p s) pos ab
  have b := Nat.div_le_div_left (a := cash p s) ab pos
  have c := Nat.div_le_div_left (a := s.solReserve) ab pos
  by_cases hi : spotTick ≤ i.val
  · have hj := Nat.le_trans hi h
    simp only [discretizeCurveBorder, ite_eq_left hi, ite_eq_left hj]
    omega
  · by_cases hj : spotTick ≤ j.val
    · simp [discretizeCurveBorder, hi, hj]
    · simp only [discretizeCurveBorder, ite_eq_right hi, ite_eq_right hj]
      omega

def purchase (s : CurveReserveState) (a q : Nat) : CurveReserveState :=
  ⟨s.solReserve + q * a, s.tokenReserve - q⟩

def sale (s : CurveReserveState) (a q : Nat) : CurveReserveState :=
  ⟨s.solReserve - q * a, s.tokenReserve + q⟩

/-- Cancel q from the exact product inequality before division. This is
the average execution price constraint, stronger than pricing at spot. -/
theorem ask_preserves (p : ConfidentialCurveParams) (s : CurveReserveState) (t : Fin 128)
    (side : spotTick ≤ t.val) (q : Nat) (cap : q ≤ (discretizeCurveBorder p s t).into) :
    q ≤ s.tokenReserve ∧ product p s ≤ product p (purchase s (price p s t) q) := by
  simp only [discretizeCurveBorder, ite_eq_left side, Nat.le_min] at cap
  have real : q ≤ s.tokenReserve := by omega
  refine ⟨real, ?_⟩
  by_cases z : q = 0
  · simp [z, purchase, product, cash, stock]
  have room : up (cash p s) (price p s t) ≤ stock p s - q := by omega
  have h := Nat.le_trans (le_up (a := cash p s) (price_pos p s t))
    (Nat.mul_le_mul_right (price p s t) room)
  have hs : stock p s = (stock p s - q) + q := by unfold stock; omega
  have hx : cash p (purchase s (price p s t) q) = cash p s + q * price p s t := by
    simp [purchase, cash, Nat.add_assoc]
  have hy : stock p (purchase s (price p s t) q) = stock p s - q := by
    simp only [purchase, stock]; omega
  unfold product
  rw [hx, hy, Nat.add_mul]
  calc
    cash p s * stock p s =
        cash p s * (stock p s - q) + cash p s * q := by
      rw [← Nat.mul_add, ← hs]
    _ ≤ cash p s * (stock p s - q) + (stock p s - q) * price p s t * q :=
      Nat.add_le_add_left (Nat.mul_le_mul_right q h) _
    _ = _ := by ac_rfl

theorem bid_preserves (p : ConfidentialCurveParams) (s : CurveReserveState) (t : Fin 128)
    (side : ¬ spotTick ≤ t.val) (q : Nat) (cap : q ≤ (discretizeCurveBorder p s t).out) :
    q * price p s t ≤ s.solReserve ∧
    (sale s (price p s t) q).solReserve ≤ s.solReserve ∧
    product p s ≤ product p (sale s (price p s t) q) := by
  simp only [discretizeCurveBorder, ite_eq_right side, Nat.le_min] at cap
  have real := (Nat.le_div_iff_mul_le (price_pos p s t)).mp cap.1
  refine ⟨real, Nat.sub_le _ _, ?_⟩
  by_cases z : q = 0
  · simp [z, sale, product, cash, stock]
  have room : stock p s + q ≤ cash p s / price p s t := by omega
  have enough := (Nat.le_div_iff_mul_le (price_pos p s t)).mp room
  have hx : cash p s = cash p (sale s (price p s t) q) + q * price p s t := by
    simp only [cash, sale]; omega
  have hy : stock p (sale s (price p s t) q) = stock p s + q := by
    simp [stock, sale, Nat.add_assoc]
  have pay : q * price p s t * (stock p s + q) ≤ cash p s * q := by
    rw [show q * price p s t * (stock p s + q) = (stock p s + q) * price p s t * q by ac_rfl]
    exact Nat.mul_le_mul_right q enough
  have eq := congrArg (fun x => x * (stock p s + q)) hx
  change cash p s * (stock p s + q) = (cash p (sale s (price p s t) q) + q * price p s t) * (stock p s + q) at eq
  rw [Nat.add_mul, Nat.mul_add (cash p s)] at eq
  unfold product
  rw [hy]
  omega

/-- The one-sided border contains the actual residual, never gross fills. -/
def move (s : CurveReserveState) (a : Nat) (d : Border) : CurveReserveState :=
  ⟨s.solReserve + d.into.toNat * a - d.out.toNat * a, s.tokenReserve + d.out.toNat - d.into.toNat⟩

structure Within (p : ConfidentialCurveParams) (s : CurveReserveState) (t : Fin 128)
    (d : Border) : Prop where
  asks : d.into.toNat ≤ (discretizeCurveBorder p s t).into
  bids : d.out.toNat ≤ (discretizeCurveBorder p s t).out

theorem move_sound {p : ConfidentialCurveParams} {s : CurveReserveState} {t : Fin 128}
    {d : Border} (h : Within p s t d) :
    product p s ≤ product p (move s (price p s t) d) ∧
    d.into.toNat ≤ s.tokenReserve ∧ d.out.toNat * price p s t ≤ s.solReserve := by
  by_cases side : spotTick ≤ t.val
  · have out := h.bids
    simp only [discretizeCurveBorder, ite_eq_left side, Nat.le_zero] at out
    have a := ask_preserves p s t side _ h.asks
    simpa [move, out, purchase, product, cash, stock] using And.intro a.2 a.1
  · have into := h.asks
    simp only [discretizeCurveBorder, ite_eq_right side, Nat.le_zero] at into
    have b := bid_preserves p s t side _ h.bids
    simpa [move, into, sale, product, cash, stock] using And.intro b.2.2 b.1

/-- k ratchets at every accepted step. A return to the same inventory
cannot have extracted a single lamport from the venue. -/
inductive Path (p : ConfidentialCurveParams) (s : CurveReserveState) : CurveReserveState → Prop
  | start : Path p s s
  | more {r : CurveReserveState} {t : Fin 128} {d : Border} :
      Path p s r → Within p r t d → Path p s (move r (price p r t) d)

theorem round_trip {p : ConfidentialCurveParams} {s r : CurveReserveState}
    (run : Path p s r) (back : r.tokenReserve = s.tokenReserve) : s.solReserve ≤ r.solReserve := by
  have mono : ∀ {z}, Path p s z → product p s ≤ product p z := by
    intro z walk
    induction walk with
    | start => exact Nat.le_refl _
    | more _ h ih => exact Nat.le_trans ih (move_sound h).1
  have k := mono run
  simp only [product, stock, back] at k
  have pos : 0 < p.virtualTokens + s.tokenReserve := Nat.lt_of_lt_of_le p.tokensPos (Nat.le_add_right _ _)
  have m := Nat.le_of_mul_le_mul_right k pos
  unfold cash at m
  omega

/-! Batch zero. A sealed set of buy openings is fixed before selection.
The only observations feeding the search are the 128 demand sums.
Capacity is in grains. Strictly higher bids must clear in full. -/
structure LaunchAuctionWindow where
  orders : List OrderTerms
  buyers : ∀ o ∈ orders, o.sell = false
  limits : ∀ o ∈ orders, o.limitTick.toNat < 128

def demand (w : LaunchAuctionWindow) (i : Nat) : Nat :=
  (w.orders.map fun o => if i ≤ o.limitTick.toNat then o.lots.toNat else 0).sum

structure AuctionQuote where
  tick : Fin 128
  px : Nat
  marginal : Nat
  filled : Nat

def distance (t : Fin 128) : Nat := t.val - spotTick + (spotTick - t.val)

def marginalShare (strict tied cap : Nat) : Nat :=
  if tied = 0 then grains else min grains ((cap - strict) / tied)

def candidate (p : ConfidentialCurveParams) (s : CurveReserveState) (d : Nat → Nat)
    (t : Fin 128) : Option AuctionQuote :=
  let strict := d (t.val + 1) * grains
  let tied := d t.val - d (t.val + 1)
  let cap := (discretizeCurveBorder p s t).into
  let k := marginalShare strict tied cap
  if strict ≤ cap ∧ price p s t < 2^64 ∧ strict + tied * k < 2^64 then
    some ⟨t, price p s t, k, strict + tied * k⟩ else none

def prefer : Option AuctionQuote → Option AuctionQuote → Option AuctionQuote
  | none, b => b
  | a, none => a
  | some a, some b =>
    if a.filled < b.filled ∨ (a.filled = b.filled ∧ distance b.tick < distance a.tick)
    then some b else some a

def auction (p : ConfidentialCurveParams) (s : CurveReserveState) (w : LaunchAuctionWindow) :=
  ((List.finRange 128).map (candidate p s (demand w))).foldl prefer none

def AuctionQuote.clear (q : AuctionQuote) : Clear :=
  ⟨BitVec.ofNat 64 q.tick.val, BitVec.ofNat 64 q.px, 1#64, BitVec.ofNat 64 q.marginal, 256#64⟩

private theorem chosen_from (a b : Option AuctionQuote) : prefer a b = a ∨ prefer a b = b := by
  cases a with
  | none => exact .inr rfl
  | some a =>
    cases b with
    | none => exact .inl rfl
    | some b =>
      simp only [prefer]
      split
      · exact .inr rfl
      · exact .inl rfl

private theorem winner_mem (xs : List (Option AuctionQuote)) (start : Option AuctionQuote)
    {q : AuctionQuote} (h : xs.foldl prefer start = some q) : start = some q ∨ some q ∈ xs := by
  induction xs generalizing start with
  | nil => exact .inl h
  | cons a xs ih =>
    rcases ih (prefer start a) h with win | later
    · rcases chosen_from start a with left | right
      · exact .inl (left.symm.trans win)
      · exact .inr (List.mem_cons.mpr (.inl (win.symm.trans right)))
    · exact .inr (List.mem_cons_of_mem _ later)

private theorem marginal_safe (strict tied cap : Nat) (ok : strict ≤ cap) :
    let k := if tied = 0 then grains else min grains ((cap - strict) / tied)
    strict + tied * k ≤ cap ∧ k ≤ grains := by
  intro k
  by_cases z : tied = 0
  · simp [k, z, ok]
  · have room := Nat.le_trans (Nat.mul_le_mul_right tied (Nat.min_le_right grains ((cap - strict) / tied)))
      (Nat.div_mul_le_self (cap - strict) tied)
    rw [Nat.mul_comm _ tied] at room
    simp only [k, ite_eq_right z]
    exact ⟨by omega, Nat.min_le_left _ _⟩

structure AuctionSound (p : ConfidentialCurveParams) (s : CurveReserveState)
    (w : LaunchAuctionWindow) (q : AuctionQuote) : Prop where
  quoted : q.px = price p s q.tick
  priceFits : q.px < 2^64
  fillFits : q.filled < 2^64
  capacity : q.filled ≤ (discretizeCurveBorder p s q.tick).into
  marginal : q.marginal ≤ grains
  volume : q.filled = demand w (q.tick.val + 1) * grains +
    (demand w q.tick.val - demand w (q.tick.val + 1)) * q.marginal

theorem auction_sound {p : ConfidentialCurveParams} {s : CurveReserveState}
    {w : LaunchAuctionWindow} {q : AuctionQuote} (won : auction p s w = some q) :
    AuctionSound p s w q := by
  have mem := winner_mem ((List.finRange 128).map (candidate p s (demand w))) none won
  obtain ⟨t, _, pick⟩ := List.mem_map.mp (mem.resolve_left (by simp))
  dsimp only [candidate] at pick
  split at pick
  · rename_i valid
    obtain rfl := Option.some.inj pick
    have bound := marginal_safe (demand w (t.val + 1) * grains)
      (demand w t.val - demand w (t.val + 1)) (discretizeCurveBorder p s t).into valid.1
    exact ⟨rfl, valid.2.1, valid.2.2, bound.1, bound.2, rfl⟩
  · cases pick

def AuctionQuote.border (q : AuctionQuote) : Border := ⟨BitVec.ofNat 64 q.filled, 0#64⟩

theorem auction_settles {p : ConfidentialCurveParams} {s : CurveReserveState}
    {w : LaunchAuctionWindow} {q : AuctionQuote} (won : auction p s w = some q) :
    demand w (q.tick.val + 1) * grains ≤ q.filled ∧
    q.border.into.toNat = q.filled ∧ q.clear.price.toNat = price p s q.tick ∧
    Within p s q.tick q.border ∧
    product p s ≤ product p (move s q.clear.price.toNat q.border) := by
  have ok := auction_sound won
  have exactFill : q.border.into.toNat = q.filled := Nat.mod_eq_of_lt ok.fillFits
  have exactPrice : q.clear.price.toNat = q.px := Nat.mod_eq_of_lt ok.priceFits
  have quote := exactPrice.trans ok.quoted
  have cap : Within p s q.tick q.border :=
    ⟨Nat.le_trans (Nat.le_of_eq exactFill) ok.capacity, Nat.zero_le _⟩
  refine ⟨?_, exactFill, quote, cap, ?_⟩
  · rw [ok.volume]; exact Nat.le_add_right _ _
  · rw [quote]; exact (move_sound cap).1

private theorem perm_sum {l r : List Nat} (perm : l.Perm r) : l.sum = r.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

/-- Equality of the entire chosen quote includes its marginal ration.
Every buyer's actual compact spending is linear in filled grains at that
price. No assumption that the same tick was selected is needed. -/
theorem genesis_batch_uniform_price_no_snipe
    (p : ConfidentialCurveParams) (s : CurveReserveState) {a b : LaunchAuctionWindow}
    (perm : a.orders.Perm b.orders) {q : AuctionQuote} (won : auction p s a = some q) :
    auction p s b = some q ∧ q.clear.tick.toNat = q.tick.val ∧
    ∀ o ∈ b.orders, o.spent q.clear .active = o.fillGrains q.clear .active * q.px ∧
      o.got q.clear .active = o.fillGrains q.clear .active := by
  have same : demand a = demand b := by
    funext i
    exact perm_sum (perm.map (fun o => if i ≤ o.limitTick.toNat then o.lots.toNat else 0))
  refine ⟨?_, ?_, ?_⟩
  · unfold auction at won ⊢
    rw [← same]
    exact won
  · have h : q.tick.val < 2^64 := by have := q.tick.isLt; omega
    exact Nat.mod_eq_of_lt h
  · intro o ho
    have hp : q.clear.price.toNat = q.px := Nat.mod_eq_of_lt (auction_sound won).priceFits
    have hs : q.clear.size.toNat = 1 := rfl
    simp [OrderTerms.spent, OrderTerms.got, b.buyers o ho, hp, hs]

/-! The affine compact ladder is projected to a single tick at settlement.
For buy admission use the limit tick's own price. Below-limit refunds
have no funding obligation on the clearing projection. -/

def projection (c : Clear) : Ladder :=
  ⟨c.price, 0#64, 1#64, BitVec.ofNat 64 maxOrderLots⟩

/-- This statement is about the reserve observer. Slot count, traffic
and cleartext witnesses are outside this observation. -/
theorem dark_cow_netting_hides_balanced_gross_flow_and_preserves_curve_k
    {p : ConfidentialCurveParams} {s : CurveReserveState} {t : Fin 128}
    {m : Market} {c : Clear} {d : Border} {fee buys sells : Nat} {es : List BatchEntry}
    (ok : BatchConservation m (projection c) c d fee buys sells es)
    (tick : c.tick.toNat = t.val) (px : c.price.toNat = price p s t)
    (cap : Within p s t d) :
    let r := move s c.price.toNat d
    (buys = sells → r = s) ∧ product p s ≤ product p r ∧
    totalMoneyOut es + r.solReserve = totalMoneyIn es + s.solReserve ∧
    totalGoodsOut es + r.tokenReserve = totalGoodsIn es + s.tokenReserve ∧
    totalFeeCharged es + totalFeeRefund es = totalFeeDeposit es ∧
    (es.flatMap fun e => [e.outMoneyCm, e.outGoodsCm]).length = 2 * es.length ∧
    c.tick.toNat = t.val := by
  intro r
  obtain ⟨money, goods, fees, _, _⟩ := compact_dark_batch_conserves_value ok
  have size : c.size.toNat = 1 := by rw [ok.priced.sizeEq] <;> rfl
  simp only [size, Nat.mul_one] at goods
  obtain ⟨k, tok, sol⟩ := move_sound cap
  rw [← px] at k sol
  refine ⟨?_, k, ?_, ?_, fees, (compact_dark_uniform_two_note_shape ok).2, tick⟩
  · intro eq
    have even := ok.borderEven
    have canon : d.into.toNat = 0 ∨ d.out.toNat = 0 := by
      rcases ok.canonicalBorder with h | h
      · left; rw [h] <;> rfl
      · right; rw [h] <;> rfl
    have i : d.into.toNat = 0 := by omega
    have o : d.out.toNat = 0 := by omega
    simp [r, move, i, o]
  · simp only [r, move]; omega
  · simp only [r, move]; omega

/-- Passive slices use their own comparison index for a common pro-rata
ration. Compact entry accounting composes across such projections provided
all use the same price and size. -/
def projectedBuys (atOrder : BatchEntry → Clear) (es : List BatchEntry) :=
  (es.map fun e => e.terms.buyGrains (atOrder e) e.status).sum

def projectedSells (atOrder : BatchEntry → Clear) (es : List BatchEntry) :=
  (es.map fun e => e.terms.sellGrains (atOrder e) e.status).sum

theorem projected_conservation (m : Market) (atOrder : BatchEntry → Clear) (a : Nat)
    (es : List BatchEntry)
    (ok : ∀ e ∈ es, EntryValid m (projection (atOrder e)) (atOrder e) 0 e ∧
      (atOrder e).price.toNat = a ∧ (atOrder e).size.toNat = 1) :
    totalMoneyOut es + projectedBuys atOrder es * a =
      totalMoneyIn es + projectedSells atOrder es * a ∧
    totalGoodsOut es + projectedSells atOrder es =
      totalGoodsIn es + projectedBuys atOrder es := by
  induction es with
  | nil =>
    simp [totalMoneyOut, totalMoneyIn, totalGoodsOut, totalGoodsIn, projectedBuys, projectedSells]
  | cons e es ih =>
    have rest := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    obtain ⟨entry, hp, hs⟩ := ok e List.mem_cons_self
    have bal := OrderTerms.balance entry.fillValid.spentLe
    rw [← entry.fillValid.moneyEq, ← entry.fillValid.goodsEq, hp, hs] at bal
    simp only [Nat.mul_one] at bal
    simp only [totalMoneyOut, totalMoneyIn, totalGoodsOut, totalGoodsIn,
      projectedBuys, projectedSells, List.map_cons, List.sum_cons, Nat.add_mul] at rest ⊢
    omega

/-- After crossing active orders, all eligible passive lots get the same
grain share. No passive order can receive more than active excess. -/
def passiveShare (crowd minimum excess lots : Nat) : Nat :=
  if minimum ≤ crowd then min grains (excess / lots) else 0

theorem passive_only_against_excess (crowd minimum buys sells lots : Nat) :
    passiveShare crowd minimum (buys - sells) lots * lots ≤ buys - sells ∧
    (crowd < minimum → passiveShare crowd minimum (buys - sells) lots = 0) ∧
    (buys ≤ sells → passiveShare crowd minimum (buys - sells) lots = 0) := by
  unfold passiveShare
  split
  · rename_i h
    refine ⟨Nat.le_trans (Nat.mul_le_mul_right lots (Nat.min_le_right _ _))
      (Nat.div_mul_le_self _ _), fun hc => False.elim (by omega), ?_⟩
    intro he
    simp [Nat.sub_eq_zero_of_le he]
  · simp

open PanZk.Pool.FlowZeroLeakRss in
/-- Two ideal RSS viewers see no changed component for an equal shift
of both sides. This does not assert transcript privacy of a Rust host. -/
theorem balanced_rss_view {R : Type} [Dsig.Piop.LawfulCommRing R]
    (c : Fin 10) (δ : R) (x y : Fin 10 → R) (h : Fin 5) (hh : holds h c = true)
    (equal : rssSum x = rssSum y) :
    rssSum (shiftRss c δ x) = rssSum (shiftRss c δ y) ∧
    ∀ i, coalitionSees c i = true → (shiftRss c δ x i, shiftRss c δ y i) = (x i, y i) := by
  have a := degree1_mask_coalition_bijection c δ x h hh
  have b := degree1_mask_coalition_bijection c δ y h hh
  constructor
  · rw [a.2.2.1, b.2.2.1, equal]
  · intro i seen
    rw [a.2.2.2.1 i seen, b.2.2.2.1 i seen]

/-! Graduation owns the entire opening cohort. There is no liquid share
left over and no virtual reserve in the opening. Use the same joinWith as
the initial .lock in AutopoieticVenue.Venue.act. -/

def emptyVault : AutopoieticVenue.ShieldedLpVault := { reserves := [0, 0] }

def floorDepth (s : CurveReserveState) := min s.solReserve s.tokenReserve

def lockedVault (s : CurveReserveState) (epoch : Nat) : AutopoieticVenue.ShieldedLpVault :=
  emptyVault.joinWith epoch (floorDepth s) [s.tokenReserve, s.solReserve]

inductive Phase where
  | curve (s : CurveReserveState)
  | pool (home : Key) (vault : AutopoieticVenue.ShieldedLpVault) (locked : Nat)

def finish (p : ConfidentialCurveParams) (home : Key) (s : CurveReserveState) (epoch : Nat) : Phase :=
  if p.graduationSolTarget ≤ s.solReserve then .pool home (lockedVault s epoch) (floorDepth s)
  else .curve s

theorem graduation_transition_conserves_reserves
    (p : ConfidentialCurveParams) (home : Key) (s : CurveReserveState) (epoch : Nat)
    (met : p.graduationSolTarget ≤ s.solReserve) (real : 0 < s.tokenReserve) :
    finish p home s epoch = .pool home (lockedVault s epoch) (floorDepth s) ∧
    (lockedVault s epoch).reserves = [s.tokenReserve, s.solReserve] ∧
    (lockedVault s epoch).depth = floorDepth s ∧ 0 < floorDepth s ∧
    AutopoieticVenue.Funded (lockedVault s epoch) := by
  have base : AutopoieticVenue.Funded emptyVault := by
    constructor <;> simp [emptyVault, AutopoieticVenue.owed]
  refine ⟨ite_eq_left met, ?_, ?_, ?_, base.joinWith _ _ _⟩
  · simp [lockedVault, emptyVault, AutopoieticVenue.ShieldedLpVault.joinWith]
  · rw [lockedVault, AutopoieticVenue.join_depth]
    exact Nat.zero_add (floorDepth s)
  · exact Nat.le_min.mpr ⟨Nat.lt_of_lt_of_le p.targetPos met, real⟩

open PanZk.Zkvm.AutopoieticVenue in
/-- The opening is actually admitted by the generic .lock rule whenever
the venue's terms permit this pair. The last three postings are its two
zero buy-ins and the LP liability absorbed by the launch floor. -/
theorem graduation_lock {P E : Type} (T : Terms P E) (v : Venue) (slot : Nat)
    (p : ConfidentialCurveParams) (s : CurveReserveState)
    (met : p.graduationSolTarget ≤ s.solReserve) (real : 0 < s.tokenReserve)
    (empty : v.vault = emptyVault)
    (admits : T.opens (floorDepth s) [s.tokenReserve, s.solReserve] = true) :
    ∃ v', v.act T slot (.lock (floorDepth s) [s.tokenReserve, s.solReserve]) =
        some (v', column T.assets [s.tokenReserve, s.solReserve] ++
          [(T.quote, 0), (T.reward, 0), (T.share v.epoch, -(floorDepth s : Int))]) ∧
      v'.vault = lockedVault s v.epoch := by
  have positive : 0 < floorDepth s :=
    Nat.le_min.mpr ⟨Nat.lt_of_lt_of_le p.targetPos met, real⟩
  have depth : v.vault.depth = 0 := by rw [empty] <;> rfl
  have pay : v.payIn (floorDepth s) [s.tokenReserve, s.solReserve] = [s.tokenReserve, s.solReserve] :=
    ite_eq_left depth
  have free : buyIn 0 0 (floorDepth s) = 0 := by
    unfold buyIn up
    rw [Nat.sub_self, Nat.mul_zero, q62_eq]
  have startFee : buyIn v.vault.cumFee (v.vault.cohort v.epoch).feeStart (floorDepth s) = 0 := by
    rw [empty] <;> exact free
  have startInc : buyIn v.vault.cumInc (v.vault.cohort v.epoch).incStart (floorDepth s) = 0 := by
    rw [empty] <;> exact free
  have len : [s.tokenReserve, s.solReserve].length = v.vault.reserves.length := by rw [empty] <;> rfl
  have allowed : floorDepth s ≠ 0 ∧ [s.tokenReserve, s.solReserve].length = v.vault.reserves.length ∧
      (v.vault.depth = 0 → T.opens (floorDepth s) [s.tokenReserve, s.solReserve] = true) := by
    exact ⟨by omega, len, fun _ => admits⟩
  simp only [Venue.act, pay, startFee, startInc, ite_eq_left allowed]
  refine ⟨_, rfl, ?_⟩
  change v.vault.joinWith v.epoch (floorDepth s) [s.tokenReserve, s.solReserve] = _
  rw [empty] <;> rfl

/-- A successful trade under the venue's own swap rule preserves the floor. -/
theorem trade_preserves_floor {P E : Type} {T : AutopoieticVenue.Terms P E}
    {v v' : AutopoieticVenue.Venue} {slot fee : Nat} {next : List Nat} {m : Balances}
    (ok : v.act T slot (.trade next fee) = some (v', m)) :
    v'.vault.cohorts = v.vault.cohorts ∧ v'.vault.depth = v.vault.depth := by
  simp only [AutopoieticVenue.Venue.act] at ok
  split at ok
  · have he := (Prod.mk.inj (Option.some.inj ok)).1
    rw [← he]
    exact ⟨rfl, rfl⟩
  · contradiction

namespace Vectors

def params : ConfidentialCurveParams :=
  ⟨600000, 1000, 10000, 1000, 3, 100000, by decide, by decide, by decide, by decide, by decide, by decide⟩

def state : CurveReserveState := ⟨40000, 9000⟩

def kat (f : CurveBorder → Nat) : Nat :=
  ((List.finRange 128).map fun t => (t.val + 1) * f (discretizeCurveBorder params state t)).sum

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem border_schedule_kat :
    kat CurveBorder.px = 968831 ∧ kat CurveBorder.into = 30458969 ∧ kat CurveBorder.out = 2687259 ∧
    discretizeCurveBorder params state 63 = ⟨63, 0, 158⟩ ∧
    discretizeCurveBorder params state 64 = ⟨64, 0, 0⟩ ∧
    discretizeCurveBorder params state 65 = ⟨65, 153, 0⟩ := by kernel_decide

#tooth creator_cliff_bypass :
    (∀ g, initFairLaunch params 10 1000 12 ≠ some g) ∧
    (CreatorNote.mk 1000 13).release 12 = none := by
  constructor
  · intro g
    have h : initFairLaunch params 10 1000 12 = none := by kernel_decide
    simp [h]
  · kernel_decide

/-- Sequentially repricing two lots gives the first arrival a cheaper
lot. Both lots fit at tick 67 when cleared together. -/
#tooth sequential_snipe :
    let first := price params state 66
    let second := price params (purchase state first 256) 65
    let uniform := price params state 67
    first = 67 ∧ second = 70 ∧ uniform = 69 ∧
    first < uniform ∧ uniform < second ∧
    256 ≤ (discretizeCurveBorder params state 66).into ∧
    256 ≤ (discretizeCurveBorder params (purchase state first 256) 65).into ∧
    512 ≤ (discretizeCurveBorder params state 67).into := by kernel_decide

#tooth underpriced_border :
    let a := price params state 64
    (discretizeCurveBorder params state 64).into = 0 ∧
    product params (purchase state a 1) < product params state := by kernel_decide

end Vectors

#assert_std_axioms creator_single_use auction_sound auction_settles graduation_lock
  fair_launch_supply_conservation_and_no_unvested_creator rounding_bound
  center_pos price_pos price_mono border_mono ask_preserves bid_preserves move_sound round_trip
  genesis_batch_uniform_price_no_snipe dark_cow_netting_hides_balanced_gross_flow_and_preserves_curve_k
  projected_conservation passive_only_against_excess balanced_rss_view graduation_transition_conserves_reserves trade_preserves_floor
  Vectors.border_schedule_kat Vectors.creator_cliff_bypass Vectors.sequential_snipe Vectors.underpriced_border

end PanZk.Pool.ConfidentialBondingLaunch

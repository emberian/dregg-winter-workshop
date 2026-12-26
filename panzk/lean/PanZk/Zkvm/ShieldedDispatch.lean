-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.KernelDecide
import PanZk.Pool.NoteLedger
import PanZk.Zkvm.DispatchCircuit
import PanZk.Zkvm.CredentialGate

/-!
# Providers that meet a demand together, each telling nobody its plant

The account `solana_squared::shielded_dispatch`. A cell asks for energy, or for hours of machines, on `B` buses over `T` periods; its shape and how many of
how many custodians clear it are in its key. Providers come in by a credential, each with one plant whose steps and costs are behind a seal. The cell is cleared
by prices, a proof of each provider (`planCircuit`), and of each piece of the providers' values a proof of any one custodian who holds it (`sumCircuit`).

* `accepted_dispatch`: what the receiver takes is a dispatch (`Dispatched`), of plants that are those sealed, and the ledger adds each provider’s checked note
  at the price of its plan. A discrepancy exhibits a piece seal or note commitment with conflicting openings.
* `any_t_custodians_clear`: any `t` working custodians suffice with checked plans and totals meeting demand and tolerance.
* `escrow_is_credits`, `cell_has_an_exit`: the cell holds just what it owes, whoever took what before; at its deadline an ask that was not
  answered goes back.
* `one_plant_a_credential`, `no_more_plants_than_enrolled`: a credential has one plant in a cell.

What custodians and everybody else see is in `DispatchShares`.
-/

namespace PanZk.Zkvm.SolanaSquared.ShieldedDispatch

open PanZk.Bushel.UnimodularClearing (sumGoods sumGoods_congr sumGoods_add sumGoods_zero sumGoods_mul_left sumGoods_nonneg sumGoods_le)
open PanZk.Pool.Pool5Spend (note5Commit note5Words pkPrf5 ownerRoot5 pool5Root pool5Depth)
open PanZk.Pool.NoteLedger (Note Notes leavesOf total total_append)

set_option autoImplicit false

/-! ## What the receiver has checked -/

/-- What a clearing is of: the key's part, and the prices. -/
structure Ask where
  shape : Shape
  epoch : List Word
  demand : Nat → Nat → Nat
  price : List Word
  /-- How far from the least cost the dispatch may be. -/
  epsilon : Nat
  asset : List Word

structure Ask.WF (a : Ask) : Prop where
  some_ : 0 < a.shape.T
  short : a.shape.T ≤ 64
  epoch2 : a.epoch.length = 2
  demand12 : ∀ t < a.shape.T, ∀ b < a.shape.B, a.demand t b < 4096
  prices : a.price.length = a.shape.T * a.shape.B
  asset4 : a.asset.length = 4

def Ask.prices (a : Ask) : Nat → Nat → Nat := priceOf a.shape a.price

/-- The epoch, and a provider's place. -/
def Ask.head (a : Ask) (i : Nat) : List Word := a.epoch ++ [BitVec.ofNat 64 i]

/-- The digests of piece `a`, of a provider's. -/
def ofPiece (C : Nat) (digests : List Word) (a : Nat) : List Word := (List.range (7 * C)).map fun j => digests.getD (7 * (a * C) + j) 0#64

theorem ofPiece_at (C : Nat) (digests : List Word) (a : Nat) {c : Nat} (hc : c < C) : digestAt (ofPiece C digests a) c = digestAt digests (a * C + c) :=
  List.map_congr_left fun j hj => by
    have := List.mem_range.1 hj
    have lt : 7 * c + j < 7 * C := by omega
    simp only [ofPiece, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt, Option.map_some, Option.getD_some]
    congr 2; omega

/-- What a provider sends: its note's commitment, and the digests of its pieces. -/
structure Sent where
  cm : List Word
  pieces : List Word

/-- What a custodian answers for piece `a`: the sum, for which its proof holds. `m` is how many providers its circuit has room for. -/
def Takes (a : Ask) (n m : Nat) (sent : Nat → Sent) (p : Nat) (total : List Word) : Prop :=
  ∃ w, (sumCircuit a.shape.seals m).Sat (sumPub a.shape.seals m (fun i => decide (i < n))
    (fun i => if i < n then ofPiece a.shape.seals (sent i).pieces p else List.replicate (7 * a.shape.seals) 0#64) total) w

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl

/-- The last eleven words per seal in a provider's view are the accumulator
at the start of the next view. The layouts overlap there. -/
def providerView (C : Nat) (rows : Nat → Nat → Word) (i k : Nat) : Word :=
  if k < stride C then rows i k else if k < stride C + 11 * C then rows (i + 1) (k - stride C) else 0#64

/-- Check the local gates on one provider's words and the next accumulator. -/
def providerChecks (C : Nat) (rows : Nat → Nat → Word) (i : Nat) : Bool :=
  let w := providerView C rows i
  (sumRun C (stride C)).rowsRev.all fun r => decide ((r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w = 0#64)

/-- Construct a single sum trace from independently checked provider rows.
Only the public masks and digests are supplied. The result is read from the
last accumulator, which the last provider's addition gates also read. -/
theorem takes_of_provider_rows (a : Ask) (n m : Nat) (sent : Nat → Sent) (p : Nat)
    (rows : Nat → Nat → Word)
    (start : ∀ k < 11 * a.shape.seals, rows 0 k = 0#64)
    (pub : ∀ i < m, ((sumWords a.shape.seals).used.idx :: (sumWords a.shape.seals).digests.indices).map (rows i) =
      ones (decide (i < n)) :: (if i < n then ofPiece a.shape.seals (sent i).pieces p else List.replicate (7 * a.shape.seals) 0#64))
    (checks : ∀ i < m, providerChecks a.shape.seals rows i = true) :
    Takes a n m sent p ((List.range (11 * a.shape.seals)).map (rows m)) := by
  let C := a.shape.seals
  let w (x : Nat) := rows (x / stride C) (x % stride C)
  have above := stride_above C
  have get : ∀ i k, k < stride C → w (k + i * stride C) = rows i k := by
    intro i k hk
    unfold w
    rw [Nat.add_comm, Nat.mul_comm i, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  have view : ∀ i, (sumBlock C m).view i w = providerView C rows i := by
    intro i
    funext k
    by_cases hk : k < stride C + 11 * C
    · simp only [UniformRowBlock.view, sumBlock, List.getElem?_map, List.getElem?_range hk, Option.map_some, BlockRef.value]
      unfold providerView
      split
      · exact get i k (by omega)
      · rw [show k + i * stride C = k - stride C + (i + 1) * stride C by rw [Nat.add_mul, Nat.one_mul]; omega]
        exact get _ _ (by omega)
    · simp [UniformRowBlock.view, sumBlock, providerView, hk, show ¬ k < stride C by omega]
  refine ⟨w, (sat_iff_blocks _ _ _).2 ⟨?_, ?_, by simp [sumCircuit], by simp [sumCircuit], by simp [sumCircuit]⟩⟩
  · change sumPub C m _ _ _ = (sumCircuit C m).pubIoWords.map w
    simp only [sumPub, sumCircuit, List.map_append, List.map_flatMap, List.map_map, Function.comp_def]
    congr 1
    · have eq : (List.range (11 * C)).map w = (List.range (11 * C)).map (fun _ => 0#64) := by
        apply List.map_congr_left
        intro k hk
        have h := List.mem_range.1 hk
        simpa using (get 0 k (by omega)).trans (start k h)
      rw [eq, List.map_const', List.length_range]
    · congr 1
      · rw [List.flatMap_def, List.flatMap_def]
        apply congrArg List.flatten
        apply List.map_congr_left
        intro i hi
        rw [← pub i (List.mem_range.1 hi)]
        exact List.map_congr_left fun k hk => (get i k (sumWords_below C k hk)).symm
      · apply List.map_congr_left
        intro k hk
        have h := List.mem_range.1 hk
        rw [Nat.add_comm]
        exact (get m k (by omega)).symm
  · intro b hb
    obtain rfl := List.mem_singleton.1 (show b ∈ [sumBlock C m] from hb)
    intro i hi
    refine ⟨?_, by simp [sumBlock]⟩
    rw [view]
    intro r hr
    unfold SlabAndRow.Sat
    exact of_decide_eq_true (List.all_eq_true.1 (checks i hi) r (List.mem_reverse.1 hr))

namespace ProviderExample

open Dsig.Compiler.SlabKeccak (keccakRoundBV rc12)

/-- One unit in the first of eleven slots, four zero salt words. The first
word is DWPIECE1, followed by the message, domain byte and final pad bit. -/
private def state : Nat → List Word
  | 0 => [0x3145434549505744#64, 1#64] ++ List.replicate 14 0#64 ++ [0x800000000000001A#64] ++ List.replicate 8 0#64
  | k + 1 => (List.range 25).map (keccakRoundBV (rc12 k) (fun j => (state k).getD j 0#64))

private def sealWord (k : Nat) : Word :=
  if k < 325 then (state (k / 25)).getD (k % 25) 0#64 else (state 12).getD 6 0#64 &&& 0xFFFF#64

private def digest (j : Nat) : Word := sealWord (if j < 6 then 300 + j else 325)

private def row (i k : Nat) : Word :=
  if k = 0 then BitVec.ofNat 64 i
  else if k = 11 then BitVec.allOnes 64
  else if 12 ≤ k ∧ k < 19 then digest (k - 12)
  else if k = 19 then 1#64
  else if 34 ≤ k ∧ k < 360 then sealWord (k - 34)
  else if k = 360 ∧ i % 2 = 1 then BitVec.ofNat 64 i
  else if k = 361 then BitVec.ofNat 64 (i + 1)
  else 0#64

private def ask : Ask := ⟨⟨3, 2⟩, [0#64, 0#64], fun _ _ => 0, List.replicate 6 0#64, 0, List.replicate 4 0#64⟩
private def sent : Nat → Sent := fun _ => ⟨List.replicate 4 0#64, (List.range 7).map digest⟩

set_option maxHeartbeats 2000000 in
private theorem gates : ∀ i < 4, providerChecks 1 row i = true := by kernel_decide

/-- Four active providers, including nonzero carries. The total is four.
This is the one-seal, four-provider circuit in the emitted table. -/
#tooth tooth_active_sum :
    ∃ (a : Ask) (sent : Nat → Sent) (total : List Word), a.WF ∧ (a.shape.seals, 4) ∈ sumShapes ∧ Takes a 4 4 sent 0 total ∧ total.head? = some 4#64 := by
  refine ⟨ask, sent, _, ⟨by decide, by decide, rfl, fun _ _ _ _ => by show 0 < 4096; decide, rfl, rfl⟩, by decide,
    takes_of_provider_rows ask 4 4 sent 0 row ?_ ?_ gates, rfl⟩
  · kernel_decide
  · kernel_decide

end ProviderExample

/-- Plan proofs submitted before the custodians answer. -/
structure Offered (a : Ask) (P n m : Nat) (plants : Nat → List Word) where
  ask : a.WF
  few : n ≤ most
  room : n ≤ m
  sent : Nat → Sent
  lens : ∀ i < n, (plants i).length = 7 ∧ (sent i).cm.length = 4
  trace : Nat → Nat → Word
  plans : ∀ i < n, (planCircuit a.shape P).Sat (a.head i ++ (a.price ++ (plants i ++ (a.asset ++ ((sent i).cm ++ (sent i).pieces))))) (trace i)

/-- The providers submit proofs independently. Only their own trace is needed
for each plan, and the receiver can collect those traces into an offer. -/
noncomputable def Offered.fromPlans {a : Ask} {P n m : Nat} {plants : Nat → List Word}
    (wf : a.WF) (few : n ≤ most) (room : n ≤ m) (sent : Nat → Sent)
    (lens : ∀ i < n, (plants i).length = 7 ∧ (sent i).cm.length = 4)
    (plans : ∀ i < n, ∃ w, (planCircuit a.shape P).Sat
      (a.head i ++ (a.price ++ (plants i ++ (a.asset ++ ((sent i).cm ++ (sent i).pieces))))) w) :
    Offered a P n m plants :=
  ⟨wf, few, room, sent, lens,
    fun i => if hi : i < n then Classical.choose (plans i hi) else fun _ => 0#64,
    fun i hi => by rw [dite_eq_left hi]; exact Classical.choose_spec (plans i hi)⟩

/-- A clearing requires the plan proofs, a sum proof for each piece, and both aggregate checks. -/
structure Accepted (a : Ask) (P n m : Nat) (plants : Nat → List Word) extends Offered a P n m plants where
  total : Nat → List Word
  sums : ∀ p < P, Takes a n m sent p (total p)
  /-- The sums of the pieces add up to the demand. -/
  served : ∀ t < a.shape.T, ∀ g < a.shape.groups,
    sumW P (fun p => (total p).getD (t * a.shape.groups + g) 0#64) = BitVec.ofNat 64 (wanted a.shape a.demand t g)
  /-- And to no more than `epsilon`. -/
  near : (sumW P fun p => (total p).getD (a.shape.T * a.shape.groups) 0#64).toNat ≤ a.epsilon

section
variable {a : Ask} {P n m : Nat} {plants : Nat → List Word}

/-- What provider `i`'s proof has. -/
noncomputable def Offered.cert (A : Offered a P n m plants) (i : Nat) (hi : i < n) :
    Plan a.shape P (a.head i) a.price (plants i) a.asset (A.sent i).cm (A.sent i).pieces :=
  Classical.choice (planCircuit_sound A.ask.some_ A.ask.short (by simp [Ask.head, A.ask.epoch2]) A.ask.prices (A.lens i hi).1 A.ask.asset4 (A.lens i hi).2 (A.plans i hi))

noncomputable def Accepted.has (A : Accepted a P n m plants) (i : Nat) (hi : i < n) :
    Plan a.shape P (a.head i) a.price (plants i) a.asset (A.sent i).cm (A.sent i).pieces :=
  A.toOffered.cert i hi

theorem Accepted.opened (A : Accepted a P n m plants) {p : Nat} (hp : p < P) : ∃ (r : Nat → Nat → Word) (salts : Nat → Nat → List Word),
    (∀ i < m, SumAt a.shape.seals (decide (i < n)) (if i < n then ofPiece a.shape.seals (A.sent i).pieces p else List.replicate (7 * a.shape.seals) 0#64) (r i) (salts i)) ∧
      ∀ k < 11 * a.shape.seals, (A.total p).getD k 0#64 = sumW m fun i => r i k :=
  sumCircuit_sound (fun i _ => by split <;> simp [ofPiece]) (Classical.choose_spec (A.sums p hp))

/-- What the proof for piece `p` has of provider `i`'s, and the salts. -/
noncomputable def Accepted.piece (A : Accepted a P n m plants) (p : Nat) (hp : p < P) : Nat → Nat → Word := Classical.choose (A.opened hp)
noncomputable def Accepted.salt (A : Accepted a P n m plants) (p : Nat) (hp : p < P) : Nat → Nat → List Word := Classical.choose (Classical.choose_spec (A.opened hp))

/-- **Where the seal would have failed**: at a piece of which the provider's proof has one opening and the custodian's another, of one digest. -/
def Accepted.PiecesBreak (A : Accepted a P n m plants) : Prop :=
  ∃ (i : Nat) (hi : i < n) (p : Nat) (hp : p < P) (c : Nat), c < a.shape.seals ∧ (∃ j < 11, (A.has i hi).r p (11 * c + j) ≠ A.piece p hp i (11 * c + j)) ∧
    pieceSeal ((A.has i hi).r p) c ((A.has i hi).salts p c) = pieceSeal (A.piece p hp i) c (A.salt p hp i c)

/-- The plant and the plan of provider `i`. -/
noncomputable def Accepted.plant (A : Accepted a P n m plants) (i : Nat) : Plant := if hi : i < n then (A.has i hi).v else ⟨0, 0, 0#64, 0#64, 0#64, 0#64⟩
noncomputable def Accepted.plan (A : Accepted a P n m plants) (i : Nat) : Nat → Nat := if hi : i < n then (A.has i hi).q else fun _ => 0

theorem sumW_first {f : Nat → Word} {n : Nat} : ∀ {m : Nat}, n ≤ m → (∀ i < m, n ≤ i → f i = 0#64) → sumW m f = sumW n f
  | 0, h, _ => by obtain rfl : n = 0 := by omega
                  rfl
  | m + 1, h, z => by
    by_cases e : n = m + 1
    · subst e; rfl
    · simp only [sumW]
      rw [z m (by omega) (by omega), BitVec.add_zero, sumW_first (m := m) (by omega) fun i hi => z i (by omega)]

/-- The public proofs alone establish the dispatch and give the exact openings
used by its provider plans. Only provider confirmations below identify the payees. -/
theorem Accepted.dispatch_and_openings (A : Accepted a P n m plants) : A.PiecesBreak ∨
    (Dispatched a.shape a.demand a.prices a.epsilon n A.plant A.plan ∧
      ∀ i (hi : i < n), plants i = plantSeal (a.head i) (A.plant i) (A.has i hi).salt ∧
        ((A.has i hi).amount.toNat : Int) = credit a.shape (A.plant i) a.prices (A.plan i) ∧
        (A.sent i).cm = note5Commit a.asset (A.has i hi).amount (A.has i hi).owner
          (List.replicate 4 0#64) (A.has i hi).nsalt) := by
  refine Classical.or_iff_not_imp_left.2 fun whole => ?_
  let S := a.shape
  have hv : ∀ i (hi : i < n), A.plant i = (A.has i hi).v := fun i hi => dite_eq_left hi
  have hq : ∀ i (hi : i < n), A.plan i = (A.has i hi).q := fun i hi => dite_eq_left hi
  have sums := fun p (hp : p < P) => Classical.choose_spec (Classical.choose_spec (A.opened hp))
  -- Both proofs have the same pieces.
  have same : ∀ i (hi : i < n) p (hp : p < P), ∀ k < 11 * S.seals, (A.has i hi).r p k = A.piece p hp i k := fun i hi p hp k hk => by
    have hc : k / 11 < a.shape.seals := (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [Nat.mul_comm]; exact hk)
    refine Classical.byContradiction fun ne => whole ⟨i, hi, p, hp, k / 11, hc, ⟨k % 11, Nat.mod_lt _ (by decide), ?_⟩, ?_⟩
    · rwa [Nat.div_add_mod]
    · have h₁ := (A.has i hi).seals p hp (k / 11) hc
      have h₂ := ((sums p hp).1 i (Nat.lt_of_lt_of_le hi A.room)).1 (by simpa using hi) (k / 11) hc
      rw [ite_eq_left hi, ofPiece_at _ _ _ hc] at h₂
      exact h₁.symm.trans h₂
  let over (i : Nat) : Nat := if hi : i < n then (A.has i hi).over else 0
  have hover : ∀ i (hi : i < n), over i = (A.has i hi).over := fun i hi => dite_eq_left hi
  -- So what the receiver adds up are the sums of the providers' values.
  have adds : ∀ k < 11 * S.seals, sumW P (fun p => (A.total p).getD k 0#64) = sumW n fun i => valueOf S (A.plant i) (A.plan i) (over i) k := fun k hk => by
    have h₁ : sumW n (fun i => valueOf S (A.plant i) (A.plan i) (over i) k) = sumW n fun i => sumW P fun p => if hi : i < n then (A.has i hi).r p k else 0#64 :=
      sumW_congr fun i hi => by
        rw [hv i hi, hq i hi, hover i hi, ← (A.has i hi).adds k hk]
        exact sumW_congr fun p _ => by rw [dite_eq_left hi]
    rw [h₁, sumW_swap]
    refine sumW_congr fun p hp => ?_
    rw [(sums p hp).2 k hk, sumW_first A.room fun i hi out => ((sums p hp).1 i hi).2 (by simpa using out) k hk]
    exact sumW_congr fun i hi => by rw [dite_eq_left hi]; exact (same i hi p hp k hk).symm
  have fit := S.values_fit
  have parts : ∀ i < n, Part S a.prices (A.plant i) (A.plan i) (if hi : i < n then (A.has i hi).low else 0) (over i) := fun i hi => by
    rw [hv i hi, hq i hi, hover i hi, dite_eq_left hi]; exact (A.has i hi).part
  have few := A.few
  have serves : Serves S n A.plant A.plan a.demand := by
    refine serves_of_words A.few A.ask.demand12 (fun i hi => (parts i hi).bus) (fun i hi t ht => ((parts i hi).runs t ht).1) fun t ht g hg => ?_
    have low : t * S.groups + g < S.T * S.groups := by
      have : (t + 1) * S.groups ≤ S.T * S.groups := Nat.mul_le_mul_right _ ht
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h := adds (t * S.groups + g) (by unfold Shape.values at fit; omega)
    rw [A.served t ht g hg] at h
    have dg : (t * S.groups + g) / S.groups = t := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hg, Nat.add_zero]
    have mg : (t * S.groups + g) % S.groups = g := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
    have val : ∀ i < n, (valueOf S (A.plant i) (A.plan i) (over i) (t * S.groups + g)).toNat = lane (A.plant i) (A.plan i) t g := fun i hi => by
      have small := lane_small (v := A.plant i) (((parts i hi).runs t ht).1) g
      unfold valueOf
      rw [ite_eq_left low, dg, mg, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small (by decide))
    have t₁ := sumW_toNat (n := n) (f := fun i => valueOf S (A.plant i) (A.plan i) (over i) (t * S.groups + g)) (c := 4 * 4096 ^ 4)
      (fun i hi => by rw [val i hi]; exact lane_small (((parts i hi).runs t ht).1) g)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ few) (by decide))
    rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wanted_small A.ask.demand12 ht g)] at t₁
    rw [t₁]; exact (sumGoods_congr fun i hi => by rw [val i hi]).symm
  refine ⟨parts_dispatch parts serves ?_, fun i hi => ?_⟩
  · have h := adds (S.T * S.groups) (by unfold Shape.values at fit; omega)
    have val : ∀ i < n, over i ≤ 2 ^ 24 ∧ (valueOf S (A.plant i) (A.plan i) (over i) (S.T * S.groups)).toNat = over i := fun i hi => by
      have small : over i ≤ 2 ^ 24 := by
        rw [hover i hi]
        exact Nat.le_trans (A.has i hi).small (Nat.le_trans (Nat.mul_le_mul_right _ A.ask.short) (by decide))
      refine ⟨small, ?_⟩
      unfold valueOf
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small (by decide))
    have t₁ := sumW_toNat (n := n) (f := fun i => valueOf S (A.plant i) (A.plan i) (over i) (S.T * S.groups)) (c := 2 ^ 24)
      (fun i hi => by rw [(val i hi).2]; exact (val i hi).1) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ few) (by decide))
    rw [← h, sumGoods_congr fun i hi => by rw [(val i hi).2]] at t₁
    rw [← t₁]
    exact Int.ofNat_le.2 A.near
  · rw [hv i hi, hq i hi]
    exact ⟨(A.has i hi).sealed, (A.has i hi).worth, (A.has i hi).note⟩
where
  wanted_small {S : Shape} {demand : Nat → Nat → Nat} (small : ∀ t < S.T, ∀ b < S.B, demand t b < 4096) {t : Nat} (ht : t < S.T) (g : Nat) :
      wanted S demand t g < 2 ^ 64 := by
    have d : ∀ j, (if 5 * g + j < S.B then demand t (5 * g + j) else 0) < 4096 := fun j => by
      split
      · rename_i h; exact small t ht _ h
      · decide
    have := d 0; have := d 1; have := d 2; have := d 3; have := d 4
    simp only [wanted, Nat.reducePow] at *
    omega

/-- The provider's chosen spending key and guard, indexed in enrollment order. These
are private inputs to the provider's own check before releasing a certificate. -/
structure Payee where
  spend : List Word
  guardRoot : List Word
  spend4 : spend.length = 4
  guard4 : guardRoot.length = 4

def Payee.owner (k : Payee) : List Word := ownerRoot5 (pkPrf5 k.spend) k.guardRoot

/-- The receiver sees only the commitment. Each provider separately checks its
certificate against its designated key and its own amount and salt. This check
is needed because the plan circuit keeps the owner private. -/
structure Receipts (a : Ask) (n : Nat) (sent : Nat → Sent) (key : Nat → Payee) where
  amount : Nat → Word
  salt : Nat → List Word
  salt3 : ∀ i < n, (salt i).length = 3
  checked : ∀ i < n, (sent i).cm =
    note5Commit a.asset (amount i) (key i).owner (List.replicate 4 0#64) (salt i)

/-- Providers can make these receipts directly, with any chosen amounts,
salts and piece digests. Only the public submissions need to be forwarded. -/
def providerReceipts (a : Ask) (n : Nat) (key : Nat → Payee) (amount : Nat → Word)
    (salt : Nat → List Word) (len : ∀ i < n, (salt i).length = 3) (pieces : Nat → List Word) :
    Receipts a n (fun i =>
      ⟨note5Commit a.asset (amount i) (key i).owner (List.replicate 4 0#64) (salt i), pieces i⟩) key :=
  ⟨amount, salt, len, fun _ _ => rfl⟩

variable {key : Nat → Payee} {sent : Nat → Sent}

def Receipts.note (r : Receipts a n sent key) (i : Nat) : Note :=
  ⟨a.asset, r.amount i, (key i).owner, List.replicate 4 0#64, r.salt i⟩

/-- The clearing appends one note per provider in plant order. The money comes
from the asker's escrow, at the dispatch prices. -/
def Receipts.issue (r : Receipts a n sent key) (scope : List Word) : PanZk.Pool.NoteLedger.Act pool5Depth scope :=
  ⟨[], (List.range n).map r.note,
    fun asset => if asset = a.asset then revenue a.shape a.demand a.prices else 0, fun _ => 0⟩

/-- A plan and the provider opened the same commitment at different amounts. -/
def Accepted.PaymentBreak (A : Accepted a P n m plants) (r : Receipts a n A.sent key) : Prop :=
  ∃ (i : Nat) (hi : i < n),
    let p := A.has i hi
    let x : Note := ⟨a.asset, p.amount, p.owner, List.replicate 4 0#64, p.nsalt⟩
    x.amount ≠ (r.note i).amount ∧ x.block ≠ (r.note i).block ∧ x.cm = (r.note i).cm

private theorem note_amount {asset : List Word} {v w : Word} {owner owner' salt salt' : List Word}
    (eq : note5Words asset v owner (List.replicate 4 0#64) salt =
      note5Words asset w owner' (List.replicate 4 0#64) salt') : v = w := by
  simp only [note5Words, List.append_assoc, List.singleton_append] at eq
  exact (List.cons.inj (List.append_cancel_left eq)).1

private theorem note_total (asset : List Word) (f : Nat → Note) (n : Nat) :
    (total asset ((List.range n).map f) : Int) =
      sumGoods n fun i => if (f i).asset = asset then ((f i).amount.toNat : Int) else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, total_append, Int.natCast_add, sumGoods, ih]
    by_cases h : (f n).asset = asset <;> simp [total, h]

/-- The note ledger accepts this exact clearing leg, pays the designated keys
in plant order, and conserves every asset. -/
def Accepted.Issued (A : Accepted a P n m plants) (r : Receipts a n A.sent key)
    (scope : List Word) (L : Notes) : Prop :=
    ∃ M : Notes,
        L.act (r.issue scope) = some M ∧ (r.issue scope).Even ∧
        M.made.length = L.made.length + n ∧ M.made.length ≤ 4 ^ pool5Depth ∧
        ∀ i < n, (∃ salt, plants i = plantSeal (a.head i) (A.plant i) salt) ∧
          M.made[L.made.length + i]? = some (r.note i) ∧ L.made.length + i ∉ M.used ∧
          (r.note i).Shaped ∧ (r.note i).owner = (key i).owner ∧
          ((r.note i).amount.toNat : Int) = credit a.shape (A.plant i) a.prices (A.plan i) ∧
          (A.sent i).cm = (r.note i).cm

/-- A clearing with provider confirmations issues a fresh, unspent note at each
provider's index, bound to its chosen key and funded by the exact dispatch revenue.
A mismatch identifies two openings of one piece seal or of that provider's note. -/
theorem Accepted.issues (A : Accepted a P n m plants) (r : Receipts a n A.sent key)
    (scope : List Word) (L : Notes) (used : ∀ j ∈ L.used, j < L.made.length)
    (room : L.made.length + n ≤ 4 ^ pool5Depth) :
    A.PiecesBreak ∨ (Dispatched a.shape a.demand a.prices a.epsilon n A.plant A.plan ∧
      (A.PaymentBreak r ∨ A.Issued r scope L)) := by
  rcases A.dispatch_and_openings with broken | ⟨done, opened⟩
  · exact .inl broken
  refine .inr ⟨done, Classical.or_iff_not_imp_left.2 fun whole => ?_⟩
  have paid : ∀ i < n, ((r.note i).amount.toNat : Int) =
      credit a.shape (A.plant i) a.prices (A.plan i) := by
    intro i hi
    have same : (A.has i hi).amount = (r.note i).amount := by
      refine Classical.byContradiction fun ne => ?_
      exact whole ⟨i, hi, ne, fun h => ne (note_amount h), (opened i hi).2.2.symm.trans (r.checked i hi)⟩
    rw [← same]
    exact (opened i hi).2.1
  let outs := (List.range n).map r.note
  let M : Notes :=
    { L with
      made := L.made ++ outs
      anchors := pool5Root pool5Depth (leavesOf (L.made ++ outs)) :: L.anchors }
  have len : M.made.length = L.made.length + n := by simp [M, outs]
  refine ⟨M, rfl, ?_, len, Nat.le_trans (Nat.le_of_eq len) room, fun i hi => ?_⟩
  · intro asset
    change (0 : Int) + (if asset = a.asset then revenue a.shape a.demand a.prices else 0) =
      (PanZk.Pool.NoteLedger.total asset ((List.range n).map r.note) : Int) + (0 : Nat)
    rw [note_total, Int.zero_add, Int.natCast_zero, Int.add_zero]
    by_cases h : asset = a.asset
    · rw [ite_eq_left h, ← done.conserves]
      exact sumGoods_congr fun i hi => by rw [ite_eq_left (show (r.note i).asset = asset from h.symm), paid i hi]
    · rw [ite_eq_right h]
      refine (sumGoods_zero n).symm.trans (sumGoods_congr fun i _ => ?_)
      rw [ite_eq_right (show (r.note i).asset ≠ asset from Ne.symm h)]
  · refine ⟨⟨_, (opened i hi).1⟩, ?_, fun h => ?_, ⟨A.ask.asset4, rfl, rfl, r.salt3 i hi⟩,
      rfl, paid i hi, r.checked i hi⟩
    · change (L.made ++ (List.range n).map r.note)[L.made.length + i]? = _
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hi]
      rfl
    · have := used _ h
      omega

/-- Switching a provider's key while keeping the same accepted commitment
requires two different note blocks with that digest. -/
#tooth tooth_swapped_key : ∀ (r : Receipts a n sent key) {other : Nat → Payee}
    (s : Receipts a n sent other), a.asset.length = 4 → ∀ {i : Nat}, i < n →
    (key i).owner ≠ (other i).owner →
    (r.note i).block ≠ (s.note i).block ∧ (r.note i).cm = (s.note i).cm := by
  intro r other s asset4 i hi different
  refine ⟨fun eq => different ?_, (r.checked i hi).symm.trans (s.checked i hi)⟩
  have same : r.note i = s.note i := Note.block_inj
    ⟨asset4, rfl, rfl, r.salt3 i hi⟩ ⟨asset4, rfl, rfl, s.salt3 i hi⟩ eq
  exact congrArg Note.owner same

/-- A commitment that changes after the provider checks it cannot be used with
the same receipt, even if the piece proofs are all unchanged. -/
#tooth tooth_redirected_payment : ∀ (r : Receipts a n sent key) {i : Nat}, i < n →
    ∀ other : Nat → Sent, (other i).cm ≠ (sent i).cm →
      ¬ ∃ s : Receipts a n other key, s.amount i = r.amount i ∧ s.salt i = r.salt i := by
  rintro r i hi other changed ⟨s, amount, salt⟩
  apply changed
  rw [s.checked i hi, r.checked i hi, amount, salt]

/-- Any `t` working custodians clear a feasible offer. Each holder answers for
its own pieces at the agreed totals. The plan proofs and aggregate checks do
not depend on which working holder supplies a sum proof. -/
theorem clear_at_agreed_totals (C : Committee) {who : List Nat} (nd : who.Nodup) (enough : C.t ≤ who.length)
    (members : ∀ j ∈ who, j < C.N) (offer : Offered a C.pieces.length n m plants)
    (totals : Nat → List Word)
    (served : ∀ t < a.shape.T, ∀ g < a.shape.groups,
      sumW C.pieces.length (fun p => (totals p).getD (t * a.shape.groups + g) 0#64) =
        BitVec.ofNat 64 (wanted a.shape a.demand t g))
    (near : (sumW C.pieces.length fun p => (totals p).getD (a.shape.T * a.shape.groups) 0#64).toNat ≤ a.epsilon)
    {answers : Nat → Nat → Option (List Word)}
    (work : ∀ j ∈ who, ∀ p, C.Holds j p →
      answers j p = some (totals p) ∧ Takes a n m offer.sent p (totals p)) :
    ∃ A : Accepted a C.pieces.length n m plants,
      A.toOffered = offer ∧ A.total = totals ∧
      ∀ p < C.pieces.length, ∃ j ∈ who, j < C.N ∧ C.Holds j p ∧
        answers j p = some (A.total p) ∧ Takes a n m A.sent p (A.total p) := by
  have sums : ∀ p < C.pieces.length, Takes a n m offer.sent p (totals p) := fun p hp => by
    obtain ⟨j, hj, holds⟩ := any_t_have_all C nd enough hp
    exact (work j hj p holds).2
  refine ⟨⟨offer, totals, sums, served, near⟩, rfl, rfl, fun p hp => ?_⟩
  obtain ⟨j, hj, holds⟩ := any_t_have_all C nd enough hp
  exact ⟨j, hj, members j hj, holds, work j hj p holds⟩

/-- The semantic supply equation implies the receiver's packed equation,
including the unused buses of the last word. -/
private theorem packed_supply {S : Shape} {demand : Nat → Nat → Nat}
    {v : Nat → Plant} {q : Nat → Nat → Nat}
    (serves : Serves S n v q demand) (bus : ∀ i < n, (v i).bus < S.B)
    (t : Nat) (ht : t < S.T) (g : Nat) :
    sumGoods n (fun i => (lane (v i) (q i) t g : Int)) = wanted S demand t g := by
  have atBus : ∀ b, sumGoods n (fun i => (puts (v i) (q i) t b : Int)) =
      ((if b < S.B then demand t b else 0 : Nat) : Int) := by
    intro b
    by_cases hb : b < S.B
    · rw [ite_eq_left hb, serves t ht b hb]
    · rw [ite_eq_right hb, sumGoods_congr (g := fun _ => 0) fun i hi => by
        have := bus i hi
        rw [puts, ite_eq_right (by omega)]
        rfl, sumGoods_zero]
      rfl
  rw [sumGoods_congr fun i _ => lane_eq (v i) (q i) t g]
  simp only [sumGoods_add, sumGoods_mul_left, atBus, wanted, Nat.add_zero, Int.natCast_add,
    Int.natCast_mul, Nat.reducePow, Int.reducePow, Int.cast_ofNat_Int]

/-- A demand-serving comparison plan that attains each provider's certified
lower bound lets the primal cost inequality bound the total slack. -/
private theorem slack_of_tight {S : Shape} {demand price : Nat → Nat → Nat} {eps : Nat}
    {v : Nat → Plant} {q b : Nat → Nat → Nat} {low over : Nat → Nat}
    (done : Dispatched S demand price eps n v q)
    (parts : ∀ i < n, Part S price (v i) (q i) (low i) (over i))
    (serves : Serves S n v b demand)
    (tight : ∀ i < n, Legal S (v i) (b i) ∧ regret S (v i) price (low i) (b i) = 0) :
    sumGoods n (fun i => (over i : Int)) ≤ eps := by
  have balance : sumGoods n (fun i => (over i : Int)) + allCost S n v b +
      sumGoods n (fun i => credit S (v i) price (q i)) =
      allCost S n v q + sumGoods n (fun i => credit S (v i) price (b i)) := by
    unfold allCost
    rw [← sumGoods_add, ← sumGoods_add, ← sumGoods_add]
    refine sumGoods_congr fun i hi => ?_
    have here := (parts i hi).far
    have there := (tight i hi).2
    unfold regret at here there
    omega
  rw [done.conserves, credits_are_revenue price (fun i hi => (parts i hi).bus) serves] at balance
  have := done.cheap b (fun i hi => (tight i hi).1) serves
  omega

/-- The sums an honest holder computes from the pieces of the submitted plans. -/
noncomputable def Offered.column (o : Offered a P n m plants) (p k : Nat) : Word :=
  sumW n fun i => if hi : i < n then (o.cert i hi).r p k else 0#64

/-- Opening each plan's seals supplies the algebraic witness of the corresponding
sum, with unused rows zero. Realizing this witness as a satisfying slab trace
is a separate requirement on the custodian, as expressed by `Takes`. -/
theorem Offered.column_witness (o : Offered a P n m plants) (p : Nat) (hp : p < P) :
    ∃ (r : Nat → Nat → Word) (salts : Nat → Nat → List Word),
      (∀ i < m, SumAt a.shape.seals (decide (i < n))
        (if i < n then ofPiece a.shape.seals (o.sent i).pieces p
          else List.replicate (7 * a.shape.seals) 0#64) (r i) (salts i)) ∧
      ∀ k < 11 * a.shape.seals, o.column p k = sumW m fun i => r i k := by
  let r i k := if hi : i < n then (o.cert i hi).r p k else 0#64
  let salts i c := if hi : i < n then (o.cert i hi).salts p c else []
  refine ⟨r, salts, fun i _ => ⟨?_, ?_⟩, fun k _ => ?_⟩
  · intro used c hc
    have hi := of_decide_eq_true used
    rw [ite_eq_left hi, ofPiece_at _ _ _ hc, (o.cert i hi).seals p hp c hc]
    have er : r i = (o.cert i hi).r p := funext fun k => dite_eq_left hi
    have es : salts i c = (o.cert i hi).salts p c := dite_eq_left hi
    rw [er, es]
  · intro unused k _
    exact dite_eq_right (of_decide_eq_false unused)
  · rw [sumW_first o.room fun i _ out => show r i k = 0#64 from dite_eq_right (Nat.not_lt.mpr out)]
    rfl

/-- Fill each accumulator from the preceding providers' plan openings.
The remaining words of the row come from the holder. Beyond the last active
provider the accumulator stays fixed, even when the circuit has spare rows. -/
noncomputable def Offered.rows (o : Offered a P n m plants) (p : Nat)
    (aux : Nat → Nat → Word) (i k : Nat) : Word :=
  if k < 11 * a.shape.seals then
    sumW (min i n) fun j => if hj : j < n then (o.cert j hj).r p k else 0#64
  else aux i k

/-- Read the accumulator at the last row boundary. -/
noncomputable def Offered.answer (o : Offered a P n m plants) (p : Nat)
    (aux : Nat → Nat → Word) : List Word :=
  (List.range (11 * a.shape.seals)).map (o.rows p aux m)

theorem Offered.answer_at (o : Offered a P n m plants) (p : Nat)
    (aux : Nat → Nat → Word) (k : Nat) (hk : k < 11 * a.shape.seals) :
    (o.answer p aux).getD k 0#64 = o.column p k := by
  simp only [answer, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some, rows, ite_eq_left hk, Nat.min_eq_right o.room, column]

/-- Local mask, digest and gate checks suffice. In particular the holder
does not have to supply a global sum proof or a claimed total. -/
theorem Offered.takes_column (o : Offered a P n m plants) (p : Nat) (aux : Nat → Nat → Word)
    (pub : ∀ i < m, ((sumWords a.shape.seals).used.idx :: (sumWords a.shape.seals).digests.indices).map
      (o.rows p aux i) = ones (decide (i < n)) :: (if i < n then ofPiece a.shape.seals (o.sent i).pieces p
        else List.replicate (7 * a.shape.seals) 0#64))
    (checks : ∀ i < m, providerChecks a.shape.seals (o.rows p aux) i = true) :
    Takes a n m o.sent p (o.answer p aux) ∧
      ∀ k < 11 * a.shape.seals, (o.answer p aux).getD k 0#64 = o.column p k := by
  refine ⟨takes_of_provider_rows a n m o.sent p (o.rows p aux) ?_ pub checks, o.answer_at p aux⟩
  intro k hk
  simp [rows, hk, sumW]

/-- A changed word of the honest column cannot be produced by altering the
auxiliary trace, even if the holder controls every non-accumulator word. -/
#tooth tooth_wrong_column : ∀ (o : Offered a P n m plants) (p k : Nat), k < 11 * a.shape.seals →
    ∀ z : List Word, z.getD k 0#64 ≠ o.column p k → ¬ ∃ aux, o.answer p aux = z := by
  rintro o p k hk z changed ⟨aux, rfl⟩
  exact changed (o.answer_at p aux k hk)

/-- A threshold of honest holders can clear a dispatched solution when a feasible
comparison plan attains the certified bounds. We derive both receiver checks.
Each working holder supplies a satisfying sum proof for its own pieces. -/
theorem clear_from_sum_answers (C : Committee) {who : List Nat} (nd : who.Nodup)
    (enough : C.t ≤ who.length) (members : ∀ j ∈ who, j < C.N)
    (o : Offered a C.pieces.length n m plants)
    {v : Nat → Plant} {q b : Nat → Nat → Nat}
    (rep : ∀ i (hi : i < n), (o.cert i hi).v = v i ∧ (o.cert i hi).q = q i)
    (done : Dispatched a.shape a.demand a.prices a.epsilon n v q)
    (serves : Serves a.shape n v b a.demand)
    (tight : ∀ i (hi : i < n), Legal a.shape (v i) (b i) ∧
      regret a.shape (v i) a.prices (o.cert i hi).low (b i) = 0)
    {answers : Nat → Nat → Option (List Word)}
    (work : ∀ j ∈ who, ∀ p, C.Holds j p → ∃ z, answers j p = some z ∧
      Takes a n m o.sent p z ∧ ∀ k < 11 * a.shape.seals, z.getD k 0#64 = o.column p k) :
    ∃ A : Accepted a C.pieces.length n m plants, A.toOffered = o ∧
      (∀ i < n, A.plant i = v i ∧ A.plan i = q i) ∧
      ∀ p < C.pieces.length, ∃ j ∈ who, j < C.N ∧ C.Holds j p ∧
        answers j p = some (A.total p) ∧ Takes a n m A.sent p (A.total p) := by
  let S := a.shape
  let low i := if hi : i < n then (o.cert i hi).low else 0
  let over i := if hi : i < n then (o.cert i hi).over else 0
  have hlo : ∀ i (hi : i < n), low i = (o.cert i hi).low := fun i hi => dite_eq_left hi
  have hov : ∀ i (hi : i < n), over i = (o.cert i hi).over := fun i hi => dite_eq_left hi
  have parts : ∀ i < n, Part S a.prices (v i) (q i) (low i) (over i) := by
    intro i hi
    rw [← (rep i hi).1, ← (rep i hi).2, hlo i hi,
      hov i hi]
    exact (o.cert i hi).part
  have small : ∀ i < n, over i ≤ 2 ^ 24 := by
    intro i hi
    rw [hov i hi]
    exact Nat.le_trans (o.cert i hi).small (Nat.le_trans (Nat.mul_le_mul_right _ o.ask.short) (by decide))
  have slack := slack_of_tight done parts serves fun i hi => by
    rw [hlo i hi]
    exact tight i hi
  have each : ∀ p < C.pieces.length, ∃ z, (∃ j ∈ who, C.Holds j p ∧ answers j p = some z) ∧
      Takes a n m o.sent p z ∧ ∀ k < 11 * S.seals, z.getD k 0#64 = o.column p k := by
    intro p hp
    obtain ⟨j, hj, hold⟩ := any_t_have_all C nd enough hp
    obtain ⟨z, hz, sat, sum⟩ := work j hj p hold
    exact ⟨z, ⟨j, hj, hold, hz⟩, sat, sum⟩
  let totals p := if hp : p < C.pieces.length then Classical.choose (each p hp) else []
  have spec : ∀ p < C.pieces.length, (∃ j ∈ who, C.Holds j p ∧ answers j p = some (totals p)) ∧
      Takes a n m o.sent p (totals p) ∧ ∀ k < 11 * S.seals, (totals p).getD k 0#64 = o.column p k := by
    intro p hp
    rw [show totals p = Classical.choose (each p hp) from dite_eq_left hp]
    exact Classical.choose_spec (each p hp)
  have adds : ∀ k < 11 * S.seals, sumW C.pieces.length (fun p => (totals p).getD k 0#64) =
      sumW n fun i => valueOf S (v i) (q i) (over i) k := by
    intro k hk
    rw [sumW_congr fun p hp => (spec p hp).2.2 k hk]
    unfold Offered.column
    rw [sumW_swap]
    refine sumW_congr fun i hi => ?_
    rw [← (rep i hi).1, ← (rep i hi).2, hov i hi, ← (o.cert i hi).adds k hk]
    exact sumW_congr fun p _ => by rw [dite_eq_left hi]
  have fit := S.values_fit
  unfold Shape.values at fit
  have few := o.few
  have served : ∀ t < S.T, ∀ g < S.groups,
      sumW C.pieces.length (fun p => (totals p).getD (t * S.groups + g) 0#64) =
        BitVec.ofNat 64 (wanted S a.demand t g) := by
    intro t ht g hg
    have below : t * S.groups + g < S.T * S.groups := by
      have : (t + 1) * S.groups ≤ S.T * S.groups := Nat.mul_le_mul_right _ ht
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rw [adds _ (by omega)]
    have dg : (t * S.groups + g) / S.groups = t := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hg, Nat.add_zero]
    have mg : (t * S.groups + g) % S.groups = g := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
    let f i := valueOf S (v i) (q i) (over i) (t * S.groups + g)
    have val : ∀ i < n, (f i).toNat = lane (v i) (q i) t g := by
      intro i hi
      unfold f valueOf
      rw [ite_eq_left below, dg, mg, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (lane_small ((done.legal i hi t ht).1) g) (by decide))
    have exactSum := sumW_toNat (n := n) (f := f) (c := 4 * 4096 ^ 4)
      (fun i hi => by rw [val i hi]; exact lane_small ((done.legal i hi t ht).1) g)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ few) (by decide))
    rw [sumGoods_congr fun i hi => by rw [val i hi],
      packed_supply done.serves (fun i hi => (parts i hi).bus) t ht g] at exactSum
    have unpack : (sumW n f).toNat = wanted S a.demand t g := Int.ofNat_inj.mp exactSum
    rw [← unpack, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have near : (sumW C.pieces.length fun p => (totals p).getD (S.T * S.groups) 0#64).toNat ≤ a.epsilon := by
    rw [adds _ (by omega)]
    let f i := valueOf S (v i) (q i) (over i) (S.T * S.groups)
    have val : ∀ i < n, (f i).toNat = over i := by
      intro i hi
      unfold f valueOf
      rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (small i hi) (by decide))
    have exactSum := sumW_toNat (n := n) (f := f) (c := 2 ^ 24)
      (fun i hi => by rw [val i hi]; exact small i hi)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ few) (by decide))
    rw [sumGoods_congr fun i hi => by rw [val i hi]] at exactSum
    exact Int.ofNat_le.mp (Int.le_trans (Int.le_of_eq exactSum) slack)
  refine ⟨⟨o, totals, fun p hp => (spec p hp).2.1, served, near⟩, rfl, ?_, ?_⟩
  · intro i hi
    rw [Accepted.plant, Accepted.plan, dite_eq_left hi, dite_eq_left hi]
    exact rep i hi
  · intro p hp
    obtain ⟨j, hj, hold, answer⟩ := (spec p hp).1
    exact ⟨j, hj, members j hj, hold, answer, (spec p hp).2.1⟩

/-- A threshold of working holders suffices. For pieces they hold they
return the auxiliary words for each provider. Check these against the
plan prefixes, masks and digests. The selected answers give the full
clearing, including demand and tolerance, when a feasible comparison
plan attains the certified bounds. -/
theorem any_t_custodians_clear (C : Committee) {who : List Nat} (nd : who.Nodup)
    (enough : C.t ≤ who.length) (members : ∀ j ∈ who, j < C.N)
    (o : Offered a C.pieces.length n m plants)
    {v : Nat → Plant} {q b : Nat → Nat → Nat}
    (rep : ∀ i (hi : i < n), (o.cert i hi).v = v i ∧ (o.cert i hi).q = q i)
    (done : Dispatched a.shape a.demand a.prices a.epsilon n v q)
    (serves : Serves a.shape n v b a.demand)
    (tight : ∀ i (hi : i < n), Legal a.shape (v i) (b i) ∧
      regret a.shape (v i) a.prices (o.cert i hi).low (b i) = 0)
    {replies : Nat → Nat → Option (Nat → Nat → Word)}
    (work : ∀ j ∈ who, ∀ p, C.Holds j p → ∃ aux, replies j p = some aux ∧
      (∀ i < m, ((sumWords a.shape.seals).used.idx :: (sumWords a.shape.seals).digests.indices).map
        (o.rows p aux i) = ones (decide (i < n)) :: (if i < n then ofPiece a.shape.seals (o.sent i).pieces p
          else List.replicate (7 * a.shape.seals) 0#64)) ∧
      ∀ i < m, providerChecks a.shape.seals (o.rows p aux) i = true) :
    ∃ A : Accepted a C.pieces.length n m plants, A.toOffered = o ∧
      (∀ i < n, A.plant i = v i ∧ A.plan i = q i) ∧
      ∀ p < C.pieces.length, ∃ j ∈ who, j < C.N ∧ C.Holds j p ∧
        (replies j p).map (o.answer p) = some (A.total p) ∧ Takes a n m A.sent p (A.total p) := by
  apply clear_from_sum_answers C nd enough members o rep done serves tight
    (answers := fun j p => (replies j p).map (o.answer p))
  intro j hj p held
  obtain ⟨aux, reply, pub, checks⟩ := work j hj p held
  exact ⟨o.answer p aux, by rw [reply]; rfl, o.takes_column p aux pub checks⟩

/-- The same optimal dispatch admits a loose Bellman table. The semantic
optimality alone therefore does not force the receiver's slack check. -/
#tooth tooth_loose_table :
    let S : Shape := ⟨1, 1⟩
    let v : Plant := ⟨0, 0, 0#64, 0#64, 0#64, 0#64⟩
    let zero : Nat → Nat → Nat := fun _ _ => 0
    let q : Nat → Nat := fun _ => 0
    Dispatched S zero zero 0 1 (fun _ => v) (fun _ => q) ∧
      Bellman S v zero zero ∧ Part S zero v q 0 shift ∧
      0 < (sumW 1 (fun _ => BitVec.ofNat 64 shift)).toNat := by
  intro S v zero q
  have runs : Legal S v q := by
    intro t ht
    change t < 1 at ht
    obtain rfl : t = 0 := by omega
    refine ⟨by change 0 < 5; decide, ?_⟩
    dsimp only [StepOk, v, q]
    decide
  have table : ∀ d ≤ shift, Bellman S v zero (fun _ _ => d) := by
    intro d hd t _ p _ j _ _
    simp only [zero, Nat.mul_zero, Nat.add_zero]
    omega
  have serves : Serves S 1 (fun _ => v) (fun _ => q) zero := by
    intro t _ b _
    simp [sumGoods, puts, q, zero]
  have part : ∀ d ≤ shift, Part S zero v q d (shift - d) := by
    intro d hd
    refine ⟨by change 0 < 1; decide, runs, fun _ legal =>
      bound_of_bellman (by change 0 < 1; decide) (by change 0 < 5; decide) (table d hd) legal, ?_⟩
    simp [regret, S, planCost, credit, q, Plant.costOf, sumGoods]
    omega
  have exactPart : Part S zero v q shift 0 := by simpa using part shift (Nat.le_refl _)
  refine ⟨parts_dispatch (low := fun _ => shift) (over := fun _ => 0)
    (fun _ _ => exactPart) serves (by simp [sumGoods]), table 0 (Nat.zero_le _), ?_, by decide⟩
  simpa using part 0 (Nat.zero_le _)

/-- A threshold of valid answers cannot clear an over-budget collection of plans. -/
#tooth tooth_tolerance_is_checked : ∀ (totals : Nat → List Word),
    a.epsilon < (sumW P fun p => (totals p).getD (a.shape.T * a.shape.groups) 0#64).toNat →
    ¬ ∃ A : Accepted a P n m plants, A.total = totals := by
  rintro _ high ⟨A, rfl⟩
  exact Nat.not_lt_of_ge A.near high

end

/-! ## The cell -/

open CredentialGate (Book CredentialPolicy Act enrolledCount SybilBreak sybil_bound_by_enrolled_humans)

/-- What a cell is under. Its prices are not below zero and not over `cap`. -/
structure Cell where
  shape : Shape
  /-- Who holds the providers' pieces, and how many of them are enough. -/
  custodians : Committee
  epoch : List Word
  demand : Nat → Nat → Nat
  epsilon : Nat
  cap : Nat
  /-- Whose credentials it takes, and the name under which each acts once. -/
  policy : CredentialPolicy
  scope : List (BitVec 64)
  /-- Providers come in before this slot. -/
  freezes : Nat
  /-- From this one on it is not cleared any more. -/
  deadline : Nat
  /-- Of its notes. -/
  asset : List Word

def Cell.ask (C : Cell) (price : List Word) : Ask := ⟨C.shape, C.epoch, C.demand, price, C.epsilon, C.asset⟩

/-- What the asker pays in: the demand at the highest price. -/
def Cell.budget (C : Cell) : Int := revenue C.shape C.demand fun _ _ => C.cap

/-- A provider in the cell: its credential's tag for the cell, and its sealed plant. -/
structure Entry where
  tag : List (BitVec 64)
  plant : List Word

inductive Phase where
  | open_
  /-- Cleared: the providers' notes, and what goes back to the asker. -/
  | cleared (credits : List Int) (back : Int)
  | dead (back : Int)

structure State where
  book : Book
  entries : List Entry
  escrow : Int
  phase : Phase

/-- An ask that was paid in. -/
def State.asked (C : Cell) : State := ⟨.empty, [], C.budget, .open_⟩

/-- What the cell owes. -/
def Phase.owes (C : Cell) : Phase → Int
  | .open_ => C.budget
  | .cleared credits back => sumGoods credits.length (fun i => credits.getD i 0) + back
  | .dead back => back

/-- One act on a cell at slot `now`. -/
inductive Step (C : Cell) (now : Nat) : State → State → Prop
  /-- A presentation the gate admitted (`CredentialGate.Admits`) brings a sealed plant. -/
  | enroll (s : State) (e : Entry) (b : Book) (early : now < C.freezes) (waits : s.phase = .open_) (once : s.book.act C.scope e.tag = some b) :
      Step C now s ⟨b, s.entries ++ [e], s.escrow, .open_⟩
  /-- Prices and proofs, of all who came in. -/
  | clear (s : State) (price : Nat → Nat → Nat) (v : Nat → Plant) (q : Nat → Nat → Nat) (late : C.freezes ≤ now) (intime : now < C.deadline)
      (waits : s.phase = .open_) (prices : ∀ t < C.shape.T, ∀ b < C.shape.B, price t b ≤ C.cap)
      (done : Dispatched C.shape C.demand price C.epsilon s.entries.length v q) :
      Step C now s ⟨s.book, s.entries, s.escrow,
        .cleared ((List.range s.entries.length).map fun i => credit C.shape (v i) price (q i)) (C.budget - revenue C.shape C.demand price)⟩
  /-- The note of provider `i` leaves the cell. -/
  | leave (s : State) (credits : List Int) (back : Int) (i : Nat) (hi : i < credits.length) (done : s.phase = .cleared credits back) :
      Step C now s ⟨s.book, s.entries, s.escrow - credits.getD i 0, .cleared (credits.set i 0) back⟩
  /-- The asker takes what it did not spend. -/
  | refund (s : State) (credits : List Int) (back : Int) (done : s.phase = .cleared credits back) :
      Step C now s ⟨s.book, s.entries, s.escrow - back, .cleared credits 0⟩
  | expire (s : State) (late : C.deadline ≤ now) (waits : s.phase = .open_) : Step C now s ⟨s.book, s.entries, s.escrow, .dead C.budget⟩
  | reclaim (s : State) (back : Int) (over : s.phase = .dead back) : Step C now s ⟨s.book, s.entries, s.escrow - back, .dead 0⟩

/-- Providers are numbered in order of enrollment. Only occupied slots are
used in the statements of plan proofs and receipts. -/
def State.provider (s : State) (i : Nat) : Entry := s.entries.getD i ⟨[], []⟩

/-- One clearing updates the cell and issues the corresponding note leg. The
provider of a note is the same enrollment entry whose sealed plant the plan
opens. The timing, price and phase checks are those of `Step.clear`. -/
theorem accepted_dispatch (C : Cell) (s : State) (price : List Word)
    (now : Nat) (late : C.freezes ≤ now) (intime : now < C.deadline)
    (waits : s.phase = .open_)
    (prices : ∀ t < C.shape.T, ∀ b < C.shape.B, (C.ask price).prices t b ≤ C.cap)
    {m : Nat} (A : Accepted (C.ask price) C.custodians.pieces.length s.entries.length m
      (fun i => (s.provider i).plant))
    (designated : Entry → Payee)
    (r : Receipts (C.ask price) s.entries.length A.sent (fun i => designated (s.provider i)))
    (scope : List Word) (L : Notes) (used : ∀ j ∈ L.used, j < L.made.length)
    (room : L.made.length + s.entries.length ≤ 4 ^ pool5Depth) :
    A.PiecesBreak ∨
      (Dispatched C.shape C.demand (C.ask price).prices C.epsilon s.entries.length A.plant A.plan ∧
      (A.PaymentBreak r ∨
        (Step C now s ⟨s.book, s.entries, s.escrow,
          .cleared ((List.range s.entries.length).map fun i =>
            credit C.shape (A.plant i) (C.ask price).prices (A.plan i))
            (C.budget - revenue C.shape C.demand (C.ask price).prices)⟩ ∧
        A.Issued r scope L))) := by
  rcases A.issues r scope L used room with broken | ⟨done, paid⟩
  · exact .inl broken
  exact .inr ⟨done, paid.imp_right fun issued =>
    ⟨.clear s _ A.plant A.plan late intime waits prices done, issued⟩⟩

inductive Runs (C : Cell) : State → State → Prop
  | refl (s : State) : Runs C s s
  | step {s t u : State} (now : Nat) (h : Step C now s t) (r : Runs C t u) : Runs C s u

theorem sum_first (f : Nat → Int) : ∀ n : Nat, sumGoods (n + 1) f = f 0 + sumGoods n fun i => f (i + 1)
  | 0 => by simp [sumGoods]
  | n + 1 => by rw [sumGoods, sum_first f n]; simp only [sumGoods]; omega

theorem sum_set : ∀ (l : List Int) (i : Nat), i < l.length → sumGoods (l.set i 0).length (fun j => (l.set i 0).getD j 0) =
    sumGoods l.length (fun j => l.getD j 0) - l.getD i 0
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | x :: l, 0, _ => by simp only [List.set, List.length_cons, sum_first, List.getD_cons_zero, List.getD_cons_succ]; omega
  | x :: l, i + 1, h => by
    have := sum_set l i (by simpa using h)
    simp only [List.set, List.length_cons, sum_first, List.getD_cons_zero, List.getD_cons_succ] at this ⊢
    rw [this]; omega

/-- What nobody is owed less than. -/
def Phase.Fair : Phase → Prop
  | .open_ => True
  | .cleared credits back => (∀ x ∈ credits, 0 ≤ x) ∧ 0 ≤ back
  | .dead back => 0 ≤ back

/-- What holds of a cell after any run. -/
structure Sound (C : Cell) (s : State) : Prop where
  covered : s.escrow = s.phase.owes C
  fair : s.phase.Fair
  tags : ∃ l : List (List (BitVec 64)), Book.actAll C.scope .empty l = some s.book ∧ l = s.entries.map (·.tag)

theorem actAll_snoc {scope : List (BitVec 64)} {t : List (BitVec 64)} {c : Book} : ∀ {l : List (List (BitVec 64))} {a b : Book},
    Book.actAll scope a l = some b → b.act scope t = some c → Book.actAll scope a (l ++ [t]) = some c
  | [], a, b, h, h' => by
    simp only [Book.actAll, Option.some.injEq] at h
    subst h; simp [Book.actAll, h']
  | x :: l, a, b, h, h' => by
    simp only [Book.actAll, List.cons_append] at h ⊢
    cases e : a.act scope x with
    | none => rw [e] at h; cases h
    | some y => rw [e] at h; exact actAll_snoc (l := l) h h'

theorem Step.sound {C : Cell} {now : Nat} {s t : State} (h : Step C now s t) (g : Sound C s) : Sound C t := by
  have hc := g.covered
  have hf := g.fair
  cases h with
  | enroll e b _ waits once =>
    obtain ⟨l, hl, rfl⟩ := g.tags
    rw [waits] at hc
    exact ⟨hc, trivial, _, actAll_snoc hl once, by simp⟩
  | clear price v q _ _ waits prices done =>
    rw [waits] at hc
    refine ⟨?_, ⟨fun x hx => ?_, ?_⟩, g.tags⟩
    · have := done.conserves
      show s.escrow = sumGoods _ _ + _
      rw [List.length_map, List.length_range, sumGoods_congr (g := fun i => credit C.shape (v i) price (q i)) fun i hi => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl]
      rw [this, hc]
      show C.budget = _; omega
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact credit_nonneg _ _ _ _
    · have := revenue_mono (demand := C.demand) (r := fun _ _ => C.cap) prices
      show 0 ≤ C.budget - revenue C.shape C.demand price
      unfold Cell.budget; omega
  | leave credits back i hi done =>
    rw [done] at hc hf
    refine ⟨?_, ⟨fun x hx => ?_, hf.2⟩, g.tags⟩
    · have := sum_set credits i hi
      show s.escrow - credits.getD i 0 = sumGoods _ _ + back
      rw [this, hc]; simp only [Phase.owes]; omega
    · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hf.1 x hx
      · exact Int.le_refl 0
  | refund credits back done =>
    rw [done] at hc hf
    refine ⟨?_, ⟨hf.1, Int.le_refl 0⟩, g.tags⟩
    show s.escrow - back = sumGoods _ _ + 0
    rw [hc]; simp only [Phase.owes]; omega
  | expire _ waits =>
    rw [waits] at hc
    exact ⟨hc, revenue_nonneg _ _ _, g.tags⟩
  | reclaim back over =>
    rw [over] at hc
    refine ⟨?_, Int.le_refl 0, g.tags⟩
    show s.escrow - back = 0
    rw [hc]; simp only [Phase.owes]; omega

theorem Runs.sound {C : Cell} {s t : State} (h : Runs C s t) (g : Sound C s) : Sound C t := by
  induction h with
  | refl => exact g
  | step now h _ ih => exact ih (h.sound g)

theorem asked_sound (C : Cell) : Sound C (.asked C) := ⟨rfl, trivial, [], rfl, rfl⟩

/-- **The escrow is what the cell owes**, after any run. -/
theorem escrow_is_credits {C : Cell} {s : State} (h : Runs C (.asked C) s) : s.escrow = s.phase.owes C := (h.sound (asked_sound C)).covered

/-- **Every credit is there**, whoever was paid before. -/
theorem credit_is_paid {C : Cell} {s : State} (h : Runs C (.asked C) s) {credits : List Int} {back : Int} (done : s.phase = .cleared credits back)
    {i : Nat} (hi : i < credits.length) (now : Nat) :
    0 ≤ credits.getD i 0 ∧ credits.getD i 0 ≤ s.escrow ∧
      Step C now s ⟨s.book, s.entries, s.escrow - credits.getD i 0, .cleared (credits.set i 0) back⟩ := by
  have g := h.sound (asked_sound C)
  have hc := g.covered
  have hf := g.fair
  rw [done] at hc hf
  have each : ∀ j < credits.length, 0 ≤ credits.getD j 0 := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact hf.1 _ (List.getElem_mem hj)
  have := one_le_sum each hi
  simp only [Phase.owes] at hc
  have := hf.2
  exact ⟨each i hi, by omega, .leave s credits back i hi done⟩

/-- **An ask that nobody answers comes back**: from the deadline on by two acts that wait for nobody. -/
theorem cell_has_an_exit {C : Cell} {s : State} (h : Runs C (.asked C) s) (waits : s.phase = .open_) {now : Nat} (late : C.deadline ≤ now) :
    ∃ t u, Step C now s t ∧ Step C now t u ∧ s.escrow - u.escrow = C.budget ∧ u.escrow = 0 := by
  have hc := escrow_is_credits h
  rw [waits] at hc
  refine ⟨_, _, .expire s late waits, .reclaim _ C.budget rfl, ?_, ?_⟩
  · show s.escrow - (s.escrow - C.budget) = _; omega
  · show s.escrow - C.budget = 0; rw [hc]; simp only [Phase.owes]; omega

/-- **A credential has one plant in a cell.** -/
theorem one_plant_a_credential {C : Cell} {s : State} (h : Runs C (.asked C) s) : (s.entries.map (·.tag)).Nodup := by
  obtain ⟨l, hl, rfl⟩ := (h.sound (asked_sound C)).tags
  exact (Book.actAll_nodup C.scope _ _ _ hl).1

/-- **There are no more plants than credentials that were given out**: `acts` is what the gate's proofs show of whoever brought the entries
(`CredentialGate.admitted_holds_credential`). Otherwise the credentials' hash failed at calls the acts name. -/
theorem no_more_plants_than_enrolled {C : Cell} {s : State} (h : Runs C (.asked C) s) (issuer : C.policy.issuerPkDigest.length = 4)
    (enrolled : PanZk.Pool.PoolSpend.Pool) (acts : List (Act C.policy enrolled C.scope)) (who : acts.map (·.tag) = s.entries.map (·.tag)) :
    s.entries.length ≤ enrolledCount C.policy.dCred enrolled ∨ SybilBreak C.policy enrolled C.scope acts := by
  obtain ⟨l, hl, rfl⟩ := (h.sound (asked_sound C)).tags
  have same : acts.length = s.entries.length := by simpa using congrArg List.length who
  rw [← same]
  exact sybil_bound_by_enrolled_humans C.policy issuer enrolled C.scope acts .empty s.book (by rw [who]; exact hl)

#assert_std_axioms takes_of_provider_rows ProviderExample.tooth_active_sum Offered.column_witness Accepted.dispatch_and_openings Accepted.issues accepted_dispatch clear_at_agreed_totals clear_from_sum_answers
  Offered.answer_at Offered.takes_column tooth_wrong_column any_t_custodians_clear tooth_swapped_key tooth_redirected_payment tooth_tolerance_is_checked tooth_loose_table Step.sound escrow_is_credits credit_is_paid cell_has_an_exit one_plant_a_credential
  no_more_plants_than_enrolled

end PanZk.Zkvm.SolanaSquared.ShieldedDispatch

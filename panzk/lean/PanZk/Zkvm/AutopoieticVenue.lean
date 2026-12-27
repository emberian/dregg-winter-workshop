-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tactics.KernelDecide
import Dsig.Tooth
import PanZk.Zkvm.SolanaSquaredL2
import PanZk.Zkvm.DarkLadderVenue
import PanZk.Zkvm.ScoringDealer
import PanZk.ZkLean.AutonomousBountyLoop

/-!
# `PanZk.Zkvm.AutopoieticVenue`: a venue that people own shares of, and that pays for what it depends on

An account without a key holds the reserves of a venue and an endowment. Two things are proved of it.

**Shares.** Whoever locks reserves gets shares: units of a `DRGRIGHT/v1` sub-asset of the venue's account, which a shielded note holds like any
other asset. A share is a depth of one lot in every bin of the ladder, so `shares` is the depth of the pool at every price. The venue keeps two
running sums, of the fees and of the patronage that each share has earned (`cumFee`, `cumInc`, with 62 bits after the point). A trade moves the
reserves and the sums, and nothing of any holder.

* Shares are one asset for each epoch in which they were issued (`Cohort`). The asset says from where on its holder earns, and nobody has to
  remember it. Whoever joins a cohort after it began pays in what its shares have earned (`join`), so all its shares are alike.
* A share is redeemed in a later epoch than its own, so nobody joins, trades and leaves in one transaction.
* What is paid out is rounded down and what is paid in is rounded up. `shielded_lp_vault_always_solvent`, `shielded_lp_no_dilution_on_join_or_exit`,
  `round_trip_never_profits`.

**The gauge.** The endowment pays for four things that the venue depends on, each by how much of it is missing: depth, by a stream to the shares;
news of other chains; a cheaper circuit, out of a part of the fees; and batches that come in time, out of another part.

* What leaves the endowment in an epoch is within `epochCap`, and `floor` stays (`autopoietic_endowment_conservation_and_reserve_floor`).
* More of a thing missing is a higher reward, and none missing is none (`autopoietic_deficit_monotone_incentive`).
* Only a new finalized tip earns a reward. While the tip stands, any sequence of attempts pays at most one
  tip relay, even across slots and epochs (`relay_no_drip`).
* A batch is paid at most what of its own fee did not go to the shares, so trading with oneself earns nothing (`own_trade_never_profits`).

**What is a parameter.** `Terms.swap` says which trades of the reserves are taken. The ladder's are `Ladder.swap`, whose backing lasts through
joins and exits (`ladder_survives_join`, `ladder_survives_exit`); a scoring dealer's keep its potential (`dealer_floor_survives_fee_split`), and in a venue that takes trades by the dealer's rule every trade does (`dealer_venue_keeps_floor`). `Terms.displays` is the check
of a chain's evidence, and `Terms.checker` that of a cheaper circuit.

**What this does not say.** How much is locked and redeemed is public, and so is the epoch of the shares; who does it is hidden by the note
alone. A holder's share of the reserves is in amounts and not in value: a trade changes what the reserves are made of.
-/

namespace PanZk.Zkvm.AutopoieticVenue

set_option autoImplicit false

open PanZk.Zkvm.SolanaSquared (Key Digest Asset Balances net neg net_append net_neg native subAsset subAssetMsg subAssetMsg_inj subAsset_ne_native)
open PanZk.Zkvm.DarkLadderVenue (Lot cost)
open PanZk.ZkLean.AutonomousBountyLoop (Brain Asks Claim Offer Checker replays demoAsks twoProducts oneProduct ReplayProof demoProof)
open Dsig.Compiler.SlabSupercompile (Same Pass)

/-! ## Rounding -/

/-- `2 ^ 62`, which the kernel does not compute with when it compares two records: it would count to it. -/
opaque oneQ62 : { n : Nat // n = 2 ^ 62 } := ⟨2 ^ 62, rfl⟩

/-- One, with 62 bits after the point. -/
def q62 : Nat := oneQ62.val

theorem q62_eq : q62 = 2 ^ 62 := oneQ62.property

theorem q62_pos : 0 < q62 := by rw [q62_eq]; decide

/-- `a / b`, rounded up. -/
def up (a b : Nat) : Nat := (a + (b - 1)) / b

theorem le_up {a b : Nat} (hb : 0 < b) : a ≤ up a b * b := by
  have h := Nat.div_add_mod (a + (b - 1)) b
  have l := Nat.mod_lt (a + (b - 1)) hb
  rw [Nat.mul_comm] at h
  unfold up
  omega

theorem floor_cross {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) : a / b ≤ c / d := by
  rw [Nat.le_div_iff_mul_le hd]
  refine Nat.le_of_mul_le_mul_right ?_ hb
  calc a / b * d * b = a / b * b * d := Nat.mul_right_comm _ _ _
    _ ≤ a * d := Nat.mul_le_mul_right d (Nat.div_mul_le_self a b)
    _ ≤ c * b := h

/-- Parts rounded down come to no more than the whole. -/
theorem sum_floor_mul (d b : Nat) : ∀ ns : List Nat, (ns.map fun n => n * d / b).sum * b ≤ ns.sum * d
  | [] => by simp
  | n :: ns => by
    have ih := sum_floor_mul d b ns
    have h := Nat.div_mul_le_self (n * d) b
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    omega

/-! ## Shares -/

/-- The shares issued in one epoch, and the two sums from which on they earn. -/
structure Cohort where
  epoch : Nat
  feeStart : Nat
  incStart : Nat
  shares : Nat
  deriving DecidableEq, Repr

/-- What the shares are of: the reserves, and what the shares earned. -/
structure ShieldedLpVault where
  reserves : List Nat
  cohorts : List Cohort := []
  cumFee : Nat := 0
  cumInc : Nat := 0
  feePot : Nat := 0
  incPot : Nat := 0
  deriving DecidableEq, Repr

def total (cs : List Cohort) : Nat := (cs.map (·.shares)).sum

/-- All shares there are, which is the depth of the pool. -/
def ShieldedLpVault.depth (v : ShieldedLpVault) : Nat := total v.cohorts

/-- What `n` shares that earn from `start` on have of a sum `cum`. -/
def earned (cum start n : Nat) : Nat := n * (cum - start) / q62

/-- What `n` shares have of each reserve. -/
def ShieldedLpVault.principal (v : ShieldedLpVault) (n : Nat) : List Nat := v.reserves.map fun x => n * x / v.depth

/-- What all shares have earned, 62 bits after the point. -/
def owed (start : Cohort → Nat) (cum : Nat) (cs : List Cohort) : Nat := (cs.map fun c => c.shares * (cum - start c)).sum

/-- The pots hold what the shares earned. -/
structure Funded (v : ShieldedLpVault) : Prop where
  fee : owed (·.feeStart) v.cumFee v.cohorts ≤ v.feePot * q62
  inc : owed (·.incStart) v.cumInc v.cohorts ≤ v.incPot * q62

theorem owed_cons (start : Cohort → Nat) (cum : Nat) (c : Cohort) (cs : List Cohort) :
    owed start cum (c :: cs) = c.shares * (cum - start c) + owed start cum cs := by simp [owed]

theorem total_cons (c : Cohort) (cs : List Cohort) : total (c :: cs) = c.shares + total cs := by simp [total]

/-- However the shares of each cohort are divided among notes, what the notes have earned is within what all shares have. -/
theorem notes_within (start : Cohort → Nat) (cum : Nat) (notes : Cohort → List Nat) : ∀ cs : List Cohort,
    (∀ c ∈ cs, (notes c).sum ≤ c.shares) → (cs.map fun c => ((notes c).map (earned cum (start c))).sum).sum * q62 ≤ owed start cum cs
  | [], _ => by simp [owed]
  | c :: cs, h => by
    have ih := notes_within start cum notes cs fun x hx => h x (List.mem_cons_of_mem _ hx)
    have one : ((notes c).map (earned cum (start c))).sum * q62 ≤ (notes c).sum * (cum - start c) := sum_floor_mul (cum - start c) q62 (notes c)
    have le := Nat.mul_le_mul_right (cum - start c) (h c List.mem_cons_self)
    rw [owed_cons]
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    omega

theorem notes_total (notes : Cohort → List Nat) : ∀ cs : List Cohort, (∀ c ∈ cs, (notes c).sum ≤ c.shares) → (cs.flatMap notes).sum ≤ total cs
  | [], _ => by simp [total]
  | c :: cs, h => by
    have ih := notes_total notes cs fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h c List.mem_cons_self
    rw [total_cons]
    simp only [List.flatMap_cons, List.sum_append]
    omega

/-- **All notes at once are covered**, whoever holds them and in whatever parts: by each reserve, by the pot of fees and by the pot of patronage. -/
theorem notes_are_covered {v : ShieldedLpVault} (f : Funded v) (some_ : 0 < v.depth) (notes : Cohort → List Nat)
    (circulating : ∀ c ∈ v.cohorts, (notes c).sum ≤ c.shares) :
    (∀ x ∈ v.reserves, ((v.cohorts.flatMap notes).map fun n => n * x / v.depth).sum ≤ x) ∧
      (v.cohorts.map fun c => ((notes c).map (earned v.cumFee c.feeStart)).sum).sum ≤ v.feePot ∧
      (v.cohorts.map fun c => ((notes c).map (earned v.cumInc c.incStart)).sum).sum ≤ v.incPot := by
  refine ⟨fun x _ => ?_, ?_, ?_⟩
  · refine Nat.le_of_mul_le_mul_right ?_ some_
    refine Nat.le_trans (sum_floor_mul x v.depth _) ?_
    rw [Nat.mul_comm x]
    exact Nat.mul_le_mul_right x (notes_total notes v.cohorts circulating)
  · exact Nat.le_of_mul_le_mul_right (Nat.le_trans (notes_within (·.feeStart) v.cumFee notes v.cohorts circulating) f.fee) q62_pos
  · exact Nat.le_of_mul_le_mul_right (Nat.le_trans (notes_within (·.incStart) v.cumInc notes v.cohorts circulating) f.inc) q62_pos

/-! ### Earning -/

theorem owed_grows (start : Cohort → Nat) (cum d : Nat) : ∀ cs : List Cohort, owed start (cum + d) cs ≤ owed start cum cs + total cs * d
  | [] => by simp [owed]
  | c :: cs => by
    have ih := owed_grows start cum d cs
    have h : c.shares * (cum + d - start c) ≤ c.shares * (cum - start c) + c.shares * d := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [owed_cons, owed_cons, total_cons, Nat.add_mul]
    omega

/-- The step of a sum by which `depth` shares have `n` between them. -/
def perShare (n depth : Nat) : Nat := n * q62 / depth

theorem owed_after (start : Cohort → Nat) {cum pot : Nat} {cs : List Cohort} (h : owed start cum cs ≤ pot * q62) (n : Nat) :
    owed start (cum + perShare n (total cs)) cs ≤ (pot + n) * q62 := by
  have g := owed_grows start cum (perShare n (total cs)) cs
  have d := Nat.div_mul_le_self (n * q62) (total cs)
  rw [Nat.mul_comm] at d
  unfold perShare at *
  rw [Nat.add_mul]
  omega

def ShieldedLpVault.earnFee (v : ShieldedLpVault) (n : Nat) : ShieldedLpVault :=
  { v with cumFee := v.cumFee + perShare n v.depth, feePot := v.feePot + n }

def ShieldedLpVault.earnInc (v : ShieldedLpVault) (n : Nat) : ShieldedLpVault :=
  { v with cumInc := v.cumInc + perShare n v.depth, incPot := v.incPot + n }

theorem Funded.earnFee {v : ShieldedLpVault} (f : Funded v) (n : Nat) : Funded (v.earnFee n) := ⟨owed_after _ f.fee n, f.inc⟩
theorem Funded.earnInc {v : ShieldedLpVault} (f : Funded v) (n : Nat) : Funded (v.earnInc n) := ⟨f.fee, owed_after _ f.inc n⟩

/-! ### Joining and leaving -/

/-- The cohort of an epoch, or the one that would begin now. -/
def cohortOf (e cf ci : Nat) : List Cohort → Cohort
  | [] => ⟨e, cf, ci, 0⟩
  | c :: cs => if c.epoch = e then c else cohortOf e cf ci cs

def issue (e cf ci s : Nat) : List Cohort → List Cohort
  | [] => [⟨e, cf, ci, s⟩]
  | c :: cs => if c.epoch = e then { c with shares := c.shares + s } :: cs else c :: issue e cf ci s cs

def retire (e s : Nat) : List Cohort → List Cohort
  | [] => []
  | c :: cs => if c.epoch = e then { c with shares := c.shares - s } :: cs else c :: retire e s cs

theorem total_issue (e cf ci s : Nat) : ∀ cs, total (issue e cf ci s cs) = total cs + s
  | [] => by simp [issue, total]
  | c :: cs => by
    unfold issue
    split
    · simp only [total_cons]; omega
    · simp only [total_cons, total_issue e cf ci s cs]; omega

theorem total_retire (e cf ci s : Nat) : ∀ cs, s ≤ (cohortOf e cf ci cs).shares → total (retire e s cs) + s = total cs
  | [], h => by simp only [cohortOf] at h; simp [retire, total]; omega
  | c :: cs, h => by
    unfold cohortOf at h
    unfold retire
    split
    · rename_i he; rw [ite_eq_left he] at h; simp only [total_cons]; omega
    · rename_i he; rw [ite_eq_right he] at h; have := total_retire e cf ci s cs h; simp only [total_cons]; omega

/-- A sum's start in a cohort, which the number of its shares does not change. -/
structure IsStart (start : Cohort → Nat) : Prop where
  still : ∀ c s, start { c with shares := s } = start c

theorem feeStart_is : IsStart (·.feeStart) := ⟨fun _ _ => rfl⟩
theorem incStart_is : IsStart (·.incStart) := ⟨fun _ _ => rfl⟩

theorem owed_issue {start : Cohort → Nat} (is : IsStart start) (e cf ci s cum : Nat) : ∀ cs,
    owed start cum (issue e cf ci s cs) = owed start cum cs + s * (cum - start (cohortOf e cf ci cs))
  | [] => by
    have := is.still ⟨e, cf, ci, 0⟩ s
    simp only at this
    simp [issue, cohortOf, owed, this]
  | c :: cs => by
    unfold issue cohortOf
    split
    · simp only [owed_cons, is.still, Nat.add_mul]; omega
    · simp only [owed_cons, owed_issue is e cf ci s cum cs]; omega

theorem owed_retire {start : Cohort → Nat} (is : IsStart start) (e cf ci s cum : Nat) : ∀ cs, s ≤ (cohortOf e cf ci cs).shares →
    owed start cum (retire e s cs) + s * (cum - start (cohortOf e cf ci cs)) = owed start cum cs
  | [], h => by simp only [cohortOf, Nat.le_zero] at h; subst h; simp [retire, owed]
  | c :: cs, h => by
    unfold cohortOf at h ⊢
    unfold retire
    split
    · rename_i he
      rw [ite_eq_left he] at h
      have := Nat.mul_le_mul_right (cum - start c) h
      simp only [owed_cons, is.still, Nat.sub_mul]
      omega
    · rename_i he
      rw [ite_eq_right he] at h
      have := owed_retire is e cf ci s cum cs h
      simp only [owed_cons]
      omega

def ShieldedLpVault.cohort (v : ShieldedLpVault) (e : Nat) : Cohort := cohortOf e v.cumFee v.cumInc v.cohorts

/-- What of a sum a newcomer pays in, so that its shares are as those that are there. -/
def buyIn (cum start s : Nat) : Nat := up (s * (cum - start)) q62

/-- `s` shares are issued in epoch `e` for `added` to the reserves. -/
def ShieldedLpVault.joinWith (v : ShieldedLpVault) (e s : Nat) (added : List Nat) : ShieldedLpVault :=
  { v with
    reserves := List.zipWith (· + ·) v.reserves added
    cohorts := issue e v.cumFee v.cumInc s v.cohorts
    feePot := v.feePot + buyIn v.cumFee (v.cohort e).feeStart s
    incPot := v.incPot + buyIn v.cumInc (v.cohort e).incStart s }

/-- What `s` shares cost of each reserve where there are shares. -/
def ShieldedLpVault.price (v : ShieldedLpVault) (s : Nat) : List Nat := v.reserves.map fun x => up (s * x) v.depth

def ShieldedLpVault.join (v : ShieldedLpVault) (e s : Nat) : ShieldedLpVault := v.joinWith e s (v.price s)

/-- `s` shares of the cohort of epoch `e` are redeemed. -/
def ShieldedLpVault.exit (v : ShieldedLpVault) (e s : Nat) : ShieldedLpVault :=
  { v with
    reserves := v.reserves.map fun x => x - s * x / v.depth
    cohorts := retire e s v.cohorts
    feePot := v.feePot - earned v.cumFee (v.cohort e).feeStart s
    incPot := v.incPot - earned v.cumInc (v.cohort e).incStart s }

theorem Funded.joinWith {v : ShieldedLpVault} (f : Funded v) (e s : Nat) (added : List Nat) : Funded (v.joinWith e s added) := by
  constructor
  · show owed _ v.cumFee (issue e v.cumFee v.cumInc s v.cohorts) ≤ (v.feePot + _) * q62
    rw [owed_issue feeStart_is, Nat.add_mul]
    exact Nat.add_le_add f.fee (le_up q62_pos)
  · show owed _ v.cumInc (issue e v.cumFee v.cumInc s v.cohorts) ≤ (v.incPot + _) * q62
    rw [owed_issue incStart_is, Nat.add_mul]
    exact Nat.add_le_add f.inc (le_up q62_pos)

private theorem pot_after {pot rest d : Nat} (h : rest + d ≤ pot * q62) : rest ≤ (pot - d / q62) * q62 := by
  have := Nat.div_mul_le_self d q62
  rw [Nat.sub_mul]
  omega

theorem Funded.exit {v : ShieldedLpVault} (f : Funded v) {e s : Nat} (has : s ≤ (v.cohort e).shares) : Funded (v.exit e s) := by
  constructor
  · refine pot_after ?_
    have := owed_retire feeStart_is e v.cumFee v.cumInc s v.cumFee v.cohorts has
    exact Nat.le_trans (Nat.le_of_eq this) f.fee
  · refine pot_after ?_
    have := owed_retire incStart_is e v.cumFee v.cumInc s v.cumInc v.cohorts has
    exact Nat.le_trans (Nat.le_of_eq this) f.inc

/-- What one share earned is in the pot. -/
theorem earned_in_pot {start : Cohort → Nat} (is : IsStart start) {cum pot e cf ci s : Nat} {cs : List Cohort} (h : owed start cum cs ≤ pot * q62)
    (has : s ≤ (cohortOf e cf ci cs).shares) : earned cum (start (cohortOf e cf ci cs)) s ≤ pot := by
  refine Nat.le_of_mul_le_mul_right ?_ q62_pos
  have a := owed_retire is e cf ci s cum cs has
  have b := Nat.div_mul_le_self (s * (cum - start (cohortOf e cf ci cs))) q62
  unfold earned
  omega

/-! ### Nobody pays for a newcomer or for one who leaves -/

/-- Entry by entry no less. -/
def AtLeast : List Nat → List Nat → Prop
  | [], [] => True
  | x :: xs, y :: ys => x ≤ y ∧ AtLeast xs ys
  | _, _ => False

theorem atLeast_map {f g : Nat → Nat} (h : ∀ x, f x ≤ g x) : ∀ xs : List Nat, AtLeast (xs.map f) (xs.map g)
  | [] => trivial
  | x :: xs => ⟨h x, atLeast_map h xs⟩

theorem zipWith_map_self (f : Nat → Nat) : ∀ xs : List Nat, List.zipWith (· + ·) xs (xs.map f) = xs.map fun x => x + f x
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.zipWith_cons_cons, zipWith_map_self f xs]

theorem join_scale (x s d : Nat) (hd : 0 < d) : x * (d + s) ≤ (x + up (s * x) d) * d := by
  have := le_up (a := s * x) hd
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm x s]
  omega

theorem exit_scale (x s d : Nat) : x * (d - s) ≤ (x - s * x / d) * d := by
  have := Nat.div_mul_le_self (s * x) d
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm x s]
  omega

theorem join_depth (v : ShieldedLpVault) (e s : Nat) (added : List Nat) : (v.joinWith e s added).depth = v.depth + s := total_issue ..

theorem exit_depth {v : ShieldedLpVault} {e s : Nat} (has : s ≤ (v.cohort e).shares) : (v.exit e s).depth = v.depth - s := by
  have : total (retire e s v.cohorts) + s = total v.cohorts := total_retire e v.cumFee v.cumInc s v.cohorts has
  show total (retire e s v.cohorts) = total v.cohorts - s
  omega

/-- **Nobody's shares lose by another's coming or going.** `n` shares of anybody else have no less of each reserve after it than before, and the same
of the fees and the patronage, whatever cohort `c` they are of. -/
theorem shielded_lp_no_dilution_on_join_or_exit (v : ShieldedLpVault) (e s n : Nat) (some_ : 0 < v.depth) (c : Cohort) :
    (AtLeast (v.principal n) ((v.join e s).principal n) ∧
      earned (v.join e s).cumFee c.feeStart n = earned v.cumFee c.feeStart n ∧ earned (v.join e s).cumInc c.incStart n = earned v.cumInc c.incStart n) ∧
    (s ≤ (v.cohort e).shares → s < v.depth → AtLeast (v.principal n) ((v.exit e s).principal n) ∧
      earned (v.exit e s).cumFee c.feeStart n = earned v.cumFee c.feeStart n ∧ earned (v.exit e s).cumInc c.incStart n = earned v.cumInc c.incStart n) := by
  refine ⟨⟨?_, rfl, rfl⟩, fun has rest => ⟨?_, rfl, rfl⟩⟩
  · have r : (v.join e s).principal n = v.reserves.map fun x => n * (x + up (s * x) v.depth) / (v.depth + s) := by
      show ((List.zipWith (· + ·) v.reserves (v.price s)).map fun x => n * x / (v.joinWith e s (v.price s)).depth) = _
      rw [join_depth, ShieldedLpVault.price, zipWith_map_self, List.map_map]; rfl
    rw [r]
    refine atLeast_map (fun x => floor_cross some_ (by omega) ?_) _
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left n (join_scale x s v.depth some_)
  · have r : (v.exit e s).principal n = v.reserves.map fun x => n * (x - s * x / v.depth) / (v.depth - s) := by
      show ((v.reserves.map _).map fun x => n * x / (v.exit e s).depth) = _
      rw [exit_depth has, List.map_map]; rfl
    rw [r]
    refine atLeast_map (fun x => floor_cross some_ (by omega) ?_) _
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left n (exit_scale x s v.depth)

/-- **To join and leave again gains nothing**: `s` shares have no more of a reserve `x`, of the fees and of the patronage than was paid for them. -/
theorem round_trip_never_profits (v : ShieldedLpVault) (s x cum start : Nat) (some_ : 0 < v.depth) :
    s * (x + up (s * x) v.depth) / (v.depth + s) ≤ up (s * x) v.depth ∧ earned cum start s ≤ buyIn cum start s := by
  constructor
  · refine Nat.div_le_of_le_mul ?_
    have := le_up (a := s * x) some_
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm v.depth]
    omega
  · refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm q62]
    exact le_up q62_pos

/-- Shares issued without `buyIn`: the reserves are paid for, and what the cohort earned is not. -/
def ShieldedLpVault.joinUnindexed (v : ShieldedLpVault) (e s : Nat) : ShieldedLpVault :=
  { v.join e s with feePot := v.feePot, incPot := v.incPot }

/-- 100 shares that earned 1000. -/
def earnedThousand : ShieldedLpVault := { reserves := [500, 700], cohorts := [⟨3, 0, 0, 100⟩], cumFee := 10 * q62, feePot := 1000 }

/-- **Without the buy-in a newcomer takes what others earned**: 100 new shares leave with 500 of the 1000 at once if the old ones are redeemed after them, and the
notes together are owed 2000 out of 1000. With it they paid in the 1000 that they take. -/
#tooth tooth_unindexed_join_steals_prior_fees :
    (earned (earnedThousand.joinUnindexed 3 100).cumFee ((earnedThousand.joinUnindexed 3 100).cohort 3).feeStart 200 = 2000 ∧
      (earnedThousand.joinUnindexed 3 100).feePot = 1000 ∧
      earned (earnedThousand.joinUnindexed 3 100).cumFee ((earnedThousand.joinUnindexed 3 100).cohort 3).feeStart 100 = 1000) ∧
    (earnedThousand.join 3 100).feePot = 2000 ∧ buyIn earnedThousand.cumFee (earnedThousand.cohort 3).feeStart 100 = 1000 := by
  have e : ∀ n, earned (10 * q62) 0 n = n * 10 := fun n => by
    unfold earned; rw [Nat.sub_zero, ← Nat.mul_assoc]; exact Nat.mul_div_cancel _ q62_pos
  have b : buyIn (10 * q62) 0 100 = 1000 := by
    unfold buyIn up
    have := q62_eq
    rw [Nat.sub_zero, q62_eq]
  have f : (earnedThousand.join 3 100).feePot = 1000 + buyIn (10 * q62) 0 100 := rfl
  exact ⟨⟨e 200, rfl, e 100⟩, f.trans (by rw [b]), b⟩

/-! ## The ladder that the shares are a depth of -/

/-- A pool of `depth` lots in every bin of `book`: the bins below `k` are sold, and `part` lots of bin `k`. -/
structure Ladder where
  book : List Lot
  depth : Nat
  k : Nat
  part : Nat

def priceAt (book : List Lot) (k : Nat) : Nat := (book[k]?.map (·.price)).getD 0

/-- What was paid for the lots that are sold. -/
def Ladder.quote (l : Ladder) : Nat := l.depth * cost (l.book.take l.k) + l.part * priceAt l.book l.k

/-- The reserves hold every lot that is not sold and all that was paid for the others. -/
def Ladder.Holds (l : Ladder) (base quote : Nat) : Prop := l.depth * (l.book.length - l.k) ≤ base + l.part ∧ l.quote ≤ quote

/-- The same place in the book at another depth. -/
def Ladder.rescale (l : Ladder) (depth : Nat) : Ladder := { l with depth, part := l.part * depth / l.depth }

/-- The reserves change by at least the ratio of the depths, and the pool holds what it has to. -/
theorem rescale_holds {l : Ladder} {base quote base' quote' d : Nat} (h : l.Holds base quote) (some_ : 0 < l.depth)
    (hb : base * d ≤ base' * l.depth) (hq : quote * d ≤ quote' * l.depth) : (l.rescale d).Holds base' quote' := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · show d * (l.book.length - l.k) ≤ base' + l.part * d / l.depth
    have key : (d * (l.book.length - l.k) - base') * l.depth ≤ l.part * d := by
      have := Nat.mul_le_mul_right d h1
      have e : d * (l.book.length - l.k) * l.depth = l.depth * (l.book.length - l.k) * d := by ac_rfl
      rw [Nat.sub_mul, e]
      rw [Nat.add_mul] at this
      omega
    have := (Nat.le_div_iff_mul_le some_).2 key
    omega
  · show d * cost (l.book.take l.k) + l.part * d / l.depth * priceAt l.book l.k ≤ quote'
    refine Nat.le_of_mul_le_mul_right ?_ some_
    have a := Nat.mul_le_mul_right (priceAt l.book l.k) (Nat.div_mul_le_self (l.part * d) l.depth)
    have b := Nat.mul_le_mul_right d h2
    unfold Ladder.quote at b
    rw [Nat.add_mul] at b ⊢
    have e1 : d * cost (l.book.take l.k) * l.depth = l.depth * cost (l.book.take l.k) * d := by ac_rfl
    have e2 : l.part * d / l.depth * priceAt l.book l.k * l.depth = l.part * d / l.depth * l.depth * priceAt l.book l.k := by ac_rfl
    have e3 : l.part * d * priceAt l.book l.k = l.part * priceAt l.book l.k * d := by ac_rfl
    rw [e1, e2]
    omega

theorem ladder_survives_join {l : Ladder} {base quote : Nat} (h : l.Holds base quote) (some_ : 0 < l.depth) (s : Nat) :
    (l.rescale (l.depth + s)).Holds (base + up (s * base) l.depth) (quote + up (s * quote) l.depth) :=
  rescale_holds h some_ (join_scale base s l.depth some_) (join_scale quote s l.depth some_)

theorem ladder_survives_exit {l : Ladder} {base quote : Nat} (h : l.Holds base quote) (some_ : 0 < l.depth) (s : Nat) :
    (l.rescale (l.depth - s)).Holds (base - s * base / l.depth) (quote - s * quote / l.depth) :=
  rescale_holds h some_ (exit_scale base s l.depth) (exit_scale quote s l.depth)

/-- At the edge of a bin the pool is `depth` of the ladder's vaults of one lot a bin. -/
theorem pool_is_vaults {v : DarkLadderVenue.Vault} (b : DarkLadderVenue.Backed v) (depth base quote : Nat) :
    (Ladder.mk v.book depth v.k 0).Holds base quote ↔ (depth : Int) * v.x ≤ base ∧ (depth : Int) * v.y ≤ quote := by
  obtain ⟨_, _, hx, hy⟩ := b
  rw [hx, hy, List.length_drop]
  simp only [Ladder.Holds, Ladder.quote, Nat.zero_mul, Nat.add_zero]
  rw [← Int.natCast_mul, ← Int.natCast_mul, Int.ofNat_le, Int.ofNat_le]

/-- Check the prices in one pass. Equal prices on consecutive lots are allowed. -/
def Ladder.pricesFrom (last : Nat) : List Lot → Bool
  | [] => true
  | a :: rest => decide (last ≤ a.price) && pricesFrom a.price rest

theorem Ladder.pricesFrom_iff (last : Nat) (book : List Lot) :
    pricesFrom last book = true ↔
      DarkLadderVenue.Ordered book ∧ ∀ a ∈ book, last ≤ a.price := by
  induction book generalizing last with
  | nil => simp [pricesFrom, DarkLadderVenue.Ordered]
  | cons a rest ih =>
    rw [pricesFrom, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨le, sorted, lower⟩
      refine ⟨.cons lower sorted, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | h
      · exact le
      · exact Nat.le_trans le (lower b h)
    · rintro ⟨sorted, lower⟩
      obtain ⟨above, tail⟩ := List.pairwise_cons.mp sorted
      exact ⟨lower a List.mem_cons_self, tail, above⟩

/-- At a bin boundary, the unsold base and the sold prefix must account for
the entire book. The signed base check also rules out a cursor past the end. -/
def Ladder.checkVault (v : DarkLadderVenue.Vault) : Bool :=
  pricesFrom 0 v.book && decide (0 ≤ v.x) &&
    decide (v.x + (v.k : Int) = (v.book.length : Int)) &&
    decide (v.y = (cost (v.book.take v.k) : Int))

theorem Ladder.checkVault_iff (v : DarkLadderVenue.Vault) :
    checkVault v = true ↔ DarkLadderVenue.Backed v := by
  simp only [checkVault, Bool.and_eq_true, decide_eq_true_eq, pricesFrom_iff,
    DarkLadderVenue.Backed, List.length_drop]
  constructor
  · rintro ⟨⟨⟨⟨ord, _⟩, pos⟩, eq⟩, paid⟩
    exact ⟨ord, by omega, by omega, paid⟩
  · rintro ⟨ord, bound, eq, paid⟩
    exact ⟨⟨⟨⟨ord, fun _ _ => Nat.zero_le _⟩, by omega⟩, by omega⟩, paid⟩

/-- A checked vault supplies the pool's reserve test at every depth. Its
recorded quote is a minimum among all selections of the same size, including
after any sequence of trades and exits. -/
theorem Ladder.checked_pool {v : DarkLadderVenue.Vault} (ok : checkVault v = true) :
    DarkLadderVenue.Ordered v.book ∧ DarkLadderVenue.Backed v ∧
    ∀ w, DarkLadderVenue.Run v w →
      (∀ ys : List Lot, ys.Sublist w.book → ys.length = w.k → w.y ≤ (cost ys : Int)) ∧
      (∀ depth base quote : Nat, (Ladder.mk w.book depth w.k 0).Holds base quote ↔
        (depth : Int) * w.x ≤ base ∧ (depth : Int) * w.y ≤ quote) := by
  have backed := (checkVault_iff v).mp ok
  refine ⟨backed.1, backed, fun w run => ?_⟩
  have bw := DarkLadderVenue.funded_run backed run
  refine ⟨fun ys sub len => ?_, pool_is_vaults bw⟩
  rw [bw.2.2.2, Int.ofNat_le]
  exact (DarkLadderVenue.prefix_optimal bw.1 w.k bw.2.1).2 ys sub len

/-- Swapping the lots preserves their total cost. A short quote and a
negative balance hiding an excessive cursor are separate refusals. -/
#tooth tooth_checked_pool :
    let v : DarkLadderVenue.Vault := ⟨[⟨0, 10⟩, ⟨1, 20⟩], 2, 0, 30⟩
    Ladder.checkVault v = true ∧
    Ladder.checkVault { v with book := v.book.reverse } = false ∧
    Ladder.checkVault { v with y := 29 } = false ∧
    Ladder.checkVault { v with k := 3, x := -1 } = false := by
  decide

/-- The reserves after the ladder goes from one place to another. -/
def Ladder.swap (a b : Ladder) (base quote base' quote' : Nat) : Prop :=
  b.book = a.book ∧ b.depth = a.depth ∧ base' + a.depth * (a.book.length - a.k) + b.part = base + b.depth * (b.book.length - b.k) + a.part ∧ quote' + a.quote = quote + b.quote

/-- The unsold base after subtracting the part sold in the current bin. -/
def Ladder.unsold (l : Ladder) : Nat := l.depth * (l.book.length - l.k) - l.part

/-- Reserve the unsold amount and all proceeds, with any extra inventory. -/
theorem Ladder.funded (l : Ladder) (x y : Nat) : l.Holds (l.unsold + x) (l.quote + y) := by
  unfold Holds unsold
  constructor <;> omega

/-- Moving the cursor on the same book and depth is a swap when the two
surpluses are carried through. A partial sale must fit the remaining lots. -/
theorem Ladder.move {a b : Ladder} (book : b.book = a.book) (depth : b.depth = a.depth)
    (left : a.part ≤ a.depth * (a.book.length - a.k))
    (right : b.part ≤ b.depth * (b.book.length - b.k)) (x y : Nat) :
    a.swap b (a.unsold + x) (a.quote + y) (b.unsold + x) (b.quote + y) := by
  refine ⟨book, depth, ?_, ?_⟩
  · unfold unsold
    omega
  · omega

theorem Ladder.swap.holds {a b : Ladder} {base quote base' quote' : Nat} (s : a.swap b base quote base' quote') (h : a.Holds base quote) : b.Holds base' quote' := by
  obtain ⟨_, _, h1, h2⟩ := s
  obtain ⟨g1, g2⟩ := h
  constructor <;> omega

/-- **What the reserves are depends on where the ladder is, and not on the way there.** -/
theorem ladder_forgets_the_way {a b b' c : Ladder} {x y x₁ y₁ x₂ y₂ x' y' x'' y'' : Nat} (h₁ : a.swap b x y x₁ y₁) (h₂ : b.swap c x₁ y₁ x' y')
    (g₁ : a.swap b' x y x₂ y₂) (g₂ : b'.swap c x₂ y₂ x'' y'') : x' = x'' ∧ y' = y'' := by
  obtain ⟨_, _, a1, a2⟩ := h₁
  obtain ⟨_, _, b1, b2⟩ := h₂
  obtain ⟨_, _, c1, c2⟩ := g₁
  obtain ⟨_, _, d1, d2⟩ := g₂
  constructor <;> omega

/-! ## What is missing, and what it is worth -/

/-- Nothing up to `grace`, then `perSlot` for each slot, and `cap` at most. -/
structure Curve where
  grace : Nat
  perSlot : Nat
  cap : Nat
  deriving DecidableEq, Repr

def Curve.quote (c : Curve) (t : Nat) : Nat := min (c.perSlot * (t - c.grace)) c.cap

theorem Curve.mono (c : Curve) {a b : Nat} (h : a ≤ b) : c.quote a ≤ c.quote b := by
  have := Nat.mul_le_mul_left c.perSlot (show a - c.grace ≤ b - c.grace by omega)
  unfold Curve.quote; omega

theorem Curve.strict (c : Curve) {a b : Nat} (pays : 0 < c.perSlot) (late : c.grace < b) (h : a < b) (room : c.quote a < c.cap) : c.quote a < c.quote b := by
  have := Nat.mul_lt_mul_of_pos_left (show a - c.grace < b - c.grace by omega) pays
  unfold Curve.quote at *; omega

theorem Curve.healthy (c : Curve) {t : Nat} (h : t ≤ c.grace) : c.quote t = 0 := by
  unfold Curve.quote; rw [Nat.sub_eq_zero_of_le h]; simp

/-- What the shares earn a slot, by how much of `target` is missing. -/
structure DepthCurve where
  target : Nat
  perSlot : Nat
  deriving DecidableEq, Repr

def DepthCurve.quote (c : DepthCurve) (depth : Nat) : Nat := c.perSlot * (c.target - depth) / c.target

theorem DepthCurve.mono (c : DepthCurve) {a b : Nat} (h : a ≤ b) : c.quote b ≤ c.quote a :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

theorem DepthCurve.strict (c : DepthCurve) {a b : Nat} (fine : c.target ≤ c.perSlot) (h : a < b) (thin : a < c.target) : c.quote b < c.quote a := by
  have pos : 0 < c.target := by omega
  have e := Nat.mul_le_mul_left c.perSlot (show c.target - b + 1 ≤ c.target - a by omega)
  rw [Nat.mul_add, Nat.mul_one] at e
  have : c.perSlot * (c.target - b) / c.target + 1 ≤ c.perSlot * (c.target - a) / c.target := by
    rw [← Nat.add_div_right _ pos]
    exact Nat.div_le_div_right (by omega)
  exact this

theorem DepthCurve.healthy (c : DepthCurve) {depth : Nat} (h : c.target ≤ depth) : c.quote depth = 0 := by
  unfold DepthCurve.quote; rw [Nat.sub_eq_zero_of_le h]; simp

/-- A chain that the venue wants news of. A block of it is worth `slotsPerBlock` slots. -/
structure Feed where
  curve : Curve
  slotsPerBlock : Nat
  deriving DecidableEq, Repr

/-- What news of `blocks` blocks earns where the last is `stale` slots old: the quote that it takes away. -/
def Feed.pay (f : Feed) (stale blocks : Nat) : Nat := f.curve.quote stale - f.curve.quote (stale - blocks * f.slotsPerBlock)

/-- At a fixed slot the quote differences telescope. This identity alone says nothing about later slots. -/
theorem relay_in_parts (f : Feed) (stale a b : Nat) : f.pay stale a + f.pay (stale - a * f.slotsPerBlock) b = f.pay stale (a + b) := by
  unfold Feed.pay
  rw [Nat.add_mul, ← Nat.sub_sub]
  have h1 := f.curve.mono (show stale - a * f.slotsPerBlock ≤ stale by omega)
  have h2 := f.curve.mono (show stale - a * f.slotsPerBlock - b * f.slotsPerBlock ≤ stale - a * f.slotsPerBlock by omega)
  omega

/-- News that brings the chain up to date earns the whole quote. -/
theorem relay_whole (f : Feed) {stale blocks : Nat} (h : stale ≤ blocks * f.slotsPerBlock) : f.pay stale blocks = f.curve.quote stale := by
  unfold Feed.pay
  rw [Nat.sub_eq_zero_of_le h, f.curve.healthy (Nat.zero_le _)]; rfl

/-! ## The venue -/

/-- Marks the kinds of shares among the sub-assets of an account. -/
def lpKind (epoch : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ 62 + epoch)

theorem lpKind_inj {a b : Nat} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) (h : lpKind a = lpKind b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [lpKind, BitVec.toNat_ofNat] at this
  omega

/-- The asset that the shares of an epoch are. -/
def lpSubAsset (home : Key) (epoch : Nat) : Asset := subAsset home (lpKind epoch)

/-- What is hashed for the asset names one venue and one epoch. -/
theorem lpSubAsset_msg_inj {h₁ h₂ : Key} {a b : Nat} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) (h : subAssetMsg h₁ (lpKind a) = subAssetMsg h₂ (lpKind b)) :
    h₁ = h₂ ∧ a = b := by
  obtain ⟨e, k⟩ := subAssetMsg_inj h
  exact ⟨e, lpKind_inj ha hb k⟩

theorem lpSubAsset_ne_native (home : Key) (epoch : Nat) : lpSubAsset home epoch ≠ native := subAsset_ne_native _ _

/-- What a venue is, for good. `P` are proofs of cheaper circuits, `E` evidence of other chains. -/
structure Terms (P E : Type) where
  home : Key
  /-- The asset that the shares of an epoch are. -/
  share : Nat → Asset := lpSubAsset home
  /-- The asset of each reserve. -/
  assets : List Asset
  /-- Fees and the pots made of them are in it. -/
  quote : Asset
  /-- The endowment is in it. -/
  reward : Asset
  /-- Of ten thousand parts of a fee, those for a cheaper circuit and those for batches in time. The rest is the shares'. -/
  compileBps : Nat
  keeperBps : Nat
  bpsOk : compileBps + keeperBps ≤ 10000
  /-- Of the endowment, what stays, and what may leave in an epoch. -/
  floor : Nat
  epochCap : Nat
  epochSlots : Nat
  lp : DepthCurve
  feeds : List Feed
  keeper : Curve
  asks : Asks
  checker : Checker asks P
  /-- The highest finalized block of each feed in the receiver's current view. -/
  tip : Nat → Option Nat
  /-- Evidence of a block of a feed. -/
  displays : Nat → Nat → E → Bool
  /-- The trades of the reserves that are taken, at a fee. -/
  swap : List Nat → List Nat → Nat → Bool
  /-- What so many first shares may be paid with. -/
  opens : Nat → List Nat → Bool

/-- The last block known of a chain, and the slot up to which it counts as known. -/
structure Head where
  block : Nat
  clock : Nat
  deriving DecidableEq, Repr

structure Venue where
  vault : ShieldedLpVault
  endowment : Nat := 0
  compilePot : Nat := 0
  keeperPot : Nat := 0
  brain : Brain
  epoch : Nat := 0
  /-- What left the endowment in this epoch. -/
  spent : Nat := 0
  lastSlot : Nat := 0
  lastBatch : Nat := 0
  heads : List Head := []
  /-- What was given to the endowment so far, and what left it. -/
  funded : Nat := 0
  paidOut : Nat := 0

inductive Move (P E : Type) where
  /-- Anybody adds to the endowment. -/
  | fund (n : Nat)
  /-- `shares` for a part of each reserve; `opening` is what the first shares are paid with. -/
  | lock (shares : Nat) (opening : List Nat)
  | burn (epoch shares : Nat)
  | trade (next : List Nat) (fee : Nat)
  | relay (feed block : Nat) (ev : E)
  | compile (offer : Offer P)
  | tick

variable {P E : Type}

/-- What may still leave the endowment in this epoch. -/
def Terms.room (T : Terms P E) (endowment spent : Nat) : Nat := min (T.epochCap - spent) (endowment - T.floor)

/-- What left in the epoch of `slot` before. -/
def Venue.spentAt (T : Terms P E) (s : Venue) (slot : Nat) : Nat := if slot / T.epochSlots = s.epoch then s.spent else 0

/-- What the shares earned of the endowment since the last move. -/
def Venue.stream (T : Terms P E) (s : Venue) (slot : Nat) : Nat :=
  if s.vault.depth = 0 then 0 else min (T.lp.quote s.vault.depth * (slot - s.lastSlot)) (T.room s.endowment (s.spentAt T slot))

/-- First of all in every move, so whoever comes now has nothing of what was earned before. -/
def Venue.touch (T : Terms P E) (s : Venue) (slot : Nat) : Venue :=
  { s with
    vault := s.vault.earnInc (s.stream T slot)
    endowment := s.endowment - s.stream T slot
    epoch := slot / T.epochSlots
    spent := s.spentAt T slot + s.stream T slot
    lastSlot := slot
    paidOut := s.paidOut + s.stream T slot }

def compilePart (T : Terms P E) (fee : Nat) : Nat := fee * T.compileBps / 10000
def keeperPart (T : Terms P E) (fee : Nat) : Nat := fee * T.keeperBps / 10000
def lpPart (T : Terms P E) (fee : Nat) : Nat := fee - compilePart T fee - keeperPart T fee

/-- What whoever brings a batch gets back: more the longer none came, and no more than the part of its fee that is not the shares'. -/
def Venue.rebate (T : Terms P E) (s : Venue) (slot fee : Nat) : Nat :=
  min (min (T.keeper.quote (slot - s.lastBatch)) (s.keeperPot + keeperPart T fee)) (compilePart T fee + keeperPart T fee)

/-- What the relay of a block earns. -/
def Venue.relayPay (T : Terms P E) (s : Venue) (slot : Nat) (f : Feed) (h : Head) (block : Nat) : Nat :=
  min (f.pay (slot - h.clock) (block - h.block)) (T.room s.endowment s.spent)

/-- What a lighter circuit earns. -/
def Venue.prize (T : Terms P E) (s : Venue) (next : Brain) : Nat :=
  min s.compilePot (T.asks.reward * (s.brain.weight T.asks.weights - next.weight T.asks.weights))

def column (as : List Asset) (xs : List Nat) : Balances := List.zipWith (fun a (x : Nat) => (a, Int.ofNat x)) as xs

/-- What `n` shares are paid with: a part of each reserve, or for the first ones what they say. -/
def Venue.payIn (s : Venue) (n : Nat) (opening : List Nat) : List Nat := if s.vault.depth = 0 then opening else s.vault.price n

/-- One move, after `touch`: the venue after it, and what its account takes in. -/
def Venue.act [DecidableEq Key] (T : Terms P E) (slot : Nat) (s : Venue) : Move P E → Option (Venue × Balances)
  | .fund n => some ({ s with endowment := s.endowment + n, funded := s.funded + n }, [(T.reward, (n : Int))])
  | .lock n opening =>
    if n ≠ 0 ∧ (s.payIn n opening).length = s.vault.reserves.length ∧ (s.vault.depth = 0 → T.opens n opening = true) then
      some ({ s with vault := s.vault.joinWith s.epoch n (s.payIn n opening) },
        column T.assets (s.payIn n opening) ++ [(T.quote, (buyIn s.vault.cumFee (s.vault.cohort s.epoch).feeStart n : Int)),
          (T.reward, (buyIn s.vault.cumInc (s.vault.cohort s.epoch).incStart n : Int)), (T.share s.epoch, -(n : Int))])
    else none
  | .burn e n =>
    if n ≠ 0 ∧ e < s.epoch ∧ n ≤ (s.vault.cohort e).shares then
      some ({ s with vault := s.vault.exit e n },
        neg (column T.assets (s.vault.principal n)) ++ [(T.quote, -(earned s.vault.cumFee (s.vault.cohort e).feeStart n : Int)),
          (T.reward, -(earned s.vault.cumInc (s.vault.cohort e).incStart n : Int)), (T.share e, (n : Int))])
    else none
  | .trade next fee =>
    if 0 < s.vault.depth ∧ next.length = s.vault.reserves.length ∧ T.swap s.vault.reserves next fee = true then
      some ({ s with
          vault := { s.vault with reserves := next }.earnFee (lpPart T fee)
          compilePot := s.compilePot + compilePart T fee
          keeperPot := s.keeperPot + keeperPart T fee - s.rebate T slot fee
          lastBatch := slot },
        column T.assets next ++ neg (column T.assets s.vault.reserves) ++ [(T.quote, (fee : Int) - s.rebate T slot fee)])
    else none
  | .relay i block ev =>
    match T.feeds[i]?, s.heads[i]? with
    | some f, some h =>
      if h.block < block ∧ T.tip i = some block ∧ T.displays i block ev = true then
        some ({ s with
            endowment := s.endowment - s.relayPay T slot f h block
            spent := s.spent + s.relayPay T slot f h block
            paidOut := s.paidOut + s.relayPay T slot f h block
            heads := s.heads.set i ⟨block, slot⟩ },
          [(T.reward, -(s.relayPay T slot f h block : Int))])
      else none
    | _, _ => none
  | .compile x =>
    if x.claim.old = s.brain ∧ x.owner = x.claim.finder ∧ T.checker.accepts x.claim x.proof = true then
      some ({ s with brain := x.claim.new, compilePot := s.compilePot - s.prize T x.claim.new }, [(T.quote, -(s.prize T x.claim.new : Int))])
    else none
  | .tick => some (s, [])

def Venue.step [DecidableEq Key] (T : Terms P E) (slot : Nat) (s : Venue) (m : Move P E) : Option (Venue × Balances) :=
  if s.lastSlot ≤ slot then (s.touch T slot).act T slot m else none

/-- A successful relay consumes exactly the receiver's tip and records its arrival slot. -/
theorem relay_step_tip [DecidableEq Key] {T : Terms P E} {s t : Venue} {i slot block : Nat} {ev : E} {d : Balances}
    (ok : s.step T slot (.relay i block ev) = some (t, d)) :
    T.tip i = some block ∧ (∃ h, s.heads[i]? = some h ∧ h.block < block) ∧ t.heads[i]? = some ⟨block, slot⟩ := by
  unfold Venue.step at ok
  split at ok <;> try contradiction
  simp only [Venue.act, show (s.touch T slot).heads = s.heads from rfl] at ok
  split at ok
  · rename_i f h hf hh
    split at ok
    · rename_i guard
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      refine ⟨guard.2.1, ⟨h, hh, guard.1⟩, ?_⟩
      have hi := (List.getElem?_eq_some_iff.mp hh).choose
      simp [List.getElem?_set, hi, Venue.touch]
    · contradiction
  · contradiction

/-- Sum the actual outgoing reward legs of relay attempts on one feed. A refused transaction
leaves the venue untouched, including the stream that would have been paid by `touch`. -/
def relayTotal [DecidableEq Key] (T : Terms P E) (i : Nat) (s : Venue) : List (Nat × Nat × E) → Nat
  | [] => 0
  | (slot, block, ev) :: rest =>
    match s.step T slot (.relay i block ev) with
    | none => relayTotal T i s rest
    | some (t, d) => (-net d T.reward).toNat + relayTotal T i t rest

theorem relay_after_tip [DecidableEq Key] {T : Terms P E} {i tip clock : Nat} {s : Venue}
    (view : T.tip i = some tip) (head : s.heads[i]? = some ⟨tip, clock⟩) (xs : List (Nat × Nat × E)) :
    relayTotal T i s xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨slot, block, ev⟩ := x
    rw [relayTotal]
    split
    · exact ih
    · rename_i t d ok
      obtain ⟨hv, ⟨h, hh, lt⟩, _⟩ := relay_step_tip ok
      cases Option.some.inj (view.symm.trans hv)
      cases Option.some.inj (head.symm.trans hh)
      exact absurd lt (Nat.lt_irrefl _)

/-- At a fixed finalized tip, even attempts at arbitrary different slots and across epoch
boundaries earn either zero or exactly what one tip relay from the original state earns at
its acceptance slot. Earlier blocks, bad proofs and replays cannot increase that payment. -/
theorem relay_no_drip [DecidableEq Key] {T : Terms P E} {i tip : Nat} (view : T.tip i = some tip)
    (s : Venue) (xs : List (Nat × Nat × E)) :
    relayTotal T i s xs = 0 ∨ ∃ slot ev, (slot, tip, ev) ∈ xs ∧
      relayTotal T i s xs = relayTotal T i s [(slot, tip, ev)] := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    obtain ⟨slot, block, ev⟩ := x
    cases ok : s.step T slot (.relay i block ev) with
    | none =>
      simp only [relayTotal, ok]
      rcases ih with zero | ⟨atSlot, e, mem, eq⟩
      · exact Or.inl zero
      · exact Or.inr ⟨atSlot, e, List.mem_cons_of_mem _ mem, eq⟩
    | some result =>
      obtain ⟨t, d⟩ := result
      obtain ⟨hv, _, head⟩ := relay_step_tip ok
      cases Option.some.inj (view.symm.trans hv)
      exact Or.inr ⟨slot, ev, List.mem_cons_self, by simp only [relayTotal, ok, relay_after_tip view head xs]⟩

/-- What the account holds. Of its own shares it holds less than nothing: those that are out (`SolanaSquared.portSolvent`). -/
def issuedOf (share : Nat → Asset) (cs : List Cohort) : Balances := cs.map fun c => (share c.epoch, -(c.shares : Int))

def Venue.holds (T : Terms P E) (s : Venue) : Balances :=
  column T.assets s.vault.reserves ++ [(T.quote, ((s.vault.feePot + s.compilePot + s.keeperPot : Nat) : Int)), (T.reward, ((s.vault.incPot + s.endowment : Nat) : Int))] ++
    issuedOf T.share s.vault.cohorts

/-- Any number of moves by anybody, and what the account took in by them. -/
inductive Run [DecidableEq Key] (T : Terms P E) : Venue → Balances → Venue → Prop where
  | nil (s : Venue) : Run T s [] s
  | cons {s t u : Venue} {slot : Nat} {m : Move P E} {d ds : Balances} (one : s.step T slot m = some (t, d)) (rest : Run T t ds u) : Run T s (d ++ ds) u

structure Good (T : Terms P E) (s : Venue) : Prop where
  shares : Funded s.vault
  cap : s.spent ≤ T.epochCap
  epoch : s.epoch = s.lastSlot / T.epochSlots

theorem Good.genesis (T : Terms P E) (reserves : List Nat) (b : Brain) (heads : List Head) : Good T { vault := { reserves }, brain := b, heads } :=
  ⟨⟨by simp [owed], by simp [owed]⟩, Nat.zero_le _, by simp⟩

/-! ### The books -/

theorem net_column_add (a : Asset) : ∀ (as : List Asset) (xs ys : List Nat), xs.length = ys.length →
    net (column as (List.zipWith (· + ·) xs ys)) a = net (column as xs) a + net (column as ys) a
  | [], _, _, _ => by simp [column, net]
  | _ :: _, [], [], _ => by simp [column, net]
  | b :: as, x :: xs, y :: ys, h => by
    have ih := net_column_add a as xs ys (by simpa using h)
    simp only [column, List.zipWith_cons_cons, net, Int.ofNat_eq_natCast] at ih ⊢
    rw [ih]
    split <;> omega

theorem net_column_split (a : Asset) (f g : Nat → Nat) (h : ∀ x, f x + g x = x) : ∀ (as : List Asset) (xs : List Nat),
    net (column as (xs.map f)) a = net (column as xs) a - net (column as (xs.map g)) a
  | [], _ => by simp [column, net]
  | _ :: _, [] => by simp [column, net]
  | b :: as, x :: xs => by
    have ih := net_column_split a f g h as xs
    have := h x
    simp only [column, List.map_cons, List.zipWith_cons_cons, net, Int.ofNat_eq_natCast] at ih ⊢
    rw [ih]
    split <;> omega

theorem net_issue (share : Nat → Asset) (a : Asset) (e cf ci s : Nat) : ∀ cs,
    net (issuedOf share (issue e cf ci s cs)) a = net (issuedOf share cs) a - if share e = a then (s : Int) else 0
  | [] => by simp only [issue, issuedOf, List.map_cons, List.map_nil, net]; split <;> omega
  | c :: cs => by
    unfold issue
    split
    · rename_i he; subst he; simp only [issuedOf, List.map_cons, net]; split <;> omega
    · have ih := net_issue share a e cf ci s cs
      simp only [issuedOf, List.map_cons, net] at ih ⊢
      rw [ih]; omega

theorem net_retire (share : Nat → Asset) (a : Asset) (e cf ci s : Nat) : ∀ cs, s ≤ (cohortOf e cf ci cs).shares →
    net (issuedOf share (retire e s cs)) a = net (issuedOf share cs) a + if share e = a then (s : Int) else 0
  | [], h => by simp only [cohortOf, Nat.le_zero] at h; subst h; simp [retire, issuedOf, net]
  | c :: cs, h => by
    unfold cohortOf at h
    unfold retire
    split
    · rename_i he; rw [ite_eq_left he] at h; subst he; simp only [issuedOf, List.map_cons, net]; split <;> omega
    · rename_i he
      rw [ite_eq_right he] at h
      have ih := net_retire share a e cf ci s cs h
      simp only [issuedOf, List.map_cons, net] at ih ⊢
      rw [ih]; omega

/-- What a move, or several, keep. -/
structure Kept (T : Terms P E) (s : Venue) (d : Balances) (t : Venue) : Prop where
  good : Good T t
  floor : min s.endowment T.floor ≤ t.endowment
  books : t.endowment + t.paidOut + s.funded = s.endowment + s.paidOut + t.funded
  /-- What left is within the cap of each epoch from the first to the last. -/
  rate : t.paidOut + s.spent + T.epochCap * s.epoch ≤ s.paidOut + t.spent + T.epochCap * t.epoch
  moved : ∀ a, net (t.holds T) a = net (s.holds T) a + net d a
  same : Same s.brain.whole t.brain.whole
  lighter : t.brain.weight T.asks.weights ≤ s.brain.weight T.asks.weights

theorem Kept.refl {T : Terms P E} {s : Venue} (g : Good T s) : Kept T s [] s :=
  ⟨g, Nat.min_le_left _ _, rfl, Nat.le_refl _, fun a => by simp [net], Same.refl _, Nat.le_refl _⟩

theorem Kept.trans {T : Terms P E} {s t u : Venue} {d e : Balances} (a : Kept T s d t) (b : Kept T t e u) : Kept T s (d ++ e) u where
  good := b.good
  floor := by have := a.floor; have := b.floor; omega
  books := by have := a.books; have := b.books; omega
  rate := by have := a.rate; have := b.rate; omega
  moved x := by rw [b.moved, a.moved, net_append]; omega
  same := a.same.trans b.same
  lighter := Nat.le_trans b.lighter a.lighter

theorem stream_le (T : Terms P E) (s : Venue) (slot : Nat) : s.stream T slot ≤ T.room s.endowment (s.spentAt T slot) := by
  unfold Venue.stream; split
  · exact Nat.zero_le _
  · exact Nat.min_le_right _ _

theorem touch_kept {T : Terms P E} {s : Venue} (g : Good T s) {slot : Nat} (h : s.lastSlot ≤ slot) : Kept T s [] (s.touch T slot) := by
  have le := stream_le T s slot
  have cap := g.cap
  have later : s.epoch ≤ slot / T.epochSlots := by rw [g.epoch]; exact Nat.div_le_div_right h
  have sp : s.spentAt T slot ≤ T.epochCap := by unfold Venue.spentAt; split <;> omega
  unfold Terms.room at le
  refine ⟨⟨g.shares.earnInc _, ?_, rfl⟩, ?_, ?_, ?_, ?_, Same.refl _, Nat.le_refl _⟩
  · show s.spentAt T slot + s.stream T slot ≤ T.epochCap; omega
  · show min s.endowment T.floor ≤ s.endowment - s.stream T slot; omega
  · show s.endowment - s.stream T slot + (s.paidOut + s.stream T slot) + s.funded = s.endowment + s.paidOut + s.funded; omega
  · show s.paidOut + s.stream T slot + s.spent + T.epochCap * s.epoch ≤ s.paidOut + (s.spentAt T slot + s.stream T slot) + T.epochCap * (slot / T.epochSlots)
    by_cases e : slot / T.epochSlots = s.epoch
    · rw [show s.spentAt T slot = s.spent from ite_eq_left e, e]; omega
    · have := Nat.mul_le_mul_left T.epochCap (show s.epoch + 1 ≤ slot / T.epochSlots by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  · intro a
    have e : (s.vault.incPot + s.stream T slot + (s.endowment - s.stream T slot) : Nat) = s.vault.incPot + s.endowment := by omega
    simp only [Venue.holds, Venue.touch, ShieldedLpVault.earnInc, e, net, Int.add_zero]

theorem parts_le (T : Terms P E) (fee : Nat) : compilePart T fee + keeperPart T fee ≤ fee := by
  have a := Nat.div_mul_le_self (fee * T.compileBps) 10000
  have b := Nat.div_mul_le_self (fee * T.keeperBps) 10000
  have c := Nat.mul_le_mul_left fee T.bpsOk
  rw [Nat.mul_add] at c
  unfold compilePart keeperPart
  omega

theorem parts_sum (T : Terms P E) (fee : Nat) : lpPart T fee + compilePart T fee + keeperPart T fee = fee := by
  have := parts_le T fee
  unfold lpPart; omega

/-- The first reserve is cash, separate from all three fee pots. The remaining
reserves hold the dealer's inventory in leg order. -/
def dealerReserves (a : ScoringDealer.DealerState) : List Nat :=
  a.cash.toNat :: a.inventory

private theorem net_column_other (a : Asset) :
    ∀ (as : List Asset) (xs : List Nat), a ∉ as → net (column as xs) a = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | b :: as, x :: xs, hn => by
    simp only [List.mem_cons, not_or] at hn
    have h := net_column_other a as xs hn.2
    simp only [column, List.zipWith_cons_cons, net] at h ⊢
    rw [h, ite_eq_right (Ne.symm hn.1)]; rfl

private theorem dealer_quote (q : Asset) (legs : List Asset) (apart : q ∉ legs)
    (a : ScoringDealer.DealerState) (pos : 0 ≤ a.cash) :
    net (column (q :: legs) (dealerReserves a)) q = a.cash := by
  change (if q = q then (a.cash.toNat : Int) else 0) + net (column legs a.inventory) q = _
  rw [if_pos rfl, net_column_other _ _ _ apart]
  omega

/-- Execute the venue trade for an admitted scoring fill. Use the gross debit
to set the cash reserve. The fee belongs to the LP, compiler and keeper pots,
with the rebate paid out of the latter. The price test protects the dealer
even after removing the entire fee from its effective fill. -/
theorem dealer_floor_survives_fee_split [DecidableEq Key] {T : Terms P E} {s : Venue}
    {slot : Nat} (time : s.lastSlot ≤ slot) (depth : 0 < s.vault.depth)
    (price : ScoringDealer.Potential) (κ κ' den : Nat) (a : ScoringDealer.DealerState)
    (f : ScoringDealer.FillWithFee) (stock : s.vault.reserves = dealerReserves a)
    (cash : 0 ≤ a.cash) (floor : 0 ≤ a.potential price)
    (admitFill : f.admissible price κ κ' den a)
    (swap : T.swap s.vault.reserves (dealerReserves (f.fill.next a)) f.fee = true) :
    let b := f.fill.next a
    let back := s.rebate T slot f.fee
    0 ≤ b.potential price ∧ f.fill.debit ≤ a.cash ∧
    ∃ t d, s.step T slot (.trade (dealerReserves b) f.fee) = some (t, d) ∧
      t.vault.reserves = dealerReserves b ∧
      (t.vault.reserves.headD 0 : Int) = (s.vault.reserves.headD 0 : Int) - f.fill.debit ∧
      t.vault.feePot = s.vault.feePot + lpPart T f.fee ∧
      t.vault.cumFee = s.vault.cumFee + perShare (lpPart T f.fee) s.vault.depth ∧
      t.compilePot = s.compilePot + compilePart T f.fee ∧
      t.keeperPot + back = s.keeperPot + keeperPart T f.fee ∧
      t.vault.feePot + t.compilePot + t.keeperPot + back =
        s.vault.feePot + s.compilePot + s.keeperPot + f.fee ∧
      d = column T.assets t.vault.reserves ++ neg (column T.assets s.vault.reserves) ++
        [(T.quote, (f.fee : Int) - back)] ∧
      ∀ legs, T.assets = T.quote :: legs → T.quote ∉ legs →
        net d T.quote = -f.fill.debit + f.fee - back := by
  intro b back
  have debit := ScoringDealer.solvent price a f.fill admitFill.2 floor
  have size : (dealerReserves b).length = s.vault.reserves.length := by
    rw [stock]
    simp [b, dealerReserves, ScoringDealer.Fill.next, ScoringDealer.Fill.nextInventory,
      admitFill.2.1, admitFill.2.2.1]
  have enough : back ≤ s.keeperPot + keeperPart T f.fee :=
    Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  have keep : s.keeperPot + keeperPart T f.fee - back + back =
      s.keeperPot + keeperPart T f.fee := Nat.sub_add_cancel enough
  have sum := parts_sum T f.fee
  refine ⟨Int.le_trans floor (ScoringDealer.potential_step _ _ _ admitFill.2), debit, ?_⟩
  unfold Venue.step
  rw [if_pos time, Venue.act, if_pos (show 0 < (s.touch T slot).vault.depth ∧
    (dealerReserves b).length = (s.touch T slot).vault.reserves.length ∧
    T.swap (s.touch T slot).vault.reserves (dealerReserves b) f.fee = true from ⟨depth, size, swap⟩)]
  refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, keep, ?_, rfl, ?_⟩
  · change ((dealerReserves b).headD 0 : Int) = _
    rw [stock]
    change ((a.cash - f.fill.debit).toNat : Int) = (a.cash.toNat : Int) - f.fill.debit
    omega
  · change s.vault.feePot + lpPart T f.fee + (s.compilePot + compilePart T f.fee) +
      (s.keeperPot + keeperPart T f.fee - back) + back = _
    omega
  · intro legs assets apart
    change net (column T.assets (dealerReserves b) ++ neg (column T.assets s.vault.reserves) ++
      [(T.quote, (f.fee : Int) - back)]) T.quote = _
    have pos : 0 ≤ b.cash := Int.sub_nonneg.mpr debit
    rw [stock, assets, net_append, net_append, net_neg, dealer_quote _ _ apart b pos, dealer_quote _ _ apart a cash]
    simp only [net, ite_true, b, ScoringDealer.Fill.next]
    omega

/-! ### A venue that is a dealer -/

/-- The dealer whose cash and inventory the reserves are. -/
def dealerOf (rs : List Nat) : ScoringDealer.DealerState := ⟨(rs.headD 0 : Nat), rs.tail⟩

/-- The fill between two states of the reserves: of each leg what came or what went, and the cash that left. -/
def dealerFill (cur next : List Nat) (fee : Nat) : ScoringDealer.FillWithFee :=
  ⟨⟨List.zipWith (fun h n => n - h) cur.tail next.tail, List.zipWith (fun h n => h - n) cur.tail next.tail,
    (cur.headD 0 : Int) - (next.headD 0 : Int)⟩, fee⟩

/-- **The trades that a dealer's venue takes**: those that pass the fee and the price of its rule, with some leg of which it has nothing left. These are the tests of `DealerRule.check` on the gross fill. That check
is of a dealer who keeps the fee in cash (`effectiveFill`). Here the fee goes to the three pots, so the reserves move by the gross fill alone. -/
def dealerSwap (R : ScoringDealer.DealerRule) (cur next : List Nat) (fee : Nat) : Bool :=
  decide (0 < cur.length ∧ next.length = cur.length ∧
    ScoringDealer.dispersionFee R.kappa R.kappaPrime R.denominator (dealerFill cur next fee).netDeltaLegs ≤ fee ∧
    (cur.headD 0 : Int) - (next.headD 0 : Int) ≤ R.potential.value next.tail - R.potential.value cur.tail) &&
  next.tail.any (· == 0)

private theorem fill_leads : ∀ (a b : List Nat), b.length = a.length →
    ScoringDealer.Fill.nextInventory a ⟨List.zipWith (fun h n => n - h) a b, List.zipWith (fun h n => h - n) a b, 0⟩ = b
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: a, y :: b, h => by
    have ih := fill_leads a b (Nat.succ.inj h)
    simp only [ScoringDealer.Fill.nextInventory, List.zipWith_cons_cons] at ih ⊢
    rw [ih]
    congr 1
    omega

/-- **It takes admissible fills and no others**: the reserves are a dealer's, the fill between them passes the rule at that dealer, and the new reserves are what the fill leaves. -/
theorem dealerSwap_sound {R : ScoringDealer.DealerRule} {cur next : List Nat} {fee : Nat} (ok : dealerSwap R cur next fee = true) :
    let a := dealerOf cur
    let f := dealerFill cur next fee
    cur = dealerReserves a ∧ f.admissible R.potential R.kappa R.kappaPrime R.denominator a ∧ next = dealerReserves (f.fill.next a) := by
  simp only [dealerSwap, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨some_, len, fees, price⟩, z, mem, rfl⟩ := ok
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_length_pos some_
  obtain ⟨n, ns, rfl⟩ := List.exists_cons_of_length_pos (len ▸ some_)
  have len : ns.length = cs.length := Nat.succ.inj len
  have leads := fill_leads cs ns len
  have lands : (dealerFill (c :: cs) (n :: ns) fee).fill.nextInventory cs = ns := leads
  refine ⟨rfl, ⟨fees, ?_, ?_, fun i hi => ?_, ?_, ?_⟩, ?_⟩
  · simp [dealerFill, dealerOf, len]
  · simp [dealerFill, dealerOf, len]
  · have hi : i < cs.length := hi
    have hn : i < ns.length := len ▸ hi
    simp only [dealerFill, dealerOf, List.tail_cons, ScoringDealer.valueAt, List.getElem?_zipWith, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hn, Option.getD_some]
    omega
  · obtain ⟨j, hj, e⟩ : ∃ (j : Nat) (h : j < ns.length), ns[j] = 0 := List.getElem_of_mem mem
    show ScoringDealer.normalized ((dealerFill (c :: cs) (n :: ns) fee).fill.nextInventory cs)
    rw [lands]
    exact ⟨j, hj, by simp [ScoringDealer.valueAt, List.getElem?_eq_getElem hj, e]⟩
  · show (c : Int) - (n : Int) ≤ R.potential.value ((dealerFill (c :: cs) (n :: ns) fee).fill.nextInventory cs) - R.potential.value cs
    rw [lands]; exact price
  · show n :: ns = ((c : Int) - ((c : Int) - (n : Int))).toNat :: (dealerFill (c :: cs) (n :: ns) fee).fill.nextInventory cs
    rw [lands, show ((c : Int) - ((c : Int) - (n : Int))).toNat = n by omega]

/-- The venue `T` with a dealer for its trades. -/
def Terms.dealing (T : Terms P E) (R : ScoringDealer.DealerRule) : Terms P E := { T with swap := dealerSwap R }

/-- **Every trade that a dealer's venue takes keeps the dealer's floor**, whoever sends it: nothing is assumed of the fill. It is one the rule admits, the dealer had the cash it pays, and the fee is in the three pots
and the rebate, all of it. -/
theorem dealer_venue_keeps_floor [DecidableEq Key] {T : Terms P E} {R : ScoringDealer.DealerRule} {s t : Venue} {slot fee : Nat} {next : List Nat} {d : Balances}
    (floor : 0 ≤ (dealerOf s.vault.reserves).potential R.potential) (ok : s.step (T.dealing R) slot (.trade next fee) = some (t, d)) :
    let a := dealerOf s.vault.reserves
    let f := dealerFill s.vault.reserves next fee
    f.admissible R.potential R.kappa R.kappaPrime R.denominator a ∧ f.fill.debit ≤ a.cash ∧ dealerOf t.vault.reserves = f.fill.next a ∧
      0 ≤ (dealerOf t.vault.reserves).potential R.potential ∧
      t.vault.feePot + t.compilePot + t.keeperPot + s.rebate (T.dealing R) slot fee = s.vault.feePot + s.compilePot + s.keeperPot + fee := by
  intro a f
  have taken : s.lastSlot ≤ slot ∧ 0 < s.vault.depth ∧ dealerSwap R s.vault.reserves next fee = true := by
    unfold Venue.step at ok
    split at ok
    · rename_i time
      simp only [Venue.act] at ok
      split at ok
      · rename_i c; exact ⟨time, c.1, c.2.2⟩
      · cases ok
    · cases ok
  obtain ⟨time, depth, swap⟩ := taken
  obtain ⟨stock, adm, leads⟩ := dealerSwap_sound swap
  have cash : 0 ≤ a.cash := Int.natCast_nonneg _
  obtain ⟨kept, paid, t', d', run, res, _, _, _, _, _, pots, _⟩ := dealer_floor_survives_fee_split (T := T.dealing R) time depth R.potential R.kappa R.kappaPrime R.denominator
    a f stock cash floor adm (by rw [← leads]; exact swap)
  rw [← leads] at run
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans ok))
  have next_ : dealerOf t'.vault.reserves = f.fill.next a := by
    rw [res]
    have pos : 0 ≤ (f.fill.next a).cash := Int.sub_nonneg.mpr paid
    show (⟨((f.fill.next a).cash.toNat : Nat), (f.fill.next a).inventory⟩ : ScoringDealer.DealerState) = _
    rw [Int.toNat_of_nonneg pos]
  exact ⟨adm, paid, next_, by rw [next_]; exact kept, pots⟩

/-- **Trading with oneself earns nothing**, for one who has all the shares too: what comes back to the shares and as the rebate is at most the fee. -/
theorem own_trade_never_profits (T : Terms P E) (s : Venue) (slot fee : Nat) : s.rebate T slot fee + lpPart T fee ≤ fee := by
  have := parts_sum T fee
  have : s.rebate T slot fee ≤ compilePart T fee + keeperPart T fee := Nat.min_le_right _ _
  omega

theorem act_kept [DecidableEq Key] {T : Terms P E} {s t : Venue} (g : Good T s) {slot : Nat} {m : Move P E} {d : Balances} (h : s.act T slot m = some (t, d)) :
    Kept T s d t := by
  cases m with
  | fund n =>
    simp only [Venue.act, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨g.shares, g.cap, g.epoch⟩, by dsimp only; omega, by dsimp only; omega, Nat.le_refl _, fun a => ?_, Same.refl _, Nat.le_refl _⟩
    simp only [Venue.holds, net_append, net]
    split <;> split <;> omega
  | lock n opening =>
    simp only [Venue.act] at h
    split at h
    · rename_i ok
      obtain ⟨_, len, _⟩ := ok
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      generalize s.payIn n opening = added at len ⊢
      refine ⟨⟨g.shares.joinWith _ _ _, g.cap, g.epoch⟩, Nat.min_le_left _ _, rfl, Nat.le_refl _, fun a => ?_, Same.refl _, Nat.le_refl _⟩
      simp only [Venue.holds, ShieldedLpVault.joinWith, net_append, net, net_column_add a T.assets _ _ len.symm, net_issue]
      split <;> split <;> split <;> omega
    · cases h
  | burn e n =>
    simp only [Venue.act] at h
    split at h
    · rename_i ok
      obtain ⟨_, _, has⟩ := ok
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨g.shares.exit has, g.cap, g.epoch⟩, Nat.min_le_left _ _, rfl, Nat.le_refl _, fun a => ?_, Same.refl _, Nat.le_refl _⟩
      have pf := earned_in_pot feeStart_is g.shares.fee has
      have pi := earned_in_pot incStart_is g.shares.inc has
      have within : ∀ x ∈ s.vault.reserves, n * x / s.vault.depth ≤ x := fun x _ => by
        refine Nat.div_le_of_le_mul (Nat.mul_le_mul_right x ?_)
        have : total (retire e n s.vault.cohorts) + n = s.vault.depth := total_retire e s.vault.cumFee s.vault.cumInc n s.vault.cohorts has
        omega
      have split_ : net (column T.assets (s.vault.reserves.map fun x => x - n * x / s.vault.depth)) a =
          net (column T.assets s.vault.reserves) a - net (column T.assets (s.vault.principal n)) a := by
        have : s.vault.reserves.map (fun x => x - n * x / s.vault.depth) = s.vault.reserves.map fun x => x - min x (n * x / s.vault.depth) :=
          List.map_congr_left fun x hx => by have := within x hx; omega
        have q : s.vault.principal n = s.vault.reserves.map fun x => min x (n * x / s.vault.depth) :=
          List.map_congr_left fun x hx => by have := within x hx; omega
        rw [this, q]
        exact net_column_split a _ _ (fun x => by omega) _ _
      have r := net_retire T.share a e s.vault.cumFee s.vault.cumInc n s.vault.cohorts has
      change earned _ (s.vault.cohort e).feeStart n ≤ _ at pf
      change earned _ (s.vault.cohort e).incStart n ≤ _ at pi
      simp only [Venue.holds, ShieldedLpVault.exit, net_append, net, net_neg, split_, r]
      split <;> split <;> split <;> omega
    · cases h
  | trade next fee =>
    simp only [Venue.act] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have parts := parts_sum T fee
      have reb : s.rebate T slot fee ≤ s.keeperPot + keeperPart T fee := Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
      refine ⟨⟨Funded.earnFee (v := { s.vault with reserves := next }) ⟨g.shares.fee, g.shares.inc⟩ _, g.cap, g.epoch⟩, Nat.min_le_left _ _, rfl, Nat.le_refl _, fun a => ?_,
        Same.refl _, Nat.le_refl _⟩
      simp only [Venue.holds, ShieldedLpVault.earnFee, net_append, net, net_neg]
      split <;> split <;> omega
    · cases h
  | relay i block ev =>
    simp only [Venue.act] at h
    split at h
    · rename_i f hd _ _
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have le : s.relayPay T slot f hd block ≤ T.room s.endowment s.spent := Nat.min_le_right _ _
        have cap := g.cap
        unfold Terms.room at le
        generalize s.relayPay T slot f hd block = pay at le ⊢
        refine ⟨⟨g.shares, by dsimp only; omega, g.epoch⟩, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun a => ?_, Same.refl _, Nat.le_refl _⟩
        simp only [Venue.holds, net_append, net]
        split <;> split <;> omega
      · cases h
    · cases h
  | compile x =>
    simp only [Venue.act] at h
    split at h
    · rename_i ok
      obtain ⟨cur, _, acc⟩ := ok
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have holds := T.checker.sound _ _ acc
      have le : s.prize T x.claim.new ≤ s.compilePot := Nat.min_le_left _ _
      refine ⟨⟨g.shares, g.cap, g.epoch⟩, Nat.min_le_left _ _, rfl, Nat.le_refl _, fun a => ?_, cur ▸ holds.same, cur ▸ Nat.le_of_lt holds.lighter⟩
      simp only [Venue.holds, net_append, net]
      split <;> split <;> omega
    · cases h
  | tick =>
    simp only [Venue.act, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .refl g

theorem step_kept [DecidableEq Key] {T : Terms P E} {s t : Venue} (g : Good T s) {slot : Nat} {m : Move P E} {d : Balances} (h : s.step T slot m = some (t, d)) :
    Kept T s d t := by
  unfold Venue.step at h
  split at h
  · rename_i later
    have a := touch_kept g later
    exact a.trans (act_kept a.good h)
  · cases h

theorem Run.kept [DecidableEq Key] {T : Terms P E} {s t : Venue} {d : Balances} (r : Run T s d t) (g : Good T s) : Kept T s d t := by
  induction r with
  | nil => exact .refl g
  | cons one _ ih => have k := step_kept g one; exact k.trans (ih k.good)

/-! ## What holds whatever anybody does -/

/-- **The books balance and the floor stays**, over any moves by anybody in any order:

* the endowment is above `floor`, or where it was; it is what was given less what left; and what left is within `epochCap` for each epoch that the moves are in;
* of every asset, the venue's own shares among them, the account has what it had and what it took in;
* the circuit in force takes what the first one did, and weighs no more. -/
theorem autopoietic_endowment_conservation_and_reserve_floor [DecidableEq Key] {T : Terms P E} {s t : Venue} {d : Balances} (r : Run T s d t) (g : Good T s) :
    (min s.endowment T.floor ≤ t.endowment ∧ t.spent ≤ T.epochCap ∧ t.endowment + t.paidOut + s.funded = s.endowment + s.paidOut + t.funded ∧
      t.paidOut ≤ s.paidOut + T.epochCap * (t.epoch - s.epoch + 1)) ∧
    (∀ a, net (t.holds T) a = net (s.holds T) a + net d a) ∧
    Same s.brain.whole t.brain.whole ∧ t.brain.weight T.asks.weights ≤ s.brain.weight T.asks.weights := by
  have k := r.kept g
  have cap := k.good.cap
  refine ⟨⟨k.floor, cap, k.books, ?_⟩, k.moved, k.same, k.lighter⟩
  have h := k.rate
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_sub]
  omega

/-- **The shares are always covered.** After any moves, let the shares of each cohort be in any notes: what all notes together have, rounded down, is within each
reserve, within the pot of fees and within the pot of patronage. -/
theorem shielded_lp_vault_always_solvent [DecidableEq Key] {T : Terms P E} {s t : Venue} {d : Balances} (r : Run T s d t) (g : Good T s) (some_ : 0 < t.vault.depth)
    (notes : Cohort → List Nat) (circulating : ∀ c ∈ t.vault.cohorts, (notes c).sum ≤ c.shares) :
    (∀ x ∈ t.vault.reserves, ((t.vault.cohorts.flatMap notes).map fun n => n * x / t.vault.depth).sum ≤ x) ∧
      (t.vault.cohorts.map fun c => ((notes c).map (earned t.vault.cumFee c.feeStart)).sum).sum ≤ t.vault.feePot ∧
      (t.vault.cohorts.map fun c => ((notes c).map (earned t.vault.cumInc c.incStart)).sum).sum ≤ t.vault.incPot :=
  notes_are_covered (r.kept g).good.shares some_ notes circulating

/-- The shares of the cohorts whose asset is `a`. -/
def sharesOf (share : Nat → Asset) (cs : List Cohort) (a : Asset) : Nat := total (cs.filter fun c => share c.epoch = a)

theorem net_issuedOf (share : Nat → Asset) (a : Asset) : ∀ cs, net (issuedOf share cs) a = -(sharesOf share cs a : Int)
  | [] => by simp [issuedOf, sharesOf, total, net]
  | c :: cs => by
    have ih := net_issuedOf share a cs
    have e : sharesOf share (c :: cs) a = (if share c.epoch = a then c.shares else 0) + sharesOf share cs a := by
      unfold sharesOf
      rw [List.filter_cons]
      by_cases h : share c.epoch = a <;> simp [h, total]
    show (if share c.epoch = a then -(c.shares : Int) else 0) + net (issuedOf share cs) a = _
    rw [ih, e]
    split <;> omega

/-- **Nobody else makes shares, and none are lost.** In a ledger whose kernel is `SolanaSquared.apply`, where the venue's account has of the asset `a` what its state
says, everybody else together holds the shares that the venue issued in it, one for one, and nobody holds less than none. With `shielded_lp_vault_always_solvent`:
the notes that there are, are covered. -/
theorem lp_holders_have_the_shares {Q : Type} {cfg : SolanaSquared.Config} {be : SolanaSquared.Backend Q} {home : Key} {a : Asset} {cs : List Cohort}
    (own : SolanaSquared.isHomeSubAsset cfg home a = true) (noMint : ∀ k, cfg.assetOf k ≠ a) (_counted : cfg.counted a = true)
    {acts : List (SolanaSquared.Action Q)} {s s' : SolanaSquared.L2State} (run : SolanaSquared.applyAll cfg be s acts = some s') (nd : (s.accounts.map (·.1)).Nodup) (u0 : SolanaSquared.Unminted a s.accounts)
    (ps0 : SolanaSquared.EntriesPortSolvent cfg s.accounts) (sup0 : SolanaSquared.supply s a = 0) (v0 : net s.vault a = 0)
    (port : net (SolanaSquared.heldBy (SolanaSquared.get home s'.accounts)) a = net (issuedOf (lpSubAsset home) cs) a) :
    (∀ e ∈ s'.accounts, e.1 ≠ home → 0 ≤ net e.2.holds a) ∧ SolanaSquared.bearerCirculating home s'.accounts a = sharesOf (lpSubAsset home) cs a := by
  have h := SolanaSquared.subAsset_sole_issuer_backed own noMint run nd u0 ps0 sup0 v0
  refine ⟨h.1, ?_⟩
  rw [h.2, port, net_issuedOf]
  omega

/-- A move that neither issues nor redeems shares. -/
def Move.leavesShares : Move P E → Bool
  | .lock .. | .burn .. => false
  | _ => true

/-- Inspect each port entry separately, before opposite transfers could cancel. -/
theorem no_share_entries [DecidableEq Key] {T : Terms P E} {s t : Venue} {slot : Nat} {m : Move P E} {d : Balances} (h : s.step T slot m = some (t, d))
    (other : m.leavesShares = true) {e : Nat} (mine : T.share e ≠ T.quote ∧ T.share e ≠ T.reward ∧ T.share e ∉ T.assets) :
    t.vault.cohorts = s.vault.cohorts ∧ t.vault.depth = s.vault.depth ∧
    (d.filter fun x => x.1 == T.share e) = [] ∧ net d (T.share e) = 0 := by
  obtain ⟨nq, nr, na⟩ := mine
  have skip : ∀ (as : List Asset) (xs : List Nat), T.share e ∉ as →
      ((column as xs).filter fun x => x.1 == T.share e) = [] ∧
      ((neg (column as xs)).filter fun x => x.1 == T.share e) = [] := by
    intro as
    induction as with
    | nil => exact fun _ _ => ⟨rfl, rfl⟩
    | cons b as ih =>
      intro xs hn
      cases xs with
      | nil => exact ⟨rfl, rfl⟩
      | cons x xs =>
        simp only [List.mem_cons, not_or] at hn
        obtain ⟨a, c⟩ := ih xs hn.2
        simp [neg, column, Ne.symm hn.1] at a c ⊢
        exact ⟨a, c⟩
  unfold Venue.step at h
  split at h
  · cases m with
    | lock => cases other
    | burn => cases other
    | fund n =>
      simp only [Venue.act, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, by simp [Ne.symm nr], by simp only [net, ite_eq_right (Ne.symm nr)]; rfl⟩
    | trade next fee =>
      simp only [Venue.act] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl, by simp [List.filter_append, (skip _ _ na).1, (skip _ _ na).2, Ne.symm nq], by simp only [net_append, net_neg, net, net_column_other _ _ _ na, ite_eq_right (Ne.symm nq)]; rfl⟩
      · cases h
    | relay i block ev =>
      simp only [Venue.act] at h
      split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, rfl, by simp [Ne.symm nr], by simp only [net, ite_eq_right (Ne.symm nr)]; rfl⟩
        · cases h
      · cases h
    | compile x =>
      simp only [Venue.act] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl, by simp [Ne.symm nq], by simp only [net, ite_eq_right (Ne.symm nq)]; rfl⟩
      · cases h
    | tick =>
      simp only [Venue.act, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

/-- A venue observer receives every public post-state and port vector. At the
share port it can even link each individual entry to the holder and note ID
supplied for that move. Two cancelling entries are still two disclosures. -/
def shareEvents (a : Asset) (d : Balances) (note : Key × Digest) : List ((Key × Digest) × Int) :=
  (d.filter fun x => x.1 == a).map fun x => (note, x.2)

abbrev VenueView := Venue × Balances × List ((Key × Digest) × Int)

/-- The observer follows the actual transitions and sees a failure as well.
A private history selects a holder and note ID at each successive step. -/
def observeShares [DecidableEq Key] (T : Terms P E) (e : Nat) :
    Venue → List (Nat × Move P E) → (Nat → Key × Digest) → Option (List VenueView)
  | _, [], _ => some []
  | s, (slot, m) :: rest, notes => do
    let (t, d) ← s.step T slot m
    let later ← observeShares T e t rest (fun i => notes (i + 1))
    return (t, d, shareEvents (T.share e) d (notes 0)) :: later

/-- **Two holder histories have identical venue observations up to a tap-in
or tap-out.** This covers the full ordered trace of successful moves as well
as rejection. It concerns the venue observer, not the external note system. -/
theorem shielded_lp_tap_out_only_privacy [DecidableEq Key] {T : Terms P E} {e : Nat}
    (mine : T.share e ≠ T.quote ∧ T.share e ≠ T.reward ∧ T.share e ∉ T.assets)
    (s : Venue) (ms : List (Nat × Move P E))
    (other : ∀ x ∈ ms, x.2.leavesShares = true) (left right : Nat → Key × Digest) :
    observeShares T e s ms left = observeShares T e s ms right ∧
      ∀ trace, observeShares T e s ms left = some trace →
        ∀ v ∈ trace, v.1.vault.cohorts = s.vault.cohorts ∧ v.1.vault.depth = s.vault.depth ∧
          v.2.2 = [] ∧ net v.2.1 (T.share e) = 0 := by
  induction ms generalizing s left right with
  | nil => simp [observeShares]
  | cons x rest ih =>
    obtain ⟨slot, m⟩ := x
    cases h : s.step T slot m with
    | none => simp [observeShares, h]
    | some r =>
      obtain ⟨t, d⟩ := r
      obtain ⟨coh, dep, absent, zero⟩ := no_share_entries h (other _ List.mem_cons_self) mine
      obtain ⟨eq, clean⟩ := ih t (fun x hx => other x (List.mem_cons_of_mem _ hx))
        (fun i => left (i + 1)) (fun i => right (i + 1))
      have empty : ∀ note, shareEvents (T.share e) d note = [] := by
        intro note
        simp [shareEvents, absent]
      constructor
      · simp [observeShares, h, eq, empty]
      · intro trace ok
        cases tail : observeShares T e t rest (fun i => left (i + 1)) with
        | none => simp [observeShares, h, tail] at ok
        | some vs =>
          simp [observeShares, h, tail, empty] at ok
          subst trace
          intro v hv
          rcases List.mem_cons.1 hv with rfl | mem
          · exact ⟨coh, dep, rfl, zero⟩
          · obtain ⟨c, d', rest'⟩ := clean vs tail _ mem
            exact ⟨c.trans coh, d'.trans dep, rest'⟩

/-- Zero net issuance alone does reveal two note events when the entries
cancel. The observer distinguishes their two possible holders. -/
#tooth tooth_cancelling_shares_reveal_holder :
    let a := 1#64
    let d : Balances := [(a, 2), (a, -2)]
    net d a = 0 ∧ shareEvents a d (0#400, 2#400) ≠ shareEvents a d (1#400, 2#400) := by
  decide

/-- The reward of a lighter circuit before the pot bounds it. -/
def compileQuote (T : Terms P E) (saved : Nat) : Nat := T.asks.reward * saved

/-- **What is missing most pays most, and what is not missing pays nothing.**

1. A thinner pool streams no less to its shares, and more where the stream has an atom for each lot that is missing.
2. A staler feed quotes no less, and more below its cap.
3. A circuit that saves more is quoted more.
4. A batch after a longer silence is quoted no less, and more below the cap.
5. A pool as deep as wanted, a fresh feed, a circuit that saves nothing and a batch in time are quoted nothing. -/
theorem autopoietic_deficit_monotone_incentive (T : Terms P E) (f : Feed) {a b : Nat} (lt : a < b) :
    (T.lp.quote b ≤ T.lp.quote a ∧ (T.lp.target ≤ T.lp.perSlot → a < T.lp.target → T.lp.quote b < T.lp.quote a)) ∧
    (f.curve.quote a ≤ f.curve.quote b ∧ (0 < f.curve.perSlot → f.curve.grace < b → f.curve.quote a < f.curve.cap → f.curve.quote a < f.curve.quote b)) ∧
    (0 < T.asks.reward → compileQuote T a < compileQuote T b) ∧
    (T.keeper.quote a ≤ T.keeper.quote b ∧ (0 < T.keeper.perSlot → T.keeper.grace < b → T.keeper.quote a < T.keeper.cap → T.keeper.quote a < T.keeper.quote b)) ∧
    ((∀ depth, T.lp.target ≤ depth → T.lp.quote depth = 0) ∧ (∀ stale blocks, stale ≤ f.curve.grace → f.pay stale blocks = 0) ∧ compileQuote T 0 = 0 ∧
      ∀ late, late ≤ T.keeper.grace → T.keeper.quote late = 0) := by
  refine ⟨⟨T.lp.mono (Nat.le_of_lt lt), fun fine thin => T.lp.strict fine lt thin⟩, ⟨f.curve.mono (Nat.le_of_lt lt), fun p l r => f.curve.strict p l lt r⟩,
    fun p => Nat.mul_lt_mul_of_pos_left lt p, ⟨T.keeper.mono (Nat.le_of_lt lt), fun p l r => T.keeper.strict p l lt r⟩,
    fun _ h => T.lp.healthy h, fun stale blocks h => ?_, Nat.mul_zero _, fun _ h => T.keeper.healthy h⟩
  unfold Feed.pay
  rw [f.curve.healthy h]; exact Nat.zero_sub _

/-- Among the four, each by itself: where nothing is missing the endowment gives nothing, whatever time passes. -/
theorem zero_waste_at_healthy_steady_state [DecidableEq Key] {T : Terms P E} {s : Venue} (deep : T.lp.target ≤ s.vault.depth) {slot : Nat} (later : s.lastSlot ≤ slot) :
    ∃ t, s.step T slot .tick = some (t, []) ∧ t.endowment = s.endowment ∧ t.paidOut = s.paidOut := by
  have z : s.stream T slot = 0 := by
    unfold Venue.stream
    split
    · rfl
    · rw [T.lp.healthy deep, Nat.zero_mul]; exact Nat.zero_min _
  refine ⟨s.touch T slot, by simp only [Venue.step, ite_eq_left later, Venue.act], ?_, ?_⟩
  · show s.endowment - s.stream T slot = _; rw [z]; rfl
  · show s.paidOut + s.stream T slot = _; rw [z]; rfl

/-! ## A venue from its first share to its last -/

/-- One bin of lots at 3, a feed whose evidence is `true`, and the circuit of `AutonomousBountyLoop`'s example. -/
def demo : Terms ReplayProof Bool where
  home := 9#400
  -- Not `lpSubAsset`, whose hash takes the interpreter too long.
  share := fun e => BitVec.ofNat 64 (2 ^ 63 + e)
  assets := [7#64, native]
  quote := native
  reward := 7#64
  compileBps := 5000
  keeperBps := 1000
  bpsOk := by decide
  floor := 100
  epochCap := 500
  epochSlots := 10
  lp := ⟨40, 40⟩
  feeds := [⟨⟨2, 10, 60⟩, 1⟩]
  keeper := ⟨2, 1, 5⟩
  asks := demoAsks
  checker := replays demoAsks
  tip := fun i => if i = 0 then some 6 else none
  displays := fun _ _ ev => ev
  swap := fun cur next fee => cur.getD 0 0 * 3 + cur.getD 1 0 == next.getD 0 0 * 3 + next.getD 1 0 && decide (10 ≤ fee)
  opens := fun n o => o == [n, 0]

def play (T : Terms ReplayProof Bool) (s : Venue) (ms : List (Nat × Move ReplayProof Bool)) : Option (Venue × Balances) :=
  ms.foldlM (fun (s, d) (slot, m) => (s.step T slot m).map fun (t, e) => (t, d ++ e)) (s, [])

def demoStart : Venue := { vault := { reserves := [0, 0] }, brain := twoProducts, heads := [⟨0, 0⟩] }

/-- The trade routes exactly forty of a hundred fee units to LPs. At slot
zero the keeper receives no rebate. A lock in the same venue, in contrast,
really does reveal a share movement to the observer. -/
#tooth tooth_split_and_lock :
    let s := { demoStart with vault := { reserves := [30, 0], cohorts := [⟨0, 0, 0, 10⟩] } }
    let balance := (s.step demo 0 (.trade [30, 0] 100)).map fun (t, d) =>
      (t.vault.feePot, t.compilePot, t.keeperPot, net d demo.quote)
    let locks := (demoStart.step demo 0 (.lock 10 [10, 0])).map fun (_, d) =>
      shareEvents (demo.share 0) d (11#400, 12#400)
    balance = some (40, 50, 10, 100) ∧ balance ≠ some (39, 51, 10, 100) ∧
      locks = some [((11#400, 12#400), -10)] := by
  intro s balance locks
  refine ⟨rfl, ?_, rfl⟩
  have ok : balance = some (40, 50, 10, 100) := rfl
  rw [ok]
  decide

/-- **The premise that was dropped was needed.** A dealer has ten in cash against a potential of minus five. A venue that takes every trade lets anybody have the ten for nothing, and the floor is gone. With the
dealer's rule that trade is refused, and one that pays for what it takes goes through. -/
#tooth tooth_open_venue_loses_the_floor :
    let rule : ScoringDealer.DealerRule := ⟨⟨fun _ => -5, fun _ _ _ => by omega⟩, 1, 1, 10000, fun _ => ScoringDealer.founded 0 0⟩
    let s := { demoStart with vault := { reserves := [10, 0], cohorts := [⟨0, 0, 0, 10⟩] } }
    let after := fun (T : Terms ReplayProof Bool) (next : List Nat) => (s.step T 0 (.trade next 100)).map fun x => decide (0 ≤ (dealerOf x.1.vault.reserves).potential rule.potential)
    0 ≤ (dealerOf s.vault.reserves).potential rule.potential ∧ after { demo with swap := fun _ _ _ => true } [0, 0] = some false ∧
      after (demo.dealing rule) [0, 0] = none ∧ after (demo.dealing rule) [12, 0] = some true := by
  intro rule s after
  exact ⟨by decide, rfl, by kernel_decide, by kernel_decide⟩

/-- After epoch zero, redeeming ten shares actually discloses the note.
Switching only the holder changes the observed burn. -/
#tooth tooth_burn_distinguishes_holders :
    let s := { demoStart with vault := { reserves := [10, 0], cohorts := [⟨0, 0, 0, 10⟩] } }
    let seen := fun owner => observeShares demo 0 s [(11, .burn 0 10)] (fun _ => (owner, 12#400))
    let links := fun (trace : Option (List VenueView)) => trace.map (fun vs => vs.flatMap fun v => v.2.2)
    links (seen 11#400) = some [((11#400, 12#400), 10)] ∧
      links (seen 13#400) = some [((13#400, 12#400), 10)] ∧ seen 11#400 ≠ seen 13#400 := by
  intro s seen links
  have left : links (seen 11#400) = some [((11#400, 12#400), 10)] := rfl
  have right : links (seen 13#400) = some [((13#400, 12#400), 10)] := rfl
  refine ⟨left, right, fun same => ?_⟩
  rw [same, right] at left
  exact (by decide : (some [((13#400, 12#400), (10 : Int))]) ≠ some [((11#400, 12#400), 10)]) left

/-- Someone endows it; 20 shares are locked at slot 1 and 10 more at slot 3; a trade at a fee of 100; news; a lighter circuit; and all shares are redeemed in the next epoch. -/
def demoMoves : List (Nat × Move ReplayProof Bool) :=
  [(0, .fund 1000), (1, .lock 20 [20, 0]), (3, .lock 10 []), (3, .trade [25, 15] 100), (6, .relay 0 6 true),
    (6, .compile ⟨7#400, ⟨twoProducts, oneProduct, 7#400⟩, demoProof⟩), (11, .burn 0 20), (11, .burn 0 10)]

-- 40 of the endowment to the shares by slot 3, 30 more by slot 6 and 50 by slot 11; 40 for news of a feed that was 6 slots old; and what the account took in is what it holds.
#guard ((play demo demoStart demoMoves).map fun (t, _) => (t.endowment, t.paidOut, t.vault.depth, t.vault.reserves, t.heads)) == some (840, 160, 0, [0, 0], [⟨6, 6⟩])
#guard (play demo demoStart demoMoves).all fun (t, d) =>
  [7#64, native, demo.share 0].all fun a => net (t.holds demo) a == net (demoStart.holds demo) a + net d a
-- Shares of the epoch that is not over, a trade below its fee, evidence that is not, news that is old, and more shares than there are.
#guard (play demo demoStart (demoMoves.take 4 ++ [(5, .burn 0 1)])).isNone
#guard (play demo demoStart (demoMoves.take 3 ++ [(3, .trade [25, 15] 9)])).isNone
#guard (play demo demoStart (demoMoves.take 4 ++ [(5, .relay 0 5 true)])).isNone
#guard (play demo demoStart (demoMoves.take 4 ++ [(6, .relay 0 6 false)])).isNone
#guard (play demo demoStart (demoMoves.take 5 ++ [(7, .relay 0 6 true)])).isNone
#guard (play demo demoStart (demoMoves.take 6 ++ [(11, .burn 0 31)])).isNone

#assert_std_axioms fill_leads q62_eq q62_pos le_up floor_cross sum_floor_mul owed_cons total_cons notes_within notes_total notes_are_covered owed_grows owed_after
  Funded.earnFee Funded.earnInc total_issue total_retire feeStart_is incStart_is owed_issue owed_retire Funded.joinWith pot_after Funded.exit earned_in_pot
  atLeast_map zipWith_map_self join_scale exit_scale join_depth exit_depth shielded_lp_no_dilution_on_join_or_exit round_trip_never_profits
  tooth_unindexed_join_steals_prior_fees rescale_holds ladder_survives_join ladder_survives_exit pool_is_vaults Ladder.funded Ladder.move Ladder.swap.holds
  Ladder.pricesFrom_iff Ladder.checkVault_iff Ladder.checked_pool tooth_checked_pool
  ladder_forgets_the_way net_column_other dealer_quote dealer_floor_survives_fee_split dealerSwap_sound dealer_venue_keeps_floor tooth_open_venue_loses_the_floor tooth_split_and_lock tooth_burn_distinguishes_holders Curve.mono Curve.strict Curve.healthy DepthCurve.mono DepthCurve.strict DepthCurve.healthy
  relay_in_parts relay_whole relay_step_tip relay_after_tip relay_no_drip lpKind_inj lpSubAsset_msg_inj lpSubAsset_ne_native Good.genesis net_column_add net_column_split net_issue net_retire
  Kept.refl Kept.trans stream_le touch_kept parts_le parts_sum own_trade_never_profits act_kept step_kept Run.kept
  autopoietic_endowment_conservation_and_reserve_floor shielded_lp_vault_always_solvent net_issuedOf lp_holders_have_the_shares
  no_share_entries shielded_lp_tap_out_only_privacy tooth_cancelling_shares_reveal_holder autopoietic_deficit_monotone_incentive zero_waste_at_healthy_steady_state

end PanZk.Zkvm.AutopoieticVenue

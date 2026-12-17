import Coordination.Application

/-!
How much extra collateral buys a transferable floor while a 64-slot book
is still unresolved? Every account keeps the upside of its original
entitlement. At completion a holder receives the difference, if positive.
Expiry is a separate whole-book outcome paying the original refunds.

This file prices an explicit change to the contract. Advancing a claim
requires the authority to consume the corresponding part of its eventual
payout. A quote alone does not create that authority or reserve funds.
-/
namespace Coordination.Advance
open Coordination.Circuit Coordination.Application
open Dsig.Piop
set_option autoImplicit false

variable {n : Nat}

def gap (f x : Accounts) (a : Asset) := total (minus f x) a

/-- Accounting identity for one realized book. Positive excess above a
    floor stays with its original owner. -/
theorem cash (f x : Accounts) (a : Asset) :
    total f a + total (minus x f) a = total x a + gap f x a := by
  simp only [gap,total,minus]
  omega

theorem owner_right (f x : Accounts) (i : Owner) (a : Asset) :
    f i a + minus x f i a = max (x i a) (f i a) := by
  simp only [minus]
  omega

def funded (p : Book n) (f x : Accounts) (a : Asset) (r : Nat) :=
  total f a + total (minus x f) a ≤ total (Circuit.reserve p) a + r

theorem price (p : Book n) (f x : Accounts) (a : Asset) (r : Nat)
    (conserved : total x a = total (Circuit.reserve p) a) :
    funded p f x a r ↔ gap f x a ≤ r := by
  unfold funded
  rw [cash,conserved]
  omega

/-- The six selector bits of ONE slot. A shared selector is reused on
    every leg of its payer that names that plane. -/
abbrev Profile := Owner → Fin 2 → Bool

def ballot (w : Witness) (l : Lane) : Profile :=
  fun i b => wireBit w ((i.val*8+b.val)*64+l.val)

def uniform (s : Profile) : Witness := fun k =>
  let i : Owner := ⟨(k / 512) % 3, by omega⟩
  let b : Fin 2 := ⟨(k / 64) % 2, by omega⟩
  Fp61.ofNat (s i b).toNat

theorem roundtrip (s : Profile) (l : Lane) : ballot (uniform s) l = s := by
  funext i b
  have e : ((i.val*8+b.val)*64+l.val) / 512 % 3 = i.val := by omega
  have g : ((i.val*8+b.val)*64+l.val) / 64 % 2 = b.val := by omega
  simp only [ballot, wireBit, uniform, e, g]
  cases s i b <;> decide

theorem same_lane (p : Book n) {w v : Witness} {l m : Lane}
    (same : ballot w l = ballot v m) :
    pile p l w = pile p m v := by
  have hg : policies p w l = policies p v m := by
    funext j
    have hs := congrFun (congrFun same (p j).payer) (p j).selector
    simp only [ballot] at hs
    simp only [policies,selectorWire,hs]
    rfl
  funext i a
  simp only [pile,outcome,hg]

def batch (p : Book n) (s : Profile) : Accounts :=
  fun i a => 64 * pile p 0 (uniform s) i a

theorem repeated (p : Book n) (s : Profile) :
    amount p (uniform s) = batch p s := by
  funext i a
  rw [amount_eq]
  have h (l : Lane) : pile p l (uniform s) = pile p 0 (uniform s) :=
    same_lane p ((roundtrip s l).trans (roundtrip s 0).symm)
  have const_sum (k : Nat) (ls : List Lane) : (ls.map (fun _ => k)).sum = ls.length * k := by
    induction ls with
    | nil => simp
    | cons k1 rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; rw [Nat.succ_mul rest.length, Nat.add_comm]
  simp only [h, const_sum, List.length_finRange, batch]

private theorem add_gap (x y s t : Nat) :
    (s+1)*x - 64*(y+t) ≤ (x-64*y) + (s*x-64*t) := by
  rw [Nat.succ_mul]
  omega

/-- Discrete convexity without divisions. Sum the 64 homogeneous bounds
    and then cancel the common factor. -/
private theorem accumulate (f : Accounts) (a : Asset) (r : Nat)
    (b : Lane → Accounts) (covered : ∀ l, gap f (fun i a => 64 * b l i a) a ≤ r)
    (ls : List Lane) :
    let deficit := fun (i : Owner) => ls.length * f i a - 64 * (ls.map (fun l => b l i a)).sum
    deficit 0 + deficit 1 + deficit 2 ≤ ls.length * r := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have h := covered l
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (add_gap ..) (add_gap ..)) (add_gap ..))
    simp only [gap,total,minus] at h
    rw [Nat.succ_mul ls.length r]
    rw [Nat.add_comm _ r]
    apply Nat.le_trans _ (Nat.add_le_add h ih)
    exact Nat.le_of_eq (by ac_rfl)

theorem homogeneous (p : Book n) (f : Accounts) (a : Asset) (r : Nat) :
    (∀ w, gap f (amount p w) a ≤ r) ↔ ∀ s, gap f (batch p s) a ≤ r := by
  constructor
  · intro all s
    rw [← repeated]
    exact all _
  · intro cover w
    have one (l : Lane) : gap f (fun i a => 64 * pile p l w i a) a ≤ r := by
      have h : pile p l w = pile p 0 (uniform (ballot w l)) :=
        same_lane p (roundtrip _ _).symm
      rw [h]
      exact cover _
    have h := accumulate f a r (fun l => pile p l w) one (List.finRange 64)
    simp only [List.length_finRange] at h
    simp only [gap,total,minus,amount_eq]
    omega

/-- The publicly priceable mandate spans all selector programs and the
    timeout outcome. This models one asset at a time, with no exchange. -/
def quote (p : Book n) (f : Accounts) (a : Asset) (r : Nat) :=
  gap f (Circuit.reserve p) a ≤ r ∧ ∀ s, gap f (batch p s) a ≤ r

theorem exact (p : Book n) (f : Accounts) (a : Asset) (r : Nat) :
    quote p f a r ↔
      funded p f (Circuit.reserve p) a r ∧ ∀ w, funded p f (amount p w) a r := by
  rw [quote,← homogeneous,price _ _ _ _ _ rfl]
  exact and_congr_right fun _ => forall_congr' fun w =>
    (price _ _ _ _ _ (conserve p w a)).symm

/-- Apply the quote to the actual values recovered from the Lean row
    evaluator. The seal pins and a satisfying witness are inputs. -/
theorem spendable (p : Book n) (f : Accounts) (a : Asset) (r : Nat)
    (ok : quote p f a r) (report : Masked) (pins : Pins) (w : Witness)
    (small : n ≤ 6)
    (satisfies : Dsig.DarkCoord.evalR1csTape (Circuit.compile p report pins) w = true) :
    funded p f (recover report w) a r := by
  have h : recover report w = amount p w :=
    funext fun i => funext (Circuit.sound p report pins w small satisfies i)
  rw [h]
  exact ((exact ..).mp ok).2 w

end Coordination.Advance

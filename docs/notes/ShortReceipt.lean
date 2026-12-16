-- SPDX-License-Identifier: Apache-2.0 OR MIT
import DurableEffect
import Dsig.Tactics.StdAxioms

/-!
The last seven bytes of a live, independently authenticated short-close
marker. The first 145 bytes, PDA and agreeing lease are fixed by the caller.
Model byte values as naturals and reject out-of-range wire fields.
The signed D12 test separately exercises bank rollback and ownership.
-/
namespace ShortReceipt
open DurableEffect
open DurableEffect.ShortLease (Role)
set_option autoImplicit false

structure Record where
  tick : Nat
  first : Nat
  deriving DecidableEq, Repr

def pack (r : Record) : List Nat :=
  [116, 1, r.tick, r.first % 256, r.first / 256 % 256,
   r.first / 65536 % 256, r.first / 16777216 % 256]

def read (b : List Nat) : Option Record :=
  match b with
  | [op, v, t, a, b, c, d] =>
    let i := a + 256*b + 65536*c + 16777216*d
    if op = 116 ∧ v = 1 ∧ t ≤ 16 ∧ a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 256 ∧ 0 < i
      then some ⟨t,i⟩ else none
  | _ => none

theorem roundtrip (r : Record) (ht : r.tick ≤ 16) (hp : 0 < r.first)
    (hi : r.first < 4294967296) : read (pack r) = some r := by
  rcases r with ⟨t,i⟩
  simp only [read, pack] at *
  split
  · congr 2 <;> omega
  · rename_i denied
    apply False.elim
    apply denied
    exact ⟨trivial,trivial,ht,Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),by omega⟩

theorem canonical (bytes : List Nat) (r : Record) (ok : read bytes = some r) :
    pack r = bytes ∧ r.tick ≤ 16 ∧ 0 < r.first ∧ r.first < 4294967296 := by
  unfold read at ok
  split at ok
  · dsimp only at ok
    split at ok
    · cases ok
      simp [pack] <;> omega
    · contradiction
  · contradiction

structure Lease where
  price : Nat
  ticks : Nat
  index : Nat
  expiry : Nat
  positive : price > 0
  nonempty : ticks > 0
  cap : ticks ≤ 16
  fits : price * ticks < 18446744073709551616

def count (l : Lease) (r : Record) :=
  if r.tick = 0 ∨ r.tick = l.ticks then 1 else 2

def allowed (l : Lease) (slot : Nat) (r : Record) : Prop :=
  r.tick ≤ l.ticks ∧ (r.tick = 0 → l.expiry ≤ slot) ∧
    l.index < r.first ∧ r.first + count l r ≤ 16777216

def amount (l : Lease) (r : Record) : Role → Nat
  | .worker => l.price * r.tick
  | .buyer => l.price*l.ticks - l.price*r.tick

def position (l : Lease) (r : Record) (q : Role) : Option Nat :=
  if amount l r q = 0 then none else
  match q with
  | .worker => some r.first
  | .buyer => some (if r.tick = 0 then r.first else r.first+1)

variable {l : Lease} {slot : Nat} {r : Record}

theorem conservation (h : allowed l slot r) :
    amount l r .worker + amount l r .buyer = l.price*l.ticks ∧
    amount l r .worker < 18446744073709551616 ∧
    amount l r .buyer < 18446744073709551616 := by
  have a := Nat.mul_le_mul_left l.price h.1
  have b := l.fits
  simp only [amount]
  omega

theorem locations (h : allowed l slot r) :
    (position l r .worker, position l r .buyer) =
      if r.tick = 0 then (none, some r.first)
      else if r.tick = l.ticks then (some r.first, none)
      else (some r.first, some (r.first + 1)) := by
  have pos := l.positive
  have full := Nat.mul_pos pos l.nonempty
  by_cases z : r.tick = 0
  · simp [position, amount, z, Nat.ne_of_gt full]
  have earned := Nat.mul_pos pos (Nat.pos_of_ne_zero z)
  by_cases f : r.tick = l.ticks
  · simp [position, amount, f, Nat.ne_of_gt full, Nat.ne_of_gt l.nonempty]
  have rem := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_ne h.1 f) pos
  simp [position, amount, z, f, Nat.ne_of_gt earned, Nat.ne_of_gt (Nat.sub_pos_of_lt rem)]

theorem locate_in_range (h : allowed l slot r) (q : Role) (i : Nat)
    (atIndex : position l r q = some i) :
    l.index < i ∧ i < r.first + count l r ∧ i < 16777216 := by
  have eq := locations h
  have hi := h.2.2.1
  have cap := h.2.2.2
  unfold count at *
  by_cases z : r.tick = 0
  · simp [z] at eq cap ⊢
    cases q <;> simp [eq.1,eq.2] at atIndex <;> omega
  by_cases f : r.tick = l.ticks
  · simp only [ite_eq_right z, ite_eq_left f, ite_eq_left (Or.inr f), Prod.mk.injEq] at eq cap ⊢
    cases q <;> simp [eq.1,eq.2] at atIndex <;> omega
  simp [z,f] at eq cap ⊢
  cases q <;> simp [eq.1,eq.2] at atIndex <;> omega

/-- Concrete reader with no classical choice. It works for every eligible
lease and funding index, including all partial ticks, exact fill and timeout. -/
theorem durable (l : Lease) (slot : Nat) :
    Adequate (fun x : {r // allowed l slot r} => pack x.val)
      (fun x => amount l x.val) (fun x q i => i = position l x.val q) := by
  refine ⟨fun b q => (read b).map fun t => (amount l t q, position l t q), ?_⟩
  rintro ⟨r,ok⟩ q
  have bounds := ok.2.2
  have tick := Nat.le_trans ok.1 l.cap
  have recover := roundtrip r tick (by omega) (by omega)
  exact ⟨position l r q, by simp [recover], rfl⟩

end ShortReceipt

namespace ShortReceipt
open DurableEffect.ShortLease (Role)
set_option autoImplicit false

instance (l : Lease) (s : Nat) (r : Record) : Decidable (allowed l s r) := by
  unfold allowed
  infer_instance

def observe (l : Lease) (slot : Nat) (bytes : List Nat) : Option Record := do
  let r ← read bytes
  if allowed l slot r then return r else none

/-- Exact admission equivalence on the suffix, once the funded lease and
authenticated prefix have been matched. No caller-supplied amount or index. -/
theorem observe_iff (l : Lease) (slot : Nat) (bytes : List Nat) (r : Record) :
    observe l slot bytes = some r ↔ bytes = pack r ∧ allowed l slot r := by
  constructor
  · intro h
    cases he : read bytes with
    | none => simp [observe,he] at h
    | some t =>
      by_cases ha : allowed l slot t
      · have et : t = r := by simpa [observe,he,ha] using h
        subst t
        exact ⟨(canonical _ _ he).1.symm,ha⟩
      · simp [observe,he,ha] at h
  · rintro ⟨rfl,ha⟩
    have bounds := ha.2.2
    have hr := roundtrip r (Nat.le_trans ha.1 l.cap) (by omega) (by omega)
    simp [observe,hr,ha]

/-- A successful close can occupy the last slot only if a single note
survives zero suppression. A partial fill must still fit the buyer. -/
theorem last_slot (l : Lease) (slot t : Nat) (h : allowed l slot ⟨t,16777215⟩) :
    t = 0 ∨ t = l.ticks := by
  have fits := h.2.2.2
  simp only [count] at fits
  split at fits <;> omega

theorem at_expiry (l : Lease) (i s : Nat) (after : l.index < i) (space : i < 16777216) :
    observe l s (pack ⟨0,i⟩) = some ⟨0,i⟩ ↔ l.expiry ≤ s := by
  rw [observe_iff]
  simp [allowed,count,after]
  omega

/-- Given fixed owner and membership checks, an unknown status is
different from a confirmed absent spend marker. -/
def usableIndex (l : Lease) (slot : Nat) (b : List Nat) (q : Role)
    (spent : Nat → Option Bool) : Option Nat := do
  let r ← observe l slot b
  let i ← position l r q
  if spent i = some false then return i else none

theorem spendable_iff (l : Lease) (slot : Nat) (b : List Nat) (q : Role)
    (spent : Nat → Option Bool) (i : Nat) :
    usableIndex l slot b q spent = some i ↔
    ∃ r, b = pack r ∧ allowed l slot r ∧ position l r q = some i ∧ spent i = some false := by
  simp only [← and_assoc]
  have join (r : Record) := observe_iff l slot b r
  simp only [← join]
  cases he : observe l slot b with
  | none => simp [usableIndex,he]
  | some r =>
    cases hp : position l r q with
    | none => simp [usableIndex,he,hp]
    | some j =>
      by_cases h : spent j = some false
      · simp [usableIndex,he,hp,h]; exact fun e => e ▸ h
      · simp [usableIndex,he,hp,h]; intro e; subst j; exact h

/-- The caller authenticates the marker against the deployment and
the fixed funded lease. A separate owner check and authenticated path
associate the actual note with this role and index in the same bank.
The oracle only has to be sound when it returns a definite negative. -/
theorem entitlement {l : Lease} {slot i : Nat} {b : List Nat} {r : Record}
    {q : Role} {spent : Nat → Option Bool}
    (owns : Role → Nat → Nat → Prop) (unspent : Nat → Prop)
    (auth : b = pack r ∧ allowed l slot r)
    (membership : ∀ j, position l r q = some j → owns q j (amount l r q))
    (fresh : ∀ j, spent j = some false → unspent j)
    (use : usableIndex l slot b q spent = some i) :
    owns q i (amount l r q) ∧ unspent i ∧ 0 < amount l r q ∧
    amount l r .worker + amount l r .buyer = l.price*l.ticks ∧
    l.index < i ∧ i < 16777216 := by
  obtain ⟨t,wire,ok,atPos,status⟩ := (spendable_iff l slot b q spent i).mp use
  have live := (observe_iff l slot b r).mpr auth
  have same := (observe_iff l slot b t).mpr ⟨wire,ok⟩
  have eq : t = r := Option.some.inj (same.symm.trans live)
  subst t
  obtain ⟨lo,_,hi⟩ := locate_in_range ok q i atPos
  refine ⟨membership i atPos, fresh i status, ?_, (conservation ok).1, lo, hi⟩
  by_cases z : amount l r q = 0
  · simp [position,z] at atPos
  · omega

end ShortReceipt

#assert_std_axioms ShortReceipt.roundtrip ShortReceipt.canonical ShortReceipt.observe_iff
#assert_std_axioms ShortReceipt.conservation ShortReceipt.locations ShortReceipt.locate_in_range
#assert_std_axioms ShortReceipt.durable ShortReceipt.last_slot ShortReceipt.at_expiry
#assert_std_axioms ShortReceipt.spendable_iff ShortReceipt.entitlement

/-- Differential vectors exercise the definitions used by the proofs.
A zero location denotes a suppressed output since first > funding index. -/
def main : IO Unit := do
  for k in [1:17] do
    for p in [1000, 18446744073709551615 / k] do
      if h : 0 < p ∧ k > 0 ∧ k ≤ 16 ∧ p*k < 18446744073709551616 then
        for index in [0,2] do
          let l : ShortReceipt.Lease := ⟨p,k,index,500,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
          for t in [0:17] do
            for i in [0,1,2,3,255,256,65535,65536,1193046,16777214,16777215,16777216,305419896,4294967295] do
              let b := ShortReceipt.pack ⟨t,i⟩
              for slot in [499,500] do
                let out := match ShortReceipt.observe l slot b with
                  | none => [0,0,0,0,0]
                  | some r => [1,ShortReceipt.amount l r .worker, ShortReceipt.amount l r .buyer,
                       (ShortReceipt.position l r .worker).getD 0, (ShortReceipt.position l r .buyer).getD 0]
                let gate := if i = 3 then
                    [DurableEffect.ShortLease.Role.worker, .buyer].flatMap fun q =>
                    [some false, some true, none].map fun status =>
                      (ShortReceipt.usableIndex l slot b q (fun _ => status)).getD 0
                  else []
                IO.println (String.intercalate " " (([k,p,t,i,slot] ++ b ++ out ++ [index] ++ gate).map toString))

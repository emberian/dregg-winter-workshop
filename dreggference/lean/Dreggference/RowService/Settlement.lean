-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.RowService.Fees

/-!
Projection onto one native pool and one reusable fee address, ignoring network
fees and unrelated outputs. An accepted proof authenticates the two nullifiers,
amount and destination. Replay protection is per input, even across stages.
A spend can stand alone. In that case the next signer to split gets the residual.
Checked ledger operations can additionally fail for e.g. rent or account limits.
-/
namespace Dreggference.RowService.Settlement
open Fees
set_option autoImplicit false

/-- Abstract the PDA by its derivation inputs under the fixed verifier. -/
structure Route where
  sponsor : Nat
  writer : Nat
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

structure Spend where
  first : Nat
  second : Nat
  amount : Nat
  destination : Route
  deadline : Nat
  verified : Bool
  deriving Repr

structure State where
  backing : Nat
  used : List Nat := []
  pot : Nat := 0
  capital : Nat := 0
  upload : Nat := 0
  completion : Nat := 0
  lastSigner : Option Nat := none
  deriving DecidableEq, Repr

def mass (s : State) := s.backing + s.pot + s.capital + s.upload + s.completion

/-- `verified` represents the checks preceding the debit. For a leased stage
    the slot must still precede its deadline. -/
def debit (route : Route) (slot : Nat) (p : Spend) (s : State) : Option State :=
  if p.verified ∧ p.destination = route ∧ slot < p.deadline ∧
     p.first ≠ p.second ∧ p.first ∉ s.used ∧ p.second ∉ s.used ∧
     p.amount ≤ s.backing ∧ s.pot + p.amount < 2^64 then
    some { s with backing := s.backing - p.amount, pot := s.pot + p.amount
                  used := p.first :: p.second :: s.used }
  else none

/-- A separate SPLIT_FEE instruction. The checks on system owner, empty
    account data, signer and runtime admission are external premises. -/
def distribute (route supplied : Route) (signer : Nat) (s : State) : Option State :=
  if supplied = route then
    (feeShares s.pot supplied.a supplied.b).map fun x =>
      { s with pot := 0, capital := s.capital + x.capital, upload := s.upload + x.upload
               completion := s.completion + x.closer, lastSigner := some signer }
  else none

inductive Call where
  | spend (slot : Nat) (p : Spend)
  | split (supplied : Route) (signer : Nat)

def applyCall (r : Route) (s : State) : Call → Option State
  | .spend slot p => debit r slot p s
  | .split q k => distribute r q k s

def execute (r : Route) (s : State) : List Call → Option State
  | [] => some s
  | c :: cs => (applyCall r s c).bind (fun t => execute r t cs)

/-- Failure of any instruction reverts the instruction effects. Transaction
    fees remain payable outside this projection. -/
def commit (r : Route) (s : State) (cs : List Call) : State :=
  (execute r s cs).getD s

def Preserved (s t : State) : Prop :=
  mass t = mass s ∧ t.backing ≤ s.backing ∧ (∀ i ∈ s.used, i ∈ t.used) ∧
  (s.used.Nodup → t.used.Nodup)

variable {r q : Route} {s t : State} {slot k : Nat} {p : Spend}

theorem debit_effect (h : debit r slot p s = some t) :
    Preserved s t ∧ p.first ∈ t.used ∧ p.second ∈ t.used ∧
    t.backing + p.amount = s.backing ∧ t.pot = s.pot + p.amount ∧
    p.destination = r ∧ slot < p.deadline := by
  unfold debit at h
  split at h
  · rename_i ok
    cases h
    rcases ok with ⟨_,dest,due,ne,h₁,h₂,bal,_⟩
    refine ⟨⟨?_, Nat.sub_le .., ?_, ?_⟩, by simp, by simp, Nat.sub_add_cancel bal, rfl, dest, due⟩
    · simp only [mass]; omega
    · intro i hi; simp [hi]
    · simp [List.nodup_cons, ne, h₁, h₂]
  · contradiction

theorem distribute_effect (h : distribute r q k s = some t) :
    Preserved s t ∧ t.pot = 0 ∧ t.lastSigner = some k ∧
    t.completion > s.completion ∧ q = r ∧ t.backing = s.backing := by
  unfold distribute at h
  split at h
  · rename_i same
    cases e : feeShares s.pot q.a q.b with
    | none => simp [e] at h
    | some x =>
      simp only [e, Option.map_some, Option.some.injEq] at h
      subst t
      have hh := conserves e
      refine ⟨⟨?_, Nat.le_refl _, fun _ h => h, id⟩, rfl, rfl, ?_, same, rfl⟩
      · simp only [mass]; omega
      · simp only; omega
  · contradiction

theorem execute_effect {cs : List Call} (h : execute r s cs = some t) :
    Preserved s t := by
  induction cs generalizing s with
  | nil => simp [execute] at h; subst t; exact ⟨rfl,Nat.le_refl _,fun _ h => h,id⟩
  | cons c cs ih =>
    cases e : applyCall r s c with
    | none => simp [execute,e] at h
    | some u =>
      simp only [execute,e,Option.bind_some] at h
      have a : Preserved s u := by
        cases c with
        | spend => exact (debit_effect e).1
        | split => exact (distribute_effect e).1
      have b := ih h
      exact ⟨b.1.trans a.1, Nat.le_trans b.2.1 a.2.1,
        fun i hi => b.2.2.1 i (a.2.2.1 i hi), b.2.2.2 ∘ a.2.2.2⟩

theorem trace_conserved (r : Route) (s : State) (txs : List (List Call)) :
    Preserved s (txs.foldl (commit r) s) := by
  induction txs generalizing s with
  | nil => exact ⟨rfl,Nat.le_refl _,fun _ h => h,id⟩
  | cons cs txs ih =>
    simp only [List.foldl_cons,commit]
    cases h : execute r s cs with
    | none => exact ih s
    | some u =>
      have a := execute_effect h
      have b := ih u
      exact ⟨b.1.trans a.1, Nat.le_trans b.2.1 a.2.1,
        fun i hi => b.2.2.1 i (a.2.2.1 i hi), b.2.2.2 ∘ a.2.2.2⟩

/-- Even a separately staged rival spending just one shared input fails. -/
theorem no_rival (h : debit r slot p s = some t) (txs : List (List Call))
    (rival : Spend) (later : Nat)
    (conflict : rival.first = p.first ∨ rival.first = p.second ∨
                rival.second = p.first ∨ rival.second = p.second) :
    debit r later rival (txs.foldl (commit r) t) = none := by
  have he := debit_effect h
  have keep := (trace_conserved r t txs).2.2.1
  have x := keep p.first he.2.1
  have y := keep p.second he.2.2.1
  unfold debit
  split
  · rename_i ok
    rcases ok with ⟨_,_,_,_,a,b,_⟩
    exact False.elim (conflict.elim (fun e => a (e.symm ▸ x)) (fun h =>
      h.elim (fun e => a (e.symm ▸ y)) (fun z =>
      z.elim (fun e => b (e.symm ▸ x)) (fun e => b (e.symm ▸ y)))))
  · rfl

theorem wrong_split_rolls_back (mismatch : q ≠ r) :
    commit r s [.spend slot p, .split q k] = s := by
  cases h : debit r slot p s <;> simp [commit,execute,applyCall,h,distribute,mismatch]

theorem no_second_split (h : distribute r q k s = some t) (q' : Route) (k' : Nat) :
    distribute r q' k' t = none := by
  simp [distribute,(distribute_effect h).2.1,feeShares]

/-- A successful joined packet spends exactly the authorized fee. It
    distributes the whole accumulated balance, which can include gifts
    or bare spends preceding this one. -/
theorem paid (h : execute r s [.spend slot p, .split q k] = some t) :
    t.backing + p.amount = s.backing ∧ t.pot = 0 ∧ t.lastSigner = some k ∧
    t.capital + t.upload + t.completion =
      s.capital + s.upload + s.completion + s.pot + p.amount := by
  have massEq := (execute_effect h).1
  cases e : debit r slot p s with
  | none => simp [execute,applyCall,e] at h
  | some u =>
    cases g : distribute r q k u with
    | none => simp [execute,applyCall,e,g] at h
    | some v =>
      simp [execute,applyCall,e,g] at h
      subst v
      have bal := (debit_effect e).2.2.2.1
      have out := distribute_effect g
      have same := out.2.2.2.2.2
      refine ⟨by omega,out.2.1,out.2.2.1,?_⟩
      unfold mass at massEq
      omega

end Dreggference.RowService.Settlement

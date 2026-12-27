-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredRun
import Dsig.Tactics.KernelDecide
import Dsig.Tooth

/-!
# A table that enters SolanaSquared's ledger

A transaction with a fee of 5 whose program sends 150 of alice's 200 dollars to bob by the token program, and takes 30
lamports from an account of a key, which the action has a leg of. The hypotheses `SolanaSquaredRun` has of tables, ledger
and legs hold of it (`enters`), and its ledger afterwards is the table (`enters_ledger`).
-/

namespace SolanaLift.SolanaSquared.Example
set_option exponentiation.threshold 512
set_option maxRecDepth 8000
set_option autoImplicit false
open Svm
open PanZk.Zkvm.SolanaSquared (VkAccount Asset Leg net net_append native get putAll ofDeltas legAll Backend Config L2State Exec)

def usd : Asset := 7#64
def name (i : Nat) : PanZk.Zkvm.SolanaSquared.Key := BitVec.ofNat 400 (i + 1)

/-- Accounts by the length of their data: a token account's is 165 bytes, a mint's 82. -/
def reading : Reading where
  digest a := BitVec.ofNat 400 a.data.size
  asset a := if a.data.size = 165 then some usd else none
  mint a := if a.data.size = 82 then some usd else none
  blind _ _ := ⟨rfl, rfl, rfl⟩

def account (lamports : Nat) (data : ByteArray) : Account := ⟨lamports, data, default, false⟩
def wallet (lamports : Nat) : Account := account lamports .empty
def tokens (n : UInt8) : Account := account 20 ⟨(Array.replicate 165 0).set! 64 n⟩
def mint : Account := account 10 ⟨(Array.replicate 82 0).set! 36 200⟩

/-- The payer, alice's tokens, bob's, their mint, and the key's account. -/
def table (payer : Nat) (alice bob : UInt8) (cell : Nat) : TxnCtx :=
  { keys := #[], accounts := #[wallet payer, tokens alice, tokens bob, mint, wallet cell] }

def loaded : TxnCtx := table 1000 200 0 300
def charged : TxnCtx := table 995 200 0 300
def after : TxnCtx := table 1025 50 150 270

def cell : VkAccount := ⟨10#400, none, 1#400, [(native, 300)], 0⟩

def ledger : L2State where
  accounts := [(name 0, reading.account (wallet 1000)), (name 1, reading.account (tokens 200)), (name 2, reading.account (tokens 0)),
    (name 3, reading.account mint), (name 4, .vk cell)]
  registry := []
  vault := []
  fees := 0
  inbox := 0
  done := []
  bondPool := 0
  slot := 0

def cfg : Config := ⟨fun _ => false, fun k => if k = name 3 then usd else 0#64, [], 0#400,
  BitVec.toNat, fun _ => some ([0, 1, 2, 3, 4].map name), fun _ => none, fun k _ _ => k, fun vk _ _ _ => vk,
  PanZk.Zkvm.SolanaSquared.subAsset, fun _ => none, fun _ => false, fun _ _ _ => true⟩

def be : Backend Unit := ⟨fun _ _ => true, fun _ _ => true, fun _ _ => false, fun _ _ _ => true, fun _ _ _ _ _ _ => true, fun _ _ _ => true, fun _ _ _ => false⟩

def legs : List (Leg Unit) := [⟨name 4, 2#400, [⟨native, -30#64⟩], (), 0⟩]
def written : List Nat := [0, 1, 2, 3]
def action (t' : TxnCtx) : Exec Unit := ⟨9#400, writesOf reading (changes name loaded t' written), .bytecode (), legs, [], 5⟩

theorem fee : FeeCharged loaded charged 0 5 where
  pays := ⟨wallet 1000, rfl, by decide, rfl⟩
  rest j h := by
    rcases j with _ | _ | _ | _ | _ | j
    · exact absurd rfl h
    all_goals rfl

/-- The hypotheses of `bookRun_applies` about the table hold of it, a key's leg and the fee included. -/
theorem enters : Enters cfg reading ledger name loaded charged after 0 written [4] [] legs [] where
  pays := by decide
  once := by decide
  names i j a b hi hj e := by
    have li : i < 5 := (Array.getElem?_eq_some_iff.1 hi).1
    have lj : j < 5 := (Array.getElem?_eq_some_iff.1 hj).1
    have all : ∀ i < 5, ∀ j < 5, name i = name j → i = j := by decide
    exact all i li j lj e
  written i hi := by
    rcases (by simpa [written] using hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    all_goals exact ⟨_, _, rfl, rfl, .inl (by kernel_decide), by kernel_decide⟩
  called i hi := by
    obtain rfl := List.mem_singleton.1 hi
    exact ⟨wallet 300, wallet 270, cell, rfl, rfl, by kernel_decide, by decide, by decide⟩
  legged g hg := by
    obtain rfl := List.mem_singleton.1 hg
    exact ⟨4, List.mem_singleton.2 rfl, rfl⟩
  rest i h₁ h₂ _ := by
    rcases i with _ | _ | _ | _ | _ | i
    all_goals first | rfl | exact absurd (by decide) h₁ | exact absurd (by decide) h₂
  even m := by
    -- Against a ledger of the charged table, the changes are its writes, and those balance with the leg.
    have g := net_wrote (r := reading) (l := (name 0, reading.account (wallet 995)) :: ledger.accounts.tail) m
      (changes name charged after written) (fun c hc => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
        rcases (by simpa [written] using hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        all_goals exact .inl (by kernel_decide))
    have b := PanZk.Zkvm.SolanaSquared.balanced_net (a := m) (x := PanZk.Zkvm.SolanaSquared.wrote
      ((name 0, reading.account (wallet 995)) :: ledger.accounts.tail) (writesOf reading (changes name charged after written)) ++
        legs.flatMap (fun g => ofDeltas g.deltas)) (by kernel_decide)
    rw [net_append, g] at b
    rw [b]; rfl

theorem mine : ∀ k ∈ [0, 1, 2, 3, 4].map name, k ∈ written.map name ∨ k ∈ [4].map name ∧ k ∈ legs.map (·.key) := by
  intro k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
  by_cases e : i = 4
  · subst e; exact .inr ⟨List.mem_map_of_mem (List.mem_singleton.2 rfl), List.mem_map.2 ⟨_, List.mem_singleton.2 rfl, rfl⟩⟩
  · refine .inl (List.mem_map_of_mem ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, written] at hi ⊢
    omega

theorem legs_proved : (legAll be 9#400 ledger.slot (putAll ledger.accounts (writesOf reading (changes name loaded after written)))
    legs).isSome = true := by kernel_decide

/-- **The table enters the ledger**, whose accounts are then the runtime's: the payer's, less the fee and with the 30
lamports, alice's, bob's and the key's. -/
theorem enters_ledger : ∃ s', Entered cfg be reading ledger name loaded after written [4] [] (action after) s' ∧
    get (name 0) s'.accounts = some (reading.account (wallet 1025)) ∧ get (name 1) s'.accounts = some (reading.account (tokens 50)) ∧
    get (name 2) s'.accounts = some (reading.account (tokens 150)) ∧
    ∃ v, get (name 4) s'.accounts = some (.vk v) ∧ net v.port native = 270 := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 legs_proved
  obtain ⟨s', en⟩ := enters_applies (be := be) (ev := .bytecode ()) fee enters (tx := 9#400) rfl rfl (by kernel_decide)
    (ks := [0, 1, 2, 3, 4].map name) rfl mine hl (by kernel_decide)
  exact ⟨s', en, en.written 0 (by decide) _ rfl, en.written 1 (by decide) _ rfl, en.written 2 (by decide) _ rfl,
    en.called 4 (by decide) (wallet 270) rfl⟩

/-- One more dollar to bob than alice gave: refused, though the evidence is accepted. -/
#tooth tooth_run_that_makes_a_dollar :
    (PanZk.Zkvm.SolanaSquared.apply cfg be ledger (.exec (action after))).isSome = true ∧
      PanZk.Zkvm.SolanaSquared.apply cfg be ledger (.exec (action (table 1025 50 151 270))) = none := by kernel_decide

end SolanaLift.SolanaSquared.Example

#assert_std_axioms SolanaLift.SolanaSquared.Example.enters SolanaLift.SolanaSquared.Example.enters_ledger
  SolanaLift.SolanaSquared.Example.tooth_run_that_makes_a_dollar

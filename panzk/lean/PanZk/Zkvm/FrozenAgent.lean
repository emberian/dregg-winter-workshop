-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FrozenAside
import PanZk.Zkvm.SovereignAgent

/-! A payment that a sovereign agent's episode decided to send to an address on Solana (`Way.above`).
Nobody has a key for the agent, so what was not decided on stays in the vault. Each `Way.above` due
is paid once under its index in `s.dues`, only to `nar d.to`, and all dues together fit in `s.held`. -/
namespace PanZk.Zkvm.FrozenAgent
open SolanaSquared.Book
open SolanaSquared.Sovereign
open PanZk.Bushel.PqSmartWallet (le)
open FrozenAside (framed)

set_option autoImplicit false

def key (termsBytes : List UInt8) : Dg :=
  framed "solana-squared.vk.agent/v1" [termsBytes]

def encodeVec {α : Type} (f : α → List UInt8) (xs : List α) : List UInt8 :=
  le 8 xs.length ++ xs.flatMap f

def encodeOpt {α : Type} (f : α → List UInt8) : Option α → List UInt8
  | none => le 8 0
  | some x => le 8 1 ++ f x

def encodeLetter (l : Letter) : List UInt8 :=
  le 50 l.sender.toNat ++ encodeVec (le 8) l.words ++ le 8 l.fee

def encodeCut (c : Cut) : List UInt8 :=
  le 8 c.slot ++ encodeVec encodeLetter c.letters ++ le 8 (if c.woke then 1 else 0) ++
    le 8 c.reward ++ le 8 c.budget ++ le 8 c.places ++
    encodeVec (fun (a, n) => le 8 a.toNat ++ le 8 n) c.assetSpent ++
    encodeVec (fun (a, n) => le 8 a.toNat ++ le 8 n) c.assetBudgets ++
    le 8 c.assetPlaces

def encodeWay : Way → List UInt8
  | .here => le 8 0
  | .above => le 8 1
  | .letter ws => le 8 2 ++ encodeVec (le 8) ws
  | .call a => le 8 3 ++ le 8 a.episode ++ le 8 a.place

def encodeDue (d : Due) : List UInt8 :=
  le 50 d.to.toNat ++ le 8 d.lamports ++ encodeWay d.way ++ le 8 d.last

def encodeAssetVault (v : AssetVault) : List UInt8 :=
  le 8 v.asset.toNat ++ le 8 v.treasury ++ le 8 v.spent

def encodeAssetDue (d : AssetDue) : List UInt8 :=
  le 50 d.to.toNat ++ encodeVec (fun (a, n) => le 8 a.toNat ++ le 8 n) d.deltas ++ le 8 d.last

/-- Canonical `Agent::to_bytes()` layout given the already-encoded `mind` field. -/
def encodeAgent {M : Type} (mindBytes : List UInt8) (s : Agent M) : List UInt8 :=
  mindBytes ++ encodeVec (le 8) s.memory ++ le 8 s.episode ++ encodeVec encodeLetter s.inbox ++
    encodeOpt encodeCut s.cut ++ le 8 s.treasury ++ le 8 s.epoch ++ le 8 s.spent ++
    encodeOpt (le 8) s.wakeAt ++ encodeVec encodeDue s.dues ++
    encodeOpt (fun (d, n) => le 50 d.toNat ++ le 8 n) s.next ++
    encodeVec encodeAssetVault s.assetVaults ++ encodeVec encodeAssetDue s.assetDues

def cm {M : Type} (mindBytes : List UInt8) (s : Agent M) : Dg :=
  framed "solana-squared.agent/v1" [encodeAgent mindBytes s]

/-- Payment number `i` in `s.dues` sends `n` lamports on Solana to `to`. -/
structure DueAt {M : Type} (s : Agent M) (i : Nat) (to : Dg) (n : Nat) : Prop where
  at_ : ∃ d, s.dues[i]? = some d ∧ d.way = .above ∧ nar d.to = to ∧ n = d.lamports
  positive : 0 < n

/-- Payment index `i` determines a single Solana recipient and amount. -/
theorem unique {M : Type} {s : Agent M} {i n n' : Nat} {to to' : Dg}
    (a : DueAt s i to n) (b : DueAt s i to' n') : to = to' ∧ n = n' := by
  obtain ⟨d, h, _, rfl, rfl⟩ := a.at_
  obtain ⟨e, h', _, rfl, rfl⟩ := b.at_
  obtain rfl := Option.some.inj (h.symm.trans h')
  exact ⟨rfl, rfl⟩

private theorem due_le_owed : ∀ {ds : List Due} {i : Nat} {d : Due}, ds[i]? = some d → d.lamports ≤ owed ds
  | [], _, _, h => by cases h
  | x :: xs, 0, d, h => by
    obtain rfl := Option.some.inj h
    simp only [owed, List.map_cons, List.sum_cons]
    omega
  | x :: xs, i + 1, d, h => by
    have ih := due_le_owed (ds := xs) (i := i) h
    simp only [owed, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Every decided payment is within `owed s.dues`, and all dues together fit in `s.held` (hence the account's port).
Treasury, inbox fees, cut reward and non-Solana dues stay in the vault. -/
theorem covered {M : Type} {s : Agent M} {i n port : Nat} {to : Dg}
    (claim : DueAt s i to n) (backed : s.held ≤ port) : n ≤ owed s.dues ∧ owed s.dues ≤ port := by
  obtain ⟨d, h, _, _, rfl⟩ := claim.at_
  refine ⟨due_le_owed h, ?_⟩
  unfold Agent.held at backed
  omega

/-- An agent with 10 lamports in treasury, 2 in inbox fees, a `Way.here` due of 3, and two `Way.above` dues (4 and 5). -/
theorem two_dues :
    let to0 : Dg := dgOf 10
    let to2 : Dg := dgOf 12
    let s : Agent Unit := {
      mind := .reflex (),
      inbox := [⟨wide (dgOf 1), [7], 2⟩],
      treasury := 10,
      dues := [
        ⟨wide to0, 4, .above, 100⟩,
        ⟨wide (dgOf 11), 3, .here, 100⟩,
        ⟨wide to2, 5, .above, 100⟩
      ]
    }
    DueAt s 0 to0 4 ∧ DueAt s 2 to2 5 ∧ (¬ ∃ to n, DueAt s 1 to n) ∧ owed s.dues = 12 ∧ s.held = 24 := by
  refine ⟨⟨⟨_, rfl, rfl, nar_wide _, rfl⟩, by decide⟩, ⟨⟨_, rfl, rfl, nar_wide _, rfl⟩, by decide⟩, ?_, by decide, by decide⟩
  rintro ⟨_, _, ⟨⟨d, h, w, _, _⟩, _⟩⟩
  cases Option.some.inj h
  cases w

#assert_std_axioms unique covered two_dues

end PanZk.Zkvm.FrozenAgent

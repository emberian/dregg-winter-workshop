-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Batch
import PanZk.Zkvm.LastProofAccepted

/-!
# From a last proof that L1 took to a run of the ledger's book

L1 checks one last proof for a batch. `LastProofSteps.accepted_whole` says that such a proof is of a binary proof that the binary verifier's programs accept, but for fifteen cases of the coins. That a
binary proof which is accepted is of a run of the step book is the soundness of the proof system, and no implication: some such proofs are of nothing, and nobody finds one but with a small probability. So both are
said here of the proofs that there were, each a `Check`: `Unlucky` when its coins fell in one of the fifteen cases, and `Baseless` when its binary proof is accepted and no run has its statement.
`shown_proved`: a step that such a check was shown for (`Shown`) is `Proved`, or that very check is one of the two.
-/

namespace SolanaLift.SolanaSquared.Whole
open PanZk.Zkvm SolanaLift.SolanaSquared
open PanZk.Zkvm.SolanaSquared (Backend Config)
open PanZk.Zkvm.SolanaSquared.Book (Comp Asked Dg Word Left BookStep Discharge NextDeposits Crossing chain ChainIn inBlocks outBlocks zeroAc Vault Permutation ClosedStep amt)
open PanZk.Zkvm.LastProofSteps (Circuit Hashing Fixed Whole Counted accepted_whole pubOf colsOf)
open PanZk.Zkvm.TransparentRun (VOp)
open Dsig.Piop Dsig.LastProof
open Dsig.BinField (bin192)

set_option autoImplicit false

/-! ## What L1 holds of a kind of proof -/

/-- **What L1 checks a batch's last proof by**: the programs of the binary verifier, the circuit and the hashing that the emitter made of them, with the emitter's tests of the three, and whether the binary
proof is of the closed step book. `size` is a number above 81 below which the numbers are distinct in the field. -/
structure Room (E : Type) [LawfulIntegralDomain E] where
  progs : List (List (VOp bin192))
  circuit : Circuit
  hashing : Hashing
  closed : Bool
  checked : circuit.check progs = true
  hashed : hashing.ok circuit.base circuit.k = true
  placed : hashing.placed circuit = true
  size : Nat
  large : 81 < size
  distinct : ∀ a b : Nat, a < size → b < size → (natToRing a : E) = natToRing b → a = b

section
variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E] {P : Type} {H : Comp} {Q : Asked} {π : Permutation} {cfg : Config} {be : Backend P} {inst : Dg}

/-- The digest at word `i` of a statement. -/
def dgIn (stmt : List Nat) (i : Nat) : Dg := ⟨.ofNat 64 (stmt.getD i 0), .ofNat 64 (stmt.getD (i + 1) 0), .ofNat 64 (stmt.getD (i + 2) 0), .ofNat 64 (stmt.getD (i + 3) 0)⟩

/-- Where a statement's 32 words have what: the root before, the root after, the instance, the number of actions, and the digests of the claims, the entries and the exits. The vault reads the same words. -/
def atPre := 4
def atPost := 11
def atInstance := 15
def atActs := 19
def atClaims := 20
def atIns := 24
def atOuts := 28

/-- **There is a run of the book with this statement.** -/
def Stands (H : Comp) (Q : Asked) (π : Permutation) (closed : Bool) (stmt : List Nat) : Prop :=
  let outs : List Word := .ofNat 64 (stmt.getD atActs 0) :: ((dgIn stmt atClaims).words ++ ((dgIn stmt atIns).words ++ (dgIn stmt atOuts).words))
  if closed then ClosedStep H Q π (dgIn stmt atPre) (dgIn stmt atInstance) (dgIn stmt atPost) outs
  else ∃ x : Left, BookStep H Q (dgIn stmt atPre) (dgIn stmt atInstance) (dgIn stmt atPost) x ∧ zeroAc.In H Q x ∧ (zeroAc.after H x).words = outs

/-- **One proof that L1 checked**: its statement; the table that its commitment opens to, the coins, and what the prover sent; and what was told and shown beside it, the entries, the exits and what shows
each claim. -/
structure Check (E P : Type) where
  stmt : List Nat
  table : Nat → E
  coins : CoinsH E
  sent : SentH E
  ins : List Crossing
  outs : List Crossing
  shows_ : List (Discharge P)

/-- L1 took it: the table has the room's fixed cells, and what L1 computes from the proof holds of it. -/
structure Check.Taken (c : Check E P) (R : Room E) : Prop where
  fixed : Fixed R.circuit R.hashing c.table
  accepts : AcceptsH R.circuit.k R.circuit.nch (pubOf c.stmt) (colsOf R.circuit) c.table c.coins c.sent

/-- The coins of this proof fell in one of the fifteen cases that `accepted_whole` counts. -/
def Check.Unlucky (c : Check E P) (R : Room E) : Prop := Counted R.circuit R.hashing c.stmt c.table c.coins c.sent

/-- **The binary proof in this proof is one that its verifier accepts, and no run of the book has its statement.** -/
def Check.Baseless (H : Comp) (Q : Asked) (π : Permutation) (c : Check E P) (R : Room E) : Prop :=
  Whole R.progs R.circuit R.hashing c.stmt (R.circuit.streams (memWord c.table)) ∧ ¬ Stands H Q π R.closed c.stmt

/-- **L1 was shown `c` for a step from `v` to `v'`**: it took the proof; the statement has the two roots, the instance, and the digests of the claims shown, the entries and the exits; and the entries are the
next of the ledger's queue, as many and with as many lamports as the vault counts, and the exits those that are new. -/
structure Shown (H : Comp) (Q : Asked) (cfg : Config) (be : Backend P) (inst : Dg) (R : Room E) (c : Check E P) (v v' : Vault) : Prop where
  taken : c.Taken R
  pre : dgIn c.stmt atPre = v.root
  post : dgIn c.stmt atPost = v'.root
  instance_ : dgIn c.stmt atInstance = inst
  claims : dgIn c.stmt atClaims = chain H (c.shows_.map (Discharge.claim H inst))
  ins : dgIn c.stmt atIns = chain H (inBlocks c.ins)
  outs : dgIn c.stmt atOuts = chain H (outBlocks c.outs)
  /-- A proof of the closed book leaves nothing to show. -/
  none_ : R.closed = true → c.shows_ = []
  good : c.shows_.all (Discharge.ok (H := H) be) = true
  hashed : ∀ d ∈ c.shows_, d.Hashed H Q inst
  chained : ChainIn H Q Dg.zero (c.shows_.map (Discharge.claim H inst))
  insIn : ChainIn H Q Dg.zero (inBlocks c.ins)
  outsIn : ChainIn H Q Dg.zero (outBlocks c.outs)
  next : NextDeposits H Q cfg v.inbox c.ins
  inbox : v'.inbox = v.inbox + c.ins.length
  taken_ : v'.taken = v.taken + amt (flows_ c.ins)
  exits : v'.exits = v.exits ++ flows_ c.outs

/-- **A step that L1 was shown a proof for was proved**, or this proof's coins were of the fifteen cases, or its binary proof is of nothing. -/
theorem shown_proved {R : Room E} {c : Check E P} {v v' : Vault} (s : Shown H Q cfg be inst R c v v') : c.Unlucky R ∨ c.Baseless H Q π R ∨ Proved H Q π cfg be inst v v' := by
  rcases accepted_whole R.progs R.circuit R.hashing R.checked R.hashed R.placed c.stmt c.table R.size R.large R.distinct s.taken.fixed c.coins c.sent s.taken.accepts with w | u
  · by_cases st : Stands H Q π R.closed c.stmt
    · refine .inr (.inr ⟨c.ins, c.outs, ?_, s.next, s.inbox, s.taken_, s.exits⟩)
      unfold Stands at st
      cases hc : R.closed with
      | true =>
        simp only [hc, ite_true, s.pre, s.post, s.instance_, s.claims, s.ins, s.outs, s.none_ hc, List.map_nil] at st
        exact .closed s.insIn s.outsIn st
      | false =>
        simp only [hc, Bool.false_eq_true, ite_false, s.pre, s.post, s.instance_, s.claims, s.ins, s.outs] at st
        obtain ⟨x, proof, hin, outs⟩ := st
        exact .mk proof hin s.good s.hashed s.chained s.insIn s.outsIn outs
    · exact .inr (.inl ⟨w, st⟩)
  · exact .inl u

end

end SolanaLift.SolanaSquared.Whole

#assert_std_axioms SolanaLift.SolanaSquared.Whole.shown_proved

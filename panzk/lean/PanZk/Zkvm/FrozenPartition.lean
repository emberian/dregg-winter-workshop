-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Hashing
import PanZk.Bushel.GuardedWallet
import PanZk.Zkvm.PartitionMarket
import PanZk.Pool.FrozenEscape

/-!
# A note leaves its own claims market at the freeze

An opening under the market scope fixes the nullifier, the leg asset and the number of units.
The public binding names the payment. Its amount is computed outside the circuit, from the
basis in the key and the outcome in the committed state. No outcome and failure both use the
even basis. The account's count is a second bound, independent of the market history.

The correspondence between the settled tree and the economic state is explicit below. A
live note has one nullifier and one entry in the claims list. Different owners may hold the
same number of units of the same leg. We remove an occurrence, never all equal notes.
-/

namespace PanZk.Zkvm.FrozenPartition

open PanZk.Zkvm.SolanaSquared.PartitionMarket
open PanZk.Zkvm.SolanaSquared.MarketRule (Seen)
open PanZk.Pool.NoteLedger (Notes Input Asked Good Break input_unspent)
open PanZk.Pool.FrozenEscape (notePublics noteKey noteKeyAt_sound)
open PanZk.Pool.Pool5Spend (pool5Depth note5Nullifier note5Commit ownerRoot5 pkPrf5)
open Dsig.Compiler.SlabCircuit
open PanZk.Bushel.PqSmartWallet (le Bytes)
open PanZk.Bushel.GuardedWallet (digest50 num)
open PanZk.Zkvm.SolanaSquared.Book (Dg dgOf)

set_option autoImplicit false

abbrev Words := List (BitVec 64)
variable {d : Nat} {scope : Words} {M : Market Nat} {s : State Nat} {R : Seen}

def atFreeze (s : State Nat) : Outcome Nat := s.outcome.getD .failure

def worth (M : Market Nat) (s : State Nat) (n : Note) : Nat :=
  n.amount * M.pays.pay (atFreeze s) n.leg

/-- One share of the account. The root and the spent set are from the same view. -/
structure Share (d : Nat) (scope : Words) (anchors spent : List Words) (M : Market Nat) where
  input : Input d scope
  leg : BitVec 64
  inside : leg.toNat < M.K
  asset : input.asset = legAsset scope leg
  real : input.opened.isDummy = false
  known : input.anchor ∈ anchors
  fresh : input.nf ∉ spent

variable {anchors spent : List Words}

def Share.note (x : Share d scope anchors spent M) : Note := ⟨x.leg.toNat, x.input.value.toNat⟩

theorem Share.unspent {L : Notes} {Q : Asked} (x : Share d scope L.anchors L.spent M)
    (g : Good Q d scope L) (hashed : x.input.Hashed Q) :
    (L.made[x.input.opened.leafIdx.toNat]? = some x.input.note ∧ x.input.opened.leafIdx.toNat ∉ L.used) ∨
      Break Q d L.made x.input :=
  input_unspent g x.input hashed x.known x.fresh x.real

/-- Specialize the already emitted circuit. Public word 16 is units of the leg, not lamports. -/
theorem from_key {key : SlabCircuit} {kept : Array Nat} (emitted : noteKey = some (key, kept))
    {root nf binding : Words} {leg units : BitVec 64} (hr : root.length = 4) (hs : scope.length = 4)
    (hn : nf.length = 4) (inside : leg.toNat < M.K) (known : root ∈ anchors) (fresh : nf ∉ spent)
    {w : Nat → BitVec 64} (sat : key.Sat (notePublics root scope nf (legAsset scope leg) units binding) w) :
    ∃ x : Share pool5Depth scope anchors spent M, x.input.nf = nf ∧ x.note = ⟨leg.toNat, units.toNat⟩ := by
  obtain ⟨x, a, n, asset, v, real⟩ := noteKeyAt_sound (by decide) emitted hr hs hn rfl sat
  refine ⟨⟨x, leg, inside, asset, real, by rw [a]; exact known, by rw [n]; exact fresh⟩, n, ?_⟩
  simp only [Share.note, v]

/-- A family of note payments, in any order, identified by the nullifiers of their openings. -/
theorem shares_fit (history : Runs R M .empty s) {port : Nat} (backed : s.hoard ≤ port)
    (live : List (Words × Note)) (represents : live.map Prod.snd = s.notes)
    (xs : List (Share d scope anchors spent M)) (once : (xs.map fun x => x.input.nf).Nodup)
    (there : ∀ x ∈ xs, (x.input.nf, x.note) ∈ live) :
    (xs.map fun x => worth M s x.note).sum ≤ port := by
  have can : s.outcome = none ∨ s.outcome = some (atFreeze s) := by
    unfold atFreeze
    cases s.outcome <;> simp
  have cap := hoard_is_claims history (atFreeze s) can
  rw [← represents] at cap
  suffices (xs.map fun x => worth M s x.note).sum ≤ claims M (atFreeze s) (live.map Prod.snd) by omega
  clear cap represents
  induction xs generalizing live with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨a, b, rfl⟩ := List.append_of_mem (there x List.mem_cons_self)
    simp only [List.map_cons, List.nodup_cons] at once
    have rest := ih (a ++ b) once.2 (by
      intro y hy
      have m := there y (List.mem_cons_of_mem _ hy)
      simp only [List.mem_append, List.mem_cons] at m ⊢
      rcases m with h | h | h
      · exact .inl h
      · exact absurd (List.mem_map.2 ⟨y, hy, (Prod.mk.inj h).1⟩) once.1
      · exact .inr h)
    simp only [List.map_append, List.map_cons, List.sum_cons, claims_append, claims, worth] at rest ⊢
    omega

theorem unresolved (evenly : M.fail = even M.Q M.has_a_leg) (no : s.outcome = none ∨ s.outcome = some .failure) (n : Note) :
    worth M s n = n.amount * (even M.Q M.has_a_leg).pay () n.leg := by
  unfold worth atFreeze
  rcases no with no | no <;> rw [no] <;> exact congrArg (fun b : Basis Unit M.K M.Q => n.amount * b.pay () n.leg) evenly

/-- The public opening in the two hashes. The key's basis and the nullifier
history are decoded by the market and routed-block readers. Their agreement
with the byte strings is a premise of this model, as for the native pool. -/
structure Snapshot where
  market : Market Nat
  state : State Nat
  evenly : market.fail = even market.Q market.has_a_leg
  spend : BitVec 400
  splits : BitVec 1600
  basis : Bytes
  rest : Bytes
  growing : BitVec 400
  anchors : List Dg
  routed : BitVec 400
  spent : List Words
  hall : Bytes
  instanceId : Dg

private def digest (label : String) (xs : List Bytes) : Dg := dgOf (num (digest50 label xs))

def Snapshot.vk (p : Snapshot) : Dg :=
  digest "solana-squared.vk.partition/v4" [le 50 p.spend.toNat, le 200 p.splits.toNat, p.basis ++ le 8 p.market.Q ++ p.rest]

def Snapshot.marketScope (p : Snapshot) (i : Dg) : Dg :=
  digest "solana-squared.shielded-scope/v1" [le 32 p.instanceId.nat, le 32 i.nat]

def Snapshot.commitment (p : Snapshot) : Dg :=
  let view := digest "solana-squared.shielded/v3" [le 50 p.growing.toNat, p.anchors.flatMap (fun a => le 32 a.nat), le 50 p.routed.toNat]
  let answer := match p.state.outcome with
    | none => le 8 0 ++ le 8 0
    | some (.valid x) => le 8 1 ++ le 8 x
    | some .failure => le 8 2 ++ le 8 0
  digest "solana-squared.partition/v2" [le 32 view.nat, le 8 p.state.sets ++ answer, p.hall]

/-- The verifier authenticates this public statement. The block run checks
freshness under the same view. The vault's id is exactly nf. -/
def Snapshot.Proved (p : Snapshot) (i vault root to nf : Dg) (n : Nat) : Prop :=
  ∃ (anchor : Dg) (leg units : BitVec 64) (w : Nat → BitVec 64),
    anchor ∈ p.anchors ∧ nf.words ∉ p.spent ∧ leg.toNat < p.market.K ∧
    n = worth p.market p.state ⟨leg.toNat, units.toNat⟩ ∧ 0 < n ∧
    let scope := p.marketScope i
    let bind := digest "solana-squared.frozen-claim/v1" [le 32 scope.nat, le 32 vault.nat, le 32 root.nat, le 32 to.nat, le 8 n]
    (PanZk.Pool.FrozenEscape.noteCircuit pool5Depth).Sat
      (notePublics anchor.words scope.words nf.words (legAsset scope.words leg) units bind.words) w

/-- The emitted key uses compacted wires. Recover a witness for the original
note circuit at the very same public words, with the payment computed from
the frozen market. The block supplies the anchor and nullifier checks. -/
theorem Snapshot.proved_of_key {p : Snapshot} {i vault root to nf anchor : Dg}
    {key : SlabCircuit} {kept : Array Nat} (emitted : noteKey = some (key, kept))
    {leg units : BitVec 64} (known : anchor ∈ p.anchors) (fresh : nf.words ∉ p.spent)
    (inside : leg.toNat < p.market.K) (positive : 0 < units.toNat)
    (paying : 0 < p.market.pays.pay (atFreeze p.state) leg.toNat)
    {w : Nat → BitVec 64}
    (sat : let scope := p.marketScope i
           let n := units.toNat * p.market.pays.pay (atFreeze p.state) leg.toNat
           let bind := digest "solana-squared.frozen-claim/v1"
             [le 32 scope.nat, le 32 vault.nat, le 32 root.nat, le 32 to.nat, le 8 n]
           key.Sat (notePublics anchor.words scope.words nf.words (legAsset scope.words leg) units bind.words) w) :
    p.Proved i vault root to nf (worth p.market p.state ⟨leg.toNat, units.toNat⟩) := by
  obtain ⟨v, trace⟩ := PanZk.Pool.FrozenEscape.key_sound
    (c := PanZk.Pool.FrozenEscape.noteCircuit pool5Depth) emitted sat
  exact ⟨anchor, leg, units, v, known, fresh, inside, rfl, Nat.mul_pos positive paying, trace⟩

/-- A spent nullifier cannot certify another payment, even for a paying leg. -/
theorem Snapshot.spent_refused {p : Snapshot} {i vault root to nf : Dg} {n : Nat}
    (spent : nf.words ∈ p.spent) : ¬ p.Proved i vault root to nf n := by
  rintro ⟨_, _, _, _, _, fresh, _⟩
  exact fresh spent

theorem Snapshot.owner {p : Snapshot} {i vault root to nf : Dg} {n : Nat}
    (proof : p.Proved i vault root to nf n) :
    ∃ x : Share pool5Depth (p.marketScope i).words (p.anchors.map Dg.words) p.spent p.market,
      x.input.nf = nf.words ∧ n = worth p.market p.state x.note ∧ 0 < n := by
  obtain ⟨a, leg, units, w, known, fresh, inside, amount, pos, sat⟩ := proof
  obtain ⟨x, ha, hn, asset, v, real⟩ := PanZk.Pool.FrozenEscape.noteCircuit_sound
    (d := pool5Depth) (root := a.words) (scope := (p.marketScope i).words) (nf := nf.words)
    (asset := legAsset (p.marketScope i).words leg) (amount := units) (by decide) rfl rfl rfl rfl sat
  refine ⟨⟨x, leg, inside, asset, real, by rw [ha]; exact List.mem_map_of_mem known, by rw [hn]; exact fresh⟩, hn, ?_, pos⟩
  simpa only [Share.note, v] using amount

/-! A loan for one set. The lender has the spend key and can take half at the freeze.
The borrower's note remains. The first anchor, made before the other leaf, still opens. -/
private def z : Words := List.replicate 4 0#64
private def cm : Words := note5Commit (legAsset z 0#64) 1#64 (ownerRoot5 (pkPrf5 z) z) z (List.replicate 3 0#64)
private def lender : Share 0 z [cm] [] loan :=
  ⟨⟨cm, note5Nullifier z cm 0#64 z, legAsset z 0#64, 1#64,
    ⟨false, z, z, legAsset z 0#64, 1#64, z, List.replicate 3 0#64, 0#64,
     rfl, rfl, rfl, rfl, rfl, fun _ => by decide, nofun, nofun, rfl, rfl, fun _ => rfl, fun _ => rfl,
     fun _ => ⟨[], rfl, by simp, rfl, rfl⟩⟩⟩, 0#64, by decide, rfl, rfl, List.mem_cons_self, by simp⟩

theorem example_loan :
    let s : State Nat := ⟨oneOfEach 2 1, 1, 100, none⟩
    worth loan s lender.note = 50 ∧ ([lender].map fun x => worth loan s x.note).sum ≤ 100 := by
  intro s
  have history : Runs ⟨loanSeen⟩ loan .empty s := .step 1 (.split .empty 1 rfl) (.refl _)
  let live := [(lender.input.nf, lender.note), (z, (⟨1, 1⟩ : Note))]
  exact ⟨by rfl, shares_fit history (by change (100 : Int) ≤ 100; decide) live rfl [lender] (by simp)
    (fun x h => by obtain rfl := List.mem_singleton.1 h; exact List.mem_cons_self)⟩

#assert_std_axioms Snapshot.proved_of_key Snapshot.spent_refused Snapshot.owner Share.unspent from_key shares_fit unresolved example_loan

end PanZk.Zkvm.FrozenPartition

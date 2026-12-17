-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.Chain
import Dsig.Curves.Ed25519
import Dsig.Bls12381.Pairing
import Dsig.Sidecar.Bls.Receive

/-!
# Which bank hash consensus finalizes, under each of Solana's regimes

A chain receipt (`Chain.Receipt`) ends at a bank hash. What makes that hash the chain's is
consensus, and Solana has changed how it reaches it:

* **Tower votes**, up to slot 459,652,998 on mainnet: each validator signs (Ed25519) a vote
  transaction whose `TowerSync` instruction names a slot and its bank hash; a bank hash with votes
  of two thirds of the epoch's stake is confirmed. The last slot with on-chain bank-hash votes is
  459,652,998.
* **Alpenglow** (SIMD-0326), from block 459,652,999: validators sign `(slot, BlockId)` with
  BLS12-381 and the leader aggregates the signatures into certificates carried, as signer ranks,
  in a later block's footer (`Votor`); the BlockId opens to the block footer that records its
  bank hash (`consensus/src/footer.rs`).
* **Quantumglow**, announced by Anza for 2027
  (https://www.anza.xyz/blog/quantumglow-will-solana%E2%80%99s-performance-survive-quantum-computing):
  BLS votes are replaced by a hash-based signature (Ax, of the XMSS family), and a certificate is
  a local event each node records from the votes it verified rather than an aggregate on the wire.

So the statement is over a **regime** (`Regime`): what the receiver holds, the evidence it is
given, and when that evidence finalizes a bank hash at a slot. `Regime.Safe` is the regime's safety
property: two pieces of evidence for one slot finalize one hash. `finalized_binds`: under any safe
regime, two receipts finalized at one slot from one checkpoint bind the same account changes at
every bank, or exhibit a SHA-256 collision or a lattice relation (`Chain.chain_binds`).

The regimes:

* `signed scheme votesFor num den`: votes signed one by one under a signature scheme (`Scheme`),
  each signed message naming a slot and a bank hash (`votesFor`), by ranked voters holding at
  least `num/den` of the stake. `signed_safe` proves it safe when the faulty stake is below
  `(2 num - den)/den` of the whole and every honest voter's key verifies messages naming at most one
  hash per slot (`HonestSigners`: the signature scheme's unforgeability plus the voting rule).
  Tower votes are `tower votesFor` (Ed25519, `Dsig.Curves.Ed25519.Accepts`, two thirds); the
  Quantumglow form is `signed ax votesFor num den` for the Ax scheme once it is specified.
* `alpenglow opens transition`: `Votor.receive` with the BLS check the executable specification
  `Dsig.Bls12381.blsVerify` (FastAggregateVerify with the proof-of-possession DST that
  solana-bls-signatures 4.0.2 uses), the footer opening `opens` and the schedule succession
  `transition` (`Succession`). `alpenglow_safe` proves it safe from Votor's premises
  (`Votor.unique_received_given_honest`).

What each hypothesis stands for, and who discharges it:
* `HonestSigners`, `Votor.HonestVotes` and the fault bounds: the consensus assumption (honest
  stake, unforgeable signatures). Nothing proves it; it is what a light client of any chain takes.
* `blsVerify` is computed, not assumed: a receiver runs it (`alpenglow`), or checks proofs of the
  two sidecar circuits (`alpenglowCircuit`: `Dsig.Sidecar.Bls.Accepts`), whose acceptance implies
  it (`circuit_bls`, from `Dsig.Sidecar.Bls.accepts_sound`), so `alpenglowCircuit_safe` follows from
  `alpenglow_safe`. That implication takes `Dsig.Bls12381.EndoG1`, `G1` membership by the
  endomorphism test, proved from Mathlib in `DsigReal.Bls12381Group.endoG1`.
* `opens` (the BlockId opening to the footer's bank hash) and `Votor.Binding`: the shred Merkle
  tree, `Solana.AlpenglowBlock` (`opens`, and `alpenglow_safe` there, binding up to a collision of
  SHA-256 truncated to 20 bytes).
* `votesFor` of the tower regime: the vote transaction's message decoded as a `TowerSync` naming
  that slot and hash, by the runtime specification's own decoders
  (`SolanaLift.Consensus.Tower.votesFor`, with a mainnet vote as a `#guard`).
* `transition`: the next epoch's voter table from the stake and vote accounts the chain's changes
  determine (`Succession`, `succession_binds`); `rule` is Agave's epoch-stake computation, whose
  ranking is Svm's `Alpenglow.ranked`: `SolanaLift.Consensus.Ranked.ranks_schedule` proves Votor ranks
  its schedule in that order and `wellFormed_schedule` that the schedule passes Votor's checks.
-/

namespace Solana.Consensus

open Chain (Bytes Block Checkpoint Receipt Collision Relation delta chain_binds)
open Votor (Voter Schedule weight select ranks)

set_option autoImplicit false

/-! ## Regimes and what a finalized receipt binds -/

/-- A consensus regime: what the receiver holds, the evidence it is given, and when that evidence
finalizes the bank hash `hash` at `slot`. -/
structure Regime where
  Held : Type
  Evidence : Type
  Finalizes : Held → Evidence → Nat → Bytes → Prop

/-- The regime's safety: two pieces of evidence for one slot finalize one bank hash. -/
def Regime.Safe (r : Regime) (held : r.Held) : Prop :=
  ∀ (e e' : r.Evidence) (slot : Nat) (x y : Bytes),
    r.Finalizes held e slot x → r.Finalizes held e' slot y → x = y

/-- A chain receipt from the checkpoint to a bank hash the evidence finalizes at `slot`. -/
def Finalized (r : Regime) (held : r.Held) (cp : Checkpoint) (blocks : List Block)
    (e : r.Evidence) (slot : Nat) : Prop :=
  ∃ target, r.Finalizes held e slot target ∧ Receipt cp blocks target

/-- **Finality binds the account changes.** Under a safe regime, two receipts finalized at one
slot from one checkpoint, with chains of equal length, remove and add the same account images at
every bank, unless a SHA-256 collision or a lattice relation is exhibited. -/
theorem finalized_binds {r : Regime} {held : r.Held} (safe : r.Safe held) {cp : Checkpoint}
    {bs bs' : List Block} {e e' : r.Evidence} {slot : Nat}
    (left : Finalized r held cp bs e slot) (right : Finalized r held cp bs' e' slot)
    (len : bs.length = bs'.length) :
    (∀ (k : Nat) (b b' : Block), bs[k]? = some b → bs'[k]? = some b' →
        delta b.changes = delta b'.changes) ∨
      Collision ∨
      ∃ k : Nat, ∃ b b' : Block, bs[k]? = some b ∧ bs'[k]? = some b' ∧ Relation b.changes b'.changes := by
  obtain ⟨x, fx, s0, s, o, ch, hs⟩ := left
  obtain ⟨y, fy, s0', s', o', ch', hs'⟩ := right
  have same := safe e e' slot x y fx fy
  subst same
  rcases chain_binds o o' ch ch' len (hs.trans hs'.symm) with ⟨_, all⟩ | c | rel
  · exact .inl fun k b b' hb hb' => (all k b b' hb hb').1
  · exact .inr (.inl c)
  · exact .inr (.inr rel)

/-! ## Votes signed one by one: tower votes, and Quantumglow's form -/

/-- A signature scheme: `verify msg key sig`. -/
structure Scheme where
  verify : Bytes → Bytes → Bytes → Prop

/-- Ed25519 as Agave's `verify_strict` checks it, through the emitted circuit:
`Dsig.Curves.Ed25519.accepts_sound` states what an accepting trace establishes. -/
def ed25519 : Scheme := ⟨Dsig.Curves.Ed25519.Accepts⟩

/-- Signed votes: which ranked voters voted (`bits`), and for each of them, in rank order, the
signed message and its signature. -/
structure Votes where
  bits : List Bool
  signed : List (Bytes × Bytes)

/-- A stake quorum of individually signed votes. `key v` is the voter's verification key,
`votesFor m slot hash` that the signed message `m` votes for `hash` at `slot`. -/
def signed (scheme : Scheme) (key : Voter → Bytes) (votesFor : Bytes → Nat → Bytes → Prop)
    (num den : Nat) : Regime where
  Held := Schedule
  Evidence := Votes
  Finalizes s e slot hash :=
    e.bits.length ≤ (ranks s).length ∧ 0 < weight (ranks s) ∧
      num * weight (ranks s) ≤ den * weight (select (ranks s) e.bits) ∧
      e.signed.length = (select (ranks s) e.bits).length ∧
      ∀ p ∈ (select (ranks s) e.bits).zip e.signed,
        scheme.verify p.2.1 (key p.1) p.2.2 ∧ votesFor p.2.1 slot hash

/-- Honest voters' keys verify messages naming at most one hash per slot: the scheme's
unforgeability (only the key's holder signs) and the voting rule (an honest voter votes once per
slot). The consensus assumption; nothing here discharges it. -/
def HonestSigners (scheme : Scheme) (key : Voter → Bytes) (votesFor : Bytes → Nat → Bytes → Prop)
    (s : Schedule) (bad : Voter → Bool) : Prop :=
  ∀ v ∈ ranks s, bad v = false → ∀ (m m' sig sig' : Bytes) (slot : Nat) (x y : Bytes),
    scheme.verify m (key v) sig → scheme.verify m' (key v) sig' →
    votesFor m slot x → votesFor m' slot y → x = y

theorem mem_zip_of_mem {α β : Type} :
    ∀ {xs : List α} {ys : List β}, ys.length = xs.length → ∀ x ∈ xs, ∃ y, (x, y) ∈ xs.zip ys
  | [], _, _, _, hx => by cases hx
  | _ :: _, [], h, _, _ => by simp at h
  | a :: xs, b :: ys, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, by simp⟩
    · obtain ⟨y, hy⟩ := mem_zip_of_mem (by simpa using h) x hx
      exact ⟨y, by simp [hy]⟩

/-- **Signed votes are safe** when the faulty stake `F` of a table of stake `W` satisfies
`den * F + den * W < 2 * num * W` (for two thirds: `F < W / 3`) and honest voters sign one hash
per slot. -/
theorem signed_safe {scheme : Scheme} {key : Voter → Bytes} {votesFor : Bytes → Nat → Bytes → Prop}
    {num den : Nat} {s : Schedule} (bad : Voter → Bool)
    (faults : den * weight ((ranks s).filter bad) + den * weight (ranks s) < 2 * num * weight (ranks s))
    (honest : HonestSigners scheme key votesFor s bad) :
    (signed scheme key votesFor num den).Safe s := by
  intro e e' slot x y ⟨_, _, qe, le, se⟩ ⟨_, _, qe', le', se'⟩
  have common : ∃ v ∈ select (ranks s) e.bits, v ∈ select (ranks s) e'.bits ∧ bad v = false := by
    apply Classical.byContradiction
    intro none
    have c := Votor.cover bad (ranks s) e.bits e'.bits (fun v hp hq => by
      cases hv : bad v
      · exact False.elim (none ⟨v, hp, hq, hv⟩)
      · rfl)
    have : den * (weight (select (ranks s) e.bits) + weight (select (ranks s) e'.bits)) ≤
        den * (weight (ranks s) + weight ((ranks s).filter bad)) := Nat.mul_le_mul_left _ c
    rw [Nat.mul_add, Nat.mul_add] at this
    have two : 2 * num * weight (ranks s) = num * weight (ranks s) + num * weight (ranks s) := by
      rw [Nat.mul_assoc, Nat.two_mul]
    omega
  obtain ⟨v, hp, hq, good⟩ := common
  obtain ⟨⟨m, sig⟩, hm⟩ := mem_zip_of_mem le v hp
  obtain ⟨⟨m', sig'⟩, hm'⟩ := mem_zip_of_mem le' v hq
  obtain ⟨vm, fm⟩ := se _ hm
  obtain ⟨vm', fm'⟩ := se' _ hm'
  exact honest v ((Votor.onlyRanks _ _).subset hp) good m m' sig sig' slot x y vm vm' fm fm'

/-- Slots before this one were confirmed by tower votes; Alpenglow certificates from it on
(mainnet, measured through Helius: the last slot with on-chain bank-hash votes is 459,652,998). -/
def alpenglowStart : Nat := 459652999

/-- Tower votes: Ed25519 signatures of vote transactions under each vote account's authorized
voter (`key`), two thirds of the stake. `votesFor m slot hash`: the transaction message `m` carries
`VoteInstruction::TowerSync` (bincode tag 14) voting `slot` with bank hash `hash`. -/
def tower (key : Voter → Bytes) (votesFor : Bytes → Nat → Bytes → Prop) : Regime :=
  signed ed25519 key votesFor 2 3

/-- Tower votes are safe when less than a third of the stake is faulty. -/
theorem tower_safe {key : Voter → Bytes} {votesFor : Bytes → Nat → Bytes → Prop} {s : Schedule}
    (bad : Voter → Bool) (faults : 3 * weight ((ranks s).filter bad) < weight (ranks s))
    (honest : HonestSigners ed25519 key votesFor s bad) : (tower key votesFor).Safe s :=
  signed_safe bad (by omega) honest

/-! ## Alpenglow -/

/-- The Votor checks with the BLS aggregate computed by `Dsig.Bls12381.blsVerify` on the vote's
wire payload (`Votor.Vote.payload`) under the selected ranks' 48-byte compressed keys, the footer
opening `opens` and the schedule succession `transition`. -/
noncomputable def checks (opens : Votor.Target → Prop)
    (transition : Schedule → Schedule → Prop) : Votor.Checks := by
  classical
  exact ⟨fun v keys sig => (v.payload.map fun msg =>
      Dsig.Bls12381.blsVerify msg (keys.map (PanZk.Passkey.beBytes 48)) (PanZk.Passkey.beBytes 96 sig)).getD false,
    fun t _ => decide (opens t), fun a b => decide (transition a b)⟩

/-- Alpenglow: the receiver holds the checkpoint's voter table and the successions it accepts;
the evidence is a certificate and the target block's footer; it finalizes the footer's bank hash
at the target's slot. -/
noncomputable def alpenglow (opens : Votor.Target → Prop)
    (transition : Schedule → Schedule → Prop) : Regime where
  Held := Schedule × List Schedule
  Evidence := Votor.Certificate × Votor.Footer
  Finalizes held e slot hash := ∃ t,
    Votor.receive (checks opens transition) held.1 held.2 e.1 e.2 = some t ∧ t.slot = slot ∧
      hash = PanZk.Passkey.beBytes 32 t.bank

/-- **Alpenglow is safe** under Votor's premises: succession is functional (`Votor.Canonical`),
a footer opening binds its target (`Votor.Binding`), and in every table reached less than a fifth
of the stake is faulty and honest voters notarize one block per slot (`Votor.HonestVotes`). -/
theorem alpenglow_safe {opens : Votor.Target → Prop} {transition : Schedule → Schedule → Prop}
    {held : Schedule × List Schedule}
    (canonical : Votor.Canonical (checks opens transition))
    (binding : Votor.Binding (checks opens transition))
    (discipline : ∀ b, Votor.Chain (checks opens transition) held.1 held.2 b →
      ∃ bad : Voter → Bool, 5 * weight ((ranks b).filter bad) < weight (ranks b) ∧
        Votor.HonestVotes (checks opens transition) b bad) :
    (alpenglow opens transition).Safe held := by
  intro e e' slot x y ⟨t, rt, st, ht⟩ ⟨t', rt', st', ht'⟩
  have := Votor.unique_received_given_honest rt rt' (st.trans st'.symm) canonical binding discipline
  rw [ht, ht', this]

/-! ## Alpenglow with BLS checked by circuits -/

/-- The Votor checks of `checks` with the BLS check made by proofs of the two sidecar circuits:
an aggregate passes when the key circuit and the pairing circuit accept it, linked, on the vote's
wire payload, the selected ranks' 48-byte keys and the 96-byte signature
(`Dsig.Sidecar.Bls.Accepts`). The footer opening and the succession are `checks`'. -/
noncomputable def circuitChecks (opens : Votor.Target → Prop)
    (transition : Schedule → Schedule → Prop) : Votor.Checks := by
  classical
  exact { checks opens transition with
    bls := fun v keys sig => decide (∃ msg, v.payload = some msg ∧
      Dsig.Sidecar.Bls.Accepts msg (keys.map (PanZk.Passkey.beBytes 48)) (PanZk.Passkey.beBytes 96 sig)) }

/-- Alpenglow as a receiver of circuit proofs runs it: `alpenglow` with `circuitChecks`. -/
noncomputable def alpenglowCircuit (opens : Votor.Target → Prop)
    (transition : Schedule → Schedule → Prop) : Regime where
  Held := Schedule × List Schedule
  Evidence := Votor.Certificate × Votor.Footer
  Finalizes held e slot hash := ∃ t,
    Votor.receive (circuitChecks opens transition) held.1 held.2 e.1 e.2 = some t ∧ t.slot = slot ∧
      hash = PanZk.Passkey.beBytes 32 t.bank

/-- An aggregate the circuits accept passes `blsVerify`. `hE` is `G1` membership by the
endomorphism test, which the key circuit checks; `DsigReal.Bls12381Group.endoG1` proves it from
Mathlib's group law (in the `dsig_real` project, which this one does not require). -/
theorem circuit_bls (hE : Dsig.Bls12381.EndoG1) {opens : Votor.Target → Prop}
    {transition : Schedule → Schedule → Prop} (v : Votor.Vote) (keys : List Nat) (sig : Nat)
    (ok : (circuitChecks opens transition).bls v keys sig = true) :
    (checks opens transition).bls v keys sig = true := by
  simp only [circuitChecks, decide_eq_true_eq] at ok
  obtain ⟨msg, hp, acc⟩ := ok
  simp only [checks, hp, Option.map_some, Option.getD_some]
  exact Dsig.Sidecar.Bls.accepts_sound hE acc

/-- **What the circuits finalize, Alpenglow finalizes.** A certificate whose aggregates the BLS
circuits accept, received against the held schedules, finalizes under `alpenglow` the bank hash
it finalizes under `alpenglowCircuit`. -/
theorem alpenglowCircuit_finalizes (hE : Dsig.Bls12381.EndoG1) {opens : Votor.Target → Prop}
    {transition : Schedule → Schedule → Prop} {held : Schedule × List Schedule}
    {e : Votor.Certificate × Votor.Footer} {slot : Nat} {hash : Bytes}
    (fin : (alpenglowCircuit opens transition).Finalizes held e slot hash) :
    (alpenglow opens transition).Finalizes held e slot hash := by
  obtain ⟨t, rt, st, ht⟩ := fin
  exact ⟨t, Votor.receive_mono (circuit_bls hE) rfl rfl rt, st, ht⟩

/-- **Alpenglow with circuit-checked BLS is safe** under `alpenglow_safe`'s premises, which are
stated of the BLS check `blsVerify` itself. -/
theorem alpenglowCircuit_safe (hE : Dsig.Bls12381.EndoG1) {opens : Votor.Target → Prop}
    {transition : Schedule → Schedule → Prop} {held : Schedule × List Schedule}
    (canonical : Votor.Canonical (checks opens transition))
    (binding : Votor.Binding (checks opens transition))
    (discipline : ∀ b, Votor.Chain (checks opens transition) held.1 held.2 b →
      ∃ bad : Voter → Bool, 5 * weight ((ranks b).filter bad) < weight (ranks b) ∧
        Votor.HonestVotes (checks opens transition) b bad) :
    (alpenglowCircuit opens transition).Safe held := fun e e' slot x y fx fy =>
  alpenglow_safe canonical binding discipline e e' slot x y
    (alpenglowCircuit_finalizes hE fx) (alpenglowCircuit_finalizes hE fy)

/-! ## What a receiver of the BLS proofs pins

A receiver of the two sidecar proofs (`dsig-sidecar` `bls12381::BlsAggregate::verify`) pins their
public bits to a key table (each 48-byte key with its inclusion bit), the signature, `H` of the
message and an aggregate key (`Dsig.Sidecar.Bls.receive_accepts`). For a Votor aggregate the table
is the schedule's ranked voters with the certificate's bitmap (`keyTable (ranks s) a.bits`); its
included keys are exactly the keys Votor selects (`included_keyTable`), so the receiver's check is
`circuitChecks`' BLS check of Votor's vote (`received_bls`). The ranked voters are Svm's
`Alpenglow.ranked` (`SolanaLift.Consensus.Ranked.ranks_schedule`). -/

/-- The key table of an aggregate over the ranked voters `vs` with bitmap `bits`: each voter's
48-byte key with its bit, in rank order, as far as the bitmap goes. -/
def keyTable (vs : List Voter) (bits : List Bool) : List (List UInt8 × Bool) :=
  (vs.zip bits).map fun p => (PanZk.Passkey.beBytes 48 p.1.key, p.2)

theorem included_keyTable : ∀ (vs : List Voter) (bits : List Bool),
    Dsig.Sidecar.Bls.included (keyTable vs bits) =
      (Votor.select vs bits).map fun v => PanZk.Passkey.beBytes 48 v.key
  | [], _ => by simp [keyTable, Dsig.Sidecar.Bls.included, Votor.select]
  | _ :: _, [] => by simp [keyTable, Dsig.Sidecar.Bls.included, Votor.select]
  | v :: vs, b :: bs => by
    have ih := included_keyTable vs bs
    simp only [keyTable, Dsig.Sidecar.Bls.included] at ih ⊢
    cases b <;> simp [Votor.select, ih]

open Dsig.Bls12381 Dsig.Sidecar Dsig.Sidecar.Bls in
/-- What the receiver of the two BLS proofs establishes by checking them: both circuits hold, every
key copy's public bits are pinned to its row of `table`, the key chain runs from the identity to an
aggregate key `(ax, ay)`, and the pairing copy's public bits are pinned to the signature, `H` of
`msg` and that key (the hypotheses of `receive_accepts` besides the byte lengths). -/
def BlsReceived (msg : List UInt8) (table : List (List UInt8 × Bool)) (sig : List UInt8) : Prop :=
  ∃ (kin pin : Nat → Fp) (hx hy : Fp2) (ax ay : Fp),
    0 < table.length ∧ hashToG2 msg dstPop = .aff hx hy ∧
    (stack table.length Key.circuit Key.circuit.lgStride).Holds kin ∧
    (∀ i, i < table.length → kin (stackIdx (Key.circuit.lgStride 0) i 0) = 1) ∧
    Key.chainIns.map (Key.blk kin 0) = [1, 0, 0] ∧
    (∀ c, 1 ≤ c → c < table.length →
      Key.chainIns.map (Key.blk kin c) = Key.chainOuts.map (Key.blk kin (c - 1))) ∧
    Key.chainOuts.map (Key.blk kin (table.length - 1)) = [0, ax, ay] ∧
    (∀ c (hc : c < table.length), PubPinned (Key.blk kin c) Key.pubSlots (keyPub table[c].1 table[c].2)) ∧
    PairingCircuit.circuit.Holds pin ∧
    PubPinned pin PairingCircuit.pubSlots (pairPub sig hx hy ax ay)

/-- **The receiver's check is Votor's circuit BLS check.** Proofs received against the key table of
the ranked voters `vs` and a bitmap, the 96-byte signature and the vote's wire payload pass
`circuitChecks`' BLS check for exactly the keys Votor selects with that bitmap, so a certificate
whose aggregates were received this way is one `alpenglowCircuit` receives. -/
theorem received_bls {opens : Votor.Target → Prop} {transition : Schedule → Schedule → Prop}
    {v : Votor.Vote} {msg : List UInt8} {vs : List Voter} {bits : List Bool} {sig : Nat}
    (payload : v.payload = some msg)
    (received : BlsReceived msg (keyTable vs bits) (PanZk.Passkey.beBytes 96 sig)) :
    (circuitChecks opens transition).bls v ((Votor.select vs bits).map Voter.key) sig = true := by
  obtain ⟨kin, pin, hx, hy, ax, ay, hn, hH, hk, hones, hstart, hlink, hend, hkpin, hp, hppin⟩ := received
  have keys : ∀ e ∈ keyTable vs bits, e.1.length = 48 := by
    intro e he
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 he
    exact PanZk.Passkey.Sha256Words.beBytes_length 48 _
  have acc := Dsig.Sidecar.Bls.receive_accepts keys (PanZk.Passkey.Sha256Words.beBytes_length 96 sig)
    hn hH hk hones hstart hlink hend hkpin hp hppin
  rw [included_keyTable] at acc
  simp only [circuitChecks, decide_eq_true_eq, List.map_map]
  exact ⟨msg, payload, acc⟩

/-! ## Stake and epochs -/

/-- Every account owned by the stake or vote program, by key in increasing order. -/
abbrev StakeAccounts := List (Bytes × PanZk.Solana.Account)

/-- Apply the changes of one bank to the tracked accounts: a change whose old or new account is
owned by one of `programs` replaces (or removes) that key's entry. Because a step's table is the
bank's complete net change (`chain_binds`), the tracked set stays complete. -/
def track (programs : List Bytes) (sa : StakeAccounts) (cs : List PanZk.Solana.Change) : StakeAccounts :=
  cs.foldl (fun sa c =>
    let owned := fun (a : PanZk.Solana.Account) => programs.contains a.owner
    let relevant := (c.old.map owned).getD false || (c.new.map owned).getD false
    if !relevant then sa else
    let rest := sa.filter (·.1 != c.key)
    match c.new with
    | none => rest
    | some a => (rest ++ [(c.key, a)]).mergeSort (fun x y => decide (x.1 ≤ y.1))) sa

/-- Validator-set succession. At the checkpoint the verifier holds, besides the bank hash, the
complete stake and vote accounts (`held`; a lattice hash cannot open a subset of accounts, so
completeness at the checkpoint is trusted, and afterwards maintained by `track`). `rule` is
Agave's epoch-stakes computation (`runtime/src/epoch_stakes.rs`, `vote/src/vote_account.rs`:
activation against stake history, the BLS key of each vote account, the VAT filter and the 2000
cap, ranks by descending stake then ascending key; Svm's `Alpenglow.ranked`) from the tracked
accounts at the first bank of an epoch. A schedule `b` succeeds `a` when it is `rule` applied to
the accounts tracked along the chain up to that boundary. -/
def Succession (programs : List Bytes) (rule : StakeAccounts → Nat → Schedule)
    (held : StakeAccounts) (blocks : List Block) (boundary : Nat → Nat) (a b : Schedule) : Prop :=
  b.epoch = a.epoch + 1 ∧
    b = rule ((blocks.take (boundary b.epoch)).foldl (fun sa x => track programs sa x.changes) held) b.epoch

/-- **The receipt determines the schedules.** Two chains whose change tables agree at every bank
determine the same tracked accounts, hence the same successor schedule. -/
theorem succession_binds (programs : List Bytes) (rule : StakeAccounts → Nat → Schedule)
    (held : StakeAccounts) (boundary : Nat → Nat) {bs bs' : List Block}
    (same : ∀ (k : Nat) (b b' : Block), bs[k]? = some b → bs'[k]? = some b' → b.changes = b'.changes)
    (len : bs.length = bs'.length) {a b b' : Schedule}
    (hb : Succession programs rule held bs boundary a b)
    (hb' : Succession programs rule held bs' boundary a b') (epoch : b.epoch = b'.epoch) :
    b = b' := by
  have tables : bs.map Block.changes = bs'.map Block.changes := by
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_map]
    cases hk : bs[k]? with
    | none =>
      have : bs'[k]? = none := by
        rw [List.getElem?_eq_none_iff] at hk ⊢; omega
      simp [this]
    | some x =>
      obtain ⟨y, hy⟩ : ∃ y, bs'[k]? = some y := by
        have := (List.getElem?_eq_some_iff.1 hk).1
        exact ⟨bs'[k]'(by omega), by simp [show k < bs'.length by omega]⟩
      simp [hy, same k x y hk hy]
  have fold (n : Nat) : (bs.take n).foldl (fun sa x => track programs sa x.changes) held =
      (bs'.take n).foldl (fun sa x => track programs sa x.changes) held := by
    have t : (bs.take n).map Block.changes = (bs'.take n).map Block.changes := by
      rw [List.map_take, List.map_take, tables]
    rw [← List.foldl_map (f := Block.changes) (g := track programs),
      ← List.foldl_map (f := Block.changes) (g := track programs), t]
  rw [hb.2, hb'.2, epoch, fold]

end Solana.Consensus

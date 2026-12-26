-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.QAx
import Solana.QAxCert
import PanZk.Zkvm.NodeLogSigns
import PanZk.Zkvm.Samasika.Finality
import Dsig.Tactics.StdAxioms

/-!
# QAx Anchor Quorum (> 27 Seats): Raw-Stake Intersection, `SignsOnce` Non-Conviction, and Sub-2/3 Refusal

On Solana L1, `vault_node.so`'s `ANCHOR (41)` instruction checks Ed25519 signatures directly
(`MAX_L1_ANCHOR_SEATS = 27`) so unsigned `SSQULOG1` anchors can never spam L1. For rosters with
more than `27` seats (`28..1,024+`), the sequencer and committee automatically switch from L1
Ed25519 `ANCHOR (41)` seals to succinct post-quantum `QAx` one-time hash certificates carried in
batch metadata and pinned to `RootPublicFrame.roster_or_qax_root`.

Building directly on `Solana.QAx` / `Solana.QAxCert` (`certificate_safe`, `proved_safe_of_calls`),
`PanZk.Zkvm.NodeLogSigns` (`Life`, `one_anchor_a_number`), and `PanZk.Zkvm.Samasika.Finality`
(`Table.Quorum`, `Table.quorums_share`), this module establishes:

* `regime_switches_above_27`: the automatic anchor regime switches from L1 Ed25519 (`≤ 27` seats)
  to `QAx` proof-metadata certificates iff `27 < n`.
* `two_qax_anchors_intersect_over_one_third_raw_stake`: any two `> 2/3` raw-stake `QAx` anchor
  certificates at the same `(vault, logSeq)` with conflicting `(inputs, da)` payloads intersect on
  a subset holding strictly more than `1/3` of total raw stake, and every seat in that intersection
  exhibits self-proving `DoubleQAxSeal` equivocation evidence at the same one-time `QAx` leaf.
* `double_qax_seal_is_fault_or_forgery` and `honest_signsonce_never_double_qax_seals`: any seat
  obeying WAL-before-sign `SignsOnce` (`NodeLogSigns.Life`) with unforged `QAx` signatures can never
  produce valid `DoubleQAxSeal` evidence, even across arbitrary crashes and restarts.
* `qax_anchor_safety_under_one_third_faults` and `qax_anchor_proved_safe`: safety of both direct
  `QAx` anchor quorums and `CertCircuitSound`-backed proved `QAx` certificates (`num = 2, den = 3`)
  whenever faulty stake is strictly below `1/3`.
* `tooth_sub_two_thirds_qax_stake_rejected`: concrete 64-seat unequal-stake (`64 > 27`, `QAx`
  regime) refusal of both `< 2/3` and exact `2/3` raw stake alongside acceptance strictly above `2/3`.
-/

namespace PanZk.Zkvm.QAxAnchorQuorum

open PanZk.Zkvm.NodeLog (Bytes)
open PanZk.Zkvm.NodeLogSigns (B32 Life code kind Said one_anchor_a_number)
open PanZk.Zkvm.Samasika.Finality (Table weight weight_mono)

set_option autoImplicit false

/-! ## Option 1 regime switch (`≤ 27` L1 Ed25519 vs `> 27` QAx proof metadata) -/

/-- Maximum Ed25519 signers verified directly in one Solana L1 `ANCHOR (41)` transaction (`MAX_L1_ANCHOR_SEATS`). -/
def maxL1AnchorSeats : Nat := 27

/-- Witness seal transport regime selected from active seat count. -/
inductive AnchorRegime where
  | ed25519L1
  | qaxProofMetadata
  deriving DecidableEq, Repr

/-- Automatic switch: L1 Ed25519 `ANCHOR (41)` for `≤ 27` seats, `QAx` proof metadata for `> 27` seats. -/
def regimeFor (nSeats : Nat) : AnchorRegime :=
  if nSeats ≤ maxL1AnchorSeats then .ed25519L1 else .qaxProofMetadata

theorem regime_switches_above_27 (n : Nat) :
    regimeFor n = .qaxProofMetadata ↔ maxL1AnchorSeats < n := by
  unfold regimeFor
  split
  · simp; omega
  · simp; omega

/-! ## QAx anchor vote messages and self-proving `DoubleQAxSeal` equivocation evidence -/

/-- `QAx` vote kind index reserved for `ANCHOR` micro-batch seals (`QAX_ANCHOR_KIND`). -/
def qaxAnchorKind : Nat := 0

/-- `"SSQQAXA1"` domain tag binding `(vault, inputs_root, zoda_da_root)` into the 32-byte `QAx` payload. -/
def qaxAnchorTag : Bytes := [0x53, 0x53, 0x51, 0x51, 0x41, 0x58, 0x41, 0x31]

/-- Canonical 32-byte `QAx` anchor payload matching Rust `anchor::qax_anchor_payload`. -/
def keccakAnchorPayload (V i r : B32) : Bytes :=
  Dsig.Emit.keccak256 (qaxAnchorTag ++ V.1 ++ Dsig.Emit.keccak256 (i.1 ++ r.1))

/-- Full `QAx` vote message (`Solana.QAx.message 0 logSeq payload`) signed by each seat at `logSeq`. -/
def qaxAnchorMsg (payload : B32 → B32 → B32 → Bytes) (V : B32) (n : UInt64) (i r : B32) : Bytes :=
  Solana.QAx.message qaxAnchorKind n.toNat (payload V i r)

/-- Both conflicting `QAx` anchor messages at the same `logSeq` address the exact same one-time leaf `leafOf p n.toNat 0`. -/
theorem qaxAnchorMsg_same_leaf (p : Solana.QAx.Params) (payload : B32 → B32 → B32 → Bytes)
    (V : B32) (n : UInt64) (i r i' r' : B32) :
    Solana.QAx.voteLeaf p (qaxAnchorMsg payload V n i r) =
      Solana.QAx.voteLeaf p (qaxAnchorMsg payload V n i' r') := by
  have hdrop : ∀ bs : Bytes,
      ((Solana.QAx.message qaxAnchorKind n.toNat bs).drop 1).take 8 = Solana.QAx.le64 n.toNat := by
    intro bs
    unfold Solana.QAx.message
    have hlen : (Solana.QAx.le64 n.toNat).length = 8 := by simp [Solana.QAx.le64, Solana.QAx.le32]
    simpa [List.drop_succ_cons] using List.take_left' hlen (l₂ := bs)
  unfold Solana.QAx.voteLeaf qaxAnchorMsg
  rw [hdrop, hdrop]
  rfl

/-- **Self-proving `DoubleQAxSeal` equivocation evidence**: two conflicting `(inputs, da)` seals at the
same `(vault, logSeq)` whose `QAx` anchor messages both verify under the same seat's pinned epoch key. -/
structure DoubleQAxSeal (p : Solana.QAx.Params) (ks : Solana.QAx.Kinds)
    (payload : B32 → B32 → B32 → Bytes) (V : B32) (key : Bytes)
    (n : UInt64) (i r i' r' : B32) (sig₁ sig₂ : Bytes) : Prop where
  distinctRoots : ¬(i = i' ∧ r = r')
  distinctPayloads : payload V i r ≠ payload V i' r'
  first : Solana.QAx.verify p ks (qaxAnchorMsg payload V n i r) key sig₁ = true
  second : Solana.QAx.verify p ks (qaxAnchorMsg payload V n i' r') key sig₂ = true

/-! ## WAL-before-sign (`SignsOnce`) non-conviction for `QAx` seats -/

/-- Every verified `QAx` anchor vote under `key` for `(V, n, i, r)` was durably emitted by the seat's WAL. -/
def UnforgedQAx (p : Solana.QAx.Params) (ks : Solana.QAx.Kinds)
    (payload : B32 → B32 → B32 → Bytes) (V : B32) (key : Bytes) (out : List Said) : Prop :=
  ∀ (n : UInt64) (i r : B32) (sig : Bytes),
    Solana.QAx.verify p ks (qaxAnchorMsg payload V n i r) key sig = true →
      ∃ w, Said.seal n i r w ∈ out

/-- A seat obeying `SignsOnce` (`NodeLogSigns.Life`) with unforged `QAx` epoch signatures. -/
def RuledQAx (p : Solana.QAx.Params) (ks : Solana.QAx.Kinds)
    (payload : B32 → B32 → B32 → Bytes) (V : B32) (key : Bytes) : Prop :=
  ∃ (C : PanZk.Zkvm.NodeLog.Sum) (out : List Said) (d : Bytes),
    Life C code kind [] out d ∧ UnforgedQAx p ks payload V key out

/-- **Any `DoubleQAxSeal` against a WAL-following seat exhibits a forged `QAx` vote.** -/
theorem double_qax_seal_is_fault_or_forgery {p : Solana.QAx.Params} {ks : Solana.QAx.Kinds}
    {payload : B32 → B32 → B32 → Bytes} {V : B32} {key : Bytes}
    {C : PanZk.Zkvm.NodeLog.Sum} {out : List Said} {d : Bytes}
    (life : Life C code kind [] out d)
    {n : UInt64} {i r i' r' : B32} {sig₁ sig₂ : Bytes}
    (ev : DoubleQAxSeal p ks payload V key n i r i' r' sig₁ sig₂) :
    ∃ (i₀ r₀ : B32) (sig₀ : Bytes),
      Solana.QAx.verify p ks (qaxAnchorMsg payload V n i₀ r₀) key sig₀ = true ∧
        ∀ w, Said.seal n i₀ r₀ w ∉ out := by
  by_cases h₁ : ∃ w, Said.seal n i r w ∈ out
  · by_cases h₂ : ∃ w, Said.seal n i' r' w ∈ out
    · obtain ⟨w₁, hw₁⟩ := h₁
      obtain ⟨w₂, hw₂⟩ := h₂
      obtain ⟨hi, hr, -⟩ := one_anchor_a_number life hw₁ hw₂
      exact absurd ⟨hi, hr⟩ ev.distinctRoots
    · exact ⟨i', r', sig₂, ev.second, fun w hw => h₂ ⟨w, hw⟩⟩
  · exact ⟨i, r, sig₁, ev.first, fun w hw => h₁ ⟨w, hw⟩⟩

/-- **An honest `SignsOnce` validator can never produce a `DoubleQAxSeal`**, through every crash and restart. -/
theorem honest_signsonce_never_double_qax_seals {p : Solana.QAx.Params} {ks : Solana.QAx.Kinds}
    {payload : B32 → B32 → B32 → Bytes} {V : B32} {key : Bytes}
    (honest : RuledQAx p ks payload V key)
    (n : UInt64) (i r i' r' : B32) (sig₁ sig₂ : Bytes) :
    ¬DoubleQAxSeal p ks payload V key n i r i' r' sig₁ sig₂ := fun ev => by
  obtain ⟨C, out, d, life, unforged⟩ := honest
  obtain ⟨i₀, r₀, sig₀, hok, hnever⟩ := double_qax_seal_is_fault_or_forgery life ev
  obtain ⟨w, hw⟩ := unforged n i₀ r₀ sig₀ hok
  exact hnever w hw

/-! ## `> 2/3` raw-stake `QAx` anchor certificates and `> 1/3` intersection -/

section Quorums

variable {ι : Type}

/-- A certified `> 2/3` raw-stake `QAx` anchor seal over table `T` (`2 * T.total < 3 * T.signed signers`). -/
structure QAxAnchorCert (T : Table ι) (p : Solana.QAx.Params) (ks : Solana.QAx.Kinds)
    (payload : B32 → B32 → B32 → Bytes) (key : ι → Bytes) (V : B32) where
  logSeq : UInt64
  inputs : B32
  da : B32
  signers : ι → Bool
  sig : ι → Bytes
  good : ∀ j ∈ T.voters, signers j = true →
    Solana.QAx.verify p ks (qaxAnchorMsg payload V logSeq inputs da) (key j) (sig j) = true
  quorum : T.Quorum signers

/-- **Two conflicting `QAx` anchor certificates at the same `logSeq` intersect on strictly more than
`1/3` of total raw stake, and every seat in the intersection yields self-proving `DoubleQAxSeal` evidence.** -/
theorem two_qax_anchors_intersect_over_one_third_raw_stake
    {T : Table ι} {p : Solana.QAx.Params} {ks : Solana.QAx.Kinds}
    {payload : B32 → B32 → B32 → Bytes} {key : ι → Bytes} {V : B32}
    (A B : QAxAnchorCert T p ks payload key V)
    (sameSeq : A.logSeq = B.logSeq)
    (distinctRoots : ¬(A.inputs = B.inputs ∧ A.da = B.da))
    (distinctPayloads : payload V A.inputs A.da ≠ payload V B.inputs B.da) :
    T.total < 3 * T.signed (fun j => A.signers j && B.signers j) ∧
      ∀ j ∈ T.voters, (A.signers j && B.signers j) = true →
        DoubleQAxSeal p ks payload V (key j) A.logSeq A.inputs A.da B.inputs B.da (A.sig j) (B.sig j) := by
  refine ⟨T.quorums_share A.quorum B.quorum, fun j hj hab => ?_⟩
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
  have hB := B.good j hj hb
  rw [← sameSeq] at hB
  exact ⟨distinctRoots, distinctPayloads, A.good j hj ha, hB⟩

/-- **Safety of `QAx` anchor quorums under `≤ 1/3` faulty raw stake**: if at most `1/3` of raw stake
is off the rules (`T.Third off`) and every honest seat obeys `SignsOnce` (`RuledQAx`), then two
`QAx` anchor certificates at the same `logSeq` either agree on `(inputs, da)` or exhibit a collision
in `payload`. -/
theorem qax_anchor_safety_under_one_third_faults
    {T : Table ι} {p : Solana.QAx.Params} {ks : Solana.QAx.Kinds}
    {payload : B32 → B32 → B32 → Bytes} {key : ι → Bytes} {V : B32}
    {off : ι → Bool}
    (honest : ∀ j ∈ T.voters, off j = false → RuledQAx p ks payload V (key j))
    (fewFaults : T.Third off)
    (A B : QAxAnchorCert T p ks payload key V)
    (sameSeq : A.logSeq = B.logSeq) :
    (A.inputs = B.inputs ∧ A.da = B.da) ∨ payload V A.inputs A.da = payload V B.inputs B.da := by
  by_cases hroots : A.inputs = B.inputs ∧ A.da = B.da
  · exact Or.inl hroots
  · by_cases hpay : payload V A.inputs A.da = payload V B.inputs B.da
    · exact Or.inr hpay
    · exfalso
      obtain ⟨hinter, hdouble⟩ := two_qax_anchors_intersect_over_one_third_raw_stake A B sameSeq hroots hpay
      have hle := weight_mono T.stake (l := T.voters)
        (a := fun j => A.signers j && B.signers j) (b := off) fun j hj hab => by
        cases ho : off j with
        | true => rfl
        | false =>
          exact absurd (hdouble j hj hab) (honest_signsonce_never_double_qax_seals (honest j hj ho) _ _ _ _ _ _ _)
      unfold Table.Third Table.signed at fewFaults
      unfold Table.signed at hinter
      omega

end Quorums

/-! ## Bridge to `Solana.QAxCert` (`proved_safe_of_calls`) at `2/3` raw-stake threshold -/

/-- **Proved `QAx` anchor certificates (`dsig_agg::qax::prove_certificate`) inherit `Solana.QAxCert`
safety at `num = 2, den = 3`**: whenever faulty stake is strictly below `1/3` of total raw stake
(`3 * F < W`) and honest voters sign at most one anchor payload per `logSeq`, two accepted `QAx`
certificate proofs at the same `logSeq` agree on the committed anchor payload. -/
theorem qax_anchor_proved_safe {p : Solana.QAx.Params} {ks : Solana.QAx.Kinds}
    {key : Solana.Votor.Voter → Bytes} {s : Solana.Votor.Schedule}
    {accepts : Bytes → Nat → Bytes → List Bool → Prop}
    {e e' : Bytes × List Bool} {w w' : Nat → Bytes → Solana.QAx.CertWit}
    (circuit : Solana.QAx.CertCircuitSound p ks key qaxAnchorKind 2 3 s accepts e.1 e.2 w)
    (circuit' : Solana.QAx.CertCircuitSound p ks key qaxAnchorKind 2 3 s accepts e'.1 e'.2 w')
    (bad : Solana.Votor.Voter → Bool)
    (faults : 3 * Solana.Votor.weight ((Solana.Votor.ranks s).filter bad) < Solana.Votor.weight (Solana.Votor.ranks s))
    (honest : ∀ slot x y, Solana.Consensus.HonestSigners (Solana.QAx.scheme p ks) key
      (Solana.QAx.votesAs qaxAnchorKind) s bad
      ((Solana.QAx.witVotes p ks key qaxAnchorKind s e.2 w slot x).signed ++
        (Solana.QAx.witVotes p ks key qaxAnchorKind s e'.2 w' slot y).signed)) :
    (Solana.QAx.proved accepts).Agree s e e' :=
  Solana.QAx.proved_safe_of_calls circuit circuit' bad (by omega) honest

/-! ## Tooth: 64-seat unequal-stake (`> 27`, QAx regime) sub-`2/3` and exact-`2/3` refusal -/

/-- Unequal raw stake across 64 seats (`> 27`, triggering `AnchorRegime.qaxProofMetadata`):
seats `0..15` hold `100` each (`1600`), seats `16..31` hold `50` each (`800`),
seats `32..47` hold `25` each (`400`), and seats `48..63` hold `12` each (`192`),
except seat `63` holds `20` so total raw stake is exactly `3000` (`2/3 = 2000`). -/
def stake64 (j : Fin 64) : Nat :=
  if j.1 < 16 then 100
  else if j.1 < 32 then 50
  else if j.1 < 48 then 25
  else if j.1 < 63 then 12
  else 20

def table64 : Table (Fin 64) where
  voters := List.finRange 64
  stake := stake64
  total := 3000
  total_ge := by decide
  nodup := List.nodup_finRange 64

/-- **Tooth: on a 64-seat unequal-stake `QAx` roster (`total = 3000`), exact `2/3` (`2000`, seats `0..23`)
and sub-`2/3` (`1950`, seats `0..22`) are both rejected, while adding one seat (`2050`, seats `0..24`)
strictly exceeds `2/3` and is accepted — and the regime switch selects `QAx` for 28, 64, and 256 seats
while keeping Ed25519 L1 `ANCHOR (41)` at 27 seats.** -/
theorem tooth_sub_two_thirds_qax_stake_rejected :
    regimeFor 27 = .ed25519L1 ∧
    regimeFor 28 = .qaxProofMetadata ∧
    regimeFor 64 = .qaxProofMetadata ∧
    regimeFor 256 = .qaxProofMetadata ∧
    table64.signed (fun _ => true) = 3000 ∧
    table64.signed (fun j => decide (j.1 < 23)) = 1950 ∧
    ¬table64.Quorum (fun j => decide (j.1 < 23)) ∧
    table64.signed (fun j => decide (j.1 < 24)) = 2000 ∧
    ¬table64.Quorum (fun j => decide (j.1 < 24)) ∧
    table64.signed (fun j => decide (j.1 < 25)) = 2050 ∧
    table64.Quorum (fun j => decide (j.1 < 25)) := by
  decide

/-! ## The commitment of a QAx roster

What `dsig_agg::qax::Roster::commitment` hashes: the tag, the number of voters, and for each
voter in order the length of its epoch key, the key and its raw stake. A vault whose committee
is a QAx roster holds the Keccak-256 digest of these bytes, and a settlement names that digest
(`SolanaLift.Vault.Clean.qax_clean_settle_atomic_rotation_sound`). -/

def qaxRosterBytes {ι : Type} (T : Table ι) (key : ι → Bytes) : Bytes :=
  "dsig-agg/qax-roster/v1".toUTF8.data.toList ++ Solana.QAx.le64 T.voters.length ++
    T.voters.flatMap fun j => Solana.QAx.le64 (key j).length ++ key j ++ Solana.QAx.le64 (T.stake j)

def qaxCommitteeRoot {ι : Type} (T : Table ι) (key : ι → Bytes) : Bytes :=
  Dsig.Emit.keccak256 (qaxRosterBytes T key)

#assert_std_axioms
  regime_switches_above_27
  qaxAnchorMsg_same_leaf
  double_qax_seal_is_fault_or_forgery
  honest_signsonce_never_double_qax_seals
  two_qax_anchors_intersect_over_one_third_raw_stake
  qax_anchor_safety_under_one_third_faults
  qax_anchor_proved_safe
  tooth_sub_two_thirds_qax_stake_rejected

end PanZk.Zkvm.QAxAnchorQuorum

-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.SettleExtract
import SolanaLift.Whole.Statement

/-!
# A full vault's committee vote and the producer's certificate

The full vault counts distinct indices in an Ed25519 instruction. Samasika
counts stake. A lower bound on the stake behind each roster index makes
the conversion possible. We count each voter once, even when many voters
use a single seat.

The interpretation of the sysvar, the roster and the header as votes for
the particular producer chain comes from outside the machine. So do the
state assigned to that chain and finality of the preceding statement.
The current statement's quorum and finality are derived here.
-/

namespace SolanaLift.SolanaSquared.Whole
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault SolanaLift.Vault.Settle
open SolanaLift.Vault.Stakers (Ed25519At)
open PanZk.Zkvm.SolanaSquared.Book (Dg)
open PanZk.Zkvm.Samasika (Block)
open PanZk.Zkvm.Samasika.Finality (Table Statement weight weight_cons behind weight_behind)
open Dsig.Piop

set_option autoImplicit false
variable {ι : Type}

/-- The selected voters include the weight behind each distinct index
in the list. The threshold uses the table's stated total, which can be
greater than the sum of its listed votes. -/
theorem roster_quorum (T : Table ι) (seat : ι → Nat) (signed : List Nat)
    {n q unit : Nat} (nd : signed.Nodup) (many : q ≤ signed.length)
    (valid : ∀ j ∈ signed, j < n)
    (floor_ : ∀ j, j < n → unit ≤ behind T.stake T.voters seat j)
    (threshold : 2 * T.total < 3 * (q * unit)) :
    T.Quorum (fun i => decide (seat i ∈ signed)) := by
  have lower : ∀ xs : List Nat, (∀ j ∈ xs, j < n) →
      xs.length * unit ≤ weight (behind T.stake T.voters seat) xs (fun _ => true) := by
    intro xs
    induction xs with
    | nil => intro _; simp [weight]
    | cons j xs ih =>
      intro all
      have a := floor_ j (all j List.mem_cons_self)
      have b := ih fun k hk => all k (List.mem_cons_of_mem _ hk)
      rw [List.length_cons, Nat.succ_mul, weight_cons, if_pos rfl]
      omega
  have h := lower signed valid
  rw [weight_behind _ _ _ _ signed nd] at h
  simp only [Bool.true_and] at h
  exact Nat.lt_of_lt_of_le threshold
    (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right unit many) h))

variable {E M : Type} [LawfulIntegralDomain E] [DecidableEq E] {s : Setup E ι M}

/-- Each entry matching an assigned key and the header word in the
specified instruction counts as a network vote for the producer chain.
This is the observer's correspondence with network signatures, including
the association of keys to seats. It does not assume a quorum. -/
def Setup.HeaderVotes (s : Setup E ι M) (g : GuestMem) (sys holders D : Nat)
    (seat : ι → Nat) (prior : Statement Block) : Prop :=
  ∀ ix w len N, g.load .b1 (.ofNat (D + (1 + headerLen))) = some (.ofNat ix) →
    Ed25519At g sys ix w len N → ∀ e, e < N → ∀ i ∈ (s.net.table prior).voters,
    CommitteeSigned g w len (w + 2 + 14 * e) (holders + 32 * seat i)
      (tagB "SSQCERT1" ++ dgB (headerDigest s.keccak g D)) →
    s.net.signs i ((s.producers (dgOf g (.ofNat (D + hPost)))).run.cert :: prior)

/-- The post-state named by the header has the certificate required by
`Setup.Certified` when the observer's state and signature readings agree
with this instruction, and the threshold covers enough stake. -/
theorem Setup.certified_of_vouched {g : GuestMem} {vault sys D n q unit : Nat}
    {prior : Statement Block} {seat : ι → Nat}
    (previous : s.net.Final prior)
    (state : s.stateOf (s.producers (dgOf g (.ofNat (D + hPost)))).run.cert =
      dgOf g (.ofNat (D + hPost)))
    (votes : s.HeaderVotes g sys (D + (2 + headerLen)) D seat prior)
    (floor_ : ∀ j, j < n → unit ≤
      behind (s.net.table prior).stake (s.net.table prior).voters seat j)
    (threshold : 2 * (s.net.table prior).total < 3 * (q * unit))
    (v : Vouched s.keccak g vault sys (D + (2 + headerLen)) D "SSQMEMB1" (1 + headerLen) n q
      (aData + vCommittee + 72) (tagB "SSQCERT1" ++ dgB (headerDigest s.keccak g D))) :
    s.Certified (dgOf g (.ofNat (D + hPost))) := by
  obtain ⟨ix, w, len, N, index, ed, signed, nd, many, each⟩ := v.ed
  refine ⟨(s.producers _).run.cert :: prior, ⟨?_, previous⟩, List.mem_cons_self, state⟩
  refine ⟨_, ?_, roster_quorum (s.net.table prior) seat signed nd many
    (fun j hj => (each j hj).1) floor_ threshold⟩
  intro i hi marked
  obtain ⟨_, e, he, entry⟩ := each (seat i) (of_decide_eq_true marked)
  exact votes ix w len N index ed e he i hi entry

/-- The certificate is for the post-state on the eighth account checked
by this particular successful SETTLE. The account and the header are
compared by the handler. The observer interprets only the header. -/
theorem Setup.certified_of_committee_settlement
    {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) (H : Hashes S s.keccak)
    {g0 g g' : GuestMem} {c D l n : Nat} {A L : Nat → Nat}
    (B : Began g0 g c A L D l) (W0 : Whole g D l)
    (r : settle.eval S statements (n + 1) 1 g = .ok g')
    (active : g.load .b1 (.ofNat (A 1 + (aData + vEntries))) ≠ some 1)
    {vn vf vq : UInt64} (sc : SoundCommittee g (A 1) vn vf vq)
    {prior : Statement Block} {seat : ι → Nat} {unit : Nat}
    (previous : s.net.Final prior)
    (state : s.stateOf (s.producers (dgOf g (.ofNat (D + hPost)))).run.cert =
      dgOf g (.ofNat (D + hPost)))
    (votes : s.HeaderVotes g (A 5) (D + (2 + headerLen)) D seat prior)
    (floor_ : ∀ j, j < vn.toNat → unit ≤
      behind (s.net.table prior).stake (s.net.table prior).voters seat j)
    (threshold : 2 * (s.net.table prior).total < 3 * (vq.toNat * unit)) :
    ProvedCheck g A D l ∧ TakenChain S s.asked g A D l ∧
    s.Certified (dgOf g (.ofNat (A 7 + bw bPost))) := by
  obtain ⟨chk, taken, _, v⟩ := settle_committee (Q := s.asked) T Y H B W0 r active sc
  refine ⟨chk, taken, ?_⟩
  rw [chk.post]
  exact s.certified_of_vouched previous state votes floor_ threshold v

/-- Three of four indices need not represent two thirds of the stake. -/
#tooth tooth_light_seats :
    let T : Table Nat := ⟨[0,1,2,3], fun i => if i = 3 then 7 else 1, 10,
      by decide, by decide⟩
    2 * 4 < 3 * 3 ∧ ¬ T.Quorum (fun i => decide (i ∈ [0,1,2])) := by
  decide

#assert_std_axioms roster_quorum Setup.certified_of_vouched Setup.certified_of_committee_settlement
  tooth_light_seats
end SolanaLift.SolanaSquared.Whole

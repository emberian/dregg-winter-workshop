-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.SlotReceive
import Solana.AlpenglowBlock
import Solana.OpenStep
import Solana.BankKey
import Solana.PohChain
import Dsig.Sidecar.Link

/-!
# One receipt per Solana slot, and its receiver

A slot's receipt is its certificate, the opening of the certified BlockId, the block's entries
with their transactions, and four proofs: the epoch's key table and the certificate on it (BLS),
the Ed25519 signatures of the block (in batches), and the bank step with tree openings
(`PanZk.Solana.BankOpen.stepCircuit`). This module is the receiver of its shared fields and what
its acceptance gives together with the proofs' statements.

The definitions are in `Solana.SlotReceive`, which the compiled receiver imports without any
circuit; this module imports what the theorems speak of.

`receive` runs Votor's receiver (`Votor.receive`) with the opening computed from the receipt's
witness (`AlpenglowBlock.runChecks`), its BLS check asking for exactly the certificate's own
aggregate (`query`), and the held schedule; it recomputes the block's proof of history from the
held parent's last blockhash through the receipt's entries, whose transactions' signature lists
are the mixins (`PanZk.Solana.Poh.SlotOk` under Alpenglow's single closing tick), requires its
end to be the last blockhash the opening gives, and counts the signatures. It returns every
proof's public input, computed from those shared fields:

* the certificate proof's message (the notarize payload), inclusion bits and signature, and the
  epoch proof's keys (the held schedule's ranked voters' 48-byte keys);
* the bank step's 26 public words: the inner message `parent ‖ LE64 count ‖ last` with `last` the
  opened last blockhash, then the opened bank hash (`pubWords`);
* the Ed25519 batch's signatures, each with its signer and its signed message as the block's
  transactions hold them (`parse`).

So the bank step's output is the bank hash the certificate's target names (`ends` of
`SolanaLift.Consensus.Finality.received_roots_are_execution`), and the signatures the batch
proof verifies are the ones the block's proof of history mixes in, ending at the last blockhash
the bank step hashes.

`receive_sound`: when `receive` returns a statement and the proofs' statements hold on its public
inputs (`Dsig.Sidecar.Bls.Received` for the certificate on the epoch's table, a satisfying trace
of the bank step), Votor's receiver with `runChecks` and `blsVerify` accepts the certificate for
the target (`Consensus.received_bls`, `Consensus.circuit_bls`, `Votor.receive_mono`), the bank
step is a one-block `Root.Chain` from an opening of the held parent (`OpenStep.stepCircuit_step`,
`BankOpen.stepCircuit_opens`), it ends at the target's bank hash, and the entries give the block's
last blockhash and signature count (`Poh.Gives`). `receive_signatures`: with the signature batches'
statements (`BatchReceived`, the premises of `Dsig.Sidecar.Link.public_verifyStrict`), every
signature of every entry satisfies `verify_strict` with its signer and message.
`SolanaLift.Consensus.Finality.slot_is_execution` feeds `receive_sound` into
`received_roots_are_execution`.

The receiver holds the epoch's schedule, the parent's bank hash and its last blockhash: a chain
of receipts holds the previous receipt's target's bank hash and last blockhash.
-/

namespace Solana.SlotReceipt

open PanZk.Solana.Poh (Entry)
open Solana.Votor (Schedule Certificate Target Voter ranks select)

set_option autoImplicit false

/-! ## What acceptance gives -/

section Sound

open PanZk.Passkey.Sha256Words (beByte stream stream_getD length_stream list_ext_getD stream_add
  digestBytes_stream vget)


theorem beByte_word32 (b0 b1 b2 b3 : UInt8) (k : Nat) (hk : k < 4) :
    beByte (PanZk.Passkey.word32 b0 b1 b2 b3) k = [b0, b1, b2, b3].getD k 0 := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have e : (PanZk.Passkey.word32 b0 b1 b2 b3).toNat =
      ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat := by
    simp only [PanZk.Passkey.word32, Dsig.Sha256.word32, UInt32.toNat_ofNat']
    omega
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals
    simp only [beByte, e, List.getD_cons_zero, List.getD_cons_succ]
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    omega

theorem u_word (b : Bytes) (j : Nat) :
    PanZk.Passkey.Sha256Slab.u (word b j) =
      PanZk.Passkey.word32 (b.getD (4 * j) 0) (b.getD (4 * j + 1) 0) (b.getD (4 * j + 2) 0) (b.getD (4 * j + 3) 0) := by
  apply UInt32.toNat_inj.mp
  rw [PanZk.Solana.BankSlab.u_toNat, word, BitVec.toNat_ofNat]
  have := (PanZk.Passkey.word32 (b.getD (4 * j) 0) (b.getD (4 * j + 1) 0) (b.getD (4 * j + 2) 0)
    (b.getD (4 * j + 3) 0)).toNat_lt
  omega

/-- The bytes of the words of `b` are `b`. -/
theorem stream_words (b : Bytes) (n : Nat) (hb : b.length = 4 * n) (f : Nat → UInt32)
    (hf : ∀ j, j < n → f j = PanZk.Passkey.Sha256Slab.u (word b j)) : stream f n = b := by
  apply list_ext_getD (by rw [length_stream, hb])
  intro p hp
  rw [length_stream] at hp
  rw [stream_getD f n p hp, hf (p / 4) (by omega), u_word, beByte_word32 _ _ _ _ _ (Nat.mod_lt _ (by decide))]
  obtain h | h | h | h : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  all_goals (rw [h]; simp only [List.getD_cons_zero, List.getD_cons_succ]; congr 1; omega)

open PanZk.Solana.BankSlab (innerOf innerMsg digestOf digestBase outerOut) in
/-- A trace satisfying the bank step on `pubWords inner bank` holds those words at its public places. -/
theorem pins {s : PanZk.Solana.BankOpen.Shape} {inner bank : Bytes} {w : Nat → BitVec 64}
    (h : (PanZk.Solana.BankOpen.stepCircuit s).Sat (pubWords inner bank) w) :
    (∀ j, j < 18 → w (innerMsg 0 j) = word inner j) ∧ (∀ j, j < 8 → w (digestBase 0 + j) = word bank j) := by
  obtain ⟨⟨_, pin, _⟩, _⟩ := h
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := pin j (by simp [pubWords, words]; omega) (by simp [PanZk.Solana.BankOpen.stepCircuit]; omega)
    simpa [PanZk.Solana.BankOpen.stepCircuit, pubWords, words, List.getElem_append_left, hj] using this
  · have := pin (18 + j) (by simp [pubWords, words]; omega) (by simp [PanZk.Solana.BankOpen.stepCircuit]; omega)
    simpa [PanZk.Solana.BankOpen.stepCircuit, pubWords, words, List.getElem_append_right, hj] using this

open PanZk.Solana.BankSlab (innerOf innerMsg digestOf digestBase outerOut) in
theorem innerOf_of {s : PanZk.Solana.BankOpen.Shape} {inner bank : Bytes} {w : Nat → BitVec 64}
    (h : (PanZk.Solana.BankOpen.stepCircuit s).Sat (pubWords inner bank) w) (hl : inner.length = 72) :
    innerOf w 0 = inner := by
  simp only [innerOf, PanZk.Passkey.Sha256ArxChain.msgBytes]
  rw [show 16 * 2 = 18 + 14 from rfl, stream_add, List.take_left' (by rw [length_stream])]
  exact stream_words inner 18 hl _ fun j hj => by rw [(pins h).1 j hj]

open PanZk.Solana.BankSlab (innerOf innerMsg digestOf digestBase outerOut) in
theorem digest_of {s : PanZk.Solana.BankOpen.Shape} {inner bank : Bytes} {w : Nat → BitVec 64}
    (h : (PanZk.Solana.BankOpen.stepCircuit s).Sat (pubWords inner bank) w) (hl : bank.length = 32) :
    PanZk.Passkey.digestBytes (digestOf 0 w) = bank := by
  rw [digestBytes_stream]
  refine stream_words bank 8 hl _ fun j hj => ?_
  simp only [vget, hj, ↓reduceDIte, digestOf, PanZk.Passkey.Sha256ArxChain.outVec, Vector.getElem_ofFn]
  rw [← (pins h).2 j hj]
  rfl

/-- What `receive` checked when it returns a statement. -/
theorem receive_some {h : Held} {r : SlotReceipt} {st : Statement} (ok : receive h r = some st) :
    ∃ read : List (PanZk.Solana.Poh.Entry × List Signed),
      Votor.receive (checks r.opening h.schedule r.cert) h.schedule [] r.cert ⟨st.target, 0⟩ = some st.target ∧
      (Votor.Vote.notarize r.cert.slot r.cert.block h.schedule.version).payload = some st.payload ∧
      st.signature = PanZk.Passkey.beBytes 96 r.cert.notar.signature ∧
      r.entries.mapM EntryRec.read = some read ∧ st.poh = read.map (·.1) ∧
      st.items = (read.flatMap (·.2)).flatMap Signed.items ∧
      PanZk.Solana.Poh.SlotOk .alpenglow h.parentLast st.poh = true ∧
      PanZk.Solana.Poh.final h.parentLast st.poh = PanZk.Passkey.beBytes 32 st.target.last ∧
      st.signatures = PanZk.Solana.Poh.signatureCount st.poh ∧ st.signatures < 2 ^ 64 ∧ h.parent.length = 32 ∧
      st.items.all (fun i => i.2.1.length == 32 && i.2.2.length == 64) = true ∧
      st.pubIo = pubWords (h.parent ++ PanZk.Solana.BankSlab.le64 (UInt64.ofNat st.signatures) ++
        PanZk.Passkey.beBytes 32 st.target.last) (PanZk.Passkey.beBytes 32 st.target.bank) := by
  rw [receive] at ok
  simp only [bind, Option.bind_eq_some_iff] at ok
  obtain ⟨opened, _, t, ht, payload, hp, read, hr, hif⟩ := ok
  split at hif
  · rename_i cond
    cases hif
    obtain ⟨c1, c2, c3, c4, c5⟩ := cond
    have topen : opened = t := by
      obtain ⟨_, b, _, hv⟩ := Votor.receive_exact.mp ht
      exact (Votor.verify_exact.mp hv).2.2.2.2
    subst topen
    exact ⟨read, ht, hp, rfl, hr, rfl, rfl, c1, c2, rfl, c3, c4, c5, rfl⟩
  · cases hif

theorem lamports_le64 (n : Nat) (hn : n < 2 ^ 64) (rest : Bytes) :
    PanZk.Solana.BankStep.lamportsOf (PanZk.Solana.BankSlab.le64 (UInt64.ofNat n) ++ rest) = n := by
  have len : (PanZk.Solana.BankSlab.le64 (UInt64.ofNat n)).length = 8 := PanZk.Solana.leBytes_length 8 _
  have hl := Solana.Step.leBytes_lamports 8 (PanZk.Solana.BankSlab.le64 (UInt64.ofNat n) ++ rest) (by simp [len])
  rw [List.take_left' len] at hl
  have e : PanZk.Solana.BankSlab.le64 (UInt64.ofNat n) = PanZk.Solana.leBytes 8 n := by
    simp only [PanZk.Solana.BankSlab.le64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
  rw [e] at hl
  have lt := Solana.Step.lamportsOf_lt (PanZk.Solana.BankSlab.le64 (UInt64.ofNat n) ++ rest)
  apply PanZk.Solana.leBytes_injective 8 _ _ (by simpa using lt) (by simpa using hn)
  unfold PanZk.Solana.BankStep.lamportsOf
  rw [List.take_left' len, e]
  exact hl

/-- **The certificate of a received receipt.** When `receive` returns `st` and the certificate's proofs
are received on it (`cert`, as in `receive_sound`), Votor's receiver with `runChecks` accepts the
certificate for `st.target`. -/
theorem receive_votor (hE : Dsig.Bls12381.EndoG1) {h : Held} {r : SlotReceipt} {st : Statement}
    (ok : receive h r = some st)
    (cert : Dsig.Sidecar.Bls.Received st.payload (Consensus.keyTable (ranks h.schedule) r.cert.notar.bits)
      st.signature) :
    Votor.receive (AlpenglowBlock.runChecks r.opening) h.schedule [] r.cert ⟨st.target, 0⟩ = some st.target := by
  obtain ⟨_, hrecv, hpay, hsig, _⟩ := receive_some ok
  refine Votor.receive_mono (h := checks r.opening h.schedule r.cert) (h' := AlpenglowBlock.runChecks r.opening) ?_ (fun _ _ o => o) (fun _ _ a => a) hrecv
  intro v keys sig q
  simp only [checks, query, Bool.and_eq_true, beq_iff_eq] at q
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := q
  rw [hsig] at cert
  have c := Consensus.received_bls (opens := AlpenglowBlock.opensTargetIn []) (transition := fun _ _ => False) hpay cert
  have b := Consensus.circuit_bls hE _ _ _ c
  simpa [Consensus.checks, AlpenglowBlock.runChecks] using b

/-- **What a received slot receipt gives, with its proofs' statements.** When `receive` returns a
statement `st` and

* `cert`: the epoch proof and the certificate's two proofs are received on `st`'s keys, bits,
  signature and the receiver's own `H` of `st.payload` (`Dsig.Sidecar.Bls.Received`): discharged by
  `bls12381::BlsEpoch::verify` on `st.keys` and `BlsCertificate::verify` on that table commitment,
  `st.bits`, `st.signature` and `hash_to_g2(st.payload)` (`panzk-zkvm` `solana_slot::Receiver`), up to
  those proofs' soundness error;
* `bank`: a trace satisfies the bank step of shape `s` on `st.pubIo`: discharged by
  `verify_slab_circuit_transparent` of the slot's key (the circuit `BankOpen.stepCircuit s` emits) on
  `st.pubIo`, up to its soundness error; `hs`, `hr`: the shape checks and reads no
  record of another step, both of which the receiver's `BankOpen.openKeyBytes` checks
  (`BankKey.openKeyBytes_sound`);
* `hE`: `G1` membership by the endomorphism test (`DsigReal.Bls12381Group.endoG1`, in `dsig_real`),

then Votor's receiver with `runChecks` (`blsVerify` on the aggregate, the opening computed) accepts
the certificate for `st.target` (`received` of `SolanaLift.Consensus.Finality.received_roots_are_execution`),
the parent state the bank step holds opens the held parent bank hash (`o`), the bank step is a
one-block chain from it (`hc`), that chain ends at the target's bank hash (`ends`), and the block's
entries give its last blockhash and signature count from the held parent's last blockhash. -/
theorem receive_sound (hE : Dsig.Bls12381.EndoG1) {h : Held} {r : SlotReceipt} {st : Statement}
    (ok : receive h r = some st)
    (cert : Dsig.Sidecar.Bls.Received st.payload (Consensus.keyTable (ranks h.schedule) r.cert.notar.bits)
      st.signature)
    {s : PanZk.Solana.BankOpen.Shape} (hs : s.Ok) (hr : s.reads = 0)
    {w : Nat → BitVec 64} (bank : (PanZk.Solana.BankOpen.stepCircuit s).Sat st.pubIo w) :
    Votor.receive (AlpenglowBlock.runChecks r.opening) h.schedule [] r.cert ⟨st.target, 0⟩ = some st.target ∧
    Chain.OpensWith ⟨h.parent, st.target.slot⟩
      (PanZk.Solana.BankStep.openInnerAt (PanZk.Solana.BankOpen.openBase s) w) (Step.parentState w) ∧
    Root.Chain (Step.parentState w) [OpenStep.blockOf w s] (OpenStep.childState w s) ∧
    (OpenStep.childState w s).hash = PanZk.Passkey.beBytes 32 st.target.bank ∧
    PanZk.Solana.Poh.Gives .alpenglow h.parentLast st.poh (OpenStep.blockOf w s).last
      (OpenStep.blockOf w s).signatures := by
  obtain ⟨_, _, _, _, _, _, _, slotOk, fin, count, lt, plen, _, pub⟩ := receive_some ok
  rw [pub] at bank
  have l8 : (PanZk.Solana.BankSlab.le64 (UInt64.ofNat st.signatures)).length = 8 := PanZk.Solana.leBytes_length 8 _
  have l32 : (PanZk.Passkey.beBytes 32 st.target.last).length = 32 := PanZk.Passkey.Sha256Words.beBytes_length 32 _
  have inner := innerOf_of bank (by simp [plen, l8, l32])
  have digest := digest_of bank (PanZk.Passkey.Sha256Words.beBytes_length 32 _)
  have top : (PanZk.Solana.BankSlab.innerOf w 0).take 32 = h.parent := by
    rw [inner, List.append_assoc, List.take_left' plen]
  refine ⟨?_, ?_, ?_, digest, slotOk, ?_, ?_⟩
  · exact receive_votor hE ok cert
  · have hx := PanZk.Solana.BankOpen.stepCircuit_opens_at (s := s) (w := w) (h := bank)
    exact ⟨top, PanZk.Solana.BankStep.openInnerAt_length _ w, by rw [← top]; exact hx⟩
  · exact Root.Chain.snoc (Root.Chain.nil _) (OpenStep.stepCircuit_step s hs _ w bank (BankKey.no_reads hr w))
  · show (PanZk.Solana.BankSlab.innerOf w 0).drop 40 = _
    rw [inner, ← fin, List.drop_append_of_le_length (by simp [plen, l8]), List.drop_eq_nil_of_le (by simp [plen, l8])]
    simp
  · show (UInt64.ofNat (PanZk.Solana.BankStep.lamportsOf ((PanZk.Solana.BankSlab.innerOf w 0).drop 32))).toNat = _
    rw [inner, List.append_assoc, List.drop_left' plen, lamports_le64 _ lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt, count]

/-- A standalone Ed25519 batch proof's statement on the signatures `sigs` (message, signer,
signature): the premises of `Dsig.Sidecar.Link.public_verifyStrict` beyond the signatures' lengths.
`dsig_sidecar::ed25519::verify_batch` on each signature's key, signature and its own challenge
`k = SHA-512(R ‖ A ‖ M) mod L` discharges it, up to that proof system's soundness error. -/
def BatchReceived (sigs : List (Bytes × Bytes × Bytes)) : Prop :=
  ∃ input : Nat → Fin Dsig.Curves.Fp25519.p, 0 < sigs.length ∧
    (Dsig.Sidecar.stack sigs.length Dsig.Sidecar.Ed25519.circuit Dsig.Sidecar.Ed25519.circuit.lgStride).Holds input ∧
    (∀ i, i < sigs.length →
      input (Dsig.Sidecar.stackIdx (Dsig.Sidecar.Ed25519.circuit.lgStride 0) i 0) = 1) ∧
    ∀ i (hi : i < sigs.length), Dsig.Sidecar.Link.Pinned
      (Dsig.Sidecar.sblock Dsig.Sidecar.Ed25519.circuit Dsig.Sidecar.Ed25519.circuit.lgStride i input)
      sigs[i].1 sigs[i].2.1 sigs[i].2.2

theorem parse_lengths {t : Bytes} {s : Signed} (h : parse t = some s) : s.keys.length = s.sigs.length := by
  simp only [parse, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  simp

theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {out : List β}, l.mapM f = some out → ∀ y ∈ out, ∃ x ∈ l, f x = some y
  | [], out, h, y, hy => by simp at h; subst h; cases hy
  | a :: l, out, h, y, hy => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨x, hx, e⟩ := mapM_mem hbs y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, e⟩

/-- **Every signature the block's proof of history mixes in verifies.** When `receive` returns
`st` and the batches that make up `st.items` in order are each received (`BatchReceived`), every
signature of every transaction of every entry of `st.poh`, the entries whose chain ends at the
target's last blockhash (`receive_sound`), satisfies `verify_strict` with its transaction's signer
and signed message, and so does every signature of the batch. -/
theorem receive_signatures {h : Held} {r : SlotReceipt} {st : Statement} (ok : receive h r = some st)
    (parts : List (List (Bytes × Bytes × Bytes))) (cover : parts.flatten = st.items)
    (batches : ∀ b ∈ parts, BatchReceived b) :
    (∀ x ∈ st.items, Dsig.Curves.Spec.VerifyStrict x.1 x.2.1 x.2.2) ∧
    ∀ e ∈ st.poh, ∀ tx ∈ e.transactions, ∀ g ∈ tx, ∃ m k, (m, k, g) ∈ st.items ∧
      Dsig.Curves.Spec.VerifyStrict m k g := by
  obtain ⟨read, _, _, _, hread, hpoh, hitems, _, _, _, _, _, lens, _⟩ := receive_some ok
  have all : ∀ x ∈ st.items, Dsig.Curves.Spec.VerifyStrict x.1 x.2.1 x.2.2 := by
    intro x hx
    rw [← cover] at hx
    obtain ⟨b, hb, hxb⟩ := List.mem_flatten.1 hx
    obtain ⟨input, hn, hside, hones, hpin⟩ := batches b hb
    have hlen : ∀ y ∈ b, y.2.1.length = 32 ∧ y.2.2.length = 64 := by
      intro y hy
      have := List.all_eq_true.1 lens y (cover ▸ List.mem_flatten.2 ⟨b, hb, hy⟩)
      simpa [Bool.and_eq_true, beq_iff_eq] using this
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxb
    exact Dsig.Sidecar.Link.public_verifyStrict hlen hn hside hones hpin i hi
  refine ⟨all, fun e he tx htx g hg => ?_⟩
  rw [hpoh] at he
  obtain ⟨⟨e', ss⟩, hpair, rfl⟩ := List.mem_map.1 he
  obtain ⟨er, _, hr⟩ := mapM_mem hread _ hpair
  simp only [EntryRec.read, Option.map_eq_some_iff, Prod.mk.injEq] at hr
  obtain ⟨ss', hss', rfl, rfl⟩ := hr
  obtain ⟨sg, hsg, rfl⟩ := List.mem_map.1 htx
  obtain ⟨t, _, hparse⟩ := mapM_mem hss' sg hsg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have kl := parse_lengths hparse
  have mem : (sg.msg, sg.keys[j]'(by omega), sg.sigs[j]) ∈ st.items := by
    rw [hitems]
    refine List.mem_flatMap.2 ⟨sg, List.mem_flatMap.2 ⟨(⟨er.numHashes, er.hash, ss'.map (·.sigs)⟩, ss'), hpair, hsg⟩, ?_⟩
    simp only [Signed.items, List.mem_map]
    exact ⟨(sg.keys[j]'(by omega), sg.sigs[j]), List.mem_iff_getElem.2 ⟨j, by simp [kl, hj], by simp⟩, rfl⟩
  exact ⟨_, _, mem, all _ mem⟩

end Sound

end Solana.SlotReceipt

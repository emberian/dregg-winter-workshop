import Dsig.Sidecar.Ed25519
import Dsig.Sidecar.Eval
import Dsig.Curves.HashCircuit

/-!
# `Dsig.Sidecar.Link` — `n` Ed25519 signatures from the binary hash circuit and the prime-field sidecar

The linked route proves `n` signatures with two provers:

* the binary prover (`dsig_slab::slab_circuit`) proves `HashCircuit.hashCircuit`: for each
  signature, `k = SHA-512(R ‖ A ‖ msg) mod L` and the words of `A_enc` and `R_enc`, with the
  padded `R ‖ A ‖ msg` as public words (`HashCircuit.sat_bytes`);
* the sidecar prover (`dsig-v2/crates/dsig-sidecar`) proves
  `stack n Ed25519.circuit Ed25519.circuit.lgStride` over `GF(2^255 - 19)`, `n` copies in
  power-of-two blocks with every block's slot `0` pinned to one: for each copy, `Core` of its
  committed bits of `A_enc`, `R_enc`, `k` and `S` (`Ed25519.ed25519Sidecar_batch_sound`);
* a MAC over `GF(2^128)` ties the two: both provers commit the 768 bits `A_enc | R_enc | k` of
  every signature, and after both commitments the MAC `m = Σ a_j X_j + b` is revealed with
  challenges drawn after both roots (`dsig-sidecar/src/mac_link.rs`, binary side
  `panzk/crates/panzk-passkey/src/mac.rs`).

`linked_verifyStrict` composes them: each signature satisfies `Spec.VerifyStrict` with its own
`S`. The sidecar keeps `S` private, so the conclusion is that some `S` completes the public
`R`; a statement that publishes `S` pins it to the signature's bytes.
-/

namespace Dsig.Sidecar.Link

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.Core Dsig.Curves.Ed25519 Dsig.Curves.Spec
open Dsig.Curves.HashCircuit Dsig.Curves.FieldProg
open Dsig.Sidecar.Ed25519 (circuit aSlots rSlots kSlots sSlots slots slots_getD ed25519Sidecar_batch_sound
  ed25519Sidecar_sound pubBits_bits pubBits_eq)

set_option autoImplicit false

/-! ## The linked bits -/

/-- The twelve binary words a signature's MAC covers: `A_enc`, `R_enc`, `k`. -/
def linkWords (L : HashLayout) : List Nat := aWords L ++ rWords L ++ L.kWords

/-- **The equality the MAC binds.** Input slot `1 + t` of a sidecar copy holds bit `t` of the
binary trace's words `A_enc | R_enc | k` (bit `t mod 64` of word `t / 64`), for `t < 768`. -/
def Linked (input : Nat → Fin p) (w : Nat → BitVec 64) (L : HashLayout) : Prop :=
  ∀ t, t < 768 → (input (1 + t)).val = (bitOf (w ((linkWords L).getD (t / 64) 0)) (t % 64)).toNat

/-- Slots holding the bits of four words hold their value. -/
theorem slots_val {input : Nat → Fin p} {w : Nat → BitVec 64} {base : Nat} {ws : List Nat}
    (hws : ws.length = 4)
    (h : ∀ t, t < 256 → (input (base + t)).val = (bitOf (w (ws.getD (t / 64) 0)) (t % 64)).toNat) :
    bitsVal input (slots base 256) = limbVal w (wordsLin ws) := by
  have hb : Bits input (slots base 256) := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    rw [h t (List.mem_range.1 ht)]
    exact Bool.toNat_le _
  have hl : (slots base 256).length = 256 := by simp [slots]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 256
  · rw [bitsVal_testBit hb i (by rw [hl]; exact hi), slots_getD _ _ _ hi, h i hi,
      limbVal_testBit w ws i (by rw [hws]; omega)]
    cases bitOf (w (ws.getD (i / 64) 0)) (i % 64) <;> rfl
  · have h1 := bitsVal_lt hb
    have h2 := limbVal_lt w (wordsLin ws)
    rw [hl] at h1
    rw [show (wordsLin ws).length = 4 by simp [wordsLin, hws]] at h2
    have hp : 2 ^ 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- The three values the MAC's equality fixes. -/
theorem linked_vals {input : Nat → Fin p} {w : Nat → BitVec 64} {L : HashLayout} (h : Linked input w L) :
    bitsVal input aSlots = limbVal w (wordsLin (aWords L)) ∧
      bitsVal input rSlots = limbVal w (wordsLin (rWords L)) ∧
      bitsVal input kSlots = limbVal w (wordsLin L.kWords) := by
  have word : ∀ (o t : Nat), t < 256 → o < 3 →
      (linkWords L).getD ((256 * o + t) / 64) 0 =
        ((if o = 0 then aWords L else if o = 1 then rWords L else L.kWords)).getD (t / 64) 0 := by
    intro o t ht ho
    have e : (256 * o + t) / 64 = 4 * o + t / 64 := by omega
    rw [e]
    rcases (by omega : o = 0 ∨ o = 1 ∨ o = 2) with rfl | rfl | rfl <;>
    rcases (by omega : t / 64 = 0 ∨ t / 64 = 1 ∨ t / 64 = 2 ∨ t / 64 = 3) with q | q | q | q <;>
    simp [q, linkWords, aWords, rWords, HashLayout.kWords]
  refine ⟨slots_val (by simp [aWords]) fun t ht => ?_, slots_val (by simp [rWords]) fun t ht => ?_,
    slots_val (by simp [HashLayout.kWords]) fun t ht => ?_⟩
  · have := h t (by omega)
    rw [show t = 256 * 0 + t by omega, word 0 t ht (by decide)] at this
    simpa using this
  · have := h (256 * 1 + t) (by omega)
    rw [word 1 t ht (by decide), show (256 * 1 + t) % 64 = t % 64 by omega] at this
    rw [show 257 + t = 1 + (256 * 1 + t) by omega]
    simpa using this
  · have := h (256 * 2 + t) (by omega)
    rw [word 2 t ht (by decide), show (256 * 2 + t) % 64 = t % 64 by omega] at this
    rw [show 513 + t = 1 + (256 * 2 + t) by omega]
    simpa using this

/-! ## Bytes of `S` -/

/-- The `n` little-endian bytes of `v`. -/
def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => UInt8.ofNat (v % 256) :: leBytes n (v / 256)

theorem leBytes_length : ∀ n v, (leBytes n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [leBytes, leBytes_length n]

theorem leNat_leBytes : ∀ n v, leNat (leBytes n v) = v % 256 ^ n
  | 0, v => by simp [leNat, leBytes, Nat.mod_one]
  | n + 1, v => by
    have ih := leNat_leBytes n (v / 256)
    simp only [leNat, leBytes, List.foldr_cons] at ih ⊢
    rw [ih, UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_mod, Nat.pow_succ,
      Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]

theorem challenge_append (msg key r s : List UInt8) (hr : r.length = 32) :
    challenge msg key (r ++ s) = challenge msg key r := by
  simp only [challenge, hashedBytes, List.take_append_of_le_length (Nat.le_of_eq hr.symm),
    List.take_of_length_le (Nat.le_of_eq hr)]

/-! ## The composition -/

/-- **`n` signatures verify from the two proofs and the MAC's equality.** For signatures with
public parts `sigs` (message, 32-byte key, 32-byte encoding of `R`): if a trace `w` satisfies the
binary hash circuit with their padded blocks as public words, an input satisfies `n` copies of
the sidecar circuit in power-of-two blocks with every copy's slot `0` one, and the linked bits of copy `i` are the bits of the binary words
of `A_enc`, `R_enc` and `k` of signature `i`, then every signature satisfies `verify_strict`
with some 32-byte `S`.

Who discharges each hypothesis:

* `hlen`: the receiver, from the public statement's bytes;
* `hbin`: a proof of `hashCircuit (counts sigs)` for `statement sigs` (`dsig_slab::slab_circuit`),
  up to that proof system's soundness error;
* `hside`: a proof of `stack n Ed25519.circuit Ed25519.circuit.lgStride` (`dsig-sidecar`),
  up to that proof system's soundness error;
* `hones`: the sidecar's linear claim pinning slot `0` of every input block to `1`
  (`dsig-sidecar/src/sidecar.rs`), up to that proof system's soundness error;
* `hmac`: the MAC check. Both commitments are fixed before the challenges are drawn, and
  `PanZk.Passkey.mac_passkey_reps_sound` (`panzk/lean/PanZk/Passkey/MacLink.lean`) bounds the
  challenge draws on which different 768-bit strings give equal MACs over three repetitions:
  a fraction at most `2^-384` per copy for each draw. That is a probability over the challenges,
  so here the equality is a hypothesis. -/
theorem linked_verifyStrict {sigs : List Signed} {w : Nat → BitVec 64} {input : Nat → Fin p}
    (hlen : ∀ s ∈ sigs, s.2.1.length = 32 ∧ s.2.2.length = 32)
    (hbin : (hashCircuit (counts sigs)).Sat (statement sigs) w)
    (hn : 0 < sigs.length)
    (hside : (stack sigs.length circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < sigs.length → input (stackIdx (circuit.lgStride 0) i 0) = 1)
    (hmac : ∀ i, i < sigs.length →
      Linked (sblock circuit circuit.lgStride i input) w (layoutOf (counts sigs) i)) :
    ∀ i (hi : i < sigs.length), ∃ s : List UInt8, s.length = 32 ∧
      VerifyStrict sigs[i].1 sigs[i].2.1 (sigs[i].2.2 ++ s) := by
  intro i hi
  have hcore := ed25519Sidecar_batch_sound sigs.length hn hside hones i hi
  obtain ⟨eA, eR, ek⟩ := linked_vals (hmac i hi)
  obtain ⟨bA, bR, bk⟩ := sat_bytes hlen hbin i hi
  obtain ⟨hk, hr⟩ := hlen _ (List.getElem_mem hi)
  generalize hS : bitsVal (sblock circuit circuit.lgStride i input) sSlots = sv at hcore
  rw [eA, eR, ek, bA, bR, bk] at hcore
  have hsl : sv < 256 ^ 32 := by
    obtain ⟨_, _, _, _, _, _, hlt, _⟩ := hcore
    exact Nat.lt_trans hlt (by decide)
  refine ⟨leBytes 32 sv, leBytes_length _ _, hk, by simp [hr, leBytes_length], ?_⟩
  rw [List.take_append_of_le_length (Nat.le_of_eq hr.symm), List.take_of_length_le (Nat.le_of_eq hr),
    List.drop_append_of_le_length (Nat.le_of_eq hr.symm), List.drop_of_length_le (Nat.le_of_eq hr),
    List.nil_append, leNat_leBytes, Nat.mod_eq_of_lt hsl, challenge_append _ _ _ _ hr]
  exact hcore

/-! ## The public-inputs form

A standalone proof pins every copy's public slots `1 .. 1024` (`A_enc`, `R_enc`, `k`, `S`) to
values the verifier supplies, each 256-bit value as two 128-bit chunks (`dsig-sidecar`
`sidecar.rs`). With `k` computed by the verifier from the signature's bytes, that is a statement
about the exact signature: no binary proof and no MAC are needed. -/

/-- The two 128-bit chunks of a 256-slot range pinned to `v`. -/
def PinnedRange (block : Nat → Fin p) (l : List Nat) (v : Nat) : Prop :=
  (packField block (l.take 128)).val = v % 2 ^ 128 ∧ (packField block (l.drop 128)).val = v / 2 ^ 128

/-- What the verifier's linear claim pins for a copy carrying the signature `sig` (`R ‖ S`) on
`msg` under `key`: `A_enc`, `R_enc`, `k = SHA-512(R ‖ A ‖ msg) mod L` and `S`. -/
def Pinned (block : Nat → Fin p) (msg key sig : List UInt8) : Prop :=
  PinnedRange block aSlots (leNat key) ∧ PinnedRange block rSlots (leNat (sig.take 32)) ∧
    PinnedRange block kSlots (challenge msg key sig) ∧ PinnedRange block sSlots (leNat (sig.drop 32))

theorem slots_sub_pub {base x : Nat} (hb : 1 ≤ base) (he : base + 256 ≤ 1025) (hx : x ∈ slots base 256) :
    x ∈ circuit.pubBits := by
  rw [pubBits_eq, List.mem_map]
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact ⟨base + t - 1, List.mem_range.2 (by simp at ht; omega), by omega⟩

/-- **`n` signatures verify from one standalone proof.** For signatures `(msg, key, sig)` with
32-byte keys and 64-byte signatures: if an input satisfies `n` copies of the sidecar circuit in
power-of-two blocks with every copy's slot `0` one, and every copy's public slots are pinned to
its signature's `A_enc`, `R_enc`, `k` and `S`, then every signature satisfies `VerifyStrict` on
its exact bytes.

Who discharges each hypothesis:

* `hlen`, `hn`: the receiver, from the signatures' bytes;
* `hside`, `hones`, `hpin`: a standalone proof of `stack n Ed25519.circuit` (`dsig-sidecar`
  `sidecar.rs`, `ed25519::verify_batch` with each signature's key, `R`, `k` and `S`), up to that
  proof system's soundness error: `hones` and `hpin` are its linear claim's pins (one claim per
  copy and chunk, combined with random weights, so they hold except with the probability that a
  nonzero combination vanishes); `k` is computed by the verifier (`Spec.challenge`). -/
theorem public_verifyStrict {sigs : List (List UInt8 × List UInt8 × List UInt8)} {input : Nat → Fin p}
    (hlen : ∀ s ∈ sigs, s.2.1.length = 32 ∧ s.2.2.length = 64)
    (hn : 0 < sigs.length)
    (hside : (stack sigs.length circuit circuit.lgStride).Holds input)
    (hones : ∀ i, i < sigs.length → input (stackIdx (circuit.lgStride 0) i 0) = 1)
    (hpin : ∀ i (hi : i < sigs.length), Pinned (sblock circuit circuit.lgStride i input) sigs[i].1 sigs[i].2.1 sigs[i].2.2) :
    ∀ i (hi : i < sigs.length), VerifyStrict sigs[i].1 sigs[i].2.1 sigs[i].2.2 := by
  intro i hi
  have hold := (stack_holds sigs.length hn circuit circuit.lgStride (lgStride_spec circuit) input).1
    ⟨hside, hones⟩ i hi
  have hcore := ed25519Sidecar_sound hold
  have hb := pubBits_bits hold
  obtain ⟨hk, hs⟩ := hlen _ (List.getElem_mem hi)
  obtain ⟨pa, pr, pk, ps⟩ := hpin i hi
  have hq : 2 ^ 128 ≤ p := by unfold p; decide
  have sub : ∀ base, 1 ≤ base → base + 256 ≤ 1025 → Bits (sblock circuit circuit.lgStride i input) (slots base 256) :=
    fun base h1 h2 => hb.mono fun x hx => slots_sub_pub h1 h2 hx
  have len : ∀ base, (slots base 256).length = 256 := fun base => by simp [slots]
  have va := bitsVal_of_halves (sub 1 (by decide) (by decide)) (len 1) hq pa.1 pa.2
  have vr := bitsVal_of_halves (sub 257 (by decide) (by decide)) (len 257) hq pr.1 pr.2
  have vk := bitsVal_of_halves (sub 513 (by decide) (by decide)) (len 513) hq pk.1 pk.2
  have vs := bitsVal_of_halves (sub 769 (by decide) (by decide)) (len 769) hq ps.1 ps.2
  refine ⟨hk, hs, ?_⟩
  unfold aSlots at hcore; unfold rSlots at hcore; unfold kSlots at hcore; unfold sSlots at hcore
  rw [va, vr, vk, vs] at hcore
  exact hcore


/-- Compare the opened binary words with the linked input interval, before
discarding either witness. This is a deterministic check with both traces. -/
def checkLink (block : Nat → Fin p) (w : Nat → BitVec 64) (L : HashLayout) : Bool :=
  (List.range 768).all fun t =>
    decide ((block (1 + t)).val = (bitOf (w ((linkWords L).getD (t / 64) 0)) (t % 64)).toNat)

theorem checkLink_sound {block : Nat → Fin p} {w : Nat → BitVec 64} {L : HashLayout}
    (h : checkLink block w L = true) : Linked block w L := by
  simpa only [checkLink, List.all_eq_true, List.mem_range, decide_eq_true_eq, Linked] using h

/-- The four public integers each contribute two claims, low half first. -/
def checkPins (block : Nat → Fin p) (msg key sig : List UInt8) : Bool :=
  let halves := fun (l : List Nat) (v : Nat) =>
    decide ((packField block (l.take 128)).val = v % 2 ^ 128) &&
    decide ((packField block (l.drop 128)).val = v / 2 ^ 128)
  halves aSlots (leNat key) && halves rSlots (leNat (sig.take 32)) &&
    halves kSlots (challenge msg key sig) && halves sSlots (leNat (sig.drop 32))

theorem checkPins_sound {block : Nat → Fin p} {msg key sig : List UInt8}
    (h : checkPins block msg key sig = true) : Pinned block msg key sig := by
  simpa only [checkPins, Bool.and_eq_true, decide_eq_true_eq, Pinned, PinnedRange, and_assoc] using h

theorem verifyLinkedWitness {sigs : List Signed} {w : Nat → BitVec 64} {a : Array (Fin p)}
    (hlen : ∀ s ∈ sigs, s.2.1.length = 32 ∧ s.2.2.length = 32)
    (hbin : (hashCircuit (counts sigs)).Sat (statement sigs) w) (hn : 0 < sigs.length)
    (hs : checkStack circuit sigs.length a = true)
    (hl : (List.range sigs.length).all (fun i =>
      checkLink (sblock circuit circuit.lgStride i (readInput a)) w (layoutOf (counts sigs) i)) = true) :
    ∀ i (hi : i < sigs.length), ∃ s : List UInt8, s.length = 32 ∧
      VerifyStrict sigs[i].1 sigs[i].2.1 (sigs[i].2.2 ++ s) := by
  obtain ⟨hc, ho⟩ := checkStack_sound hs
  exact linked_verifyStrict hlen hbin hn hc ho fun i hi =>
    checkLink_sound (List.all_eq_true.mp hl i (List.mem_range.mpr hi))

theorem verifyPublicWitness {sigs : List (List UInt8 × List UInt8 × List UInt8)} {a : Array (Fin p)}
    (hlen : ∀ s ∈ sigs, s.2.1.length = 32 ∧ s.2.2.length = 64) (hn : 0 < sigs.length)
    (hs : checkStack circuit sigs.length a = true)
    (hp : (List.finRange sigs.length).all (fun i =>
      checkPins (sblock circuit circuit.lgStride i.val (readInput a))
        sigs[i.val].1 sigs[i.val].2.1 sigs[i.val].2.2) = true) :
    ∀ i (hi : i < sigs.length), VerifyStrict sigs[i].1 sigs[i].2.1 sigs[i].2.2 := by
  obtain ⟨hc, ho⟩ := checkStack_sound hs
  exact public_verifyStrict hlen hn hc ho fun i hi =>
    checkPins_sound (List.all_eq_true.mp hp ⟨i, hi⟩ (List.mem_finRange _))

end Dsig.Sidecar.Link

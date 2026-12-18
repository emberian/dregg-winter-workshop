import Dsig.Sidecar.Bls.Key
import Dsig.Sidecar.Bls.Cert
import Dsig.Sidecar.Bls.PairingCircuit

/-!
# `Dsig.Sidecar.Bls.Verify` — BLS12-381 aggregate verification from three sidecar circuits

An aggregate is checked over a key table that is fixed for an epoch (Alpenglow's voters of an
epoch, an Ethereum sync committee of a period). The table's keys are decoded and checked once per
epoch; each certificate signed by the table then costs only the sum of its included rows and one
pairing check. `Accepts msg keys sig` is what a verifier holding the three sidecar proofs knows,
besides the proof systems' soundness:

* the epoch proof: `n ≥ 1` stacked copies of `Key.circuit` hold with every block's one pinned
  (`hones`), and copy `c`'s decoded point, at `Key.tableSlots`, is row `c` of a table `T`;
* the certificate proof: `n` stacked copies of `Cert.circuit` hold with every block's one pinned,
  copy `c`'s point at `Cert.tableSlots` is row `c` of the same `T`, the running sum starts at the
  identity and each copy's chain-in is the previous copy's chain-out (the chain pin,
  `Dsig.Sidecar.Succinct` chained copies), and the last copy's chain-out is the affine point
  `apk` (the chain pin's end values);
* the pairing proof: `PairingCircuit.circuit` holds, its `apk` slots are that same `apk`, its
  `H` slots are `hashToG2 msg dstPop` (the verifier computes it from the message), and its
  public signature bits spell `sig`;
* `keys` are the epoch copies' public 48-byte keys of the rows whose certificate inclusion bit is
  set, in order.

`TableLinked` is what the sidecar's table pin establishes (`dsig-sidecar` `sidecar.rs`,
`TablePin`): the epoch proof commits `T` as a second BaseFold vector beside its input, and both
the epoch proof and the certificate proof hold the claim `Σ_{c<n} eq(ρ, c) Σ_j γ^j V[c, slots_j] =
Σ_{c<2^k} eq(ρ, c) Σ_j γ^j T[c, j]` at their own `ρ, γ`, drawn after the commitments, each claim's
two sides opened against the proof's own committed input and against `T`. Each proof commits only
its `n` copies: the input side is one term per region of a table slot
(`Dsig.Sidecar.Succinct.pin_term`), and `Succinct.dense_sum` makes it the sum over `c < n`; `T`'s
rows past `n` are zero. A row `c < n` that differs in the two vectors, or a nonzero row of `T` past
`n`, makes the two sides differ as polynomials in `ρ, γ`, so the claim holds except with
probability `(k + 1) / |F|` (Schwartz–Zippel; `k` copy bits). Every opening of `T` also opens
`T` at the point `ζ` drawn after `T`'s root in the epoch proof, at the value the epoch proof
fixed, so the openings in different proofs agree on one polynomial of `T`'s list-decoding list.

`accepts_sound`: given `Dsig.Bls12381.EndoG1` (the key circuit's `G1` test implies `[r] P = O`;
proved from Mathlib's group law of `E1` in `DsigReal.Bls12381Group.endoG1`, and
`DsigReal.Bls.accepts_sound` states this theorem without the hypothesis),
`Accepts msg keys sig → blsVerify msg keys sig = true`, through
`Dsig.Bls12381.blsVerify_of_witness`: `Key.keyBatch_sound` gives the keys' decodings and their
subgroup membership, the shared table makes them the certificate's rows, `Cert.certBatch_sound`
gives `aggregate pks = apk`; `PairingCircuit.sig_sound` with `Dsig.Bls12381.decodeG2_eq` gives
`decodeG2 sig = some S` and `InG2 S`; `core_sound` gives the residue witness of the Miller-loop
product. A consumer's signature fact (Solana's `SignatureFacts.aggregate`, the Ethereum light
client's `Claim`) can be `Accepts`.
-/

namespace Dsig.Sidecar.Bls

open Dsig.Bls12381 Dsig.Sidecar

set_option autoImplicit false

/-- Copies `0 .. n - 1` hold the rows of the table `T` at `slots`: slot `slots[j]` of copy `c`
(`blk c`) is `T c j`. -/
def TableLinked (blk : Nat → Nat → Fp) (slots : List Nat) (n : Nat) (T : Nat → Nat → Fp) : Prop :=
  ∀ c, c < n → ∀ j, j < slots.length → blk c (slots.getD j 0) = T c j

/-- The epoch, certificate and pairing circuits hold, linked, on the given message, keys and
signature. -/
def Accepts (msg : List UInt8) (keys : List (List UInt8)) (sig : List UInt8) : Prop :=
  ∃ (n : Nat) (ein cin pin : Nat → Fp) (T : Nat → Nat → Fp), 0 < n ∧
    (stack n Key.circuit Key.circuit.lgStride).Holds ein ∧
    (∀ i, i < n → ein (stackIdx (Key.circuit.lgStride 0) i 0) = 1) ∧
    TableLinked (Key.blk ein) Key.tableSlots n T ∧
    (stack n Cert.circuit Cert.circuit.lgStride).Holds cin ∧
    (∀ i, i < n → cin (stackIdx (Cert.circuit.lgStride 0) i 0) = 1) ∧
    Cert.chainIns.map (Cert.blk cin 0) = [1, 0, 0] ∧
    (∀ c, 1 ≤ c → c < n →
      Cert.chainIns.map (Cert.blk cin c) = Cert.chainOuts.map (Cert.blk cin (c - 1))) ∧
    Cert.chainOuts.map (Cert.blk cin (n - 1)) = [0, pin PairingCircuit.apkX, pin PairingCircuit.apkY] ∧
    TableLinked (Cert.blk cin) Cert.tableSlots n T ∧
    PairingCircuit.circuit.Holds pin ∧
    PairingCircuit.hOf pin = hashToG2 msg dstPop ∧
    PairingCircuit.sigBytes pin = sig ∧
    keys = (Cert.includedRows cin n).map fun c => Key.keyBytes (Key.blk ein c)

theorem mapM_map_some {α β γ : Type} (D : β → Option γ) (F : α → β) (g : α → γ) :
    ∀ (l : List α), (∀ a ∈ l, D (F a) = some (g a)) → (l.map F).mapM D = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, List.mapM_cons, h a (List.mem_cons_self ..),
      mapM_map_some D F g l (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    rfl

/-- The certificate's copies read the epoch's decoded points. -/
theorem rows_shared {n : Nat} {ein cin : Nat → Fp} {T : Nat → Nat → Fp}
    (he : TableLinked (Key.blk ein) Key.tableSlots n T) (hc : TableLinked (Cert.blk cin) Cert.tableSlots n T) :
    ∀ c, c < n → Cert.pt (Cert.blk cin c) = Key.point (Key.blk ein c) := by
  intro c hcn
  have ex := he c hcn 0 (by decide)
  have ey := he c hcn 1 (by decide)
  have cx := hc c hcn 0 (by decide)
  have cy := hc c hcn 1 (by decide)
  simp only [Key.tableSlots, Cert.tableSlots, List.getD_cons_zero, List.getD_cons_succ] at ex ey cx cy
  simp only [Cert.pt, Key.point, ex, ey, cx, cy]

theorem mem_includedRows {cin : Nat → Fp} {n c : Nat} (h : c ∈ Cert.includedRows cin n) : c < n := by
  simp only [Cert.includedRows, List.mem_filter, List.mem_range] at h
  exact h.1

/-- **Soundness of BLS aggregate verification by the three sidecar circuits.** Given `EndoG1`
(discharged by `DsigReal.Bls12381Group.endoG1`), for every message, key list and signature: if
the epoch, certificate and pairing proofs hold, linked as `Accepts` says, then
`blsVerify msg keys sig = true`. -/
theorem accepts_sound (hE : EndoG1) {msg : List UInt8} {keys : List (List UInt8)}
    {sig : List UInt8} (h : Accepts msg keys sig) : blsVerify msg keys sig = true := by
  obtain ⟨n, ein, cin, pin, T, hn, hk, hones, htk, hc, hcones, hstart, hlink, hend, htc, hp, hH, hsig, hkeys⟩ := h
  have hdecs := Key.keyBatch_sound hE n hn hk hones
  have hrow := rows_shared htk htc
  let rows := Cert.includedRows cin n
  let pks := rows.map fun c => Key.point (Key.blk ein c)
  have hdec : keys.mapM decodeG1 = some pks := by
    rw [hkeys]
    exact mapM_map_some decodeG1 _ _ rows fun c hc => (hdecs c (mem_includedRows hc)).1
  have hg1 : ∀ P ∈ pks, P ≠ .inf ∧ InG1 P := by
    intro P hP
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hP
    exact ⟨by simp [Key.point], (hdecs c (mem_includedRows hc)).2⟩
  have happ : aggregate pks = PairingCircuit.apkOf pin := by
    have hagg := Cert.certBatch_sound n hn hc hcones hstart hlink
    rw [List.map_congr_left (fun c hc => hrow c (mem_includedRows hc))] at hagg
    rw [hagg]
    simp only [Cert.chainOuts, List.map_cons, List.map_nil, List.cons.injEq] at hend
    obtain ⟨e0, e1, e2, -⟩ := hend
    simp only [Cert.chainOut, e0, e1, e2, Cert.rep_zero, PairingCircuit.apkOf]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := PairingCircuit.sig_sound hp
  have hS : decodeG2 sig = some (PairingCircuit.sOf pin) := by
    rw [← hsig]; exact decodeG2_eq s1 s2 s3 s4 s5 s6 s7
  refine blsVerify_of_witness (c := X12.ev pin PairingCircuit.cX) (c' := X12.ev pin PairingCircuit.cX')
    (W := X6.ev pin PairingCircuit.wX) hdec hS ?_ hg1 s8 ?_ ?_
  · intro he
    rw [he] at hdec
    have hp0 : pks = [] := by simpa [List.mapM_nil] using hdec.symm
    rw [hp0] at happ
    exact absurd happ (by simp [aggregate, PairingCircuit.apkOf])
  · rw [happ]; simp [PairingCircuit.apkOf]
  · rw [happ, ← hH]; exact PairingCircuit.core_sound hp

end Dsig.Sidecar.Bls

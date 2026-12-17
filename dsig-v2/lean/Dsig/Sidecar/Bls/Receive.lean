import Dsig.Sidecar.Bls.Verify
import Dsig.Sidecar.Pins

/-!
# `Dsig.Sidecar.Bls.Receive` — what a receiver of the two BLS proofs knows

A receiver holds a message, a table of 48-byte keys each with an inclusion bit, a 96-byte signature,
`H` (which it computes from the message), and two standalone sidecar proofs. Its verifier
(`dsig-sidecar` `bls12381::BlsAggregate::verify`) pins:

* every key copy's public slots (`Key.pubSlots`, 385) to the key's 384 bits, least significant
  first, then its inclusion bit (`keyPub`);
* the key proof's chain to start at the identity and end at `(0, ax, ay)`;
* the pairing copy's public slots (`PairingCircuit.pubSlots`, 3,054) to the signature's 768 bits,
  `H`'s four coordinates and `(ax, ay)`, 381 bits each (`pairPub`).

`receive_accepts`: those pins and the two proofs' circuits holding give `Accepts msg keys sig` for
`keys` the included keys in table order, so `accepts_sound` gives `blsVerify msg keys sig = true`
(`receive_blsVerify`).
-/

namespace Dsig.Sidecar.Bls

open Dsig.Bls12381 Dsig.Sidecar
open Dsig.Sha256 (beBytes beNat)

set_option autoImplicit false

/-! ## Bytes -/

theorem beBytes_add_mul : ∀ k m n : Nat, beBytes k (m * 256 ^ k + n) = beBytes k n
  | 0, _, _ => rfl
  | k + 1, m, n => by
    have hm : m * 256 ^ (k + 1) + n = (m * 256) * 256 ^ k + n := by
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mul_assoc]
    have e : ((m * 256) * 256 ^ k + n) / 256 ^ k % 256 = n / 256 ^ k % 256 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_right]
    simp only [beBytes]
    rw [hm, e, beBytes_add_mul k (m * 256) n]

/-- A byte string is the big-endian bytes of the number it denotes. -/
theorem beBytes_beNat : ∀ l : List UInt8, beBytes l.length (beNat l) = l
  | [] => rfl
  | b :: l => by
    have hl := beNat_lt l
    rw [List.length_cons, beNat_cons]
    simp only [beBytes]
    rw [beBytes_add_mul, beBytes_beNat l]
    congr 1
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hl,
      Nat.zero_add, Nat.mod_eq_of_lt b.toNat_lt]
    simp

/-! ## Segments of pinned slots -/

theorem slots_drop_take (b n a k : Nat) (h : a + k ≤ n) :
    ((Key.slots b n).drop a).take k = Key.slots (b + a) k := by
  apply List.ext_getElem
  · simp [Key.slots]; omega
  · intro i h1 h2
    simp [Key.slots]
    omega

theorem pslots_drop_take (b n a k : Nat) (h : a + k ≤ n) :
    ((PairingCircuit.slots b n).drop a).take k = PairingCircuit.slots (b + a) k := by
  apply List.ext_getElem
  · simp [PairingCircuit.slots]; omega
  · intro i h1 h2
    simp [PairingCircuit.slots]
    omega

theorem kslots_add (b n m : Nat) : Key.slots b (n + m) = Key.slots b n ++ Key.slots (b + n) m := by
  simp only [Key.slots, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Function.comp]
  omega

theorem key_keySlots : Key.keySlots = Key.slots 1 384 := by
  rw [show (384 : Nat) = 381 + 3 from rfl, kslots_add]; rfl

theorem key_pubSlots : Key.pubSlots = Key.slots 1 385 := by
  rw [show (385 : Nat) = 384 + 1 from rfl, kslots_add, ← key_keySlots]; rfl

theorem seg (pre x rest : List Bool) : ((pre ++ x ++ rest).drop pre.length).take x.length = x := by
  simp [List.append_assoc]

theorem p_ge : 2 ^ 128 ≤ p := by unfold p; decide

theorem lt_two_pow_381 (x : Fp) : x.val < 2 ^ 381 :=
  Nat.lt_trans x.isLt (by unfold p; decide)

/-! ## A key copy -/

/-- The bits a receiver pins a key copy's public slots to: the key's 384 bits, least significant
first, then the inclusion bit (`bls12381::key_public_bits`). -/
def keyPub (key : List UInt8) (b : Bool) : List Bool := natBits (beNat key) 384 ++ [b]

/-- **A pinned key copy holds its key and its inclusion bit.** -/
theorem key_of_pinned {block : Nat → Fp} {key : List UInt8} {b : Bool} (hk : key.length = 48)
    (h : Key.circuit.Holds block) (hp : PubPinned block Key.pubSlots (keyPub key b)) :
    Key.keyBytes block = key ∧ (block Key.incl = 1 ↔ b = true) := by
  have hb : Bits block Key.pubSlots := by
    have := Key.pubBits_bits h
    rwa [show Key.circuit.pubBits = Key.pubSlots from compile_pubBits ..] at this
  have hlen : (keyPub key b).length = Key.pubSlots.length := by
    simp [keyPub, natBits_length, key_pubSlots, Key.slots]
  have hv := pinned_bitsVal p_ge hb hlen hp 0 384 (by rw [key_pubSlots]; simp [Key.slots])
  rw [key_pubSlots, slots_drop_take 1 385 0 384 (by decide), Nat.add_zero, ← key_keySlots] at hv
  rw [keyPub, List.drop_zero, List.take_left' (natBits_length _ _), boolsVal_natBits,
    Nat.mod_eq_of_lt (by have := beNat_lt key; rw [hk] at this; exact Nat.lt_of_lt_of_le this (by decide))] at hv
  refine ⟨?_, ?_⟩
  · rw [Key.keyBytes, hv, ← hk, beBytes_beNat]
  · have hs := pinned_slot p_ge hb hlen hp 384 (by rw [key_pubSlots]; simp [Key.slots])
    rw [show Key.pubSlots.getD 384 0 = Key.incl by rw [key_pubSlots]; simp [Key.slots, Key.incl]] at hs
    simp only [keyPub, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [natBits_length] : (natBits (beNat key) 384).length ≤ 384),
      natBits_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hs
    constructor
    · intro e; rw [e, Key.one_val] at hs; cases b <;> simp_all
    · intro e; apply Fin.ext; rw [hs, e, Key.one_val]; rfl

/-! ## The pairing copy -/

/-- The bits a receiver pins the pairing copy's public slots to: the signature's 768 bits, then
`H` (`x.c0, x.c1, y.c0, y.c1`) and `apk = (ax, ay)`, 381 bits each, least significant first
(`bls12381::pairing_public_bits`). -/
def pairPub (sig : List UInt8) (hx hy : Fp2) (ax ay : Fp) : List Bool :=
  natBits (beNat sig) 768 ++ natBits hx.c0.val 381 ++ natBits hx.c1.val 381 ++ natBits hy.c0.val 381 ++
    natBits hy.c1.val 381 ++ natBits ax.val 381 ++ natBits ay.val 381

theorem pairPub_length (sig : List UInt8) (hx hy : Fp2) (ax ay : Fp) :
    (pairPub sig hx hy ax ay).length = PairingCircuit.pubSlots.length := by
  simp [pairPub, natBits_length, PairingCircuit.pubSlots, PairingCircuit.slots, PairingCircuit.nPub]

/-- A segment of the pinned pairing slots holds the integer its bits spell. -/
theorem seg_of_pinned {pin : Nat → Fp} {pub : List Bool} (hb : Bits pin PairingCircuit.pubSlots)
    (hl : pub.length = PairingCircuit.pubSlots.length) (hp : PubPinned pin PairingCircuit.pubSlots pub)
    (pre rest : List Bool) (n k : Nat) (e : pub = pre ++ natBits n k ++ rest) (hk : pre.length + k ≤ 3054) :
    bitsVal pin (PairingCircuit.slots (1 + pre.length) k) = n % 2 ^ k := by
  have hv := pinned_bitsVal p_ge hb hl hp pre.length k
    (by simp [PairingCircuit.pubSlots, PairingCircuit.slots, PairingCircuit.nPub]; omega)
  rw [show PairingCircuit.pubSlots = PairingCircuit.slots 1 3054 from rfl,
    pslots_drop_take 1 3054 _ k hk, e] at hv
  have sg := seg pre (natBits n k) rest
  rw [natBits_length] at sg
  rw [hv, sg, boolsVal_natBits]

/-- **A pinned pairing copy holds its signature, `H` and `apk`.** -/
theorem pairing_of_pinned {pin : Nat → Fp} {sig : List UInt8} {hx hy : Fp2} {ax ay : Fp}
    (hs : sig.length = 96) (h : PairingCircuit.circuit.Holds pin)
    (hp : PubPinned pin PairingCircuit.pubSlots (pairPub sig hx hy ax ay)) :
    PairingCircuit.sigBytes pin = sig ∧ PairingCircuit.hOf pin = .aff hx hy ∧
      pin PairingCircuit.apkX = ax ∧ pin PairingCircuit.apkY = ay := by
  have hb : Bits pin PairingCircuit.pubSlots := by
    have := PairingCircuit.pubBits_bits h
    rwa [show PairingCircuit.circuit.pubBits = PairingCircuit.pubSlots by
      unfold PairingCircuit.circuit; exact compile_pubBits ..] at this
  have hl := pairPub_length sig hx hy ax ay
  obtain ⟨hpk, hpx, hpy⟩ := PairingCircuit.packs_sound h
  have ev : ∀ (pre rest : List Bool) (v : Fp) (l : List Nat),
      pairPub sig hx hy ax ay = pre ++ natBits v.val 381 ++ rest → pre.length + 381 ≤ 3054 →
      PairingCircuit.slots (1 + pre.length) 381 = l → Fin.ofNat p (bitsVal pin l) = v := by
    intro pre rest v l e hk hs'
    rw [← hs', seg_of_pinned hb hl hp pre rest v.val 381 e hk, Nat.mod_eq_of_lt (lt_two_pow_381 v)]
    exact ofNat_val' v
  have e0 : PairingCircuit.hOf pin = .aff ⟨pin PairingCircuit.hF, pin (PairingCircuit.hF + 1)⟩
      ⟨pin (PairingCircuit.hF + 2), pin (PairingCircuit.hF + 2 + 1)⟩ := rfl
  have nl : ∀ n, (natBits n 381).length = 381 := fun n => natBits_length n 381
  have sl : (natBits (beNat sig) 768).length = 768 := natBits_length _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hv := seg_of_pinned hb hl hp [] (natBits hx.c0.val 381 ++ natBits hx.c1.val 381 ++
      natBits hy.c0.val 381 ++ natBits hy.c1.val 381 ++ natBits ax.val 381 ++ natBits ay.val 381)
      (beNat sig) 768 (by simp [pairPub, List.append_assoc]) (by decide)
    rw [PairingCircuit.sigBytes, show PairingCircuit.sigBits = PairingCircuit.slots (1 + [].length) 768 from rfl, hv,
      Nat.mod_eq_of_lt (by have := beNat_lt sig; rwa [hs, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul] at this),
      ← hs, beBytes_beNat]
  · have h0 := hpk 0 (by decide)
    have h1 := hpk 1 (by decide)
    have h2 := hpk 2 (by decide)
    have h3 := hpk 3 (by decide)
    rw [ev (natBits (beNat sig) 768) (natBits hx.c1.val 381 ++ natBits hy.c0.val 381 ++ natBits hy.c1.val 381 ++
      natBits ax.val 381 ++ natBits ay.val 381) hx.c0 _ (by simp [pairPub, List.append_assoc])
      (by simp [sl]) (by simp [sl, PairingCircuit.hBits])] at h0
    rw [ev (natBits (beNat sig) 768 ++ natBits hx.c0.val 381) (natBits hy.c0.val 381 ++ natBits hy.c1.val 381 ++
      natBits ax.val 381 ++ natBits ay.val 381) hx.c1 _ (by simp [pairPub, List.append_assoc])
      (by simp [sl, nl]) (by simp [sl, nl, PairingCircuit.hBits])] at h1
    rw [ev (natBits (beNat sig) 768 ++ natBits hx.c0.val 381 ++ natBits hx.c1.val 381) (natBits hy.c1.val 381 ++
      natBits ax.val 381 ++ natBits ay.val 381) hy.c0 _ (by simp [pairPub, List.append_assoc])
      (by simp [sl, nl]) (by simp [sl, nl, PairingCircuit.hBits])] at h2
    rw [ev (natBits (beNat sig) 768 ++ natBits hx.c0.val 381 ++ natBits hx.c1.val 381 ++ natBits hy.c0.val 381)
      (natBits ax.val 381 ++ natBits ay.val 381) hy.c1 _ (by simp [pairPub, List.append_assoc])
      (by simp [sl, nl]) (by simp [sl, nl, PairingCircuit.hBits])] at h3
    rw [e0]
    simp only [Nat.add_zero] at h0
    rw [h0, h1, h2, show PairingCircuit.hF + 2 + 1 = PairingCircuit.hF + 3 from rfl, h3]
  · rw [hpx, ev (natBits (beNat sig) 768 ++ natBits hx.c0.val 381 ++ natBits hx.c1.val 381 ++
      natBits hy.c0.val 381 ++ natBits hy.c1.val 381) (natBits ay.val 381) ax _ (by simp [pairPub, List.append_assoc])
      (by simp [sl, nl]) (by simp [sl, nl, PairingCircuit.apkBits])]
  · rw [hpy, ev (natBits (beNat sig) 768 ++ natBits hx.c0.val 381 ++ natBits hx.c1.val 381 ++
      natBits hy.c0.val 381 ++ natBits hy.c1.val 381 ++ natBits ax.val 381) [] ay _
      (by simp [pairPub, List.append_assoc]) (by simp [sl, nl]) (by simp [sl, nl, PairingCircuit.apkBits])]

/-! ## The receiver -/

/-- The included keys of a table, in order. -/
def included (table : List (List UInt8 × Bool)) : List (List UInt8) := (table.filter (·.2)).map (·.1)

theorem filter_range'_map {α : Type} (P : Nat → Bool) (F : Nat → List UInt8) (Q : α → Bool)
    (G : α → List UInt8) : ∀ (table : List α) (k : Nat),
    (∀ c (hc : c < table.length), P (k + c) = Q table[c]) →
    (∀ c (hc : c < table.length), F (k + c) = G table[c]) →
    ((List.range' k table.length).filter P).map F = (table.filter Q).map G
  | [], _, _, _ => rfl
  | a :: t, k, hP, hF => by
    have e1 := hP 0 (by simp)
    have e2 := hF 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at e1 e2
    have ih := filter_range'_map P F Q G t (k + 1)
      (fun c hc => by
        have := hP (c + 1) (by simp; omega)
        rw [show k + 1 + c = k + (c + 1) by omega]; simpa using this)
      (fun c hc => by
        have := hF (c + 1) (by simp; omega)
        rw [show k + 1 + c = k + (c + 1) by omega]; simpa using this)
    rw [List.length_cons, List.range'_succ, List.filter_cons, List.filter_cons, e1]
    cases Q a <;> simp [ih, e2]

theorem filter_range_map {α : Type} (table : List α) (P : Nat → Bool) (F : Nat → List UInt8)
    (Q : α → Bool) (G : α → List UInt8) (hP : ∀ c (hc : c < table.length), P c = Q table[c])
    (hF : ∀ c (hc : c < table.length), F c = G table[c]) :
    ((List.range table.length).filter P).map F = (table.filter Q).map G := by
  rw [List.range_eq_range']
  exact filter_range'_map P F Q G table 0 (fun c hc => by simpa using hP c hc) (fun c hc => by simpa using hF c hc)

/-- **What a receiver of the two BLS proofs knows.** For a table of 48-byte keys with inclusion
bits and a 96-byte signature: if the key proof's copies hold, one per table entry with every
block's one set, chained from the identity to `(0, ax, ay)`, every key copy's public slots pinned
to its entry (`keyPub`), the pairing copy holds with its public slots pinned to the signature,
`H = (hx, hy)` and `(ax, ay)` (`pairPub`), and `H` is `hashToG2 msg dstPop`, then
`Accepts msg (included table) sig`.

Who discharges each hypothesis: `hkeys`, `hsig`, `hn`, `hH` the receiver (its table, the
signature's bytes, its own hash to the curve); `hk`, `hones`, `hstart`, `hlink`, `hend`, `hkpin`
the key proof (`bls12381::key_batch`, `Sidecar::verify_chained` with `chain_end(apk)`), `hp`,
`hppin` the pairing proof (`bls12381::pairing`, `Sidecar::verify`), each up to its proof system's
soundness error. -/
theorem receive_accepts {msg sig : List UInt8} {table : List (List UInt8 × Bool)} {kin pin : Nat → Fp}
    {hx hy : Fp2} {ax ay : Fp}
    (hkeys : ∀ e ∈ table, e.1.length = 48) (hsig : sig.length = 96) (hn : 0 < table.length)
    (hH : hashToG2 msg dstPop = .aff hx hy)
    (hk : (stack table.length Key.circuit Key.circuit.lgStride).Holds kin)
    (hones : ∀ i, i < table.length → kin (stackIdx (Key.circuit.lgStride 0) i 0) = 1)
    (hstart : Key.chainIns.map (Key.blk kin 0) = [1, 0, 0])
    (hlink : ∀ c, 1 ≤ c → c < table.length →
      Key.chainIns.map (Key.blk kin c) = Key.chainOuts.map (Key.blk kin (c - 1)))
    (hend : Key.chainOuts.map (Key.blk kin (table.length - 1)) = [0, ax, ay])
    (hkpin : ∀ c (hc : c < table.length), PubPinned (Key.blk kin c) Key.pubSlots (keyPub table[c].1 table[c].2))
    (hp : PairingCircuit.circuit.Holds pin)
    (hppin : PubPinned pin PairingCircuit.pubSlots (pairPub sig hx hy ax ay)) :
    Accepts msg (included table) sig := by
  have hold : ∀ c, c < table.length → Key.circuit.Holds (Key.blk kin c) := fun c hc =>
    (stack_holds table.length hn Key.circuit Key.circuit.lgStride (lgStride_spec Key.circuit) kin).1 ⟨hk, hones⟩ c hc
  obtain ⟨psig, phx, pax, pay⟩ := pairing_of_pinned hsig hp hppin
  refine ⟨table.length, kin, pin, hn, hk, hones, hstart, hlink, ?_, hp, ?_, psig, ?_⟩
  · rw [hend, pax, pay]
  · rw [phx, hH]
  · unfold included
    refine (filter_range_map table _ _ (·.2) (·.1) (fun c hc => ?_) (fun c hc => ?_)).symm
    · have := (key_of_pinned (hkeys _ (List.getElem_mem hc)) (hold c hc) (hkpin c hc)).2
      by_cases e : table[c].2 = true <;> simp_all
    · exact (key_of_pinned (hkeys _ (List.getElem_mem hc)) (hold c hc) (hkpin c hc)).1

/-- **A receiver of the two BLS proofs holds a valid aggregate**: `receive_accepts` and
`accepts_sound`. `hE` is `G1` membership by the endomorphism test, proved from Mathlib's group law
in `DsigReal.Bls12381Group.endoG1`. -/
theorem receive_blsVerify (hE : EndoG1) {msg sig : List UInt8} {table : List (List UInt8 × Bool)}
    {kin pin : Nat → Fp} {hx hy : Fp2} {ax ay : Fp}
    (hkeys : ∀ e ∈ table, e.1.length = 48) (hsig : sig.length = 96) (hn : 0 < table.length)
    (hH : hashToG2 msg dstPop = .aff hx hy)
    (hk : (stack table.length Key.circuit Key.circuit.lgStride).Holds kin)
    (hones : ∀ i, i < table.length → kin (stackIdx (Key.circuit.lgStride 0) i 0) = 1)
    (hstart : Key.chainIns.map (Key.blk kin 0) = [1, 0, 0])
    (hlink : ∀ c, 1 ≤ c → c < table.length →
      Key.chainIns.map (Key.blk kin c) = Key.chainOuts.map (Key.blk kin (c - 1)))
    (hend : Key.chainOuts.map (Key.blk kin (table.length - 1)) = [0, ax, ay])
    (hkpin : ∀ c (hc : c < table.length), PubPinned (Key.blk kin c) Key.pubSlots (keyPub table[c].1 table[c].2))
    (hp : PairingCircuit.circuit.Holds pin)
    (hppin : PubPinned pin PairingCircuit.pubSlots (pairPub sig hx hy ax ay)) :
    blsVerify msg (included table) sig = true :=
  accepts_sound hE (receive_accepts hkeys hsig hn hH hk hones hstart hlink hend hkpin hp hppin)

end Dsig.Sidecar.Bls

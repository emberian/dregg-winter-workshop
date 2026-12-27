import Dsig.Sidecar.Ed25519Slot
import Dsig.Sidecar.ParityLinkSound

/-!
# `Dsig.Sidecar.Ed25519SlotLink` — the slot batch's copies tied to the binary side by the parity link

The slot batch (`Dsig.Sidecar.Ed25519Slot`) takes the values of its copies' linked slots as
hypotheses: each signature copy's `R_enc | k` bits (slots `1 .. 1024`) and each key copy's `A_enc`
bits (slots `1 .. 512`). Both proofs open the parity link's claim on their committed vector
(`ParityLinkSound.link_claim_sound`), which ties the linked slots of `n` stacked copies to the
binary side's bits. The committed vector holds only those `n` copies (`Succinct.regions`: regions
of `2^e` slots times `2^m` copies, `inSize · n < 2^L` slots); `CopyPlaced` reads them there. `copy_link_sound` is that theorem for any stacked circuit over
`GF(2^255 - 19)` whose linked slots hold bits; `sig_link_sound` and `key_link_sound` are its two
instances, and `ed25519_slot_verifyStrict_linked` composes them with `ed25519_slot_verifyStrict`:
the hypotheses left are the binary side's (its integers are the signatures' bytes, its key rows are
the signatures' keys).
-/

namespace Dsig.Sidecar.Ed25519SlotLink

open Dsig.Sidecar.Succinct Dsig.Sidecar.ParityLinkSound
open Dsig.Sidecar.ParityLink (BitRep bound prodN bound_lt_two128 macL)
open Dsig.Curves.Fp25519

set_option autoImplicit false

attribute [local instance] Lean.Grind.Semiring.natCast

/-- `GF(2^255 - 19)` as a `Lean.Grind.Field` (`primeField`). -/
abbrev edField : Lean.Grind.Field (Fin p) := primeField Dsig.Sidecar.Prime.p25519_prime

attribute [local instance] edField

/-! ## Any stacked circuit -/

/-- The sidecar's bit at link position `q = 2^lb i + s`: copy `i`'s slot `s` when `i < n` and
`ls ≤ s < le`, else `0`. -/
def slotBitOf (c : QCircuit p) (lb n ls le : Nat) (input : Nat → Fin p) (q : Nat) : Nat :=
  if q / 2 ^ lb < n ∧ ls ≤ q % 2 ^ lb ∧ q % 2 ^ lb < le then
    (sblock c c.lgStride (q / 2 ^ lb) input (q % 2 ^ lb)).val
  else 0

/-- The binary side's bit at link position `q = 2^lb i + s`: `bits i s` on the linked positions. -/
def linkBitOf (lb n ls le : Nat) (bits : Nat → Nat → Bool) (q : Nat) : Nat :=
  if q / 2 ^ lb < n ∧ ls ≤ q % 2 ^ lb ∧ q % 2 ^ lb < le then (bits (q / 2 ^ lb) (q % 2 ^ lb)).toNat else 0

/-- `V_D` holds copy `c`'s slot `s` (`ls ≤ s < le`) at the committed index of
`InputLayout::slot(c, s)`: in region `ρ` of the layout of the `n` committed copies
(`Succinct.regions`), copy `c0 + cc`'s slot `lo + u` at `base + u + 2^e cc`. The GKR reads its
input layer through the same layout (`Succinct.input_claim`). -/
def CopyPlaced (c : QCircuit p) (isz lb lc L n ls le : Nat) (V input : Nat → Fin p) : Prop :=
  ∀ ρ ∈ regions isz lb n lc L, ∀ cc u, cc < 2 ^ ρ.m → u < 2 ^ ρ.e → ls ≤ ρ.lo + u → ρ.lo + u < le →
    V (ρ.base + u + 2 ^ ρ.e * cc) = sblock c c.lgStride (ρ.c0 + cc) input (ρ.lo + u)

theorem copyPlaced_of_layout {c : QCircuit p} {isz lb lc L n ls le : Nat} {V input : Nat → Fin p}
    (h : checkPlacement c isz lb lc L n V input = true) : CopyPlaced c isz lb lc L n ls le V input :=
  fun r hr i u hi hu _ _ => checkPlacement_sound h r hr i hi u hu

variable {G : Type} [Lean.Grind.Field G] [DecidableEq G] [Lean.Grind.IsCharP G 2] (R : BitRep G)

/-- **The parity link's three counted events** (`link_claim_sound`): the MAC challenge `A`, the
combination `γ` or the batching `γ'` lies in its counted set. -/
abbrev LinkEvents (univ : List G) (univK : List (Fin p)) (k Rn : Nat) (A : List (List G)) (γ : List (Fin p))
    (γ' : Fin p) (isz lb lc L n ls le : Nat) (V : Nat → Fin p) (x x' : Nat → Nat) (S : Nat → Nat → Nat)
    (wG : Nat → Fin p) (cG : Fin p) : Prop :=
  (A ∈ macAgree univ k Rn (R.blocks x) (R.blocks x') ∧
      (macAgree univ k Rn (R.blocks x) (R.blocks x')).length ≤ ((k + 1) * univ.length ^ k) ^ Rn) ∨
    (γ ∈ linAgree univK (128 * Rn) (primeSumM R A x) (fun m => S (m / 128) (m % 128)) ∧
      (linAgree univK (128 * Rn) (primeSumM R A x) (fun m => S (m / 128) (m % 128))).length ≤
        univK.length ^ (128 * Rn - 1)) ∨
    (γ' ∈ univK.filter (fun g => decide (
        (lsum (List.range (2 ^ L)) (fun i => wG i * V i) - cG) +
          g * (lsum (List.range (2 ^ L)) (fun i => linkWeights R A γ isz lb lc L n ls le Rn i * V i) -
            linkValue γ S Rn) = 0)) ∧
      (univK.filter fun g => decide (
        (lsum (List.range (2 ^ L)) (fun i => wG i * V i) - cG) +
          g * (lsum (List.range (2 ^ L)) (fun i => linkWeights R A γ isz lb lc L n ls le Rn i * V i) -
            linkValue γ S Rn) = 0)).length ≤ 1)

/-- **The parity link for `n` stacked copies of any circuit** over `GF(2^255 - 19)` with stride
`2^lb` (`7 ≤ lb + lc ≤ 24`, so the MAC has `k = lb + lc - 7 ≤ 17` digits and the revealed sums fit
below `p`) whose linked slots `ls .. le - 1` hold bits: if `V_D` holds the copies' slots, the
verifier's checks pass and the opening proves the `γ'`-batched claim, then every linked slot of
every copy is the binary side's bit, or one of `link_claim_sound`'s counted events holds.

Who discharges each hypothesis: `hbits` the circuit (its linked slots are booleans); `hV` the layout
through which the GKR reads `V_D`; `hin`, `hfit`, `hn`, `hle` the shape (`ParityShape::new`,
`InputLayout::new`, `Sidecar::build`); the rest as in `link_claim_sound`, with the binary side's bits
`linkBitOf lb n ls le bits`. -/
theorem copy_link_sound (univ : List G) (hnd : univ.Nodup) (univK : List (Fin p)) (hndK : univK.Nodup)
    (c : QCircuit p) (isz lb lc L n Rn ls le : Nat) (hk7 : 7 ≤ lb + lc)
    (hk17 : lb + lc ≤ 24) (hin : isz ≤ 2 ^ lb) (hfit : isz * n < 2 ^ L) (hn : n ≤ 2 ^ lc)
    (hle : le ≤ isz)
    (A : List (List G)) (hA : A ∈ prodN (prodN univ (lb + lc - 7 + 1)) Rn)
    (γ : List (Fin p)) (hγ : γ ∈ prodN univK (128 * Rn)) (γ' : Fin p) (hγ' : γ' ∈ univK)
    {input : Nat → Fin p}
    (hbits : ∀ i, i < n → ∀ s, ls ≤ s → s < le → (sblock c c.lgStride i input s).val ≤ 1)
    (V : Nat → Fin p) (hV : CopyPlaced c isz lb lc L n ls le V input) (bits : Nat → Nat → Bool)
    (S : Nat → Nat → Nat) (hS : ∀ r c, r < Rn → c < 128 → S r c ≤ bound (lb + lc - 7))
    (hμ : ∀ r c, r < Rn → c < 128 →
      S r c % 2 = (R.bit (macL (A.getD r []) (R.blocks (linkBitOf lb n ls le bits)) 0) c).toNat)
    (wG : Nat → Fin p) (cG : Fin p)
    (hopen : lsum (List.range (2 ^ L)) (fun i =>
        (wG i + γ' * linkWeights R A γ isz lb lc L n ls le Rn i) * V i) =
      cG + γ' * linkValue γ S Rn) :
    (∀ i, i < n → ∀ s, ls ≤ s → s < le → (sblock c c.lgStride i input s).val = (bits i s).toNat) ∨
      LinkEvents R univ univK (lb + lc - 7) Rn A γ γ' isz lb lc L n ls le V
        (slotBitOf c lb n ls le input) (linkBitOf lb n ls le bits) S wG cG := by
  have hpos : ∀ cc s, s < 2 ^ lb → (2 ^ lb * cc + s) / 2 ^ lb = cc ∧ (2 ^ lb * cc + s) % 2 ^ lb = s := by
    intro cc s hs
    exact ⟨by rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos lb),
      Nat.div_eq_of_lt hs, Nat.zero_add], by rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hs]⟩
  have hVx : Placed isz lb lc L n ls le V (slotBitOf c lb n ls le input) := by
    intro ρ hρ cc u hc hu h1 h2
    obtain ⟨-, -, -, -, -, hc0n, -⟩ := regions_ok
      (by rw [Nat.pow_succ]; have := Nat.two_pow_pos lb; omega)
      (by rw [Nat.pow_succ]; have := Nat.two_pow_pos lc; omega) hfit hρ
    have hs : ρ.lo + u < 2 ^ lb := Nat.lt_of_lt_of_le h2 (Nat.le_trans hle hin)
    obtain ⟨hd, hm⟩ := hpos (ρ.c0 + cc) (ρ.lo + u) hs
    rw [hV ρ hρ cc u hc hu h1 h2]
    unfold slotBitOf
    rw [hd, hm, ite_eq_left ⟨by omega, h1, h2⟩, natCast_val]
  have hx0 : ∀ q, ¬ LinkedPos lb n ls le q → slotBitOf c lb n ls le input q = 0 := by
    intro q hq
    unfold slotBitOf
    split
    · rename_i hl; exact absurd hl hq
    · rfl
  have hx : ∀ q, q < 2 ^ (7 + (lb + lc - 7)) → slotBitOf c lb n ls le input q ≤ 1 := by
    intro q _
    unfold slotBitOf
    split
    · rename_i hc; exact hbits _ hc.1 _ hc.2.1 hc.2.2
    · exact Nat.zero_le _
  have hx' : ∀ q, q < 2 ^ (7 + (lb + lc - 7)) → linkBitOf lb n ls le bits q ≤ 1 := by
    intro q _
    unfold linkBitOf
    split
    · exact Bool.toNat_le _
    · exact Nat.zero_le _
  have hP : bound (lb + lc - 7) < p :=
    Nat.lt_trans (bound_lt_two128 (by omega)) (by decide)
  rcases link_claim_sound R univ hnd univK hndK (lb + lc - 7) Rn A hA γ hγ γ' hγ' isz lb lc L n ls le
      (by omega) hin hfit hn hle V (slotBitOf c lb n ls le input) (linkBitOf lb n ls le bits)
      hVx hx0 hx hx' hP S hS hμ wG cG hopen with h1 | h2 | h3 | h4
  · refine Or.inl fun i hi s s1 s2 => ?_
    have hs : s < 2 ^ lb := Nat.lt_of_lt_of_le s2 (Nat.le_trans hle hin)
    obtain ⟨hd, hm⟩ := hpos i s hs
    have hq : 2 ^ lb * i + s < 2 ^ (7 + (lb + lc - 7)) := by
      have : 2 ^ lb * (i + 1) ≤ 2 ^ lb * 2 ^ lc :=
        Nat.mul_le_mul_left _ (Nat.le_trans (Nat.succ_le_of_lt hi) hn)
      rw [← Nat.pow_add, Nat.mul_succ] at this
      rw [show 7 + (lb + lc - 7) = lb + lc by omega]
      omega
    have e := h1 _ hq
    unfold slotBitOf linkBitOf at e
    rw [hd, hm, ite_eq_left ⟨hi, s1, s2⟩, ite_eq_left ⟨hi, s1, s2⟩] at e
    exact e
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2.2⟩))
  · exact Or.inr (Or.inr (Or.inr h4))

/-! ## The slot batch's two proofs -/

open Dsig.Sidecar.Ed25519Slot

/-- Slots holding the bits of an integer below `2^256` hold its value. -/
theorem bitsVal_of_bits {input : Nat → Fin p} {base x : Nat} (hx : x < 2 ^ 256)
    (h : ∀ t, t < 256 → (input (base + t)).val = (x.testBit t).toNat) :
    bitsVal input (Ed25519.slots base 256) = x := by
  have hb : Bits input (Ed25519.slots base 256) := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    rw [h t (List.mem_range.1 ht)]
    exact Bool.toNat_le _
  have hl : (Ed25519.slots base 256).length = 256 := by simp [Ed25519.slots]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 256
  · rw [bitsVal_testBit hb i (by rw [hl]; exact hi), Ed25519.slots_getD _ _ _ hi, h i hi]
    cases x.testBit i <;> rfl
  · have h1 := bitsVal_lt hb
    rw [hl] at h1
    have hp : 2 ^ 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- The binary side's bit at slot `s ∈ [1, 1024]` of signature copy `c`: bit `(s - 1) % 256` of
`R_enc` of row `0`, `R_enc` of row `1`, `k` of row `0`, `k` of row `1` (`rB`, `kB` by signature). -/
def sigBits (rB kB : Nat → Nat) (c s : Nat) : Bool :=
  ([rB (2 * c), rB (2 * c + 1), kB (2 * c), kB (2 * c + 1)].getD ((s - 1) / 256) 0).testBit ((s - 1) % 256)

/-- The binary side's bit at slot `s ∈ [1, 512]` of key copy `d`: `A_enc` of rows `0`, `1`. -/
def keyBits (aB : Nat → Nat) (d s : Nat) : Bool :=
  ([aB (2 * d), aB (2 * d + 1)].getD ((s - 1) / 256) 0).testBit ((s - 1) % 256)

theorem linked_slot_bits {lam : Nat} {link : Nat × Nat} {pub : List Nat} {extra : List Ed25519Sig.G} {m : Nat}
    {input : Nat → Fin p} (h : (Ed25519Sig.pairCircuit lam link pub extra m).Holds input) (s : Nat)
    (h1 : 1 ≤ s) (h2 : s < 1025) : (input s).val ≤ 1 := by
  apply Ed25519Sig.pair_bits h
  rcases (by omega : s < 257 ∨ (257 ≤ s ∧ s < 513) ∨ (513 ≤ s ∧ s < 769) ∨ 769 ≤ s) with a | a | a | a
  · have m : s ∈ Ed25519Sig.rEnc 0 := Ed25519.mem_slots (by omega) (by omega)
    simp [Ed25519Sig.bitSlots, m]
  · have m : s ∈ Ed25519Sig.rEnc 1 := Ed25519.mem_slots (by omega) (by omega)
    simp [Ed25519Sig.bitSlots, m]
  · have m : s ∈ Ed25519Sig.kS 0 := Ed25519.mem_slots (by omega) (by omega)
    simp [Ed25519Sig.bitSlots, m]
  · have m : s ∈ Ed25519Sig.kS 1 := Ed25519.mem_slots (by omega) (by omega)
    simp [Ed25519Sig.bitSlots, m]

/-- **The signature proof's parity link**: `Ns` copies of `Ed25519Sig.circuit lam` (stride `2^11`),
linked slots `1 .. 1024`. Hypotheses and events as in `copy_link_sound`. -/
theorem sig_link_sound (lam : Nat) (hl : lam ≤ 128) (univ : List G) (hnd : univ.Nodup)
    (univK : List (Fin p)) (hndK : univK.Nodup) (lc L Ns Rn : Nat) (hlc : lc ≤ 13)
    (hfit : Ed25519Sig.inSize lam * Ns < 2 ^ L) (hNs : 0 < Ns) (hn : Ns ≤ 2 ^ lc)
    (A : List (List G)) (hA : A ∈ prodN (prodN univ (11 + lc - 7 + 1)) Rn)
    (γ : List (Fin p)) (hγ : γ ∈ prodN univK (128 * Rn)) (γ' : Fin p) (hγ' : γ' ∈ univK)
    {inS : Nat → Fin p}
    (hS : (stack Ns (Ed25519Sig.circuit lam) (Ed25519Sig.circuit lam).lgStride).Holds inS)
    (hones : ∀ c, c < Ns → inS (stackIdx ((Ed25519Sig.circuit lam).lgStride 0) c 0) = 1)
    (V : Nat → Fin p) (hV : CopyPlaced (Ed25519Sig.circuit lam) (Ed25519Sig.inSize lam) 11 lc L Ns 1 1025 V inS)
    (rB kB : Nat → Nat)
    (S : Nat → Nat → Nat) (hSb : ∀ r c, r < Rn → c < 128 → S r c ≤ bound (11 + lc - 7))
    (hμ : ∀ r c, r < Rn → c < 128 →
      S r c % 2 = (R.bit (macL (A.getD r []) (R.blocks (linkBitOf 11 Ns 1 1025 (sigBits rB kB))) 0) c).toNat)
    (wG : Nat → Fin p) (cG : Fin p)
    (hopen : lsum (List.range (2 ^ L)) (fun i =>
        (wG i + γ' * linkWeights R A γ (Ed25519Sig.inSize lam) 11 lc L Ns 1 1025 Rn i) * V i) =
      cG + γ' * linkValue γ S Rn) :
    (∀ c, c < Ns → ∀ s, 1 ≤ s → s < 1025 → (sigBlk lam inS c s).val = (sigBits rB kB c s).toNat) ∨
      LinkEvents R univ univK (11 + lc - 7) Rn A γ γ' (Ed25519Sig.inSize lam) 11 lc L Ns 1 1025 V
        (slotBitOf (Ed25519Sig.circuit lam) 11 Ns 1 1025 inS) (linkBitOf 11 Ns 1 1025 (sigBits rB kB)) S wG cG := by
  have hc := (stack_holds Ns hNs _ _ (lgStride_spec _) inS).1 ⟨hS, hones⟩
  have hin : Ed25519Sig.inSize lam ≤ 2 ^ 11 := by
    simp only [Ed25519Sig.inSize, Ed25519Sig.cb, Ed25519Sig.ab, Ed25519Sig.half, Ed25519Sig.fb, Ed25519Sig.zb]
    omega
  have hle : 1025 ≤ Ed25519Sig.inSize lam := by
    simp only [Ed25519Sig.inSize, Ed25519Sig.cb, Ed25519Sig.ab, Ed25519Sig.half, Ed25519Sig.fb, Ed25519Sig.zb]
    omega
  exact copy_link_sound R univ hnd univK hndK (Ed25519Sig.circuit lam) (Ed25519Sig.inSize lam) 11 lc L Ns Rn 1 1025
    (by omega) (by omega) hin hfit hn hle A hA γ hγ γ' hγ'
    (fun c hc' s h1 h2 => linked_slot_bits (hc c hc') s h1 h2) V hV (sigBits rB kB) S hSb hμ wG cG hopen

/-- **The key proof's parity link**: `Nk` copies of `Ed25519Key.circuit` (stride `2^12`), linked
slots `1 .. 512`. Hypotheses and events as in `copy_link_sound`. -/
theorem key_link_sound (univ : List G) (hnd : univ.Nodup)
    (univK : List (Fin p)) (hndK : univK.Nodup) (lc L Nk Rn : Nat) (hlc : lc ≤ 12)
    (hfit : (Ed25519Sig.inSize 254 + 688) * Nk < 2 ^ L) (hNk : 0 < Nk) (hn : Nk ≤ 2 ^ lc)
    (A : List (List G)) (hA : A ∈ prodN (prodN univ (12 + lc - 7 + 1)) Rn)
    (γ : List (Fin p)) (hγ : γ ∈ prodN univK (128 * Rn)) (γ' : Fin p) (hγ' : γ' ∈ univK)
    {inK : Nat → Fin p}
    (hK : (stack Nk Ed25519Key.circuit Ed25519Key.circuit.lgStride).Holds inK)
    (hones : ∀ d, d < Nk → inK (stackIdx (Ed25519Key.circuit.lgStride 0) d 0) = 1)
    (V : Nat → Fin p) (hV : CopyPlaced Ed25519Key.circuit (Ed25519Sig.inSize 254 + 688) 12 lc L Nk 1 513 V inK)
    (aB : Nat → Nat)
    (S : Nat → Nat → Nat) (hSb : ∀ r c, r < Rn → c < 128 → S r c ≤ bound (12 + lc - 7))
    (hμ : ∀ r c, r < Rn → c < 128 →
      S r c % 2 = (R.bit (macL (A.getD r []) (R.blocks (linkBitOf 12 Nk 1 513 (keyBits aB))) 0) c).toNat)
    (wG : Nat → Fin p) (cG : Fin p)
    (hopen : lsum (List.range (2 ^ L)) (fun i =>
        (wG i + γ' * linkWeights R A γ (Ed25519Sig.inSize 254 + 688) 12 lc L Nk 1 513 Rn i) * V i) =
      cG + γ' * linkValue γ S Rn) :
    (∀ d, d < Nk → ∀ s, 1 ≤ s → s < 513 → (keyBlk inK d s).val = (keyBits aB d s).toNat) ∨
      LinkEvents R univ univK (12 + lc - 7) Rn A γ γ' (Ed25519Sig.inSize 254 + 688) 12 lc L Nk 1 513 V
        (slotBitOf Ed25519Key.circuit 12 Nk 1 513 inK) (linkBitOf 12 Nk 1 513 (keyBits aB)) S wG cG := by
  have hc := (stack_holds Nk hNk _ _ (lgStride_spec _) inK).1 ⟨hK, hones⟩
  exact copy_link_sound R univ hnd univK hndK Ed25519Key.circuit (Ed25519Sig.inSize 254 + 688) 12 lc L Nk Rn 1 513
    (by omega) (by omega) (by decide) hfit hn (by decide) A hA γ hγ γ' hγ'
    (fun d hd s h1 h2 => linked_slot_bits (hc d hd) s h1 (by omega)) V hV (keyBits aB) S hSb hμ wG cG hopen

/-- **Linked signature copies hold the binary side's integers**: `R_enc` and `k` of signature
`i < 2 Ns` are `rB i` and `kB i` (each below `2^256`). -/
theorem sig_vals (lam : Nat) (Ns : Nat) (inS : Nat → Fin p) (rB kB : Nat → Nat)
    (hL : ∀ c, c < Ns → ∀ s, 1 ≤ s → s < 1025 → (sigBlk lam inS c s).val = (sigBits rB kB c s).toNat)
    (hr : ∀ i, rB i < 2 ^ 256) (hk : ∀ i, kB i < 2 ^ 256) :
    ∀ i, i < 2 * Ns → sigEnc lam inS i = rB i ∧ sigK lam inS i = kB i := by
  intro i hi
  have hc : i / 2 < Ns := by omega
  have e : ∀ o t, o < 4 → t < 256 → ((256 * o + t) / 256 = o ∧ (256 * o + t) % 256 = t) := by
    intro o t _ ht; omega
  rcases Nat.mod_two_eq_zero_or_one i with m | m
  · have hi2 : 2 * (i / 2) = i := by omega
    refine ⟨?_, ?_⟩
    · simp only [sigEnc, m, Ed25519Sig.rEnc]
      refine bitsVal_of_bits (hr i) fun t ht => ?_
      rw [hL _ hc (1 + 256 * 0 + t) (by omega) (by omega), sigBits,
        show 1 + 256 * 0 + t - 1 = 256 * 0 + t by omega, (e 0 t (by decide) ht).1, (e 0 t (by decide) ht).2, hi2]
      rfl
    · simp only [sigK, m, Ed25519Sig.kS]
      refine bitsVal_of_bits (hk i) fun t ht => ?_
      rw [hL _ hc (513 + 256 * 0 + t) (by omega) (by omega), sigBits,
        show 513 + 256 * 0 + t - 1 = 256 * 2 + t by omega, (e 2 t (by decide) ht).1, (e 2 t (by decide) ht).2, hi2]
      rfl
  · have hi2 : 2 * (i / 2) + 1 = i := by omega
    refine ⟨?_, ?_⟩
    · simp only [sigEnc, m, Ed25519Sig.rEnc]
      refine bitsVal_of_bits (hr i) fun t ht => ?_
      rw [hL _ hc (1 + 256 * 1 + t) (by omega) (by omega), sigBits,
        show 1 + 256 * 1 + t - 1 = 256 * 1 + t by omega, (e 1 t (by decide) ht).1, (e 1 t (by decide) ht).2, hi2]
      rfl
    · simp only [sigK, m, Ed25519Sig.kS]
      refine bitsVal_of_bits (hk i) fun t ht => ?_
      rw [hL _ hc (513 + 256 * 1 + t) (by omega) (by omega), sigBits,
        show 513 + 256 * 1 + t - 1 = 256 * 3 + t by omega, (e 3 t (by decide) ht).1, (e 3 t (by decide) ht).2, hi2]
      rfl

/-- **Linked key copies hold the binary side's key rows**: `A_enc` of key row `j < 2 Nk` is `aB j`. -/
theorem key_vals (Nk : Nat) (inK : Nat → Fin p) (aB : Nat → Nat)
    (hL : ∀ d, d < Nk → ∀ s, 1 ≤ s → s < 513 → (keyBlk inK d s).val = (keyBits aB d s).toNat)
    (ha : ∀ j, aB j < 2 ^ 256) :
    ∀ j, j < 2 * Nk → keyEnc inK j = aB j := by
  intro j hj
  have hd : j / 2 < Nk := by omega
  have e : ∀ o t, o < 2 → t < 256 → ((256 * o + t) / 256 = o ∧ (256 * o + t) % 256 = t) := by
    intro o t _ ht; omega
  rcases Nat.mod_two_eq_zero_or_one j with m | m
  · have hj2 : 2 * (j / 2) = j := by omega
    simp only [keyEnc, m, Ed25519Sig.rEnc]
    refine bitsVal_of_bits (ha j) fun t ht => ?_
    rw [hL _ hd (1 + 256 * 0 + t) (by omega) (by omega), keyBits,
      show 1 + 256 * 0 + t - 1 = 256 * 0 + t by omega, (e 0 t (by decide) ht).1, (e 0 t (by decide) ht).2, hj2]
    rfl
  · have hj2 : 2 * (j / 2) + 1 = j := by omega
    simp only [keyEnc, m, Ed25519Sig.rEnc]
    refine bitsVal_of_bits (ha j) fun t ht => ?_
    rw [hL _ hd (1 + 256 * 1 + t) (by omega) (by omega), keyBits,
      show 1 + 256 * 1 + t - 1 = 256 * 1 + t by omega, (e 1 t (by decide) ht).1, (e 1 t (by decide) ht).2, hj2]
    rfl


theorem copy_link_checked_layout (univ : List G) (hnd : univ.Nodup) (univK : List (Fin p)) (hndK : univK.Nodup)
    (c : QCircuit p) (isz lb lc L n Rn ls le : Nat) (hk7 : 7 ≤ lb + lc)
    (hk17 : lb + lc ≤ 24) (hin : isz ≤ 2 ^ lb) (hfit : isz * n < 2 ^ L) (hn : n ≤ 2 ^ lc)
    (hle : le ≤ isz)
    (A : List (List G)) (hA : A ∈ prodN (prodN univ (lb + lc - 7 + 1)) Rn)
    (γ : List (Fin p)) (hγ : γ ∈ prodN univK (128 * Rn)) (γ' : Fin p) (hγ' : γ' ∈ univK)
    {input : Nat → Fin p}
    (hbits : ∀ i, i < n → ∀ s, ls ≤ s → s < le → (sblock c c.lgStride i input s).val ≤ 1)
    (V : Nat → Fin p) (hV : checkPlacement c isz lb lc L n V input = true) (bits : Nat → Nat → Bool)
    (S : Nat → Nat → Nat) (hS : ∀ r c, r < Rn → c < 128 → S r c ≤ bound (lb + lc - 7))
    (hμ : ∀ r c, r < Rn → c < 128 →
      S r c % 2 = (R.bit (macL (A.getD r []) (R.blocks (linkBitOf lb n ls le bits)) 0) c).toNat)
    (wG : Nat → Fin p) (cG : Fin p)
    (hopen : lsum (List.range (2 ^ L)) (fun i =>
        (wG i + γ' * linkWeights R A γ isz lb lc L n ls le Rn i) * V i) =
      cG + γ' * linkValue γ S Rn) :
    (∀ i, i < n → ∀ s, ls ≤ s → s < le → (sblock c c.lgStride i input s).val = (bits i s).toNat) ∨
      LinkEvents R univ univK (lb + lc - 7) Rn A γ γ' isz lb lc L n ls le V
        (slotBitOf c lb n ls le input) (linkBitOf lb n ls le bits) S wG cG :=
  copy_link_sound R univ hnd univK hndK c isz lb lc L n Rn ls le hk7 hk17 hin hfit hn hle A hA γ hγ γ' hγ'
    hbits V (copyPlaced_of_layout hV) bits S hS hμ wG cG hopen

end Dsig.Sidecar.Ed25519SlotLink


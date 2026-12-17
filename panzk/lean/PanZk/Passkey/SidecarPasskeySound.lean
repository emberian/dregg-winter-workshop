import PanZk.Passkey.ZkPasskeySound
import Dsig.Sidecar.P256

/-! # Soundness of the passkey with its P-256 half on the sidecar

The passkey's P-256 half is `dsig-sidecar`'s linked proof (`crates/dsig-sidecar/src/p256.rs`,
`P256Linked`): one copy of the Lean-emitted circuit `Dsig.Sidecar.P256.circuit` whose linked slots
`linkRange = (1, 768)` hold the bits of `Q_x`, `Q_y` and `e`, least significant first. The MAC
link ties those bits to the binary half's interface bytes `(qxVole, qyVole, eVole)` through the
six 128-bit blocks `blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)`.

* `linkedBits input`: the 768 linked slots of a copy, as bits.
* `interfaceBits_eq_linkedBits`: 32-byte big-endian encodings of the copy's integers have exactly
  the copy's linked bits as their interface bits.
* `primeHalf_of_sidecar`: a copy on which the circuit holds, under `Dsig.Curves.P256.GroupLaw`,
  gives `PrimeHalfHolds` for any 32-byte `(qx, qy, e)` whose interface bits are its linked bits.
* `sidecar_passkey_sound`: binary half + sidecar copy + equal MAC blocks give `Relation st`.
* `sidecar_passkey_rbr_sound`: the round-by-round form, `zk_passkey_rbr_sound` with the prime half
  read off the sidecar copy; its interface case bounds the MAC challenges on which the binary
  half's blocks and the copy's linked blocks agree.

`Dsig.Emit.P256.ecdsaP256Verify` is one definition: `PrimeHalfHolds` and
`Dsig.Sidecar.P256.p256Sidecar_verify` both state it, so no equation between two verifiers is
needed.

Who discharges what:
* `circuit.Holds input`: a sidecar proof of the copy, up to the sidecar proof system's soundness
  error (Circle-BaseFold opening and Quad-GKR over `F_p`), which is not stated in Lean; that the
  proof's linear claim pins slot `0` to one and the linked slots are the committed ones is
  `dsig-sidecar/src/linked.rs`, also outside Lean.
* `GroupLaw`: proved, `DsigReal.P256Group.groupLaw` (the Mathlib project `dsig-v2/lean-real`,
  through `DsigReal.P256Group.msmSound`); it stays a hypothesis here because this project does
  not import Mathlib.
* The MAC block equality (`sidecar_passkey_sound`) is what the verifier's MAC comparison gives
  when the revealed MACs were computed from the committed bits. The counting bound on challenges
  for which differing bits give equal MACs is Lean (`MacLink.mac_reps_sound`, case (b) of
  `sidecar_passkey_rbr_sound`); that each side's revealed MACs are the MACs of its own committed
  bits is the binary prover's linear coprocessor and the sidecar's MAC-link product argument
  (`dsig-sidecar/src/mac_link.rs`), neither stated in Lean.
* `pack128` injective on 128 bits and `univMac` the `2^128` elements of a characteristic-2 field:
  supplied by the caller's choice of `GF(2^128)`.
* `BinaryHalfHolds` and the binary half's round-by-round hypotheses: as in `zk_passkey_sound` and
  `zk_passkey_rbr_sound`.
-/

namespace PanZk.Passkey.SidecarPasskeySound

open PanZk.Pancake PanZk.Compile PanZk.Zkvm PanZk.Zkvm.XorAnd PanZk.Zkvm.GatesXorAnd
open PanZk.Zkvm.BinaryCircuit PanZk.Zkvm.VoleQs PanZk.Zkvm.VoleQsRbr PanZk.Zkvm.BinExtVole
open PanZk.Passkey PanZk.Passkey.ZkPasskeySound PanZk.Passkey.MacLink
open Dsig.BinField
open Dsig.Sidecar (bitsVal Bits bitsVal_testBit bitsVal_lt)
open Dsig.Sidecar.Weierstrass (slots qxSlots qySlots eSlots slots_getD mem_slots_iff)

set_option autoImplicit false

/-! ## Integers and bits -/

/-- The low `w` bits of `n`, least significant first. -/
def lowBits (n w : Nat) : List Bool := (List.range w).map n.testBit

theorem lowBits_inj {a b w : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : lowBits a w = lowBits b w) :
    a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · have := List.getElem_of_eq h (i := i) (by simp [lowBits, hi])
    simpa [lowBits] using this
  · have hp : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem beNat_foldl' (l : List UInt8) :
    ∀ acc : Nat, l.foldl (fun acc b => acc * 256 + b.toNat) acc = acc * 2 ^ (8 * l.length) + beNat l := by
  induction l with
  | nil => intro acc; simp [beNat, Dsig.Sha256.beNat]
  | cons b l ih =>
    intro acc
    simp only [List.foldl_cons, beNat, Dsig.Sha256.beNat, List.length_cons] at ih ⊢
    rw [ih, ih (0 * 256 + b.toNat), Nat.mul_add, Nat.pow_add]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [show 2 ^ (8 * 1) = 256 from rfl, Nat.mul_comm 256]

theorem beNat_cons' (b : UInt8) (l : List UInt8) :
    beNat (b :: l) = 2 ^ (8 * l.length) * b.toNat + beNat l := by
  have := beNat_foldl' l (0 * 256 + b.toNat)
  simp only [beNat, Dsig.Sha256.beNat, List.foldl_cons] at this ⊢
  rw [this]; simp [Nat.mul_comm]

theorem beNat_lt' : ∀ l : List UInt8, beNat l < 2 ^ (8 * l.length)
  | [] => by simp [beNat, Dsig.Sha256.beNat]
  | b :: l => by
    rw [beNat_cons']
    have ih := beNat_lt' l
    have hb := UInt8.toNat_lt b
    have : 2 ^ (8 * l.length) * b.toNat + 2 ^ (8 * l.length) ≤ 2 ^ (8 * (b :: l).length) := by
      rw [← Nat.mul_succ, List.length_cons, Nat.mul_add, Nat.pow_add, Nat.mul_comm (2 ^ (8 * l.length))]
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hb)
    omega

/-- Bit `k` of a big-endian byte string is bit `k % 8` of byte `len - 1 - k / 8`. -/
theorem testBit_beNat : ∀ (l : List UInt8) (k : Nat), k < 8 * l.length →
    (beNat l).testBit k = (l.getD (l.length - 1 - k / 8) 0).toNat.testBit (k % 8)
  | [], k, hk => by simp at hk
  | b :: l, k, hk => by
    rw [beNat_cons', Nat.testBit_two_pow_mul_add _ (beNat_lt' l)]
    simp only [List.length_cons] at hk ⊢
    by_cases hl : k < 8 * l.length
    · simp only [hl, ↓reduceIte]
      rw [testBit_beNat l k hl, show l.length + 1 - 1 - k / 8 = (l.length - 1 - k / 8) + 1 by omega]
      simp [List.getD_eq_getElem?_getD]
    · simp only [hl, ↓reduceIte]
      rw [show l.length + 1 - 1 - k / 8 = 0 by omega]
      simp only [List.getD_cons_zero]
      congr 1; omega

theorem beBytesToLsbBits_eq_lowBits (l : List UInt8) :
    beBytesToLsbBits l = lowBits (beNat l) (8 * l.length) := by
  simp only [beBytesToLsbBits, lowBits]
  apply List.map_congr_left
  intro k hk
  rw [testBit_beNat l k (List.mem_range.mp hk)]

/-- The 32-byte big-endian encoding of `n` (`n mod 2^256`). -/
def be32 (n : Nat) : List UInt8 := (List.range 32).map fun i => UInt8.ofNat (n / 2 ^ (8 * (31 - i)))

theorem length_be32 (n : Nat) : (be32 n).length = 32 := by simp [be32]

theorem be32_getD (n i : Nat) (hi : i < 32) : (be32 n).getD i 0 = UInt8.ofNat (n / 2 ^ (8 * (31 - i))) := by
  simp [be32, List.getD_eq_getElem?_getD, hi]

theorem beNat_be32 {n : Nat} (hn : n < 2 ^ 256) : beNat (be32 n) = n := by
  apply lowBits_inj (w := 256) (by simpa [length_be32] using beNat_lt' (be32 n)) hn
  simp only [lowBits]
  apply List.map_congr_left
  intro k hk
  have hk := List.mem_range.mp hk
  rw [testBit_beNat _ k (by rw [length_be32]; omega), length_be32, be32_getD _ _ (by omega),
    UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    show 31 - (32 - 1 - k / 8) = k / 8 by omega]
  simp only [show k % 8 < 8 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and]
  congr 1; omega

theorem split3 (f : Nat → Bool) (a b c d : Nat) (hc : c = b + a) (hd : d = b + (a + a)) :
    (List.range a).map (fun i => f (b + i)) ++ (List.range a).map (fun i => f (c + i)) ++
      (List.range a).map (fun i => f (d + i)) = (List.range (a + a + a)).map fun i => f (b + i) := by
  subst hc hd
  rw [List.range_add, List.range_add, List.map_append, List.map_append, List.map_map, List.map_map]
  have h1 : (List.range a).map (fun i => f (b + a + i)) = (List.range a).map ((fun i => f (b + i)) ∘ fun x => a + x) :=
    List.map_congr_left fun i _ => by simp only [Function.comp_apply]; congr 1; omega
  have h2 : (List.range a).map (fun i => f (b + (a + a) + i)) =
      (List.range a).map ((fun i => f (b + i)) ∘ fun x => a + a + x) :=
    List.map_congr_left fun i _ => by simp only [Function.comp_apply]; congr 1; omega
  rw [h1, h2]

theorem split768 (f : Nat → Bool) :
    (List.range 256).map (fun i => f (1 + i)) ++ (List.range 256).map (fun i => f (257 + i)) ++
      (List.range 256).map (fun i => f (513 + i)) = (List.range 768).map fun i => f (1 + i) :=
  split3 f 256 1 257 513 rfl rfl

/-! ## The sidecar copy's linked bits -/

/-- The 768 linked slots `linkRange = (1, 768)` of a copy (`Q_x`, `Q_y`, `e`, least significant bit
first), as bits. -/
def linkedBits (input : Nat → Dsig.Curves.P256.K) : List Bool :=
  (List.range 768).map fun i => decide ((input (Dsig.Sidecar.P256.circuit.linkRange.1 + i)).val = 1)

theorem bits_of_holds {input : Nat → Dsig.Curves.P256.K} (h : Dsig.Sidecar.P256.circuit.Holds input)
    (b : Nat) (hb : 1 ≤ b) (hb' : b + 256 ≤ 769) : Bits input (slots b 256) := by
  have hp := Dsig.Sidecar.P256.pubBits_bits h
  rw [Dsig.Sidecar.P256.pubBits_eq] at hp
  refine Bits.mono hp fun x hx => ?_
  rw [mem_slots_iff] at hx
  simp only [List.mem_map, List.mem_range]
  exact ⟨x - 1, by omega, by omega⟩

theorem lowBits_bitsVal {input : Nat → Dsig.Curves.P256.K} (b : Nat) (hbits : Bits input (slots b 256)) :
    lowBits (bitsVal input (slots b 256)) 256 =
      (List.range 256).map fun i => decide ((input (b + i)).val = 1) := by
  simp only [lowBits]
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  rw [bitsVal_testBit hbits i (by simp [slots]; omega), slots_getD b 256 i hi]

/-- **The copy's integers, encoded as 32-byte big-endian strings, have the copy's linked bits as
their interface bits.** -/
theorem interfaceBits_eq_linkedBits {input : Nat → Dsig.Curves.P256.K}
    (h : Dsig.Sidecar.P256.circuit.Holds input) :
    interfaceBits (be32 (bitsVal input qxSlots)) (be32 (bitsVal input qySlots)) (be32 (bitsVal input eSlots)) =
      linkedBits input := by
  have hx := bits_of_holds h 1 (by decide) (by decide)
  have hy := bits_of_holds h 257 (by decide) (by decide)
  have he := bits_of_holds h 513 (by decide) (by decide)
  have hl : ∀ b, (slots b 256).length = 256 := fun b => by simp [slots]
  have lx := bitsVal_lt hx
  have ly := bitsVal_lt hy
  have le := bitsVal_lt he
  rw [hl] at lx ly le
  unfold interfaceBits qxSlots qySlots eSlots
  rw [beBytesToLsbBits_eq_lowBits, beBytesToLsbBits_eq_lowBits, beBytesToLsbBits_eq_lowBits]
  simp only [length_be32]
  rw [beNat_be32 lx, beNat_be32 ly, beNat_be32 le, show (8 * 32 : Nat) = 256 from rfl,
    lowBits_bitsVal 1 hx, lowBits_bitsVal 257 hy, lowBits_bitsVal 513 he]
  unfold linkedBits
  rw [Dsig.Sidecar.P256.linkRange_eq]
  exact split768 fun j => decide ((input j).val = 1)

/-! ## The prime half from the sidecar -/

/-- **A sidecar copy gives the prime half.** If the circuit holds on `input` and the group-law step
holds, then any 32-byte `(qx, qy, e)` whose interface bits are the copy's linked bits, with the
copy's `r` (slots `769 .. 1024`) and `s` (`1025 .. 1280`), satisfies `PrimeHalfHolds`:
`ecdsaP256Verify (beNat qx, beNat qy) (beNat e) r s = true`. -/
theorem primeHalf_of_sidecar (hG : Dsig.Curves.P256.GroupLaw) {input : Nat → Dsig.Curves.P256.K}
    (h : Dsig.Sidecar.P256.circuit.Holds input) (qx qy e : List UInt8)
    (hqx : qx.length = 32) (hqy : qy.length = 32) (he : e.length = 32)
    (hlink : interfaceBits qx qy e = linkedBits input) :
    PrimeHalfHolds qx qy e (bitsVal input Dsig.Sidecar.P256.rSlots)
      (bitsVal input Dsig.Sidecar.P256.sSlots) := by
  have hv := Dsig.Sidecar.P256.p256Sidecar_verify hG h
  rw [← interfaceBits_eq_linkedBits h] at hlink
  have hx := bits_of_holds h 1 (by decide) (by decide)
  have hy := bits_of_holds h 257 (by decide) (by decide)
  have hE := bits_of_holds h 513 (by decide) (by decide)
  have hl : ∀ b, (slots b 256).length = 256 := fun b => by simp [slots]
  have lx : bitsVal input qxSlots < 2 ^ 256 := by have h' := bitsVal_lt hx; rw [hl] at h'; exact h'
  have ly : bitsVal input qySlots < 2 ^ 256 := by have h' := bitsVal_lt hy; rw [hl] at h'; exact h'
  have lE : bitsVal input eSlots < 2 ^ 256 := by have h' := bitsVal_lt hE; rw [hl] at h'; exact h'
  obtain ⟨rfl, rfl, rfl⟩ := interfaceBits_inj qx qy e _ _ _ hqx hqy he
    (length_be32 _) (length_be32 _) (length_be32 _) hlink
  refine ⟨length_be32 _, length_be32 _, length_be32 _, ?_⟩
  rw [beNat_be32 lx, beNat_be32 ly, beNat_be32 lE]
  exact hv

/-! ## The passkey -/

/-- **Soundness of the passkey with its P-256 half on the sidecar.** The binary half holds on the
interface bytes `(qxVole, qyVole, eVole)`; the sidecar's P-256 circuit holds on a copy `input`; the
MAC blocks of the binary half's interface bits equal those of the copy's linked bits
(`linkRange = (1, 768)`); and the group-law step holds. Then the statement has a valid WebAuthn
assertion. The hypotheses' dischargers are listed in the module docstring. -/
theorem sidecar_passkey_sound (hG : Dsig.Curves.P256.GroupLaw)
    {Fmac : Type} (pack128 : (Nat → Bool) → Fmac)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (sh : Shape) (st : Statement) (base : Pancake.Word) (mem : List Pancake.Word)
    (resp : List Pancake.Word) (k : Nat) (wGlue wDfa : Nat → Bool)
    (qxVole qyVole eVole : List UInt8)
    (hbin : BinaryHalfHolds sh st base mem resp k wGlue wDfa qxVole qyVole eVole)
    {input : Nat → Dsig.Curves.P256.K} (hside : Dsig.Sidecar.P256.circuit.Holds input)
    (hlink : blocksOf768 pack128 (interfaceBits qxVole qyVole eVole) =
      blocksOf768 pack128 (linkedBits input)) :
    Relation st := by
  have hlen : (linkedBits input).length = 768 := by simp [linkedBits]
  have hbits : interfaceBits qxVole qyVole eVole = linkedBits input :=
    blocksOf768_inj pack128 hpack _ _
      (length_interfaceBits qxVole qyVole eVole hbin.hqxLen hbin.hqyLen hbin.heLen) hlen hlink
  exact zk_passkey_sound pack128 hpack sh st base mem resp k wGlue wDfa
    qxVole qyVole eVole qxVole qyVole eVole _ _ hbin
    (primeHalf_of_sidecar hG hside qxVole qyVole eVole hbin.hqxLen hbin.hqyLen hbin.heLen hbits) rfl

open Classical in
/-- **Round-by-round soundness of the passkey with its P-256 half on the sidecar.**
`zk_passkey_rbr_sound` with the prime half read off a sidecar copy on which the circuit holds
(under the group-law step): for a statement with no valid assertion, (1) at most
`|keys| / 2^B` VOLE consistency keys are bad, and (2) either the binary half fails a constraint
(rounds 2 and 3 each accept on at most a `2^-B` fraction), or the binary half's interface bits
differ from the copy's linked bits and at most `|Fmac|^(macReps * 5)` of the
`|Fmac|^(macReps * 6)` MAC challenge tuples give equal MACs (`MacLink.mac_reps_sound`), with
masks fixed before the challenge. The hypotheses' dischargers are listed in the module docstring;
the sidecar proof system's own soundness error is not part of this statement. -/
theorem sidecar_passkey_rbr_sound (hG : Dsig.Curves.P256.GroupLaw)
    {Fmac : Type} [Lean.Grind.Field Fmac] [Lean.Grind.IsCharP Fmac 2] [DecidableEq Fmac]
    (zp : ZkPasskeyParams) (hzp : zp.ok = true)
    (univMac : List Fmac) (hndMac : univMac.Nodup)
    (hcardMac : univMac.length = 2 ^ zp.macFieldBits)
    (pack128 : (Nat → Bool) → Fmac)
    (hpack : ∀ f g : Nat → Bool, pack128 f = pack128 g → ∀ k < 128, f k = g k)
    (st : Statement) (hno : ¬ Relation st)
    (C : XorAnd.Circuit) (hord : Ordered C.inputs C.rows) (claims : List (Lin × Bool))
    (q0 : BinExt320 → Nat → BinExt320) (v0 : Nat → BinExt320) (w0 : Nat → Bool)
    (qstar : BinExt320 → BinExt320) (vstar ustar : BinExt320)
    (hcorr : ∀ Δ j, j ∉ derivedOuts C.rows → Corr (q0 Δ) v0 w0 Δ j)
    (hstar : ∀ Δ, qstar Δ = vstar + ustar * Δ)
    (sh : Shape) (base : Pancake.Word) (mem : List Pancake.Word) (resp : List Pancake.Word) (k : Nat)
    (wGlue wDfa : Nat → Bool) (qxVole qyVole eVole : List UInt8)
    (hbinExtract : Sat C (bits C.rows w0) → (∀ cl ∈ claims, cl.1.val (bits C.rows w0) = cl.2) →
      BinaryHalfHolds sh st base mem resp k wGlue wDfa qxVole qyVole eVole)
    {input : Nat → Dsig.Curves.P256.K} (hside : Dsig.Sidecar.P256.circuit.Holds input)
    (bsVole bsFp : List Fmac) (hbV : bsVole.length = zp.macReps) (hbF : bsFp.length = zp.macReps) :
    (∀ (blocks : Nat) (S : List (BinExt320 × (Nat → BinExt320))),
      S.length ≤ 2 ^ zp.vole.nΔ →
      (∀ a ∈ S, ∀ i, 320 * (blocks + zp.vole.r) ≤ i → a.2 i = 0) →
      ((voleHashKeys blocks zp.vole.r).filter fun α =>
        decide (Bad (voleHashExt blocks zp.vole.r α) S)).length * 2 ^ zp.vole.B ≤
        (voleHashKeys blocks zp.vole.r).length) ∧
    ((∃ j,
        (∀ χ : Nat → BinExt320,
          (BinExt320.elems.filter fun x =>
            decide (bsum (upd χ j x) (fun c => bit (c.defect (bits C.rows w0))) 0
              (constraints C claims) = 0)).length * 2 ^ zp.vole.B ≤ BinExt320.elems.length) ∧
        (∀ (χ : Nat → BinExt320) (at' bt : BinExt320),
          bsum χ (fun c => bit (c.defect (bits C.rows w0))) 0 (constraints C claims) ≠ 0 →
          ((List.range (2 ^ (zp.vole.nΔ + zp.vole.w))).filter fun c => grindOk zp.vole c &&
            decide (Accepts (keys (embBinExt320 c) C.rows (q0 (embBinExt320 c)))
              (qstar (embBinExt320 c)) (embBinExt320 c) χ (constraints C claims) at' bt)).length *
            2 ^ zp.vole.B ≤ 2 ^ (zp.vole.nΔ + zp.vole.w))) ∨
     (((prodN (prodN univMac MacLink.BLOCKS) zp.macReps).filter fun A =>
        decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
          macTuple A (blocksOf768 pack128 (linkedBits input)) bsFp)).length ≤
        univMac.length ^ (zp.macReps * 5) ∧
      ((prodN (prodN univMac MacLink.BLOCKS) zp.macReps).filter fun A =>
        decide (macTuple A (blocksOf768 pack128 (interfaceBits qxVole qyVole eVole)) bsVole =
          macTuple A (blocksOf768 pack128 (linkedBits input)) bsFp)).length *
        2 ^ zp.vole.B ≤ (prodN (prodN univMac MacLink.BLOCKS) zp.macReps).length)) := by
  have hfp := primeHalf_of_sidecar hG hside _ _ _ (length_be32 _) (length_be32 _) (length_be32 _)
    (interfaceBits_eq_linkedBits hside)
  have hr := zk_passkey_rbr_sound zp hzp univMac hndMac hcardMac pack128 hpack st hno C hord claims
    q0 v0 w0 qstar vstar ustar hcorr hstar sh base mem resp k wGlue wDfa qxVole qyVole eVole
    _ _ _ _ _ hbinExtract hfp bsVole bsFp hbV hbF
  rw [interfaceBits_eq_linkedBits hside] at hr
  exact hr

#assert_std_axioms primeHalf_of_sidecar

#assert_std_axioms sidecar_passkey_sound

#assert_std_axioms sidecar_passkey_rbr_sound

end PanZk.Passkey.SidecarPasskeySound

import Dsig.Sidecar.Bls.Steps
import Dsig.Sidecar.Bls.Sig

/-!
# `Dsig.Sidecar.Bls.PairingCircuit` — the pairing check of BLS verification as one circuit over `F_p`

One circuit over BLS12-381's base field `p`, proved once per aggregate: given the hash point
`H = hashToG2 msg dst`, the aggregate key `apk` and the signature point `S`, it establishes a
residue witness for `millerLoop apk H * millerLoop (-g1) S` (`core_sound`), i.e. the final
exponentiation of the Miller-loop product is `1` (`Dsig.Bls12381.residue_sound`).

Every check is a quadratic residual over committed slots (`Dsig.Sidecar.Expr.zeroGadget`, one
gadget per residual), so the compiled circuit is one layer of zero checks over the input (12,562 checks over 12,553 slots).

## Input slots

| slots | contents |
|---|---|
| `0` | the one |
| `1 .. 768` | the 96-byte signature as a 768-bit big-endian integer, bit `t` at `1 + t` |
| `769 .. 2292` | `H`: `x.c0, x.c1, y.c0, y.c1`, 381 bits each, least significant first |
| `2293 .. 3054` | `apk`: `x, y`, 381 bits each |
| `3055 .. 3058` | `H` as field elements (packed from its bits) |
| `3059, 3060` | `apk` as field elements |
| `3061 .. 3064` | `S` (affine, `x.c0, x.c1, y.c0, y.c1`) |
| `millerBase ..` | step `t < 63` of the two Miller loops: 60 slots, and 48 more when bit `t` of `lowBits xAbs` is set (`MStep`) |
| `resBase ..` | `c` (12), `c'` (12), `W` (6), then per step 12 slots and 12 more at a set bit (`PStep`) |

The verifier computes `H` natively from the message (RFC 9380 hash to curve) and supplies its
bits; `apk` is the value the key proof's chain pin ends at (`Dsig.Sidecar.Bls.Key`); the
signature's bits are the signature. Public bits: slots `1 .. 3054`.

## Checks

* every public bit is a bit; `H`'s and `apk`'s field slots are their bits packed;
* step `t` of the Miller loops (`MStep.res`): both loops' doubling of `T_A`, `T_B` with witnessed
  slopes and inverse witnesses, at a set bit both additions of the base points, and the
  accumulator `F_(t+1) = F_t² ℓ_A ℓ_B (ℓ'_A ℓ'_B)` through committed intermediate products;
  `T_A(0) = H`, `T_B(0) = S`, `F_0 = 1`; loop `A` at `P = apk`, loop `B` at `P = -g1`;
* `c c' = 1`, the square-and-multiply chain `d_63 = c ^ |x|` (`PStep.res`), and
  `conj(F_63) · ι W = frob(c) · d_63`.
-/

namespace Dsig.Sidecar.Bls.PairingCircuit

open Dsig.Bls12381 Dsig.Sidecar Dsig.Sidecar.Bls Lean.Grind

set_option autoImplicit false

/-! ## Layout -/

def slots (base n : Nat) : List Nat := (List.range n).map (base + ·)

def sigBits : List Nat := slots 1 768
/-- Coordinate `j` of `H` (`x.c0, x.c1, y.c0, y.c1`), 381 bits. -/
def hBits (j : Nat) : List Nat := slots (769 + 381 * j) 381
/-- Coordinate `j` of `apk` (`x, y`), 381 bits. -/
def apkBits (j : Nat) : List Nat := slots (2293 + 381 * j) 381
def hF : Nat := 3055
def apkX : Nat := 3059
def apkY : Nat := 3060
def sF : Nat := 3061
def millerBase : Nat := 3065

/-- The number of public bits. -/
def nPub : Nat := 3054

/-- The schedule of the Miller loop and of the `|x|`-power: `lowBits xAbs` (63 bits, 5 set).
Irreducible, so that unifying step handles never evaluates it. -/
@[irreducible] def sched : List Bool := lowBits xAbs

theorem sched_eq : sched = lowBits xAbs := by unfold sched; rfl

theorem sched_length : sched.length = 63 := by
  rw [sched_eq, lowBits_length, Nat.log2_eq_iff (by decide)]; decide

/-- Bit `t` of the schedule. -/
def bitAt (t : Nat) : Bool := sched.getD t false

/-- Set bits before step `t`. -/
def addsBefore (t : Nat) : Nat := (sched.take t).count true

/-- A loop's doubling or addition witness at slot `b`: slope, inverse, point, `u`, `v`. -/
def lwAt (b : Nat) : Lw := ⟨X2.slot b, X2.slot (b + 2), XPt.slot (b + 4), X2.slot (b + 8), X2.slot (b + 10)⟩

/-- The first slot of Miller step `t`. -/
def blk (t : Nat) : Nat := millerBase + 60 * t + 48 * addsBefore t

def hPt : XPt := XPt.slot hF
def sPt : XPt := XPt.slot sF

/-- `-g1 = (g1x, -g1y)`. -/
def g1x : Fp :=
  0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
def g1y : Fp :=
  0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1

theorem neg_g1 : Pt.neg g1 = .aff g1x (-g1y) := rfl

/-- Loop `A`'s point after step `t` (`t + 1` steps), and loop `B`'s, and the accumulator. -/
def outAAt (t : Nat) : XPt := if bitAt t then (lwAt (blk t + 60)).R else (lwAt (blk t)).R
def outBAt (t : Nat) : XPt := if bitAt t then (lwAt (blk t + 72)).R else (lwAt (blk t + 12)).R
def outFAt (t : Nat) : X12 := if bitAt t then X12.slot (blk t + 96) else X12.slot (blk t + 48)

def taAt : Nat → XPt
  | 0 => hPt
  | t + 1 => outAAt t
def tbAt : Nat → XPt
  | 0 => sPt
  | t + 1 => outBAt t
def fAt : Nat → X12
  | 0 => X12.one
  | t + 1 => outFAt t

/-- Miller step `t`. -/
def stepAt (t : Nat) : MStep where
  QA := hPt
  QB := sPt
  xA := .var apkX
  yA := .var apkY
  xB := lit g1x
  yB := lit (-g1y)
  TA := taAt t
  TB := tbAt t
  F := fAt t
  dA := lwAt (blk t)
  dB := lwAt (blk t + 12)
  Sq := X12.slot (blk t + 24)
  G := X12.slot (blk t + 36)
  Fm := X12.slot (blk t + 48)
  bit := bitAt t
  aA := lwAt (blk t + 60)
  aB := lwAt (blk t + 72)
  G2 := X12.slot (blk t + 84)
  F2 := X12.slot (blk t + 96)

theorem stepAt_outA (t : Nat) : (stepAt t).outA = taAt (t + 1) := rfl
theorem stepAt_outB (t : Nat) : (stepAt t).outB = tbAt (t + 1) := rfl
theorem stepAt_outF (t : Nat) : (stepAt t).outF = fAt (t + 1) := rfl

/-- The residue part. -/
def resBase : Nat := blk 63
def cX : X12 := X12.slot resBase
def cX' : X12 := X12.slot (resBase + 12)
def wX : X6 := X6.slot (resBase + 24)
def pb (t : Nat) : Nat := resBase + 30 + 12 * t + 12 * addsBefore t

def dAt : Nat → X12
  | 0 => cX
  | t + 1 => if bitAt t then X12.slot (pb t + 12) else X12.slot (pb t)

def pstepAt (t : Nat) : PStep := ⟨cX, dAt t, X12.slot (pb t), bitAt t, X12.slot (pb t + 12)⟩

theorem pstepAt_out (t : Nat) : (pstepAt t).out = dAt (t + 1) := rfl

/-- The signature's decoding and subgroup check (`Dsig.Sidecar.Bls.Sig`): the 768 public
signature bits, `S` at `sF`, and its private slots from `pb 63`. -/
def sigL : Sig.Layout := ⟨sigBits, sF, pb 63⟩

/-- One past the last slot. -/
def inSize : Nat := pb 63 + Sig.size

#guard blk 63 == 7085
#guard pb 63 == 7931
#guard inSize == 12553

/-! ## Gadgets -/

abbrev G := Gadget p

def pubSlots : List Nat := slots 1 nPub

def residuals : List Ex :=
  (List.range 63).flatMap (fun t => (stepAt t).res) ++
  (List.range 63).flatMap (fun t => (pstepAt t).res) ++
  eq12 (cX * cX') X12.one ++
  eq12 (X12.conj (fAt 63) * X12.ofX6 wX) (X12.frob cX * dAt 63)

def packs : List G :=
  (List.range 4).map (fun j => pack (hBits j) (hF + j)) ++ [pack (apkBits 0) apkX, pack (apkBits 1) apkY]

def gadgets : List G :=
  pubSlots.map Gadget.bool ++ packs ++ residuals.map (fun e => zeroGadget [e]) ++ sigL.gadgets

/-- **The pairing circuit.** -/
def circuit : QCircuit p := compile (fun _ _ => 0) gadgets inSize (0, 0) pubSlots

/-! ## Soundness -/

section Sound

variable {input : Nat → Fp}

/-- `H`, `apk` and `S` as the circuit holds them. -/
def hOf (input : Nat → Fp) : Pt Fp2 := hPt.ev input
def apkOf (input : Nat → Fp) : Pt Fp := .aff (input apkX) (input apkY)
def sOf (input : Nat → Fp) : Pt Fp2 := sPt.ev input

theorem conj_mul12 (a b : Fp12) : Quad.conj (a * b) = Quad.conj a * Quad.conj b := by
  apply Quad.ext <;> simp <;> grind

theorem gadgets_sem (h : circuit.Holds input) : ∀ g ∈ gadgets, g.Sem (fun _ _ => 0) input :=
  compile_sound _ gadgets inSize _ _ input h

theorem vanish_residuals (h : circuit.Holds input) : Vanish input residuals := by
  intro e he
  have := gadgets_sem h (zeroGadget [e]) (by
    simp only [gadgets, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨e, he, rfl⟩))
  exact zeroGadget_sound this e (List.mem_singleton_self _)

theorem vanish_sub {es : List Ex} (h : Vanish input residuals) (hs : ∀ e ∈ es, e ∈ residuals) :
    Vanish input es := fun e he => h e (hs e he)

/-- The inverse law of `Fp2`. -/
theorem fp2Inv : ∀ a : Fp2, a ≠ 0 → a * Fp2.inv a = 1 := fun _ h => Fp2.mul_inv h

theorem vanish_step (h : circuit.Holds input) {t : Nat} (ht : t < 63) : Vanish input (stepAt t).res :=
  vanish_sub (vanish_residuals h) fun e he => by
    simp only [residuals, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inl (Or.inl ⟨t, ht, he⟩))

theorem stepA (h : circuit.Holds input) {t : Nat}
    (ht : t < 63) (f : Fp12) :
    mstep (hOf input) (input apkX) (input apkY) (bitAt t) ((taAt t).ev input, f) =
      ((taAt (t + 1)).ev input, f * f * (stepAt t).LA input) :=
  (MStep.sound fp2Inv (vanish_step h ht)).1 f

theorem stepAt_F (t : Nat) : (stepAt t).F = fAt t := rfl

theorem stepB (h : circuit.Holds input) {t : Nat}
    (ht : t < 63) (f : Fp12) :
    mstep (sOf input) g1x (-g1y) (bitAt t) ((tbAt t).ev input, f) =
      ((tbAt (t + 1)).ev input, f * f * (stepAt t).LB input) := by
  have := (MStep.sound fp2Inv (vanish_step h ht)).2.1 f
  have e1 : Ex.ev input (stepAt t).xB = g1x := ev_lit input g1x
  have e2 : Ex.ev input (stepAt t).yB = -g1y := ev_lit input (-g1y)
  rw [e1, e2] at this
  exact this

theorem stepF (h : circuit.Holds input) {t : Nat}
    (ht : t < 63) :
    X12.ev input (fAt (t + 1)) =
      X12.ev input (fAt t) * X12.ev input (fAt t) * (stepAt t).LA input * (stepAt t).LB input := by
  have e := (MStep.sound fp2Inv (vanish_step h ht)).2.2
  rw [stepAt_outF, stepAt_F] at e
  exact e

theorem vanish_pstep (h : circuit.Holds input) {t : Nat} (ht : t < 63) : Vanish input (pstepAt t).res :=
  vanish_sub (vanish_residuals h) fun e he => by
    simp only [residuals, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨t, ht, he⟩))

theorem pstepAt_d (t : Nat) : (pstepAt t).d = dAt t := rfl
theorem pstepAt_c (t : Nat) : (pstepAt t).c = cX := rfl

/-- The chain of the residue check ends at `c ^ |x|`. -/
theorem chain_d (h : circuit.Holds input) : X12.ev input (dAt 63) = X12.ev input cX ^ xAbs := by
  have e := sqChain_eq (X12.ev input cX) (fun t => X12.ev input (dAt t)) sched 0
    (fun i hi => by
      rw [sched_length] at hi
      rw [Nat.zero_add]
      have := PStep.sound (vanish_pstep h hi)
      rw [pstepAt_out, pstepAt_d, pstepAt_c] at this
      exact this)
  simp only [Nat.zero_add, sched_length] at e
  rw [e, sched_eq]
  exact pow_lowBits _ _ (by decide)

/-- **The two Miller loops.** On every input on which the circuit holds, the product of the
specification's Miller loops at `(apk, H)` and `(-g1, S)` is the conjugate of the committed
accumulator after the last step. -/
theorem miller_sound (h : circuit.Holds input) :
    millerLoop (apkOf input) (hOf input) * millerLoop (Pt.neg g1) (sOf input) =
      Quad.conj (X12.ev input (fAt 63)) := by
  have hlen := sched_length
  have key := fold_mstep2 (QA := hOf input) (QB := sOf input) (xA := input apkX) (yA := input apkY)
    (xB := g1x) (yB := -g1y) (fun t => (taAt t).ev input) (fun t => (tbAt t).ev input)
    (fun t => X12.ev input (fAt t)) (fun t => (stepAt t).LA input) (fun t => (stepAt t).LB input)
    sched 0 1 1
    (fun i hi f => by rw [hlen] at hi; rw [Nat.zero_add]; exact stepA h hi f)
    (fun i hi f => by rw [hlen] at hi; rw [Nat.zero_add]; exact stepB h hi f)
    (fun i hi => by rw [hlen] at hi; rw [Nat.zero_add]; exact stepF h hi)
    (by show X12.ev input X12.one = 1 * 1; rw [X12.ev_one]; grind)
  simp only [Nat.zero_add, hlen] at key
  obtain ⟨_, _, hF⟩ := key
  have hF' : X12.ev input (fAt 63) =
      (sched.foldl (fun s b => mstep (hOf input) (input apkX) (input apkY) b s) (hOf input, 1)).2 *
      (sched.foldl (fun s b => mstep (sOf input) g1x (-g1y) b s) (sOf input, 1)).2 := hF
  rw [apkOf, neg_g1, millerLoop_eq, millerLoop_eq, ← conj_mul12, hF', sched_eq]

theorem vanish_c (h : circuit.Holds input) : Vanish input (eq12 (cX * cX') X12.one) :=
  vanish_sub (vanish_residuals h) fun e he => by
    simp only [residuals, List.mem_append]; exact Or.inl (Or.inr he)

theorem vanish_fin (h : circuit.Holds input) :
    Vanish input (eq12 (X12.conj (fAt 63) * X12.ofX6 wX) (X12.frob cX * dAt 63)) :=
  vanish_sub (vanish_residuals h) fun e he => by
    simp only [residuals, List.mem_append]; exact Or.inr he

/-- **The pairing core.** On every input on which the circuit holds, the Miller-loop product of
the committed `apk`, `H` and `S` has a residue witness (the committed `c`, `c'`, `W`): its final
exponentiation is `1` (`Dsig.Bls12381.residue_sound`). -/
theorem core_sound (h : circuit.Holds input) :
    ResidueWitness (millerLoop (apkOf input) (hOf input) * millerLoop (Pt.neg g1) (sOf input))
      (X12.ev input cX) (X12.ev input cX') (X6.ev input wX) := by
  rw [miller_sound h]
  have ec := eq12_sound (vanish_c h)
  simp only [X12.ev_mul, X12.ev_one] at ec
  have ef := eq12_sound (vanish_fin h)
  simp only [X12.ev_mul, X12.ev_conj, X12.ev_ofX6, X12.ev_frob] at ef
  exact residue_of ec (chain_d h) ef

/-- `H`'s and `apk`'s field slots are their public bits, packed. -/
theorem packs_sound (h : circuit.Holds input) :
    (∀ j, j < 4 → input (hF + j) = Fin.ofNat p (bitsVal input (hBits j))) ∧
      input apkX = Fin.ofNat p (bitsVal input (apkBits 0)) ∧
      input apkY = Fin.ofNat p (bitsVal input (apkBits 1)) := by
  have hp : ∀ g ∈ packs, g.Sem (fun _ _ => 0) input := fun g hg =>
    gadgets_sem h g (by simp only [gadgets, List.mem_append]; exact Or.inl (Or.inl (Or.inr hg)))
  refine ⟨fun j hj => pack_sound (hp _ (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))),
    pack_sound (hp _ (by simp [packs])), pack_sound (hp _ (by simp [packs]))⟩

/-- **The public slots are bits** whenever the circuit holds. -/
theorem pubBits_bits (h : circuit.Holds input) : Bits input circuit.pubBits := by
  intro s hs
  have hp : circuit.pubBits = pubSlots := by unfold circuit; exact compile_pubBits ..
  rw [hp] at hs
  have := gadgets_sem h (Gadget.bool s) (by
    simp only [gadgets, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inl ⟨s, hs, rfl⟩)))
  have hb := Dsig.Sidecar.Prime.fin_idem p_prime this
  rcases hb with e | e <;> rw [e]
  · simp
  · decide

theorem mem_sig {g : G} (hg : g ∈ sigL.gadgets) : g ∈ gadgets := by
  unfold gadgets; exact List.mem_append_right _ hg

/-- The signature's bytes, as the public bits hold them. -/
def sigBytes (input : Nat → Fp) : List UInt8 := Dsig.Sha256.beBytes 96 (bitsVal input sigBits)

theorem sigBits_sub : ∀ s ∈ sigBits, s ∈ pubSlots := by
  intro s hs
  simp only [sigBits, pubSlots, slots, nPub, List.mem_map, List.mem_range] at hs ⊢
  obtain ⟨t, ht, rfl⟩ := hs
  exact ⟨t, by omega, rfl⟩

/-- **The signature part.** On every input on which the circuit holds, the signature bytes meet
every hypothesis of `Dsig.Bls12381.decodeG2_eq` with the committed `S`, and `S ∈ G2`. -/
theorem sig_sound (h : circuit.Holds input) :
    (sigBytes input).length = 96 ∧
      (Dsig.Sha256.beNat (sigBytes input)).testBit 767 = true ∧
      (Dsig.Sha256.beNat (sigBytes input)).testBit 766 = false ∧
      Dsig.Sha256.beNat (sigBytes input) / 2 ^ 384 % 2 ^ 381 = (X2.ev input sPt.x).c1.val ∧
      Dsig.Sha256.beNat (sigBytes input) % 2 ^ 384 = (X2.ev input sPt.x).c0.val ∧
      X2.ev input sPt.y * X2.ev input sPt.y = X2.ev input sPt.x * X2.ev input sPt.x * X2.ev input sPt.x + b2 ∧
      Fp2.lexLarge (X2.ev input sPt.y) = (Dsig.Sha256.beNat (sigBytes input)).testBit 765 ∧
      InG2 (sOf input) := by
  have hb : Bits input sigBits := fun s hs => by
    have := pubBits_bits h s (by
      have hp : circuit.pubBits = pubSlots := by unfold circuit; exact compile_pubBits ..
      rw [hp]; exact sigBits_sub s hs)
    exact this
  have eb : sigL.sigBits = sigBits := by simp only [sigL]
  have ep : sigL.sPt = sPt := by simp only [sigL, Sig.Layout.sPt, sPt]
  have es : Sig.sOf sigL input = sOf input := by simp only [Sig.sOf, ep, sOf]
  have hl : sigL.sigBits.length = 768 := by rw [eb]; simp only [sigBits, slots, List.length_map, List.length_range]
  have f := Sig.sig_facts (L := sigL) hl (fun g hg => gadgets_sem h g (mem_sig hg)) h.1 (by rw [eb]; exact hb)
  rw [eb, ep, es] at f
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := f
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a6, a8⟩

end Sound

/-! ## The artifact -/

/-- The bytes the prover loads (`dsig-v2/crates/dsig-circle-p256/circuits/bls_pairing.qcir`). -/
def artifact : ByteArray := encode circuit

#guard circuit.layers.map (fun l => (l.wires.length, l.checks.length)) == [(1, 12562)]
#guard circuit.lgStride 0 == 14
#guard decide circuit.WF
#guard artifact.size == 5104516
#guard fnv1a64 artifact == 10368908373564192796

end Dsig.Sidecar.Bls.PairingCircuit

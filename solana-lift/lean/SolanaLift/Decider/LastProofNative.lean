-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Decider.WiredSound
import SolanaLift.Decider.WiredRows
import Dsig.BinField.K192Field
import Dsig.LastProof.Gate
import Dsig.LastProof.K192Row
import Dsig.LastProof.KeccakRow

/-!
# LastProof word, bit and arithmetic gadgets in the sparse decider

A site describes the physical selectors and the copy orbits of its inputs.
The conclusions below start at `wiredSatisfied`. A layout certificate must
locate the sites of the lowering and identify its memory reads. These local
theorems do not certify a Rust file parser or extract a witness from a receipt.

The second half compiles Lean's `SolanaLift.Decider.Wired.Rows` tables into
`WiredCircuit`, proves orbit reachability (`Linked`), row selectors (`Layout`),
completeness of `wiredSatisfied`, and constructs `Linear`, `XorSite`, `Pack`,
`Triple`, `Arithmetic`, `Lowered`, `Parity`, `Rotated`, `RoundBit`, and
`Permutes` from `Layout` rows matching the emitted `Rows.nativeBlocks`.
-/

namespace SolanaLift.Decider.Wired.Native

set_option autoImplicit false
open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing
open Dsig.LastProof (Gate RowHolds memValue chiB)
open SolanaLift.Asm (phi phiTo phi_xor additive_eq ofNat_xor)

variable {cfg : WiredConfig} {C : WiredCircuit cfg} {frame : List UInt8} {V : List K192}

/-- The physical read at p is in the copy cycle of a wire holding x. -/
def Read (C : WiredCircuit cfg) (V : List K192) (p : Nat) (x : K192) : Prop :=
  ∃ w t, w < cfg.numRows ∧ iterNat C.sigma t w = p ∧ V.getD w zero = x

theorem Read.eq (sat : wiredSatisfied C frame V) {p : Nat} {x : K192}
    (h : Read C V p x) : V.getD p zero = x := by
  obtain ⟨w, t, hw, rfl, hx⟩ := h
  have hn : cfg.numRows ≤ cfg.numCells := Nat.pow_le_pow_right (by decide) (Nat.le_add_right cfg.k 2)
  exact (wiredCopy_orbit_eq C V sat.2.2.2.2 t w (Nat.lt_of_lt_of_le hw hn)).2.trans hx

/-- A physical row. The last argument is the selected result (zero for an assertion). -/
def Site (C : WiredCircuit cfg) (V : List K192) (a b c k s qa qc out : K192) : Prop :=
  ∃ r, r < cfg.numRows ∧
    Read C V (cfg.numRows + r) a ∧ Read C V (2 * cfg.numRows + r) b ∧ Read C V (3 * cfg.numRows + r) c ∧
    C.sGate.getD r zero = k ∧ C.sGate.getD (cfg.numRows + r) zero = s ∧
    C.sGate.getD (2 * cfg.numRows + r) zero = qa ∧ C.sGate.getD (3 * cfg.numRows + r) zero = qc ∧
    mul s (V.getD r zero) = out

theorem Site.eq (sat : wiredSatisfied C frame V) {a b c k s qa qc out : K192}
    (h : Site C V a b c k s qa qc out) :
    out = add (mul a b) (add (mul qa a) (add (mul qc c) k)) := by
  obtain ⟨r, hr, ha, hb, hc, hk, hs, hqa, hqc, ho⟩ := h
  have gate := sat.2.2.2.1 r hr
  unfold wiredGateDefect at gate
  dsimp only at gate
  rw [ha.eq sat, hb.eq sat, hc.eq sat, hk, hs, hqa, hqc, ho, add_comm out k,
    ← add_assoc _ k out, ← add_assoc _ _ out, ← add_assoc _ _ out, ← k192_sub_eq_add] at gate
  exact (eq_of_sub_eq_zero gate).symm

def bit (b : Bool) : K192 := if b then one else zero
def liftWord (x : GF2_64) : K192 := K192.mk3 x zero zero

def BooleanSite (C : WiredCircuit cfg) (V : List K192) (b : K192) : Prop :=
  Site C V b b zero zero zero one zero zero

theorem boolean_sound (sat : wiredSatisfied C frame V) {b : K192} (h : BooleanSite C V b) :
    b = zero ∨ b = one := by
  have hb := (Site.eq sat h).symm
  rw [one_mul, zero_mul, add_zero, add_zero] at hb
  have fact : mul b (add b one) = zero := by rw [left_distrib, mul_one, hb]
  exact (LawfulIntegralDomain.mul_eq_zero _ _ fact).imp_right fun h1 =>
    eq_of_sub_eq_zero (by rw [k192_sub_eq_add]; exact h1)

#tooth non_boolean_rejected :
    ∀ (b : K192), BooleanSite C V b → b ≠ zero → b ≠ one → ¬ wiredSatisfied C frame V := by
  intro b h hz ho sat
  exact (boolean_sound sat h).elim hz ho

def Linear (C : WiredCircuit cfg) (V : List K192) (a c qa qc k out : K192) : Prop :=
  Site C V a zero c k one qa qc out

theorem Linear.eq (sat : wiredSatisfied C frame V) {a c qa qc k out : K192}
    (h : Linear C V a c qa qc k out) :
    out = add (mul qa a) (add (mul qc c) k) := by
  simpa only [mul_zero, zero_add] using Site.eq sat h

/-- The 63 additions in Emit::pack. Index zero reuses the bit wire. -/
def Pack (C : WiredCircuit cfg) (V : List K192) (f : UInt64 → GF2_64) (x : UInt64) :
    Nat → K192 → Prop
  | 0, out => out = zero
  | 1, out => out = bit (x.toBitVec.getLsbD 0)
  | i + 2, out => ∃ prev, Pack C V f x (i + 1) prev ∧
      Linear C V prev (bit (x.toBitVec.getLsbD (i + 1))) one
        (liftWord (f (1 <<< UInt64.ofNat (i + 1)))) zero out

theorem pack_prefix (sat : wiredSatisfied C frame V) (f : UInt64 → GF2_64) (h1 : f 1 = one)
    (x : UInt64) : ∀ n out, Pack C V f x n out →
    out = liftWord (phiTo (fun i => f (1 <<< UInt64.ofNat i)) x n)
  | 0, _, h => h
  | 1, _, h => by
    rw [show _ = bit (x.toBitVec.getLsbD 0) from h, phiTo, phiTo, show (1 : UInt64) <<< UInt64.ofNat 0 = 1 by rfl, h1]
    cases x.toBitVec.getLsbD 0 <;> simp [bit, liftWord] <;> rfl
  | i + 2, out, h => by
    obtain ⟨prev, hp, hl⟩ := h
    rw [hl.eq sat, one_mul, add_zero, pack_prefix sat f h1 x (i + 1) prev hp]
    conv => rhs; arg 1; rw [phiTo]
    cases x.toBitVec.getLsbD (i + 1) <;> simp only [bit, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, add_zero]
    · rw [show ∀ a : GF2_64, a + 0 = a from add_zero]
    · rw [liftWord, liftWord, Dsig.LastProof.mk3_add, add_zero]
      rfl

def poly (x : UInt64) : GF2_64 := GF2_64.ofNat x.toNat

/-- Two readings of the same bits, polynomial weights for the program and
raw tower weights for the public frame. -/
theorem pack_sound (sat : wiredSatisfied C frame V) {x : UInt64} {a b : K192}
    (ha : Pack C V poly x 64 a) (hb : Pack C V phi x 64 b) :
    a = liftWord (poly x) ∧ b = towerWordElem x := by
  have h := pack_prefix sat poly rfl x 64 a ha
  have h' := pack_prefix sat phi (by decide +kernel) x 64 b hb
  rw [← additive_eq poly ofNat_xor] at h
  rw [← additive_eq phi phi_xor] at h'
  refine ⟨h, ?_⟩
  rw [h', towerWordElem, SolanaLift.Asm.val3, SolanaLift.Asm.phi_zero]
  rfl

#tooth bad_polynomial_word_rejected :
    ∀ (x : UInt64) (out : K192), Pack C V poly x 64 out →
      out ≠ K192.mk3 (GF2_64.ofNat x.toNat) zero zero → ¬ wiredSatisfied C frame V := by
  intro x out h bad sat
  have e := pack_prefix sat poly rfl x 64 out h
  rw [← additive_eq poly ofNat_xor] at e
  exact bad e

def Chi (C : WiredCircuit cfg) (V : List K192) (x y z rc : Bool) (out : K192) : Prop :=
  Site C V (bit z) (bit y) (bit x) (bit rc) one one one out

theorem chi_sound (sat : wiredSatisfied C frame V) {x y z rc : Bool} {out : K192}
    (h : Chi C V x y z rc out) : out = bit (chiB x y z ^^ rc) := by
  rw [Site.eq sat h]
  cases x <;> cases y <;> cases z <;> cases rc <;>
    simp [chiB, bit, mul_zero, mul_one, add_zero, zero_add, k192_add_self]

#tooth bad_chi_rejected :
    ∀ (x y z rc : Bool) (out : K192), Chi C V x y z rc out →
      out ≠ bit (chiB x y z ^^ rc) → ¬ wiredSatisfied C frame V := by
  intro x y z rc out h bad sat
  exact bad (chi_sound sat h)

/-- The result of one or two rows as selected by Emit::gate. A constant
zero factor permits a linear row. A missing addend permits a single FMA. -/
def Arithmetic (C : WiredCircuit cfg) (V : List K192) (a b c d k s out : K192) : Prop :=
  ((a = zero ∨ b = zero) ∧ Site C V c zero d k s one one out) ∨
  (d = zero ∧ Site C V a b c k s zero one out) ∨
  (c = zero ∧ Site C V a b d k s zero one out) ∨
  (∃ t, Linear C V c d one one zero t ∧ Site C V a b t k s zero one out)

theorem arithmetic_sound (sat : wiredSatisfied C frame V) {a b c d k s out : K192}
    (h : Arithmetic C V a b c d k s out) : out = add (mul a b) (add k (add c d)) := by
  rcases h with ⟨ha | hb, row⟩ | ⟨hd, row⟩ | ⟨hc, row⟩ | ⟨t, l, row⟩
  · rw [row.eq sat, ha, zero_mul, zero_add, mul_zero, zero_add, one_mul, one_mul, ← add_assoc, add_comm _ k]
  · rw [row.eq sat, hb, mul_zero, mul_zero, zero_add, zero_add, one_mul, one_mul, ← add_assoc, add_comm _ k]
  · rw [row.eq sat, hd, zero_mul, zero_add, one_mul, add_zero, add_comm c k]
  · rw [row.eq sat, hc, zero_mul, zero_add, one_mul, zero_add, add_comm d k]
  · rw [row.eq sat, l.eq sat, zero_mul, zero_add, one_mul, one_mul, add_zero, one_mul, add_comm (add c d) k]

def basis1 : K192 := K192.mk3 zero one zero
def basis2 : K192 := K192.mk3 zero zero one

def Triple (C : WiredCircuit cfg) (V : List K192) (a b c k : GF2_64) (out : K192) : Prop :=
  ∃ lo, Linear C V (liftWord a) (liftWord b) one basis1 (liftWord k) lo ∧
    Linear C V lo (liftWord c) one basis2 zero out

theorem triple_sound (sat : wiredSatisfied C frame V) {a b c k : GF2_64} {out : K192}
    (h : Triple C V a b c k out) : out = K192.mk3 (add k a) b c := by
  obtain ⟨lo, l, r⟩ := h
  rw [r.eq sat, l.eq sat, one_mul, one_mul, add_zero]
  simp only [basis1, basis2, liftWord, Dsig.LastProof.mk3_mul, Dsig.LastProof.mk3_add,
    zero_mul, mul_zero, one_mul, zero_add, add_zero, add_comm a k]

/-- A site certificate uses the source memory to name the values of the
read wires. It can only use the projected limbs on cp/cm. The product
is present for all three forms, including nonzero factors on a copy. -/
def Lowered (C : WiredCircuit cfg) (V : List K192) (W : Nat → GF2_64) (g : Gate) (r : Nat) : Prop :=
  let a := memValue W g.a0
  let b := memValue W g.a1
  let k := GF2_64.ofNat g.kappa
  let out := if g.sv then memValue W (32 * r) else zero
  if g.cp then
    ∃ t, Triple C V (W g.a1) (W g.a2) (W g.a3) k t ∧
      (((a = zero ∨ b = zero) ∧ g.sv = true ∧ out = t) ∨ Arithmetic C V a b t zero zero (bit g.sv) out)
  else if g.cm then
    Arithmetic C V a b (liftWord (W g.a2)) (liftWord (W g.a3)) (liftWord k) (bit g.sv) out
  else
    Arithmetic C V a b (memValue W g.a2) (memValue W g.a3) (liftWord k) (bit g.sv) out

theorem lowered_gate (sat : wiredSatisfied C frame V) {W : Nat → GF2_64} {g : Gate} {r : Nat}
    (h : Lowered C V W g r) : RowHolds W g r := by
  unfold Lowered at h
  dsimp only at h
  unfold RowHolds
  by_cases cp : g.cp = true
  · rw [ite_eq_left cp] at h ⊢
    obtain ⟨t, hpack, tail⟩ := h
    rw [← triple_sound sat hpack]
    rcases tail with ⟨ha | hb, _, he⟩ | htail
    · rw [ha, zero_mul, zero_add]; exact he
    · rw [hb, mul_zero, zero_add]; exact he
    · simpa only [zero_add, add_zero] using arithmetic_sound sat htail
  · rw [ite_eq_right cp] at h ⊢
    by_cases cm : g.cm = true
    · rw [ite_eq_left cm] at h ⊢
      simpa only [liftWord, Dsig.LastProof.mk3_add, add_zero] using arithmetic_sound sat h
    · rw [ite_eq_right cm] at h ⊢
      exact arithmetic_sound sat h

/-- Empty encoding used for the gaps between live rows. -/
def emptyGate : Gate := ⟨0, 0, 0, 0, 0, false, false, false⟩

/-- Skipping an empty gate is justified exactly by the zero-address invariant. -/
theorem empty_iff (W : Nat → GF2_64) (r : Nat) :
    RowHolds W emptyGate r ↔ memValue W 0 = zero := by
  change (zero = add (mul (memValue W 0) (memValue W 0))
    (add (zero : K192) (add (memValue W 0) (memValue W 0)))) ↔ _
  rw [k192_add_self, zero_add, add_zero, eq_comm, LawfulIntegralDomain.mul_eq_zero_iff, or_self]

theorem lowered_rows (sat : wiredSatisfied C frame V) {W : Nat → GF2_64} {g : Nat → Gate} {n : Nat}
    (hzero : memValue W 0 = zero)
    (h : ∀ r, r < n → g r ≠ emptyGate → Lowered C V W (g r) r) :
    ∀ r, r < n → RowHolds W (g r) r := by
  intro r hr
  by_cases he : g r = emptyGate
  · rw [he, empty_iff]; exact hzero
  · exact lowered_gate sat (h r hr he)

#tooth bad_k192_gate_rejected :
    ∀ (W : Nat → GF2_64) (g : Gate) (r : Nat),
    Lowered C V W g r → ¬ RowHolds W g r → ¬ wiredSatisfied C frame V := by
  intro W g r h bad sat
  exact bad (lowered_gate sat h)

#assert_std_axioms Read.eq Site.eq boolean_sound non_boolean_rejected Linear.eq
  pack_prefix pack_sound bad_polynomial_word_rejected chi_sound bad_chi_rejected
  arithmetic_sound triple_sound lowered_gate empty_iff lowered_rows bad_k192_gate_rejected

/-- A field equality constraint connects the raw packing to the public frame.
The same bits packed by X powers therefore give the polynomial-basis word. -/
theorem frame_word (sat : wiredSatisfied C frame V) {x : UInt64} {a b : K192}
    (ha : Pack C V poly x 64 a) (hb : Pack C V phi x 64 b) {i : Nat} (hi : i < 32)
    (bind : Site C V b zero (V.getD i zero) zero zero one one zero) :
    a = liftWord (poly (leWordAt frame (8 * i))) := by
  obtain ⟨pa, pb⟩ := pack_sound sat ha hb
  have he := (Site.eq sat bind).symm
  rw [mul_zero, zero_add, one_mul, one_mul, add_zero, ← k192_sub_eq_add] at he
  have h := eq_of_sub_eq_zero he
  rw [pb, sat.2.2.1 i hi, framePubTable, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some] at h
  rw [pa, (SolanaLift.Asm.val3_inj h).1]

open Dsig.Emit.MlDsa (kn parB dB thB eB piSrc rhoSrc roundB)
open Dsig.LastProof (chi1 chi2 roundB_chi)

def XorSite (C : WiredCircuit cfg) (V : List K192) (a b c : K192) : Prop :=
  Linear C V a b one one zero c

theorem xor_sound (sat : wiredSatisfied C frame V) {x y : Bool} {z : K192}
    (h : XorSite C V (bit x) (bit y) z) : z = bit (x ^^ y) := by
  rw [Linear.eq sat h, one_mul, one_mul, add_zero]
  cases x <;> cases y <;> simp [bit, zero_add, add_zero, k192_add_self]

/-- A column parity, from the four actual binary XORs. -/
def Parity (C : WiredCircuit cfg) (V : List K192) (f : Nat → Bool) (x u : Nat) (p : K192) : Prop :=
  let lane := fun l => bit (f (kn l u))
  ∃ a b c, XorSite C V (lane x) (lane (x + 5)) a ∧ XorSite C V a (lane (x + 10)) b ∧
    XorSite C V b (lane (x + 15)) c ∧ XorSite C V c (lane (x + 20)) p

theorem parity_sound (sat : wiredSatisfied C frame V) {f : Nat → Bool} {x u : Nat} {p : K192}
    (h : Parity C V f x u p) : p = bit (parB f x u) := by
  obtain ⟨a, b, c, ha, hb, hc, hp⟩ := h
  rw [xor_sound sat ha] at hb
  rw [xor_sound sat hb] at hc
  rw [xor_sound sat hc] at hp
  exact xor_sound sat hp

/-- Rotation and pi reindex the read sites. -/
def Rotated (C : WiredCircuit cfg) (V : List K192) (f : Nat → Bool) (l u : Nat) (out : K192) : Prop :=
  let s := piSrc l
  let j := rhoSrc s u
  ∃ p q d, Parity C V f ((s % 5 + 4) % 5) j p ∧
    Parity C V f ((s % 5 + 1) % 5) ((j + 63) % 64) q ∧
    XorSite C V p q d ∧ XorSite C V (bit (f (kn s j))) d out

theorem rotated_sound (sat : wiredSatisfied C frame V) {f : Nat → Bool} {l u : Nat} {out : K192}
    (h : Rotated C V f l u out) : out = bit (eB f l u) := by
  obtain ⟨p, q, d, hp, hq, hd, hout⟩ := h
  rw [parity_sound sat hp, parity_sound sat hq] at hd
  rw [xor_sound sat hd] at hout
  exact xor_sound sat hout

def RoundBit (C : WiredCircuit cfg) (V : List K192) (f : Nat → Bool) (rc : UInt64) (l u : Nat) (out : K192) : Prop :=
  ∃ x y z, Rotated C V f l u x ∧ Rotated C V f (chi1 l) u y ∧ Rotated C V f (chi2 l) u z ∧
    Site C V z y x (bit (decide (l = 0) && rc.toNat.testBit u)) one one one out

theorem round_sound (sat : wiredSatisfied C frame V) {f : Nat → Bool} {rc : UInt64} {l u : Nat} {out : K192}
    (hu : u < 64) (h : RoundBit C V f rc l u out) : out = bit (roundB f rc (kn l u)) := by
  obtain ⟨x, y, z, hx, hy, hz, chi⟩ := h
  rw [rotated_sound sat hx, rotated_sound sat hy, rotated_sound sat hz] at chi
  rw [kn, roundB_chi f rc l u hu]
  exact chi_sound sat chi

/-- Intermediate states need no extra bit-check rows. The next round's
Boolean input is forced by the preceding round. -/
def Permutes (C : WiredCircuit cfg) (V : List K192) (f : Nat → Bool) :
    Nat → (Nat → K192) → Prop
  | 0, g => ∀ i, i < 1600 → g i = bit (f i)
  | j + 1, g => ∃ prev, Permutes C V f j (fun i => bit (prev i)) ∧
      ∀ l u, l < 25 → u < 64 → RoundBit C V prev (Dsig.Emit.rc12.getD j 0) l u (g (kn l u))

theorem bit_injective {a b : Bool} (h : bit a = bit b) : a = b := by
  have h01 : (zero : K192) ≠ one := LawfulIntegralDomain.zero_ne_one
  cases a <;> cases b <;> first | rfl | exact absurd h h01 | exact absurd h h01.symm

theorem permutes_sound (sat : wiredSatisfied C frame V) {f : Nat → Bool} :
    ∀ n g, Permutes C V f n g → ∀ i, i < 1600 → g i = bit (Dsig.LastProof.stAfter f n i)
  | 0, _, h => h
  | j + 1, g, h => by
    obtain ⟨p, hp, hround⟩ := h
    have ih := permutes_sound sat j (fun i => bit (p i)) hp
    intro i hi
    have hr := round_sound sat (Nat.mod_lt i (by decide)) (hround (i / 64) (i % 64) (by omega) (Nat.mod_lt i (by decide)))
    rw [kn, Nat.div_add_mod] at hr
    rw [hr, Dsig.LastProof.stAfter, Dsig.Emit.roundB_congr (fun n hn => bit_injective (ih n hn)) _ _ hi]

theorem keccak_sound (sat : wiredSatisfied C frame V) {f : Nat → Bool} {g : Nat → K192} (h : Permutes C V f 12 g) :
    ∀ i, i < 1600 → g i = bit (Dsig.Emit.keccakP12Bits f i) := permutes_sound sat 12 g h

#assert_std_axioms frame_word xor_sound parity_sound rotated_sound round_sound permutes_sound keccak_sound

/-! ## Layout facts independent of the witness -/

/-- Check a builder read against the fixed permutation, independently of V. -/
def Linked (C : WiredCircuit cfg) (p w : Nat) : Prop :=
  w < cfg.numRows ∧ ∃ t, iterNat C.sigma t w = p

structure Layout (C : WiredCircuit cfg) (r a b c : Nat) (k s qa qc : K192) : Prop where
  row : r < cfg.numRows
  left : Linked C (cfg.numRows + r) a
  right : Linked C (2 * cfg.numRows + r) b
  third : Linked C (3 * cfg.numRows + r) c
  constant : C.sGate.getD r zero = k
  select : C.sGate.getD (cfg.numRows + r) zero = s
  linearA : C.sGate.getD (2 * cfg.numRows + r) zero = qa
  linearC : C.sGate.getD (3 * cfg.numRows + r) zero = qc

theorem Linked.read {p w : Nat} (h : Linked C p w) (v : List K192) : Read C v p (v.getD w zero) :=
  ⟨w, h.2.choose, h.1, h.2.choose_spec, rfl⟩

theorem Layout.site {r a b c : Nat} {k s qa qc : K192} (h : Layout C r a b c k s qa qc) (v : List K192) :
    Site C v (v.getD a zero) (v.getD b zero) (v.getD c zero) k s qa qc (mul s (v.getD r zero)) :=
  ⟨r, h.row, h.left.read v, h.right.read v, h.third.read v, h.constant, h.select, h.linearA, h.linearC, rfl⟩

/-- W[32] is pinned by the product on the first public row (all three
reads there are of W[32]). Its square must vanish. -/
theorem zero_wire (sat : wiredSatisfied C frame V) (h : Layout C 0 32 32 32 zero zero zero zero) :
    V.getD 32 zero = zero := by
  have e := (Site.eq sat (h.site V)).symm
  simp only [zero_mul, add_zero] at e
  exact (LawfulIntegralDomain.mul_eq_zero _ _ e).elim id id

/-- The compiler maps the source zero address to the builder zero wire. -/
theorem wired_rows (sat : wiredSatisfied C frame V) {W : Nat → GF2_64} {g : Nat → Gate} {n : Nat}
    (zeroLayout : Layout C 0 32 32 32 zero zero zero zero)
    (sourceZero : memValue W 0 = V.getD 32 zero)
    (sites : ∀ r, r < n → g r ≠ emptyGate → Lowered C V W (g r) r) :
    ∀ r, r < n → RowHolds W (g r) r :=
  lowered_rows sat (sourceZero.trans (zero_wire sat zeroLayout)) sites

#tooth fixed_boolean_row_rejected :
    ∀ (r w : Nat), Layout C 0 32 32 32 zero zero zero zero → Layout C r w w 32 zero zero one zero →
      ¬ ∃ v, wiredSatisfied C frame v ∧ v.getD w zero ≠ zero ∧ v.getD w zero ≠ one := by
  rintro r w h0 h ⟨v, sat, hz, ho⟩
  have site := h.site v
  rw [zero_wire sat h0, zero_mul] at site
  exact non_boolean_rejected _ site hz ho sat

/-- An actual emitted FMA/chi row, with its fixed selectors and read wires.
No agreement of the claimed output with a memory is a hypothesis. -/
theorem fixed_fma (sat : wiredSatisfied C frame V) {r a b c : Nat} {k qa qc : K192}
    (h : Layout C r a b c k one qa qc) :
    V.getD r zero = add (mul (V.getD a zero) (V.getD b zero))
      (add (mul qa (V.getD a zero)) (add (mul qc (V.getD c zero)) k)) := by
  simpa only [one_mul] using Site.eq sat (h.site V)

#tooth fixed_chi_row_rejected :
    ∀ (r x y z : Nat) (a b c rc : Bool), Layout C r z y x (bit rc) one one one →
    ¬ ∃ v, wiredSatisfied C frame v ∧ v.getD x zero = bit a ∧ v.getD y zero = bit b ∧
      v.getD z zero = bit c ∧ v.getD r zero ≠ bit (chiB a b c ^^ rc) := by
  rintro r x y z a b c rc h ⟨v, sat, hx, hy, hz, bad⟩
  have site := h.site v
  rw [hx, hy, hz, one_mul] at site
  exact bad (chi_sound sat site)

/-- Even if every linear operation were free, fourteen permutations
already exceed the scalar chi budget of B1. -/
#tooth scalar_chi_capacity :
    ∀ (cfg : WiredConfig) (perms : Nat), cfg.ok = true → 14 ≤ perms →
      ¬ (perms * (12 * 1600) ≤ cfg.numRows) := by
  intro config perms ok hp
  unfold WiredConfig.ok at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  have hk : config.k ≤ 18 := ok.1.1.1.1.1.1.2
  have hpow : config.numRows ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) hk
  omega

#assert_std_axioms Layout.site zero_wire wired_rows fixed_boolean_row_rejected fixed_fma fixed_chi_row_rejected scalar_chi_capacity

/-! ## Compiling `Rows.Row` tables to `WiredCircuit` and establishing native gadgets -/

/-- Interpret a tower-basis triple emitted by `SolanaLift.Decider.Wired.Rows` in `K192`. -/
def elemK192 (e : Rows.Elem) : K192 := SolanaLift.Asm.val3 e.1 e.2.1 e.2.2

theorem elemK192_z : elemK192 Rows.z = zero := by decide +kernel
theorem elemK192_u : elemK192 Rows.u = one := by decide +kernel
theorem elemK192_basis1 : elemK192 (0, 1, 0) = basis1 := by decide +kernel
theorem elemK192_basis2 : elemK192 (0, 0, 1) = basis2 := by decide +kernel

theorem elemK192_first (w : UInt64) : elemK192 (w, 0, 0) = liftWord (phi w) := by
  unfold elemK192 SolanaLift.Asm.val3 liftWord
  rw [SolanaLift.Asm.phi_zero]
  rfl

/-- `phi` undoes `word ∘ psi` on every power-of-two polynomial basis element `2^i` (`i < 64`),
matching `Rows.pack false`. -/
theorem phi_word_psi_two_pow :
    ((List.range 64).all fun i =>
      decide (phi (SolanaLift.Asm.word (SolanaLift.Asm.psi (GF2_64.ofNat (2 ^ i)))) =
        poly (1 <<< UInt64.ofNat i))) = true := by
  decide +kernel

theorem elemK192_pack_poly {i : Nat} (hi : i < 64) :
    elemK192 (SolanaLift.Asm.word (SolanaLift.Asm.psi (GF2_64.ofNat (2 ^ i))), 0, 0) =
      liftWord (poly (1 <<< UInt64.ofNat i)) := by
  rw [elemK192_first]
  exact congrArg liftWord (of_decide_eq_true (List.all_eq_true.mp phi_word_psi_two_pow i (List.mem_range.mpr hi)))

/-- Insert a fresh read site `s` immediately after its source wire `w` in the copy permutation `f`.
Matches `WiredCircuit::from_rows` (`sigma.swap(w, s)` in reverse order when `f s = s`). -/
def insertSite (f : Nat → Nat) (w s : Nat) (x : Nat) : Nat :=
  if x = w then s else if x = s then f w else f x

/-- Build the copy-cycle bijection on `{0, ..., 4N - 1}` from a list of `(wire, readSite)` pairs. -/
def buildSigma : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (w, s) :: rest, x => insertSite (buildSigma rest) w s x

/-- All `3N` `(sourceWire, readSite)` pairs for an `N`-row `Rows.Row` table. -/
def rowSites (N : Nat) (rows : Array Rows.Row) : List (Nat × Nat) :=
  (List.range N).flatMap fun r =>
    let row := rows.getD r {}
    [(row.a, N + r), (row.b, 2 * N + r), (row.c, 3 * N + r)]

/-- Compile the `4N` selector entries `[K, S, qA, qC]` of an `N`-row `Rows.Row` table. -/
def compileGate (N : Nat) (rows : Array Rows.Row) : List K192 :=
  (List.range N).map (fun r => elemK192 (rows.getD r {}).k) ++
  (List.range N).map (fun r => elemK192 (rows.getD r {}).s) ++
  (List.range N).map (fun r => elemK192 (rows.getD r {}).qa) ++
  (List.range N).map (fun r => elemK192 (rows.getD r {}).qc)

/-- Expand a wire assignment `W : Nat → K192` to the `4N`-cell witness table `(W, A, B, C)`. -/
def compileWitness (N : Nat) (rows : Array Rows.Row) (W : Nat → K192) : List K192 :=
  (List.range N).map W ++
  (List.range N).map (fun r => W (rows.getD r {}).a) ++
  (List.range N).map (fun r => W (rows.getD r {}).b) ++
  (List.range N).map (fun r => W (rows.getD r {}).c)

private theorem numCells_eq_four_mul (cfg : WiredConfig) : cfg.numCells = 4 * cfg.numRows := by
  unfold WiredConfig.numCells WiredConfig.numRows WiredConfig.m
  rw [Nat.pow_add, Nat.mul_comm]

private theorem insertSite_lt {M w s : Nat} {f : Nat → Nat}
    (hf : ∀ p, p < M → f p < M) (hw : w < M) (hs : s < M) :
    ∀ p, p < M → insertSite f w s p < M := by
  intro p hp
  unfold insertSite
  split
  · exact hs
  · split
    · exact hf w hw
    · exact hf p hp

private theorem insertSite_inj {M w s : Nat} {f : Nat → Nat}
    (hInj : ∀ p₁ p₂, p₁ < M → p₂ < M → f p₁ = f p₂ → p₁ = p₂)
    (hw : w < M) (hs : s < M) (hne : w ≠ s) (hfix : f s = s) :
    ∀ p₁ p₂, p₁ < M → p₂ < M → insertSite f w s p₁ = insertSite f w s p₂ → p₁ = p₂ := by
  intro p₁ p₂ h₁ h₂ heq
  unfold insertSite at heq
  by_cases e1w : p₁ = w
  · rw [ite_eq_left e1w] at heq
    by_cases e2w : p₂ = w
    · exact e1w.trans e2w.symm
    · rw [ite_eq_right e2w] at heq
      by_cases e2s : p₂ = s
      · rw [ite_eq_left e2s] at heq
        exact absurd (hInj w s hw hs (heq.symm.trans hfix.symm)) hne
      · rw [ite_eq_right e2s] at heq
        exact absurd (hInj p₂ s h₂ hs (heq.symm.trans hfix.symm)) e2s
  · rw [ite_eq_right e1w] at heq
    by_cases e1s : p₁ = s
    · rw [ite_eq_left e1s] at heq
      by_cases e2w : p₂ = w
      · rw [ite_eq_left e2w] at heq
        exact absurd (hInj w s hw hs (heq.trans hfix.symm)) hne
      · rw [ite_eq_right e2w] at heq
        by_cases e2s : p₂ = s
        · exact e1s.trans e2s.symm
        · rw [ite_eq_right e2s] at heq
          exact absurd (hInj w p₂ hw h₂ heq) (Ne.symm e2w)
    · rw [ite_eq_right e1s] at heq
      by_cases e2w : p₂ = w
      · rw [ite_eq_left e2w] at heq
        exact absurd (hInj p₁ s h₁ hs (heq.trans hfix.symm)) e1s
      · rw [ite_eq_right e2w] at heq
        by_cases e2s : p₂ = s
        · rw [ite_eq_left e2s] at heq
          exact absurd (hInj p₁ w h₁ hw heq) e1w
        · rw [ite_eq_right e2s] at heq
          exact hInj p₁ p₂ h₁ h₂ heq

private theorem buildSigma_fixed {N : Nat} :
    ∀ (ps : List (Nat × Nat)) (x : Nat),
      (∀ p ∈ ps, p.1 < N) → N ≤ x → x ∉ ps.map Prod.snd → buildSigma ps x = x
  | [], _, _, _, _ => rfl
  | (w, s) :: rest, x, hW, hx, hNot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hNot
    have hw : w < N := hW (w, s) List.mem_cons_self
    have hxw : x ≠ w := by omega
    have hxs : x ≠ s := hNot.1
    unfold buildSigma insertSite
    rw [ite_eq_right hxw, ite_eq_right hxs]
    exact buildSigma_fixed rest x (fun p hp => hW p (List.mem_cons_of_mem _ hp)) hx hNot.2

private theorem buildSigma_bijective {N M : Nat} (hNM : N ≤ M) :
    ∀ (ps : List (Nat × Nat)),
      (∀ p ∈ ps, p.1 < N ∧ N ≤ p.2 ∧ p.2 < M) →
      (ps.map Prod.snd).Nodup →
      (∀ x, x < M → buildSigma ps x < M) ∧
      (∀ x₁ x₂, x₁ < M → x₂ < M → buildSigma ps x₁ = buildSigma ps x₂ → x₁ = x₂)
  | [], _, _ => ⟨fun _ hx => hx, fun _ _ _ _ h => h⟩
  | (w, s) :: rest, hB, hNod => by
    rw [List.map_cons, List.nodup_cons] at hNod
    have hws := hB (w, s) List.mem_cons_self
    have hRest : ∀ p ∈ rest, p.1 < N ∧ N ≤ p.2 ∧ p.2 < M :=
      fun p hp => hB p (List.mem_cons_of_mem _ hp)
    obtain ⟨hLt, hInj⟩ := buildSigma_bijective hNM rest hRest hNod.2
    have hFix : buildSigma rest s = s :=
      buildSigma_fixed rest s (fun p hp => (hRest p hp).1) hws.2.1 hNod.1
    refine ⟨insertSite_lt hLt (Nat.lt_of_lt_of_le hws.1 hNM) hws.2.2,
      insertSite_inj hInj (Nat.lt_of_lt_of_le hws.1 hNM) hws.2.2 (by omega) hFix⟩

private theorem insertSite_orbit {M w s : Nat} {f : Nat → Nat}
    (hLt : ∀ x, x < M → f x < M)
    (hInj : ∀ x₁ x₂, x₁ < M → x₂ < M → f x₁ = f x₂ → x₁ = x₂)
    (hs : s < M) (hfix : f s = s) :
    ∀ (t x : Nat), x < M → iterNat f t x ≠ s →
      ∃ t', iterNat (insertSite f w s) t' x = iterNat f t x
  | 0, x, _, _ => ⟨0, rfl⟩
  | t + 1, x, hx, hne => by
    have hIterLt : ∀ n, iterNat f n x < M := by
      intro n; induction n with
      | zero => exact hx
      | succ k ih => exact hLt _ ih
    have hzNe : iterNat f t x ≠ s := by
      intro hz
      apply hne
      show f (iterNat f t x) = s
      rw [hz, hfix]
    obtain ⟨t', ht'⟩ := insertSite_orbit hLt hInj hs hfix t x hx hzNe
    by_cases hzw : iterNat f t x = w
    · refine ⟨t' + 2, ?_⟩
      show insertSite f w s (insertSite f w s (iterNat (insertSite f w s) t' x)) = f (iterNat f t x)
      rw [ht', hzw]
      have hws : w ≠ s := hzw ▸ hzNe
      unfold insertSite
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hws), ite_eq_left rfl]
    · refine ⟨t' + 1, ?_⟩
      show insertSite f w s (iterNat (insertSite f w s) t' x) = f (iterNat f t x)
      rw [ht']
      unfold insertSite
      rw [ite_eq_right hzw, ite_eq_right hzNe]

private theorem buildSigma_reaches {N M : Nat} (hNM : N ≤ M) :
    ∀ (ps : List (Nat × Nat)),
      (∀ p ∈ ps, p.1 < N ∧ N ≤ p.2 ∧ p.2 < M) →
      (ps.map Prod.snd).Nodup →
      ∀ p ∈ ps, ∃ t, iterNat (buildSigma ps) t p.1 = p.2
  | [], _, _, _, hm => absurd hm List.not_mem_nil
  | (w, s) :: rest, hB, hNod, p, hm => by
    rw [List.map_cons, List.nodup_cons] at hNod
    have hws := hB (w, s) List.mem_cons_self
    have hRest : ∀ q ∈ rest, q.1 < N ∧ N ≤ q.2 ∧ q.2 < M :=
      fun q hq => hB q (List.mem_cons_of_mem _ hq)
    rcases List.mem_cons.mp hm with rfl | hmr
    · exact ⟨1, by show insertSite (buildSigma rest) w s w = s; rw [insertSite, ite_eq_left rfl]⟩
    · obtain ⟨t, ht⟩ := buildSigma_reaches hNM rest hRest hNod.2 p hmr
      obtain ⟨hLt, hInj⟩ := buildSigma_bijective hNM rest hRest hNod.2
      have hFix : buildSigma rest s = s :=
        buildSigma_fixed rest s (fun q hq => (hRest q hq).1) hws.2.1 hNod.1
      have hpNe : p.2 ≠ s := fun hEq => hNod.1 (hEq ▸ List.mem_map.mpr ⟨p, hmr, rfl⟩)
      have hp1Lt : p.1 < M := Nat.lt_of_lt_of_le (hRest p hmr).1 hNM
      obtain ⟨t', ht'⟩ := insertSite_orbit (w := w) hLt hInj hws.2.2 hFix t p.1 hp1Lt (ht.symm ▸ hpNe)
      exact ⟨t', ht'.trans ht⟩

private theorem buildSigma_value_eq (V : List K192) :
    ∀ (ps : List (Nat × Nat)),
      (∀ p ∈ ps, V.getD p.2 zero = V.getD p.1 zero) →
      ∀ x, V.getD x zero = V.getD (buildSigma ps x) zero
  | [], _, _ => rfl
  | (w, s) :: rest, hV, x => by
    have hws := hV (w, s) List.mem_cons_self
    have ih := buildSigma_value_eq V rest (fun p hp => hV p (List.mem_cons_of_mem _ hp))
    unfold buildSigma insertSite
    by_cases hxw : x = w
    · subst hxw; rw [ite_eq_left rfl]; exact hws.symm
    · rw [ite_eq_right hxw]
      by_cases hxs : x = s
      · subst hxs; rw [ite_eq_left rfl]; exact hws.trans (ih w)
      · rw [ite_eq_right hxs]; exact ih x

private theorem rowSites_mem {N : Nat} {rows : Array Rows.Row} {r : Nat} (hr : r < N) :
    ((rows.getD r {}).a, N + r) ∈ rowSites N rows ∧
    ((rows.getD r {}).b, 2 * N + r) ∈ rowSites N rows ∧
    ((rows.getD r {}).c, 3 * N + r) ∈ rowSites N rows := by
  have hrm : r ∈ List.range N := List.mem_range.mpr hr
  refine ⟨List.mem_flatMap.mpr ⟨r, hrm, List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨r, hrm, List.mem_cons_of_mem _ List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨r, hrm, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩

private theorem rowSites_bounds {N : Nat} {rows : Array Rows.Row}
    (hB : ∀ r, r < N → (rows.getD r {}).a < N ∧ (rows.getD r {}).b < N ∧ (rows.getD r {}).c < N) :
    ∀ p ∈ rowSites N rows, p.1 < N ∧ N ≤ p.2 ∧ p.2 < 4 * N := by
  intro p hp
  obtain ⟨r, hr, hpr⟩ := List.mem_flatMap.mp hp
  have hrLt : r < N := List.mem_range.mp hr
  obtain ⟨ha, hb, hc⟩ := hB r hrLt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩

private theorem rowSites_nodup (N : Nat) (rows : Array Rows.Row) :
    ((rowSites N rows).map Prod.snd).Nodup := by
  have hMap : (rowSites N rows).map Prod.snd =
      (List.range N).flatMap fun r => [N + r, 2 * N + r, 3 * N + r] := by
    unfold rowSites
    rw [List.map_flatMap]
    rfl
  rw [hMap]
  have go : ∀ k, k ≤ N → ((List.range k).flatMap fun r => [N + r, 2 * N + r, 3 * N + r]).Nodup := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nodup_append]
      refine ⟨ih (by omega), ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro x hx y hy
        obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.mp hx
        have hrLt : r < k := List.mem_range.mp hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxr hy
        rcases hxr with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> omega
  exact go N (Nat.le_refl N)

private theorem getD_four_blocks {α : Type} (d : α) (N : Nat) (f0 f1 f2 f3 : Nat → α) :
    let L := (List.range N).map f0 ++ (List.range N).map f1 ++ (List.range N).map f2 ++ (List.range N).map f3
    L.length = 4 * N ∧
    (∀ r, r < N → L.getD r d = f0 r) ∧
    (∀ r, r < N → L.getD (N + r) d = f1 r) ∧
    (∀ r, r < N → L.getD (2 * N + r) d = f2 r) ∧
    (∀ r, r < N → L.getD (3 * N + r) d = f3 r) := by
  intro L
  have hLen0 : ((List.range N).map f0).length = N := by simp
  have hLen1 : ((List.range N).map f1).length = N := by simp
  have hLen2 : ((List.range N).map f2).length = N := by simp
  have hLen3 : ((List.range N).map f3).length = N := by simp
  have hL : L.length = 4 * N := by simp only [L, List.length_append, hLen0, hLen1, hLen2, hLen3]; omega
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hLen0, hLen1, hLen2]; omega),
      List.getElem?_append_left (by simp [hLen0, hLen1]; omega),
      List.getElem?_append_left (by simp [hLen0]; omega),
      List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
  · intro r hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hLen0, hLen1, hLen2]; omega),
      List.getElem?_append_left (by simp [hLen0, hLen1]; omega),
      List.getElem?_append_right (by simp [hLen0]),
      hLen0, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
  · intro r hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hLen0, hLen1, hLen2]; omega),
      List.getElem?_append_right (by simp [hLen0, hLen1]; omega),
      show ((List.range N).map f0 ++ (List.range N).map f1).length = 2 * N by simp [hLen0, hLen1]; omega,
      Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
  · intro r hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hLen0, hLen1, hLen2]; omega),
      show ((List.range N).map f0 ++ (List.range N).map f1 ++ (List.range N).map f2).length = 3 * N by
        simp [hLen0, hLen1, hLen2]; omega,
      Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]

/-- Compile a bounded `Rows.Row` array of exact length `cfg.numRows` into a `WiredCircuit cfg`,
matching `WiredCircuit::from_rows` (including the exact `rows.size = cfg.numRows` length guard). -/
def compileRows (cfg : WiredConfig) (hOk : cfg.ok = true) (rows : Array Rows.Row)
    (_hSize : rows.size = cfg.numRows)
    (hBound : ∀ r, r < cfg.numRows →
      (rows.getD r {}).a < cfg.numRows ∧ (rows.getD r {}).b < cfg.numRows ∧ (rows.getD r {}).c < cfg.numRows) :
    WiredCircuit cfg :=
  let hBij := buildSigma_bijective (N := cfg.numRows) (M := cfg.numCells)
    (by rw [numCells_eq_four_mul]; omega)
    (rowSites cfg.numRows rows)
    (by intro p hp; rw [numCells_eq_four_mul]; exact rowSites_bounds hBound p hp)
    (rowSites_nodup cfg.numRows rows)
  { cfgOk := hOk
    sigma := buildSigma (rowSites cfg.numRows rows)
    sigmaLt := hBij.1
    sigmaInj := hBij.2
    sGate := compileGate cfg.numRows rows
    lenGate := by
      rw [numCells_eq_four_mul]
      exact (getD_four_blocks zero cfg.numRows _ _ _ _).1 }

/-- Every read site `(col * N + r)` of a compiled `Rows.Row` table is `Linked` to its source wire. -/
theorem compileRows_linked (cfg : WiredConfig) (hOk : cfg.ok = true) (rows : Array Rows.Row)
    (hSize : rows.size = cfg.numRows)
    (hBound : ∀ r, r < cfg.numRows →
      (rows.getD r {}).a < cfg.numRows ∧ (rows.getD r {}).b < cfg.numRows ∧ (rows.getD r {}).c < cfg.numRows)
    {r : Nat} (hr : r < cfg.numRows) :
    let C := compileRows cfg hOk rows hSize hBound
    Linked C (cfg.numRows + r) (rows.getD r {}).a ∧
    Linked C (2 * cfg.numRows + r) (rows.getD r {}).b ∧
    Linked C (3 * cfg.numRows + r) (rows.getD r {}).c := by
  have hReach := buildSigma_reaches (N := cfg.numRows) (M := cfg.numCells)
    (by rw [numCells_eq_four_mul]; omega)
    (rowSites cfg.numRows rows)
    (by intro p hp; rw [numCells_eq_four_mul]; exact rowSites_bounds hBound p hp)
    (rowSites_nodup cfg.numRows rows)
  obtain ⟨ha, hb, hc⟩ := hBound r hr
  obtain ⟨ma, mb, mc⟩ := rowSites_mem (rows := rows) hr
  exact ⟨⟨ha, hReach _ ma⟩, ⟨hb, hReach _ mb⟩, ⟨hc, hReach _ mc⟩⟩

/-- Every row `r < 2^k` of a compiled `Rows.Row` table satisfies `Layout`. -/
theorem compileRows_layout (cfg : WiredConfig) (hOk : cfg.ok = true) (rows : Array Rows.Row)
    (hSize : rows.size = cfg.numRows)
    (hBound : ∀ r, r < cfg.numRows →
      (rows.getD r {}).a < cfg.numRows ∧ (rows.getD r {}).b < cfg.numRows ∧ (rows.getD r {}).c < cfg.numRows)
    {r : Nat} (hr : r < cfg.numRows) :
    let row := rows.getD r {}
    Layout (compileRows cfg hOk rows hSize hBound) r row.a row.b row.c
      (elemK192 row.k) (elemK192 row.s) (elemK192 row.qa) (elemK192 row.qc) := by
  obtain ⟨la, lb, lc⟩ := compileRows_linked cfg hOk rows hSize hBound hr
  obtain ⟨_, gk, gs, gqa, gqc⟩ := getD_four_blocks zero cfg.numRows
    (fun r => elemK192 (rows.getD r {}).k)
    (fun r => elemK192 (rows.getD r {}).s)
    (fun r => elemK192 (rows.getD r {}).qa)
    (fun r => elemK192 (rows.getD r {}).qc)
  exact ⟨hr, la, lb, lc, gk r hr, gs r hr, gqa r hr, gqc r hr⟩

/-- **Completeness of `compileRows` (`compileRows_wiredSatisfied`)**:
Any wire assignment `W : Nat → K192` matching `framePubTable frame` on wires `0..31` and satisfying
every row equation yields a `4·2^k` witness table satisfying `wiredSatisfied`. -/
theorem compileRows_wiredSatisfied (cfg : WiredConfig) (hOk : cfg.ok = true) (rows : Array Rows.Row)
    (hSize : rows.size = cfg.numRows)
    (hBound : ∀ r, r < cfg.numRows →
      (rows.getD r {}).a < cfg.numRows ∧ (rows.getD r {}).b < cfg.numRows ∧ (rows.getD r {}).c < cfg.numRows)
    (frame : List UInt8) (hFrame : frame.length = frameBytes) (W : Nat → K192)
    (hPub : ∀ i, i < 32 → W i = (framePubTable frame).getD i zero)
    (hGate : ∀ r, r < cfg.numRows →
      let row := rows.getD r {}
      add (mul (W row.a) (W row.b))
        (add (mul (elemK192 row.qa) (W row.a))
          (add (mul (elemK192 row.qc) (W row.c))
            (add (mul (elemK192 row.s) (W r)) (elemK192 row.k)))) = zero) :
    wiredSatisfied (compileRows cfg hOk rows hSize hBound) frame (compileWitness cfg.numRows rows W) := by
  have hkGe10 : 10 ≤ cfg.k := by
    unfold WiredConfig.ok minGateVars at hOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
    exact hOk.1.1.1.1.1.1.1
  have hNGe32 : 32 ≤ cfg.numRows :=
    Nat.le_trans (by decide : 32 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) hkGe10)
  obtain ⟨hVLen, vw, va, vb, vc⟩ := getD_four_blocks zero cfg.numRows W
    (fun r => W (rows.getD r {}).a) (fun r => W (rows.getD r {}).b) (fun r => W (rows.getD r {}).c)
  obtain ⟨_, gk, gs, gqa, gqc⟩ := getD_four_blocks zero cfg.numRows
    (fun r => elemK192 (rows.getD r {}).k)
    (fun r => elemK192 (rows.getD r {}).s)
    (fun r => elemK192 (rows.getD r {}).qa)
    (fun r => elemK192 (rows.getD r {}).qc)
  refine ⟨hFrame, by rw [numCells_eq_four_mul]; exact hVLen, ?_, ?_, ?_⟩
  · intro i hi
    unfold compileWitness
    rw [vw i (Nat.lt_of_lt_of_le hi hNGe32)]
    exact hPub i hi
  · intro r hr
    unfold wiredGateDefect compileRows compileWitness compileGate
    dsimp only
    rw [vw r hr, va r hr, vb r hr, vc r hr, gk r hr, gs r hr, gqa r hr, gqc r hr]
    exact hGate r hr
  · intro p _
    apply buildSigma_value_eq
    intro pair hpair
    obtain ⟨r, hr, hpr⟩ := List.mem_flatMap.mp hpair
    have hrLt : r < cfg.numRows := List.mem_range.mp hr
    obtain ⟨ha, hb, hc⟩ := hBound r hrLt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    unfold compileWitness
    rcases hpr with rfl | rfl | rfl
    · rw [va r hrLt, vw _ ha]
    · rw [vb r hrLt, vw _ hb]
    · rw [vc r hrLt, vw _ hc]

/-- Parametric-frame small completeness example: the 34-row `Rows.initial` prefix
(32 public wires + `nilWire = 32` + `oneWire = 33`) padded to `2^10 = 1,024` rows.
For the full emitted decider fixture (`k10.rows`), see `fixture10_wiredSatisfied` below. -/
def initialPadded : Array Rows.Row :=
  Rows.initial ++ Array.replicate ((Rows.config 10).numRows - Rows.initial.size) ({} : Rows.Row)

theorem initialPadded_satisfied (frame : List UInt8) (hFrame : frame.length = frameBytes) :
    let cfg := Rows.config 10
    let rows := initialPadded
    let W (r : Nat) : K192 :=
      if r < 32 then (framePubTable frame).getD r zero
      else if r = 33 then one else zero
    ∃ (hOk : cfg.ok = true) (hSize : rows.size = cfg.numRows)
      (hB : ∀ r, r < cfg.numRows →
        (rows.getD r {}).a < cfg.numRows ∧ (rows.getD r {}).b < cfg.numRows ∧ (rows.getD r {}).c < cfg.numRows),
      wiredSatisfied (compileRows cfg hOk rows hSize hB) frame (compileWitness cfg.numRows rows W) := by
  intro cfg rows W
  have hOk : cfg.ok = true := by decide +kernel
  have hInitSize : Rows.initial.size = 34 := by decide
  have hSize : rows.size = cfg.numRows := by
    simp [rows, initialPadded, hInitSize, cfg, Rows.config, WiredConfig.numRows]
  have hInitAt : ∀ r, r < cfg.numRows →
      (rows.getD r {} = { s := Rows.u } ∧ r = 32) ∨
      (rows.getD r {} = { s := Rows.u, k := Rows.u } ∧ r = 33) ∨
      rows.getD r {} = {} := by
    intro r hr
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    unfold rows initialPadded
    by_cases h34 : r < 34
    · rw [Array.getElem_append_left (by omega)]
      by_cases h32 : r < 32
      · right; right
        unfold Rows.initial
        rw [Array.getElem_push_lt (by simp; omega), Array.getElem_push_lt (by simp; omega),
          Array.getElem_replicate]
      · by_cases eq32 : r = 32
        · subst eq32; left
          exact ⟨by
            have h : Rows.initial[32]'(by decide) = { s := Rows.u } := rfl
            exact h, rfl⟩
        · have eq33 : r = 33 := by omega
          subst eq33; right; left
          exact ⟨by
            have h : Rows.initial[33]'(by decide) = { s := Rows.u, k := Rows.u } := rfl
            exact h, rfl⟩
    · right; right
      rw [Array.getElem_append_right (by omega), Array.getElem_replicate]
  have hB : ∀ r, r < cfg.numRows →
      (rows.getD r {}).a < cfg.numRows ∧ (rows.getD r {}).b < cfg.numRows ∧ (rows.getD r {}).c < cfg.numRows := by
    intro r hr
    rcases hInitAt r hr with ⟨he, _⟩ | ⟨he, _⟩ | he <;>
      · rw [he]
        exact ⟨by decide, by decide, by decide⟩
  refine ⟨hOk, hSize, hB, compileRows_wiredSatisfied cfg hOk rows hSize hB frame hFrame W (fun i hi => by simp [W, hi]) ?_⟩
  intro r hr
  have hW32 : W 32 = zero := by simp [W]
  have hW33 : W 33 = one := by simp [W]
  rcases hInitAt r hr with ⟨he, rfl⟩ | ⟨he, rfl⟩ | he
  · rw [he]; dsimp only
    rw [show Rows.nilWire = 32 from rfl, hW32, elemK192_z, elemK192_u]
    simp only [mul_zero, add_zero]
  · rw [he]; dsimp only
    rw [show Rows.nilWire = 32 from rfl, hW32, hW33, elemK192_z, elemK192_u]
    simp only [mul_zero, one_mul, zero_add, k192_add_self]
  · rw [he]; dsimp only
    rw [show Rows.nilWire = 32 from rfl, hW32, elemK192_z]
    simp only [mul_zero, zero_mul, add_zero]

/-! ## Concrete satisfaction of the emitted `Rows.fixture k` (`k10.rows`, `k11.rows`) and `Rows.nativeBlocks` checks -/

/-- Purely structural checker on a `Rows.Fixture` (no `K192` field arithmetic in the kernel):
verifies exact `WiredConfig` validity, `rows.size = cfg.numRows`, initial public/constant rows,
64 bit-advice + Boolean rows (`34..161`), 64 tower-packing rows (`162..225`), frame-word equality (`226`),
strictly forward-referenced `S = 1` digest chain (`227..digest`), `secret = digest + 1` advice row,
final `secret * digest + target = 0` row (`secret + 1`), and empty padding thereafter. -/
def fixtureShapeOk (f : Rows.Fixture) : Bool :=
  let N := f.cfg.numRows
  f.cfg.ok &&
  (f.rows.size == N) &&
  decide (227 ≤ f.digest) &&
  decide (f.secret = f.digest + 1) &&
  decide (f.secret + 1 < N) &&
  ((List.range 32).all fun r =>
    let row := f.rows.getD r {}
    row.a == 32 && row.b == 32 && row.c == 32 &&
    row.k == Rows.z && row.s == Rows.z && row.qa == Rows.z && row.qc == Rows.z) &&
  (let r32 := f.rows.getD 32 {}
   r32.a == 32 && r32.b == 32 && r32.c == 32 &&
   r32.k == Rows.z && r32.s == Rows.u && r32.qa == Rows.z && r32.qc == Rows.z) &&
  (let r33 := f.rows.getD 33 {}
   r33.a == 32 && r33.b == 32 && r33.c == 32 &&
   r33.k == Rows.u && r33.s == Rows.u && r33.qa == Rows.z && r33.qc == Rows.z) &&
  ((List.range 64).all fun i =>
    let adv := f.rows.getD (34 + 2 * i) {}
    let chk := f.rows.getD (34 + 2 * i + 1) {}
    let pk := f.rows.getD (162 + i) {}
    let prev := if i == 0 then 32 else 161 + i
    adv.a == 32 && adv.b == 32 && adv.c == 32 &&
    adv.k == Rows.z && adv.s == Rows.z && adv.qa == Rows.z && adv.qc == Rows.z &&
    chk.a == 34 + 2 * i && chk.b == 34 + 2 * i && chk.c == 32 &&
    chk.k == Rows.z && chk.s == Rows.z && chk.qa == Rows.u && chk.qc == Rows.z &&
    pk.a == prev && pk.b == 32 && pk.c == 34 + 2 * i &&
    pk.k == Rows.z && pk.s == Rows.u && pk.qa == Rows.u && pk.qc == (1 <<< UInt64.ofNat i, 0, 0)) &&
  (let r226 := f.rows.getD 226 {}
   r226.a == 225 && r226.b == 32 && r226.c == 0 &&
   r226.k == Rows.z && r226.s == Rows.z && r226.qa == Rows.u && r226.qc == Rows.u) &&
  ((List.range (f.digest + 1 - 227)).all fun off =>
    let r := 227 + off
    let row := f.rows.getD r {}
    decide (row.a < r) && decide (row.b < r) && decide (row.c < r) && row.s == Rows.u) &&
  (let rs := f.rows.getD f.secret {}
   rs.a == 32 && rs.b == 32 && rs.c == 32 &&
   rs.k == Rows.z && rs.s == Rows.z && rs.qa == Rows.z && rs.qc == Rows.z) &&
  (let rl := f.rows.getD (f.secret + 1) {}
   rl.a == f.secret && rl.b == f.digest && rl.c == 32 &&
   rl.s == Rows.z && rl.qa == Rows.z && rl.qc == Rows.z) &&
  ((List.range (N - (f.secret + 2))).all fun off =>
    let r := f.secret + 2 + off
    let row := f.rows.getD r {}
    row.a == 32 && row.b == 32 && row.c == 32 &&
    row.k == Rows.z && row.s == Rows.z && row.qa == Rows.z && row.qc == Rows.z)

/-- Exact forward wire assignment for any fixture `f` and 256-byte `frame`, matching
`WiredCircuit::eval_witness` + `Fixture::honest_advice` (with symbolic `K192.instLawfulField`
inverse at `f.secret`). -/
def fixtureWire (f : Rows.Fixture) (frame : List UInt8) (r : Nat) : K192 :=
  if r < 32 then (framePubTable frame).getD r zero
  else if r = 32 then zero
  else if r = 33 then one
  else if r < 162 then
    if (r - 34) % 2 = 0 then bit ((leWordAt frame 0).toBitVec.getLsbD ((r - 34) / 2))
    else zero
  else if r ≤ f.digest then
    let row := f.rows.getD r {}
    if row.s == Rows.u then
      let wa := if _h : (f.rows.getD r {}).a < r then fixtureWire f frame (f.rows.getD r {}).a else zero
      let wb := if _h : (f.rows.getD r {}).b < r then fixtureWire f frame (f.rows.getD r {}).b else zero
      let wc := if _h : (f.rows.getD r {}).c < r then fixtureWire f frame (f.rows.getD r {}).c else zero
      add (mul wa wb) (add (mul (elemK192 row.qa) wa) (add (mul (elemK192 row.qc) wc) (elemK192 row.k)))
    else zero
  else if r = f.secret then
    if _h : f.digest < r then
      mul (elemK192 (f.rows.getD (f.secret + 1) {}).k) (LawfulField.inv (fixtureWire f frame f.digest))
    else zero
  else zero
termination_by r
decreasing_by all_goals assumption

private theorem fixtureWire_lt32 (f : Rows.Fixture) (frame : List UInt8) {r : Nat} (hr : r < 32) :
    fixtureWire f frame r = (framePubTable frame).getD r zero := by
  rw [fixtureWire, ite_eq_left hr]

private theorem fixtureWire_32 (f : Rows.Fixture) (frame : List UInt8) :
    fixtureWire f frame 32 = zero := by
  rw [fixtureWire]; rfl

private theorem fixtureWire_33 (f : Rows.Fixture) (frame : List UInt8) :
    fixtureWire f frame 33 = one := by
  rw [fixtureWire]; rfl

private theorem fixtureWire_bit (f : Rows.Fixture) (frame : List UInt8) {i : Nat} (hi : i < 64) :
    fixtureWire f frame (34 + 2 * i) = bit ((leWordAt frame 0).toBitVec.getLsbD i) := by
  rw [fixtureWire]
  have h1 : ¬ (34 + 2 * i < 32) := by omega
  have h2 : ¬ (34 + 2 * i = 32) := by omega
  have h3 : ¬ (34 + 2 * i = 33) := by omega
  have h4 : 34 + 2 * i < 162 := by omega
  have h5 : (34 + 2 * i - 34) % 2 = 0 := by omega
  have h6 : (34 + 2 * i - 34) / 2 = i := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, ite_eq_left h5, h6]

private theorem fixtureWire_fwd (f : Rows.Fixture) (frame : List UInt8) {r : Nat}
    (hLo : 162 ≤ r) (hHi : r ≤ f.digest)
    (hs : (f.rows.getD r {}).s = Rows.u)
    (ha : (f.rows.getD r {}).a < r) (hb : (f.rows.getD r {}).b < r) (hc : (f.rows.getD r {}).c < r) :
    let row := f.rows.getD r {}
    fixtureWire f frame r =
      add (mul (fixtureWire f frame row.a) (fixtureWire f frame row.b))
        (add (mul (elemK192 row.qa) (fixtureWire f frame row.a))
          (add (mul (elemK192 row.qc) (fixtureWire f frame row.c)) (elemK192 row.k))) := by
  rw [fixtureWire]
  have h1 : ¬ (r < 32) := by omega
  have h2 : ¬ (r = 32) := by omega
  have h3 : ¬ (r = 33) := by omega
  have h4 : ¬ (r < 162) := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left hHi]
  simp only [hs, beq_self_eq_true, ↓reduceIte, dite_eq_left ha, dite_eq_left hb, dite_eq_left hc]

private theorem fixtureWire_secret (f : Rows.Fixture) (frame : List UInt8)
    (hDig : 227 ≤ f.digest) (hSec : f.secret = f.digest + 1) :
    fixtureWire f frame f.secret =
      mul (elemK192 (f.rows.getD (f.secret + 1) {}).k) (LawfulField.inv (fixtureWire f frame f.digest)) := by
  rw [fixtureWire]
  have h1 : ¬ (f.secret < 32) := by omega
  have h2 : ¬ (f.secret = 32) := by omega
  have h3 : ¬ (f.secret = 33) := by omega
  have h4 : ¬ (f.secret < 162) := by omega
  have h5 : ¬ (f.secret ≤ f.digest) := by omega
  have h6 : f.digest < f.secret := by omega
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_left rfl, dite_eq_left h6]

private theorem add4_self (a b c k : K192) :
    add a (add b (add c (add (add a (add b (add c k))) k))) = zero := by
  let x := add a (add b (add c k))
  change add a (add b (add c (add x k))) = zero
  rw [add_comm x k, ← add_assoc c k x, ← add_assoc b (add c k) x, ← add_assoc a (add b (add c k)) x]
  exact k192_add_self x

/-- **Generic completeness theorem for any emitted `Rows.fixture k` passing `fixtureShapeOk`**:
For every 256-byte `frame` with nonzero forward digest `fixtureWire f frame f.digest ≠ zero`,
the compiled `WiredCircuit` of `f` and its forward + inverse witness `fixtureWire f frame`
satisfy `wiredSatisfied` across every single row `0 .. 2^k - 1`. -/
theorem fixture_wiredSatisfied (f : Rows.Fixture) (hShape : fixtureShapeOk f = true)
    (frame : List UInt8) (hFrame : frame.length = frameBytes)
    (hDigNz : fixtureWire f frame f.digest ≠ zero) :
    ∃ (hOk : f.cfg.ok = true) (hSize : f.rows.size = f.cfg.numRows)
      (hB : ∀ r, r < f.cfg.numRows →
        (f.rows.getD r {}).a < f.cfg.numRows ∧ (f.rows.getD r {}).b < f.cfg.numRows ∧ (f.rows.getD r {}).c < f.cfg.numRows),
      wiredSatisfied (compileRows f.cfg hOk f.rows hSize hB)
        frame (compileWitness f.cfg.numRows f.rows (fixtureWire f frame)) := by
  unfold fixtureShapeOk at hShape
  dsimp only at hShape
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hShape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hOk, hSize⟩, hDigGe⟩, hSecEq⟩, hSecLt⟩, hPubRows⟩, hR32⟩, hR33⟩, hBitsPack⟩, hR226⟩, hMid⟩, hRSec⟩, hRLast⟩, hPad⟩ := hShape
  have hB : ∀ r, r < f.cfg.numRows →
      (f.rows.getD r {}).a < f.cfg.numRows ∧ (f.rows.getD r {}).b < f.cfg.numRows ∧ (f.rows.getD r {}).c < f.cfg.numRows := by
    intro r hr
    by_cases h32 : r < 32
    · obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, _⟩, _⟩, _⟩, _⟩ := hPubRows r h32
      rw [ha, hb, hc]; omega
    · by_cases eq32 : r = 32
      · subst eq32; obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, _⟩, _⟩, _⟩, _⟩ := hR32; rw [ha, hb, hc]; omega
      · by_cases eq33 : r = 33
        · subst eq33; obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, _⟩, _⟩, _⟩, _⟩ := hR33; rw [ha, hb, hc]; omega
        · by_cases h162 : r < 162
          · let i := (r - 34) / 2
            have hi : i < 64 := by omega
            have hbi := hBitsPack i hi
            by_cases hEv : (r - 34) % 2 = 0
            · have hrEq : r = 34 + 2 * i := by omega
              rw [hrEq, hbi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
                hbi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
                hbi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2]; omega
            · have hrEq : r = 34 + 2 * i + 1 := by omega
              rw [hrEq, hbi.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
                hbi.1.1.1.1.1.1.1.1.1.1.1.1.2,
                hbi.1.1.1.1.1.1.1.1.1.1.1.2]; omega
          · by_cases h226 : r < 226
            · let i := r - 162
              have hi : i < 64 := by omega
              have hrEq : r = 162 + i := by omega
              have hbi := hBitsPack i hi
              rw [hrEq, hbi.1.1.1.1.1.1.2, hbi.1.1.1.1.1.2, hbi.1.1.1.1.2]
              split <;> omega
            · by_cases eq226 : r = 226
              · subst eq226; rw [hR226.1.1.1.1.1.1, hR226.1.1.1.1.1.2, hR226.1.1.1.1.2]; omega
              · by_cases hDig : r ≤ f.digest
                · have hm := hMid (r - 227) (by omega)
                  have hrEq : 227 + (r - 227) = r := by omega
                  rw [hrEq] at hm
                  exact ⟨by omega, by omega, by omega⟩
                · by_cases eqSec : r = f.secret
                  · subst eqSec; rw [hRSec.1.1.1.1.1.1, hRSec.1.1.1.1.1.2, hRSec.1.1.1.1.2]; omega
                  · by_cases eqLast : r = f.secret + 1
                    · subst eqLast; rw [hRLast.1.1.1.1.1, hRLast.1.1.1.1.2, hRLast.1.1.1.2]; omega
                    · have hp := hPad (r - (f.secret + 2)) (by omega)
                      have hrEq : f.secret + 2 + (r - (f.secret + 2)) = r := by omega
                      rw [hrEq] at hp
                      rw [hp.1.1.1.1.1.1, hp.1.1.1.1.1.2, hp.1.1.1.1.2]; omega
  -- Prove the 64-bit tower packing prefix invariant on rows `162..225`.
  have hPack : ∀ i, i < 64 →
      fixtureWire f frame (162 + i) =
        liftWord (phiTo (fun j => phi (1 <<< UInt64.ofNat j)) (leWordAt frame 0) (i + 1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hbi := hBitsPack 0 (by decide)
      have ha : (f.rows.getD 162 {}).a = 32 := hbi.1.1.1.1.1.1.2
      have hb : (f.rows.getD 162 {}).b = 32 := hbi.1.1.1.1.1.2
      have hc : (f.rows.getD 162 {}).c = 34 := hbi.1.1.1.1.2
      have hk : (f.rows.getD 162 {}).k = Rows.z := hbi.1.1.1.2
      have hs : (f.rows.getD 162 {}).s = Rows.u := hbi.1.1.2
      have hqa : (f.rows.getD 162 {}).qa = Rows.u := hbi.1.2
      have hqc : (f.rows.getD 162 {}).qc = (1 <<< UInt64.ofNat 0, 0, 0) := hbi.2
      have hFwd := fixtureWire_fwd f frame (r := 162) (by decide) (by omega) hs
        (by rw [ha]; decide) (by rw [hb]; decide) (by rw [hc]; decide)
      dsimp only at hFwd
      rw [ha, hb, hc, hk, hqa, hqc, fixtureWire_32, fixtureWire_bit f frame (i := 0) (by decide),
        elemK192_z, elemK192_u, elemK192_first] at hFwd
      rw [hFwd, phiTo, phiTo]
      simp only [mul_zero, zero_add, add_zero]
      cases (leWordAt frame 0).toBitVec.getLsbD 0
      · simp [bit, liftWord, mul_zero]
        rfl
      · simp only [bit, ↓reduceIte, mul_one, liftWord]
        rfl
    | succ i ih =>
      intro hi
      have hbi := hBitsPack (i + 1) hi
      have ha : (f.rows.getD (162 + (i + 1)) {}).a = 162 + i := by
        simpa [show 161 + (i + 1) = 162 + i by omega] using hbi.1.1.1.1.1.1.2
      have hb : (f.rows.getD (162 + (i + 1)) {}).b = 32 := hbi.1.1.1.1.1.2
      have hc : (f.rows.getD (162 + (i + 1)) {}).c = 34 + 2 * (i + 1) := hbi.1.1.1.1.2
      have hk : (f.rows.getD (162 + (i + 1)) {}).k = Rows.z := hbi.1.1.1.2
      have hs : (f.rows.getD (162 + (i + 1)) {}).s = Rows.u := hbi.1.1.2
      have hqa : (f.rows.getD (162 + (i + 1)) {}).qa = Rows.u := hbi.1.2
      have hqc : (f.rows.getD (162 + (i + 1)) {}).qc = (1 <<< UInt64.ofNat (i + 1), 0, 0) := hbi.2
      have hFwd := fixtureWire_fwd f frame (r := 162 + (i + 1)) (by omega) (by omega) hs
        (by rw [ha]; omega) (by rw [hb]; omega) (by rw [hc]; omega)
      dsimp only at hFwd
      rw [ha, hb, hc, hk, hqa, hqc, fixtureWire_32, fixtureWire_bit f frame hi,
        elemK192_z, elemK192_u, elemK192_first, ih (by omega)] at hFwd
      rw [hFwd]
      conv => rhs; arg 1; rw [phiTo]
      simp only [mul_zero, zero_add, one_mul, add_zero]
      cases (leWordAt frame 0).toBitVec.getLsbD (i + 1)
      · simp only [bit, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
        rw [show ∀ a : GF2_64, a + 0 = a from add_zero]
      · simp only [bit, ↓reduceIte, mul_one, liftWord, Dsig.LastProof.mk3_add, add_zero]
        rfl
  refine ⟨hOk, hSize, hB, compileRows_wiredSatisfied f.cfg hOk f.rows hSize hB frame hFrame
    (fixtureWire f frame) (fun i hi => fixtureWire_lt32 f frame hi) ?_⟩
  intro r hr
  dsimp only
  by_cases h32 : r < 32
  · obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hk⟩, hs⟩, hqa⟩, hqc⟩ := hPubRows r h32
    rw [ha, hb, hc, hk, hs, hqa, hqc, fixtureWire_32, elemK192_z]
    simp only [mul_zero, zero_mul, add_zero]
  · by_cases eq32 : r = 32
    · subst eq32
      obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hk⟩, hs⟩, hqa⟩, hqc⟩ := hR32
      rw [ha, hb, hc, hk, hs, hqa, hqc, fixtureWire_32, elemK192_z, elemK192_u]
      simp only [mul_zero, add_zero]
    · by_cases eq33 : r = 33
      · subst eq33
        obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hk⟩, hs⟩, hqa⟩, hqc⟩ := hR33
        rw [ha, hb, hc, hk, hs, hqa, hqc, fixtureWire_32, fixtureWire_33, elemK192_z, elemK192_u]
        simp only [mul_zero, one_mul, zero_add, k192_add_self]
      · by_cases h162 : r < 162
        · let i := (r - 34) / 2
          have hi : i < 64 := by omega
          have hbi := hBitsPack i hi
          by_cases hEv : (r - 34) % 2 = 0
          · have hrEq : r = 34 + 2 * i := by omega
            rw [hrEq,
              hbi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
              hbi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
              hbi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
              hbi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
              hbi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
              hbi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
              hbi.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
              fixtureWire_32, elemK192_z]
            simp only [mul_zero, zero_mul, add_zero]
          · have hrEq : r = 34 + 2 * i + 1 := by omega
            rw [hrEq,
              hbi.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
              hbi.1.1.1.1.1.1.1.1.1.1.1.1.2,
              hbi.1.1.1.1.1.1.1.1.1.1.1.2,
              hbi.1.1.1.1.1.1.1.1.1.1.2,
              hbi.1.1.1.1.1.1.1.1.1.2,
              hbi.1.1.1.1.1.1.1.1.2,
              hbi.1.1.1.1.1.1.1.2,
              fixtureWire_bit f frame hi, elemK192_z, elemK192_u]
            cases (leWordAt frame 0).toBitVec.getLsbD i <;>
              simp [bit, mul_zero, zero_mul, one_mul, add_zero, k192_add_self]
        · by_cases h226 : r < 226
          · let i := r - 162
            have hi : i < 64 := by omega
            have hrEq : r = 162 + i := by omega
            have hbi := hBitsPack i hi
            have hs : (f.rows.getD r {}).s = Rows.u := hrEq ▸ hbi.1.1.2
            have ha : (f.rows.getD r {}).a < r := by
              rw [hrEq, hbi.1.1.1.1.1.1.2]; split <;> omega
            have hb : (f.rows.getD r {}).b < r := by
              rw [hrEq, hbi.1.1.1.1.1.2]; omega
            have hc : (f.rows.getD r {}).c < r := by
              rw [hrEq, hbi.1.1.1.1.2]; omega
            have hFwd := fixtureWire_fwd f frame (by omega) (by omega) hs ha hb hc
            dsimp only at hFwd
            rw [hs, elemK192_u, one_mul, hFwd]
            exact add4_self _ _ _ _
          · by_cases eq226 : r = 226
            · subst eq226
              rw [hR226.1.1.1.1.1.1, hR226.1.1.1.1.1.2, hR226.1.1.1.1.2, hR226.1.1.1.2,
                hR226.1.1.2, hR226.1.2, hR226.2, fixtureWire_32, elemK192_z, elemK192_u]
              have h225 := hPack 63 (by decide)
              rw [← additive_eq phi phi_xor] at h225
              have h0 : fixtureWire f frame 0 = liftWord (phi (leWordAt frame 0)) := by
                rw [fixtureWire_lt32 f frame (by decide), framePubTable, List.getD_eq_getElem?_getD,
                  List.getElem?_map, List.getElem?_range (by decide), Option.map_some, Option.getD_some,
                  towerWordElem, SolanaLift.Asm.val3, SolanaLift.Asm.phi_zero, liftWord]
                rfl
              rw [h225, h0]
              simp only [mul_zero, zero_mul, one_mul, add_zero, k192_add_self]
            · by_cases hDig : r ≤ f.digest
              · have hm := hMid (r - 227) (by omega)
                have hrEq : 227 + (r - 227) = r := by omega
                rw [hrEq] at hm
                have hFwd := fixtureWire_fwd f frame (by omega) hDig hm.2 hm.1.1.1 hm.1.1.2 hm.1.2
                dsimp only at hFwd
                rw [hm.2, elemK192_u, one_mul, hFwd]
                exact add4_self _ _ _ _
              · by_cases eqSec : r = f.secret
                · subst eqSec
                  rw [hRSec.1.1.1.1.1.1, hRSec.1.1.1.1.1.2, hRSec.1.1.1.1.2, hRSec.1.1.1.2,
                    hRSec.1.1.2, hRSec.1.2, hRSec.2, fixtureWire_32, elemK192_z]
                  simp only [mul_zero, zero_mul, add_zero]
                · by_cases eqLast : r = f.secret + 1
                  · subst eqLast
                    rw [hRLast.1.1.1.1.1, hRLast.1.1.1.1.2, hRLast.1.1.1.2, hRLast.1.1.2,
                      hRLast.1.2, hRLast.2, fixtureWire_secret f frame hDigGe hSecEq, elemK192_z]
                    simp only [zero_mul, zero_add]
                    rw [mul_assoc, mul_comm (LawfulField.inv _) _, LawfulField.mul_inv_cancel _ hDigNz,
                      mul_one, k192_add_self]
                  · have hp := hPad (r - (f.secret + 2)) (by omega)
                    have hrEq : f.secret + 2 + (r - (f.secret + 2)) = r := by omega
                    rw [hrEq] at hp
                    rw [hp.1.1.1.1.1.1, hp.1.1.1.1.1.2, hp.1.1.1.1.2, hp.1.1.1.2,
                      hp.1.1.2, hp.1.2, hp.2, fixtureWire_32, elemK192_z]
                    simp only [mul_zero, zero_mul, add_zero]

theorem fixture10_shapeOk : fixtureShapeOk (Rows.fixture 10) = true := by decide +kernel

/-- **Concrete satisfaction of the emitted `Rows.fixture 10` (`k10.rows`)** for every 256-byte frame
whose digest wire is nonzero. -/
theorem fixture10_wiredSatisfied (frame : List UInt8) (hFrame : frame.length = frameBytes)
    (hDigNz : fixtureWire (Rows.fixture 10) frame (Rows.fixture 10).digest ≠ zero) :
    let f := Rows.fixture 10
    ∃ (hOk : f.cfg.ok = true) (hSize : f.rows.size = f.cfg.numRows)
      (hB : ∀ r, r < f.cfg.numRows →
        (f.rows.getD r {}).a < f.cfg.numRows ∧ (f.rows.getD r {}).b < f.cfg.numRows ∧ (f.rows.getD r {}).c < f.cfg.numRows),
      wiredSatisfied (compileRows f.cfg hOk f.rows hSize hB)
        frame (compileWitness f.cfg.numRows f.rows (fixtureWire f frame)) :=
  fixture_wiredSatisfied (Rows.fixture 10) fixture10_shapeOk frame hFrame hDigNz

/-- Verify that the emitted `Rows.nativeBlocks` (`SSQNAT01`) have the exact selector shapes consumed by
`pack_of_layouts`, `triple_of_layouts`, and `arithmetic_of_*`:
- block 5 (`Rows.pack true`): 63 linear rows with raw tower weights `(1 <<< i, 0, 0)`
- block 6 (`Rows.pack false`): 63 linear rows with polynomial weights `(word (psi (2^i)), 0, 0)`
- block 7 (triple): 2 linear rows with `(0, 1, 0) = basis1` and `(0, 0, 1) = basis2`
- blocks 10..25 (`Rows.product mask`, `mask < 16`): exact 1- or 2-row `Arithmetic` specializations. -/
theorem nativeBlocks_selectors_match :
    let bs := Rows.nativeBlocks
    (bs.size == 26) &&
    ((bs.getD 5 ⟨0, #[], none⟩).rows.size == 63) &&
    ((List.range 63).all fun i =>
      let row := (bs.getD 5 ⟨0, #[], none⟩).rows.getD i {}
      row.b == Rows.nilWire && row.k == Rows.z && row.s == Rows.u && row.qa == Rows.u &&
      row.qc == (1 <<< (i + 1).toUInt64, 0, 0)) &&
    ((bs.getD 6 ⟨0, #[], none⟩).rows.size == 63) &&
    ((List.range 63).all fun i =>
      let row := (bs.getD 6 ⟨0, #[], none⟩).rows.getD i {}
      row.b == Rows.nilWire && row.k == Rows.z && row.s == Rows.u && row.qa == Rows.u &&
      row.qc == (SolanaLift.Asm.word (SolanaLift.Asm.psi (GF2_64.ofNat (2 ^ (i + 1)))), 0, 0)) &&
    ((bs.getD 7 ⟨0, #[], none⟩).rows.size == 2) &&
    (let r0 := (bs.getD 7 ⟨0, #[], none⟩).rows.getD 0 {}
     let r1 := (bs.getD 7 ⟨0, #[], none⟩).rows.getD 1 {}
     r0.b == Rows.nilWire && r0.s == Rows.u && r0.qa == Rows.u && r0.qc == (0, 1, 0) &&
     r1.b == Rows.nilWire && r1.k == Rows.z && r1.s == Rows.u && r1.qa == Rows.u && r1.qc == (0, 0, 1)) &&
    ((List.range 16).all fun mask =>
      let b := bs.getD (10 + mask) ⟨0, #[], none⟩
      let sWant := if mask.testBit 0 then Rows.u else Rows.z
      if mask.testBit 1 then
        b.rows.size == 1 && (let r := b.rows.getD 0 {}; r.b == Rows.nilWire && r.s == sWant && r.qa == Rows.u && r.qc == Rows.u)
      else if mask.testBit 3 || mask.testBit 2 then
        b.rows.size == 1 && (let r := b.rows.getD 0 {}; r.s == sWant && r.qa == Rows.z && r.qc == Rows.u)
      else
        b.rows.size == 2 &&
        (let r0 := b.rows.getD 0 {}; r0.b == Rows.nilWire && r0.k == Rows.z && r0.s == Rows.u && r0.qa == Rows.u && r0.qc == Rows.u) &&
        (let r1 := b.rows.getD 1 {}; r1.s == sWant && r1.qa == Rows.z && r1.qc == Rows.u)) = true := by
  decide +kernel

/-! ## Constructing `Linear`, `XorSite`, `Pack`, `Triple`, `Arithmetic`, `Lowered`, and Keccak gadgets from `Layout` -/

/-- A `Layout` row reading `nilWire = 32` in column B with `S = 1` is a `Linear` site. -/
theorem Layout.linear {r a c : Nat} {k qa qc : K192}
    (h : Layout C r a 32 c k one qa qc)
    (sat : wiredSatisfied C frame V) (h0 : Layout C 0 32 32 32 zero zero zero zero) :
    Linear C V (V.getD a zero) (V.getD c zero) qa qc k (V.getD r zero) := by
  have s := h.site V
  rw [zero_wire sat h0, one_mul] at s
  exact s

/-- A `Rows.linear a c` layout row (`k = 0, s = 1, qa = 1, qc = 1`) is an `XorSite`. -/
theorem Layout.xorSite {r a c : Nat}
    (h : Layout C r a 32 c zero one one one)
    (sat : wiredSatisfied C frame V) (h0 : Layout C 0 32 32 32 zero zero zero zero) :
    XorSite C V (V.getD a zero) (V.getD c zero) (V.getD r zero) :=
  h.linear sat h0

/-- 63 chained `Layout` rows matching `Rows.pack` (for `phi` when `raw = true`, `poly` when `raw = false`)
establish `Pack C V f x n` for every prefix `1 ≤ n ≤ 64`. -/
theorem pack_of_layouts (sat : wiredSatisfied C frame V) (h0 : Layout C 0 32 32 32 zero zero zero zero)
    (f : UInt64 → GF2_64) (x : UInt64) (bw aw : Nat → Nat)
    (hBits : ∀ i, i < 64 → V.getD (bw i) zero = bit (x.toBitVec.getLsbD i))
    (hStart : aw 0 = bw 0)
    (hRows : ∀ i, i < 63 →
      Layout C (aw (i + 1)) (aw i) 32 (bw (i + 1)) zero one one (liftWord (f (1 <<< UInt64.ofNat (i + 1))))) :
    ∀ n, n < 64 → Pack C V f x (n + 1) (V.getD (aw n) zero)
  | 0, _ => by rw [Pack, hStart]; exact hBits 0 (by decide)
  | i + 1, hi =>
    ⟨V.getD (aw i) zero, pack_of_layouts sat h0 f x bw aw hBits hStart hRows i (by omega), by
      have hl := (hRows i (by omega)).linear sat h0
      rwa [hBits (i + 1) hi] at hl⟩

/-- Two chained `Layout` rows matching `Rows.nativeBlocks[7]` establish `Triple`. -/
theorem triple_of_layouts (sat : wiredSatisfied C frame V) (h0 : Layout C 0 32 32 32 zero zero zero zero)
    {wa wb wc lo out : Nat} {a b c k : GF2_64}
    (ha : V.getD wa zero = liftWord a) (hb : V.getD wb zero = liftWord b) (hc : V.getD wc zero = liftWord c)
    (hLo : Layout C lo wa 32 wb (liftWord k) one one basis1)
    (hOut : Layout C out lo 32 wc zero one one basis2) :
    Triple C V a b c k (V.getD out zero) := by
  have l1 := hLo.linear sat h0
  have l2 := hOut.linear sat h0
  rw [ha, hb] at l1
  rw [hc] at l2
  exact ⟨V.getD lo zero, l1, l2⟩

/-- One linear row (`Rows.product mask` with `mask.testBit 1 = true`) establishes `Arithmetic`
when a factor vanishes. -/
theorem arithmetic_of_zero_factor (sat : wiredSatisfied C frame V) (h0 : Layout C 0 32 32 32 zero zero zero zero)
    {r wc wd : Nat} {a b k s : K192} (hz : a = zero ∨ b = zero)
    (h : Layout C r wc 32 wd k s one one) :
    Arithmetic C V a b (V.getD wc zero) (V.getD wd zero) k s (mul s (V.getD r zero)) := by
  have hs := h.site V
  rw [zero_wire sat h0] at hs
  exact .inl ⟨hz, hs⟩

/-- One FMA row (`Rows.product mask` with `mask.testBit 3 = true`) establishes `Arithmetic` when `d = 0`. -/
theorem arithmetic_of_zero_d {r wa wb wc : Nat} {k s : K192}
    (h : Layout C r wa wb wc k s zero one) :
    Arithmetic C V (V.getD wa zero) (V.getD wb zero) (V.getD wc zero) zero k s (mul s (V.getD r zero)) :=
  .inr (.inl ⟨rfl, h.site V⟩)

/-- One FMA row (`Rows.product mask` with `mask.testBit 2 = true`) establishes `Arithmetic` when `c = 0`. -/
theorem arithmetic_of_zero_c {r wa wb wd : Nat} {k s : K192}
    (h : Layout C r wa wb wd k s zero one) :
    Arithmetic C V (V.getD wa zero) (V.getD wb zero) zero (V.getD wd zero) k s (mul s (V.getD r zero)) :=
  .inr (.inr (.inl ⟨rfl, h.site V⟩))

/-- Two rows (`Rows.product mask` general case: linear sum + FMA) establish `Arithmetic`. -/
theorem arithmetic_of_two_rows (sat : wiredSatisfied C frame V) (h0 : Layout C 0 32 32 32 zero zero zero zero)
    {rt r wa wb wc wd : Nat} {k s : K192}
    (hSum : Layout C rt wc 32 wd zero one one one)
    (hFma : Layout C r wa wb rt k s zero one) :
    Arithmetic C V (V.getD wa zero) (V.getD wb zero) (V.getD wc zero) (V.getD wd zero) k s (mul s (V.getD r zero)) :=
  .inr (.inr (.inr ⟨V.getD rt zero, hSum.linear sat h0, hFma.site V⟩))

/-- Assemble `Lowered C V W g r` for any non-copy/non-cm gate `g` from its `Arithmetic` site. -/
theorem lowered_of_plain {W : Nat → GF2_64} {g : Gate} {r : Nat}
    (hcp : g.cp = false) (hcm : g.cm = false)
    (hArith : Arithmetic C V (memValue W g.a0) (memValue W g.a1) (memValue W g.a2) (memValue W g.a3)
      (liftWord (GF2_64.ofNat g.kappa)) (bit g.sv) (if g.sv then memValue W (32 * r) else zero)) :
    Lowered C V W g r := by
  unfold Lowered
  simp [hcp, hcm, hArith]

/-- Assemble `Lowered C V W g r` for a `cp = true` gate from its `Triple` and `Arithmetic` sites. -/
theorem lowered_of_cp {W : Nat → GF2_64} {g : Gate} {r : Nat} {t : K192}
    (hcp : g.cp = true)
    (hTriple : Triple C V (W g.a1) (W g.a2) (W g.a3) (GF2_64.ofNat g.kappa) t)
    (hArith : Arithmetic C V (memValue W g.a0) (memValue W g.a1) t zero zero
      (bit g.sv) (if g.sv then memValue W (32 * r) else zero)) :
    Lowered C V W g r := by
  unfold Lowered
  simp only [hcp, ↓reduceIte]
  exact ⟨t, hTriple, .inr hArith⟩

/-- Assemble `Lowered C V W g r` for a `cm = true` gate from its `Arithmetic` site. -/
theorem lowered_of_cm {W : Nat → GF2_64} {g : Gate} {r : Nat}
    (hcp : g.cp = false) (hcm : g.cm = true)
    (hArith : Arithmetic C V (memValue W g.a0) (memValue W g.a1) (liftWord (W g.a2)) (liftWord (W g.a3))
      (liftWord (GF2_64.ofNat g.kappa)) (bit g.sv) (if g.sv then memValue W (32 * r) else zero)) :
    Lowered C V W g r := by
  unfold Lowered
  simp [hcp, hcm, hArith]

/-- Four chained XOR `Layout` rows matching `Rows.permutation`'s parity loop establish `Parity`. -/
theorem parity_of_layouts (sat : wiredSatisfied C frame V) (h0 : Layout C 0 32 32 32 zero zero zero zero)
    {f : Nat → Bool} {x u : Nat} {w0 w1 w2 w3 w4 r1 r2 r3 r4 : Nat}
    (hW0 : V.getD w0 zero = bit (f (kn x u)))
    (hW1 : V.getD w1 zero = bit (f (kn (x + 5) u)))
    (hW2 : V.getD w2 zero = bit (f (kn (x + 10) u)))
    (hW3 : V.getD w3 zero = bit (f (kn (x + 15) u)))
    (hW4 : V.getD w4 zero = bit (f (kn (x + 20) u)))
    (h1 : Layout C r1 w0 32 w1 zero one one one)
    (h2 : Layout C r2 r1 32 w2 zero one one one)
    (h3 : Layout C r3 r2 32 w3 zero one one one)
    (h4 : Layout C r4 r3 32 w4 zero one one one) :
    Parity C V f x u (V.getD r4 zero) := by
  have x1 := h1.xorSite sat h0; rw [hW0, hW1] at x1
  have x2 := h2.xorSite sat h0; rw [hW2] at x2
  have x3 := h3.xorSite sat h0; rw [hW3] at x3
  have x4 := h4.xorSite sat h0; rw [hW4] at x4
  exact ⟨V.getD r1 zero, V.getD r2 zero, V.getD r3 zero, x1, x2, x3, x4⟩

/-- Two `Parity` sites plus two XOR `Layout` rows matching `Rows.permutation`'s theta/rho/pi loops
establish `Rotated`. -/
theorem rotated_of_layouts (sat : wiredSatisfied C frame V) (h0 : Layout C 0 32 32 32 zero zero zero zero)
    {f : Nat → Bool} {l u : Nat} {wp wq wd wIn wOut : Nat}
    (hP : Parity C V f ((piSrc l % 5 + 4) % 5) (rhoSrc (piSrc l) u) (V.getD wp zero))
    (hQ : Parity C V f ((piSrc l % 5 + 1) % 5) ((rhoSrc (piSrc l) u + 63) % 64) (V.getD wq zero))
    (hIn : V.getD wIn zero = bit (f (kn (piSrc l) (rhoSrc (piSrc l) u))))
    (hD : Layout C wd wp 32 wq zero one one one)
    (hRot : Layout C wOut wIn 32 wd zero one one one) :
    Rotated C V f l u (V.getD wOut zero) := by
  have xd := hD.xorSite sat h0
  have xr := hRot.xorSite sat h0
  rw [hIn] at xr
  exact ⟨V.getD wp zero, V.getD wq zero, V.getD wd zero, hP, hQ, xd, xr⟩

/-- Three `Rotated` sites plus one chi `Layout` row matching `Rows.permutation`'s chi loop
establish `RoundBit`. -/
theorem roundBit_of_layouts {f : Nat → Bool} {rc : UInt64} {l u : Nat} {rx ry rz rOut : Nat}
    (hX : Rotated C V f l u (V.getD rx zero))
    (hY : Rotated C V f (chi1 l) u (V.getD ry zero))
    (hZ : Rotated C V f (chi2 l) u (V.getD rz zero))
    (hChi : Layout C rOut rz ry rx (bit (decide (l = 0) && rc.toNat.testBit u)) one one one) :
    RoundBit C V f rc l u (V.getD rOut zero) := by
  have hs := hChi.site V
  rw [one_mul] at hs
  exact ⟨V.getD rx zero, V.getD ry zero, V.getD rz zero, hX, hY, hZ, hs⟩

/-- Step `Permutes` across one Keccak round when every bit of round `j + 1` has a `RoundBit`
reading the bits of round `j`. -/
theorem permutes_step (sat : wiredSatisfied C frame V) {f : Nat → Bool} {j : Nat}
    {gPrev gNext : Nat → K192}
    (hPrev : Permutes C V f j gPrev)
    (hRound : ∀ l u, l < 25 → u < 64 →
      RoundBit C V (Dsig.LastProof.stAfter f j) (Dsig.Emit.rc12.getD j 0) l u (gNext (kn l u))) :
    Permutes C V f (j + 1) gNext := by
  refine ⟨Dsig.LastProof.stAfter f j, ?_, hRound⟩
  -- Rebuild `Permutes` on `fun i => bit (stAfter f j i)` via `permutes_sound`.
  have hEq := permutes_sound sat j gPrev hPrev
  cases j with
  | zero =>
    intro i hi
    rfl
  | succ k =>
    obtain ⟨prev, hp, hPrevRound⟩ := hPrev
    refine ⟨prev, hp, fun l u hl hu => ?_⟩
    have hklu : kn l u < 1600 := by unfold kn; omega
    have hBit := hEq (kn l u) hklu
    dsimp only
    rw [← hBit]
    exact hPrevRound l u hl hu

/-- Multi-round Keccak permutation from `n` rounds of `RoundBit` sites (`n = 12` for `keccak_sound`). -/
theorem permutes_of_rounds (sat : wiredSatisfied C frame V) (f : Nat → Bool)
    (wire : Nat → Nat → K192)
    (hInit : ∀ i, i < 1600 → wire 0 i = bit (f i))
    (hRounds : ∀ j, j < 12 → ∀ l u, l < 25 → u < 64 →
      RoundBit C V (Dsig.LastProof.stAfter f j) (Dsig.Emit.rc12.getD j 0) l u (wire (j + 1) (kn l u))) :
    ∀ n, n ≤ 12 → Permutes C V f n (wire n)
  | 0, _ => hInit
  | j + 1, hj =>
    permutes_step sat (permutes_of_rounds sat f wire hInit hRounds j (by omega)) (hRounds j (by omega))

#assert_std_axioms elemK192_z elemK192_u elemK192_basis1 elemK192_basis2 elemK192_first
  phi_word_psi_two_pow elemK192_pack_poly
  compileRows_linked compileRows_layout compileRows_wiredSatisfied initialPadded_satisfied
  fixture_wiredSatisfied fixture10_shapeOk fixture10_wiredSatisfied
  nativeBlocks_selectors_match
  Layout.linear Layout.xorSite pack_of_layouts triple_of_layouts
  arithmetic_of_zero_factor arithmetic_of_zero_d arithmetic_of_zero_c arithmetic_of_two_rows
  lowered_of_plain lowered_of_cp lowered_of_cm
  parity_of_layouts rotated_of_layouts roundBit_of_layouts permutes_step permutes_of_rounds

end SolanaLift.Decider.Wired.Native

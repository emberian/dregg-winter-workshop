-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Decider.WiredSound
import Dsig.LastProof.Gate
import Dsig.LastProof.K192Row
import Dsig.LastProof.KeccakRow

/-!
# LastProof word, bit and arithmetic gadgets in the sparse decider

A site describes the physical selectors and the copy orbits of its inputs.
The conclusions below start at `wiredSatisfied`. A layout certificate must
locate the sites of the lowering and identify its memory reads. These local
theorems do not certify a Rust file parser or extract a witness from a receipt.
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

end SolanaLift.Decider.Wired.Native

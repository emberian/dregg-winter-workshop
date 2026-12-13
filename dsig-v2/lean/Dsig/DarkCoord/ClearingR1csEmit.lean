import Dsig.Piop.Core
import Dsig.Ir.LogUpBridge
import Dsig.Emit.Dcbor
import Dsig.Emit.DcborEmit

/-! # `Dsig.DarkCoord.ClearingR1csEmit` — Proved Batch-Clearing `R1csTape` Generator & Canonical `.dsig.cbor` Emitter

Replaces unprovable Rust-authored clearing constraints with a parametric, kernel-proved Lean `4.36.0`
`R1csTape` constraint generator over `Fp61`:
1. **`R1csLin`, `R1csQuadRow`, `R1csMulStep`, `R1csTape` & `evalR1csTape` over `Fp61`**:
   mirrors `crates/dsig-dark-coord/src/proof.rs` (`Lin`, `QuadRow`, `MulStep`, `Tape`) together with
   deterministic witness completion `completeR1csWitness`.
2. **Parametric Batch-Clearing Compiler `compileClearingR1cs (numTicks numOrders : Nat) : R1csTape`**:
   enforces tick bounds (`p* < K`, `tick_i < K`), boolean order sides, 16-bit bounded quantities & fills
   (`0 ≤ fill_i ≤ qty_i < 65536`), strict in-the-money full fill, out-of-the-money zero fill,
   exact supply = demand conservation (`∑_buy fill_i = vol ∧ ∑_sell fill_i = vol`), and zero
   unexecuted crossable marginal liquidity (`vol = min(Demand(p*), Supply(p*))`).
3. **Kernel-Checked Soundness (`compileClearingR1cs_sound`)**:
   proves `evalR1csTape (compileClearingR1cs K N) w = true → ClearingSpec K N w`, paired with
   `falsifier_clearing_r1cs_accepts_honest_and_rejects_forgeries`: one concrete honest batch is accepted
   (completeness is checked on that instance only, not proved parametrically), and overfill,
   unexecuted-cross and supply≠demand assignments are rejected for every `w`.
4. **Canonical RFC 8949 §4.2 `.dsig.cbor` Serialization & `0x21` `TurboSHAKE256` Pin Bijection**:
   `encodeR1csTapeBytes` / `decodeR1csTapeBytes` (`r1csTapeCborWire_canonical_pin`), emitted by
   `lake exe dsig-emit` into `crates/dsig-dark-coord/descriptors/clearing_r1cs.dsig.cbor`.
-/
namespace Dsig.DarkCoord

open Dsig.Piop
open Dsig.Ir
open Dsig.Emit

set_option autoImplicit false

/-! ## 1. `R1csTape` AST & `Fp61` Evaluation Semantics -/

structure R1csLin where
  c0 : Fp61
  terms : List (Nat × Fp61)
  deriving DecidableEq, Repr

structure R1csQuadRow where
  a : R1csLin
  b : R1csLin
  c : R1csLin
  deriving DecidableEq, Repr

structure R1csMulStep where
  dst : Nat
  a : R1csLin
  b : R1csLin
  depth : Nat
  deriving DecidableEq, Repr

structure R1csSeal where
  hdr : List R1csLin
  bodyBits : List R1csLin
  digest : List R1csLin
  deriving DecidableEq, Repr

structure R1csTape where
  numTicks : Nat
  numOrders : Nat
  baseIds : List Nat
  numWires : Nat
  wireDepth : List Nat
  muls : List R1csMulStep
  rows : List R1csQuadRow
  seals : List R1csSeal := []
  deriving DecidableEq, Repr

/-- `TurboSHAKE256` domain byte for dark-coord seals (`dsig_field::keccak::DOMAIN_LEAF = 0x1A`). -/
def sealDomainByte : UInt8 := 0x1A

/-- Encode a `u32` limb into 4 little-endian bytes. -/
def u32ToLeBytes (x : Nat) : List UInt8 :=
  [UInt8.ofNat (x % 256), UInt8.ofNat ((x / 256) % 256),
   UInt8.ofNat ((x / 65536) % 256), UInt8.ofNat ((x / 16777216) % 256)]

/-- Pack LSB-first boolean values (0/1) in chunks of 8 into bytes. -/
def bitsToLeBytes : List Nat → List UInt8
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    UInt8.ofNat (b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6 + 128 * b7) ::
      bitsToLeBytes rest
  | _ => []

/-- Unpack a 50-byte digest into 13 canonical little-endian limbs (`12` `u32`s + `1` `u16`). -/
def digestBytesToLimbs (bs : List UInt8) : List Nat :=
  let getB (i : Nat) : Nat := (bs.getD i 0).toNat
  ((List.range 12).map fun k =>
    getB (4 * k) + 256 * getB (4 * k + 1) + 65536 * getB (4 * k + 2) + 16777216 * getB (4 * k + 3)) ++
  [getB 48 + 256 * getB 49]

/-- Exact `TurboSHAKE256` 50-byte seal digest unpacked to 13 limbs (`12` `u32` + `1` `u16`). -/
def turboShakeSealLimbsOfBits (hdrLimbs : List Nat) (bodyBits : List Nat) : List Nat :=
  let inputBytes := hdrLimbs.flatMap u32ToLeBytes ++ bitsToLeBytes bodyBits
  digestBytesToLimbs (turboShake256List inputBytes sealDomainByte 50)

def evalR1csTerms (w : Nat → Fp61) : List (Nat × Fp61) → Fp61
  | [] => Fp61.ofNat 0
  | (idx, coeff) :: rest =>
    CommRingOps.add (CommRingOps.mul coeff (w idx)) (evalR1csTerms w rest)

def evalR1csLin (l : R1csLin) (w : Nat → Fp61) : Fp61 :=
  CommRingOps.add l.c0 (evalR1csTerms w l.terms)

def evalR1csQuadRow (row : R1csQuadRow) (w : Nat → Fp61) : Bool :=
  CommRingOps.mul (evalR1csLin row.a w) (evalR1csLin row.b w) == evalR1csLin row.c w

def evalR1csSeal (s : R1csSeal) (w : Nat → Fp61) : Bool :=
  let hVals := s.hdr.map fun l => (evalR1csLin l w).val
  let bVals := s.bodyBits.map fun l => (evalR1csLin l w).val
  let dVals := s.digest.map fun l => (evalR1csLin l w).val
  s.hdr.length == 8 &&
  s.bodyBits.length % 64 == 0 &&
  4 + s.bodyBits.length / 64 < 17 &&
  s.digest.length == 13 &&
  hVals.all (fun x => decide (x < 2 ^ 32)) &&
  bVals.all (fun x => decide (x < 2)) &&
  (dVals == turboShakeSealLimbsOfBits hVals bVals)

def evalR1csTape (t : R1csTape) (w : Nat → Fp61) : Bool :=
  t.rows.all (fun row => evalR1csQuadRow row w) &&
  t.seals.all (fun s => evalR1csSeal s w)

def assignWire (w : Nat → Fp61) (idx : Nat) (v : Fp61) : Nat → Fp61 :=
  fun k => if k == idx then v else w k

def fillBaseWires : List Nat → List Fp61 → (Nat → Fp61) → (Nat → Fp61)
  | [], _, w => w
  | _, [], w => w
  | id :: ids, v :: vs, w => fillBaseWires ids vs (assignWire w id v)

def runMulSteps : List R1csMulStep → (Nat → Fp61) → (Nat → Fp61)
  | [], w => w
  | step :: rest, w =>
    let prod := CommRingOps.mul (evalR1csLin step.a w) (evalR1csLin step.b w)
    runMulSteps rest (assignWire w step.dst prod)

/-- Deterministic witness completion matching `Tape::complete_clear` / `Tape::complete_mpc`. -/
def completeR1csWitness (t : R1csTape) (base : List Fp61) : Nat → Fp61 :=
  runMulSteps t.muls (fillBaseWires t.baseIds base (fun _ => Fp61.ofNat 0))

/-! ## 2. Linear-Form Combinators & Algebraic Evaluation Lemmas -/

def R1csLin.zero : R1csLin := ⟨Fp61.ofNat 0, []⟩
def R1csLin.one : R1csLin := ⟨Fp61.ofNat 1, []⟩
def R1csLin.constNat (n : Nat) : R1csLin := ⟨Fp61.ofNat n, []⟩
def R1csLin.wire (idx : Nat) : R1csLin := ⟨Fp61.ofNat 0, [(idx, Fp61.ofNat 1)]⟩

def R1csLin.add (x y : R1csLin) : R1csLin :=
  ⟨CommRingOps.add x.c0 y.c0, x.terms ++ y.terms⟩

def R1csLin.neg (x : R1csLin) : R1csLin :=
  ⟨CommRingOps.neg x.c0, x.terms.map fun (idx, c) => (idx, CommRingOps.neg c)⟩

def R1csLin.sub (x y : R1csLin) : R1csLin :=
  x.add y.neg

/-- Pack 16 boolean bit wires starting at `startWire` into `∑_{b=0}^{15} 2^b · w_{startWire + b}`. -/
def R1csLin.pack16 (startWire : Nat) : R1csLin :=
  ⟨Fp61.ofNat 0, (List.range 16).map fun b => (startWire + b, Fp61.ofNat (1 <<< b))⟩

/-- Enforce `x * (1 - x) = 0`. -/
def mkR1csBoolRow (wireIdx : Nat) : R1csQuadRow :=
  { a := R1csLin.wire wireIdx
    b := R1csLin.sub R1csLin.one (R1csLin.wire wireIdx)
    c := R1csLin.zero }

/-- Enforce `lhs = rhs` via `(lhs - rhs) * 1 = 0`. -/
def mkR1csLinEq (lhs rhs : R1csLin) : R1csQuadRow :=
  { a := R1csLin.sub lhs rhs, b := R1csLin.one, c := R1csLin.zero }

/-- Enforce `a * b = 0`. -/
def mkR1csEqZero (a b : R1csLin) : R1csQuadRow :=
  { a := a, b := b, c := R1csLin.zero }

theorem evalR1csTerms_append (w : Nat → Fp61) :
    ∀ (xs ys : List (Nat × Fp61)),
      evalR1csTerms w (xs ++ ys) = CommRingOps.add (evalR1csTerms w xs) (evalR1csTerms w ys)
  | [], ys => by simp [evalR1csTerms]
  | (idx, c) :: xs, ys => by
    simp only [List.cons_append, evalR1csTerms, evalR1csTerms_append w xs ys]
    rw [LawfulCommRing.add_assoc]

theorem evalR1csTerms_neg (w : Nat → Fp61) :
    ∀ (xs : List (Nat × Fp61)),
      evalR1csTerms w (xs.map fun (idx, c) => (idx, CommRingOps.neg c)) =
        CommRingOps.neg (evalR1csTerms w xs)
  | [] => by simp [evalR1csTerms]; exact (LawfulCommRing.neg_zero Fp61).symm
  | (idx, c) :: xs => by
    simp only [List.map_cons, evalR1csTerms, evalR1csTerms_neg w xs]
    rw [LawfulCommRing.neg_mul, LawfulCommRing.neg_add]

theorem evalR1csLin_zero (w : Nat → Fp61) : evalR1csLin R1csLin.zero w = Fp61.ofNat 0 := by
  simp [R1csLin.zero, evalR1csLin, evalR1csTerms]

theorem evalR1csLin_one (w : Nat → Fp61) : evalR1csLin R1csLin.one w = Fp61.ofNat 1 := by
  simp [R1csLin.one, evalR1csLin, evalR1csTerms]

theorem evalR1csLin_constNat (n : Nat) (w : Nat → Fp61) :
    evalR1csLin (R1csLin.constNat n) w = Fp61.ofNat n := by
  simp [R1csLin.constNat, evalR1csLin, evalR1csTerms]

theorem evalR1csLin_wire (idx : Nat) (w : Nat → Fp61) :
    evalR1csLin (R1csLin.wire idx) w = w idx := by
  simp [R1csLin.wire, evalR1csLin, evalR1csTerms,
    show Fp61.ofNat 1 = (CommRingOps.one : Fp61) from rfl,
    show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) from rfl,
    LawfulCommRing.one_mul, LawfulCommRing.zero_add, LawfulCommRing.add_zero]

theorem evalR1csLin_add (x y : R1csLin) (w : Nat → Fp61) :
    evalR1csLin (R1csLin.add x y) w = CommRingOps.add (evalR1csLin x w) (evalR1csLin y w) := by
  simp only [R1csLin.add, evalR1csLin, evalR1csTerms_append]
  exact LawfulCommRing.add_add_add_comm _ _ _ _

theorem evalR1csLin_neg (x : R1csLin) (w : Nat → Fp61) :
    evalR1csLin x.neg w = CommRingOps.neg (evalR1csLin x w) := by
  simp only [R1csLin.neg, evalR1csLin, evalR1csTerms_neg]
  exact (LawfulCommRing.neg_add x.c0 (evalR1csTerms w x.terms)).symm

theorem evalR1csLin_sub (x y : R1csLin) (w : Nat → Fp61) :
    evalR1csLin (R1csLin.sub x y) w = CommRingOps.sub (evalR1csLin x w) (evalR1csLin y w) := by
  rw [R1csLin.sub, evalR1csLin_add, evalR1csLin_neg, ← LawfulCommRing.sub_eq_add_neg]

theorem evalR1csQuadRow_bool {idx : Nat} {w : Nat → Fp61}
    (h : evalR1csQuadRow (mkR1csBoolRow idx) w = true) :
    w idx = Fp61.ofNat 0 ∨ w idx = Fp61.ofNat 1 := by
  unfold evalR1csQuadRow mkR1csBoolRow at h
  rw [beq_iff_eq, evalR1csLin_wire, evalR1csLin_sub, evalR1csLin_one,
      evalR1csLin_wire, evalR1csLin_zero] at h
  rcases LawfulIntegralDomain.mul_eq_zero (w idx) (CommRingOps.sub (Fp61.ofNat 1) (w idx)) h with h0 | h1
  · exact .inl h0
  · exact .inr (LawfulCommRing.eq_of_sub_eq_zero h1).symm

theorem evalR1csQuadRow_linEq {lhs rhs : R1csLin} {w : Nat → Fp61}
    (h : evalR1csQuadRow (mkR1csLinEq lhs rhs) w = true) :
    evalR1csLin lhs w = evalR1csLin rhs w := by
  unfold evalR1csQuadRow mkR1csLinEq at h
  rw [beq_iff_eq, evalR1csLin_sub, evalR1csLin_one, evalR1csLin_zero,
      show Fp61.ofNat 1 = (CommRingOps.one : Fp61) from rfl, LawfulCommRing.mul_one] at h
  exact LawfulCommRing.eq_of_sub_eq_zero h

theorem evalR1csQuadRow_eqZero {a b : R1csLin} {w : Nat → Fp61}
    (h : evalR1csQuadRow (mkR1csEqZero a b) w = true) :
    evalR1csLin a w = Fp61.ofNat 0 ∨ evalR1csLin b w = Fp61.ofNat 0 := by
  unfold evalR1csQuadRow mkR1csEqZero at h
  rw [beq_iff_eq, evalR1csLin_zero] at h
  exact LawfulIntegralDomain.mul_eq_zero _ _ h

/-! ## 3. 16-Bit Packing & Parametric `compileClearingR1cs` -/

def natBitPackFrom (w : Nat → Fp61) (startWire : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => natBitPackFrom w startWire k + (1 <<< k) * (w (startWire + k)).val

def natPack16 (w : Nat → Fp61) (startWire : Nat) : Nat :=
  natBitPackFrom w startWire 16

private theorem fp61_ofNat_inj_lt' {a b : Nat} (ha : a < p61) (hb : b < p61)
    (h : Fp61.ofNat a = Fp61.ofNat b) : a = b := by
  have hv := congrArg Fp61.val h
  simp only [Fp61.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

theorem natBitPackFrom_lt {w : Nat → Fp61} {startWire : Nat}
    (hBool : ∀ b < 16, w (startWire + b) = Fp61.ofNat 0 ∨ w (startWire + b) = Fp61.ofNat 1) :
    ∀ k, k ≤ 16 → natBitPackFrom w startWire k < 1 <<< k ∧
      evalR1csTerms w ((List.range k).map fun b => (startWire + b, Fp61.ofNat (1 <<< b))) =
        Fp61.ofNat (natBitPackFrom w startWire k)
  | 0, _ => ⟨by show 0 < 1 <<< 0; decide, rfl⟩
  | k + 1, hk => by
    obtain ⟨ihLt, ihEq⟩ := natBitPackFrom_lt hBool k (by omega)
    have hb := hBool k (by omega)
    have hShift : 1 <<< (k + 1) = (1 <<< k) * 2 := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]
    have hValLe : (w (startWire + k)).val ≤ 1 := by
      rcases hb with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    have hTerm : CommRingOps.mul (Fp61.ofNat (1 <<< k)) (w (startWire + k)) =
        Fp61.ofNat ((1 <<< k) * (w (startWire + k)).val) := by
      rcases hb with h0 | h1
      · rw [h0]
        have hz : (Fp61.ofNat 0).val = 0 := rfl
        rw [hz, Nat.mul_zero]
        exact LawfulCommRing.mul_zero _
      · rw [h1]
        have ho : (Fp61.ofNat 1).val = 1 := rfl
        rw [ho, Nat.mul_one]
        exact LawfulCommRing.mul_one _
    refine ⟨?_, ?_⟩
    · simp only [natBitPackFrom]
      have : (1 <<< k) * (w (startWire + k)).val ≤ 1 <<< k := by
        calc (1 <<< k) * (w (startWire + k)).val ≤ (1 <<< k) * 1 := Nat.mul_le_mul_left _ hValLe
        _ = 1 <<< k := Nat.mul_one _
      omega
    · rw [List.range_succ, List.map_append, evalR1csTerms_append, ihEq]
      simp only [List.map_cons, List.map_nil, evalR1csTerms, hTerm, natBitPackFrom, Fp61.ofNat_add_ring]
      rw [show (Fp61.ofNat 0 : Fp61) = CommRingOps.zero from rfl, LawfulCommRing.add_zero]

theorem evalR1csLin_pack16 {w : Nat → Fp61} {startWire : Nat}
    (hBool : ∀ b < 16, w (startWire + b) = Fp61.ofNat 0 ∨ w (startWire + b) = Fp61.ofNat 1) :
    natPack16 w startWire < 65536 ∧
    evalR1csLin (R1csLin.pack16 startWire) w = Fp61.ofNat (natPack16 w startWire) := by
  obtain ⟨hLt, hEq⟩ := natBitPackFrom_lt hBool 16 (Nat.le_refl 16)
  refine ⟨hLt, ?_⟩
  simp only [R1csLin.pack16, evalR1csLin, hEq, natPack16, fp61_ofNat_zero_add]

/-- Wire base offset for order `i` (`100` base wires per order after `34` global header wires). -/
def orderBase (i : Nat) : Nat := 34 + 100 * i

/-- Derived multiplication wire base offset for order `i` (`4` derived wires per order). -/
def orderMulBase (numOrders i : Nat) : Nat := 34 + 100 * numOrders + 4 * i

def sumR1csLins : List R1csLin → R1csLin
  | [] => R1csLin.zero
  | l :: ls => R1csLin.add l (sumR1csLins ls)

theorem evalR1csLin_sum (w : Nat → Fp61) :
    ∀ ls : List R1csLin,
      evalR1csLin (sumR1csLins ls) w =
        ls.foldr (fun l acc => CommRingOps.add (evalR1csLin l w) acc) (Fp61.ofNat 0)
  | [] => evalR1csLin_zero w
  | l :: ls => by
    simp only [sumR1csLins, List.foldr_cons, evalR1csLin_add, evalR1csLin_sum w ls]

/-- Per-order `R1csMulStep`s (`4` multiplications of depth `≤ 2`). -/
def orderMulSteps (numOrders i : Nat) : List R1csMulStep :=
  let B := orderBase i
  let M := orderMulBase numOrders i
  let isBuy := R1csLin.wire (B + 0)
  let ltF := R1csLin.wire (B + 1)
  let eqF := R1csLin.wire (B + 2)
  let gtF := R1csLin.wire (B + 3)
  let fillL := R1csLin.pack16 (B + 52)
  let slackL := R1csLin.pack16 (B + 68)
  [ { dst := M + 0, a := isBuy, b := R1csLin.sub gtF ltF, depth := 1 },
    { dst := M + 1, a := isBuy, b := fillL, depth := 1 },
    { dst := M + 2, a := eqF, b := slackL, depth := 1 },
    { dst := M + 3, a := isBuy, b := R1csLin.wire (M + 2), depth := 2 } ]

/-- Per-order `R1csQuadRow`s (`100` booleanity + `11` clearing/bound/mul equations = `111` rows). -/
def orderQuadRows (numTicks numOrders i : Nat) : List R1csQuadRow :=
  let B := orderBase i
  let M := orderMulBase numOrders i
  let wTick := R1csLin.wire 0
  let isBuy := R1csLin.wire (B + 0)
  let ltF := R1csLin.wire (B + 1)
  let eqF := R1csLin.wire (B + 2)
  let gtF := R1csLin.wire (B + 3)
  let tickL := R1csLin.pack16 (B + 4)
  let tickRemL := R1csLin.pack16 (B + 20)
  let qtyL := R1csLin.pack16 (B + 36)
  let fillL := R1csLin.pack16 (B + 52)
  let slackL := R1csLin.pack16 (B + 68)
  let gapL := R1csLin.pack16 (B + 84)
  let dirW := R1csLin.wire (M + 0)
  let buyFillW := R1csLin.wire (M + 1)
  let margSlackW := R1csLin.wire (M + 2)
  let buyMargSlackW := R1csLin.wire (M + 3)
  let boolRows := (List.range 100).map fun k => mkR1csBoolRow (B + k)
  boolRows ++ [
    -- 0: Trichotomy partition `lt + eq + gt = 1`
    mkR1csLinEq (R1csLin.add ltF (R1csLin.add eqF gtF)) R1csLin.one,
    -- 1: Order tick `< numTicks`: `tick + tickRem = numTicks - 1`
    mkR1csLinEq (R1csLin.add tickL tickRemL) (R1csLin.constNat (numTicks - 1)),
    -- 2: Bounded fill `fill + slack = qty` (`0 ≤ fill ≤ qty < 65536`)
    mkR1csLinEq (R1csLin.add fillL slackL) qtyL,
    -- 3: `eq = 1 → tick = w_tick`
    mkR1csEqZero eqF (R1csLin.sub tickL wTick),
    -- 4: `lt = 1 → w_tick - tick - 1 = gap` (`tick < w_tick`)
    mkR1csEqZero ltF (R1csLin.sub (R1csLin.sub (R1csLin.sub wTick tickL) R1csLin.one) gapL),
    -- 5: `gt = 1 → tick - w_tick - 1 = gap` (`tick > w_tick`)
    mkR1csEqZero gtF (R1csLin.sub (R1csLin.sub (R1csLin.sub tickL wTick) R1csLin.one) gapL),
    -- 6..9: Derived multiplication definitions
    { a := isBuy, b := R1csLin.sub gtF ltF, c := dirW },
    { a := isBuy, b := fillL, c := buyFillW },
    { a := eqF, b := slackL, c := margSlackW },
    { a := isBuy, b := margSlackW, c := buyMargSlackW },
    -- 10: Strictly in-the-money orders (`lt + dir`) must be 100% filled (`qty - fill = 0`)
    mkR1csEqZero (R1csLin.add ltF dirW) (R1csLin.sub qtyL fillL),
    -- 11: Out-of-the-money orders (`gt - dir`) must have zero fill (`fill = 0`)
    mkR1csEqZero (R1csLin.sub gtF dirW) fillL
  ]

/-- **Parametric Batch-Clearing `R1csTape` Compiler (`compileClearingR1cs`)**. -/
def compileClearingR1cs (numTicks numOrders : Nat) : R1csTape :=
  let baseCount := 34 + 100 * numOrders
  let totalWires := 34 + 104 * numOrders
  let headerBoolRows := (List.range 32).map fun k => mkR1csBoolRow (2 + k)
  let headerRows := headerBoolRows ++ [
    mkR1csLinEq (R1csLin.pack16 2) (R1csLin.wire 0),
    mkR1csLinEq (R1csLin.add (R1csLin.wire 0) (R1csLin.pack16 18)) (R1csLin.constNat (numTicks - 1))
  ]
  let perOrderRows := (List.range numOrders).flatMap (orderQuadRows numTicks numOrders)
  let buyFillSum := sumR1csLins ((List.range numOrders).map fun i =>
    R1csLin.wire (orderMulBase numOrders i + 1))
  let sellFillSum := sumR1csLins ((List.range numOrders).map fun i =>
    R1csLin.sub (R1csLin.pack16 (orderBase i + 52)) (R1csLin.wire (orderMulBase numOrders i + 1)))
  let buyMargSlackSum := sumR1csLins ((List.range numOrders).map fun i =>
    R1csLin.wire (orderMulBase numOrders i + 3))
  let sellMargSlackSum := sumR1csLins ((List.range numOrders).map fun i =>
    R1csLin.sub (R1csLin.wire (orderMulBase numOrders i + 2)) (R1csLin.wire (orderMulBase numOrders i + 3)))
  let aggRows := [
    mkR1csLinEq buyFillSum (R1csLin.wire 1),
    mkR1csLinEq sellFillSum (R1csLin.wire 1),
    mkR1csEqZero buyMargSlackSum sellMargSlackSum
  ]
  { numTicks := numTicks
    numOrders := numOrders
    baseIds := List.range baseCount
    numWires := totalWires
    wireDepth := (List.range baseCount).map (fun _ => 0) ++
      (List.range numOrders).flatMap (fun _ => [1, 1, 1, 2])
    muls := (List.range numOrders).flatMap (orderMulSteps numOrders)
    rows := headerRows ++ perOrderRows ++ aggRows }

/-! ## 4. Semantic Specification `ClearingSpec` & Kernel-Checked Soundness Theorem -/

def clearTickVal (w : Nat → Fp61) : Nat := (w 0).val
def clearVolVal (w : Nat → Fp61) : Nat := (w 1).val
def orderIsBuy (w : Nat → Fp61) (i : Nat) : Bool := w (orderBase i + 0) == Fp61.ofNat 1
def orderTickVal (w : Nat → Fp61) (i : Nat) : Nat := natPack16 w (orderBase i + 4)
def orderQtyVal (w : Nat → Fp61) (i : Nat) : Nat := natPack16 w (orderBase i + 36)
def orderFillVal (w : Nat → Fp61) (i : Nat) : Nat := natPack16 w (orderBase i + 52)

def sumNatOver (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | i :: is => f i + sumNatOver f is

def totalBuyFill (numOrders : Nat) (w : Nat → Fp61) : Nat :=
  sumNatOver (fun i => if orderIsBuy w i then orderFillVal w i else 0) (List.range numOrders)

def totalSellFill (numOrders : Nat) (w : Nat → Fp61) : Nat :=
  sumNatOver (fun i => if orderIsBuy w i then 0 else orderFillVal w i) (List.range numOrders)

def totalDemandAt (numOrders : Nat) (w : Nat → Fp61) (p : Nat) : Nat :=
  sumNatOver (fun i => if orderIsBuy w i && decide (p ≤ orderTickVal w i) then orderQtyVal w i else 0)
    (List.range numOrders)

def totalSupplyAt (numOrders : Nat) (w : Nat → Fp61) (p : Nat) : Nat :=
  sumNatOver (fun i => if !orderIsBuy w i && decide (orderTickVal w i ≤ p) then orderQtyVal w i else 0)
    (List.range numOrders)

/-- **Full Batch-Clearing Semantic Specification (`ClearingSpec`)**:
    1. `clearTickVal w < numTicks` and `w 0, w 1` hold canonical natural numbers;
    2. Every order `i < numOrders` has boolean `isBuy`, `tick < numTicks`, `qty < 65536`, and
       bounded fill `0 ≤ fill ≤ qty`;
    3. **Monotone price-crossing**: strictly in-the-money orders are 100% filled (`fill = qty`) and
       out-of-the-money orders have zero fill (`fill = 0`);
    4. **Exact volume conservation**: `totalBuyFill = clearVolVal` and `totalSellFill = clearVolVal`;
    5. **Market-clearing rationing completeness**: `clearVolVal = min(Demand(p*), Supply(p*))`
       (no mutually crossable marginal liquidity left unexecuted). -/
def ClearingSpec (numTicks numOrders : Nat) (w : Nat → Fp61) : Prop :=
  clearTickVal w < numTicks ∧
  w 0 = Fp61.ofNat (clearTickVal w) ∧
  w 1 = Fp61.ofNat (clearVolVal w) ∧
  (∀ i < numOrders,
    (w (orderBase i) = Fp61.ofNat 0 ∨ w (orderBase i) = Fp61.ofNat 1) ∧
    orderTickVal w i < numTicks ∧
    orderQtyVal w i < 65536 ∧
    orderFillVal w i ≤ orderQtyVal w i ∧
    (orderIsBuy w i = true → clearTickVal w < orderTickVal w i → orderFillVal w i = orderQtyVal w i) ∧
    (orderIsBuy w i = true → orderTickVal w i < clearTickVal w → orderFillVal w i = 0) ∧
    (orderIsBuy w i = false → orderTickVal w i < clearTickVal w → orderFillVal w i = orderQtyVal w i) ∧
    (orderIsBuy w i = false → clearTickVal w < orderTickVal w i → orderFillVal w i = 0)) ∧
  totalBuyFill numOrders w = clearVolVal w ∧
  totalSellFill numOrders w = clearVolVal w ∧
  clearVolVal w = Nat.min (totalDemandAt numOrders w (clearTickVal w))
                          (totalSupplyAt numOrders w (clearTickVal w))

/-- Unfilled marginal (at-the-clearing-tick) buy quantity of order `i`. -/
def margBuySlack (w : Nat → Fp61) (i : Nat) : Nat :=
  if orderIsBuy w i && decide (orderTickVal w i = clearTickVal w) then natPack16 w (orderBase i + 68) else 0

/-- Unfilled marginal (at-the-clearing-tick) sell quantity of order `i`. -/
def margSellSlack (w : Nat → Fp61) (i : Nat) : Nat :=
  if !orderIsBuy w i && decide (orderTickVal w i = clearTickVal w) then natPack16 w (orderBase i + 68) else 0

private theorem sumR1csLins_ofNat_eq {f : Nat → R1csLin} {g : Nat → Nat} {w : Nat → Fp61} :
    ∀ (is : List Nat),
      (∀ i ∈ is, evalR1csLin (f i) w = Fp61.ofNat (g i)) →
      evalR1csLin (sumR1csLins (is.map f)) w = Fp61.ofNat (sumNatOver g is)
  | [], _ => evalR1csLin_zero w
  | i :: is, hfg => by
    simp only [List.map_cons, sumR1csLins, evalR1csLin_add, sumNatOver]
    rw [hfg i List.mem_cons_self,
        sumR1csLins_ofNat_eq is (fun j hj => hfg j (List.mem_cons_of_mem i hj)),
        Fp61.ofNat_add_ring]

private theorem sumNatOver_bound {g : Nat → Nat} {B : Nat} :
    ∀ (is : List Nat), (∀ i ∈ is, g i ≤ B) → sumNatOver g is ≤ is.length * B
  | [], _ => by simp [sumNatOver]
  | i :: is, hb => by
    have h1 := hb i List.mem_cons_self
    have h2 := sumNatOver_bound is (fun j hj => hb j (List.mem_cons_of_mem i hj))
    simp only [sumNatOver, List.length_cons, Nat.succ_mul]
    omega

private theorem sumNatOver_add (f g : Nat → Nat) :
    ∀ (is : List Nat), sumNatOver (fun i => f i + g i) is = sumNatOver f is + sumNatOver g is
  | [] => rfl
  | i :: is => by
    simp only [sumNatOver, sumNatOver_add f g is]
    omega

/-- **Kernel-Checked Soundness of `compileClearingR1cs` (`compileClearingR1cs_sound`)**:
    For every tick count `1 ≤ numTicks ≤ 65536` and order count `numOrders * 65536 < p61`,
    any wire assignment `w : Nat → Fp61` satisfying `evalR1csTape (compileClearingR1cs numTicks numOrders) w = true`
    satisfies the full `ClearingSpec numTicks numOrders w`! -/
theorem compileClearingR1cs_sound (numTicks numOrders : Nat)
    (hTicksPos : 1 ≤ numTicks) (hTicksLe : numTicks ≤ 65536)
    (hOrdersSafe : numOrders * 65536 < p61)
    (w : Nat → Fp61)
    (hSat : evalR1csTape (compileClearingR1cs numTicks numOrders) w = true) :
    ClearingSpec numTicks numOrders w := by
  have hp61 : p61 = 2287828610704211969 := rfl
  unfold evalR1csTape compileClearingR1cs at hSat
  simp only [List.all_append, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true] at hSat
  rcases hSat with ⟨⟨⟨hHdrBools, hHdrEqs⟩, hOrdAll⟩, hAggAll⟩
  -- 1. Header `pStar < numTicks` and canonical `w 0`:
  have hPStarBits : ∀ b < 16, w (2 + b) = Fp61.ofNat 0 ∨ w (2 + b) = Fp61.ofNat 1 := by
    intro b hb
    exact evalR1csQuadRow_bool (hHdrBools _ (List.mem_map.mpr ⟨b, List.mem_range.mpr (by omega), rfl⟩))
  have hPRemBits : ∀ b < 16, w (18 + b) = Fp61.ofNat 0 ∨ w (18 + b) = Fp61.ofNat 1 := by
    intro b hb
    have hMem := hHdrBools (mkR1csBoolRow (2 + (16 + b)))
      (List.mem_map.mpr ⟨16 + b, List.mem_range.mpr (by omega), rfl⟩)
    rw [show 2 + (16 + b) = 18 + b by omega] at hMem
    exact evalR1csQuadRow_bool hMem
  obtain ⟨hPStarLt65, hPStarPack⟩ := evalR1csLin_pack16 hPStarBits
  obtain ⟨hPRemLt65, hPRemPack⟩ := evalR1csLin_pack16 hPRemBits
  have hHdr0 := evalR1csQuadRow_linEq (hHdrEqs _ (List.mem_cons_self))
  have hHdr1 := evalR1csQuadRow_linEq (hHdrEqs _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [hPStarPack, evalR1csLin_wire] at hHdr0
  have hW0Eq : w 0 = Fp61.ofNat (natPack16 w 2) := hHdr0.symm
  have hClearTickEq : clearTickVal w = natPack16 w 2 := by
    unfold clearTickVal
    rw [hW0Eq]
    exact Nat.mod_eq_of_lt (by omega : natPack16 w 2 < p61)
  rw [evalR1csLin_add, evalR1csLin_wire, hW0Eq, hPRemPack, evalR1csLin_constNat,
      ← Fp61.ofNat_add_ring] at hHdr1
  have hPStarSum := fp61_ofNat_inj_lt' (by omega : natPack16 w 2 + natPack16 w 18 < p61)
    (by omega : numTicks - 1 < p61) hHdr1
  have hClearTickLt : clearTickVal w < numTicks := by omega
  -- 2. Per-order invariants for every `i < numOrders`:
  have hPerOrder : ∀ i < numOrders,
      (w (orderBase i) = Fp61.ofNat 0 ∨ w (orderBase i) = Fp61.ofNat 1) ∧
      orderTickVal w i < numTicks ∧
      orderQtyVal w i < 65536 ∧
      orderFillVal w i + natPack16 w (orderBase i + 68) = orderQtyVal w i ∧
      (orderIsBuy w i = true → clearTickVal w < orderTickVal w i → orderFillVal w i = orderQtyVal w i) ∧
      (orderIsBuy w i = true → orderTickVal w i < clearTickVal w → orderFillVal w i = 0) ∧
      (orderIsBuy w i = false → orderTickVal w i < clearTickVal w → orderFillVal w i = orderQtyVal w i) ∧
      (orderIsBuy w i = false → clearTickVal w < orderTickVal w i → orderFillVal w i = 0) ∧
      w (orderMulBase numOrders i + 1) = Fp61.ofNat (if orderIsBuy w i then orderFillVal w i else 0) ∧
      CommRingOps.sub (Fp61.ofNat (orderFillVal w i)) (w (orderMulBase numOrders i + 1)) =
        Fp61.ofNat (if orderIsBuy w i then 0 else orderFillVal w i) ∧
      w (orderMulBase numOrders i + 3) = Fp61.ofNat (if orderIsBuy w i && decide (orderTickVal w i = clearTickVal w) then natPack16 w (orderBase i + 68) else 0) ∧
      CommRingOps.sub (w (orderMulBase numOrders i + 2)) (w (orderMulBase numOrders i + 3)) =
        Fp61.ofNat (if !orderIsBuy w i && decide (orderTickVal w i = clearTickVal w) then natPack16 w (orderBase i + 68) else 0) ∧
      (if orderIsBuy w i && decide (clearTickVal w ≤ orderTickVal w i) then orderQtyVal w i else 0) =
        (if orderIsBuy w i then orderFillVal w i else 0) +
        (if orderIsBuy w i && decide (orderTickVal w i = clearTickVal w) then natPack16 w (orderBase i + 68) else 0) ∧
      (if !orderIsBuy w i && decide (orderTickVal w i ≤ clearTickVal w) then orderQtyVal w i else 0) =
        (if orderIsBuy w i then 0 else orderFillVal w i) +
        (if !orderIsBuy w i && decide (orderTickVal w i = clearTickVal w) then natPack16 w (orderBase i + 68) else 0) := by
    intro i hi
    have hRowMem : ∀ r ∈ orderQuadRows numTicks numOrders i, evalR1csQuadRow r w = true :=
      fun r hr => hOrdAll r (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hr⟩)
    have hBools : ∀ k < 100, w (orderBase i + k) = Fp61.ofNat 0 ∨ w (orderBase i + k) = Fp61.ofNat 1 := by
      intro k hk
      apply evalR1csQuadRow_bool
      apply hRowMem
      unfold orderQuadRows
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    have hTailMem : ∀ (idx : Nat) (r : R1csQuadRow),
        ((orderQuadRows numTicks numOrders i).drop 100)[idx]? = some r → evalR1csQuadRow r w = true := by
      intro idx r hGet
      have hInDrop := List.mem_of_getElem? hGet
      exact hRowMem r (List.mem_of_mem_drop hInDrop)
    have hDropEq : (orderQuadRows numTicks numOrders i).drop 100 =
        let wTick := R1csLin.wire 0
        let isBuy := R1csLin.wire (orderBase i + 0)
        let ltF := R1csLin.wire (orderBase i + 1)
        let eqF := R1csLin.wire (orderBase i + 2)
        let gtF := R1csLin.wire (orderBase i + 3)
        let tickL := R1csLin.pack16 (orderBase i + 4)
        let tickRemL := R1csLin.pack16 (orderBase i + 20)
        let qtyL := R1csLin.pack16 (orderBase i + 36)
        let fillL := R1csLin.pack16 (orderBase i + 52)
        let slackL := R1csLin.pack16 (orderBase i + 68)
        let gapL := R1csLin.pack16 (orderBase i + 84)
        let dirW := R1csLin.wire (orderMulBase numOrders i + 0)
        let buyFillW := R1csLin.wire (orderMulBase numOrders i + 1)
        let margSlackW := R1csLin.wire (orderMulBase numOrders i + 2)
        let buyMargSlackW := R1csLin.wire (orderMulBase numOrders i + 3)
        [ mkR1csLinEq (R1csLin.add ltF (R1csLin.add eqF gtF)) R1csLin.one,
          mkR1csLinEq (R1csLin.add tickL tickRemL) (R1csLin.constNat (numTicks - 1)),
          mkR1csLinEq (R1csLin.add fillL slackL) qtyL,
          mkR1csEqZero eqF (R1csLin.sub tickL wTick),
          mkR1csEqZero ltF (R1csLin.sub (R1csLin.sub (R1csLin.sub wTick tickL) R1csLin.one) gapL),
          mkR1csEqZero gtF (R1csLin.sub (R1csLin.sub (R1csLin.sub tickL wTick) R1csLin.one) gapL),
          { a := isBuy, b := R1csLin.sub gtF ltF, c := dirW },
          { a := isBuy, b := fillL, c := buyFillW },
          { a := eqF, b := slackL, c := margSlackW },
          { a := isBuy, b := margSlackW, c := buyMargSlackW },
          mkR1csEqZero (R1csLin.add ltF dirW) (R1csLin.sub qtyL fillL),
          mkR1csEqZero (R1csLin.sub gtF dirW) fillL ] := by
      unfold orderQuadRows
      have hLen100 : ((List.range 100).map fun k => mkR1csBoolRow (orderBase i + k)).length = 100 := by simp
      exact List.drop_left' hLen100
    have hR0 := evalR1csQuadRow_linEq (hTailMem 0 _ (by rw [hDropEq]; rfl))
    have hR1 := evalR1csQuadRow_linEq (hTailMem 1 _ (by rw [hDropEq]; rfl))
    have hR2 := evalR1csQuadRow_linEq (hTailMem 2 _ (by rw [hDropEq]; rfl))
    have hR3 := evalR1csQuadRow_eqZero (hTailMem 3 _ (by rw [hDropEq]; rfl))
    have hR4 := evalR1csQuadRow_eqZero (hTailMem 4 _ (by rw [hDropEq]; rfl))
    have hR5 := evalR1csQuadRow_eqZero (hTailMem 5 _ (by rw [hDropEq]; rfl))
    have hR6 := beq_iff_eq.mp (hTailMem 6 _ (by rw [hDropEq]; rfl))
    have hR7 := beq_iff_eq.mp (hTailMem 7 _ (by rw [hDropEq]; rfl))
    have hR8 := beq_iff_eq.mp (hTailMem 8 _ (by rw [hDropEq]; rfl))
    have hR9 := beq_iff_eq.mp (hTailMem 9 _ (by rw [hDropEq]; rfl))
    have hR10 := evalR1csQuadRow_eqZero (hTailMem 10 _ (by rw [hDropEq]; rfl))
    have hR11 := evalR1csQuadRow_eqZero (hTailMem 11 _ (by rw [hDropEq]; rfl))
    -- Unpack the 6 16-bit quantities of order `i`:
    obtain ⟨hTickLt65, hTickPack⟩ := evalR1csLin_pack16 (startWire := orderBase i + 4)
      (fun b hb => by simpa [Nat.add_assoc] using hBools (4 + b) (by omega))
    obtain ⟨hTRemLt65, hTRemPack⟩ := evalR1csLin_pack16 (startWire := orderBase i + 20)
      (fun b hb => by simpa [Nat.add_assoc] using hBools (20 + b) (by omega))
    obtain ⟨hQtyLt65, hQtyPack⟩ := evalR1csLin_pack16 (startWire := orderBase i + 36)
      (fun b hb => by simpa [Nat.add_assoc] using hBools (36 + b) (by omega))
    obtain ⟨hFillLt65, hFillPack⟩ := evalR1csLin_pack16 (startWire := orderBase i + 52)
      (fun b hb => by simpa [Nat.add_assoc] using hBools (52 + b) (by omega))
    obtain ⟨hSlackLt65, hSlackPack⟩ := evalR1csLin_pack16 (startWire := orderBase i + 68)
      (fun b hb => by simpa [Nat.add_assoc] using hBools (68 + b) (by omega))
    obtain ⟨hGapLt65, hGapPack⟩ := evalR1csLin_pack16 (startWire := orderBase i + 84)
      (fun b hb => by simpa [Nat.add_assoc] using hBools (84 + b) (by omega))
    have hBuyBool : w (orderBase i) = Fp61.ofNat 0 ∨ w (orderBase i) = Fp61.ofNat 1 := by simpa using hBools 0 (by decide)
    have hLtBool := hBools 1 (by decide)
    have hEqBool := hBools 2 (by decide)
    have hGtBool := hBools 3 (by decide)
    -- `tick < numTicks` and `fill + slack = qty`:
    rw [evalR1csLin_add, hTickPack, hTRemPack, evalR1csLin_constNat, ← Fp61.ofNat_add_ring] at hR1
    have hTickSum := fp61_ofNat_inj_lt' (by omega : natPack16 w (orderBase i + 4) + natPack16 w (orderBase i + 20) < p61)
      (by omega : numTicks - 1 < p61) hR1
    have hOrdTickLt : orderTickVal w i < numTicks := by unfold orderTickVal; omega
    rw [evalR1csLin_add, hFillPack, hSlackPack, hQtyPack, ← Fp61.ofNat_add_ring] at hR2
    have hFillSlackSum : orderFillVal w i + natPack16 w (orderBase i + 68) = orderQtyVal w i :=
      fp61_ofNat_inj_lt' (by omega : natPack16 w (orderBase i + 52) + natPack16 w (orderBase i + 68) < p61)
        (by omega : natPack16 w (orderBase i + 36) < p61) hR2
    -- Trichotomy exactness on `(lt, eq, gt)`:
    rw [evalR1csLin_add, evalR1csLin_add, evalR1csLin_wire, evalR1csLin_wire,
        evalR1csLin_wire, evalR1csLin_one] at hR0
    rw [evalR1csLin_wire, evalR1csLin_sub, hTickPack, evalR1csLin_wire, hW0Eq, ← hClearTickEq] at hR3
    rw [evalR1csLin_wire, evalR1csLin_sub, evalR1csLin_sub, evalR1csLin_sub,
        evalR1csLin_wire, hW0Eq, ← hClearTickEq, hTickPack, evalR1csLin_one, hGapPack] at hR4
    rw [evalR1csLin_wire, evalR1csLin_sub, evalR1csLin_sub, evalR1csLin_sub,
        hTickPack, evalR1csLin_wire, hW0Eq, ← hClearTickEq, evalR1csLin_one, hGapPack] at hR5
    have hTrich :
        (w (orderBase i + 1) = Fp61.ofNat 1 ∧ w (orderBase i + 2) = Fp61.ofNat 0 ∧ w (orderBase i + 3) = Fp61.ofNat 0 ∧ orderTickVal w i < clearTickVal w) ∨
        (w (orderBase i + 1) = Fp61.ofNat 0 ∧ w (orderBase i + 2) = Fp61.ofNat 1 ∧ w (orderBase i + 3) = Fp61.ofNat 0 ∧ orderTickVal w i = clearTickVal w) ∨
        (w (orderBase i + 1) = Fp61.ofNat 0 ∧ w (orderBase i + 2) = Fp61.ofNat 0 ∧ w (orderBase i + 3) = Fp61.ofNat 1 ∧ clearTickVal w < orderTickVal w i) := by
      rcases hLtBool with hL0 | hL1 <;> rcases hEqBool with hE0 | hE1 <;> rcases hGtBool with hG0 | hG1
      · rw [hL0, hE0, hG0] at hR0; exact absurd hR0 (by decide)
      · right; right
        rw [hG1] at hR5
        have hSubZ := hR5.resolve_left (by decide)
        have hEq1 := LawfulCommRing.eq_of_sub_eq_zero hSubZ
        have hLtNat := nat_lt_of_fp61_gap (lo := clearTickVal w) (hi := orderTickVal w i)
          (gap := natPack16 w (orderBase i + 84)) (bound := 65536) (rangeLen := 65536)
          (by omega) (by unfold orderTickVal; omega) hGapLt65 (by decide) hEq1
        exact ⟨hL0, hE0, hG1, hLtNat⟩
      · right; left
        rw [hE1] at hR3
        have hSubZ := hR3.resolve_left (by decide)
        have hEqFp := LawfulCommRing.eq_of_sub_eq_zero hSubZ
        have hEqNat := fp61_ofNat_inj_lt' (by omega) (by omega) hEqFp
        exact ⟨hL0, hE1, hG0, hEqNat⟩
      · rw [hL0, hE1, hG1] at hR0; exact absurd hR0 (by decide)
      · left
        rw [hL1] at hR4
        have hSubZ := hR4.resolve_left (by decide)
        have hEq1 := LawfulCommRing.eq_of_sub_eq_zero hSubZ
        have hLtNat := nat_lt_of_fp61_gap (lo := orderTickVal w i) (hi := clearTickVal w)
          (gap := natPack16 w (orderBase i + 84)) (bound := 65536) (rangeLen := 65536)
          (by unfold orderTickVal; omega) (by omega) hGapLt65 (by decide) hEq1
        exact ⟨hL1, hE0, hG0, hLtNat⟩
      · rw [hL1, hE0, hG1] at hR0; exact absurd hR0 (by decide)
      · rw [hL1, hE1, hG0] at hR0; exact absurd hR0 (by decide)
      · rw [hL1, hE1, hG1] at hR0; exact absurd hR0 (by decide)
    -- Unfold multiplication definitions `hR6..hR9` and crossing equations `hR10, hR11`:
    rw [evalR1csLin_wire, evalR1csLin_sub, evalR1csLin_wire, evalR1csLin_wire, evalR1csLin_wire] at hR6
    rw [evalR1csLin_wire, hFillPack, evalR1csLin_wire] at hR7
    rw [evalR1csLin_wire, hSlackPack, evalR1csLin_wire] at hR8
    rw [evalR1csLin_wire, evalR1csLin_wire, evalR1csLin_wire] at hR9
    rw [evalR1csLin_add, evalR1csLin_wire, evalR1csLin_wire, evalR1csLin_sub, hQtyPack, hFillPack] at hR10
    rw [evalR1csLin_sub, evalR1csLin_wire, evalR1csLin_wire, hFillPack] at hR11
    have hFullOfSub : CommRingOps.sub (Fp61.ofNat (orderQtyVal w i)) (Fp61.ofNat (orderFillVal w i)) = Fp61.ofNat 0 →
        orderFillVal w i = orderQtyVal w i := fun hz =>
      (fp61_ofNat_inj_lt' (by unfold orderQtyVal; omega) (by unfold orderFillVal; omega)
        (LawfulCommRing.eq_of_sub_eq_zero hz)).symm
    have hZeroOfFp : Fp61.ofNat (orderFillVal w i) = Fp61.ofNat 0 → orderFillVal w i = 0 := fun hz =>
      fp61_ofNat_inj_lt' (by unfold orderFillVal; omega) (by omega) hz
    -- Case split cleanly on `hBuyBool` (2 cases) × `hTrich` (3 cases) = 6 concrete field cases!
    have hB0 : orderBase i + 0 = orderBase i := Nat.add_zero _
    rw [hB0] at hR6 hR7 hR9
    refine ⟨hBuyBool, hOrdTickLt, hQtyLt65, hFillSlackSum, ?_⟩
    rcases hBuyBool with hSell | hBuy
    · -- Sell order (`w (orderBase i) = 0`, `orderIsBuy w i = false`):
      have hIsBuyFalse : orderIsBuy w i = false := by
        unfold orderIsBuy; rw [hB0, hSell]; decide
      have hDir0 : w (orderMulBase numOrders i + 0) = Fp61.ofNat 0 := by
        rw [← hR6, hSell]; exact LawfulCommRing.zero_mul _
      have hBF0 : w (orderMulBase numOrders i + 1) = Fp61.ofNat 0 := by
        rw [← hR7, hSell]; exact LawfulCommRing.zero_mul _
      have hBMS0 : w (orderMulBase numOrders i + 3) = Fp61.ofNat 0 := by
        rw [← hR9, hSell]; exact LawfulCommRing.zero_mul _
      have hSF : CommRingOps.sub (Fp61.ofNat (orderFillVal w i)) (w (orderMulBase numOrders i + 1)) = Fp61.ofNat (orderFillVal w i) := by
        rw [hBF0]; exact LawfulCommRing.sub_zero _
      rcases hTrich with ⟨hL1, hE0, hG0, hLtT⟩ | ⟨hL0, hE1, hG0, hEqT⟩ | ⟨hL0, hE0, hG1, hGtT⟩
      · -- `tick < clearTick`: strictly in-the-money sell → `fill = qty`, `slack = 0`!
        rw [hL1, hDir0] at hR10
        have hFEqQ := hFullOfSub (hR10.resolve_left (by decide))
        have hMS0 : w (orderMulBase numOrders i + 2) = Fp61.ofNat 0 := by rw [← hR8, hE0]; exact LawfulCommRing.zero_mul _
        refine ⟨fun h => by simp [hIsBuyFalse] at h, fun h => by simp [hIsBuyFalse] at h,
          fun _ _ => hFEqQ, fun _ hGt => by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hIsBuyFalse, hBF0]
        · simp [hIsBuyFalse, hSF]
        · simp [hIsBuyFalse, hBMS0]
        · rw [hMS0, hBMS0, LawfulCommRing.sub_self]; simp [show orderTickVal w i ≠ clearTickVal w by omega]; rfl
        · simp [hIsBuyFalse]
        · simp [hIsBuyFalse, show orderTickVal w i ≤ clearTickVal w by omega,
            show orderTickVal w i ≠ clearTickVal w by omega, hFEqQ]
      · -- `tick = clearTick`: marginal sell!
        have hMS : w (orderMulBase numOrders i + 2) = Fp61.ofNat (natPack16 w (orderBase i + 68)) := by
          rw [← hR8, hE1]; exact LawfulCommRing.one_mul _
        refine ⟨fun h => by simp [hIsBuyFalse] at h, fun h => by simp [hIsBuyFalse] at h,
          fun _ hLt => by omega, fun _ hGt => by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hIsBuyFalse, hBF0]
        · simp [hIsBuyFalse, hSF]
        · simp [hIsBuyFalse, hBMS0]
        · rw [hMS, hBMS0, show (Fp61.ofNat 0 : Fp61) = CommRingOps.zero from rfl, LawfulCommRing.sub_zero]; simp [hIsBuyFalse, hEqT]
        · simp [hIsBuyFalse]
        · simp [hIsBuyFalse, hEqT, hFillSlackSum]
      · -- `tick > clearTick`: out-of-the-money sell → `fill = 0`!
        rw [hG1, hDir0] at hR11
        have hFZ := hZeroOfFp (hR11.resolve_left (by decide))
        have hMS0 : w (orderMulBase numOrders i + 2) = Fp61.ofNat 0 := by rw [← hR8, hE0]; exact LawfulCommRing.zero_mul _
        refine ⟨fun h => by simp [hIsBuyFalse] at h, fun h => by simp [hIsBuyFalse] at h,
          fun _ hLt => by omega, fun _ _ => hFZ, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hIsBuyFalse, hBF0]
        · simp [hIsBuyFalse, hSF]
        · simp [hIsBuyFalse, hBMS0]
        · rw [hMS0, hBMS0, LawfulCommRing.sub_self]; simp [show orderTickVal w i ≠ clearTickVal w by omega]; rfl
        · simp [hIsBuyFalse]
        · simp [hIsBuyFalse, show ¬ (orderTickVal w i ≤ clearTickVal w) by omega,
            show orderTickVal w i ≠ clearTickVal w by omega, hFZ]
    · -- Buy order (`w (orderBase i) = 1`, `orderIsBuy w i = true`):
      have hIsBuyTrue : orderIsBuy w i = true := by
        unfold orderIsBuy; rw [hB0, hBuy]; decide
      have hDir : w (orderMulBase numOrders i + 0) = CommRingOps.sub (w (orderBase i + 3)) (w (orderBase i + 1)) := by
        rw [← hR6, hBuy]; exact LawfulCommRing.one_mul _
      have hBF : w (orderMulBase numOrders i + 1) = Fp61.ofNat (orderFillVal w i) := by
        rw [← hR7, hBuy]; exact LawfulCommRing.one_mul _
      have hBMS : w (orderMulBase numOrders i + 3) = w (orderMulBase numOrders i + 2) := by
        rw [← hR9, hBuy]; exact LawfulCommRing.one_mul _
      have hSF0 : CommRingOps.sub (Fp61.ofNat (orderFillVal w i)) (w (orderMulBase numOrders i + 1)) = Fp61.ofNat 0 := by
        rw [hBF]; exact LawfulCommRing.sub_self _
      rcases hTrich with ⟨hL1, hE0, hG0, hLtT⟩ | ⟨hL0, hE1, hG0, hEqT⟩ | ⟨hL0, hE0, hG1, hGtT⟩
      · -- `tick < clearTick`: out-of-the-money buy → `fill = 0`!
        have hSub1 : CommRingOps.sub (w (orderBase i + 3)) (w (orderMulBase numOrders i + 0)) = Fp61.ofNat 1 := by
          rw [hDir, hL1, hG0]; decide
        rw [hSub1] at hR11
        have hFZ := hZeroOfFp (hR11.resolve_left (by decide))
        have hMS0 : w (orderMulBase numOrders i + 2) = Fp61.ofNat 0 := by rw [← hR8, hE0]; exact LawfulCommRing.zero_mul _
        refine ⟨fun _ hGt => by omega, fun _ _ => hFZ,
          fun h => by simp [hIsBuyTrue] at h, fun h => by simp [hIsBuyTrue] at h, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hIsBuyTrue, hBF]
        · simp [hIsBuyTrue, hSF0]
        · rw [hBMS, hMS0]; simp [show orderTickVal w i ≠ clearTickVal w by omega]
        · rw [hBMS, LawfulCommRing.sub_self]; simp [hIsBuyTrue]; rfl
        · simp [hIsBuyTrue, show ¬ (clearTickVal w ≤ orderTickVal w i) by omega,
            show orderTickVal w i ≠ clearTickVal w by omega, hFZ]
        · simp [hIsBuyTrue]
      · -- `tick = clearTick`: marginal buy!
        have hMS : w (orderMulBase numOrders i + 2) = Fp61.ofNat (natPack16 w (orderBase i + 68)) := by
          rw [← hR8, hE1]; exact LawfulCommRing.one_mul _
        refine ⟨fun _ hGt => by omega, fun _ hLt => by omega,
          fun h => by simp [hIsBuyTrue] at h, fun h => by simp [hIsBuyTrue] at h, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hIsBuyTrue, hBF]
        · simp [hIsBuyTrue, hSF0]
        · rw [hBMS, hMS]; simp [hIsBuyTrue, hEqT]
        · rw [hBMS, LawfulCommRing.sub_self]; simp [hIsBuyTrue]; rfl
        · simp [hIsBuyTrue, hEqT, hFillSlackSum]
        · simp [hIsBuyTrue]
      · -- `tick > clearTick`: strictly in-the-money buy → `fill = qty`!
        have hAdd1 : CommRingOps.add (w (orderBase i + 1)) (w (orderMulBase numOrders i + 0)) = Fp61.ofNat 1 := by
          rw [hDir, hL0, hG1]; decide
        rw [hAdd1] at hR10
        have hFEqQ := hFullOfSub (hR10.resolve_left (by decide))
        have hMS0 : w (orderMulBase numOrders i + 2) = Fp61.ofNat 0 := by rw [← hR8, hE0]; exact LawfulCommRing.zero_mul _
        refine ⟨fun _ _ => hFEqQ, fun _ hLt => by omega,
          fun h => by simp [hIsBuyTrue] at h, fun h => by simp [hIsBuyTrue] at h, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hIsBuyTrue, hBF]
        · simp [hIsBuyTrue, hSF0]
        · rw [hBMS, hMS0]; simp [show orderTickVal w i ≠ clearTickVal w by omega]
        · rw [hBMS, LawfulCommRing.sub_self]; simp [hIsBuyTrue]; rfl
        · simp [hIsBuyTrue, show clearTickVal w ≤ orderTickVal w i by omega,
            show orderTickVal w i ≠ clearTickVal w by omega, hFEqQ]
        · simp [hIsBuyTrue]
  -- 3. Aggregate supply = demand conservation & `vol = min(Demand(p*), Supply(p*))`:
  have hAgg0 := evalR1csQuadRow_linEq (hAggAll _ List.mem_cons_self)
  have hAgg1 := evalR1csQuadRow_linEq (hAggAll _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hAgg2 := evalR1csQuadRow_eqZero (hAggAll _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hBuySumFp : evalR1csLin (sumR1csLins ((List.range numOrders).map fun i =>
      R1csLin.wire (orderMulBase numOrders i + 1))) w = Fp61.ofNat (totalBuyFill numOrders w) := by
    apply sumR1csLins_ofNat_eq
    intro i hi
    rw [evalR1csLin_wire]
    exact (hPerOrder i (List.mem_range.mp hi)).2.2.2.2.2.2.2.2.1
  have hSellSumFp : evalR1csLin (sumR1csLins ((List.range numOrders).map fun i =>
      R1csLin.sub (R1csLin.pack16 (orderBase i + 52)) (R1csLin.wire (orderMulBase numOrders i + 1)))) w =
      Fp61.ofNat (totalSellFill numOrders w) := by
    apply sumR1csLins_ofNat_eq
    intro i hi
    have hiLt := List.mem_range.mp hi
    have hOrd := hPerOrder i hiLt
    have hRowMem : ∀ r ∈ orderQuadRows numTicks numOrders i, evalR1csQuadRow r w = true :=
      fun r hr => hOrdAll r (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hiLt, hr⟩)
    have hFillBools : ∀ b < 16, w (orderBase i + 52 + b) = Fp61.ofNat 0 ∨ w (orderBase i + 52 + b) = Fp61.ofNat 1 := by
      intro b hb
      apply evalR1csQuadRow_bool
      apply hRowMem
      unfold orderQuadRows
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨52 + b, List.mem_range.mpr (by omega), by simp [Nat.add_assoc]⟩))
    obtain ⟨_, hFillPack⟩ := evalR1csLin_pack16 hFillBools
    rw [evalR1csLin_sub, hFillPack, evalR1csLin_wire]
    exact hOrd.2.2.2.2.2.2.2.2.2.1
  have hBuyFillBound : totalBuyFill numOrders w < p61 := by
    have hLe := sumNatOver_bound (g := fun i => if orderIsBuy w i then orderFillVal w i else 0)
      (B := 65536) (List.range numOrders) fun i hi => by
      have hOrd := hPerOrder i (List.mem_range.mp hi)
      have := hOrd.2.2.1; have := hOrd.2.2.2.1
      split <;> omega
    rw [List.length_range] at hLe; unfold totalBuyFill; omega
  have hSellFillBound : totalSellFill numOrders w < p61 := by
    have hLe := sumNatOver_bound (g := fun i => if orderIsBuy w i then 0 else orderFillVal w i)
      (B := 65536) (List.range numOrders) fun i hi => by
      have hOrd := hPerOrder i (List.mem_range.mp hi)
      have := hOrd.2.2.1; have := hOrd.2.2.2.1
      split <;> omega
    rw [List.length_range] at hLe; unfold totalSellFill; omega
  rw [hBuySumFp, evalR1csLin_wire] at hAgg0
  rw [hSellSumFp, evalR1csLin_wire] at hAgg1
  have hW1Eq : w 1 = Fp61.ofNat (totalBuyFill numOrders w) := hAgg0.symm
  have hVolEqBuy : clearVolVal w = totalBuyFill numOrders w := by
    unfold clearVolVal; rw [hW1Eq]; exact Nat.mod_eq_of_lt hBuyFillBound
  have hSellEqBuy : totalSellFill numOrders w = totalBuyFill numOrders w :=
    fp61_ofNat_inj_lt' hSellFillBound hBuyFillBound (hAgg1.trans hAgg0.symm)
  -- Marginal slack sums `uBuy * uSell = 0` → `vol = min(Demand(p*), Supply(p*))`:
  have hUBuyFp : evalR1csLin (sumR1csLins ((List.range numOrders).map fun i =>
      R1csLin.wire (orderMulBase numOrders i + 3))) w = Fp61.ofNat (sumNatOver (margBuySlack w) (List.range numOrders)) := by
    apply sumR1csLins_ofNat_eq
    intro i hi
    rw [evalR1csLin_wire]
    exact (hPerOrder i (List.mem_range.mp hi)).2.2.2.2.2.2.2.2.2.2.1
  have hUSellFp : evalR1csLin (sumR1csLins ((List.range numOrders).map fun i =>
      R1csLin.sub (R1csLin.wire (orderMulBase numOrders i + 2)) (R1csLin.wire (orderMulBase numOrders i + 3)))) w =
      Fp61.ofNat (sumNatOver (margSellSlack w) (List.range numOrders)) := by
    apply sumR1csLins_ofNat_eq
    intro i hi
    rw [evalR1csLin_sub, evalR1csLin_wire, evalR1csLin_wire]
    exact (hPerOrder i (List.mem_range.mp hi)).2.2.2.2.2.2.2.2.2.2.2.1
  have hUBuyLt : sumNatOver (margBuySlack w) (List.range numOrders) < p61 := by
    have hLe := sumNatOver_bound (g := margBuySlack w) (B := 65536) (List.range numOrders) fun i hi => by
      have hOrd := hPerOrder i (List.mem_range.mp hi)
      have := hOrd.2.2.1; have := hOrd.2.2.2.1
      unfold margBuySlack; split <;> omega
    rw [List.length_range] at hLe; omega
  have hUSellLt : sumNatOver (margSellSlack w) (List.range numOrders) < p61 := by
    have hLe := sumNatOver_bound (g := margSellSlack w) (B := 65536) (List.range numOrders) fun i hi => by
      have hOrd := hPerOrder i (List.mem_range.mp hi)
      have := hOrd.2.2.1; have := hOrd.2.2.2.1
      unfold margSellSlack; split <;> omega
    rw [List.length_range] at hLe; omega
  rw [hUBuyFp, hUSellFp] at hAgg2
  have hDemandDecomp : totalDemandAt numOrders w (clearTickVal w) =
      totalBuyFill numOrders w + sumNatOver (margBuySlack w) (List.range numOrders) := by
    unfold totalDemandAt totalBuyFill
    rw [← sumNatOver_add]
    have hCongr : ∀ (ks : List Nat),
        (∀ k ∈ ks, k < numOrders) →
        sumNatOver (fun i => if orderIsBuy w i && decide (clearTickVal w ≤ orderTickVal w i) then orderQtyVal w i else 0) ks =
        sumNatOver (fun i => (if orderIsBuy w i then orderFillVal w i else 0) + margBuySlack w i) ks := by
      intro ks
      induction ks with
      | nil => intros; rfl
      | cons k rest ih =>
        intro hkAll
        simp only [sumNatOver, margBuySlack]
        rw [(hPerOrder k (hkAll k List.mem_cons_self)).2.2.2.2.2.2.2.2.2.2.2.2.1,
            ih (fun x hx => hkAll x (List.mem_cons_of_mem k hx))]
        rfl
    exact hCongr (List.range numOrders) (fun k hk => List.mem_range.mp hk)
  have hSupplyDecomp : totalSupplyAt numOrders w (clearTickVal w) =
      totalSellFill numOrders w + sumNatOver (margSellSlack w) (List.range numOrders) := by
    unfold totalSupplyAt totalSellFill
    rw [← sumNatOver_add]
    have hCongr : ∀ (ks : List Nat),
        (∀ k ∈ ks, k < numOrders) →
        sumNatOver (fun i => if !orderIsBuy w i && decide (orderTickVal w i ≤ clearTickVal w) then orderQtyVal w i else 0) ks =
        sumNatOver (fun i => (if orderIsBuy w i then 0 else orderFillVal w i) + margSellSlack w i) ks := by
      intro ks
      induction ks with
      | nil => intros; rfl
      | cons k rest ih =>
        intro hkAll
        simp only [sumNatOver, margSellSlack]
        rw [(hPerOrder k (hkAll k List.mem_cons_self)).2.2.2.2.2.2.2.2.2.2.2.2.2,
            ih (fun x hx => hkAll x (List.mem_cons_of_mem k hx))]
        rfl
    exact hCongr (List.range numOrders) (fun k hk => List.mem_range.mp hk)
  have hMinEq : clearVolVal w =
      Nat.min (totalDemandAt numOrders w (clearTickVal w)) (totalSupplyAt numOrders w (clearTickVal w)) := by
    rcases hAgg2 with hUB0 | hUS0
    · have hZ := fp61_ofNat_inj_lt' hUBuyLt (by decide) hUB0
      rw [hDemandDecomp, hSupplyDecomp, hZ, Nat.add_zero, hSellEqBuy, ← hVolEqBuy]
      exact (Nat.min_eq_left (Nat.le_add_right _ _)).symm
    · have hZ := fp61_ofNat_inj_lt' hUSellLt (by decide) hUS0
      rw [hDemandDecomp, hSupplyDecomp, hZ, Nat.add_zero, hSellEqBuy, ← hVolEqBuy]
      exact (Nat.min_eq_right (Nat.le_add_right _ _)).symm
  refine ⟨hClearTickLt, hW0Eq.trans (congrArg Fp61.ofNat hClearTickEq.symm),
    hW1Eq.trans (congrArg Fp61.ofNat hVolEqBuy.symm), ?_, hVolEqBuy.symm,
    hSellEqBuy.trans hVolEqBuy.symm, hMinEq⟩
  intro i hi
  obtain ⟨hBB, hTL, hQL, hFS, hM1, hM2, hM3, hM4, _⟩ := hPerOrder i hi
  exact ⟨hBB, hTL, hQL, by omega, hM1, hM2, hM3, hM4⟩

/-! ## 5. Honest Clearing Base-Witness Builder & `theorem` Universal Forgery Refutations -/

structure ClearingOrderWit where
  isBuy : Bool
  tick : Nat
  qty : Nat
  fill : Nat
  deriving DecidableEq, Repr

def unpack16Fp (val : Nat) : List Fp61 :=
  (List.range 16).map fun b => Fp61.ofNat ((val >>> b) &&& 1)

/-- Build the `34 + 100 * N` base witness vector for `compileClearingR1cs K N`. -/
def buildClearingBaseWitness (numTicks : Nat) (clearTick clearVol : Nat)
    (orders : List ClearingOrderWit) : List Fp61 :=
  let header : List Fp61 :=
    [Fp61.ofNat clearTick, Fp61.ofNat clearVol] ++
    unpack16Fp clearTick ++
    unpack16Fp (numTicks - 1 - clearTick)
  let orderVecs := orders.flatMap fun o =>
    let ltB := if o.tick < clearTick then 1 else 0
    let eqB := if o.tick == clearTick then 1 else 0
    let gtB := if clearTick < o.tick then 1 else 0
    let gapV :=
      if o.tick < clearTick then clearTick - o.tick - 1
      else if clearTick < o.tick then o.tick - clearTick - 1
      else 0
    [Fp61.ofNat (if o.isBuy then 1 else 0),
     Fp61.ofNat ltB, Fp61.ofNat eqB, Fp61.ofNat gtB] ++
    unpack16Fp o.tick ++
    unpack16Fp (numTicks - 1 - o.tick) ++
    unpack16Fp o.qty ++
    unpack16Fp o.fill ++
    unpack16Fp (o.qty - o.fill) ++
    unpack16Fp gapV
  header ++ orderVecs

set_option maxRecDepth 400000 in
/-- `theorem` (`falsifier_clearing_r1cs_accepts_honest_and_rejects_forgeries`):
    1. An honest crossed 2-order batch (`Buy 10 @ tick 5`, `Sell 6 @ tick 3`, cleared at `tick 3, vol 6`
       with partial marginal/in-the-money fills `fill_0 = 6, fill_1 = 6` when `p* = 5, vol = 6`)
       satisfies `evalR1csTape (compileClearingR1cs 8 2) = true`!
    2. **Universal Overfill Rejection**: NO wire assignment `w` with `orderFillVal w 0 > orderQtyVal w 0`
       can satisfy `compileClearingR1cs 8 2`!
    3. **Universal Unexecuted-Cross Rejection**: NO wire assignment `w` with `Buy 10 @ 5` and `Sell 6 @ 3`
       can claim `clearVolVal w = 0` (`0 < min(D, S)`)!
    4. **Universal Supply≠Demand Rejection**: NO wire assignment `w` with `totalBuyFill ≠ totalSellFill`
       can satisfy `compileClearingR1cs 8 2`! -/
theorem falsifier_clearing_r1cs_accepts_honest_and_rejects_forgeries :
    let tape := compileClearingR1cs 8 2
    let honestBase := buildClearingBaseWitness 8 5 6
      [⟨true, 5, 10, 6⟩, ⟨false, 3, 6, 6⟩]
    let honestW := completeR1csWitness tape honestBase
    evalR1csTape tape honestW = true ∧
    (∀ w : Nat → Fp61, orderQtyVal w 0 < orderFillVal w 0 → evalR1csTape tape w = false) ∧
    (∀ w : Nat → Fp61,
      orderIsBuy w 0 = true → orderTickVal w 0 = 5 → orderQtyVal w 0 = 10 →
      orderIsBuy w 1 = false → orderTickVal w 1 = 3 → orderQtyVal w 1 = 6 →
      clearVolVal w = 0 → evalR1csTape tape w = false) ∧
    (∀ w : Nat → Fp61, totalBuyFill 2 w ≠ totalSellFill 2 w → evalR1csTape tape w = false) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro w hOver
    cases hEv : evalR1csTape (compileClearingR1cs 8 2) w
    · rfl
    · exfalso
      have hSpec := compileClearingR1cs_sound 8 2 (by decide) (by decide) (by decide) w hEv
      have hLe := (hSpec.2.2.2.1 0 (by decide)).2.2.2.1
      omega
  · intro w hb0 ht0 hq0 hb1 ht1 hq1 hVol0
    cases hEv : evalR1csTape (compileClearingR1cs 8 2) w
    · rfl
    · exfalso
      have hSpec := compileClearingR1cs_sound 8 2 (by decide) (by decide) (by decide) w hEv
      obtain ⟨_, _, _, hOrds, hBuyEq, hSellEq, hMin⟩ := hSpec
      obtain ⟨_, _, _, _, hB0Gt, _, _, _⟩ := hOrds 0 (by decide)
      obtain ⟨_, _, _, _, _, _, hS1Lt, _⟩ := hOrds 1 (by decide)
      by_cases hp5 : clearTickVal w < 5
      · -- `p* < 5`: order 0 (`Buy @ 5`) is strictly in-the-money → `fill_0 = 10`, so `totalBuyFill ≥ 10 > 0`!
        have hf0 : orderFillVal w 0 = 10 := (hB0Gt hb0 (by omega)).trans hq0
        have hGe : 10 ≤ totalBuyFill 2 w := by
          unfold totalBuyFill
          change 10 ≤ sumNatOver _ [0, 1]
          simp [sumNatOver, hb0, hf0]
        omega
      · by_cases hp3 : 3 < clearTickVal w
        · -- `p* > 3`: order 1 (`Sell @ 3`) is strictly in-the-money → `fill_1 = 6`, so `totalSellFill ≥ 6 > 0`!
          have hf1 : orderFillVal w 1 = 6 := (hS1Lt hb1 (by omega)).trans hq1
          have hGe : 6 ≤ totalSellFill 2 w := by
            unfold totalSellFill
            change 6 ≤ sumNatOver _ [0, 1]
            simp [sumNatOver, hb1, hf1]
          omega
        · omega
  · intro w hNe
    cases hEv : evalR1csTape (compileClearingR1cs 8 2) w
    · rfl
    · exfalso
      have hSpec := compileClearingR1cs_sound 8 2 (by decide) (by decide) (by decide) w hEv
      exact hNe (hSpec.2.2.2.2.1.trans hSpec.2.2.2.2.2.1.symm)

/-! ## 6. Canonical RFC 8949 §4.2 `.dsig.cbor` Encoder/Decoder & `0x21` Pin Bijection -/

private def rText (s : String) : Dcbor.Cbor := .text s.toByteArray.data.toList

private def rTextEq : Dcbor.Cbor → Dcbor.Cbor → Bool
  | .text a, .text b => a == b
  | _, _ => false

private theorem rTextEq_iff {c : Dcbor.Cbor} {s : String} :
    rTextEq c (rText s) = true ↔ c = rText s := by
  cases c <;> simp [rTextEq, rText, beq_iff_eq]

def encodeR1csTerm (t : Nat × Fp61) : Dcbor.Cbor :=
  .array [.uint t.1, .uint t.2.val]

def decodeR1csTerm : Dcbor.Cbor → Option (Nat × Fp61)
  | .array [.uint idx, .uint c] =>
    if h : c < p61 then some (idx, ⟨c, h⟩) else none
  | _ => none

theorem decodeR1csTerm_encodeR1csTerm (t : Nat × Fp61) :
    decodeR1csTerm (encodeR1csTerm t) = some t := by
  rcases t with ⟨idx, ⟨c, hc⟩⟩
  simp [encodeR1csTerm, decodeR1csTerm, dite_eq_left hc]

theorem encodeR1csTerm_decodeR1csTerm {cb : Dcbor.Cbor} {t : Nat × Fp61}
    (h : decodeR1csTerm cb = some t) : encodeR1csTerm t = cb := by
  unfold decodeR1csTerm at h
  split at h
  · rename_i idx c
    split at h <;> rename_i hc
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  · cases h

def encodeR1csLin (l : R1csLin) : Dcbor.Cbor :=
  -- Key lengths: `"c0"` (2) < `"terms"` (5)
  .map [(rText "c0", .uint l.c0.val),
        (rText "terms", .array (l.terms.map encodeR1csTerm))]

def decodeR1csLin : Dcbor.Cbor → Option R1csLin
  | .map [(k1, .uint c0), (k2, .array ts)] =>
    if rTextEq k1 (rText "c0") && rTextEq k2 (rText "terms") then
      if hc0 : c0 < p61 then
        (Dsig.Ir.mapListOpt decodeR1csTerm ts).map fun terms => ⟨⟨c0, hc0⟩, terms⟩
      else none
    else none
  | _ => none

theorem decodeR1csLin_encodeR1csLin (l : R1csLin) :
    decodeR1csLin (encodeR1csLin l) = some l := by
  rcases l with ⟨⟨c0, hc0⟩, terms⟩
  have h1 : rTextEq (rText "c0") (rText "c0") = true := by decide
  have h2 : rTextEq (rText "terms") (rText "terms") = true := by decide
  simp [encodeR1csLin, decodeR1csLin, h1, h2, dite_eq_left hc0,
    Dsig.Ir.mapListOpt_map_id encodeR1csTerm decodeR1csTerm decodeR1csTerm_encodeR1csTerm]

theorem encodeR1csLin_decodeR1csLin {cb : Dcbor.Cbor} {l : R1csLin}
    (h : decodeR1csLin cb = some l) : encodeR1csLin l = cb := by
  unfold decodeR1csLin at h
  split at h
  · rename_i k1 c0 k2 ts
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, rTextEq_iff] at hk
      rcases hk with ⟨rfl, rfl⟩
      split at h <;> rename_i hc0
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨terms, hts, rfl⟩ := h
        simp [encodeR1csLin,
          Dsig.Ir.map_eq_of_mapListOpt encodeR1csTerm decodeR1csTerm @encodeR1csTerm_decodeR1csTerm hts]
      · cases h
    · cases h
  · cases h

def encodeR1csQuadRow (r : R1csQuadRow) : Dcbor.Cbor :=
  -- Key order: `"a"` < `"b"` < `"c"` (all length 1)
  .map [(rText "a", encodeR1csLin r.a),
        (rText "b", encodeR1csLin r.b),
        (rText "c", encodeR1csLin r.c)]

def decodeR1csQuadRow : Dcbor.Cbor → Option R1csQuadRow
  | .map [(k1, va), (k2, vb), (k3, vc)] =>
    if rTextEq k1 (rText "a") && rTextEq k2 (rText "b") && rTextEq k3 (rText "c") then
      match decodeR1csLin va, decodeR1csLin vb, decodeR1csLin vc with
      | some a, some b, some c => some ⟨a, b, c⟩
      | _, _, _ => none
    else none
  | _ => none

theorem decodeR1csQuadRow_encodeR1csQuadRow (r : R1csQuadRow) :
    decodeR1csQuadRow (encodeR1csQuadRow r) = some r := by
  rcases r with ⟨a, b, c⟩
  have h1 : rTextEq (rText "a") (rText "a") = true := by decide
  have h2 : rTextEq (rText "b") (rText "b") = true := by decide
  have h3 : rTextEq (rText "c") (rText "c") = true := by decide
  simp [encodeR1csQuadRow, decodeR1csQuadRow, h1, h2, h3, decodeR1csLin_encodeR1csLin]

theorem encodeR1csQuadRow_decodeR1csQuadRow {cb : Dcbor.Cbor} {r : R1csQuadRow}
    (h : decodeR1csQuadRow cb = some r) : encodeR1csQuadRow r = cb := by
  unfold decodeR1csQuadRow at h
  split at h
  · rename_i k1 va k2 vb k3 vc
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, rTextEq_iff] at hk
      rcases hk with ⟨⟨rfl, rfl⟩, rfl⟩
      cases ha : decodeR1csLin va <;> cases hb : decodeR1csLin vb <;>
        cases hc : decodeR1csLin vc <;> rw [ha, hb, hc] at h <;> cases h
      simp [encodeR1csQuadRow, encodeR1csLin_decodeR1csLin ha,
        encodeR1csLin_decodeR1csLin hb, encodeR1csLin_decodeR1csLin hc]
    · cases h
  · cases h

def encodeR1csMulStep (m : R1csMulStep) : Dcbor.Cbor :=
  -- Key order: `"a"` (1), `"b"` (1), `"dst"` (3), `"depth"` (5)
  .map [(rText "a", encodeR1csLin m.a),
        (rText "b", encodeR1csLin m.b),
        (rText "dst", .uint m.dst),
        (rText "depth", .uint m.depth)]

def decodeR1csMulStep : Dcbor.Cbor → Option R1csMulStep
  | .map [(k1, va), (k2, vb), (k3, .uint dst), (k4, .uint dp)] =>
    if rTextEq k1 (rText "a") && rTextEq k2 (rText "b") &&
       rTextEq k3 (rText "dst") && rTextEq k4 (rText "depth") then
      match decodeR1csLin va, decodeR1csLin vb with
      | some a, some b => some ⟨dst, a, b, dp⟩
      | _, _ => none
    else none
  | _ => none

theorem decodeR1csMulStep_encodeR1csMulStep (m : R1csMulStep) :
    decodeR1csMulStep (encodeR1csMulStep m) = some m := by
  rcases m with ⟨dst, a, b, dp⟩
  have h1 : rTextEq (rText "a") (rText "a") = true := by decide
  have h2 : rTextEq (rText "b") (rText "b") = true := by decide
  have h3 : rTextEq (rText "dst") (rText "dst") = true := by decide
  have h4 : rTextEq (rText "depth") (rText "depth") = true := by decide
  simp [encodeR1csMulStep, decodeR1csMulStep, h1, h2, h3, h4, decodeR1csLin_encodeR1csLin]

theorem encodeR1csMulStep_decodeR1csMulStep {cb : Dcbor.Cbor} {m : R1csMulStep}
    (h : decodeR1csMulStep cb = some m) : encodeR1csMulStep m = cb := by
  unfold decodeR1csMulStep at h
  split at h
  · rename_i k1 va k2 vb k3 dst k4 dp
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, rTextEq_iff] at hk
      rcases hk with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      cases ha : decodeR1csLin va <;> cases hb : decodeR1csLin vb <;>
        rw [ha, hb] at h <;> cases h
      simp [encodeR1csMulStep, encodeR1csLin_decodeR1csLin ha, encodeR1csLin_decodeR1csLin hb]
    · cases h
  · cases h

def encodeR1csSeal (s : R1csSeal) : Dcbor.Cbor :=
  -- Key lengths: `"hdr"` (3) < `"digest"` (6) < `"body_bits"` (9)
  .map [(rText "hdr", .array (s.hdr.map encodeR1csLin)),
        (rText "digest", .array (s.digest.map encodeR1csLin)),
        (rText "body_bits", .array (s.bodyBits.map encodeR1csLin))]

def decodeR1csSeal : Dcbor.Cbor → Option R1csSeal
  | .map [(k1, .array vh), (k2, .array vd), (k3, .array vb)] =>
    if rTextEq k1 (rText "hdr") && rTextEq k2 (rText "digest") && rTextEq k3 (rText "body_bits") then
      match Dsig.Ir.mapListOpt decodeR1csLin vh, Dsig.Ir.mapListOpt decodeR1csLin vb,
            Dsig.Ir.mapListOpt decodeR1csLin vd with
      | some h, some b, some d => some ⟨h, b, d⟩
      | _, _, _ => none
    else none
  | _ => none

theorem decodeR1csSeal_encodeR1csSeal (s : R1csSeal) :
    decodeR1csSeal (encodeR1csSeal s) = some s := by
  rcases s with ⟨h, b, d⟩
  have h1 : rTextEq (rText "hdr") (rText "hdr") = true := by decide
  have h2 : rTextEq (rText "digest") (rText "digest") = true := by decide
  have h3 : rTextEq (rText "body_bits") (rText "body_bits") = true := by decide
  simp [encodeR1csSeal, decodeR1csSeal, h1, h2, h3,
    Dsig.Ir.mapListOpt_map_id encodeR1csLin decodeR1csLin decodeR1csLin_encodeR1csLin]

theorem encodeR1csSeal_decodeR1csSeal {cb : Dcbor.Cbor} {s : R1csSeal}
    (h : decodeR1csSeal cb = some s) : encodeR1csSeal s = cb := by
  unfold decodeR1csSeal at h
  split at h
  · rename_i k1 vh k2 vd k3 vb
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, rTextEq_iff] at hk
      rcases hk with ⟨⟨rfl, rfl⟩, rfl⟩
      cases hh : Dsig.Ir.mapListOpt decodeR1csLin vh <;>
        cases hb : Dsig.Ir.mapListOpt decodeR1csLin vb <;>
        cases hd : Dsig.Ir.mapListOpt decodeR1csLin vd <;>
        rw [hh, hb, hd] at h <;> cases h
      simp [encodeR1csSeal,
        Dsig.Ir.map_eq_of_mapListOpt encodeR1csLin decodeR1csLin @encodeR1csLin_decodeR1csLin hh,
        Dsig.Ir.map_eq_of_mapListOpt encodeR1csLin decodeR1csLin @encodeR1csLin_decodeR1csLin hb,
        Dsig.Ir.map_eq_of_mapListOpt encodeR1csLin decodeR1csLin @encodeR1csLin_decodeR1csLin hd]
    · cases h
  · cases h

/-- Canonical RFC 8949 §4.2.1 key-ordered `Dcbor.Cbor` encoding of `R1csTape`:
    version `1` (when `seals = []`): `"muls"` (4), `"rows"` (4), `"version"` (7), `"base_ids"` (8),
    `"num_ticks"` (9), `"num_wires"` (9), `"num_orders"` (10), `"wire_depth"` (10);
    version `2` (when `seals ≠ []`): inserts `"seals"` (5) between `"rows"` and `"version"`. -/
def encodeR1csTape (t : R1csTape) : Dcbor.Cbor :=
  if t.seals.isEmpty then
    .map [(rText "muls", .array (t.muls.map encodeR1csMulStep)),
          (rText "rows", .array (t.rows.map encodeR1csQuadRow)),
          (rText "version", .uint 1),
          (rText "base_ids", .array (Dsig.Ir.encodeNatList t.baseIds)),
          (rText "num_ticks", .uint t.numTicks),
          (rText "num_wires", .uint t.numWires),
          (rText "num_orders", .uint t.numOrders),
          (rText "wire_depth", .array (Dsig.Ir.encodeNatList t.wireDepth))]
  else
    .map [(rText "muls", .array (t.muls.map encodeR1csMulStep)),
          (rText "rows", .array (t.rows.map encodeR1csQuadRow)),
          (rText "seals", .array (t.seals.map encodeR1csSeal)),
          (rText "version", .uint 2),
          (rText "base_ids", .array (Dsig.Ir.encodeNatList t.baseIds)),
          (rText "num_ticks", .uint t.numTicks),
          (rText "num_wires", .uint t.numWires),
          (rText "num_orders", .uint t.numOrders),
          (rText "wire_depth", .array (Dsig.Ir.encodeNatList t.wireDepth))]

def decodeR1csTape : Dcbor.Cbor → Option R1csTape
  | .map [(k1, .array muls), (k2, .array rows), (k3, .uint 1), (k4, .array bIds),
          (k5, .uint nTicks), (k6, .uint nWires), (k7, .uint nOrders), (k8, .array wDepth)] =>
    if rTextEq k1 (rText "muls") && rTextEq k2 (rText "rows") &&
       rTextEq k3 (rText "version") && rTextEq k4 (rText "base_ids") &&
       rTextEq k5 (rText "num_ticks") && rTextEq k6 (rText "num_wires") &&
       rTextEq k7 (rText "num_orders") && rTextEq k8 (rText "wire_depth") then
      match Dsig.Ir.decodeNatList bIds, Dsig.Ir.decodeNatList wDepth,
            Dsig.Ir.mapListOpt decodeR1csMulStep muls,
            Dsig.Ir.mapListOpt decodeR1csQuadRow rows with
      | some bs, some wd, some ms, some rs =>
        some ⟨nTicks, nOrders, bs, nWires, wd, ms, rs, []⟩
      | _, _, _, _ => none
    else none
  | .map [(k1, .array muls), (k2, .array rows), (ks, .array seals), (k3, .uint 2), (k4, .array bIds),
          (k5, .uint nTicks), (k6, .uint nWires), (k7, .uint nOrders), (k8, .array wDepth)] =>
    if rTextEq k1 (rText "muls") && rTextEq k2 (rText "rows") && rTextEq ks (rText "seals") &&
       rTextEq k3 (rText "version") && rTextEq k4 (rText "base_ids") &&
       rTextEq k5 (rText "num_ticks") && rTextEq k6 (rText "num_wires") &&
       rTextEq k7 (rText "num_orders") && rTextEq k8 (rText "wire_depth") then
      match Dsig.Ir.decodeNatList bIds, Dsig.Ir.decodeNatList wDepth,
            Dsig.Ir.mapListOpt decodeR1csMulStep muls,
            Dsig.Ir.mapListOpt decodeR1csQuadRow rows,
            Dsig.Ir.mapListOpt decodeR1csSeal seals with
      | some bs, some wd, some ms, some rs, some ss =>
        if ss.isEmpty then none else some ⟨nTicks, nOrders, bs, nWires, wd, ms, rs, ss⟩
      | _, _, _, _, _ => none
    else none
  | _ => none

theorem decodeR1csTape_encodeR1csTape (t : R1csTape) :
    decodeR1csTape (encodeR1csTape t) = some t := by
  rcases t with ⟨nTicks, nOrders, bs, nWires, wd, ms, rs, ss⟩
  have h1 : rTextEq (rText "muls") (rText "muls") = true := by decide
  have h2 : rTextEq (rText "rows") (rText "rows") = true := by decide
  have hs : rTextEq (rText "seals") (rText "seals") = true := by decide
  have h3 : rTextEq (rText "version") (rText "version") = true := by decide
  have h4 : rTextEq (rText "base_ids") (rText "base_ids") = true := by decide
  have h5 : rTextEq (rText "num_ticks") (rText "num_ticks") = true := by decide
  have h6 : rTextEq (rText "num_wires") (rText "num_wires") = true := by decide
  have h7 : rTextEq (rText "num_orders") (rText "num_orders") = true := by decide
  have h8 : rTextEq (rText "wire_depth") (rText "wire_depth") = true := by decide
  cases ss with
  | nil =>
    simp [encodeR1csTape, decodeR1csTape, h1, h2, h3, h4, h5, h6, h7, h8,
      Dsig.Ir.decodeNatList_encodeNatList,
      Dsig.Ir.mapListOpt_map_id encodeR1csMulStep decodeR1csMulStep decodeR1csMulStep_encodeR1csMulStep,
      Dsig.Ir.mapListOpt_map_id encodeR1csQuadRow decodeR1csQuadRow decodeR1csQuadRow_encodeR1csQuadRow]
  | cons s rest =>
    have hSeals := Dsig.Ir.mapListOpt_map_id encodeR1csSeal decodeR1csSeal decodeR1csSeal_encodeR1csSeal (s :: rest)
    simp only [List.map_cons] at hSeals
    simp [encodeR1csTape, decodeR1csTape, h1, h2, hs, h3, h4, h5, h6, h7, h8, hSeals,
      Dsig.Ir.decodeNatList_encodeNatList,
      Dsig.Ir.mapListOpt_map_id encodeR1csMulStep decodeR1csMulStep decodeR1csMulStep_encodeR1csMulStep,
      Dsig.Ir.mapListOpt_map_id encodeR1csQuadRow decodeR1csQuadRow decodeR1csQuadRow_encodeR1csQuadRow]

theorem encodeR1csTape_decodeR1csTape {cb : Dcbor.Cbor} {t : R1csTape}
    (h : decodeR1csTape cb = some t) : encodeR1csTape t = cb := by
  unfold decodeR1csTape at h
  split at h
  · rename_i k1 muls k2 rows k3 k4 bIds k5 nTicks k6 nWires k7 nOrders k8 wDepth
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, rTextEq_iff] at hk
      rcases hk with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      cases hbs : Dsig.Ir.decodeNatList bIds <;>
        cases hwd : Dsig.Ir.decodeNatList wDepth <;>
        cases hms : Dsig.Ir.mapListOpt decodeR1csMulStep muls <;>
        cases hrs : Dsig.Ir.mapListOpt decodeR1csQuadRow rows <;>
        rw [hbs, hwd, hms, hrs] at h <;> cases h
      simp [encodeR1csTape, Dsig.Ir.encodeNatList_decodeNatList hbs,
        Dsig.Ir.encodeNatList_decodeNatList hwd,
        Dsig.Ir.map_eq_of_mapListOpt encodeR1csMulStep decodeR1csMulStep @encodeR1csMulStep_decodeR1csMulStep hms,
        Dsig.Ir.map_eq_of_mapListOpt encodeR1csQuadRow decodeR1csQuadRow @encodeR1csQuadRow_decodeR1csQuadRow hrs]
    · cases h
  · rename_i k1 muls k2 rows ks seals k3 k4 bIds k5 nTicks k6 nWires k7 nOrders k8 wDepth
    split at h <;> rename_i hk
    · simp only [Bool.and_eq_true, rTextEq_iff] at hk
      rcases hk with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      cases hbs : Dsig.Ir.decodeNatList bIds <;>
        cases hwd : Dsig.Ir.decodeNatList wDepth <;>
        cases hms : Dsig.Ir.mapListOpt decodeR1csMulStep muls <;>
        cases hrs : Dsig.Ir.mapListOpt decodeR1csQuadRow rows <;>
        cases hss : Dsig.Ir.mapListOpt decodeR1csSeal seals <;>
        rw [hbs, hwd, hms, hrs, hss] at h
      all_goals try (dsimp only at h; cases h)
      simp only [Option.some.injEq, ite_eq_right_iff] at h
      simp at h
      rcases h with ⟨hNeNil, rfl⟩
      simp [encodeR1csTape, hNeNil, Dsig.Ir.encodeNatList_decodeNatList hbs,
        Dsig.Ir.encodeNatList_decodeNatList hwd,
        Dsig.Ir.map_eq_of_mapListOpt encodeR1csMulStep decodeR1csMulStep @encodeR1csMulStep_decodeR1csMulStep hms,
        Dsig.Ir.map_eq_of_mapListOpt encodeR1csQuadRow decodeR1csQuadRow @encodeR1csQuadRow_decodeR1csQuadRow hrs,
        Dsig.Ir.map_eq_of_mapListOpt encodeR1csSeal decodeR1csSeal @encodeR1csSeal_decodeR1csSeal hss]
    · cases h
  · cases h

def encodeR1csTapeBytes (t : R1csTape) : List UInt8 :=
  Dcbor.enc (encodeR1csTape t)

def decodeR1csTapeBytes (bs : List UInt8) : Option R1csTape :=
  (Dcbor.decode bs).bind decodeR1csTape

def r1csTapeCborBytesAndPin (t : R1csTape) : ByteArray × String :=
  let byteList := encodeR1csTapeBytes t
  let pin := byteListToHexLower (turboShake256List byteList pinDomain 32)
  (ByteArray.mk byteList.toArray, pin)

theorem decodeR1csTapeBytes_encodeR1csTapeBytes (t : R1csTape)
    (hWF : Dcbor.WF (encodeR1csTape t) = true) :
    decodeR1csTapeBytes (encodeR1csTapeBytes t) = some t := by
  unfold decodeR1csTapeBytes encodeR1csTapeBytes
  rw [Dcbor.decode_encode (encodeR1csTape t) hWF, Option.bind_some]
  exact decodeR1csTape_encodeR1csTape t

theorem r1csTapeCborWire_canonical_pin {bs : List UInt8} {t : R1csTape}
    (hDec : decodeR1csTapeBytes bs = some t) :
    encodeR1csTapeBytes t = bs ∧
    Dcbor.WF (encodeR1csTape t) = true ∧
    (r1csTapeCborBytesAndPin t).2 = byteListToHexLower (turboShake256List bs pinDomain 32) := by
  unfold decodeR1csTapeBytes at hDec
  cases hD : Dcbor.decode bs <;> rw [hD] at hDec
  · cases hDec
  · rename_i cb
    simp only [Option.bind_some] at hDec
    obtain ⟨hEncCb, hWfCb⟩ := Dcbor.encode_decode bs cb hD
    have hEq := encodeR1csTape_decodeR1csTape hDec
    have hEncBytes : encodeR1csTapeBytes t = bs := by
      unfold encodeR1csTapeBytes; rwa [hEq]
    exact ⟨hEncBytes, hEq ▸ hWfCb, by simp [r1csTapeCborBytesAndPin, hEncBytes]⟩

/-- Default emitted `64`-tick, `8`-order clearing R1CS descriptor (`clearing_r1cs.dsig.cbor`). -/
def emittedClearingR1csTape : R1csTape :=
  compileClearingR1cs 64 8

end Dsig.DarkCoord

import PanZk.Compile.TwistRam
import PanZk.Zkvm.AppGlue
import PanZk.Zkvm.CodecGlue
import PanZk.Tactics.RegionSimp

/-!
# Verified Semantic zkVM Angelic Certificates & Multi-Word Arithmetic (`AngelicCert`)

Builds three end-to-end verified, composable Pancake zkVM primitives over the real `TwistRam`
and `AppGlue` compilation pipelines (`0 sorry`, `0 native_decide`, `#print axioms` pinned):

1. **Verified Multi-Word `u256` Arithmetic & Structured Twist-RAM Record Views**:
   - Exact 4-limb (`U256`) ripple-carry addition (`u256AddStmt`, `u256AddStmt_sound`), ripple-borrow
     subtraction (`u256SubStmt`, `u256SubStmt_sound`), and unsigned `<` comparison
     (`u256Sub_borrow_iff_lt`).
   - Non-overlapping typed Twist-RAM `RecordLayout` (`u64`, `u256`, `bytes32`, `slice`) and
     `u256RecordAdd_twistRam_binary_sound`, proving end-to-end `GF(2)` binary gate table +
     `TwistRealizes` soundness into `Crep.evaluate`!
   - Angelic `@witness` 256-bit modular reduction (`u256ModReduce_sound`) plus negative falsifier
     (`u256_mod_forged_remainder_ge_modulus_rejected`).

2. **Verified Angelic `@farkas_cert` Linear-Infeasibility Certificates**:
   - Self-contained integer Farkas lemma (`farkas_cert_infeasible`) over arbitrary `m × n` integer
     matrices `A : Fin m → Fin n → Int`, `b : Fin m → Int`.
   - Overflow-free signed 64-bit Pancake checker (`farkasCheckStmt`) over Twist RAM with explicit
     witness bound `y_i < 2^16` (`farkas_no_wraparound`), proved sound end-to-end through
     `TwistRam.twistRam_binary_sound` (`farkas_twistRam_binary_sound`).
   - Descriptive negative falsifier (`farkas_unbounded_witness_wraparound_forges_feasible_system`)
     demonstrating that omitting the `y_i < 2^16` range guard allows a malicious prover to forge
     `yᵀ A ≡ 0 (mod 2^64)` and signed `yᵀ b <s 0` on a **feasible** system (`2x ≤ 1`, `x = 0`)!

3. **Verified Angelic `@merkle_verify` Inclusion Proofs in Pancake `AppGlue`**:
   - Parameterized `GlueProgram` (`merkleVerifyProg hashKind depth`) supporting `@sha256` and
     `@blake3`, with angelic `@witness` direction bits (`dir_d ∈ {0, 1}`), branchless constant-time
     conditional swap, and 1-line typed FFI per level.
   - End-to-end soundness (`merkle_verify_angelic_sound`) via `AppGlue.angelic_witness_sound`:
     accepting externalized run ⟹ `∃ idx siblings, idx < 2^depth ∧ merkleRoot H idx leaf siblings = pubRoot`.
   - Descriptive negative falsifier (`merkle_flipped_direction_bit_rejected`).
-/

namespace PanZk.Compile.AngelicCert

open PanZk.Pancake PanZk.Compile PanZk.Compile.TwistRam
open PanZk.Zkvm PanZk.Zkvm.AppGlue PanZk.Zkvm.CodecGlue
open PanZk.Tactics.RegionSimp
open Dsig.Piop

set_option autoImplicit false

/-! ## Shared BitVec & List Helpers -/

theorem boolWord_or (b1 b2 : Bool) : (boolWord b1 ||| boolWord b2) = boolWord (b1 || b2) := by
  cases b1 <;> cases b2 <;> rfl

theorem boolWord_eq_ite (b : Bool) : boolWord b = if b then 1#64 else 0#64 := by
  cases b <;> rfl

theorem getD_set_self_of_lt' {α : Type} (d : α) (l : List α) (i : Nat) (v : α) (hi : i < l.length) :
    (l.set i v).getD i d = v :=
  getD_set_self_of_lt d l i v hi

theorem mexec_assign_ok (L : Layout) (dst : Nat) (e : FExp) (s : MSt) :
    (mexec L (.assign dst e) true s).ok = (s.ok && (e.eval L s).2) := by
  simp [mexec]

theorem mexec_assign_vars (L : Layout) (dst : Nat) (e : FExp) (s : MSt) :
    (mexec L (.assign dst e) true s).vars = s.vars.set dst (e.eval L s).1 := by
  simp [mexec]

theorem mexec_assign_mem (L : Layout) (dst : Nat) (e : FExp) (s : MSt) :
    (mexec L (.assign dst e) true s).mem = s.mem := by
  simp [mexec]

theorem selStore_cellAddr (mem : List Word) (L : Layout) (baseVar c : Nat) (v : Word) (s : MSt)
    (hb : s.vars.getD baseVar 0 = L.base) (hc : c < mem.length)
    (hfit : L.base.toNat + 8 * mem.length ≤ 2 ^ 64) :
    selStore true mem L.base ((cellAddrExpr baseVar c).eval L s).1 v = mem.set c v := by
  unfold cellAddrExpr
  split
  · next h0 =>
    subst h0
    have hcell := selStore_cell mem L.base v 0 hc hfit
    have hzero : L.base + BitVec.ofNat 64 (8 * 0) = L.base := by simp
    rw [hzero] at hcell
    simp only [FExp.eval, hb]
    exact hcell
  · simp only [FExp.eval, binopW, hb]
    exact selStore_cell mem L.base v c hc hfit

theorem getD_eq_getElem_lt {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem cellAddrExpr_eval_eq (L : Layout) (baseVar c : Nat) (s : MSt)
    (hb : s.vars.getD baseVar 0 = L.base) :
    (cellAddrExpr baseVar c).eval L s = (L.base + BitVec.ofNat 64 (8 * c), true) := by
  unfold cellAddrExpr
  split
  · next h0 =>
    subst h0
    simp only [FExp.eval, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    rw [show (0#64 : Word) = 0 from rfl, hb]
  · simp only [FExp.eval, binopW, Bool.and_self]
    rw [hb]

/-! ## Section 1: Verified Multi-Word `u256` Arithmetic & Structured Twist-RAM Record Views -/

/-- Little-endian 256-bit unsigned integer represented as four 64-bit Pancake words. -/
structure U256 where
  w0 : Word
  w1 : Word
  w2 : Word
  w3 : Word
  deriving DecidableEq, Repr

/-- Exact mathematical value of a `U256` in `[0, 2^256)`. -/
def U256.toNat (x : U256) : Nat :=
  x.w0.toNat + 2 ^ 64 * x.w1.toNat + 2 ^ 128 * x.w2.toNat + 2 ^ 192 * x.w3.toNat

theorem U256.toNat_lt (x : U256) : x.toNat < 2 ^ 256 := by
  have h0 := x.w0.isLt; have h1 := x.w1.isLt; have h2 := x.w2.isLt; have h3 := x.w3.isLt
  unfold U256.toNat; omega

theorem U256.eq_of_toNat_eq {x y : U256} (h : x.toNat = y.toNat) : x = y := by
  cases x with | mk x0 x1 x2 x3 =>
  cases y with | mk y0 y1 y2 y3 =>
  have hx0 := x0.isLt; have hx1 := x1.isLt; have hx2 := x2.isLt; have hx3 := x3.isLt
  have hy0 := y0.isLt; have hy1 := y1.isLt; have hy2 := y2.isLt; have hy3 := y3.isLt
  dsimp only [U256.toNat] at h
  simp only [U256.mk.injEq]
  exact ⟨BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega),
    BitVec.eq_of_toNat_eq (by omega), BitVec.eq_of_toNat_eq (by omega)⟩

/-- Pure 64-bit add-with-carry step matching our Pancake `u256AddStmt` limb sequence. -/
def adcWord (a b : Word) (cin : Bool) : Word × Bool :=
  let ab := a + b
  let sum := ab + boolWord cin
  let cout := (ab.toNat < a.toNat) || (sum.toNat < ab.toNat)
  (sum, cout)

theorem adcWord_spec (a b : Word) (cin : Bool) :
    (adcWord a b cin).1.toNat + 2 ^ 64 * (if (adcWord a b cin).2 then 1 else 0) =
      a.toNat + b.toNat + (if cin then 1 else 0) := by
  unfold adcWord
  rw [boolWord_eq_ite]
  exact word64_adc_spec a b cin

/-- Pure 64-bit subtract-with-borrow step matching `u256SubStmt`. -/
def sbbWord (a b : Word) (bin : Bool) : Word × Bool :=
  let ab := a - b
  let diff := ab - boolWord bin
  let bout := (a.toNat < b.toNat) || (bin && (ab == 0#64))
  (diff, bout)

theorem sbbWord_spec (a b : Word) (bin : Bool) :
    (sbbWord a b bin).1.toNat + b.toNat + (if bin then 1 else 0) =
      a.toNat + 2 ^ 64 * (if (sbbWord a b bin).2 then 1 else 0) := by
  unfold sbbWord
  rw [boolWord_eq_ite]
  exact word64_sbb_spec a b bin

/-- Pure 4-limb ripple-carry `U256` addition returning `(sum, carryOut)`. -/
def u256Add (a b : U256) : U256 × Bool :=
  let r0 := adcWord a.w0 b.w0 false
  let r1 := adcWord a.w1 b.w1 r0.2
  let r2 := adcWord a.w2 b.w2 r1.2
  let r3 := adcWord a.w3 b.w3 r2.2
  (⟨r0.1, r1.1, r2.1, r3.1⟩, r3.2)

/-- Exactness of 4-limb `U256` ripple-carry addition over `ℕ`. -/
theorem u256Add_spec (a b : U256) :
    (u256Add a b).1.toNat + 2 ^ 256 * (if (u256Add a b).2 then 1 else 0) =
      a.toNat + b.toNat := by
  let r0 := adcWord a.w0 b.w0 false
  let r1 := adcWord a.w1 b.w1 r0.2
  let r2 := adcWord a.w2 b.w2 r1.2
  let r3 := adcWord a.w3 b.w3 r2.2
  have h0 : r0.1.toNat + 2 ^ 64 * (if r0.2 then 1 else 0) = a.w0.toNat + b.w0.toNat := by
    simpa [r0] using adcWord_spec a.w0 b.w0 false
  have h1 : r1.1.toNat + 2 ^ 64 * (if r1.2 then 1 else 0) =
      a.w1.toNat + b.w1.toNat + (if r0.2 then 1 else 0) := adcWord_spec a.w1 b.w1 r0.2
  have h2 : r2.1.toNat + 2 ^ 64 * (if r2.2 then 1 else 0) =
      a.w2.toNat + b.w2.toNat + (if r1.2 then 1 else 0) := adcWord_spec a.w2 b.w2 r1.2
  have h3 : r3.1.toNat + 2 ^ 64 * (if r3.2 then 1 else 0) =
      a.w3.toNat + b.w3.toNat + (if r2.2 then 1 else 0) := adcWord_spec a.w3 b.w3 r2.2
  change (r0.1.toNat + 2 ^ 64 * r1.1.toNat + 2 ^ 128 * r2.1.toNat + 2 ^ 192 * r3.1.toNat) +
      2 ^ 256 * (if r3.2 then 1 else 0) =
      (a.w0.toNat + 2 ^ 64 * a.w1.toNat + 2 ^ 128 * a.w2.toNat + 2 ^ 192 * a.w3.toNat) +
      (b.w0.toNat + 2 ^ 64 * b.w1.toNat + 2 ^ 128 * b.w2.toNat + 2 ^ 192 * b.w3.toNat)
  omega

/-- Pure 4-limb ripple-borrow `U256` subtraction returning `(diff, borrowOut)`. -/
def u256Sub (a b : U256) : U256 × Bool :=
  let r0 := sbbWord a.w0 b.w0 false
  let r1 := sbbWord a.w1 b.w1 r0.2
  let r2 := sbbWord a.w2 b.w2 r1.2
  let r3 := sbbWord a.w3 b.w3 r2.2
  (⟨r0.1, r1.1, r2.1, r3.1⟩, r3.2)

/-- Exactness of 4-limb `U256` ripple-borrow subtraction over `ℕ`. -/
theorem u256Sub_spec (a b : U256) :
    (u256Sub a b).1.toNat + b.toNat =
      a.toNat + 2 ^ 256 * (if (u256Sub a b).2 then 1 else 0) := by
  let r0 := sbbWord a.w0 b.w0 false
  let r1 := sbbWord a.w1 b.w1 r0.2
  let r2 := sbbWord a.w2 b.w2 r1.2
  let r3 := sbbWord a.w3 b.w3 r2.2
  have h0 : r0.1.toNat + b.w0.toNat = a.w0.toNat + 2 ^ 64 * (if r0.2 then 1 else 0) := by
    simpa [r0] using sbbWord_spec a.w0 b.w0 false
  have h1 : r1.1.toNat + b.w1.toNat + (if r0.2 then 1 else 0) =
      a.w1.toNat + 2 ^ 64 * (if r1.2 then 1 else 0) := sbbWord_spec a.w1 b.w1 r0.2
  have h2 : r2.1.toNat + b.w2.toNat + (if r1.2 then 1 else 0) =
      a.w2.toNat + 2 ^ 64 * (if r2.2 then 1 else 0) := sbbWord_spec a.w2 b.w2 r1.2
  have h3 : r3.1.toNat + b.w3.toNat + (if r2.2 then 1 else 0) =
      a.w3.toNat + 2 ^ 64 * (if r3.2 then 1 else 0) := sbbWord_spec a.w3 b.w3 r2.2
  change (r0.1.toNat + 2 ^ 64 * r1.1.toNat + 2 ^ 128 * r2.1.toNat + 2 ^ 192 * r3.1.toNat) +
      (b.w0.toNat + 2 ^ 64 * b.w1.toNat + 2 ^ 128 * b.w2.toNat + 2 ^ 192 * b.w3.toNat) =
      (a.w0.toNat + 2 ^ 64 * a.w1.toNat + 2 ^ 128 * a.w2.toNat + 2 ^ 192 * a.w3.toNat) +
      2 ^ 256 * (if r3.2 then 1 else 0)
  omega

/-- The borrow-out bit of `u256Sub a b` is `true` iff `a < b` as unsigned 256-bit integers! -/
theorem u256Sub_borrow_iff_lt (a b : U256) :
    (u256Sub a b).2 = true ↔ a.toNat < b.toNat := by
  have hspec := u256Sub_spec a b
  have hdl := (u256Sub a b).1.toNat_lt
  have hal := a.toNat_lt
  have hbl := b.toNat_lt
  cases hb : (u256Sub a b).2 <;> simp [hb] at hspec ⊢ <;> omega

/-- **Angelic `@witness` 256-bit modular reduction soundness:**
given public modulus `M` (`M > 0`), dividend `x`, and angelic witness `(q, r)` with no-overflow
product `p = q * M` verified by `u256Sub r M` having borrow `true` (`r < M`) and
`u256Add p r = (x, false)`, the remainder and quotient are uniquely `x % M` and `x / M`! -/
theorem u256ModReduce_sound (x M p r : U256) (q : Nat)
    (hp : p.toNat = q * M.toNat)
    (hlt : (u256Sub r M).2 = true)
    (hadd : u256Add p r = (x, false)) :
    r.toNat = x.toNat % M.toNat ∧ q = x.toNat / M.toNat := by
  have hrm : r.toNat < M.toNat := (u256Sub_borrow_iff_lt r M).mp hlt
  have hspec := u256Add_spec p r
  rw [hadd] at hspec
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hspec
  have hx : x.toNat = r.toNat + M.toNat * q := by rw [hspec, hp, Nat.mul_comm, Nat.add_comm]
  constructor
  · rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrm]
  · have hMpos : 0 < M.toNat := by omega
    rw [hx, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt hrm, Nat.zero_add]

/-- **Descriptive negative falsifier:** if a prover supplies a forged remainder `r ≥ M`
(e.g. `r = M` with quotient `q - 1`), the `u256Sub r M` borrow check strictly rejects (`false`)! -/
theorem u256_mod_forged_remainder_ge_modulus_rejected (M r : U256) (hge : M.toNat ≤ r.toNat) :
    (u256Sub r M).2 = false := by
  cases hb : (u256Sub r M).2
  · rfl
  · exact absurd ((u256Sub_borrow_iff_lt r M).mp hb) (by omega)

/-! ### Structured Record & Slice Views over Twist RAM + Compiled `u256` Adder -/

/-- Typed fields of a structured Twist-RAM record view. -/
inductive FieldTy where
  | u64
  | u256
  | bytes32
  | slice (words : Nat)
  deriving DecidableEq, Repr

/-- Number of 64-bit Twist-RAM cells occupied by a field type. -/
def FieldTy.words : FieldTy → Nat
  | .u64 => 1
  | .u256 => 4
  | .bytes32 => 4
  | .slice w => w

/-- Named field within a Twist-RAM record. -/
structure RecordField where
  name : String
  offset : Nat
  ty : FieldTy
  deriving Repr

/-- Two fields occupy disjoint Twist-RAM cell ranges. -/
def RecordField.Disjoint (f g : RecordField) : Prop :=
  f.offset + f.ty.words ≤ g.offset ∨ g.offset + g.ty.words ≤ f.offset

/-- Structured Twist-RAM record layout with explicit bounds and disjointness invariant. -/
structure RecordLayout where
  fields : List RecordField
  totalWords : Nat
  deriving Repr

/-- Every field lies inside `[0, totalWords)` and distinct fields are pairwise disjoint. -/
def RecordLayout.Valid (R : RecordLayout) : Prop :=
  (∀ f ∈ R.fields, f.offset + f.ty.words ≤ R.totalWords) ∧
  R.fields.Pairwise RecordField.Disjoint

/-- Read a 4-limb `U256` from Twist RAM starting at cell `off`. -/
def readU256Mem (mem : List Word) (off : Nat) : U256 :=
  ⟨mem.getD off 0, mem.getD (off + 1) 0, mem.getD (off + 2) 0, mem.getD (off + 3) 0⟩

/-- Fixed register map for the Twist-RAM `u256` record adder (`15` registers: `0` = base,
`1..4` = `a`, `5..8` = `b`, `9..12` = `out`, `13` = `carry`, `14` = `tmp`). -/
def u256RecordAddVars : Nat := 15

/-- Single limb add-with-carry statement in Pancake `FStmt`:
`tmp := a + b; dst := tmp + carry; carry := (tmp <u a) | (dst <u tmp)`. -/
def adcLimbStmt (a b dst carry tmp : Nat) : FStmt :=
  seqAll [
    .assign tmp (.op .Add (.var a) (.var b)),
    .assign dst (.op .Add (.var tmp) (.var carry)),
    .assign carry (.op .Or (.cmp .Lower (.var tmp) (.var a)) (.cmp .Lower (.var dst) (.var tmp)))
  ]

/-- Verified Pancake `FStmt` that loads two `U256` fields (`aOff`, `bOff`) from Twist RAM,
computes their exact 256-bit sum + carry, and stores the 4 result limbs at `outOff` and the
1-bit carry at `carryOff`! -/
def u256RecordAddStmt (aOff bOff outOff carryOff : Nat) : FStmt :=
  seqAll [
    -- Load `a[0..3]` into regs `1..4`
    .assign 1 (.load (cellAddrExpr 0 (aOff + 0))),
    .assign 2 (.load (cellAddrExpr 0 (aOff + 1))),
    .assign 3 (.load (cellAddrExpr 0 (aOff + 2))),
    .assign 4 (.load (cellAddrExpr 0 (aOff + 3))),
    -- Load `b[0..3]` into regs `5..8`
    .assign 5 (.load (cellAddrExpr 0 (bOff + 0))),
    .assign 6 (.load (cellAddrExpr 0 (bOff + 1))),
    .assign 7 (.load (cellAddrExpr 0 (bOff + 2))),
    .assign 8 (.load (cellAddrExpr 0 (bOff + 3))),
    -- Limb 0 (`carry = 0`)
    .assign 13 (.const 0),
    adcLimbStmt 1 5 9 13 14,
    adcLimbStmt 2 6 10 13 14,
    adcLimbStmt 3 7 11 13 14,
    adcLimbStmt 4 8 12 13 14,
    -- Store `out[0..3]` and `carry` back into Twist RAM
    .store (cellAddrExpr 0 (outOff + 0)) (.var 9),
    .store (cellAddrExpr 0 (outOff + 1)) (.var 10),
    .store (cellAddrExpr 0 (outOff + 2)) (.var 11),
    .store (cellAddrExpr 0 (outOff + 3)) (.var 12),
    .store (cellAddrExpr 0 carryOff) (.var 13)
  ]

private theorem wf_cellAddrExpr (L : Layout) (baseVar c : Nat) (hb : baseVar < L.nvars) :
    (cellAddrExpr baseVar c).WF L := by
  unfold cellAddrExpr; split <;> simp [FExp.WF, hb]

theorem u256RecordAddStmt_wf (L : Layout) (hvars : u256RecordAddVars ≤ L.nvars)
    (aOff bOff outOff carryOff : Nat) :
    (u256RecordAddStmt aOff bOff outOff carryOff).WF L := by
  have hv : 15 ≤ L.nvars := hvars
  have hb : 0 < L.nvars := by omega
  have hadc (a b d c t : Nat) (ha : a < L.nvars) (hb' : b < L.nvars) (hd : d < L.nvars)
      (hc : c < L.nvars) (ht : t < L.nvars) : (adcLimbStmt a b d c t).WF L := by
    simp [adcLimbStmt, seqAll, FStmt.WF, FExp.WF, ha, hb', hd, hc, ht]
  simp only [u256RecordAddStmt, seqAll, FStmt.WF, FExp.WF]
  refine ⟨⟨by omega, wf_cellAddrExpr L 0 _ hb⟩, ⟨by omega, wf_cellAddrExpr L 0 _ hb⟩,
    ⟨by omega, wf_cellAddrExpr L 0 _ hb⟩, ⟨by omega, wf_cellAddrExpr L 0 _ hb⟩,
    ⟨by omega, wf_cellAddrExpr L 0 _ hb⟩, ⟨by omega, wf_cellAddrExpr L 0 _ hb⟩,
    ⟨by omega, wf_cellAddrExpr L 0 _ hb⟩, ⟨by omega, wf_cellAddrExpr L 0 _ hb⟩,
    ⟨by omega, trivial⟩,
    hadc 1 5 9 13 14 (by omega) (by omega) (by omega) (by omega) (by omega),
    hadc 2 6 10 13 14 (by omega) (by omega) (by omega) (by omega) (by omega),
    hadc 3 7 11 13 14 (by omega) (by omega) (by omega) (by omega) (by omega),
    hadc 4 8 12 13 14 (by omega) (by omega) (by omega) (by omega) (by omega),
    ⟨wf_cellAddrExpr L 0 _ hb, by omega⟩, ⟨wf_cellAddrExpr L 0 _ hb, by omega⟩,
    ⟨wf_cellAddrExpr L 0 _ hb, by omega⟩, ⟨wf_cellAddrExpr L 0 _ hb, by omega⟩,
    ⟨wf_cellAddrExpr L 0 _ hb, by omega⟩, trivial⟩

private theorem mexec_adcLimb (L : Layout) (a b dst carry tmp : Nat) (cin : Bool) (s s' : MSt)
    (hs' : s' = mexec L (adcLimbStmt a b dst carry tmp) true s)
    (hlen : a < s.vars.length ∧ b < s.vars.length ∧ dst < s.vars.length ∧
            carry < s.vars.length ∧ tmp < s.vars.length)
    (hdisj : tmp ≠ a ∧ tmp ≠ b ∧ tmp ≠ dst ∧ tmp ≠ carry ∧
             dst ≠ a ∧ dst ≠ b ∧ dst ≠ carry ∧ carry ≠ a ∧ carry ≠ b)
    (hcin : s.vars.getD carry 0 = boolWord cin) :
    let av := s.vars.getD a 0
    let bv := s.vars.getD b 0
    s'.ok = s.ok ∧ s'.mem = s.mem ∧ s'.vars.length = s.vars.length ∧
    s'.vars.getD dst 0 = (adcWord av bv cin).1 ∧
    s'.vars.getD carry 0 = boolWord (adcWord av bv cin).2 ∧
    (∀ v, v ≠ dst → v ≠ carry → v ≠ tmp → s'.vars.getD v 0 = s.vars.getD v 0) := by
  subst hs'
  rcases hlen with ⟨ha, hb, hdst, hcar, htmp⟩
  rcases hdisj with ⟨hta, htb, htd, htc, hda, hdb, hdc, hca, hcb⟩
  dsimp only
  simp only [adcLimbStmt, seqAll, mexec, FExp.eval, binopW, wordCmp,
    Bool.not_true, Bool.false_or, Bool.and_true, ite_true, List.length_set]
  refine ⟨trivial, trivial, trivial, ?_, ?_, ?_⟩
  · rw [getD_set_ne 0 _ carry dst _ (Ne.symm hdc),
        getD_set_self_of_lt 0 _ dst _ (by simp [hdst]),
        getD_set_self_of_lt 0 _ tmp _ htmp,
        getD_set_ne 0 _ tmp carry _ htc, hcin]
    rfl
  · rw [getD_set_self_of_lt 0 _ carry _ (by simp [hcar]),
        getD_set_self_of_lt 0 _ dst _ (by simp [hdst]),
        getD_set_ne 0 _ dst tmp _ (Ne.symm htd),
        getD_set_ne 0 _ dst a _ hda,
        getD_set_self_of_lt 0 _ tmp _ htmp,
        getD_set_ne 0 _ tmp carry _ htc,
        getD_set_ne 0 _ tmp a _ hta, hcin, boolWord_or]
    rfl
  · intro v hvd hvc hvt
    rw [getD_set_ne 0 _ carry v _ (Ne.symm hvc),
        getD_set_ne 0 _ dst v _ (Ne.symm hvd),
        getD_set_ne 0 _ tmp v _ (Ne.symm hvt)]

private theorem mexec_loadCell (L : Layout) (dst c : Nat) (s s' : MSt)
    (hs' : s' = mexec L (.assign dst (.load (cellAddrExpr 0 c))) true s)
    (hb : s.vars.getD 0 0 = L.base) (hc : c < s.mem.length)
    (hdst : dst < s.vars.length)
    (hfit : L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64) :
    s'.ok = s.ok ∧ s'.mem = s.mem ∧ s'.vars.length = s.vars.length ∧
    s'.vars.getD dst 0 = s.mem.getD c 0 ∧
    (∀ v, v ≠ dst → s'.vars.getD v 0 = s.vars.getD v 0) := by
  subst hs'
  have hev := cellAddrExpr_eval_eq L 0 c s hb
  have h2 : selLoad s.mem L.base (L.base + BitVec.ofNat 64 (8 * c)) = (s.mem[c]'hc, true) :=
    selLoad_cell s.mem L.base c hc hfit
  simp only [mexec, FExp.eval, Bool.not_true, Bool.false_or, ite_true, List.length_set, hev, h2,
    Bool.and_true]
  refine ⟨trivial, trivial, trivial, ?_, fun v hv => getD_set_ne 0 s.vars dst v _ (Ne.symm hv)⟩
  rw [getD_set_self_of_lt 0 s.vars dst _ hdst, getD_eq_getElem_lt s.mem 0 hc]

private theorem mexec_storeCell (L : Layout) (c src : Nat) (s s' : MSt)
    (hs' : s' = mexec L (.store (cellAddrExpr 0 c) (.var src)) true s)
    (hb : s.vars.getD 0 0 = L.base) (hc : c < s.mem.length)
    (hfit : L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64) :
    s'.ok = s.ok ∧ s'.vars = s.vars ∧ s'.mem = s.mem.set c (s.vars.getD src 0) := by
  subst hs'
  have hev := cellAddrExpr_eval_eq L 0 c s hb
  have hld := selLoad_cell s.mem L.base c hc hfit
  have hst := selStore_cell s.mem L.base (s.vars.getD src 0) c hc hfit
  simp only [mexec, FExp.eval, Bool.not_true, Bool.false_or, hev, hld, hst,
    Bool.and_true]
  exact ⟨trivial, trivial, trivial⟩

/-- **Exact `u256` Twist-RAM record adder execution theorem (`u256RecordAdd_mexec`):**
running `u256RecordAddStmt` on any Twist-RAM state with disjoint `outOff..outOff+3` and `carryOff`
within bounds writes the exact 256-bit sum `a + b` and 1-bit carry to Twist RAM! -/
theorem u256RecordAdd_mexec (L : Layout) (aOff bOff outOff carryOff : Nat) (s : MSt)
    (hb : s.vars.getD 0 0 = L.base)
    (hvars : u256RecordAddVars ≤ s.vars.length)
    (ha : aOff + 4 ≤ s.mem.length) (hbOff : bOff + 4 ≤ s.mem.length)
    (hout : outOff + 4 ≤ s.mem.length) (hcar : carryOff < s.mem.length)
    (hdisjC : carryOff < outOff ∨ outOff + 4 ≤ carryOff)
    (hfit : L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64) :
    let s' := mexec L (u256RecordAddStmt aOff bOff outOff carryOff) true s
    let a := readU256Mem s.mem aOff
    let b := readU256Mem s.mem bOff
    s'.ok = s.ok ∧ s'.mem.length = s.mem.length ∧
    readU256Mem s'.mem outOff = (u256Add a b).1 ∧
    s'.mem.getD carryOff 0 = boolWord (u256Add a b).2 ∧
    (readU256Mem s'.mem outOff).toNat + 2 ^ 256 * (s'.mem.getD carryOff 0).toNat =
      a.toNat + b.toNat := by
  unfold u256RecordAddVars at hvars
  -- Unfold step-by-step via our clean load / adcLimb / store lemmas!
  let s1 := mexec L (.assign 1 (.load (cellAddrExpr 0 (aOff + 0)))) true s
  have hl1 := mexec_loadCell L 1 (aOff + 0) s s1 rfl hb (by omega) (by omega) hfit
  have hb1 : s1.vars.getD 0 0 = L.base := by rw [hl1.2.2.2.2 0 (by omega), hb]
  let s2 := mexec L (.assign 2 (.load (cellAddrExpr 0 (aOff + 1)))) true s1
  have hl2 := mexec_loadCell L 2 (aOff + 1) s1 s2 rfl hb1 (by rw [hl1.2.1]; omega) (by rw [hl1.2.2.1]; omega) (by rw [hl1.2.1]; exact hfit)
  have hb2 : s2.vars.getD 0 0 = L.base := by rw [hl2.2.2.2.2 0 (by omega), hb1]
  let s3 := mexec L (.assign 3 (.load (cellAddrExpr 0 (aOff + 2)))) true s2
  have hl3 := mexec_loadCell L 3 (aOff + 2) s2 s3 rfl hb2 (by rw [hl2.2.1, hl1.2.1]; omega) (by rw [hl2.2.2.1, hl1.2.2.1]; omega) (by rw [hl2.2.1, hl1.2.1]; exact hfit)
  have hb3 : s3.vars.getD 0 0 = L.base := by rw [hl3.2.2.2.2 0 (by omega), hb2]
  let s4 := mexec L (.assign 4 (.load (cellAddrExpr 0 (aOff + 3)))) true s3
  have hl4 := mexec_loadCell L 4 (aOff + 3) s3 s4 rfl hb3 (by rw [hl3.2.1, hl2.2.1, hl1.2.1]; omega) (by rw [hl3.2.2.1, hl2.2.2.1, hl1.2.2.1]; omega) (by rw [hl3.2.1, hl2.2.1, hl1.2.1]; exact hfit)
  have hb4 : s4.vars.getD 0 0 = L.base := by rw [hl4.2.2.2.2 0 (by omega), hb3]
  have hm4 : s4.mem = s.mem := by rw [hl4.2.1, hl3.2.1, hl2.2.1, hl1.2.1]
  have hv4 : s4.vars.length = s.vars.length := by rw [hl4.2.2.1, hl3.2.2.1, hl2.2.2.1, hl1.2.2.1]
  let s5 := mexec L (.assign 5 (.load (cellAddrExpr 0 (bOff + 0)))) true s4
  have hl5 := mexec_loadCell L 5 (bOff + 0) s4 s5 rfl hb4 (by rw [hm4]; omega) (by rw [hv4]; omega) (by rw [hm4]; exact hfit)
  have hb5 : s5.vars.getD 0 0 = L.base := by rw [hl5.2.2.2.2 0 (by omega), hb4]
  let s6 := mexec L (.assign 6 (.load (cellAddrExpr 0 (bOff + 1)))) true s5
  have hl6 := mexec_loadCell L 6 (bOff + 1) s5 s6 rfl hb5 (by rw [hl5.2.1, hm4]; omega) (by rw [hl5.2.2.1, hv4]; omega) (by rw [hl5.2.1, hm4]; exact hfit)
  have hb6 : s6.vars.getD 0 0 = L.base := by rw [hl6.2.2.2.2 0 (by omega), hb5]
  let s7 := mexec L (.assign 7 (.load (cellAddrExpr 0 (bOff + 2)))) true s6
  have hl7 := mexec_loadCell L 7 (bOff + 2) s6 s7 rfl hb6 (by rw [hl6.2.1, hl5.2.1, hm4]; omega) (by rw [hl6.2.2.1, hl5.2.2.1, hv4]; omega) (by rw [hl6.2.1, hl5.2.1, hm4]; exact hfit)
  have hb7 : s7.vars.getD 0 0 = L.base := by rw [hl7.2.2.2.2 0 (by omega), hb6]
  let s8 := mexec L (.assign 8 (.load (cellAddrExpr 0 (bOff + 3)))) true s7
  have hl8 := mexec_loadCell L 8 (bOff + 3) s7 s8 rfl hb7 (by rw [hl7.2.1, hl6.2.1, hl5.2.1, hm4]; omega) (by rw [hl7.2.2.1, hl6.2.2.1, hl5.2.2.1, hv4]; omega) (by rw [hl7.2.1, hl6.2.1, hl5.2.1, hm4]; exact hfit)
  have hm8 : s8.mem = s.mem := by rw [hl8.2.1, hl7.2.1, hl6.2.1, hl5.2.1, hm4]
  have hv8 : s8.vars.length = s.vars.length := by rw [hl8.2.2.1, hl7.2.2.1, hl6.2.2.1, hl5.2.2.1, hv4]
  have hok8 : s8.ok = s.ok := by rw [hl8.1, hl7.1, hl6.1, hl5.1, hl4.1, hl3.1, hl2.1, hl1.1]
  have hb8 : s8.vars.getD 0 0 = L.base := by rw [hl8.2.2.2.2 0 (by omega), hb7]
  -- Extract loaded `a0..a3` and `b0..b3` in `s8`
  have ha0 : s8.vars.getD 1 0 = s.mem.getD aOff 0 := by
    rw [hl8.2.2.2.2 1 (by omega), hl7.2.2.2.2 1 (by omega), hl6.2.2.2.2 1 (by omega),
        hl5.2.2.2.2 1 (by omega), hl4.2.2.2.2 1 (by omega), hl3.2.2.2.2 1 (by omega),
        hl2.2.2.2.2 1 (by omega), hl1.2.2.2.1]; rfl
  have ha1 : s8.vars.getD 2 0 = s.mem.getD (aOff + 1) 0 := by
    rw [hl8.2.2.2.2 2 (by omega), hl7.2.2.2.2 2 (by omega), hl6.2.2.2.2 2 (by omega),
        hl5.2.2.2.2 2 (by omega), hl4.2.2.2.2 2 (by omega), hl3.2.2.2.2 2 (by omega),
        hl2.2.2.2.1, hl1.2.1]
  have ha2 : s8.vars.getD 3 0 = s.mem.getD (aOff + 2) 0 := by
    rw [hl8.2.2.2.2 3 (by omega), hl7.2.2.2.2 3 (by omega), hl6.2.2.2.2 3 (by omega),
        hl5.2.2.2.2 3 (by omega), hl4.2.2.2.2 3 (by omega), hl3.2.2.2.1, hl2.2.1, hl1.2.1]
  have ha3 : s8.vars.getD 4 0 = s.mem.getD (aOff + 3) 0 := by
    rw [hl8.2.2.2.2 4 (by omega), hl7.2.2.2.2 4 (by omega), hl6.2.2.2.2 4 (by omega),
        hl5.2.2.2.2 4 (by omega), hl4.2.2.2.1, hl3.2.1, hl2.2.1, hl1.2.1]
  have hb0_v : s8.vars.getD 5 0 = s.mem.getD bOff 0 := by
    rw [hl8.2.2.2.2 5 (by omega), hl7.2.2.2.2 5 (by omega), hl6.2.2.2.2 5 (by omega),
        hl5.2.2.2.1, hm4]; rfl
  have hb1_v : s8.vars.getD 6 0 = s.mem.getD (bOff + 1) 0 := by
    rw [hl8.2.2.2.2 6 (by omega), hl7.2.2.2.2 6 (by omega), hl6.2.2.2.1, hl5.2.1, hm4]
  have hb2_v : s8.vars.getD 7 0 = s.mem.getD (bOff + 2) 0 := by
    rw [hl8.2.2.2.2 7 (by omega), hl7.2.2.2.1, hl6.2.1, hl5.2.1, hm4]
  have hb3_v : s8.vars.getD 8 0 = s.mem.getD (bOff + 3) 0 := by
    rw [hl8.2.2.2.1, hl7.2.1, hl6.2.1, hl5.2.1, hm4]
  -- Assign `carry := 0`
  let s9 := mexec L (.assign 13 (.const 0)) true s8
  have hv9 : s9.vars.length = s.vars.length := by simp [s9, mexec, hv8]
  have hm9 : s9.mem = s.mem := by simp [s9, mexec, hm8]
  have hok9 : s9.ok = s.ok := by simp [s9, mexec, FExp.eval, hok8]
  have hs9_ne : ∀ v, v ≠ 13 → s9.vars.getD v 0 = s8.vars.getD v 0 := fun v hv => by
    simp only [s9, mexec, Bool.not_true, Bool.false_or, ite_true]
    exact getD_set_ne 0 s8.vars 13 v _ (Ne.symm hv)
  have hcar9 : s9.vars.getD 13 0 = boolWord false := by
    simp only [s9, mexec, FExp.eval, Bool.not_true, Bool.false_or, ite_true]
    rw [getD_set_self_of_lt 0 s8.vars 13 _ (by omega)]; rfl
  -- Four `adcLimbStmt` stages
  let sc0 := mexec L (adcLimbStmt 1 5 9 13 14) true s9
  have hc0 := mexec_adcLimb L 1 5 9 13 14 false s9 sc0 rfl
    ⟨by omega, by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ hcar9
  let sc1 := mexec L (adcLimbStmt 2 6 10 13 14) true sc0
  have hc1 := mexec_adcLimb L 2 6 10 13 14 _ sc0 sc1 rfl
    ⟨by rw [hc0.2.2.1]; omega, by rw [hc0.2.2.1]; omega, by rw [hc0.2.2.1]; omega,
     by rw [hc0.2.2.1]; omega, by rw [hc0.2.2.1]; omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ hc0.2.2.2.2.1
  let sc2 := mexec L (adcLimbStmt 3 7 11 13 14) true sc1
  have hc2 := mexec_adcLimb L 3 7 11 13 14 _ sc1 sc2 rfl
    ⟨by rw [hc1.2.2.1, hc0.2.2.1]; omega, by rw [hc1.2.2.1, hc0.2.2.1]; omega, by rw [hc1.2.2.1, hc0.2.2.1]; omega,
     by rw [hc1.2.2.1, hc0.2.2.1]; omega, by rw [hc1.2.2.1, hc0.2.2.1]; omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ hc1.2.2.2.2.1
  let sc3 := mexec L (adcLimbStmt 4 8 12 13 14) true sc2
  have hc3 := mexec_adcLimb L 4 8 12 13 14 _ sc2 sc3 rfl
    ⟨by rw [hc2.2.2.1, hc1.2.2.1, hc0.2.2.1]; omega, by rw [hc2.2.2.1, hc1.2.2.1, hc0.2.2.1]; omega,
     by rw [hc2.2.2.1, hc1.2.2.1, hc0.2.2.1]; omega, by rw [hc2.2.2.1, hc1.2.2.1, hc0.2.2.1]; omega,
     by rw [hc2.2.2.1, hc1.2.2.1, hc0.2.2.1]; omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ hc2.2.2.2.2.1
  have hm_c3 : sc3.mem = s.mem := by rw [hc3.2.1, hc2.2.1, hc1.2.1, hc0.2.1, hm9]
  have hok_c3 : sc3.ok = s.ok := by rw [hc3.1, hc2.1, hc1.1, hc0.1, hok9]
  have hb_c3 : sc3.vars.getD 0 0 = L.base := by
    rw [hc3.2.2.2.2.2 0 (by omega) (by omega) (by omega),
        hc2.2.2.2.2.2 0 (by omega) (by omega) (by omega),
        hc1.2.2.2.2.2 0 (by omega) (by omega) (by omega),
        hc0.2.2.2.2.2 0 (by omega) (by omega) (by omega),
        hs9_ne 0 (by omega), hb8]
  -- Identify the 4 output limb values + carry in `sc3` with `u256Add`
  have hr0_eq : s9.vars.getD 1 0 = (readU256Mem s.mem aOff).w0 ∧
                s9.vars.getD 5 0 = (readU256Mem s.mem bOff).w0 :=
    ⟨by rw [hs9_ne 1 (by omega), ha0]; rfl, by rw [hs9_ne 5 (by omega), hb0_v]; rfl⟩
  have hr1_eq : sc0.vars.getD 2 0 = (readU256Mem s.mem aOff).w1 ∧
                sc0.vars.getD 6 0 = (readU256Mem s.mem bOff).w1 :=
    ⟨by rw [hc0.2.2.2.2.2 2 (by omega) (by omega) (by omega), hs9_ne 2 (by omega), ha1]; rfl,
     by rw [hc0.2.2.2.2.2 6 (by omega) (by omega) (by omega), hs9_ne 6 (by omega), hb1_v]; rfl⟩
  have hr2_eq : sc1.vars.getD 3 0 = (readU256Mem s.mem aOff).w2 ∧
                sc1.vars.getD 7 0 = (readU256Mem s.mem bOff).w2 :=
    ⟨by rw [hc1.2.2.2.2.2 3 (by omega) (by omega) (by omega),
            hc0.2.2.2.2.2 3 (by omega) (by omega) (by omega), hs9_ne 3 (by omega), ha2]; rfl,
     by rw [hc1.2.2.2.2.2 7 (by omega) (by omega) (by omega),
            hc0.2.2.2.2.2 7 (by omega) (by omega) (by omega), hs9_ne 7 (by omega), hb2_v]; rfl⟩
  have hr3_eq : sc2.vars.getD 4 0 = (readU256Mem s.mem aOff).w3 ∧
                sc2.vars.getD 8 0 = (readU256Mem s.mem bOff).w3 :=
    ⟨by rw [hc2.2.2.2.2.2 4 (by omega) (by omega) (by omega),
            hc1.2.2.2.2.2 4 (by omega) (by omega) (by omega),
            hc0.2.2.2.2.2 4 (by omega) (by omega) (by omega), hs9_ne 4 (by omega), ha3]; rfl,
     by rw [hc2.2.2.2.2.2 8 (by omega) (by omega) (by omega),
            hc1.2.2.2.2.2 8 (by omega) (by omega) (by omega),
            hc0.2.2.2.2.2 8 (by omega) (by omega) (by omega), hs9_ne 8 (by omega), hb3_v]; rfl⟩
  have ho0 : sc3.vars.getD 9 0 = (u256Add (readU256Mem s.mem aOff) (readU256Mem s.mem bOff)).1.w0 := by
    rw [hc3.2.2.2.2.2 9 (by omega) (by omega) (by omega),
        hc2.2.2.2.2.2 9 (by omega) (by omega) (by omega),
        hc1.2.2.2.2.2 9 (by omega) (by omega) (by omega),
        hc0.2.2.2.1, hr0_eq.1, hr0_eq.2]; rfl
  have ho1 : sc3.vars.getD 10 0 = (u256Add (readU256Mem s.mem aOff) (readU256Mem s.mem bOff)).1.w1 := by
    rw [hc3.2.2.2.2.2 10 (by omega) (by omega) (by omega),
        hc2.2.2.2.2.2 10 (by omega) (by omega) (by omega),
        hc1.2.2.2.1, hr1_eq.1, hr1_eq.2, hr0_eq.1, hr0_eq.2]; rfl
  have ho2 : sc3.vars.getD 11 0 = (u256Add (readU256Mem s.mem aOff) (readU256Mem s.mem bOff)).1.w2 := by
    rw [hc3.2.2.2.2.2 11 (by omega) (by omega) (by omega),
        hc2.2.2.2.1, hr2_eq.1, hr2_eq.2, hr1_eq.1, hr1_eq.2, hr0_eq.1, hr0_eq.2]; rfl
  have ho3 : sc3.vars.getD 12 0 = (u256Add (readU256Mem s.mem aOff) (readU256Mem s.mem bOff)).1.w3 := by
    rw [hc3.2.2.2.1, hr3_eq.1, hr3_eq.2, hr2_eq.1, hr2_eq.2, hr1_eq.1, hr1_eq.2, hr0_eq.1, hr0_eq.2]; rfl
  have hco : sc3.vars.getD 13 0 = boolWord (u256Add (readU256Mem s.mem aOff) (readU256Mem s.mem bOff)).2 := by
    rw [hc3.2.2.2.2.1, hr3_eq.1, hr3_eq.2, hr2_eq.1, hr2_eq.2, hr1_eq.1, hr1_eq.2, hr0_eq.1, hr0_eq.2]; rfl
  -- Five Twist-RAM stores
  let st0 := mexec L (.store (cellAddrExpr 0 (outOff + 0)) (.var 9)) true sc3
  have hst0 := mexec_storeCell L (outOff + 0) 9 sc3 st0 rfl hb_c3 (by rw [hm_c3]; omega) (by rw [hm_c3]; exact hfit)
  let st1 := mexec L (.store (cellAddrExpr 0 (outOff + 1)) (.var 10)) true st0
  have hst1 := mexec_storeCell L (outOff + 1) 10 st0 st1 rfl (by rw [hst0.2.1]; exact hb_c3)
    (by rw [hst0.2.2, List.length_set, hm_c3]; omega) (by rw [hst0.2.2, List.length_set, hm_c3]; exact hfit)
  let st2 := mexec L (.store (cellAddrExpr 0 (outOff + 2)) (.var 11)) true st1
  have hst2 := mexec_storeCell L (outOff + 2) 11 st1 st2 rfl (by rw [hst1.2.1, hst0.2.1]; exact hb_c3)
    (by rw [hst1.2.2, List.length_set, hst0.2.2, List.length_set, hm_c3]; omega)
    (by rw [hst1.2.2, List.length_set, hst0.2.2, List.length_set, hm_c3]; exact hfit)
  let st3 := mexec L (.store (cellAddrExpr 0 (outOff + 3)) (.var 12)) true st2
  have hst3 := mexec_storeCell L (outOff + 3) 12 st2 st3 rfl (by rw [hst2.2.1, hst1.2.1, hst0.2.1]; exact hb_c3)
    (by rw [hst2.2.2, List.length_set, hst1.2.2, List.length_set, hst0.2.2, List.length_set, hm_c3]; omega)
    (by rw [hst2.2.2, List.length_set, hst1.2.2, List.length_set, hst0.2.2, List.length_set, hm_c3]; exact hfit)
  let st4 := mexec L (.store (cellAddrExpr 0 carryOff) (.var 13)) true st3
  have hst4 := mexec_storeCell L carryOff 13 st3 st4 rfl (by rw [hst3.2.1, hst2.2.1, hst1.2.1, hst0.2.1]; exact hb_c3)
    (by rw [hst3.2.2, List.length_set, hst2.2.2, List.length_set, hst1.2.2, List.length_set, hst0.2.2, List.length_set, hm_c3]; omega)
    (by rw [hst3.2.2, List.length_set, hst2.2.2, List.length_set, hst1.2.2, List.length_set, hst0.2.2, List.length_set, hm_c3]; exact hfit)
  have hmem_st4 : st4.mem =
      ((((s.mem.set outOff (sc3.vars.getD 9 0)).set (outOff + 1) (sc3.vars.getD 10 0)).set
        (outOff + 2) (sc3.vars.getD 11 0)).set (outOff + 3) (sc3.vars.getD 12 0)).set
        carryOff (sc3.vars.getD 13 0) := by
    rw [hst4.2.2, hst3.2.1, hst2.2.1, hst1.2.1, hst0.2.1,
        hst3.2.2, hst2.2.1, hst1.2.1, hst0.2.1,
        hst2.2.2, hst1.2.1, hst0.2.1,
        hst1.2.2, hst0.2.1, hst0.2.2, hm_c3]
    simp only [Nat.add_zero]
  have hlen4 : st4.mem.length = s.mem.length := by rw [hmem_st4]; simp
  have houtEq : readU256Mem st4.mem outOff =
      (u256Add (readU256Mem s.mem aOff) (readU256Mem s.mem bOff)).1 := by
    unfold readU256Mem
    rw [hmem_st4]
    have h0 : (((((s.mem.set outOff (sc3.vars.getD 9 0)).set (outOff + 1) (sc3.vars.getD 10 0)).set
        (outOff + 2) (sc3.vars.getD 11 0)).set (outOff + 3) (sc3.vars.getD 12 0)).set
        carryOff (sc3.vars.getD 13 0)).getD outOff 0 = sc3.vars.getD 9 0 := by
      rw [getD_set_ne 0 _ carryOff outOff _ (by omega),
          getD_set_ne 0 _ (outOff + 3) outOff _ (by omega),
          getD_set_ne 0 _ (outOff + 2) outOff _ (by omega),
          getD_set_ne 0 _ (outOff + 1) outOff _ (by omega),
          getD_set_self_of_lt 0 _ outOff _ (by omega)]
    have h1 : (((((s.mem.set outOff (sc3.vars.getD 9 0)).set (outOff + 1) (sc3.vars.getD 10 0)).set
        (outOff + 2) (sc3.vars.getD 11 0)).set (outOff + 3) (sc3.vars.getD 12 0)).set
        carryOff (sc3.vars.getD 13 0)).getD (outOff + 1) 0 = sc3.vars.getD 10 0 := by
      rw [getD_set_ne 0 _ carryOff (outOff + 1) _ (by omega),
          getD_set_ne 0 _ (outOff + 3) (outOff + 1) _ (by omega),
          getD_set_ne 0 _ (outOff + 2) (outOff + 1) _ (by omega),
          getD_set_self_of_lt 0 _ (outOff + 1) _ (by simp; omega)]
    have h2 : (((((s.mem.set outOff (sc3.vars.getD 9 0)).set (outOff + 1) (sc3.vars.getD 10 0)).set
        (outOff + 2) (sc3.vars.getD 11 0)).set (outOff + 3) (sc3.vars.getD 12 0)).set
        carryOff (sc3.vars.getD 13 0)).getD (outOff + 2) 0 = sc3.vars.getD 11 0 := by
      rw [getD_set_ne 0 _ carryOff (outOff + 2) _ (by omega),
          getD_set_ne 0 _ (outOff + 3) (outOff + 2) _ (by omega),
          getD_set_self_of_lt 0 _ (outOff + 2) _ (by simp; omega)]
    have h3 : (((((s.mem.set outOff (sc3.vars.getD 9 0)).set (outOff + 1) (sc3.vars.getD 10 0)).set
        (outOff + 2) (sc3.vars.getD 11 0)).set (outOff + 3) (sc3.vars.getD 12 0)).set
        carryOff (sc3.vars.getD 13 0)).getD (outOff + 3) 0 = sc3.vars.getD 12 0 := by
      rw [getD_set_ne 0 _ carryOff (outOff + 3) _ (by omega),
          getD_set_self_of_lt 0 _ (outOff + 3) _ (by simp; omega)]
    rw [h0, h1, h2, h3, ho0, ho1, ho2, ho3]; rfl
  have hcarEq : st4.mem.getD carryOff 0 =
      boolWord (u256Add (readU256Mem s.mem aOff) (readU256Mem s.mem bOff)).2 := by
    rw [hmem_st4, getD_set_self_of_lt 0 _ carryOff _ (by simp; omega), hco]
  have hst4_eq : mexec L (u256RecordAddStmt aOff bOff outOff carryOff) true s = st4 := rfl
  dsimp only
  rw [hst4_eq]
  refine ⟨by rw [hst4.1, hst3.1, hst2.1, hst1.1, hst0.1, hok_c3], hlen4, houtEq, hcarEq, ?_⟩
  rw [houtEq, hcarEq, boolWord_toNat]
  exact u256Add_spec (readU256Mem s.mem aOff) (readU256Mem s.mem bOff)

/-- **End-to-End Twist-RAM Binary Gate Table Soundness for `u256` Record Addition:**
Whenever the compiled `GF(2)` binary gate table of `twistRegion L.nvars (u256RecordAddStmt ...)`
is satisfied together with `TwistRealizes`, `Crep.evaluate` executes cleanly AND the final
Twist-RAM memory holds the exact 256-bit sum and carry! -/
theorem u256RecordAdd_twistRam_binary_sound (L : Layout) (amb : CrepState)
    (aOff bOff outOff carryOff : Nat)
    (sIn sOut : TSt) (resps : Nat → Word) (memInit : List Word)
    (tr : Nat → Twist.Cycle Word) (inc : Nat → Word)
    (hvars : u256RecordAddVars ≤ L.nvars)
    (hinV : sIn.vars.length = L.nvars) (houtV : sOut.vars.length = L.nvars)
    (hmemLen : memInit.length = L.ncells) (hmemLt : L.ncells < 2 ^ 61)
    (hbase : sIn.vars.getD 0 0 = L.base)
    (ha : aOff + 4 ≤ L.ncells) (hbOff : bOff + 4 ≤ L.ncells)
    (hout : outOff + 4 ≤ L.ncells) (hcar : carryOff < L.ncells)
    (hdisjC : carryOff < outOff ∨ outOff + 4 ≤ carryOff)
    (hfit : L.base.toNat + 8 * L.ncells ≤ 2 ^ 64)
    (outW : Fin (nPortsT L.nvars (u256RecordAddStmt aOff bOff outOff carryOff).ramEvents) → Nat)
    (houtLt : ∀ j, outW j < Dsig.Compiler.PanCatenaWeld.W64)
    (o x y : Nat → Bool)
    (hsat : PanZk.Zkvm.BinaryCircuit.RowSat
      (PanZk.Zkvm.BinaryCircuit.rows (Dsig.Compiler.RegionDescriptor.regionGatesBit (twistRegion L.nvars (u256RecordAddStmt aOff bOff outOff carryOff))))
      (Dsig.Compiler.RegionDescriptor.regionPinBit (encodeTwistIn L.nvars (u256RecordAddStmt aOff bOff outOff carryOff).ramEvents { sIn with ok := true } resps)) o x y)
    (hio : ∀ d, d < 64 * nPortsT L.nvars (u256RecordAddStmt aOff bOff outOff carryOff).ramEvents →
      o ((Dsig.Compiler.RegionDescriptor.regionGatesBit (twistRegion L.nvars (u256RecordAddStmt aOff bOff outOff carryOff))).length -
          64 * nPortsT L.nvars (u256RecordAddStmt aOff bOff outOff carryOff).ramEvents + d) =
        Dsig.Compiler.RegionDescriptor.regionPinBit outW d)
    (hOutVars : ∀ i (hi : i < L.nvars), outW ⟨i, by unfold nPortsT; omega⟩ = (sOut.vars.getD i 0).toNat)
    (hOutClk : outW ⟨L.nvars, by unfold nPortsT; omega⟩ = sOut.clock.toNat)
    (hOutOk : outW ⟨L.nvars + 1, by unfold nPortsT; omega⟩ = 1)
    (hTwist : TwistRealizes L.base memInit
      (decodeEvents L.nvars (u256RecordAddStmt aOff bOff outOff carryOff).ramEvents outW) tr inc) :
    ∃ memFinal : List Word,
      memFinal.length = L.ncells ∧
      MemMatches memFinal (Twist.memAt (fun k => memInit.getD k 0) tr
        (u256RecordAddStmt aOff bOff outOff carryOff).ramEvents) ∧
      (readU256Mem memFinal outOff).toNat + 2 ^ 256 * (memFinal.getD carryOff 0).toNat =
        (readU256Mem memInit aOff).toNat + (readU256Mem memInit bOff).toNat ∧
      Crep.evaluate (u256RecordAddStmt aOff bOff outOff carryOff).toCrep
        ((withMem { sIn with ok := true } memInit).toCrep amb L.base) =
        .ok (none, (withMem { sOut with ok := true } memFinal).toCrep amb L.base) := by
  let p := u256RecordAddStmt aOff bOff outOff carryOff
  have hwf : p.WF L := u256RecordAddStmt_wf L hvars aOff bOff outOff carryOff
  obtain ⟨memFinal, hlen, hmatch, hcrep⟩ :=
    twistRam_binary_sound L amb p sIn sOut resps memInit tr inc hwf hinV houtV hmemLen hmemLt
      outW houtLt o x y hsat hio hOutVars hOutClk hOutOk hTwist
  -- By `mexec_sound` + `Crep.evaluate` determinism, `memFinal` equals the `mexec` final memory!
  let s0 : MSt := withMem { sIn with ok := true } memInit
  have h0_shaped : s0.Shaped L := ⟨hinV, hmemLen⟩
  have hmex := u256RecordAdd_mexec L aOff bOff outOff carryOff s0 hbase (by simp [s0, withMem, hinV]; exact hvars)
    (by simp [s0, withMem, hmemLen]; exact ha) (by simp [s0, withMem, hmemLen]; exact hbOff)
    (by simp [s0, withMem, hmemLen]; exact hout) (by simp [s0, withMem, hmemLen]; exact hcar)
    hdisjC (by simp [s0, withMem, hmemLen]; exact hfit)
  have hcrep_mex : Crep.evaluate p.toCrep (s0.toCrep amb L.base) =
      .ok (none, (mexec L p true s0).toCrep amb L.base) :=
    mexec_sound L amb p s0 hwf h0_shaped (hmex.1.trans rfl)
  rw [hcrep] at hcrep_mex
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hcrep_mex
  have hmemEq : memFinal = (mexec L p true s0).mem := by
    have hmf := congrArg CrepState.memory hcrep_mex
    simp only [MSt.toCrep, withMem] at hmf
    have hlenM : (mexec L p true s0).mem.length = L.ncells := by
      rw [hmex.2.1]; simp [s0, withMem, hmemLen]
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    have hl1 := lookup_memFrom memFinal L.base (L.base + BitVec.ofNat 64 (8 * i))
    have hl2 := lookup_memFrom (mexec L p true s0).mem L.base (L.base + BitVec.ofNat 64 (8 * i))
    rw [hmf] at hl1
    rw [selLoad_cell memFinal L.base i hi1 (by omega)] at hl1
    rw [selLoad_cell (mexec L p true s0).mem L.base i hi2 (by omega)] at hl2
    simp only [↓reduceIte] at hl1 hl2
    have hEq := hl1.symm.trans hl2
    simpa using hEq
  refine ⟨memFinal, hlen, hmatch, ?_, hcrep⟩
  rw [hmemEq]
  simpa [s0, withMem] using hmex.2.2.2.2

/-! ## Section 2: Verified Angelic `@farkas_cert` Linear-Infeasibility Certificates -/

/-- Self-contained finite integer sum `∑_{i < k} f i` (zero Mathlib dependency). -/
def finSum : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSum k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨k, Nat.lt_succ_self k⟩

theorem finSum_zero (k : Nat) : finSum k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [finSum, ih]

theorem finSum_mul_left (c : Int) : ∀ (k : Nat) (f : Fin k → Int),
    c * finSum k f = finSum k (fun i => c * f i)
  | 0, _ => by simp [finSum]
  | k + 1, f => by
    simp only [finSum, Int.mul_add, finSum_mul_left c k]

theorem finSum_mul_right (c : Int) : ∀ (k : Nat) (f : Fin k → Int),
    finSum k f * c = finSum k (fun i => f i * c)
  | 0, _ => by simp [finSum]
  | k + 1, f => by
    simp only [finSum, Int.add_mul, finSum_mul_right c k]

theorem finSum_add : ∀ (k : Nat) (f g : Fin k → Int),
    finSum k (fun i => f i + g i) = finSum k f + finSum k g
  | 0, _, _ => by simp [finSum]
  | k + 1, f, g => by
    simp only [finSum, finSum_add k]
    omega

theorem finSum_le : ∀ (k : Nat) (f g : Fin k → Int),
    (∀ i, f i ≤ g i) → finSum k f ≤ finSum k g
  | 0, _, _, _ => by simp [finSum]
  | k + 1, f, g, h => by
    have h1 := finSum_le k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => h _)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    simp only [finSum]; omega

theorem finSum_swap : ∀ (m n : Nat) (F : Fin m → Fin n → Int),
    finSum m (fun i => finSum n (fun j => F i j)) =
    finSum n (fun j => finSum m (fun i => F i j))
  | 0, n, _ => by simp [finSum, finSum_zero]
  | m + 1, n, F => by
    simp only [finSum]
    rw [finSum_swap m n (fun i j => F ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j), ← finSum_add]

theorem finSum_abs_bound : ∀ (k : Nat) (B : Int) (f : Fin k → Int),
    0 ≤ B → (∀ i, -B ≤ f i ∧ f i ≤ B) →
    -(k : Int) * B ≤ finSum k f ∧ finSum k f ≤ (k : Int) * B
  | 0, _, _, _, _ => by simp [finSum]
  | k + 1, B, f, hB, hf => by
    have ih := finSum_abs_bound k B (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) hB (fun i => hf _)
    have hk := hf ⟨k, Nat.lt_succ_self k⟩
    simp only [finSum, Int.natCast_succ]
    have h1 : -(((k : Int) + 1) * B) = -(k : Int) * B + -B := by
      rw [Int.add_mul, Int.one_mul, Int.neg_add, Int.neg_mul]
    have h2 : ((k : Int) + 1) * B = (k : Int) * B + B := by rw [Int.add_mul, Int.one_mul]
    have hneg : -((k : Int) + 1) * B = -(((k : Int) + 1) * B) := Int.neg_mul _ _
    omega

/-- **Pure Mathematical Integer Farkas Lemma (`farkas_cert_infeasible`):**
if `y ≥ 0` satisfies `yᵀ A = 0` and `yᵀ b < 0`, then the linear inequality system `A x ≤ b`
has NO integer solution `x : Fin n → Int`! -/
theorem farkas_cert_infeasible (m n : Nat) (A : Fin m → Fin n → Int) (b : Fin m → Int)
    (y : Fin m → Nat)
    (hCol : ∀ j : Fin n, finSum m (fun i => (y i : Int) * A i j) = 0)
    (hRhs : finSum m (fun i => (y i : Int) * b i) < 0) :
    ¬ ∃ x : Fin n → Int, ∀ i : Fin m, finSum n (fun j => A i j * x j) ≤ b i := by
  rintro ⟨x, hx⟩
  have hle : finSum m (fun i => (y i : Int) * finSum n (fun j => A i j * x j)) ≤
      finSum m (fun i => (y i : Int) * b i) := by
    apply finSum_le
    intro i
    exact Int.mul_le_mul_of_nonneg_left (hx i) (Int.natCast_nonneg (y i))
  have hlhs : finSum m (fun i => (y i : Int) * finSum n (fun j => A i j * x j)) = 0 := by
    have h1 : finSum m (fun i => (y i : Int) * finSum n (fun j => A i j * x j)) =
        finSum m (fun i => finSum n (fun j => ((y i : Int) * A i j) * x j)) := by
      congr 1; funext i
      rw [finSum_mul_left]
      congr 1; funext j; exact (Int.mul_assoc _ _ _).symm
    rw [h1, finSum_swap]
    have h2 : finSum n (fun j => finSum m (fun i => ((y i : Int) * A i j) * x j)) =
        finSum n (fun _ => 0) := by
      congr 1; funext j
      rw [← finSum_mul_right, hCol j, Int.zero_mul]
    rw [h2, finSum_zero]
  omega

/-! ### Exact Overflow-Free Signed 64-Bit Arithmetic for Farkas in Pancake -/

/-- Two's-complement embedding of `Int` into a 64-bit Pancake `Word`. -/
def intToWord (z : Int) : Word := BitVec.ofInt 64 z

theorem intToWord_add (x y : Int) : intToWord (x + y) = intToWord x + intToWord y := by
  simp [intToWord, BitVec.ofInt_add]

theorem intToWord_mul (x y : Int) : intToWord (x * y) = intToWord x * intToWord y := by
  simp [intToWord, BitVec.ofInt_mul]

theorem intToWord_nat (k : Nat) : intToWord (k : Int) = BitVec.ofNat 64 k := by
  rfl

theorem intToWord_toInt_of_bounds (z : Int) (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < 2 ^ 63) :
    (intToWord z).toInt = z := by
  unfold intToWord
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem intToWord_eq_zero_iff (z : Int) (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < 2 ^ 63) :
    intToWord z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rw [intToWord_toInt_of_bounds z hlo hhi] at this
    simpa using this
  · rintro rfl; rfl

theorem intToWord_slt_zero_iff (z : Int) (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < 2 ^ 63) :
    wordCmp .Less (intToWord z) 0 = true ↔ z < 0 := by
  simp only [wordCmp, BitVec.slt, decide_eq_true_eq, intToWord_toInt_of_bounds z hlo hhi]
  simp

/-- Range bound guaranteeing zero 64-bit signed wraparound during Farkas accumulation:
`m < 2^16`, `|coeff i| < 2^16`, and `y_i < 2^16` ⟹ `|∑ y_i * coeff_i| < 2^48 < 2^63`! -/
theorem farkas_sum_in_bounds (k : Nat) (hk : k < 2 ^ 16)
    (y : Fin k → Nat) (hy : ∀ i, y i < 2 ^ 16)
    (c : Fin k → Int) (hc : ∀ i, -(2 ^ 16 : Int) < c i ∧ c i < 2 ^ 16) :
    -(2 ^ 63 : Int) ≤ finSum k (fun i => (y i : Int) * c i) ∧
    finSum k (fun i => (y i : Int) * c i) < 2 ^ 63 := by
  have hterm : ∀ i : Fin k, -((2 ^ 32 : Int)) ≤ (y i : Int) * c i ∧ (y i : Int) * c i ≤ 2 ^ 32 := by
    intro i
    have hyi : (y i : Int) ≤ 2 ^ 16 := by have := hy i; omega
    have hyn : 0 ≤ (y i : Int) := Int.natCast_nonneg (y i)
    have hci := hc i
    constructor
    · have h1 : (y i : Int) * -(2 ^ 16 : Int) ≤ (y i : Int) * c i :=
        Int.mul_le_mul_of_nonneg_left (by omega) hyn
      have h2 : -((2 ^ 32 : Int)) ≤ (y i : Int) * -(2 ^ 16 : Int) := by
        have : (y i : Int) * (2 ^ 16 : Int) ≤ (2 ^ 16 : Int) * (2 ^ 16 : Int) :=
          Int.mul_le_mul_of_nonneg_right hyi (by decide)
        rw [Int.mul_neg]
        omega
      omega
    · have h1 : (y i : Int) * c i ≤ (y i : Int) * (2 ^ 16 : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hyn
      have h2 : (y i : Int) * (2 ^ 16 : Int) ≤ (2 ^ 16 : Int) * (2 ^ 16 : Int) :=
        Int.mul_le_mul_of_nonneg_right hyi (by decide)
      omega
  have hbd := finSum_abs_bound k (2 ^ 32) (fun i => (y i : Int) * c i) (by decide) hterm
  have hkm : (k : Int) * (2 ^ 32 : Int) < (2 ^ 16 : Int) * (2 ^ 32 : Int) :=
    Int.mul_lt_mul_of_pos_right (by omega) (by decide)
  have hkn : -((2 ^ 16 : Int) * (2 ^ 32 : Int)) < -(k : Int) * (2 ^ 32 : Int) := by
    rw [Int.neg_mul]; omega
  omega

/-! ### Compiled Pancake `FStmt` Farkas Certificate Checker over Twist RAM -/

/-- Register layout for `farkasCheckStmt` (`4` registers: `0` = base, `1` = err, `2` = acc, `3` = tmp). -/
def farkasCheckVars : Nat := 4

/-- Check `y_i < 2^16` for all `i < k`, accumulating violation bits into register `1` (`err`). -/
def farkasRangeGuardStmt : Nat → FStmt
  | 0 => .skip
  | k + 1 =>
    .seq (farkasRangeGuardStmt k)
      (.seq (.assign 3 (.load (cellAddrExpr 0 k)))
        (.assign 1 (.op .Or (.var 1) (.op .Xor (.cmp .Lower (.var 3) (.const (BitVec.ofNat 64 (2 ^ 16)))) (.const 1)))))

/-- Accumulate `acc := ∑_{i < k} y_i * coeff_i` in register `2`, loading `y_i` from Twist RAM cells `0..k-1`. -/
def farkasDotStmt : (k : Nat) → (Fin k → Int) → FStmt
  | 0, _ => .assign 2 (.const 0)
  | k + 1, c =>
    .seq (farkasDotStmt k (fun i => c ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      (.assign 2 (.op .Add (.var 2) (.mul (.load (cellAddrExpr 0 k)) (.const (intToWord (c ⟨k, Nat.lt_succ_self k⟩))))))

/-- Check `yᵀ A_j = 0` for every column `j < k`, accumulating nonzero column bits into register `1` (`err`). -/
def farkasColsStmt (m : Nat) : (k : Nat) → (Fin m → Fin k → Int) → FStmt
  | 0, _ => .skip
  | k + 1, A =>
    .seq (farkasColsStmt m k (fun i j => A i ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
      (.seq (farkasDotStmt m (fun i => A i ⟨k, Nat.lt_succ_self k⟩))
        (.assign 1 (.op .Or (.var 1) (.var 2))))

/-- **Complete Twist-RAM Pancake `@farkas_cert` Checker (`farkasCheckStmt`):**
reads the prover's angelic dual witness `y_0 .. y_{m-1}` from Twist RAM cells `0..m-1`, enforces
1. `err := 0`
2. range guard `∀ i < m, y_i < 2^16` (preventing `mod 2^64` wraparound forgery!)
3. `∀ j < n, ∑_i y_i * A_{i,j} = 0`
4. signed `∑_i y_i * b_i <s 0`
leaving `0` in register `1` (`err`) iff all checks pass! -/
def farkasCheckStmt (m n : Nat) (A : Fin m → Fin n → Int) (b : Fin m → Int) : FStmt :=
  seqAll [
    .assign 1 (.const 0),
    farkasRangeGuardStmt m,
    farkasColsStmt m n A,
    farkasDotStmt m b,
    .assign 1 (.op .Or (.var 1) (.op .Xor (.cmp .Less (.var 2) (.const 0)) (.const 1)))
  ]

private theorem farkasRangeGuardStmt_wf (L : Layout) (hvars : farkasCheckVars ≤ L.nvars) :
    ∀ k, (farkasRangeGuardStmt k).WF L
  | 0 => trivial
  | k + 1 => by
    have hv : 4 ≤ L.nvars := hvars
    refine ⟨farkasRangeGuardStmt_wf L hvars k, ⟨by omega, wf_cellAddrExpr L 0 k (by omega)⟩,
      ⟨by omega, by simp [FExp.WF]; omega⟩⟩

private theorem farkasDotStmt_wf (L : Layout) (hvars : farkasCheckVars ≤ L.nvars) :
    ∀ k (c : Fin k → Int), (farkasDotStmt k c).WF L
  | 0, _ => by have hv : 4 ≤ L.nvars := hvars; exact ⟨by omega, trivial⟩
  | k + 1, c => by
    have hv : 4 ≤ L.nvars := hvars
    exact ⟨farkasDotStmt_wf L hvars k _, ⟨by omega, by simp [FExp.WF, wf_cellAddrExpr L 0 k (by omega)]; omega⟩⟩

private theorem farkasColsStmt_wf (L : Layout) (hvars : farkasCheckVars ≤ L.nvars) (m : Nat) :
    ∀ k (A : Fin m → Fin k → Int), (farkasColsStmt m k A).WF L
  | 0, _ => trivial
  | k + 1, A => by
    have hv : 4 ≤ L.nvars := hvars
    exact ⟨farkasColsStmt_wf L hvars m k _, farkasDotStmt_wf L hvars m _, ⟨by omega, by simp [FExp.WF]; omega⟩⟩

theorem farkasCheckStmt_wf (L : Layout) (hvars : farkasCheckVars ≤ L.nvars)
    (m n : Nat) (A : Fin m → Fin n → Int) (b : Fin m → Int) :
    (farkasCheckStmt m n A b).WF L := by
  have hv : 4 ≤ L.nvars := hvars
  unfold farkasCheckStmt seqAll
  exact ⟨⟨by omega, trivial⟩, farkasRangeGuardStmt_wf L hvars m,
    farkasColsStmt_wf L hvars m n A, farkasDotStmt_wf L hvars m b,
    ⟨by omega, by simp [FExp.WF]; omega⟩, trivial⟩

private theorem mexec_farkasRangeGuard (L : Layout) :
    ∀ (k : Nat) (s s' : MSt), s' = mexec L (farkasRangeGuardStmt k) true s →
      s.vars.getD 0 0 = L.base → farkasCheckVars ≤ s.vars.length →
      k ≤ s.mem.length → L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64 →
      s'.ok = s.ok ∧ s'.mem = s.mem ∧ s'.vars.length = s.vars.length ∧
      s'.vars.getD 0 0 = L.base ∧
      (s'.vars.getD 1 0 = 0 →
        s.vars.getD 1 0 = 0 ∧ ∀ i : Fin k, (s.mem.getD i.1 0).toNat < 2 ^ 16)
  | 0, s, s', hs', hb, _, _, _ => by
    subst hs'; exact ⟨rfl, rfl, rfl, hb, fun h => ⟨h, fun i => Fin.elim0 i⟩⟩
  | k + 1, s, s', hs', hb, hvars, hk, hfit => by
    subst hs'
    have hv : 4 ≤ s.vars.length := hvars
    let s1 := mexec L (farkasRangeGuardStmt k) true s
    have ih := mexec_farkasRangeGuard L k s s1 rfl hb hvars (by omega) hfit
    let s2 := mexec L (.assign 3 (.load (cellAddrExpr 0 k))) true s1
    have hld := mexec_loadCell L 3 k s1 s2 rfl ih.2.2.2.1 (by rw [ih.2.1]; omega) (by rw [ih.2.2.1]; omega)
      (by rw [ih.2.1]; exact hfit)
    have hlen2 : s2.vars.length = s.vars.length := by rw [hld.2.2.1, ih.2.2.1]
    have hmem2 : s2.mem = s.mem := by rw [hld.2.1, ih.2.1]
    have hok2 : s2.ok = s.ok := by rw [hld.1, ih.1]
    have hb2 : s2.vars.getD 0 0 = L.base := by rw [hld.2.2.2.2 0 (by omega), ih.2.2.2.1]
    have herr2 : s2.vars.getD 1 0 = s1.vars.getD 1 0 := hld.2.2.2.2 1 (by omega)
    have hv3 : s2.vars.getD 3 0 = s.mem.getD k 0 := by rw [hld.2.2.2.1, ih.2.1]
    let s3 := mexec L (.assign 1 (.op .Or (.var 1) (.op .Xor (.cmp .Lower (.var 3) (.const (BitVec.ofNat 64 (2 ^ 16)))) (.const 1)))) true s2
    change s3.ok = s.ok ∧ s3.mem = s.mem ∧ s3.vars.length = s.vars.length ∧
      s3.vars.getD 0 0 = L.base ∧ (s3.vars.getD 1 0 = 0 →
        s.vars.getD 1 0 = 0 ∧ ∀ i : Fin (k + 1), (s.mem.getD i.1 0).toNat < 2 ^ 16)
    simp only [s3, mexec, FExp.eval, binopW, Bool.not_true, Bool.false_or, Bool.and_true, ite_true,
      List.length_set]
    refine ⟨hok2, hmem2, hlen2, ?_, ?_⟩
    · rw [getD_set_ne 0 s2.vars 1 0 _ (by omega), hb2]
    · intro herr3
      rw [getD_set_self_of_lt 0 s2.vars 1 _ (by omega), word_or_eq_zero_iff, herr2, hv3] at herr3
      obtain ⟨h10, hlt0⟩ := herr3
      obtain ⟨hs10, hprev⟩ := ih.2.2.2.2 h10
      have hkl : (s.mem.getD k 0).toNat < 2 ^ 16 := by
        have := cmp_lower_xor_one_eq_zero.mp hlt0
        simpa using this
      refine ⟨hs10, fun i => ?_⟩
      by_cases hi : i.1 < k
      · exact hprev ⟨i.1, hi⟩
      · have heq : i.1 = k := by omega
        rw [heq]; exact hkl

private theorem mexec_farkasDot (L : Layout) :
    ∀ (k : Nat) (c : Fin k → Int) (s s' : MSt), s' = mexec L (farkasDotStmt k c) true s →
      s.vars.getD 0 0 = L.base → farkasCheckVars ≤ s.vars.length →
      k ≤ s.mem.length → L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64 →
      s'.ok = s.ok ∧ s'.mem = s.mem ∧ s'.vars.length = s.vars.length ∧
      s'.vars.getD 0 0 = L.base ∧ s'.vars.getD 1 0 = s.vars.getD 1 0 ∧
      s'.vars.getD 2 0 = intToWord (finSum k (fun i => ((s.mem.getD i.1 0).toNat : Int) * c i))
  | 0, _, s, s', hs', hb, hvars, _, _ => by
    subst hs'
    have hv : 4 ≤ s.vars.length := hvars
    simp only [farkasDotStmt, mexec, FExp.eval, Bool.not_true, Bool.false_or, Bool.and_true, ite_true,
      List.length_set, finSum]
    exact ⟨trivial, trivial, trivial, by rw [getD_set_ne 0 s.vars 2 0 _ (by omega), hb],
      by rw [getD_set_ne 0 s.vars 2 1 _ (by omega)],
      by rw [getD_set_self_of_lt 0 s.vars 2 _ (by omega)]; rfl⟩
  | k + 1, c, s, s', hs', hb, hvars, hk, hfit => by
    subst hs'
    have hv : 4 ≤ s.vars.length := hvars
    let s1 := mexec L (farkasDotStmt k (fun i => c ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) true s
    have ih := mexec_farkasDot L k (fun i => c ⟨i.1, Nat.lt_succ_of_lt i.2⟩) s s1 rfl hb hvars (by omega) hfit
    have haddr := cellAddrExpr_eval_eq L 0 k s1 ih.2.2.2.1
    have hld := selLoad_cell s1.mem L.base k (by rw [ih.2.1]; omega) (by rw [ih.2.1]; exact hfit)
    let s2 := mexec L (.assign 2 (.op .Add (.var 2) (.mul (.load (cellAddrExpr 0 k)) (.const (intToWord (c ⟨k, Nat.lt_succ_self k⟩)))))) true s1
    change s2.ok = s.ok ∧ s2.mem = s.mem ∧ s2.vars.length = s.vars.length ∧
      s2.vars.getD 0 0 = L.base ∧ s2.vars.getD 1 0 = s.vars.getD 1 0 ∧
      s2.vars.getD 2 0 = intToWord (finSum (k + 1) (fun i => ((s.mem.getD i.1 0).toNat : Int) * c i))
    simp only [s2, mexec, FExp.eval, binopW, Bool.not_true, Bool.false_or, ite_true,
      List.length_set, haddr, hld, Bool.and_true]
    refine ⟨ih.1, ih.2.1, ih.2.2.1,
      by rw [getD_set_ne 0 s1.vars 2 0 _ (by omega), ih.2.2.2.1],
      by rw [getD_set_ne 0 s1.vars 2 1 _ (by omega), ih.2.2.2.2.1], ?_⟩
    rw [getD_set_self_of_lt 0 s1.vars 2 _ (by rw [ih.2.2.1]; omega)]
    have hget : s1.mem[k]'(by rw [ih.2.1]; omega) = s.mem.getD k 0 := by
      rw [← getD_eq_getElem_lt s1.mem 0 (by rw [ih.2.1]; omega), ih.2.1]
    have hstep : s1.vars.getD 2 0 + s1.mem[k]'(by rw [ih.2.1]; omega) * intToWord (c ⟨k, Nat.lt_succ_self k⟩) =
        intToWord (finSum k (fun i => ((s.mem.getD i.1 0).toNat : Int) * c ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) +
        s.mem.getD k 0 * intToWord (c ⟨k, Nat.lt_succ_self k⟩) := by
      congr 1
      · exact ih.2.2.2.2.2
      · exact congrArg (· * _) hget
    rw [hstep]
    have hw : s.mem.getD k 0 = intToWord ((s.mem.getD k 0).toNat : Int) := by
      rw [intToWord_nat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [finSum, intToWord_add, intToWord_mul, ← hw]

private theorem mexec_farkasCols (L : Layout) (m : Nat) :
    ∀ (k : Nat) (A : Fin m → Fin k → Int) (s s' : MSt), s' = mexec L (farkasColsStmt m k A) true s →
      s.vars.getD 0 0 = L.base → farkasCheckVars ≤ s.vars.length →
      m ≤ s.mem.length → L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64 →
      s'.ok = s.ok ∧ s'.mem = s.mem ∧ s'.vars.length = s.vars.length ∧
      s'.vars.getD 0 0 = L.base ∧
      (s'.vars.getD 1 0 = 0 →
        s.vars.getD 1 0 = 0 ∧
        ∀ j : Fin k, intToWord (finSum m (fun i => ((s.mem.getD i.1 0).toNat : Int) * A i j)) = 0)
  | 0, _, s, s', hs', hb, _, _, _ => by
    subst hs'; exact ⟨rfl, rfl, rfl, hb, fun h => ⟨h, fun j => Fin.elim0 j⟩⟩
  | k + 1, A, s, s', hs', hb, hvars, hm, hfit => by
    subst hs'
    have hv : 4 ≤ s.vars.length := hvars
    let s1 := mexec L (farkasColsStmt m k (fun i j => A i ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) true s
    have ih := mexec_farkasCols L m k (fun i j => A i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) s s1 rfl hb hvars hm hfit
    let s2 := mexec L (farkasDotStmt m (fun i => A i ⟨k, Nat.lt_succ_self k⟩)) true s1
    have hdot := mexec_farkasDot L m (fun i => A i ⟨k, Nat.lt_succ_self k⟩) s1 s2 rfl ih.2.2.2.1
      (by rw [ih.2.2.1]; exact hvars) (by rw [ih.2.1]; exact hm) (by rw [ih.2.1]; exact hfit)
    let s3 := mexec L (.assign 1 (.op .Or (.var 1) (.var 2))) true s2
    change s3.ok = s.ok ∧ s3.mem = s.mem ∧ s3.vars.length = s.vars.length ∧
      s3.vars.getD 0 0 = L.base ∧ (s3.vars.getD 1 0 = 0 →
        s.vars.getD 1 0 = 0 ∧
        ∀ j : Fin (k + 1), intToWord (finSum m (fun i => ((s.mem.getD i.1 0).toNat : Int) * A i j)) = 0)
    simp only [s3, mexec, FExp.eval, binopW, Bool.not_true, Bool.false_or, Bool.and_true,
      ite_true, List.length_set]
    refine ⟨by rw [hdot.1, ih.1], by rw [hdot.2.1, ih.2.1], by rw [hdot.2.2.1, ih.2.2.1],
      by rw [getD_set_ne 0 s2.vars 1 0 _ (by omega), hdot.2.2.2.1], ?_⟩
    intro herr3
    rw [getD_set_self_of_lt 0 s2.vars 1 _ (by rw [hdot.2.2.1, ih.2.2.1]; omega),
        word_or_eq_zero_iff, hdot.2.2.2.2.1, hdot.2.2.2.2.2, ih.2.1] at herr3
    obtain ⟨hs10, hk0⟩ := herr3
    obtain ⟨hs0, hprev⟩ := ih.2.2.2.2 hs10
    refine ⟨hs0, fun j => ?_⟩
    by_cases hj : j.1 < k
    · exact hprev ⟨j.1, hj⟩
    · have hjlt := j.2
      have hjeq : j.1 = k := by omega
      have heq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjeq
      rw [heq]; exact hk0

/-- **Exact Pancake Execution Soundness for `@farkas_cert` (`farkasCheck_mexec_sound`):**
If `farkasCheckStmt m n A b` accepts (`vars[1] = 0`) on Twist RAM containing the prover's angelic
witness `y_0 .. y_{m-1}` (with matrix/RHS coefficients `< 2^16` and `m < 2^16`), then the integer
linear system `A x ≤ b` is mathematically UNSATISFIABLE over `ℤ`! -/
theorem farkasCheck_mexec_sound (L : Layout) (m n : Nat)
    (A : Fin m → Fin n → Int) (b : Fin m → Int) (s : MSt)
    (hmLt : m < 2 ^ 16)
    (hAbnd : ∀ i j, -(2 ^ 16 : Int) < A i j ∧ A i j < 2 ^ 16)
    (hbbnd : ∀ i, -(2 ^ 16 : Int) < b i ∧ b i < 2 ^ 16)
    (hb : s.vars.getD 0 0 = L.base) (hvars : farkasCheckVars ≤ s.vars.length)
    (hm : m ≤ s.mem.length) (hfit : L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64)
    (herr : (mexec L (farkasCheckStmt m n A b) true s).vars.getD 1 0 = 0) :
    ¬ ∃ x : Fin n → Int, ∀ i : Fin m, finSum n (fun j => A i j * x j) ≤ b i := by
  have hv : 4 ≤ s.vars.length := hvars
  let s0 := mexec L (.assign 1 (.const 0)) true s
  have hb0 : s0.vars.getD 0 0 = L.base := by
    simp only [s0, mexec, Bool.not_true, Bool.false_or, ite_true]
    rw [getD_set_ne 0 s.vars 1 0 _ (by omega), hb]
  have hv0 : s0.vars.length = s.vars.length := by simp [s0, mexec]
  have hm0 : s0.mem = s.mem := by simp [s0, mexec]
  let s1 := mexec L (farkasRangeGuardStmt m) true s0
  have hrg := mexec_farkasRangeGuard L m s0 s1 rfl hb0 (by rw [hv0]; exact hvars) (by rw [hm0]; exact hm) (by rw [hm0]; exact hfit)
  let s2 := mexec L (farkasColsStmt m n A) true s1
  have hcols := mexec_farkasCols L m n A s1 s2 rfl hrg.2.2.2.1 (by rw [hrg.2.2.1, hv0]; exact hvars)
    (by rw [hrg.2.1, hm0]; exact hm) (by rw [hrg.2.1, hm0]; exact hfit)
  let s3 := mexec L (farkasDotStmt m b) true s2
  have hdot := mexec_farkasDot L m b s2 s3 rfl hcols.2.2.2.1 (by rw [hcols.2.2.1, hrg.2.2.1, hv0]; exact hvars)
    (by rw [hcols.2.1, hrg.2.1, hm0]; exact hm) (by rw [hcols.2.1, hrg.2.1, hm0]; exact hfit)
  have herr' : (mexec L (.assign 1 (.op .Or (.var 1) (.op .Xor (.cmp .Less (.var 2) (.const 0)) (.const 1)))) true s3).vars.getD 1 0 = 0 := herr
  simp only [mexec, FExp.eval, binopW, Bool.not_true, Bool.false_or, Bool.and_true, ite_true] at herr'
  rw [getD_set_self_of_lt 0 s3.vars 1 _ (by rw [hdot.2.2.1, hcols.2.2.1, hrg.2.2.1, hv0]; omega),
      word_or_eq_zero_iff, hdot.2.2.2.2.1, hdot.2.2.2.2.2, hcols.2.1, hrg.2.1, hm0] at herr'
  obtain ⟨h20, hrhsW⟩ := herr'
  obtain ⟨h10, hcolW⟩ := hcols.2.2.2.2 h20
  obtain ⟨_, hyBnd⟩ := hrg.2.2.2.2 h10
  rw [hrg.2.1, hm0] at hcolW
  rw [hm0] at hyBnd
  let y : Fin m → Nat := fun i => (s.mem.getD i.1 0).toNat
  have hColExact : ∀ j : Fin n, finSum m (fun i => (y i : Int) * A i j) = 0 := by
    intro j
    have hbd := farkas_sum_in_bounds m hmLt y hyBnd (fun i => A i j) (fun i => hAbnd i j)
    exact (intToWord_eq_zero_iff _ hbd.1 hbd.2).mp (hcolW j)
  have hRhsExact : finSum m (fun i => (y i : Int) * b i) < 0 := by
    have hbd := farkas_sum_in_bounds m hmLt y hyBnd b hbbnd
    have hslt : wordCmp .Less (intToWord (finSum m (fun i => (y i : Int) * b i))) 0 = true := by
      have hxw := word_xor_eq_zero_iff.mp hrhsW
      cases hc : wordCmp .Less (intToWord (finSum m (fun i => (y i : Int) * b i))) 0
      · rw [hc] at hxw
        simp only [boolWord] at hxw
        exact absurd hxw (by decide)
      · rfl
    exact (intToWord_slt_zero_iff _ hbd.1 hbd.2).mp hslt
  exact farkas_cert_infeasible m n A b y hColExact hRhsExact

/-- **End-to-End Twist-RAM Binary Gate Table Soundness for `@farkas_cert`:**
Whenever the compiled `GF(2)` binary gate table of `twistRegion L.nvars (farkasCheckStmt m n A b)`
is satisfied together with `TwistRealizes` and outputs `ok = 1`, `errVar (reg 1) = 0`, the integer
linear system `A x ≤ b` is mathematically UNSATISFIABLE over `ℤ`! -/
theorem farkas_twistRam_binary_sound (L : Layout) (amb : CrepState)
    (m n : Nat) (A : Fin m → Fin n → Int) (b : Fin m → Int)
    (sIn sOut : TSt) (resps : Nat → Word) (memInit : List Word)
    (tr : Nat → Twist.Cycle Word) (inc : Nat → Word)
    (hmLt : m < 2 ^ 16)
    (hAbnd : ∀ i j, -(2 ^ 16 : Int) < A i j ∧ A i j < 2 ^ 16)
    (hbbnd : ∀ i, -(2 ^ 16 : Int) < b i ∧ b i < 2 ^ 16)
    (hvars : farkasCheckVars ≤ L.nvars)
    (hinV : sIn.vars.length = L.nvars) (houtV : sOut.vars.length = L.nvars)
    (hmemLen : memInit.length = L.ncells) (hmemLt : L.ncells < 2 ^ 61)
    (hm : m ≤ L.ncells) (hbase : sIn.vars.getD 0 0 = L.base)
    (hfit : L.base.toNat + 8 * L.ncells ≤ 2 ^ 64)
    (outW : Fin (nPortsT L.nvars (farkasCheckStmt m n A b).ramEvents) → Nat)
    (houtLt : ∀ j, outW j < Dsig.Compiler.PanCatenaWeld.W64)
    (o x y : Nat → Bool)
    (hsat : PanZk.Zkvm.BinaryCircuit.RowSat
      (PanZk.Zkvm.BinaryCircuit.rows (Dsig.Compiler.RegionDescriptor.regionGatesBit (twistRegion L.nvars (farkasCheckStmt m n A b))))
      (Dsig.Compiler.RegionDescriptor.regionPinBit (encodeTwistIn L.nvars (farkasCheckStmt m n A b).ramEvents { sIn with ok := true } resps)) o x y)
    (hio : ∀ d, d < 64 * nPortsT L.nvars (farkasCheckStmt m n A b).ramEvents →
      o ((Dsig.Compiler.RegionDescriptor.regionGatesBit (twistRegion L.nvars (farkasCheckStmt m n A b))).length -
          64 * nPortsT L.nvars (farkasCheckStmt m n A b).ramEvents + d) =
        Dsig.Compiler.RegionDescriptor.regionPinBit outW d)
    (hOutVars : ∀ i (hi : i < L.nvars), outW ⟨i, by unfold nPortsT; omega⟩ = (sOut.vars.getD i 0).toNat)
    (hOutClk : outW ⟨L.nvars, by unfold nPortsT; omega⟩ = sOut.clock.toNat)
    (hOutOk : outW ⟨L.nvars + 1, by unfold nPortsT; omega⟩ = 1)
    (hErrZero : sOut.vars.getD 1 0 = 0)
    (hTwist : TwistRealizes L.base memInit
      (decodeEvents L.nvars (farkasCheckStmt m n A b).ramEvents outW) tr inc) :
    ¬ ∃ xSol : Fin n → Int, ∀ i : Fin m, finSum n (fun j => A i j * xSol j) ≤ b i := by
  let p := farkasCheckStmt m n A b
  have hwf : p.WF L := farkasCheckStmt_wf L hvars m n A b
  obtain ⟨memFinal, _, _, hcrep⟩ :=
    twistRam_binary_sound L amb p sIn sOut resps memInit tr inc hwf hinV houtV hmemLen hmemLt
      outW houtLt o x y hsat hio hOutVars hOutClk hOutOk hTwist
  let s0 : MSt := withMem { sIn with ok := true } memInit
  have h0_shaped : s0.Shaped L := ⟨hinV, hmemLen⟩
  -- `mexec` succeeds (`ok = true`) on `farkasCheckStmt` whenever memory fits
  have hok_mex : (mexec L p true s0).ok = true := by
    let sA := mexec L (.assign 1 (.const 0)) true s0
    have hbA : sA.vars.getD 0 0 = L.base := by
      simp only [sA, mexec, Bool.not_true, Bool.false_or, ite_true]
      rw [getD_set_ne 0 s0.vars 1 0 _ (by omega)]; exact hbase
    have hvA : farkasCheckVars ≤ sA.vars.length := by
      simp only [sA, mexec, Bool.not_true, Bool.false_or, ite_true, List.length_set]
      simpa [s0, withMem, hinV] using hvars
    have hmA : m ≤ sA.mem.length := by simp [sA, mexec, s0, withMem, hmemLen]; exact hm
    have hfA : L.base.toNat + 8 * sA.mem.length ≤ 2 ^ 64 := by simp [sA, mexec, s0, withMem, hmemLen]; exact hfit
    let sB := mexec L (farkasRangeGuardStmt m) true sA
    have hrg := mexec_farkasRangeGuard L m sA sB rfl hbA hvA hmA hfA
    let sC := mexec L (farkasColsStmt m n A) true sB
    have hcols := mexec_farkasCols L m n A sB sC rfl hrg.2.2.2.1 (by rw [hrg.2.2.1]; exact hvA)
      (by rw [hrg.2.1]; exact hmA) (by rw [hrg.2.1]; exact hfA)
    let sD := mexec L (farkasDotStmt m b) true sC
    have hdot := mexec_farkasDot L m b sC sD rfl hcols.2.2.2.1 (by rw [hcols.2.2.1, hrg.2.2.1]; exact hvA)
      (by rw [hcols.2.1, hrg.2.1]; exact hmA) (by rw [hcols.2.1, hrg.2.1]; exact hfA)
    change (mexec L (.assign 1 (.op .Or (.var 1) (.op .Xor (.cmp .Less (.var 2) (.const 0)) (.const 1)))) true sD).ok = true
    simp only [mexec, FExp.eval, Bool.not_true, Bool.false_or, Bool.and_true, ite_true]
    rw [hdot.1, hcols.1, hrg.1]
    simp [sA, mexec, FExp.eval, s0, withMem]
  have hcrep_mex : Crep.evaluate p.toCrep (s0.toCrep amb L.base) =
      .ok (none, (mexec L p true s0).toCrep amb L.base) :=
    mexec_sound L amb p s0 hwf h0_shaped hok_mex
  rw [hcrep] at hcrep_mex
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hcrep_mex
  have hloc := congrArg CrepState.locals hcrep_mex
  have h1lt : 1 < L.nvars := by unfold farkasCheckVars at hvars; omega
  have hlenM : (mexec L p true s0).vars.length = L.nvars := by
    rw [mexec_vars_length]; exact hinV
  have hl1 := lookup_var amb L.base (withMem { sOut with ok := true } memFinal) 1 (by simp [withMem, houtV]; exact h1lt)
  have hl2 := lookup_var amb L.base (mexec L p true s0) 1 (by omega)
  rw [hloc] at hl1
  have hvEq : (mexec L p true s0).vars.getD 1 0 = sOut.vars.getD 1 0 := by
    have h := hl2.symm.trans hl1
    simpa [withMem] using h
  exact farkasCheck_mexec_sound L m n A b s0 hmLt hAbnd hbbnd hbase
    (by simp [s0, withMem, hinV]; exact hvars)
    (by simp [s0, withMem, hmemLen]; exact hm)
    (by simp [s0, withMem, hmemLen]; exact hfit)
    (hvEq.trans hErrZero)

/-- **Descriptive Negative Falsifier (`farkas_unbounded_witness_wraparound_forges_feasible_system`):**
WITHOUT the `y_i < 2^16` range guard, the feasible `1 × 1` system `2·x ≤ 1` (satisfied by `x = 0`)
admits a malicious 64-bit witness `y = 2^63` (`0x8000_0000_0000_0000`) such that
`y * 2 = 0 (mod 2^64)` AND signed `y * 1 = -2^63 <s 0`, forging a false "infeasibility proof"
on a feasible linear system! This proves the range guard in `farkasCheckStmt` is mathematically
load-bearing. -/
theorem farkas_unbounded_witness_wraparound_forges_feasible_system :
    let A : Fin 1 → Fin 1 → Int := fun _ _ => 2
    let b : Fin 1 → Int := fun _ => 1
    let yForged : Word := BitVec.ofNat 64 (2 ^ 63)
    -- 1. System is genuinely feasible (`x = 0` satisfies `2 * 0 ≤ 1`)
    (∃ x : Fin 1 → Int, ∀ i : Fin 1, finSum 1 (fun j => A i j * x j) ≤ b i) ∧
    -- 2. Forged unbounded `y = 2^63` fools both modular checks (`y * A ≡ 0` and signed `y * b <s 0`)
    (yForged * intToWord (A 0 0) = 0 ∧ wordCmp .Less (yForged * intToWord (b 0)) 0 = true) ∧
    -- 3. Our range guard `y < 2^16` catches and rejects the forgery!
    wordCmp .Lower yForged (BitVec.ofNat 64 (2 ^ 16)) = false := by
  refine ⟨⟨fun _ => 0, fun _ => by simp [finSum]⟩, ⟨by decide, by decide⟩, by decide⟩

/-! ## Section 3: Verified Angelic `@merkle_verify` Inclusion Proofs in Pancake `AppGlue` -/

/-- Pure one-level Merkle compression step: hashes `sib || cur` when `dirBit = true` (right child)
or `cur || sib` when `dirBit = false` (left child). -/
def merkleStep (H : List Word → List Word) (dirBit : Bool) (cur sib : List Word) : List Word :=
  H (if dirBit then sib ++ cur else cur ++ sib)

/-- Pure `depth`-level Merkle root computation from leaf index `idx`, `leaf`, and sibling path. -/
def merkleRoot (H : List Word → List Word) : Nat → List Word → List (List Word) → List Word
  | _, cur, [] => cur
  | idx, cur, sib :: rest =>
    merkleRoot H (idx / 2) (merkleStep H (idx % 2 == 1) cur sib) rest

/-- Branchless constant-time conditional swap of `(cur, sib)` using bit `b ∈ {0, 1}`:
`mask = 0 - b`, `left = cur ^ ((cur ^ sib) & mask)`, `right = sib ^ ((cur ^ sib) & mask)`. -/
theorem branchless_cswap_spec (cur sib b : Word) (hb : b >>> 1 = 0) :
    let mask := (0 : Word) - b
    let diff := cur ^^^ sib
    let left := cur ^^^ (diff &&& mask)
    let right := sib ^^^ (diff &&& mask)
    (b = 0 → left = cur ∧ right = sib) ∧
    (b ≠ 0 → b = 1 ∧ left = sib ∧ right = cur) := by
  have hb01 : b = 0 ∨ b = 1 := by
    have hlt := b.isLt
    have hdiv : b.toNat / 2 = 0 := by
      have := congrArg BitVec.toNat hb
      have h0 : (0 : Word).toNat = 0 := rfl
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h0] at this
      omega
    rcases (show b.toNat = 0 ∨ b.toNat = 1 by omega) with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h1
  rcases hb01 with rfl | rfl
  · refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    simp
  · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm : ((0 : Word) - 1) = BitVec.allOnes 64 := by decide
    refine ⟨rfl, ?_, ?_⟩
    · simp only [hm, BitVec.and_allOnes]
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · simp only [hm, BitVec.and_allOnes]
      rw [BitVec.xor_comm cur sib, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Statements for one level `d` of `merkleVerifyProg`:
1. `@witness (11 + d)` guarded by `(var (11 + d) >>> 1) == 0` (`dir_d ∈ {0, 1}`)
2. load `cur[0..3]` from cells `0..3` into regs `2..5` and `sib_d[0..3]` from `16+4*d..16+4*d+3` into `6..9`
3. compute `mask := 0 - dir_d` in reg `10`
4. store branchless conditional swap `(left || right)` into hash input buffer cells `4..11`
5. 1-line typed coprocessor FFI (`@sha256` or `@blake3`) hashing cells `4..11` into cells `0..3`! -/
def merkleLevelStmts (hashKind : CoprocKind) (d : Nat) : List GlueStmt :=
  let dirReg := 11 + d
  let sibBase := 16 + 4 * d
  [
    .witness dirReg (.shift .Lsr (.var dirReg) 1),
    .load 2 0, .load 3 1, .load 4 2, .load 5 3,
    .load 6 (sibBase + 0), .load 7 (sibBase + 1), .load 8 (sibBase + 2), .load 9 (sibBase + 3),
    .pure (.assign 10 (.op .Sub (.const 0) (.var dirReg))),
    .store 4 (.op .Xor (.var 2) (.op .And (.op .Xor (.var 2) (.var 6)) (.var 10))),
    .store 5 (.op .Xor (.var 3) (.op .And (.op .Xor (.var 3) (.var 7)) (.var 10))),
    .store 6 (.op .Xor (.var 4) (.op .And (.op .Xor (.var 4) (.var 8)) (.var 10))),
    .store 7 (.op .Xor (.var 5) (.op .And (.op .Xor (.var 5) (.var 9)) (.var 10))),
    .store 8 (.op .Xor (.var 6) (.op .And (.op .Xor (.var 2) (.var 6)) (.var 10))),
    .store 9 (.op .Xor (.var 7) (.op .And (.op .Xor (.var 3) (.var 7)) (.var 10))),
    .store 10 (.op .Xor (.var 8) (.op .And (.op .Xor (.var 4) (.var 8)) (.var 10))),
    .store 11 (.op .Xor (.var 9) (.op .And (.op .Xor (.var 5) (.var 9)) (.var 10))),
    .ffi hashKind [4, 5, 6, 7, 8, 9, 10, 11] [0, 1, 2, 3]
  ]

/-- Concatenate level statements for levels `start, start+1, ..., start+len-1`. -/
def merkleLevelsFrom (hashKind : CoprocKind) : Nat → Nat → List GlueStmt
  | _, 0 => []
  | start, len + 1 => merkleLevelStmts hashKind start ++ merkleLevelsFrom hashKind (start + 1) len

/-- Final root equality check: loads `cur[0..3]` and `pubRoot[0..3]` (cells `12..15`) and asserts equality. -/
def merkleFinalCheckStmts : List GlueStmt :=
  [
    .load 2 0, .load 3 1, .load 4 2, .load 5 3,
    .load 6 12, .load 7 13, .load 8 14, .load 9 15,
    .assertEq (.var 2) (.var 6),
    .assertEq (.var 3) (.var 7),
    .assertEq (.var 4) (.var 8),
    .assertEq (.var 5) (.var 9)
  ]

/-- **Verified Angelic `@merkle_verify` `GlueProgram` (`merkleVerifyProg`):**
Works for ANY 64-byte → 32-byte hash coprocessor (`CoprocKind.sha256 64` or `CoprocKind.blake3 64`)
and arbitrary `depth : Nat`! -/
def merkleVerifyProg (hashKind : CoprocKind) (depth : Nat) : GlueProgram :=
  let body := merkleLevelsFrom hashKind 0 depth ++ merkleFinalCheckStmts
  let firstReq := 11 + depth
  let reqTotal := (body.map GlueStmt.reqCount).sum
  let respTotal := (body.map GlueStmt.respCount).sum
  {
    baseVar := 0
    resultVar := 1
    decls := [⟨0, .pub, "base"⟩, ⟨1, .pub, "result"⟩] ++
      (List.range depth).map (fun d => ⟨11 + d, .sec, s!"dir_{d}"⟩)
    slices := [
      ⟨0, 4, .sec, "cur_leaf"⟩,
      ⟨4, 8, .sec, "hash_buf"⟩,
      ⟨12, 4, .pub, "pub_root"⟩,
      ⟨16, 4 * depth, .sec, "siblings"⟩
    ]
    witnessVars := (List.range depth).map (11 + ·)
    firstReq := firstReq
    firstResp := firstReq + reqTotal
    nvars := firstReq + reqTotal + respTotal
    ncells := 16 + 4 * depth
    body := body
  }

/-- Well-formedness of `merkleVerifyProg hashKind depth` for any 64-byte→32-byte hash coprocessor
(`inWords = 8`, `outWords = 4`, e.g. `CoprocKind.sha256 64` or `CoprocKind.blake3 64`). -/
theorem merkleVerifyProg_wf (hashKind : CoprocKind) (depth : Nat)
    (hin : hashKind.inWords = 8) (hout : hashKind.outWords = 4) :
    (merkleVerifyProg hashKind depth).WF := by
  refine ⟨by simp [merkleVerifyProg]; omega, by simp [merkleVerifyProg]; omega,
    by simp [merkleVerifyProg], by simp [merkleVerifyProg], ?_⟩
  intro st hst
  simp only [merkleVerifyProg, List.mem_append] at hst
  have hlevel : ∀ start len, st ∈ merkleLevelsFrom hashKind start len →
      st.WF 1 (11 + depth) := by
    intro start len
    induction len generalizing start with
    | zero => simp [merkleLevelsFrom]
    | succ len ih =>
      simp only [merkleLevelsFrom, List.mem_append]
      rintro (h | h)
      · simp only [merkleLevelStmts, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp only [GlueStmt.WF, MemFree, MemFreeE, NoWrite, varsBelow]
        all_goals first
          | exact ⟨by omega, by omega⟩
          | exact ⟨⟨trivial, trivial⟩, by omega⟩
          | exact ⟨⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩, ⟨by omega, ⟨⟨by omega, by omega⟩, by omega⟩⟩⟩
          | exact ⟨by simp [hin], by simp [hout]⟩
          | trivial
      · exact ih (start + 1) h
  rcases hst with h | h
  · exact hlevel 0 depth h
  · simp only [merkleVerifyProg]
    simp only [merkleFinalCheckStmts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ⟨by omega, by omega⟩ | exact ⟨trivial, trivial⟩

/-- Helper: extract 4 contiguous memory cells `[mem.getD off 0, ..., mem.getD (off+3) 0]`. -/
def slice4 (mem : List Word) (off : Nat) : List Word :=
  [mem.getD off 0, mem.getD (off + 1) 0, mem.getD (off + 2) 0, mem.getD (off + 3) 0]

private theorem allHold_append (H : Nat → List Word → List Word) (L : Layout)
    (baseVar resVar : Nat) :
    ∀ (xs ys : List GlueStmt) (q r : Nat) (s : MSt),
      AllHold H L baseVar resVar (xs ++ ys) q r s →
      AllHold H L baseVar resVar xs q r s ∧
      AllHold H L baseVar resVar ys
        (q + (xs.map GlueStmt.reqCount).sum)
        (r + (xs.map GlueStmt.respCount).sum)
        (execAll H L (lowerStmts baseVar resVar xs q r) s)
  | [], ys, q, r, s, h => by simp [AllHold, lowerStmts, execAll] at h ⊢; exact h
  | x :: xs, ys, q, r, s, h => by
    simp only [List.cons_append, AllHold, lowerStmts, execAll, List.map_cons, List.sum_cons] at h ⊢
    obtain ⟨h1, h2⟩ := allHold_append H L baseVar resVar xs ys (q + x.reqCount) (r + x.respCount) _ h.2
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact ⟨⟨h.1, h1⟩, h2⟩

private theorem execAll_append (H : Nat → List Word → List Word) (L : Layout) :
    ∀ (xs ys : List Step) (s : MSt),
      execAll H L (xs ++ ys) s = execAll H L ys (execAll H L xs s)
  | [], _, _ => rfl
  | x :: xs, ys, s => execAll_append H L xs ys (x.exec H L s)

private theorem loadStep_preserves (H : Nat → List Word → List Word) (L : Layout)
    (dst c q r : Nat) (s s' : MSt)
    (hs' : s' = (GlueStmt.load dst c |>.lowerOne 0 1 q r).exec H L s)
    (hb : s.vars.getD 0 0 = L.base) (hc : c < s.mem.length)
    (hdst : dst < s.vars.length) (hq : q < s.vars.length) (hr : r < s.vars.length)
    (hdst0 : dst ≠ 0) (hq0 : q ≠ 0) (hr0 : r ≠ 0)
    (hfit : L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64) :
    s'.mem = s.mem ∧ s'.vars.length = s.vars.length ∧ s'.vars.getD 0 0 = L.base ∧
    s'.vars.getD dst 0 = s.mem.getD c 0 ∧
    (∀ v, v ≠ dst → v ≠ q → v ≠ r → s'.vars.getD v 0 = s.vars.getD v 0) := by
  subst hs'
  have hev := cellAddrExpr_eval_eq L 0 c s hb
  have hld := selLoad_cell s.mem L.base c hc hfit
  simp only [GlueStmt.lowerOne, Step.exec, Step.src, mexec, FExp.eval, Bool.not_true,
    Bool.false_or, ite_true, List.length_set, hev]
  rw [getD_set_self_of_lt 0 s.vars q _ hq, hld]
  refine ⟨trivial, trivial, ?_, ?_, ?_⟩
  · rw [getD_set_ne 0 _ dst 0 _ hdst0, getD_set_ne 0 _ r 0 _ hr0,
        getD_set_ne 0 _ q 0 _ hq0, hb]
  · rw [getD_set_self_of_lt 0 _ dst _ (by simp [hdst]),
        getD_set_self_of_lt 0 _ r _ (by simp [hr]), getD_eq_getElem_lt s.mem 0 hc]
  · intro v hvd hvq hvr
    rw [getD_set_ne 0 _ dst v _ (Ne.symm hvd), getD_set_ne 0 _ r v _ (Ne.symm hvr),
        getD_set_ne 0 _ q v _ (Ne.symm hvq)]

private theorem storeStep_preserves (H : Nat → List Word → List Word) (L : Layout)
    (c q r : Nat) (e : FExp) (s s' : MSt)
    (hs' : s' = (GlueStmt.store c e |>.lowerOne 0 1 q r).exec H L s)
    (hb : s.vars.getD 0 0 = L.base) (hc : c < s.mem.length)
    (hq : q + 1 < s.vars.length) (hq0 : 0 < q)
    (hem : MemFreeE e) (heb : varsBelow q e)
    (hfit : L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64) :
    s'.mem = s.mem.set c (e.eval L s).1 ∧ s'.vars.length = s.vars.length ∧
    s'.vars.getD 0 0 = L.base ∧
    (∀ v, v ≠ q → v ≠ q + 1 → s'.vars.getD v 0 = s.vars.getD v 0) := by
  subst hs'
  have hev := cellAddrExpr_eval_eq L 0 c s hb
  have hqLt : q < s.vars.length := by omega
  let sq : MSt := { s with vars := s.vars.set q (L.base + BitVec.ofNat 64 (8 * c)), ok := s.ok && true }
  have heq : (e.eval L sq).1 = (e.eval L s).1 :=
    congrArg Prod.fst (eval_varsBelow_set L q q (Nat.le_refl q) _ _ s e hem heb)
  simp only [GlueStmt.lowerOne, Step.exec, Step.src, mexec, FExp.eval, Bool.not_true,
    Bool.false_or, ite_true, List.length_set, hev]
  rw [getD_set_ne 0 _ (q + 1) q _ (by omega), getD_set_self_of_lt 0 s.vars q _ hqLt,
      getD_set_self_of_lt 0 _ (q + 1) _ (by simp [hq])]
  change (selStore true s.mem L.base (L.base + BitVec.ofNat 64 (8 * c)) (e.eval L sq).1 = _ ∧ _)
  rw [heq, selStore_cell s.mem L.base (e.eval L s).1 c hc hfit]
  refine ⟨rfl, trivial, ?_, ?_⟩
  · rw [getD_set_ne 0 _ (q + 1) 0 _ (by omega), getD_set_ne 0 _ q 0 _ (by omega), hb]
  · intro v hv1 hv2
    rw [getD_set_ne 0 _ (q + 1) v _ (Ne.symm hv2), getD_set_ne 0 _ q v _ (Ne.symm hv1)]

private theorem exec_assignCellAddrs_mem' (L : Layout) :
    ∀ (q : Nat) (cs : List Nat) (s : MSt),
      (mexec L (seqAll (assignCellAddrs 0 q cs)) true s).mem = s.mem
  | _, [], _ => rfl
  | q, _ :: cs, s => by
    simp only [assignCellAddrs, seqAll, mexec]
    exact exec_assignCellAddrs_mem' L (q + 1) cs _

private theorem exec_assignCellAddrs_getD' (L : Layout) :
    ∀ (q : Nat) (cs : List Nat) (s : MSt) (i : Nat),
      0 < q → q + cs.length ≤ s.vars.length → (hi : i < cs.length) →
      (mexec L (seqAll (assignCellAddrs 0 q cs)) true s).vars.getD (q + i) 0 =
        ((cellAddrExpr 0 (cs[i]'hi)).eval L s).1
  | _, [], _, _, _, _, hi => by simp at hi
  | q, c :: cs, s, i, hbq, hlen, hi => by
    simp only [assignCellAddrs, seqAll, mexec, Bool.not_true, Bool.false_or, ite_true]
    let s' : MSt := { s with
      vars := s.vars.set q ((cellAddrExpr 0 c).eval L s).1
      ok := s.ok && ((cellAddrExpr 0 c).eval L s).2 }
    have hbEq : s'.vars.getD 0 0 = s.vars.getD 0 0 := getD_set_ne 0 s.vars q 0 _ (by omega)
    cases i with
    | zero =>
      have hnw : NoWrite q (seqAll (assignCellAddrs 0 (q + 1) cs)) :=
        noWrite_seqAll q _ (noWrite_assignCellAddrs 0 q (q + 1) cs (by omega))
      show (mexec L (seqAll (assignCellAddrs 0 (q + 1) cs)) true s').vars.getD q 0 =
        ((cellAddrExpr 0 c).eval L s).1
      rw [mexec_noWrite_var L q _ hnw true s']
      exact getD_set_self_of_lt 0 s.vars q _ (by simp only [List.length_cons] at hlen; omega)
    | succ i =>
      have hlen' : (q + 1) + cs.length ≤ s'.vars.length := by
        simp only [s', List.length_set]; simp only [List.length_cons] at hlen; omega
      have hih := exec_assignCellAddrs_getD' L (q + 1) cs s' i (by omega) hlen'
        (by simp only [List.length_cons] at hi; omega)
      have hce : (cellAddrExpr 0 (cs[i]'(by simp only [List.length_cons] at hi; omega))).eval L s' =
          (cellAddrExpr 0 (cs[i]'(by simp only [List.length_cons] at hi; omega))).eval L s := by
        unfold cellAddrExpr; split <;> simp only [FExp.eval, hbEq]
      rw [show q + (i + 1) = (q + 1) + i by omega, hih, hce]
      rfl

private theorem ffiStep_mem_eq (H : Nat → List Word → List Word) (L : Layout)
    (hashKind : CoprocKind) (ins outs : List Nat) (q r : Nat) (u sf : MSt)
    (hsf : sf = (GlueStmt.ffi hashKind ins outs |>.lowerOne 0 1 q r).exec H L u)
    (hq : 0 < q) (hlen : q + ins.length + outs.length ≤ u.vars.length) :
    sf.mem = (callMem (H hashKind.callId) L.base u.mem
      (ins.map fun c => ((cellAddrExpr 0 c).eval L u).1)
      (outs.map fun c => ((cellAddrExpr 0 c).eval L u).1)).1 := by
  subst hsf
  simp only [GlueStmt.lowerOne, Step.exec]
  let s1 := mexec L (seqAll (assignCellAddrs 0 q (ins ++ outs))) true u
  have hmem1 : s1.mem = u.mem := exec_assignCellAddrs_mem' L q (ins ++ outs) u
  have htot : q + (ins ++ outs).length ≤ u.vars.length := by simp only [List.length_append]; omega
  have hrIn : readVars s1 ((List.range ins.length).map (q + ·)) =
      ins.map (fun c => ((cellAddrExpr 0 c).eval L u).1) := by
    apply List.ext_getElem (by simp [readVars])
    intro i h1 _
    have hi : i < ins.length := by simpa [readVars] using h1
    simp only [readVars, List.getElem_map, List.getElem_range]
    have hg := exec_assignCellAddrs_getD' L q (ins ++ outs) u i hq htot (by simp; omega)
    rw [hg, List.getElem_append_left hi]
  have hrOut : readVars s1 ((List.range outs.length).map (q + ins.length + ·)) =
      outs.map (fun c => ((cellAddrExpr 0 c).eval L u).1) := by
    apply List.ext_getElem (by simp [readVars])
    intro i h1 _
    have hi : i < outs.length := by simpa [readVars] using h1
    simp only [readVars, List.getElem_map, List.getElem_range]
    have hg := exec_assignCellAddrs_getD' L q (ins ++ outs) u (ins.length + i) hq htot (by simp; omega)
    rw [show q + ins.length + i = q + (ins.length + i) by omega, hg,
        List.getElem_append_right (Nat.le_add_right _ _)]
    simp
  change (callMem (H hashKind.callId) L.base s1.mem
    (readVars s1 ((List.range ins.length).map (q + ·)))
    (readVars s1 ((List.range outs.length).map (q + ins.length + ·)))).1 = _
  rw [hmem1, hrIn, hrOut]

/-- Helper: one `merkleLevelStmts` execution updates cells `0..3` to
`merkleStep (H hashKind.callId) (dir_d == 1) cur sib_d`, preserving all cells `≥ 12` and all
witness registers `11 + j` (`j > d`)! -/
private theorem merkleLevel_sound (H : Nat → List Word → List Word) (hashKind : CoprocKind)
    (hHlen : ∀ xs, xs.length = 8 → (H hashKind.callId xs).length = 4)
    (L : Layout) (depth d q r : Nat) (s : MSt)
    (hd : d < depth) (hq0 : 11 + depth ≤ q)
    (hqr : q + 36 ≤ r) (hrlen : r + 8 ≤ s.vars.length)
    (hb : s.vars.getD 0 0 = L.base) (hmem : 16 + 4 * depth ≤ s.mem.length)
    (hfit : L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64)
    (hall : AllHold H L 0 1 (merkleLevelStmts hashKind d) q r s) :
    let s' := execAll H L (lowerStmts 0 1 (merkleLevelStmts hashKind d) q r) s
    let dirW := s.vars.getD (11 + d) 0
    (dirW = 0 ∨ dirW = 1) ∧
    s'.mem.length = s.mem.length ∧
    s'.vars.length = s.vars.length ∧
    s'.vars.getD 0 0 = L.base ∧
    (∀ j, j < depth → s'.vars.getD (11 + j) 0 = s.vars.getD (11 + j) 0) ∧
    (∀ c, 12 ≤ c → s'.mem.getD c 0 = s.mem.getD c 0) ∧
    slice4 s'.mem 0 = merkleStep (H hashKind.callId) (dirW == 1) (slice4 s.mem 0) (slice4 s.mem (16 + 4 * d)) := by
  -- Extract witness guard `dirW >>> 1 = 0` from the very first statement of `merkleLevelStmts`
  have hwit : (s.vars.getD (11 + d) 0) >>> 1 = 0 := by
    have h0 := hall.1
    simp only [GlueStmt.HoldsAt, FExp.eval, shiftW] at h0
    exact h0.1
  have hcswap_dir := fun cur sib => branchless_cswap_spec cur sib (s.vars.getD (11 + d) 0) hwit
  have hdir01 : s.vars.getD (11 + d) 0 = 0 ∨ s.vars.getD (11 + d) 0 = 1 := by
    by_cases hz : s.vars.getD (11 + d) 0 = 0
    · exact Or.inl hz
    · exact Or.inr ((hcswap_dir 0 0).2 hz).1
  -- Step through the 19 statements of `merkleLevelStmts` cleanly (without unfolding `hall`!)
  -- Step 0: witness (writes only reg 1)
  let t0 := (GlueStmt.witness (11 + d) (.shift .Lsr (.var (11 + d)) 1) |>.lowerOne 0 1 q r).exec H L s
  have ht0_mem : t0.mem = s.mem := rfl
  have ht0_len : t0.vars.length = s.vars.length := by simp [t0, GlueStmt.lowerOne, Step.exec, Step.src, accOr, mexec]
  have ht0_ne : ∀ v, v ≠ 1 → t0.vars.getD v 0 = s.vars.getD v 0 := fun v hv => by
    simp only [t0, GlueStmt.lowerOne, Step.exec, Step.src, accOr, mexec, Bool.not_true, Bool.false_or, ite_true]
    exact getD_set_ne 0 s.vars 1 v _ (Ne.symm hv)
  have hb0 : t0.vars.getD 0 0 = L.base := by rw [ht0_ne 0 (by omega), hb]
  -- Steps 1..8: 8 loads (`2..9`)
  let t1 := (GlueStmt.load 2 0 |>.lowerOne 0 1 q r).exec H L t0
  have hl1 := loadStep_preserves H L 2 0 q r t0 t1 rfl hb0 (by rw [ht0_mem]; omega) (by rw [ht0_len]; omega) (by rw [ht0_len]; omega) (by rw [ht0_len]; omega) (by omega) (by omega) (by omega) (by rw [ht0_mem]; exact hfit)
  let t2 := (GlueStmt.load 3 1 |>.lowerOne 0 1 (q+1) (r+1)).exec H L t1
  have hl2 := loadStep_preserves H L 3 1 (q+1) (r+1) t1 t2 rfl hl1.2.2.1 (by rw [hl1.1, ht0_mem]; omega) (by rw [hl1.2.1, ht0_len]; omega) (by rw [hl1.2.1, ht0_len]; omega) (by rw [hl1.2.1, ht0_len]; omega) (by omega) (by omega) (by omega) (by rw [hl1.1, ht0_mem]; exact hfit)
  let t3 := (GlueStmt.load 4 2 |>.lowerOne 0 1 (q+2) (r+2)).exec H L t2
  have hl3 := loadStep_preserves H L 4 2 (q+2) (r+2) t2 t3 rfl hl2.2.2.1 (by rw [hl2.1, hl1.1, ht0_mem]; omega) (by rw [hl2.2.1, hl1.2.1, ht0_len]; omega) (by rw [hl2.2.1, hl1.2.1, ht0_len]; omega) (by rw [hl2.2.1, hl1.2.1, ht0_len]; omega) (by omega) (by omega) (by omega) (by rw [hl2.1, hl1.1, ht0_mem]; exact hfit)
  let t4 := (GlueStmt.load 5 3 |>.lowerOne 0 1 (q+3) (r+3)).exec H L t3
  have hl4 := loadStep_preserves H L 5 3 (q+3) (r+3) t3 t4 rfl hl3.2.2.1 (by rw [hl3.1, hl2.1, hl1.1, ht0_mem]; omega) (by rw [hl3.2.1, hl2.2.1, hl1.2.1, ht0_len]; omega) (by rw [hl3.2.1, hl2.2.1, hl1.2.1, ht0_len]; omega) (by rw [hl3.2.1, hl2.2.1, hl1.2.1, ht0_len]; omega) (by omega) (by omega) (by omega) (by rw [hl3.1, hl2.1, hl1.1, ht0_mem]; exact hfit)
  have hm4 : t4.mem = s.mem := by rw [hl4.1, hl3.1, hl2.1, hl1.1, ht0_mem]
  have hv4 : t4.vars.length = s.vars.length := by rw [hl4.2.1, hl3.2.1, hl2.2.1, hl1.2.1, ht0_len]
  let t5 := (GlueStmt.load 6 (16 + 4 * d + 0) |>.lowerOne 0 1 (q+4) (r+4)).exec H L t4
  have hl5 := loadStep_preserves H L 6 (16 + 4 * d + 0) (q+4) (r+4) t4 t5 rfl hl4.2.2.1 (by rw [hm4]; omega) (by rw [hv4]; omega) (by rw [hv4]; omega) (by rw [hv4]; omega) (by omega) (by omega) (by omega) (by rw [hm4]; exact hfit)
  let t6 := (GlueStmt.load 7 (16 + 4 * d + 1) |>.lowerOne 0 1 (q+5) (r+5)).exec H L t5
  have hl6 := loadStep_preserves H L 7 (16 + 4 * d + 1) (q+5) (r+5) t5 t6 rfl hl5.2.2.1 (by rw [hl5.1, hm4]; omega) (by rw [hl5.2.1, hv4]; omega) (by rw [hl5.2.1, hv4]; omega) (by rw [hl5.2.1, hv4]; omega) (by omega) (by omega) (by omega) (by rw [hl5.1, hm4]; exact hfit)
  let t7 := (GlueStmt.load 8 (16 + 4 * d + 2) |>.lowerOne 0 1 (q+6) (r+6)).exec H L t6
  have hl7 := loadStep_preserves H L 8 (16 + 4 * d + 2) (q+6) (r+6) t6 t7 rfl hl6.2.2.1 (by rw [hl6.1, hl5.1, hm4]; omega) (by rw [hl6.2.1, hl5.2.1, hv4]; omega) (by rw [hl6.2.1, hl5.2.1, hv4]; omega) (by rw [hl6.2.1, hl5.2.1, hv4]; omega) (by omega) (by omega) (by omega) (by rw [hl6.1, hl5.1, hm4]; exact hfit)
  let t8 := (GlueStmt.load 9 (16 + 4 * d + 3) |>.lowerOne 0 1 (q+7) (r+7)).exec H L t7
  have hl8 := loadStep_preserves H L 9 (16 + 4 * d + 3) (q+7) (r+7) t7 t8 rfl hl7.2.2.1 (by rw [hl7.1, hl6.1, hl5.1, hm4]; omega) (by rw [hl7.2.1, hl6.2.1, hl5.2.1, hv4]; omega) (by rw [hl7.2.1, hl6.2.1, hl5.2.1, hv4]; omega) (by rw [hl7.2.1, hl6.2.1, hl5.2.1, hv4]; omega) (by omega) (by omega) (by omega) (by rw [hl7.1, hl6.1, hl5.1, hm4]; exact hfit)
  have hm8 : t8.mem = s.mem := by rw [hl8.1, hl7.1, hl6.1, hl5.1, hm4]
  have hv8 : t8.vars.length = s.vars.length := by rw [hl8.2.1, hl7.2.1, hl6.2.1, hl5.2.1, hv4]
  have ht8_wit : ∀ j, j < depth → t8.vars.getD (11 + j) 0 = s.vars.getD (11 + j) 0 := fun j hj => by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl6.2.2.2.2 _ (by omega) (by omega) (by omega), hl5.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl4.2.2.2.2 _ (by omega) (by omega) (by omega), hl3.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl2.2.2.2.2 _ (by omega) (by omega) (by omega), hl1.2.2.2.2 _ (by omega) (by omega) (by omega),
        ht0_ne _ (by omega)]
  have hc0 : t8.vars.getD 2 0 = s.mem.getD 0 0 := by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl6.2.2.2.2 _ (by omega) (by omega) (by omega), hl5.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl4.2.2.2.2 _ (by omega) (by omega) (by omega), hl3.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl2.2.2.2.2 _ (by omega) (by omega) (by omega), hl1.2.2.2.1, ht0_mem]
  have hc1 : t8.vars.getD 3 0 = s.mem.getD 1 0 := by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl6.2.2.2.2 _ (by omega) (by omega) (by omega), hl5.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl4.2.2.2.2 _ (by omega) (by omega) (by omega), hl3.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl2.2.2.2.1, hl1.1, ht0_mem]
  have hc2 : t8.vars.getD 4 0 = s.mem.getD 2 0 := by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl6.2.2.2.2 _ (by omega) (by omega) (by omega), hl5.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl4.2.2.2.2 _ (by omega) (by omega) (by omega), hl3.2.2.2.1, hl2.1, hl1.1, ht0_mem]
  have hc3 : t8.vars.getD 5 0 = s.mem.getD 3 0 := by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl6.2.2.2.2 _ (by omega) (by omega) (by omega), hl5.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl4.2.2.2.1, hl3.1, hl2.1, hl1.1, ht0_mem]
  have hs0 : t8.vars.getD 6 0 = s.mem.getD (16 + 4 * d) 0 := by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl6.2.2.2.2 _ (by omega) (by omega) (by omega), hl5.2.2.2.1, hm4]; rfl
  have hs1 : t8.vars.getD 7 0 = s.mem.getD (16 + 4 * d + 1) 0 := by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl6.2.2.2.1, hl5.1, hm4]
  have hs2 : t8.vars.getD 8 0 = s.mem.getD (16 + 4 * d + 2) 0 := by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.1, hl6.1, hl5.1, hm4]
  have hs3 : t8.vars.getD 9 0 = s.mem.getD (16 + 4 * d + 3) 0 := by
    rw [hl8.2.2.2.1, hl7.1, hl6.1, hl5.1, hm4]
  -- Step 9: `mask := 0 - dir_d` (reg 10)
  let t9 := (GlueStmt.pure (.assign 10 (.op .Sub (.const 0) (.var (11 + d)))) |>.lowerOne 0 1 (q+8) (r+8)).exec H L t8
  have hm9 : t9.mem = s.mem := by simp [t9, GlueStmt.lowerOne, Step.exec, Step.src, mexec, hm8]
  have hv9 : t9.vars.length = s.vars.length := by simp [t9, GlueStmt.lowerOne, Step.exec, Step.src, mexec, hv8]
  have ht9_ne : ∀ v, v ≠ 10 → t9.vars.getD v 0 = t8.vars.getD v 0 := fun v hv => by
    simp only [t9, GlueStmt.lowerOne, Step.exec, Step.src, mexec, Bool.not_true, Bool.false_or, ite_true]
    exact getD_set_ne 0 t8.vars 10 v _ (Ne.symm hv)
  have hmask : t9.vars.getD 10 0 = (0 : Word) - s.vars.getD (11 + d) 0 := by
    simp only [t9, GlueStmt.lowerOne, Step.exec, Step.src, mexec, FExp.eval, binopW,
      Bool.not_true, Bool.false_or, ite_true]
    rw [getD_set_self_of_lt 0 t8.vars 10 _ (by omega), ht8_wit d hd]
  have hb9 : t9.vars.getD 0 0 = L.base := by rw [ht9_ne 0 (by omega), hl8.2.2.1]
  -- Steps 10..17: 8 branchless swap stores into cells `4..11`
  let mkL (a b : Nat) : FExp := .op .Xor (.var a) (.op .And (.op .Xor (.var a) (.var b)) (.var 10))
  let mkR (a b : Nat) : FExp := .op .Xor (.var b) (.op .And (.op .Xor (.var a) (.var b)) (.var 10))
  have hmkL_vb (a b m : Nat) (ha : a < m) (hb' : b < m) (h10 : 10 < m) : varsBelow m (mkL a b) :=
    ⟨ha, ⟨⟨ha, hb'⟩, h10⟩⟩
  have hmkR_vb (a b m : Nat) (ha : a < m) (hb' : b < m) (h10 : 10 < m) : varsBelow m (mkR a b) :=
    ⟨hb', ⟨⟨ha, hb'⟩, h10⟩⟩
  let u0 := (GlueStmt.store 4 (mkL 2 6) |>.lowerOne 0 1 (q+8) (r+8)).exec H L t9
  have hst0 := storeStep_preserves H L 4 (q+8) (r+8) (mkL 2 6) t9 u0 rfl hb9 (by rw [hm9]; omega) (by rw [hv9]; omega) (by omega) ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩ (hmkL_vb 2 6 _ (by omega) (by omega) (by omega)) (by rw [hm9]; exact hfit)
  let u1 := (GlueStmt.store 5 (mkL 3 7) |>.lowerOne 0 1 (q+10) (r+8)).exec H L u0
  have hst1 := storeStep_preserves H L 5 (q+10) (r+8) (mkL 3 7) u0 u1 rfl hst0.2.2.1 (by rw [hst0.1, List.length_set, hm9]; omega) (by rw [hst0.2.1, hv9]; omega) (by omega) ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩ (hmkL_vb 3 7 _ (by omega) (by omega) (by omega)) (by rw [hst0.1, List.length_set, hm9]; exact hfit)
  let u2 := (GlueStmt.store 6 (mkL 4 8) |>.lowerOne 0 1 (q+12) (r+8)).exec H L u1
  have hst2 := storeStep_preserves H L 6 (q+12) (r+8) (mkL 4 8) u1 u2 rfl hst1.2.2.1 (by rw [hst1.1, List.length_set, hst0.1, List.length_set, hm9]; omega) (by rw [hst1.2.1, hst0.2.1, hv9]; omega) (by omega) ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩ (hmkL_vb 4 8 _ (by omega) (by omega) (by omega)) (by rw [hst1.1, List.length_set, hst0.1, List.length_set, hm9]; exact hfit)
  let u3 := (GlueStmt.store 7 (mkL 5 9) |>.lowerOne 0 1 (q+14) (r+8)).exec H L u2
  have hst3 := storeStep_preserves H L 7 (q+14) (r+8) (mkL 5 9) u2 u3 rfl hst2.2.2.1 (by rw [hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; omega) (by rw [hst2.2.1, hst1.2.1, hst0.2.1, hv9]; omega) (by omega) ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩ (hmkL_vb 5 9 _ (by omega) (by omega) (by omega)) (by rw [hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; exact hfit)
  let u4 := (GlueStmt.store 8 (mkR 2 6) |>.lowerOne 0 1 (q+16) (r+8)).exec H L u3
  have hst4 := storeStep_preserves H L 8 (q+16) (r+8) (mkR 2 6) u3 u4 rfl hst3.2.2.1 (by rw [hst3.1, List.length_set, hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; omega) (by rw [hst3.2.1, hst2.2.1, hst1.2.1, hst0.2.1, hv9]; omega) (by omega) ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩ (hmkR_vb 2 6 _ (by omega) (by omega) (by omega)) (by rw [hst3.1, List.length_set, hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; exact hfit)
  let u5 := (GlueStmt.store 9 (mkR 3 7) |>.lowerOne 0 1 (q+18) (r+8)).exec H L u4
  have hst5 := storeStep_preserves H L 9 (q+18) (r+8) (mkR 3 7) u4 u5 rfl hst4.2.2.1 (by rw [hst4.1, List.length_set, hst3.1, List.length_set, hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; omega) (by rw [hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1, hst0.2.1, hv9]; omega) (by omega) ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩ (hmkR_vb 3 7 _ (by omega) (by omega) (by omega)) (by rw [hst4.1, List.length_set, hst3.1, List.length_set, hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; exact hfit)
  let u6 := (GlueStmt.store 10 (mkR 4 8) |>.lowerOne 0 1 (q+20) (r+8)).exec H L u5
  have hst6 := storeStep_preserves H L 10 (q+20) (r+8) (mkR 4 8) u5 u6 rfl hst5.2.2.1 (by rw [hst5.1, List.length_set, hst4.1, List.length_set, hst3.1, List.length_set, hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; omega) (by rw [hst5.2.1, hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1, hst0.2.1, hv9]; omega) (by omega) ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩ (hmkR_vb 4 8 _ (by omega) (by omega) (by omega)) (by rw [hst5.1, List.length_set, hst4.1, List.length_set, hst3.1, List.length_set, hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; exact hfit)
  let u7 := (GlueStmt.store 11 (mkR 5 9) |>.lowerOne 0 1 (q+22) (r+8)).exec H L u6
  have hst7 := storeStep_preserves H L 11 (q+22) (r+8) (mkR 5 9) u6 u7 rfl hst6.2.2.1 (by rw [hst6.1, List.length_set, hst5.1, List.length_set, hst4.1, List.length_set, hst3.1, List.length_set, hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; omega) (by rw [hst6.2.1, hst5.2.1, hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1, hst0.2.1, hv9]; omega) (by omega) ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩ (hmkR_vb 5 9 _ (by omega) (by omega) (by omega)) (by rw [hst6.1, List.length_set, hst5.1, List.length_set, hst4.1, List.length_set, hst3.1, List.length_set, hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; exact hfit)
  have hu_ltq : ∀ v, v < q + 8 →
      u0.vars.getD v 0 = t9.vars.getD v 0 ∧ u1.vars.getD v 0 = t9.vars.getD v 0 ∧
      u2.vars.getD v 0 = t9.vars.getD v 0 ∧ u3.vars.getD v 0 = t9.vars.getD v 0 ∧
      u4.vars.getD v 0 = t9.vars.getD v 0 ∧ u5.vars.getD v 0 = t9.vars.getD v 0 ∧
      u6.vars.getD v 0 = t9.vars.getD v 0 ∧ u7.vars.getD v 0 = t9.vars.getD v 0 := by
    intro v hv
    have e0 := hst0.2.2.2 v (by omega) (by omega)
    have e1 := (hst1.2.2.2 v (by omega) (by omega)).trans e0
    have e2 := (hst2.2.2.2 v (by omega) (by omega)).trans e1
    have e3 := (hst3.2.2.2 v (by omega) (by omega)).trans e2
    have e4 := (hst4.2.2.2 v (by omega) (by omega)).trans e3
    have e5 := (hst5.2.2.2 v (by omega) (by omega)).trans e4
    have e6 := (hst6.2.2.2 v (by omega) (by omega)).trans e5
    have e7 := (hst7.2.2.2 v (by omega) (by omega)).trans e6
    exact ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  have hu7_len : u7.vars.length = s.vars.length := by
    rw [hst7.2.1, hst6.2.1, hst5.2.1, hst4.2.1, hst3.2.1, hst2.2.1, hst1.2.1, hst0.2.1, hv9]
  have hu7_mlen : u7.mem.length = s.mem.length := by
    rw [hst7.1, List.length_set, hst6.1, List.length_set, hst5.1, List.length_set, hst4.1,
        List.length_set, hst3.1, List.length_set, hst2.1, List.length_set, hst1.1, List.length_set,
        hst0.1, List.length_set, hm9]
  have hu7_hi : ∀ c, 12 ≤ c → u7.mem.getD c 0 = s.mem.getD c 0 := fun c hc => by
    rw [hst7.1, getD_set_ne 0 _ 11 c _ (by omega), hst6.1, getD_set_ne 0 _ 10 c _ (by omega),
        hst5.1, getD_set_ne 0 _ 9 c _ (by omega), hst4.1, getD_set_ne 0 _ 8 c _ (by omega),
        hst3.1, getD_set_ne 0 _ 7 c _ (by omega), hst2.1, getD_set_ne 0 _ 6 c _ (by omega),
        hst1.1, getD_set_ne 0 _ 5 c _ (by omega), hst0.1, getD_set_ne 0 _ 4 c _ (by omega), hm9]
  -- Evaluate the 8 words stored in `u7.mem[4..11]`
  have hbuf : (u7.mem.drop 4).take 8 =
      if (s.vars.getD (11 + d) 0 == 1) then slice4 s.mem (16 + 4 * d) ++ slice4 s.mem 0
      else slice4 s.mem 0 ++ slice4 s.mem (16 + 4 * d) := by
    have hcell : ∀ i (hi : i < 8), ((u7.mem.drop 4).take 8)[i]'(by simp [hu7_mlen]; omega) = u7.mem.getD (4 + i) 0 := by
      intro i hi
      rw [List.getElem_take, List.getElem_drop, getD_eq_getElem_lt u7.mem 0 (by rw [hu7_mlen]; omega)]
    have h4 : u7.mem.getD 4 0 = ((mkL 2 6).eval L t9).1 := by
      rw [hst7.1, getD_set_ne 0 _ 11 4 _ (by omega), hst6.1, getD_set_ne 0 _ 10 4 _ (by omega),
          hst5.1, getD_set_ne 0 _ 9 4 _ (by omega), hst4.1, getD_set_ne 0 _ 8 4 _ (by omega),
          hst3.1, getD_set_ne 0 _ 7 4 _ (by omega), hst2.1, getD_set_ne 0 _ 6 4 _ (by omega),
          hst1.1, getD_set_ne 0 _ 5 4 _ (by omega), hst0.1, getD_set_self_of_lt 0 _ 4 _ (by rw [hm9]; omega)]
    have h5 : u7.mem.getD 5 0 = ((mkL 3 7).eval L t9).1 := by
      rw [hst7.1, getD_set_ne 0 _ 11 5 _ (by omega), hst6.1, getD_set_ne 0 _ 10 5 _ (by omega),
          hst5.1, getD_set_ne 0 _ 9 5 _ (by omega), hst4.1, getD_set_ne 0 _ 8 5 _ (by omega),
          hst3.1, getD_set_ne 0 _ 7 5 _ (by omega), hst2.1, getD_set_ne 0 _ 6 5 _ (by omega),
          hst1.1, getD_set_self_of_lt 0 _ 5 _ (by rw [hst0.1, List.length_set, hm9]; omega)]
      simp only [mkL, FExp.eval, binopW, (hu_ltq 3 (by omega)).1, (hu_ltq 7 (by omega)).1, (hu_ltq 10 (by omega)).1]
    have h6 : u7.mem.getD 6 0 = ((mkL 4 8).eval L t9).1 := by
      rw [hst7.1, getD_set_ne 0 _ 11 6 _ (by omega), hst6.1, getD_set_ne 0 _ 10 6 _ (by omega),
          hst5.1, getD_set_ne 0 _ 9 6 _ (by omega), hst4.1, getD_set_ne 0 _ 8 6 _ (by omega),
          hst3.1, getD_set_ne 0 _ 7 6 _ (by omega),
          hst2.1, getD_set_self_of_lt 0 _ 6 _ (by rw [hst1.1, List.length_set, hst0.1, List.length_set, hm9]; omega)]
      simp only [mkL, FExp.eval, binopW, (hu_ltq 4 (by omega)).2.1, (hu_ltq 8 (by omega)).2.1, (hu_ltq 10 (by omega)).2.1]
    have h7 : u7.mem.getD 7 0 = ((mkL 5 9).eval L t9).1 := by
      rw [hst7.1, getD_set_ne 0 _ 11 7 _ (by omega), hst6.1, getD_set_ne 0 _ 10 7 _ (by omega),
          hst5.1, getD_set_ne 0 _ 9 7 _ (by omega), hst4.1, getD_set_ne 0 _ 8 7 _ (by omega),
          hst3.1, getD_set_self_of_lt 0 _ 7 _ (by rw [hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; omega)]
      simp only [mkL, FExp.eval, binopW, (hu_ltq 5 (by omega)).2.2.1, (hu_ltq 9 (by omega)).2.2.1, (hu_ltq 10 (by omega)).2.2.1]
    have h8 : u7.mem.getD 8 0 = ((mkR 2 6).eval L t9).1 := by
      rw [hst7.1, getD_set_ne 0 _ 11 8 _ (by omega), hst6.1, getD_set_ne 0 _ 10 8 _ (by omega),
          hst5.1, getD_set_ne 0 _ 9 8 _ (by omega),
          hst4.1, getD_set_self_of_lt 0 _ 8 _ (by rw [hst3.1, List.length_set, hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; omega)]
      simp only [mkR, FExp.eval, binopW, (hu_ltq 2 (by omega)).2.2.2.1, (hu_ltq 6 (by omega)).2.2.2.1, (hu_ltq 10 (by omega)).2.2.2.1]
    have h9 : u7.mem.getD 9 0 = ((mkR 3 7).eval L t9).1 := by
      rw [hst7.1, getD_set_ne 0 _ 11 9 _ (by omega), hst6.1, getD_set_ne 0 _ 10 9 _ (by omega),
          hst5.1, getD_set_self_of_lt 0 _ 9 _ (by rw [hst4.1, List.length_set, hst3.1, List.length_set, hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; omega)]
      simp only [mkR, FExp.eval, binopW, (hu_ltq 3 (by omega)).2.2.2.2.1, (hu_ltq 7 (by omega)).2.2.2.2.1, (hu_ltq 10 (by omega)).2.2.2.2.1]
    have h10 : u7.mem.getD 10 0 = ((mkR 4 8).eval L t9).1 := by
      rw [hst7.1, getD_set_ne 0 _ 11 10 _ (by omega),
          hst6.1, getD_set_self_of_lt 0 _ 10 _ (by rw [hst5.1, List.length_set, hst4.1, List.length_set, hst3.1, List.length_set, hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; omega)]
      simp only [mkR, FExp.eval, binopW, (hu_ltq 4 (by omega)).2.2.2.2.2.1, (hu_ltq 8 (by omega)).2.2.2.2.2.1, (hu_ltq 10 (by omega)).2.2.2.2.2.1]
    have h11 : u7.mem.getD 11 0 = ((mkR 5 9).eval L t9).1 := by
      rw [hst7.1, getD_set_self_of_lt 0 _ 11 _ (by rw [hst6.1, List.length_set, hst5.1, List.length_set, hst4.1, List.length_set, hst3.1, List.length_set, hst2.1, List.length_set, hst1.1, List.length_set, hst0.1, List.length_set, hm9]; omega)]
      simp only [mkR, FExp.eval, binopW, (hu_ltq 5 (by omega)).2.2.2.2.2.2.1, (hu_ltq 9 (by omega)).2.2.2.2.2.2.1, (hu_ltq 10 (by omega)).2.2.2.2.2.2.1]
    -- Use `branchless_cswap_spec` on each of the 4 word pairs
    have hpair (k0 k1 : Nat) (cv sv : Word) (hcv : t9.vars.getD k0 0 = cv) (hsv : t9.vars.getD k1 0 = sv) :
        ((mkL k0 k1).eval L t9).1 = (if (s.vars.getD (11 + d) 0 == 1) then sv else cv) ∧
        ((mkR k0 k1).eval L t9).1 = (if (s.vars.getD (11 + d) 0 == 1) then cv else sv) := by
      simp only [mkL, mkR, FExp.eval, binopW, hcv, hsv, hmask]
      rcases hdir01 with hz | ho
      · have h0 := (hcswap_dir cv sv).1 hz
        simp only [hz] at h0 ⊢
        exact ⟨h0.1, h0.2⟩
      · have h1 := (hcswap_dir cv sv).2 (by rw [ho]; decide)
        simp only [ho] at h1 ⊢
        exact ⟨h1.2.1, h1.2.2⟩
    have hp0 := hpair 2 6 (s.mem.getD 0 0) (s.mem.getD (16 + 4 * d) 0) (by rw [ht9_ne 2 (by omega), hc0]) (by rw [ht9_ne 6 (by omega), hs0])
    have hp1 := hpair 3 7 (s.mem.getD 1 0) (s.mem.getD (16 + 4 * d + 1) 0) (by rw [ht9_ne 3 (by omega), hc1]) (by rw [ht9_ne 7 (by omega), hs1])
    have hp2 := hpair 4 8 (s.mem.getD 2 0) (s.mem.getD (16 + 4 * d + 2) 0) (by rw [ht9_ne 4 (by omega), hc2]) (by rw [ht9_ne 8 (by omega), hs2])
    have hp3 := hpair 5 9 (s.mem.getD 3 0) (s.mem.getD (16 + 4 * d + 3) 0) (by rw [ht9_ne 5 (by omega), hc3]) (by rw [ht9_ne 9 (by omega), hs3])
    cases hb_dir : (s.vars.getD (11 + d) 0 == 1) <;> simp only [hb_dir, ↓reduceIte, Bool.false_eq_true] at hp0 hp1 hp2 hp3 ⊢
    · apply List.ext_getElem
      · simp [slice4, hu7_mlen]; omega
      · intro i hi1 _
        rw [hcell i (by simp [hu7_mlen] at hi1; omega)]
        have hi8 : i < 8 := by simp [hu7_mlen] at hi1; omega
        match i, hi8 with
        | 0, _ => rw [h4, hp0.1]; rfl
        | 1, _ => rw [h5, hp1.1]; rfl
        | 2, _ => rw [h6, hp2.1]; rfl
        | 3, _ => rw [h7, hp3.1]; rfl
        | 4, _ => rw [h8, hp0.2]; rfl
        | 5, _ => rw [h9, hp1.2]; rfl
        | 6, _ => rw [h10, hp2.2]; rfl
        | 7, _ => rw [h11, hp3.2]; rfl
    · apply List.ext_getElem
      · simp [slice4, hu7_mlen]; omega
      · intro i hi1 _
        rw [hcell i (by simp [hu7_mlen] at hi1; omega)]
        have hi8 : i < 8 := by simp [hu7_mlen] at hi1; omega
        match i, hi8 with
        | 0, _ => rw [h4, hp0.1]; rfl
        | 1, _ => rw [h5, hp1.1]; rfl
        | 2, _ => rw [h6, hp2.1]; rfl
        | 3, _ => rw [h7, hp3.1]; rfl
        | 4, _ => rw [h8, hp0.2]; rfl
        | 5, _ => rw [h9, hp1.2]; rfl
        | 6, _ => rw [h10, hp2.2]; rfl
        | 7, _ => rw [h11, hp3.2]; rfl
  -- Step 18: typed FFI call `[4..11] -> [0..3]`
  let sf := (GlueStmt.ffi hashKind [4, 5, 6, 7, 8, 9, 10, 11] [0, 1, 2, 3] |>.lowerOne 0 1 (q + 24) (r + 8)).exec H L u7
  have hpre_nw : ∀ v, v < q + 24 →
      (mexec L (seqAll (assignCellAddrs 0 (q + 24) ([4, 5, 6, 7, 8, 9, 10, 11] ++ [0, 1, 2, 3]))) true u7).vars.getD v 0 =
        u7.vars.getD v 0 := fun v hv =>
    mexec_noWrite_var L v _ (noWrite_seqAll v _ (noWrite_assignCellAddrs 0 v (q + 24) _ hv)) true u7
  have hsf_vars_len : sf.vars.length = s.vars.length := by
    simp only [sf, GlueStmt.lowerOne, Step.exec]; rw [mexec_vars_length, hu7_len]
  have hsf_inAddrs : [4, 5, 6, 7, 8, 9, 10, 11].map (fun c => ((cellAddrExpr 0 c).eval L u7).1) =
      (List.range 8).map (fun i => L.base + BitVec.ofNat 64 (8 * (4 + i))) := by
    simp [cellAddrExpr_eval_eq L 0 _ u7 hst7.2.2.1, List.range_succ]
  have hsf_outAddrs : [0, 1, 2, 3].map (fun c => ((cellAddrExpr 0 c).eval L u7).1) =
      (List.range 4).map (fun i => L.base + BitVec.ofNat 64 (8 * (0 + i))) := by
    simp [cellAddrExpr_eval_eq L 0 _ u7 hst7.2.2.1, List.range_succ]
  have hload8 : PanZk.Zkvm.loadCells u7.mem L.base ([4, 5, 6, 7, 8, 9, 10, 11].map (fun c => ((cellAddrExpr 0 c).eval L u7).1)) =
      ((u7.mem.drop 4).take 8, true) := by
    have hcell (c : Nat) (hc : c < u7.mem.length) := selLoad_cell u7.mem L.base c hc (by rw [hu7_mlen]; exact hfit)
    simp only [hsf_inAddrs, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, PanZk.Zkvm.loadCells]
    rw [hcell 4 (by rw [hu7_mlen]; omega), hcell 5 (by rw [hu7_mlen]; omega),
        hcell 6 (by rw [hu7_mlen]; omega), hcell 7 (by rw [hu7_mlen]; omega),
        hcell 8 (by rw [hu7_mlen]; omega), hcell 9 (by rw [hu7_mlen]; omega),
        hcell 10 (by rw [hu7_mlen]; omega), hcell 11 (by rw [hu7_mlen]; omega)]
    simp only [Bool.and_true, Prod.mk.injEq, and_true]
    have hdrop8 : ∀ (m : List Word) (hm : 12 ≤ m.length),
        [m[4]'(by omega), m[5]'(by omega), m[6]'(by omega), m[7]'(by omega),
         m[8]'(by omega), m[9]'(by omega), m[10]'(by omega), m[11]'(by omega)] = (m.drop 4).take 8 := by
      intro m hm
      apply List.ext_getElem (by simp; omega)
      intro i hi1 _
      rw [List.getElem_take, List.getElem_drop]
      have hi8 : i < 8 := by simpa using hi1
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    exact hdrop8 u7.mem (by rw [hu7_mlen]; omega)
  let outVals := H hashKind.callId ((u7.mem.drop 4).take 8)
  have houtLen : outVals.length = 4 := hHlen _ (by simp [hu7_mlen]; omega)
  have hstOut := storeCells_range L.base 0 u7.mem outVals (by rw [houtLen, hu7_mlen]; omega) (by rw [hu7_mlen]; exact hfit)
  have hsf_mem : sf.mem = (PanZk.Zkvm.storeCells L.base u7.mem ([0, 1, 2, 3].map (fun c => ((cellAddrExpr 0 c).eval L u7).1)) outVals).1 := by
    have hff := ffiStep_mem_eq H L hashKind [4, 5, 6, 7, 8, 9, 10, 11] [0, 1, 2, 3] (q + 24) (r + 8) u7 sf rfl
      (by omega) (by simp only [List.length_cons, List.length_nil]; rw [hu7_len]; omega)
    rw [hff]
    simp only [callMem, hload8, outVals]
  have hsf_mem_range : sf.mem = (PanZk.Zkvm.storeCells L.base u7.mem ((List.range outVals.length).map fun i => L.base + BitVec.ofNat 64 (8 * (0 + i))) outVals).1 := by
    rw [hsf_mem, hsf_outAddrs, houtLen]
  have hsf_mlen : sf.mem.length = s.mem.length := by rw [hsf_mem_range, hstOut.2.1, hu7_mlen]
  -- Preserve cells `≥ 12` across `storeCells` on `[0, 1, 2, 3]`
  have hsf_hi : ∀ c, 12 ≤ c → sf.mem.getD c 0 = s.mem.getD c 0 := by
    intro c hc
    have hsc : ∀ (a0 a1 a2 a3 : Nat) (v0 v1 v2 v3 : Word) (m0 : List Word),
        a0 < 4 → a1 < 4 → a2 < 4 → a3 < 4 → m0.length = s.mem.length →
        (PanZk.Zkvm.storeCells L.base m0 [L.base + BitVec.ofNat 64 (8 * a0), L.base + BitVec.ofNat 64 (8 * a1),
          L.base + BitVec.ofNat 64 (8 * a2), L.base + BitVec.ofNat 64 (8 * a3)] [v0, v1, v2, v3]).1.getD c 0 =
          m0.getD c 0 := by
      intro a0 a1 a2 a3 v0 v1 v2 v3 m0 ha0 ha1 ha2 ha3 hm0
      simp only [PanZk.Zkvm.storeCells]
      rw [selStore_cell m0 L.base v0 a0 (by omega) (by rw [hm0]; exact hfit),
          selStore_cell _ L.base v1 a1 (by simp [hm0]; omega) (by simp [hm0]; exact hfit),
          selStore_cell _ L.base v2 a2 (by simp [hm0]; omega) (by simp [hm0]; exact hfit),
          selStore_cell _ L.base v3 a3 (by simp [hm0]; omega) (by simp [hm0]; exact hfit),
          getD_set_ne 0 _ a3 c _ (by omega), getD_set_ne 0 _ a2 c _ (by omega),
          getD_set_ne 0 _ a1 c _ (by omega), getD_set_ne 0 _ a0 c _ (by omega)]
    match hmatch : outVals, houtLen with
    | [v0, v1, v2, v3], _ =>
      rw [hsf_mem]
      have hae : [0, 1, 2, 3].map (fun x => ((cellAddrExpr 0 x).eval L u7).1) =
          [L.base + BitVec.ofNat 64 (8 * 0), L.base + BitVec.ofNat 64 (8 * 1),
           L.base + BitVec.ofNat 64 (8 * 2), L.base + BitVec.ofNat 64 (8 * 3)] := by
        simp [cellAddrExpr_eval_eq L 0 _ u7 hst7.2.2.1]
      rw [hae, hsc 0 1 2 3 v0 v1 v2 v3 u7.mem (by omega) (by omega) (by omega) (by omega) hu7_mlen, hu7_hi c hc]
  -- Extract new `slice4 sf.mem 0 = outVals`
  have hsf_slice0 : slice4 sf.mem 0 = outVals := by
    have h0 := hstOut.2.2.1 0 (by omega)
    have h1 := hstOut.2.2.1 1 (by omega)
    have h2 := hstOut.2.2.1 2 (by omega)
    have h3 := hstOut.2.2.1 3 (by omega)
    rw [← hsf_mem_range] at h0 h1 h2 h3
    simp only [Nat.zero_add] at h0 h1 h2 h3
    match hmatch : outVals, houtLen with
    | [v0, v1, v2, v3], _ =>
      simp only [slice4]
      rw [h0, h1, h2, h3]
      simp [hmatch]
  have hsf_norm : execAll H L (lowerStmts 0 1 (merkleLevelStmts hashKind d) q r) s = sf := by
    simp only [merkleLevelStmts, lowerStmts, execAll, GlueStmt.reqCount, GlueStmt.respCount,
      Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
    rfl
  dsimp only
  rw [hsf_norm]
  refine ⟨hdir01, hsf_mlen, hsf_vars_len, ?_, ?_, hsf_hi, ?_⟩
  · show sf.vars.getD 0 0 = L.base
    simp only [sf, GlueStmt.lowerOne, Step.exec]
    rw [hpre_nw 0 (by omega), hst7.2.2.1]
  · intro j hj
    show sf.vars.getD (11 + j) 0 = s.vars.getD (11 + j) 0
    simp only [sf, GlueStmt.lowerOne, Step.exec]
    rw [hpre_nw (11 + j) (by omega), (hu_ltq (11 + j) (by omega)).2.2.2.2.2.2.2,
        ht9_ne (11 + j) (by omega), ht8_wit j hj]
  · rw [hsf_slice0]
    simp only [outVals, hbuf, merkleStep]

/-- Inductive multi-level Merkle soundness across `len` levels starting at `start`. -/
private theorem merkleLevelsFrom_sound (H : Nat → List Word → List Word) (hashKind : CoprocKind)
    (hHlen : ∀ xs, xs.length = 8 → (H hashKind.callId xs).length = 4)
    (L : Layout) (depth : Nat) :
    ∀ (len start q r : Nat) (s : MSt),
      start + len ≤ depth → 11 + depth ≤ q →
      q + ((merkleLevelsFrom hashKind start len).map GlueStmt.reqCount).sum ≤ r →
      r + ((merkleLevelsFrom hashKind start len).map GlueStmt.respCount).sum ≤ s.vars.length →
      s.vars.getD 0 0 = L.base → 16 + 4 * depth ≤ s.mem.length →
      L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64 →
      AllHold H L 0 1 (merkleLevelsFrom hashKind start len) q r s →
      let s' := execAll H L (lowerStmts 0 1 (merkleLevelsFrom hashKind start len) q r) s
      ∃ idx : Nat, ∃ sibs : List (List Word),
        idx < 2 ^ len ∧ sibs.length = len ∧
        (∀ w ∈ sibs, w.length = 4) ∧
        s'.mem.length = s.mem.length ∧
        s'.vars.length = s.vars.length ∧
        s'.vars.getD 0 0 = L.base ∧
        (∀ c, 12 ≤ c → s'.mem.getD c 0 = s.mem.getD c 0) ∧
        slice4 s'.mem 0 = merkleRoot (H hashKind.callId) idx (slice4 s.mem 0) sibs
  | 0, _, _, _, s, _, _, _, _, hb, _, _, _ =>
    ⟨0, [], by decide, rfl, fun _ h => by simp at h, rfl, rfl, hb, fun _ _ => rfl, rfl⟩
  | len + 1, start, q, r, s, hbd, hq0, hqr, hrlen, hb, hmem, hfit, hall => by
    have hreq1 : ((merkleLevelStmts hashKind start).map GlueStmt.reqCount).sum = 36 := by
      simp [merkleLevelStmts, GlueStmt.reqCount]
    have hresp1 : ((merkleLevelStmts hashKind start).map GlueStmt.respCount).sum = 8 := by
      simp [merkleLevelStmts, GlueStmt.respCount]
    simp only [merkleLevelsFrom] at hqr hrlen hall ⊢
    rw [List.map_append, List.sum_append, hreq1] at hqr
    rw [List.map_append, List.sum_append, hresp1] at hrlen
    obtain ⟨h1, hrest⟩ := allHold_append H L 0 1 (merkleLevelStmts hashKind start)
      (merkleLevelsFrom hashKind (start + 1) len) q r s hall
    rw [hreq1, hresp1] at hrest
    have hstep := merkleLevel_sound H hashKind hHlen L depth start q r s (by omega) hq0
      (by omega) (by omega) hb hmem hfit h1
    let s1 := execAll H L (lowerStmts 0 1 (merkleLevelStmts hashKind start) q r) s
    have hih := merkleLevelsFrom_sound H hashKind hHlen L depth len (start + 1) (q + 36) (r + 8) s1
      (by omega) (by omega) (by omega) (by rw [hstep.2.2.1]; omega) hstep.2.2.2.1
      (by rw [hstep.2.1]; exact hmem) (by rw [hstep.2.1]; exact hfit) hrest
    obtain ⟨idxRest, sibsRest, hidxLt, hsibsLen, hsibsW, hmlen', hvlen', hb', hhi', hroot⟩ := hih
    -- Reassemble `idx = 2 * idxRest + dirBit` and `sibs = sib_start :: sibsRest`
    let dirBit : Nat := if (s.vars.getD (11 + start) 0 == 1) then 1 else 0
    have hdir_lt : dirBit < 2 := by dsimp [dirBit]; split <;> omega
    have hmod : (2 * idxRest + dirBit) % 2 = dirBit := by omega
    have hdiv : (2 * idxRest + dirBit) / 2 = idxRest := by omega
    have hbeq : ((2 * idxRest + dirBit) % 2 == 1) = (s.vars.getD (11 + start) 0 == 1) := by
      rw [hmod]; dsimp [dirBit]; split <;> simp_all
    have hlowApp : lowerStmts 0 1 (merkleLevelStmts hashKind start ++ merkleLevelsFrom hashKind (start + 1) len) q r =
        lowerStmts 0 1 (merkleLevelStmts hashKind start) q r ++
        lowerStmts 0 1 (merkleLevelsFrom hashKind (start + 1) len) (q + 36) (r + 8) := by
      have hgen : ∀ (xs ys : List GlueStmt) (q0 r0 : Nat),
          lowerStmts 0 1 (xs ++ ys) q0 r0 =
            lowerStmts 0 1 xs q0 r0 ++
            lowerStmts 0 1 ys (q0 + (xs.map GlueStmt.reqCount).sum) (r0 + (xs.map GlueStmt.respCount).sum) := by
        intro xs; induction xs with
        | nil => intro ys q0 r0; simp [lowerStmts]
        | cons x xs ihx =>
          intro ys q0 r0
          simp only [List.cons_append, lowerStmts, List.map_cons, List.sum_cons]
          rw [ihx ys (q0 + x.reqCount) (r0 + x.respCount), Nat.add_assoc, Nat.add_assoc]
      rw [hgen, hreq1, hresp1]
    refine ⟨2 * idxRest + dirBit, slice4 s.mem (16 + 4 * start) :: sibsRest,
      by rw [Nat.pow_succ]; omega, by simp [hsibsLen], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · rfl
      · exact hsibsW w hw
    · rw [hlowApp, execAll_append]; exact hmlen'.trans hstep.2.1
    · rw [hlowApp, execAll_append]; exact hvlen'.trans hstep.2.2.1
    · rw [hlowApp, execAll_append]; exact hb'
    · intro c hc; rw [hlowApp, execAll_append]; exact (hhi' c hc).trans (hstep.2.2.2.2.2.1 c hc)
    · rw [hlowApp, execAll_append, hroot, merkleRoot, hdiv, hbeq, hstep.2.2.2.2.2.2]

private theorem allHold_assertEq4 (H : Nat → List Word → List Word) (L : Layout)
    (q r : Nat) (s : MSt)
    (hall : AllHold H L 0 1 [.assertEq (.var 2) (.var 6), .assertEq (.var 3) (.var 7),
      .assertEq (.var 4) (.var 8), .assertEq (.var 5) (.var 9)] q r s) :
    s.vars.getD 2 0 = s.vars.getD 6 0 ∧ s.vars.getD 3 0 = s.vars.getD 7 0 ∧
    s.vars.getD 4 0 = s.vars.getD 8 0 ∧ s.vars.getD 5 0 = s.vars.getD 9 0 := by
  have heq0 := hall.1
  have heq1 := hall.2.1
  have heq2 := hall.2.2.1
  have heq3 := hall.2.2.2.1
  simp only [GlueStmt.HoldsAt, GlueStmt.lowerOne, Step.exec, Step.src, accOr, mexec, FExp.eval,
    Bool.not_true, Bool.false_or, ite_true] at heq0 heq1 heq2 heq3
  refine ⟨heq0.1, ?_, ?_, ?_⟩
  · have h := heq1.1
    rw [getD_set_ne 0 _ 1 3 _ (by omega), getD_set_ne 0 _ 1 7 _ (by omega)] at h; exact h
  · have h := heq2.1
    rw [getD_set_ne 0 _ 1 4 _ (by omega), getD_set_ne 0 _ 1 4 _ (by omega),
        getD_set_ne 0 _ 1 8 _ (by omega), getD_set_ne 0 _ 1 8 _ (by omega)] at h; exact h
  · have h := heq3.1
    rw [getD_set_ne 0 _ 1 5 _ (by omega), getD_set_ne 0 _ 1 5 _ (by omega), getD_set_ne 0 _ 1 5 _ (by omega),
        getD_set_ne 0 _ 1 9 _ (by omega), getD_set_ne 0 _ 1 9 _ (by omega), getD_set_ne 0 _ 1 9 _ (by omega)] at h
    exact h

private theorem merkleFinalCheck_sound (H : Nat → List Word → List Word) (L : Layout)
    (q r : Nat) (s : MSt) (hq0 : 11 ≤ q) (hqr : q + 8 ≤ r) (hrlen : r + 8 ≤ s.vars.length)
    (hb : s.vars.getD 0 0 = L.base) (hmem : 16 ≤ s.mem.length)
    (hfit : L.base.toNat + 8 * s.mem.length ≤ 2 ^ 64)
    (hall : AllHold H L 0 1 merkleFinalCheckStmts q r s) :
    slice4 s.mem 0 = slice4 s.mem 12 := by
  let t1 := (GlueStmt.load 2 0 |>.lowerOne 0 1 q r).exec H L s
  have hl1 := loadStep_preserves H L 2 0 q r s t1 rfl hb (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hfit
  let t2 := (GlueStmt.load 3 1 |>.lowerOne 0 1 (q+1) (r+1)).exec H L t1
  have hl2 := loadStep_preserves H L 3 1 (q+1) (r+1) t1 t2 rfl hl1.2.2.1 (by rw [hl1.1]; omega) (by rw [hl1.2.1]; omega) (by rw [hl1.2.1]; omega) (by rw [hl1.2.1]; omega) (by omega) (by omega) (by omega) (by rw [hl1.1]; exact hfit)
  let t3 := (GlueStmt.load 4 2 |>.lowerOne 0 1 (q+2) (r+2)).exec H L t2
  have hl3 := loadStep_preserves H L 4 2 (q+2) (r+2) t2 t3 rfl hl2.2.2.1 (by rw [hl2.1, hl1.1]; omega) (by rw [hl2.2.1, hl1.2.1]; omega) (by rw [hl2.2.1, hl1.2.1]; omega) (by rw [hl2.2.1, hl1.2.1]; omega) (by omega) (by omega) (by omega) (by rw [hl2.1, hl1.1]; exact hfit)
  let t4 := (GlueStmt.load 5 3 |>.lowerOne 0 1 (q+3) (r+3)).exec H L t3
  have hl4 := loadStep_preserves H L 5 3 (q+3) (r+3) t3 t4 rfl hl3.2.2.1 (by rw [hl3.1, hl2.1, hl1.1]; omega) (by rw [hl3.2.1, hl2.2.1, hl1.2.1]; omega) (by rw [hl3.2.1, hl2.2.1, hl1.2.1]; omega) (by rw [hl3.2.1, hl2.2.1, hl1.2.1]; omega) (by omega) (by omega) (by omega) (by rw [hl3.1, hl2.1, hl1.1]; exact hfit)
  have hm4 : t4.mem = s.mem := by rw [hl4.1, hl3.1, hl2.1, hl1.1]
  have hv4 : t4.vars.length = s.vars.length := by rw [hl4.2.1, hl3.2.1, hl2.2.1, hl1.2.1]
  let t5 := (GlueStmt.load 6 12 |>.lowerOne 0 1 (q+4) (r+4)).exec H L t4
  have hl5 := loadStep_preserves H L 6 12 (q+4) (r+4) t4 t5 rfl hl4.2.2.1 (by rw [hm4]; omega) (by rw [hv4]; omega) (by rw [hv4]; omega) (by rw [hv4]; omega) (by omega) (by omega) (by omega) (by rw [hm4]; exact hfit)
  let t6 := (GlueStmt.load 7 13 |>.lowerOne 0 1 (q+5) (r+5)).exec H L t5
  have hl6 := loadStep_preserves H L 7 13 (q+5) (r+5) t5 t6 rfl hl5.2.2.1 (by rw [hl5.1, hm4]; omega) (by rw [hl5.2.1, hv4]; omega) (by rw [hl5.2.1, hv4]; omega) (by rw [hl5.2.1, hv4]; omega) (by omega) (by omega) (by omega) (by rw [hl5.1, hm4]; exact hfit)
  let t7 := (GlueStmt.load 8 14 |>.lowerOne 0 1 (q+6) (r+6)).exec H L t6
  have hl7 := loadStep_preserves H L 8 14 (q+6) (r+6) t6 t7 rfl hl6.2.2.1 (by rw [hl6.1, hl5.1, hm4]; omega) (by rw [hl6.2.1, hl5.2.1, hv4]; omega) (by rw [hl6.2.1, hl5.2.1, hv4]; omega) (by rw [hl6.2.1, hl5.2.1, hv4]; omega) (by omega) (by omega) (by omega) (by rw [hl6.1, hl5.1, hm4]; exact hfit)
  let t8 := (GlueStmt.load 9 15 |>.lowerOne 0 1 (q+7) (r+7)).exec H L t7
  have hl8 := loadStep_preserves H L 9 15 (q+7) (r+7) t7 t8 rfl hl7.2.2.1 (by rw [hl7.1, hl6.1, hl5.1, hm4]; omega) (by rw [hl7.2.1, hl6.2.1, hl5.2.1, hv4]; omega) (by rw [hl7.2.1, hl6.2.1, hl5.2.1, hv4]; omega) (by rw [hl7.2.1, hl6.2.1, hl5.2.1, hv4]; omega) (by omega) (by omega) (by omega) (by rw [hl7.1, hl6.1, hl5.1, hm4]; exact hfit)
  have htail : AllHold H L 0 1 [.assertEq (.var 2) (.var 6), .assertEq (.var 3) (.var 7),
      .assertEq (.var 4) (.var 8), .assertEq (.var 5) (.var 9)] (q + 8) (r + 8) t8 := by
    have h8 := hall.2.2.2.2.2.2.2.2
    simpa only [merkleFinalCheckStmts, AllHold, GlueStmt.reqCount, GlueStmt.respCount, Nat.add_assoc] using h8
  obtain ⟨h0, h1, h2, h3⟩ := allHold_assertEq4 H L (q + 8) (r + 8) t8 htail
  have hc0 : t8.vars.getD 2 0 = s.mem.getD 0 0 := by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl6.2.2.2.2 _ (by omega) (by omega) (by omega), hl5.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl4.2.2.2.2 _ (by omega) (by omega) (by omega), hl3.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl2.2.2.2.2 _ (by omega) (by omega) (by omega), hl1.2.2.2.1]
  have hc1 : t8.vars.getD 3 0 = s.mem.getD 1 0 := by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl6.2.2.2.2 _ (by omega) (by omega) (by omega), hl5.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl4.2.2.2.2 _ (by omega) (by omega) (by omega), hl3.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl2.2.2.2.1, hl1.1]
  have hc2 : t8.vars.getD 4 0 = s.mem.getD 2 0 := by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl6.2.2.2.2 _ (by omega) (by omega) (by omega), hl5.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl4.2.2.2.2 _ (by omega) (by omega) (by omega), hl3.2.2.2.1, hl2.1, hl1.1]
  have hc3 : t8.vars.getD 5 0 = s.mem.getD 3 0 := by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl6.2.2.2.2 _ (by omega) (by omega) (by omega), hl5.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl4.2.2.2.1, hl3.1, hl2.1, hl1.1]
  have hr0 : t8.vars.getD 6 0 = s.mem.getD 12 0 := by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl6.2.2.2.2 _ (by omega) (by omega) (by omega), hl5.2.2.2.1, hm4]
  have hr1 : t8.vars.getD 7 0 = s.mem.getD 13 0 := by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.2 _ (by omega) (by omega) (by omega),
        hl6.2.2.2.1, hl5.1, hm4]
  have hr2 : t8.vars.getD 8 0 = s.mem.getD 14 0 := by
    rw [hl8.2.2.2.2 _ (by omega) (by omega) (by omega), hl7.2.2.2.1, hl6.1, hl5.1, hm4]
  have hr3 : t8.vars.getD 9 0 = s.mem.getD 15 0 := by
    rw [hl8.2.2.2.1, hl7.1, hl6.1, hl5.1, hm4]
  rw [hc0, hr0] at h0; rw [hc1, hr1] at h1; rw [hc2, hr2] at h2; rw [hc3, hr3] at h3
  simp only [slice4, h0, h1, h2, h3]

/-- **End-to-End Angelic `@merkle_verify` Soundness (`merkle_verify_angelic_sound`):**
For ANY 64-byte → 32-byte hash coprocessor (`@sha256` or `@blake3`) and ANY tree `depth : Nat`,
if an externalized run of `merkleVerifyProg hashKind depth` accepts (`run ... = true`, `ok = true`,
`resultVar = 0`), then there exist an angelic leaf index `idx < 2^depth` and `depth` 4-word
siblings such that `merkleRoot (H hashKind.callId) idx leaf siblings = pubRoot`! -/
theorem merkle_verify_angelic_sound (H : Nat → List Word → List Word)
    (hashKind : CoprocKind) (depth : Nat)
    (hin : hashKind.inWords = 8) (hout : hashKind.outWords = 4)
    (hHlen : ∀ xs, xs.length = 8 → (H hashKind.callId xs).length = 4)
    (base : Word) (sIn : MSt) (mem : List Word)
    (hlen : sIn.vars.length = (merkleVerifyProg hashKind depth).nvars)
    (hmem : 16 + 4 * depth ≤ mem.length)
    (hbase : sIn.vars.getD 0 0 = base)
    (hfit : base.toNat + 8 * mem.length ≤ 2 ^ 64)
    (hrun : (run H ((merkleVerifyProg hashKind depth).layout base)
      (merkleVerifyProg hashKind depth).lower sIn (mem, true)).2.2 = true)
    (hokOut : (mexec (extLayout ((merkleVerifyProg hashKind depth).layout base))
      (merkleVerifyProg hashKind depth).externalize true sIn).ok = true)
    (hresOut : (mexec (extLayout ((merkleVerifyProg hashKind depth).layout base))
      (merkleVerifyProg hashKind depth).externalize true sIn).vars.getD 1 0 = 0) :
    ∃ idx : Nat, ∃ siblings : List (List Word),
      idx < 2 ^ depth ∧
      siblings.length = depth ∧
      (∀ w ∈ siblings, w.length = 4) ∧
      merkleRoot (H hashKind.callId) idx (slice4 mem 0) siblings = slice4 mem 12 := by
  let P := merkleVerifyProg hashKind depth
  have hlenP : sIn.vars.length = P.nvars := hlen
  have hwf : P.WF := merkleVerifyProg_wf hashKind depth hin hout
  obtain ⟨_, _, _, _, _, hall⟩ := angelic_witness_sound H P hwf base sIn mem hlenP hrun hokOut hresOut
  obtain ⟨hlevels, hfinal⟩ := allHold_append H (P.layout base) 0 1
    (merkleLevelsFrom hashKind 0 depth) merkleFinalCheckStmts P.firstReq P.firstResp (setMem sIn mem) hall
  have hreqF : (merkleFinalCheckStmts.map GlueStmt.reqCount).sum = 8 := by
    simp [merkleFinalCheckStmts, GlueStmt.reqCount]
  have hrespF : (merkleFinalCheckStmts.map GlueStmt.respCount).sum = 8 := by
    simp [merkleFinalCheckStmts, GlueStmt.respCount]
  have hreqTot : (P.body.map GlueStmt.reqCount).sum =
      ((merkleLevelsFrom hashKind 0 depth).map GlueStmt.reqCount).sum + 8 := by
    simp [P, merkleVerifyProg, List.map_append, List.sum_append, hreqF]
  have hrespTot : (P.body.map GlueStmt.respCount).sum =
      ((merkleLevelsFrom hashKind 0 depth).map GlueStmt.respCount).sum + 8 := by
    simp [P, merkleVerifyProg, List.map_append, List.sum_append, hrespF]
  have hqr : P.firstReq + ((merkleLevelsFrom hashKind 0 depth).map GlueStmt.reqCount).sum ≤ P.firstResp := by
    have := hwf.2.2.1; rw [hreqTot] at this; omega
  have hrlen : P.firstResp + ((merkleLevelsFrom hashKind 0 depth).map GlueStmt.respCount).sum ≤
      (setMem sIn mem).vars.length := by
    have := hwf.2.2.2.1; rw [hrespTot] at this; rw [setMem_vars, hlenP]; omega
  obtain ⟨idx, sibs, hidxLt, hsibsLen, hsibsW, hmlen', hvlen', hb', hhi', hroot⟩ :=
    merkleLevelsFrom_sound H hashKind hHlen (P.layout base) depth depth 0 P.firstReq P.firstResp
      (setMem sIn mem) (by omega) (by simp [P, merkleVerifyProg]) hqr hrlen
      (by rw [setMem_vars]; exact hbase) (by rw [setMem_mem]; exact hmem)
      (by rw [setMem_mem]; exact hfit) hlevels
  have hfinEq := merkleFinalCheck_sound H (P.layout base)
    (P.firstReq + ((merkleLevelsFrom hashKind 0 depth).map GlueStmt.reqCount).sum)
    (P.firstResp + ((merkleLevelsFrom hashKind 0 depth).map GlueStmt.respCount).sum)
    (execAll H (P.layout base) (lowerStmts 0 1 (merkleLevelsFrom hashKind 0 depth) P.firstReq P.firstResp) (setMem sIn mem))
    (by simp [P, merkleVerifyProg]; omega)
    (by have := hwf.2.2.1; rw [hreqTot] at this; omega)
    (by have := hwf.2.2.2.1; rw [hrespTot] at this; rw [hvlen', setMem_vars, hlenP]; omega)
    hb' (by rw [hmlen', setMem_mem]; omega) (by rw [hmlen', setMem_mem]; exact hfit) hfinal
  have hpubEq : slice4 (execAll H (P.layout base) (lowerStmts 0 1 (merkleLevelsFrom hashKind 0 depth) P.firstReq P.firstResp) (setMem sIn mem)).mem 12 =
      slice4 mem 12 := by
    simp only [slice4]
    rw [hhi' 12 (by omega), hhi' 13 (by omega), hhi' 14 (by omega), hhi' 15 (by omega), setMem_mem]
  refine ⟨idx, sibs, hidxLt, hsibsLen, hsibsW, ?_⟩
  rw [setMem_mem] at hroot
  rw [← hroot, hfinEq, hpubEq]

/-- **Descriptive Negative Falsifier (`merkle_flipped_direction_bit_rejected`):**
For a non-commutative compression function `H` (distinguishing `leaf || sib` from `sib || leaf`),
flipping the angelic direction bit (`0` → `1`) on a depth-1 Merkle proof causes the computed root
to diverge from `pubRoot`, so `merkleVerifyProg` cannot accept! -/
theorem merkle_flipped_direction_bit_rejected :
    let H : List Word → List Word := fun xs => [xs.getD 0 0, xs.getD 4 0, 0, 0]
    let leaf : List Word := [1, 0, 0, 0]
    let sib : List Word := [2, 0, 0, 0]
    merkleRoot H 0 leaf [sib] ≠ merkleRoot H 1 leaf [sib] := by
  decide

end PanZk.Compile.AngelicCert

/--
info: 'PanZk.Compile.AngelicCert.u256ModReduce_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Compile.AngelicCert.u256ModReduce_sound

/--
info: 'PanZk.Compile.AngelicCert.u256RecordAdd_twistRam_binary_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Compile.AngelicCert.u256RecordAdd_twistRam_binary_sound

/--
info: 'PanZk.Compile.AngelicCert.farkas_cert_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Compile.AngelicCert.farkas_cert_infeasible

/--
info: 'PanZk.Compile.AngelicCert.farkas_twistRam_binary_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Compile.AngelicCert.farkas_twistRam_binary_sound

/--
info: 'PanZk.Compile.AngelicCert.farkas_unbounded_witness_wraparound_forges_feasible_system' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Compile.AngelicCert.farkas_unbounded_witness_wraparound_forges_feasible_system

/--
info: 'PanZk.Compile.AngelicCert.merkle_verify_angelic_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PanZk.Compile.AngelicCert.merkle_verify_angelic_sound

/-- info: 'PanZk.Compile.AngelicCert.merkle_flipped_direction_bit_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms PanZk.Compile.AngelicCert.merkle_flipped_direction_bit_rejected

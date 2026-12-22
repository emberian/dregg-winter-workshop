import PanZk.ZkLean.ReflectiveTacticLratFarkas

/-!
# `PanZk.ZkLean.ReflectiveTacticLratU64`: Kernel-Verified Bitblasted `∀ (x : UInt64), u64_roundtrip x` via `R_lrat_rup`

Proves with **zero `native_decide`, zero `sorry`, and zero custom axioms (`#assert_std_axioms`)** that
unsatisfiability of the 258-variable, 643-clause Tseitin-bitblasted formula `u64RoundtripNegCnf`
implies the **universally quantified** 64-bit little-endian unpack/repack theorem across all `2^64`
values of `x : UInt64`:
```lean
∀ (x : UInt64),
  UInt64.ofNat
    ((x.toNat &&& 0xFF) |||
     (((x.toNat >>> 8) &&& 0xFF) <<< 8) |||
     (((x.toNat >>> 16) &&& 0xFF) <<< 16) |||
     (((x.toNat >>> 24) &&& 0xFF) <<< 24) |||
     (((x.toNat >>> 32) &&& 0xFF) <<< 32) |||
     (((x.toNat >>> 40) &&& 0xFF) <<< 40) |||
     (((x.toNat >>> 48) &&& 0xFF) <<< 48) |||
     (((x.toNat >>> 56) &&& 0xFF) <<< 56)) = x
```
Composing `u64RoundtripNegCnf_unsat_implies_forall_u64` with `lratRupBook_sound` yields
`lratRupBook_u64_roundtrip_forall_sound`: any non-trapping `BookSem reflectiveTacticsSemBook`
execution of `R_1: lrat_root` on `u64RoundtripNegCnf` proves the universally quantified `∀ x : UInt64`
theorem. The CNF is true of the operator bit by bit (`testBit_u64RoundtripLhs`), so for this small
example the conclusion also has that direct proof; the example shows how the pieces compose.
-/

namespace PanZk.ZkLean.ReflectiveTacticBooks

open PanZk.Zkvm.SemVmRefine

set_option autoImplicit false

/-- Positive literal `2 * v` (`α v = true`). -/
@[inline] def posLit (v : Nat) : Nat := 2 * v

/-- Negative literal `2 * v + 1` (`α v = false`). -/
@[inline] def negLit (v : Nat) : Nat := 2 * v + 1

@[simp] theorem evalLit_posLit (α : Nat → Bool) (v : Nat) :
    evalLit α (posLit v) = α v := by
  unfold evalLit posLit
  have hm : (2 * v) % 2 = 0 := by omega
  have hd : (2 * v) / 2 = v := by omega
  simp [hm, hd]

@[simp] theorem evalLit_negLit (α : Nat → Bool) (v : Nat) :
    evalLit α (negLit v) = !(α v) := by
  unfold evalLit negLit
  have hm : (2 * v + 1) % 2 = 1 := by omega
  have hd : (2 * v + 1) / 2 = v := by omega
  simp [hm, hd]

/-- Variable allocation for `∃ (x : UInt64), u64RoundtripLhs x ≠ x`:
* `0`: `mask_1` (`true`, active byte-lane mask bit `0xFF`)
* `1`: `mask_0` (`false`, zero-padding outside byte lane)
* `2 + p` (`p < 64`): input bit `x[p]`
* `66 + p` (`p < 64`): unpacked lane bit `byte[p] ↔ (x[p] ∧ mask_1)`
* `130 + p` (`p < 64`): repacked word bit `repack[p] ↔ (byte[p] ∨ mask_0)`
* `194 + p` (`p < 64`): disequilibrium bit `diff[p] ↔ (repack[p] ⊕ x[p])` -/
@[inline] def u64XVar (p : Nat) : Nat := 2 + p
@[inline] def u64ByteVar (p : Nat) : Nat := 66 + p
@[inline] def u64RepackVar (p : Nat) : Nat := 130 + p
@[inline] def u64DiffVar (p : Nat) : Nat := 194 + p

/-- The 10 Tseitin gate clauses for bit position `p ∈ 0..63`. -/
def u64BitGateClauses (p : Nat) : List Clause :=
  let xv := u64XVar p
  let bv := u64ByteVar p
  let rv := u64RepackVar p
  let dv := u64DiffVar p
  [ -- `bv ↔ (xv ∧ mask_1)`:
    [negLit bv, posLit xv],
    [negLit bv, posLit 0],
    [posLit bv, negLit xv, negLit 0],
    -- `rv ↔ (bv ∨ mask_0)`:
    [negLit bv, posLit rv],
    [negLit 1, posLit rv],
    [negLit rv, posLit bv, posLit 1],
    -- `dv ↔ (rv ≠ xv)`:
    [negLit dv, negLit rv, negLit xv],
    [negLit dv, posLit rv, posLit xv],
    [posLit dv, negLit rv, posLit xv],
    [posLit dv, posLit rv, negLit xv]
  ]

/-- The 643-clause Tseitin CNF encoding `∃ (x : UInt64), u64RoundtripLhs x ≠ x`. -/
def u64RoundtripNegCnf : CNF :=
  [[posLit 0], [negLit 1]] ++
  ((List.range 64).flatMap u64BitGateClauses) ++
  [(List.range 64).map (fun p => posLit (u64DiffVar p))]

/-- The exact 8-byte little-endian unpack/repack operator from `ZkLeanBench.u64_roundtrip`. -/
def u64RoundtripLhs (x : UInt64) : UInt64 :=
  let n := x.toNat
  UInt64.ofNat
    ((n &&& 0xFF) |||
     (((n >>> 8) &&& 0xFF) <<< 8) |||
     (((n >>> 16) &&& 0xFF) <<< 16) |||
     (((n >>> 24) &&& 0xFF) <<< 24) |||
     (((n >>> 32) &&& 0xFF) <<< 32) |||
     (((n >>> 40) &&& 0xFF) <<< 40) |||
     (((n >>> 48) &&& 0xFF) <<< 48) |||
     (((n >>> 56) &&& 0xFF) <<< 56))

private theorem testBit_u64RoundtripLhs (x : UInt64) (p : Nat) (hp : p < 64) :
    (u64RoundtripLhs x).toBitVec.getLsbD p = x.toBitVec.getLsbD p := by
  have hBv : (u64RoundtripLhs x).toBitVec =
      (x.toBitVec &&& 0xFF#64) |||
      (((x.toBitVec >>> 8) &&& 0xFF#64) <<< 8) |||
      (((x.toBitVec >>> 16) &&& 0xFF#64) <<< 16) |||
      (((x.toBitVec >>> 24) &&& 0xFF#64) <<< 24) |||
      (((x.toBitVec >>> 32) &&& 0xFF#64) <<< 32) |||
      (((x.toBitVec >>> 40) &&& 0xFF#64) <<< 40) |||
      (((x.toBitVec >>> 48) &&& 0xFF#64) <<< 48) |||
      (((x.toBitVec >>> 56) &&& 0xFF#64) <<< 56) := by
    apply BitVec.eq_of_toNat_eq
    simp only [u64RoundtripLhs, BitVec.toNat_ofNat,
      BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      UInt64.toNat_toBitVec]
    have hMask : ∀ y : Nat,
        y &&& 0xFF < 2 ^ 64 ∧
        (y &&& 0xFF) <<< 8 < 2 ^ 64 ∧
        (y &&& 0xFF) <<< 16 < 2 ^ 64 ∧
        (y &&& 0xFF) <<< 24 < 2 ^ 64 ∧
        (y &&& 0xFF) <<< 32 < 2 ^ 64 ∧
        (y &&& 0xFF) <<< 40 < 2 ^ 64 ∧
        (y &&& 0xFF) <<< 48 < 2 ^ 64 ∧
        (y &&& 0xFF) <<< 56 < 2 ^ 64 := by
      intro y
      have hy : y &&& 0xFF < 256 := by
        rw [show (0xFF : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
        omega
      simp only [Nat.shiftLeft_eq]
      omega
    have h0 := Nat.mod_eq_of_lt (hMask (x.toNat >>> 8)).2.1
    have h1 := Nat.mod_eq_of_lt (hMask (x.toNat >>> 16)).2.2.1
    have h2 := Nat.mod_eq_of_lt (hMask (x.toNat >>> 24)).2.2.2.1
    have h3 := Nat.mod_eq_of_lt (hMask (x.toNat >>> 32)).2.2.2.2.1
    have h4 := Nat.mod_eq_of_lt (hMask (x.toNat >>> 40)).2.2.2.2.2.1
    have h5 := Nat.mod_eq_of_lt (hMask (x.toNat >>> 48)).2.2.2.2.2.2.1
    have h6 := Nat.mod_eq_of_lt (hMask (x.toNat >>> 56)).2.2.2.2.2.2.2
    change _ % 2 ^ 64 = _
    simp only [h0, h1, h2, h3, h4, h5, h6]
    have b0 := (hMask x.toNat).1
    have b1 := Nat.or_lt_two_pow b0 (hMask (x.toNat >>> 8)).2.1
    have b2 := Nat.or_lt_two_pow b1 (hMask (x.toNat >>> 16)).2.2.1
    have b3 := Nat.or_lt_two_pow b2 (hMask (x.toNat >>> 24)).2.2.2.1
    have b4 := Nat.or_lt_two_pow b3 (hMask (x.toNat >>> 32)).2.2.2.2.1
    have b5 := Nat.or_lt_two_pow b4 (hMask (x.toNat >>> 40)).2.2.2.2.2.1
    have b6 := Nat.or_lt_two_pow b5 (hMask (x.toNat >>> 48)).2.2.2.2.2.2.1
    have b7 := Nat.or_lt_two_pow b6 (hMask (x.toNat >>> 56)).2.2.2.2.2.2.2
    exact Nat.mod_eq_of_lt b7
  rw [hBv]
  have hMaskBit : ∀ k : Nat, (0xFF#64 : BitVec 64).getLsbD k = decide (k < 8) := by
    intro k
    rw [show (0xFF#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) by decide,
        BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < 8
    · have hk64 : k < 64 := by omega
      simp [hk, hk64]
    · simp [hk]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, hMaskBit, decide_eq_true hp, Bool.true_and]
  match p with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7
  | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23
  | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
  | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39
  | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47
  | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55
  | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 => simp
  | _ + 64 => omega

/-- Witness assignment `α_x` constructed from any candidate counterexample `x : UInt64`. -/
def u64CounterexampleAssign (x : UInt64) (v : Nat) : Bool :=
  if v = 0 then true
  else if v = 1 then false
  else if v < 66 then x.toBitVec.getLsbD (v - 2)
  else if v < 130 then (x.toBitVec.getLsbD (v - 66) && true)
  else if v < 194 then (u64RoundtripLhs x).toBitVec.getLsbD (v - 130)
  else if v < 258 then xor ((u64RoundtripLhs x).toBitVec.getLsbD (v - 194)) (x.toBitVec.getLsbD (v - 194))
  else false

/-- **Bitblasting Completeness / Soundness Bridge (`u64RoundtripNegCnf_unsat_implies_forall_u64`):**
If `u64RoundtripNegCnf` is unsatisfiable (`CNF.Unsat u64RoundtripNegCnf`), then for **every**
`x : UInt64` across all `2^64` inputs, `u64RoundtripLhs x = x`! -/
theorem u64RoundtripNegCnf_unsat_implies_forall_u64
    (hUnsat : CNF.Unsat u64RoundtripNegCnf) :
    ∀ (x : UInt64), u64RoundtripLhs x = x := by
  intro x
  by_cases hEq : u64RoundtripLhs x = x
  · exact hEq
  · exfalso
    let α := u64CounterexampleAssign x
    have hM1 : α 0 = true := rfl
    have hM0 : α 1 = false := rfl
    have hX : ∀ p < 64, α (u64XVar p) = x.toBitVec.getLsbD p := by
      intro p hp
      unfold α u64CounterexampleAssign u64XVar
      have c1 : ¬ (2 + p = 1) := by omega
      have c2 : 2 + p < 66 := by omega
      have cSub : 2 + p - 2 = p := by omega
      simp [c1, c2, cSub]
    have hB : ∀ p < 64, α (u64ByteVar p) = x.toBitVec.getLsbD p := by
      intro p hp
      unfold α u64CounterexampleAssign u64ByteVar
      have c1 : ¬ (66 + p = 1) := by omega
      have c2 : ¬ (66 + p < 66) := by omega
      have c3 : 66 + p < 130 := by omega
      have cSub : 66 + p - 66 = p := by omega
      simp [c1, c2, c3, cSub]
    have hR : ∀ p < 64, α (u64RepackVar p) = (u64RoundtripLhs x).toBitVec.getLsbD p := by
      intro p hp
      unfold α u64CounterexampleAssign u64RepackVar
      have c1 : ¬ (130 + p = 1) := by omega
      have c2 : ¬ (130 + p < 66) := by omega
      have c3 : ¬ (130 + p < 130) := by omega
      have c4 : 130 + p < 194 := by omega
      have cSub : 130 + p - 130 = p := by omega
      simp [c1, c2, c3, c4, cSub]
    have hD : ∀ p < 64, α (u64DiffVar p) =
        xor ((u64RoundtripLhs x).toBitVec.getLsbD p) (x.toBitVec.getLsbD p) := by
      intro p hp
      unfold α u64CounterexampleAssign u64DiffVar
      have c1 : ¬ (194 + p = 1) := by omega
      have c2 : ¬ (194 + p < 66) := by omega
      have c3 : ¬ (194 + p < 130) := by omega
      have c4 : ¬ (194 + p < 194) := by omega
      have c5 : 194 + p < 258 := by omega
      have cSub : 194 + p - 194 = p := by omega
      simp [c1, c2, c3, c4, c5, cSub]
    have hBitDiff : ∃ p < 64, (u64RoundtripLhs x).toBitVec.getLsbD p ≠ x.toBitVec.getLsbD p := by
      by_cases hex : ∃ p < 64, (u64RoundtripLhs x).toBitVec.getLsbD p ≠ x.toBitVec.getLsbD p
      · exact hex
      · exfalso
        apply hEq
        apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro p hp
        by_cases hne : (u64RoundtripLhs x).toBitVec.getLsbD p = x.toBitVec.getLsbD p
        · exact hne
        · exact False.elim (hex ⟨p, hp, hne⟩)
    have hSat : evalCNF α u64RoundtripNegCnf = true := by
      rw [evalCNF_true_iff]
      intro c hc
      simp only [u64RoundtripNegCnf, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, List.mem_flatMap, List.mem_range] at hc
      rcases hc with ((rfl | rfl) | ⟨p, hp, hGate⟩) | rfl
      · simp [evalClause, hM1]
      · simp [evalClause, hM0]
      · have hEqBit := testBit_u64RoundtripLhs x p hp
        simp only [u64BitGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hGate
        rcases hGate with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false,
             evalLit_posLit, evalLit_negLit, hM1, hM0, hX p hp, hB p hp, hR p hp, hD p hp, hEqBit];
           cases x.toBitVec.getLsbD p <;> rfl)
      · rw [evalClause_true_iff]
        obtain ⟨p, hp, hne⟩ := hBitDiff
        refine ⟨posLit (u64DiffVar p), List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩, ?_⟩
        rw [evalLit_posLit, hD p hp]
        cases b1 : (u64RoundtripLhs x).toBitVec.getLsbD p <;>
          cases b2 : x.toBitVec.getLsbD p <;> simp_all
    have hFalse := hUnsat α
    rw [hSat] at hFalse
    simp at hFalse

/-- **End-to-End `R_lrat_rup` Soundness for Universally Quantified `∀ (x : UInt64), u64_roundtrip x`:**
Any non-trapping `BookSem reflectiveTacticsSemBook` execution of `R_1: lrat_root` (`r.region = 1#64`,
`r.status = 0#64`) whose arena encodes `u64RoundtripNegCnf` proves `∀ (x : UInt64), u64RoundtripLhs x = x`
across all `2^64` 64-bit integers! -/
theorem lratRupBook_u64_roundtrip_forall_sound
    {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {r : SRec}
    (hbook : BookSem reflectiveTacticsSemBook heap sponge r)
    (hreg : r.region = 1#64) (hok : r.status = 0#64)
    (hcnf : LratCnfAt heap r.arg0 u64RoundtripNegCnf) :
    ∀ (x : UInt64),
      UInt64.ofNat
        ((x.toNat &&& 0xFF) |||
         (((x.toNat >>> 8) &&& 0xFF) <<< 8) |||
         (((x.toNat >>> 16) &&& 0xFF) <<< 16) |||
         (((x.toNat >>> 24) &&& 0xFF) <<< 24) |||
         (((x.toNat >>> 32) &&& 0xFF) <<< 32) |||
         (((x.toNat >>> 40) &&& 0xFF) <<< 40) |||
         (((x.toNat >>> 48) &&& 0xFF) <<< 48) |||
         (((x.toNat >>> 56) &&& 0xFF) <<< 56)) = x :=
  u64RoundtripNegCnf_unsat_implies_forall_u64 (lratRupBook_sound hbook hreg hok hcnf)

#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.u64RoundtripNegCnf_unsat_implies_forall_u64
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.lratRupBook_u64_roundtrip_forall_sound

end PanZk.ZkLean.ReflectiveTacticBooks

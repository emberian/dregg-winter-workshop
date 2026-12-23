-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Tables
import SolanaLift.Asm.Step

/-!
# The product of `SolanaLift.Asm.Tower` is the field's product

`mul_exec`: `mul`, given at `r1` a factor that `cook` prepared and at `r2` three words, leaves at `r3` three words
that `val3` reads as the product of the two in `Dsig.BinField.K192`, the field `GF(2^64)[Z]/(Z^3 + Z + 1)` over which
the proof system's soundness is stated. `cook_exec`: `cook` leaves a factor prepared (`Prepared`). Both give a bound
on the units taken and say which bytes are changed. `SolanaLift.Asm.Prod` puts the two together and
`SolanaLift.Asm.Machine` runs them on the machine.

How it goes. A product of limbs is one read of the powers (`limb_step`, from `power_read`): sixteen of them, by the
places their limbs have in a word of `GF(2^64)` (`goes`), are a word times a word (`limb_steps`, `mulLimb_exec`,
`mulForm_exec`). Five such products, of the values of the two factors at `0`, `1`, `omega`, `omega^2` and infinity
(`form`, `phi_form`), summed as they come (`stage_exec`, `Mid`), give the three words (`mulEnd_run`, `phi_end`) of the
product of `GF(2^192)` (`recombine`). The instructions are run by `asm` (`SolanaLift.Asm.Step`); what is proved of
them does not depend on how a block is laid out beyond the block's own lemma.
-/

namespace SolanaLift.Asm.Tower
open Trjitt.Sbpf SolanaLift.Asm Dsig.BinField Dsig.Piop

set_option autoImplicit false

theorem limb_0 : limb 0 = 4 := (rfl)
theorem limb_1 : limb 1 = 5 := (rfl)
theorem limb_2 : limb 2 = 6 := (rfl)
theorem limb_3 : limb 3 = 7 := (rfl)

theorem shl1 (a : UInt64) : a <<< 1 = 2 * a := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_shiftLeft, UInt64.toNat_mul, Nat.shiftLeft_eq]; omega

/-! ## Limbs -/

/-- Limb `i` of a word. -/
def limbOf (w : UInt64) (i : Nat) : UInt64 := (w >>> UInt64.ofNat (16 * i)) &&& 0xffff

theorem limbOf_lt (w : UInt64) (i : Nat) : limbOf w i < 65536 := by
  rw [limbOf, UInt64.lt_iff_toNat_lt, UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem phi_limbOf (w : UInt64) :
    phi w = phi (limbOf w 0) + x4 * phi (limbOf w 1) + x5 * phi (limbOf w 2) + x4 * x5 * phi (limbOf w 3) := by
  have e0 : limbOf w 0 = w &&& 0xffff := by simp [limbOf]
  have e3 : limbOf w 3 = w >>> 48 := by
    apply UInt64.toNat_inj.mp
    have := w.toNat_lt
    rw [limbOf, UInt64.toNat_and, show (0xffff : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt64.toNat_shiftRight, show (UInt64.ofNat (16 * 3)).toNat % 64 = 48 from rfl, Nat.shiftRight_eq_div_pow,
      UInt64.toNat_shiftRight, show (48 : UInt64).toNat % 64 = 48 from rfl, Nat.shiftRight_eq_div_pow]
    omega
  rw [e0, e3, show limbOf w 1 = (w >>> 16) &&& 0xffff from rfl, show limbOf w 2 = (w >>> 32) &&& 0xffff from rfl]
  exact phi_limbs w

/-- A bound on sums of limbs that were read. -/
macro "limbs" : tactic =>
  `(tactic| repeat' (with_reducible first | assumption | exact get16_lt _ _ | apply xor_lt))

/-- The limbs' places in a word. -/
def basis : Nat → GF2_64
  | 0 => 1
  | 1 => x4
  | 2 => x5
  | _ => x4 * x5

/-- The registers `r4` to `r7` are limbs, and the word of them is `v`. -/
def Acc (s : St) (v : GF2_64) : Prop :=
  s.reg r4 < 65536 ∧ s.reg r5 < 65536 ∧ s.reg r6 < 65536 ∧ s.reg r7 < 65536 ∧
  phi (s.reg r4) + x4 * phi (s.reg r5) + x5 * phi (s.reg r6) + x4 * x5 * phi (s.reg r7) = v

/-- The memory and the registers a function is given are as they were. -/
def Fix (t s : St) : Prop :=
  t.mem = s.mem ∧ t.reg r1 = s.reg r1 ∧ t.reg r2 = s.reg r2 ∧ t.reg r3 = s.reg r3 ∧ t.reg fp = s.reg fp

theorem Fix.trans {u t s : St} (h : Fix u t) (k : Fix t s) : Fix u s :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.1.trans k.2.2.1, h.2.2.2.1.trans k.2.2.2.1, h.2.2.2.2.trans k.2.2.2.2⟩

/-- What a product with value `k` of the prepared factor reads: the tables, as `b0` has them, and the four limbs of
`X` prepared. -/
structure Env (b0 : Bytes) (k : Nat) (X : UInt64) (s : St) : Prop where
  tab : TablesOk b0
  zero : ZerosOk b0
  tabs : ∀ a, InTables a → s.mem.reads a 2 ∧ get16 s.mem.byte a = get16 b0 a
  cooked : ∀ i, i < 4 → s.mem.reads (s.reg r1 + off (Int16.ofNat (32 * k + 8 * i))) 8 ∧
    Cooked b0 (get64 s.mem.byte (s.reg r1 + off (Int16.ofNat (32 * k + 8 * i)))) (limbOf X i)

theorem Env.of_fix {b0 : Bytes} {k : Nat} {X : UInt64} {s t : St} (E : Env b0 k X s) (hm : t.mem = s.mem)
    (h1 : t.reg r1 = s.reg r1) : Env b0 k X t :=
  ⟨E.tab, E.zero, by rw [hm]; exact E.tabs, by rw [hm, h1]; exact E.cooked⟩

/-- The instructions of one product of limbs. -/
def limbCode (k i j : Nat) : List Insn :=
  [ld64 r8 r1 (Int16.ofNat (32 * k + 8 * i)), add r8 r0] ++ spread (goes i j)

/-- One product of limbs: limb `i` of the prepared value and the limb `y` whose logarithm, doubled, is in `r0`. -/
theorem limb_step {b0 : Bytes} {k : Nat} {X : UInt64} (i j : Nat) (hi : i < 4) (hj : j < 4) (s : St) (E : Env b0 k X s)
    {y : UInt64} {v : GF2_64} (h0 : s.reg r0 = 2 * lg b0 y) (hy : y ≠ 0) (hy' : y < 65536) (A : Acc s v) :
    Safe (limbCode k i j) s ∧ Acc (run (limbCode k i j) s) (v + basis i * basis j * phi (limbOf X i) * phi y) ∧
    Fix (run (limbCode k i j) s) s ∧ (run (limbCode k i j) s).reg r0 = s.reg r0 := by
  obtain ⟨a4, a5, a6, a7, av⟩ := A
  have q4 := x4_sq
  have q5 := x5_sq
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl <;>
  · obtain ⟨hr, hp⟩ := E.cooked _ hi
    obtain ⟨⟨e0, t0⟩, ⟨e1, t1⟩, ⟨e2, t2⟩⟩ := power_reads E.tab E.zero hp hy hy'
    obtain ⟨g0, f0⟩ := E.tabs _ t0
    obtain ⟨g1, f1⟩ := E.tabs _ t1
    obtain ⟨g2, f2⟩ := E.tabs _ t2
    rw [← f0] at e0
    rw [← f1] at e1
    rw [← f2] at e2
    simp only [limbCode, spread, goes, List.map, limb_0, limb_1, limb_2, limb_3, logX3, logX3sq1, Acc, Fix, basis]
    asm [h0]
    asm [] at h0 hr g0 g1 g2 e0 e1 e2 a4 a5 a6 a7 av
    simp only [hr, g0, g1, g2, true_and, and_true, phi_xor, e0, e1, e2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    iterate 4 limbs
    grind

/-- The four products of a limb `y` with the limbs of the prepared value. -/
theorem limb_steps {b0 : Bytes} {k : Nat} {X : UInt64} (j : Nat) (hj : j < 4) (s : St) (E : Env b0 k X s)
    {y : UInt64} {v : GF2_64} (h0 : s.reg r0 = 2 * lg b0 y) (hy : y ≠ 0) (hy' : y < 65536) (A : Acc s v) :
    Safe (limbCode k 0 j ++ (limbCode k 1 j ++ (limbCode k 2 j ++ (limbCode k 3 j ++ [])))) s ∧
    Acc (run (limbCode k 0 j ++ (limbCode k 1 j ++ (limbCode k 2 j ++ (limbCode k 3 j ++ [])))) s)
      (v + phi X * basis j * phi y) ∧
    Fix (run (limbCode k 0 j ++ (limbCode k 1 j ++ (limbCode k 2 j ++ (limbCode k 3 j ++ [])))) s) s := by
  obtain ⟨S0, A0, F0, R0⟩ := limb_step 0 j (by decide) hj s E h0 hy hy' A
  have E0 := E.of_fix F0.1 F0.2.1
  obtain ⟨S1, A1, F1, R1⟩ := limb_step 1 j (by decide) hj _ E0 (R0.trans h0) hy hy' A0
  have E1 := E0.of_fix F1.1 F1.2.1
  obtain ⟨S2, A2, F2, R2⟩ := limb_step 2 j (by decide) hj _ E1 (R1.trans (R0.trans h0)) hy hy' A1
  have E2 := E1.of_fix F2.1 F2.2.1
  obtain ⟨S3, A3, F3, -⟩ := limb_step 3 j (by decide) hj _ E2 (R2.trans (R1.trans (R0.trans h0))) hy hy' A2
  simp only [Safe_append, run_append, Safe_nil, run_nil, and_true]
  refine ⟨⟨S0, S1, S2, S3⟩, ?_, ((F3.trans F2).trans F1).trans F0⟩
  obtain ⟨a4, a5, a6, a7, av⟩ := A3
  refine ⟨a4, a5, a6, a7, ?_⟩
  have := phi_limbOf X
  generalize basis j = bj at av ⊢
  simp only [basis] at av
  rw [av]
  grind

theorem holds_eq0 (s : St) : Cond.holds ⟨.eq, r0, .imm 0⟩ s = (s.reg r0 == 0) := by
  show (s.reg r0 == sext32To64 0) = _
  rw [show sext32To64 0 = 0 from by decide]

theorem holds_ne0 (s : St) : Cond.holds ⟨.ne, r0, .imm 0⟩ s = (s.reg r0 != 0) := by
  show (s.reg r0 != sext32To64 0) = _
  rw [show sext32To64 0 = 0 from by decide]

theorem reads_sub {m : Mem} {a n : UInt64} (h : m.reads a n) (c w : UInt64) (hc : c.toNat + w.toNat ≤ n.toNat) :
    m.reads (a + c) w := by
  intro i hi
  have := UInt64.lt_iff_toNat_lt.mp hi
  have := n.toNat_lt
  rw [UInt64.add_assoc]
  exact h _ (by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; omega)

theorem writes_sub {m : Mem} {a n : UInt64} (h : m.writes a n) (c w : UInt64) (hc : c.toNat + w.toNat ≤ n.toNat) :
    m.writes (a + c) w := by
  intro i hi
  have := UInt64.lt_iff_toNat_lt.mp hi
  have := n.toNat_lt
  rw [UInt64.add_assoc]
  exact h _ (by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; omega)

/-- The units a limb of the other factor takes at most, by its place. -/
def limbCost : Nat → Nat
  | 0 => 21
  | 1 => 25
  | 2 => 25
  | _ => 31

/-- **A limb of the other factor.** `mulLimb k j src o` adds to the sums the limb at `src + o`, in place `j`, times value
`k` of the prepared factor. -/
theorem mulLimb_exec (fs : List Code) (d : Nat) {b0 : Bytes} {k : Nat} {X : UInt64} (j : Nat) (hj : j < 4) (src : Reg)
    (o : Int16) (s : St) (E : Env b0 k X s) (hr : s.mem.reads (s.reg src + off o) 2)
    {v : GF2_64} (A : Acc s v) :
    ∃ n t, Exec fs d (mulLimb k j src o) s n t ∧ n ≤ limbCost j ∧
      Acc t (v + phi X * basis j * phi (get16 s.mem.byte (s.reg src + off o))) ∧ Fix t s := by
  generalize hy : get16 s.mem.byte (s.reg src + off o) = y
  have o1 : Ops [ld16 r0 src o] s (s.set r0 y) := by
    rw [← hy]; exact .cons (.ld16 _ _ _ _ hr) (.nil _)
  have F1 : Fix (s.set r0 y) s := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have A1 : Acc (s.set r0 y) v := A
  have yl : y < 65536 := hy ▸ get16_lt _ _
  by_cases y0 : y = 0
  · refine ⟨_, _, .seq (.ops o1) (.skip ?_), by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp [limbCost], ?_, F1⟩
    · rw [holds_eq0]; simp [y0]
    · obtain ⟨a4, a5, a6, a7, av⟩ := A1
      refine ⟨a4, a5, a6, a7, ?_⟩
      rw [av, y0, phi_zero]; grind
  · have E1 : Env b0 k X (s.set r0 y) := E.of_fix rfl rfl
    obtain ⟨g, f⟩ := E.tabs _ (inTables_log yl)
    have S2 : Safe [lsh r0 1, ld16 r0 r0 0, lsh r0 1] (s.set r0 y) := by
      asm [shl1]
      exact g
    have R2 : (run [lsh r0 1, ld16 r0 r0 0, lsh r0 1] (s.set r0 y)).reg r0 = 2 * lg b0 y := by
      asm [shl1]
      rw [f]; rfl
    have F2 : Fix (run [lsh r0 1, ld16 r0 r0 0, lsh r0 1] (s.set r0 y)) (s.set r0 y) := by
      simp only [Fix]
      asm []
    have A2 : Acc (run [lsh r0 1, ld16 r0 r0 0, lsh r0 1] (s.set r0 y)) v := by
      simp only [Acc] at A ⊢
      asm []
      exact A
    obtain ⟨S3, A3, F3⟩ := limb_steps j hj _ (E1.of_fix F2.1 F2.2.1) R2 y0 yl A2
    have O : Ops ([lsh r0 1, ld16 r0 r0 0, lsh r0 1] ++ (List.range 4).flatMap fun i =>
        [ld64 r8 r1 (Int16.ofNat (32 * k + 8 * i)), add r8 r0] ++ spread (goes i j)) (s.set r0 y) _ :=
      Ops.ofSafe ((Safe_append _ _ _).mpr ⟨S2, S3⟩)
    refine ⟨_, _, .seq (.ops o1) (.enter ?_ (.ops O)), ?_, ?_, ?_⟩
    · rw [holds_eq0]; simp [y0]
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> exact Nat.le_refl _
    · rw [run_append]; exact A3
    · rw [run_append]; exact (F3.trans F2).trans F1

/-- **A value of the other factor.** `mulForm k src o` adds to the sums the word at `src + o` times value `k` of the
prepared factor. -/
theorem mulForm_exec (fs : List Code) (d : Nat) {b0 : Bytes} {k : Nat} {X : UInt64} (src : Reg) (hsrc : src = r2 ∨ src = fp)
    (o : Int16) (ho : ∀ j, j < 4 → off (o + 2 * Int16.ofNat j) = off o + UInt64.ofNat (2 * j))
    (s : St) (E : Env b0 k X s) (hr : s.mem.reads (s.reg src + off o) 8) {v : GF2_64} (A : Acc s v) :
    ∃ n t, Exec fs d (mulForm k src o) s n t ∧ n ≤ 102 ∧
      Acc t (v + phi X * phi (get64 s.mem.byte (s.reg src + off o))) ∧ Fix t s := by
  have keep : ∀ t, Fix t s → t.reg src = s.reg src := fun t F => by
    rcases hsrc with rfl | rfl
    · exact F.2.2.1
    · exact F.2.2.2.2
  have rd : ∀ t, Fix t s → ∀ j, j < 4 → t.mem.reads (t.reg src + off (o + 2 * Int16.ofNat j)) 2 := fun t F j hj => by
    rw [F.1, keep t F, ho j hj, ← UInt64.add_assoc]
    exact reads_sub hr _ _ (by
      rw [UInt64.toNat_ofNat', show (2 : UInt64).toNat = 2 from rfl, show (8 : UInt64).toNat = 8 from rfl]; omega)
  have val : ∀ t, Fix t s → ∀ j, j < 4 → get16 t.mem.byte (t.reg src + off (o + 2 * Int16.ofNat j)) =
      limbOf (get64 s.mem.byte (s.reg src + off o)) j := fun t F j hj => by
    rw [F.1, keep t F, ho j hj, ← UInt64.add_assoc, get16_of_word _ _ hj]; rfl
  have F : Fix s s := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨n0, t0, X0, B0, A0, F0⟩ := mulLimb_exec fs d 0 (by decide) src _ s E (rd s F 0 (by decide)) A
  have E0 := E.of_fix F0.1 F0.2.1
  obtain ⟨n1, t1, X1, B1, A1, F1⟩ := mulLimb_exec fs d 1 (by decide) src _ t0 E0 (rd t0 F0 1 (by decide)) A0
  have G1 := F1.trans F0
  have E1 := E.of_fix G1.1 G1.2.1
  obtain ⟨n2, t2, X2, B2, A2, F2⟩ := mulLimb_exec fs d 2 (by decide) src _ t1 E1 (rd t1 G1 2 (by decide)) A1
  have G2 := F2.trans G1
  have E2 := E.of_fix G2.1 G2.2.1
  obtain ⟨n3, t3, X3, B3, A3, F3⟩ := mulLimb_exec fs d 3 (by decide) src _ t2 E2 (rd t2 G2 3 (by decide)) A2
  have hm : mulForm k src o = .seq (mulLimb k 0 src (o + 2 * Int16.ofNat 0)) (.seq (mulLimb k 1 src (o + 2 * Int16.ofNat 1))
      (.seq (mulLimb k 2 src (o + 2 * Int16.ofNat 2)) (mulLimb k 3 src (o + 2 * Int16.ofNat 3)))) := rfl
  rw [hm]
  refine ⟨_, _, .seq X0 (.seq X1 (.seq X2 X3)), ?_, ?_, F3.trans G2⟩
  · simp only [limbCost] at B0 B1 B2 B3; omega
  · rw [val s F 0 (by decide), val t0 F0 1 (by decide), val t1 G1 2 (by decide), val t2 G2 3 (by decide)] at A3
    obtain ⟨a4, a5, a6, a7, av⟩ := A3
    refine ⟨a4, a5, a6, a7, ?_⟩
    have := phi_limbOf (get64 s.mem.byte (s.reg src + off o))
    simp only [basis] at av
    rw [av]
    grind

/-! ## The five values of an element -/

/-- The values of `a0 + a1 Y + a2 Y^2` at `0`, `1`, `omega`, `omega^2` and infinity, as `forms` computes them. -/
def form (a0 a1 a2 : UInt64) : Nat → UInt64
  | 0 => a0
  | 1 => a0 ^^^ (a1 ^^^ a2)
  | 2 => a0 ^^^ a2 ^^^ x0lo (a1 ^^^ a2) ^^^ x0hi (a1 ^^^ a2)
  | 3 => a0 ^^^ a2 ^^^ x0lo (a1 ^^^ a2) ^^^ x0hi (a1 ^^^ a2) ^^^ (a1 ^^^ a2)
  | _ => a2

theorem phi_form (a0 a1 a2 : UInt64) :
    phi (form a0 a1 a2 1) = phi a0 + phi a1 + phi a2 ∧
    phi (form a0 a1 a2 2) = phi a0 + omega * phi a1 + (1 + omega) * phi a2 ∧
    phi (form a0 a1 a2 3) = phi a0 + (1 + omega) * phi a1 + omega * phi a2 := by
  have h := phi_x0 (a1 ^^^ a2)
  simp only [form, phi_xor] at h ⊢
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem reads_le {m : Mem} {a n : UInt64} (h : m.reads a n) (w : UInt64) (hw : w ≤ n) : m.reads a w :=
  fun i hi => h i (UInt64.lt_of_lt_of_le hi hw)

theorem writes_le {m : Mem} {a n : UInt64} (h : m.writes a n) (w : UInt64) (hw : w ≤ n) : m.writes a w :=
  fun i hi => h i (UInt64.lt_of_lt_of_le hi hw)

/-- The three slots of a frame that `forms` writes. -/
theorem forms_run (src : Reg) (hs : src = r1 ∨ src = r2) (s : St) (hr : s.mem.reads (s.reg src) 24)
    (hw : s.mem.writes (s.reg fp + 18446744073709551592) 24) :
    Safe (forms src (-24)) s ∧
    (run (forms src (-24)) s).mem = { s.mem with byte := (
      put64 (put64 (put64 s.mem.byte (s.reg fp + 18446744073709551592)
        (form (get64 s.mem.byte (s.reg src)) (get64 s.mem.byte (s.reg src + 8)) (get64 s.mem.byte (s.reg src + 16)) 1))
        (s.reg fp + 18446744073709551600)
        (form (get64 s.mem.byte (s.reg src)) (get64 s.mem.byte (s.reg src + 8)) (get64 s.mem.byte (s.reg src + 16)) 2))
        (s.reg fp + 18446744073709551608)
        (form (get64 s.mem.byte (s.reg src)) (get64 s.mem.byte (s.reg src + 8)) (get64 s.mem.byte (s.reg src + 16)) 3)) } ∧
    (run (forms src (-24)) s).reg r1 = s.reg r1 ∧ (run (forms src (-24)) s).reg r2 = s.reg r2 ∧
    (run (forms src (-24)) s).reg r3 = s.reg r3 ∧ (run (forms src (-24)) s).reg fp = s.reg fp := by
  have r0 := reads_le hr 8 (by decide)
  have r8 := reads_sub hr 8 8 (by decide)
  have r16 := reads_sub hr 16 8 (by decide)
  have w0 := writes_le hw 8 (by decide)
  have w8 := writes_sub hw 8 8 (by decide)
  have w16 := writes_sub hw 16 8 (by decide)
  rw [UInt64.add_assoc] at w8 w16
  rcases hs with rfl | rfl <;>
  · simp only [forms, timesX0, form, x0lo, x0hi]
    asm []
    asm [] at r0 r8 r16 w0 w8 w16
    exact ⟨r0, r8, r16, w0, w8, w16⟩

/-! ## The memory a function leaves alone -/

/-- `b` is `b0` away from the `n` bytes at `f`. -/
def Kept (f n : UInt64) (b b0 : Bytes) : Prop := ∀ x, ¬ (x - f < n) → b x = b0 x

theorem Kept.refl (f n : UInt64) (b : Bytes) : Kept f n b b := fun _ _ => rfl

/-- A word put in a frame of `n` bytes below `g`, at `g + c`. -/
theorem Kept.put {g n : UInt64} {b b0 : Bytes} (h : Kept (g - n) n b b0) (c v : UInt64) (hc : (c + n).toNat + 8 ≤ n.toNat) :
    Kept (g - n) n (put64 b (g + c) v) b0 := fun x hx => by
  have e : g + c = (g - n) + (c + n) := by grind
  rw [e, put64_apart b (fun k => hx (slot_in k hc))]; exact h x hx

theorem Kept.get64 {f n : UInt64} {b b0 : Bytes} (h : Kept f n b b0) {a : UInt64} (ha : ∀ i, i < 8 → ¬ (a + i - f < n)) :
    get64 b a = get64 b0 a := get64_congr fun i hi => h _ (ha i hi)

theorem Kept.get16 {f n : UInt64} {b b0 : Bytes} (h : Kept f n b b0) {a : UInt64} (ha : ∀ i, i < 2 → ¬ (a + i - f < n)) :
    get16 b a = get16 b0 a := get16_congr fun i hi => h _ (ha i hi)

theorem frame_reads {m : Mem} {g n : UInt64} (h : m.reads (g - n) n) (c : UInt64) (hc : (c + n).toNat + 8 ≤ n.toNat) :
    m.reads (g + c) 8 := by
  have e : g + c = (g - n) + (c + n) := by grind
  rw [e]; exact reads_sub h _ _ hc

theorem frame_writes {m : Mem} {g n : UInt64} (h : m.writes (g - n) n) (c : UInt64) (hc : (c + n).toNat + 8 ≤ n.toNat) :
    m.writes (g + c) 8 := by
  have e : g + c = (g - n) + (c + n) := by grind
  rw [e]; exact writes_sub h _ _ hc

theorem reads_of_rd {m m' : Mem} (h : m'.rd = m.rd) {a n : UInt64} (k : m.reads a n) : m'.reads a n :=
  fun i hi => h ▸ k i hi

theorem writes_of_wr {m m' : Mem} (h : m'.wr = m.wr) {a n : UInt64} (k : m.writes a n) : m'.writes a n :=
  fun i hi => h ▸ k i hi

theorem off_ofNat (n : Nat) (h : n < 32768) : off (Int16.ofNat n) = UInt64.ofNat n := by
  rw [off, Int16.toInt_ofNat_of_lt (by omega)]
  apply UInt64.eq_of_toBitVec_eq
  show BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n
  exact BitVec.ofInt_natCast 64 n

/-! ## The product with a prepared factor -/

/-- At `p` is the element `(a0, a1, a2)` prepared: of each of its five values, the four limbs. -/
def Prepared (b : Bytes) (p a0 a1 a2 : UInt64) : Prop :=
  ∀ k i, k < 5 → i < 4 → Cooked b (get64 b (p + UInt64.ofNat (32 * k + 8 * i))) (limbOf (form a0 a1 a2 k) i)

/-- What `mul` is given: the tables and the zeros; at `r1` a factor prepared and at `r2` the other; at `r3` where to
write; and below `fp` a frame of 56 bytes that is none of the tables, the zeros and the two factors. -/
structure MulPre (s : St) (a0 a1 a2 : UInt64) : Prop where
  tab : TablesOk s.mem.byte
  zero : ZerosOk s.mem.byte
  tabR : ∀ a, InTables a → s.mem.reads a 2
  prep : Prepared s.mem.byte (s.reg r1) a0 a1 a2
  prepR : s.mem.reads (s.reg r1) 160
  yR : s.mem.reads (s.reg r2) 24
  outW : s.mem.writes (s.reg r3) 24
  frameR : s.mem.reads (s.reg fp - 56) 56
  frameW : s.mem.writes (s.reg fp - 56) 56
  tabF : ∀ a, InTables a → ∀ i, i < 2 → ¬ (a + i - (s.reg fp - 56) < 56)
  prepF : ∀ i, i < 160 → ¬ (s.reg r1 + i - (s.reg fp - 56) < 56)
  yF : ∀ i, i < 24 → ¬ (s.reg r2 + i - (s.reg fp - 56) < 56)

/-- Value `k` of the element at `r2`. -/
def yform (s : St) (k : Nat) : UInt64 :=
  form (get64 s.mem.byte (s.reg r2)) (get64 s.mem.byte (s.reg r2 + 8)) (get64 s.mem.byte (s.reg r2 + 16)) k

/-- The sum of the first `k` products of values. -/
def psum (s : St) (a0 a1 a2 : UInt64) : Nat → GF2_64
  | 0 => 0
  | k + 1 => psum s a0 a1 a2 k + phi (form a0 a1 a2 k) * phi (yform s k)

/-- Where sum `m` is kept, from `fp`. -/
def slot : Nat → UInt64
  | 0 => 18446744073709551560
  | 1 => 18446744073709551568
  | 2 => 18446744073709551576
  | _ => 18446744073709551584

/-- `mul` after `K` of its products: the frame has the three values of the other factor that are not words of it and
the sums so far, the registers have the last sum, and nothing else is changed. -/
structure Mid (s : St) (a0 a1 a2 : UInt64) (K : Nat) (u : St) : Prop where
  rd : u.mem.rd = s.mem.rd
  wr : u.mem.wr = s.mem.wr
  g1 : u.reg r1 = s.reg r1
  g2 : u.reg r2 = s.reg r2
  g3 : u.reg r3 = s.reg r3
  gf : u.reg fp = s.reg fp
  kept : Kept (s.reg fp - 56) 56 u.mem.byte s.mem.byte
  form1 : get64 u.mem.byte (s.reg fp + 18446744073709551592) = yform s 1
  form2 : get64 u.mem.byte (s.reg fp + 18446744073709551600) = yform s 2
  form3 : get64 u.mem.byte (s.reg fp + 18446744073709551608) = yform s 3
  sum : ∀ m, m < K → phi (get64 u.mem.byte (s.reg fp + slot m)) = psum s a0 a1 a2 (m + 1)
  acc : Acc u (psum s a0 a1 a2 K)

/-- What product `k` reads is there. -/
theorem env_of {s : St} {a0 a1 a2 : UInt64} (P : MulPre s a0 a1 a2) {u : St} (hrd : u.mem.rd = s.mem.rd)
    (h1 : u.reg r1 = s.reg r1) (K : Kept (s.reg fp - 56) 56 u.mem.byte s.mem.byte) (k : Nat) (hk : k < 5) :
    Env s.mem.byte k (form a0 a1 a2 k) u where
  tab := P.tab
  zero := P.zero
  tabs a h := ⟨reads_of_rd hrd (P.tabR a h), K.get16 (P.tabF a h)⟩
  cooked i hi := by
    have n : (UInt64.ofNat (32 * k + 8 * i)).toNat = 32 * k + 8 * i := by rw [UInt64.toNat_ofNat']; omega
    rw [h1, off_ofNat _ (by omega)]
    refine ⟨reads_of_rd hrd (reads_sub P.prepR _ _ (by rw [n]; simp only [UInt64.reduceToNat]; omega)), ?_⟩
    rw [K.get64 fun j hj => by
      have := UInt64.lt_iff_toNat_lt.mp hj
      rw [UInt64.add_assoc]
      exact P.prepF _ (by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, n]; simp only [UInt64.reduceToNat] at *; omega)]
    exact P.prep k i hk hi

/-- The word of the four sums. -/
def packed (t : St) : UInt64 := ((t.reg r7 <<< 16 ^^^ t.reg r6) <<< 16 ^^^ t.reg r5) <<< 16 ^^^ t.reg r4

/-- The sums put in the frame as a word. -/
theorem packStore_run (o : Int16) (t : St) (hw : t.mem.writes (t.reg fp + off o) 8) :
    Safe (pack r9 ++ [st64 fp o r9]) t ∧
    (run (pack r9 ++ [st64 fp o r9]) t).mem = { t.mem with byte := put64 t.mem.byte (t.reg fp + off o) (packed t) } ∧
    ∀ q, q ≠ r9 → (run (pack r9 ++ [st64 fp o r9]) t).reg q = t.reg q := by
  simp only [pack, packed]
  asm []
  asm [] at hw
  refine ⟨hw, fun q hq => ?_⟩
  simp only [hq, ite_false]

/-- Where value `k < 4` of the other factor is read, and that it is there. -/
theorem ysrc {s : St} {a0 a1 a2 : UInt64} (P : MulPre s a0 a1 a2) {K : Nat} {u : St} (M : Mid s a0 a1 a2 K u) (k : Nat)
    (hk : k < 4) :
    ((formAt r2 (-24) k).1 = r2 ∨ (formAt r2 (-24) k).1 = fp) ∧
    (∀ j, j < 4 → off ((formAt r2 (-24) k).2 + 2 * Int16.ofNat j) = off (formAt r2 (-24) k).2 + UInt64.ofNat (2 * j)) ∧
    u.mem.reads (u.reg (formAt r2 (-24) k).1 + off (formAt r2 (-24) k).2) 8 ∧
    get64 u.mem.byte (u.reg (formAt r2 (-24) k).1 + off (formAt r2 (-24) k).2) = yform s k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · refine ⟨.inl rfl, by decide, ?_, ?_⟩
    · show u.mem.reads (u.reg r2 + off 0) 8
      rw [M.g2, show off 0 = 0 from by decide, UInt64.add_zero]
      exact reads_of_rd M.rd (reads_le P.yR 8 (by decide))
    · show get64 u.mem.byte (u.reg r2 + off 0) = _
      rw [M.g2, show off 0 = 0 from by decide, UInt64.add_zero]
      exact M.kept.get64 fun i hi => P.yF i (UInt64.lt_of_lt_of_le hi (by decide))
  · refine ⟨.inr rfl, by decide, ?_, ?_⟩
    · show u.mem.reads (u.reg fp + off (-24 + 8 * Int16.ofNat 0)) 8
      rw [M.gf, show off (-24 + 8 * Int16.ofNat 0) = 18446744073709551592 from by decide]
      exact reads_of_rd M.rd (frame_reads P.frameR _ (by decide))
    · show get64 u.mem.byte (u.reg fp + off (-24 + 8 * Int16.ofNat 0)) = _
      rw [M.gf, show off (-24 + 8 * Int16.ofNat 0) = 18446744073709551592 from by decide]
      exact M.form1
  · refine ⟨.inr rfl, by decide, ?_, ?_⟩
    · show u.mem.reads (u.reg fp + off (-24 + 8 * Int16.ofNat 1)) 8
      rw [M.gf, show off (-24 + 8 * Int16.ofNat 1) = 18446744073709551600 from by decide]
      exact reads_of_rd M.rd (frame_reads P.frameR _ (by decide))
    · show get64 u.mem.byte (u.reg fp + off (-24 + 8 * Int16.ofNat 1)) = _
      rw [M.gf, show off (-24 + 8 * Int16.ofNat 1) = 18446744073709551600 from by decide]
      exact M.form2
  · refine ⟨.inr rfl, by decide, ?_, ?_⟩
    · show u.mem.reads (u.reg fp + off (-24 + 8 * Int16.ofNat 2)) 8
      rw [M.gf, show off (-24 + 8 * Int16.ofNat 2) = 18446744073709551608 from by decide]
      exact reads_of_rd M.rd (frame_reads P.frameR _ (by decide))
    · show get64 u.mem.byte (u.reg fp + off (-24 + 8 * Int16.ofNat 2)) = _
      rw [M.gf, show off (-24 + 8 * Int16.ofNat 2) = 18446744073709551608 from by decide]
      exact M.form3

/-- The slots of the sums: where each is from `fp`, that it is in the frame, and that it meets neither a value of the
other factor nor an earlier sum. -/
theorem slot_facts : ∀ k, k < 4 → off (-56 + 8 * Int16.ofNat k) = slot k ∧ (slot k + 56).toNat + 8 ≤ (56 : UInt64).toNat ∧
    (8 ≤ ((18446744073709551592 : UInt64) - slot k).toNat ∧ ((18446744073709551592 : UInt64) - slot k).toNat ≤ 18446744073709551608) ∧
    (8 ≤ ((18446744073709551600 : UInt64) - slot k).toNat ∧ ((18446744073709551600 : UInt64) - slot k).toNat ≤ 18446744073709551608) ∧
    (8 ≤ ((18446744073709551608 : UInt64) - slot k).toNat ∧ ((18446744073709551608 : UInt64) - slot k).toNat ≤ 18446744073709551608) ∧
    ∀ m, m < k → 8 ≤ (slot m - slot k).toNat ∧ (slot m - slot k).toNat ≤ 18446744073709551608 := by decide

/-- **A product of values.** `mulStage k` adds product `k` to the sums and keeps them. -/
theorem stage_exec (fs : List Code) (d : Nat) {s : St} {a0 a1 a2 : UInt64} (P : MulPre s a0 a1 a2) (k : Nat) (hk : k < 4)
    (u : St) (M : Mid s a0 a1 a2 k u) :
    ∃ n t, Exec fs d (mulStage k) u n t ∧ n ≤ 110 ∧ Mid s a0 a1 a2 (k + 1) t := by
  obtain ⟨hsrc, ho, hr, hv⟩ := ysrc P M k hk
  obtain ⟨hoff, hin, hf1, hf2, hf3, hne⟩ := slot_facts k hk
  obtain ⟨n, t, X, B, A, F⟩ := mulForm_exec fs d _ hsrc _ ho u (env_of P M.rd M.g1 M.kept k (by omega)) hr M.acc
  rw [hv] at A
  have hw : t.mem.writes (t.reg fp + off (-56 + 8 * Int16.ofNat k)) 8 := by
    rw [F.1, F.2.2.2.2, M.gf, hoff]
    exact writes_of_wr M.wr (frame_writes P.frameW _ hin)
  obtain ⟨S, hm, hq⟩ := packStore_run _ t hw
  have hc : mulStage k = .seq (mulForm k (formAt r2 (-24) k).1 (formAt r2 (-24) k).2)
      (.ops (pack r9 ++ [st64 fp (-56 + 8 * Int16.ofNat k) r9])) := rfl
  have hl : (pack r9 ++ [st64 fp (-56 + 8 * Int16.ofNat k) r9]).length = 8 := rfl
  rw [hc]
  refine ⟨_, _, .seq X (.ops (Ops.ofSafe S)), by omega, ?_⟩
  generalize run (pack r9 ++ [st64 fp (-56 + 8 * Int16.ofNat k) r9]) t = t' at hm hq
  rw [F.2.2.2.2, M.gf, hoff, F.1] at hm
  obtain ⟨a4, a5, a6, a7, av⟩ := A
  have hp : phi (packed t) = psum s a0 a1 a2 (k + 1) := by rw [packed, phi_pack (l0 := t.reg r4) a5 a6 a7, av]; rfl
  exact {
    rd := by rw [hm]; exact M.rd
    wr := by rw [hm]; exact M.wr
    g1 := (hq r1 (by decide)).trans (F.2.1.trans M.g1)
    g2 := (hq r2 (by decide)).trans (F.2.2.1.trans M.g2)
    g3 := (hq r3 (by decide)).trans (F.2.2.2.1.trans M.g3)
    gf := (hq fp (by decide)).trans (F.2.2.2.2.trans M.gf)
    kept := by rw [hm]; exact M.kept.put _ _ hin
    form1 := by rw [hm]; exact (get64_put64_slot _ _ _ _ _ hf1).trans M.form1
    form2 := by rw [hm]; exact (get64_put64_slot _ _ _ _ _ hf2).trans M.form2
    form3 := by rw [hm]; exact (get64_put64_slot _ _ _ _ _ hf3).trans M.form3
    sum := fun m hm' => by
      rw [hm]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with h | rfl
      · exact (congrArg phi (get64_put64_slot _ _ _ _ _ (hne m h))).trans (M.sum m h)
      · exact (congrArg phi (get64_put64 _ _ _)).trans hp
    acc := ⟨by rw [hq r4 (by decide)]; exact a4, by rw [hq r5 (by decide)]; exact a5, by rw [hq r6 (by decide)]; exact a6,
      by rw [hq r7 (by decide)]; exact a7,
      by rw [hq r4 (by decide), hq r5 (by decide), hq r6 (by decide), hq r7 (by decide)]; exact av⟩ }

/-! ## The result from the five sums -/

def end0 (S0 S3 : UInt64) : UInt64 := S3 ^^^ S0
def endT (S0 S1 S2 S3 : UInt64) : UInt64 := S2 ^^^ S1 ^^^ S0 ^^^ x0hi (S3 ^^^ S1) ^^^ x0lo (S3 ^^^ S1)
def end1 (S0 S1 S2 S3 : UInt64) : UInt64 := S3 ^^^ S1 ^^^ endT S0 S1 S2 S3
def end2 (S0 S1 S2 S3 S4 : UInt64) : UInt64 := endT S0 S1 S2 S3 ^^^ S4

/-- Sum `m` as the frame has it. -/
def sumAt (t : St) (m : Nat) : UInt64 := get64 t.mem.byte (t.reg fp + slot m)

/-- What `mulEnd` writes. -/
theorem mulEnd_run (t : St) (hr : ∀ m, m < 4 → t.mem.reads (t.reg fp + slot m) 8) (hw : t.mem.writes (t.reg r3) 24) :
    Safe mulEnd t ∧
    (run mulEnd t).mem = { t.mem with byte := (
      put64 (put64 (put64 t.mem.byte (t.reg r3) (end0 (sumAt t 0) (sumAt t 3)))
        (t.reg r3 + 8) (end1 (sumAt t 0) (sumAt t 1) (sumAt t 2) (sumAt t 3)))
        (t.reg r3 + 16) (end2 (sumAt t 0) (sumAt t 1) (sumAt t 2) (sumAt t 3) (packed t))) } ∧
    (run mulEnd t).reg r1 = t.reg r1 ∧ (run mulEnd t).reg r2 = t.reg r2 ∧ (run mulEnd t).reg r3 = t.reg r3 ∧
    (run mulEnd t).reg fp = t.reg fp := by
  have h0 := hr 0 (by decide)
  have h1 := hr 1 (by decide)
  have h2 := hr 2 (by decide)
  have h3 := hr 3 (by decide)
  have w0 := writes_le hw 8 (by decide)
  have w8 := writes_sub hw 8 8 (by decide)
  have w16 := writes_sub hw 16 8 (by decide)
  simp only [slot] at h0 h1 h2 h3
  simp only [mulEnd, pack, timesX0, end0, end1, endT, end2, packed, x0lo, x0hi, sumAt, slot]
  asm []
  asm [] at h0 h1 h2 h3 w0 w8 w16
  exact ⟨h0, h1, h2, h3, w0, w8, w16⟩

theorem phi_end (S0 S1 S2 S3 S4 : UInt64) :
    phi (end0 S0 S3) = phi S3 + phi S0 ∧
    phi (end1 S0 S1 S2 S3) = phi S3 + phi S1 + (phi S2 + phi S1 + phi S0 + omega * (phi S3 + phi S1)) ∧
    phi (end2 S0 S1 S2 S3 S4) = phi S2 + phi S1 + phi S0 + omega * (phi S3 + phi S1) + phi S4 := by
  have h := phi_x0 (S3 ^^^ S1)
  rw [phi_xor] at h
  have e0 : phi (end0 S0 S3) = phi S3 + phi S0 := phi_xor _ _
  have e1 : phi (end1 S0 S1 S2 S3) = phi S3 + phi S1 + (phi S2 + phi S1 + phi S0 + omega * (phi S3 + phi S1)) := by
    simp only [end1, endT, phi_xor]; grind
  have e2 : phi (end2 S0 S1 S2 S3 S4) = phi S2 + phi S1 + phi S0 + omega * (phi S3 + phi S1) + phi S4 := by
    simp only [end2, endT, phi_xor]; grind
  exact ⟨e0, e1, e2⟩

/-- **The product of `GF(2^192)` from five products of `GF(2^64)`**: of the values of the two factors at `0`, `1`,
`omega`, `omega^2` and infinity, summed in that order. -/
theorem recombine (α0 α1 α2 β0 β1 β2 s1 s2 s3 s4 s5 : GF2_64)
    (h1 : s1 = 0 + α0 * β0)
    (h2 : s2 = s1 + (α0 + α1 + α2) * (β0 + β1 + β2))
    (h3 : s3 = s2 + (α0 + omega * α1 + (1 + omega) * α2) * (β0 + omega * β1 + (1 + omega) * β2))
    (h4 : s4 = s3 + (α0 + (1 + omega) * α1 + omega * α2) * (β0 + (1 + omega) * β1 + omega * β2))
    (h5 : s5 = s4 + α2 * β2) :
    K192.mk3 (s4 + s1) (s4 + s2 + (s3 + s2 + s1 + omega * (s4 + s2))) (s3 + s2 + s1 + omega * (s4 + s2) + s5) =
      CommRingOps.mul (K192.mk3 α0 α1 α2) (K192.mk3 β0 β1 β2) := by
  have w := omega_sq
  rw [mk3_mul]
  subst h1 h2 h3 h4 h5
  congr 1 <;> grind

theorem get64_3 (b : Bytes) (f c0 c1 c2 : UInt64) :
    get64 (put64 (put64 (put64 b f c0) (f + 8) c1) (f + 16) c2) f = c0 ∧
    get64 (put64 (put64 (put64 b f c0) (f + 8) c1) (f + 16) c2) (f + 8) = c1 ∧
    get64 (put64 (put64 (put64 b f c0) (f + 8) c1) (f + 16) c2) (f + 16) = c2 := by
  refine ⟨?_, ?_, get64_put64 _ _ _⟩
  · have h1 := get64_put64_slot (put64 (put64 b f c0) (f + 8) c1) f 16 0 c2 (by decide)
    have h2 := get64_put64_slot (put64 b f c0) f 8 0 c1 (by decide)
    rw [UInt64.add_zero] at h1 h2
    rw [h1, h2, get64_put64]
  · rw [get64_put64_slot _ f 16 8 c2 (by decide), get64_put64]

/-- **The product with a prepared factor.** `mul` leaves at `r3` the three words of the product, in `GF(2^192)`, of
the element prepared at `r1` and the element at `r2`; it takes at most 597 units, and changes its frame and the
three words at `r3` only. -/
theorem mul_exec (fs : List Code) (d : Nat) (s : St) (a0 a1 a2 : UInt64) (P : MulPre s a0 a1 a2) :
    ∃ n t, Exec fs d mul s n t ∧ n ≤ 597 ∧
      val3 (get64 t.mem.byte (s.reg r3)) (get64 t.mem.byte (s.reg r3 + 8)) (get64 t.mem.byte (s.reg r3 + 16)) =
        CommRingOps.mul (val3 a0 a1 a2)
          (val3 (get64 s.mem.byte (s.reg r2)) (get64 s.mem.byte (s.reg r2 + 8)) (get64 s.mem.byte (s.reg r2 + 16))) ∧
      t.mem.rd = s.mem.rd ∧ t.mem.wr = s.mem.wr ∧
      (∀ x, ¬ (x - (s.reg fp - 56) < 56) → ¬ (x - s.reg r3 < 24) → t.mem.byte x = s.mem.byte x) ∧
      t.reg r1 = s.reg r1 ∧ t.reg r2 = s.reg r2 ∧ t.reg r3 = s.reg r3 ∧ t.reg fp = s.reg fp := by
  have e56 : s.reg fp + 18446744073709551592 = (s.reg fp - 56) + 32 := by grind
  obtain ⟨S0, m0, q1, q2, q3, qf⟩ := forms_run r2 (.inr rfl) s P.yR (by
    rw [e56]; exact writes_sub P.frameW 32 24 (by decide))
  generalize hs0 : run (forms r2 (-24)) s = s0 at m0 q1 q2 q3 qf
  have Sz : Safe [movi r4 0, movi r5 0, movi r6 0, movi r7 0] s0 := by asm []
  have zm : (run [movi r4 0, movi r5 0, movi r6 0, movi r7 0] s0).mem = s0.mem := by asm []
  have z1 : (run [movi r4 0, movi r5 0, movi r6 0, movi r7 0] s0).reg r1 = s0.reg r1 := by asm []
  have z2 : (run [movi r4 0, movi r5 0, movi r6 0, movi r7 0] s0).reg r2 = s0.reg r2 := by asm []
  have z3 : (run [movi r4 0, movi r5 0, movi r6 0, movi r7 0] s0).reg r3 = s0.reg r3 := by asm []
  have zf : (run [movi r4 0, movi r5 0, movi r6 0, movi r7 0] s0).reg fp = s0.reg fp := by asm []
  have z4 : (run [movi r4 0, movi r5 0, movi r6 0, movi r7 0] s0).reg r4 = 0 := by asm []
  have z5 : (run [movi r4 0, movi r5 0, movi r6 0, movi r7 0] s0).reg r5 = 0 := by asm []
  have z6 : (run [movi r4 0, movi r5 0, movi r6 0, movi r7 0] s0).reg r6 = 0 := by asm []
  have z7 : (run [movi r4 0, movi r5 0, movi r6 0, movi r7 0] s0).reg r7 = 0 := by asm []
  generalize hu0 : run [movi r4 0, movi r5 0, movi r6 0, movi r7 0] s0 = u0 at zm z1 z2 z3 zf z4 z5 z6 z7
  rw [m0] at zm
  have M0 : Mid s a0 a1 a2 0 u0 := {
    rd := by rw [zm]
    wr := by rw [zm]
    g1 := z1.trans q1
    g2 := z2.trans q2
    g3 := z3.trans q3
    gf := zf.trans qf
    kept := by
      rw [zm]
      exact (((Kept.refl _ _ _).put _ _ (by decide)).put _ _ (by decide)).put _ _ (by decide)
    form1 := by
      rw [zm]
      exact ((get64_put64_slot _ _ _ _ _ (by decide)).trans (get64_put64_slot _ _ _ _ _ (by decide))).trans (get64_put64 _ _ _)
    form2 := by
      rw [zm]
      exact (get64_put64_slot _ _ _ _ _ (by decide)).trans (get64_put64 _ _ _)
    form3 := by
      rw [zm]
      exact get64_put64 _ _ _
    sum := fun m hm => absurd hm (Nat.not_lt_zero _)
    acc := ⟨by rw [z4]; decide, by rw [z5]; decide, by rw [z6]; decide, by rw [z7]; decide, by
      rw [z4, z5, z6, z7, phi_zero]; show _ = (0 : GF2_64); grind⟩ }
  obtain ⟨n0, u1, X0, B0, M1⟩ := stage_exec fs d P 0 (by decide) u0 M0
  obtain ⟨n1, u2, X1, B1, M2⟩ := stage_exec fs d P 1 (by decide) u1 M1
  obtain ⟨n2, u3, X2, B2, M3⟩ := stage_exec fs d P 2 (by decide) u2 M2
  obtain ⟨n3, u4, X3, B3, M4⟩ := stage_exec fs d P 3 (by decide) u3 M3
  have o16 : off 16 = 16 := by decide
  have hr4 : u4.mem.reads (u4.reg r2 + off 16) 8 := by
    rw [M4.g2, o16]; exact reads_of_rd M4.rd (reads_sub P.yR 16 8 (by decide))
  have hv4 : get64 u4.mem.byte (u4.reg r2 + off 16) = yform s 4 := by
    rw [M4.g2, o16]
    exact M4.kept.get64 fun i hi => by
      have := UInt64.lt_iff_toNat_lt.mp hi
      rw [UInt64.add_assoc]
      exact P.yF _ (by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; simp only [UInt64.reduceToNat] at *; omega)
  obtain ⟨n4, t5, X4, B4, A5, F5⟩ := mulForm_exec fs d r2 (.inl rfl) 16 (by decide) u4
    (env_of P M4.rd M4.g1 M4.kept 4 (by decide)) hr4 M4.acc
  rw [hv4] at A5
  have f5 : t5.reg fp = s.reg fp := F5.2.2.2.2.trans M4.gf
  have g5 : t5.reg r3 = s.reg r3 := F5.2.2.2.1.trans M4.g3
  obtain ⟨SE, mE, e1, e2, e3, ef⟩ := mulEnd_run t5
    (fun m hm => by rw [F5.1, f5]; exact reads_of_rd M4.rd (frame_reads P.frameR _ (slot_facts m hm).2.1))
    (by rw [F5.1, g5]; exact writes_of_wr M4.wr P.outW)
  have OE : Ops mulEnd t5 (run mulEnd t5) := Ops.ofSafe SE
  generalize run mulEnd t5 = tE at mE e1 e2 e3 ef OE
  have hmul : mul = .seq (.ops (forms r2 (-24))) (.seq (.ops [movi r4 0, movi r5 0, movi r6 0, movi r7 0])
      (.seq (.seq (mulStage 0) (.seq (mulStage 1) (.seq (mulStage 2) (mulStage 3)))) (.seq (mulForm 4 r2 16) (.ops mulEnd)))) := rfl
  have l0 : (forms r2 (-24)).length = 21 := rfl
  have lE : mulEnd.length = 30 := rfl
  have O0 : Ops (forms r2 (-24)) s s0 := hs0 ▸ Ops.ofSafe S0
  have Oz : Ops [movi r4 0, movi r5 0, movi r6 0, movi r7 0] s0 u0 := hu0 ▸ Ops.ofSafe Sz
  obtain ⟨a4, a5, a6, a7, av⟩ := A5
  -- the sums and the words written
  have s0e : phi (sumAt t5 0) = psum s a0 a1 a2 1 := by rw [sumAt, F5.1, f5]; exact M4.sum 0 (by decide)
  have s1e : phi (sumAt t5 1) = psum s a0 a1 a2 2 := by rw [sumAt, F5.1, f5]; exact M4.sum 1 (by decide)
  have s2e : phi (sumAt t5 2) = psum s a0 a1 a2 3 := by rw [sumAt, F5.1, f5]; exact M4.sum 2 (by decide)
  have s3e : phi (sumAt t5 3) = psum s a0 a1 a2 4 := by rw [sumAt, F5.1, f5]; exact M4.sum 3 (by decide)
  have s4e : phi (packed t5) = psum s a0 a1 a2 5 := by rw [packed, phi_pack a5 a6 a7, av]; rfl
  obtain ⟨p0, p1, p2⟩ := phi_end (sumAt t5 0) (sumAt t5 1) (sumAt t5 2) (sumAt t5 3) (packed t5)
  simp only [s0e, s1e, s2e, s3e, s4e] at p0 p1 p2
  rw [g5] at mE
  obtain ⟨c0, c1, c2⟩ := get64_3 t5.mem.byte (s.reg r3) (end0 (sumAt t5 0) (sumAt t5 3))
    (end1 (sumAt t5 0) (sumAt t5 1) (sumAt t5 2) (sumAt t5 3)) (end2 (sumAt t5 0) (sumAt t5 1) (sumAt t5 2) (sumAt t5 3) (packed t5))
  have ha := phi_form a0 a1 a2
  have hy := phi_form (get64 s.mem.byte (s.reg r2)) (get64 s.mem.byte (s.reg r2 + 8)) (get64 s.mem.byte (s.reg r2 + 16))
  rw [hmul]
  refine ⟨_, tE, .seq (.ops O0) (.seq (.ops Oz) (.seq (.seq X0 (.seq X1 (.seq X2 X3))) (.seq X4 (.ops OE)))), ?_, ?_,
    by rw [mE]; exact (congrArg Mem.rd F5.1).trans M4.rd, by rw [mE]; exact (congrArg Mem.wr F5.1).trans M4.wr, ?_,
    e1.trans (F5.2.1.trans M4.g1), e2.trans (F5.2.2.1.trans M4.g2), e3.trans g5, ef.trans f5⟩
  · rw [l0, lE]; simp only [List.length]; omega
  · rw [mE]
    show val3 (get64 (put64 (put64 (put64 t5.mem.byte _ _) _ _) _ _) _) (get64 (put64 (put64 (put64 t5.mem.byte _ _) _ _) _ _) _)
      (get64 (put64 (put64 (put64 t5.mem.byte _ _) _ _) _ _) _) = _
    rw [c0, c1, c2, val3, val3, val3, p0, p1, p2]
    exact recombine _ _ _ _ _ _ _ _ _ _ _ rfl
      (by show psum s a0 a1 a2 1 + phi (form a0 a1 a2 1) * phi (yform s 1) = _; rw [ha.1, yform, hy.1])
      (by show psum s a0 a1 a2 2 + phi (form a0 a1 a2 2) * phi (yform s 2) = _; rw [ha.2.1, yform, hy.2.1])
      (by show psum s a0 a1 a2 3 + phi (form a0 a1 a2 3) * phi (yform s 3) = _; rw [ha.2.2, yform, hy.2.2])
      rfl
  · intro x hx hxo
    rw [mE]
    show put64 (put64 (put64 t5.mem.byte _ _) _ _) _ _ x = _
    rw [put64_apart _ (fun k => hxo (slot_in k (by decide))), put64_apart _ (fun k => hxo (slot_in k (by decide))),
      put64_apart _ (fun k => hxo (UInt64.lt_of_lt_of_le k (by decide))), F5.1]
    exact M4.kept x hx

/-! ## Preparing a factor -/

theorem Cooked.congr {b b' : Bytes} {p x : UInt64} (c : Cooked b p x) (h : lg b' x = lg b x) : Cooked b' p x :=
  ⟨c.1, by rw [h]; exact c.2⟩

theorem sext_expAt : sext32To64 (Int32.ofNat expAt) = 131072 := by decide

/-- **A limb prepared.** `cookLimb b o to` puts at `r2 + to` the limb at `b + o`, prepared. -/
theorem cookLimb_exec (fs : List Code) (d : Nat) (b : Reg) (hb : b = r1 ∨ b = fp) (o to : Int16) (s : St) {b0 : Bytes}
    (T : TablesOk b0) (hT : ∀ a, InTables a → s.mem.reads a 2 ∧ get16 s.mem.byte a = get16 b0 a)
    (hr : s.mem.reads (s.reg b + off o) 2) (hw : s.mem.writes (s.reg r2 + off to) 8) :
    ∃ n t p, Exec fs d (cookLimb b o to) s n t ∧ n ≤ 8 ∧
      t.mem = { s.mem with byte := put64 s.mem.byte (s.reg r2 + off to) p } ∧
      Cooked b0 p (get16 s.mem.byte (s.reg b + off o)) ∧
      t.reg r1 = s.reg r1 ∧ t.reg r2 = s.reg r2 ∧ t.reg r3 = s.reg r3 ∧ t.reg fp = s.reg fp := by
  generalize hx : get16 s.mem.byte (s.reg b + off o) = x at *
  have xl : x < 65536 := hx ▸ get16_lt _ _
  obtain ⟨g, f⟩ := hT _ (inTables_log xl)
  have S1 : Safe [ld16 r0 b o, lsh r0 1, ld16 r0 r0 0] s := by
    rcases hb with rfl | rfl <;>
    · asm [] at hx hr
      asm [shl1, hx]
      exact ⟨hr, g⟩
  have R1 : (run [ld16 r0 b o, lsh r0 1, ld16 r0 r0 0] s).reg r0 = lg b0 x := by
    rcases hb with rfl | rfl <;>
    · asm [] at hx
      asm [shl1, hx]
      exact f
  have K1 : (run [ld16 r0 b o, lsh r0 1, ld16 r0 r0 0] s).mem = s.mem ∧
      (run [ld16 r0 b o, lsh r0 1, ld16 r0 r0 0] s).reg r1 = s.reg r1 ∧
      (run [ld16 r0 b o, lsh r0 1, ld16 r0 r0 0] s).reg r2 = s.reg r2 ∧
      (run [ld16 r0 b o, lsh r0 1, ld16 r0 r0 0] s).reg r3 = s.reg r3 ∧
      (run [ld16 r0 b o, lsh r0 1, ld16 r0 r0 0] s).reg fp = s.reg fp := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> asm []
  have O1 : Ops [ld16 r0 b o, lsh r0 1, ld16 r0 r0 0] s _ := Ops.ofSafe S1
  generalize run [ld16 r0 b o, lsh r0 1, ld16 r0 r0 0] s = s1 at R1 K1 O1
  obtain ⟨km, k1, k2, k3, kf⟩ := K1
  have hw1 : s1.mem.writes (s1.reg r2 + off to) 8 := by rw [km, k2]; exact hw
  by_cases x0 : x = 0
  · have R0 : s1.reg r0 = 0 := by rw [R1, x0]; exact T.log0
    have O2 : Ops [const r0 (UInt64.ofNat ((zeros - expAt) / 2))] s1 (s1.set r0 (UInt64.ofNat ((zeros - expAt) / 2))) :=
      .cons (.const _ _ _) (.nil _)
    have S3 : Safe [lsh r0 1, addi r0 (Int32.ofNat expAt), st64 r2 to r0] (s1.set r0 (UInt64.ofNat ((zeros - expAt) / 2))) := by
      asm [] at hw1
      asm [sext_expAt]
      exact hw1
    refine ⟨_, _, UInt64.ofNat zeros, .seq (.ops O1) (.seq (.enter ?_ (.ops O2)) (.ops (Ops.ofSafe S3))), by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [holds_ne0]; simp [R0]
    · asm [sext_expAt, shl1]
      rw [km, show s1.reg 2 = s.reg r2 from k2,
        show (2 * UInt64.ofNat ((zeros - expAt) / 2) + 131072 : UInt64) = UInt64.ofNat zeros from by decide]
    · exact ⟨xl, by rw [x0]; rfl⟩
    · asm []; exact k1
    · asm []; exact k2
    · asm []; exact k3
    · asm []; exact kf
  · have S3 : Safe [lsh r0 1, addi r0 (Int32.ofNat expAt), st64 r2 to r0] s1 := by
      asm [] at hw1
      asm [sext_expAt]
      exact hw1
    refine ⟨_, _, 131072 + 2 * lg b0 x, .seq (.ops O1) (.seq (.skip ?_) (.ops (Ops.ofSafe S3))), by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [holds_ne0, R1]; simp [(T.log x x0 xl).1]
    · asm [sext_expAt, shl1]
      rw [km, show s1.reg 2 = s.reg r2 from k2, show s1.reg 0 = lg b0 x from R1, UInt64.add_comm (2 * lg b0 x) 131072]
    · exact ⟨xl, by simp only [x0, ite_false]⟩
    · asm []; exact k1
    · asm []; exact k2
    · asm []; exact k3
    · asm []; exact kf

/-- What `cook` is given: the tables; at `r1` an element; at `r2` 160 bytes to write; and below `fp` a frame of 24
bytes. The frame and the 160 bytes are neither each other nor the tables nor the element. -/
structure CookPre (s : St) : Prop where
  tab : TablesOk s.mem.byte
  tabR : ∀ a, InTables a → s.mem.reads a 2
  xR : s.mem.reads (s.reg r1) 24
  outW : s.mem.writes (s.reg r2) 160
  frameR : s.mem.reads (s.reg fp - 24) 24
  frameW : s.mem.writes (s.reg fp - 24) 24
  tabF : ∀ a, InTables a → ∀ i, i < 2 → ¬ (a + i - (s.reg fp - 24) < 24) ∧ ¬ (a + i - s.reg r2 < 160)
  xF : ∀ i, i < 24 → ¬ (s.reg r1 + i - (s.reg fp - 24) < 24) ∧ ¬ (s.reg r1 + i - s.reg r2 < 160)
  frameF : ∀ i, i < 24 → ¬ (s.reg fp - 24 + i - s.reg r2 < 160)

/-- Value `k` of the element at `r1`. -/
def xform (s : St) (k : Nat) : UInt64 :=
  form (get64 s.mem.byte (s.reg r1)) (get64 s.mem.byte (s.reg r1 + 8)) (get64 s.mem.byte (s.reg r1 + 16)) k

/-- `cook` after `m` of its twenty limbs. -/
structure CMid (s : St) (m : Nat) (u : St) : Prop where
  rd : u.mem.rd = s.mem.rd
  wr : u.mem.wr = s.mem.wr
  g1 : u.reg r1 = s.reg r1
  g2 : u.reg r2 = s.reg r2
  g3 : u.reg r3 = s.reg r3
  gf : u.reg fp = s.reg fp
  kept : ∀ x, ¬ (x - (s.reg fp - 24) < 24) → ¬ (x - s.reg r2 < 160) → u.mem.byte x = s.mem.byte x
  form1 : get64 u.mem.byte (s.reg fp + 18446744073709551592) = xform s 1
  form2 : get64 u.mem.byte (s.reg fp + 18446744073709551600) = xform s 2
  form3 : get64 u.mem.byte (s.reg fp + 18446744073709551608) = xform s 3
  done : ∀ j, j < m →
    Cooked s.mem.byte (get64 u.mem.byte (s.reg r2 + UInt64.ofNat (8 * j))) (limbOf (xform s (j / 4)) (j % 4))

/-- Limb `m` of the twenty. -/
def cookAt (m : Nat) : Code :=
  cookLimb (formAt r1 (-24) (m / 4)).1 ((formAt r1 (-24) (m / 4)).2 + 2 * Int16.ofNat (m % 4))
    (Int16.ofNat (32 * (m / 4) + 8 * (m % 4)))

/-- The limbs of a word that is in memory. -/
theorem limbs_at {m : Mem} {A W : UInt64} (hr : m.reads A 8) (hv : get64 m.byte A = W) (i : Nat) (hi : i < 4) :
    m.reads (A + UInt64.ofNat (2 * i)) 2 ∧ get16 m.byte (A + UInt64.ofNat (2 * i)) = limbOf W i := by
  refine ⟨reads_sub hr _ _ (by
    rw [UInt64.toNat_ofNat', show (2 : UInt64).toNat = 2 from rfl, show (8 : UInt64).toNat = 8 from rfl]; omega), ?_⟩
  rw [get16_of_word _ _ hi, hv]; rfl

/-- Where limb `i` of value `k` of the element is read, and that it is there. -/
theorem xsrc {s : St} (P : CookPre s) {m : Nat} {u : St} (M : CMid s m u) (k i : Nat) (hk : k < 5) (hi : i < 4) :
    ((formAt r1 (-24) k).1 = r1 ∨ (formAt r1 (-24) k).1 = fp) ∧
    u.mem.reads (u.reg (formAt r1 (-24) k).1 + off ((formAt r1 (-24) k).2 + 2 * Int16.ofNat i)) 2 ∧
    get16 u.mem.byte (u.reg (formAt r1 (-24) k).1 + off ((formAt r1 (-24) k).2 + 2 * Int16.ofNat i)) =
      limbOf (xform s k) i := by
  have xk : ∀ c : UInt64, c.toNat + 8 ≤ 24 → get64 u.mem.byte (s.reg r1 + c) = get64 s.mem.byte (s.reg r1 + c) :=
    fun c hc => get64_congr fun j hj => by
      have := UInt64.lt_iff_toNat_lt.mp hj
      have q := P.xF (c + j) (by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; simp only [UInt64.reduceToNat] at *; omega)
      rw [← UInt64.add_assoc] at q
      exact M.kept _ q.1 q.2
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
  · have ho : ∀ j, j < 4 → off ((0 : Int16) + 2 * Int16.ofNat j) = 0 + UInt64.ofNat (2 * j) := by decide
    have h := limbs_at (m := u.mem) (A := s.reg r1 + 0) (reads_of_rd M.rd (reads_sub P.xR 0 8 (by decide))) (xk 0 (by decide)) i hi
    refine ⟨.inl rfl, ?_⟩
    show u.mem.reads (u.reg r1 + off ((0 : Int16) + 2 * Int16.ofNat i)) 2 ∧
      get16 u.mem.byte (u.reg r1 + off ((0 : Int16) + 2 * Int16.ofNat i)) = _
    rw [M.g1, ho i hi, ← UInt64.add_assoc]
    rw [UInt64.add_zero] at h ⊢
    exact h
  · have ho : ∀ j, j < 4 → off ((-24 + 8 * Int16.ofNat 0 : Int16) + 2 * Int16.ofNat j) =
        18446744073709551592 + UInt64.ofNat (2 * j) := by decide
    have h := limbs_at (m := u.mem) (reads_of_rd M.rd (frame_reads P.frameR 18446744073709551592 (by decide))) M.form1 i hi
    refine ⟨.inr rfl, ?_⟩
    show u.mem.reads (u.reg fp + off ((-24 + 8 * Int16.ofNat 0 : Int16) + 2 * Int16.ofNat i)) 2 ∧
      get16 u.mem.byte (u.reg fp + off ((-24 + 8 * Int16.ofNat 0 : Int16) + 2 * Int16.ofNat i)) = _
    rw [M.gf, ho i hi, ← UInt64.add_assoc]
    exact h
  · have ho : ∀ j, j < 4 → off ((-24 + 8 * Int16.ofNat 1 : Int16) + 2 * Int16.ofNat j) =
        18446744073709551600 + UInt64.ofNat (2 * j) := by decide
    have h := limbs_at (m := u.mem) (reads_of_rd M.rd (frame_reads P.frameR 18446744073709551600 (by decide))) M.form2 i hi
    refine ⟨.inr rfl, ?_⟩
    show u.mem.reads (u.reg fp + off ((-24 + 8 * Int16.ofNat 1 : Int16) + 2 * Int16.ofNat i)) 2 ∧
      get16 u.mem.byte (u.reg fp + off ((-24 + 8 * Int16.ofNat 1 : Int16) + 2 * Int16.ofNat i)) = _
    rw [M.gf, ho i hi, ← UInt64.add_assoc]
    exact h
  · have ho : ∀ j, j < 4 → off ((-24 + 8 * Int16.ofNat 2 : Int16) + 2 * Int16.ofNat j) =
        18446744073709551608 + UInt64.ofNat (2 * j) := by decide
    have h := limbs_at (m := u.mem) (reads_of_rd M.rd (frame_reads P.frameR 18446744073709551608 (by decide))) M.form3 i hi
    refine ⟨.inr rfl, ?_⟩
    show u.mem.reads (u.reg fp + off ((-24 + 8 * Int16.ofNat 2 : Int16) + 2 * Int16.ofNat i)) 2 ∧
      get16 u.mem.byte (u.reg fp + off ((-24 + 8 * Int16.ofNat 2 : Int16) + 2 * Int16.ofNat i)) = _
    rw [M.gf, ho i hi, ← UInt64.add_assoc]
    exact h
  · have ho : ∀ j, j < 4 → off ((16 : Int16) + 2 * Int16.ofNat j) = 16 + UInt64.ofNat (2 * j) := by decide
    have h := limbs_at (m := u.mem) (reads_of_rd M.rd (reads_sub P.xR 16 8 (by decide))) (xk 16 (by decide)) i hi
    refine ⟨.inl rfl, ?_⟩
    show u.mem.reads (u.reg r1 + off ((16 : Int16) + 2 * Int16.ofNat i)) 2 ∧
      get16 u.mem.byte (u.reg r1 + off ((16 : Int16) + 2 * Int16.ofNat i)) = _
    rw [M.g1, ho i hi, ← UInt64.add_assoc]
    exact h

/-- The slots of the prepared limbs do not meet. -/
theorem out_facts : ∀ m, m < 20 → ∀ j, j < m →
    8 ≤ (UInt64.ofNat (8 * j) - UInt64.ofNat (8 * m)).toNat ∧
    (UInt64.ofNat (8 * j) - UInt64.ofNat (8 * m)).toNat ≤ 18446744073709551608 := by decide

/-- **One of the twenty limbs.** -/
theorem cook_step (fs : List Code) (d : Nat) {s : St} (P : CookPre s) (m : Nat) (hm : m < 20) (u : St) (M : CMid s m u) :
    ∃ n t, Exec fs d (cookAt m) u n t ∧ n ≤ 8 ∧ CMid s (m + 1) t := by
  obtain ⟨hb, hr, hv⟩ := xsrc P M (m / 4) (m % 4) (by omega) (by omega)
  have n8 : (UInt64.ofNat (8 * m)).toNat = 8 * m := by rw [UInt64.toNat_ofNat']; omega
  have off_to : off (Int16.ofNat (32 * (m / 4) + 8 * (m % 4))) = UInt64.ofNat (8 * m) := by
    rw [off_ofNat _ (by omega)]; congr 1; omega
  have hT : ∀ a, InTables a → u.mem.reads a 2 ∧ get16 u.mem.byte a = get16 s.mem.byte a := fun a h =>
    ⟨reads_of_rd M.rd (P.tabR a h), get16_congr fun j hj => M.kept _ (P.tabF a h j hj).1 (P.tabF a h j hj).2⟩
  have hw : u.mem.writes (u.reg r2 + off (Int16.ofNat (32 * (m / 4) + 8 * (m % 4)))) 8 := by
    rw [M.g2, off_to]
    exact writes_of_wr M.wr (writes_sub P.outW _ 8 (by rw [n8]; simp only [UInt64.reduceToNat]; omega))
  obtain ⟨n, t, p, X, B, hm', hc, t1, t2, t3, tf⟩ := cookLimb_exec fs d _ hb _ _ u P.tab hT hr hw
  rw [hv] at hc
  rw [M.g2, off_to] at hm'
  have inOut : ∀ x, x - (s.reg r2 + UInt64.ofNat (8 * m)) < 8 → x - s.reg r2 < 160 := fun x k =>
    slot_in k (by rw [n8]; simp only [UInt64.reduceToNat]; omega)
  have frameFar : ∀ a c : UInt64, a = 18446744073709551592 + c → c.toNat + 8 ≤ 24 → ∀ j, j < 8 →
      ¬ (s.reg fp + a + j - (s.reg r2 + UInt64.ofNat (8 * m)) < 8) := fun a c ha hc j hj k => by
    subst ha
    have := UInt64.lt_iff_toNat_lt.mp hj
    have q := P.frameF (c + j) (by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; simp only [UInt64.reduceToNat] at *; omega)
    have e : s.reg fp - 24 + (c + j) = s.reg fp + (18446744073709551592 + c) + j := by grind
    rw [e] at q
    exact q (inOut _ k)
  refine ⟨n, t, X, B, ?_⟩
  exact {
    rd := by rw [hm']; exact M.rd
    wr := by rw [hm']; exact M.wr
    g1 := t1.trans M.g1
    g2 := t2.trans M.g2
    g3 := t3.trans M.g3
    gf := tf.trans M.gf
    kept := fun x hx hxo => by
      rw [hm']
      exact (put64_apart _ (fun k => hxo (inOut x k))).trans (M.kept x hx hxo)
    form1 := by rw [hm']; exact (get64_put64_far (frameFar _ 0 (by decide) (by decide))).trans M.form1
    form2 := by rw [hm']; exact (get64_put64_far (frameFar _ 8 (by decide) (by decide))).trans M.form2
    form3 := by rw [hm']; exact (get64_put64_far (frameFar _ 16 (by decide) (by decide))).trans M.form3
    done := fun j hj => by
      rw [hm']
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · have e := get64_put64_slot u.mem.byte (s.reg r2) (UInt64.ofNat (8 * m)) (UInt64.ofNat (8 * j)) p (out_facts m hm j h)
        show Cooked s.mem.byte (get64 (put64 u.mem.byte (s.reg r2 + UInt64.ofNat (8 * m)) p) (s.reg r2 + UInt64.ofNat (8 * j))) _
        rw [e]; exact M.done j h
      · show Cooked s.mem.byte (get64 (put64 u.mem.byte (s.reg r2 + UInt64.ofNat (8 * m)) p) (s.reg r2 + UInt64.ofNat (8 * j))) _
        rw [h, get64_put64]; exact hc }

theorem cook_eq : cook = .seq (.ops (forms r1 (-24))) (.all ((List.range 20).map cookAt)) := rfl

/-- **Preparing a factor.** `cook` leaves at `r2` the element at `r1` prepared; it takes at most 181 units, and
changes its frame and the 160 bytes at `r2` only. -/
theorem cook_exec (fs : List Code) (d : Nat) (s : St) (P : CookPre s) :
    ∃ n t, Exec fs d cook s n t ∧ n ≤ 181 ∧
      Prepared t.mem.byte (s.reg r2) (get64 s.mem.byte (s.reg r1)) (get64 s.mem.byte (s.reg r1 + 8))
        (get64 s.mem.byte (s.reg r1 + 16)) ∧
      t.mem.rd = s.mem.rd ∧ t.mem.wr = s.mem.wr ∧
      (∀ x, ¬ (x - (s.reg fp - 24) < 24) → ¬ (x - s.reg r2 < 160) → t.mem.byte x = s.mem.byte x) ∧
      t.reg r1 = s.reg r1 ∧ t.reg r2 = s.reg r2 ∧ t.reg r3 = s.reg r3 ∧ t.reg fp = s.reg fp := by
  have e24 : s.reg fp + 18446744073709551592 = s.reg fp - 24 := by grind
  obtain ⟨S0, m0, q1, q2, q3, qf⟩ := forms_run r1 (.inl rfl) s P.xR (by rw [e24]; exact P.frameW)
  have O0 : Ops (forms r1 (-24)) s _ := Ops.ofSafe S0
  generalize run (forms r1 (-24)) s = s0 at m0 q1 q2 q3 qf O0
  have K : Kept (s.reg fp - 24) 24 s0.mem.byte s.mem.byte := by
    rw [m0]
    exact (((Kept.refl _ _ _).put _ _ (by decide)).put _ _ (by decide)).put _ _ (by decide)
  have M0 : CMid s 0 s0 := {
    rd := by rw [m0]
    wr := by rw [m0]
    g1 := q1
    g2 := q2
    g3 := q3
    gf := qf
    kept := fun x hx _ => K x hx
    form1 := by
      rw [m0]
      exact ((get64_put64_slot _ _ _ _ _ (by decide)).trans (get64_put64_slot _ _ _ _ _ (by decide))).trans (get64_put64 _ _ _)
    form2 := by
      rw [m0]
      exact (get64_put64_slot _ _ _ _ _ (by decide)).trans (get64_put64 _ _ _)
    form3 := by
      rw [m0]
      exact get64_put64 _ _ _
    done := fun j hj => absurd hj (Nat.not_lt_zero _) }
  obtain ⟨n, t, X, B, M⟩ := all_exec (fs := fs) (d := d) 8 ((List.range 20).map cookAt) (CMid s)
    (fun m c hc u hu => by
      obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hc
      have hm : m < 20 := by simpa using hlt
      have hce : c = cookAt m := by rw [← he]; simp
      rw [hce]
      exact cook_step fs d P m hm u hu) s0 M0
  rw [List.length_map, List.length_range] at B M
  have l0 : (forms r1 (-24)).length = 21 := rfl
  rw [cook_eq]
  refine ⟨_, t, .seq (.ops O0) X, by omega, ?_, M.rd, M.wr, M.kept, M.g1, M.g2, M.g3, M.gf⟩
  intro k i hk hi
  have hd := M.done (4 * k + i) (by omega)
  rw [show (4 * k + i) / 4 = k by omega, show (4 * k + i) % 4 = i by omega,
    show 8 * (4 * k + i) = 32 * k + 8 * i by omega] at hd
  refine Cooked.congr hd ?_
  have it := inTables_log (limbOf_lt (xform s k) i)
  exact get16_congr fun j hj => M.kept _ (P.tabF _ it j hj).1 (P.tabF _ it j hj).2

end SolanaLift.Asm.Tower

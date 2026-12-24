-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Steps

/-!
# `SolanaLift.LastProof.StepsLoops` — the contracts of the steps whose functions loop

`stepOk_dot`: `dotExtF` leaves at `d` the sum of the `count` products of the elements at `a + 24 j` and `b + 24 j`.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist

set_option autoImplicit false

/-! ## Words, conditions and loops -/

theorem sext_ofNat {n : Nat} (h : n < 2 ^ 31) : sext32To64 (Int32.ofNat n) = UInt64.ofNat n := by
  unfold sext32To64
  rw [Int32.toInt_ofNat_of_lt h, Int64.ofInt_eq_ofNat, Int64.toUInt64_ofNat']

theorem holds_ne0r (r : Reg) (u : St) : Cond.holds ⟨.ne, r, .imm 0⟩ u = (u.reg r != 0) := by
  simp [Cond.holds, Src.val, evalJcc64, show sext32To64 0 = 0 by decide]

theorem toNat_dec {w : UInt64} (h : 1 ≤ w.toNat) : (w + 0xffffffffffffffff).toNat = w.toNat - 1 := by
  rw [UInt64.toNat_add]
  simp only [UInt64.reduceToNat]
  have := w.toNat_lt
  omega

theorem adr_add (x y : Nat) : adr (x + y) = adr x + adr y := UInt64.ofNat_add x y

theorem adr_step (x k : Nat) : adr (x + 24 * k) + 24 = adr (x + 24 * (k + 1)) := by
  rw [show x + 24 * (k + 1) = x + 24 * k + 24 by omega, adr_add (x + 24 * k) 24]
  rfl

/-- A loop that goes on, read by an invariant: each round from a state where `I` holds ends where `Q` holds if the loop ends there, and
where `I` holds again if it goes round. -/
theorem loop_inv {fs : List Code} {D : Nat} {b : Code} {c : Cond} (I Q : St → Prop)
    (step : ∀ u m v, I u → Exec fs D b u m v → (c.holds v = false → Q v) ∧ (c.holds v = true → I v)) :
    ∀ n u v, Exec fs D (.loop b c) u n v → I u → Q v := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v h hu
    cases h with
    | done hb hc => exact (step _ _ _ hu hb).1 hc
    | again hb hc hl => exact ih _ (by omega) _ _ hl ((step _ _ _ hu hb).2 hc)

/-! ## Bytes -/

theorem sub_lt_iff (w c n : UInt64) (hc : c.toNat + n.toNat ≤ 2 ^ 64) :
    (w - c < n) ↔ (c.toNat ≤ w.toNat ∧ w.toNat < c.toNat + n.toNat) := by
  rw [UInt64.lt_iff_toNat_lt, sub_toNat]
  have := w.toNat_lt
  split <;> omega

theorem zero_shr (y : UInt64) : ((0 : UInt64) >>> y).toUInt8 = 0 := by
  have : (0 : UInt64) >>> y = 0 := UInt64.toNat_inj.mp (by simp)
  rw [this]
  rfl

/-- The bytes after three words are stored at `A`, `A + 8` and `A + 16`, the last two zero. -/
theorem put3_byte (b : Bytes) (A v z : UInt64) :
    put64 (put64 (put64 b A v) (A + 8) 0) (A + 16) 0 z =
      if (z - A).toNat < 8 then (v >>> (8 * (z - A))).toUInt8 else if (z - A).toNat < 24 then 0 else b z := by
  have e8 : z - (A + 8) = z - A - 8 := by grind
  have e16 : z - (A + 16) = z - A - 16 := by grind
  have l8 := sub_lt_iff (z - A) 8 8 (by decide)
  have l16 := sub_lt_iff (z - A) 16 8 (by decide)
  have l0 : z - A < 8 ↔ (z - A).toNat < 8 := UInt64.lt_iff_toNat_lt
  simp only [UInt64.reduceToNat, Nat.reduceAdd] at l8 l16 l0
  simp only [put64, e8, e16, l8, l16, l0, zero_shr]
  repeat' split
  all_goals first | rfl | (exfalso; omega)

theorem one_byte (w : UInt64) (h : w.toNat < 8) : ((1 : UInt64) >>> (8 * w)).toUInt8 = if w.toNat = 0 then 1 else 0 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ w = UInt64.ofNat k := ⟨w.toNat, h, (UInt64.ofNat_toNat ..).symm⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Word `i` of bytes that are `x` at `A` and zero up to `A + 24`. -/
theorem get32_ref (A : UInt64) (x : UInt8) (hx : x = 0 ∨ x = 1) (i : Nat) (hi : i < 6) :
    (get32 (fun z => if (z - A).toNat = 0 then x else 0) (A + cOf i)).toNat = if i = 0 then x.toNat else 0 := by
  have e : ∀ c : UInt64, A + cOf i + c - A = cOf i + c := fun c => by grind
  have e0 : A + cOf i - A = cOf i := by grind
  simp only [get32, e, e0]
  rcases hx with rfl | rfl <;>
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- What three stores of `v` (zero or one), `0`, `0` at `A` leave: the element `v`, canonical, and the bytes outside the 24 as they were. -/
theorem put3_elt (b : Bytes) (A v : UInt64) (hv : v = 0 ∨ v = 1) :
    (∀ z, ¬ (z - A < 24) → put64 (put64 (put64 b A v) (A + 8) 0) (A + 16) 0 z = b z) ∧
    Canon (put64 (put64 (put64 b A v) (A + 8) 0) (A + 16) 0) A ∧
    eltAt (put64 (put64 (put64 b A v) (A + 8) 0) (A + 16) 0) A = ofWords (fun i => if i = 0 then v.toNat else 0) := by
  have inside : ∀ z, (z - A).toNat < 24 → put64 (put64 (put64 b A v) (A + 8) 0) (A + 16) 0 z =
      if (z - A).toNat = 0 then v.toUInt8 else 0 := by
    intro z hz
    rw [put3_byte]
    by_cases h8 : (z - A).toNat < 8
    · rw [ite_eq_left h8]
      rcases hv with rfl | rfl
      · rw [zero_shr]; split <;> rfl
      · rw [one_byte _ h8]; rfl
    · rw [ite_eq_right h8, ite_eq_left hz, ite_eq_right (by omega)]
  have word : ∀ i, i < 6 → wd (put64 (put64 (put64 b A v) (A + 8) 0) (A + 16) 0) A i = if i = 0 then v.toNat else 0 := by
    intro i hi
    unfold wd
    rw [get32_congr (b' := fun z => if (z - A).toNat = 0 then v.toUInt8 else 0) (fun j hj => by
      apply inside
      have e : A + cOf i + j - A = cOf i + j := by grind
      rw [e, UInt64.toNat_add]
      have := cOf_le i
      have := UInt64.lt_iff_toNat_lt.mp hj
      simp only [UInt64.reduceToNat] at this
      omega)]
    rw [get32_ref A v.toUInt8 (by rcases hv with rfl | rfl <;> decide) i hi]
    rcases hv with rfl | rfl <;> rfl
  refine ⟨fun z hz => ?_, fun i hi => ?_, ?_⟩
  · rw [put3_byte, ite_eq_right, ite_eq_right]
    · rw [UInt64.lt_iff_toNat_lt] at hz; simp only [UInt64.reduceToNat] at hz; omega
    · rw [UInt64.lt_iff_toNat_lt] at hz; simp only [UInt64.reduceToNat] at hz; omega
  · rw [word i hi]
    rcases hv with rfl | rfl <;> split <;> decide
  · unfold eltAt
    exact ofWords_congr fun i hi => by rw [word i hi]

theorem ofWords_v0 : ofWords (fun i => if i = 0 then (0 : UInt64).toNat else 0) = CommRingOps.zero := by
  rw [← ofWords_zero]
  exact ofWords_congr fun i _ => by split <;> rfl

theorem ofWords_v1 : ofWords (fun i => if i = 0 then (1 : UInt64).toNat else 0) = CommRingOps.one := by
  rw [← ofWords_one]
  rfl

/-- An element apart from `D`, where the bytes outside `D`'s 24 are kept. -/
theorem elt_kept {b b' : Bytes} {A D : UInt64} (hk : ∀ z, ¬ (z - D < 24) → b' z = b z) (hs : Sep A D) :
    eltAt b' A = eltAt b A ∧ (Canon b A → Canon b' A) :=
  ⟨(eltAt_congr (kept_apart hk hs)).symm, canon_congr (kept_apart hk hs)⟩

theorem sepN_symm {a b : Nat} (h : SepN a b) : SepN b a := Or.symm h

/-! ## `dot` -/

theorem dotExtF_eq : dotExtF fMulAdd = .seq (.ops [mov r6 r2, mov r7 r3, mov r8 r4, mov r9 r1, movi r0 0, st64 r1 0 r0, st64 r1 8 r0,
    st64 r1 16 r0]) (.loop (.seq (.ops [mov r1 r9, mov r2 r6, mov r3 r7]) (.seq (.call fMulAdd) (.ops [addi r6 24, addi r7 24, addi r8 (-1)])))
    ⟨.ne, r8, .imm 0⟩) := rfl

/-- **`dot`**: the sum of the products of the `count` pairs of elements, canonical, at `d`, and no byte changed outside its 24. -/
theorem stepOk_dot (E : Env) {fs : List Code} (F : HasField fs) (hf : fs[fDotExt]? = some (dotExtF fMulAdd)) (d a b count : Nat) :
    StepOk E fs (.dot d a b count) := by
  intro _ D s n t h _ pre
  obtain ⟨c1, c31, hd, hel⟩ := pre
  obtain ⟨s1, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, e1⟩ := exec_ops h1 (fun _ e => by cases e)
  have m1 : s1.mem = s.mem := by rw [e1]; asm []
  have q1 : s1.enter.reg 1 = adr d := by rw [enter_reg _ _ (by decide), e1]; asm []
  have q2 : s1.enter.reg 2 = adr a := by rw [enter_reg _ _ (by decide), e1]; asm []
  have q3 : s1.enter.reg 3 = adr b := by rw [enter_reg _ _ (by decide), e1]; asm []
  have q4 : s1.enter.reg 4 = adr count := by rw [enter_reg _ _ (by decide), e1]; asm [sext_ofNat (n := count) (by omega)]
  have qm : s1.enter.mem = s.mem := by rw [enter_mem, m1]
  clear e1 h1
  obtain ⟨d', body, m, o, rfl, hb, hr, -, rfl⟩ := exec_call h2
  rw [hf] at hb
  cases hb
  obtain ⟨t', rfl⟩ := hr.straight rfl
  have hx : Exec fs d' (dotExtF fMulAdd) s1.enter m t' := hr
  rw [dotExtF_eq] at hx
  obtain ⟨u0, k1, k2, hu0, hl, -⟩ := exec_seq hx
  obtain ⟨-, eu0⟩ := exec_ops hu0 (fun _ e => by cases e)
  have u6 : u0.reg 6 = adr (a + 24 * 0) := by rw [eu0]; asm [q2, Nat.add_zero]
  have u7 : u0.reg 7 = adr (b + 24 * 0) := by rw [eu0]; asm [q3, Nat.add_zero]
  have u8 : u0.reg 8 = adr count := by rw [eu0]; asm [q4]
  have u9 : u0.reg 9 = adr d := by rw [eu0]; asm [q1]
  have um : u0.mem.byte = put64 (put64 (put64 s.mem.byte (adr d) 0) (adr d + 8) 0) (adr d + 16) 0 := by
    rw [eu0]; asm [q1, qm]
  clear eu0 hu0 hx
  let M := s.mem.byte
  let f : Nat → Ext := fun j => CommRingOps.mul (elt M (a + 24 * j)) (elt M (b + 24 * j))
  let I : St → Prop := fun u => ∃ k, k < count ∧ u.reg 9 = adr d ∧ u.reg 6 = adr (a + 24 * k) ∧ u.reg 7 = adr (b + 24 * k) ∧
    (u.reg 8).toNat = count - k ∧ Canon u.mem.byte (adr d) ∧ eltAt u.mem.byte (adr d) = sumTo f k ∧
    ∀ z, ¬ (z - adr d < 24) → u.mem.byte z = M z
  let Q : St → Prop := fun u => Canon u.mem.byte (adr d) ∧ eltAt u.mem.byte (adr d) = sumTo f count ∧
    ∀ z, ¬ (z - adr d < 24) → u.mem.byte z = M z
  have I0 : I u0 := by
    obtain ⟨fr, cz, ez⟩ := put3_elt M (adr d) 0 (.inl rfl)
    refine ⟨0, by omega, u9, u6, u7, by rw [u8, toNat_adr (by omega), Nat.sub_zero], by rw [um]; exact cz, by rw [um, ez, ofWords_v0]; rfl,
      fun z hz => by rw [um]; exact fr z hz⟩
  have step : ∀ u m v, I u → Exec fs d' (.seq (.ops [mov r1 r9, mov r2 r6, mov r3 r7])
      (.seq (.call fMulAdd) (.ops [addi r6 24, addi r7 24, addi r8 (-1)]))) u m v →
      (Cond.holds ⟨.ne, r8, .imm 0⟩ v = false → Q v) ∧ (Cond.holds ⟨.ne, r8, .imm 0⟩ v = true → I v) := by
    intro u m' v ⟨k, hk, r9, r6, r7, r8, cd, ed, fr⟩ hb
    obtain ⟨w, _, _, hw, hb2, -⟩ := exec_seq hb
    obtain ⟨-, ew⟩ := exec_ops hw (fun _ e => by cases e)
    obtain ⟨w', _, _, hc, hw3, -⟩ := exec_seq hb2
    obtain ⟨-, ev⟩ := exec_ops hw3 (fun _ e => by cases e)
    have w1 : w.reg 1 = adr d := by rw [ew]; asm [r9]
    have w2 : w.reg 2 = adr (a + 24 * k) := by rw [ew]; asm [r6]
    have w3 : w.reg 3 = adr (b + 24 * k) := by rw [ew]; asm [r7]
    have wm : w.mem = u.mem := by rw [ew]; asm []
    have w6 : w.reg 6 = u.reg 6 := by rw [ew]; asm []
    have w7 : w.reg 7 = u.reg 7 := by rw [ew]; asm []
    have w8 : w.reg 8 = u.reg 8 := by rw [ew]; asm []
    have w9 : w.reg 9 = u.reg 9 := by rw [ew]; asm []
    clear ew hw
    obtain ⟨oa, ob, ca, cb, sa, sb⟩ := hel k hk
    have sA : Sep (adr (a + 24 * k)) (adr d) := sep_of oa hd (sepN_symm sa)
    have sB : Sep (adr (b + 24 * k)) (adr d) := sep_of ob hd (sepN_symm sb)
    have kA := elt_kept fr sA
    have kB := elt_kept fr sB
    have := call_op F .mulAdd hc (by rw [wm, w2]; exact kA.2 ca) (by rw [wm, w3]; exact kB.2 cb) (fun _ => by rw [wm, w1]; exact cd)
      (.inr (by rw [w1, w2]; exact sA)) (.inr (by rw [w1, w3]; exact sB))
    rw [w1, w2, w3, wm] at this
    obtain ⟨c', v', k', -, -, regs⟩ := this
    have vm : v.mem = w'.mem := by rw [ev]; asm []
    have v6 : v.reg 6 = adr (a + 24 * (k + 1)) := by
      rw [ev]; asm []; rw [regs 6 (by decide), w6, r6, adr_step]
    have v7 : v.reg 7 = adr (b + 24 * (k + 1)) := by
      rw [ev]; asm []; rw [regs 7 (by decide), w7, r7, adr_step]
    have v8 : (v.reg 8).toNat = count - k - 1 := by
      have e : v.reg 8 = u.reg 8 + 0xffffffffffffffff := by rw [ev]; asm []; rw [regs 8 (by decide), w8]
      rw [e, toNat_dec (by omega), r8]
    have v9 : v.reg 9 = adr d := by rw [ev]; asm []; rw [regs 9 (by decide), w9, r9]
    clear ev hw3
    have val : eltAt v.mem.byte (adr d) = sumTo f (k + 1) := by
      rw [vm, v', ed, kA.1, kB.1]; rfl
    have frv : ∀ z, ¬ (z - adr d < 24) → v.mem.byte z = M z := fun z hz => by rw [vm, k' z hz]; exact fr z hz
    rw [holds_ne0r]
    refine ⟨fun hc0 => ?_, fun hc1 => ?_⟩
    · have z : v.reg 8 = 0 := by simpa using hc0
      have : count - k - 1 = 0 := by rw [← v8, z]; rfl
      have hk1 : k + 1 = count := by omega
      refine ⟨by rw [vm]; exact c', by rw [val, hk1], frv⟩
    · have z : v.reg 8 ≠ 0 := by simpa using hc1
      have : count - k - 1 ≠ 0 := fun e => z (UInt64.toNat_inj.mp (by rw [v8, e]; rfl))
      exact ⟨k + 1, by omega, v9, v6, v7, by rw [v8]; omega, by rw [vm]; exact c', val, frv⟩
  obtain ⟨cq, eq, fq⟩ := loop_inv I Q step _ _ _ hl I0
  show canonAt (s1.leave t').mem.byte d ∧ elt (s1.leave t').mem.byte d = sumTo f count ∧ Keeps M (s1.leave t').mem.byte (Within d 24)
  rw [leave_mem]
  exact ⟨cq, eq, fun z _ hz => fq z (by rwa [within_iff d 24 z (by decide)] at hz)⟩

#assert_std_axioms SolanaLift.LastProof.stepOk_dot

end SolanaLift.LastProof

-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Steps

/-!
# `SolanaLift.LastProof.Every` — what every run of a piece of code that goes on ends in

`Every fs c P Q`: every run of `c` in the program `fs` that goes on, from a state where `P` holds, ends in one where `Q` holds. It is
read off the code by its shape (`every_seq`, `every_unless`, `every_loop` with an invariant, `every_call` by the body), so a function's
contract about all its runs is proved without taking its runs apart by hand.

Then the bytes: `Within a n z` regions of the program's addresses, given as numbers, that do not meet (`within_apart`), and what is read
of bytes that are kept (`get64_kept`, `bytesAt_kept`, `elt_kept_of`).
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext

set_option autoImplicit false

/-- Every run of `c` that goes on, from where `P` holds, ends where `Q` holds. -/
def Every (fs : List Code) (c : Code) (P Q : St → Prop) : Prop :=
  ∀ D s n t, Exec fs D c s n t → P s → Q t

section
variable {fs : List Code}

theorem Every.mono {c : Code} {P P' Q Q' : St → Prop} (h : Every fs c P Q) (hp : ∀ s, P' s → P s) (hq : ∀ s, Q s → Q' s) :
    Every fs c P' Q' := fun D s n t x p => hq _ (h D s n t x (hp _ p))

theorem every_ops {is : List Insn} {P Q : St → Prop} (hs : ∀ k, is ≠ [.callSyscall k]) (h : ∀ s, P s → Q (run is s)) :
    Every fs (.ops is) P Q := by
  intro D s n t x p
  obtain ⟨-, rfl⟩ := exec_ops x hs
  exact h s p

theorem every_sha {P Q : St → Prop}
    (h : ∀ s, P s → Q ((s.put (s.reg r3) (sha (hashInput s.mem.byte (s.reg r1) (s.reg r2).toNat))).set r0 0)) :
    Every fs callHash P Q := by
  intro D s n t x p
  obtain ⟨m, hs⟩ := exec_sys x
  rw [sys_sha hs]
  exact h s p

theorem every_seq {a b : Code} {P R Q : St → Prop} (ha : Every fs a P R) (hb : Every fs b R Q) : Every fs (.seq a b) P Q := by
  intro D s n t x p
  obtain ⟨u, n1, n2, h1, h2, -⟩ := exec_seq x
  exact hb D u n2 t h2 (ha D s n1 u h1 p)

theorem every_all_one {c : Code} {P Q : St → Prop} (h : Every fs c P Q) : Every fs (.all [c]) P Q := h

theorem every_all_cons {c c' : Code} {cs : List Code} {P R Q : St → Prop} (ha : Every fs c P R) (hb : Every fs (.all (c' :: cs)) R Q) :
    Every fs (.all (c :: c' :: cs)) P Q := every_seq ha hb

theorem every_unless {c : Cond} {b : Code} {P Q : St → Prop} (h1 : ∀ s, P s → c.holds s = true → Q s)
    (h2 : Every fs b (fun s => P s ∧ c.holds s = false) Q) : Every fs (.unless c b) P Q := by
  intro D s n t x p
  cases x with
  | skip e => exact h1 s p e
  | enter e r => exact h2 D s _ t r ⟨p, e⟩

/-- A check that goes on held, and changed nothing. -/
theorem every_require {c : Cond} {P Q : St → Prop} (hr : ∀ s, P s → ¬ s.mem.reads rejectAt 8) (h : ∀ s, P s → c.holds s = true → Q s) :
    Every fs (require c) P Q := by
  intro D s n t x p
  obtain ⟨e, he⟩ := require_inv x (hr s p)
  rw [he]
  exact h s p e

/-- **A loop**: its body takes the invariant `I` to `J`; where it goes again `J` is `I`, and where it stops `J` is `Q`. -/
theorem every_loop {b : Code} {c : Cond} {I J Q : St → Prop} (hb : Every fs b I J) (hc : ∀ s, J s → c.holds s = true → I s)
    (hd : ∀ s, J s → c.holds s = false → Q s) : Every fs (.loop b c) I Q := by
  intro D s n t x
  have x' : Runs fs D (.loop b c) s n (.on t) := x
  clear x
  generalize hL : Code.loop b c = L at x'
  generalize ho : Out.on t = o at x'
  induction x' with
  | done r e =>
    cases hL
    cases ho
    intro p
    exact hd _ (hb _ _ _ _ r p) e
  | again r e _ _ ih =>
    cases hL
    intro p
    exact ih rfl ho (hc _ (hb _ _ _ _ r p) e)
  | loopRet => cases ho
  | ops => cases hL
  | seq => cases hL
  | seqRet => cases hL
  | skip => cases hL
  | enter => cases hL
  | call => cases hL
  | sys => cases hL
  | left => cases hL
  | right => cases hL
  | rightRet => cases hL
  | ret => cases hL
  | out => cases hL
  | pass => cases hL

/-- **A call** of a function whose body has no return of its own: what its body does, from the state it is entered in, as the caller sees it. -/
theorem every_call {f : Nat} {b : Code} {P Q : St → Prop} (hf : fs[f]? = some b) (hs : b.straight = true)
    (h : ∀ s, P s → ∀ D n v, Exec fs D b s.enter n v → Q (s.leave v)) : Every fs (.call f) P Q := by
  intro D s n t x p
  obtain ⟨d, b', m, o, -, hf', r, -, rfl⟩ := exec_call x
  rw [hf] at hf'
  cases hf'
  obtain ⟨v, rfl⟩ := r.straight hs
  exact h s p d m v r

/-- One state, named. -/
theorem every_intro {c : Code} {P Q : St → Prop} (h : ∀ s0, P s0 → Every fs c (fun s => s = s0) Q) : Every fs c P Q :=
  fun D s n t x p => h s p D s n t x rfl

end

/-! ## Words as numbers -/

theorem adr_toNat {a : Nat} (h : a < 2 ^ 64) : (adr a).toNat = a := toNat_adr h

theorem adr_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : adr a = adr b) : a = b := by
  have := congrArg UInt64.toNat h
  rwa [adr_toNat ha, adr_toNat hb] at this

theorem adr_pred {a : Nat} (h : 1 ≤ a) (h' : a < 2 ^ 64) : adr a + 0xffffffffffffffff = adr (a - 1) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, adr_toNat h', adr_toNat (by omega)]
  simp only [UInt64.reduceToNat]
  omega

theorem adr_shr1 {a : Nat} (h : a < 2 ^ 64) : adr a >>> 1 = adr (a / 2) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, adr_toNat h, adr_toNat (by omega)]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem adr_and_one {a : Nat} (h : a < 2 ^ 64) : adr a &&& 1 = adr (a % 2) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, adr_toNat h, adr_toNat (by omega)]
  simp only [UInt64.reduceToNat]
  exact Nat.and_one_is_mod a

theorem adr_eq0 {a : Nat} (h : a < 2 ^ 64) : (adr a = 0) ↔ a = 0 := by
  constructor
  · intro e; have := congrArg UInt64.toNat e; rwa [adr_toNat h] at this
  · intro e; rw [e]; rfl

theorem holds_ne_zero (q : Reg) (s : St) : Cond.holds ⟨.ne, q, .imm 0⟩ s = (s.reg q != 0) := by
  simp [Cond.holds, Src.val, evalJcc64, show sext32To64 0 = 0 by decide]

theorem holds_eq_zero (q : Reg) (s : St) : Cond.holds ⟨.eq, q, .imm 0⟩ s = (s.reg q == 0) := by
  simp [Cond.holds, Src.val, evalJcc64, show sext32To64 0 = 0 by decide]

/-! ## Regions -/

theorem within_apart {a n b m : Nat} {z : UInt64} (hab : a + n ≤ b ∨ b + m ≤ a) (ha : a + n ≤ 2 ^ 64) (hb : b + m ≤ 2 ^ 64)
    (h : Within a n z) : ¬ Within b m z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro h'; unfold Within at h'; omega
  have hn : 0 < n := by unfold Within at h; omega
  unfold Within at *
  rw [sub_toNat, adr_toNat (by omega)] at h ⊢
  have := z.toNat_lt
  split at h <;> split <;> omega

theorem within_in {a n b m : Nat} {z : UInt64} (hab : b ≤ a ∧ a + n ≤ b + m) (hb : b + m ≤ 2 ^ 64) (h : Within a n z) : Within b m z := by
  unfold Within at *
  rw [sub_toNat, adr_toNat (by omega)] at h ⊢
  have := z.toNat_lt
  split at h <;> split <;> omega

/-- Byte `j` of the region at `a`. -/
theorem within_at {a n j : Nat} (hj : j < n) (ha : a + n ≤ 2 ^ 64) : Within a n (adr a + UInt64.ofNat j) := by
  unfold Within
  rw [show adr a + UInt64.ofNat j - adr a = UInt64.ofNat j by grind, UInt64.toNat_ofNat']
  omega

theorem within_stack {a n : Nat} {z : UInt64} (h : Within a n z) (ha : 0x300000000 ≤ a ∨ a + n ≤ 0x200000000) (hb : a + n ≤ 2 ^ 64) :
    ¬ InStack z := by
  unfold Within at h
  unfold InStack
  rw [sub_toNat, adr_toNat (by omega)] at h
  have := z.toNat_lt
  split at h <;> omega

/-- Bytes of a region read as before where they were kept. -/
theorem bytesAt_kept {M M' : Bytes} {a n : Nat} (h : ∀ z, Within a n z → M' z = M z) (ha : a + n ≤ 2 ^ 64) :
    bytesAt M' (adr a) n = bytesAt M (adr a) n :=
  bytesAt_congr fun j hj => h _ (within_at hj ha)

theorem get64_kept {M M' : Bytes} {a : Nat} (h : ∀ z, Within a 8 z → M' z = M z) (ha : a + 8 ≤ 2 ^ 64) :
    get64 M' (adr a) = get64 M (adr a) := by
  refine get64_congr fun i hi => ?_
  have := within_at (a := a) (n := 8) (j := i.toNat) (UInt64.lt_iff_toNat_lt.mp hi) ha
  rw [UInt64.ofNat_toNat] at this
  exact h _ this

theorem cof_toNat (i : Nat) (hi : i < 6) : (cOf i).toNat = 4 * i := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem elt_bytes_kept {M M' : Bytes} {a : Nat} (h : ∀ z, Within a 24 z → M' z = M z) (ha : a + 24 ≤ 2 ^ 64) :
    ∀ i, i < 6 → ∀ j, j < 4 → M (adr a + cOf i + j) = M' (adr a + cOf i + j) := by
  intro i hi j hj
  refine (h _ ?_).symm
  have := within_at (a := a) (n := 24) (j := 4 * i + j.toNat) (by have := UInt64.lt_iff_toNat_lt.mp hj; simp at this; omega) ha
  rwa [show adr a + UInt64.ofNat (4 * i + j.toNat) = adr a + cOf i + j by
    rw [UInt64.add_assoc]; congr 1
    apply UInt64.toNat_inj.mp
    have := UInt64.lt_iff_toNat_lt.mp hj
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', cof_toNat i hi] <;> simp at this ⊢ <;> omega] at this

theorem elt_kept_of {M M' : Bytes} {a : Nat} (h : ∀ z, Within a 24 z → M' z = M z) (ha : a + 24 ≤ 2 ^ 64) : elt M' a = elt M a :=
  (eltAt_congr (elt_bytes_kept h ha)).symm

theorem canon_kept {M M' : Bytes} {a : Nat} (h : ∀ z, Within a 24 z → M' z = M z) (ha : a + 24 ≤ 2 ^ 64) (c : canonAt M a) :
    canonAt M' a := canon_congr (elt_bytes_kept h ha) c

/-- What a state's bytes are, given which it keeps. -/
theorem kept_of {M M' : Bytes} {X : UInt64 → Prop} (k : Keeps M M' X) {a n : Nat} (ha : 0x300000000 ≤ a ∨ a + n ≤ 0x200000000)
    (hb : a + n ≤ 2 ^ 64) (hx : ∀ z, Within a n z → ¬ X z) : ∀ z, Within a n z → M' z = M z :=
  fun z hz => k z (within_stack hz ha hb) (hx z hz)

#assert_std_axioms every_loop every_call every_require within_apart bytesAt_kept get64_kept elt_kept_of

end SolanaLift.LastProof

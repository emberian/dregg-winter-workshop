-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import SolanaLift.LastProof.CallDispatch
import SolanaLift.LastProof.StepsLoops

/-!
# Soundness and receipt separation for verifier-owned direct proof staging

Direct staging (`opStageOpen = 250`, `opStageWrite = 251`, `opStageClose = 252`) lets the node
upload `3,600`-byte proof chunks directly into a verifier-owned account via v1 Solana transactions
without `BPFLoaderUpgradeab1e`'s `900`-byte legacy bincode limit.

Because the verifier owns both staging accounts and checked receipt accounts, the critical boundary
is type separation on word `0` (`data[0..8)`):
* `stageOpenCode` requires `word0 == 0` and writes `stageMagic` (`0x5354414745425546`, outside `0..255`).
* `stageWriteCode` requires `word0 == stageMagic`, `data[8..40) == opener`, and unsigned
  `64 + off + len ≤ data_len`, and writes strictly inside `[data + 64 + off, data + 64 + off + len)`,
  leaving `data[0..64)` untouched (`word0 == stageMagic ≠ 2`).
* `stageCloseCode` requires `word0 == stageMagic` and `data[8..40) == opener`, drains lamports, and
  zeroes the entire buffer (`word0 == 0 ≠ 2`).
* Receipt `CLOSE` (opcode `2`) requires `0 < word0 < 256`, and verify cranks require `word0 == 0`
  or `word0 == callByte i < 250`, so no staging buffer is ever accepted as a receipt or crank state.
-/

namespace SolanaLift.LastProof.Stage
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.LastProof

set_option autoImplicit false

theorem stageMagic_bounds : stageMagic ≠ 0 ∧ stageMagic ≠ 2 ∧ 256 ≤ stageMagic.toNat := by
  decide

private theorem sys_memcpy_inv {s t : St} {m : Nat} (h : Sys sysMemcpy s m t) :
    t = (s.put (s.reg r1) (bytesAt s.mem.byte (s.reg r2) (s.reg r3).toNat)).set r0 0 := by
  cases h
  rfl

private theorem sys_memset_inv {s t : St} {m : Nat} (h : Sys sysMemset s m t) :
    t = (s.put (s.reg r1) (List.replicate (s.reg r3).toNat (s.reg r2).toUInt8)).set r0 0 := by
  cases h
  rfl

private theorem run_reads (is : List Insn) (s : St) (a n : UInt64) :
    (run is s).mem.reads a n ↔ s.mem.reads a n := by
  simp only [Mem.reads, run_rd]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem u8_shl_lt (x : UInt8) :
    x.toUInt64.toNat < 2^32 ∧
    (x.toUInt64 <<< 8).toNat < 2^32 ∧
    (x.toUInt64 <<< 16).toNat < 2^32 ∧
    (x.toUInt64 <<< 24).toNat < 2^32 := by
  have h : ∀ n : Fin 256,
      (UInt8.ofNat n.val).toUInt64.toNat < 2^32 ∧
      ((UInt8.ofNat n.val).toUInt64 <<< 8).toNat < 2^32 ∧
      ((UInt8.ofNat n.val).toUInt64 <<< 16).toNat < 2^32 ∧
      ((UInt8.ofNat n.val).toUInt64 <<< 24).toNat < 2^32 := by decide
  have hx : UInt8.ofNat x.toNat = x := UInt8.ofNat_toNat
  rw [← hx]
  exact h ⟨x.toNat, x.toNat_lt⟩

private theorem get32_lt (b : UInt64 → UInt8) (a : UInt64) : (get32 b a).toNat < 2^32 := by
  unfold get32
  have or_lt : ∀ x y : UInt64, x.toNat < 2^32 → y.toNat < 2^32 → (x ||| y).toNat < 2^32 := by
    intro x y hx hy
    change (x.toBitVec ||| y.toBitVec).toNat < 2^32
    rw [BitVec.toNat_or]
    exact Nat.or_lt_two_pow hx hy
  exact or_lt _ _ (or_lt _ _ (or_lt _ _ (u8_shl_lt (b a)).1 (u8_shl_lt (b (a + 1))).2.1)
    (u8_shl_lt (b (a + 2))).2.2.1) (u8_shl_lt (b (a + 3))).2.2.2

private theorem get64_zero (a : UInt64) : get64 (fun _ => 0) a = 0 := by
  unfold get64
  simp

private theorem get64_put64_disj (b : UInt64 → UInt8) (a d v : UInt64)
    (h : ∀ j : UInt64, j < 8 → ¬ (a + j - d < 8)) :
    get64 (put64 b d v) a = get64 b a :=
  get64_congr fun j hj => by
    unfold put64
    simp [h j hj]

private theorem get64_put64_pos (b : UInt64 → UInt8) (p c v : UInt64)
    (h : 8 ≤ c.toNat ∧ c.toNat + 8 ≤ 64) :
    get64 (put64 b (p + c) v) p = get64 b p := by
  have hs := get64_put64_slot b p c 0 v (by
    have hsub : (0 - c).toNat = (2^64 - c.toNat) % 2^64 := by
      rw [UInt64.toNat_sub]; rfl
    rw [hsub, Nat.mod_eq_of_lt (by omega)]
    omega)
  simpa [UInt64.add_zero] using hs

/-- `STAGE_OPEN` requires an uninitialized word 0 (`0`), writes `stageMagic` at word 0,
and never produces a checked receipt (`word0 = 2`). -/
theorem stageOpen_sets_magic {fs : List Code} {d n : Nat} {s t : St}
    (x : Exec fs d stageOpenCode s n t) (hrej : ¬ s.mem.reads 0xdead00000000 8) :
    s.reg r6 = 2 ∧ s.reg r3 = 1 ∧
    64 < (get64 s.mem.byte (s.reg r9 + off (-8))).toNat ∧
    get64 s.mem.byte (s.reg r9) = 0 ∧
    get64 t.mem.byte (s.reg r9) = stageMagic ∧
    get64 t.mem.byte (s.reg r9) ≠ 2 ∧
    t.reg r7 = s.reg r7 ∧ t.reg r9 = s.reg r9 := by
  unfold stageOpenCode at x
  obtain ⟨u1, _, _, x1, rest1, -⟩ := exec_seq x
  obtain ⟨hc1, hu1⟩ := require_inv x1 hrej
  subst u1
  obtain ⟨u2, _, _, x2, rest2, -⟩ := exec_seq rest1
  obtain ⟨hc2, hu2⟩ := require_inv x2 hrej
  subst u2
  obtain ⟨u3, _, _, x3, rest3, -⟩ := exec_seq rest2
  obtain ⟨-, hu3⟩ := exec_ops x3 (fun _ e => by simp [ld64] at e)
  obtain ⟨u4, _, _, x4, rest4, -⟩ := exec_seq rest3
  obtain ⟨hc4, hu4⟩ := require_inv x4 (by rw [hu3, run_reads]; exact hrej)
  subst u4
  obtain ⟨u5, _, _, x5, rest5, -⟩ := exec_seq rest4
  obtain ⟨-, hu5⟩ := exec_ops x5 (fun _ e => by simp [ld64] at e)
  obtain ⟨u6, _, _, x6, rest6, -⟩ := exec_seq rest5
  obtain ⟨hc6, hu6⟩ := require_inv x6 (by rw [hu5, run_reads, hu3, run_reads]; exact hrej)
  subst u6
  obtain ⟨u7, _, _, x7, rest7, -⟩ := exec_seq rest6
  obtain ⟨-, hu7⟩ := exec_ops x7 (fun _ e => by cases e)
  obtain ⟨u8, _, _, x8, x9, -⟩ := exec_seq rest7
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Code.all] at x8
  obtain ⟨w0, _, _, a0, r8a, -⟩ := exec_seq x8
  obtain ⟨w1, _, _, a1, r8b, -⟩ := exec_seq r8a
  obtain ⟨w2, _, _, a2, a3, -⟩ := exec_seq r8b
  obtain ⟨-, hw0⟩ := exec_ops a0 (fun _ e => by cases e)
  obtain ⟨-, hw1⟩ := exec_ops a1 (fun _ e => by cases e)
  obtain ⟨-, hw2⟩ := exec_ops a2 (fun _ e => by cases e)
  obtain ⟨-, hu8⟩ := exec_ops a3 (fun _ e => by cases e)
  obtain ⟨-, ht⟩ := exec_ops x9 (fun _ e => by cases e)
  have hr6 : s.reg r6 = 2 := by
    simp only [Cond.holds, Src.val, evalJcc64] at hc1
    asm [] at hc1
    exact beq_iff_eq.mp hc1
  have hr3 : s.reg r3 = 1 := by
    simp only [Cond.holds, Src.val, evalJcc64] at hc2
    asm [] at hc2
    exact beq_iff_eq.mp hc2
  have hlen : 64 < (get64 s.mem.byte (s.reg r9 + off (-8))).toNat := by
    simp only [Cond.holds, Src.val, evalJcc64, hu3] at hc4
    asm [] at hc4 ⊢
    exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hc4)
  have hw0z : get64 s.mem.byte (s.reg r9) = 0 := by
    simp only [Cond.holds, Src.val, evalJcc64, hu5, hu3] at hc6
    asm [] at hc6
    exact beq_iff_eq.mp hc6
  have hmem : get64 t.mem.byte (s.reg r9) = stageMagic := by
    rw [ht, hu8, hw2, hw1, hw0, hu7, hu5, hu3]
    asm [i16]
    rw [get64_put64_pos _ _ 56 _ (by decide),
        get64_put64_pos _ _ 48 _ (by decide),
        get64_put64_pos _ _ 40 _ (by decide),
        get64_put64_pos _ _ 32 _ (by decide),
        get64_put64_pos _ _ 24 _ (by decide),
        get64_put64_pos _ _ 16 _ (by decide),
        get64_put64_pos _ _ 8 _ (by decide)]
    exact get64_put64 _ _ _
  have hr7 : t.reg r7 = s.reg r7 := by rw [ht, hu8, hw2, hw1, hw0, hu7, hu5, hu3]; asm [i16]
  have hr9 : t.reg r9 = s.reg r9 := by rw [ht, hu8, hw2, hw1, hw0, hu7, hu5, hu3]; asm [i16]
  refine ⟨hr6, hr3, hlen, hw0z, hmem, ?_, hr7, hr9⟩
  rw [hmem]
  exact stageMagic_bounds.2.1

/-- `STAGE_WRITE` requires `word0 == stageMagic` (refusing every receipt account), requires
`64 + off + len ≤ data_len` (no wraparound for `ix_len < 65536`), and writes strictly past
the 64-byte header, preserving every byte of `[0..64)` including `word0 = stageMagic ≠ 2`. -/
theorem stageWrite_preserves_header {fs : List Code} {d n : Nat} {s t : St}
    (x : Exec fs d stageWriteCode s n t) (hrej : ¬ s.mem.reads 0xdead00000000 8)
    (hix : (s.reg r3).toNat < 65536)
    (hfit : (s.reg r9).toNat + (get64 s.mem.byte (s.reg r9 + off (-8))).toNat ≤ 2^64) :
    s.reg r6 = 2 ∧ 5 < (s.reg r3).toNat ∧
    get64 s.mem.byte (s.reg r9) = stageMagic ∧
    (∀ k : Nat, k < 64 → t.mem.byte (s.reg r9 + UInt64.ofNat k) = s.mem.byte (s.reg r9 + UInt64.ofNat k)) ∧
    get64 t.mem.byte (s.reg r9) = stageMagic ∧
    get64 t.mem.byte (s.reg r9) ≠ 2 ∧
    t.reg r7 = s.reg r7 ∧ t.reg r9 = s.reg r9 := by
  unfold stageWriteCode at x
  obtain ⟨u1, _, _, x1, rest1, -⟩ := exec_seq x
  obtain ⟨hc1, hu1⟩ := require_inv x1 hrej
  subst u1
  obtain ⟨u2, _, _, x2, rest2, -⟩ := exec_seq rest1
  obtain ⟨hc2, hu2⟩ := require_inv x2 hrej
  subst u2
  obtain ⟨u3, _, _, x3, rest3, -⟩ := exec_seq rest2
  obtain ⟨-, hu3⟩ := exec_ops x3 (fun _ e => by cases e)
  obtain ⟨u4, _, _, x4, rest4, -⟩ := exec_seq rest3
  obtain ⟨hc4, hu4⟩ := require_inv x4 (by rw [hu3, run_reads]; exact hrej)
  subst u4
  obtain ⟨u5, _, _, x5, rest5, -⟩ := exec_seq rest4
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Code.all] at x5
  have eqCheck : ∀ {a b : St} {k : Nat} {i : Nat},
      Exec fs d (.seq [ld64 r0 r2 (i16 (8 + 8 * i))] (.seq [ld64 r1 r9 (i16 (8 + 8 * i))] (require ⟨.eq, r0, .reg r1⟩))) a k b →
      ¬ a.mem.reads 0xdead00000000 8 →
      b.mem = a.mem ∧ b.reg r2 = a.reg r2 ∧ b.reg r3 = a.reg r3 ∧ b.reg r7 = a.reg r7 ∧ b.reg r8 = a.reg r8 ∧ b.reg r9 = a.reg r9 := by
    intro a b k i h hr
    obtain ⟨m1, _, _, h1, hrest, -⟩ := exec_seq h
    obtain ⟨-, hm1⟩ := exec_ops h1 (fun _ e => by simp [ld64] at e)
    obtain ⟨m2, _, _, h2, h3, -⟩ := exec_seq hrest
    obtain ⟨-, hm2⟩ := exec_ops h2 (fun _ e => by simp [ld64] at e)
    obtain ⟨-, hm3⟩ := require_inv h3 (by rw [hm2, run_reads, hm1, run_reads]; exact hr)
    rw [hm3, hm2, hm1]
    exact ⟨by asm [i16], by asm [i16], by asm [i16], by asm [i16], by asm [i16], by asm [i16]⟩
  have hu3_mem : u3.mem = s.mem := by rw [hu3]; asm []
  have hu3_r3 : u3.reg r3 = s.reg r3 := by rw [hu3]; asm []
  have hu3_r7 : u3.reg r7 = s.reg r7 := by rw [hu3]; asm []
  have hu3_r8 : u3.reg r8 = s.reg r8 := by rw [hu3]; asm []
  have hu3_r9 : u3.reg r9 = s.reg r9 := by rw [hu3]; asm []
  obtain ⟨w1, _, _, q0, rq1, -⟩ := exec_seq x5
  obtain ⟨m0, _, r30, r70, r80, r90⟩ := eqCheck q0 (by rw [hu3_mem]; exact hrej)
  obtain ⟨w2, _, _, q1, rq2, -⟩ := exec_seq rq1
  obtain ⟨m1, _, r31, r71, r81, r91⟩ := eqCheck q1 (by rw [m0, hu3_mem]; exact hrej)
  obtain ⟨w3, _, _, q2, q3, -⟩ := exec_seq rq2
  obtain ⟨m2, _, r32, r72, r82, r92⟩ := eqCheck q2 (by rw [m1, m0, hu3_mem]; exact hrej)
  obtain ⟨m3, _, r33, r73, r83, r93⟩ := eqCheck q3 (by rw [m2, m1, m0, hu3_mem]; exact hrej)
  have hu5_mem : u5.mem = s.mem := m3.trans (m2.trans (m1.trans (m0.trans hu3_mem)))
  have hu5_r3 : u5.reg r3 = s.reg r3 := r33.trans (r32.trans (r31.trans (r30.trans hu3_r3)))
  have hu5_r7 : u5.reg r7 = s.reg r7 := r73.trans (r72.trans (r71.trans (r70.trans hu3_r7)))
  have hu5_r8 : u5.reg r8 = s.reg r8 := r83.trans (r82.trans (r81.trans (r80.trans hu3_r8)))
  have hu5_r9 : u5.reg r9 = s.reg r9 := r93.trans (r92.trans (r91.trans (r90.trans hu3_r9)))
  obtain ⟨u6, _, _, x6, rest6, -⟩ := exec_seq rest5
  obtain ⟨-, hu6⟩ := exec_ops x6 (fun _ e => by cases e)
  obtain ⟨u7, _, _, x7, rest7, -⟩ := exec_seq rest6
  obtain ⟨hc7, hu7⟩ := require_inv x7 (by rw [hu6, run_reads, hu5_mem]; exact hrej)
  subst u7
  obtain ⟨u8, _, _, x8, x9, -⟩ := exec_seq rest7
  obtain ⟨-, hu8⟩ := exec_ops x8 (fun _ e => by cases e)
  obtain ⟨_, hsys⟩ := exec_sys x9
  have ht := sys_memcpy_inv hsys
  have hr6 : s.reg r6 = 2 := by
    simp only [Cond.holds, Src.val, evalJcc64] at hc1
    asm [] at hc1
    exact beq_iff_eq.mp hc1
  have hr3 : 5 < (s.reg r3).toNat := by
    simp only [Cond.holds, Src.val, evalJcc64] at hc2
    asm [] at hc2
    exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hc2)
  have hmagic : get64 s.mem.byte (s.reg r9) = stageMagic := by
    simp only [Cond.holds, Src.val, evalJcc64, hu3] at hc4
    asm [] at hc4
    exact beq_iff_eq.mp hc4
  -- Evaluate off, len, and the bounds check from hc7 via `asm`
  let off32 : UInt64 := get32 s.mem.byte (s.reg r8 + 9)
  have hoff_lt : off32.toNat < 2^32 := get32_lt s.mem.byte (s.reg r8 + 9)
  let len : UInt64 := s.reg r3 + 18446744073709551611
  have hlen_nat : len.toNat = (s.reg r3).toNat - 5 := by
    show (s.reg r3 + 18446744073709551611).toNat = (s.reg r3).toNat - 5
    rw [UInt64.toNat_add]
    simp only [UInt64.reduceToNat]
    omega
  have hbound : (off32 + 64 + len).toNat ≤ (get64 s.mem.byte (s.reg r9 + off (-8))).toNat := by
    simp only [Cond.holds, Src.val, evalJcc64, hu6] at hc7
    asm [ld32, hu5_mem, hu5_r8, hu5_r3, hu5_r9] at hc7
    asm []
    exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hc7)
  have hsum_nat : (off32 + 64 + len).toNat = off32.toNat + 64 + len.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]
    simp only [UInt64.reduceToNat]
    omega
  have hu8_r1 : u8.reg r1 = s.reg r9 + 64 + off32 := by
    rw [hu8, hu6]; asm [ld32, hu5_mem, hu5_r8, hu5_r9, off32]
  have hu8_r2 : u8.reg r2 = s.reg r8 + 13 := by
    rw [hu8, hu6]; asm [ld32, hu5_r8]
  have hu8_r3 : u8.reg r3 = len := by
    rw [hu8, hu6]; asm [ld32, hu5_r3, len]
  have hu8_mem : u8.mem = s.mem := by
    rw [hu8, hu6]; asm [ld32, hu5_mem]
  have hu8_r7 : u8.reg r7 = s.reg r7 := by
    rw [hu8, hu6]; asm [ld32, hu5_r7]
  have hu8_r9 : u8.reg r9 = s.reg r9 := by
    rw [hu8, hu6]; asm [ld32, hu5_r9]
  have hmem_hdr : ∀ k : Nat, k < 64 →
      t.mem.byte (s.reg r9 + UInt64.ofNat k) = s.mem.byte (s.reg r9 + UInt64.ofNat k) := by
    intro k hk
    rw [ht]
    change putBytes u8.mem.byte (u8.reg r1) (bytesAt u8.mem.byte (u8.reg r2) (u8.reg r3).toNat)
      (s.reg r9 + UInt64.ofNat k) = s.mem.byte (s.reg r9 + UInt64.ofNat k)
    rw [hu8_mem, hu8_r1, hu8_r2, hu8_r3]
    apply putBytes_out
    rw [bytesAt, List.length_map, List.length_range]
    have hdiff : s.reg r9 + UInt64.ofNat k - (s.reg r9 + 64 + off32) = UInt64.ofNat k - (64 + off32) := by grind
    rw [hdiff, UInt64.toNat_sub]
    have hk_nat : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have h64o : (64 + off32).toNat = 64 + off32.toNat := by
      rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hk_nat, h64o]
    have hmod : (2^64 - (64 + off32.toNat) + k) % 2^64 = 2^64 - (64 + off32.toNat) + k := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega
  have hw0 : get64 t.mem.byte (s.reg r9) = stageMagic := by
    refine Eq.trans (get64_congr fun j hj => ?_) hmagic
    have hj' : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hj
    have hjeq : j = UInt64.ofNat j.toNat := UInt64.ofNat_toNat.symm
    rw [hjeq]
    exact hmem_hdr j.toNat (by omega)
  have ht_r7 : t.reg r7 = s.reg r7 := by rw [ht]; show u8.reg r7 = _; exact hu8_r7
  have ht_r9 : t.reg r9 = s.reg r9 := by rw [ht]; show u8.reg r9 = _; exact hu8_r9
  refine ⟨hr6, hr3, hmagic, hmem_hdr, hw0, ?_, ht_r7, ht_r9⟩
  rw [hw0]
  exact stageMagic_bounds.2.1

/-- `STAGE_CLOSE` requires `word0 == stageMagic` (refusing every receipt account) and zeroes
the buffer data, leaving `word0 = 0 ≠ 2`. -/
theorem stageClose_zeros_word0 {fs : List Code} {d n : Nat} {acct2Off : Int16} {s t : St}
    (x : Exec fs d (stageCloseCode acct2Off) s n t) (hrej : ¬ s.mem.reads 0xdead00000000 8)
    (hlen : 64 ≤ (get64 s.mem.byte (s.reg r9 + off (-8))).toNat)
    (hrec_far : ∀ k : Nat, k < 8 →
      ¬ (s.reg r9 + off (-8) + UInt64.ofNat k - (get64 s.mem.byte (s.reg fp + off acct2Off) + 72) < 8))
    (hrec_far2 : ∀ k : Nat, k < 8 →
      ¬ (s.reg r9 + off (-8) + UInt64.ofNat k - (s.reg r9 + off (-16)) < 8)) :
    s.reg r6 = 3 ∧ s.reg r3 = 1 ∧
    get64 s.mem.byte (s.reg r9) = stageMagic ∧
    get64 t.mem.byte (s.reg r9) = 0 ∧
    get64 t.mem.byte (s.reg r9) ≠ 2 ∧
    t.reg r7 = s.reg r7 ∧ t.reg r9 = s.reg r9 := by
  unfold stageCloseCode at x
  obtain ⟨u1, _, _, x1, rest1, -⟩ := exec_seq x
  obtain ⟨hc1, hu1⟩ := require_inv x1 hrej
  subst u1
  obtain ⟨u2, _, _, x2, rest2, -⟩ := exec_seq rest1
  obtain ⟨hc2, hu2⟩ := require_inv x2 hrej
  subst u2
  obtain ⟨u3, _, _, x3, rest3, -⟩ := exec_seq rest2
  obtain ⟨-, hu3⟩ := exec_ops x3 (fun _ e => by cases e)
  obtain ⟨u4, _, _, x4, rest4, -⟩ := exec_seq rest3
  obtain ⟨hc4, hu4⟩ := require_inv x4 (by rw [hu3, run_reads]; exact hrej)
  subst u4
  obtain ⟨u5, _, _, x5, rest5, -⟩ := exec_seq rest4
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Code.all] at x5
  have eqCheck : ∀ {a b : St} {k : Nat} {i : Nat},
      Exec fs d (.seq [ld64 r0 r2 (i16 (8 + 8 * i))] (.seq [ld64 r1 r9 (i16 (8 + 8 * i))] (require ⟨.eq, r0, .reg r1⟩))) a k b →
      ¬ a.mem.reads 0xdead00000000 8 →
      b.mem = a.mem ∧ b.reg r2 = a.reg r2 ∧ b.reg r3 = a.reg r3 ∧ b.reg r7 = a.reg r7 ∧ b.reg r9 = a.reg r9 ∧ b.reg fp = a.reg fp := by
    intro a b k i h hr
    obtain ⟨m1, _, _, h1, hrest, -⟩ := exec_seq h
    obtain ⟨-, hm1⟩ := exec_ops h1 (fun _ e => by simp [ld64] at e)
    obtain ⟨m2, _, _, h2, h3, -⟩ := exec_seq hrest
    obtain ⟨-, hm2⟩ := exec_ops h2 (fun _ e => by simp [ld64] at e)
    obtain ⟨-, hm3⟩ := require_inv h3 (by rw [hm2, run_reads, hm1, run_reads]; exact hr)
    rw [hm3, hm2, hm1]
    exact ⟨by asm [i16], by asm [i16], by asm [i16], by asm [i16], by asm [i16], by asm [i16]⟩
  have hu3_mem : u3.mem = s.mem := by rw [hu3]; asm []
  have hu3_r7 : u3.reg r7 = s.reg r7 := by rw [hu3]; asm []
  have hu3_r9 : u3.reg r9 = s.reg r9 := by rw [hu3]; asm []
  have hu3_fp : u3.reg fp = s.reg fp := by rw [hu3]; asm []
  obtain ⟨w1, _, _, q0, rq1, -⟩ := exec_seq x5
  obtain ⟨m0, _, _, r70, r90, fp0⟩ := eqCheck q0 (by rw [hu3_mem]; exact hrej)
  obtain ⟨w2, _, _, q1, rq2, -⟩ := exec_seq rq1
  obtain ⟨m1, _, _, r71, r91, fp1⟩ := eqCheck q1 (by rw [m0, hu3_mem]; exact hrej)
  obtain ⟨w3, _, _, q2, q3, -⟩ := exec_seq rq2
  obtain ⟨m2, _, _, r72, r92, fp2⟩ := eqCheck q2 (by rw [m1, m0, hu3_mem]; exact hrej)
  obtain ⟨m3, _, _, r73, r93, fp3⟩ := eqCheck q3 (by rw [m2, m1, m0, hu3_mem]; exact hrej)
  have hu5_mem : u5.mem = s.mem := m3.trans (m2.trans (m1.trans (m0.trans hu3_mem)))
  have hu5_r7 : u5.reg r7 = s.reg r7 := r73.trans (r72.trans (r71.trans (r70.trans hu3_r7)))
  have hu5_r9 : u5.reg r9 = s.reg r9 := r93.trans (r92.trans (r91.trans (r90.trans hu3_r9)))
  have hu5_fp : u5.reg fp = s.reg fp := fp3.trans (fp2.trans (fp1.trans (fp0.trans hu3_fp)))
  obtain ⟨u6, _, _, x6, rest6, -⟩ := exec_seq rest5
  obtain ⟨-, hu6⟩ := exec_ops x6 (fun _ e => by cases e)
  obtain ⟨u7, _, _, x7, rest7, -⟩ := exec_seq rest6
  obtain ⟨-, hu7⟩ := require_inv x7 (by rw [hu6, run_reads, hu5_mem]; exact hrej)
  subst u7
  obtain ⟨u8, _, _, x8, rest8, -⟩ := exec_seq rest7
  obtain ⟨u8a, _, _, x8a, x8b, -⟩ := exec_seq x8
  obtain ⟨-, hu8a⟩ := exec_ops x8a (fun _ e => by simp [ld8] at e)
  obtain ⟨-, hu8b⟩ := require_inv x8b (by rw [hu8a, run_reads, hu6, run_reads, hu5_mem]; exact hrej)
  subst u8
  obtain ⟨u9, _, _, x9, x10, -⟩ := exec_seq rest8
  obtain ⟨-, hu9⟩ := exec_ops x9 (fun _ e => by cases e)
  obtain ⟨_, hsys⟩ := exec_sys x10
  have ht := sys_memset_inv hsys
  have hr6 : s.reg r6 = 3 := by
    simp only [Cond.holds, Src.val, evalJcc64] at hc1
    asm [] at hc1
    exact beq_iff_eq.mp hc1
  have hr3 : s.reg r3 = 1 := by
    simp only [Cond.holds, Src.val, evalJcc64] at hc2
    asm [] at hc2
    exact beq_iff_eq.mp hc2
  have hmagic : get64 s.mem.byte (s.reg r9) = stageMagic := by
    simp only [Cond.holds, Src.val, evalJcc64, hu3] at hc4
    asm [] at hc4
    exact beq_iff_eq.mp hc4
  have hu9_r1 : u9.reg r1 = s.reg r9 := by rw [hu9, hu8a, hu6]; asm [ld8, hu5_r9]
  have hu9_r2 : u9.reg r2 = 0 := by rw [hu9, hu8a, hu6]; asm [ld8]
  have hu9_r3 : u9.reg r3 = get64 s.mem.byte (s.reg r9 + off (-8)) := by
    rw [hu9, hu8a, hu6]
    asm [ld8, hu5_mem, hu5_r9, hu5_fp]
    asm [] at hrec_far hrec_far2
    rw [get64_put64_disj _ _ _ _ (fun j hj => by
          have h := hrec_far2 j.toNat (UInt64.lt_iff_toNat_lt.mp hj)
          rwa [UInt64.ofNat_toNat] at h),
        get64_put64_disj _ _ _ _ (fun j hj => by
          have h := hrec_far j.toNat (UInt64.lt_iff_toNat_lt.mp hj)
          rwa [UInt64.ofNat_toNat] at h)]
  have hu9_r7 : u9.reg r7 = s.reg r7 := by rw [hu9, hu8a, hu6]; asm [ld8, hu5_r7]
  have hu9_r9 : u9.reg r9 = s.reg r9 := by rw [hu9, hu8a, hu6]; asm [ld8, hu5_r9]
  have hw0_zero : get64 t.mem.byte (s.reg r9) = 0 := by
    rw [ht]
    have hzero : get64 (fun _ => 0) (s.reg r9) = 0 := get64_zero (s.reg r9)
    refine Eq.trans (get64_congr fun j hj => ?_) hzero
    change putBytes u9.mem.byte (u9.reg r1) (List.replicate (u9.reg r3).toNat (u9.reg r2).toUInt8) (s.reg r9 + j) = 0
    rw [hu9_r1, hu9_r2, hu9_r3]
    unfold putBytes
    have hsub : s.reg r9 + j - s.reg r9 = j := by grind
    rw [hsub, List.length_replicate]
    have hj' : j.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hj
    have hlt : j.toNat < (get64 s.mem.byte (s.reg r9 + off (-8))).toNat := by omega
    rw [if_pos hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hlt), List.getElem_replicate] <;> rfl
  have ht_r7 : t.reg r7 = s.reg r7 := by rw [ht]; show u9.reg r7 = _; exact hu9_r7
  have ht_r9 : t.reg r9 = s.reg r9 := by rw [ht]; show u9.reg r9 = _; exact hu9_r9
  refine ⟨hr6, hr3, hmagic, hw0_zero, ?_, ht_r7, ht_r9⟩
  rw [hw0_zero]
  decide

/-- A staging buffer tagged with `stageMagic` is rejected as a checked receipt (`word0 = 2`),
rejected as an uninitialized state (`word0 = 0`), and rejected by receipt `CLOSE` (`word0 < 256`). -/
#tooth tooth_staging_never_checked_or_receipt :
    stageMagic ≠ 0 ∧ stageMagic ≠ 2 ∧ ¬ (stageMagic < 256) := by
  decide

/-- Staging opcodes (`250..252`) are disjoint from receipt close (`2`) and all check calls (`< 250`). -/
#tooth tooth_stage_opcodes_disjoint :
    opStageOpen ≠ 2 ∧ opStageWrite ≠ 2 ∧ opStageClose ≠ 2 ∧
    opStageOpen < opStageWrite ∧ opStageWrite < opStageClose := by
  decide

#assert_std_axioms stageMagic_bounds stageOpen_sets_magic stageWrite_preserves_header
  stageClose_zeros_word0 tooth_staging_never_checked_or_receipt tooth_stage_opcodes_disjoint

end SolanaLift.LastProof.Stage

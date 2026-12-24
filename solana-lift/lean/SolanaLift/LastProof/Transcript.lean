-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Elts
import SolanaLift.Asm.System
import Dsig.Tactics.StdAxioms

/-!
# The transcript of the last proof's program

The transcript is the 32 bytes at `state` (`digestAt`). `takeF_spec`: taking in the `r2` bytes at `r1` makes it SHA-256 of
itself followed by them; `nextF_spec`: stepping makes it SHA-256 of itself. Both change only the transcript and the 32 bytes
of the slices at `slices`. `challengeF_spec`: the element `challengeF` leaves at `r1` is `coin` of the transcript, six fields
of 40 bits of it, each modulo `p`, and canonical.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop

set_option autoImplicit false

/-- The transcript. -/
def digestAt (b : UInt64 → UInt8) : List UInt8 := bytesAt b 0x300000000 32

/-! ## The system call -/

theorem exec_sys {fs : List Code} {D n : Nat} {k : UInt32} {s t : St} (h : Exec fs D (.ops [.callSyscall k]) s n t) :
    ∃ m, Sys k s m t := by
  cases h with
  | ops o => cases o with | cons op _ => cases op
  | sys hs => exact ⟨_, hs⟩

theorem sys_sha {s t : St} {m : Nat} (h : Sys sysSha256 s m t) :
    t = (s.put (s.reg r3) (Dsig.Sha256.sha256 (hashInput s.mem.byte (s.reg r1) (s.reg r2).toNat))).set r0 0 := by
  generalize hk : sysSha256 = k at h
  cases h with
  | sha256 => rfl
  | memcpy => exact absurd hk (by decide)
  | memset => exact absurd hk (by decide)
  | logUnits => exact absurd hk (by decide)

theorem far8 (a a' : UInt64) (h : 8 ≤ (a' - a).toNat ∧ (a' - a).toNat ≤ 18446744073709551608) :
    ∀ i, i < 8 → ¬ (a' + i - a < 8) := by
  intro i hi
  have e : a' + i - a = (a' - a) + i := by grind
  have := UInt64.lt_iff_toNat_lt.mp hi
  rw [e, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  simp only [UInt64.reduceToNat] at *
  omega

theorem bytesAt_congr {b b' : UInt64 → UInt8} {a : UInt64} {n : Nat} (h : ∀ j, j < n → b (a + UInt64.ofNat j) = b' (a + UInt64.ofNat j)) :
    bytesAt b a n = bytesAt b' a n := by
  unfold bytesAt
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

theorem putBytes_out {b : UInt64 → UInt8} {a x : UInt64} {l : List UInt8} (h : ¬ (x - a).toNat < l.length) :
    putBytes b a l x = b x := by
  simp [putBytes, h]

/-- A byte `j` past `x0` is not among the `w` bytes at `a`, where those lie wholly after `x0 + n` and the addresses do not wrap. -/
theorem below_far (x0 a : UInt64) (n w j : Nat) (hj : j < n) (h1 : x0.toNat + n ≤ a.toNat) (h2 : a.toNat + w ≤ 18446744073709551616) :
    ¬ ((x0 + UInt64.ofNat j) - a).toNat < w := by
  rw [sub_toNat, UInt64.toNat_add, UInt64.toNat_ofNat']
  have := x0.toNat_lt
  split <;> omega

/-! ## Taking in bytes -/

/-- The four words of the slices `takeF` writes. -/
def slotsMem (b : UInt64 → UInt8) (a len : UInt64) : UInt64 → UInt8 :=
  put64 (put64 (put64 (put64 b 0x300000040 0x300000000) 0x300000048 32) 0x300000050 a) 0x300000058 len

theorem slots_read (b : UInt64 → UInt8) (a len : UInt64) :
    slicePtr (slotsMem b a len) 0x300000040 0 = 0x300000000 ∧ sliceLen (slotsMem b a len) 0x300000040 0 = 32 ∧
    slicePtr (slotsMem b a len) 0x300000040 1 = a ∧ sliceLen (slotsMem b a len) 0x300000040 1 = len := by
  have f1 : ∀ i, i < 8 → ¬ ((0x300000040 : UInt64) + i - 0x300000058 < 8) := far8 _ _ (by decide)
  have f2 : ∀ i, i < 8 → ¬ ((0x300000040 : UInt64) + i - 0x300000050 < 8) := far8 _ _ (by decide)
  have f3 : ∀ i, i < 8 → ¬ ((0x300000040 : UInt64) + i - 0x300000048 < 8) := far8 _ _ (by decide)
  have f4 : ∀ i, i < 8 → ¬ ((0x300000048 : UInt64) + i - 0x300000058 < 8) := far8 _ _ (by decide)
  have f5 : ∀ i, i < 8 → ¬ ((0x300000048 : UInt64) + i - 0x300000050 < 8) := far8 _ _ (by decide)
  have f6 : ∀ i, i < 8 → ¬ ((0x300000050 : UInt64) + i - 0x300000058 < 8) := far8 _ _ (by decide)
  have e0 : (0x300000040 : UInt64) + UInt64.ofNat (16 * 0) = 0x300000040 := by decide
  have e1 : (0x300000040 : UInt64) + UInt64.ofNat (16 * 0 + 8) = 0x300000048 := by decide
  have e2 : (0x300000040 : UInt64) + UInt64.ofNat (16 * 1) = 0x300000050 := by decide
  have e3 : (0x300000040 : UInt64) + UInt64.ofNat (16 * 1 + 8) = 0x300000058 := by decide
  unfold slicePtr sliceLen slotsMem
  rw [e0, e1, e2, e3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [get64_put64_far f1, get64_put64_far f2, get64_put64_far f3, get64_put64]
  · rw [get64_put64_far f4, get64_put64_far f5, get64_put64]
  · rw [get64_put64_far f6, get64_put64]
  · rw [get64_put64]

theorem slots_keep (b : UInt64 → UInt8) (a len x : UInt64) (hx : ¬ (x - 0x300000040 < 32)) : slotsMem b a len x = b x := by
  have far (c : UInt64) (hc : 0x300000040 ≤ c.toNat ∧ c.toNat + 8 ≤ 0x300000040 + 32) : ¬ (x - c < 8) := by
    intro h'
    apply hx
    rw [UInt64.lt_iff_toNat_lt, sub_toNat] at h' ⊢
    simp only [UInt64.reduceToNat] at h' ⊢
    have := x.toNat_lt
    split at h' <;> split <;> omega
  unfold slotsMem
  rw [put64_apart _ (far 0x300000058 (by decide)), put64_apart _ (far 0x300000050 (by decide)),
    put64_apart _ (far 0x300000048 (by decide)), put64_apart _ (far 0x300000040 (by decide))]


theorem take_mem (s : St) : (run [const r4 (.ofNat slices), const r3 (.ofNat state), st64 r4 0 r3, movi r5 32, st64 r4 8 r5, st64 r4 16 r1,
      st64 r4 24 r2, mov r1 r4, movi r2 2] s).mem.byte = slotsMem s.mem.byte (s.reg 1) (s.reg 2) := by
  asm [slices, state, heap, UInt64.reduceOfNat, slotsMem]
theorem take_r1 (s : St) : (run [const r4 (.ofNat slices), const r3 (.ofNat state), st64 r4 0 r3, movi r5 32, st64 r4 8 r5, st64 r4 16 r1,
      st64 r4 24 r2, mov r1 r4, movi r2 2] s).reg r1 = 0x300000040 := by asm [slices, state, heap, UInt64.reduceOfNat]
theorem take_r2 (s : St) : (run [const r4 (.ofNat slices), const r3 (.ofNat state), st64 r4 0 r3, movi r5 32, st64 r4 8 r5, st64 r4 16 r1,
      st64 r4 24 r2, mov r1 r4, movi r2 2] s).reg r2 = 2 := by asm [slices, state, heap, UInt64.reduceOfNat]
theorem take_r3 (s : St) : (run [const r4 (.ofNat slices), const r3 (.ofNat state), st64 r4 0 r3, movi r5 32, st64 r4 8 r5, st64 r4 16 r1,
      st64 r4 24 r2, mov r1 r4, movi r2 2] s).reg r3 = 0x300000000 := by asm [slices, state, heap, UInt64.reduceOfNat]

/-- **Taking in bytes**: the transcript becomes SHA-256 of itself and the `r2` bytes at `r1`, where those are not the slices'
place; only the transcript and the slices change. -/
theorem takeF_spec {fs : List Code} {D n : Nat} {s t : St} (h : Exec fs D takeF s n t)
    (hA : ∀ j, j < (s.reg 2).toNat → ¬ (s.reg 1 + UInt64.ofNat j - 0x300000040 < 32)) :
    digestAt t.mem.byte = Dsig.Sha256.sha256 (digestAt s.mem.byte ++ bytesAt s.mem.byte (s.reg 1) (s.reg 2).toNat) ∧
    (∀ x, ¬ (x - 0x300000000 < 32) → ¬ (x - 0x300000040 < 32) → t.mem.byte x = s.mem.byte x) ∧
    t.mem.rd = s.mem.rd ∧ t.mem.wr = s.mem.wr := by
  obtain ⟨u, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, hu⟩ := exec_ops h1 (fun k e => by cases e)
  obtain ⟨m, hs⟩ := exec_sys h2
  have ht := sys_sha hs
  have hb : u.mem.byte = slotsMem s.mem.byte (s.reg 1) (s.reg 2) := by rw [hu]; exact take_mem s
  have g1 : u.reg r1 = 0x300000040 := by rw [hu]; exact take_r1 s
  have g2 : u.reg r2 = 2 := by rw [hu]; exact take_r2 s
  have g3 : u.reg r3 = 0x300000000 := by rw [hu]; exact take_r3 s
  have rd : u.mem.rd = s.mem.rd := by rw [hu]; exact run_rd _ s
  have wr : u.mem.wr = s.mem.wr := by rw [hu]; exact run_wr _ s
  generalize hB : slotsMem s.mem.byte (s.reg 1) (s.reg 2) = B at hb
  have tb : t.mem.byte = putBytes B 0x300000000 (Dsig.Sha256.sha256 (hashInput B 0x300000040 2)) := by
    rw [ht]
    show putBytes u.mem.byte (u.reg r3) (Dsig.Sha256.sha256 (hashInput u.mem.byte (u.reg r1) (u.reg r2).toNat)) = _
    rw [hb, g1, g2, g3]
    rfl
  have trd : t.mem.rd = s.mem.rd := by rw [ht]; exact rd
  have twr : t.mem.wr = s.mem.wr := by rw [ht]; exact wr
  obtain ⟨p0, l0, p1, l1⟩ := slots_read s.mem.byte (s.reg 1) (s.reg 2)
  have keep : ∀ x : UInt64, ¬ (x - 0x300000040 < 32) → B x = s.mem.byte x := fun x hx => by
    rw [← hB]; exact slots_keep s.mem.byte (s.reg 1) (s.reg 2) x hx
  rw [hB] at p0 l0 p1 l1
  have dig : bytesAt B 0x300000000 32 = digestAt s.mem.byte := by
    unfold digestAt
    exact bytesAt_congr fun j hj => keep _ (fun h' => by
      rw [UInt64.lt_iff_toNat_lt] at h'
      exact below_far 0x300000000 0x300000040 32 32 j hj (by decide) (by decide) h')
  have inp : hashInput B 0x300000040 2 = digestAt s.mem.byte ++ bytesAt s.mem.byte (s.reg 1) (s.reg 2).toNat := by
    show (List.range 2).flatMap (fun i => bytesAt B (slicePtr B 0x300000040 i) (sliceLen B 0x300000040 i).toNat) = _
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, p0, l0, p1, l1, show (32 : UInt64).toNat = 32 from rfl, dig]
    congr 1
    exact bytesAt_congr fun j hj => keep _ (hA j hj)
  rw [inp] at tb
  refine ⟨?_, fun x hx1 hx2 => ?_, trd, twr⟩
  · unfold digestAt
    rw [tb]
    have := bytesAt_put B 0x300000000 (Dsig.Sha256.sha256 (digestAt s.mem.byte ++ bytesAt s.mem.byte (s.reg 1) (s.reg 2).toNat))
      (by rw [SolanaLift.Refine.sha256_length]; decide)
    rwa [SolanaLift.Refine.sha256_length] at this
  · rw [tb, putBytes_out (by rw [SolanaLift.Refine.sha256_length]; rw [UInt64.lt_iff_toNat_lt] at hx1; simpa using hx1), keep x hx2]

/-! ## Stepping -/

def nextMem (b : UInt64 → UInt8) : UInt64 → UInt8 := put64 (put64 b 0x300000040 0x300000000) 0x300000048 32

theorem next_mem (s : St) : (run [const r1 (.ofNat slices), const r3 (.ofNat state), st64 r1 0 r3, movi r5 32, st64 r1 8 r5, movi r2 1] s).mem.byte = nextMem s.mem.byte := by
  asm [slices, state, heap, UInt64.reduceOfNat, nextMem]
theorem next_r1 (s : St) : (run [const r1 (.ofNat slices), const r3 (.ofNat state), st64 r1 0 r3, movi r5 32, st64 r1 8 r5, movi r2 1] s).reg r1 = 0x300000040 := by asm [slices, state, heap, UInt64.reduceOfNat]
theorem next_r2 (s : St) : (run [const r1 (.ofNat slices), const r3 (.ofNat state), st64 r1 0 r3, movi r5 32, st64 r1 8 r5, movi r2 1] s).reg r2 = 1 := by asm [slices, state, heap, UInt64.reduceOfNat]
theorem next_r3 (s : St) : (run [const r1 (.ofNat slices), const r3 (.ofNat state), st64 r1 0 r3, movi r5 32, st64 r1 8 r5, movi r2 1] s).reg r3 = 0x300000000 := by asm [slices, state, heap, UInt64.reduceOfNat]

theorem next_read (b : UInt64 → UInt8) :
    slicePtr (nextMem b) 0x300000040 0 = 0x300000000 ∧ sliceLen (nextMem b) 0x300000040 0 = 32 := by
  have f3 : ∀ i, i < 8 → ¬ ((0x300000040 : UInt64) + i - 0x300000048 < 8) := far8 _ _ (by decide)
  have e0 : (0x300000040 : UInt64) + UInt64.ofNat (16 * 0) = 0x300000040 := by decide
  have e1 : (0x300000040 : UInt64) + UInt64.ofNat (16 * 0 + 8) = 0x300000048 := by decide
  unfold slicePtr sliceLen nextMem
  rw [e0, e1]
  exact ⟨by rw [get64_put64_far f3, get64_put64], by rw [get64_put64]⟩

theorem next_keep (b : UInt64 → UInt8) (x : UInt64) (hx : ¬ (x - 0x300000040 < 32)) : nextMem b x = b x := by
  have far (c : UInt64) (hc : 0x300000040 ≤ c.toNat ∧ c.toNat + 8 ≤ 0x300000040 + 32) : ¬ (x - c < 8) := by
    intro h'
    apply hx
    rw [UInt64.lt_iff_toNat_lt, sub_toNat] at h' ⊢
    simp only [UInt64.reduceToNat] at h' ⊢
    have := x.toNat_lt
    split at h' <;> split <;> omega
  unfold nextMem
  rw [put64_apart _ (far 0x300000048 (by decide)), put64_apart _ (far 0x300000040 (by decide))]

/-- **Stepping**: the transcript becomes SHA-256 of itself; only the transcript and the slices change. -/
theorem nextF_spec {fs : List Code} {D n : Nat} {s t : St} (h : Exec fs D nextF s n t) :
    digestAt t.mem.byte = Dsig.Sha256.sha256 (digestAt s.mem.byte) ∧
    (∀ x, ¬ (x - 0x300000000 < 32) → ¬ (x - 0x300000040 < 32) → t.mem.byte x = s.mem.byte x) ∧
    t.mem.rd = s.mem.rd ∧ t.mem.wr = s.mem.wr := by
  obtain ⟨u, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, hu⟩ := exec_ops h1 (fun k e => by cases e)
  obtain ⟨m, hs⟩ := exec_sys h2
  have ht := sys_sha hs
  have hb : u.mem.byte = nextMem s.mem.byte := by rw [hu]; exact next_mem s
  have g1 : u.reg r1 = 0x300000040 := by rw [hu]; exact next_r1 s
  have g2 : u.reg r2 = 1 := by rw [hu]; exact next_r2 s
  have g3 : u.reg r3 = 0x300000000 := by rw [hu]; exact next_r3 s
  have rd : u.mem.rd = s.mem.rd := by rw [hu]; exact run_rd _ s
  have wr : u.mem.wr = s.mem.wr := by rw [hu]; exact run_wr _ s
  generalize hB : nextMem s.mem.byte = B at hb
  have tb : t.mem.byte = putBytes B 0x300000000 (Dsig.Sha256.sha256 (hashInput B 0x300000040 1)) := by
    rw [ht]
    show putBytes u.mem.byte (u.reg r3) (Dsig.Sha256.sha256 (hashInput u.mem.byte (u.reg r1) (u.reg r2).toNat)) = _
    rw [hb, g1, g2, g3]
    rfl
  have trd : t.mem.rd = s.mem.rd := by rw [ht]; exact rd
  have twr : t.mem.wr = s.mem.wr := by rw [ht]; exact wr
  obtain ⟨p0, l0⟩ := next_read s.mem.byte
  have keep : ∀ x : UInt64, ¬ (x - 0x300000040 < 32) → B x = s.mem.byte x := fun x hx => by
    rw [← hB]; exact next_keep s.mem.byte x hx
  rw [hB] at p0 l0
  have dig : bytesAt B 0x300000000 32 = digestAt s.mem.byte := by
    unfold digestAt
    exact bytesAt_congr fun j hj => keep _ (fun h' => by
      rw [UInt64.lt_iff_toNat_lt] at h'
      exact below_far 0x300000000 0x300000040 32 32 j hj (by decide) (by decide) h')
  have inp : hashInput B 0x300000040 1 = digestAt s.mem.byte := by
    show (List.range 1).flatMap (fun i => bytesAt B (slicePtr B 0x300000040 i) (sliceLen B 0x300000040 i).toNat) = _
    simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, p0, l0,
      show (32 : UInt64).toNat = 32 from rfl, dig]
  rw [inp] at tb
  refine ⟨?_, fun x hx1 hx2 => ?_, trd, twr⟩
  · unfold digestAt
    rw [tb]
    have := bytesAt_put B 0x300000000 (Dsig.Sha256.sha256 (digestAt s.mem.byte)) (by rw [SolanaLift.Refine.sha256_length]; decide)
    rwa [SolanaLift.Refine.sha256_length] at this
  · rw [tb, putBytes_out (by rw [SolanaLift.Refine.sha256_length]; rw [UInt64.lt_iff_toNat_lt] at hx1; simpa using hx1), keep x hx2]

#assert_std_axioms takeF_spec nextF_spec

end SolanaLift.LastProof

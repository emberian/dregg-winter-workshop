-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.CallParts
import SolanaLift.LastProof.SavedBound
import SolanaLift.LastProof.Sim
import SolanaLift.LastProof.StepsLoops

/-!
# The heap between two calls of the last proof

The two copies in `inCalls` use the cut's own byte count. The account may be mapped at
different addresses in different calls. Its saved bytes must survive the interval.
A known element of the proof account must survive too. Other input bytes, including
the number of accounts and the call byte, need not agree.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

theorem callCopy_exec {fs : List Code} {D n : Nat} {s t : St} (h : Exec fs D callCopy s n t) :
    t.mem.byte = putBytes s.mem.byte (s.reg r1) (bytesAt s.mem.byte (s.reg r2) (s.reg r3).toNat) := by
  obtain ⟨m, hsys⟩ := exec_sys h
  change Sys sysMemcpy s m t at hsys
  generalize hk : sysMemcpy = k at hsys
  cases hsys with
  | memcpy => rfl
  | sha256 | memset | logUnits => exact absurd hk (by decide)

private theorem copied (M : Bytes) (src dst : UInt64) (n : Nat) (hn : n < 2^64) :
    bytesAt (putBytes M dst (bytesAt M src n)) dst n = bytesAt M src n := by
  have h := bytesAt_put M dst (bytesAt M src n) (by rw [bytesAt_length]; exact hn)
  rwa [bytesAt_length] at h

/-- The memory after the save, including the untouched account prefix. -/
theorem moveHeap_save_mem {fs : List Code} {D n count : Nat} {s t : St} (hc : count < 2^31)
    (h : Exec fs D (moveHeap true count) s n t) :
    t.mem.byte = putBytes s.mem.byte (s.reg r9 + adr (savedAt statementBytes))
      (bytesAt s.mem.byte (adr heap) count) := by
  simp only [moveHeap, ↓reduceIte] at h
  obtain ⟨u, _, _, ops, cp, _⟩ := exec_seq h
  obtain ⟨-, hu⟩ := exec_ops ops (fun _ e => by cases e)
  have dst : u.reg r1 = s.reg r9 + adr (savedAt statementBytes) := by
    rw [hu]; asm [sext_ofNat (n := savedAt statementBytes) (by decide)]
  have src : u.reg r2 = adr heap := by rw [hu]; asm []
  have len : u.reg r3 = adr count := by rw [hu]; asm [sext_ofNat hc]
  have mem : u.mem.byte = s.mem.byte := by rw [hu]; rfl
  rw [callCopy_exec cp, mem, dst, src, len, toNat_adr (by omega)]

/-- The cut saves exactly `count` bytes beginning at the heap base. -/
theorem moveHeap_save {fs : List Code} {D n count : Nat} {s t : St} (hc : count < 2^31)
    (h : Exec fs D (moveHeap true count) s n t) :
    bytesAt t.mem.byte (s.reg r9 + adr (savedAt statementBytes)) count = bytesAt s.mem.byte (adr heap) count := by
  rw [moveHeap_save_mem hc h]
  exact copied _ _ _ _ (by omega)

/-- The next call restores exactly the same range. -/
theorem moveHeap_restore {fs : List Code} {D n count : Nat} {s t : St} (hc : count < 2^31)
    (h : Exec fs D (moveHeap false count) s n t) :
    bytesAt t.mem.byte (adr heap) count = bytesAt s.mem.byte (s.reg r9 + adr (savedAt statementBytes)) count := by
  simp only [moveHeap, ↓reduceIte, Bool.false_eq_true] at h
  obtain ⟨u, _, _, ops, cp, _⟩ := exec_seq h
  obtain ⟨-, hu⟩ := exec_ops ops (fun _ e => by cases e)
  have dst : u.reg r1 = adr heap := by rw [hu]; asm []
  have src : u.reg r2 = s.reg r9 + adr (savedAt statementBytes) := by
    rw [hu]; asm [sext_ofNat (n := savedAt statementBytes) (by decide)]
  have len : u.reg r3 = adr count := by rw [hu]; asm [sext_ofNat hc]
  have mem : u.mem.byte = s.mem.byte := by rw [hu]; rfl
  rw [callCopy_exec cp, mem, dst, src, len, toNat_adr (by omega)]
  exact copied _ _ _ _ (by omega)

/-- The header stores before the save preserve the heap prefix. The saved portion of
the account reaches the restore. The restore ends at the next part's memory. -/
structure HeapLink (fs : List Code) (count : Nat) (M N : Bytes) : Prop where
  fits : count < 2^31
  copies : ∃ (D D' n n' : Nat) (s t u v : St),
    bytesAt s.mem.byte (adr heap) count = bytesAt M (adr heap) count ∧
    Exec fs D (moveHeap true count) s n t ∧
    bytesAt u.mem.byte (u.reg r9 + adr (savedAt statementBytes)) count =
      bytesAt t.mem.byte (s.reg r9 + adr (savedAt statementBytes)) count ∧
    Exec fs D' (moveHeap false count) u n' v ∧ v.mem.byte = N

theorem HeapLink.bytes {fs : List Code} {count : Nat} {M N : Bytes} (h : HeapLink fs count M N) :
    bytesAt N (adr heap) count = bytesAt M (adr heap) count := by
  obtain ⟨_, _, _, _, _, _, _, _, before, save, state, restore, rfl⟩ := h.copies
  rw [moveHeap_restore h.fits restore, state, moveHeap_save h.fits save, before]

theorem HeapLink.at_byte {fs : List Code} {count a k : Nat} {M N : Bytes} (h : HeapLink fs count M N)
    (lo : heap ≤ a) (hi : a + k < heap + count) :
    M (adr a + UInt64.ofNat k) = N (adr a + UInt64.ofNat k) := by
  have e := congrArg (fun l : List UInt8 => l.getD (a + k - heap) 0) h.bytes.symm
  rw [bytesAt_getD _ _ _ _ (by omega), bytesAt_getD _ _ _ _ (by omega), adr_add,
    Nat.add_sub_of_le (by omega : heap ≤ a + k)] at e
  rwa [adr_add]

/-- Every fact about the represented values survives the cut. The next input is
taken from its own memory, so the state account may change. -/
theorem HeapLink.resume {fs : List Code} {count : Nat} {I M N : Bytes} {σ : VSt} (h : HeapLink fs count M N)
    (R : Rep I M σ) (B : SavedBound count σ)
    (fixed : ∀ a v, σ.elts a = some v → input ≤ a → ∀ j : Nat, j < 24 → N (adr (a+j)) = M (adr (a+j))) :
    Rep N N σ where
  elts a v hv := by
    obtain ⟨c, e, o, l⟩ := R.elts a v hv
    have b : ∀ k, k < 24 → M (adr a + UInt64.ofNat k) = N (adr a + UInt64.ofNat k) := by
      intro k hk
      rcases B.elts a v hv with hi | hi
      · exact h.at_byte (by omega) (by omega)
      · rw [adr_add]; exact (fixed a v hv hi k hk).symm
    exact ⟨canon_bytes b c, by rw [← elt_bytes b]; exact e, o, l⟩
  wds a w hw := by
    obtain ⟨e, l, r⟩ := R.wds a w hw
    have hi := B.wds a w hw
    have b := get64_bytes (A := adr a) (fun k hk => h.at_byte (a := a) (k := k) (by omega) (by omega))
    exact ⟨by rw [← b]; exact e, l, r⟩
  dig := by
    have hi := B.header
    exact Eq.trans (bytesAt_congr (a := adr heap) (n := 32) (fun k hk => (h.at_byte (k := k) (Nat.le_refl heap) (by omega)).symm)) R.dig
  pool := by
    have hi := B.header
    have b := get64_bytes (A := adr pool) (fun k hk => h.at_byte (a := pool) (k := k) (by unfold pool; omega) (by unfold pool; omega))
    rw [← b]; exact R.pool
  fixed _ _ := rfl

#assert_std_axioms moveHeap_save_mem moveHeap_save moveHeap_restore HeapLink.bytes HeapLink.resume


/-- The same eight bytes at two addresses represent the same word. -/
theorem word_relocated {M N : Bytes} {A B : UInt64}
    (h : ∀ k, k < 8 → M (A + k) = N (B + k)) : get64 M A = get64 N B := by
  have h0 := h 0 (by decide)
  rw [UInt64.add_zero, UInt64.add_zero] at h0
  simp only [get64, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

/-- Equal byte strings give equal words at any aligned or unaligned offset they contain. -/
private theorem copied_word {M N : Bytes} {A B : UInt64} {n j : Nat}
    (eq : bytesAt M A n = bytesAt N B n) (fit : j + 8 ≤ n) :
    get64 M (A + adr j) = get64 N (B + adr j) := by
  have byte : ∀ k : Nat, k < 8 → M (A + adr j + adr k) = N (B + adr j + adr k) := by
    intro k hk
    have e := congrArg (fun l : List UInt8 => l.getD (j + k) 0) eq
    rw [bytesAt_getD _ _ _ _ (by omega), bytesAt_getD _ _ _ _ (by omega), UInt64.ofNat_add] at e
    rwa [UInt64.add_assoc, UInt64.add_assoc]
  apply word_relocated
  intro k hk
  have k' := UInt64.lt_iff_toNat_lt.mp hk
  have := byte k.toNat k'
  simpa only [adr, UInt64.ofNat_toNat] using this

set_option maxRecDepth 4096 in
/-- The last part writes CHECKED and exactly the statement in its first account.
Its result is read directly in the state account, word for word. -/
theorem checkedCopy_exec {fs : List Code} {D n : Nat} {s t : St} (h : Exec fs D checkedCopy s n t)
    (base : UInt64) (hb : get64 s.mem.byte (s.reg fp + off (-16)) = base)
    (_hi : input ≤ base.toNat) (hfit : base.toNat + savedAt statementBytes ≤ 2^64)
    (hs : statementAt + statementBytes ≤ base.toNat) :
    get64 t.mem.byte base = 2 ∧ ∀ j, j < statementWords →
      get64 t.mem.byte (base + adr (saidAt + 8*j)) = get64 s.mem.byte (adr (statementAt + 8*j)) := by
  obtain ⟨u, _, _, ops, cp, _⟩ := exec_seq h
  obtain ⟨-, hu⟩ := exec_ops ops (fun _ e => by cases e)
  have dst : u.reg r1 = base + adr saidAt := by
    rw [hu, ← hb]; asm [sext_ofNat (n := saidAt) (by decide)]
  have src : u.reg r2 = adr statementAt := by rw [hu]; asm []
  have len : u.reg r3 = adr statementBytes := by
    rw [hu]; asm [sext_ofNat (n := statementBytes) (by decide)]
  have mem : u.mem.byte = put64 s.mem.byte base 2 := by
    rw [hu, ← hb]; asm []
  have dest : (base + adr saidAt).toNat = base.toNat + saidAt := by
    rw [UInt64.toNat_add, toNat_adr (by decide)]
    simp only [savedAt, statementBytes, statementWords] at hfit
    omega
  have bound : (base + adr saidAt).toNat + statementBytes ≤ 2^64 := by
    rw [dest, Nat.add_assoc]; exact hfit
  have stmt : bytesAt (put64 s.mem.byte base 2) (adr statementAt) statementBytes =
      bytesAt s.mem.byte (adr statementAt) statementBytes := by
    apply bytesAt_congr
    intro j hj
    apply put64_apart
    rw [UInt64.lt_iff_toNat_lt]
    exact below_far (adr statementAt) base statementBytes 8 j hj
      (by rw [toNat_adr (by decide)]; exact hs)
      (Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ savedAt statementBytes) _) hfit)
  rw [callCopy_exec cp, mem, src, dst, len, toNat_adr (by decide), stmt]
  constructor
  · refine Eq.trans (get64_bytes ?_) (get64_put64 s.mem.byte base 2)
    intro k hk
    apply putBytes_out
    rw [bytesAt_length]
    exact below_far base _ 8 _ k hk (by rw [dest]; unfold saidAt; omega) bound
  · intro j hj
    have bytes : bytesAt (putBytes (put64 s.mem.byte base 2) (base + adr saidAt)
        (bytesAt s.mem.byte (adr statementAt) statementBytes)) (base + adr saidAt) statementBytes =
        bytesAt s.mem.byte (adr statementAt) statementBytes := by
      rw [← stmt]
      exact copied _ _ _ _ (by decide)
    rw [← adr_add saidAt, ← UInt64.add_assoc, ← adr_add statementAt]
    exact copied_word bytes (by unfold statementBytes; omega)

#assert_std_axioms checkedCopy_exec


/-- The nonterminal store binds the account to the next call, skipping the close byte. -/
theorem writeStatus_exec {fs : List Code} {D n i : Nat} {s t : St}
    (fits : callByte (i+1) < 2^31) (h : Exec fs D (writeStatus i) s n t) :
    t.reg r9 = get64 s.mem.byte (s.reg fp + off (-16)) ∧
    get64 t.mem.byte (t.reg r9) = adr (callByte (i+1)) := by
  obtain ⟨-, ht⟩ := exec_ops h (fun _ e => by cases e)
  rw [ht]
  asm [sext_ofNat fits, get64_put64]

/-- A later part checks the word against its own call byte. -/
theorem readStatus_exec {fs : List Code} {D n m j : Nat} {u v w : St}
    (fits : callByte j < 2^31) (ld : Exec fs D (.ops [ld64 r0 r9 0]) u n v)
    (bad : ¬ v.mem.reads rejectAt 8) (check : Exec fs D (require (statusCond j)) v m w) :
    get64 u.mem.byte (u.reg r9) = adr (callByte j) := by
  obtain ⟨ok, -⟩ := require_inv check bad
  obtain ⟨-, eq⟩ := exec_ops ld (fun _ e => by cases e)
  change (v.reg r0 == sext32To64 (Int32.ofNat (callByte j))) = true at ok
  rw [beq_iff_eq, sext_ofNat fits, eq] at ok
  asm [] at ok
  exact ok

/-- Execution of the two status operations on either side of the transaction
boundary. The state's word persists, even if the state address changes. -/
structure StatusLink (fs : List Code) (i j : Nat) (M : Bytes) : Prop where
  writeFits : callByte (i + 1) < 2^31
  readFits : callByte j < 2^31
  status : ∃ (D D' n n' m : Nat) (s t u v w : St),
    s.mem.byte = M ∧ Exec fs D (writeStatus i) s n t ∧
    get64 t.mem.byte (t.reg r9) = get64 u.mem.byte (u.reg r9) ∧
    Exec fs D' (.ops [ld64 r0 r9 0]) u n' v ∧
    (¬ v.mem.reads rejectAt 8) ∧ Exec fs D' (require (statusCond j)) v m w

theorem StatusLink.next {fs : List Code} {i j : Nat} {M : Bytes} (h : StatusLink fs i j M) : j = i + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, st, same, ld, bad, check⟩ := h.status
  rw [(writeStatus_exec h.writeFits st).2, readStatus_exec h.readFits ld bad check] at same
  have e := congrArg UInt64.toNat same
  have := h.writeFits
  have := h.readFits
  rw [toNat_adr (by omega), toNat_adr (by omega)] at e
  unfold callByte at e
  split at e <;> split at e <;> omega

#assert_std_axioms writeStatus_exec readStatus_exec StatusLink.next

end SolanaLift.LastProof

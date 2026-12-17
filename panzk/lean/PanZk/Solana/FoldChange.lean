import PanZk.Solana.FoldRows

/-!
# The Step parts that begin a chain of banks, open a change and close it

Each part reads the state words from base `B`, writes them to base `B'` through one stage
(`FoldRows.stage_regs`) and owns private words from `b`; word `b` is its flag (bit 63).

* `beginRows`: `Act.begin` at the bank hash held in words `b + 1 .. b + 8`.
* `openRows`: `Act.openChange` at the address held in words `b + 1 .. b + 8` (four bytes per word,
  little-endian, low halves), with an old image when bit 0 of word `b + 9` is set and a new one when
  bit 0 of word `b + 10` is set. The address order `last < key` is a borrow chain over the 32
  bytes, most significant (first) byte first.
* `closeRows`: `Act.close`.

`begin_acts`, `open_acts`, `close_acts`: every trace satisfying the part's rows performs its action
or, with the flag clear, leaves the state as it was.
-/

namespace PanZk.Solana.FoldStep

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Solana.Blake3 PanZk.Solana.Fold
open PanZk.Passkey.Sha256Slab (addRow sumLin andRow_eq)

set_option autoImplicit false

local notation "W" => SlabLin.word

theorem one_bit0 : (1#64).getLsbD 0 = true := by decide
theorem zero_bit0 : (0#64).getLsbD 0 = false := by decide

/-! ## Begin -/

def beginRegs : Reg → Bool
  | .tag | .h0 | .h | .k => true
  | _ => false

def beginNw (b : Nat) : Reg → Nat → SlabLin
  | .tag, _ => SlabLin.const 1#64
  | .h0, i => W (b + 1 + (i - h0At))
  | .h, i => W (b + 1 + (i - hAt))
  | _, _ => SlabLin.zero

/-- Words from `b`: the flag, then the bank hash. -/
def beginWords : Nat := 9

def beginRows (B B' b : Nat) : List SlabAndRow := stageRows (regMask beginRegs (msk b)) (beginNw b) B B'

theorem begin_acts {w : Nat → BitVec 64} {B B' b : Nat} (h : ∀ r ∈ beginRows B B' b, r.Sat w) :
    Acts (decF (view w B)) (decF (view w B')) := by
  rw [stage_regs h (msk_mask w b)]
  cases top (w b)
  · exact Acts.refl _
  · simp only [Bool.cond_true]
    apply Acts.one
    refine Act.begin _ _ (beF (view w (b + 1)) 0 8) (by rw [beF_length]) ?_ ?_ ?_ ?_
    · simp only [decR, beginRegs, beginNw, Bool.cond_true, Bool.cond_false, eval_const]; exact one_bit0
    · simp only [decR, beginRegs, beginNw, Bool.cond_true, Bool.cond_false]
      exact beF_shift fun j _ => by simp [view, eval_word]
    · simp only [decR, beginRegs, beginNw, Bool.cond_true, Bool.cond_false]
      exact beF_shift fun j _ => by simp [view, eval_word]
    · simp only [decR, beginRegs, beginNw, Bool.cond_true, Bool.cond_false, eval_zero]; rfl

/-! ## Close -/

def closeRegs : Reg → Bool
  | .active | .n | .first | .last => true
  | _ => false

def closeNw (B b : Nat) : Reg → Nat → SlabLin
  | .active, _ => SlabLin.zero
  | .n, _ => sumLin (W (B + nAt)) (SlabLin.const 1#64) (b + 4)
  | .first, i => W (b + 6 + (i - firstAt))
  | .last, i => W (B + keyAt + (i - lastAt))
  | _, _ => SlabLin.zero

/-- Words from `b`: the flag, `hasOld ∧ ¬oldDone`, `hasNew ∧ ¬newDone`, the high part of `n`, the
carry of `n + 1`, the zero test of `n`, then the eight words of `first` after the change. -/
def closeWords : Nat := 14

def closeChecks (B b : Nat) : List SlabAndRow :=
  [gzRow (msk b) (bit0 (B + tagAt)),
   gzRow (msk b) (bit1 (B + activeAt)),
   ⟨W (B + hasOldAt), (W (B + oldDoneAt)).not, W (b + 1)⟩,
   gzRow (msk b) (bit0 (b + 1)),
   ⟨W (B + hasNewAt), (W (B + newDoneAt)).not, W (b + 2)⟩,
   gzRow (msk b) (bit0 (b + 2)),
   hiRow (W (B + nAt)) 32 (b + 3),
   gzRow (msk b) (W (b + 3)),
   addRow (W (B + nAt)) (SlabLin.const 1#64) (b + 4),
   nzRow (W (B + nAt)) (b + 5)] ++
  (List.range 8).map fun k => selRow (msk (b + 5)).not (W (B + keyAt + k)) (B + firstAt + k) (b + 6 + k)

def closeRows (B B' b : Nat) : List SlabAndRow :=
  closeChecks B b ++ stageRows (regMask closeRegs (msk b)) (closeNw B b) B B'

theorem and_not_bit0 {w : Nat → BitVec 64} {x y z : Nat}
    (h : (SlabAndRow.mk (W x) (W y).not (W z)).Sat w) (hz : (w z).getLsbD 0 = false) :
    (w x).getLsbD 0 = true → (w y).getLsbD 0 = true := by
  have e := andRow_eq h
  rw [eval_word, eval_word, eval_not, eval_word] at e
  have := congrArg (fun v => v.getLsbD 0) e
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not] at this
  intro hx
  rw [hz, hx] at this
  revert this
  cases (w y).getLsbD 0 <;> simp

theorem close_acts {w : Nat → BitVec 64} {B B' b : Nat} (h : ∀ r ∈ closeRows B B' b, r.Sat w) :
    Acts (decF (view w B)) (decF (view w B')) := by
  simp only [closeRows, List.mem_append] at h
  rw [stage_regs (fun r hr => h r (.inr hr)) (msk_mask w b)]
  cases t : top (w b)
  · exact Acts.refl _
  · simp only [Bool.cond_true]
    have hm : Mask ((msk b).eval w) true := t ▸ msk_mask w b
    have c : ∀ r ∈ closeChecks B b, r.Sat w := fun r hr => h r (.inl hr)
    have mem : ∀ r, r ∈ closeChecks B b → r.Sat w := c
    have banks := bit0_zero (gzRow_sound (mem (gzRow (msk b) (bit0 (B + tagAt))) (by simp [closeChecks])) hm)
    have active := bit1_one (gzRow_sound (mem (gzRow (msk b) (bit1 (B + activeAt))) (by simp [closeChecks])) hm)
    have oldz := bit0_zero (gzRow_sound (mem (gzRow (msk b) (bit0 (b + 1))) (by simp [closeChecks])) hm)
    have old := and_not_bit0 (mem ⟨W (B + hasOldAt), (W (B + oldDoneAt)).not, W (b + 1)⟩
      (by simp [closeChecks])) oldz
    have newz := bit0_zero (gzRow_sound (mem (gzRow (msk b) (bit0 (b + 2))) (by simp [closeChecks])) hm)
    have new := and_not_bit0 (mem ⟨W (B + hasNewAt), (W (B + newDoneAt)).not, W (b + 2)⟩
      (by simp [closeChecks])) newz
    have hi := hiRow_sound (mem (hiRow (W (B + nAt)) 32 (b + 3)) (by simp [closeChecks]))
      (gzRow_word (mem (gzRow (msk b) (W (b + 3))) (by simp [closeChecks])) hm)
    rw [eval_word] at hi
    have one : (1#64).toNat = 1 := rfl
    have add := add_toNat (mem (addRow (W (B + nAt)) (SlabLin.const 1#64) (b + 4)) (by simp [closeChecks]))
      (by rw [eval_word, eval_const, one]; omega)
    have nz := nzRow_sound (mem (nzRow (W (B + nAt)) (b + 5)) (by simp [closeChecks]))
    have sel : ∀ k, k < 8 → w (b + 6 + k) =
        if !top (w (b + 5)) then w (B + keyAt + k) else w (B + firstAt + k) := by
      intro k hk
      rw [selRow_sound (c _ (by simp only [closeChecks, List.mem_append, List.mem_map, List.mem_range]; exact .inr ⟨k, hk, rfl⟩)) (msk_mask w (b + 5)).not_lin, eval_word]
    rw [eval_word] at nz
    have target : (decR fun r => bif closeRegs r then (fun i => (closeNw B b r i).eval w) else view w B) =
        { decF (view w B) with
          active := false, n := (decF (view w B)).n + 1,
          first := if (decF (view w B)).n = 0 then (decF (view w B)).key else (decF (view w B)).first,
          last := (decF (view w B)).key } := by
      simp only [decR, decF, closeRegs, closeNw, Bool.cond_true, Bool.cond_false, St.mk.injEq, eval_zero, zero_bit0,
        true_and, and_true]
      refine ⟨?_, ?_, ?_⟩
      · rw [add, eval_word, eval_const]; rfl
      · by_cases z : (w (B + nAt)).toNat = 0
        · simp only [view, z, ↓reduceIte]
          have nz0 : top (w (b + 5)) = false := by rw [nz]; simp [toNat_eq_zero.1 z]
          exact leF_shift fun j hj => by
            rw [eval_word, Nat.add_sub_cancel_left, sel j hj, nz0]; simp [view, Nat.add_assoc]
        · simp only [view, z, ↓reduceIte]
          have nz1 : top (w (b + 5)) = true := by
            rw [nz]; simp only [decide_eq_true_eq]; intro e; exact z (toNat_eq_zero.2 e)
          exact leF_congr fun j hj => by
            rw [eval_word, Nat.add_sub_cancel_left, sel j hj, nz1]; simp [view, Nat.add_assoc]
      · exact ⟨leF_shift fun j hj => by simp [view, Nat.add_assoc, eval_word], rfl⟩
    rw [target]
    apply Acts.one
    exact Act.close _ banks active old new

/-! ## Open a change -/

theorem leF_zero (i n : Nat) : leF (fun _ => 0#64) i n = zeros (4 * n) := by
  rw [leF_eq]
  apply List.ext_getElem (by simp [zeros])
  intro p h1 h2
  simp [zeros, byteOf, lo32]

/-- The registers `Fold.St.resetImage` clears, and the change's own. -/
def openRegs : Reg → Bool
  | .active | .key | .hasOld | .hasNew | .oldDone | .newDone | .chunks | .len | .ended | .depth
  | .rootSet | .head | .tail => true
  | _ => false

def openNw (b : Nat) : Reg → Nat → SlabLin
  | .active, _ => SlabLin.const 1#64
  | .key, i => W (b + 1 + (i - keyAt))
  | .hasOld, _ => W (b + 9)
  | .hasNew, _ => W (b + 10)
  | _, _ => SlabLin.zero

/-- Words from `b`: the flag, the address (8), the two side flags, `¬old ∧ ¬new`, the zero test of
`n`, the bytes of `last` (32) and of the address (32), the borrow chain (32), `n ≠ 0 ∧ ¬(last <
key)`. -/
def openWords : Nat := 110

def openChecks (B b : Nat) : List SlabAndRow :=
  [gzRow (msk b) (bit0 (B + tagAt)),
   gzRow (msk b) (bit0 (B + activeAt)),
   ⟨(W (b + 9)).not, (W (b + 10)).not, W (b + 11)⟩,
   gzRow (msk b) (bit0 (b + 11)),
   nzRow (W (B + nAt)) (b + 12),
   ⟨msk (b + 12), (msk (b + 77)).not, W (b + 109)⟩,
   gzRow (msk b) (W (b + 109))] ++
  (List.range 32).map (fun p => BankStep.byteRow (B + lastAt) p (b + 13 + p)) ++
  (List.range 32).map (fun p => BankStep.byteRow (b + 1) p (b + 45 + p)) ++
  BankStep.ltRows ((List.range 32).map fun p => (W (b + 13 + p), W (b + 45 + p))) (b + 77)

def openRows (B B' b : Nat) : List SlabAndRow :=
  openChecks B b ++ stageRows (regMask openRegs (msk b)) (openNw b) B B'

theorem open_acts {w : Nat → BitVec 64} {B B' b : Nat} (h : ∀ r ∈ openRows B B' b, r.Sat w) :
    Acts (decF (view w B)) (decF (view w B')) := by
  simp only [openRows, List.mem_append] at h
  rw [stage_regs (fun r hr => h r (.inr hr)) (msk_mask w b)]
  cases t : top (w b)
  · exact Acts.refl _
  · simp only [Bool.cond_true]
    have hm : Mask ((msk b).eval w) true := t ▸ msk_mask w b
    have mem : ∀ r, r ∈ openChecks B b → r.Sat w := fun r hr => h r (.inl hr)
    have banks := bit0_zero (gzRow_sound (mem (gzRow (msk b) (bit0 (B + tagAt))) (by simp [openChecks])) hm)
    have active := bit0_zero (gzRow_sound (mem (gzRow (msk b) (bit0 (B + activeAt))) (by simp [openChecks])) hm)
    have zb := bit0_zero (gzRow_sound (mem (gzRow (msk b) (bit0 (b + 11))) (by simp [openChecks])) hm)
    have side : ((w (b + 9)).getLsbD 0 || (w (b + 10)).getLsbD 0) = true := by
      have e := andRow_eq (mem ⟨(W (b + 9)).not, (W (b + 10)).not, W (b + 11)⟩ (by simp [openChecks]))
      rw [eval_word, eval_not, eval_not, eval_word, eval_word] at e
      have := congrArg (fun v => v.getLsbD 0) e
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not] at this
      rw [zb] at this
      revert this
      cases (w (b + 9)).getLsbD 0 <;> cases (w (b + 10)).getLsbD 0 <;> simp
    have nz := nzRow_sound (mem (nzRow (W (B + nAt)) (b + 12)) (by simp [openChecks]))
    rw [eval_word] at nz
    have z2 := Mask.of_zero ((msk_mask w (b + 12)).and (msk_mask w (b + 77)).not_lin)
      (by have := andRow_eq (mem ⟨msk (b + 12), (msk (b + 77)).not, W (b + 109)⟩ (by simp [openChecks]))
          rw [eval_word] at this
          rw [← this]
          exact gzRow_word (mem (gzRow (msk b) (W (b + 109))) (by simp [openChecks])) hm)
    let key := leF (view w (b + 1)) 0 8
    have order : (decF (view w B)).n = 0 ∨ (decF (view w B)).last < key := by
      cases e : top (w (b + 12))
      · left
        rw [nz] at e
        simp only [decide_eq_false_iff_not, Decidable.not_not] at e
        show (view w B nAt).toNat = 0
        simp [view, e]
      · right
        rw [e, Bool.true_and, Bool.not_eq_false'] at z2
        have mL : ∀ p, p < 32 → BankStep.byteRow (B + lastAt) p (b + 13 + p) ∈ openChecks B b :=
          fun p hp => by simp only [openChecks, List.mem_append, List.mem_map, List.mem_range]; exact .inl (.inl (.inr ⟨p, hp, rfl⟩))
        have mK : ∀ p, p < 32 → BankStep.byteRow (b + 1) p (b + 45 + p) ∈ openChecks B b :=
          fun p hp => by simp only [openChecks, List.mem_append, List.mem_map, List.mem_range]; exact .inl (.inr ⟨p, hp, rfl⟩)
        have lastEq : (decF (view w B)).last = leF (view w (B + lastAt)) 0 8 :=
          leF_shift fun j _ => by simp [view, Nat.add_assoc]
        rw [lastEq]
        exact lt_of_chain _ _ (by rw [leF_length]) (by rw [leF_length])
          (fun p hp => byteRow_leF (mem _ (mL p hp)) _) (fun p hp => byteRow_leF (mem _ (mK p hp)) _)
          (fun r hr => mem r (by simp only [openChecks, List.mem_append]; exact .inr hr)) z2
    have target : (decR fun r => bif openRegs r then (fun i => (openNw b r i).eval w) else view w B) =
        St.resetImage { decF (view w B) with
          active := true, key := key, hasOld := (w (b + 9)).getLsbD 0, hasNew := (w (b + 10)).getLsbD 0,
          oldDone := false, newDone := false } := by
      simp only [decR, decF, openRegs, openNw, Bool.cond_true, Bool.cond_false, St.resetImage,
        St.mk.injEq, eval_zero, eval_const, eval_word, zero_bit0, one_bit0, true_and, Nat.min_def]
      refine ⟨leF_shift fun j _ => by simp [view, eval_word], ?_⟩
      rw [leF_zero, leF_zero]
      simp [zeros]
    rw [target]
    apply Acts.one
    exact Act.openChange _ key _ _ banks active (by rw [leF_length]) side order

end PanZk.Solana.FoldStep

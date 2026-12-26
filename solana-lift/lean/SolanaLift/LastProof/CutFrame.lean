-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.SavedHeap

/-!
# The state account at a cut

Two selected parts can be joined when the runtime carries the state account's data
between them. The first part may also write the verifier name, proof account,
digest and opener. Those stores touch neither the status nor the heap. The
next part's checks keep the account pointer and all the bytes until the restore.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-! ## The frame of the header instructions -/

/-- Stores may be permitted in the header's four 32-byte fields only. -/
private def headerOp (stores : Bool) (i : Insn) : Bool :=
  (i.dst != some r9) && match i with
  | .stx .b8 d _ o => stores && d == r9 && decide (8 ≤ (off o).toNat ∧ (off o).toNat ≤ 128)
  | .stx .. | .callSyscall .. => false
  | _ => true

private def headerCode (stores : Bool) : Code → Bool
  | .ops is => is.all (headerOp stores)
  | .seq a b => headerCode stores a && headerCode stores b
  | .unless _ c => headerCode stores c
  | _ => false

private def ApartHeader (stores : Bool) (base z : UInt64) : Prop :=
  stores = true → ∀ o : Int16, 8 ≤ (off o).toNat → (off o).toNat ≤ 128 → ¬ z - (base + off o) < 8

private theorem header_run {stores : Bool} {z : UInt64} :
    ∀ (is : List Insn) (s : St), is.all (headerOp stores) = true → ApartHeader stores (s.reg r9) z →
      (run is s).reg r9 = s.reg r9 ∧ (run is s).mem.byte z = s.mem.byte z
  | [], _, _, _ => ⟨rfl, rfl⟩
  | i :: is, s, safe, hz => by
    simp only [List.all_cons, Bool.and_eq_true] at safe
    obtain ⟨one, rest⟩ := safe
    have rd := step_reg i s r9 (bne_iff_ne.mp (Bool.and_eq_true_iff.mp one).1)
    have mem : (step i s).mem.byte z = s.mem.byte z := by
      cases i with
      | ldx w _ _ _ => cases w <;> rfl
      | stx w d r o =>
        cases w <;> simp only [headerOp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at one
        case b8 =>
          obtain ⟨_, ⟨hs, rfl⟩, lo, hi⟩ := one
          exact put64_apart _ (hz hs _ lo hi)
        all_goals simp at one
      | _ => rfl
    obtain ⟨r, m⟩ := header_run is (step i s) rest (by rwa [rd])
    exact ⟨r.trans rd, m.trans mem⟩

private theorem header_exec {fs : List Code} {d n : Nat} {stores : Bool} {z : UInt64} {c : Code}
    {s t : St} (x : Exec fs d c s n t) (safe : headerCode stores c = true)
    (hz : ApartHeader stores (s.reg r9) z) : t.reg r9 = s.reg r9 ∧ t.mem.byte z = s.mem.byte z := by
  induction c generalizing s t n with
  | ops is =>
    change is.all (headerOp stores) = true at safe
    obtain ⟨-, rfl⟩ := exec_ops x (fun k e => by subst is; simp [headerOp] at safe)
    exact header_run _ _ safe hz
  | seq a b ia ib =>
    obtain ⟨sa, sb⟩ := Bool.and_eq_true_iff.mp safe
    obtain ⟨u, _, _, xa, xb, -⟩ := exec_seq x
    obtain ⟨ra, ma⟩ := ia xa sa hz
    obtain ⟨rb, mb⟩ := ib xb sb (by rwa [ra])
    exact ⟨rb.trans ra, mb.trans ma⟩
  | «unless» _ b ib =>
    cases x with
    | skip => exact ⟨rfl, rfl⟩
    | enter _ y => exact ib y safe hz
  | _ => simp [headerCode] at safe

private theorem name_four {name : List UInt64} (h : name.length = 4) :
    ∃ a b c d, name = [a, b, c, d] := by
  rcases name with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | rest⟩⟩⟩⟩ <;> simp_all

private theorem checks_safe {name : List UInt64} (h : name.length = 4) :
    (headerChecks name).all (headerCode false) = true := by
  obtain ⟨_, _, _, _, rfl⟩ := name_four h
  rfl

private theorem stores_safe {name : List UInt64} (h : name.length = 4) (i : Nat) :
    headerCode true (headerStores name i) = true := by
  obtain ⟨_, _, _, _, rfl⟩ := name_four h
  cases i <;> rfl

private theorem before_copy {fs : List Code} {d : Nat} (copy : Code) :
    ∀ (cs : List Code) {s t : St} {n : Nat}, cs.all (headerCode false) = true →
      Exec fs d (.all (cs ++ [copy])) s n t →
      ∃ u k, u.reg r9 = s.reg r9 ∧ u.mem.byte = s.mem.byte ∧ Exec fs d copy u k t
  | [], s, _, n, _, h => ⟨s, n, rfl, rfl, h⟩
  | c :: cs, s, t, n, safe, h => by
    have h' : Exec fs d (.seq c (.all (cs ++ [copy]))) s n t := by
      cases cs <;> exact h
    obtain ⟨m, _, _, hc, ht, -⟩ := exec_seq h'
    simp only [List.all_cons, Bool.and_eq_true] at safe
    have e (z : UInt64) := header_exec (z := z) hc safe.1 (by intro h; cases h)
    obtain ⟨u, k, r, m', last⟩ := before_copy copy cs safe.2 ht
    exact ⟨u, k, r.trans (e 0).1, m'.trans (funext fun z => (e z).2), last⟩

/-! ## Inverting the actual branches -/

private theorem restore_found {fs : List Code} {name : List UInt64} {parts : List (Code × Nat)}
    {d n j : Nat} {s t : St} (hn : name.length = 4) (bad : ¬ s.mem.reads rejectAt 8)
    (x : Exec fs d (callFound name parts (j+1)) s n t) :
    (∃ u v n1 n2, Exec fs d (.ops [ld64 r0 r9 0]) s n1 u ∧ (¬ u.mem.reads rejectAt 8) ∧
      Exec fs d (require (statusCond (j+1))) u n2 v) ∧
    ∃ w k, w.reg r9 = s.reg r9 ∧ w.mem.byte = s.mem.byte ∧
      Exec fs d (moveHeap false ((parts[j]?).map Prod.snd |>.getD 0)) w k t := by
  obtain ⟨a, _, _, entry, rest, -⟩ := exec_seq x
  obtain ⟨-, rfl⟩ := require_inv entry bad
  obtain ⟨u, n1, _, load, guards, -⟩ := exec_seq rest
  obtain ⟨v, n2, _, check, tail, -⟩ := exec_seq guards
  have bu : ¬ u.mem.reads rejectAt 8 := by
    obtain ⟨-, hu⟩ := exec_ops load (fun _ e => by cases e)
    rw [hu]; exact bad
  refine ⟨⟨u, v, n1, n2, load, bu, check⟩, ?_⟩
  obtain ⟨-, rfl⟩ := require_inv check bu
  obtain ⟨w, k, r, m, ex⟩ := before_copy (moveHeap false ((parts[j]?).map Prod.snd |>.getD 0))
    (headerChecks name) (checks_safe hn) tail
  obtain ⟨-, rfl⟩ := exec_ops load (fun _ e => by cases e)
  exact ⟨w, k, r, m, ex⟩

private theorem save_left {fs : List Code} {name : List UInt64} {parts : List (Code × Nat)}
    {d n i count : Nat} {s t : St} {body : Code} (hp : parts[i]? = some (body,count))
    (x : Exec fs d (callLeft name parts i) s n t) :
    ∃ a b n1 n2 n3, Exec fs d (writeStatus i) s n1 a ∧
      Exec fs d (headerStores name i) a n2 b ∧ Exec fs d (moveHeap true count) b n3 t := by
  simp only [callLeft, hp] at x
  obtain ⟨a, _, _, w, rest, -⟩ := exec_seq x
  obtain ⟨b, _, _, head, rest, -⟩ := exec_seq rest
  obtain ⟨u, _, _, save, blank, -⟩ := exec_seq rest
  obtain ⟨-, rfl⟩ := exec_ops blank (fun _ e => by cases e)
  exact ⟨a, b, _, _, _, w, head, save⟩


private theorem apart_header {base A : UInt64} {n k : Nat} (hk : k < n)
    (lo : A.toNat + n ≤ base.toNat + 8) (hi : base.toNat + 136 ≤ 2^64) :
    ApartHeader true base (A + adr k) := by
  intro _ o o1 o2
  have e : (base + off o).toNat = base.toNat + (off o).toNat := by
    rw [UInt64.toNat_add]; omega
  rw [UInt64.lt_iff_toNat_lt]
  exact below_far A (base + off o) n 8 k hk (by rw [e]; omega) (by rw [e]; omega)

private theorem save_status {fs : List Code} {count d n : Nat} {b t : St}
    (fits : count < 2^31) (high : (b.reg r9).toNat + stateBytes statementBytes count ≤ 2^64)
    (save : Exec fs d (moveHeap true count) b n t) :
    get64 t.mem.byte (b.reg r9) = get64 b.mem.byte (b.reg r9) := by
  by_cases hn : count = 0
  · rw [moveHeap_save_mem fits save, hn]
    apply get64_bytes
    intro k _
    apply putBytes_out
    rw [bytesAt_length]; omega
  have e : (b.reg r9 + adr (savedAt statementBytes)).toNat = (b.reg r9).toNat + savedAt statementBytes := by
    rw [UInt64.toNat_add, toNat_adr (by decide)]
    unfold stateBytes at high
    omega
  rw [moveHeap_save_mem fits save]
  apply get64_bytes
  intro k hk
  apply putBytes_out
  rw [bytesAt_length]
  exact below_far _ _ 8 _ k hk (by rw [e]; exact Nat.add_le_add_left (by decide) _)
    (by rw [e, Nat.add_assoc]; exact high)

/-- **A later selected part is the immediate successor and receives the heap of the
earlier part.** All that is carried between calls is the account's data. The
checks and writes that select the successor are inferred from the two executions. -/
theorem Selected.link {fs : List Code} {name : List UInt64} {parts : List (Code × Nat)}
    {i j count : Nat} {body body' : Code} {s u v t s' u' v' t' : St}
    (h : Selected fs name parts i body s u v t) (k : Selected fs name parts (j+1) body' s' u' v' t')
    (hp : parts[i]? = some (body,count)) (hi : callByte (i+1) < 2^31) (hj : callByte (j+1) < 2^31)
    (hn : name.length = 4) (f : CutFrame count v t s') :
    i = j ∧ HeapLink fs count v.mem.byte u'.mem.byte ∧ StatusLink fs i (j+1) v.mem.byte := by
  obtain ⟨d, _, _, _, -, -, left⟩ := h.exec
  obtain ⟨d', _, _, _, found, -, -⟩ := k.exec
  obtain ⟨a, b, nw, _, ns, write, header, save⟩ := save_left hp left
  obtain ⟨⟨x, y, nl, nc, ld, bad, check⟩, w, nr, wr, wm, restore⟩ := restore_found hn k.ctx.1 found
  have ra : a.reg r9 = statePtr v := (writeStatus_exec hi write).1
  have hi' := f.hi
  have room : (statePtr v).toNat + 136 ≤ 2^64 := by
    simp only [stateBytes, savedAt, saidAt] at hi'; omega
  have sa (l : Nat) (hl : l < 8) :=
    header_exec (z := statePtr v + adr l) header (stores_safe hn i)
      (by rw [ra]; exact apart_header hl (Nat.le_refl _) room)
  have rb : b.reg r9 = statePtr v := (sa 0 (by decide)).1.trans ra
  have word : get64 a.mem.byte (a.reg r9) = get64 s'.mem.byte (s'.reg r9) := by
    rw [ra]
    have post := save_status f.fits (by rw [rb]; exact f.hi) save
    rw [rb] at post
    calc
      _ = get64 b.mem.byte (statePtr v) := get64_bytes fun l hl => (sa l hl).2.symm
      _ = get64 t.mem.byte (statePtr v) := post.symm
      _ = _ := by
        apply word_relocated
        intro l hl
        have hl' := UInt64.lt_iff_toNat_lt.mp hl
        have := f.carried l.toNat (by simp only [stateBytes, savedAt, saidAt, UInt64.reduceToNat] at *; omega)
        simpa only [adr, UInt64.ofNat_toNat] using this
  have status : StatusLink fs i (j+1) v.mem.byte :=
    ⟨hi, hj, d, d', nw, nl, nc, v, a, s', x, y, rfl, write, word, ld, bad, check⟩
  have eq : j = i := Nat.succ.inj status.next
  subst j
  rw [hp] at restore
  refine ⟨rfl, ⟨f.fits, d, d', ns, nr, b, t, w, u', ?_, save, ?_, restore, rfl⟩, status⟩
  · have hw : a.mem.byte = put64 v.mem.byte (statePtr v) (adr (callByte (i+1))) := by
      obtain ⟨-, ha⟩ := exec_ops write (fun _ e => by cases e)
      rw [ha]; asm [statePtr, sext_ofNat hi]
    have low : (adr heap).toNat + count ≤ (statePtr v).toNat := by
      have := f.lo
      have := f.fits
      rw [toNat_adr (by decide)]
      simp only [heap, input] at *; omega
    apply bytesAt_congr
    intro l hl
    have keep := header_exec (z := adr heap + adr l) header (stores_safe hn i)
      (by rw [ra]; exact apart_header hl (by omega) room)
    rw [keep.2, hw]
    apply put64_apart
    rw [UInt64.lt_iff_toNat_lt]
    exact below_far _ _ count 8 l hl low (by omega)
  · rw [wm, wr, rb]
    unfold bytesAt
    refine List.map_congr_left fun l hl => ?_
    have lt := List.mem_range.mp hl
    rw [UInt64.add_assoc, UInt64.add_assoc, adr_add]
    exact (f.carried _ (by unfold stateBytes; omega)).symm

#assert_std_axioms Selected.link


/-- The first slice requires a zero status. -/
private theorem fresh_found {fs : List Code} {name : List UInt64} {parts : List (Code × Nat)}
    {d n : Nat} {s t : St} (bad : ¬ s.mem.reads rejectAt 8)
    (x : Exec fs d (callFound name parts 0) s n t) : get64 s.mem.byte (s.reg r9) = 0 := by
  obtain ⟨_, _, _, accounts, rest, -⟩ := exec_seq x
  obtain ⟨-, rfl⟩ := require_inv accounts bad
  obtain ⟨_, _, _, opener, guards, -⟩ := exec_seq rest
  obtain ⟨-, rfl⟩ := exec_ops opener (fun _ e => by cases e)
  obtain ⟨_, _, _, signer, tail, -⟩ := exec_seq guards
  obtain ⟨_, _, _, read, check, -⟩ := exec_seq signer
  obtain ⟨-, rfl⟩ := exec_ops read (fun _ e => by cases e)
  obtain ⟨-, rfl⟩ := require_inv check bad
  obtain ⟨u, _, _, word, zero, -⟩ := exec_seq tail
  have bu : ¬ u.mem.reads rejectAt 8 := by
    obtain ⟨-, hu⟩ := exec_ops word (fun _ e => by cases e)
    rw [hu]; exact bad
  have z := readStatus_exec (j := 0) (by decide) word bu zero
  exact z

/-- The branch's own check determines the incoming status, including on the
first call. Thus changing only the status word can preclude this execution. -/
theorem Selected.status {fs : List Code} {name : List UInt64} {parts : List (Code × Nat)}
    {i : Nat} {body : Code} {s u v t : St} (h : Selected fs name parts i body s u v t)
    (hi : callByte i < 2^31) (hn : name.length = 4) :
    get64 s.mem.byte (s.reg r9) = adr (callByte i) := by
  obtain ⟨_, _, _, _, entry, -⟩ := h.exec
  cases i with
  | zero => exact fresh_found h.ctx.1 entry
  | succ j =>
    obtain ⟨⟨_, _, _, _, ld, bad, check⟩, -⟩ := restore_found hn h.ctx.1 entry
    exact readStatus_exec hi ld bad check

/-- No verification slice can pick up a completed receipt. Byte two is reserved
for closing the account and never names a verification part. -/
theorem Selected.not_checked {fs : List Code} {name : List UInt64} {parts : List (Code × Nat)}
    {i : Nat} {body : Code} {s u v t : St} (h : Selected fs name parts i body s u v t)
    (hi : callByte i < 2^31) (hn : name.length = 4) : get64 s.mem.byte (s.reg r9) ≠ 2 := by
  intro e
  rw [h.status hi hn] at e
  have eq := congrArg UInt64.toNat e
  rw [toNat_adr (by omega), show (2 : UInt64).toNat = 2 by rfl] at eq
  unfold callByte at eq
  split at eq <;> omega

#assert_std_axioms Selected.status Selected.not_checked

end SolanaLift.LastProof

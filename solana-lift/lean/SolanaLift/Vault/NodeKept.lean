-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.NodeWays

/-!
# What a run of the node's vault program leaves of a vault

`Way.sound`: what `Way.ok` asks of the states, read of the memory. Of every account that the transaction names and that was a vault, what it was opened with is as it was, and the counts of its queue and of its input
log only grow (`Kept`); the state of its ledger changes in a settlement alone, and by a check that is the program's, finished, of this vault's next batch and from its state (`Proof`).
-/

namespace SolanaLift.Vault.Node
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-! ## What is said -/

/-- The check whose header is at `k` is the program's, finished and compared with what it was told; it is of the batch that the vault at `a` waits for, from the vault's state; and the vault has afterwards what it
says, and owes what it says more, which what was taken in covers. -/
structure Proof (g g' : GuestMem) (p a k : Nat) : Prop where
  own : ∀ j, j < 4 → at0 g (k + (aOwner + 8 * j)) = at0 g (p + 8 * j)
  name : at0 g (k + Settle.cw 0) = Settle.checkTag
  settled : at0 g (k + Settle.cw Settle.kPhase) = .ofNat Settle.kSettled
  vault : ∀ j, j < 4 → at0 g (k + (Settle.bw Settle.bVault + 8 * j)) = at0 g (a + (aKey + 8 * j))
  batch : at0 g (k + Settle.bw Settle.bSeq) = fld g a vSeq
  before : ∀ j, j < 4 → at0 g (k + (Settle.bw Settle.bPre + 8 * j)) = fld g a (vState + 8 * j)
  after : ∀ j, j < 4 → fld g' a (vState + 8 * j) = at0 g (k + (Settle.bw Settle.bPost + 8 * j))
  onward : (fld g a vSeq).toNat < (fld g' a vSeq).toNat
  owes : (fld g' a vExited).toNat = (fld g a vExited).toNat + (at0 g (k + Settle.bw Settle.bTotal)).toNat
  covered : (fld g' a vExited).toNat ≤ (fld g' a vTaken).toNat

/-- What a run of the instruction `op`, whose eighth account's header is at `k`, leaves of the vault at `a`. -/
structure Kept (op : Nat) (g g' : GuestMem) (p a k : Nat) : Prop where
  terms : ∀ o ∈ terms, fld g' a o = fld g a o
  deposits : fld g' a vDeposits = fld g a vDeposits ∨ op ∈ entering ∧ fld g' a vDeposits = fld g a vDeposits + 1
  logSeq : fld g' a vLogSeq = fld g a vLogSeq ∨ op ∈ logging ∧ (fld g' a vLogSeq).toNat = (fld g a vLogSeq).toNat + 1
  consumed : fld g' a vConsumedLogSeq = fld g a vConsumedLogSeq ∨
    op = Settle.opSettle ∧ (fld g a vConsumedLogSeq).toNat ≤ (fld g' a vConsumedLogSeq).toNat ∧ (fld g' a vConsumedLogSeq).toNat ≤ (fld g a vLogSeq).toNat
  settledAt : fld g' a vSettled = fld g a vSettled ∨ op = Settle.opSettle ∧ (fld g a vSettled).toNat ≤ (fld g' a vSettled).toNat
  ledger : (∀ o ∈ ledger, fld g' a o = fld g a o) ∨ op = Settle.opSettle ∧ Proof g g' p a k

/-- The vault at `a` was opened, and says when it ends and what its proofs are of. -/
structure Born (op : Nat) (g' : GuestMem) (a : Nat) : Prop where
  is : op = Life.opOpen
  wind : fld g' a vWindSlots ≠ 0
  execution : ∃ j, j < 4 ∧ fld g' a (vExecution + 8 * j) ≠ 0

/-! ## It is so -/

section
variable {S : Runtime} {g0 g g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} {who : Nat → Nat} {ε : Env} {t : Trail}

theorem fields_small : (∀ o ∈ terms, aData + o + 8 ≤ aData + growth) ∧ (∀ o ∈ ledger, aData + o + 8 ≤ aData + growth) ∧ (∀ o ∈ [vDeposits, vLogSeq, vConsumedLogSeq, vSettled], aData + o + 8 ≤ aData + growth) := by decide

section
variable {U : List Nat} {r a : Nat}

theorem same_ok (R : Region ε U g r a) (H : Holds ε U t.at_.sym g') (rd : ∀ p, p + 8 ≤ aData + growth → ∃ x, wd g (a + p) = some x) {o : Nat} (le : aData + o + 8 ≤ aData + growth) (h : same_ r o t = true) : fld g' a o = fld g a o := by
  have := R.now H (rd (aData + o) le) le (v := was r o) (of_decide_eq_true h)
  rw [show (was r o).val ε = at0 g (a + (aData + o)) from R.old _] at this
  exact this

theorem now_ok (R : Region ε U g r a) (H : Holds ε U t.at_.sym g') (rd : ∀ p, p + 8 ≤ aData + growth → ∃ x, wd g (a + p) = some x) {o : Nat} {v : V} (le : aData + o + 8 ≤ aData + growth) (h : now_ r o t = some v) :
    fld g' a o = v.val ε := R.now H (rd (aData + o) le) le h

theorem was_val (R : Region ε U g r a) (o : Nat) : (was r o).val ε = fld g a o := R.old _

theorem found_ok (H : Holds ε U t.at_.sym g') {op : JmpCond} {x y : V} (h : found_ op x y t = true) : evalJcc64 op (x.val ε) (y.val ε) = true := follows_ok H.facts h
theorem found_eq (H : Holds ε U t.at_.sym g') {x y : V} (h : found_ .eq x y t = true) : x.val ε = y.val ε := by simpa [evalJcc64] using found_ok H h
theorem found_le (H : Holds ε U t.at_.sym g') {x y : V} (h : found_ .le x y t = true) : (x.val ε).toNat ≤ (y.val ε).toNat := by simpa [evalJcc64, UInt64.le_iff_toNat_le] using found_ok H h
theorem found_ne (H : Holds ε U t.at_.sym g') {x y : V} (h : found_ .ne x y t = true) : x.val ε ≠ y.val ε := by simpa [evalJcc64] using found_ok H h

theorem one_more {x : UInt64} (h : x ≠ 0xffffffffffffffff) : (x + 1).toNat = x.toNat + 1 := by
  have := x.toNat_lt
  have n : x.toNat ≠ 0xffffffffffffffff := fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; omega

theorem provedBy_ok (R : Region ε U g r a) {k b : Nat} (R' : Region ε U g k b) (H : Holds ε U t.at_.sym g') (rd : ∀ p, p + 8 ≤ aData + growth → ∃ x, wd g (a + p) = some x)
    {p : Nat} (hp : ∀ j, (V.old .b8 rProg (8 * j)).val ε = at0 g (p + 8 * j)) (h : provedBy k r t = true) : Proof g g' p a b := by
  have sm := fields_small.2.1
  simp only [provedBy, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨w, nm⟩, ph⟩, sq⟩, le⟩, top⟩, sq'⟩, ex⟩, fit⟩, tk⟩ := h
  have seq' := now_ok R H rd (sm _ (by decide)) sq'
  have exi := now_ok R H rd (sm _ (by decide)) ex
  have le := found_le H le
  have fit := found_le H fit
  simp only [V.val, Bop.val, was_val R] at seq' exi le fit
  have tot : (V.old .b8 k (Settle.bw Settle.bTotal)).val ε = at0 g (b + Settle.bw Settle.bTotal) := R'.old _
  have room_ : (0xffffffffffffffff - fld g a vExited).toNat = 0xffffffffffffffff - (fld g a vExited).toNat := by
    have := (fld g a vExited).toNat_lt
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by show _ ≤ 0xffffffffffffffff; omega))]; rfl
  have owes : (fld g' a vExited).toNat = (fld g a vExited).toNat + (at0 g (b + Settle.bw Settle.bTotal)).toNat := by
    have := (fld g a vExited).toNat_lt
    have fit : (at0 g (b + Settle.bw Settle.bTotal)).toNat ≤ (0xffffffffffffffff - fld g a vExited).toNat := by rw [← tot]; exact fit
    rw [exi, UInt64.toNat_add]
    rw [room_] at fit
    show ((fld g a vExited).toNat + ((V.old .b8 k (Settle.bw Settle.bTotal)).val ε).toNat) % _ = _
    rw [tot]; omega
  refine ⟨fun j hj => ?_, ?_, ?_, fun j hj => ?_, ?_, fun j hj => ?_, fun j hj => ?_, ?_, owes, ?_⟩
  · rw [← R'.old, ← hp]; exact found_eq H (w j hj).1.1.1.1.1
  · rw [← R'.old]; exact found_eq H nm
  · rw [← R'.old]; exact found_eq H ph
  · rw [← R'.old, ← R.old]; exact (found_eq H (w j hj).1.1.1.1.2).trans (found_eq H (w j hj).1.1.1.2)
  · rw [← R'.old, ← was_val R]; exact found_eq H sq
  · rw [← R'.old, ← was_val R]; exact found_eq H (w j hj).1.1.2
  · rw [← R'.old, now_ok R H rd (sm _ ((by decide : ∀ j, j < 4 → vState + 8 * j ∈ ledger) j hj)) (w j hj).2]; exact (found_eq H (w j hj).1.2).symm
  · have ne := found_ne H top
    rw [seq']
    have := one_more (x := (V.old .b8 rData Settle.hSeq).val ε) ne
    have e : ((V.old .b8 rData Settle.hSeq).val ε + 1).toNat = _ := this
    simp only [V.val] at e
    omega
  · split at tk
    · rename_i x hx
      have := found_le H tk
      rw [now_ok R H rd (sm _ (by decide)) hx, exi]
      simpa only [V.val, Bop.val, was_val R] using this
    · cases tk

theorem fieldsOk_ok {op k b : Nat} (R : Region ε U g r a) (R' : op = Settle.opSettle → Region ε U g k b) (H : Holds ε U t.at_.sym g') (rd : ∀ p, p + 8 ≤ aData + growth → ∃ x, wd g (a + p) = some x)
    {p : Nat} (hp : ∀ j, (V.old .b8 rProg (8 * j)).val ε = at0 g (p + 8 * j)) (h : fieldsOk op k r t = true) : Kept op g g' p a b := by
  obtain ⟨s1, s2, s3⟩ := fields_small
  simp only [fieldsOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨fun o ho => same_ok R H rd (s1 o ho) (h1 o ho), ?_, ?_, ?_, ?_, ?_⟩
  · refine h2.imp (same_ok R H rd (s3 _ (by simp))) fun ⟨m, e⟩ => ⟨m, ?_⟩
    rw [now_ok R H rd (s3 _ (by simp)) e]; simp only [V.val, Bop.val, was_val R]
  · refine h3.imp (same_ok R H rd (s3 _ (by simp))) fun ⟨⟨m, e⟩, ne⟩ => ⟨m, ?_⟩
    have ne := found_ne H ne
    rw [was_val R] at ne
    rw [now_ok R H rd (s3 _ (by simp)) e]; simp only [V.val, Bop.val, was_val R]
    exact one_more ne
  · refine h4.imp (same_ok R H rd (s3 _ (by simp))) fun ⟨m, e⟩ => ⟨m, ?_⟩
    split at e
    · rename_i x hx
      rw [Bool.and_eq_true] at e
      rw [now_ok R H rd (s3 _ (by simp)) hx, ← was_val R, ← was_val R]
      exact ⟨found_le H e.1, found_le H e.2⟩
    · cases e
  · refine h5.imp (same_ok R H rd (s3 _ (by simp))) fun ⟨m, e⟩ => ⟨m, ?_⟩
    split at e
    · rename_i x hx
      rw [now_ok R H rd (s3 _ (by simp)) hx, ← was_val R]
      exact found_le H e
    · cases e
  · exact h6.imp (fun h o ho => same_ok R H rd (s2 o ho) (h o ho)) fun ⟨m, e⟩ => ⟨m, provedBy_ok R (R' m) H rd hp e⟩

theorem bornOk_ok {op : Nat} (R : Region ε U g r a) (H : Holds ε U t.at_.sym g') (rd : ∀ p, p + 8 ≤ aData + growth → ∃ x, wd g (a + p) = some x) (h : bornOk op r t = true) : Born op g' a := by
  have s1 := fields_small.1
  simp only [bornOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · rw [now_ok R H rd (s1 _ (by decide)) h2]; exact found_ne H h3
  · obtain ⟨f, hf, k⟩ := H.facts _ h5
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    have hj := List.mem_range.1 hj
    refine ⟨j, hj, ?_⟩
    rw [now_ok R H rd (s1 _ ((by decide : ∀ j, j < 4 → vExecution + 8 * j ∈ terms) j hj)) (h4 j hj)]
    simpa [Fact.holds, evalJcc64, V.val] using k
end

/-- What is known of a run of an instruction that starts at the memory `g`, with `c` accounts whose headers are at `A`, and leaves `g'`. The program's address is at `D + l`, after the instruction's data. -/
structure Way.Says (w : Way) (g g' : GuestMem) (c : Nat) (A : Nat → Nat) (D l : Nat) : Prop where
  /-- Every vault that there was among the accounts. -/
  kept : ∀ i, i < c → VaultAt g (D + l) (A i) → (∀ j ∈ w.derived, A i ≠ A j) → Kept w.op g g' (D + l) (A i) (A 7)
  /-- Every one that there is afterwards. -/
  born : ∀ i, i < c → VaultAt g' (D + l) (A i) → VaultAt g (D + l) (A i) ∨ Born w.op g' (A i)
  /-- The account in the vault's place is a vault of the program. -/
  vault : ∀ v, w.vault = some v → VaultAt g (D + l) (A v)
  /-- These accounts signed. -/
  signed : ∀ i ∈ w.signers, ∀ x, g.load .b1 (.ofNat (A i + aSigner)) = some x → x ≠ 0
  tag : ∀ x, wd g tagAt = some x → wd g' tagAt = some x

/-- The number that the first check of a statement refuses with. -/
def refusalOf : Stm → Nat
  | .seq a _ => refusalOf a
  | .unless _ s => refusalOf s
  | .refuse r => r
  | _ => 0

/-- What the table of ways has to have for that, beside the runs. -/
def Way.fit (w : Way) : Bool := decide w.accounts.Nodup && w.accounts.all (· < 32) && w.apart.all (fun p => w.accounts.contains p.1 && w.accounts.contains p.2) && (w.op != Settle.opSettle || w.accounts.contains 7) &&
  (match w.vault with | some v => w.accounts.contains v | none => true) && w.signers.all w.accounts.contains && w.derived.all w.accounts.contains &&
  (w.handler.inl sharedFns.contains Node.statements 6).isSome &&
  (w.apart.isEmpty || match written w.handler with
    | .seq (.unless _ (.refuse _)) (.seq a _) => (match w.handler with | .seq _ (.seq b _) => a = b && a = Crossing.apart (refusalOf a) w.apart | _ => false)
    | _ => false)

/-- **A run of an instruction does what its way says.** -/
theorem Way.sound (T : Tidy' S) (Y : SystemDoes S) (W : Whole g D l) (B : Began g0 g c A L D l) (w : Way) (fit : w.fit = true) (runs : ∀ l ∈ w.shapes_, w.Ends l) (lt : ∀ i ∈ w.accounts, i < c) {n : Nat}
    (r : w.handler.eval S Node.statements (n + 1) 1 g = .ok g') : w.Says g g' c A D l := by
  simp only [Way.fit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem, bne_iff_ne] at fit
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨nd, few⟩, mem⟩, seven⟩, hv⟩, hs⟩, hd⟩, inl⟩, ap⟩ := fit
  have r' := written_ok inl r
  -- The way in which the accounts are the same, and the state that the run came to.
  have run : ∃ who o ε, SameOf w.accounts A who ∧ (w.ok who o = true ∨ never o.at_.sym.facts = true) ∧ ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧ Holds ε (regionsOf w.accounts who) o.at_.sym g' := by
    obtain ⟨z, hz, q⟩ : ∃ z ∈ w.shapes_, SameOf w.accounts A (whoAt w.accounts z) := by
      unfold Way.shapes_
      split
      · exact shapedOf A nd
      · rename_i ne
        rcases ap with a | a
        · exact absurd a ne
        · split at a
          · rename_i t0 r0 a0 rest e
            split at a
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at a
              exact shapesBut_there B nd lt (r := refusalOf a0) (fun p hp => mem p hp) ⟨r0, t0, rest, by rw [← a.2]; exact e⟩ r'
            · cases a
          · cases a
    rcases runs z hz with runs | ⟨k, mid, all, comes, good⟩
    · obtain ⟨who, o, ε, q, k, eb, ex, e0, H, -, -⟩ := sweptIn T Y B lt q (List.mem_singleton_self z) runs r'
      exact ⟨who, o, ε, q, Bool.or_eq_true_iff.1 k, eb, ex, e0, H⟩
    · have c0 : Comes_ S (regionsOf w.accounts (whoAt w.accounts z)) ⟨baseOf A D l, extOf L, fun _ => 0, g⟩ g (w.row.take k) mid := comes (S := S) (ε₀ := ⟨baseOf A D l, extOf L, fun _ => 0, g⟩) (g := g) T Y (ground B lt) fun {g'} h => by
        cases h; exact ⟨_, List.mem_singleton_self _, _, rfl, rfl, rfl, begins_holds B.flat B.walked lt q⟩
      rw [List.take_of_length_le all] at c0
      have rr : Runs S Vault.statements w.row g g' := by
        have := Runs.flat (Runs.one r')
        rwa [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
      obtain ⟨o, ho, ε, eb, ex, e0, H⟩ := c0 rr
      exact ⟨_, o, ε, q, .inl (List.all_eq_true.mp good o ho), eb, ex, e0, H⟩
  obtain ⟨who, o, ε, q, ok, eb, ex, e0, H⟩ := run
  have ok := ok.resolve_right (by rw [never_no H.facts]; decide)
  simp only [Way.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨good, hva⟩, hsi⟩ := ok
  have small : aOwner + 32 ≤ aData + growth := by decide
  have reg : ∀ {j : Nat}, j ∈ w.accounts → who j = j → Region ε (regionsOf w.accounts who) g (j + 1) (A j) := fun hj wj => region_of B e0 eb lt hj wj
  refine ⟨fun i hi v no => ?_, fun i hi v => ?_, fun v hv' => ?_, fun i hi x hx => ?_, fun x hx => good_tag H e0 good hx⟩
  · rcases good_account W B lt q H e0 eb ex good hi with same | ⟨j, hj, wj, e, k, -⟩
    · -- Nothing of it was written.
      have ln : L i = vaultLen := by
        have h1 := v.len
        unfold at0 at h1
        rw [B.walked.walk.len i hi, Option.getD_some] at h1
        have := B.walked.walk.most i hi; simp only [maxLen] at this
        have h2 := congrArg UInt64.toNat h1
        rwa [lit_toNat (by omega), lit_toNat (by decide)] at h2
      have eq : ∀ o, o + 8 ≤ vaultLen + growth → fld g' (A i) o = fld g (A i) o := fun o ho => same (aData + o) (by rw [ln]; omega)
      obtain ⟨s1, s2, s3⟩ := fields_small
      exact ⟨fun o ho => eq o (by have := s1 o ho; omega), .inl (eq _ (by decide)), .inl (eq _ (by decide)), .inl (eq _ (by decide)), .inl (eq _ (by decide)), .inl fun o ho => eq o (by have := s2 o ho; omega)⟩
    · rw [e]
      have f := k v
      rw [Bool.or_eq_true] at f
      rcases f with f | f
      · obtain ⟨d, hd', f⟩ := List.any_eq_true.1 f
        have f : who d + 1 = j + 1 := beq_iff_eq.1 f
        exact absurd (e.trans (by rw [show j = who d by omega]; exact (q.first d (hd d hd')).2.2.symm)) (no d hd')
      · refine fieldsOk_ok (reg hj wj) (fun h7 => ?_) H (fun p hp => word_there W B (lt j hj) hp) (fun j => prog_val e0 eb j) f
        have m := seven.resolve_left fun ne => ne h7
        obtain ⟨f1, f2, f3⟩ := q.first 7 m
        rw [f3]; exact reg f1 f2
  · rcases good_account W B lt q H e0 eb ex good hi with same | ⟨j, hj, wj, e, -, k⟩
    · left
      have : aData + 8 ≤ aData + L i + growth ∧ aOwner + 32 ≤ aData + L i + growth ∧ aLen + 8 ≤ aData + L i + growth := by have : aData = 88 := rfl; have : aOwner = 40 := rfl; have : aLen = 80 := rfl; have : growth = 10240 := rfl; omega
      simp only [Ending.good, Bool.and_eq_true] at good
      exact ⟨fun j hj => by rw [← same _ (by omega), v.own j hj, prog_stays B lt H e0 eb ex good.1.2 j hj], by rw [← same _ (by omega)]; exact v.len, by unfold fld; rw [← same _ (by omega)]; exact v.tag⟩
    · exact (k v).imp id fun b => e ▸ bornOk_ok (reg hj wj) H (fun p hp => word_there W B (lt j hj) hp) b
  · rw [hv'] at hva hv
    have m : v ∈ w.accounts := List.contains_iff_mem.1 hv
    obtain ⟨f1, f2, f3⟩ := q.first v m
    have R := reg f1 f2
    have fact : ∀ f, [f] ∈ wasVault (who v + 1) → f.holds ε := fun f hf => H.fact (of_decide_eq_true (List.all_eq_true.mp hva _ hf))
    rw [f3]
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · have k := fact ⟨.eq, .old .b8 (who v + 1) (aOwner + 8 * j), .old .b8 rProg (8 * j), true⟩ (List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at k
      rwa [R.old, prog_val e0 eb] at k
    · have k := fact ⟨.eq, .old .b8 (who v + 1) aLen, .lit (.ofNat vaultLen), true⟩ (List.mem_append_right _ List.mem_cons_self)
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at k
      rwa [R.old] at k
    · have k := fact ⟨.eq, .old .b8 (who v + 1) (aData + 0), .lit vaultTag', true⟩ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [Fact.holds, evalJcc64, beq_iff_eq] at k
      rwa [R.old] at k
  · have m := hs i hi
    obtain ⟨f1, f2, f3⟩ := q.first i m
    have R := reg f1 f2
    have k := H.fact (hsi i hi)
    simp only [Fact.holds, evalJcc64, V.val, bne_iff_ne] at k
    intro z
    refine k ?_
    show (ε.g0.load .b1 (.ofNat (ε.base (who i + 1) + aSigner))).getD 0 = 0
    rw [R.start, R.base, ← f3, hx, z]; rfl

end
#assert_std_axioms provedBy_ok fieldsOk_ok bornOk_ok Way.sound
end SolanaLift.Vault.Node

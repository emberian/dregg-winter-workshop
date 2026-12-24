-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.Input
import SolanaLift.Ran.OutputRest
import Svm.Proof.AlignedSlots

/-!
# What is written back when a program ends

When a run of a program is a success, the runtime reads the buffer that the program left, with the lengths that the accounts had at the start, and takes from it each account that the instruction names (`written`): the owner, the
lamports, the length and the bytes, so that what the memory shows in the end is what the table has. An account that the instruction does not name is as it was, whatever was invoked meanwhile.
-/

namespace SolanaLift.Ran
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Layout SolanaLift.Path SolanaLift.Refine PanZk.Zkvm.SolanaSquared.Book
open SolanaLift.Vault hiding bytesAt Named Fresh
open Svm.AlignedInput (RecordCursor recordOffsets)

set_option autoImplicit false

section
variable {c : Course}

/-! ## Where it reads -/

/-- What the runtime's walk over the buffer has when it comes to place `i`. -/
structure Upto (c : Course) (i : Nat) (w : RecordCursor) : Prop where
  next : w.next = near c.table c.instr i
  seen : ∀ k, k ∈ w.seen ↔ ∃ j, j < i ∧ idxOf c.instr j = k
  offset : ∀ j, j < i → w.offset (idxOf c.instr j) = some (placeOf c.table c.instr j)

theorem near_none {T : Svm.TxnCtx} {instr : Svm.InstrInfo} : near T instr 0 = 8 := by
  unfold near legacyPre legacyRecords; rw [ByteArray.size_append, Refine.u64le_size]; rfl

attribute [local irreducible] near in
theorem upto {pk : Svm.Pubkey} (B : c.Buffer pk) (l : c.Clean) : ∀ i, i ≤ c.instr.accounts.size → Upto c i (RecordCursor.before c.instr c.sr.preLens i)
  | 0, _ => ⟨near_none.symm, fun k => by simp [RecordCursor.before], fun j h => absurd h (Nat.not_lt_zero _)⟩
  | i + 1, hi => by
    have U := upto B l i (by omega)
    have hi : i < c.instr.accounts.size := hi
    have few := l.named.few
    have res := l.named.there
    rw [RecordCursor.before_succ]
    generalize RecordCursor.before c.instr c.sr.preLens i = w at U
    have ix : c.instr.accounts[i]!.indexInTxn = idxOf c.instr i := by unfold idxOf; rw [Array.getElem!_eq_getD]
    rw [ix]
    obtain ⟨f1, f2, f3⟩ := first_is hi few
    unfold RecordCursor.advance
    cases hd : Svm.Serialize.duplicateOf c.instr.accounts i (c.instr.accounts.getD i default) with
    | some e =>
      have fe : firstOf c.instr i = e := by unfold firstOf; rw [hd]; rfl
      have lt := (duplicateOf_first _ _ _ hd).1
      have m : idxOf c.instr i ∈ w.seen := (U.seen _).2 ⟨e, lt, by rw [← fe]; exact f3⟩
      rw [ite_eq_left (by simpa using m)]
      refine ⟨by rw [near_again hd, ← U.next], fun k => ?_, fun j hj => ?_⟩
      · rw [U.seen]
        constructor
        · rintro ⟨j, hj, e⟩; exact ⟨j, by omega, e⟩
        · rintro ⟨j, hj, e'⟩
          by_cases q : j = i
          · subst q; exact ⟨e, lt, by rw [← fe, f3]; exact e'⟩
          · exact ⟨j, by omega, e'⟩
      · by_cases q : j = i
        · subst q
          have := U.offset e lt
          rw [show idxOf c.instr e = idxOf c.instr j by rw [← fe]; exact f3] at this
          rw [this, ← fe]
          congr 1
          exact (place_one res few (by omega) hi).2 f3
        · exact U.offset j (by omega)
    | none =>
      have f : Layout.Fresh c.instr i := hd
      have no : idxOf c.instr i ∉ w.seen := fun m => by
        obtain ⟨j, hj, e⟩ := (U.seen _).1 m
        obtain ⟨g1, g2, g3⟩ := first_is (instr := c.instr) (i := j) (by omega) few
        have := fresh_one few (by omega) hi g2 f (g3.trans e)
        omega
      rw [ite_eq_right (by simpa using no)]
      have pl : placeOf c.table c.instr i = near c.table c.instr i := by unfold placeOf; rw [first_fresh f]
      refine ⟨?_, fun k => ?_, fun j hj => ?_⟩
      · show Svm.AlignedInput.nextRecord w.next c.sr.preLens[i]! = _
        have pr : c.sr.preLens[i]! = (acctOf c.table c.instr i).data.size := by
          rw [show c.sr.preLens[i]! = c.sr.preLens.getD i 0 from Array.getElem!_eq_getD .., B.pre i hi]
          simp only [legacyPreLen, hd]; rfl
        rw [near_next hi f res, pr, U.next]
        simp only [Svm.AlignedInput.nextRecord, Svm.maxPermittedDataIncrease, Svm.bpfAlignOfU128]
      · show k ∈ w.seen.push _ ↔ _
        rw [Array.mem_push, U.seen]
        constructor
        · rintro (⟨j, hj, e⟩ | e)
          · exact ⟨j, by omega, e⟩
          · exact ⟨i, by omega, e.symm⟩
        · rintro ⟨j, hj, e⟩
          by_cases q : j = i
          · subst q; exact .inr e.symm
          · exact .inl ⟨j, by omega, e⟩
      · show (if idxOf c.instr j = idxOf c.instr i then some w.next else w.offset (idxOf c.instr j)) = _
        by_cases q : j = i
        · subst q; rw [ite_eq_left rfl, pl, U.next]
        · have lt : j < i := by omega
          rw [ite_eq_right fun e => no ((U.seen _).2 ⟨j, lt, e⟩)]
          exact U.offset j lt

theorem reads_at {pk : Svm.Pubkey} (B : c.Buffer pk) (l : c.Clean) {i : Nat} (hi : i < c.instr.accounts.size) : recordOffsets c.instr c.sr.preLens (idxOf c.instr i) = some (placeOf c.table c.instr i) :=
  (upto B l _ (Nat.le_refl _)).offset i hi

/-! ## What it reads -/

/-- **The account that is read back is the one that the memory shows.** -/
theorem read_shows {g : GuestMem} {b : ByteArray} (F : Flat g) (h : Holds g b) {x : Nat} {a a' : Svm.Account} (r : Svm.AlignedOutput.RecordResult b x a a') (s : x + 88 ≤ b.size) : ShowsA ⟨g, input + x⟩ a' := by
  have ow : a'.owner.bytes = b.extract (x + 40) (x + 72) := by
    have := r.owner
    unfold Svm.Pubkey.ofBytes? at this
    split at this
    · exact (congrArg Svm.Pubkey.bytes (Option.some.inj this)).symm
    · cases this
  have seg : Seg b (x + 40) a'.owner.bytes := by rw [ow]; exact seg_extract b (x + 40) 32 (by omega)
  have u64 : ∀ y, Svm.Deserialize.u64At b y = (readU64LE b y).toNat := fun y => loadLE8 b y
  refine ⟨fun j hj => ?_, ⟨_, ?_, ((u64 _).symm.trans r.lamports.symm)⟩, ⟨_, ?_, ((u64 _).symm.trans r.length.symm)⟩, fun o ho => ?_⟩
  · have := h.word F (x := x + 40 + 8 * j) (by omega)
    rw [seg.read64 (8 * j) (by rw [Svm.Pubkey.size_eq]; omega), ← word_at] at this
    simpa only [Acc.hw, aOwner, Nat.add_assoc] using this
  · have := h.word F (x := x + 72) (by omega)
    simpa only [Acc.hw, aLamports, Nat.add_assoc] using this
  · have := h.word F (x := x + 80) (by omega)
    simpa only [Acc.hw, aLen, Nat.add_assoc] using this
  · have len := r.length
    have dat := r.data
    rw [← len] at dat
    have fits : x + 88 + a'.data.size ≤ b.size := by
      have := congrArg ByteArray.size dat
      simp only [Svm.AlignedOutput.payload, ByteArray.size_extract] at this
      omega
    have sd : Seg b (x + 88) a'.data := by
      have := seg_extract b (x + 88) a'.data.size fits
      unfold Svm.AlignedOutput.payload at dat
      rwa [← dat] at this
    have := h (x + 88 + o) (by omega)
    rw [sd.get o ho] at this
    simpa only [aData, Nat.add_assoc] using this

/-! ## What is not read -/

theorem marked (l : c.Clean) (k : Nat) : Marked c.table.keys c.table.currentIdx k c.table.accounts[k]? := fun h x hx s => (l.sane.told k x h hx).2 s

/-- While the program runs, and when it has ended, the table has what it had in a place that the instruction does not name. -/
theorem out_still (l : c.Clean) {k : Nat} (far : Far k c.instr) : Still c.table.keys c.table.currentIdx k c.table.accounts[k]? c.out.env.txn :=
  (Calls.run_on far (executeInstrN_spares (marked l k) c.env c.n) _ _ _ _ _ ⟨⟨rfl, rfl, rfl⟩, rfl⟩).1

/-! ## The end of a run -/

/-- **What the end of a run says of the table.** The program ended with 0. If its input is still a buffer of the same length, each account that the instruction names is what the memory shows at the account's place; and every other
account is as it was. -/
theorem written (c : Course) (o : c.Older) (l : c.Clean) {o' : Svm.InstrOutcome} (h : Svm.bpfExecute (Svm.executeInstrN c.n c.env) c.env c.table c.instr c.cu c.rp false = o') (ok : o'.result = .ok ()) :
    ∃ s' e', c.out = ⟨.ok (), s', e'⟩ ∧ s'.getReg 0 = 0 ∧ o'.cu = s'.cu ∧ o'.txn.keys = c.table.keys ∧ o'.txn.accounts.size = c.table.accounts.size ∧
      (∀ A : Nat → Nat, One s'.mem → (inputOf_ s'.mem).size = c.sr.buffer.size → (∀ i, i < c.instr.accounts.size → (c.sr.metas.getD i default).vmKeyAddr = A i + 8) →
        ∀ i a, i < c.instr.accounts.size → o'.txn.accounts[idxOf c.instr i]? = some a → ShowsA ⟨guest s'.mem, A i⟩ a) ∧
      ∀ k, (∀ i, i < c.instr.accounts.size → idxOf c.instr i ≠ k) → o'.txn.accounts[k]? = c.table.accounts[k]? := by
  obtain ⟨pk, B⟩ := c.buffer_is o l
  have hc : (Svm.SerializeCfg.ofFeatures c.env.features).vasAdjust = false := o.vas
  subst h
  rw [execute_eq _ _ _ _ _ _ o.laid] at ok ⊢
  by_cases h1 : Svm.heapCost c.env.heapSize > c.cu
  · rw [ite_eq_left h1] at ok; cases ok
  by_cases h2 : c.env.heapSize > Svm.heapMax
  · rw [ite_eq_right h1, ite_eq_left h2] at ok; cases ok
  rw [ite_eq_right h1, ite_eq_right h2] at ok ⊢
  change (concluded c.env c.table c.instr c.sr c.out).result = _ at ok
  have still := fun {k : Nat} (far : Far k c.instr) => out_still l far
  suffices H : ∃ s' e', c.out = ⟨.ok (), s', e'⟩ ∧ s'.getReg 0 = 0 ∧ (concluded c.env c.table c.instr c.sr c.out).cu = s'.cu ∧ (concluded c.env c.table c.instr c.sr c.out).txn.keys = c.table.keys ∧
      (concluded c.env c.table c.instr c.sr c.out).txn.accounts.size = c.table.accounts.size ∧
      (∀ A : Nat → Nat, One s'.mem → (inputOf_ s'.mem).size = c.sr.buffer.size → (∀ i, i < c.instr.accounts.size → (c.sr.metas.getD i default).vmKeyAddr = A i + 8) →
        ∀ i a, i < c.instr.accounts.size → (concluded c.env c.table c.instr c.sr c.out).txn.accounts[idxOf c.instr i]? = some a → ShowsA ⟨guest s'.mem, A i⟩ a) ∧
      ∀ k, (∀ i, i < c.instr.accounts.size → idxOf c.instr i ≠ k) → (concluded c.env c.table c.instr c.sr c.out).txn.accounts[k]? = c.table.accounts[k]? from H
  rcases hy : c.out with ⟨st, s', e'⟩
  rw [hy] at ok still
  cases st with
  | error x =>
    exfalso
    cases x with
    | gap g => cases ok
    | failed x =>
      unfold concluded at ok
      dsimp only at ok
      split at ok
      · cases ok
      · split at ok <;> cases ok
  | ok u =>
    refine ⟨s', e', rfl, ?_⟩
    unfold concluded Svm.bpfReturn at ok ⊢
    simp only [Id.run] at ok ⊢
    by_cases z : (s'.getReg 0).toNat ≠ 0
    · rw [ite_eq_left z] at ok; cases ok
    rw [ite_eq_right z] at ok ⊢
    have z : s'.getReg 0 = 0 := UInt64.toNat_inj.mp (Classical.byContradiction z)
    have ok1 : (Svm.deserializeParameters (.ofFeatures c.env.features) (Svm.pullAccounts c.sr.regions c.instr e'.txn s'.mem) c.instr false c.sr.preLens (c.sr.bufferAfter s'.mem.input)).1 = .ok () := Svm.Completion.ofExcept_ok.1 ok
    have rest : ∀ {k : Nat}, Far k c.instr → Still c.table.keys c.table.currentIdx k c.table.accounts[k]?
        (Svm.deserializeParameters (.ofFeatures c.env.features) (Svm.pullAccounts c.sr.regions c.instr e'.txn s'.mem) c.instr false c.sr.preLens (c.sr.bufferAfter s'.mem.input)).2 := fun far =>
      deserialize_still far _ _ _ ((still far).pull far _ _)
    dsimp only [pure]
    generalize hd : Svm.deserializeParameters (.ofFeatures c.env.features) (Svm.pullAccounts c.sr.regions c.instr e'.txn s'.mem) c.instr false c.sr.preLens (c.sr.bufferAfter s'.mem.input) = d at ok1 rest ⊢
    obtain ⟨r, last⟩ := d
    dsimp only at ok1 rest ⊢
    subst ok1
    have R := Svm.AlignedOutput.deserialize_slots hc hd
    have slot : ∀ i, i < c.instr.accounts.size → ∃ old now, last.accounts[idxOf c.instr i]? = some now ∧ Svm.AlignedOutput.RecordResult (c.sr.bufferAfter s'.mem.input) (placeOf c.table c.instr i) old now := fun i hi => by
      have := R.slot (idxOf c.instr i)
      rw [reads_at B l hi] at this
      obtain ⟨old, now, -, h, r⟩ := this
      exact ⟨old, now, h, r⟩
    have named : ∀ i, i < c.instr.accounts.size → idxOf c.instr i < c.table.accounts.size := fun i hi => by
      obtain ⟨a, -, ha, -⟩ := account_there l hi
      exact (Array.getElem?_eq_some_iff.1 ha).1
    refine ⟨z, rfl, ?_, ?_, fun A one sz pl i a hi ha => ?_, fun k no => (rest (far_of no)).here⟩
    · exact (rest (k := c.table.accounts.size) (far_of fun j hj => Nat.ne_of_lt (named j hj))).keys
    · -- As many as there were.
      have hi := (rest (k := c.table.accounts.size) (far_of fun j hj => Nat.ne_of_lt (named j hj))).here
      rw [Array.getElem?_eq_none (Nat.le_refl _)] at hi
      have hi := Array.getElem?_eq_none_iff.1 hi
      refine Nat.le_antisymm hi (Nat.le_of_not_lt fun lt => ?_)
      have there : ∃ x, last.accounts[last.accounts.size]? = some x := by
        by_cases q : ∃ i, i < c.instr.accounts.size ∧ idxOf c.instr i = last.accounts.size
        · obtain ⟨i, hi, e⟩ := q
          obtain ⟨-, now, h, -⟩ := slot i hi
          exact ⟨now, e ▸ h⟩
        · have := (rest (k := last.accounts.size) (far_of fun j hj e => q ⟨j, hj, e⟩)).here
          rw [Array.getElem?_eq_getElem lt] at this
          exact ⟨_, this⟩
      obtain ⟨x, hx⟩ := there
      rw [Array.getElem?_eq_none (Nat.le_refl _)] at hx; cases hx
    · obtain ⟨old, now, h, r⟩ := slot i hi
      cases h.symm.trans ha
      have af : c.sr.bufferAfter s'.mem.input = inputOf_ s'.mem := by
        rw [one.region]; exact after_whole B.regions sz _ rfl
      rw [af] at r
      have e : A i = input + placeOf c.table c.instr i := by
        have p := pl i hi
        rw [B.metas i hi] at p
        have q : (noted c.table c.instr (firstOf c.instr i) none).vmKeyAddr = input + placeOf c.table c.instr i + 8 := rfl
        omega
      obtain ⟨a', k', ha', hk', -, -⟩ := account_there l hi
      have fits := (recordAt (record_at B l hi ha' hk')).fits
      rw [e]
      exact read_shows (guest_flat one) (guest_holds one) r (by omega)
end

#assert_std_axioms written
end SolanaLift.Ran
